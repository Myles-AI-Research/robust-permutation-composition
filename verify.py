"""Verify a distribution offline. PDF mode requires the pinned style and a populated TeX cache."""
from pathlib import Path
import hashlib,json,subprocess,sys,tempfile,os,re
from time import perf_counter
root=Path(__file__).resolve().parent
def check(cond,msg):
    if not cond:raise SystemExit(msg)
def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def integrity():
    required=set(('.gitignore BUILD.md check_tables.py STYLE-LICENSE paper.tex get_style.py check_pdf.py requirements.txt '
        '.gitattributes stress.py article.txt axioms.txt bench.py build.py cert.csv cert.py check.py Core.lean '
        'design.py follow.jsonl follow.py FOLLOWUP.md learn.py LICENSE paper.pdf PROTOCOL.md '
        'report.py results.jsonl STIX-NOTICE.txt witness.jsonl witness.py verify.py README.md').split())
    found=set()
    for line in (root/'SHA256SUMS').read_text().splitlines():
        h,n=line.split('  ',1)
        check(n in required and n not in found,'Unexpected manifest entry '+n)
        found.add(n)
        f=root/n
        check(f.is_file() and not f.is_symlink() and digest(f)==h,'Missing or modified file '+n)
    check(found==required,'Incomplete manifest')
    src=(root/'Core.lean').read_text(encoding='utf8')
    check(not re.search(r'\b(sorry|admit|sorryAx|axiom|native_decide)\b',src),'Unexpected Lean declaration')
    names=re.findall(r'^#print axioms (\S+)',src,re.M)
    logs=(root/'axioms.txt').read_text(encoding='utf8').splitlines()
    check(len(names)==len(logs)==26,'Missing audit')
    for x,n in zip(logs,names):
        check(x.startswith("'Endpoint."+n+"' ") and
              ('does not depend on any axioms' in x or
               set(re.search(r'\[(.*)\]',x)[1].split(', '))<={'propext','Quot.sound','Classical.choice'}),'Ax '+n)
    for name in ('README.md','PROTOCOL.md','FOLLOWUP.md','BUILD.md'):
        for link in re.findall(r'\]\(([^)]+)\)',(root/name).read_text(encoding='utf8')):
            if not link.startswith(('https://','#')):
                check((root/link.split('#')[0]).is_file(),'Broken link '+link)
    print('Integrity verified',len(found),'files and',len(names),'recorded declarations',flush=True)

def run(*cmd):
    t=perf_counter()
    subprocess.run([sys.executable,'-B','-X','utf8',*cmd],cwd=root,check=True)
    print(cmd[0],round(perf_counter()-t,3),'seconds',flush=True)

def audit():
    import report
    db=report.load(root/'results.jsonl')
    for k,d in db.items():
        check(all(0<=d[x]<=1280 for x in ['a3','a6','a12','raw6','reverse','bac']),'Score')
        check((d['failure'] is None)==(d['a6']==1280),'Missing failure')
        check(d['abstain']<=1280-d['a6'],'Abstention')
    def group(design,case,name):
        return [db[design,case,name,s] for s in range(18091,18097)]
    def pct(d,c,n,k='a6'):
        return round(sum(a[k] for a in group(d,c,n))/76.8,2)
    for name,val in [('compiled',100),('spectral',100),('sdp',100),('plain',99.82),
         ('local',99.82),('closed',99.88),('recovered',99.61),('chars',29.05),('chars-augment',41.88)]:
        check(pct('paired','swap5',name)==val,name)
    check(pct('paired','loss','compiled')==52.71 and pct('paired','loss','plain')==100,'lossy')
    check(pct('thin','swap5','recovered')==98.61,'thin')
    panel=list(map(json.loads,(root/'follow.jsonl').read_text().splitlines()))
    check(len(panel)==156,'Follow-up')
    for d in panel:
        check(int(d['mask'],16).bit_count()==d['hits'],'Follow-up mask')
    for n,d,t in [('recovered','thin',98.65),('select','thin',98.16),('local','random',98.30)]:
        check(round(sum(a['hits'] for a in panel if a['N']==960 and a['name']==n and
              a['design']==d)/102.4,2)==t,n)
    def paired(d,n):
        return {a['seed']:int(a['mask'],16) for a in panel
                if a['N']==960 and a['name']==n and a['design']==d}
    recovered=paired('thin','recovered')
    for design,name,totals in [('random','local',(171,135,6)),('thin','select',(178,128,1))]:
        other=paired(design,name)
        check(set(recovered)==set(other)==set(range(19201,19209)),'Missing paired seed')
        pairs=[(x,other[s]) for s,x in recovered.items()]
        check((sum((x&~y).bit_count() for x,y in pairs),sum((y&~x).bit_count() for x,y in pairs),
               sum(x.bit_count()>y.bit_count() for x,y in pairs))==totals,'Paired outcomes')
    print('Stored scores and selected manuscript values checked',flush=True)
def main(mode):
    check(not sys.flags.optimize,'Use ordinary Python without -O')
    integrity()
    if mode=='files':return
    if mode=='pdf':
        import pypdf
        title='Robust Learning of Permutation Compositions from Partial Endpoints'
        doc=pypdf.PdfReader(root/'paper.pdf')
        check(not doc.metadata.author and doc.metadata.title==title and len(doc.pages)==18,'PDF metadata')
        text=''.join(p.extract_text() for p in doc.pages)
        check('Anonymous' not in text and all(k in text for k in ('52.71','98.65','40604','81208','Codex')), 'PDF content')
        run('check_pdf.py','paper.pdf')
        with tempfile.TemporaryDirectory(dir=root) as tmp:
            f=Path(tmp)/'paper.pdf'
            run('build.py','paper.tex','--cached','--output',f)
            run('check_pdf.py',f)
            check(digest(f)==digest(root/'paper.pdf'),'PDF binary mismatch. Check Tectonic, TeX bundle and SOURCE_DATE_EPOCH.')
        print('Identical rebuilt preprint and blank author')
        return
    check(mode in ['quick','all'],'Use files, quick, pdf or all')
    audit()
    run('check_tables.py')
    run('check.py')
    run('stress.py','inputs')
    with tempfile.TemporaryDirectory(dir=root) as folder:
        dest=Path(folder)
        run('cert.py',dest/'cert.csv')
        check((dest/'cert.csv').read_text()==(root/'cert.csv').read_text(),'Certificate mismatch')
        if mode=='all':
            run('stress.py')
            run('bench.py',dest/'results.jsonl')
            run('report.py',dest/'results.jsonl')
            run('follow.py',dest/'follow.jsonl')
            run('follow.py','compare',dest/'follow.jsonl')
            run('witness.py')
    print(mode,'checks passed',flush=True)
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else 'quick')
