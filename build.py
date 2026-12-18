"""Deterministic typesetting for the article. Requires ReportLab 4.4.9."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.colors import HexColor
from reportlab.pdfbase.pdfmetrics import stringWidth
import re,sys,os,importlib.util
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
p=Path(os.environ['STIX_DIR']) if 'STIX_DIR' in os.environ else (
    Path(importlib.util.find_spec('matplotlib').origin).parent/'mpl-data/fonts/ttf')
for name,tail in [('Body',''),('Strong','Bol')]:
    pdfmetrics.registerFont(TTFont(name,str(p/('STIXGeneral'+tail+'.ttf'))))
pdfmetrics.registerFontFamily('Body',normal='Body',bold='Strong')
root=Path(__file__).parent
pages=(root/'article.txt').read_text(encoding='utf8').strip().split('\n@ ')
title='Robust Learning of Permutation Compositions from Partial Endpoints'
out=Path(sys.argv[1]) if len(sys.argv)>1 else root/'paper.pdf'
c=Canvas(str(out),pagesize=(612,792),invariant=1)
c.setTitle(title);c.setAuthor('');c.setCreator('ReportLab')
ink='#172937';brand='#08695F';muted='#486074'
def label(x,y,s,size=9,f='Helvetica',color=muted,right=False):
    c.setFillColor(HexColor(color));c.setFont(f,size)
    (c.drawRightString if right else c.drawString)(x,y,s)
def markup(s):
    s=s.replace('⁴','^{4}').replace('&','&amp;').replace('<','&lt;')
    for _ in range(3):
        s=re.sub(r'_\{([^{}]+)\}',r'<sub>\1</sub>',s)
        s=re.sub(r'\^\{([^{}]+)\}',r'<super>\1</super>',s)
    s=re.sub(r'\*([^*]+)\*',r'<b>\1</b>',s)
    return s
def para(y,s,size,lead,gap=7,f='Body',color=ink,pad=0,center=False):
    p=Paragraph(markup(s),ParagraphStyle('a',fontName=f,fontSize=size,leading=lead,
        alignment=1 if center else 0,textColor=HexColor(color),splitLongWords=False))
    _,h=p.wrap(482-2*pad,740)
    p.drawOn(c,65+pad,y-h)
    return y-h-gap
for num,raw in enumerate(pages,1):
    lines=raw.removeprefix('@ ').strip().splitlines()
    label(65,750,'LEARNING THEORY     /     PARTIAL ENDPOINTS',8.5,'Helvetica-Bold',brand)
    label(547,750,lines[0].upper(),8.5,'Helvetica',muted,True)
    c.setStrokeColor(HexColor('#9DBDB8'));c.line(65,739,547,739)
    y=718
    for s in lines[1:]:
        s=s.strip()
        if not s:continue
        op=s[0];v=s[1:].strip()
        if op=='!':y=para(y,v,25,28,13,'Strong')
        elif op=='#':y=para(y,v,20,23,12,'Strong')
        elif op=='+':y=para(y-4,v,12.2,15.5,5,'Helvetica-Bold',brand)
        elif op=='=':y=para(y-2,v,12.1,16.4,9,'Body',brand,3,True)
        elif op=='~':y=para(y,v,10.2,13.1,6,'Body',muted)
        elif op=='|':
            cells=v.split('|')
            first=cells[0].startswith('*')
            cells[0]=cells[0].strip('*')
            c.setFillColor(HexColor('#DCECE9' if first else '#F3F7F7'))
            c.rect(65,y-18,482,17,stroke=0,fill=1)
            size=9.1;f='Helvetica-Bold' if first else 'Helvetica'
            for i,val in enumerate(cells):
                space=306/(len(cells)-1)
                assert stringWidth(val,f,size)<(166 if i==0 else space-1),val
                label(73 if not i else 232+space*i,y-12.7,val,size,f,brand if first else ink,i>0)
            y-=18
        elif op=='/':y-=6
        else:y=para(y,s,12.1,16.6)
    print(num,round(y,1))
    assert y>43, (num,y)
    c.line(65,45,547,45)
    label(65,29,'Permutation compositions     /     Research manuscript',8.5)
    label(547,29,f'{num}     /     {len(pages)}',8.5,right=True)
    c.showPage()
c.save()
