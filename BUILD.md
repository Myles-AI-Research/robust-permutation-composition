# Rebuild the preprint

The [LaTeX source](paper.tex) uses the official JMLR style in preprint mode. This is an independent manuscript. The format implies no submission, acceptance or endorsement.

## Dependencies

Use Python 3.11 or newer and [Tectonic](https://tectonic-typesetting.github.io/) on PATH. The release used Tectonic 0.17.0 and the [pinned checker dependencies](requirements.txt). From the directory containing the paper, run

```sh
python -m pip install -r requirements.txt
python -B get_style.py
python -B build.py --output rebuilt.pdf
python -B check_pdf.py rebuilt.pdf
python -B verify.py pdf
```

Keep the distributed paper.pdf unchanged for integrity checks. Without an output argument, build.py writes paper.pdf. The PDF verification mode checks the distribution, checks both PDFs and compares the distributed copy to a fresh build in a temporary directory. Its compiler uses the cache populated by the first build. Use `python -B build.py --cached --output rebuilt.pdf` for a separate offline build once all TeX dependencies are present.

## Official style

The file jmlr2e.sty is a separate upstream dependency. [View its source](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) or [download the pinned file](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) beside paper.tex. Its SHA-256 is `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`. Preserve the original bytes, including LF endings and all notices. The [fetch script](get_style.py) downloads the file only if absent and verifies that digest. The style is excluded from the archive and the project's licenses. The [helper license](STYLE-LICENSE) covers the local template code, including the starter, compiler wrapper and PDF checker.

## Interpreting the checks

The wrapper sets a default SOURCE_DATE_EPOCH of 1797984000 for a stable PDF date. That value has no publication meaning. Builds can vary with the engine or TeX bundle. Resolve any compilation diagnostics and inspect the pages visually. With the tested engine the official proof environment reports two underfull horizontal boxes at the ends of the proofs in Sections 6 and 9. Both closing squares are visible in the release. The checker tests page geometry, page numbers, embedded fonts and author metadata. Mathematical validity and the scope of the Lean results require separate checks. See [the repository overview](README.md#lean-proofs).
