# Robust learning of permutation compositions from partial endpoints

A device executes three reversible commands. You see only the start and the result, and you can try each string on at most half the states. If someone swaps two answers, can you still learn to execute longer strings you never tried?

[The paper](paper.pdf) gives a balanced query design, a polynomial-time recovery proof and matching label bounds up to constants. Existing synchronization algorithms take relations between objects as input. Here the data are partial answers. We design questions that expose the correspondences and limit the damage one edit can cause. The Gram relaxation is [Lindsey and Shi, Eq. 2.3](https://arxiv.org/pdf/2506.20191). [Li, Shi and Lerman](https://arxiv.org/pdf/2203.16505) give local conditions for identifying corrupted edges. Our guarantee allows an entire action to be corrupted. [Sargsyan's operator certificate](https://openreview.net/forum?id=UXne8kTqvm) takes local operators as input. Section 16 discusses the differences. For a related use of exact assignment updates on noisy pairwise matches, see [Omati and Amini](https://neurips.cc/virtual/2026/poster/153163). Our refit operates on the reported endpoints.

## Scope

There are m unknown permutations of q states in each of three fixed roles. For each device fixed before sampling, with high probability over the queries, the result tolerates **all** replacements of an ε fraction of the endpoints. For t independent uniform unseen triples and a uniform start the error is at most a constant times t(ε + δ), capped at one. The constants can be large. Hidden names are identifiable only up to two common permutations.

For growing m and even q, δ tending to zero, log(1/δ) = o(m) and a constant upper bound on each action's label load relative to the mean, the order of the required nonadaptive label count is

    mq min{log(1/δ), log(mq), q log q}.

The converse uses clean single-triple prediction, even when the first two stages are revealed after scheduling. It concerns worst-case devices and a nonempty uniform test complement. Two rounds of mask selection suffice with order mq labels and error O(tε). The constructions have exact balance by labels and strings. The tiny experiments do not reach the sufficient sizes. Neither a practical adaptive advantage on every device nor a sharp leading constant follows.

With 960 labels and five within-batch swaps, eight new seeds gave 98.65% six-step accuracy with recovered class constraints. Random balanced questions with simple local constraints reached 98.30%. A compiled rule selected by training agreement reached 98.16%. It was perfect and beat the recovered model on seven seeds. Its 85.31% on [seed 19204](follow.jsonl) reversed the mean ranking. Against random one-round training, the recovered model fixed 171 wrong answers and spoiled 135 correct ones in 10,240 paired tests. At 1,920 labels a plain model was already close to perfect. With one overwrite per command it reached 100% while forced permutation compilation fell to 52.71%. A character recurrence with completed batches reached 41.88% at six actions, declining to 14.45% at twelve. General language reasoning remains untested.

## Reproduction

Download [the release archive](https://github.com/Myles-Li/robust-permutation-composition/releases/tag/v1.0.0) or clone the repository. The archive includes the paper, partial proofs, code, machine-readable results and file hashes.

Use CPython 3.13.7, NumPy 2.3.2 and SciPy 1.16.2 for the recorded numerical runs. The scripts set common numerical thread limits before importing NumPy. Run sequentially in the unpacked directory, allowing temporary outputs. No external data, accelerator or network is needed. Preserve raw file bytes for checksums.

```sh
python -B verify.py files
python -B verify.py quick
python -B report.py
python -B follow.py
python -B verify.py all
```

- `files` uses the standard library. SHA256SUMS covers all other distribution files. This verifies integrity against a local manifest, without authenticating provenance.
- `quick` also checks stored results, independently exercises pairing and damage bounds, tests coded masks, and regenerates [finite certificates](cert.csv). Columns are seed, case, supplied budget, fitted residual, grid numerator, certified single-triple upper bound and enumerated error. Divide the numerator by dr. Cut enumeration is exponential and limited to small m.
- To check a proposed fit, call `cert.certificate(T,w,v,y,edges,r,B)` with the schedule returned by `design.plan` as `(w,v),edges,r`. Use three m-by-q permutation tables in T, zero-based indices, a boolean mask v and a matching integer y with −1 at missing starts. Supply a valid upper bound B on the number of edited labels. The routine checks the schedule and input formats, but cannot verify the claimed budget or the true device's reversibility. It returns the mismatch count F, grid numerator and raw rational bound U. For t blocks use min(1, tU).
- The reporting scripts summarize fixed runs. [Main records](results.jsonl) use counts out of 1,280. The binary mask packs correct six-step answers in row order, most significant bit first. Failure tuples give two triples, start, truth and prediction. A prediction of −1 means abstention. Gains and harms compare to plain training for that design and seed. Pairs count incorrect and total unordered identifications across both sides. A null pair field indicates an unavailable reversible reference. Zero assertions give no precision estimate. Label edits count wrong-to-right and right-to-wrong changes on observed rows. Extra rows count teacher labels consumed, including replacements. Bytes count returned arrays, excluding transient workspace.
- `all` includes quick checks, runs [exhaustive tests](stress.py) on two binary designs and 3,240 single-action transpositions, and regenerates both panels plus the [post hoc witness test](witness.jsonl). It compares fixed-work fields including answer masks, excluding times and deadline fields. Allow several minutes. Floating point eigenspaces, assignment ties and trained decisions can vary across numerical stacks. A mismatch fails the check. Timed checkpoints are machine-specific.
- The numerical solver uses 36 splitting iterations and block polar projection, or spectral alignment. It does not certify SDP optimality. Section 10 gives a separate check. The paper specifies the large-regime decoder and graph test. [design.py](design.py) implements the small experiments with a flow check for matchings and no spectral rejection. [check.py](check.py) includes a separate generator for coded right pairs. It does not run an asymptotic SDP.
- See [the protocol](PROTOCOL.md), [follow-up design](FOLLOWUP.md), [training](learn.py), [evaluation](bench.py) and [certificate](cert.py). The implementation lock in the protocol specifies augmentation on missing starts of training triples. This supersedes the earlier mention of new triples. The first execution hit a two-second guard on the final seed at step 95. That seed was run again. Replay keeps fixed work and flags overruns separately.

## Lean proofs

*I need someone to Lean on*

[Core.lean](Core.lean) proves `Endpoint.deterministic`, the conditional implication from a scalar gap, row geometry, vote counts, objective comparison and balanced calibration to the complete t-block error count. Divide the total by q times the size of the test alphabet raised to t. Truth coordinates are for analysis only. `Side.bound`, `align`, `vectorGap`, `voteEnergy`, `exposure`, `calibrate` and `longRisk` give intermediate statements. `multiCut` and `certifiedRate` handle binary-to-multicolor conversion and the final algebra of the certificate. Other declarations include role and unseen-input obstructions. [Axiom output](axioms.txt) covers 26 declarations.

Use Lean 4.36.0 and a built Mathlib checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In a POSIX shell with Lean on PATH and LEAN_PATH set for that build, run

```sh
LEAN_NUM_THREADS=1 lean -j1 --stdin < Core.lean
```

The formal proof uses the exact cost comparison. Graph and mask probabilities, coding, lower-bound distributions, SDP and complexity analysis, derivation of concrete quotas, aggregation of all individual edit witnesses, implementations and the remaining analytic steps of the certificate are outside that check. The two-round estimate has an algebraic check. Section 12's matrix arguments are on paper.

## Rebuild the paper

The [article source](article.txt) uses line-oriented markup interpreted by [build.py](build.py). With ReportLab 4.4.9, pypdf 6.21.4 and the STIX files from Matplotlib 3.10.6, run `python -B verify.py pdf`. This rebuilds to a temporary file and checks byte identity, blank author metadata and extracted symbols. STIX_DIR can point to Matplotlib's mpl-data/fonts/ttf directory. The deterministic PDF timestamp has no publication meaning.

## Rights and attribution

Version 1.0.0. Cite *Robust Learning of Permutation Compositions from Partial Endpoints*, version 1.0.0, with the [versioned source](https://github.com/Myles-Li/robust-permutation-composition/tree/v1.0.0). Preserve attribution and notices, link the applicable license and identify modifications. Codex assisted with research, proofs, implementation, testing and drafting. This research manuscript has not undergone external peer review.

- Original Python files, Core.lean, .gitattributes and command snippets use the [MIT license](LICENSE). Keep the copyright and permission notice with copies or substantial portions.
- Original article text, PDF content, tables, Markdown prose and synthetic records in CSV, JSONL and axioms.txt use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) to the extent rights exist and can be licensed. Bare facts and hashes carry no additional restrictions.
- Embedded STIX subsets retain their [font notice](STIX-NOTICE.txt). Named tools and dependencies retain their own terms and are distributed separately. Cited works remain with their respective owners. No third-party paper, dataset, model, private handoff or account information is included.
