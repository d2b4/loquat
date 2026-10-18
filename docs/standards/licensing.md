# Licensing

The repository is MIT (`LICENSE` at the root). Adapted code brings
obligations with it; these rules keep them visible in the tree and
checked by the script.

**Every file header ends with a `License:` line** naming one of the
licenses in the allow-list in `scripts/check_standards.sh`, today only
`MIT`. A file adapted from another MIT development says so and names
where the notice is kept: `License: MIT; adapted from LogRel-Coq, notice
in docs/sources/licenses/LogRel-Coq.txt`.

**Upstream notices are kept verbatim** in `docs/sources/licenses/`, one
file per source, with the URL, commit and retrieval date at the top.
The root `NOTICE` lists them.

**Following is not adapting.** A file that proves a textbook result in
its own words, or follows a paper's proof idea, cites it in `Source:`
and needs no notice. A file that copies or translates code needs the
license gate.

**The license gate,** recorded in the ledger before any adapted file is
written:

1. The license is identified and read at its URL; its text is saved in
   `docs/sources/licenses/`.
2. It permits derivative work.
3. Its obligations are listed and met.
4. It is added to the table below, and to the script's allow-list if
   its name is new.

## Sources and their treatment

| Source | License | Treatment |
| --- | --- | --- |
| LogRel-Coq | MIT | Candidate for D1 and D2; not yet adapted |
| McTT | MIT | Candidate for D1 to D3; not yet adapted |
| `graded-type-theory` (Agda) | MIT | Reference for D3 and the graded systems; Agda, so followed rather than adapted |
| MetaRocq | MIT | Reference for engineering patterns; not adapted |

The licenses in this table were read from each repository's `LICENSE`
file on 2026-10-18; none has passed the gate, because nothing has been
adapted yet.
