# Licensing

The repository is MIT-licensed (`LICENSE` at the root). Code adapted
from another development brings that development's license obligations
with it. These rules keep the obligations visible in the tree, and the
script checks the header lines and the notice files.

**Every file header ends with a `License:` line** naming a license on
the allow-list in `scripts/check_standards.sh`. On 2026-10-18 the list
holds only `MIT`. A file adapted from another MIT development says so and names
where the notice is kept: `License: MIT; adapted from LogRel-Coq, notice
in docs/sources/licenses/LogRel-Coq.txt`.

**Upstream notices are kept verbatim** in `docs/sources/licenses/`, one
file per source, with the URL, commit and retrieval date at the top.
The root `NOTICE` lists them.

**Following is not adapting.** A file that proves a textbook result in
its own words, or follows a paper's proof idea, cites it in `Source:`
and needs no notice. A file that copies or translates code needs the
license gate.

**The license gate.** Before the first file adapted from a new source
is written, the ledger records that the source passed these steps:

1. The license is identified and read at its URL; its text is saved in
   `docs/sources/licenses/`.
2. It permits derivative work.
3. Its obligations are listed and met.
4. It is added to the table below, and to the script's allow-list if
   its name is new.

## Sources and their treatment

| Source | License | Treatment |
| --- | --- | --- |
| LogRel-Coq | MIT | Adapted for D1 (`MLTT/`), from commit `9ca549d`; passed the gate on 2026-10-18 |
| McTT | MIT | Candidate for D1 to D3; not yet adapted |
| `graded-type-theory` (Agda) | MIT | Reference for D3 and the graded systems; Agda, so followed rather than adapted |
| MetaRocq | MIT | Reference for engineering patterns; not adapted |

The licenses in this table were read from each repository's `LICENSE`
file on 2026-10-18. LogRel-Coq passed the gate that day: its MIT
license permits derivative work, and its one obligation, keeping the
copyright and permission notice with copies, is met by
`docs/sources/licenses/LogRel-Coq.txt`, the root `NOTICE` and each
adapted file's `License:` line. The Autosubst support files it carries
come from Autosubst-OCaml, also MIT.
