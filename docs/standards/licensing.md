# Licensing

The repository is MIT-licensed (`LICENSE` at the root). Code adapted
from another development brings that development's license obligations
with it. These rules keep the obligations visible in the tree, and the
script checks the header lines and the notice files.

**Every file header ends with a `License:` line** naming a license on
the allow-list in `scripts/check_standards.py`: `MIT`, and from
2026-10-18 `Apache-2.0`. A file adapted from another MIT development
says so and names where the notice is kept: `License: MIT; adapted from
LogRel-Coq, notice in docs/sources/licenses/LogRel-Coq.txt`.

**Upstream notices are kept verbatim** in `docs/sources/licenses/`, one
file per source, with the URL, commit and retrieval date at the top.
The root `NOTICE` lists them.

**Apache-2.0 material stays Apache-2.0, and each file says so.** Dan
Blick approved Apache-2.0 sources on 2026-10-18, on condition that their
use is tracked as this rule says. A file adapted from an Apache-2.0
source is derived work and stays under Apache-2.0. Its header carries
three things, one for each condition of the license's section 4:

- `License: Apache-2.0; adapted from <source>, notice in
  docs/sources/licenses/<Source>.txt`, so the license text reaches
  every recipient (4(a)). The notice file holds the source's license
  verbatim.
- A `Changes:` line saying how the file differs from the upstream
  module, as "prominent notices stating that You changed the files"
  require (4(b)).
- The upstream file's copyright line, copied unchanged, when the
  upstream file has one (4(c)).

When the source ships a `NOTICE` file, its notice file in
`docs/sources/licenses/` keeps that `NOTICE` too, and the root `NOTICE`
repeats its attribution lines (4(d)). The ledger records the license,
the commit, and whether a `NOTICE` exists. The script rejects an
Apache-2.0 header that has no `Changes:` line or that names no existing
notice file. Section 4 lets a derived work carry other terms only while
these conditions are met, so the files are not relicensed as MIT.

**Following is not adapting.** A file that proves a textbook result in
its own words, or follows a paper's proof idea, cites it in `Source:`
and needs no notice. A `Source:` line that cites a theorem, definition
or proof idea from a paper or book names the work's version or edition
and the locator read (section, theorem or page), since arXiv versions
renumber, and books renumber between editions: an arXiv paper by the
version read, as `arXiv 1808.00915v1, §6.2, p. 27`, and a book as
`<Author>, <Title>, <edition> (<year>), Theorem <n>`. Code adapted
from a development keeps its pinned commit in the ledger. A version or
locator not read from the work itself is marked in `Source:` as cited
from memory. Existing headers are not swept: a `Source:` line gains
its version when a later batch edits its file or a review reaches it
(owner request of 2026-10-20). A file that copies or translates code
needs the license gate.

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
| McTT | MIT | Chosen for D3's metatheory by the owner on 2026-10-19, from commit `2643df3`; passes the gate with its first adapted file |
| `graded-type-theory` (Agda) | MIT | Reference for D3 and the graded systems; Agda, so followed rather than adapted |
| MetaRocq | MIT | Reference for engineering patterns; not adapted |

The licenses in this table were read from each repository's `LICENSE`
file on 2026-10-18. LogRel-Coq passed the gate that day: its MIT
license permits derivative work, and its one obligation, keeping the
copyright and permission notice with copies, is met by
`docs/sources/licenses/LogRel-Coq.txt`, the root `NOTICE` and each
adapted file's `License:` line. The Autosubst support files it carries
come from Autosubst-OCaml, also MIT.
