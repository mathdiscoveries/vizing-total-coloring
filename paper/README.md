# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/checks/auxiliary.py` | Auxiliary-class census and Kempe-distance check (prop:auxcensus). | Sections 3, 4 | not run for this page |
| `paper/checks/census.py` | Exact census of small total colorings (claims thm:census and prop:smallcensus). | Sections 3, 4 | not run for this page |
| `paper/checks/charter_check.py` | Exact total-coloring and fractional checks on nine calibration graphs. | not named in the text | not run for this page; used by `checks/m1_verify.py` |
| `paper/checks/m1_verify.py` | Exact checks of the total-coloring theorems and the small-graph census. | not named in the text | not run for this page; used by `checks/auxiliary.py` |
| `paper/compute.py` | Hermetic computation and verification script. | Sections 3, 4, 7 | 3 s |
| `paper/figures/make_discovery_architecture.py` | Discovery and proof architecture, drawn at print scale (7.10 in x 3.95 in). | not named in the text | 2 s |
| `paper/figures/make_hero_graphic.py` | Page-1 hero banner, drawn at 1:1 print scale (6.42 in x 1.72 in, 300 DPI). | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| For a triple (D, s, p) with s + p = D and 2 <= s <= D, fix the vertex set {0, ..., s + 2p}, the center v_0 = 0 and J = {01, ..., 0s} + {(s+1)(s+2), ..., (s+2p-1)(s+2p)}; a labeled member is a graph H on this vertex set with (H, J) in A_D, and a coloring c has the star fixed if c(0i) = i - 1 for 1 <= i <= s. For each of the ten triples with D <= 5, every edge-maximal labeled member has a proper (D + 1)-edge coloring rainbow on J; there are 702 such graphs up to the symmetries of J and 44647 labeled ones, of which 675 and 44484 have D = 5. Every proper 4-edge coloring of a maximal member at (3, 2, 1) is within 2 single Kempe changes of a rainbow one: of the 76 with the star fixed the distances 0, 1, 2 occur 40, 32 and 4 times (480, 384 and 48 of all 912). With the star fixed, the distances 0, 1, 2 occur 1008, 1752 and 516 times among the 3276 colorings of the 17 labeled maximal members at (4, 3, 1) (196560 colorings without fixing the star), and the distances 0, 1, 2, 3 occur 145824, 258192, 68832 and 240 times among the 473088 colorings of the 71 labeled maximal members at (5, 4, 1). At (4, 2, 2) there are 17 maximal members up to symmetry (138 labeled). For either edge of M taken as x_1 y_1 and every maximal M_1', the peeling of the lemma leaves the vertices of degree 4 independent or joined only by e_2. A matching of H - v_0 that contains x_1 y_1 and not e_2 and covers every vertex of degree 4 in H exists for at least one choice of x_1 y_1 in 14 of the 17, and for both choices in 9. Of the 728 connected graphs on the vertex set {0, ..., 4}, 565 have a peel certificate at q = Delta + 1 | by the program, not in Lean | `paper/checks/auxiliary.py`, not run for this page; `checks/auxiliary.out` is what it printed in an earlier run |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib.

A folder that the paper names is here inside `paper/`: `checks/` is `paper/checks/`.

## Copies with changes

Programs of which more than a comment is changed:

- `checks/charter_check.py`: a copy; its first line, a working name, says what it checks. SHA-256 of the original: `4ed056dc7146c777b3898f04a82497e4088024de19f46c339324acfd6253933d`; of this copy: `2da9c419613100750eda941c3ceed95f172a2eca7bf864aaebab1ea53e891220`.
- `checks/m1_verify.py`: a copy; its first line, a working name, says what it checks. SHA-256 of the original: `8fcf72469e5afd36f3866c0fcc14c7cbfc2f4447ca4146305b909a3e03bef59c`; of this copy: `d728e2f03509365d41d506401ed86d1512e9dbf13b4a183f12701bb8dcb73841`.

These files belong to the edition 2026-12-27-v8 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `da275a7439bc5fae54dc096fb4382c2cbded738fb5c08610ff6f91438629d5d8`; of this copy: `cae5b8e5c3631d0587cd1a64ff5cde88d9b4edf514534205941297525d478811`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `99210bb19eda647f397f8a888496157dd9628f5eab29af3da62ed9bb75634cc7`; of this copy: `405d2c8df3372c27530be002ee85f3d189843c58673015e06f1fd1b185b24278`.
