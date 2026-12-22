# Compatible optimal flags of two binary codes at length 48

The main Lean statement Flag48.two_flags concerns a specific matrix, reproduced in the challenge. Let C be its row space and D its extension by the all-one word. Their generalized Hamming weights in increasing dimension are

* C, of dimension 8, has weights 20, 30, 35, 38, 40, 42, 46, 48.
* D, of dimension 9, has weights 20, 30, 35, 38, 40, 42, 44, 46, 48.

Each hierarchy is attained by a single nested sequence. The two sequences coincide through dimension six and cannot agree at dimension seven. The statement covers every subcode of each prescribed dimension when asserting minimality. It makes no classification claim.

## Proof

Coordinates are positions, including repeated columns. Blank positions are those on which every word in a subcode vanishes. Support size is 48 minus their number. The table starts at rank zero. Entries outside the dimension of the parent do not occur in the two minimization statements.

FlagBase uses character sums for ranks one to four and the five-dimensional fibre bound at rank five. Any subcode of D with a blank position omits the all-one word. FlagCap counts distinct labels by restricting to a complement. In D translation by a functional taking value one on the all-one word gives a disjoint second set. FlagFacts checks the two injective groups of columns and absence of all triple sums of distinct doubled labels. FlagMass uses these facts at rank six. Four labels are possible there. Seven blank positions would force three doubled labels, whose sum gives an additional missing label. FlagChain constructs the two sequences, checks supports of generators and derives ranks from strict growth. Solution combines lower bounds and attainment.

The general affine three-flat bound and translated triples have separate comparison projects. The independent enumeration of all subcodes and the count of 28 extremal affine three-flats for this example are computational checks outside the Lean statement.

## Reproduction

Run `bash reproduce.sh` with Git, elan, bash, Python 3, GNU coreutils and access to the pinned dependencies. The script checks SHA256SUMS, builds and replays the proof modules, checks the comparison target and audits axioms. A deliberately false strengthening of the shared range to seven must fail. Only the independent Challenge has a proof hole. The negative input is outside the build. For external checking use comparator.json with the [fixed workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61). VALIDATION.json describes local checks.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex assisted with proofs, implementation, experiments and drafting. DeepSeek and MiMo were used for earlier exploration and auxiliary checks in the wider project. Project code is MIT licensed. Third-party dependencies retain their respective licenses.

## Reused project material

The definitions, moment and energy arguments and the eight-row example build on this project's [earlier proof](https://github.com/Ranbaixin/three-weight-code-involutions/tree/1e3e96fdd80dfd161d61ff130e292514090de7be). The MIT notice in this tree covers the supplied project files. External dependencies retain their own licenses.
