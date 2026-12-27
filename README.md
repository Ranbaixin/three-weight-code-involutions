# Length 42 spectra and lifts to length 48

An offline check of the finite data in Xiao Yichen, [*Weight 28 in binary codes of length 42 and lifts to length 48*, aiXiv 2612.10246v3](https://aixiv.online/abs/2612.10246). It reads the public TeX source as plain text. This is a separate implementation for reproducing the tables. The unpublished verifier mentioned in the article is not required.

## Reproduce

Download the [exact v3 source](https://aixiv.online/src/2612.10246v3) as `2612.10246v3.tex` outside this directory. Preserve the bytes, including line endings. Its SHA256 is `ed6061f2b6ad68c291e8e833c952fddf338825c6de60c86653b1aa77134729de`. The [PDF](https://aixiv.online/pdf/2612.10246v3) is useful for reading, but the code needs the TeX file.

From this directory use Python 3.10 or later. The checks use only the standard library. No TeX engine, network access or database is required for either command.

```sh
python3 -IB verify.py ../2612.10246v3.tex
python3 -IB controls.py ../2612.10246v3.tex
```

The first command prints the values in [report.json](report.json). The second compares the entire result and checks ten rejection cases. They include a changed source file, a repeated generator, a zero column, a wrong extension count and omission of a rank-six class. A failed check exits with a nonzero status.

## What is checked

* At length 42 the eight generator matrices in Section 2 supply 30 triples of heavy weight, positive frequency of weight 28 and dimension. Every retained prefix is checked for rank, distance at least 20, the heavy word and its weight-28 layer. The two analytic equality examples at dimensions five and six are reconstructed from their formulas.
* For each length-48 matrix in Section 5, the program checks both doubled column labels, the unique plane of mass six, its quotient, and the 210 translations avoiding zero. It enumerates all words of each translate and checks the weight distribution. The fifteen quotients have different counts of three-dimensional linear subspaces of mass six. In each lift the labels with unique colours affinely span all eight dimensions. As explained in the article these tests give at least 3,150 inequivalent codes under coordinate permutations. They do not classify all lifts.
* For the restricted weight set {20, 24, 28}, the transform in Section 4 gives column multiplicities of length-21 codes. The program checks the inverse identity, then the orbit masses in Section 6. For ranks one through four it splits multiplicities and counts labelled rows by binomial coefficients. At ranks five and six it checks the printed rank-five parents and the transformed projections respectively. For these two steps it enumerates assignments on nonpivot positions and restores the factor from adding old rows. At all ranks it computes stabilizers by extending weight-preserving maps on messages. The report lists rank, class count, extension mass, total mass and deletion-weighted mass, in that order. At rank five, even a parent with zero extensions contributes to rank-five mass.
* The checks use the finite certificates and the arguments in the paper. They do not verify all mathematical deductions, claims of priority or historical matches to other databases. The [heavy-word formalization](https://github.com/Ranbaixin/three-weight-code-involutions/tree/251a294fe87b3eaf2bb4e3abfbe304702c2e404d/results/heavy42) and [distance formalization](https://github.com/Ranbaixin/three-weight-code-involutions/tree/9751004c469015f77bfb67bb945adad39dc65884/results/distance42) have separate scopes. Neither formalization certifies the orbit and lift computation.

## Credit and scope

Ranbaixin maintains this [MIT-licensed software](LICENSE). OpenAI Codex developed and cross-checked the implementation, controls and documentation. The linked paper separately describes its own authorship and AI assistance, including earlier exploratory work with DeepSeek Flash and MiMo in the wider project. The paper and third-party datasets are not distributed with this code, and the software license does not extend to them. This verification code makes no claim of a new mathematical result or independent human review.
