# Union-closed families of density at least one sixteenth

Shrish Premkrishna · December 22, 2026

[Paper (PDF)](paper/sixteenth.pdf) · [TeX source](paper/sixteenth.tex) · [Checker](checks/check.py) · [Certificates](checks/certificates) · [Lean](lean/README.md)

**Theorem.** Let a nonempty finite union-closed family have every point in at most half of its sets, and at least $2^n/16$ sets, where $n$ counts the points up to repetition and without unused ones. Then it consists of all unions of some disjoint nonempty blocks. At density exactly $1/16$ these are the block families in which the points outnumber the blocks by four.

So Frankl's union-closed conjecture holds at density at least $1/16$. The method is that of [richcfno1](https://github.com/richcfno1/formal-math-studies/tree/1380a1a24219bd3ab957440bea20a5d80328a0fe/studies/union-closed-cube-density), who proved density $1/10$ in Lean, with [Long's](https://hexagonmath.org/2612.01185v1) bounds for the cube profile.

## Checking

Python 3.10 or later, standard library only.

```sh
make check        # the computer part of the proof, about a second
make -j5 tests    # finite tests of the lemmas, not part of the proof
make pdf          # rebuild the paper (TeX Live, latexmk)
```

For the Lean proof, in the folder `lean`:

```sh
lake exe cache get && lake build --log-level=error && lake env lean Sixteenth/Audit.lean
```

It ends by printing the statements and the axioms. See the [guide to the Lean files](lean/README.md).

`check.py` reads the prices, slopes and intercepts of all 105 leaves from `checks/certificates` and tests each inequality of Section 4 in rational arithmetic. It computes none of them itself, so nothing depends on how they were found. It then checks the arithmetic of Sections 7 and 8.

Each certificate is a list of intervals for $\lambda$, with ends in units of 1/128 and one tree per interval.

- An inner node `{"split": [j, k], "below": …, "above": …}` compares $R_j$ with breakpoint number $k$, counted from zero in increasing order.
- A leaf lists $t$, $g$, $h$, $\sigma$ (`slope`) and $\tau$ (`intercept`) as integers in units of $10^{-8}$, starting at index 1.

`tests.py` recomputes the lemmas from their definitions on small families and confirms that damaged certificates are rejected.

## Status

The theorem and both corollaries are [proved in Lean](lean/README.md), certificates included, with only the standard axioms. The paper gives the same proof in writing. AI systems produced both, and AI reviewers read the paper. No human mathematician has checked it. The bound for the main case is $17983/288000$, about $6\cdot10^{-5}$ below $1/16$, so every constant matters.

## License

The paper (PDF and LaTeX source) is under [CC BY 4.0](LICENSE-PAPER.txt). The programs and certificates in `checks` and the Lean files in `lean` are under the [MIT license](lean/LICENSE).
