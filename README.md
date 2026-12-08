# Ordered Ramsey numbers of powers of paths are nearly quadratic

**Author:** Linh V. H. Le · [1-Page Proof Overview (PDF)](proof-overview.pdf) · [Full Note (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

We prove that for every fixed $t$ and every $\eps>0$ the ordered Ramsey number of the $t$-th power of the monotone path on $n$ vertices satisfies $R_<(P_n^t,P_n^t)\le C(t,\eps)\,n^{2+\eps}$, and hence $R_<(P_n^t,P_n^t)=n^{2+o(1)}$. This gives a positive answer to Problem 4.1 of Gir\ ao, Janzer and Janzer, Ordered Ramsey numbers of powers of paths, Combinatorica 46 (2026).

## Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.35.0`):

```bash
lake exe cache get
lake build
```

`Challenge.lean` states the problem; `Solution.lean` proves it with zero `sorry` using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).
