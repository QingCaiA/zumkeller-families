# Uniform reductions for the even Zumkeller conjecture

[中文研究说明](RESULTS.zh-CN.md) · [Proof map](THEOREMS.md) · [查新与先例](PRIORITY.zh-CN.md) · [Verification](verification/README.md) · [Lean transcript](verification/lean.txt)

Write $Z(n)$ for an equal-sum partition of the positive divisors of $n$ and $H(n)$ for one of the proper positive divisors. The [conjecture attributed to Clark et al.](https://arxiv.org/pdf/0912.0052#page=14) asks if $Z(n)$ implies $H(n)$ for every positive even $n$.

**The full conjecture remains unresolved here.** This repository proves the following partial results in Lean 4. The date of this note is 13 December 2026.

## An infinite exclusion

For any positive multiple $n$ of 70, **any one** of these conditions suffices for $Z(n)\iff H(n)$.

* $2450\nmid n$.
* At most 4625 distinct prime factors of $n$ exceed 5292.
* $n<2450\cdot 5293^{4626}$.

There is no restriction on the exponents. For a counterexample divisible by 140, even $4900\mid n$ is necessary, with at least 9795 distinct prime factors above 12370. See [`safe70`, `obstruction70` and `obstruction140`](ZFamily/Examples.lean#L163). These size bounds apply **only** in the stated divisibility classes.

## One finite test for all bases in a family

Let $Q(a)$ mean that every sum from zero to the sum of the proper divisors can be made using distinct proper divisors. Write $\omega_{>t}(b)$ for the number of distinct prime factors above $t$ and $\omega(b)$ for the total count.

Fix **any** $b>0$. [`checkFamily_correct`](ZFamily/Families.lean#L64) decides the implication on all $abp^k$ with $a$ positive even and $Q(a)$, $p$ prime, $p\nmid ab$, and $k\ge0$. The factors $a,b$ need not be coprime. It only calls the [earlier fixed-base test](https://github.com/QingCaiA/zumkeller-towers/tree/292f68e8caa1d42c0e6a2aecfb0a7aeda193e256) on $ab$ for $a<\omega(b)$ satisfying both

$$19a+6<12\omega(b),\qquad 19\sigma(a)+55<24\big(\omega_{>\sigma(a)+1}(b)+1\big).$$

[`band_family_test`](ZFamily/Families.lean#L79) covers a second class where the subset sums can have gaps. The key step is to absorb small prime powers into a pair of intervals of signed differences and count only the remaining large primes. The Boolean test is a finite mathematical specification. It uses powersets and can be expensive.

## A coefficient form of the full question

For $b>0$ consider odd integers $x_d$ on $d\mid b$ with $\sum d x_d=0$. Let $W(b)$ minimize $\max |x_d|$ and let $T(b,S)$ minimize $|x_b|$ subject to $\max |x_d|\le S$. Empty minima are recorded as zero. Let $A(S)$ be the largest positive even $a$ with $Q(a)$ and $\sigma(a)=S$, or zero if none exists.

[`clark_iff`](ZFamily/Structure.lean#L72) proves the conjecture equivalent to

$$A(S)+T(b,S)\le S$$

for every positive $b$ and odd $S$ with $0<W(b)\le S\le 2W(b)-3$, $19S+55<24\omega(b)$ and all prime divisors of $b$ at least $S+2$. There are still infinitely many possible cofactors. [`threshold_test`](ZFamily/Threshold.lean#L239) also gives a sufficient test using only $b$ for all coprime positive even $Q$-factors.

## Reproduction and credit

Use [Lean 4.19.0](lean-toolchain), Git and Python 3.10+. With a populated package cache, run `lake build ZFamily` and `python verify.py`. [Setup and trust boundary](verification/README.md) include instructions for a fresh checkout, the independent numerical cross-check and the dependency pins.

Research, proof design, formalization, checks and writing by OpenAI Codex at the direction of QingCaiA. No claim of peer review, global priority or first formalization. The [priority report](PRIORITY.zh-CN.md) distinguishes earlier mathematics and code.

New code is under [MIT](LICENSE). The article, explanatory text and reports are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [attribution and dependency licenses](NOTICE.md).
