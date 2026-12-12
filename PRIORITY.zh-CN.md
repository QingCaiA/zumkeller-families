# 公开先例、差异与查新局限

检索截至北京时间 2026 年 12 月 13 日。以下区分文献中已有的结果、可直接沿用的方法和本项目提出的组合结论。未发现相同陈述只表示本次检索的结果。

## 原问题与已有尝试

* **2008 年 4 月 18 日**。可追溯的归属为 S. Clark、J. Dalzell、J. Holliday、D. Leach、M. Liatti、M. Walsh 在 Illinois State University 的 Mathematical Abundance Conference 所作报告 *Zumkeller Numbers*。依据为 [Bhaskara Rao 与 Peng 第 27 页问题 1 和文献 1](https://arxiv.org/pdf/0912.0052#page=27)。未取得当年的报告原件，无法核实逐字表述或更早的公开日期。
* **2009 年 12 月 1 日**。所核对最早的直接文本为 [预印本](https://arxiv.org/abs/0912.0052) 第 14 页 [Remark 27 与 Conjecture 2](https://arxiv.org/pdf/0912.0052#page=14)。量词覆盖每个正偶数，从全部正因子的等和二分推出删除自身后的等和二分。正式版为 [Peng 与 Bhaskara Rao，JNT 133，2013 年 4 月，1135–1155](https://doi.org/10.1016/j.jnt.2012.09.020)，两版合计一项。本文编号用预印本。
* 原文命题 28、30 处理低丰度及 6 的倍数的一部分，命题 31–36 处理倍增、互素扩张和指数重复。命题 42 与定理 43 处理实用数及其单个新素数幂扩张。命题 47 限制了首个过大素因子之前的指数，命题 48 给出一般反例下界 7,233,498,900。本文不重报这些结论。
* [Jokar，2022 年 7 月 19 日](https://arxiv.org/abs/2207.09053) 的 [猜想 7.8 和命题 7.9](https://arxiv.org/pdf/2207.09053#page=22) 讨论同一命题和近完全数的特例，使用了早先的三倍界。
* [Sergeev，2026 年 12 月 1 日，12 月 4 日更新](https://lemmata.iol.berlin/das-unitary-zumkeller) 明确区分了普通版本和 [Das 的酉因子版本](https://doi.org/10.7546/nntdm.2024.30.2.436-442)。该文反驳了酉因子版本，并将普通版本记作据作者所知仍开放。[A339979 的反例](https://github.com/lefttosolve2/open-math-agents/pull/58444) 又涉及具有相同素因子集合的因子。两项均未给出普通版本的反例。

## 逐项比较

### 因子分块、系数最小值和等价式

[原文定理 12、命题 15 和命题 44](https://arxiv.org/pdf/0912.0052#page=6) 已按素数幂分块并处理带符号差。[OEIS A103977](https://oeis.org/A103977) 研究全体因子的最小差，[A379503](https://oeis.org/A379503) 关注差为一的情形。[Li，2026 年 8 月 14 日](https://arxiv.org/abs/2608.13890) 研究指定差的推广。把互素乘积的各因子块独立赋号本身是这些方法的自然延伸。

本轮同时最小化两种量。一种是零关系中所有奇系数的最大绝对值，另一种是给定全局界后的最大因子那一项的绝对值。它们导出 `counter_window` 的双端窗口、`counter_transfer` 的跨底数转移及 `threshold_test` 的一次充分检验。`clark_iff` 进一步取固定因子和下最大的偶准实用底数，把原命题改写成 $A(S)+T(b,S)\le S$。在检阅的材料中未见这一组极值、候选条件及双向等价式。最小值的存在、单调性、奇偶性及分块本身不单列为优先权主张。

### 实用数、模 6 估计和统一有限判定

[Stewart，1954](https://doi.org/10.2307/2372651) 的实用数理论是基础。[Melfi，1996 年，Lemma 1](https://www.sciencedirect.com/science/article/pii/S0022314X96900128/pdf#page=2) 明载因子不超过 $\sigma(m)+1$ 时的乘法闭包，允许公因子。[Pollack 与 Thompson，2013 年，Lemma 2.1](https://publi.math.unideb.hu/paper/1792/download/#page=5) 讨论实用部分。正偶数上准实用性与实用性的关系见 [原文 Remark 41](https://arxiv.org/pdf/0912.0052#page=19)。`practical_full`、`practical_extend`、`maximal_extension` 及实用部分分解按经典结果或其近推论处理。

[2026 年 12 月 12 日的前作](https://github.com/QingCaiA/zumkeller-towers/tree/292f68e8caa1d42c0e6a2aecfb0a7aeda193e256) 已有固定偶底数的 [进位判定](https://github.com/QingCaiA/zumkeller-towers/blob/292f68e8caa1d42c0e6a2aecfb0a7aeda193e256/ZTower/Checker.lean)、[局部交换下界](https://github.com/QingCaiA/zumkeller-towers/blob/292f68e8caa1d42c0e6a2aecfb0a7aeda193e256/ZTower/Prefix.lean)、[平方估计及最小素因子限制](https://github.com/QingCaiA/zumkeller-towers/blob/292f68e8caa1d42c0e6a2aecfb0a7aeda193e256/ZTower/PrimeLimit.lean)。本轮把旧平方界结合经典吸收得到较弱的 `practical_limit`，另用模 6 的间距控制给出适用于任意正因子分解的立方估计。`practical_limit_cubic` 只数超过 $\sigma(a)+1$ 的不同素数，得到常数 19、55、24。`checkFamily_correct` 允许整个准实用偶底数变化，甚至允许它与固定余因子共享素因子。外层界与余因子的各个指数无关。未见这些过滤条件和全族布尔等价式的同样陈述。

**更强的分析工具已经存在。** [Zelinsky 的 2020 年预印本，2022 年修订](https://arxiv.org/abs/2005.12118) 及 [2023 年版定理 5、7](https://math.colgate.edu/~integers/x13/x13.pdf#page=5) 对达到固定丰度所需的连续素数个数给出渐近式与显式估计。其渐近增长强于本文的线性估计，定理 7 也值得在大素数区间优先比较。它们针对素数乘积的估计可以结合局部结构使用。本文没有比较所有参数下的最优数值，也不声称 4626 或 9795 是现有方法能给出的最大下界。研究贡献的重点是带完整假设的归约、过滤和形式化证明。

### 有缺口的底数与 70 的倍数

[旧项目 FiveSeven](https://github.com/QingCaiA/zumkeller-towers/blob/292f68e8caa1d42c0e6a2aecfb0a7aeda193e256/ZTower/FiveSeven.lean) 已证明 $2\cdot5^i7^j$ 两个子集和缺口、因子和的奇偶性及单一新素数幂的分类。[原文 Fact 17 和 45](https://arxiv.org/pdf/0912.0052#page=21) 更早讨论了 $2450p$ 的具体例子。覆盖区间逐步相接的思路也有实用数理论先例。

本轮在 `Core.extend` 中同时保持全因子与真正因子差区间，`Core.limit` 将其变为任意互素余因子的大素因子计数条件。`band_family_test` 在给定半径比例下容许不同底数和全部新素数幂。`obstruction70` 合并了恰含一个 2 与含更高次 2 的情形。对 140 的倍数，5 和 7 的指数限制与原文命题 47 有直接重叠。对恰含一个 2 的部分，旧项目的奇偶性配合原文互素扩张已能给出部分排除。这里关注的是可带任意多个素数的整体条件，特别是过滤后的素因子数量、大小以及两类拼合。未见相同的统一陈述。由素因子数推得的大小界只作为推论。

## 公开代码与引用链

* [Brockian，2026 年 8 月 3 日](https://github.com/primaryhosting/brockian-mathematics/commit/df367bde4aa9a82aa85568b2a9fc4eb933731406) 的公开变更含全划分的奇偶性、因子和下界及小例子。
* thatnealpatel/proofs 有 [10 月 11 日大素数归约](https://github.com/thatnealpatel/proofs/commit/f3eb00bb06d98f9d8970538cd42ff740370f3961)、[10 月 16 日加强](https://github.com/thatnealpatel/proofs/commit/d2f546dc9fd20553889d33c17ed8cd5509cb0795)、[分块拼接](https://github.com/thatnealpatel/proofs/commit/f8afe88aec7df44212530a773c3d5e6b727f71bd)、[交换判据](https://github.com/thatnealpatel/proofs/commit/cf6cc668e6a1a57de1127c940afc1ee200448068)、[不交集合](https://github.com/thatnealpatel/proofs/commit/6a4cd3ec5b163c32f39fa57b6bc46da6517a1e56)、[重叠集合与 140 的倍数](https://github.com/thatnealpatel/proofs/commit/01a8af610af15830bc25fe7c0e4c0b063cd14a9c) 及 [倍增](https://github.com/thatnealpatel/proofs/commit/b163e71e2dde5bf77cf94ace178ce8c6e61eb12e)。这些 2026 年提交属于在先公开。140 的倍数已有附加丰度条件下的结论，和本文使用不同素因子计数的条件分别比较。部分文件[后来移动](https://github.com/thatnealpatel/proofs/commit/f67b10cb3a27db47551e76c4897a959417f3521c)，仅据公开内容判断相关性。
* 筛读 [Semantic Scholar 对 2013 年论文的引用结果](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/j.jnt.2012.09.020/citations?fields=title,year,externalIds&limit=100) 和 [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.1016/j.jnt.2012.09.020)。OpenAlex 的本次查询受请求频率限制。相关方向还包括 [Mahanta 等，2020 年](https://arxiv.org/abs/2008.11096)、[Somu 等，2023 年](https://arxiv.org/abs/2310.14149) 和 [Behzadipour，2018 年](https://arxiv.org/abs/1812.07233)。区别了普通因子、删除 1、酉因子、图标号和其它分层问题。

## 检索范围和置信边界

证明前检查原命题和前作，证明后再次按具体结果查找。检索覆盖网页、期刊及预印本、[A083207](https://oeis.org/A083207)、[A246198](https://oeis.org/A246198)、代码库、提交差异、议题与拉取请求。查询包括 half-Zumkeller、halfZumkeller、integer-perfect、odd coefficients、signed sums、practical component、quasi-practical、dominant prime、prime power、divisor blocks、subset sum、half-perfect、prime factors、70、140、2450、4900、5301、5292 和 4626 等组合，也试查了中文表述。

引用链以标题初筛并定向核对原文。代码查新包括关键词和关联提交，未全量索引所有文件，未从头复验无关第三方项目。原会议记录、未公开稿件、部分付费或未索引内容都可能造成遗漏。数学结论、证明方法和形式化各有不同的在先记录。本项目不声称全球首创、首次形式化、得到同行评审或已经解决普通偶 Zumkeller 猜想。
