单次过手减法博弈的指数级原像
梁家聪（Jiacong Liang）　研究稿 v1.0　2026 年 12 月 2 日

Liang-pass-fibres-zh.pdf 是中文稿，Liang-pass-fibres-en.pdf 是同一论文的英文稿。
两稿均含模型、四条带编号的定理或推论、证明、已有工作、参考文献和 AI 使用说明。
署名按委托填写。未填写机构、邮箱或 ORCID。CITATION.bib 使用未发表研究稿条目。

主要结果
石子堆容许一个只能在非终止局面使用的共享过手。规定整数 d≥1、0≤e≤d，
取 a=2d+e、b=3d+e。在所有有限正整数步长集中，产生与 {a,b,2b} 完全相同
过手可用态序列的，恰为该三元组与 (a,b) 内任意整数子集的并。普通态序列
记录一组相邻步长区间的占用情况。在 e=1、d=m+1 时，普通态序列恰有 2^m 种。

复核
在本目录执行 python verify.py。需要 Python 3.10 或以上版本，以及与
lean-toolchain 匹配的 Lean 和 Lake。Python 脚本只用标准库。Lean 工程使用
Lean 4.19.0 随附的 Init 和 Std。安装 elan 后可以用 lean-toolchain 选择版本。
Lean 4.19.0 工具链见 https://github.com/leanprover/lean4/releases/tag/v4.19.0

可分别运行
  lake build
  lake env lean -t 0 Fibres.lean
  lake env lean --run Replay.lean
  python interval_certificate.py
  python check.py

Fibres/Game.lean 直接定义合法取子、终止条件及普通态和过手可用态的 mex 递推。
列表 mex 扫描和内核重放程序沿用本地既有工程中的通用实现，并针对本问题调整。
Fibres/Words.lean 中 u=d-e、v=e，故 d=u+v。G、H 是与实际递推分开定义的候选字。
Fibres/PlainCheck.lean 和 PassCheck.lean 对任意参数与任意中间步长选择验证有限窗口。
Fibres/Inverse.lean 以同值区段排除多余步长，再用三个短堆强制三个必选步长。
Fibres/Results.lean 给出相对实际基础博弈的分类、普通态读出、刚性、本原性和精确计数。
exponential_fibre 的索引是 Fin (2^u)，同时证明同一 h、g 的单射及穷尽性。

区间证明的生成器保存于 tools/generate_certificates.py。若要重建四个区间源码，
可运行 python tools/generate_certificates.py NEW_DIRECTORY，然后比对新目录下的
Fibres/Words.lean、PlainCheck.lean、PassCheck.lean 和 Inverse.lean。只需审核和
编译随包 Lean 文件即可验证主定理。生成器用有限样本挑选简短的区间对，Lean 对
挑出的覆盖关系逐一验证全部参数。interval_certificate.py 独立实现端点排序和三组
代表点的精确检验。check.py 另从字面游戏规则出发，枚举小参数和候选规则。

verification.txt 是从干净源码目录运行验证器的输出。independent-checks.json 是
有限枚举明细。interval-check.txt 是符号区间检验的摘要。SHA256SUMS.txt 用于
校验交付物的具体字节。查新与优先权.txt 记录检索范围、相近工作和署名存证方式，
literature-index.json 保留此次索引检索所用链接、返回条目或接口错误。

排版
两个入口分别为 paper-zh.tex 和 paper-en.tex，共用 layout.tex、tables.tex 和
references.tex。用 XeLaTeX 连续运行两次，或者运行 tectonic -X compile paper-en.tex
和 tectonic -X compile paper-zh.tex。中文字体首选宋体，备选 TeX Live 的 Fandol。
不同字体环境可能改变换行。两份交付 PDF 已用 Poppler 渲染并逐页检查。
