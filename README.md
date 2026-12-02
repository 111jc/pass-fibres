# 单次过手减法博弈的指数级原像

复现包 v1.0.0 已在 Zenodo 归档，版本 DOI 为 `10.5281/zenodo.24741923`。[Zenodo 归档](https://doi.org/10.5281/zenodo.24741923) · [GitHub Release](https://github.com/111jc/pass-fibres/releases/tag/v1.0.0)

[中文阅读稿](paper/zh.pdf) · [英文阅读稿](paper/en.pdf) · [本次运行日志](review/run.log)

刻画所有产生同一过手可用态序列的有限步长集，并构造具有 2^m 种不同普通态序列的族。

## 复核结果与发表范围

1,671 个安全全定义声明重放。区间证书与归档输出一致，独立有限枚举的 JSON 逐项吻合。

此处过手限于至少有一次合法取子的局面。逆问题针对整条过手态序列，普通态仍能区分各个原像。与回文前缀稿的研究问题不同。

仓库引用条目沿用稿内姓名梁家聪（Jiacong Liang），版本状态为作者审阅稿。[引用条目](CITATION.cff)

## 代码、原稿与证据

[形式化入口](source/Fibres.lean) · [区间证书核验](source/interval_certificate.py) · [模型与数据说明](source/README.txt)

`source/` 保存核验时所用的原版工程和原稿相对路径。`paper/` 给出本次整理的阅读稿，原稿版本或本地校订号为 1.0。[文件摘要](FILES.sha256)

## 复现

需要Lean 4.19.0、Lake、Python 3.10+。在整理总库根目录运行以下命令。脚本在临时目录中从源码构建，逐项核对 SHA-256 与原包清单，输出写到 `verification-run/`。

```sh
python research/verify.py pass-fibres
```

单项导出包根目录的对应命令为 `python verify.py`。可用 `--lean-bin` 指定 Lean 与 Lake 的 bin 目录。[本项复核命令](checks.json)

## 引用与许可

作者为梁家聪（Jiacong Liang）。代码及 Lean 证明采用 MIT，论文和自制图表采用 CC BY 4.0，第三方材料沿用原许可。[引用信息](CITATION.cff) · [许可适用范围与全文](LICENSE)
