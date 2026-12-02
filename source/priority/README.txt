本地时间戳申请

request.tsq 是针对上级目录 SHA256SUMS.txt 原始字节的 RFC 3161 申请。
清单列出了梁家聪署名的中英文 PDF、可编辑论文、形式化证明、复验与检索材料。
申请含一个 SHA-256 摘要及随机 nonce。它在本地生成。独立可信的签发时间须以时间戳
服务签署且核验通过的回执为据。申请文件自身没有签发时间。本版无已签署回执。

在研究包根目录可核对
  openssl dgst -sha256 SHA256SUMS.txt
  openssl ts -query -in priority/request.tsq -text

第二条输出 Message data 中的 32 个字节应与第一条完全相同。校验单个文件时
重新计算文件摘要并与清单相应项比较。压缩包外另有整个 ZIP 的 SHA-256 文件。
时间戳服务见证数据已存在的时间。作者身份和公开发表时间另需本人账户、署名、
公开版本记录等证据。RFC 3161 原文见 https://www.rfc-editor.org/rfc/rfc3161 。

