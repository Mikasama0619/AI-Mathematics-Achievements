L-goldbach-anon16-fermat5p17
本地完整证明与审计，平台裁决不由本包证明。
已无条件核证 5 整除 z 的分支。已无条件核证曲线分类。纯域范数证书已核编 27/27 组。
进度与公理审计记录请见 verification/CHECKPOINT.md、verification/audit.log。
冻结题面：verification/frozen.statement（不含末尾换行），来自官方任务详情。
SHA-256 2a0ea4d0f2c6fa7234a46a6dcc281d7971d12470ccff596384f41c3d0ce94fd8
基线：https://github.com/CGandGameEngineLearner/goldbach-proofs.git
f3ac09af5d4b085740359ff705d0375d56a228c9
最新本地提交：056e2d6b9bca2e239ad1fa4831ca39f9a462d73d
在包含该基线的独立仓库内，解压本包后可使用以下命令恢复。
git fetch /path/to/proof.bundle HEAD:refs/heads/proof/anon16-fermat5p17
git switch proof/anon16-fermat5p17
或者将包内 lean/ 保持目录原样合并到该基线。
使用仓库固定的 Lean 4.36.0 与 Mathlib；不要运行 lake update。
cd lean
lake env lean --version
按 verification/order.txt 的依赖顺序编译各文件，复用已有 .olean；单文件检查示例：
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 Conjectures/Goldbach/Anon16Fermat5p17/Transfer.lean
手工逐模块复现时须加 -o .lake/build/lib/lean/对应路径.olean 并预建输出目录。
每份源文件的 SHA-256 在 verification/guard.json；公理审计脚本不属于证明，仅用于本地核查，执行须先生成各模块的 .olean。
