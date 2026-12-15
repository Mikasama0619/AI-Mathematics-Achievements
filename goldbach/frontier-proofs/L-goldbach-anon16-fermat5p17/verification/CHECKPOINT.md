# Goldbach 5p17 — 本地未完成研究
题号 L-goldbach-anon16-fermat5p17。原始任务：排除任意非零互素带符号整数 x^5+y^5=z^17。
基线 f3ac09af5d4b085740359ff705d0375d56a228c9，分支 proof/anon16-fermat5p17，Lean 4.36.0 与 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。
不报备、不上传、不推送。所有审计在已落地局部模块运行，绝不把归约称作整题完成。
来源：Goldbach 主仓 Anon16Fermat5p11、Dahmen–Siksek 第 3 节、Stoll 第 8 节。

## fe9c311a8569369ca4aed985bde89f41965015ed 2026-12-15 04:40:38 +08

Transfer.lean 严格编译通过。已证分解、互素根、未分歧和分歧曲线映射；整题仍需独立的 Cprime17Affine 与 NoRamified。

Complete transitive 5p17 axiom audit: 1 modules, 33 declarations and 27 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  3),
 (#[`propext], 5),
 (#[`propext, `Classical.choice, `Quot.sound], 25)]
280 lean/Conjectures/Goldbach/Anon16Fermat5p17/Transfer.lean

## b56a6a8219e69432df6ab5f0f8a693a0dbe14529 2026-12-15 04:42:46 +08

Sel008–071 的首批十模块通过严格验证。给出次数、判别式上界、Minkowski 阈值及除 5 外支撑引理，未证明实际类数。

Complete transitive 5p17 axiom audit: 11 modules, 126 declarations and 100 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  7),
 (#[`propext], 5),
 (#[`propext, `Classical.choice, `Quot.sound], 114)]
 1177 total

## 81d0267716adffbbc4ecf6e423d8f0222f1e7f39 2026-12-15 04:47:45 +08

带符号方程 5 整除时的整系数见证、黄金域范数工具均过审；余下有限扭曲排除与实子域下降未闭合。

Complete transitive 5p17 axiom audit: 13 modules, 195 declarations and 159 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  39),
 (#[`propext], 21),
 (#[`propext, `Classical.choice, `Quot.sound], 133),
 (#[], 2)]
 1513 total

## 58eba0b9285f2e3f4c0f036db1fefa536da4d4ef 2026-12-15 04:49:09 +08

编译及审计通过：BArithmetic, BGolden, BField, Sel002, Crt025, BOctave, Crt079, Crt084, Crt089。仅为局部证明，仍缺全局类群证书和余下分支。

Complete transitive 5p17 axiom audit: 20 modules, 300 declarations and 248 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  59),
 (#[`propext], 36),
 (#[`propext, `Classical.choice, `Quot.sound], 200),
 (#[], 5)]
 2263 total

## e038bd06e6538447c6446f5fe4a957cb79c11bd1 2026-12-15 04:52:27 +08

编译及审计通过：Sel011, BRam, BReal, SelNRaw, NGroup13, BClass, BTests, Crt090, Crt099。仅为局部证明，仍缺全局类群证书和余下分支。

Complete transitive 5p17 axiom audit: 29 modules, 617 declarations and 438 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  67),
 (#[`propext], 62),
 (#[`propext, `Classical.choice, `Quot.sound], 390),
 (#[], 98)]
  4842 total

## 6a5d2b41733c7cff22a7c356b4fd3772896a76d3 2026-12-15 04:54:00 +08

编译及审计通过：BTwist, BDigits, BLucas, BFactors, BFive, BBucket, BUnits, BPrimary, BHeight。仅为局部证明，仍缺全局类群证书和余下分支。

Complete transitive 5p17 axiom audit: 38 modules, 758 declarations and 560 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  94),
 (#[`propext], 95),
 (#[`propext, `Classical.choice, `Quot.sound], 470),
 (#[], 99)]
38 files, 5804 lines; norm groups 1 / 27

## 361ec261a99f33eed9e594f6aa2ac449b15e97f0 2026-12-15 04:58:52 +08

编译及审计通过：BPair, BStep, BConclusion, Sel031, Sel030, Sel043, Sel054, Sel044, Sel001。仅为局部证明，仍缺全局类群证书和余下分支。

Complete transitive 5p17 axiom audit: 47 modules, 936 declarations and 722 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  135),
 (#[`propext], 118),
 (#[`propext, `Classical.choice, `Quot.sound], 555),
 (#[], 128)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
47 files, 6755 lines; norm groups 1 / 27

## 189db399aa24b7c40f53ccaf237724302906ac08 2026-12-15 05:03:47 +08

编译及审计通过：Sel003, ZimFour, Sel004, Sel005, Sel006, Sel007, Sel024, Sel026, Sel027。仅为局部证明，仍缺全局类群证书和余下分支。

Complete transitive 5p17 axiom audit: 56 modules, 1295 declarations and 1005 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  142),
 (#[`propext], 179),
 (#[`propext, `Classical.choice, `Quot.sound], 839),
 (#[], 135)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
56 files, 9198 lines; norm groups 1 / 27

## 7557e9bf079bfde0f21ce2e1f0aae7f7a730fa1d 2026-12-15 05:05:16 +08

编译及审计通过：ZimOne, ZimContour, ZimGrowth, ZimLeaves, ZimPositive, ZimFive, Sel040, Sel041, Sel042。仅为局部证明，仍缺全局类群证书和余下分支。

Complete transitive 5p17 axiom audit: 65 modules, 1634 declarations and 1310 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  147),
 (#[`propext], 243),
 (#[`propext, `Classical.choice, `Quot.sound], 1109),
 (#[], 135)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
65 files, 13017 lines; norm groups 1 / 27

## 5ef9d9f8a7afcbd6e7eb3dadb1a9a9cef44b69bd 2026-12-15 05:05:50 +08

编译及审计通过：Sel052, Sel053, SelWord。仅为局部证明，仍缺全局类群证书和余下分支。

Complete transitive 5p17 axiom audit: 68 modules, 1694 declarations and 1359 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  152),
 (#[`propext], 244),
 (#[`propext, `Classical.choice, `Quot.sound], 1162),
 (#[], 136)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
68 files, 13414 lines; norm groups 1 / 27

## 9342842b963ca8621f20706f6a9d1ec2fca79bda 2026-12-15 05:10:30 +08

严格编译、静态守卫及公理审计：Sel107, Sel117, Sel118, ZimTwo, NGroup00。分歧支已证；纯十七次域证书已有 2/27 组，主结论尚未闭合。

Complete transitive 5p17 axiom audit: 73 modules, 2577 declarations and 2075 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  162),
 (#[`propext], 320),
 (#[`propext, `Classical.choice, `Quot.sound], 1896),
 (#[], 199)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
73 files, 21319 lines; norm groups 2 / 27

## 93a66e93abfd2642b052721b40c2edfa31c75615 2026-12-15 05:14:30 +08

严格编译、静态守卫及公理审计：ZimThree, NGroup01。分歧支已证；纯十七次域证书已有 3/27 组，主结论尚未闭合。

Complete transitive 5p17 axiom audit: 75 modules, 2878 declarations and 2304 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  162),
 (#[`propext], 336),
 (#[`propext, `Classical.choice, `Quot.sound], 2121),
 (#[], 259)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
75 files, 24860 lines; norm groups 3 / 27

## bb25394b543e5da294e75929723fb360abb74c95 2026-12-15 05:16:38 +08

严格编译、静态守卫及公理审计：ZimSix, NGroup02。分歧支已证；纯十七次域证书已有 4/27 组，主结论尚未闭合。

Complete transitive 5p17 axiom audit: 77 modules, 3122 declarations and 2481 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  162),
 (#[`propext], 345),
 (#[`propext, `Classical.choice, `Quot.sound], 2298),
 (#[], 317)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
77 files, 27606 lines; norm groups 4 / 27

## a923fc3d1a224cb3d20969b7a1fdbcdde2e8c4c3 2026-12-15 05:18:52 +08

严格编译、静态守卫及公理审计：ZimSeven, NGroup03。分歧支已证；纯十七次域证书已有 5/27 组，主结论尚未闭合。

Complete transitive 5p17 axiom audit: 79 modules, 3302 declarations and 2604 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  163),
 (#[`propext], 345),
 (#[`propext, `Classical.choice, `Quot.sound], 2420),
 (#[], 374)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
79 files, 29376 lines; norm groups 5 / 27

## f0dc54d45d2d410548de6de4cc5a587c9f9b6f42 2026-12-15 05:22:38 +08

严格编译、静态守卫及公理审计：NGroup04, NGroup05。分歧支已证；纯十七次域证书已有 7/27 组，主结论尚未闭合。

Complete transitive 5p17 axiom audit: 81 modules, 3644 declarations and 2832 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  163),
 (#[`propext], 345),
 (#[`propext, `Classical.choice, `Quot.sound], 2648),
 (#[], 488)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
81 files, 32686 lines; norm groups 7 / 27

## e94311d288cdc341c15b69515b9f950d5c431e33 2026-12-15 05:25:50 +08

严格编译、静态守卫及公理审计：NGroup06, NGroup07。分歧支已证；纯十七次域证书已有 9/27 组，主结论尚未闭合。

Complete transitive 5p17 axiom audit: 83 modules, 3977 declarations and 3054 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  163),
 (#[`propext], 345),
 (#[`propext, `Classical.choice, `Quot.sound], 2870),
 (#[], 599)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
83 files, 35945 lines; norm groups 9 / 27

## 7aea9f817824a043606d82d43c8eece3a81c5648 2026-12-15 05:29:07 +08

严格编译、静态守卫及公理审计：NGroup08, NGroup09。分歧支已证；纯十七次域证书已有 11/27 组，主结论尚未闭合。

Complete transitive 5p17 axiom audit: 85 modules, 4304 declarations and 3272 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  163),
 (#[`propext], 345),
 (#[`propext, `Classical.choice, `Quot.sound], 3088),
 (#[], 708)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
85 files, 39113 lines; norm groups 11 / 27

## 165fc19922e53363b73be5ab95bbfebca8b37124 2026-12-15 05:32:26 +08

严格编译、静态守卫及公理审计：NGroup10, NGroup11。分歧支已证；纯十七次域证书已有 13/27 组，主结论尚未闭合。

Complete transitive 5p17 axiom audit: 87 modules, 4631 declarations and 3490 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  163),
 (#[`propext], 345),
 (#[`propext, `Classical.choice, `Quot.sound], 3306),
 (#[], 817)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
87 files, 42250 lines; norm groups 13 / 27

## b88cff10c03917e7c3737652b18cba2c639d67f5 2026-12-15 05:35:48 +08

严格编译、静态守卫及公理审计：NGroup12, NGroup14。分歧支已证；纯十七次域证书已有 15/27 组，主结论尚未闭合。

Complete transitive 5p17 axiom audit: 89 modules, 4961 declarations and 3710 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  163),
 (#[`propext], 345),
 (#[`propext, `Classical.choice, `Quot.sound], 3526),
 (#[], 927)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
89 files, 45337 lines; norm groups 15 / 27

## 7730f5486fe2d7822eb5ad817a34e6551242df18 2026-12-15 05:39:04 +08

严格编译、静态守卫及公理审计：NGroup15, NGroup16。分歧支已证；纯十七次域证书已有 17/27 组，主结论尚未闭合。

Complete transitive 5p17 axiom audit: 91 modules, 5285 declarations and 3926 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  163),
 (#[`propext], 345),
 (#[`propext, `Classical.choice, `Quot.sound], 3742),
 (#[], 1035)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
91 files, 48484 lines; norm groups 17 / 27

## fbe5e9d77a1392e30d1e1d132f5ceda80850e989 2026-12-15 05:42:08 +08

严格编译、静态守卫及公理审计：NGroup17, NGroup18。分歧支已证；纯十七次域证书已有 19/27 组，主结论尚未闭合。

Complete transitive 5p17 axiom audit: 93 modules, 5606 declarations and 4140 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  163),
 (#[`propext], 345),
 (#[`propext, `Classical.choice, `Quot.sound], 3956),
 (#[], 1142)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
93 files, 51628 lines; norm groups 19 / 27

## d68ea3a072395beb3438487a9dc951366876ddfb 2026-12-15 05:45:31 +08

严格编译、静态守卫及公理审计：NGroup19, NGroup20。分歧支已证；纯十七次域证书已有 21/27 组，主结论尚未闭合。

Complete transitive 5p17 axiom audit: 95 modules, 5930 declarations and 4356 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  163),
 (#[`propext], 345),
 (#[`propext, `Classical.choice, `Quot.sound], 4172),
 (#[], 1250)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
95 files, 54700 lines; norm groups 21 / 27

## a84405b8ba4bab3a0ef0ec4df66ba59f20616b7f 2026-12-15 05:48:52 +08

严格编译、静态守卫及公理审计：NGroup21, NGroup22。分歧支已证；纯十七次域证书已有 23/27 组，主结论尚未闭合。

Complete transitive 5p17 axiom audit: 97 modules, 6257 declarations and 4574 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  163),
 (#[`propext], 345),
 (#[`propext, `Classical.choice, `Quot.sound], 4390),
 (#[], 1359)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
97 files, 57823 lines; norm groups 23 / 27

## 818a5c672bbbc8c7fc4c024e7226dc5df92922d1 2026-12-15 05:52:16 +08

严格编译、静态守卫及公理审计：NGroup23, NGroup24。分歧支已证；纯十七次域证书已有 25/27 组，主结论尚未闭合。

Complete transitive 5p17 axiom audit: 99 modules, 6575 declarations and 4786 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  163),
 (#[`propext], 345),
 (#[`propext, `Classical.choice, `Quot.sound], 4602),
 (#[], 1465)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
99 files, 60941 lines; norm groups 25 / 27

## 0d724a2d7de6bf1475729047b99f1fb3675bf97c 2026-12-15 05:54:47 +08

严格编译、静态守卫及公理审计：NGroup25, NGroup26。分歧支已证；纯十七次域证书已有 27/27 组，主结论尚未闭合。

Complete transitive 5p17 axiom audit: 101 modules, 6818 declarations and 4948 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  163),
 (#[`propext], 345),
 (#[`propext, `Classical.choice, `Quot.sound], 4764),
 (#[], 1546)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
101 files, 63300 lines; norm groups 27 / 27

## 1bec5a3a6943b5f8974af90487ef1590f7238132 2026-12-15 05:55:15 +08

严格编译、静态守卫及公理审计：NJoin, Sel062, Sel070, Sel119。已证有理点分类及分歧支，待冻结入口与最终审计。

Complete transitive 5p17 axiom audit: 105 modules, 6922 declarations and 5052 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  163),
 (#[`propext], 345),
 (#[`propext, `Classical.choice, `Quot.sound], 4868),
 (#[], 1546)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
'F517Half.COverlap.c17' depends on axioms: [propext, Classical.choice, Quot.sound]
105 files, 63723 lines; norm groups 27 / 27

## 056e2d6b9bca2e239ad1fa4831ca39f9a462d73d 2026-12-15 05:55:35 +08

冻结命题完成：5 整除 z 用实圆分域下降排除；另一分支由 17 次纯域类数和二进制折半排除。入口与全传递公理审计已通过。尚无平台裁决。

Complete transitive 5p17 axiom audit: 106 modules, 6923 declarations and 5053 theorem constants. Counts by axiom set: [(#[`propext,
    `Quot.sound],
  163),
 (#[`propext], 345),
 (#[`propext, `Classical.choice, `Quot.sound], 4869),
 (#[], 1546)]
'F517Real.noRamified' depends on axioms: [propext, Classical.choice, Quot.sound]
'F517Half.COverlap.c17' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.Anon16Fermat5p17' depends on axioms: [propext, Classical.choice, Quot.sound]
106 files, 63749 lines; norm groups 27 / 27
