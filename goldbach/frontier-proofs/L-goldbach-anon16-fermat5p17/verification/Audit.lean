import Lean
import Conjectures.Goldbach.Anon16Fermat5p17
import Conjectures.Goldbach.Anon16Fermat5p17.BArithmetic
import Conjectures.Goldbach.Anon16Fermat5p17.BBucket
import Conjectures.Goldbach.Anon16Fermat5p17.BClass
import Conjectures.Goldbach.Anon16Fermat5p17.BConclusion
import Conjectures.Goldbach.Anon16Fermat5p17.BDigits
import Conjectures.Goldbach.Anon16Fermat5p17.BFactors
import Conjectures.Goldbach.Anon16Fermat5p17.BField
import Conjectures.Goldbach.Anon16Fermat5p17.BFive
import Conjectures.Goldbach.Anon16Fermat5p17.BGolden
import Conjectures.Goldbach.Anon16Fermat5p17.BHeight
import Conjectures.Goldbach.Anon16Fermat5p17.BLucas
import Conjectures.Goldbach.Anon16Fermat5p17.BOctave
import Conjectures.Goldbach.Anon16Fermat5p17.BPair
import Conjectures.Goldbach.Anon16Fermat5p17.BPrimary
import Conjectures.Goldbach.Anon16Fermat5p17.BRam
import Conjectures.Goldbach.Anon16Fermat5p17.BReal
import Conjectures.Goldbach.Anon16Fermat5p17.BStep
import Conjectures.Goldbach.Anon16Fermat5p17.BTests
import Conjectures.Goldbach.Anon16Fermat5p17.BTwist
import Conjectures.Goldbach.Anon16Fermat5p17.BUnits
import Conjectures.Goldbach.Anon16Fermat5p17.Crt025
import Conjectures.Goldbach.Anon16Fermat5p17.Crt079
import Conjectures.Goldbach.Anon16Fermat5p17.Crt084
import Conjectures.Goldbach.Anon16Fermat5p17.Crt089
import Conjectures.Goldbach.Anon16Fermat5p17.Crt090
import Conjectures.Goldbach.Anon16Fermat5p17.Crt099
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup00
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup01
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup02
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup03
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup04
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup05
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup06
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup07
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup08
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup09
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup10
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup11
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup12
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup13
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup14
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup15
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup16
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup17
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup18
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup19
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup20
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup21
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup22
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup23
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup24
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup25
import Conjectures.Goldbach.Anon16Fermat5p17.NGroup26
import Conjectures.Goldbach.Anon16Fermat5p17.NJoin
import Conjectures.Goldbach.Anon16Fermat5p17.Sel001
import Conjectures.Goldbach.Anon16Fermat5p17.Sel002
import Conjectures.Goldbach.Anon16Fermat5p17.Sel003
import Conjectures.Goldbach.Anon16Fermat5p17.Sel004
import Conjectures.Goldbach.Anon16Fermat5p17.Sel005
import Conjectures.Goldbach.Anon16Fermat5p17.Sel006
import Conjectures.Goldbach.Anon16Fermat5p17.Sel007
import Conjectures.Goldbach.Anon16Fermat5p17.Sel008
import Conjectures.Goldbach.Anon16Fermat5p17.Sel009
import Conjectures.Goldbach.Anon16Fermat5p17.Sel010
import Conjectures.Goldbach.Anon16Fermat5p17.Sel011
import Conjectures.Goldbach.Anon16Fermat5p17.Sel012
import Conjectures.Goldbach.Anon16Fermat5p17.Sel024
import Conjectures.Goldbach.Anon16Fermat5p17.Sel026
import Conjectures.Goldbach.Anon16Fermat5p17.Sel027
import Conjectures.Goldbach.Anon16Fermat5p17.Sel028
import Conjectures.Goldbach.Anon16Fermat5p17.Sel029
import Conjectures.Goldbach.Anon16Fermat5p17.Sel030
import Conjectures.Goldbach.Anon16Fermat5p17.Sel031
import Conjectures.Goldbach.Anon16Fermat5p17.Sel033
import Conjectures.Goldbach.Anon16Fermat5p17.Sel040
import Conjectures.Goldbach.Anon16Fermat5p17.Sel041
import Conjectures.Goldbach.Anon16Fermat5p17.Sel042
import Conjectures.Goldbach.Anon16Fermat5p17.Sel043
import Conjectures.Goldbach.Anon16Fermat5p17.Sel044
import Conjectures.Goldbach.Anon16Fermat5p17.Sel052
import Conjectures.Goldbach.Anon16Fermat5p17.Sel053
import Conjectures.Goldbach.Anon16Fermat5p17.Sel054
import Conjectures.Goldbach.Anon16Fermat5p17.Sel055
import Conjectures.Goldbach.Anon16Fermat5p17.Sel062
import Conjectures.Goldbach.Anon16Fermat5p17.Sel063
import Conjectures.Goldbach.Anon16Fermat5p17.Sel070
import Conjectures.Goldbach.Anon16Fermat5p17.Sel071
import Conjectures.Goldbach.Anon16Fermat5p17.Sel107
import Conjectures.Goldbach.Anon16Fermat5p17.Sel117
import Conjectures.Goldbach.Anon16Fermat5p17.Sel118
import Conjectures.Goldbach.Anon16Fermat5p17.Sel119
import Conjectures.Goldbach.Anon16Fermat5p17.SelNRaw
import Conjectures.Goldbach.Anon16Fermat5p17.SelWord
import Conjectures.Goldbach.Anon16Fermat5p17.Transfer
import Conjectures.Goldbach.Anon16Fermat5p17.ZimContour
import Conjectures.Goldbach.Anon16Fermat5p17.ZimFive
import Conjectures.Goldbach.Anon16Fermat5p17.ZimFour
import Conjectures.Goldbach.Anon16Fermat5p17.ZimGrowth
import Conjectures.Goldbach.Anon16Fermat5p17.ZimLeaves
import Conjectures.Goldbach.Anon16Fermat5p17.ZimOne
import Conjectures.Goldbach.Anon16Fermat5p17.ZimPositive
import Conjectures.Goldbach.Anon16Fermat5p17.ZimSeven
import Conjectures.Goldbach.Anon16Fermat5p17.ZimSix
import Conjectures.Goldbach.Anon16Fermat5p17.ZimThree
import Conjectures.Goldbach.Anon16Fermat5p17.ZimTwo

open Lean

run_cmd do
  let env ← getEnv
  let targetPrefix := `Conjectures.Goldbach.Anon16Fermat5p17
  let modules := env.allImportedModuleNames
  let mut audits : Array (Name × ConstantInfo × Name) := #[]
  if modules.size != env.header.moduleData.size then
    throwError "Inconsistent imported module table"
  for i in [:modules.size] do
    let modName := modules[i]!
    if targetPrefix.isPrefixOf modName then
      let data := env.header.moduleData[i]!
      if data.constants.size != data.constNames.size then
        throwError "Inconsistent constants in {modName}"
      for info in data.constants, name in data.constNames do
        let some origin := env.getModuleIdxFor? name
          | throwError "Unindexed constant {name} in {modName}"
        if info.name != name then
          throwError "Mismatched constant {name} in {modName}"
        if origin.toNat != i then
          throwError "Duplicate constant {name} in {modName}: {origin.toNat} ≠ {i}"
        let some actual := env.find? name
          | throwError "Missing constant {name} in {modName}"
        audits := audits.push (name, actual, modName)
  let mut theoremCount : Nat := 0
  let mut tally : Std.HashMap (Array Name) Nat := {}
  let mut auditedModules : NameSet := {}
  if audits.isEmpty then throwError "No 5p17 declarations to audit"
  for (name, info, modName) in audits do
    auditedModules := auditedModules.insert modName
    if let .thmInfo _ := info then theoremCount := theoremCount + 1
    if let .axiomInfo _ := info then throwError "Axiom declared in {modName}: {name}"
    let axs ← Lean.collectAxioms name
    tally := tally.insert axs (tally.getD axs 0 + 1)
    for ax in axs do
      if ax != `propext && ax != `Classical.choice && ax != `Quot.sound then
        throwError "Nonstandard axiom {ax} in {name} ({modName})"
  let projectModuleCount := (modules.filter fun n => targetPrefix.isPrefixOf n).size
  if theoremCount = 0 || auditedModules.toArray.size != 106 || projectModuleCount != 106 then
    throwError "Incomplete audit: {theoremCount} theorems and {auditedModules.toArray.size} 5p17 modules"
  for modName in modules do
    if targetPrefix.isPrefixOf modName then
      if !auditedModules.contains modName then throwError "No constants audited in module {modName}"
  logInfo m!"Complete transitive 5p17 axiom audit: {projectModuleCount} modules, {audits.size} declarations and {theoremCount} theorem constants. Counts by axiom set: {repr tally.toList}"


#print axioms F517Real.noRamified

#print axioms F517Half.COverlap.c17

#print axioms Conjectures.Goldbach.Anon16Fermat5p17
