import Conjectures.Goldbach.FctCube7.C5ExcludeCore
import Conjectures.Goldbach.FctCube7.FiveRequired

namespace FctCubeSeven.HK

theorem checked_exclude_five : ExcludeFive :=
  C5.Realization.excludeCore

theorem of_checked_five (h7 : OnCurve 6) (h8 : OnCurve 7)
    (h9 : OnCurve 8) (h10 : OnCurve 9) : FctCubeSeven.Goal :=
  of_local_five checked_exclude_five h7 h8 h9 h10

end FctCubeSeven.HK
