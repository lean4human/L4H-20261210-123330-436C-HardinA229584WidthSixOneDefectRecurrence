-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229584Strip

open D5.S3.StatisticalMechanics.Potts.StripDefects
open HardinA229584StripData (horizontal antidiagonal)
open private hardin229584Defects hardin229584Horizontal hardin229584Antidiagonal
  from hardin229584Count
open private hardin229584TailDefects hardin229584BondDefects from hardin229584Defects

private theorem hardin229584_defects_eq (H V : Finset (Fin 6 × Fin 6))
    (rows : List (Fin 6 → Fin 3)) :
    hardin229584Defects H V rows = DefectTransfer.defects H V rows := by
  first
  | with_unfolding_all rfl
  | have bond_eq (E : Finset (Fin 6 × Fin 6)) (r t : Fin 6 → Fin 3) :
        hardin229584BondDefects E r t = DefectTransfer.bondDefects E r t := by
      unfold hardin229584BondDefects DefectTransfer.bondDefects
      apply congrArg Finset.card
      ext e
      simp only [Finset.mem_filter]
    have tail_eq (r : Fin 6 → Fin 3) (rs : List (Fin 6 → Fin 3)) :
        hardin229584TailDefects H V r rs = DefectTransfer.tailDefects H V r rs := by
      induction rs generalizing r with
      | nil => rfl
      | cons t ts ih =>
        simp only [hardin229584TailDefects, DefectTransfer.tailDefects, bond_eq, ih] <;> omega
    cases rows with
    | nil => rfl
    | cons r rs =>
      simp only [hardin229584Defects, DefectTransfer.defects, bond_eq, tail_eq] <;> omega

private theorem hardin229584_count_eq (n : ℕ) :
    hardin229584Count n = HardinA229584Strip.a n := by
  have horizontal_eq : hardin229584Horizontal = horizontal := by decide +kernel
  have antidiagonal_eq : hardin229584Antidiagonal = antidiagonal := by decide +kernel
  unfold hardin229584Count HardinA229584Strip.a
  apply congrArg Finset.card
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hardin229584_defects_eq,
    horizontal_eq, antidiagonal_eq] <;> with_unfolding_all rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n
  simpa only [hardin229584_count_eq] using HardinA229584Strip.result n
