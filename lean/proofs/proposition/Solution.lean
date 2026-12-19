-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229584Strip

open D5.S3.StatisticalMechanics.Potts.StripDefects

/- The helper definitions in Target and the upstream normalization predicate are private,
   so the bridge works on the unfolded goal without naming them. Each recursion step is
   exposed by `show` on a list of the form `r :: rs`. -/

private theorem hardin229584_count_eq (n : ℕ) :
    hardin229584Count n = HardinA229584Strip.a n := by
  unfold hardin229584Count HardinA229584Strip.a
  congr 2
  funext A
  generalize List.ofFn (fun i j => A (i, j)) = L
  congr 2
  cases L with
  | nil => rfl
  | cons r rs =>
    show _ + _ = _ + _
    congr 1
    induction rs generalizing r with
    | nil => rfl
    | cons t ts ih =>
      show _ + _ + _ = _ + _ + _
      rw [ih]
      rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  simpa only [hardin229584_count_eq] using HardinA229584Strip.result n
