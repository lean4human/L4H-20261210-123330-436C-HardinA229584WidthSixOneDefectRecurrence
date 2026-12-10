import Mathlib

private abbrev Hardin229584Row (q k : ℕ) := Fin k → Fin q

private def hardin229584BondDefects {q k : ℕ}
    (E : Finset (Fin k × Fin k)) (r t : Hardin229584Row q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

private def hardin229584TailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    Hardin229584Row q k → List (Hardin229584Row q k) → ℕ
  | _, [] => 0
  | r, t :: ts => hardin229584BondDefects V r t + hardin229584BondDefects H t t +
      hardin229584TailDefects H V t ts

private def hardin229584Defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (Hardin229584Row q k) → ℕ
  | [] => 0
  | r :: rs => hardin229584BondDefects H r r + hardin229584TailDefects H V r rs

private def hardin229584Horizontal : Finset (Fin 6 × Fin 6) :=
  Finset.univ.image fun j : Fin 5 => (j.castSucc, j.succ)

private def hardin229584Antidiagonal : Finset (Fin 6 × Fin 6) :=
  Finset.univ.image fun j : Fin 5 => (j.succ, j.castSucc)

private def hardin229584Canonical {C : Type*} [LT C] {k : ℕ} (P : C → Fin k) : Prop :=
  ∀ i b, b < P i → ∃ j, j < i ∧ P j = b

private abbrev hardin229584CellOrder (n : ℕ) : LinearOrder (Fin n × Fin 6) :=
  LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective

private def hardin229584Normal {n : ℕ} (A : Fin n × Fin 6 → Fin 3) : Prop :=
  @hardin229584Canonical (Fin n × Fin 6) (hardin229584CellOrder n).toLT 3 A

private instance hardin229584DecidableNormal {n : ℕ} (A : Fin n × Fin 6 → Fin 3) :
    Decidable (hardin229584Normal A) := by
  unfold hardin229584Normal hardin229584Canonical
  change Decidable (∀ (i : Fin n × Fin 6) (b : Fin 3), b < A i →
    ∃ j : Fin n × Fin 6, finProdFinEquiv j < finProdFinEquiv i ∧ A j = b)
  infer_instance

/-- Literal normalized counts of arrays with exactly one monochromatic bond. -/
def hardin229584Count (n : ℕ) : ℕ :=
  (Finset.univ.filter fun A : Fin n × Fin 6 → Fin 3 =>
    hardin229584Defects hardin229584Horizontal hardin229584Antidiagonal
      (List.ofFn fun i j => A (i, j)) = 1 ∧ hardin229584Normal A).card

/-- The empirical recurrence in OEIS A229584 for every index at least seven. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (hardin229584Count (n + 7) : ℤ) =
      50 * hardin229584Count (n + 6) - 805 * hardin229584Count (n + 5) +
        4662 * hardin229584Count (n + 4) - 12150 * hardin229584Count (n + 3) +
        14580 * hardin229584Count (n + 2) - 6561 * hardin229584Count (n + 1)
