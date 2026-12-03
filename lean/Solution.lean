module

public import Complete

@[expose] public section

/-- The exact matched-real-part assertion formalized from Dunham's Update 1 is false. -/
theorem MO178616Proof.six_pole_disproof :
    ¬ (∀ p m : ℕ, 0 < p → 2 * m ≤ p →
      let realPartBlock (i : ℕ) := if i < 2 * m then i / 2 else i - m
      let admissible (s : Fin p → ℂ) :=
        (∀ i, (s i).re < 0) ∧
        (∀ i j, (s i).re = (s j).re ↔ realPartBlock i.val = realPartBlock j.val) ∧
        (∀ i, 2 * m ≤ i.val → (s i).im = 0) ∧
        (∀ i j, i.val < 2 * m → i.val % 2 = 0 → j.val = i.val + 1 →
          0 < (s i).im ∧ s j = star (s i))
      let inverseCoefficient (s : Fin p → ℂ) (i : Fin p) :=
        s i * ∏ j ∈ Finset.univ.erase i, (s j ^ 2 - s i ^ 2)
      ∀ s t : Fin p → ℂ, admissible s → admissible t →
        (∀ i, (s i).re = (t i).re) → s ≠ t →
          ¬ ∃ σ : ℝ, σ ≠ 0 ∧ ∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i) :=
  MO178616Proof.captured_disproof
