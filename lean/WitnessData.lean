module

public import Mathlib

@[expose] public section

namespace MO178616Proof

/-! The definitions in this first section reproduce the captured statement type.
The official declaration can be compared to this type by definitional equality. -/

def realPartBlock (m i : ℕ) : ℕ :=
  if i < 2 * m then i / 2 else i - m

def Admissible {p : ℕ} (m : ℕ) (s : Fin p → ℂ) : Prop :=
  (∀ i, (s i).re < 0) ∧
  (∀ i j, (s i).re = (s j).re ↔ realPartBlock m i.val = realPartBlock m j.val) ∧
  (∀ i, 2 * m ≤ i.val → (s i).im = 0) ∧
  (∀ i j, i.val < 2 * m → i.val % 2 = 0 → j.val = i.val + 1 →
    0 < (s i).im ∧ s j = star (s i))

noncomputable def inverseCoefficient {p : ℕ} (s : Fin p → ℂ) (i : Fin p) : ℂ :=
  s i * ∏ j ∈ Finset.univ.erase i, (s j ^ 2 - s i ^ 2)

def CapturedTarget : Prop :=
  ∀ p m : ℕ, 0 < p → 2 * m ≤ p →
    ∀ s t : Fin p → ℂ, Admissible m s → Admissible m t →
      (∀ i, (s i).re = (t i).re) → s ≠ t →
        ¬ ∃ σ : ℝ, σ ≠ 0 ∧ ∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i

noncomputable def blockRe (i : Fin 3) : ℝ :=
  if i.val = 0 then -1 else if i.val = 1 then -17 / 16 else -5 / 4

/-- Each upper pole is followed by its complex conjugate. -/
noncomputable def poles (b : Fin 3 → ℝ) : Fin 6 → ℂ :=
  ![⟨blockRe 0, b 0⟩, ⟨blockRe 0, -b 0⟩,
    ⟨blockRe 1, b 1⟩, ⟨blockRe 1, -b 1⟩,
    ⟨blockRe 2, b 2⟩, ⟨blockRe 2, -b 2⟩]

noncomputable def bHeights (x : Fin 5 → ℝ) : Fin 3 → ℝ := ![x 0, x 1, x 2]
noncomputable def dHeights (x : Fin 5 → ℝ) : Fin 3 → ℝ := ![3 / 2 * x 0, x 3, x 4]

noncomputable def poleS (x : Fin 5 → ℝ) : Fin 6 → ℂ := poles (bHeights x)
noncomputable def poleT (x : Fin 5 → ℝ) : Fin 6 → ℂ := poles (dHeights x)

def upper : Fin 3 → Fin 6 := ![0, 2, 4]

def pairSwap : Equiv.Perm (Fin 6) where
  toFun := ![1, 0, 3, 2, 5, 4]
  invFun := ![1, 0, 3, 2, 5, 4]
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

noncomputable def mixedCoeff (x : Fin 5 → ℝ) (j : Fin 3) : ℂ :=
  inverseCoefficient (poleT x) (upper j) * star (inverseCoefficient (poleS x) (upper j))

noncomputable def coeffSq (x : Fin 5 → ℝ) (j : Fin 3) : ℝ :=
  Complex.normSq (inverseCoefficient (poleS x) (upper j))

noncomputable def residual (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![(mixedCoeff x 0).im, (mixedCoeff x 1).im, (mixedCoeff x 2).im,
    coeffSq x 0 * (mixedCoeff x 1).re - coeffSq x 1 * (mixedCoeff x 0).re,
    coeffSq x 0 * (mixedCoeff x 2).re - coeffSq x 2 * (mixedCoeff x 0).re]

theorem poles_pairSwap (b : Fin 3 → ℝ) (i : Fin 6) :
    poles b (pairSwap i) = star (poles b i) := by
  fin_cases i <;> apply Complex.ext <;> simp [pairSwap, poles]

theorem poles_re_neg (b : Fin 3 → ℝ) (i : Fin 6) : (poles b i).re < 0 := by
  fin_cases i <;> norm_num [poles, blockRe]

theorem poles_same_re (b d : Fin 3 → ℝ) (i : Fin 6) : (poles b i).re = (poles d i).re := by
  fin_cases i <;> simp [poles]

theorem poles_admissible (b : Fin 3 → ℝ) (hb : ∀ i, 0 < b i) : Admissible 3 (poles b) := by
  refine ⟨poles_re_neg b, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [poles, blockRe, realPartBlock]
  · intro i hi
    exact (Nat.not_le_of_lt i.isLt hi).elim
  · intro i j _ he hnext
    have hj : j = pairSwap i := by
      apply Fin.ext
      rw [hnext]
      fin_cases i <;> norm_num at he <;> decide
    refine ⟨?_, by rw [hj, poles_pairSwap]⟩
    fin_cases i <;> norm_num at he <;> simp [poles]
    · exact hb 0
    · exact hb 1
    · exact hb 2

theorem poles_injective (b : Fin 3 → ℝ) (hb : ∀ i, 0 < b i) : Function.Injective (poles b) := by
  intro i j h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  fin_cases i <;> fin_cases j <;> norm_num [poles, blockRe] at hre <;>
    norm_num [poles] at him ⊢ <;>
    linarith [hb 0, hb 1, hb 2]

theorem poles_squared_ne (b : Fin 3 → ℝ) (hb : ∀ i, 0 < b i) {i j : Fin 6} (hij : i ≠ j) :
    (poles b i) ^ 2 ≠ (poles b j) ^ 2 := by
  intro h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
  · exact hij (poles_injective b hb he)
  · have hr := congrArg Complex.re he
    simp only [Complex.neg_re] at hr
    linarith [poles_re_neg b i, poles_re_neg b j]

theorem inverseCoefficient_ne_zero (b : Fin 3 → ℝ) (hb : ∀ i, 0 < b i) (i : Fin 6) :
    inverseCoefficient (poles b) i ≠ 0 := by
  unfold inverseCoefficient
  apply mul_ne_zero
  · intro h
    have hr := congrArg Complex.re h
    simp only [Complex.zero_re] at hr
    exact (ne_of_lt (poles_re_neg b i)) hr
  · apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (poles_squared_ne b hb (Finset.mem_erase.mp hj).1)

end MO178616Proof

#print axioms MO178616Proof.poles_admissible
#print axioms MO178616Proof.inverseCoefficient_ne_zero
