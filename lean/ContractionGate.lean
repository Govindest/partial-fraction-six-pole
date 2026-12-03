module

public import Mathlib

@[expose] public section

/-! Abstract closed-ball contraction gates for interval-Newton certificates. -/

namespace IntervalNewton

/-- A contraction of a nonempty closed ball in a complete metric space has a fixed point. -/
theorem exists_fixedPoint_closedBall
    {E : Type*} [MetricSpace E] [CompleteSpace E]
    {g : E → E} {K : NNReal} {c : E} {r : ℝ}
    (hr : 0 ≤ r) (hK : K < 1)
    (hmaps : Set.MapsTo g (Metric.closedBall c r) (Metric.closedBall c r))
    (hL : LipschitzOnWith K g (Metric.closedBall c r)) :
    ∃ x ∈ Metric.closedBall c r, g x = x := by
  have hcontract : ContractingWith K (hmaps.restrict g _ _) :=
    ⟨hK, fun x y ↦ hL x.2 y.2⟩
  obtain ⟨x, hx, hfix, _⟩ := hcontract.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps
    (Metric.mem_closedBall_self hr) (edist_ne_top c (g c))
  exact ⟨x, hx, hfix⟩

/-- An interval-Newton self-map gives an exact zero when its preconditioner is injective
and sends zero to zero. -/
theorem exists_zero_of_mapsTo
    {E Y : Type*} [NormedAddCommGroup E] [CompleteSpace E] [Zero Y]
    (F : E → Y) (A : Y → E) (hA : Function.Injective A) (hA0 : A 0 = 0)
    (c : E) (r : ℝ) (K : NNReal)
    (hr : 0 ≤ r) (hK : K < 1)
    (hmaps : Set.MapsTo (fun x ↦ x - A (F x)) (Metric.closedBall c r) (Metric.closedBall c r))
    (hL : LipschitzOnWith K (fun x ↦ x - A (F x)) (Metric.closedBall c r)) :
    ∃ x ∈ Metric.closedBall c r, F x = 0 := by
  obtain ⟨x, hx, hfix⟩ := exists_fixedPoint_closedBall hr hK hmaps hL
  exact ⟨x, hx, hA ((sub_eq_self.mp hfix).trans hA0.symm)⟩

/-- A radius budget turns local Lipschitz and center-step bounds into a self-map. -/
theorem exists_zero
    {E Y : Type*} [NormedAddCommGroup E] [CompleteSpace E] [Zero Y]
    (F : E → Y) (A : Y → E) (hA : Function.Injective A) (hA0 : A 0 = 0)
    (c : E) (r δ : ℝ) (K : NNReal)
    (hr : 0 ≤ r) (hK : K < 1)
    (hL : LipschitzOnWith K (fun x ↦ x - A (F x)) (Metric.closedBall c r))
    (hstep : ‖A (F c)‖ ≤ δ) (hbudget : (K : ℝ) * r + δ ≤ r) :
    ∃ x ∈ Metric.closedBall c r, F x = 0 := by
  have hc : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self hr
  have hdist : dist (c - A (F c)) c ≤ δ := by
    simpa only [dist_eq_norm, sub_sub_cancel_left, norm_neg] using hstep
  apply exists_zero_of_mapsTo F A hA hA0 c r K hr hK ?_ hL
  intro x hx
  apply Metric.mem_closedBall.mpr
  calc
    dist (x - A (F x)) c ≤
        dist (x - A (F x)) (c - A (F c)) + dist (c - A (F c)) c := dist_triangle _ _ _
    _ ≤ (K : ℝ) * dist x c + δ := add_le_add (hL.dist_le_mul x hx c hc) hdist
    _ ≤ (K : ℝ) * r + δ :=
      add_le_add (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) (NNReal.coe_nonneg K)) le_rfl
    _ ≤ r := hbudget

/-- Interval-Newton existence gate for the standard sup norm on `Fin n → ℝ`. -/
theorem exists_zero_fin
    {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (hA : Function.Injective A)
    (c : Fin n → ℝ) (r δ : ℝ) (K : NNReal)
    (hr : 0 ≤ r) (hK : K < 1)
    (hL : LipschitzOnWith K (fun x ↦ x - A (F x)) (Metric.closedBall c r))
    (hstep : ‖A (F c)‖ ≤ δ) (hbudget : (K : ℝ) * r + δ ≤ r) :
    ∃ x ∈ Metric.closedBall c r, F x = 0 := by
  exact exists_zero F A hA A.map_zero c r δ K hr hK hL hstep hbudget

end IntervalNewton

#print axioms IntervalNewton.exists_fixedPoint_closedBall
#print axioms IntervalNewton.exists_zero_of_mapsTo
#print axioms IntervalNewton.exists_zero
#print axioms IntervalNewton.exists_zero_fin
