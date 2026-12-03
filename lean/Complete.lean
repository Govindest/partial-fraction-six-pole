module

public import ExpressionMatch

@[expose] public section

namespace MO178616Proof

open SixPoleBounds

theorem radius_lt_center : ∀ j, radius < SixPoleBounds.center j := by
  decide +kernel

theorem shifted_pos_of_closedBall (x : Fin 6 → ℝ)
    (hx : x ∈ Metric.closedBall (0 : Fin 6 → ℝ) (radius : ℝ)) :
    ∀ j, 0 < shifted x j := by
  intro j
  have hxnorm : ‖x‖ ≤ (radius : ℝ) := by
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
  have hxj : |x j| ≤ (radius : ℝ) := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x j).trans hxnorm
  have hc : (radius : ℝ) < (SixPoleBounds.center j : ℝ) := by
    exact_mod_cast radius_lt_center j
  dsimp [shifted]
  linarith [(abs_le.mp hxj).1]

theorem captured_disproof : ¬ CapturedTarget := by
  obtain ⟨x, hx, hf⟩ := SixPoleBounds.exists_root
  exact disproof_of_directRoot (shifted x) (shifted_pos_of_closedBall x hx)
    ((f_eq_directResidual x).symm.trans hf)

end MO178616Proof
