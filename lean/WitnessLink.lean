module

public import WitnessData
public import ContractionGate

@[expose] public section

namespace MO178616Proof

theorem inverseCoefficient_pairSwap (b : Fin 3 → ℝ) (i : Fin 6) :
    inverseCoefficient (poles b) (pairSwap i) = star (inverseCoefficient (poles b) i) := by
  simp only [inverseCoefficient, poles_pairSwap, Complex.star_def, map_mul, map_prod]
  apply congrArg (fun z : ℂ => star (poles b i) * z)
  symm
  apply Finset.prod_equiv pairSwap
  · intro j
    simp
  · intro j _
    simp only [map_sub, map_pow, poles_pairSwap, Complex.star_def]

theorem heights_pos (x : Fin 5 → ℝ) (hx : ∀ i, 0 < x i) :
    (∀ j, 0 < bHeights x j) ∧ (∀ j, 0 < dHeights x j) := by
  constructor
  · intro j
    fin_cases j
    · exact hx 0
    · exact hx 1
    · exact hx 2
  · intro j
    fin_cases j
    · exact mul_pos (by norm_num) (hx 0)
    · exact hx 3
    · exact hx 4

theorem poleS_ne_poleT (x : Fin 5 → ℝ) (hx : 0 < x 0) :
    poleS x ≠ poleT x := by
  intro he
  have hi := congrArg (fun p : Fin 6 → ℂ => (p 0).im) he
  change x 0 = 3 / 2 * x 0 at hi
  linarith

/-- Use the first five coordinates as heights and the last as the common scale. -/
noncomputable def directDifference (x : Fin 6 → ℝ) (j : Fin 3) : ℂ :=
  inverseCoefficient (poleS (fun i => x i.castSucc)) (upper j) -
    (x 5 : ℂ) * inverseCoefficient (poleT (fun i => x i.castSucc)) (upper j)

noncomputable def directResidual (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![(directDifference x 0).re, (directDifference x 0).im,
    (directDifference x 1).re, (directDifference x 1).im,
    (directDifference x 2).re, (directDifference x 2).im]

/-- Upper-pole proportionality extends to both poles in each conjugate pair. -/
theorem disproof_of_upperScale (x : Fin 5 → ℝ) (hpos : ∀ j, 0 < x j)
    (σ : ℝ) (hσ : σ ≠ 0)
    (hupper : ∀ j : Fin 3, inverseCoefficient (poleS x) (upper j) =
      (σ : ℂ) * inverseCoefficient (poleT x) (upper j)) :
    ¬ CapturedTarget := by
  intro hmain
  obtain ⟨hb, hd⟩ := heights_pos x hpos
  have hdown (j : Fin 3) :
      inverseCoefficient (poleS x) (pairSwap (upper j)) =
        (σ : ℂ) * inverseCoefficient (poleT x) (pairSwap (upper j)) := by
    rw [poleS, poleT, inverseCoefficient_pairSwap, inverseCoefficient_pairSwap]
    change star (inverseCoefficient (poleS x) (upper j)) =
      (σ : ℂ) * star (inverseCoefficient (poleT x) (upper j))
    rw [hupper, star_mul]
    simp [mul_comm]
  have htarget := hmain 6 3 (by decide) (by decide) (poleS x) (poleT x)
    (poles_admissible (bHeights x) hb) (poles_admissible (dHeights x) hd)
    (poles_same_re (bHeights x) (dHeights x)) (poleS_ne_poleT x (hpos 0))
  refine htarget ⟨σ, hσ, ?_⟩
  intro i
  fin_cases i
  · exact hupper 0
  · exact hdown 0
  · exact hupper 1
  · exact hdown 1
  · exact hupper 2
  · exact hdown 2

theorem disproof_of_directRoot (x : Fin 6 → ℝ) (hpos : ∀ j, 0 < x j)
    (hzero : directResidual x = 0) : ¬ CapturedTarget := by
  refine disproof_of_upperScale (fun j => x j.castSucc) (fun j => hpos j.castSucc)
    (x 5) (ne_of_gt (hpos 5)) ?_
  have hd (j : Fin 3) : directDifference x j = 0 := by
    fin_cases j
    · exact Complex.ext (congrFun hzero 0) (congrFun hzero 1)
    · exact Complex.ext (congrFun hzero 2) (congrFun hzero 3)
    · exact Complex.ext (congrFun hzero 4) (congrFun hzero 5)
  intro j
  exact sub_eq_zero.mp (hd j)

theorem disproof_of_directClosedBall_root (c : Fin 6 → ℝ) (r : ℝ)
    (hc : ∀ j, r < c j) (x : Fin 6 → ℝ)
    (hx : x ∈ Metric.closedBall c r) (hzero : directResidual x = 0) : ¬ CapturedTarget := by
  apply disproof_of_directRoot x ?_ hzero
  intro j
  have hxj : |x j - c j| ≤ r := by
    rw [← Real.norm_eq_abs]
    calc
      ‖(x - c) j‖ ≤ ‖x - c‖ := norm_le_pi_norm _ j
      _ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
  linarith [(abs_le.mp hxj).1, hc j]

theorem disproof_of_directContraction
    (A : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ)) (hA : Function.Injective A)
    (c : Fin 6 → ℝ) (r δ : ℝ) (K : NNReal)
    (hc : ∀ j, r < c j) (hr : 0 ≤ r) (hK : K < 1)
    (hL : LipschitzOnWith K (fun x ↦ x - A (directResidual x)) (Metric.closedBall c r))
    (hstep : ‖A (directResidual c)‖ ≤ δ) (hbudget : (K : ℝ) * r + δ ≤ r) :
    ¬ CapturedTarget := by
  obtain ⟨x, hx, hzero⟩ := IntervalNewton.exists_zero_fin directResidual A hA c r δ K
    hr hK hL hstep hbudget
  exact disproof_of_directClosedBall_root c r hc x hx hzero

end MO178616Proof

#print axioms MO178616Proof.inverseCoefficient_pairSwap
#print axioms MO178616Proof.disproof_of_directRoot
#print axioms MO178616Proof.disproof_of_directClosedBall_root
#print axioms MO178616Proof.disproof_of_directContraction
