module

public import SixPoleBounds
public import WitnessLink
public import CoefficientExpansion

@[expose] public section

namespace MO178616Proof

open CenteredBounds SixPoleBounds

/-- Interpret the two real expressions as the coordinates of a complex number. -/
noncomputable def evalPair (x : Fin 6 → ℝ) (p : P) : ℂ :=
  ⟨eval x p.1, eval x p.2⟩

theorem evalPair_padd (x : Fin 6 → ℝ) (p q : P) :
    evalPair x (padd p q) = evalPair x p + evalPair x q := by
  apply Complex.ext <;> rfl

theorem evalPair_psub (x : Fin 6 → ℝ) (p q : P) :
    evalPair x (psub p q) = evalPair x p - evalPair x q := by
  apply Complex.ext <;> simp [evalPair, psub, esub, eval, sub_eq_add_neg]

theorem evalPair_pmul (x : Fin 6 → ℝ) (p q : P) :
    evalPair x (pmul p q) = evalPair x p * evalPair x q := by
  apply Complex.ext <;>
    simp [evalPair, pmul, esub, eadd, emul, eval, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

noncomputable def shifted (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i => (SixPoleBounds.center i : ℝ) + x i

@[simp] private theorem castAdd_0 : Fin.castAdd 1 (0 : Fin 5) = (0 : Fin 6) := by decide
@[simp] private theorem castAdd_1 : Fin.castAdd 1 (1 : Fin 5) = (1 : Fin 6) := by decide
@[simp] private theorem castAdd_2 : Fin.castAdd 1 (2 : Fin 5) = (2 : Fin 6) := by decide
@[simp] private theorem castAdd_3 : Fin.castAdd 1 (3 : Fin 5) = (3 : Fin 6) := by decide
@[simp] private theorem castAdd_4 : Fin.castAdd 1 (4 : Fin 5) = (4 : Fin 6) := by decide

@[simp] private theorem vec3_last {α : Type*} (a b c : α) : (![a,b,c] : Fin 3 → α) 2 = c := rfl

theorem evalPair_original (x : Fin 6 → ℝ) (i : Fin 6) :
    evalPair x (original i) = poleS (fun j => shifted x j.castSucc) i := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [evalPair, original, pblock, eneg, point, eval, poleS, poles, blockRe, bHeights,
      shifted, Fin.castSucc]

theorem evalPair_replacement (x : Fin 6 → ℝ) (i : Fin 6) :
    evalPair x (replacement i) = poleT (fun j => shifted x j.castSucc) i := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [evalPair, replacement, pblock, eneg, emul, point, eval, poleT, poles, blockRe,
      dHeights, shifted, Fin.castSucc]

/-- The expression code collects a product of factored differences of squares. -/
theorem evalPair_inverseFold (x : Fin 6 → ℝ) (s : Fin 6 → P) (i : Fin 6)
    (js : List (Fin 6)) (acc : P) :
    evalPair x
      (js.foldl (fun a j => pmul (pmul a (psub (s j) (s i))) (padd (s j) (s i))) acc) =
      evalPair x acc * (js.map (fun j => (evalPair x (s j)) ^ 2 - (evalPair x (s i)) ^ 2)).prod := by
  induction js generalizing acc with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.prod_cons,
      evalPair_pmul, evalPair_psub, evalPair_padd]
    have hfactor (z w : ℂ) : (z - w) * (z + w) = z ^ 2 - w ^ 2 := by ring
    rw [mul_assoc (evalPair x acc), hfactor, mul_assoc]

def otherIndices (j : Fin 3) : List (Fin 6) :=
  if j.val = 0 then others0 else if j.val = 1 then others2 else others4

theorem evalPair_inverse (x : Fin 6 → ℝ) (s : Fin 6 → P) (z : Fin 6 → ℂ)
    (hz : ∀ i, evalPair x (s i) = z i) (j : Fin 3) :
    evalPair x (inversePoleAux s (upper j) (otherIndices j)) = inverseCoefficient z (upper j) := by
  rw [inversePoleAux, evalPair_inverseFold]
  simp only [hz]
  fin_cases j
  · simp [otherIndices, others0, upper, inverseCoefficient_expand_0, mul_assoc]
  · simp [otherIndices, others2, upper, inverseCoefficient_expand_2, mul_assoc]
  · simp [otherIndices, others4, upper, inverseCoefficient_expand_4, mul_assoc]

theorem evalPair_delta (x : Fin 6 → ℝ) (j : Fin 3) :
    evalPair x (delta (upper j) (otherIndices j)) = directDifference (shifted x) j := by
  have hscale : evalPair x (point 5, CenteredBounds.Expr.const 0) = (shifted x 5 : ℂ) := by
    apply Complex.ext <;> simp [evalPair, point, eval, shifted]
  rw [delta, evalPair_psub, evalPair_pmul, evalPair_inverse _ _ _ (evalPair_original x),
    evalPair_inverse _ _ _ (evalPair_replacement x), hscale]
  rfl

theorem f_eq_directResidual (x : Fin 6 → ℝ) : f x = directResidual (shifted x) := by
  funext i
  fin_cases i
  · exact congrArg Complex.re (evalPair_delta x 0)
  · exact congrArg Complex.im (evalPair_delta x 0)
  · exact congrArg Complex.re (evalPair_delta x 1)
  · exact congrArg Complex.im (evalPair_delta x 1)
  · exact congrArg Complex.re (evalPair_delta x 2)
  · exact congrArg Complex.im (evalPair_delta x 2)

end MO178616Proof

#print axioms MO178616Proof.f_eq_directResidual
