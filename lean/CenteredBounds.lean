module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace CenteredBounds

inductive Expr (n : ℕ) where
  | const (q : ℚ)
  | var (i : Fin n)
  | add (p q : Expr n)
  | neg (p : Expr n)
  | mul (p q : Expr n)

def eval (x : Fin n → ℝ) : Expr n → ℝ
  | .const q => q
  | .var i => x i
  | .add p q => eval x p + eval x q
  | .neg p => -eval x p
  | .mul p q => eval x p * eval x q

structure Bound (n : ℕ) where
  center : ℚ
  slope : Fin n → ℚ
  error : ℚ

def Bound.lip (a : Bound n) : ℚ := (∑ i, |a.slope i|) + a.error

def bounds (r : ℚ) : Expr n → Bound n
  | .const q => ⟨q, 0, 0⟩
  | .var i => ⟨0, fun j => if j = i then 1 else 0, 0⟩
  | .add p q =>
    let a := bounds r p
    let b := bounds r q
    ⟨a.center + b.center, a.slope + b.slope, a.error + b.error⟩
  | .neg p =>
    let a := bounds r p
    ⟨-a.center, -a.slope, a.error⟩
  | .mul p q =>
    let a := bounds r p
    let b := bounds r q
    ⟨a.center * b.center, fun i => a.center * b.slope i + b.center * a.slope i,
      |a.center| * b.error + |b.center| * a.error + 2 * r * a.lip * b.lip⟩

def linear (a : Bound n) (x : Fin n → ℝ) : ℝ := ∑ i, (a.slope i : ℝ) * x i

def remainder (p : Expr n) (a : Bound n) (x : Fin n → ℝ) : ℝ :=
  eval x p - a.center - linear a x

def Cube (r : ℝ) (x : Fin n → ℝ) : Prop := ‖x‖ ≤ r

theorem eval_zero (p : Expr n) (r : ℚ) :
    eval 0 p = (bounds r p).center := by
  induction p <;> simp_all [eval, bounds]

theorem linear_diff (a : Bound n) (x y : Fin n → ℝ) :
    |linear a x - linear a y| ≤ ((∑ i, |a.slope i| : ℚ) : ℝ) * ‖x-y‖ := by
  unfold linear
  rw [← Finset.sum_sub_distrib, Rat.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, Rat.cast_abs]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x-y) i)
    (abs_nonneg _)

theorem eval_diff {p : Expr n} {a : Bound n} {x y : Fin n → ℝ}
    (h : |remainder p a x - remainder p a y| ≤ (a.error : ℝ) * ‖x-y‖) :
    |eval x p - eval y p| ≤ (a.lip : ℝ) * ‖x-y‖ := by
  have he : eval x p - eval y p =
      (linear a x - linear a y) + (remainder p a x - remainder p a y) := by
    unfold remainder
    ring
  rw [he]
  exact (abs_add_le _ _).trans (by
    have hh := add_le_add (linear_diff a x y) h
    simpa [Bound.lip, Rat.cast_add, add_mul] using hh)

theorem abs_mul_sub_mul_le {a b c d : ℝ} :
    |a*b-c*d| ≤ |a| * |b-d| + |a-c| * |d| := by
  have h : a*b-c*d = a*(b-d)+(a-c)*d := by ring
  rw [h]
  simpa only [abs_mul] using abs_add_le (a*(b-d)) ((a-c)*d)

theorem error_nonneg (p : Expr n) {r : ℚ} (hr : 0 ≤ r) :
    0 ≤ (bounds r p).error := by
  induction p with
  | const q => exact le_rfl
  | var i => exact le_rfl
  | add p q hp hq => exact add_nonneg hp hq
  | neg p hp => exact hp
  | mul p q hp hq =>
    dsimp [bounds, Bound.lip]
    positivity

theorem sound (p : Expr n) {r : ℚ} (hr : 0 ≤ r) {x y : Fin n → ℝ}
    (hx : Cube r x) (hy : Cube r y) :
    |remainder p (bounds r p) x - remainder p (bounds r p) y| ≤
      ((bounds r p).error : ℝ) * ‖x-y‖ := by
  induction p generalizing x y with
  | const q => simp [remainder, eval, bounds, linear]
  | var i =>
    simp [remainder, eval, bounds, linear, apply_ite (Rat.cast : ℚ → ℝ), ite_mul]
  | add p q hp hq =>
    have h : ∀ z, remainder (.add p q) (bounds r (.add p q)) z =
        remainder p (bounds r p) z + remainder q (bounds r q) z := by
      intro z
      dsimp [remainder, bounds, eval, linear]
      simp only [Rat.cast_add, add_mul, Finset.sum_add_distrib]
      ring
    rw [h, h]
    rw [show remainder p (bounds r p) x + remainder q (bounds r q) x -
        (remainder p (bounds r p) y + remainder q (bounds r q) y) =
        (remainder p (bounds r p) x - remainder p (bounds r p) y) +
        (remainder q (bounds r q) x - remainder q (bounds r q) y) by ring]
    refine (abs_add_le _ _).trans ?_
    simpa [bounds, Rat.cast_add, add_mul] using add_le_add (hp hx hy) (hq hx hy)
  | neg p hp =>
    have h : ∀ z, remainder (.neg p) (bounds r (.neg p)) z =
        -remainder p (bounds r p) z := by
      intro z
      dsimp [remainder, bounds, eval, linear]
      simp only [Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
      ring
    rw [h, h]
    rw [show -remainder p (bounds r p) x - -remainder p (bounds r p) y =
      -(remainder p (bounds r p) x - remainder p (bounds r p) y) by ring, abs_neg]
    exact hp hx hy
  | mul p q hp hq =>
    let a := bounds r p
    let b := bounds r q
    let s := fun z => eval z p - (a.center : ℝ)
    let t := fun z => eval z q - (b.center : ℝ)
    have hr' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hz : Cube r (0 : Fin n → ℝ) := by simpa [Cube] using hr'
    have hpa : ∀ {u v}, Cube r u → Cube r v →
        |s u-s v| ≤ (a.lip : ℝ) * ‖u-v‖ := by
      intro u v hu hv
      dsimp [s]
      rw [sub_sub_sub_cancel_right]
      exact eval_diff (hp hu hv)
    have hqb : ∀ {u v}, Cube r u → Cube r v →
        |t u-t v| ≤ (b.lip : ℝ) * ‖u-v‖ := by
      intro u v hu hv
      dsimp [t]
      rw [sub_sub_sub_cancel_right]
      exact eval_diff (hq hu hv)
    have hs : |s x| ≤ (a.lip : ℝ) * (r : ℝ) := by
      have h0 : s 0 = 0 := sub_eq_zero.mpr (eval_zero p r)
      have h := hpa hx hz
      rw [h0, sub_zero, sub_zero] at h
      have ha : (0 : ℚ) ≤ a.lip :=
        add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (error_nonneg p hr)
      exact h.trans (mul_le_mul_of_nonneg_left hx (by exact_mod_cast ha))
    have ht : |t y| ≤ (b.lip : ℝ) * (r : ℝ) := by
      have h0 : t 0 = 0 := sub_eq_zero.mpr (eval_zero q r)
      have h := hqb hy hz
      rw [h0, sub_zero, sub_zero] at h
      have hb : (0 : ℚ) ≤ b.lip :=
        add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (error_nonneg q hr)
      exact h.trans (mul_le_mul_of_nonneg_left hy (by exact_mod_cast hb))
    have hprod : |s x * t x - s y * t y| ≤
        2 * (r : ℝ) * (a.lip : ℝ) * (b.lip : ℝ) * ‖x-y‖ := by
      refine abs_mul_sub_mul_le.trans ?_
      have h₁ := mul_le_mul hs (hqb hx hy) (abs_nonneg _) (abs_nonneg _ |>.trans hs)
      have h₂ := mul_le_mul (hpa hx hy) ht (abs_nonneg _)
        (abs_nonneg _ |>.trans (hpa hx hy))
      calc
        _ ≤ (a.lip : ℝ) * (r : ℝ) * ((b.lip : ℝ) * ‖x-y‖) +
            (a.lip : ℝ) * ‖x-y‖ * ((b.lip : ℝ) * (r : ℝ)) := add_le_add h₁ h₂
        _ = _ := by ring
    have h : ∀ z, remainder (.mul p q) (bounds r (.mul p q)) z =
        (a.center : ℝ) * remainder q b z +
        (b.center : ℝ) * remainder p a z + s z * t z := by
      intro z
      simp only [remainder, bounds, eval, linear, Rat.cast_mul, Rat.cast_add]
      change _ - (∑ i, ((a.center : ℝ) * (b.slope i : ℝ) +
        (b.center : ℝ) * (a.slope i : ℝ)) * z i) = _
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp [s, t, remainder, linear]
      ring
    rw [h, h]
    have hdiff :
        (a.center : ℝ) * remainder q b x + (b.center : ℝ) * remainder p a x + s x * t x -
        ((a.center : ℝ) * remainder q b y + (b.center : ℝ) * remainder p a y + s y * t y) =
        ((a.center : ℝ) * (remainder q b x - remainder q b y) +
         (b.center : ℝ) * (remainder p a x - remainder p a y)) + (s x*t x-s y*t y) := by ring
    rw [hdiff]
    have ha : |(a.center : ℝ) * (remainder q b x - remainder q b y)| ≤
        |(a.center : ℝ)| * ((b.error : ℝ) * ‖x-y‖) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hq hx hy) (abs_nonneg _)
    have hb : |(b.center : ℝ) * (remainder p a x - remainder p a y)| ≤
        |(b.center : ℝ)| * ((a.error : ℝ) * ‖x-y‖) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hp hx hy) (abs_nonneg _)
    have hab := (abs_add_le _ _).trans (add_le_add ha hb)
    refine (abs_add_le _ _).trans ((add_le_add hab hprod).trans (le_of_eq ?_))
    simp only [bounds, Rat.cast_add, Rat.cast_mul, Rat.cast_abs, Rat.cast_ofNat]
    change _ = (|(a.center : ℝ)| * (b.error : ℝ) + |(b.center : ℝ)| * (a.error : ℝ) +
      2 * (r : ℝ) * (a.lip : ℝ) * (b.lip : ℝ)) * ‖x-y‖
    ring

theorem lipschitz_on_cube (p : Expr n) {r : ℚ} (hr : 0 ≤ r) {x y : Fin n → ℝ}
    (hx : Cube r x) (hy : Cube r y) :
    |eval x p - eval y p| ≤ ((bounds r p).lip : ℝ) * ‖x-y‖ :=
  eval_diff (sound p hr hx hy)

end CenteredBounds
