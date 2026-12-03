import OMAStatements.S_mo_178616
import Mathlib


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

namespace SixPoleBounds

open CenteredBounds

abbrev E := Expr 6
abbrev P := E × E

def eadd (p q : E) : E := .add p q
def eneg (p : E) : E := .neg p
def esub (p q : E) : E := .add p (.neg q)
def emul (p q : E) : E := .mul p q

def padd (p q : P) : P := (eadd p.1 q.1, eadd p.2 q.2)
def psub (p q : P) : P := (esub p.1 q.1, esub p.2 q.2)
def pmul (p q : P) : P :=
  (esub (emul p.1 q.1) (emul p.2 q.2), eadd (emul p.1 q.2) (emul p.2 q.1))

def center : Fin 6 → ℚ := ![
  29941049733048/10^13, 12711307977864/10^13, 27827626941724/10^13,
  41755423650449/10^13, 13091124514345/10^13, 6096646619/125000000000]

def point (i : Fin 6) : E := .add (.const (center i)) (.var i)
def pblock (a : ℚ) (b : E) : P := (.const a, b)
def original : Fin 6 → P := ![
  pblock (-1) (point 0), pblock (-1) (eneg (point 0)),
  pblock (-17/16) (point 1), pblock (-17/16) (eneg (point 1)),
  pblock (-5/4) (point 2), pblock (-5/4) (eneg (point 2))]
def replacement : Fin 6 → P :=
  let b := emul (.const (3/2)) (point 0)
  ![pblock (-1) b, pblock (-1) (eneg b),
    pblock (-17/16) (point 3), pblock (-17/16) (eneg (point 3)),
    pblock (-5/4) (point 4), pblock (-5/4) (eneg (point 4))]

def others0 : List (Fin 6) := [1,2,3,4,5]
def others2 : List (Fin 6) := [0,1,3,4,5]
def others4 : List (Fin 6) := [0,1,2,3,5]

def inversePoleAux (poles : Fin 6 → P) (i : Fin 6) (others : List (Fin 6)) : P :=
  others.foldl (fun acc j => pmul (pmul acc (psub (poles j) (poles i)))
    (padd (poles j) (poles i))) (poles i)

def delta (i : Fin 6) (others : List (Fin 6)) : P :=
  psub (inversePoleAux original i others)
    (pmul (point 5, .const 0) (inversePoleAux replacement i others))

def residualExpr : Fin 6 → E :=
  let p := delta 0 others0
  let q := delta 2 others2
  let s := delta 4 others4
  ![p.1, p.2, q.1, q.2, s.1, s.2]

def radius : ℚ := 1/10^9

def preconditioner : Fin 6 → Fin 6 → ℚ := ![
  ![(-6150690016493/1000000000000000000), (32518170636571/500000000000000000), (-64386911969789/1000000000000000000), (-48030096398707/1000000000000000000), (-309232656439/1000000000000000000), (-9791027126727/1000000000000000000)],
  ![(1207593901087/500000000000000000), (5250376360723/200000000000000000), (-4577434877053/200000000000000000), (-2343014386283/500000000000000000), (127798211443/50000000000000000), (117866456769/100000000000000000)],
  ![(-7690799324011/1000000000000000000), (27766586568869/500000000000000000), (-58565052763383/1000000000000000000), (-42566411562027/1000000000000000000), (18316359283/500000000000000000), (-7870641124823/1000000000000000000)],
  ![(-872698440563/200000000000000000), (20786985304789/250000000000000000), (-8204013603289/100000000000000000), (-60880659607231/1000000000000000000), (1927049773811/1000000000000000000), (-1145876777833/125000000000000000)],
  ![(-13834684180089/1000000000000000000), (137873568773/4000000000000000), (-613886243707/12500000000000000), (-35915962028317/1000000000000000000), (533829044249/200000000000000000), (-2095877174441/125000000000000000)],
  ![(113504974253/500000000000000000), (-133993737251/100000000000000000), (218722935343/125000000000000000), (1026917030759/1000000000000000000), (14362554627/50000000000000000), (468037529589/1000000000000000000)]]
def inversePreconditioner : Fin 6 → Fin 6 → ℚ := ![
  ![(-1083491811139317347068555522263888496774850280172020047402873475500000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (-179732325552622785679376007347217675921446181402116570500296354250000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (-2018812647045156495672899703022650820844092560472518592076066023500000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (1992485087340805988987071479392984683995692573773055193227832929625000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (98873130704897128629938025848593301879453372548097339075270059125000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (-13595184990421213187675597626323503205166036164265485541306210342500000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579)],
  ![(2294601132245609116549973418064759425201185339783960611193192319500000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (298699098109567762515182810688101943422472447593078589029345895250000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (-507528863449321664393510659925917123640945449074501916204373351500000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (-1235596979637050459206844323051414038476453258552530193306614153625000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (-140700383680606750869894124094686282753380134971082521408997461125000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (9473593880694909599562599994517678689375243052533829132783065771500000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579)],
  ![(2262549948150020234833122538628299653535340238386975076153950829500000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (-157056331773217937770665530365053496860863502125544842636028668750000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (-739890203744918940492523451556893443763742376038601834492726703500000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (-988769578244640909449351392731179084786726657175576638852807894125000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (-118747945120820145491450344775691802913928197768428500709768951625000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (11664194412827375925058103659066033826253565221243751961693269693500000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579)],
  ![(460369306005797843557716070545054793284109145924407461999669425500000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (665905821585868170860824507323258812625756961361838397711228577750000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (34812601522924107066514768156351331502504724553876500961141383500000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (-649853740210082966638167989617702718183309952758544964408511593375000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (69033609628961015631429210954513404249936926211223355518048717125000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (-1715940358534301766404991859164452572518373474836453366501075802500000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579)],
  ![(-481215472521405022117032278351925579486475697703193475731597571000000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (352514914264776122962030937611822106243302757540833547729850822000000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (-645694831414822038826868872933696194911363791413083510986034379000000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (665722815483860927499646896795629415682488273562900517848151219000000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (680520929032852810582926436392923559850126920911272172226101699000000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (15605316737992846060117706810046054913545565458633635616394408666000000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579)],
  ![(-2078719429197527246035575691218339490077110260020947321968369780500000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (-147929670362863265582335282268593399732958009801056683202964653250000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (2612201235868200323045901489577185141006484579914500646899225071500000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (210052463386450625155627225786818098698424991656633190024188027125000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (-575944975541532875833128982725962118244715006090714131461419896375000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579), (2687899991339567675138668640875285032866682720071293729687205832500000000000000000/8608103961954457315224660656196234994898424644790757922103569752558852724579)]]

def sumExpr : List E → E
  | [] => .const 0
  | p :: ps => eadd p (sumExpr ps)

def mapExpr (i : Fin 6) : E :=
  esub (.var i)
    (sumExpr (List.ofFn (fun j => emul (residualExpr j) (.const (preconditioner i j)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem map_bounds : ∀ i, (bounds radius (mapExpr i)).lip ≤ 1/1000 ∧
    |(bounds radius (mapExpr i)).center| ≤ 3/10^13 := by
  decide +kernel

open Matrix
open scoped BigOperators

def matQ : Matrix (Fin 6) (Fin 6) ℚ := preconditioner
def invQ : Matrix (Fin 6) (Fin 6) ℚ := inversePreconditioner

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mat_inverse_entry :
    ∀ i j, (invQ * matQ) i j = (1 : Matrix (Fin 6) (Fin 6) ℚ) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

noncomputable def mat := matQ.map (Rat.castHom ℝ)
noncomputable def invMat := invQ.map (Rat.castHom ℝ)
noncomputable def pre (x : Fin 6 → ℝ) : Fin 6 → ℝ := mat *ᵥ x

theorem mat_inverse : invMat * mat = 1 := by
  have h : invQ * matQ = 1 := Matrix.ext mat_inverse_entry
  unfold invMat mat
  rw [← Matrix.map_mul (f := Rat.castHom ℝ), h]
  exact Matrix.map_one (Rat.castHom ℝ) (map_zero _) (map_one _)

theorem pre_injective : Function.Injective pre := by
  intro x y h
  have hh := congrArg (fun v => invMat *ᵥ v) h
  simpa [pre, Matrix.mulVec_mulVec, mat_inverse] using hh

noncomputable def f (x : Fin 6 → ℝ) (i : Fin 6) : ℝ := eval x (residualExpr i)
noncomputable def g (x : Fin 6 → ℝ) (i : Fin 6) : ℝ := eval x (mapExpr i)

theorem eval_sumExpr (x : Fin 6 → ℝ) (ps : List E) :
    eval x (sumExpr ps) = (ps.map (eval x)).sum := by
  induction ps <;> simp_all [sumExpr, eadd, eval]

theorem g_eq (x : Fin 6 → ℝ) : g x = x - pre (f x) := by
  funext i
  have hs : eval x (sumExpr (List.ofFn
      (fun j => emul (residualExpr j) (.const (preconditioner i j))))) =
      ∑ j, (preconditioner i j : ℝ) * f x j := by
    rw [eval_sumExpr, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro j _
    simp [f, emul, eval, mul_comm]
  change x i + -eval x (sumExpr (List.ofFn _)) = x i - ∑ j, (preconditioner i j : ℝ) * f x j
  rw [hs, sub_eq_add_neg]

theorem radius_nonneg : (0 : ℚ) ≤ radius := by norm_num [radius]
theorem radius_nonneg_real : (0 : ℝ) ≤ (radius : ℝ) := by exact_mod_cast radius_nonneg

theorem ball_cube {x : Fin 6 → ℝ} :
    x ∈ Metric.closedBall (0 : Fin 6 → ℝ) (radius : ℝ) ↔ Cube radius x := by
  simp [Metric.mem_closedBall, dist_eq_norm, Cube]

theorem g_lip : LipschitzOnWith (1/1000 : NNReal) g
    (Metric.closedBall (0 : Fin 6 → ℝ) (radius : ℝ)) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm]
  have hq : (0 : ℝ) ≤ ((1/1000 : NNReal) : ℝ) * ‖x-y‖ := by positivity
  apply (pi_norm_le_iff_of_nonneg hq).mpr
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have h := lipschitz_on_cube (mapExpr i) radius_nonneg (ball_cube.mp hx) (ball_cube.mp hy)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  simpa using (show ((bounds radius (mapExpr i)).lip : ℝ) ≤ ((1/1000 : ℚ) : ℝ) by
    exact_mod_cast (map_bounds i).1)

theorem center_step : ‖pre (f 0)‖ ≤ 3/10^13 := by
  have hn : (0 : ℝ) ≤ 3/10^13 := by norm_num
  have hg : g 0 = -pre (f 0) := by rw [g_eq, zero_sub]
  rw [← norm_neg (pre (f 0)), ← hg]
  apply (pi_norm_le_iff_of_nonneg hn).mpr
  intro i
  rw [Real.norm_eq_abs, g, eval_zero (mapExpr i) radius]
  have hcast : ((|(bounds radius (mapExpr i)).center| : ℚ) : ℝ) ≤ ((3/10^13 : ℚ) : ℝ) := by
    exact_mod_cast (map_bounds i).2
  simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow] using hcast

theorem exists_root : ∃ x ∈ Metric.closedBall (0 : Fin 6 → ℝ) (radius : ℝ), f x = 0 := by
  have hh : LipschitzOnWith (1/1000 : NNReal) (fun x => x - pre (f x))
      (Metric.closedBall (0 : Fin 6 → ℝ) (radius : ℝ)) := by
    have hfun : (fun x => x - pre (f x)) = g := funext fun x => (g_eq x).symm
    rw [hfun]
    exact g_lip
  have hpre0 : pre 0 = 0 := by simp [pre]
  exact IntervalNewton.exists_zero f pre pre_injective hpre0 0 radius (3/10^13)
    (1/1000) radius_nonneg_real (by norm_num) hh center_step (by norm_num [radius])

end SixPoleBounds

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

namespace MO178616Proof

theorem inverseCoefficient_expand_0 (s : Fin 6 → ℂ) :
    inverseCoefficient s 0 = s 0 * ((s 1 ^ 2 - s 0 ^ 2) * (s 2 ^ 2 - s 0 ^ 2) * (s 3 ^ 2 - s 0 ^ 2) * (s 4 ^ 2 - s 0 ^ 2) * (s 5 ^ 2 - s 0 ^ 2)) := by
  have he : (Finset.univ : Finset (Fin 6)).erase 0 = {1, 2, 3, 4, 5} := by decide
  rw [inverseCoefficient, he]
  simp only [Finset.prod_insert (show 1 ∉ ({2, 3, 4, 5} : Finset (Fin 6)) by decide),
    Finset.prod_insert (show 2 ∉ ({3, 4, 5} : Finset (Fin 6)) by decide),
    Finset.prod_insert (show 3 ∉ ({4, 5} : Finset (Fin 6)) by decide),
    Finset.prod_insert (show 4 ∉ ({5} : Finset (Fin 6)) by decide),
    Finset.prod_singleton]
  simp only [mul_assoc]

theorem inverseCoefficient_expand_2 (s : Fin 6 → ℂ) :
    inverseCoefficient s 2 = s 2 * ((s 0 ^ 2 - s 2 ^ 2) * (s 1 ^ 2 - s 2 ^ 2) * (s 3 ^ 2 - s 2 ^ 2) * (s 4 ^ 2 - s 2 ^ 2) * (s 5 ^ 2 - s 2 ^ 2)) := by
  have he : (Finset.univ : Finset (Fin 6)).erase 2 = {0, 1, 3, 4, 5} := by decide
  rw [inverseCoefficient, he]
  simp only [Finset.prod_insert (show 0 ∉ ({1, 3, 4, 5} : Finset (Fin 6)) by decide),
    Finset.prod_insert (show 1 ∉ ({3, 4, 5} : Finset (Fin 6)) by decide),
    Finset.prod_insert (show 3 ∉ ({4, 5} : Finset (Fin 6)) by decide),
    Finset.prod_insert (show 4 ∉ ({5} : Finset (Fin 6)) by decide),
    Finset.prod_singleton]
  simp only [mul_assoc]

theorem inverseCoefficient_expand_4 (s : Fin 6 → ℂ) :
    inverseCoefficient s 4 = s 4 * ((s 0 ^ 2 - s 4 ^ 2) * (s 1 ^ 2 - s 4 ^ 2) * (s 2 ^ 2 - s 4 ^ 2) * (s 3 ^ 2 - s 4 ^ 2) * (s 5 ^ 2 - s 4 ^ 2)) := by
  have he : (Finset.univ : Finset (Fin 6)).erase 4 = {0, 1, 2, 3, 5} := by decide
  rw [inverseCoefficient, he]
  simp only [Finset.prod_insert (show 0 ∉ ({1, 2, 3, 5} : Finset (Fin 6)) by decide),
    Finset.prod_insert (show 1 ∉ ({2, 3, 5} : Finset (Fin 6)) by decide),
    Finset.prod_insert (show 2 ∉ ({3, 5} : Finset (Fin 6)) by decide),
    Finset.prod_insert (show 3 ∉ ({5} : Finset (Fin 6)) by decide),
    Finset.prod_singleton]
  simp only [mul_assoc]

end MO178616Proof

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

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178616.main) :=
  MO178616Proof.captured_disproof
