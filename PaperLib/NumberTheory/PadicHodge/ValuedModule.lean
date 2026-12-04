module

public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiModule.NewtonEndpoint

/-!
# Rational Additive Valuations and Ultrametric Quadratic Slope Bounds

This module develops totalized rational extractions `AddValuation.ratVal` for additive valuations
$v : E \to \mathbb{Q} \cup \{\infty\}$ (`WithTop ℚ`), valuation-theoretic predicates
(`IsPadicNormalized`, `IsValIntegral`, `IsValUnit`, `IsValMaximal`), a positive rational rescaling
bridge `AddValuation.toRatScaled` from integer-valued valuations `AddValuation E (WithTop ℤ)`
(modeling normalization $v_p(p) = 1$ across ramified extensions of $\mathbb{Q}_p$), and ultrametric
quadratic-root slope bounds.

## Main declarations

* `AddValuation.ratVal`: totalized rational extraction $E \to \mathbb{Q}$ sending $x$ to
  `(v x).untopD 0`, with zero/one/negation/multiplication/inversion/division/power/product API.
* `AddValuation.IsPadicNormalized`, `AddValuation.IsValIntegral`, `AddValuation.IsValUnit`,
  `AddValuation.IsValMaximal`: predicates for $v(p) = 1$, $v(x) \ge 0$, $v(x) = 0$, and $v(x) > 0$,
  with closure rules, `comap` transfer, `ratVal` characterizations, and witnesses on $\mathbb{Q}_p$.
* `AddValuation.toRatScaled`, `AddValuation.padicRat`: positive rational rescaling from
  `WithTop ℤ` to `WithTop ℚ` and the canonical normalized $p$-adic valuation on $\mathbb{Q}_p$.
* `AddValuation.min_le_ratVal_add`, `AddValuation.add_ne_zero_of_ne`,
  `AddValuation.map_add_eq_min_of_ne`, `AddValuation.ratVal_add_eq_min_of_ne`: ultrametric
  inequality and strict-triangle equality for additive valuations.
* `AddValuation.min_ratVal_le_zero_of_isValUnit_add`,
  `AddValuation.min_ratVal_eq_zero_of_isValUnit_add_of_nonneg_mul`,
  `AddValuation.pos_ratVal_of_isValMaximal_add_pos_mul`,
  `AddValuation.ratVal_lt_mul_of_isValMaximal_add_pos_mul`: quadratic-root slope bounds constraining
  the valuations of nonzero $\varepsilon_0, \varepsilon_1$ from $\varepsilon_0 + \varepsilon_1$
  and $\varepsilon_0 \varepsilon_1$.
-/

@[expose] public section

namespace AddValuation

/-! ### 1. Rational additive valuation extraction and predicates -/

section Ring
variable {E : Type*} [Ring E]

section RatValBasic
variable (v : AddValuation E (WithTop ℚ))

/-- Totalized rational valuation $v_{\mathbb{Q}} : E \to \mathbb{Q}$ extracted from
$v : E \to \mathbb{Q} \cup \{\infty\}$, sending $x$ to `(v x).untopD 0`. -/
def ratVal (x : E) : ℚ := (v x).untopD 0

/-- Unfolded definition of `AddValuation.ratVal`. -/
theorem ratVal_def (x : E) : v.ratVal x = (v x).untopD 0 := rfl

/-- The totalized rational valuation of $0$ is $0$. -/
@[simp, grind =]
theorem ratVal_zero : v.ratVal 0 = 0 := by simp [ratVal]

/-- The totalized rational valuation of $1$ is $0$. -/
@[simp, grind =]
theorem ratVal_one : v.ratVal 1 = 0 := by simp [ratVal]

/-- Negation preserves the totalized rational valuation `v.ratVal`. -/
@[simp, grind =]
theorem ratVal_neg (x : E) : v.ratVal (-x) = v.ratVal x := by simp [ratVal]

/-- If $v(x) \ne \top$, coercing `v.ratVal x` back to `WithTop ℚ` recovers $v(x)$. -/
theorem coe_ratVal_of_ne_top {x : E} (hx : v x ≠ ⊤) :
    ((v.ratVal x : ℚ) : WithTop ℚ) = v x := by
  cases hv : v x with
  | top => exact absurd hv hx
  | coe q => simp [ratVal, hv]

/-- If $v(x) = q$ in `WithTop ℚ`, then `v.ratVal x = q`. -/
theorem ratVal_eq_of_eq_coe {x : E} {q : ℚ} (h : v x = (q : WithTop ℚ)) :
    v.ratVal x = q := by simp [ratVal, h]

/-- An element $x \in E$ is **valuation-integral** for $v$ if $0 \le v(x)$. -/
def IsValIntegral (x : E) : Prop := ((0 : ℚ) : WithTop ℚ) ≤ v x

theorem isValIntegral_def (x : E) : v.IsValIntegral x = (((0 : ℚ) : WithTop ℚ) ≤ v x) := rfl

/-- Zero is valuation-integral. -/
theorem isValIntegral_zero : v.IsValIntegral 0 := by simp [IsValIntegral]

/-- One is valuation-integral. -/
theorem isValIntegral_one : v.IsValIntegral 1 := by simp [IsValIntegral]

theorem isValIntegral_neg_iff (x : E) : v.IsValIntegral (-x) ↔ v.IsValIntegral x := by
  simp [IsValIntegral]

/-- An element $x \in E$ is a **valuation unit** for $v$ if $v(x) = 0$. -/
def IsValUnit (x : E) : Prop := v x = ((0 : ℚ) : WithTop ℚ)

theorem isValUnit_def (x : E) : v.IsValUnit x = (v x = ((0 : ℚ) : WithTop ℚ)) := rfl

/-- One is a valuation unit. -/
theorem isValUnit_one : v.IsValUnit 1 := by simp [IsValUnit]

/-- Zero is not a valuation unit. -/
theorem not_isValUnit_zero : ¬ v.IsValUnit 0 := by simp [IsValUnit]

theorem isValUnit_neg_iff (x : E) : v.IsValUnit (-x) ↔ v.IsValUnit x := by simp [IsValUnit]

/-- An element $x \in E$ lies in the **valuation maximal ideal** for $v$ if $0 < v(x)$. -/
def IsValMaximal (x : E) : Prop := ((0 : ℚ) : WithTop ℚ) < v x

theorem isValMaximal_def (x : E) : v.IsValMaximal x = (((0 : ℚ) : WithTop ℚ) < v x) := rfl

/-- Zero lies in the valuation maximal ideal. -/
theorem isValMaximal_zero : v.IsValMaximal 0 := by
  rw [IsValMaximal, v.map_zero]; exact WithTop.coe_lt_top 0

/-- One does not lie in the valuation maximal ideal. -/
theorem not_isValMaximal_one : ¬ v.IsValMaximal 1 := by simp [IsValMaximal]

theorem isValMaximal_neg_iff (x : E) : v.IsValMaximal (-x) ↔ v.IsValMaximal x := by
  simp [IsValMaximal]

end RatValBasic

/-- An additive valuation $v : E \to \mathbb{Q} \cup \{\infty\}$ is **$p$-adically normalized** if
$v(p) = 1$. -/
def IsPadicNormalized (p : ℕ) (v : AddValuation E (WithTop ℚ)) : Prop :=
  v (p : E) = ((1 : ℚ) : WithTop ℚ)

theorem isPadicNormalized_def (p : ℕ) (v : AddValuation E (WithTop ℚ)) :
    v.IsPadicNormalized p = (v (p : E) = ((1 : ℚ) : WithTop ℚ)) := rfl

section Predicates
variable {v : AddValuation E (WithTop ℚ)}

@[simp, grind =]
theorem isPadicNormalized_iff {p : ℕ} :
    v.IsPadicNormalized p ↔ v (p : E) = (1 : WithTop ℚ) := Iff.rfl

@[simp, grind =]
theorem isValIntegral_iff {x : E} : v.IsValIntegral x ↔ (0 : WithTop ℚ) ≤ v x := Iff.rfl

@[simp, grind =]
theorem isValUnit_iff {x : E} : v.IsValUnit x ↔ v x = (0 : WithTop ℚ) := Iff.rfl

@[simp, grind =]
theorem isValMaximal_iff {x : E} : v.IsValMaximal x ↔ (0 : WithTop ℚ) < v x := Iff.rfl

theorem isPadicNormalized_comap_iff {S : Type*} [Ring S] (f : S →+* E) {p : ℕ} :
    (v.comap f).IsPadicNormalized p ↔ v.IsPadicNormalized p := by
  change v (f (p : S)) = ((1 : ℚ) : WithTop ℚ) ↔ v (p : E) = ((1 : ℚ) : WithTop ℚ)
  rw [map_natCast]

theorem isValIntegral_comap_iff {S : Type*} [Ring S] (f : S →+* E) {x : S} :
    (v.comap f).IsValIntegral x ↔ v.IsValIntegral (f x) := Iff.rfl

theorem isValUnit_comap_iff {S : Type*} [Ring S] (f : S →+* E) {x : S} :
    (v.comap f).IsValUnit x ↔ v.IsValUnit (f x) := Iff.rfl

theorem isValMaximal_comap_iff {S : Type*} [Ring S] (f : S →+* E) {x : S} :
    (v.comap f).IsValMaximal x ↔ v.IsValMaximal (f x) := Iff.rfl

/-- A $p$-adically normalized valuation maps $p$ to $1$ under `ratVal`. -/
theorem IsPadicNormalized.ratVal_natCast {p : ℕ} (hv : v.IsPadicNormalized p) :
    v.ratVal (p : E) = 1 := v.ratVal_eq_of_eq_coe hv

/-- Under a $p$-adically normalized valuation, `(p : E) ≠ 0`. -/
theorem IsPadicNormalized.natCast_ne_zero {p : ℕ} (hv : v.IsPadicNormalized p) :
    (p : E) ≠ 0 := by
  intro h0; rw [isPadicNormalized_iff, h0, v.map_zero] at hv; exact WithTop.top_ne_coe hv

/-- Under a $p$-adically normalized valuation, `(p : E)` lies in the valuation maximal ideal. -/
theorem IsPadicNormalized.isValMaximal_natCast {p : ℕ} (hv : v.IsPadicNormalized p) :
    v.IsValMaximal (p : E) := by
  rw [isValMaximal_iff, isPadicNormalized_iff.mp hv]; exact WithTop.coe_lt_coe.mpr zero_lt_one

/-- Valuation-integral elements are closed under addition. -/
theorem IsValIntegral.add {x y : E} (hx : v.IsValIntegral x) (hy : v.IsValIntegral y) :
    v.IsValIntegral (x + y) := v.map_le_add hx hy

/-- Valuation-integral elements are closed under subtraction. -/
theorem IsValIntegral.sub {x y : E} (hx : v.IsValIntegral x) (hy : v.IsValIntegral y) :
    v.IsValIntegral (x - y) := v.map_le_sub hx hy

/-- Valuation-integral elements are closed under multiplication. -/
theorem IsValIntegral.mul {x y : E} (hx : v.IsValIntegral x) (hy : v.IsValIntegral y) :
    v.IsValIntegral (x * y) := by rw [isValIntegral_iff, v.map_mul]; exact add_nonneg hx hy

/-- Valuation-integral elements are closed under natural powers. -/
theorem IsValIntegral.pow {x : E} (hx : v.IsValIntegral x) (n : ℕ) :
    v.IsValIntegral (x ^ n) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact ih.mul hx

/-- Every valuation unit is nonzero. -/
theorem IsValUnit.ne_zero {x : E} (hx : v.IsValUnit x) : x ≠ 0 := by
  rintro rfl; exact v.not_isValUnit_zero hx

/-- Every valuation unit has finite valuation. -/
theorem IsValUnit.ne_top {x : E} (hx : v.IsValUnit x) : v x ≠ ⊤ := by
  rw [isValUnit_iff.mp hx]; exact WithTop.zero_ne_top

/-- Every valuation unit is valuation-integral. -/
theorem IsValUnit.isValIntegral {x : E} (hx : v.IsValUnit x) : v.IsValIntegral x := by
  rw [isValIntegral_iff, isValUnit_iff.mp hx]

/-- Every valuation unit has `ratVal` equal to `0`. -/
theorem IsValUnit.ratVal_eq_zero {x : E} (hx : v.IsValUnit x) : v.ratVal x = 0 :=
  v.ratVal_eq_of_eq_coe hx

/-- Valuation units are closed under multiplication. -/
theorem IsValUnit.mul {x y : E} (hx : v.IsValUnit x) (hy : v.IsValUnit y) :
    v.IsValUnit (x * y) := by
  rw [isValUnit_iff, v.map_mul, isValUnit_iff.mp hx, isValUnit_iff.mp hy, add_zero]

/-- Valuation units are closed under natural powers. -/
theorem IsValUnit.pow {x : E} (hx : v.IsValUnit x) (n : ℕ) : v.IsValUnit (x ^ n) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact ih.mul hx

/-- Every element of the valuation maximal ideal is valuation-integral. -/
theorem IsValMaximal.isValIntegral {x : E} (hx : v.IsValMaximal x) : v.IsValIntegral x :=
  le_of_lt hx

/-- Elements of the valuation maximal ideal are not valuation units. -/
theorem IsValMaximal.not_isValUnit {x : E} (hx : v.IsValMaximal x) : ¬ v.IsValUnit x := by
  rw [isValUnit_iff]; exact ne_of_gt hx

/-- Valuation units do not lie in the valuation maximal ideal. -/
theorem IsValUnit.not_isValMaximal {x : E} (hx : v.IsValUnit x) : ¬ v.IsValMaximal x :=
  fun h ↦ h.not_isValUnit hx

/-- Valuation-integral elements decompose into valuation units and maximal-ideal elements. -/
theorem isValIntegral_iff_isValUnit_or_isValMaximal {x : E} :
    v.IsValIntegral x ↔ v.IsValUnit x ∨ v.IsValMaximal x := by
  rw [isValIntegral_iff, isValUnit_iff, isValMaximal_iff, le_iff_eq_or_lt, eq_comm]

/-- Elements of the valuation maximal ideal are closed under addition. -/
theorem IsValMaximal.add {x y : E} (hx : v.IsValMaximal x) (hy : v.IsValMaximal y) :
    v.IsValMaximal (x + y) := v.map_lt_add hx hy

/-- Elements of the valuation maximal ideal are closed under subtraction. -/
theorem IsValMaximal.sub {x y : E} (hx : v.IsValMaximal x) (hy : v.IsValMaximal y) :
    v.IsValMaximal (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add ((v.isValMaximal_neg_iff y).mpr hy)

/-- Right multiplication by a valuation-integral element preserves the maximal ideal. -/
theorem IsValMaximal.mul_of_isValIntegral_right {x y : E}
    (hx : v.IsValMaximal x) (hy : v.IsValIntegral y) : v.IsValMaximal (x * y) := by
  rw [isValMaximal_iff, v.map_mul]; exact lt_of_lt_of_le hx (le_add_of_nonneg_right hy)

/-- Left multiplication by a valuation-integral element preserves the maximal ideal. -/
theorem IsValMaximal.mul_of_isValIntegral_left {x y : E}
    (hx : v.IsValIntegral x) (hy : v.IsValMaximal y) : v.IsValMaximal (x * y) := by
  rw [isValMaximal_iff, v.map_mul]; exact lt_of_lt_of_le hy (le_add_of_nonneg_left hx)

/-- Elements of the valuation maximal ideal are closed under multiplication. -/
theorem IsValMaximal.mul {x y : E} (hx : v.IsValMaximal x) (hy : v.IsValMaximal y) :
    v.IsValMaximal (x * y) := hx.mul_of_isValIntegral_right hy.isValIntegral

/-- Adding an element of the maximal ideal to a valuation unit yields a valuation unit. -/
theorem IsValUnit.add_of_isValMaximal {x y : E} (hx : v.IsValUnit x) (hy : v.IsValMaximal y) :
    v.IsValUnit (x + y) := by
  have hlt : v x < v y := by rwa [isValUnit_iff.mp hx]
  rw [isValUnit_iff, v.map_add_eq_of_lt_left hlt, isValUnit_iff.mp hx]

end Predicates

end Ring

section DivisionRing
variable {E : Type*} [DivisionRing E] (v : AddValuation E (WithTop ℚ))

/-- Over a division ring $E$, every nonzero element $x$ has finite valuation $v(x) \ne \top$. -/
theorem ne_top_of_ne_zero_rat {x : E} (hx : x ≠ 0) : v x ≠ ⊤ := v.ne_top_iff.mpr hx

/-- Over a division ring $E$, `v.ratVal x` coerces back to `v x` whenever $x \ne 0$. -/
theorem coe_ratVal_of_ne_zero {x : E} (hx : x ≠ 0) :
    ((v.ratVal x : ℚ) : WithTop ℚ) = v x :=
  v.coe_ratVal_of_ne_top (v.ne_top_of_ne_zero_rat hx)

/-- Over a division ring $E$, `v.ratVal` is additive on products of nonzero elements. -/
theorem ratVal_mul_of_ne_zero {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    v.ratVal (x * y) = v.ratVal x + v.ratVal y := by
  apply WithTop.coe_injective
  rw [WithTop.coe_add, v.coe_ratVal_of_ne_zero (mul_ne_zero hx hy), v.coe_ratVal_of_ne_zero hx,
    v.coe_ratVal_of_ne_zero hy, v.map_mul]

/-- Over a division ring $E$, `v.ratVal (x⁻¹) = -v.ratVal x` for every $x \in E$. -/
@[simp, grind =]
theorem ratVal_inv (x : E) : v.ratVal x⁻¹ = -v.ratVal x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hmul := v.ratVal_mul_of_ne_zero hx (inv_ne_zero hx)
    rw [mul_inv_cancel₀ hx, v.ratVal_one] at hmul
    linarith

/-- Over a division ring $E$, `v.ratVal (x / y) = v.ratVal x - v.ratVal y` for $x, y \ne 0$. -/
theorem ratVal_div_of_ne_zero {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    v.ratVal (x / y) = v.ratVal x - v.ratVal y := by
  rw [div_eq_mul_inv, v.ratVal_mul_of_ne_zero hx (inv_ne_zero hy), v.ratVal_inv, sub_eq_add_neg]

/-- Over a division ring $E$, `v.ratVal (x ^ n) = (n : ℚ) * v.ratVal x` for $x \ne 0$. -/
theorem ratVal_pow_of_ne_zero {x : E} (hx : x ≠ 0) (n : ℕ) :
    v.ratVal (x ^ n) = (n : ℚ) * v.ratVal x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, v.ratVal_mul_of_ne_zero (pow_ne_zero k hx) hx, ih]; push_cast; ring

/-- Over a division ring $E$, `v.ratVal (x ^ k) = (k : ℚ) * v.ratVal x` for $x \ne 0$,
$k : \mathbb{Z}$. -/
theorem ratVal_zpow_of_ne_zero {x : E} (hx : x ≠ 0) (k : ℤ) :
    v.ratVal (x ^ k) = (k : ℚ) * v.ratVal x := by
  cases k with
  | ofNat n => simp [v.ratVal_pow_of_ne_zero hx n]
  | negSucc n =>
    rw [zpow_negSucc, v.ratVal_inv, v.ratVal_pow_of_ne_zero hx (n + 1)]; push_cast; ring

theorem isValIntegral_iff_ratVal_nonneg {x : E} (hx : x ≠ 0) :
    v.IsValIntegral x ↔ 0 ≤ v.ratVal x := by
  rw [isValIntegral_iff, ← v.coe_ratVal_of_ne_zero hx, ← WithTop.coe_zero, WithTop.coe_le_coe]

theorem isValUnit_iff_ratVal_eq_zero {x : E} (hx : x ≠ 0) :
    v.IsValUnit x ↔ v.ratVal x = 0 := by
  rw [isValUnit_iff, ← v.coe_ratVal_of_ne_zero hx, ← WithTop.coe_zero, WithTop.coe_eq_coe]

theorem isValMaximal_iff_ratVal_pos {x : E} (hx : x ≠ 0) :
    v.IsValMaximal x ↔ 0 < v.ratVal x := by
  rw [isValMaximal_iff, ← v.coe_ratVal_of_ne_zero hx, ← WithTop.coe_zero, WithTop.coe_lt_coe]

/-- Valuation units are closed under inversion. -/
theorem IsValUnit.inv {v : AddValuation E (WithTop ℚ)} {x : E} (hx : v.IsValUnit x) :
    v.IsValUnit x⁻¹ := by
  rw [v.isValUnit_iff_ratVal_eq_zero (inv_ne_zero hx.ne_zero), v.ratVal_inv, hx.ratVal_eq_zero,
    neg_zero]

theorem isValUnit_inv_iff (x : E) : v.IsValUnit x⁻¹ ↔ v.IsValUnit x :=
  ⟨fun h ↦ inv_inv x ▸ h.inv, fun h ↦ h.inv⟩

/-- Valuation units are closed under division. -/
theorem IsValUnit.div {v : AddValuation E (WithTop ℚ)} {x y : E}
    (hx : v.IsValUnit x) (hy : v.IsValUnit y) : v.IsValUnit (x / y) := by
  rw [div_eq_mul_inv]; exact hx.mul hy.inv

end DivisionRing

section Field
variable {E : Type*} [Field E]

/-- Over a field $E$, `v.ratVal` sends any finite product of nonzero elements to the sum of their
rational valuations. -/
theorem ratVal_finset_prod_of_ne_zero {ι : Type*} (v : AddValuation E (WithTop ℚ))
    (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ≠ 0) :
    v.ratVal (∏ i ∈ s, f i) = ∑ i ∈ s, v.ratVal (f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_cons_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    rw [Finset.prod_cons, Finset.sum_cons,
      v.ratVal_mul_of_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr hs0), ih hs0]

end Field

/-! ### 2. Rescaling bridge and canonical $\mathbb{Q}_p$ valuation -/

section Rescale
variable {E : Type*} [Ring E]

/-- Rescale an integer-valued additive valuation $v : E \to \mathbb{Z} \cup \{\infty\}$ by a
positive rational factor $s > 0$ to obtain a rational-valued additive valuation
$s \cdot v : E \to \mathbb{Q} \cup \{\infty\}$. -/
def toRatScaled (s : ℚ) (hs : 0 < s) (v : AddValuation E (WithTop ℤ)) :
    AddValuation E (WithTop ℚ) :=
  AddValuation.of
    (fun x ↦ WithTop.map (fun n : ℤ ↦ s * (n : ℚ)) (v x))
    (by simp)
    (by rw [v.map_one, ← WithTop.coe_zero, WithTop.map_coe]; simp)
    (fun x y ↦ by
      have hmono : Monotone (fun n : ℤ ↦ s * (n : ℚ)) := fun a b hab ↦
        mul_le_mul_of_nonneg_left (Int.cast_le.mpr hab) hs.le
      have hadd := v.map_add x y
      cases hx : v x <;> cases hy : v y <;> cases hxy : v (x + y) <;>
        simp only [hx, hy, hxy, WithTop.map_top, WithTop.map_coe, min_top_right, min_top_left,
          le_top, top_le_iff, WithTop.coe_ne_top] at hadd ⊢
      · exact WithTop.coe_le_coe.mpr (hmono (WithTop.coe_le_coe.mp hadd))
      · exact WithTop.coe_le_coe.mpr (hmono (WithTop.coe_le_coe.mp hadd))
      · rw [← WithTop.coe_min] at hadd ⊢
        rw [← hmono.map_min]
        exact WithTop.coe_le_coe.mpr (hmono (WithTop.coe_le_coe.mp hadd)))
    (fun x y ↦ by
      rw [v.map_mul]
      cases v x with
      | top => simp
      | coe a =>
        cases v y with
        | top => simp
        | coe b =>
          rw [← WithTop.coe_add, WithTop.map_coe, WithTop.map_coe, WithTop.map_coe,
            ← WithTop.coe_add, Int.cast_add, mul_add])

@[simp, grind =]
theorem toRatScaled_apply (s : ℚ) (hs : 0 < s) (v : AddValuation E (WithTop ℤ)) (x : E) :
    (v.toRatScaled s hs) x = WithTop.map (fun n : ℤ ↦ s * (n : ℚ)) (v x) := rfl

/-- Rescaling by $s > 0$ multiplies the totalized integer valuation `v.intVal` by $s$. -/
@[simp, grind =]
theorem ratVal_toRatScaled (s : ℚ) (hs : 0 < s) (v : AddValuation E (WithTop ℤ)) (x : E) :
    (v.toRatScaled s hs).ratVal x = s * v.intVal x := by
  rw [ratVal_def, intVal_def, toRatScaled_apply]
  cases v x <;> simp

theorem isValIntegral_toRatScaled_iff (s : ℚ) (hs : 0 < s) (v : AddValuation E (WithTop ℤ))
    (x : E) :
    (v.toRatScaled s hs).IsValIntegral x ↔ (0 : WithTop ℤ) ≤ v x := by
  rw [isValIntegral_iff, toRatScaled_apply]
  cases hv : v x with
  | top => simp
  | coe n =>
    simp only [WithTop.map_coe, ← WithTop.coe_zero, WithTop.coe_le_coe,
      mul_nonneg_iff_of_pos_left hs]
    exact Int.cast_nonneg_iff

theorem isValUnit_toRatScaled_iff (s : ℚ) (hs : 0 < s) (v : AddValuation E (WithTop ℤ)) (x : E) :
    (v.toRatScaled s hs).IsValUnit x ↔ v x = 0 := by
  rw [isValUnit_iff, toRatScaled_apply]
  cases hv : v x with
  | top => simp
  | coe n =>
    simp only [WithTop.map_coe, ← WithTop.coe_zero, WithTop.coe_eq_coe, mul_eq_zero,
      hs.ne', false_or, Int.cast_eq_zero]

theorem isValMaximal_toRatScaled_iff (s : ℚ) (hs : 0 < s) (v : AddValuation E (WithTop ℤ))
    (x : E) :
    (v.toRatScaled s hs).IsValMaximal x ↔ (0 : WithTop ℤ) < v x := by
  rw [isValMaximal_iff, toRatScaled_apply]
  cases hv : v x with
  | top => simp [← WithTop.coe_zero, WithTop.coe_lt_top]
  | coe n =>
    simp only [WithTop.map_coe, ← WithTop.coe_zero, WithTop.coe_lt_coe,
      mul_pos_iff_of_pos_left hs, Int.cast_pos]

/-- Normalizing a discrete valuation with ramification index $e \ge 1$ ($v(p) = e$) by $e^{-1} > 0$
yields a $p$-adically normalized rational additive valuation. -/
theorem isPadicNormalized_toRatScaled_of_ramification {p e : ℕ} (he : 0 < e)
    {v : AddValuation E (WithTop ℤ)} (hv : v (p : E) = ((e : ℤ) : WithTop ℤ)) :
    (v.toRatScaled (e : ℚ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr he))).IsPadicNormalized p := by
  rw [isPadicNormalized_iff, toRatScaled_apply, hv, WithTop.map_coe]
  simp [Nat.cast_ne_zero.mpr he.ne']

end Rescale

section PadicRat
variable (p : ℕ) [hp : Fact p.Prime]

/-- Canonical $p$-adically normalized additive valuation on $\mathbb{Q}_p$ with values in
`WithTop ℚ`, obtained by embedding `Padic.addValuation` via `toRatScaled 1`. -/
noncomputable def padicRat : AddValuation ℚ_[p] (WithTop ℚ) :=
  (Padic.addValuation (p := p)).toRatScaled 1 one_pos

theorem padicRat_def : padicRat p = (Padic.addValuation (p := p)).toRatScaled 1 one_pos := rfl

/-- The rational valuation `(padicRat p).ratVal` agrees with `Padic.addValuation.intVal` cast to
$\mathbb{Q}$. -/
@[simp, grind =]
theorem ratVal_padicRat_eq_intVal (x : ℚ_[p]) :
    (padicRat p).ratVal x = ((Padic.addValuation (p := p)).intVal x : ℚ) := by
  rw [padicRat_def, ratVal_toRatScaled, one_mul]

/-- On nonzero $x \in \mathbb{Q}_p^\times$, `padicRat p x` equals `x.valuation` in `WithTop ℚ`. -/
theorem padicRat_apply_of_ne_zero {x : ℚ_[p]} (hx : x ≠ 0) :
    padicRat p x = ((x.valuation : ℚ) : WithTop ℚ) := by
  rw [padicRat_def, toRatScaled_apply, Padic.addValuation.apply hx, WithTop.map_coe, one_mul]

/-- On nonzero $x \in \mathbb{Q}_p^\times$, `(padicRat p).ratVal x = (x.valuation : ℚ)`. -/
theorem ratVal_padicRat_of_ne_zero {x : ℚ_[p]} (hx : x ≠ 0) :
    (padicRat p).ratVal x = (x.valuation : ℚ) :=
  (padicRat p).ratVal_eq_of_eq_coe (padicRat_apply_of_ne_zero p hx)

/-- The canonical $p$-adic rational valuation `padicRat p` on $\mathbb{Q}_p$ is normalized. -/
theorem isPadicNormalized_padicRat : (padicRat p).IsPadicNormalized p := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [isPadicNormalized_iff, padicRat_apply_of_ne_zero p hp0, Padic.valuation_p]; simp

/-- The prime $p$ has rational valuation $1$ under `padicRat p`. -/
theorem ratVal_padicRat_prime : (padicRat p).ratVal (p : ℚ_[p]) = 1 :=
  (isPadicNormalized_padicRat p).ratVal_natCast

/-- Non-vacuity witness for `IsPadicNormalized` on $\mathbb{Q}_p$. -/
theorem exists_isPadicNormalized_padic :
    ∃ v : AddValuation ℚ_[p] (WithTop ℚ), v.IsPadicNormalized p :=
  ⟨padicRat p, isPadicNormalized_padicRat p⟩

/-- Non-tautology witness for `IsPadicNormalized` on $\mathbb{Q}_p$: rescaling by $2$ fails
$v(p) = 1$. -/
theorem exists_not_isPadicNormalized_padic :
    ∃ v : AddValuation ℚ_[p] (WithTop ℚ), ¬ v.IsPadicNormalized p := by
  refine ⟨(Padic.addValuation (p := p)).toRatScaled 2 two_pos, fun h ↦ ?_⟩
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [isPadicNormalized_iff, toRatScaled_apply, Padic.addValuation.apply hp0, Padic.valuation_p,
    WithTop.map_coe] at h
  have h21 : (2 : ℚ) = 1 := by simpa using WithTop.coe_injective h
  norm_num at h21

/-- Non-vacuity witness for `IsValIntegral` on $\mathbb{Q}_p$. -/
theorem exists_isValIntegral_padic : ∃ x : ℚ_[p], (padicRat p).IsValIntegral x :=
  ⟨1, (padicRat p).isValIntegral_one⟩

/-- Non-tautology witness for `IsValIntegral` on $\mathbb{Q}_p$: $p^{-1}$ is not integral. -/
theorem exists_not_isValIntegral_padic : ∃ x : ℚ_[p], ¬ (padicRat p).IsValIntegral x := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine ⟨(p : ℚ_[p])⁻¹, fun h ↦ ?_⟩
  rw [(padicRat p).isValIntegral_iff_ratVal_nonneg (inv_ne_zero hp0), ratVal_inv,
    ratVal_padicRat_prime] at h
  norm_num at h

/-- Non-vacuity witness for `IsValUnit` on $\mathbb{Q}_p$. -/
theorem exists_isValUnit_padic : ∃ x : ℚ_[p], (padicRat p).IsValUnit x :=
  ⟨1, (padicRat p).isValUnit_one⟩

/-- Non-tautology witness for `IsValUnit` on $\mathbb{Q}_p$: $p$ is a nonzero non-unit. -/
theorem exists_not_isValUnit_padic : ∃ x : ℚ_[p], x ≠ 0 ∧ ¬ (padicRat p).IsValUnit x :=
  ⟨(p : ℚ_[p]), Nat.cast_ne_zero.mpr hp.out.ne_zero,
    (isPadicNormalized_padicRat p).isValMaximal_natCast.not_isValUnit⟩

/-- Non-vacuity witness for `IsValMaximal` on $\mathbb{Q}_p$: $p$ lies in the maximal ideal. -/
theorem exists_isValMaximal_padic : ∃ x : ℚ_[p], x ≠ 0 ∧ (padicRat p).IsValMaximal x :=
  ⟨(p : ℚ_[p]), Nat.cast_ne_zero.mpr hp.out.ne_zero,
    (isPadicNormalized_padicRat p).isValMaximal_natCast⟩

/-- Non-tautology witness for `IsValMaximal` on $\mathbb{Q}_p$: $1$ is not maximal. -/
theorem exists_not_isValMaximal_padic : ∃ x : ℚ_[p], ¬ (padicRat p).IsValMaximal x :=
  ⟨1, (padicRat p).not_isValMaximal_one⟩

end PadicRat

/-! ### 3. Ultrametric inequality and quadratic-root slope lemmas -/

section Ultrametric
variable {E : Type*} [Ring E]

/-- If two elements have distinct additive valuations, their sum is nonzero. -/
theorem add_ne_zero_of_ne {Γ₀ : Type*} [LinearOrderedAddCommMonoidWithTop Γ₀]
    (v : AddValuation E Γ₀) {x y : E} (h : v x ≠ v y) : x + y ≠ 0 := by
  intro hxy
  exact h (by rw [eq_neg_of_add_eq_zero_left hxy, v.map_neg])

/-- Strict triangle equality: if $v(x) \ne v(y)$, then $v(x + y) = \min(v(x), v(y))$. -/
theorem map_add_eq_min_of_ne {Γ₀ : Type*} [LinearOrderedAddCommMonoidWithTop Γ₀]
    (v : AddValuation E Γ₀) {x y : E} (h : v x ≠ v y) : v (x + y) = min (v x) (v y) :=
  v.map_add_of_distinct_val h

end Ultrametric

section QuadraticSlopes
variable {E : Type*} [DivisionRing E] (v : AddValuation E (WithTop ℚ))

/-- Ultrametric inequality for `ratVal`: if $x, y, x + y \ne 0$, then
$\min(v(x), v(y)) \le v(x + y)$. -/
theorem min_le_ratVal_add {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (v.ratVal x) (v.ratVal y) ≤ v.ratVal (x + y) := by
  have h := v.map_add x y
  rw [← v.coe_ratVal_of_ne_zero hx, ← v.coe_ratVal_of_ne_zero hy,
    ← v.coe_ratVal_of_ne_zero hxy, ← WithTop.coe_min, WithTop.coe_le_coe] at h
  exact h

/-- Strict triangle equality for `ratVal`: if $x, y \ne 0$ have distinct rational valuations,
then $x + y \ne 0$ and $v(x + y) = \min(v(x), v(y))$. -/
theorem ratVal_add_eq_min_of_ne {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : v.ratVal x ≠ v.ratVal y) :
    x + y ≠ 0 ∧ v.ratVal (x + y) = min (v.ratVal x) (v.ratVal y) := by
  have hvne : v x ≠ v y := by
    intro heq
    rw [← v.coe_ratVal_of_ne_zero hx, ← v.coe_ratVal_of_ne_zero hy] at heq
    exact hne (WithTop.coe_injective heq)
  have hxy : x + y ≠ 0 := v.add_ne_zero_of_ne hvne
  refine ⟨hxy, ?_⟩
  have hmin := v.map_add_eq_min_of_ne hvne
  rw [← v.coe_ratVal_of_ne_zero hxy, ← v.coe_ratVal_of_ne_zero hx, ← v.coe_ratVal_of_ne_zero hy,
    ← WithTop.coe_min] at hmin
  exact WithTop.coe_injective hmin

/-- If $\varepsilon_0, \varepsilon_1 \ne 0$ have unit sum, then
$\min(v(\varepsilon_0), v(\varepsilon_1)) \le 0$. -/
theorem min_ratVal_le_zero_of_isValUnit_add {ε₀ ε₁ : E} (hε₀ : ε₀ ≠ 0) (hε₁ : ε₁ ≠ 0)
    (hunit : v.IsValUnit (ε₀ + ε₁)) : min (v.ratVal ε₀) (v.ratVal ε₁) ≤ 0 := by
  have h := v.min_le_ratVal_add hε₀ hε₁ hunit.ne_zero
  rwa [hunit.ratVal_eq_zero] at h

/-- If $\varepsilon_0, \varepsilon_1 \ne 0$ have unit sum and nonnegative product valuation
$v(\varepsilon_0 \varepsilon_1) \ge 0$, then $\min(v(\varepsilon_0), v(\varepsilon_1)) = 0$ and
$\max(v(\varepsilon_0), v(\varepsilon_1)) = v(\varepsilon_0 \varepsilon_1)$. -/
theorem min_ratVal_eq_zero_of_isValUnit_add_of_nonneg_mul {ε₀ ε₁ : E}
    (hε₀ : ε₀ ≠ 0) (hε₁ : ε₁ ≠ 0) (hunit : v.IsValUnit (ε₀ + ε₁))
    (hmul : 0 ≤ v.ratVal (ε₀ * ε₁)) :
    min (v.ratVal ε₀) (v.ratVal ε₁) = 0 ∧
      max (v.ratVal ε₀) (v.ratVal ε₁) = v.ratVal (ε₀ * ε₁) := by
  have hsum : v.ratVal (ε₀ * ε₁) = v.ratVal ε₀ + v.ratVal ε₁ := v.ratVal_mul_of_ne_zero hε₀ hε₁
  have hle := v.min_ratVal_le_zero_of_isValUnit_add hε₀ hε₁ hunit
  have hmin0 : min (v.ratVal ε₀) (v.ratVal ε₁) = 0 := by
    by_contra hne0
    have hlt : min (v.ratVal ε₀) (v.ratVal ε₁) < 0 := lt_of_le_of_ne hle hne0
    have hne : v.ratVal ε₀ ≠ v.ratVal ε₁ := fun heq ↦ by
      rw [heq, min_self] at hlt; rw [hsum, heq] at hmul; linarith
    have heqmin := (v.ratVal_add_eq_min_of_ne hε₀ hε₁ hne).2
    rw [hunit.ratVal_eq_zero] at heqmin; linarith
  refine ⟨hmin0, ?_⟩
  have hminmax := min_add_max (v.ratVal ε₀) (v.ratVal ε₁)
  linarith

/-- If $\varepsilon_0, \varepsilon_1 \ne 0$ satisfy $v(\varepsilon_0 + \varepsilon_1) > 0$ and
$v(\varepsilon_0 \varepsilon_1) > 0$, then $v(\varepsilon_0) > 0$ and $v(\varepsilon_1) > 0$. -/
theorem pos_ratVal_of_isValMaximal_add_pos_mul {ε₀ ε₁ : E} (hε₀ : ε₀ ≠ 0) (hε₁ : ε₁ ≠ 0)
    (hmax : v.IsValMaximal (ε₀ + ε₁)) (hmul : 0 < v.ratVal (ε₀ * ε₁)) :
    0 < v.ratVal ε₀ ∧ 0 < v.ratVal ε₁ := by
  have hsum : v.ratVal (ε₀ * ε₁) = v.ratVal ε₀ + v.ratVal ε₁ := v.ratVal_mul_of_ne_zero hε₀ hε₁
  have hmin_pos : 0 < min (v.ratVal ε₀) (v.ratVal ε₁) := by
    by_contra hle
    push Not at hle
    have hne : v.ratVal ε₀ ≠ v.ratVal ε₁ := fun heq ↦ by
      rw [heq, min_self] at hle; rw [hsum, heq] at hmul; linarith
    obtain ⟨hadd_ne, hadd_val⟩ := v.ratVal_add_eq_min_of_ne hε₀ hε₁ hne
    have hpos : 0 < v.ratVal (ε₀ + ε₁) := (v.isValMaximal_iff_ratVal_pos hadd_ne).mp hmax
    linarith
  exact lt_min_iff.mp hmin_pos

/-- Under $v(\varepsilon_0 + \varepsilon_1) > 0$ and $v(\varepsilon_0 \varepsilon_1) > 0$ for
$\varepsilon_0, \varepsilon_1 \ne 0$, both valuations are strictly less than
$v(\varepsilon_0 \varepsilon_1)$. -/
theorem ratVal_lt_mul_of_isValMaximal_add_pos_mul {ε₀ ε₁ : E} (hε₀ : ε₀ ≠ 0) (hε₁ : ε₁ ≠ 0)
    (hmax : v.IsValMaximal (ε₀ + ε₁)) (hmul : 0 < v.ratVal (ε₀ * ε₁)) :
    v.ratVal ε₀ < v.ratVal (ε₀ * ε₁) ∧ v.ratVal ε₁ < v.ratVal (ε₀ * ε₁) := by
  obtain ⟨h0, h1⟩ := v.pos_ratVal_of_isValMaximal_add_pos_mul hε₀ hε₁ hmax hmul
  rw [v.ratVal_mul_of_ne_zero hε₀ hε₁]
  exact ⟨lt_add_of_pos_right _ h1, lt_add_of_pos_left _ h0⟩

end QuadraticSlopes

section QuadraticWitnesses
variable (p : ℕ) [hp : Fact p.Prime]

/-- Active witness on $\mathbb{Q}_p$ for `min_ratVal_eq_zero_of_isValUnit_add_of_nonneg_mul`:
$\varepsilon_0 = 1$, $\varepsilon_1 = p$ have unit sum $1 + p$ and product valuation $1 \ge 0$. -/
theorem exists_unit_add_nonneg_mul_padic :
    ∃ ε₀ ε₁ : ℚ_[p], ε₀ ≠ 0 ∧ ε₁ ≠ 0 ∧ (padicRat p).IsValUnit (ε₀ + ε₁) ∧
      0 ≤ (padicRat p).ratVal (ε₀ * ε₁) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine ⟨1, (p : ℚ_[p]), one_ne_zero, hp0, ?_, ?_⟩
  · exact (padicRat p).isValUnit_one.add_of_isValMaximal
      (isPadicNormalized_padicRat p).isValMaximal_natCast
  · rw [one_mul, ratVal_padicRat_prime]; norm_num

/-- Sharpness witness on $\mathbb{Q}_p$: dropping `0 ≤ v.ratVal (ε₀ * ε₁)` allows negative minimum
valuation, witnessed by $\varepsilon_0 = p^{-1}$ and $\varepsilon_1 = 1 - p^{-1}$. -/
theorem exists_unit_add_neg_mul_min_lt_zero_padic :
    ∃ ε₀ ε₁ : ℚ_[p], ε₀ ≠ 0 ∧ ε₁ ≠ 0 ∧ (padicRat p).IsValUnit (ε₀ + ε₁) ∧
      min ((padicRat p).ratVal ε₀) ((padicRat p).ratVal ε₁) < 0 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hinv0 : (p : ℚ_[p])⁻¹ ≠ 0 := inv_ne_zero hp0
  have hval_inv : (padicRat p).ratVal (p : ℚ_[p])⁻¹ = -1 := by
    rw [ratVal_inv, ratVal_padicRat_prime]
  have hne : (padicRat p).ratVal 1 ≠ (padicRat p).ratVal (-(p : ℚ_[p])⁻¹) := by
    rw [ratVal_one, ratVal_neg, hval_inv]; norm_num
  obtain ⟨h1_ne, _⟩ := (padicRat p).ratVal_add_eq_min_of_ne one_ne_zero (neg_ne_zero.mpr hinv0) hne
  refine ⟨(p : ℚ_[p])⁻¹, 1 + -(p : ℚ_[p])⁻¹, hinv0, h1_ne, ?_, ?_⟩
  · rw [add_comm (p : ℚ_[p])⁻¹, add_assoc, neg_add_cancel, add_zero]
    exact (padicRat p).isValUnit_one
  · exact lt_of_le_of_lt (min_le_left _ _) (by rw [hval_inv]; norm_num)

/-- Active witness on $\mathbb{Q}_p$ for `pos_ratVal_of_isValMaximal_add_pos_mul`:
$\varepsilon_0 = p$, $\varepsilon_1 = p$ satisfy $v(p + p) > 0$ and $v(p \cdot p) = 2 > 0$. -/
theorem exists_maximal_add_pos_mul_padic :
    ∃ ε₀ ε₁ : ℚ_[p], ε₀ ≠ 0 ∧ ε₁ ≠ 0 ∧ (padicRat p).IsValMaximal (ε₀ + ε₁) ∧
      0 < (padicRat p).ratVal (ε₀ * ε₁) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hmaxp := (isPadicNormalized_padicRat p).isValMaximal_natCast
  refine ⟨(p : ℚ_[p]), (p : ℚ_[p]), hp0, hp0, hmaxp.add hmaxp, ?_⟩
  rw [(padicRat p).ratVal_mul_of_ne_zero hp0 hp0, ratVal_padicRat_prime]; norm_num

/-- Sharpness witness on $\mathbb{Q}_p$: weakening `0 < v.ratVal (ε₀ * ε₁)` to `0 ≤` fails,
witnessed by $\varepsilon_0 = 1$ and $\varepsilon_1 = -1$ ($v(1 + (-1)) = \top$, $v(-1) = 0$). -/
theorem exists_maximal_add_zero_mul_not_pos_padic :
    ∃ ε₀ ε₁ : ℚ_[p], ε₀ ≠ 0 ∧ ε₁ ≠ 0 ∧ (padicRat p).IsValMaximal (ε₀ + ε₁) ∧
      (padicRat p).ratVal (ε₀ * ε₁) = 0 ∧ ¬ (0 < (padicRat p).ratVal ε₀) := by
  refine ⟨1, -1, one_ne_zero, neg_ne_zero.mpr one_ne_zero, ?_, ?_, ?_⟩
  · rw [add_neg_cancel]; exact (padicRat p).isValMaximal_zero
  · rw [one_mul, ratVal_neg, ratVal_one]
  · rw [ratVal_one]; exact lt_irrefl 0

end QuadraticWitnesses

end AddValuation
