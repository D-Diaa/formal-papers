module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Ordered Exponential Maps, Convexity, Growth Bounds, and Root Divisibility

This module develops the algebraic and order-theoretic foundations of tangent-bounded additive
characters and ordered exponential maps on linearly ordered fields:

- Nonvanishing and strict positivity of additive characters on ordered fields
  (`AddChar.apply_ne_zero`, `AddChar.apply_pos`).
- Tangent-bounded additive characters (`AddChar.IsTangentBounded`) and ordered exponential maps
  (`AddChar.IsOrderedExp`), strict tangent inequality (`AddChar.IsTangentBounded.one_add_lt`),
  strict monotonicity, injectivity, strict convexity (`AddChar.IsTangentBounded.strictConvex`),
  and explicit super-polynomial power growth bounds (`AddChar.IsTangentBounded.pow_div_lt`,
  `AddChar.IsTangentBounded.mul_pow_lt`).
- Exact image characterization (`AddChar.IsOrderedExp.range_eq_Ioi`), the induced order isomorphism
  onto $(0, \infty)$ (`AddChar.orderedExpIso`), multiplicative root divisibility
  (`AddChar.IsOrderedExp.exists_pos_pow_eq`), and concrete positive and negative separation
  witnesses on $\mathbb{R}$ and $\mathbb{Q}$ (`AddChar.realExpAddChar`,
  `AddChar.isOrderedExp_realExpAddChar`, `AddChar.not_isTangentBounded_one`,
  `AddChar.not_exists_isOrderedExp_rat`).

## Main declarations

- `AddChar.IsTangentBounded`, `AddChar.IsOrderedExp`: tangent-bounded additive characters and
  ordered exponential homomorphisms on linearly ordered fields.
- `AddChar.IsTangentBounded.strictMono`, `AddChar.IsTangentBounded.strictConvex`,
  `AddChar.IsTangentBounded.pow_div_lt`, `AddChar.IsTangentBounded.mul_pow_lt`: monotonicity,
  strict convexity, and super-polynomial domination.
- `AddChar.orderedExpIso`, `AddChar.IsOrderedExp.exists_pos_pow_eq`: order isomorphism
  $K \simeq_o (0, \infty)$ and multiplicative root divisibility.
- `AddChar.realExpAddChar`, `AddChar.isOrderedExp_realExpAddChar`,
  `AddChar.not_exists_isOrderedExp_rat`: concrete witnesses on $\mathbb{R}$ and obstruction on
  $\mathbb{Q}$.
-/

@[expose] public section

namespace AddChar

section Nonzero

variable {A M₀ : Type*} [AddGroup A] [MonoidWithZero M₀] [Nontrivial M₀]

/-- Every additive character from an additive group into a nontrivial monoid with zero takes
exclusively nonzero values. -/
theorem apply_ne_zero (ψ : AddChar A M₀) (a : A) : ψ a ≠ 0 :=
  (ψ.val_isUnit a).ne_zero

end Nonzero

section OrderedFieldDefs

variable {K : Type*} [Field K] [LinearOrder K]

/-- An additive character $E : (K, +) \to (K, \cdot)$ on a linearly ordered field satisfies the
tangent lower bound if $1 + x \le E(x)$ for every $x \in K$. -/
def IsTangentBounded (E : AddChar K K) : Prop :=
  ∀ x : K, 1 + x ≤ E x

/-- Definitional equality for `AddChar.IsTangentBounded`. -/
lemma isTangentBounded_def (E : AddChar K K) :
    E.IsTangentBounded = ∀ x : K, 1 + x ≤ E x :=
  rfl

/-- Unfolding equivalence for `AddChar.IsTangentBounded`. -/
@[simp, grind =]
lemma isTangentBounded_iff {E : AddChar K K} :
    E.IsTangentBounded ↔ ∀ x : K, 1 + x ≤ E x :=
  Iff.rfl

/-- An additive character $E : (K, +) \to (K, \cdot)$ on a linearly ordered field is an ordered
exponential map if $1 + x \le E(x)$ for all $x \in K$ and $(0, \infty) \subseteq \mathrm{range}\,E$.
-/
def IsOrderedExp (E : AddChar K K) : Prop :=
  E.IsTangentBounded ∧ Set.Ioi (0 : K) ⊆ Set.range E

/-- Definitional equality for `AddChar.IsOrderedExp`. -/
lemma isOrderedExp_def (E : AddChar K K) :
    E.IsOrderedExp = (E.IsTangentBounded ∧ Set.Ioi (0 : K) ⊆ Set.range E) :=
  rfl

/-- Unfolding equivalence for `AddChar.IsOrderedExp`. -/
@[simp, grind =]
lemma isOrderedExp_iff {E : AddChar K K} :
    E.IsOrderedExp ↔ E.IsTangentBounded ∧ Set.Ioi (0 : K) ⊆ Set.range E :=
  Iff.rfl

/-- Every ordered exponential map satisfies the tangent lower bound $1 + x \le E(x)$. -/
theorem IsOrderedExp.isTangentBounded {E : AddChar K K} (hE : E.IsOrderedExp) :
    E.IsTangentBounded :=
  hE.1

/-- Every ordered exponential map surjects onto $(0, \infty)$. -/
theorem IsOrderedExp.Ioi_subset_range {E : AddChar K K} (hE : E.IsOrderedExp) :
    Set.Ioi (0 : K) ⊆ Set.range E :=
  hE.2

end OrderedFieldDefs

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every additive character $E : K \to K$ on a linearly ordered field takes strictly positive
values, since $E(x) = E(x / 2)^2$ with $E(x / 2) \ne 0$. -/
theorem apply_pos (E : AddChar K K) (x : K) : 0 < E x := by
  have hhalf : E x = E (x / 2) * E (x / 2) := by
    rw [← E.map_add_eq_mul, add_halves]
  rw [hhalf]
  exact mul_self_pos.mpr (E.apply_ne_zero (x / 2))

/-- Strict tangent inequality: if $E$ satisfies $1 + y \le E(y)$ everywhere, then
$1 + x < E(x)$ for every $x \ne 0$. -/
theorem IsTangentBounded.one_add_lt {E : AddChar K K} (hE : E.IsTangentBounded)
    {x : K} (hx : x ≠ 0) : 1 + x < E x := by
  by_cases hle : 1 + x ≤ 0
  · exact hle.trans_lt (E.apply_pos x)
  · push Not at hle
    have hpos_half : 0 ≤ 1 + x / 2 := by linarith
    have htan_half : 1 + x / 2 ≤ E (x / 2) := hE (x / 2)
    have hsq_pos : 0 < (x / 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hx two_ne_zero)
    have hsq_le : (1 + x / 2) * (1 + x / 2) ≤ E (x / 2) * E (x / 2) :=
      mul_self_le_mul_self hpos_half htan_half
    have hhalf : E (x / 2) * E (x / 2) = E x := by
      rw [← E.map_add_eq_mul, add_halves]
    nlinarith

/-- Any tangent-bounded additive character on a linearly ordered field is strictly increasing. -/
theorem IsTangentBounded.strictMono {E : AddChar K K} (hE : E.IsTangentBounded) :
    StrictMono E := by
  intro x y hxy
  have hdiff : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
  have hgt : 1 < E (y - x) := by
    have h1 := hE.one_add_lt hdiff
    linarith
  calc E x
    _ = 1 * E x := (one_mul (E x)).symm
    _ < E (y - x) * E x := mul_lt_mul_of_pos_right hgt (E.apply_pos x)
    _ = E y := by rw [← E.map_add_eq_mul, sub_add_cancel]

/-- Any tangent-bounded additive character on a linearly ordered field is injective. -/
theorem IsTangentBounded.injective {E : AddChar K K} (hE : E.IsTangentBounded) :
    Function.Injective E :=
  hE.strictMono.injective

/-- Any tangent-bounded additive character on a linearly ordered field is strictly convex:
for $x \ne y$ and $0 < t < 1$, $E((1 - t)x + t y) < (1 - t) E(x) + t E(y)$. -/
theorem IsTangentBounded.strictConvex {E : AddChar K K} (hE : E.IsTangentBounded)
    {x y t : K} (hxy : x ≠ y) (ht0 : 0 < t) (ht1 : t < 1) :
    E ((1 - t) * x + t * y) < (1 - t) * E x + t * E y := by
  set z : K := (1 - t) * x + t * y
  have ht1' : 0 < 1 - t := sub_pos.mpr ht1
  have hxz_ne : x - z ≠ 0 := by
    have hxz_eq : x - z = t * (x - y) := by dsimp only [z]; ring
    rw [hxz_eq]
    exact mul_ne_zero ht0.ne' (sub_ne_zero.mpr hxy)
  have hyz_ne : y - z ≠ 0 := by
    have hyz_eq : y - z = (1 - t) * (y - x) := by dsimp only [z]; ring
    rw [hyz_eq]
    exact mul_ne_zero ht1'.ne' (sub_ne_zero.mpr hxy.symm)
  have hx_lt : (1 + (x - z)) * E z < E x := by
    calc (1 + (x - z)) * E z
      _ < E (x - z) * E z := mul_lt_mul_of_pos_right (hE.one_add_lt hxz_ne) (E.apply_pos z)
      _ = E x := by rw [← E.map_add_eq_mul, sub_add_cancel]
  have hy_lt : (1 + (y - z)) * E z < E y := by
    calc (1 + (y - z)) * E z
      _ < E (y - z) * E z := mul_lt_mul_of_pos_right (hE.one_add_lt hyz_ne) (E.apply_pos z)
      _ = E y := by rw [← E.map_add_eq_mul, sub_add_cancel]
  have hcomb : (1 - t) * ((1 + (x - z)) * E z) + t * ((1 + (y - z)) * E z) = E z := by
    dsimp only [z]
    ring
  linarith [mul_lt_mul_of_pos_left hx_lt ht1', mul_lt_mul_of_pos_left hy_lt ht0]

/-- Super-polynomial power lower bound: if $E$ is tangent-bounded, then for every $n \in \mathbb{N}$
and $x > 0$, $(x / (n + 1))^{n + 1} < E(x)$. -/
theorem IsTangentBounded.pow_div_lt {E : AddChar K K} (hE : E.IsTangentBounded)
    (n : ℕ) {x : K} (hx : 0 < x) :
    (x / ((n : K) + 1)) ^ (n + 1) < E x := by
  have hn_pos : (0 : K) < (n : K) + 1 := by positivity
  set u : K := x / ((n : K) + 1)
  have hu_pos : 0 < u := div_pos hx hn_pos
  have hu_lt : u < E u := by linarith [hE u]
  calc u ^ (n + 1)
    _ < (E u) ^ (n + 1) := pow_lt_pow_left₀ hu_lt hu_pos.le (Nat.succ_ne_zero n)
    _ = E ((n + 1) • u) := (E.map_nsmul_eq_pow (n + 1) u).symm
    _ = E x := by
      congr 1
      rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      exact mul_div_cancel₀ x hn_pos.ne'

/-- Explicit threshold super-polynomial domination: if $E$ is tangent-bounded, $M > 0$, and
$x > \max(1, M (n + 1)^{n + 1})$, then $M x^n < E(x)$. -/
theorem IsTangentBounded.mul_pow_lt {E : AddChar K K} (hE : E.IsTangentBounded)
    {M x : K} (n : ℕ) (hM : 0 < M) (hx : max 1 (M * ((n : K) + 1) ^ (n + 1)) < x) :
    M * x ^ n < E x := by
  have hn_pos : (0 : K) < (n : K) + 1 := by positivity
  have hpow_pos : (0 : K) < ((n : K) + 1) ^ (n + 1) := pow_pos hn_pos (n + 1)
  have hx_bound : M * ((n : K) + 1) ^ (n + 1) < x := (le_max_right 1 _).trans_lt hx
  have hx_pos : 0 < x := (mul_pos hM hpow_pos).trans hx_bound
  have hxn_pos : 0 < x ^ n := pow_pos hx_pos n
  have hstep : M * x ^ n < (x / ((n : K) + 1)) ^ (n + 1) := by
    rw [div_pow, lt_div_iff₀ hpow_pos]
    calc M * x ^ n * ((n : K) + 1) ^ (n + 1)
      _ = M * ((n : K) + 1) ^ (n + 1) * x ^ n := by ring
      _ < x * x ^ n := mul_lt_mul_of_pos_right hx_bound hxn_pos
      _ = x ^ (n + 1) := by rw [pow_succ']
  exact hstep.trans (hE.pow_div_lt n hx_pos)

/-- The range of any ordered exponential map on $K$ is exact: $\mathrm{range}\,E = (0, \infty)$. -/
theorem IsOrderedExp.range_eq_Ioi {E : AddChar K K} (hE : E.IsOrderedExp) :
    Set.range E = Set.Ioi (0 : K) :=
  Set.Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact E.apply_pos x) hE.Ioi_subset_range

/-- An ordered exponential map $E : K \to K$ induces an explicit order isomorphism from $(K, \le)$
onto $((0, \infty), \le)$. -/
noncomputable def orderedExpIso {E : AddChar K K} (hE : E.IsOrderedExp) :
    K ≃o Set.Ioi (0 : K) :=
  (hE.isTangentBounded.strictMono.orderIso E).trans (Set.orderIsoOfEq _ _ hE.range_eq_Ioi)

/-- Forward evaluation of `AddChar.orderedExpIso` at $x \in K$. -/
@[simp]
theorem orderedExpIso_apply {E : AddChar K K} (hE : E.IsOrderedExp) (x : K) :
    orderedExpIso hE x = ⟨E x, E.apply_pos x⟩ :=
  rfl

/-- Inverse evaluation of `AddChar.orderedExpIso` on an image element $E(x)$. -/
@[simp]
theorem orderedExpIso_symm_apply {E : AddChar K K} (hE : E.IsOrderedExp) (x : K) :
    (orderedExpIso hE).symm ⟨E x, E.apply_pos x⟩ = x := by
  simpa only [orderedExpIso_apply] using (orderedExpIso hE).symm_apply_apply x

/-- Applying $E$ after `(AddChar.orderedExpIso hE).symm` recovers $y \in (0, \infty)$. -/
@[simp]
theorem apply_orderedExpIso_symm {E : AddChar K K} (hE : E.IsOrderedExp)
    (y : Set.Ioi (0 : K)) :
    E ((orderedExpIso hE).symm y) = y.val := by
  simpa only [orderedExpIso_apply] using
    congrArg Subtype.val ((orderedExpIso hE).apply_symm_apply y)

/-- Multiplicative root divisibility of $(0, \infty)$: in any ordered field admitting an ordered
exponential map, every $y > 0$ has a positive $n$-th root for every nonzero $n \in \mathbb{N}$. -/
theorem IsOrderedExp.exists_pos_pow_eq {E : AddChar K K} (hE : E.IsOrderedExp)
    {y : K} (hy : 0 < y) {n : ℕ} (hn : n ≠ 0) :
    ∃ u : K, 0 < u ∧ u ^ n = y := by
  let x : K := (orderedExpIso hE).symm ⟨y, hy⟩ / (n : K)
  refine ⟨E x, E.apply_pos x, ?_⟩
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  calc (E x) ^ n
    _ = E (n • x) := (E.map_nsmul_eq_pow n x).symm
    _ = E ((orderedExpIso hE).symm ⟨y, hy⟩) := by
      congr 1
      rw [nsmul_eq_mul, mul_div_cancel₀ _ hnK]
    _ = y := apply_orderedExpIso_symm hE ⟨y, hy⟩

/-- On any linearly ordered field, the trivial additive character $1$ violates the tangent bound
$1 + x \le E(x)$. -/
theorem not_isTangentBounded_one : ¬ (1 : AddChar K K).IsTangentBounded := by
  intro h
  have h1 : (1 : K) + 1 ≤ (1 : AddChar K K) 1 := h 1
  rw [one_apply] at h1
  linarith

/-- On any linearly ordered field, the trivial additive character $1$ is not an ordered
exponential map. -/
theorem not_isOrderedExp_one : ¬ (1 : AddChar K K).IsOrderedExp :=
  fun h ↦ not_isTangentBounded_one h.isTangentBounded

end OrderedField

section RealAndRatWitnesses

/-- The standard real exponential function packaged as an additive character
$(\mathbb{R}, +) \to (\mathbb{R}, \cdot)$. -/
noncomputable def realExpAddChar : AddChar ℝ ℝ where
  toFun := Real.exp
  map_zero_eq_one' := Real.exp_zero
  map_add_eq_mul' := Real.exp_add

/-- Definitional equality for the underlying map of `AddChar.realExpAddChar`. -/
lemma realExpAddChar_def : (realExpAddChar : ℝ → ℝ) = Real.exp :=
  rfl

/-- Pointwise evaluation of `AddChar.realExpAddChar` as `Real.exp`. -/
@[simp, grind =]
lemma realExpAddChar_apply (x : ℝ) : realExpAddChar x = Real.exp x :=
  rfl

/-- The real exponential character satisfies the global tangent inequality $1 + x \le e^x$. -/
theorem isTangentBounded_realExpAddChar : realExpAddChar.IsTangentBounded := by
  intro x
  rw [realExpAddChar_apply, add_comm]
  exact Real.add_one_le_exp x

/-- The real exponential character is an ordered exponential map on $\mathbb{R}$. -/
theorem isOrderedExp_realExpAddChar : realExpAddChar.IsOrderedExp := by
  refine ⟨isTangentBounded_realExpAddChar, ?_⟩
  have hrange : Set.range (realExpAddChar : ℝ → ℝ) = Set.Ioi 0 := by
    simpa only [realExpAddChar_def] using Real.range_exp
  exact hrange.ge

/-- Negative witness on $\mathbb{R}$: the trivial additive character on $\mathbb{R}$ fails
`AddChar.IsTangentBounded`. -/
theorem not_isTangentBounded_one_real : ¬ (1 : AddChar ℝ ℝ).IsTangentBounded :=
  not_isTangentBounded_one

/-- Obstruction on $\mathbb{Q}$: the ordered field of rational numbers admits no ordered
exponential map, because $2 \in \mathbb{Q}_{>0}$ has no rational square root. -/
theorem not_exists_isOrderedExp_rat : ¬ ∃ E : AddChar ℚ ℚ, E.IsOrderedExp := by
  rintro ⟨E, hE⟩
  obtain ⟨u, _, hu⟩ := hE.exists_pos_pow_eq (y := (2 : ℚ)) zero_lt_two (n := 2) two_ne_zero
  have hnum_den : (u.num : ℚ) ^ 2 = 2 * (u.den : ℚ) ^ 2 := by
    have hmul : u * (u.den : ℚ) = u.num := Rat.mul_den_eq_num u
    calc (u.num : ℚ) ^ 2
      _ = u ^ 2 * (u.den : ℚ) ^ 2 := by rw [← hmul]; ring
      _ = 2 * (u.den : ℚ) ^ 2 := by rw [hu]
  have hint : u.num ^ 2 = 2 * (u.den : ℤ) ^ 2 := by
    exact_mod_cast hnum_den
  have hnat : u.num.natAbs ^ 2 = 2 * u.den ^ 2 := by
    have habs : (u.num.natAbs : ℤ) ^ 2 = 2 * (u.den : ℤ) ^ 2 := by
      rw [Int.natAbs_sq, hint]
    exact_mod_cast habs
  have hdvd_num : 2 ∣ u.num.natAbs :=
    Nat.Prime.dvd_of_dvd_pow (n := 2) Nat.prime_two ⟨u.den ^ 2, hnat⟩
  rcases hdvd_num with ⟨k, hk⟩
  have hden_sq : u.den ^ 2 = 2 * k ^ 2 := by
    have h4 : 4 * k ^ 2 = 2 * u.den ^ 2 := by
      calc 4 * k ^ 2
        _ = (2 * k) ^ 2 := by ring
        _ = 2 * u.den ^ 2 := by rw [← hk, hnat]
    omega
  have hdvd_den : 2 ∣ u.den :=
    Nat.Prime.dvd_of_dvd_pow (n := 2) Nat.prime_two ⟨k ^ 2, hden_sq⟩
  have hdvd_gcd : 2 ∣ Nat.gcd u.num.natAbs u.den :=
    Nat.dvd_gcd (hk ▸ dvd_mul_right 2 k) hdvd_den
  rw [u.reduced] at hdvd_gcd
  omega

end RealAndRatWitnesses

end AddChar
