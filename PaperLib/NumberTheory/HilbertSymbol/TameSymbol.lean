module

public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.NumberTheory.HilbertSymbol.Archimedean

/-!
# Steinberg Symbols and Milnor's Tame Symbol

Over an arbitrary field $K$, a **Steinberg symbol** $s : K^\times \times K^\times \to A$ into a
multiplicative commutative group $A$ is a bimultiplicative map satisfying $s(a, 1 - a) = 1$ whenever
$1 - a \neq 0$. Solvability of $b = x^2 - a y^2$ (`TauCeti.hilbertSymbol a b = 1`) forces $s(a, b)$
to be a square in $A$ in arbitrary characteristic. Over a discrete valuation ring $R$ with fraction
field $K$ and residue field $\kappa = R / \mathfrak{m}$, we construct the normalized discrete
additive valuation $v_R : K^\times \to \mathbb{Z}$ (`TauCeti.dvrAddVal`) and **Milnor's tame
symbol** $\partial_R : K^\times \times K^\times \to \kappa^\times$ (`TauCeti.tameSymbol`), and prove
its closed uniformizer formula, Steinberg symbol property, and squareness obstruction to
Hilbert-symbol triviality.

## Main declarations

- `TauCeti.IsSteinbergSymbol`, `TauCeti.isSteinbergSymbol_iff`,
  `TauCeti.IsSteinbergSymbol.map_neg_self`, `TauCeti.IsSteinbergSymbol.map_symm`,
  `TauCeti.IsSteinbergSymbol.map_self`, `TauCeti.IsSteinbergSymbol.map_self_sq`,
  `TauCeti.IsSteinbergSymbol.isSquare_of_hilbertSymbol_eq_one`,
  `TauCeti.IsSteinbergSymbol.eq_one_of_hilbertSymbol_eq_one_of_sq_eq_one`,
  `TauCeti.IsSteinbergSymbol.eq_one_of_hilbertSymbol_eq_one`,
  `TauCeti.isSteinbergSymbol_hilbertSymbol_real`,
  `TauCeti.not_isSteinbergSymbol_const_neg_one_real`.
- `TauCeti.dvrAddVal`, `TauCeti.dvrAddVal_surjective`, `TauCeti.dvrAddVal_eq_of_irreducible`,
  `TauCeti.dvrAddVal_eq_zero_iff_mem_range_units_map`, `TauCeti.tameUnit`, `TauCeti.tameSymbol`,
  `TauCeti.tameSymbol_of_irreducible`, `TauCeti.isSteinbergSymbol_tameSymbol`,
  `TauCeti.isSquare_tameSymbol_of_hilbertSymbol_eq_one`,
  `TauCeti.hilbertSymbol_eq_neg_one_of_not_isSquare_tameSymbol`.
-/

public section

open scoped WithZero

namespace TauCeti

/-! ### Steinberg Symbols, Milnor's Identities, and Universal Norm-Equation Squareness -/

section SteinbergSymbol

variable {K A : Type*} [Field K] [CommGroup A]

/-- A map $s : K^\times \times K^\times \to A$ into a multiplicative commutative group $A$ is a
**Steinberg symbol** if it is bimultiplicative and satisfies $s(a, 1 - a) = 1$ whenever
$1 - a \neq 0$ in $K$. -/
def IsSteinbergSymbol (s : Kˣ → Kˣ → A) : Prop :=
  (∀ a₁ a₂ b : Kˣ, s (a₁ * a₂) b = s a₁ b * s a₂ b) ∧
    (∀ a b₁ b₂ : Kˣ, s a (b₁ * b₂) = s a b₁ * s a b₂) ∧
    ∀ (a : Kˣ) (h : (1 : K) - a ≠ 0), s a (Units.mk0 (1 - a) h) = 1

/-- Explicit unfolding of `TauCeti.IsSteinbergSymbol`. -/
theorem isSteinbergSymbol_def (s : Kˣ → Kˣ → A) :
    IsSteinbergSymbol s =
      ((∀ a₁ a₂ b : Kˣ, s (a₁ * a₂) b = s a₁ b * s a₂ b) ∧
        (∀ a b₁ b₂ : Kˣ, s a (b₁ * b₂) = s a b₁ * s a b₂) ∧
        ∀ (a : Kˣ) (h : (1 : K) - a ≠ 0), s a (Units.mk0 (1 - a) h) = 1) := by rfl

/-- Over a field $K$ and a commutative group $A$, `TauCeti.IsSteinbergSymbol s` holds if and only if
$s : K^\times \to K^\times \to A$ is bimultiplicative and satisfies $s(a, 1 - a) = 1$ whenever
$1 - a \neq 0$ in $K$. -/
@[simp, grind =]
theorem isSteinbergSymbol_iff {s : Kˣ → Kˣ → A} :
    IsSteinbergSymbol s ↔
      (∀ a₁ a₂ b : Kˣ, s (a₁ * a₂) b = s a₁ b * s a₂ b) ∧
        (∀ a b₁ b₂ : Kˣ, s a (b₁ * b₂) = s a b₁ * s a b₂) ∧
        ∀ (a : Kˣ) (h : (1 : K) - a ≠ 0), s a (Units.mk0 (1 - a) h) = 1 := by rfl

namespace IsSteinbergSymbol

variable {s : Kˣ → Kˣ → A}

/-- Left multiplicativity of a Steinberg symbol: $s(a_1 a_2, b) = s(a_1, b) s(a_2, b)$. -/
theorem map_mul_left (hs : IsSteinbergSymbol s) (a₁ a₂ b : Kˣ) :
    s (a₁ * a₂) b = s a₁ b * s a₂ b := hs.1 a₁ a₂ b

/-- Right multiplicativity of a Steinberg symbol: $s(a, b_1 b_2) = s(a, b_1) s(a, b_2)$. -/
theorem map_mul_right (hs : IsSteinbergSymbol s) (a b₁ b₂ : Kˣ) :
    s a (b₁ * b₂) = s a b₁ * s a b₂ := hs.2.1 a b₁ b₂

/-- The Steinberg relation $s(a, 1 - a) = 1$ for $1 - a \neq 0$ in $K$. -/
theorem map_steinberg (hs : IsSteinbergSymbol s) (a : Kˣ) (h : (1 : K) - a ≠ 0) :
    s a (Units.mk0 (1 - a) h) = 1 := hs.2.2 a h

private def homLeft (hs : IsSteinbergSymbol s) (b : Kˣ) : Kˣ →* A :=
  MonoidHom.mk' (fun a ↦ s a b) (fun a₁ a₂ ↦ hs.map_mul_left a₁ a₂ b)

private def homRight (hs : IsSteinbergSymbol s) (a : Kˣ) : Kˣ →* A :=
  MonoidHom.mk' (fun b ↦ s a b) (fun b₁ b₂ ↦ hs.map_mul_right a b₁ b₂)

/-- A Steinberg symbol sends $1$ in its first argument to $1$. -/
theorem map_one_left (hs : IsSteinbergSymbol s) (b : Kˣ) : s 1 b = 1 := (hs.homLeft b).map_one

/-- A Steinberg symbol sends $1$ in its second argument to $1$. -/
theorem map_one_right (hs : IsSteinbergSymbol s) (a : Kˣ) : s a 1 = 1 := (hs.homRight a).map_one

/-- Inverting the first argument of a Steinberg symbol inverts its value. -/
theorem map_inv_left (hs : IsSteinbergSymbol s) (a b : Kˣ) : s a⁻¹ b = (s a b)⁻¹ :=
  (hs.homLeft b).map_inv a

/-- Inverting the second argument of a Steinberg symbol inverts its value. -/
theorem map_inv_right (hs : IsSteinbergSymbol s) (a b : Kˣ) : s a b⁻¹ = (s a b)⁻¹ :=
  (hs.homRight a).map_inv b

/-- Integer power law in the first argument of a Steinberg symbol: $s(a^n, b) = s(a, b)^n$. -/
theorem map_zpow_left (hs : IsSteinbergSymbol s) (a b : Kˣ) (n : ℤ) : s (a ^ n) b = s a b ^ n :=
  (hs.homLeft b).map_zpow a n

/-- Integer power law in the second argument of a Steinberg symbol: $s(a, b^n) = s(a, b)^n$. -/
theorem map_zpow_right (hs : IsSteinbergSymbol s) (a b : Kˣ) (n : ℤ) : s a (b ^ n) = s a b ^ n :=
  (hs.homRight a).map_zpow b n

/-- Natural power law in the first argument of a Steinberg symbol: $s(a^n, b) = s(a, b)^n$. -/
theorem map_pow_left (hs : IsSteinbergSymbol s) (a b : Kˣ) (n : ℕ) : s (a ^ n) b = s a b ^ n :=
  (hs.homLeft b).map_pow a n

/-- Natural power law in the second argument of a Steinberg symbol: $s(a, b^n) = s(a, b)^n$. -/
theorem map_pow_right (hs : IsSteinbergSymbol s) (a b : Kˣ) (n : ℕ) : s a (b ^ n) = s a b ^ n :=
  (hs.homRight a).map_pow b n

/-- Milnor's anti-diagonal identity $s(a, -a) = 1$ in arbitrary characteristic. -/
theorem map_neg_self (hs : IsSteinbergSymbol s) (a : Kˣ) : s a (-a) = 1 := by
  by_cases ha1 : a = 1
  · subst ha1; exact hs.map_one_left (-1)
  · have h1 : (1 : K) - a ≠ 0 := sub_ne_zero.mpr fun h ↦ ha1 (Units.ext h.symm)
    have ha_inv : a⁻¹ ≠ 1 := inv_ne_one.mpr ha1
    have h2 : (1 : K) - (a⁻¹ : Kˣ) ≠ 0 := sub_ne_zero.mpr fun h ↦ ha_inv (Units.ext h.symm)
    have hunit : Units.mk0 ((1 : K) - a) h1 = -a * Units.mk0 ((1 : K) - (a⁻¹ : Kˣ)) h2 := by
      ext
      simp only [Units.val_mk0, Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val]
      rw [neg_mul, mul_sub, mul_one, mul_inv_cancel₀ a.ne_zero]; ring
    have hst1 := hs.map_steinberg a h1
    have hst2 := hs.map_steinberg a⁻¹ h2
    rw [hs.map_inv_left, inv_eq_one] at hst2
    rw [hunit, hs.map_mul_right, hst2, mul_one] at hst1
    exact hst1

/-- Skew-symmetry of a Steinberg symbol: $s(b, a) = s(a, b)^{-1}$. -/
theorem map_symm (hs : IsSteinbergSymbol s) (a b : Kˣ) : s b a = (s a b)⁻¹ := by
  have hab := hs.map_neg_self (a * b)
  rw [hs.map_mul_left, show -(a * b) = -a * b from Units.ext (by simp),
    hs.map_mul_right a (-a) b, hs.map_neg_self, one_mul,
    show -a * b = a * -b from Units.ext (by simp),
    hs.map_mul_right b a (-b), hs.map_neg_self, mul_one] at hab
  exact mul_left_cancel (hab.trans (mul_inv_cancel (s a b)).symm)

/-- Diagonal identity for a Steinberg symbol: $s(a, a) = s(a, -1)$. -/
theorem map_self (hs : IsSteinbergSymbol s) (a : Kˣ) : s a a = s a (-1) := by
  have hneg : s a (-1) * s a a = 1 := by
    rw [← hs.map_mul_right, show (-1 : Kˣ) * a = -a from Units.ext (by simp)]
    exact hs.map_neg_self a
  have hsq : s a (-1) * s a (-1) = 1 := by
    rw [← hs.map_mul_right, show (-1 : Kˣ) * -1 = 1 from Units.ext (by simp)]
    exact hs.map_one_right a
  exact mul_left_cancel (hneg.trans hsq.symm)

/-- Every diagonal value of a Steinberg symbol has order dividing $2$: $s(a, a)^2 = 1$. -/
theorem map_self_sq (hs : IsSteinbergSymbol s) (a : Kˣ) : s a a ^ 2 = 1 := by
  rw [hs.map_self, ← hs.map_pow_right, show (-1 : Kˣ) ^ 2 = 1 from Units.ext (by simp)]
  exact hs.map_one_right a

/-- **Universal Norm-Equation Squareness for Steinberg Symbols**: over any field $K$ (of arbitrary
characteristic), $(a, b)_K = 1$ implies that $s(a, b)$ is a square in $A$. -/
theorem isSquare_of_hilbertSymbol_eq_one (hs : IsSteinbergSymbol s) {a b : Kˣ}
    (h : hilbertSymbol a b = 1) : IsSquare (s a b) := by
  obtain ⟨x, y, hxy⟩ := (hilbertSymbol_eq_one_iff a b).mp h
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by rintro rfl; exact b.ne_zero (by simp [hy] at hxy)
    let ux : Kˣ := Units.mk0 x hx
    have hb : b = ux ^ 2 := Units.ext (by simpa [ux, hy] using hxy)
    exact ⟨s a ux, by rw [hb, hs.map_pow_right, sq]⟩
  · by_cases hx : x = 0
    · let uy : Kˣ := Units.mk0 y hy
      have hb : b = -a * uy ^ 2 := Units.ext (by simpa [uy, hx] using hxy)
      exact ⟨s a uy, by rw [hb, hs.map_mul_right, hs.map_neg_self, one_mul, hs.map_pow_right, sq]⟩
    · let ux : Kˣ := Units.mk0 x hx
      let uy : Kˣ := Units.mk0 y hy
      let d : Kˣ := uy * ux⁻¹
      let e : Kˣ := b * (ux⁻¹) ^ 2
      have hc : (1 : K) - (a * d ^ 2 : Kˣ) = (e : K) := by
        simp only [d, e, ux, uy, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
          Units.val_mk0]
        rw [hxy]; field_simp [hx]
      have hc0 : (1 : K) - (a * d ^ 2 : Kˣ) ≠ 0 := hc ▸ e.ne_zero
      have hmk : Units.mk0 ((1 : K) - (a * d ^ 2 : Kˣ)) hc0 = e := Units.ext hc
      have hst := hs.map_steinberg (a * d ^ 2) hc0
      rw [hmk, hs.map_mul_left, hs.map_pow_left] at hst
      have hsae : s a e = (s d e)⁻¹ ^ 2 := by
        apply mul_right_cancel (b := s d e ^ 2)
        rw [hst, ← mul_pow, inv_mul_cancel, one_pow]
      have hbe : b = e * ux ^ 2 := by ext; simp [e, ux, mul_assoc]
      refine ⟨(s d e)⁻¹ * s a ux, ?_⟩
      rw [hbe, hs.map_mul_right, hs.map_pow_right, hsae, ← mul_pow, sq]

/-- If every element of $A$ has square $1$ and $s$ is a Steinberg symbol, then $(a, b)_K = 1$
implies $s(a, b) = 1$. -/
theorem eq_one_of_hilbertSymbol_eq_one_of_sq_eq_one (hs : IsSteinbergSymbol s)
    (hA : ∀ g : A, g ^ 2 = 1) {a b : Kˣ} (h : hilbertSymbol a b = 1) : s a b = 1 := by
  obtain ⟨g, hg⟩ := hs.isSquare_of_hilbertSymbol_eq_one h
  rw [hg, ← sq]; exact hA g

/-- Any $\mathbb{Z}^\times$-valued Steinberg symbol trivializes whenever $(a, b)_K = 1$. -/
theorem eq_one_of_hilbertSymbol_eq_one {s : Kˣ → Kˣ → ℤˣ} (hs : IsSteinbergSymbol s) {a b : Kˣ}
    (h : hilbertSymbol a b = 1) : s a b = 1 :=
  hs.eq_one_of_hilbertSymbol_eq_one_of_sq_eq_one
    (fun g ↦ by rcases Int.units_eq_one_or g with rfl | rfl <;> rfl) h

end IsSteinbergSymbol

/-- Non-vacuity witness: the real Hilbert symbol `hilbertSymbol (K := ℝ)` is a Steinberg symbol. -/
theorem isSteinbergSymbol_hilbertSymbol_real : IsSteinbergSymbol (hilbertSymbol (K := ℝ)) :=
  ⟨hilbertSymbol_real_mul_left, hilbertSymbol_real_mul_right, hilbertSymbol_one_sub⟩

/-- Non-tautology witness: the constant map $(a, b) \mapsto -1$ on $\mathbb{R}^\times$ is not a
Steinberg symbol. -/
theorem not_isSteinbergSymbol_const_neg_one_real :
    ¬ IsSteinbergSymbol (fun _ _ : ℝˣ ↦ (-1 : ℤˣ)) := fun hs ↦ by
  have h1 := hs.map_one_left 1; revert h1; decide

end SteinbergSymbol

/-! ### Discrete Additive Valuation and Milnor's Tame Symbol on a Discrete Valuation Ring -/

section DiscreteAdditiveValuation

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The normalized discrete additive valuation $v_R : K^\times \to \mathbb{Z}$ on the fraction
field $K$ of a discrete valuation ring $R$, sending uniformizers to $+1$. -/
noncomputable def dvrAddVal (a : Kˣ) : ℤ :=
  -(Multiplicative.toAdd (WithZero.unzero
    ((Valuation.ne_zero_iff ((IsDiscreteValuationRing.maximalIdeal R).valuation K)).mpr
      a.ne_zero)))

/-- Explicit unfolding of `TauCeti.dvrAddVal`. -/
theorem dvrAddVal_def (a : Kˣ) :
    dvrAddVal R a =
      -(Multiplicative.toAdd (WithZero.unzero
        ((Valuation.ne_zero_iff ((IsDiscreteValuationRing.maximalIdeal R).valuation K)).mpr
          a.ne_zero))) := by rfl

private lemma dvrAddVal_eq_neg_log (a : Kˣ) :
    dvrAddVal R a =
      -WithZero.log ((IsDiscreteValuationRing.maximalIdeal R).valuation K (a : K)) := by
  rw [dvrAddVal, WithZero.toAdd_unzero_eq_log]

/-- Over a discrete valuation ring $R$ with fraction field $K$, the discrete additive valuation
$v_R$ sends $1 \in K^\times$ to $0$. -/
@[simp, grind =]
theorem dvrAddVal_one : dvrAddVal R (1 : Kˣ) = 0 := by simp [dvrAddVal_eq_neg_log]

/-- Over a discrete valuation ring $R$ with fraction field $K$, the discrete additive valuation
is additive on products: $v_R(a b) = v_R(a) + v_R(b)$. -/
@[simp, grind =]
theorem dvrAddVal_mul (a b : Kˣ) : dvrAddVal R (a * b) = dvrAddVal R a + dvrAddVal R b := by
  have ha : (IsDiscreteValuationRing.maximalIdeal R).valuation K (a : K) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr a.ne_zero
  have hb : (IsDiscreteValuationRing.maximalIdeal R).valuation K (b : K) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr b.ne_zero
  rw [dvrAddVal_eq_neg_log, dvrAddVal_eq_neg_log, dvrAddVal_eq_neg_log, Units.val_mul,
    Valuation.map_mul, WithZero.log_mul ha hb, neg_add]

/-- Over a discrete valuation ring $R$ with fraction field $K$, the discrete additive valuation
negates under inversion: $v_R(a^{-1}) = -v_R(a)$. -/
@[simp, grind =]
theorem dvrAddVal_inv (a : Kˣ) : dvrAddVal R a⁻¹ = -dvrAddVal R a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← dvrAddVal_mul, inv_mul_cancel, dvrAddVal_one]

/-- Over a discrete valuation ring $R$ with fraction field $K$, natural powers satisfy
$v_R(a^n) = n v_R(a)$. -/
@[simp, grind =]
theorem dvrAddVal_pow (a : Kˣ) (n : ℕ) : dvrAddVal R (a ^ n) = n * dvrAddVal R a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, dvrAddVal_mul, ih]; push_cast; ring

/-- Over a discrete valuation ring $R$ with fraction field $K$, integer powers satisfy
$v_R(a^n) = n v_R(a)$. -/
@[simp, grind =]
theorem dvrAddVal_zpow (a : Kˣ) (n : ℤ) : dvrAddVal R (a ^ n) = n * dvrAddVal R a := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, dvrAddVal_pow]
  | negSucc n => rw [zpow_negSucc, dvrAddVal_inv, dvrAddVal_pow, Int.negSucc_eq]; push_cast; ring

/-- Every unit $u \in R^\times$ of a discrete valuation ring $R$ has discrete additive valuation
$v_R(\iota^\times(u)) = 0$ in the fraction field $K$. -/
@[simp, grind =]
theorem dvrAddVal_units_map (u : Rˣ) :
    dvrAddVal R (Units.map (algebraMap R K : R →* K) u) = 0 := by
  have hu : (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K u) = 1 := by
    change (algebraMap R K u) ∈
      MonoidHom.mker ((IsDiscreteValuationRing.maximalIdeal R).valuation K)
    rw [IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid]
    exact ⟨u, u.isUnit, rfl⟩
  simp [dvrAddVal_eq_neg_log, hu]

/-- Over a discrete valuation ring $R$ with fraction field $K$, $v_R(-1) = 0$. -/
@[grind =]
theorem dvrAddVal_neg_one : dvrAddVal R (-1 : Kˣ) = 0 := by
  rw [show (-1 : Kˣ) = Units.map (algebraMap R K : R →* K) (-1 : Rˣ) from Units.ext (by simp),
    dvrAddVal_units_map]

/-- Over a discrete valuation ring $R$ with fraction field $K$, negation preserves the discrete
additive valuation: $v_R(-a) = v_R(a)$. -/
@[simp, grind =]
theorem dvrAddVal_neg (a : Kˣ) : dvrAddVal R (-a) = dvrAddVal R a := by
  rw [show -a = (-1 : Kˣ) * a from Units.ext (by simp), dvrAddVal_mul, dvrAddVal_neg_one, zero_add]

/-- Every uniformizer (irreducible element) $\varpi \in R$ of a discrete valuation ring $R$ has
normalized discrete additive valuation $v_R(\iota(\varpi)) = 1$ in the fraction field $K$. -/
@[simp, grind =]
theorem dvrAddVal_irreducible {ϖ : R} (hϖ : Irreducible ϖ) (h : algebraMap R K ϖ ≠ 0) :
    dvrAddVal R (Units.mk0 (algebraMap R K ϖ) h) = 1 := by
  have hv : (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K ϖ) =
      WithZero.exp (-1 : ℤ) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hϖ.ne_zero hϖ.maximalIdeal_eq
  simp [dvrAddVal_eq_neg_log, hv]

/-- Over a discrete valuation ring $R$ with fraction field $K$, if
$a = \iota^\times(u) \iota(\varpi)^\alpha$ for $u \in R^\times$ and uniformizer $\varpi \in R$, then
$v_R(a) = \alpha$. -/
theorem dvrAddVal_eq_of_irreducible {ϖ : R} (hϖ : Irreducible ϖ) (h : algebraMap R K ϖ ≠ 0)
    (u : Rˣ) (α : ℤ) {a : Kˣ}
    (ha : a = Units.map (algebraMap R K : R →* K) u * Units.mk0 (algebraMap R K ϖ) h ^ α) :
    dvrAddVal R a = α := by
  rw [ha, dvrAddVal_mul, dvrAddVal_units_map, dvrAddVal_zpow, dvrAddVal_irreducible R hϖ h,
    mul_one, zero_add]

/-- The discrete additive valuation $v_R : K^\times \to \mathbb{Z}$ on the fraction field $K$ of a
discrete valuation ring $R$ is surjective. -/
theorem dvrAddVal_surjective : Function.Surjective (dvrAddVal R (K := K)) := fun n ↦ by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  exact ⟨Units.mk0 (algebraMap R K ϖ) hπ ^ n, by simp [dvrAddVal_irreducible R hϖ hπ]⟩

/-- Over a discrete valuation ring $R$ with fraction field $K$, a unit $c \in K^\times$ has
$v_R(c) = 0$ if and only if $c$ lies in the image of $R^\times \to K^\times$. -/
theorem dvrAddVal_eq_zero_iff_mem_range_units_map (c : Kˣ) :
    dvrAddVal R c = 0 ↔ ∃ u : Rˣ, Units.map (algebraMap R K : R →* K) u = c := by
  constructor
  · intro hc
    have hvc0 : (IsDiscreteValuationRing.maximalIdeal R).valuation K (c : K) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr c.ne_zero
    have hlog :
        WithZero.log ((IsDiscreteValuationRing.maximalIdeal R).valuation K (c : K)) = 0 := by
      rwa [dvrAddVal_eq_neg_log, neg_eq_zero] at hc
    have hmker : (c : K) ∈
        MonoidHom.mker ((IsDiscreteValuationRing.maximalIdeal R).valuation K) := by
      rw [MonoidHom.mem_mker, ← WithZero.exp_log hvc0, hlog, WithZero.exp_zero]
    rw [IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid] at hmker
    obtain ⟨r, hr, hrc⟩ := hmker
    have hr' : IsUnit r := hr
    exact ⟨hr'.unit, Units.ext (by rw [Units.coe_map, MonoidHom.coe_ofClass, hr'.unit_spec, hrc])⟩
  · rintro ⟨u, rfl⟩; exact dvrAddVal_units_map R u

/-- Over a discrete valuation ring $R$ with fraction field $K$, every element $c \in K^\times$ with
$v_R(c) = 0$ lifts to a unique unit of $R$. -/
theorem existsUnique_units_map_eq_of_dvrAddVal_eq_zero {c : Kˣ} (hc : dvrAddVal R c = 0) :
    ∃! u : Rˣ, Units.map (algebraMap R K : R →* K) u = c := by
  obtain ⟨u, hu⟩ := (dvrAddVal_eq_zero_iff_mem_range_units_map R c).mp hc
  exact ⟨u, hu, fun u' hu' ↦ Units.map_injective (IsFractionRing.injective R K) (hu'.trans hu.symm)⟩

end DiscreteAdditiveValuation

section TameSymbol

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

private lemma dvrAddVal_tameCombination_eq_zero (a b : Kˣ) :
    dvrAddVal R ((-1 : Kˣ) ^ (dvrAddVal R a * dvrAddVal R b) *
      a ^ dvrAddVal R b * b ^ (-dvrAddVal R a)) = 0 := by
  rw [dvrAddVal_mul, dvrAddVal_mul, dvrAddVal_zpow, dvrAddVal_neg_one, mul_zero, zero_add,
    dvrAddVal_zpow, dvrAddVal_zpow]; ring

/-- Over a discrete valuation ring $R$ with fraction field $K$, `TauCeti.tameUnit R K a b` is the
unique unit $u \in R^\times$ lifting $(-1)^{v_R(a) v_R(b)} a^{v_R(b)} b^{-v_R(a)}$. -/
noncomputable def tameUnit (a b : Kˣ) : Rˣ :=
  (existsUnique_units_map_eq_of_dvrAddVal_eq_zero R
    (dvrAddVal_tameCombination_eq_zero R K a b)).choose

/-- Defining specification of `TauCeti.tameUnit` in $K^\times$. -/
theorem tameUnit_spec (a b : Kˣ) :
    Units.map (algebraMap R K : R →* K) (tameUnit R K a b) =
      (-1 : Kˣ) ^ (dvrAddVal R a * dvrAddVal R b) *
        a ^ dvrAddVal R b * b ^ (-dvrAddVal R a) :=
  (existsUnique_units_map_eq_of_dvrAddVal_eq_zero R
    (dvrAddVal_tameCombination_eq_zero R K a b)).choose_spec.1

/-- Uniqueness characterization of `TauCeti.tameUnit`. -/
theorem tameUnit_eq_iff {a b : Kˣ} {u : Rˣ} :
    tameUnit R K a b = u ↔
      Units.map (algebraMap R K : R →* K) u =
        (-1 : Kˣ) ^ (dvrAddVal R a * dvrAddVal R b) *
          a ^ dvrAddVal R b * b ^ (-dvrAddVal R a) :=
  ⟨fun h ↦ h ▸ tameUnit_spec R K a b, fun hu ↦
    ((existsUnique_units_map_eq_of_dvrAddVal_eq_zero R
      (dvrAddVal_tameCombination_eq_zero R K a b)).choose_spec.2 u hu).symm⟩

/-- **Milnor's tame symbol** $\partial_R : K^\times \times K^\times \to \kappa^\times$ on a discrete
valuation ring $R$ with fraction field $K$ and residue field $\kappa = R / \mathfrak{m}$. -/
noncomputable def tameSymbol (a b : Kˣ) : (IsLocalRing.ResidueField R)ˣ :=
  Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) (tameUnit R K a b)

/-- Explicit unfolding of `TauCeti.tameSymbol` as the residue of `TauCeti.tameUnit`. -/
theorem tameSymbol_def (a b : Kˣ) :
    tameSymbol R K a b =
      Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) (tameUnit R K a b) := by
  rfl

/-- Evaluation of `TauCeti.tameSymbol` from any unit of $R$ lifting
$(-1)^{v_R(a) v_R(b)} a^{v_R(b)} b^{-v_R(a)}$ in $K^\times$. -/
theorem tameSymbol_eq_of_units_map {a b : Kˣ} {u : Rˣ}
    (hu : Units.map (algebraMap R K : R →* K) u =
      (-1 : Kˣ) ^ (dvrAddVal R a * dvrAddVal R b) *
        a ^ dvrAddVal R b * b ^ (-dvrAddVal R a)) :
    tameSymbol R K a b =
      Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u := by
  rw [tameSymbol_def, (tameUnit_eq_iff R K).mpr hu]

/-- Closed uniformizer formula for Milnor's tame symbol over a discrete valuation ring $R$ with
fraction field $K$: if $a = \iota^\times(u) \iota(\varpi)^\alpha$ and
$b = \iota^\times(w) \iota(\varpi)^\beta$ for uniformizer $\varpi \in R$, then
$\partial_R(a, b) = (-1)^{\alpha\beta} \bar{u}^\beta \bar{w}^{-\alpha}$. -/
theorem tameSymbol_of_irreducible {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0)
    {u w : Rˣ} {α β : ℤ} {a b : Kˣ}
    (ha : a = Units.map (algebraMap R K : R →* K) u * Units.mk0 (algebraMap R K ϖ) hπ ^ α)
    (hb : b = Units.map (algebraMap R K : R →* K) w * Units.mk0 (algebraMap R K ϖ) hπ ^ β) :
    tameSymbol R K a b =
      (-1) ^ (α * β) * Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u ^ β *
        Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) w ^ (-α) := by
  have hva : dvrAddVal R a = α := dvrAddVal_eq_of_irreducible R hϖ hπ u α ha
  have hvb : dvrAddVal R b = β := dvrAddVal_eq_of_irreducible R hϖ hπ w β hb
  set π : Kˣ := Units.mk0 (algebraMap R K ϖ) hπ
  have hlift : Units.map (algebraMap R K : R →* K) ((-1 : Rˣ) ^ (α * β) * u ^ β * w ^ (-α)) =
      (-1 : Kˣ) ^ (dvrAddVal R a * dvrAddVal R b) *
        a ^ dvrAddVal R b * b ^ (-dvrAddVal R a) := by
    have hneg1 : Units.map (algebraMap R K : R →* K) (-1 : Rˣ) = (-1 : Kˣ) := Units.ext (by simp)
    rw [hva, hvb, ha, hb, map_mul, map_mul, map_zpow, map_zpow, map_zpow, hneg1,
      mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul]
    have hcancel : π ^ (α * β) * π ^ (β * -α) = 1 := by
      rw [← zpow_add, show α * β + β * -α = 0 by ring, zpow_zero]
    calc
      (-1 : Kˣ) ^ (α * β) * (Units.map (algebraMap R K : R →* K) u) ^ β *
          (Units.map (algebraMap R K : R →* K) w) ^ (-α)
        = (-1 : Kˣ) ^ (α * β) * (Units.map (algebraMap R K : R →* K) u) ^ β *
            (Units.map (algebraMap R K : R →* K) w) ^ (-α) * (π ^ (α * β) * π ^ (β * -α)) := by
          rw [hcancel, mul_one]
      _ = (-1 : Kˣ) ^ (α * β) *
            ((Units.map (algebraMap R K : R →* K) u) ^ β * π ^ (α * β)) *
            ((Units.map (algebraMap R K : R →* K) w) ^ (-α) * π ^ (β * -α)) := by
          simp only [mul_assoc, mul_left_comm]
  rw [tameSymbol_eq_of_units_map R K hlift, map_mul, map_mul, map_zpow, map_zpow, map_zpow,
    show Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) (-1 : Rˣ) = -1 from
      Units.ext (by simp)]

/-- Over a discrete valuation ring $R$ with fraction field $K$, Milnor's tame symbol vanishes on
pairs of units of $R$: $\partial_R(\iota^\times(u), \iota^\times(w)) = 1$. -/
@[simp, grind =]
theorem tameSymbol_units_map (u w : Rˣ) :
    tameSymbol R K (Units.map (algebraMap R K : R →* K) u)
      (Units.map (algebraMap R K : R →* K) w) = 1 :=
  (tameSymbol_eq_of_units_map R K (u := 1) (by simp)).trans (map_one _)

/-- Over a discrete valuation ring $R$ with fraction field $K$, for any unit $u \in R^\times$ and
uniformizer $\varpi \in R$, $\partial_R(\iota^\times(u), \iota(\varpi)) = \bar{u}$. -/
@[simp, grind =]
theorem tameSymbol_unit_irreducible (u : Rˣ) {ϖ : R} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ ≠ 0) :
    tameSymbol R K (Units.map (algebraMap R K : R →* K) u) (Units.mk0 (algebraMap R K ϖ) hπ) =
      Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u := by
  have ha : Units.map (algebraMap R K : R →* K) u =
      Units.map (algebraMap R K : R →* K) u * Units.mk0 (algebraMap R K ϖ) hπ ^ (0 : ℤ) := by simp
  have hb : Units.mk0 (algebraMap R K ϖ) hπ =
      Units.map (algebraMap R K : R →* K) (1 : Rˣ) *
        Units.mk0 (algebraMap R K ϖ) hπ ^ (1 : ℤ) := by simp
  rw [tameSymbol_of_irreducible R K hϖ hπ ha hb]; simp

/-- Over a discrete valuation ring $R$ with fraction field $K$, for any uniformizer $\varpi \in R$
and unit $w \in R^\times$, $\partial_R(\iota(\varpi), \iota^\times(w)) = \bar{w}^{-1}$. -/
@[simp, grind =]
theorem tameSymbol_irreducible_unit {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0)
    (w : Rˣ) :
    tameSymbol R K (Units.mk0 (algebraMap R K ϖ) hπ) (Units.map (algebraMap R K : R →* K) w) =
      (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) w)⁻¹ := by
  have ha : Units.mk0 (algebraMap R K ϖ) hπ =
      Units.map (algebraMap R K : R →* K) (1 : Rˣ) *
        Units.mk0 (algebraMap R K ϖ) hπ ^ (1 : ℤ) := by simp
  have hb : Units.map (algebraMap R K : R →* K) w =
      Units.map (algebraMap R K : R →* K) w * Units.mk0 (algebraMap R K ϖ) hπ ^ (0 : ℤ) := by simp
  rw [tameSymbol_of_irreducible R K hϖ hπ ha hb]; simp

/-- Over a discrete valuation ring $R$ with fraction field $K$, for any uniformizer $\varpi \in R$,
$\partial_R(\iota(\varpi), \iota(\varpi)) = -1$. -/
@[simp, grind =]
theorem tameSymbol_irreducible_self {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) :
    tameSymbol R K (Units.mk0 (algebraMap R K ϖ) hπ) (Units.mk0 (algebraMap R K ϖ) hπ) = -1 := by
  have ha : Units.mk0 (algebraMap R K ϖ) hπ =
      Units.map (algebraMap R K : R →* K) (1 : Rˣ) *
        Units.mk0 (algebraMap R K ϖ) hπ ^ (1 : ℤ) := by simp
  rw [tameSymbol_of_irreducible R K hϖ hπ ha ha]; simp

/-- Left multiplicativity of Milnor's tame symbol over a discrete valuation ring $R$ with fraction
field $K$. -/
theorem tameSymbol_mul_left (a₁ a₂ b : Kˣ) :
    tameSymbol R K (a₁ * a₂) b = tameSymbol R K a₁ b * tameSymbol R K a₂ b := by
  rw [tameSymbol_def R K a₁ b, tameSymbol_def R K a₂ b, ← map_mul]
  refine tameSymbol_eq_of_units_map R K ?_
  rw [map_mul, tameUnit_spec, tameUnit_spec, dvrAddVal_mul, add_mul, zpow_add, mul_zpow,
    neg_add, zpow_add]
  simp only [mul_assoc, mul_left_comm]

/-- Right multiplicativity of Milnor's tame symbol over a discrete valuation ring $R$ with fraction
field $K$. -/
theorem tameSymbol_mul_right (a b₁ b₂ : Kˣ) :
    tameSymbol R K a (b₁ * b₂) = tameSymbol R K a b₁ * tameSymbol R K a b₂ := by
  rw [tameSymbol_def R K a b₁, tameSymbol_def R K a b₂, ← map_mul]
  refine tameSymbol_eq_of_units_map R K ?_
  rw [map_mul, tameUnit_spec, tameUnit_spec, dvrAddVal_mul, mul_add, zpow_add, zpow_add, mul_zpow]
  simp only [mul_assoc, mul_left_comm, mul_comm]

/-- Anti-diagonal identity $\partial_R(a, -a) = 1$ for Milnor's tame symbol over a discrete
valuation ring $R$ with fraction field $K$. -/
theorem tameSymbol_neg_self (a : Kˣ) : tameSymbol R K a (-a) = 1 := by
  refine (tameSymbol_eq_of_units_map R K (u := 1) ?_).trans (map_one _)
  rw [map_one, dvrAddVal_neg, show -a = (-1 : Kˣ) * a from Units.ext (by simp), mul_zpow]
  generalize dvrAddVal R a = α
  have ha_cancel : a ^ α * a ^ (-α) = 1 := by rw [← zpow_add, add_neg_cancel, zpow_zero]
  have hpow : (-1 : Kˣ) ^ (α * α) * a ^ α * ((-1 : Kˣ) ^ (-α) * a ^ (-α)) =
      (-1 : Kˣ) ^ (α * α + -α) * (a ^ α * a ^ (-α)) := by
    rw [zpow_add]; simp only [mul_assoc, mul_left_comm, mul_comm]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, α * α + -α = 2 * m := by
    rcases Int.even_or_odd α with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  have hneg : (-1 : Kˣ) ^ (2 * m) = 1 := by
    rw [zpow_mul, show (-1 : Kˣ) ^ (2 : ℤ) = 1 from Units.ext (by simp), one_zpow]
  rw [hpow, ha_cancel, mul_one, hm, hneg]

private lemma tameSymbol_steinberg_of_pos {a : Kˣ} (ha : 0 < dvrAddVal R a)
    (h : (1 : K) - a ≠ 0) : tameSymbol R K a (Units.mk0 ((1 : K) - a) h) = 1 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  obtain ⟨α, u, ha_smul⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ a.ne_zero
  have ha_eq :
      a = Units.map (algebraMap R K : R →* K) u * Units.mk0 (algebraMap R K ϖ) hπ ^ α :=
    Units.ext (by simpa [Units.smul_def, Algebra.smul_def] using ha_smul)
  have hα_pos : 0 < α := dvrAddVal_eq_of_irreducible R hϖ hπ u α ha_eq ▸ ha
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, α = ((m + 1 : ℕ) : ℤ) := ⟨(α - 1).toNat, by omega⟩
  let r : R := 1 - (u : R) * ϖ ^ (m + 1)
  have hres : IsLocalRing.residue R r = 1 := by
    simp [r, pow_succ,
      (IsLocalRing.residue_eq_zero_iff ϖ).mpr ((IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit)]
  have hr_unit : IsUnit r := (IsLocalRing.residue_ne_zero_iff_isUnit r).mp (hres ▸ one_ne_zero)
  let w : Rˣ := hr_unit.unit
  have hw_map : Units.map (algebraMap R K : R →* K) w = Units.mk0 ((1 : K) - a) h := by
    ext
    simp only [w, r, Units.coe_map, MonoidHom.coe_ofClass, hr_unit.unit_spec, Units.val_mk0, ha_eq,
      Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, map_sub, map_one, map_mul, map_pow]
  have hw_res : Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) w = 1 :=
    Units.ext (by simpa [w] using hres)
  have hb_eq : Units.mk0 ((1 : K) - a) h =
      Units.map (algebraMap R K : R →* K) w * Units.mk0 (algebraMap R K ϖ) hπ ^ (0 : ℤ) := by
    simp [hw_map]
  rw [tameSymbol_of_irreducible R K hϖ hπ ha_eq hb_eq, hw_res]; simp

private lemma tameSymbol_steinberg_of_zero {a : Kˣ} (ha : dvrAddVal R a = 0)
    (h : (1 : K) - a ≠ 0) : tameSymbol R K a (Units.mk0 ((1 : K) - a) h) = 1 := by
  obtain ⟨u, rfl⟩ := (dvrAddVal_eq_zero_iff_mem_range_units_map R a).mp ha
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  let r : R := 1 - (u : R)
  have hr_map : algebraMap R K r = (1 : K) - (Units.map (algebraMap R K : R →* K) u : Kˣ) := by
    simp [r]
  have hr0 : r ≠ 0 := fun hr0 ↦ h (by rw [← hr_map, hr0, map_zero])
  obtain ⟨m, w, hrw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hϖ
  have ha_eq : Units.map (algebraMap R K : R →* K) u =
      Units.map (algebraMap R K : R →* K) u * Units.mk0 (algebraMap R K ϖ) hπ ^ (0 : ℤ) := by simp
  have hb_eq : Units.mk0 ((1 : K) - (Units.map (algebraMap R K : R →* K) u : Kˣ)) h =
      Units.map (algebraMap R K : R →* K) w * Units.mk0 (algebraMap R K ϖ) hπ ^ (m : ℤ) := by
    ext
    simp only [Units.val_mk0, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, zpow_natCast]
    simpa [r, map_mul, map_pow] using congrArg (algebraMap R K) hrw
  rw [tameSymbol_of_irreducible R K hϖ hπ ha_eq hb_eq]
  by_cases hm : m = 0
  · simp [hm]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hres_r : IsLocalRing.residue R r = 0 := by
      rw [hrw]
      simp [pow_succ,
        (IsLocalRing.residue_eq_zero_iff ϖ).mpr
          ((IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit)]
    have hu_res : Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u = 1 :=
      Units.ext (sub_eq_zero.mp (by simpa [r] using hres_r)).symm
    simp [hu_res]

/-- **Milnor's theorem**: for any discrete valuation ring $R$ with fraction field $K$, the tame
symbol $\partial_R : K^\times \times K^\times \to \kappa^\times$ is a Steinberg symbol. -/
theorem isSteinbergSymbol_tameSymbol : IsSteinbergSymbol (tameSymbol R K) := by
  refine ⟨tameSymbol_mul_left R K, tameSymbol_mul_right R K, fun a h ↦ ?_⟩
  rcases lt_trichotomy (dvrAddVal R a) 0 with hlt | heq | hgt
  · have ha1 : a ≠ 1 := fun ha1 ↦ h (by simp [ha1])
    have ha_inv : a⁻¹ ≠ 1 := inv_ne_one.mpr ha1
    have h' : (1 : K) - (a⁻¹ : Kˣ) ≠ 0 := sub_ne_zero.mpr fun h0 ↦ ha_inv (Units.ext h0.symm)
    have hpos : 0 < dvrAddVal R a⁻¹ := by rw [dvrAddVal_inv]; omega
    have hinv_st : tameSymbol R K a⁻¹ (Units.mk0 ((1 : K) - (a⁻¹ : Kˣ)) h') = 1 :=
      tameSymbol_steinberg_of_pos R K hpos h'
    have h1 : tameSymbol R K (1 : Kˣ) (Units.mk0 ((1 : K) - (a⁻¹ : Kˣ)) h') = 1 := by
      simpa using tameSymbol_mul_left R K 1 1 (Units.mk0 ((1 : K) - (a⁻¹ : Kˣ)) h')
    have hmul_inv : tameSymbol R K a (Units.mk0 ((1 : K) - (a⁻¹ : Kˣ)) h') = 1 := by
      have hm := tameSymbol_mul_left R K a a⁻¹ (Units.mk0 ((1 : K) - (a⁻¹ : Kˣ)) h')
      rw [mul_inv_cancel, h1, hinv_st, mul_one] at hm; exact hm.symm
    have hunit : Units.mk0 ((1 : K) - a) h = -a * Units.mk0 ((1 : K) - (a⁻¹ : Kˣ)) h' := by
      ext
      simp only [Units.val_mk0, Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val]
      rw [neg_mul, mul_sub, mul_one, mul_inv_cancel₀ a.ne_zero]; ring
    rw [hunit, tameSymbol_mul_right, tameSymbol_neg_self, hmul_inv, mul_one]
  · exact tameSymbol_steinberg_of_zero R K heq h
  · exact tameSymbol_steinberg_of_pos R K hgt h

variable {R K}

/-- **Tame-symbol squareness obstruction**: over any discrete valuation ring $R$ with fraction field
$K$, $(a, b)_K = 1$ forces $\partial_R(a, b)$ to be a square in $\kappa^\times$. -/
theorem isSquare_tameSymbol_of_hilbertSymbol_eq_one {a b : Kˣ} (h : hilbertSymbol a b = 1) :
    IsSquare (tameSymbol R K a b) :=
  (isSteinbergSymbol_tameSymbol R K).isSquare_of_hilbertSymbol_eq_one h

/-- Contrapositive tame-symbol obstruction: over any discrete valuation ring $R$ with fraction
field $K$, if $\partial_R(a, b)$ is not a square in $\kappa^\times$, then $(a, b)_K = -1$. -/
theorem hilbertSymbol_eq_neg_one_of_not_isSquare_tameSymbol {a b : Kˣ}
    (h : ¬ IsSquare (tameSymbol R K a b)) : hilbertSymbol a b = -1 :=
  Int.units_ne_iff_eq_neg.mp fun h1 ↦ h (isSquare_tameSymbol_of_hilbertSymbol_eq_one h1)

end TameSymbol

end TauCeti
