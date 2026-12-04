module

public import PaperLib.NumberTheory.NumberField.NormValuation
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve

import Mathlib.Tactic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Additive
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.InvariantDivisibility
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LateDiscriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Terminal

/-!
# Discrete Valuation Discriminant Bounds for Tate Models

This module develops additive DVR valuation helpers, uniform tame-characteristic discriminant
bounds (`addVal_Δ_le_of_addVal_two_eq_zero`), and residue-characteristic-`2` approximate singular
point reductions (`two_mul_add_one_le_addVal_b₂`, `exists_approx_singular_point`,
`addVal_c₄_c₆_of_gt_Δ`) for Weierstrass curves over discrete valuation rings.

## Main results

- `PaperLib.NumberTheory.TateDiscriminant.addVal_algebraMap_ringOfIntegers`
- `PaperLib.NumberTheory.TateDiscriminant.addVal_two_or_three_eq_zero`
- `PaperLib.NumberTheory.TateDiscriminant.addVal_Δ_le_of_addVal_two_eq_zero`
- `PaperLib.NumberTheory.TateDiscriminant.two_mul_add_one_le_addVal_b₂`
- `PaperLib.NumberTheory.TateDiscriminant.exists_approx_singular_point`
- `PaperLib.NumberTheory.TateDiscriminant.addVal_c₄_c₆_of_gt_Δ`

## References

- J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, Springer
  (1994), Theorems IV.10.4 and IV.11.1.
- P. Lockhart, M. Rosen, and J. H. Silverman, *An upper bound for the conductor of an elliptic
  curve*, J. Algebraic Geom. 2 (1993), 569–601.
-/

public section

universe u

open scoped NumberField

namespace PaperLib.NumberTheory.TateDiscriminant

section Helpers

/-- Additive valuation of a power of a uniformizer. -/
theorem addVal_pow_uniformizer {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) :
    IsDiscreteValuationRing.addVal R (ϖ ^ n) = n := by
  rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hϖ,
    nsmul_eq_mul, mul_one]

/-- Divisibility by a power of a uniformizer in terms of `addVal`. -/
theorem pow_dvd_iff_le_addVal {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) (x : R) :
    ϖ ^ n ∣ x ↔ (n : ℕ∞) ≤ IsDiscreteValuationRing.addVal R x := by
  rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, addVal_pow_uniformizer hϖ]

/-- Non-divisibility by a power of a uniformizer in terms of `addVal`. -/
theorem not_pow_dvd_iff_addVal_lt {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) (x : R) :
    ¬ ϖ ^ n ∣ x ↔ IsDiscreteValuationRing.addVal R x < n := by
  rw [pow_dvd_iff_le_addVal hϖ, not_le]

/-- Compatibility of `addVal` in `Localization.AtPrime v.asIdeal` with `NumberField.idealVal`. -/
theorem addVal_algebraMap_ringOfIntegers {K : Type u} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x : 𝓞 K} (hx : x ≠ 0) :
    IsDiscreteValuationRing.addVal (Localization.AtPrime v.asIdeal)
      (algebraMap (𝓞 K) (Localization.AtPrime v.asIdeal) x) =
      NumberField.idealVal v x := by
  let R := Localization.AtPrime v.asIdeal
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hmax : IsLocalRing.maximalIdeal R = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hiff : ∀ k : ℕ, (k : ℕ∞) ≤ IsDiscreteValuationRing.addVal R (algebraMap (𝓞 K) R x) ↔
      k ≤ NumberField.idealVal v x := by
    intro k
    rw [← pow_dvd_iff_le_addVal hϖ k, ← Ideal.mem_span_singleton,
      ← Ideal.span_singleton_pow, ← hmax,
      show algebraMap (𝓞 K) R x ∈ IsLocalRing.maximalIdeal R ^ k ↔
        x ∈ Ideal.under (𝓞 K) (IsLocalRing.maximalIdeal R ^ k) from Iff.rfl,
      IsLocalization.AtPrime.under_maximalIdeal_pow v.asIdeal R k,
      NumberField.mem_pow_iff_le_idealVal v hx k]
  have hle := (hiff (NumberField.idealVal v x)).mpr le_rfl
  have hlt : IsDiscreteValuationRing.addVal R (algebraMap (𝓞 K) R x) <
      ((NumberField.idealVal v x + 1 : ℕ) : ℕ∞) := by
    rw [← not_le]
    intro hge
    have := (hiff (NumberField.idealVal v x + 1)).mp hge
    omega
  have hne : IsDiscreteValuationRing.addVal R (algebraMap (𝓞 K) R x) ≠ ⊤ :=
    lt_top_iff_ne_top.mp (lt_of_lt_of_le hlt le_top)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hm] at hle hlt ⊢
  norm_cast at hle hlt
  exact congrArg (Nat.cast : ℕ → ℕ∞) (by omega)

/-- At any DVR, either `2` or `3` is a unit (`addVal = 0`). -/
theorem addVal_two_or_three_eq_zero (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    IsDiscreteValuationRing.addVal R 2 = 0 ∨ IsDiscreteValuationRing.addVal R 3 = 0 := by
  by_contra h
  push Not at h
  have h2 : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal R 2 :=
    Order.one_le_iff_ne_zero.mpr h.1
  have h3 : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal R 3 :=
    Order.one_le_iff_ne_zero.mpr h.2
  have h1 : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal R 1 := by
    calc (1 : ℕ∞) ≤ min (IsDiscreteValuationRing.addVal R 3)
          (IsDiscreteValuationRing.addVal R (-2)) := by
          rw [AddValuation.map_neg]
          exact le_min h3 h2
      _ ≤ IsDiscreteValuationRing.addVal R (3 + (-2)) :=
          IsDiscreteValuationRing.addVal_add
      _ = IsDiscreteValuationRing.addVal R 1 := by norm_num
  rw [IsDiscreteValuationRing.addVal_one] at h1
  exact absurd h1 (by decide)

/-- Additive valuation of `2 ^ a * 3 ^ b`. -/
theorem addVal_of_eq_two_pow_mul_three_pow {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {c : R} {a b : ℕ} (hc : c = 2 ^ a * 3 ^ b) :
    IsDiscreteValuationRing.addVal R c =
      a • IsDiscreteValuationRing.addVal R 2 + b • IsDiscreteValuationRing.addVal R 3 := by
  rw [hc, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_pow,
    IsDiscreteValuationRing.addVal_pow]

/-- Ultrametric equality `v (a + b) = v a` when `v a < v b`. -/
theorem addVal_add_of_lt_left {R : Type*} [CommRing R]
    (v : AddValuation R ℕ∞) {a b : R} (h : v a < v b) :
    v (a + b) = v a :=
  v.map_add_eq_of_lt_left h

/-- Ultrametric equality `v (a + b) = v b` when `v b < v a`. -/
theorem addVal_add_of_lt_right {R : Type*} [CommRing R]
    (v : AddValuation R ℕ∞) {a b : R} (h : v b < v a) :
    v (a + b) = v b :=
  v.map_add_eq_of_lt_right h

/-- Ultrametric equality `v (a - b) = v a` when `v a < v b`. -/
theorem addVal_sub_of_lt_left {R : Type*} [CommRing R]
    (v : AddValuation R ℕ∞) {a b : R} (h : v a < v b) :
    v (a - b) = v a :=
  v.map_sub_eq_of_lt_left h

/-- Ultrametric equality `v (a - b) = v b` when `v b < v a`. -/
theorem addVal_sub_of_lt_right {R : Type*} [CommRing R]
    (v : AddValuation R ℕ∞) {a b : R} (h : v b < v a) :
    v (a - b) = v b :=
  v.map_sub_eq_of_lt_right h

private lemma le_addVal_of_le_add_of_le {R : Type*} [CommRing R]
    (v : AddValuation R ℕ∞) {a b : R} {k : ℕ∞}
    (hab : k ≤ v (a + b)) (hb : k ≤ v b) :
    k ≤ v a := by
  have ha : a = (a + b) + (-b) := by ring
  rw [ha]
  refine le_trans (le_min hab ?_) (v.map_add _ _)
  rwa [AddValuation.map_neg]

private lemma le_addVal_of_le_sub_of_le {R : Type*} [CommRing R]
    (v : AddValuation R ℕ∞) {a b : R} {k : ℕ∞}
    (hab : k ≤ v (a - b)) (hb : k ≤ v b) :
    k ≤ v a := by
  have ha : a = (a - b) + b := by ring
  rw [ha]
  exact le_trans (le_min hab hb) (v.map_add _ _)

/-- Ultrametric equality `v b = v a` from `k ≤ v (a + b)` and `v a < k`. -/
theorem addVal_eq_of_add_ge_of_lt {R : Type*} [CommRing R]
    (v : AddValuation R ℕ∞) {a b : R} {k : ℕ∞}
    (hab : k ≤ v (a + b)) (ha : v a < k) :
    v b = v a := by
  by_contra hne
  have h1 : v (a + b) = min (v a) (v b) := v.map_add_of_distinct_val (Ne.symm hne)
  have hle : k ≤ v a := le_trans (le_trans hab (le_of_eq h1)) (min_le_left _ _)
  exact absurd (lt_of_le_of_lt hle ha) (lt_irrefl _)

/-- Ultrametric equality `v b = v a` from `k ≤ v (a - b)` and `v a < k`. -/
theorem addVal_eq_of_sub_ge_of_lt {R : Type*} [CommRing R]
    (v : AddValuation R ℕ∞) {a b : R} {k : ℕ∞}
    (hab : k ≤ v (a - b)) (ha : v a < k) :
    v b = v a := by
  have h := addVal_eq_of_add_ge_of_lt v (a := a) (b := -b) (by simpa [sub_eq_add_neg] using hab) ha
  rwa [AddValuation.map_neg] at h

/-- Extract a natural number value from `v a < ⊤`. -/
theorem addVal_eq_nat_of_lt_top {R : Type*} [CommRing R]
    (v : AddValuation R ℕ∞) {a : R} (ha : v a < ⊤) :
    ∃ n : ℕ, v a = n := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (lt_top_iff_ne_top.mp ha)
  exact ⟨n, hn.symm⟩

/-- Pin down `v a = k` from `k ≤ v a < k + 1`. -/
theorem addVal_eq_of_le_of_lt {R : Type*} [CommRing R]
    (v : AddValuation R ℕ∞) {a : R} {k : ℕ}
    (hge : (k : ℕ∞) ≤ v a) (hlt : v a < ((k + 1 : ℕ) : ℕ∞)) :
    v a = k := by
  obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v (lt_of_lt_of_le hlt le_top)
  rw [hn] at hge hlt ⊢
  norm_cast at hge hlt
  exact congrArg (Nat.cast : ℕ → ℕ∞) (by omega)

/-- Lift `n ≤ a` to `k * n ≤ k • a` in `ℕ∞`. -/
theorem coe_mul_le_nsmul (k : ℕ) {n : ℕ} {a : ℕ∞} (h : (n : ℕ∞) ≤ a) :
    ((k * n : ℕ) : ℕ∞) ≤ k • a := by
  calc ((k * n : ℕ) : ℕ∞) = k • (n : ℕ∞) := by simp [nsmul_eq_mul]
    _ ≤ k • a := nsmul_le_nsmul_right h k

/-- Lift addition inequalities into `ℕ∞`. -/
theorem coe_add_le_add {a b : ℕ} {x y : ℕ∞}
    (hx : (a : ℕ∞) ≤ x) (hy : (b : ℕ∞) ≤ y) :
    ((a + b : ℕ) : ℕ∞) ≤ x + y := by
  push_cast
  exact add_le_add hx hy

/-- Uniformizer divisibility implies `1 ≤ addVal R x`. -/
theorem coe_le_addVal_of_dvd {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) {x : R} (h : ϖ ∣ x) :
    (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal R x := by
  simpa using (pow_dvd_iff_le_addVal hϖ 1 x).mp (by simpa [pow_one] using h)

/-- Lower bound on `v (a + b)` from bounds on `v a` and `v b`. -/
theorem addVal_add_le_of_le {R : Type*} [CommRing R]
    (v : AddValuation R ℕ∞) {a b : R} {k : ℕ∞}
    (ha : k ≤ v a) (hb : k ≤ v b) :
    k ≤ v (a + b) :=
  le_trans (le_min ha hb) (v.map_add _ _)

/-- Lower bound on `v (a - b)` from bounds on `v a` and `v b`. -/
theorem addVal_sub_le_of_le {R : Type*} [CommRing R]
    (v : AddValuation R ℕ∞) {a b : R} {k : ℕ∞}
    (ha : k ≤ v a) (hb : k ≤ v b) :
    k ≤ v (a - b) :=
  v.map_le_sub ha hb

/-- Ultrametric equality for a four-term sum with unique minimum valuation. -/
theorem addVal_four_terms_eq {R : Type*} [CommRing R]
    (v : AddValuation R ℕ∞) {t₁ t₂ t₃ t₄ : R}
    (h₂ : v t₁ < v t₂) (h₃ : v t₁ < v t₃) (h₄ : v t₁ < v t₄) :
    v (t₁ + t₂ + t₃ + t₄) = v t₁ := by
  rw [addVal_add_of_lt_left v, addVal_add_of_lt_left v, addVal_add_of_lt_left v]
  · exact h₂
  · rwa [addVal_add_of_lt_left v h₂]
  · rw [addVal_add_of_lt_left v, addVal_add_of_lt_left v h₂]
    · exact h₄
    · rwa [addVal_add_of_lt_left v h₂]

private lemma addVal_nat_eq_zero_of_two_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (h2 : IsDiscreteValuationRing.addVal R 2 = 0)
    {c : R} {a : ℕ} (hc : c = 2 ^ a) :
    IsDiscreteValuationRing.addVal R c = 0 := by
  rw [hc, IsDiscreteValuationRing.addVal_pow, h2, smul_zero]

/-- Weierstrass identity `4 * b₈ = b₂ * b₆ - b₄ ^ 2`. -/
theorem four_mul_b₈_eq {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    4 * W.b₈ = W.b₂ * W.b₆ - W.b₄ ^ 2 := by
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Weierstrass identity `2 * c₆ + 3 * b₂ * c₄ = b₂ ^ 3 - 432 * b₆`. -/
theorem two_mul_c₆_add_three_mul_b₂_mul_c₄ {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) :
    2 * W.c₆ + 3 * W.b₂ * W.c₄ = W.b₂ ^ 3 - 432 * W.b₆ := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

/-- Weierstrass identity `1728 * Δ = c₄ ^ 3 - c₆ ^ 2`. -/
theorem mul_1728_Δ_eq {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma four_mul_Δ_eq {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    4 * W.Δ =
      -W.b₂ ^ 3 * W.b₆ + W.b₂ ^ 2 * W.b₄ ^ 2 - 32 * W.b₄ ^ 3 - 108 * W.b₆ ^ 2 +
        36 * W.b₂ * W.b₄ * W.b₆ := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

/-- Weierstrass identity expressing `b₈` via `-discrim a₂ a₄ a₆`. -/
theorem b₈_eq_neg_discrim_add {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    W.b₈ =
      -(discrim W.a₂ W.a₄ W.a₆) + W.a₁ ^ 2 * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * W.a₃ ^ 2 := by
  simp only [WeierstrassCurve.b₈, discrim]
  ring

private lemma nx_quad_eq {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    let nx := 18 * W.b₆ - W.b₂ * W.b₄
    let ny := -(W.a₁ * nx + W.a₃ * W.c₄)
    6 * nx ^ 2 + 4 * W.a₂ * nx * W.c₄ + 2 * W.a₄ * W.c₄ ^ 2 - W.a₁ * ny * W.c₄ = -72 * W.Δ := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma nx_cubic_eq {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    let nx := 18 * W.b₆ - W.b₂ * W.b₄
    let ny := -(W.a₁ * nx + W.a₃ * W.c₄)
    4 * nx ^ 3 + 4 * W.a₂ * nx ^ 2 * W.c₄ + 4 * W.a₄ * nx * W.c₄ ^ 2 +
      4 * W.a₆ * W.c₄ ^ 3 + W.c₄ * ny ^ 2 = 4 * W.c₆ * W.Δ := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

end Helpers

section ResidueCharNotTwo

/-- When `addVal 2 = 0` and `addVal b₆ = m` with `3 ∤ m` and `m < 3 • addVal b₂`, the identity
`4 * Δ = -b₂^3 b₆ + b₂^2 b₄^2 - 32 b₄^3 - 108 b₆^2 + 36 b₂ b₄ b₆` yields
`addVal Δ ≤ 2 * m + 3 * e₃`. This handles types `II`, `IV`, `IV*`, `II*` uniformly. -/
private lemma addVal_Δ_le_of_addVal_two_eq_zero_of_b₆ {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (W : WeierstrassCurve R) {e₃ m : ℕ}
    (h2 : IsDiscreteValuationRing.addVal R 2 = 0)
    (h3 : IsDiscreteValuationRing.addVal R 3 = e₃)
    (hb₆ : IsDiscreteValuationRing.addVal R W.b₆ = m)
    (hm3 : ¬ 3 ∣ m)
    (hb₂ : (m : ℕ∞) < 3 • IsDiscreteValuationRing.addVal R W.b₂) :
    IsDiscreteValuationRing.addVal R W.Δ ≤ ((2 * m + 3 * e₃ : ℕ) : ℕ∞) := by
  set v := IsDiscreteValuationRing.addVal R
  have hv4 : v 4 = 0 := addVal_nat_eq_zero_of_two_eq_zero h2 (a := 2) (by norm_num)
  have hv32 : v 32 = 0 := addVal_nat_eq_zero_of_two_eq_zero h2 (a := 5) (by norm_num)
  have hv36 : v 36 = ((2 * e₃ : ℕ) : ℕ∞) := by
    rw [show (36 : R) = 2 ^ 2 * 3 ^ 2 by norm_num, addVal_of_eq_two_pow_mul_three_pow rfl, h2, h3]
    simp [nsmul_eq_mul]
  have hv108 : v 108 = ((3 * e₃ : ℕ) : ℕ∞) := by
    rw [show (108 : R) = 2 ^ 2 * 3 ^ 3 by norm_num, addVal_of_eq_two_pow_mul_three_pow rfl, h2, h3]
    simp [nsmul_eq_mul]
  set t₁ : R := -W.b₂ ^ 3 * W.b₆
  set t₂ : R := W.b₂ ^ 2 * W.b₄ ^ 2
  set t₃ : R := -(32 * W.b₄ ^ 3)
  set t₄ : R := -(108 * W.b₆ ^ 2)
  set t₅ : R := 36 * W.b₂ * W.b₄ * W.b₆
  have h4Δ : 4 * W.Δ = (t₁ + t₃ + t₄) + (t₂ + t₅) := by
    rw [four_mul_Δ_eq]
    simp only [t₁, t₂, t₃, t₄, t₅]
    ring
  have hvt₁ : v t₁ = 3 • v W.b₂ + (m : ℕ∞) := by
    simp only [t₁, neg_mul, AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow, hb₆]
  have hvt₂ : v t₂ = 2 • v W.b₂ + 2 • v W.b₄ := by
    simp only [t₂, AddValuation.map_mul, AddValuation.map_pow]
  have hvt₃ : v t₃ = 3 • v W.b₄ := by
    simp only [t₃, AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow, hv32, zero_add]
  have hvt₄ : v t₄ = ((3 * e₃ + 2 * m : ℕ) : ℕ∞) := by
    simp only [t₄, AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow, hv108, hb₆,
      nsmul_eq_mul]
    push_cast
    ring
  have hvt₅ : v t₅ = ((2 * e₃ : ℕ) : ℕ∞) + v W.b₂ + v W.b₄ + (m : ℕ∞) := by
    simp only [t₅, AddValuation.map_mul, hv36, hb₆]
  set M : ℕ∞ := min (v t₁) (min (v t₃) (v t₄))
  have hM_le₄ : M ≤ v t₄ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hM_le₁ : M ≤ v t₁ := min_le_left _ _
  have hM_le₃ : M ≤ v t₃ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hne14 : v t₁ ≠ v t₄ := by
    intro heq
    rw [hvt₁, hvt₄] at heq
    have hlt : v W.b₂ < ⊤ := by
      by_contra h; rw [not_lt, top_le_iff] at h; rw [h] at heq
      have : (3 • (⊤ : ℕ∞) + (m : ℕ∞)) = ⊤ := by simp
      rw [this] at heq
      exact ENat.top_ne_natCast _ heq
    obtain ⟨x, hx⟩ := addVal_eq_nat_of_lt_top v hlt
    rw [hx] at heq; simp only [nsmul_eq_mul] at heq; norm_cast at heq; omega
  have hne34 : v t₃ ≠ v t₄ := by
    intro heq
    rw [hvt₃, hvt₄] at heq
    have hlt : v W.b₄ < ⊤ := by
      by_contra h; rw [not_lt, top_le_iff] at h; rw [h] at heq
      have : (3 • (⊤ : ℕ∞)) = ⊤ := by simp
      rw [this] at heq
      exact ENat.top_ne_natCast _ heq
    obtain ⟨y, hy⟩ := addVal_eq_nat_of_lt_top v hlt
    rw [hy] at heq; simp only [nsmul_eq_mul] at heq; norm_cast at heq; omega
  have hv134 : v (t₁ + t₃ + t₄) = M := by
    by_cases h13 : v t₁ = v t₃
    · have htop : v t₁ = ⊤ := by
        by_contra hne
        have hlt1 : v t₁ < ⊤ := lt_top_iff_ne_top.mpr hne
        have hlt3 : v t₃ < ⊤ := h13 ▸ hlt1
        have hb2_lt : v W.b₂ < ⊤ := by
          by_contra h; rw [not_lt, top_le_iff] at h; rw [hvt₁, h] at hlt1; simp at hlt1
        have hb4_lt : v W.b₄ < ⊤ := by
          by_contra h; rw [not_lt, top_le_iff] at h; rw [hvt₃, h] at hlt3; simp at hlt3
        obtain ⟨x, hx⟩ := addVal_eq_nat_of_lt_top v hb2_lt
        obtain ⟨y, hy⟩ := addVal_eq_nat_of_lt_top v hb4_lt
        rw [hvt₁, hvt₃, hx, hy] at h13; simp only [nsmul_eq_mul] at h13; norm_cast at h13; omega
      have ht1_zero : t₁ = 0 := IsDiscreteValuationRing.addVal_eq_top_iff.mp htop
      have ht3_zero : t₃ = 0 := IsDiscreteValuationRing.addVal_eq_top_iff.mp (h13 ▸ htop)
      rw [ht1_zero, ht3_zero, zero_add, zero_add]
      simp [M, htop, ← h13]
    · have hv13 : v (t₁ + t₃) = min (v t₁) (v t₃) := v.map_add_of_distinct_val h13
      have hne13_4 : v (t₁ + t₃) ≠ v t₄ := by
        rw [hv13]
        rcases min_choice (v t₁) (v t₃) with h | h <;> rw [h]
        · exact hne14
        · exact hne34
      rw [v.map_add_of_distinct_val hne13_4, hv13, min_assoc]
  have hM_lt₂ : M < v t₂ := by
    by_contra h; rw [not_lt] at h
    have hlt2 : v t₂ < ⊤ :=
      lt_of_le_of_lt (le_trans h hM_le₄) (by rw [hvt₄]; exact WithTop.coe_lt_top _)
    have hb2_lt : v W.b₂ < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop; rw [hvt₂, htop] at hlt2; simp at hlt2
    have hb4_lt : v W.b₄ < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop; rw [hvt₂, htop] at hlt2; simp at hlt2
    obtain ⟨x, hx⟩ := addVal_eq_nat_of_lt_top v hb2_lt
    obtain ⟨y, hy⟩ := addVal_eq_nat_of_lt_top v hb4_lt
    have h1 := le_trans h hM_le₁
    have h3' := le_trans h hM_le₃
    rw [hvt₂, hvt₁, hx, hy] at h1
    rw [hvt₂, hvt₃, hx, hy] at h3'
    rw [hx] at hb₂
    simp only [nsmul_eq_mul] at h1 h3' hb₂
    norm_cast at h1 h3' hb₂
    omega
  have hM_lt₅ : M < v t₅ := by
    by_contra h; rw [not_lt] at h
    have hlt5 : v t₅ < ⊤ :=
      lt_of_le_of_lt (le_trans h hM_le₄) (by rw [hvt₄]; exact WithTop.coe_lt_top _)
    have hb2_lt : v W.b₂ < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop; rw [hvt₅, htop] at hlt5; simp at hlt5
    have hb4_lt : v W.b₄ < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop; rw [hvt₅, htop] at hlt5; simp at hlt5
    obtain ⟨x, hx⟩ := addVal_eq_nat_of_lt_top v hb2_lt
    obtain ⟨y, hy⟩ := addVal_eq_nat_of_lt_top v hb4_lt
    have h1 := le_trans h hM_le₁
    have h3' := le_trans h hM_le₃
    have h4' := le_trans h hM_le₄
    rw [hvt₅, hvt₁, hx, hy] at h1
    rw [hvt₅, hvt₃, hx, hy] at h3'
    rw [hvt₅, hvt₄, hx, hy] at h4'
    rw [hx] at hb₂
    simp only [nsmul_eq_mul] at h1 h3' h4' hb₂
    norm_cast at h1 h3' h4' hb₂
    omega
  have hM_lt25 : M < v (t₂ + t₅) :=
    lt_of_lt_of_le (lt_min hM_lt₂ hM_lt₅) IsDiscreteValuationRing.addVal_add
  have h4Δ_val : v (4 * W.Δ) = M := by
    rw [h4Δ, addVal_add_of_lt_left v (hv134 ▸ hM_lt25), hv134]
  calc v W.Δ = v 4 + v W.Δ := by rw [hv4, zero_add]
    _ = v (4 * W.Δ) := (IsDiscreteValuationRing.addVal_mul).symm
    _ = M := h4Δ_val
    _ ≤ v t₄ := hM_le₄
    _ = ((2 * m + 3 * e₃ : ℕ) : ℕ∞) := by rw [hvt₄]; congr 1; omega

private lemma addVal_Δ_III_of_addVal_two_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {W : WeierstrassCurve R} {ϖ : R} (hϖ : Irreducible ϖ)
    (h2 : IsDiscreteValuationRing.addVal R 2 = 0)
    (hterm : W.IsTateTerminal ϖ .III) :
    IsDiscreteValuationRing.addVal R W.Δ = 3 := by
  set v := IsDiscreteValuationRing.addVal R
  rw [WeierstrassCurve.isTateTerminal_III] at hterm
  rcases hterm with ⟨hb₂, ha₃, ha₄, ha₆, hb₈⟩
  have hvb₂ : (1 : ℕ∞) ≤ v W.b₂ := coe_le_addVal_of_dvd hϖ hb₂
  have hva₃ : (1 : ℕ∞) ≤ v W.a₃ := coe_le_addVal_of_dvd hϖ ha₃
  have hva₄ : (1 : ℕ∞) ≤ v W.a₄ := coe_le_addVal_of_dvd hϖ ha₄
  have hva₆ : (2 : ℕ∞) ≤ v W.a₆ := (pow_dvd_iff_le_addVal hϖ 2 W.a₆).mp ha₆
  have hvb₈ : v W.b₈ < 3 := (not_pow_dvd_iff_addVal_lt hϖ 3 W.b₈).mp hb₈
  have hv4 : v 4 = 0 := addVal_nat_eq_zero_of_two_eq_zero h2 (a := 2) (by norm_num)
  have hv8 : v 8 = 0 := addVal_nat_eq_zero_of_two_eq_zero h2 (a := 3) (by norm_num)
  have hvb₄_ge : (1 : ℕ∞) ≤ v W.b₄ := by
    rw [WeierstrassCurve.b₄]
    refine addVal_add_le_of_le v ?_ ?_
    · rw [AddValuation.map_mul, h2, zero_add]; exact hva₄
    · rw [AddValuation.map_mul]; exact le_trans hva₃ le_add_self
  have hvb₆_ge : (2 : ℕ∞) ≤ v W.b₆ := by
    rw [WeierstrassCurve.b₆]
    refine addVal_add_le_of_le v ?_ ?_
    · rw [AddValuation.map_pow]; simpa using coe_mul_le_nsmul 2 hva₃
    · rw [AddValuation.map_mul, hv4, zero_add]; exact hva₆
  have h4b₈_lt : v (4 * W.b₈) < v (W.b₂ * W.b₆) := by
    rw [AddValuation.map_mul, hv4, zero_add, AddValuation.map_mul]
    exact lt_of_lt_of_le hvb₈ (coe_add_le_add hvb₂ hvb₆_ge)
  have hb₄_sq : v (W.b₄ ^ 2) = v W.b₈ := by
    have hsq : W.b₄ ^ 2 = W.b₂ * W.b₆ - 4 * W.b₈ := by
      have := four_mul_b₈_eq W; linear_combination this
    rw [hsq, addVal_sub_of_lt_right v h4b₈_lt, AddValuation.map_mul, hv4, zero_add]
  have hvb₄_eq : v W.b₄ = 1 := by
    have hlt : v (W.b₄ ^ 2) < 3 := hb₄_sq ▸ hvb₈
    have hb4_lt : v W.b₄ < ⊤ := by
      by_contra h; rw [not_lt, top_le_iff] at h
      rw [AddValuation.map_pow, h] at hlt; simp at hlt
    obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v hb4_lt
    rw [AddValuation.map_pow, hn] at hlt
    rw [hn] at hvb₄_ge ⊢
    simp only [nsmul_eq_mul] at hlt
    norm_cast at hlt hvb₄_ge
    exact congrArg (Nat.cast : ℕ → ℕ∞) (by omega)
  have hvb₈_eq : v W.b₈ = 2 := by
    rw [← hb₄_sq, AddValuation.map_pow, hvb₄_eq]; simp
  have hΔ : W.Δ = -(8 * W.b₄ ^ 3) + -(W.b₂ ^ 2 * W.b₈) + -(27 * W.b₆ ^ 2) +
      9 * W.b₂ * W.b₄ * W.b₆ := by
    simp only [WeierstrassCurve.Δ]; ring
  have hterm1 : v (-(8 * W.b₄ ^ 3)) = 3 := by
    simp only [AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow, hv8, hvb₄_eq]
    simp
  change v W.Δ = 3
  rw [hΔ, addVal_four_terms_eq v, hterm1]
  · rw [hterm1]
    simp only [AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow, hvb₈_eq]
    exact lt_of_lt_of_le (by decide : (3 : ℕ∞) < 4)
      (coe_add_le_add (coe_mul_le_nsmul 2 hvb₂) (a := 2) (b := 2) le_rfl)
  · rw [hterm1]
    simp only [AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow]
    exact lt_of_lt_of_le (by decide : (3 : ℕ∞) < 4)
      (le_trans (coe_mul_le_nsmul 2 hvb₆_ge) le_add_self)
  · rw [hterm1]
    simp only [AddValuation.map_mul, hvb₄_eq]
    have hsum : (4 : ℕ∞) ≤ v W.b₂ + 1 + v W.b₆ :=
      coe_add_le_add (coe_add_le_add hvb₂ (b := 1) le_rfl) hvb₆_ge
    exact lt_of_lt_of_le (by decide : (3 : ℕ∞) < 4)
      (le_trans hsum (by gcongr; exact le_add_self))

private lemma addVal_Δ_IIIStar_of_addVal_two_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {W : WeierstrassCurve R} {ϖ : R} (hϖ : Irreducible ϖ)
    (h2 : IsDiscreteValuationRing.addVal R 2 = 0)
    (hterm : W.IsTateTerminal ϖ .IIIStar) :
    IsDiscreteValuationRing.addVal R W.Δ = 9 := by
  set v := IsDiscreteValuationRing.addVal R
  rw [WeierstrassCurve.isTateTerminal_IIIStar] at hterm
  rcases hterm with ⟨ha₁, ha₂, ha₃, ha₄, ha₆, ha₄_not⟩
  have hva₁ : (1 : ℕ∞) ≤ v W.a₁ := coe_le_addVal_of_dvd hϖ ha₁
  have hva₃ : (3 : ℕ∞) ≤ v W.a₃ := (pow_dvd_iff_le_addVal hϖ 3 W.a₃).mp ha₃
  have hva₄ : v W.a₄ = 3 := addVal_eq_of_le_of_lt v
    ((pow_dvd_iff_le_addVal hϖ 3 W.a₄).mp ha₄)
    ((not_pow_dvd_iff_addVal_lt hϖ 4 W.a₄).mp ha₄_not)
  have hva₆ : (5 : ℕ∞) ≤ v W.a₆ := (pow_dvd_iff_le_addVal hϖ 5 W.a₆).mp ha₆
  have hv4 : v 4 = 0 := addVal_nat_eq_zero_of_two_eq_zero h2 (a := 2) (by norm_num)
  have hv8 : v 8 = 0 := addVal_nat_eq_zero_of_two_eq_zero h2 (a := 3) (by norm_num)
  have hvb₂ : (2 : ℕ∞) ≤ v W.b₂ :=
    (pow_dvd_iff_le_addVal hϖ 2 W.b₂).mp (WeierstrassCurve.pow_two_dvd_b₂ W ϖ ha₁ ha₂)
  have hvb₄ : v W.b₄ = 3 := by
    rw [WeierstrassCurve.b₄, addVal_add_of_lt_left v]
    · rw [AddValuation.map_mul, h2, zero_add, hva₄]
    · rw [AddValuation.map_mul, h2, zero_add, hva₄, AddValuation.map_mul]
      exact lt_of_lt_of_le (by decide : (3 : ℕ∞) < 4) (coe_add_le_add hva₁ hva₃)
  have hvb₆ : (5 : ℕ∞) ≤ v W.b₆ := by
    rw [WeierstrassCurve.b₆]
    refine addVal_add_le_of_le v ?_ ?_
    · rw [AddValuation.map_pow]
      exact le_trans (by decide : (5 : ℕ∞) ≤ 6) (coe_mul_le_nsmul 2 hva₃)
    · rw [AddValuation.map_mul, hv4, zero_add]; exact hva₆
  have hvb₈ : (6 : ℕ∞) ≤ v W.b₈ := by
    have ha₃' : ϖ ^ 2 ∣ W.a₃ := dvd_trans (pow_dvd_pow ϖ (by decide : 2 ≤ 3)) ha₃
    have ha₆' : ϖ ^ 4 ∣ W.a₆ := dvd_trans (pow_dvd_pow ϖ (by decide : 4 ≤ 5)) ha₆
    exact (pow_dvd_iff_le_addVal hϖ 6 W.b₈).mp
      (WeierstrassCurve.pow_add_six_dvd_b₈ W ϖ (n := 0) ha₁ ha₂ ha₃' ha₄ ha₆')
  have hΔ : W.Δ = -(8 * W.b₄ ^ 3) + -(W.b₂ ^ 2 * W.b₈) + -(27 * W.b₆ ^ 2) +
      9 * W.b₂ * W.b₄ * W.b₆ := by
    simp only [WeierstrassCurve.Δ]; ring
  have hterm1 : v (-(8 * W.b₄ ^ 3)) = 9 := by
    simp only [AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow, hv8, hvb₄,
      zero_add, nsmul_eq_mul]
    norm_num
  change v W.Δ = 9
  rw [hΔ, addVal_four_terms_eq v, hterm1]
  · rw [hterm1]
    simp only [AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow]
    exact lt_of_lt_of_le (by decide : (9 : ℕ∞) < 10)
      (coe_add_le_add (coe_mul_le_nsmul 2 hvb₂) hvb₈)
  · rw [hterm1]
    simp only [AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow]
    exact lt_of_lt_of_le (by decide : (9 : ℕ∞) < 10)
      (le_trans (coe_mul_le_nsmul 2 hvb₆) le_add_self)
  · rw [hterm1]
    simp only [AddValuation.map_mul, hvb₄]
    have hsum : (10 : ℕ∞) ≤ v W.b₂ + 3 + v W.b₆ :=
      coe_add_le_add (coe_add_le_add hvb₂ (b := 3) le_rfl) hvb₆
    exact lt_of_lt_of_le (by decide : (9 : ℕ∞) < 10)
      (le_trans hsum (by gcongr; exact le_add_self))

private lemma addVal_Δ_IStar_zero_of_addVal_two_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {W : WeierstrassCurve R} {ϖ : R} (hϖ : Irreducible ϖ)
    (h2 : IsDiscreteValuationRing.addVal R 2 = 0)
    (hterm : W.IsTateTerminal ϖ (.IStar 0)) :
    IsDiscreteValuationRing.addVal R W.Δ = 6 := by
  rw [WeierstrassCurve.isTateTerminal_IStar_zero] at hterm
  rcases hterm with ⟨ha₁, ⟨A₂, hA₂⟩, ha₃, ⟨A₄, hA₄⟩, ⟨A₆, hA₆⟩, hdiscr⟩
  have h2u : IsUnit (2 : R) := IsDiscreteValuationRing.addVal_eq_zero_iff.mp h2
  have h2res : (2 : IsLocalRing.ResidueField R) ≠ 0 := by
    have h := (h2u.map (IsLocalRing.residue R)).ne_zero
    simpa [map_ofNat] using h
  have hdiscr_res :
      ({ a := 1, b := IsLocalRing.residue R A₂, c := IsLocalRing.residue R A₄,
          d := IsLocalRing.residue R A₆ } : Cubic (IsLocalRing.ResidueField R)).discr ≠ 0 :=
    mt (WeierstrassCurve.pow_seven_dvd_discr_iff hϖ hA₂ hA₄ hA₆).mpr hdiscr
  exact (WeierstrassCurve.addVal_Δ_eq_six_iff hϖ W A₂ A₄ A₆ ha₁ hA₂ ha₃ hA₄ hA₆).mpr
    ⟨h2res, hdiscr_res⟩

private lemma addVal_Δ_IStar_odd_of_addVal_two_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {W : WeierstrassCurve R} {ϖ : R} (hϖ : Irreducible ϖ)
    (h2 : IsDiscreteValuationRing.addVal R 2 = 0) {k : ℕ}
    (hterm : W.IsTateTerminal ϖ (.IStar (2 * k + 1))) :
    IsDiscreteValuationRing.addVal R W.Δ = ((2 * k + 7 : ℕ) : ℕ∞) := by
  set v := IsDiscreteValuationRing.addVal R
  obtain ⟨hodd, hb₆_not⟩ := hterm.isTateOddStage_of_IStar_two_mul_add_one
  rw [WeierstrassCurve.isTateOddStage_iff] at hodd
  rcases hodd with ⟨ha₁, ha₂, ha₂_not, ha₃, ha₄, ha₆⟩
  have hva₁ : (1 : ℕ∞) ≤ v W.a₁ := coe_le_addVal_of_dvd hϖ ha₁
  have hva₂ : v W.a₂ = 1 := addVal_eq_of_le_of_lt v (coe_le_addVal_of_dvd hϖ ha₂)
    ((not_pow_dvd_iff_addVal_lt hϖ 2 W.a₂).mp ha₂_not)
  have hva₃ : ((k + 2 : ℕ) : ℕ∞) ≤ v W.a₃ := (pow_dvd_iff_le_addVal hϖ (k + 2) W.a₃).mp ha₃
  have hva₄ : ((k + 3 : ℕ) : ℕ∞) ≤ v W.a₄ := (pow_dvd_iff_le_addVal hϖ (k + 3) W.a₄).mp ha₄
  have hva₆ : ((2 * k + 4 : ℕ) : ℕ∞) ≤ v W.a₆ :=
    (pow_dvd_iff_le_addVal hϖ (2 * k + 4) W.a₆).mp ha₆
  have hv4 : v 4 = 0 := addVal_nat_eq_zero_of_two_eq_zero h2 (a := 2) (by norm_num)
  have hv8 : v 8 = 0 := addVal_nat_eq_zero_of_two_eq_zero h2 (a := 3) (by norm_num)
  have hvb₂ : v W.b₂ = 1 := by
    rw [WeierstrassCurve.b₂, addVal_add_of_lt_right v]
    · rw [AddValuation.map_mul, hv4, zero_add, hva₂]
    · rw [AddValuation.map_mul, hv4, zero_add, hva₂, AddValuation.map_pow]
      exact lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) (coe_mul_le_nsmul 2 hva₁)
  have hvb₄ : ((k + 3 : ℕ) : ℕ∞) ≤ v W.b₄ := by
    rw [WeierstrassCurve.b₄]
    refine addVal_add_le_of_le v ?_ ?_
    · rw [AddValuation.map_mul, h2, zero_add]; exact hva₄
    · rw [AddValuation.map_mul]
      exact le_trans (Nat.cast_le.mpr (by omega)) (coe_add_le_add hva₁ hva₃)
  have hvb₆ : v W.b₆ = ((2 * k + 4 : ℕ) : ℕ∞) := by
    refine addVal_eq_of_le_of_lt v ?_ ((not_pow_dvd_iff_addVal_lt hϖ (2 * k + 5) W.b₆).mp hb₆_not)
    rw [WeierstrassCurve.b₆]
    refine addVal_add_le_of_le v ?_ ?_
    · rw [AddValuation.map_pow]
      exact le_trans (Nat.cast_le.mpr (by omega)) (coe_mul_le_nsmul 2 hva₃)
    · rw [AddValuation.map_mul, hv4, zero_add]; exact hva₆
  have hvb₈ : v W.b₈ = ((2 * k + 5 : ℕ) : ℕ∞) := by
    have h4b₈ : v (4 * W.b₈) = ((2 * k + 5 : ℕ) : ℕ∞) := by
      rw [four_mul_b₈_eq, addVal_sub_of_lt_left v]
      · rw [AddValuation.map_mul, hvb₂, hvb₆]; norm_cast; omega
      · rw [AddValuation.map_mul, hvb₂, hvb₆, AddValuation.map_pow]
        exact lt_of_lt_of_le (by norm_cast; omega) (coe_mul_le_nsmul 2 hvb₄)
    rwa [AddValuation.map_mul, hv4, zero_add] at h4b₈
  have hΔ : W.Δ = -(W.b₂ ^ 2 * W.b₈) + -(8 * W.b₄ ^ 3) + -(27 * W.b₆ ^ 2) +
      9 * W.b₂ * W.b₄ * W.b₆ := by
    simp only [WeierstrassCurve.Δ]; ring
  have hterm1 : v (-(W.b₂ ^ 2 * W.b₈)) = ((2 * k + 7 : ℕ) : ℕ∞) := by
    simp only [AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow, hvb₂, hvb₈,
      nsmul_eq_mul]
    norm_cast; omega
  change v W.Δ = ((2 * k + 7 : ℕ) : ℕ∞)
  rw [hΔ, addVal_four_terms_eq v, hterm1]
  · rw [hterm1]
    simp only [AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow, hv8, zero_add]
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) (coe_mul_le_nsmul 3 hvb₄)
  · rw [hterm1]
    simp only [AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow, hvb₆, nsmul_eq_mul]
    exact lt_of_lt_of_le (by norm_cast; omega) le_add_self
  · rw [hterm1]
    simp only [AddValuation.map_mul, hvb₂, hvb₆]
    have hsum : ((2 * k + 8 : ℕ) : ℕ∞) ≤ 1 + v W.b₄ + ((2 * k + 4 : ℕ) : ℕ∞) :=
      le_trans (Nat.cast_le.mpr (by omega))
        (coe_add_le_add (coe_add_le_add (a := 1) le_rfl hvb₄) (b := 2 * k + 4) le_rfl)
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega))
      (le_trans hsum (by gcongr; exact le_add_self))

private lemma addVal_Δ_IStar_even_of_addVal_two_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {W : WeierstrassCurve R} {ϖ : R} (hϖ : Irreducible ϖ)
    (h2 : IsDiscreteValuationRing.addVal R 2 = 0) {k : ℕ}
    (hterm : W.IsTateTerminal ϖ (.IStar (2 * k + 2))) :
    IsDiscreteValuationRing.addVal R W.Δ = ((2 * k + 8 : ℕ) : ℕ∞) := by
  set v := IsDiscreteValuationRing.addVal R
  obtain ⟨heven, hdisc_not⟩ := hterm.isTateEvenStage_of_IStar_two_mul_add_two
  rw [WeierstrassCurve.isTateEvenStage_iff] at heven
  rcases heven with ⟨ha₁, ha₂, ha₂_not, ha₃, ha₄, ha₆⟩
  have hva₁ : (1 : ℕ∞) ≤ v W.a₁ := coe_le_addVal_of_dvd hϖ ha₁
  have hva₂ : v W.a₂ = 1 := addVal_eq_of_le_of_lt v (coe_le_addVal_of_dvd hϖ ha₂)
    ((not_pow_dvd_iff_addVal_lt hϖ 2 W.a₂).mp ha₂_not)
  have hva₃ : ((k + 3 : ℕ) : ℕ∞) ≤ v W.a₃ := (pow_dvd_iff_le_addVal hϖ (k + 3) W.a₃).mp ha₃
  have hva₄ : ((k + 3 : ℕ) : ℕ∞) ≤ v W.a₄ := (pow_dvd_iff_le_addVal hϖ (k + 3) W.a₄).mp ha₄
  have hva₆ : ((2 * k + 5 : ℕ) : ℕ∞) ≤ v W.a₆ :=
    (pow_dvd_iff_le_addVal hϖ (2 * k + 5) W.a₆).mp ha₆
  have hdisc : v (discrim W.a₂ W.a₄ W.a₆) = ((2 * k + 6 : ℕ) : ℕ∞) := by
    refine addVal_eq_of_le_of_lt v ?_ ((not_pow_dvd_iff_addVal_lt hϖ (2 * k + 7) _).mp hdisc_not)
    rw [discrim]
    refine addVal_sub_le_of_le v ?_ ?_
    · rw [AddValuation.map_pow]
      exact le_trans (Nat.cast_le.mpr (by omega)) (coe_mul_le_nsmul 2 hva₄)
    · rw [AddValuation.map_mul, AddValuation.map_mul, hva₂]
      exact le_trans (Nat.cast_le.mpr (by omega))
        (le_trans (coe_add_le_add (a := 1) le_rfl hva₆) (by rw [add_assoc]; exact le_add_self))
  have hv4 : v 4 = 0 := addVal_nat_eq_zero_of_two_eq_zero h2 (a := 2) (by norm_num)
  have hv8 : v 8 = 0 := addVal_nat_eq_zero_of_two_eq_zero h2 (a := 3) (by norm_num)
  have hvb₂ : v W.b₂ = 1 := by
    rw [WeierstrassCurve.b₂, addVal_add_of_lt_right v]
    · rw [AddValuation.map_mul, hv4, zero_add, hva₂]
    · rw [AddValuation.map_mul, hv4, zero_add, hva₂, AddValuation.map_pow]
      exact lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) (coe_mul_le_nsmul 2 hva₁)
  have hvb₄ : ((k + 3 : ℕ) : ℕ∞) ≤ v W.b₄ := by
    rw [WeierstrassCurve.b₄]
    refine addVal_add_le_of_le v ?_ ?_
    · rw [AddValuation.map_mul, h2, zero_add]; exact hva₄
    · rw [AddValuation.map_mul]
      exact le_trans (Nat.cast_le.mpr (by omega)) (coe_add_le_add hva₁ hva₃)
  have hvb₆ : ((2 * k + 5 : ℕ) : ℕ∞) ≤ v W.b₆ := by
    rw [WeierstrassCurve.b₆]
    refine addVal_add_le_of_le v ?_ ?_
    · rw [AddValuation.map_pow]
      exact le_trans (Nat.cast_le.mpr (by omega)) (coe_mul_le_nsmul 2 hva₃)
    · rw [AddValuation.map_mul, hv4, zero_add]; exact hva₆
  have hvb₈ : v W.b₈ = ((2 * k + 6 : ℕ) : ℕ∞) := by
    have hb8 : W.b₈ = -(discrim W.a₂ W.a₄ W.a₆) + W.a₁ ^ 2 * W.a₆ +
        -(W.a₁ * W.a₃ * W.a₄) + W.a₂ * W.a₃ ^ 2 := by
      rw [b₈_eq_neg_discrim_add]; ring
    rw [hb8, addVal_four_terms_eq v]
    · rw [AddValuation.map_neg, hdisc]
    · rw [AddValuation.map_neg, hdisc, AddValuation.map_mul, AddValuation.map_pow]
      exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega))
        (coe_add_le_add (coe_mul_le_nsmul 2 hva₁) hva₆)
    · rw [AddValuation.map_neg, hdisc, AddValuation.map_neg, AddValuation.map_mul,
        AddValuation.map_mul]
      exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega))
        (coe_add_le_add (coe_add_le_add hva₁ hva₃) hva₄)
    · rw [AddValuation.map_neg, hdisc, AddValuation.map_mul, AddValuation.map_pow, hva₂]
      exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega))
        (coe_add_le_add (a := 1) le_rfl (coe_mul_le_nsmul 2 hva₃))
  have hΔ : W.Δ = -(W.b₂ ^ 2 * W.b₈) + -(8 * W.b₄ ^ 3) + -(27 * W.b₆ ^ 2) +
      9 * W.b₂ * W.b₄ * W.b₆ := by
    simp only [WeierstrassCurve.Δ]; ring
  have hterm1 : v (-(W.b₂ ^ 2 * W.b₈)) = ((2 * k + 8 : ℕ) : ℕ∞) := by
    simp only [AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow, hvb₂, hvb₈,
      nsmul_eq_mul]
    norm_cast; omega
  change v W.Δ = ((2 * k + 8 : ℕ) : ℕ∞)
  rw [hΔ, addVal_four_terms_eq v, hterm1]
  · rw [hterm1]
    simp only [AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow, hv8, zero_add]
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) (coe_mul_le_nsmul 3 hvb₄)
  · rw [hterm1]
    simp only [AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow]
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega))
      (le_trans (coe_mul_le_nsmul 2 hvb₆) le_add_self)
  · rw [hterm1]
    simp only [AddValuation.map_mul, hvb₂]
    have hsum : ((2 * k + 9 : ℕ) : ℕ∞) ≤ 1 + v W.b₄ + v W.b₆ :=
      le_trans (Nat.cast_le.mpr (by omega))
        (coe_add_le_add (coe_add_le_add (a := 1) le_rfl hvb₄) hvb₆)
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega))
      (le_trans hsum (by gcongr; exact le_add_self))

/-- Discriminant valuation bound for additive Tate terminal models when `addVal R 2 = 0`. -/
theorem addVal_Δ_le_of_addVal_two_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {W : WeierstrassCurve R} {ϖ : R} (hϖ : Irreducible ϖ)
    {e₃ : ℕ} (h2 : IsDiscreteValuationRing.addVal R 2 = 0)
    (h3 : IsDiscreteValuationRing.addVal R 3 = e₃)
    {s : TauCeti.ReductionSymbol} (hs : ∀ n, s ≠ .I n)
    (hterm : W.IsTateTerminal ϖ s) :
    IsDiscreteValuationRing.addVal R W.Δ ≤ ((s.componentCount + 1 + 3 * e₃ : ℕ) : ℕ∞) := by
  set v := IsDiscreteValuationRing.addVal R
  have hv4 : v 4 = 0 := addVal_nat_eq_zero_of_two_eq_zero h2 (a := 2) (by norm_num)
  cases s with
  | I n => exact absurd rfl (hs n)
  | II =>
    rw [TauCeti.ReductionSymbol.componentCount_II]
    rw [WeierstrassCurve.isTateTerminal_II] at hterm
    rcases hterm with ⟨hb₂, ha₃, _, ha₆, ha₆_not⟩
    have hvb₂ : (1 : ℕ∞) ≤ v W.b₂ := coe_le_addVal_of_dvd hϖ hb₂
    have hva₃ : (1 : ℕ∞) ≤ v W.a₃ := coe_le_addVal_of_dvd hϖ ha₃
    have hva₆ : v W.a₆ = 1 := addVal_eq_of_le_of_lt v (coe_le_addVal_of_dvd hϖ ha₆)
      ((not_pow_dvd_iff_addVal_lt hϖ 2 W.a₆).mp ha₆_not)
    have hvb₆ : v W.b₆ = 1 := by
      rw [WeierstrassCurve.b₆, addVal_add_of_lt_right v]
      · rw [AddValuation.map_mul, hv4, zero_add, hva₆]
      · rw [AddValuation.map_mul, hv4, zero_add, hva₆, AddValuation.map_pow]
        exact lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) (coe_mul_le_nsmul 2 hva₃)
    simpa using addVal_Δ_le_of_addVal_two_eq_zero_of_b₆ W h2 h3 hvb₆ (by decide)
      (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 3) (coe_mul_le_nsmul 3 hvb₂))
  | III =>
    rw [TauCeti.ReductionSymbol.componentCount_III,
      addVal_Δ_III_of_addVal_two_eq_zero hϖ h2 hterm]
    norm_cast; omega
  | IV =>
    rw [TauCeti.ReductionSymbol.componentCount_IV]
    rw [WeierstrassCurve.isTateTerminal_IV] at hterm
    rcases hterm with ⟨hb₂, ha₃, _, ha₆, _, hb₆_not⟩
    have hvb₂ : (1 : ℕ∞) ≤ v W.b₂ := coe_le_addVal_of_dvd hϖ hb₂
    have hva₃ : (1 : ℕ∞) ≤ v W.a₃ := coe_le_addVal_of_dvd hϖ ha₃
    have hva₆ : (2 : ℕ∞) ≤ v W.a₆ := (pow_dvd_iff_le_addVal hϖ 2 W.a₆).mp ha₆
    have hvb₆ : v W.b₆ = 2 := by
      refine addVal_eq_of_le_of_lt v ?_ ((not_pow_dvd_iff_addVal_lt hϖ 3 W.b₆).mp hb₆_not)
      rw [WeierstrassCurve.b₆]
      refine addVal_add_le_of_le v ?_ ?_
      · rw [AddValuation.map_pow]; simpa using coe_mul_le_nsmul 2 hva₃
      · rw [AddValuation.map_mul, hv4, zero_add]; exact hva₆
    simpa using addVal_Δ_le_of_addVal_two_eq_zero_of_b₆ W h2 h3 hvb₆ (by decide)
      (lt_of_lt_of_le (by decide : (2 : ℕ∞) < 3) (coe_mul_le_nsmul 3 hvb₂))
  | IStar n =>
    rw [TauCeti.ReductionSymbol.componentCount_IStar]
    cases n with
    | zero =>
      rw [addVal_Δ_IStar_zero_of_addVal_two_eq_zero hϖ h2 hterm]
      norm_cast; omega
    | succ m =>
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hm : k + k + 1 = 2 * k + 1 := by omega
        rw [hm] at hterm ⊢
        rw [addVal_Δ_IStar_odd_of_addVal_two_eq_zero hϖ h2 hterm]
        norm_cast; omega
      · have hm : 2 * k + 1 + 1 = 2 * k + 2 := by omega
        rw [hm] at hterm ⊢
        rw [addVal_Δ_IStar_even_of_addVal_two_eq_zero hϖ h2 hterm]
        norm_cast; omega
  | IVStar =>
    rw [TauCeti.ReductionSymbol.componentCount_IVStar]
    rw [WeierstrassCurve.isTateTerminal_IVStar] at hterm
    rcases hterm with ⟨ha₁, ha₂, ha₃, _, ha₆, hb₆_not⟩
    have hvb₂ : (2 : ℕ∞) ≤ v W.b₂ :=
      (pow_dvd_iff_le_addVal hϖ 2 W.b₂).mp (WeierstrassCurve.pow_two_dvd_b₂ W ϖ ha₁ ha₂)
    have hvb₆ : v W.b₆ = 4 := addVal_eq_of_le_of_lt v
      ((pow_dvd_iff_le_addVal hϖ 4 W.b₆).mp
        (WeierstrassCurve.pow_add_four_dvd_b₆ W ϖ (n := 0) ha₃ ha₆))
      ((not_pow_dvd_iff_addVal_lt hϖ 5 W.b₆).mp hb₆_not)
    simpa using addVal_Δ_le_of_addVal_two_eq_zero_of_b₆ W h2 h3 hvb₆ (by decide)
      (lt_of_lt_of_le (by decide : (4 : ℕ∞) < 6) (coe_mul_le_nsmul 3 hvb₂))
  | IIIStar =>
    rw [TauCeti.ReductionSymbol.componentCount_IIIStar,
      addVal_Δ_IIIStar_of_addVal_two_eq_zero hϖ h2 hterm]
    norm_cast; omega
  | IIStar =>
    rw [TauCeti.ReductionSymbol.componentCount_IIStar]
    rw [WeierstrassCurve.isTateTerminal_IIStar] at hterm
    rcases hterm with ⟨ha₁, ha₂, ha₃, _, ha₆, ha₆_not⟩
    have hvb₂ : (2 : ℕ∞) ≤ v W.b₂ :=
      (pow_dvd_iff_le_addVal hϖ 2 W.b₂).mp (WeierstrassCurve.pow_two_dvd_b₂ W ϖ ha₁ ha₂)
    have hva₃ : (3 : ℕ∞) ≤ v W.a₃ := (pow_dvd_iff_le_addVal hϖ 3 W.a₃).mp ha₃
    have hva₆ : v W.a₆ = 5 := addVal_eq_of_le_of_lt v
      ((pow_dvd_iff_le_addVal hϖ 5 W.a₆).mp ha₆)
      ((not_pow_dvd_iff_addVal_lt hϖ 6 W.a₆).mp ha₆_not)
    have hvb₆ : v W.b₆ = 5 := by
      rw [WeierstrassCurve.b₆, addVal_add_of_lt_right v]
      · rw [AddValuation.map_mul, hv4, zero_add, hva₆]
      · rw [AddValuation.map_mul, hv4, zero_add, hva₆, AddValuation.map_pow]
        exact lt_of_lt_of_le (by decide : (5 : ℕ∞) < 6) (coe_mul_le_nsmul 2 hva₃)
    simpa using addVal_Δ_le_of_addVal_two_eq_zero_of_b₆ W h2 h3 hvb₆ (by decide)
      (lt_of_lt_of_le (by decide : (5 : ℕ∞) < 6) (coe_mul_le_nsmul 3 hvb₂))

end ResidueCharNotTwo

section ResidueCharTwo

/-- Additive valuation of `2 ^ a * 3 ^ b` when `addVal R 3 = 0`. -/
theorem addVal_nat_eq_mul_of_three_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {e₂ : ℕ}
    (h2 : IsDiscreteValuationRing.addVal R 2 = e₂)
    (h3 : IsDiscreteValuationRing.addVal R 3 = 0)
    {c : R} {a b : ℕ} (hc : c = 2 ^ a * 3 ^ b) :
    IsDiscreteValuationRing.addVal R c = ((a * e₂ : ℕ) : ℕ∞) := by
  rw [addVal_of_eq_two_pow_mul_three_pow hc, h2, h3, smul_zero, add_zero]
  simp [nsmul_eq_mul]

/-- If `v(2) = e₂`, `v(3) = 0`, `v(a₁) ≥ 1`, `v(a₄) ≥ 1`, `v(a₆) ≥ 1`, and both
`v(c₄) ≥ 4 * e₂ + 1` and `v(c₆) ≥ 6 * e₂ + 1`, then `v(b₂) ≥ 2 * e₂ + 1`. -/
theorem two_mul_add_one_le_addVal_b₂ {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (W : WeierstrassCurve R) {e₂ : ℕ}
    (h2 : IsDiscreteValuationRing.addVal R 2 = e₂)
    (h3 : IsDiscreteValuationRing.addVal R 3 = 0)
    (ha₁ : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.a₁)
    (ha₄ : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.a₄)
    (ha₆ : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.a₆)
    (hc₄ : ((4 * e₂ + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.c₄)
    (hc₆ : ((6 * e₂ + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.c₆) :
    ((2 * e₂ + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.b₂ := by
  set v := IsDiscreteValuationRing.addVal R
  have hv4 : v 4 = ((2 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 2) (b := 0) (by norm_num)
  have hv24 : v 24 = ((3 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 3) (b := 1) (by norm_num)
  have hv432 : v 432 = ((4 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 4) (b := 3) (by norm_num)
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨b, hb⟩ := addVal_eq_nat_of_lt_top v (lt_of_lt_of_le hlt le_top)
  have hble : b ≤ 2 * e₂ := by
    rw [hb] at hlt; norm_cast at hlt; omega
  have h24b₄ : v (24 * W.b₄) = ((2 * b : ℕ) : ℕ∞) := by
    have h1 := addVal_eq_of_sub_ge_of_lt v (a := W.b₂ ^ 2) (b := 24 * W.b₄)
      (k := ((4 * e₂ + 1 : ℕ) : ℕ∞))
      (by simpa [WeierstrassCurve.c₄] using hc₄)
      (by rw [AddValuation.map_pow, hb]; simp only [nsmul_eq_mul]; norm_cast; omega)
    rw [h1, AddValuation.map_pow, hb]; simp [nsmul_eq_mul]
  have hvb₄_lt : v W.b₄ < ⊤ := by
    by_contra h; rw [not_lt, top_le_iff] at h
    rw [AddValuation.map_mul, h, hv24, add_top] at h24b₄
    exact ENat.top_ne_natCast _ h24b₄
  obtain ⟨d₄, hd₄⟩ := addVal_eq_nat_of_lt_top v hvb₄_lt
  have hd₄_eq : 3 * e₂ + d₄ = 2 * b := by
    rw [AddValuation.map_mul, hv24, hd₄] at h24b₄; norm_cast at h24b₄
  have hlhs : ((3 * b + 1 : ℕ) : ℕ∞) ≤ v (W.b₂ ^ 3 - 432 * W.b₆) := by
    rw [← two_mul_c₆_add_three_mul_b₂_mul_c₄]
    refine addVal_add_le_of_le v ?_ ?_
    · rw [AddValuation.map_mul, h2]
      exact le_trans (Nat.cast_le.mpr (by omega)) (coe_add_le_add (a := e₂) le_rfl hc₆)
    · rw [AddValuation.map_mul, AddValuation.map_mul, h3, zero_add, hb]
      exact le_trans (Nat.cast_le.mpr (by omega)) (coe_add_le_add (a := b) le_rfl hc₄)
  have h432b₆ : v (432 * W.b₆) = ((3 * b : ℕ) : ℕ∞) := by
    have h1 := addVal_eq_of_sub_ge_of_lt v (a := W.b₂ ^ 3) (b := 432 * W.b₆)
      (k := ((3 * b + 1 : ℕ) : ℕ∞)) hlhs
      (by rw [AddValuation.map_pow, hb]; simp only [nsmul_eq_mul]; norm_cast; omega)
    rw [h1, AddValuation.map_pow, hb]; simp [nsmul_eq_mul]
  have hvb₆_lt : v W.b₆ < ⊤ := by
    by_contra h; rw [not_lt, top_le_iff] at h
    rw [AddValuation.map_mul, h, hv432, add_top] at h432b₆
    exact ENat.top_ne_natCast _ h432b₆
  obtain ⟨d₆, hd₆⟩ := addVal_eq_nat_of_lt_top v hvb₆_lt
  have hd₆_eq : 4 * e₂ + d₆ = 3 * b := by
    rw [AddValuation.map_mul, hv432, hd₆] at h432b₆; norm_cast at h432b₆
  have h4a₆ : ((2 * e₂ + 1 : ℕ) : ℕ∞) ≤ v (4 * W.a₆) := by
    rw [AddValuation.map_mul, hv4]; exact coe_add_le_add (a := 2 * e₂) le_rfl ha₆
  have hva₃_sq : v (W.a₃ ^ 2) = ((d₆ : ℕ) : ℕ∞) := by
    have h1 := addVal_eq_of_add_ge_of_lt v (a := -W.b₆) (b := W.a₃ ^ 2)
      (k := ((2 * e₂ + 1 : ℕ) : ℕ∞))
      (by
        have heq : -W.b₆ + W.a₃ ^ 2 = -(4 * W.a₆) := by simp only [WeierstrassCurve.b₆]; ring
        rw [heq, AddValuation.map_neg]; exact h4a₆)
      (by rw [AddValuation.map_neg, hd₆]; norm_cast; omega)
    rw [h1, AddValuation.map_neg, hd₆]
  have hva₃_lt : v W.a₃ < ⊤ := by
    by_contra h; rw [not_lt, top_le_iff] at h
    rw [AddValuation.map_pow, h] at hva₃_sq
    simp at hva₃_sq
  obtain ⟨c₃, hc₃⟩ := addVal_eq_nat_of_lt_top v hva₃_lt
  have hc₃_eq : 2 * c₃ = d₆ := by
    rw [AddValuation.map_pow, hc₃] at hva₃_sq; simp only [nsmul_eq_mul] at hva₃_sq
    norm_cast at hva₃_sq
  have h2a₄ : ((e₂ + 1 : ℕ) : ℕ∞) ≤ v (2 * W.a₄) := by
    rw [AddValuation.map_mul, h2]; exact coe_add_le_add (a := e₂) le_rfl ha₄
  have hva₁a₃ : v (W.a₁ * W.a₃) = ((d₄ : ℕ) : ℕ∞) := by
    have h1 := addVal_eq_of_add_ge_of_lt v (a := -W.b₄) (b := W.a₁ * W.a₃)
      (k := ((e₂ + 1 : ℕ) : ℕ∞))
      (by
        have heq : -W.b₄ + W.a₁ * W.a₃ = -(2 * W.a₄) := by simp only [WeierstrassCurve.b₄]; ring
        rw [heq, AddValuation.map_neg]; exact h2a₄)
      (by rw [AddValuation.map_neg, hd₄]; norm_cast; omega)
    rw [h1, AddValuation.map_neg, hd₄]
  have hva₁_lt : v W.a₁ < ⊤ := by
    by_contra h; rw [not_lt, top_le_iff] at h
    rw [AddValuation.map_mul, h, hc₃] at hva₁a₃
    simp at hva₁a₃
  obtain ⟨c₁, hc₁⟩ := addVal_eq_nat_of_lt_top v hva₁_lt
  have hc₁_ge : 1 ≤ c₁ := by rw [hc₁] at ha₁; norm_cast at ha₁
  have hc₁_eq : c₁ + c₃ = d₄ := by
    rw [AddValuation.map_mul, hc₁, hc₃] at hva₁a₃; norm_cast at hva₁a₃
  omega

/-- Given a Weierstrass curve over a DVR with `v(2) = e₂`, `v(3) = 0`, `v(a₁) ≥ 1`,
`v(c₄) = 2 * m`, `v(c₆) = 3 * m`, and sufficiently large `v(Δ)`, the exact numerator pair
`(nx, ny)` splits off `c₄` and `2 * c₄` in `R`, producing an integral approximate singular point
`(x₀, y₀) ∈ R × R` with controlled `a₄'` and `a₆'` valuations. -/
theorem exists_approx_singular_point {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (W : WeierstrassCurve R) {e₂ m d a4Min a6Min : ℕ}
    (h2 : IsDiscreteValuationRing.addVal R 2 = e₂)
    (h3 : IsDiscreteValuationRing.addVal R 3 = 0)
    (ha₁ : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.a₁)
    (hc₄ : IsDiscreteValuationRing.addVal R W.c₄ = ((2 * m : ℕ) : ℕ∞))
    (hc₆ : IsDiscreteValuationRing.addVal R W.c₆ = ((3 * m : ℕ) : ℕ∞))
    (hΔ : ((d : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.Δ)
    (ha4 : 4 * m + a4Min ≤ 2 * e₂ + d)
    (ha6 : 3 * m + a6Min ≤ d)
    (ha4_pos : 1 ≤ a4Min) (ha6_pos : 1 ≤ a6Min) :
    ∃ x₀ y₀ : R,
      2 * y₀ + W.a₁ * x₀ + W.a₃ = 0 ∧
      ((a4Min : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal R (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) ∧
      ((a6Min : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal R
          (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ + y₀ ^ 2) := by
  set v := IsDiscreteValuationRing.addVal R
  set nx : R := 18 * W.b₆ - W.b₂ * W.b₄
  set ny : R := -(W.a₁ * nx + W.a₃ * W.c₄)
  have hv4 : v 4 = ((2 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 2) (b := 0) (by norm_num)
  have hv6 : v 6 = ((e₂ : ℕ) : ℕ∞) := by
    simpa using addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 1) (b := 1) (by norm_num)
  have hv72 : v 72 = ((3 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 3) (b := 2) (by norm_num)
  have hquad := nx_quad_eq W
  have hcub := nx_cubic_eq W
  change 6 * nx ^ 2 + 4 * W.a₂ * nx * W.c₄ + 2 * W.a₄ * W.c₄ ^ 2 - W.a₁ * ny * W.c₄ =
    -72 * W.Δ at hquad
  change 4 * nx ^ 3 + 4 * W.a₂ * nx ^ 2 * W.c₄ + 4 * W.a₄ * nx * W.c₄ ^ 2 +
    4 * W.a₆ * W.c₄ ^ 3 + W.c₄ * ny ^ 2 = 4 * W.c₆ * W.Δ at hcub
  have hrhs1 : ((3 * e₂ + d : ℕ) : ℕ∞) ≤ v (-72 * W.Δ) := by
    rw [neg_mul, AddValuation.map_neg, AddValuation.map_mul, hv72]
    exact coe_add_le_add (a := 3 * e₂) le_rfl hΔ
  have hrhs2 : ((2 * e₂ + 3 * m + d : ℕ) : ℕ∞) ≤ v (4 * W.c₆ * W.Δ) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, hv4, hc₆]
    exact coe_add_le_add (coe_add_le_add (a := 2 * e₂) le_rfl (b := 3 * m) le_rfl) hΔ
  have hnx_ge : ((2 * m : ℕ) : ℕ∞) ≤ v nx := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨px, hpx⟩ := addVal_eq_nat_of_lt_top v (lt_of_lt_of_le hlt le_top)
    have hpx_lt : px < 2 * m := by rw [hpx] at hlt; norm_cast at hlt
    have hT1 : v (4 * nx ^ 3) = ((2 * e₂ + 3 * px : ℕ) : ℕ∞) := by
      rw [AddValuation.map_mul, hv4, AddValuation.map_pow, hpx]
      simp only [nsmul_eq_mul]; push_cast; ring
    have hrest2 : ((2 * e₂ + 3 * px + 1 : ℕ) : ℕ∞) ≤
        v (4 * W.a₂ * nx ^ 2 * W.c₄ + 4 * W.a₄ * nx * W.c₄ ^ 2 + 4 * W.a₆ * W.c₄ ^ 3) := by
      refine addVal_add_le_of_le v (addVal_add_le_of_le v ?_ ?_) ?_
      · rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hv4,
          AddValuation.map_pow, hpx, hc₄]
        simp only [nsmul_eq_mul]
        exact le_trans (Nat.cast_le.mpr (by omega))
          (coe_add_le_add (coe_add_le_add (le_add_of_nonneg_right bot_le) (b := 2 * px) le_rfl)
            (b := 2 * m) le_rfl)
      · rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hv4, hpx,
          AddValuation.map_pow, hc₄]
        simp only [nsmul_eq_mul]
        exact le_trans (Nat.cast_le.mpr (by omega))
          (coe_add_le_add (coe_add_le_add (le_add_of_nonneg_right bot_le) (b := px) le_rfl)
            (b := 2 * (2 * m)) le_rfl)
      · rw [AddValuation.map_mul, AddValuation.map_mul, hv4, AddValuation.map_pow, hc₄]
        simp only [nsmul_eq_mul]
        exact le_trans (Nat.cast_le.mpr (by omega))
          (coe_add_le_add (le_add_of_nonneg_right bot_le) (b := 3 * (2 * m)) le_rfl)
    have hT1_plus_T5 : ((2 * e₂ + 3 * px + 1 : ℕ) : ℕ∞) ≤ v (4 * nx ^ 3 + W.c₄ * ny ^ 2) := by
      have heq : 4 * nx ^ 3 + W.c₄ * ny ^ 2 =
          4 * W.c₆ * W.Δ -
            (4 * W.a₂ * nx ^ 2 * W.c₄ + 4 * W.a₄ * nx * W.c₄ ^ 2 + 4 * W.a₆ * W.c₄ ^ 3) := by
        linear_combination hcub
      rw [heq]
      exact addVal_sub_le_of_le v (le_trans (Nat.cast_le.mpr (by omega)) hrhs2) hrest2
    have hT5 : v (W.c₄ * ny ^ 2) = ((2 * e₂ + 3 * px : ℕ) : ℕ∞) := by
      have h1 := addVal_eq_of_add_ge_of_lt v hT1_plus_T5
        (by rw [hT1]; norm_cast; omega)
      rw [h1, hT1]
    have hny_lt : v ny < ⊤ := by
      by_contra h; rw [not_lt, top_le_iff] at h
      rw [AddValuation.map_mul, hc₄, AddValuation.map_pow, h] at hT5
      exact ENat.top_ne_natCast (2 * e₂ + 3 * px) (by simpa [Nat.cast_add, Nat.cast_mul] using hT5)
    obtain ⟨py, hpy⟩ := addVal_eq_nat_of_lt_top v hny_lt
    have hpy_eq : 2 * m + 2 * py = 2 * e₂ + 3 * px := by
      rw [AddValuation.map_mul, hc₄, AddValuation.map_pow, hpy] at hT5
      simp only [nsmul_eq_mul] at hT5; norm_cast at hT5
    have hS1 : v (6 * nx ^ 2) = ((e₂ + 2 * px : ℕ) : ℕ∞) := by
      rw [AddValuation.map_mul, hv6, AddValuation.map_pow, hpx]
      simp only [nsmul_eq_mul]; push_cast; ring
    have hS1_ge : ((e₂ + 2 * px + 1 : ℕ) : ℕ∞) ≤ v (6 * nx ^ 2) := by
      have heq : 6 * nx ^ 2 = -72 * W.Δ -
          (4 * W.a₂ * nx * W.c₄ + 2 * W.a₄ * W.c₄ ^ 2 - W.a₁ * ny * W.c₄) := by
        linear_combination hquad
      rw [heq]
      refine addVal_sub_le_of_le v (le_trans (Nat.cast_le.mpr (by omega)) hrhs1)
        (addVal_sub_le_of_le v (addVal_add_le_of_le v ?_ ?_) ?_)
      · rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hv4, hpx, hc₄]
        exact le_trans (Nat.cast_le.mpr (by omega))
          (coe_add_le_add (coe_add_le_add (le_add_of_nonneg_right bot_le) (b := px) le_rfl)
            (b := 2 * m) le_rfl)
      · rw [AddValuation.map_mul, AddValuation.map_mul, h2, AddValuation.map_pow, hc₄]
        simp only [nsmul_eq_mul]
        exact le_trans (Nat.cast_le.mpr (by omega))
          (coe_add_le_add (le_add_of_nonneg_right bot_le) (b := 2 * (2 * m)) le_rfl)
      · rw [AddValuation.map_mul, AddValuation.map_mul, hpy, hc₄]
        exact le_trans (Nat.cast_le.mpr (by omega))
          (coe_add_le_add (coe_add_le_add ha₁ (b := py) le_rfl) (b := 2 * m) le_rfl)
    rw [hS1] at hS1_ge; norm_cast at hS1_ge; omega
  have hny_ge : ((e₂ + 2 * m : ℕ) : ℕ∞) ≤ v ny := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨py, hpy⟩ := addVal_eq_nat_of_lt_top v (lt_of_lt_of_le hlt le_top)
    have hpy_lt : py < e₂ + 2 * m := by rw [hpy] at hlt; norm_cast at hlt
    have hT5_ge : ((2 * e₂ + 6 * m : ℕ) : ℕ∞) ≤ v (W.c₄ * ny ^ 2) := by
      have heq : W.c₄ * ny ^ 2 = 4 * W.c₆ * W.Δ -
          (4 * nx ^ 3 + 4 * W.a₂ * nx ^ 2 * W.c₄ + 4 * W.a₄ * nx * W.c₄ ^ 2 +
            4 * W.a₆ * W.c₄ ^ 3) := by
        linear_combination hcub
      rw [heq]
      refine addVal_sub_le_of_le v (le_trans (Nat.cast_le.mpr (by omega)) hrhs2)
        (addVal_add_le_of_le v (addVal_add_le_of_le v (addVal_add_le_of_le v ?_ ?_) ?_) ?_)
      · rw [AddValuation.map_mul, hv4, AddValuation.map_pow]
        exact le_trans (Nat.cast_le.mpr (by omega))
          (coe_add_le_add (a := 2 * e₂) le_rfl (coe_mul_le_nsmul 3 hnx_ge))
      · rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hv4,
          AddValuation.map_pow, hc₄]
        exact le_trans (Nat.cast_le.mpr (by omega))
          (coe_add_le_add
            (coe_add_le_add (le_add_of_nonneg_right bot_le) (coe_mul_le_nsmul 2 hnx_ge))
            (b := 2 * m) le_rfl)
      · rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hv4,
          AddValuation.map_pow, hc₄]
        simp only [nsmul_eq_mul]
        exact le_trans (Nat.cast_le.mpr (by omega))
          (coe_add_le_add (coe_add_le_add (le_add_of_nonneg_right bot_le) hnx_ge)
            (b := 2 * (2 * m)) le_rfl)
      · rw [AddValuation.map_mul, AddValuation.map_mul, hv4, AddValuation.map_pow, hc₄]
        simp only [nsmul_eq_mul]
        exact le_trans (Nat.cast_le.mpr (by omega))
          (coe_add_le_add (le_add_of_nonneg_right bot_le) (b := 3 * (2 * m)) le_rfl)
    rw [AddValuation.map_mul, hc₄, AddValuation.map_pow, hpy] at hT5_ge
    simp only [nsmul_eq_mul] at hT5_ge; norm_cast at hT5_ge; omega
  have hc4_dvd_nx : W.c₄ ∣ nx :=
    IsDiscreteValuationRing.addVal_le_iff_dvd.mp (by rw [hc₄]; exact hnx_ge)
  have h2c4_dvd_ny : 2 * W.c₄ ∣ ny :=
    IsDiscreteValuationRing.addVal_le_iff_dvd.mp (by
      rw [AddValuation.map_mul, h2, hc₄]; exact_mod_cast hny_ge)
  obtain ⟨x₀, hx₀⟩ := hc4_dvd_nx
  obtain ⟨y₀, hy₀⟩ := h2c4_dvd_ny
  have hc4_ne : W.c₄ ≠ 0 := fun h0 ↦ by
    have : v W.c₄ = ⊤ := by rw [h0, AddValuation.map_zero]
    rw [hc₄] at this; exact ENat.top_ne_natCast _ this.symm
  refine ⟨x₀, y₀, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hc4_ne
    have hny_def : ny = -(W.a₁ * nx + W.a₃ * W.c₄) := rfl
    rw [hx₀, hy₀] at hny_def
    linear_combination hny_def
  · have hmul : 2 * W.c₄ ^ 2 * (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) = -72 * W.Δ := by
      rw [← hquad, hx₀, hy₀]; ring
    have hv_mul : ((3 * e₂ + d : ℕ) : ℕ∞) ≤
        v (2 * W.c₄ ^ 2) + v (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) := by
      rw [← AddValuation.map_mul, hmul]; exact hrhs1
    have hv_pref : v (2 * W.c₄ ^ 2) = ((e₂ + 4 * m : ℕ) : ℕ∞) := by
      rw [AddValuation.map_mul, h2, AddValuation.map_pow, hc₄]
      simp only [nsmul_eq_mul]; push_cast; ring
    rw [hv_pref] at hv_mul
    by_cases htop : v (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v (lt_top_iff_ne_top.mpr htop)
      rw [hn] at hv_mul ⊢; norm_cast at hv_mul ⊢; omega
  · have hmul : 4 * W.c₄ ^ 3 * (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ + y₀ ^ 2) =
        4 * W.c₆ * W.Δ := by
      rw [← hcub, hx₀, hy₀]; ring
    have hv_mul : ((2 * e₂ + 3 * m + d : ℕ) : ℕ∞) ≤
        v (4 * W.c₄ ^ 3) + v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ + y₀ ^ 2) := by
      rw [← AddValuation.map_mul, hmul]; exact hrhs2
    have hv_pref : v (4 * W.c₄ ^ 3) = ((2 * e₂ + 6 * m : ℕ) : ℕ∞) := by
      rw [AddValuation.map_mul, hv4, AddValuation.map_pow, hc₄]
      simp only [nsmul_eq_mul]; push_cast; ring
    rw [hv_pref] at hv_mul
    by_cases htop : v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ + y₀ ^ 2) = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v (lt_top_iff_ne_top.mpr htop)
      rw [hn] at hv_mul ⊢; norm_cast at hv_mul ⊢; omega

/-- Reduction from `v(Δ) > 6 * e₂ + N` to either large `(c₄, c₆)` or exact `(2m, 3m)`
valuations for `(c₄, c₆)` when `v(3) = 0`. -/
theorem addVal_c₄_c₆_of_gt_Δ {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (W : WeierstrassCurve R) {e₂ N : ℕ}
    (h2 : IsDiscreteValuationRing.addVal R 2 = e₂)
    (h3 : IsDiscreteValuationRing.addVal R 3 = 0)
    (hΔ : ((6 * e₂ + N + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.Δ) :
    (((12 * e₂ + N + 1 : ℕ) : ℕ∞) ≤ 3 • IsDiscreteValuationRing.addVal R W.c₄ ∧
      ((12 * e₂ + N + 1 : ℕ) : ℕ∞) ≤ 2 • IsDiscreteValuationRing.addVal R W.c₆) ∨
    ∃ m : ℕ, 6 * m ≤ 12 * e₂ + N ∧
      IsDiscreteValuationRing.addVal R W.c₄ = ((2 * m : ℕ) : ℕ∞) ∧
      IsDiscreteValuationRing.addVal R W.c₆ = ((3 * m : ℕ) : ℕ∞) := by
  set v := IsDiscreteValuationRing.addVal R
  have hv1728 : v 1728 = ((6 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 6) (b := 3) (by norm_num)
  have hdiff : ((12 * e₂ + N + 1 : ℕ) : ℕ∞) ≤ v (W.c₄ ^ 3 - W.c₆ ^ 2) := by
    rw [← mul_1728_Δ_eq, AddValuation.map_mul, hv1728]
    exact le_trans (Nat.cast_le.mpr (by omega)) (coe_add_le_add (a := 6 * e₂) le_rfl hΔ)
  by_cases hc4 : ((12 * e₂ + N + 1 : ℕ) : ℕ∞) ≤ 3 • v W.c₄
  · left
    refine ⟨hc4, ?_⟩
    rw [← AddValuation.map_pow] at hc4 ⊢
    have heq : W.c₆ ^ 2 = W.c₄ ^ 3 - (W.c₄ ^ 3 - W.c₆ ^ 2) := by ring
    rw [heq]
    exact addVal_sub_le_of_le v hc4 hdiff
  · right
    rw [not_le] at hc4
    have hc4_lt : v W.c₄ < ⊤ := by
      by_contra h; rw [not_lt, top_le_iff] at h; rw [h] at hc4
      simp at hc4
    obtain ⟨n4, hn4⟩ := addVal_eq_nat_of_lt_top v hc4_lt
    have hn4_lt : 3 * n4 ≤ 12 * e₂ + N := by
      rw [hn4] at hc4; simp only [nsmul_eq_mul] at hc4; norm_cast at hc4; omega
    have hpow_eq : v (W.c₆ ^ 2) = v (W.c₄ ^ 3) :=
      addVal_eq_of_sub_ge_of_lt v hdiff (by rwa [AddValuation.map_pow])
    have hc6_lt : v W.c₆ < ⊤ := by
      by_contra h; rw [not_lt, top_le_iff] at h
      rw [AddValuation.map_pow, AddValuation.map_pow, h, hn4] at hpow_eq
      have : (2 • (⊤ : ℕ∞)) = ⊤ := by simp
      rw [this] at hpow_eq; simp only [nsmul_eq_mul] at hpow_eq
      exact ENat.top_ne_natCast _ (by exact_mod_cast hpow_eq)
    obtain ⟨n6, hn6⟩ := addVal_eq_nat_of_lt_top v hc6_lt
    have heq : 2 * n6 = 3 * n4 := by
      rw [AddValuation.map_pow, AddValuation.map_pow, hn4, hn6] at hpow_eq
      simp only [nsmul_eq_mul] at hpow_eq; norm_cast at hpow_eq
    refine ⟨n4 / 2, by omega, ?_, ?_⟩
    · rw [hn4]; congr 1; omega
    · rw [hn6]; congr 1; omega

end ResidueCharTwo

end PaperLib.NumberTheory.TateDiscriminant
