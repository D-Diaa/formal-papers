module

public import PaperLib.RingTheory.MvPowerSeries.CoordAuto
public import PaperLib.RingTheory.MvPowerSeries.Derivation
public import PaperLib.RingTheory.MvPowerSeries.JetGroup
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.RingTheory.MvPowerSeries.Order

/-!
# Multivariate Formal Vector Fields and Formal Singular Foliations

This module develops the theory of multivariate formal vector fields over a commutative ring `R`,
their vanishing-order filtration, the pushforward action of formal coordinate automorphisms
`MvPowerSeries.CoordAuto σ R`, and formal singular foliations at the origin.

All definitions and theorems are universe-polymorphic (`Type*`) and rely solely on standard Lean
axioms.

## Main declarations

- `MvPowerSeries.FormalVectorField`: formal vector fields as `R`-derivations of
  `MvPowerSeries σ R`, with Leibniz bracket identities
  `MvPowerSeries.FormalVectorField.lie_smul_right` and
  `MvPowerSeries.FormalVectorField.lie_smul_left`.
- `MvPowerSeries.FormalVectorField.vanishingSubmodule`,
  `MvPowerSeries.FormalVectorField.vanishingLieSubalgebra`,
  `MvPowerSeries.FormalVectorField.vanishingLieIdeal`,
  `MvPowerSeries.FormalVectorField.linearPart`: vanishing-order filtration by `k : ℕ`,
  compatibility with the Lie bracket and powers of `MvPowerSeries.varsIdeal`, and the linear-part
  homomorphism with kernel equal to order-`2` vanishing vector fields.
- `MvPowerSeries.CoordAuto.pushforwardDeriv`: covariant `R`-Lie-algebra equivalence action of
  `MvPowerSeries.CoordAuto σ R` on `MvPowerSeries.FormalVectorField σ R`, preserving the
  vanishing-order filtration for every `k ≥ 1`.
- `MvPowerSeries.FormalSingularFoliation`: finitely generated involutive `MvPowerSeries σ R`-
  submodules of vector fields vanishing at the origin, together with their vanishing filtration,
  quadratic vanishing predicate `IsQuadraticallyVanishing`, infinitesimal symmetry Lie algebra
  `infSym`, outer symmetry quotient `outLieAlgebra`, symmetry group `symGroup`, and formal
  isomorphism relation `IsIsomorphic`.
- Canonical examples and positive/negative witnesses: `bot`, `allVanishing`, `ofPrincipal`,
  `concentricCircles`, and `spiral`.
-/

public section

namespace MvPowerSeries

/-! ### 1. Formal vector fields and Leibniz bracket identities -/

/-- A multivariate formal vector field over a commutative ring `R` is an `R`-derivation of
`MvPowerSeries σ R`. -/
abbrev FormalVectorField (σ R : Type*) [CommRing R] :=
  Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)

namespace FormalVectorField

section Leibniz

variable {σ R : Type*} [CommRing R]

/-- Right Leibniz rule for the Lie bracket of formal vector fields:
`⁅X, f • Y⁆ = f • ⁅X, Y⁆ + X f • Y`. -/
theorem lie_smul_right (X Y : FormalVectorField σ R) (f : MvPowerSeries σ R) :
    ⁅X, f • Y⁆ = f • ⁅X, Y⁆ + X f • Y := by
  refine Derivation.ext fun g ↦ ?_
  simp only [Derivation.commutator_apply, _root_.smul_apply, _root_.add_apply,
    smul_eq_mul, Derivation.leibniz]
  ring

/-- Left Leibniz rule for the Lie bracket of formal vector fields:
`⁅f • X, Y⁆ = f • ⁅X, Y⁆ - Y f • X`. -/
theorem lie_smul_left (X Y : FormalVectorField σ R) (f : MvPowerSeries σ R) :
    ⁅f • X, Y⁆ = f • ⁅X, Y⁆ - Y f • X := by
  refine Derivation.ext fun g ↦ ?_
  simp only [Derivation.commutator_apply, _root_.smul_apply, _root_.sub_apply,
    smul_eq_mul, Derivation.leibniz]
  ring

/-- Lie bracket of two scalar multiples of the same formal vector field:
`⁅f • X, g • X⁆ = (f * X g - g * X f) • X`. -/
theorem lie_smul_self (X : FormalVectorField σ R) (f g : MvPowerSeries σ R) :
    ⁅f • X, g • X⁆ = (f * X g - g * X f) • X := by
  refine Derivation.ext fun h ↦ ?_
  simp only [Derivation.commutator_apply, _root_.smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

end Leibniz

end FormalVectorField

/-! ### 2. Ideal powers and vanishing-order filtration -/

section IdealPow

variable {σ R : Type*} [CommRing R]

/-- Over a finite variable set, a multivariate formal power series lies in the `n`-th power of
`MvPowerSeries.varsIdeal σ R` if and only if all coefficients of total degree strictly less than
`n` vanish. -/
theorem mem_varsIdeal_pow_iff [Finite σ] {f : MvPowerSeries σ R} {n : ℕ} :
    f ∈ varsIdeal σ R ^ n ↔ ∀ d : σ →₀ ℕ, d.degree < n → coeff d f = 0 := by
  refine ⟨coeff_eq_zero_of_mem_varsIdeal_pow, fun h ↦ ?_⟩
  have htrunc : (f.truncTotal n : MvPowerSeries σ R) = 0 := by
    ext d
    rw [coeff_zero, MvPolynomial.coeff_coe, coeff_truncTotal_eq_ite]
    split_ifs with hd
    · exact h d hd
    · rfl
  have hmem := sub_truncTotal_mem_varsIdeal_pow f n
  rwa [htrunc, sub_zero] at hmem

private lemma le_order_iff_coeff_eq_zero {f : MvPowerSeries σ R} {k : ℕ} :
    ((k : ℕ) : ℕ∞) ≤ f.order ↔ ∀ d : σ →₀ ℕ, d.degree < k → coeff d f = 0 := by
  simp only [MvPowerSeries.le_order_iff, Nat.cast_lt]

end IdealPow

namespace FormalVectorField

section VanishingFiltration

variable (σ R : Type*) [CommRing R]

/-- The `MvPowerSeries σ R`-submodule of formal vector fields vanishing to order at least `k` at
the origin, meaning every component `D (X i)` has no terms of total degree strictly less than
`k`. -/
noncomputable def vanishingSubmodule (k : ℕ) :
    Submodule (MvPowerSeries σ R) (FormalVectorField σ R) where
  carrier := {D | ∀ i : σ, ∀ d : σ →₀ ℕ, d.degree < k → coeff d (D (X i)) = 0}
  zero_mem' i d _ := by simp
  add_mem' {D₁ D₂} h₁ h₂ i d hd := by
    rw [_root_.add_apply, map_add, h₁ i d hd, h₂ i d hd, add_zero]
  smul_mem' f {D} hD i d hd := by
    classical
    rw [_root_.smul_apply, smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    have huv2 : uv.2.degree < k := by
      have hdeg : uv.1.degree + uv.2.degree = d.degree := by rw [← map_add, huv]
      omega
    rw [hD i uv.2 huv2, mul_zero]

variable {σ R}

/-- Membership in `FormalVectorField.vanishingSubmodule` in terms of coefficients. -/
theorem mem_vanishingSubmodule_iff {k : ℕ} {D : FormalVectorField σ R} :
    D ∈ vanishingSubmodule σ R k ↔
      ∀ i : σ, ∀ d : σ →₀ ℕ, d.degree < k → coeff d (D (X i)) = 0 := by
  rfl

/-- Membership in `FormalVectorField.vanishingSubmodule` in terms of `MvPowerSeries.order`. -/
theorem mem_vanishingSubmodule_iff_order {k : ℕ} {D : FormalVectorField σ R} :
    D ∈ vanishingSubmodule σ R k ↔ ∀ i : σ, ((k : ℕ) : ℕ∞) ≤ (D (X i)).order := by
  simp only [mem_vanishingSubmodule_iff, le_order_iff_coeff_eq_zero]

/-- A formal vector field vanishes to order at least `1` at the origin if and only if each
component `D (X i)` has zero constant term. -/
theorem mem_vanishingSubmodule_one_iff {D : FormalVectorField σ R} :
    D ∈ vanishingSubmodule σ R 1 ↔ ∀ i : σ, constantCoeff (D (X i)) = 0 := by
  simp only [mem_vanishingSubmodule_iff]
  constructor
  · intro h i
    rw [← coeff_zero_eq_constantCoeff]
    exact h i 0 (by simp)
  · intro h i d hd
    have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)
    subst hd0
    rw [coeff_zero_eq_constantCoeff]
    exact h i

/-- The `0`-th vanishing submodule is the entire module of formal vector fields. -/
@[simp]
theorem vanishingSubmodule_zero : vanishingSubmodule σ R 0 = ⊤ := by
  ext D
  simp [mem_vanishingSubmodule_iff]

/-- The vanishing-order submodules form an antitone filtration in `k`. -/
theorem vanishingSubmodule_antitone : Antitone (vanishingSubmodule σ R) := by
  intro m k hmk D hD i d hd
  exact hD i d (lt_of_lt_of_le hd hmk)

/-- The Euler derivation vanishes to order at least `1` at the origin. -/
theorem eulerDerivation_mem_vanishingSubmodule_one :
    (eulerDerivation σ R : FormalVectorField σ R) ∈ vanishingSubmodule σ R 1 := by
  rw [mem_vanishingSubmodule_one_iff]
  intro i
  rw [eulerDerivation_X, constantCoeff_X]

/-- A formal vector field vanishing to order `k` maps a power series vanishing to order `m` to a
power series vanishing to order `m + k - 1`. -/
theorem vanishingSubmodule_apply_coeff_eq_zero [Finite σ] {k m : ℕ} {D : FormalVectorField σ R}
    {f : MvPowerSeries σ R} (hD : D ∈ vanishingSubmodule σ R k)
    (hf : ∀ d : σ →₀ ℕ, d.degree < m → coeff d f = 0) {d : σ →₀ ℕ} (hd : d.degree < m + k - 1) :
    coeff d (D f) = 0 := by
  classical
  let _ := Fintype.ofFinite σ
  rw [derivation_apply_eq_sum_pderiv_smul, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [smul_eq_mul, coeff_mul]
  refine Finset.sum_eq_zero fun uv huv ↦ ?_
  rw [Finset.mem_antidiagonal] at huv
  have hdeg : uv.1.degree + uv.2.degree = d.degree := by rw [← map_add, huv]
  by_cases huv2 : uv.2.degree < k
  · rw [(mem_vanishingSubmodule_iff.mp hD) i uv.2 huv2, mul_zero]
  · have huv1 : (uv.1 + Finsupp.single i 1).degree < m := by
      rw [map_add, Finsupp.degree_single]
      omega
    rw [coeff_pderiv, hf (uv.1 + Finsupp.single i 1) huv1, zero_mul, zero_mul]

/-- A formal vector field in `vanishingSubmodule σ R k` maps `varsIdeal σ R ^ m` into
`varsIdeal σ R ^ (m + k - 1)`. -/
theorem vanishingSubmodule_apply_mem_varsIdeal_pow [Finite σ] {k m : ℕ}
    {D : FormalVectorField σ R} {f : MvPowerSeries σ R} (hD : D ∈ vanishingSubmodule σ R k)
    (hf : f ∈ varsIdeal σ R ^ m) : D f ∈ varsIdeal σ R ^ (m + k - 1) := by
  rw [mem_varsIdeal_pow_iff] at hf ⊢
  intro d hd
  exact vanishingSubmodule_apply_coeff_eq_zero hD hf hd

/-- The Lie bracket respects the vanishing-order filtration:
`[vanishingSubmodule k, vanishingSubmodule l] ⊆ vanishingSubmodule (k + l - 1)`. -/
theorem lie_mem_vanishingSubmodule [Finite σ] {k l : ℕ} {D₁ D₂ : FormalVectorField σ R}
    (h₁ : D₁ ∈ vanishingSubmodule σ R k) (h₂ : D₂ ∈ vanishingSubmodule σ R l) :
    ⁅D₁, D₂⁆ ∈ vanishingSubmodule σ R (k + l - 1) := by
  rw [mem_vanishingSubmodule_iff]
  intro i d hd
  rw [Derivation.commutator_apply, map_sub]
  have h12 : coeff d (D₁ (D₂ (X i))) = 0 :=
    vanishingSubmodule_apply_coeff_eq_zero h₁ (mem_vanishingSubmodule_iff.mp h₂ i)
      (by omega)
  have h21 : coeff d (D₂ (D₁ (X i))) = 0 :=
    vanishingSubmodule_apply_coeff_eq_zero h₂ (mem_vanishingSubmodule_iff.mp h₁ i) hd
  rw [h12, h21, sub_zero]

private lemma eq_single_one_of_degree_eq_one {d : σ →₀ ℕ} (hd : d.degree = 1) :
    ∃ j : σ, d = Finsupp.single j 1 := by
  classical
  have hne : d ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hd
    exact zero_ne_one hd
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hpos : 0 < d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  have hle : d j ≤ d.degree := by
    rw [Finsupp.degree_apply]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
  have hdj : d j = 1 := by omega
  refine ⟨j, ?_⟩
  ext k
  by_cases hkj : k = j
  · subst hkj; simp [hdj]
  · rw [Finsupp.single_eq_of_ne hkj]
    by_contra hk0
    have hkmem : k ∈ d.support := Finsupp.mem_support_iff.mpr hk0
    have hsum : d j + d k ≤ d.degree := by
      rw [Finsupp.degree_apply]
      have hpair : ({j, k} : Finset σ) ⊆ d.support := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ d x) hpair
        (fun _ _ _ ↦ Nat.zero_le _)
      rwa [Finset.sum_pair (Ne.symm hkj)] at hsum_le
    have hkpos : 0 < d k := Nat.pos_of_ne_zero hk0
    omega

variable (σ R)

/-- For `k ≥ 1`, formal vector fields vanishing to order at least `k` form an `R`-Lie subalgebra
of `FormalVectorField σ R`. -/
noncomputable def vanishingLieSubalgebra [Fintype σ] (k : ℕ) (hk : 1 ≤ k) :
    LieSubalgebra R (FormalVectorField σ R) where
  toSubmodule := (vanishingSubmodule σ R k).restrictScalars R
  lie_mem' {D₁ D₂} h₁ h₂ :=
    vanishingSubmodule_antitone (by omega : k ≤ k + k - 1) (lie_mem_vanishingSubmodule h₁ h₂)

/-- Membership in `FormalVectorField.vanishingLieSubalgebra` coincides with membership in
`FormalVectorField.vanishingSubmodule`. -/
@[simp]
theorem mem_vanishingLieSubalgebra_iff [Fintype σ] {k : ℕ} {hk : 1 ≤ k}
    {D : FormalVectorField σ R} :
    D ∈ vanishingLieSubalgebra σ R k hk ↔ D ∈ vanishingSubmodule σ R k := by
  rfl

/-- For `k ≥ 1`, formal vector fields vanishing to order at least `k` form a Lie ideal of the Lie
algebra of vector fields vanishing at the origin. -/
noncomputable def vanishingLieIdeal [Fintype σ] (k : ℕ) (hk : 1 ≤ k) :
    LieIdeal R (vanishingLieSubalgebra σ R 1 le_rfl) where
  carrier := {D | D.1 ∈ vanishingSubmodule σ R k}
  zero_mem' := (vanishingSubmodule σ R k).zero_mem
  add_mem' {D₁ D₂} h₁ h₂ := (vanishingSubmodule σ R k).add_mem h₁ h₂
  smul_mem' r {D} hD := ((vanishingSubmodule σ R k).restrictScalars R).smul_mem r hD
  lie_mem {D₁ D₂} h₂ := by
    have h1 : D₁.1 ∈ vanishingSubmodule σ R 1 := D₁.2
    have hbr := lie_mem_vanishingSubmodule h1 h₂
    exact vanishingSubmodule_antitone (by omega : k ≤ 1 + k - 1) hbr

/-- Membership in `FormalVectorField.vanishingLieIdeal`. -/
@[simp]
theorem mem_vanishingLieIdeal_iff [Fintype σ] {k : ℕ} {hk : 1 ≤ k}
    {D : vanishingLieSubalgebra σ R 1 le_rfl} :
    D ∈ vanishingLieIdeal σ R k hk ↔ D.1 ∈ vanishingSubmodule σ R k := by
  rfl

/-- The linear part at the origin of a formal vector field vanishing at `0`, sending `D` to the
matrix `(coeff (single j 1) (D (X i)))_{i, j}`. -/
noncomputable def linearPart [Fintype σ] :
    vanishingLieSubalgebra σ R 1 le_rfl →ₗ[R] Matrix σ σ R where
  toFun D i j := coeff (Finsupp.single j 1) (D.1 (X i))
  map_add' D₁ D₂ := by
    ext i j
    change coeff (Finsupp.single j 1) ((D₁.1 + D₂.1) (X i)) =
      coeff (Finsupp.single j 1) (D₁.1 (X i)) + coeff (Finsupp.single j 1) (D₂.1 (X i))
    rw [_root_.add_apply, map_add]
  map_smul' r D := by
    ext i j
    change coeff (Finsupp.single j 1) ((r • D.1) (X i)) =
      r • coeff (Finsupp.single j 1) (D.1 (X i))
    rw [_root_.smul_apply, map_smul]

/-- Entrywise evaluation of `FormalVectorField.linearPart`. -/
@[simp]
theorem linearPart_apply [Fintype σ] (D : vanishingLieSubalgebra σ R 1 le_rfl) (i j : σ) :
    linearPart σ R D i j = coeff (Finsupp.single j 1) (D.1 (X i)) := by
  rfl

/-- A formal vector field vanishing at the origin has zero linear part if and only if it vanishes
to order at least `2`. -/
theorem ker_linearPart_eq_vanishing_two [Fintype σ]
    (D : vanishingLieSubalgebra σ R 1 le_rfl) :
    linearPart σ R D = 0 ↔ D.1 ∈ vanishingSubmodule σ R 2 := by
  rw [mem_vanishingSubmodule_iff]
  constructor
  · intro h i d hd
    have hdeg : d.degree = 0 ∨ d.degree = 1 := by omega
    rcases hdeg with h0 | h1
    · exact (mem_vanishingSubmodule_iff.mp D.2) i d (by omega)
    · obtain ⟨j, rfl⟩ := eq_single_one_of_degree_eq_one h1
      have hij := congr_fun (congr_fun h i) j
      simpa only [linearPart_apply, Matrix.zero_apply] using hij
  · intro h
    ext i j
    simp only [linearPart_apply, Matrix.zero_apply]
    exact h i (Finsupp.single j 1) (by rw [Finsupp.degree_single]; omega)

end VanishingFiltration

end FormalVectorField

/-! ### 3. Pushforward of formal vector fields by coordinate automorphisms -/

namespace CoordAuto

section Pushforward

variable {σ R : Type*} [CommRing R] [Finite σ]

private lemma algEquivHom_mem_varsIdeal (φ : CoordAuto σ R) {f : MvPowerSeries σ R}
    (hf : f ∈ varsIdeal σ R) : algEquivHom φ f ∈ varsIdeal σ R := by
  rw [varsIdeal_def] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨i, rfl⟩
    rw [algEquivHom_apply_X]
    have h0 : constantCoeff ((φ⁻¹ : CoordAuto σ R) i) = 0 :=
      (φ⁻¹ : CoordAuto σ R).constantCoeff_apply i
    have h1 : (φ⁻¹ : CoordAuto σ R) i ∈ varsIdeal σ R ^ 1 := by
      rw [mem_varsIdeal_pow_iff]
      intro d hd
      have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)
      subst hd0
      rwa [coeff_zero_eq_constantCoeff]
    simpa only [pow_one] using h1
  | zero =>
    rw [map_zero]
    exact (varsIdeal σ R).zero_mem
  | add g₁ g₂ _ _ hg₁ hg₂ =>
    rw [map_add]
    exact (varsIdeal σ R).add_mem hg₁ hg₂
  | smul g₁ g₂ _ hg₂ =>
    rw [smul_eq_mul, map_mul]
    exact (varsIdeal σ R).mul_mem_left _ hg₂

/-- Every formal coordinate automorphism preserves all powers of `MvPowerSeries.varsIdeal σ R`. -/
theorem algEquivHom_mem_varsIdeal_pow (φ : CoordAuto σ R) {k : ℕ} {f : MvPowerSeries σ R}
    (hf : f ∈ varsIdeal σ R ^ k) : algEquivHom φ f ∈ varsIdeal σ R ^ k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ] at hf ⊢
    refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [map_mul]
      exact Submodule.mul_mem_mul (ih ha) (algEquivHom_mem_varsIdeal φ hb)
    · rw [map_add]
      exact (varsIdeal σ R ^ k * varsIdeal σ R).add_mem hx hy

private noncomputable def pushforwardDerivFun (φ : CoordAuto σ R) (D : FormalVectorField σ R) :
    FormalVectorField σ R where
  toFun f := algEquivHom φ (D ((algEquivHom φ).symm f))
  map_add' f g := by rw [map_add, map_add, map_add]
  map_smul' r f := by rw [map_smul, D.map_smul, map_smul, RingHom.id_apply]
  map_one_eq_zero' := by
    change algEquivHom φ (D ((algEquivHom φ).symm 1)) = 0
    rw [map_one, Derivation.map_one_eq_zero, map_zero]
  leibniz' f g := by
    change algEquivHom φ (D ((algEquivHom φ).symm (f * g))) =
      f • algEquivHom φ (D ((algEquivHom φ).symm g)) +
        g • algEquivHom φ (D ((algEquivHom φ).symm f))
    rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul]

private lemma pushforwardDerivFun_apply (φ : CoordAuto σ R) (D : FormalVectorField σ R)
    (f : MvPowerSeries σ R) :
    pushforwardDerivFun φ D f = algEquivHom φ (D ((algEquivHom φ).symm f)) :=
  rfl

private lemma algEquivHom_inv_eq_symm (φ : CoordAuto σ R) :
    algEquivHom φ⁻¹ = (algEquivHom φ).symm := by
  rw [map_inv]
  rfl

/-- Pushforward of a formal vector field by a formal coordinate automorphism `φ : CoordAuto σ R`,
defined by `(pushforwardDeriv φ D) f = algEquivHom φ (D ((algEquivHom φ).symm f))`. -/
noncomputable def pushforwardDeriv (φ : CoordAuto σ R) :
    FormalVectorField σ R ≃ₗ⁅R⁆ FormalVectorField σ R where
  toFun := pushforwardDerivFun φ
  invFun := pushforwardDerivFun φ⁻¹
  map_add' D₁ D₂ := by
    refine Derivation.ext fun f ↦ ?_
    simp only [pushforwardDerivFun_apply, _root_.add_apply, map_add]
  map_smul' r D := by
    refine Derivation.ext fun f ↦ ?_
    simp only [pushforwardDerivFun_apply, _root_.smul_apply, map_smul, RingHom.id_apply]
  map_lie' {D₁ D₂} := by
    refine Derivation.ext fun f ↦ ?_
    simp only [pushforwardDerivFun_apply, Derivation.commutator_apply, map_sub,
      AlgEquiv.symm_apply_apply]
  left_inv D := by
    refine Derivation.ext fun f ↦ ?_
    simp only [pushforwardDerivFun_apply, algEquivHom_inv_eq_symm, AlgEquiv.symm_symm,
      AlgEquiv.symm_apply_apply]
  right_inv D := by
    refine Derivation.ext fun f ↦ ?_
    simp only [pushforwardDerivFun_apply, algEquivHom_inv_eq_symm, AlgEquiv.symm_symm,
      AlgEquiv.apply_symm_apply]

/-- Evaluation formula for `CoordAuto.pushforwardDeriv`. -/
@[grind =]
theorem pushforwardDeriv_apply (φ : CoordAuto σ R) (D : FormalVectorField σ R)
    (f : MvPowerSeries σ R) :
    pushforwardDeriv φ D f = algEquivHom φ (D ((algEquivHom φ).symm f)) := by
  rfl

/-- The identity coordinate automorphism acts trivially by pushforward. -/
@[simp]
theorem pushforwardDeriv_one :
    pushforwardDeriv (1 : CoordAuto σ R) = LieEquiv.refl := by
  refine LieEquiv.ext fun D ↦ Derivation.ext fun f ↦ ?_
  rw [pushforwardDeriv_apply, map_one, LieEquiv.refl_apply]
  rfl

/-- Pushforward is a covariant group action on formal vector fields. -/
theorem pushforwardDeriv_mul (φ ψ : CoordAuto σ R) (D : FormalVectorField σ R) :
    pushforwardDeriv (φ * ψ) D = pushforwardDeriv φ (pushforwardDeriv ψ D) := by
  refine Derivation.ext fun f ↦ ?_
  simp only [pushforwardDeriv_apply, map_mul]
  rfl

/-- The inverse of `pushforwardDeriv φ` is `pushforwardDeriv φ⁻¹`. -/
@[simp]
theorem pushforwardDeriv_symm (φ : CoordAuto σ R) :
    (pushforwardDeriv φ).symm = pushforwardDeriv φ⁻¹ := by
  refine LieEquiv.ext fun D ↦ Derivation.ext fun f ↦ ?_
  rfl

/-- Pushforward is semilinear with respect to the `MvPowerSeries σ R`-module action via
`algEquivHom φ`. -/
theorem pushforwardDeriv_smul (φ : CoordAuto σ R) (f : MvPowerSeries σ R)
    (D : FormalVectorField σ R) :
    pushforwardDeriv φ (f • D) = algEquivHom φ f • pushforwardDeriv φ D := by
  refine Derivation.ext fun g ↦ ?_
  simp only [pushforwardDeriv_apply, _root_.smul_apply, smul_eq_mul, map_mul]

/-- For every `k ≥ 1`, pushforward by a formal coordinate automorphism preserves the `k`-th
vanishing submodule. -/
theorem pushforwardDeriv_mem_vanishingSubmodule (φ : CoordAuto σ R) {k : ℕ}
    (hk : 1 ≤ k) {D : FormalVectorField σ R} :
    pushforwardDeriv φ D ∈ FormalVectorField.vanishingSubmodule σ R k ↔
      D ∈ FormalVectorField.vanishingSubmodule σ R k := by
  have hfwd : ∀ (ψ : CoordAuto σ R) (E : FormalVectorField σ R),
      E ∈ FormalVectorField.vanishingSubmodule σ R k →
      pushforwardDeriv ψ E ∈ FormalVectorField.vanishingSubmodule σ R k := by
    intro ψ E hE
    rw [FormalVectorField.mem_vanishingSubmodule_iff]
    intro i
    rw [← mem_varsIdeal_pow_iff, pushforwardDeriv_apply]
    refine algEquivHom_mem_varsIdeal_pow ψ ?_
    have hXi : (algEquivHom ψ).symm (X i) ∈ varsIdeal σ R ^ 1 := by
      rw [← algEquivHom_inv_eq_symm]
      refine algEquivHom_mem_varsIdeal_pow ψ⁻¹ ?_
      rw [pow_one]
      exact X_mem_varsIdeal i
    have hD := FormalVectorField.vanishingSubmodule_apply_mem_varsIdeal_pow hE hXi
    rwa [show 1 + k - 1 = k by omega] at hD
  refine ⟨fun h ↦ ?_, hfwd φ D⟩
  have h' := hfwd φ⁻¹ (pushforwardDeriv φ D) h
  rwa [← pushforwardDeriv_mul, inv_mul_cancel, pushforwardDeriv_one, LieEquiv.refl_apply] at h'

end Pushforward

end CoordAuto

/-! ### 4. Formal singular foliations at the origin -/

/-- A formal singular foliation at the origin over a commutative ring `R`: a finitely generated
`MvPowerSeries σ R`-submodule of formal vector fields vanishing at the origin that is closed under
the Lie bracket. -/
structure FormalSingularFoliation (σ R : Type*) [CommRing R] where
  /-- The underlying `MvPowerSeries σ R`-submodule of formal vector fields. -/
  carrier : Submodule (MvPowerSeries σ R) (FormalVectorField σ R)
  /-- Every vector field in the foliation vanishes at the origin. -/
  le_vanishing : carrier ≤ FormalVectorField.vanishingSubmodule σ R 1
  /-- The foliation is involutive under the Lie bracket. -/
  lie_mem' : ∀ ⦃X Y⦄, X ∈ carrier → Y ∈ carrier → ⁅X, Y⁆ ∈ carrier
  /-- The foliation is finitely generated as an `MvPowerSeries σ R`-module. -/
  fg : carrier.FG

namespace FormalSingularFoliation

section Basic

variable {σ R : Type*} [CommRing R]

noncomputable instance instSetLike :
    SetLike (FormalSingularFoliation σ R) (FormalVectorField σ R) where
  coe T := T.carrier
  coe_injective T₁ T₂ h := by
    cases T₁
    cases T₂
    congr
    exact SetLike.coe_injective h

/-- Two formal singular foliations are equal if and only if they contain the same formal vector
fields. -/
@[ext]
theorem ext {T₁ T₂ : FormalSingularFoliation σ R} (h : ∀ D, D ∈ T₁ ↔ D ∈ T₂) : T₁ = T₂ :=
  SetLike.ext h

/-- Membership in the underlying `carrier` submodule is membership in the foliation. -/
@[simp]
theorem mem_carrier {T : FormalSingularFoliation σ R} {D : FormalVectorField σ R} :
    D ∈ T.carrier ↔ D ∈ T := by
  rfl

/-- The zero formal vector field belongs to every formal singular foliation. -/
theorem zero_mem (T : FormalSingularFoliation σ R) : (0 : FormalVectorField σ R) ∈ T :=
  T.carrier.zero_mem

/-- Formal singular foliations are closed under addition. -/
theorem add_mem (T : FormalSingularFoliation σ R) {X Y : FormalVectorField σ R}
    (hX : X ∈ T) (hY : Y ∈ T) : X + Y ∈ T :=
  T.carrier.add_mem hX hY

/-- Formal singular foliations are closed under negation. -/
theorem neg_mem (T : FormalSingularFoliation σ R) {X : FormalVectorField σ R} (hX : X ∈ T) :
    -X ∈ T :=
  T.carrier.neg_mem hX

/-- Formal singular foliations are closed under subtraction. -/
theorem sub_mem (T : FormalSingularFoliation σ R) {X Y : FormalVectorField σ R}
    (hX : X ∈ T) (hY : Y ∈ T) : X - Y ∈ T :=
  T.carrier.sub_mem hX hY

/-- Formal singular foliations are closed under scalar multiplication by `MvPowerSeries σ R`. -/
theorem smul_mem (T : FormalSingularFoliation σ R) (f : MvPowerSeries σ R)
    {X : FormalVectorField σ R} (hX : X ∈ T) : f • X ∈ T :=
  T.carrier.smul_mem f hX

/-- Formal singular foliations are closed under the Lie bracket. -/
theorem lie_mem (T : FormalSingularFoliation σ R) {X Y : FormalVectorField σ R}
    (hX : X ∈ T) (hY : Y ∈ T) : ⁅X, Y⁆ ∈ T :=
  T.lie_mem' hX hY

/-- Every formal vector field in a formal singular foliation vanishes at the origin. -/
theorem mem_vanishing_one (T : FormalSingularFoliation σ R) {X : FormalVectorField σ R}
    (hX : X ∈ T) : X ∈ FormalVectorField.vanishingSubmodule σ R 1 :=
  T.le_vanishing hX

/-- View a formal singular foliation as an `R`-Lie subalgebra of `FormalVectorField σ R`. -/
noncomputable def toLieSubalgebra (T : FormalSingularFoliation σ R) :
    LieSubalgebra R (FormalVectorField σ R) where
  toSubmodule := T.carrier.restrictScalars R
  lie_mem' hX hY := T.lie_mem' hX hY

/-- Membership in `FormalSingularFoliation.toLieSubalgebra`. -/
@[simp]
theorem mem_toLieSubalgebra_iff (T : FormalSingularFoliation σ R) {D : FormalVectorField σ R} :
    D ∈ T.toLieSubalgebra ↔ D ∈ T := by
  rfl

/-- The `k`-th vanishing filtration submodule of a formal singular foliation `T`:
vector fields in `T` vanishing to order at least `k` at the origin. -/
noncomputable def vanishingFiltration (T : FormalSingularFoliation σ R) (k : ℕ) :
    Submodule (MvPowerSeries σ R) (FormalVectorField σ R) :=
  T.carrier ⊓ FormalVectorField.vanishingSubmodule σ R k

/-- Defining formula for `FormalSingularFoliation.vanishingFiltration`. -/
theorem vanishingFiltration_def (T : FormalSingularFoliation σ R) (k : ℕ) :
    T.vanishingFiltration k = T.carrier ⊓ FormalVectorField.vanishingSubmodule σ R k := by
  rfl

/-- Membership in `FormalSingularFoliation.vanishingFiltration`. -/
@[simp]
theorem mem_vanishingFiltration_iff (T : FormalSingularFoliation σ R) {k : ℕ}
    {D : FormalVectorField σ R} :
    D ∈ T.vanishingFiltration k ↔ D ∈ T ∧ D ∈ FormalVectorField.vanishingSubmodule σ R k := by
  rfl

/-- For `k ≥ 1`, the `k`-th vanishing filtration of `T` as an `R`-Lie subalgebra of
`FormalVectorField σ R`. -/
noncomputable def vanishingLieSubalgebra (T : FormalSingularFoliation σ R) [Fintype σ]
    (k : ℕ) (hk : 1 ≤ k) : LieSubalgebra R (FormalVectorField σ R) where
  toSubmodule := (T.vanishingFiltration k).restrictScalars R
  lie_mem' {X Y} hX hY :=
    ⟨T.lie_mem hX.1 hY.1,
      FormalVectorField.vanishingSubmodule_antitone (by omega : k ≤ k + k - 1)
        (FormalVectorField.lie_mem_vanishingSubmodule hX.2 hY.2)⟩

/-- Membership in `FormalSingularFoliation.vanishingLieSubalgebra`. -/
@[simp]
theorem mem_vanishingLieSubalgebra_iff (T : FormalSingularFoliation σ R) [Fintype σ] {k : ℕ}
    {hk : 1 ≤ k} {D : FormalVectorField σ R} :
    D ∈ T.vanishingLieSubalgebra k hk ↔ D ∈ T ∧ D ∈ FormalVectorField.vanishingSubmodule σ R k := by
  rfl

/-- For `k ≥ 1`, the `k`-th vanishing filtration of `T` as a Lie ideal of `T.toLieSubalgebra`. -/
noncomputable def vanishingLieIdeal (T : FormalSingularFoliation σ R) [Fintype σ]
    (k : ℕ) (hk : 1 ≤ k) : LieIdeal R T.toLieSubalgebra where
  carrier := {D | D.1 ∈ FormalVectorField.vanishingSubmodule σ R k}
  zero_mem' := (FormalVectorField.vanishingSubmodule σ R k).zero_mem
  add_mem' {_ _} hX hY := (FormalVectorField.vanishingSubmodule σ R k).add_mem hX hY
  smul_mem' r {_} hX :=
    ((FormalVectorField.vanishingSubmodule σ R k).restrictScalars R).smul_mem r hX
  lie_mem {X _} hY := by
    have hX1 : X.1 ∈ FormalVectorField.vanishingSubmodule σ R 1 := T.mem_vanishing_one X.2
    exact FormalVectorField.vanishingSubmodule_antitone (by omega : k ≤ 1 + k - 1)
      (FormalVectorField.lie_mem_vanishingSubmodule hX1 hY)

/-- Membership in `FormalSingularFoliation.vanishingLieIdeal`. -/
@[simp]
theorem mem_vanishingLieIdeal_iff (T : FormalSingularFoliation σ R) [Fintype σ] {k : ℕ}
    {hk : 1 ≤ k} {D : T.toLieSubalgebra} :
    D ∈ T.vanishingLieIdeal k hk ↔ D.1 ∈ FormalVectorField.vanishingSubmodule σ R k := by
  rfl

/-- A formal singular foliation is quadratically vanishing if all of its vector fields vanish to
order at least `2` at the origin. -/
def IsQuadraticallyVanishing (T : FormalSingularFoliation σ R) : Prop :=
  T.carrier ≤ FormalVectorField.vanishingSubmodule σ R 2

/-- Defining formula for `FormalSingularFoliation.IsQuadraticallyVanishing`. -/
theorem isQuadraticallyVanishing_def (T : FormalSingularFoliation σ R) :
    T.IsQuadraticallyVanishing = (T.carrier ≤ FormalVectorField.vanishingSubmodule σ R 2) := by
  rfl

/-- Characterization of quadratic vanishing in terms of elements. -/
@[simp]
theorem isQuadraticallyVanishing_iff (T : FormalSingularFoliation σ R) :
    T.IsQuadraticallyVanishing ↔ ∀ D ∈ T, D ∈ FormalVectorField.vanishingSubmodule σ R 2 := by
  rfl

/-- The Lie algebra of infinitesimal symmetries of a formal singular foliation `T`: formal vector
fields vanishing at the origin whose Lie bracket preserves `T`. -/
noncomputable def infSym (T : FormalSingularFoliation σ R) [Fintype σ] :
    LieSubalgebra R (FormalVectorField σ R) where
  carrier := {X | X ∈ FormalVectorField.vanishingSubmodule σ R 1 ∧ ∀ Y ∈ T, ⁅X, Y⁆ ∈ T}
  zero_mem' := ⟨(FormalVectorField.vanishingSubmodule σ R 1).zero_mem, fun Y _ ↦ by
    rw [zero_lie]; exact T.zero_mem⟩
  add_mem' {X₁ X₂} h₁ h₂ :=
    ⟨(FormalVectorField.vanishingSubmodule σ R 1).add_mem h₁.1 h₂.1, fun Y hY ↦ by
      rw [add_lie]; exact T.add_mem (h₁.2 Y hY) (h₂.2 Y hY)⟩
  smul_mem' r {X} hX :=
    ⟨((FormalVectorField.vanishingSubmodule σ R 1).restrictScalars R).smul_mem r hX.1, fun Y hY ↦ by
      rw [smul_lie]; exact (T.carrier.restrictScalars R).smul_mem r (hX.2 Y hY)⟩
  lie_mem' {X₁ X₂} h₁ h₂ := by
    refine ⟨FormalVectorField.lie_mem_vanishingSubmodule h₁.1 h₂.1, fun Y hY ↦ ?_⟩
    rw [lie_lie]
    exact T.sub_mem (h₁.2 ⁅X₂, Y⁆ (h₂.2 Y hY)) (h₂.2 ⁅X₁, Y⁆ (h₁.2 Y hY))

/-- Membership in the infinitesimal symmetry Lie algebra `FormalSingularFoliation.infSym`. -/
@[simp]
theorem mem_infSym_iff (T : FormalSingularFoliation σ R) [Fintype σ] {X : FormalVectorField σ R} :
    X ∈ T.infSym ↔ X ∈ FormalVectorField.vanishingSubmodule σ R 1 ∧ ∀ Y ∈ T, ⁅X, Y⁆ ∈ T := by
  rfl

/-- Every formal vector field in `T` is an infinitesimal symmetry of `T`. -/
theorem le_infSym (T : FormalSingularFoliation σ R) [Fintype σ] :
    T.toLieSubalgebra ≤ T.infSym :=
  fun _ hX ↦ ⟨T.mem_vanishing_one hX, fun _ hY ↦ T.lie_mem hX hY⟩

/-- The foliation `T` viewed as a Lie ideal inside its infinitesimal symmetry Lie algebra
`T.infSym`. -/
noncomputable def toInfSymIdeal (T : FormalSingularFoliation σ R) [Fintype σ] :
    LieIdeal R T.infSym where
  carrier := {X | X.1 ∈ T}
  zero_mem' := T.zero_mem
  add_mem' {_ _} hX hY := T.add_mem hX hY
  smul_mem' r {_} hX := (T.carrier.restrictScalars R).smul_mem r hX
  lie_mem {X Y} hY := X.2.2 Y.1 hY

/-- Membership in `FormalSingularFoliation.toInfSymIdeal`. -/
@[simp]
theorem mem_toInfSymIdeal_iff (T : FormalSingularFoliation σ R) [Fintype σ] {X : T.infSym} :
    X ∈ T.toInfSymIdeal ↔ X.1 ∈ T := by
  rfl

/-- The outer symmetry Lie algebra `T.infSym ⧸ T.toInfSymIdeal` of a formal singular foliation. -/
abbrev outLieAlgebra (T : FormalSingularFoliation σ R) [Fintype σ] :=
  T.infSym ⧸ T.toInfSymIdeal

/-- The group of formal coordinate automorphisms preserving a formal singular foliation `T` under
pushforward. -/
noncomputable def symGroup (T : FormalSingularFoliation σ R) [Finite σ] :
    Subgroup (CoordAuto σ R) where
  carrier := {φ | ∀ D : FormalVectorField σ R, D ∈ T ↔ CoordAuto.pushforwardDeriv φ D ∈ T}
  one_mem' D := by rw [CoordAuto.pushforwardDeriv_one, LieEquiv.refl_apply]
  mul_mem' {φ ψ} hφ hψ D := by
    rw [CoordAuto.pushforwardDeriv_mul, ← hφ, ← hψ]
  inv_mem' {φ} hφ D := by
    have h := hφ (CoordAuto.pushforwardDeriv φ⁻¹ D)
    rwa [← CoordAuto.pushforwardDeriv_mul, mul_inv_cancel, CoordAuto.pushforwardDeriv_one,
      LieEquiv.refl_apply, iff_comm] at h

/-- Membership in the symmetry group `FormalSingularFoliation.symGroup`. -/
@[simp]
theorem mem_symGroup_iff (T : FormalSingularFoliation σ R) [Finite σ] {φ : CoordAuto σ R} :
    φ ∈ T.symGroup ↔ ∀ D : FormalVectorField σ R, D ∈ T ↔ CoordAuto.pushforwardDeriv φ D ∈ T := by
  rfl

/-- Two formal singular foliations are formally isomorphic if a coordinate automorphism maps one
onto the other by pushforward. -/
def IsIsomorphic [Finite σ] (T₁ T₂ : FormalSingularFoliation σ R) : Prop :=
  ∃ φ : CoordAuto σ R, ∀ D : FormalVectorField σ R, D ∈ T₁ ↔ CoordAuto.pushforwardDeriv φ D ∈ T₂

/-- Defining formula for `FormalSingularFoliation.IsIsomorphic`. -/
theorem isIsomorphic_def [Finite σ] (T₁ T₂ : FormalSingularFoliation σ R) :
    IsIsomorphic T₁ T₂ =
      (∃ φ : CoordAuto σ R, ∀ D : FormalVectorField σ R,
        D ∈ T₁ ↔ CoordAuto.pushforwardDeriv φ D ∈ T₂) := by
  rfl

/-- Characterization of formal isomorphism of singular foliations. -/
@[simp]
theorem isIsomorphic_iff [Finite σ] {T₁ T₂ : FormalSingularFoliation σ R} :
    IsIsomorphic T₁ T₂ ↔
      ∃ φ : CoordAuto σ R, ∀ D : FormalVectorField σ R,
        D ∈ T₁ ↔ CoordAuto.pushforwardDeriv φ D ∈ T₂ := by
  rfl

/-- Formal isomorphism of singular foliations is reflexive. -/
theorem IsIsomorphic.refl [Finite σ] (T : FormalSingularFoliation σ R) : IsIsomorphic T T :=
  ⟨1, fun D ↦ by rw [CoordAuto.pushforwardDeriv_one, LieEquiv.refl_apply]⟩

/-- Formal isomorphism of singular foliations is symmetric. -/
theorem IsIsomorphic.symm [Finite σ] {T₁ T₂ : FormalSingularFoliation σ R}
    (h : IsIsomorphic T₁ T₂) : IsIsomorphic T₂ T₁ := by
  rcases h with ⟨φ, hφ⟩
  refine ⟨φ⁻¹, fun D ↦ ?_⟩
  have h' := hφ (CoordAuto.pushforwardDeriv φ⁻¹ D)
  rwa [← CoordAuto.pushforwardDeriv_mul, mul_inv_cancel, CoordAuto.pushforwardDeriv_one,
    LieEquiv.refl_apply, iff_comm] at h'

/-- Formal isomorphism of singular foliations is transitive. -/
theorem IsIsomorphic.trans [Finite σ] {T₁ T₂ T₃ : FormalSingularFoliation σ R}
    (h₁₂ : IsIsomorphic T₁ T₂) (h₂₃ : IsIsomorphic T₂ T₃) : IsIsomorphic T₁ T₃ := by
  rcases h₁₂ with ⟨φ, hφ⟩
  rcases h₂₃ with ⟨ψ, hψ⟩
  refine ⟨ψ * φ, fun D ↦ ?_⟩
  rw [CoordAuto.pushforwardDeriv_mul, ← hψ, ← hφ]

end Basic

/-! ### 5. Canonical constructions and witnesses -/

section Examples

variable (σ R : Type*) [CommRing R]

/-- The zero formal singular foliation. -/
noncomputable def bot : FormalSingularFoliation σ R where
  carrier := ⊥
  le_vanishing := bot_le
  lie_mem' {X Y} hX _ := by
    rw [Submodule.mem_bot] at hX ⊢
    rw [hX, zero_lie]
  fg := Submodule.fg_bot

/-- Membership in the zero formal singular foliation. -/
@[simp]
theorem mem_bot_iff {D : FormalVectorField σ R} : D ∈ bot σ R ↔ D = 0 := by
  exact Submodule.mem_bot _

/-- Every formal coordinate automorphism preserves the zero foliation. -/
@[simp]
theorem symGroup_bot [Finite σ] : (bot σ R).symGroup = ⊤ := by
  ext φ
  simp only [mem_symGroup_iff, mem_bot_iff, Subgroup.mem_top, iff_true]
  intro D
  exact (map_eq_zero_iff (CoordAuto.pushforwardDeriv φ)
    (CoordAuto.pushforwardDeriv φ).injective).symm

/-- The zero foliation is quadratically vanishing. -/
theorem isQuadraticallyVanishing_bot : (bot σ R).IsQuadraticallyVanishing :=
  bot_le

private lemma smul_pderiv_mem_span_X_pderiv {g : MvPowerSeries σ R} (hg : g ∈ varsIdeal σ R)
    (j : σ) :
    g • (pderiv j : FormalVectorField σ R) ∈
      Submodule.span (MvPowerSeries σ R)
        (Set.range (fun p : σ × σ ↦ ((X p.1 : MvPowerSeries σ R) • pderiv p.2 :
          FormalVectorField σ R))) := by
  rw [varsIdeal_def] at hg
  induction hg using Submodule.span_induction with
  | mem h hh =>
    rcases hh with ⟨i, rfl⟩
    exact Submodule.subset_span ⟨(i, j), rfl⟩
  | zero => rw [zero_smul]; exact Submodule.zero_mem _
  | add g₁ g₂ _ _ hg₁ hg₂ => rw [add_smul]; exact Submodule.add_mem _ hg₁ hg₂
  | smul a g _ hg => rw [smul_assoc]; exact Submodule.smul_mem _ a hg

private lemma vanishingSubmodule_one_eq_span [Finite σ] :
    FormalVectorField.vanishingSubmodule σ R 1 =
      Submodule.span (MvPowerSeries σ R)
        (Set.range (fun p : σ × σ ↦ ((X p.1 : MvPowerSeries σ R) • pderiv p.2 :
          FormalVectorField σ R))) := by
  let _ := Fintype.ofFinite σ
  apply le_antisymm
  · intro D hD
    have hDeq : D = ∑ j : σ, D (X j) • (pderiv j : FormalVectorField σ R) := by
      refine Derivation.ext fun f ↦ ?_
      rw [derivation_apply_eq_sum_pderiv_smul, _root_.sum_apply]
      simp only [_root_.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hDeq]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hDj : D (X j) ∈ varsIdeal σ R := by
      have h1 : D (X j) ∈ varsIdeal σ R ^ 1 := by
        rw [mem_varsIdeal_pow_iff]
        exact (FormalVectorField.mem_vanishingSubmodule_iff.mp hD) j
      simpa only [pow_one] using h1
    exact smul_pderiv_mem_span_X_pderiv σ R hDj j
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change ((X i : MvPowerSeries σ R) • pderiv j : FormalVectorField σ R) ∈
      FormalVectorField.vanishingSubmodule σ R 1
    rw [FormalVectorField.mem_vanishingSubmodule_one_iff]
    intro k
    simp only [_root_.smul_apply, smul_eq_mul, map_mul, constantCoeff_X, zero_mul]

/-- The maximal formal singular foliation consisting of all formal vector fields vanishing at the
origin. -/
noncomputable def allVanishing [Fintype σ] : FormalSingularFoliation σ R where
  carrier := FormalVectorField.vanishingSubmodule σ R 1
  le_vanishing := le_rfl
  lie_mem' {X Y} hX hY := FormalVectorField.lie_mem_vanishingSubmodule hX hY
  fg := by
    classical
    rw [vanishingSubmodule_one_eq_span]
    refine ⟨Finset.univ.image (fun p : σ × σ ↦
      ((X p.1 : MvPowerSeries σ R) • pderiv p.2 : FormalVectorField σ R)), ?_⟩
    simp

/-- The underlying submodule of `allVanishing` is `FormalVectorField.vanishingSubmodule σ R 1`. -/
@[simp]
theorem carrier_allVanishing [Fintype σ] :
    (allVanishing σ R).carrier = FormalVectorField.vanishingSubmodule σ R 1 := by
  rfl

/-- Membership in `FormalSingularFoliation.allVanishing`. -/
@[simp]
theorem mem_allVanishing_iff [Fintype σ] {D : FormalVectorField σ R} :
    D ∈ allVanishing σ R ↔ D ∈ FormalVectorField.vanishingSubmodule σ R 1 := by
  rfl

/-- Every formal coordinate automorphism preserves `allVanishing`. -/
@[simp]
theorem symGroup_allVanishing [Fintype σ] : (allVanishing σ R).symGroup = ⊤ := by
  ext φ
  simp only [mem_symGroup_iff, mem_allVanishing_iff, Subgroup.mem_top, iff_true]
  intro D
  exact (CoordAuto.pushforwardDeriv_mem_vanishingSubmodule φ le_rfl).symm

/-- Over a nontrivial ring and nonempty variable set, `allVanishing` is not quadratically
vanishing. -/
theorem not_isQuadraticallyVanishing_allVanishing [Fintype σ] [Nonempty σ] [Nontrivial R] :
    ¬ (allVanishing σ R).IsQuadraticallyVanishing := by
  classical
  intro h
  have hE : (eulerDerivation σ R : FormalVectorField σ R) ∈
      FormalVectorField.vanishingSubmodule σ R 2 :=
    h FormalVectorField.eulerDerivation_mem_vanishingSubmodule_one
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  have h0 := (FormalVectorField.mem_vanishingSubmodule_iff.mp hE) i₀ (Finsupp.single i₀ 1)
    (by rw [Finsupp.degree_single]; omega)
  simp [eulerDerivation_X, coeff_X] at h0

variable {σ R}

/-- The principal formal singular foliation generated by a single formal vector field `D`
vanishing at the origin. -/
noncomputable def ofPrincipal (D : FormalVectorField σ R)
    (hD : D ∈ FormalVectorField.vanishingSubmodule σ R 1) : FormalSingularFoliation σ R where
  carrier := Submodule.span (MvPowerSeries σ R) {D}
  le_vanishing := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hD)
  lie_mem' {X Y} hX hY := by
    rw [Submodule.mem_span_singleton] at hX hY ⊢
    rcases hX with ⟨f, rfl⟩
    rcases hY with ⟨g, rfl⟩
    exact ⟨f * D g - g * D f, (FormalVectorField.lie_smul_self D f g).symm⟩
  fg := ⟨{D}, by simp⟩

/-- Membership in a principal formal singular foliation. -/
@[simp]
theorem mem_ofPrincipal_iff {D : FormalVectorField σ R}
    {hD : D ∈ FormalVectorField.vanishingSubmodule σ R 1} {X : FormalVectorField σ R} :
    X ∈ ofPrincipal D hD ↔ ∃ f : MvPowerSeries σ R, f • D = X := by
  exact Submodule.mem_span_singleton

/-- The generator of a principal formal singular foliation belongs to it. -/
theorem gen_mem_ofPrincipal (D : FormalVectorField σ R)
    (hD : D ∈ FormalVectorField.vanishingSubmodule σ R 1) :
    D ∈ ofPrincipal D hD :=
  Submodule.subset_span (Set.mem_singleton D)

variable (R)

/-- The generator `X₀ ∂₁ - X₁ ∂₀` of the concentric-circles foliation in two variables. -/
noncomputable def concentricCirclesGen : FormalVectorField (Fin 2) R :=
  (X 0 : MvPowerSeries (Fin 2) R) • pderiv 1 - (X 1 : MvPowerSeries (Fin 2) R) • pderiv 0

/-- Defining formula for `FormalSingularFoliation.concentricCirclesGen`. -/
theorem concentricCirclesGen_def :
    concentricCirclesGen R =
      (X 0 : MvPowerSeries (Fin 2) R) • pderiv 1 - (X 1 : MvPowerSeries (Fin 2) R) • pderiv 0 := by
  rfl

/-- Evaluating `concentricCirclesGen R` on `X 0` yields `-X 1`. -/
@[simp]
theorem concentricCirclesGen_X_zero : concentricCirclesGen R (X 0) = -X 1 := by
  simp [concentricCirclesGen_def, pderiv_X_of_ne]

/-- Evaluating `concentricCirclesGen R` on `X 1` yields `X 0`. -/
@[simp]
theorem concentricCirclesGen_X_one : concentricCirclesGen R (X 1) = X 0 := by
  simp [concentricCirclesGen_def, pderiv_X_of_ne]

/-- The generator `concentricCirclesGen R` vanishes at the origin. -/
theorem concentricCirclesGen_mem_vanishing_one :
    concentricCirclesGen R ∈ FormalVectorField.vanishingSubmodule (Fin 2) R 1 := by
  rw [FormalVectorField.mem_vanishingSubmodule_one_iff]
  intro i
  fin_cases i
  · simp
  · simp

/-- The formal singular foliation of concentric circles in two variables, generated by
`X₀ ∂₁ - X₁ ∂₀`. -/
noncomputable def concentricCircles : FormalSingularFoliation (Fin 2) R :=
  ofPrincipal (concentricCirclesGen R) (concentricCirclesGen_mem_vanishing_one R)

/-- Defining formula for `FormalSingularFoliation.concentricCircles`. -/
theorem concentricCircles_def :
    concentricCircles R =
      ofPrincipal (concentricCirclesGen R) (concentricCirclesGen_mem_vanishing_one R) := by
  rfl

/-- The Euler derivation commutes with `concentricCirclesGen R`. -/
theorem lie_eulerDerivation_concentricCirclesGen :
    ⁅(eulerDerivation (Fin 2) R : FormalVectorField (Fin 2) R), concentricCirclesGen R⁆ = 0 := by
  refine derivation_ext fun i ↦ ?_
  fin_cases i
  · simp [Derivation.commutator_apply, eulerDerivation_X]
  · simp [Derivation.commutator_apply, eulerDerivation_X]

/-- The Euler derivation is an infinitesimal symmetry of `concentricCircles R`. -/
theorem eulerDerivation_mem_infSym_concentricCircles :
    (eulerDerivation (Fin 2) R : FormalVectorField (Fin 2) R) ∈ (concentricCircles R).infSym := by
  rw [mem_infSym_iff]
  refine ⟨FormalVectorField.eulerDerivation_mem_vanishingSubmodule_one, fun Y hY ↦ ?_⟩
  rw [concentricCircles_def, mem_ofPrincipal_iff] at hY ⊢
  rcases hY with ⟨f, rfl⟩
  rw [FormalVectorField.lie_smul_right, lie_eulerDerivation_concentricCirclesGen, smul_zero,
    zero_add]
  exact ⟨eulerDerivation (Fin 2) R f, rfl⟩

/-- Over a nontrivial ring, the Euler derivation does not belong to `concentricCircles R`,
witnessing nontriviality of `(concentricCircles R).outLieAlgebra`. -/
theorem eulerDerivation_notMem_concentricCircles [Nontrivial R] :
    (eulerDerivation (Fin 2) R : FormalVectorField (Fin 2) R) ∉ concentricCircles R := by
  rw [concentricCircles_def, mem_ofPrincipal_iff]
  rintro ⟨f, hf⟩
  have hX0 := congr_arg (fun D : FormalVectorField (Fin 2) R ↦ coeff (Finsupp.single 0 1) (D (X 0)))
    hf
  simp only [_root_.smul_apply, concentricCirclesGen_X_zero, smul_eq_mul, mul_neg, map_neg,
    eulerDerivation_X, coeff_X, ite_true] at hX0
  have hmul : coeff (Finsupp.single (0 : Fin 2) 1) (f * X 1) = 0 := by
    classical
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    have hne : uv.2 ≠ Finsupp.single (1 : Fin 2) 1 := by
      intro heq
      have h1 := congr_arg (fun d : Fin 2 →₀ ℕ ↦ d 1) huv
      simp [heq] at h1
    rw [coeff_X, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  rw [hmul, neg_zero] at hX0
  exact zero_ne_one hX0

/-- Over a nontrivial ring, `concentricCircles R` is not quadratically vanishing. -/
theorem not_isQuadraticallyVanishing_concentricCircles [Nontrivial R] :
    ¬ (concentricCircles R).IsQuadraticallyVanishing := by
  intro h
  have hgen : concentricCirclesGen R ∈ FormalVectorField.vanishingSubmodule (Fin 2) R 2 :=
    h (gen_mem_ofPrincipal _ _)
  have h0 := (FormalVectorField.mem_vanishingSubmodule_iff.mp hgen) 1 (Finsupp.single 0 1)
    (by rw [Finsupp.degree_single]; omega)
  simp [concentricCirclesGen_X_one, coeff_X] at h0

/-- The generator `(X₀ ∂₁ - X₁ ∂₀) + (X₀² + X₁²) E` of the spiral foliation in two variables. -/
noncomputable def spiralGen : FormalVectorField (Fin 2) R :=
  concentricCirclesGen R +
    ((X 0 : MvPowerSeries (Fin 2) R) ^ 2 + X 1 ^ 2) • eulerDerivation (Fin 2) R

/-- Defining formula for `FormalSingularFoliation.spiralGen`. -/
theorem spiralGen_def :
    spiralGen R = concentricCirclesGen R +
      ((X 0 : MvPowerSeries (Fin 2) R) ^ 2 + X 1 ^ 2) • eulerDerivation (Fin 2) R := by
  rfl

/-- The generator `spiralGen R` vanishes at the origin. -/
theorem spiralGen_mem_vanishing_one :
    spiralGen R ∈ FormalVectorField.vanishingSubmodule (Fin 2) R 1 :=
  (FormalVectorField.vanishingSubmodule (Fin 2) R 1).add_mem
    (concentricCirclesGen_mem_vanishing_one R)
    ((FormalVectorField.vanishingSubmodule (Fin 2) R 1).smul_mem _
      FormalVectorField.eulerDerivation_mem_vanishingSubmodule_one)

/-- The formal singular spiral foliation in two variables. -/
noncomputable def spiral : FormalSingularFoliation (Fin 2) R :=
  ofPrincipal (spiralGen R) (spiralGen_mem_vanishing_one R)

/-- Defining formula for `FormalSingularFoliation.spiral`. -/
theorem spiral_def :
    spiral R = ofPrincipal (spiralGen R) (spiralGen_mem_vanishing_one R) := by
  rfl

/-- Over a nontrivial ring, `spiral R` is not quadratically vanishing. -/
theorem not_isQuadraticallyVanishing_spiral [Nontrivial R] :
    ¬ (spiral R).IsQuadraticallyVanishing := by
  intro h
  have hgen : spiralGen R ∈ FormalVectorField.vanishingSubmodule (Fin 2) R 2 :=
    h (gen_mem_ofPrincipal _ _)
  have h0 := (FormalVectorField.mem_vanishingSubmodule_iff.mp hgen) 1 (Finsupp.single 0 1)
    (by rw [Finsupp.degree_single]; omega)
  have hcub : (((X 0 : MvPowerSeries (Fin 2) R) ^ 2 + X 1 ^ 2) * X 1) ∈
      varsIdeal (Fin 2) R ^ 3 := by
    have h2 : ((X 0 : MvPowerSeries (Fin 2) R) ^ 2 + X 1 ^ 2) ∈ varsIdeal (Fin 2) R ^ 2 :=
      (varsIdeal (Fin 2) R ^ 2).add_mem
        (Ideal.pow_mem_pow (X_mem_varsIdeal 0) 2)
        (Ideal.pow_mem_pow (X_mem_varsIdeal 1) 2)
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one]
    exact Submodule.mul_mem_mul h2 (X_mem_varsIdeal 1)
  have hcub0 : coeff (Finsupp.single (0 : Fin 2) 1)
      (((X 0 : MvPowerSeries (Fin 2) R) ^ 2 + X 1 ^ 2) * X 1) = 0 :=
    coeff_eq_zero_of_mem_varsIdeal_pow hcub (Finsupp.single 0 1)
      (by rw [Finsupp.degree_single]; omega)
  simp only [spiralGen_def, _root_.add_apply, concentricCirclesGen_X_one,
    _root_.smul_apply, eulerDerivation_X, smul_eq_mul, map_add, coeff_X, ite_true, hcub0,
    add_zero] at h0
  exact one_ne_zero h0

end Examples

end FormalSingularFoliation

end MvPowerSeries
