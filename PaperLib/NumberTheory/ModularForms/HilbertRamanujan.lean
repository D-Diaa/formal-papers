module

public import PaperLib.NumberTheory.ModularForms.DeligneBound
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.GroupTheory.DoubleCoset.Identity
public import TauCeti.RingTheory.IntegralOrder.Ideles.ChangeOrder
public import TauCeti.RingTheory.IntegralOrder.Ideles.FractionalIdeal

import Mathlib.Tactic.Positivity

/-!
# Brandt Modules, Norm-Character Triviality, and the Hilbert–Blasius Ramanujan Bound

This module develops the reusable finite-dimensional complex Brandt-module Hecke operator framework
underlying quaternionic Jacquet–Langlands and Blasius's Hilbert modular Ramanujan–Petersson bound
(Dembélé–Voight 2013, §3–4; Blasius 2006, Theorem 1):

1. **Brandt space and constant / cuspidal orthogonal decomposition**:
   the counting inner product space `ModularForm.BrandtSpace X = EuclideanSpace ℂ X` on a finite
   ideal-class set `X`, the constant-one vector `ModularForm.brandtConstOne X`, the constant-line
   submodule `ModularForm.brandtConstSubmodule X`, the mean-zero cuspidal orthogonal complement
   `ModularForm.brandtCuspidalSubmodule X = {h | ∑ x, h x = 0}`, and their exact orthogonal
   identification `ModularForm.brandtCuspidal_eq_orthogonal` (`(ℂ ∙ 1)ᗮ = {h | ∑ x, h x = 0}`).
2. **Symmetric correspondence Hecke operators**:
   given an involutive reverse-branch pairing `rev : Equiv.Perm (Fin d)` and branch maps
   `branch : Fin d → Equiv.Perm X` with `branch (rev j) = (branch j)⁻¹`, the unnormalized
   correspondence Hecke operator `ModularForm.brandtHeckeCLM branch` on `BrandtSpace X` is
   self-adjoint (`ModularForm.brandtHeckeCLM_isSelfAdjoint`), satisfies `T 1 = d • 1`, preserves
   both `brandtConstSubmodule X` and `brandtCuspidalSubmodule X`, and has strictly real eigenvalues.
3. **Norm-character and central-action descent to constants**:
   given a quotient projection `π : G → X` invariant under left `Δ`-action and right `U_n`-action
   and a level-zero subgroup `U_0 ≥ U_n` with `G = Δ · U_0` (level-zero class number one) and equal
   norm images `nrd '' U_n = nrd '' U_0`, every `(Δ, U_n)`-bi-invariant function factoring through
   `nrd` is constant on `X` (`ModularForm.const_of_normCharacter_factor`), so the norm-character
   noncuspidal subspace coincides with `brandtConstSubmodule X`. Likewise, if every central element
   factors into `Δ` times `U_n`, the central action on `X` is trivial
   (`ModularForm.central_action_trivial_of_factor`).
4. **Parallel-weight-(2, 2) Hilbert Satake parameters and Ramanujan–Petersson property**:
   the arithmetic Satake-parameter predicate `ModularForm.HasParallelWeightTwoSatake p lam`
   (`∃ β γ : ℂ, β + γ = lam ∧ β * γ = p ∧ ‖β‖ = √p ∧ ‖γ‖ = √p`), its exact equivalence with
   `lam.im = 0 ∧ |lam.re| ≤ 2 * √p` (`ModularForm.hasParallelWeightTwoSatake_iff_abs_re_le`), the
   Hilbert–Blasius cuspidal Ramanujan predicate `ModularForm.HasBrandtCuspidalRamanujanBound T p`
   on `brandtCuspidalSubmodule X`, simplicity of `p + 1` and absence of `-(p + 1)` (`p + 1 > 2 * √p`
   for `p ≥ 2`), operator-norm bound `‖T v‖ ≤ 2 * √p * ‖v‖` on `1ᗮ` via orthonormal
   diagonalization, and (under standard Lean axioms) positive base cases and sharpness
   counterexamples.
5. **Adelic right-ideal class sets and Eichler's definite mass formula**:
   the double-coset right-ideal class set `ModularForm.RightClassSet F Λ hΛ` over
   `TauCeti.OrderIdeles.FiniteIdeles F Λ`, the definite Eichler mass-formula predicate
   `ModularForm.HasRightClassMassFormula`, exact cardinality extraction when all projective unit
   stabilizers are trivial (`ModularForm.natCard_rightClassSet_eq_of_massFormula`), single-class
   principalization `J_f(Λ) = Bˣ · U_f(Λ)` when the total mass equals `1`
   (`ModularForm.exists_principal_mul_unitIdeles_of_mass_one`), and a nontrivial two-class witness
   demonstrating stabilizer-weighted versus ordinary class counts
   (`ModularForm.mass_one_with_weight_two_on_finTwo`).

## Main declarations

- `ModularForm.BrandtSpace`, `ModularForm.brandtConstOne`, `ModularForm.brandtConstSubmodule`,
  `ModularForm.brandtCuspidalSubmodule`, `ModularForm.mem_brandtCuspidalSubmodule_iff`,
  `ModularForm.brandtCuspidal_eq_orthogonal`
- `ModularForm.brandtHeckeOp`, `ModularForm.brandtHeckeLinearMap`, `ModularForm.brandtHeckeCLM`,
  `ModularForm.brandtHeckeCLM_constOne`, `ModularForm.brandtHeckeLinearMap_isSymmetric`,
  `ModularForm.brandtHeckeCLM_isSelfAdjoint`, `ModularForm.brandtHeckeCLM_mem_cuspidal`
- `ModularForm.const_of_normCharacter_factor`, `ModularForm.central_action_trivial_of_factor`
- `ModularForm.HasParallelWeightTwoSatake`, `ModularForm.hasParallelWeightTwoSatake_def`,
  `ModularForm.hasParallelWeightTwoSatake_iff`,
  `ModularForm.norm_le_two_mul_sqrt_of_hasParallelWeightTwoSatake`,
  `ModularForm.hasParallelWeightTwoSatake_iff_abs_re_le`
- `ModularForm.HasBrandtCuspidalSatake`, `ModularForm.hasBrandtCuspidalSatake_def`,
  `ModularForm.hasBrandtCuspidalSatake_iff`,
  `ModularForm.HasBrandtCuspidalRamanujanBound`, `ModularForm.hasBrandtCuspidalRamanujanBound_def`,
  `ModularForm.hasBrandtCuspidalRamanujanBound_iff`,
  `ModularForm.HasBrandtCuspidalSatake.hasBrandtCuspidalRamanujanBound`,
  `ModularForm.hasBrandtCuspidalSatake_iff_ramanujanBound_of_isSymmetric`
- `ModularForm.two_mul_sqrt_lt_add_one`,
  `ModularForm.eq_const_of_eigenvalue_add_one_of_cuspidalRamanujan`,
  `ModularForm.not_eigenvalue_neg_add_one_of_cuspidalRamanujan`,
  `ModularForm.norm_apply_le_two_mul_sqrt_of_cuspidalRamanujan`
- `ModularForm.hasBrandtCuspidalSatake_of_subsingleton`,
  `ModularForm.hasBrandtCuspidalRamanujanBound_of_subsingleton`,
  `ModularForm.hasBrandtCuspidalSatake_swapTwo`,
  `ModularForm.not_allSpace_ramanujan_of_constOne`,
  `ModularForm.exists_nonconst_normCharacter_and_not_cuspidalRamanujan`
- `ModularForm.RightClassSet`, `ModularForm.rightClassMk`, `ModularForm.rightClassMk_eq_iff`,
  `ModularForm.HasRightClassMassFormula`, `ModularForm.hasRightClassMassFormula_def`,
  `ModularForm.hasRightClassMassFormula_iff`,
  `ModularForm.natCard_rightClassSet_eq_of_massFormula`,
  `ModularForm.subsingleton_rightClassSet_of_mass_one`,
  `ModularForm.exists_principal_mul_unitIdeles_of_mass_one`,
  `ModularForm.mass_one_with_weight_two_on_finTwo`
-/

@[expose] public section

open ComplexConjugate
open scoped BigOperators InnerProductSpace

namespace ModularForm

/-! ### 1. Brandt Space and Orthogonal Cuspidal Decomposition -/

/-- The complex **Brandt module** `𝓜(X) = EuclideanSpace ℂ X` equipped with the counting `ℓ²` inner
product `⟪h₁, h₂⟫_ℂ = ∑ x, conj (h₁ x) * h₂ x` (trivial projective unit stabilizer weights). -/
abbrev BrandtSpace (X : Type*) : Type _ := EuclideanSpace ℂ X

/-- The constant-one vector `1 ∈ BrandtSpace X`. -/
noncomputable def brandtConstOne (X : Type*) : BrandtSpace X :=
  WithLp.toLp 2 (fun _ : X ↦ (1 : ℂ))

theorem brandtConstOne_def (X : Type*) :
    brandtConstOne X = WithLp.toLp 2 (fun _ : X ↦ (1 : ℂ)) := rfl

@[simp, grind =]
theorem brandtConstOne_apply {X : Type*} (x : X) : brandtConstOne X x = 1 := rfl

@[simp]
theorem norm_brandtConstOne_sq (X : Type*) [Fintype X] :
    ‖brandtConstOne X‖ ^ 2 = (Fintype.card X : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

theorem brandtConstOne_ne_zero (X : Type*) [Nonempty X] :
    brandtConstOne X ≠ 0 := by
  intro h0
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hx := congrArg (fun v : BrandtSpace X ↦ v x₀) h0
  simp at hx

/-- The constant-function subspace `ℂ ∙ 1 ≤ BrandtSpace X`. -/
noncomputable def brandtConstSubmodule (X : Type*) : Submodule ℂ (BrandtSpace X) :=
  Submodule.span ℂ {brandtConstOne X}

theorem brandtConstSubmodule_def (X : Type*) :
    brandtConstSubmodule X = Submodule.span ℂ {brandtConstOne X} := rfl

@[simp]
theorem mem_brandtConstSubmodule_iff {X : Type*} (h : BrandtSpace X) :
    h ∈ brandtConstSubmodule X ↔ ∃ c : ℂ, ∀ x : X, h x = c := by
  rw [brandtConstSubmodule_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun x ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · have hx := congrArg (fun v : BrandtSpace X ↦ v x) hc.symm
    simpa using hx
  · ext x; simpa using (hc x).symm

/-- The mean-zero **cuspidal Brandt subspace** `1ᗮ = {h ∈ BrandtSpace X | ∑ x, h x = 0}`. -/
noncomputable def brandtCuspidalSubmodule (X : Type*) [Fintype X] :
    Submodule ℂ (BrandtSpace X) where
  carrier := {h : BrandtSpace X | ∑ x : X, h x = 0}
  zero_mem' := by simp
  add_mem' {h₁ h₂} hh₁ hh₂ := by
    have h1 : ∑ x : X, h₁ x = 0 := hh₁
    have h2 : ∑ x : X, h₂ x = 0 := hh₂
    change ∑ x : X, (h₁ x + h₂ x) = 0
    rw [Finset.sum_add_distrib, h1, h2, add_zero]
  smul_mem' c {h} hh := by
    have h1 : ∑ x : X, h x = 0 := hh
    change ∑ x : X, c * h x = 0
    rw [← Finset.mul_sum, h1, mul_zero]

theorem brandtCuspidalSubmodule_def (X : Type*) [Fintype X] :
    (brandtCuspidalSubmodule X : Set (BrandtSpace X)) =
      {h : BrandtSpace X | ∑ x : X, h x = 0} := rfl

@[simp, grind =]
theorem mem_brandtCuspidalSubmodule_iff {X : Type*} [Fintype X] (h : BrandtSpace X) :
    h ∈ brandtCuspidalSubmodule X ↔ ∑ x : X, h x = 0 := Iff.rfl

/-- Inner product with `brandtConstOne X` equals the sum of coordinates `∑ x, h x`. -/
@[simp]
theorem inner_brandtConstOne_left {X : Type*} [Fintype X] (h : BrandtSpace X) :
    inner ℂ (brandtConstOne X) h = ∑ x : X, h x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Exact identification `(brandtConstSubmodule X)ᗮ = brandtCuspidalSubmodule X`. -/
theorem brandtCuspidal_eq_orthogonal (X : Type*) [Fintype X] :
    (brandtConstSubmodule X)ᗮ = brandtCuspidalSubmodule X := by
  ext h
  rw [brandtConstSubmodule_def, Submodule.mem_orthogonal_singleton_iff_inner_right,
    inner_brandtConstOne_left, mem_brandtCuspidalSubmodule_iff]

/-! ### 2. Symmetric Correspondence Hecke Operators on Brandt Space -/

/-- Unnormalized correspondence Hecke operator `(T h)(x) = ∑ j : Fin d, h (branch j x)`. -/
def brandtHeckeOp {X : Type*} {d : ℕ} (branch : Fin d → Equiv.Perm X)
    (h : X → ℂ) (x : X) : ℂ :=
  ∑ j : Fin d, h (branch j x)

theorem brandtHeckeOp_def {X : Type*} {d : ℕ} (branch : Fin d → Equiv.Perm X)
    (h : X → ℂ) (x : X) :
    brandtHeckeOp branch h x = ∑ j : Fin d, h (branch j x) := rfl

@[simp, grind =]
theorem brandtHeckeOp_apply {X : Type*} {d : ℕ} (branch : Fin d → Equiv.Perm X)
    (h : X → ℂ) (x : X) :
    brandtHeckeOp branch h x = ∑ j : Fin d, h (branch j x) := rfl

/-- Bundled `ℂ`-linear Hecke operator on `BrandtSpace X`. -/
noncomputable def brandtHeckeLinearMap {X : Type*} {d : ℕ}
    (branch : Fin d → Equiv.Perm X) : BrandtSpace X →ₗ[ℂ] BrandtSpace X where
  toFun h := WithLp.toLp 2 (brandtHeckeOp branch h)
  map_add' h₁ h₂ := by ext x; simp [Finset.sum_add_distrib]
  map_smul' c h := by ext x; simp [Finset.mul_sum]

@[simp, grind =]
theorem brandtHeckeLinearMap_apply {X : Type*} {d : ℕ} (branch : Fin d → Equiv.Perm X)
    (h : BrandtSpace X) (x : X) :
    brandtHeckeLinearMap branch h x = ∑ j : Fin d, h (branch j x) := rfl

/-- Bundled continuous `ℂ`-linear Hecke operator on `BrandtSpace X` when `X` is finite. -/
noncomputable def brandtHeckeCLM {X : Type*} [Fintype X] {d : ℕ}
    (branch : Fin d → Equiv.Perm X) : BrandtSpace X →L[ℂ] BrandtSpace X :=
  (brandtHeckeLinearMap branch).toContinuousLinearMap

@[simp, grind =]
theorem brandtHeckeCLM_apply {X : Type*} [Fintype X] {d : ℕ}
    (branch : Fin d → Equiv.Perm X) (h : BrandtSpace X) (x : X) :
    brandtHeckeCLM branch h x = ∑ j : Fin d, h (branch j x) := rfl

/-- Unnormalized degree identity `T(1) = d • 1`. -/
@[simp]
theorem brandtHeckeCLM_constOne {X : Type*} [Fintype X] {d : ℕ}
    (branch : Fin d → Equiv.Perm X) :
    brandtHeckeCLM branch (brandtConstOne X) = (d : ℂ) • brandtConstOne X := by
  ext x
  simp

/-- Column-sum preservation `∑ x, (T h)(x) = d * ∑ x, h(x)` since each branch is a bijection. -/
theorem sum_brandtHeckeCLM {X : Type*} [Fintype X] {d : ℕ}
    (branch : Fin d → Equiv.Perm X) (h : BrandtSpace X) :
    (∑ x : X, brandtHeckeCLM branch h x) = (d : ℂ) * ∑ x : X, h x := by
  simp only [brandtHeckeCLM_apply]
  rw [Finset.sum_comm]
  have hperm : ∀ j : Fin d, (∑ x : X, h (branch j x)) = ∑ x : X, h x :=
    fun j ↦ Equiv.sum_comp (branch j) (fun x ↦ h x)
  simp [hperm]

/-- `brandtHeckeCLM branch` preserves the cuspidal subspace `brandtCuspidalSubmodule X`. -/
theorem brandtHeckeCLM_mem_cuspidal {X : Type*} [Fintype X] {d : ℕ}
    (branch : Fin d → Equiv.Perm X) {h : BrandtSpace X}
    (hh : h ∈ brandtCuspidalSubmodule X) :
    brandtHeckeCLM branch h ∈ brandtCuspidalSubmodule X := by
  rw [mem_brandtCuspidalSubmodule_iff] at hh ⊢
  rw [sum_brandtHeckeCLM, hh, mul_zero]

/-- Whenever `branch` admits an involutive reverse-branch pairing `rev` with
`branch (rev j) = (branch j)⁻¹`, `brandtHeckeLinearMap branch` is symmetric for the counting
inner product. -/
theorem brandtHeckeLinearMap_isSymmetric {X : Type*} [Fintype X] {d : ℕ}
    (branch : Fin d → Equiv.Perm X) (rev : Equiv.Perm (Fin d))
    (hrev : ∀ j : Fin d, branch (rev j) = (branch j)⁻¹) :
    (brandtHeckeLinearMap branch).IsSymmetric := by
  intro f g
  simp only [PiLp.inner_apply, RCLike.inner_apply, brandtHeckeLinearMap_apply, map_sum,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset X))]
  symm
  rw [Finset.sum_comm (s := (Finset.univ : Finset X))]
  symm
  let φ : Fin d → ℂ := fun j ↦ ∑ x : X, g x * starRingEnd ℂ (f (branch j x))
  refine (Equiv.sum_comp rev φ).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [φ]
  have h1 : ∀ x : X, branch (rev j) x = (branch j).symm x := fun x ↦ by
    rw [hrev j]; rfl
  simp_rw [h1]
  symm
  refine (Equiv.sum_comp (branch j).symm
    (fun y : X ↦ g ((branch j) y) * starRingEnd ℂ (f y))).symm.trans ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [(branch j).apply_symm_apply]

/-- Self-adjointness of `brandtHeckeCLM branch` under an involutive reverse-branch pairing. -/
theorem brandtHeckeCLM_isSelfAdjoint {X : Type*} [Fintype X] {d : ℕ}
    (branch : Fin d → Equiv.Perm X) (rev : Equiv.Perm (Fin d))
    (hrev : ∀ j : Fin d, branch (rev j) = (branch j)⁻¹) :
    IsSelfAdjoint (brandtHeckeCLM branch) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  exact brandtHeckeLinearMap_isSymmetric branch rev hrev

/-! ### 3. Norm-Character Triviality and Trivial Central Action -/

/-- **Norm-character constancy criterion**: let `π : G → X` be surjective and bi-invariant under
`(Δ, U_n)` (`π (δ * g * u) = π g` for `δ ∈ Δ`, `u ∈ U_n`), and let `nrd : G →* M` be a monoid
homomorphism into a monoid `M`. Suppose `U_0 ≤ G` satisfies `G = Δ · U_0` (level-zero class number
one) and `nrd '' U_n = nrd '' U_0` (equal local reduced-norm unit images). Then every function
`h : X → α` whose pullback `h ∘ π` equals `χ ∘ nrd` for some map `χ : M → α` is constant on `X`. -/
theorem const_of_normCharacter_factor {G M X α : Type*} [Group G] [Monoid M]
    (π : G → X) (hπ_surj : Function.Surjective π)
    (Δ U_n U_0 : Subgroup G)
    (hπ_inv : ∀ δ ∈ Δ, ∀ g : G, ∀ u ∈ U_n, π (δ * g * u) = π g)
    (hclass0 : ∀ g : G, ∃ δ ∈ Δ, ∃ u₀ ∈ U_0, g = δ * u₀)
    (nrd : G →* M)
    (hnrd_eq : nrd '' (U_n : Set G) = nrd '' (U_0 : Set G))
    {h : X → α} {χ : M → α}
    (hfactor : ∀ g : G, h (π g) = χ (nrd g)) :
    ∀ x y : X, h x = h y := by
  have h1 : ∀ x : X, h x = h (π 1) := by
    intro x
    obtain ⟨g, rfl⟩ := hπ_surj x
    obtain ⟨δ, hδ, u₀, hu₀, rfl⟩ := hclass0 g
    have hu₀_img : nrd u₀ ∈ nrd '' (U_n : Set G) := by
      rw [hnrd_eq]; exact ⟨u₀, hu₀, rfl⟩
    obtain ⟨u, hu, hnrd_u⟩ := hu₀_img
    have hδu : π (δ * 1 * u) = π 1 := hπ_inv δ hδ 1 u hu
    rw [mul_one] at hδu
    calc
      h (π (δ * u₀)) = χ (nrd (δ * u₀)) := hfactor (δ * u₀)
      _ = χ (nrd δ * nrd u₀) := by rw [map_mul]
      _ = χ (nrd δ * nrd u) := by rw [← hnrd_u]
      _ = χ (nrd (δ * u)) := by rw [← map_mul]
      _ = h (π (δ * u)) := (hfactor (δ * u)).symm
      _ = h (π 1) := by rw [hδu]
  intro x y
  rw [h1 x, h1 y]

/-- **Central-action triviality criterion**: if `π : G → X` satisfies `π (δ * g * u) = π g` for
`δ ∈ Δ` and `u ∈ U_n`, `ι : A →* G` maps into the center of `G`, and every `a : A` factors as
`a = b * u` with `ι b ∈ Δ` and `ι u ∈ U_n`, then `π (ι a * g) = π g` and `π (g * ι a) = π g` for
all `a : A` and `g : G`. -/
theorem central_action_trivial_of_factor {A G X : Type*} [Group A] [Group G]
    (π : G → X) (Δ U_n : Subgroup G)
    (hπ_inv : ∀ δ ∈ Δ, ∀ g : G, ∀ u ∈ U_n, π (δ * g * u) = π g)
    (ι : A →* G) (hcomm : ∀ a : A, ∀ g : G, ι a * g = g * ι a)
    (hfactor : ∀ a : A, ∃ b u : A, a = b * u ∧ ι b ∈ Δ ∧ ι u ∈ U_n)
    (a : A) (g : G) :
    π (ι a * g) = π g ∧ π (g * ι a) = π g := by
  obtain ⟨b, u, rfl, hb, hu⟩ := hfactor a
  have h1 : ι (b * u) * g = ι b * g * ι u := by
    rw [map_mul, mul_assoc, hcomm u g, ← mul_assoc]
  have hleft : π (ι (b * u) * g) = π g := by
    rw [h1]
    exact hπ_inv (ι b) hb g (ι u) hu
  refine ⟨hleft, ?_⟩
  rw [← hcomm (b * u) g]
  exact hleft

/-! ### 4. Parallel-Weight-(2, 2) Hilbert Satake Parameters and Ramanujan Bound -/

/-- Arithmetic **Satake-parameter Ramanujan condition** at prime norm `p : ℕ` in parallel weight
`(2, 2)` (Blasius 2006, Theorem 1): the polynomial `T² - lam * T + p` factors over `ℂ` into roots
`β, γ` satisfying `β + γ = lam`, `β * γ = p`, and `‖β‖ = ‖γ‖ = √p`. -/
def HasParallelWeightTwoSatake (p : ℕ) (lam : ℂ) : Prop :=
  ∃ β γ : ℂ, β + γ = lam ∧ β * γ = (p : ℂ) ∧ ‖β‖ = Real.sqrt p ∧ ‖γ‖ = Real.sqrt p

theorem hasParallelWeightTwoSatake_def (p : ℕ) (lam : ℂ) :
    HasParallelWeightTwoSatake p lam =
      (∃ β γ : ℂ, β + γ = lam ∧ β * γ = (p : ℂ) ∧ ‖β‖ = Real.sqrt p ∧ ‖γ‖ = Real.sqrt p) :=
  rfl

@[simp, grind =]
theorem hasParallelWeightTwoSatake_iff (p : ℕ) (lam : ℂ) :
    HasParallelWeightTwoSatake p lam ↔
      ∃ β γ : ℂ, β + γ = lam ∧ β * γ = (p : ℂ) ∧ ‖β‖ = Real.sqrt p ∧ ‖γ‖ = Real.sqrt p :=
  Iff.rfl

/-- Every complex number satisfying `HasParallelWeightTwoSatake p lam` obeys the Ramanujan bound
`‖lam‖ ≤ 2 * √p` and has zero imaginary part (`lam.im = 0`). -/
theorem norm_le_two_mul_sqrt_of_hasParallelWeightTwoSatake {p : ℕ} {lam : ℂ}
    (h : HasParallelWeightTwoSatake p lam) :
    ‖lam‖ ≤ 2 * Real.sqrt p ∧ lam.im = 0 := by
  obtain ⟨β, γ, rfl, hprod, hβ, hγ⟩ := h
  refine ⟨?_, ?_⟩
  · calc
      ‖β + γ‖ ≤ ‖β‖ + ‖γ‖ := norm_add_le β γ
      _ = 2 * Real.sqrt p := by rw [hβ, hγ]; ring
  · rcases eq_or_ne p 0 with rfl | hp
    · simp only [Nat.cast_zero, Real.sqrt_zero, norm_eq_zero] at hβ hγ
      simp [hβ, hγ]
    · have hp_pos : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
      have hsq : (Complex.normSq β : ℂ) = (p : ℂ) := by
        rw [Complex.normSq_eq_norm_sq, hβ, Real.sq_sqrt hp_pos.le]
        norm_cast
      have hmul_conj : β * conj β = (p : ℂ) := by
        rw [Complex.mul_conj, hsq]
      have hβ_ne : β ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hβ
        exact (Real.sqrt_pos.mpr hp_pos).ne' hβ.symm
      have hγ_eq : γ = conj β := mul_left_cancel₀ hβ_ne (hprod.trans hmul_conj.symm)
      rw [hγ_eq, Complex.add_conj]
      simp

/-- Exact characterization of `HasParallelWeightTwoSatake p lam`: `lam` admits
parallel-weight-`(2, 2)` tempered Satake parameters at `p` if and only if `lam.im = 0` and
`|lam.re| ≤ 2 * √p`. -/
theorem hasParallelWeightTwoSatake_iff_abs_re_le (p : ℕ) (lam : ℂ) :
    HasParallelWeightTwoSatake p lam ↔ lam.im = 0 ∧ |lam.re| ≤ 2 * Real.sqrt p := by
  constructor
  · intro h
    obtain ⟨hnorm, him⟩ := norm_le_two_mul_sqrt_of_hasParallelWeightTwoSatake h
    have hre : (lam.re : ℂ) = lam := Complex.ext rfl him.symm
    have habs : |lam.re| = ‖lam‖ := by
      calc
        |lam.re| = ‖(lam.re : ℂ)‖ := (Complex.norm_real lam.re).symm
        _ = ‖lam‖ := by rw [hre]
    exact ⟨him, habs.trans_le hnorm⟩
  · rintro ⟨him, habs⟩
    have hre : (lam.re : ℂ) = lam := Complex.ext rfl him.symm
    have hnorm : ‖lam‖ ≤ 2 * Real.sqrt p := by
      rw [← hre, Complex.norm_real, Real.norm_eq_abs]
      exact habs
    have hsym : starRingEnd ℂ lam = (1 : ℂ)⁻¹ * lam := by
      rw [inv_one, one_mul, Complex.conj_eq_iff_im.mpr him]
    obtain ⟨β, γ, hsum, hprod, hβ, hγ⟩ :=
      exists_satake_roots_of_norm_le_two_mul_unit_symm (Real.sqrt_nonneg p) norm_one hsym hnorm
    refine ⟨β, γ, hsum, ?_, hβ, hγ⟩
    have hsq : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
    simpa [hsq] using hprod

/-- **Jacquet–Langlands–Blasius cuspidal Satake property** for an unnormalized Hecke operator
`T : BrandtSpace X →L[ℂ] BrandtSpace X` at a prime of norm `p`: every eigenvalue `lam` of `T` with
a nonzero eigenvector in `brandtCuspidalSubmodule X` admits parallel-weight-`(2, 2)` tempered
Satake parameters (`HasParallelWeightTwoSatake p lam`). -/
def HasBrandtCuspidalSatake {X : Type*} [Fintype X]
    (T : BrandtSpace X →L[ℂ] BrandtSpace X) (p : ℕ) : Prop :=
  ∀ (lam : ℂ) (v : BrandtSpace X),
    v ∈ brandtCuspidalSubmodule X → v ≠ 0 → T v = lam • v → HasParallelWeightTwoSatake p lam

theorem hasBrandtCuspidalSatake_def {X : Type*} [Fintype X]
    (T : BrandtSpace X →L[ℂ] BrandtSpace X) (p : ℕ) :
    HasBrandtCuspidalSatake T p =
      (∀ (lam : ℂ) (v : BrandtSpace X),
        v ∈ brandtCuspidalSubmodule X → v ≠ 0 → T v = lam • v →
          HasParallelWeightTwoSatake p lam) := rfl

@[simp, grind =]
theorem hasBrandtCuspidalSatake_iff {X : Type*} [Fintype X]
    (T : BrandtSpace X →L[ℂ] BrandtSpace X) (p : ℕ) :
    HasBrandtCuspidalSatake T p ↔
      ∀ (lam : ℂ) (v : BrandtSpace X),
        v ∈ brandtCuspidalSubmodule X → v ≠ 0 → T v = lam • v →
          HasParallelWeightTwoSatake p lam := Iff.rfl

/-- **Cuspidal Ramanujan eigenvalue bound** on `brandtCuspidalSubmodule X`: every eigenvalue `lam`
of `T` with a nonzero eigenvector in `1ᗮ` satisfies `‖lam‖ ≤ 2 * √p`. -/
def HasBrandtCuspidalRamanujanBound {X : Type*} [Fintype X]
    (T : BrandtSpace X →L[ℂ] BrandtSpace X) (p : ℕ) : Prop :=
  ∀ (lam : ℂ) (v : BrandtSpace X),
    v ∈ brandtCuspidalSubmodule X → v ≠ 0 → T v = lam • v → ‖lam‖ ≤ 2 * Real.sqrt p

theorem hasBrandtCuspidalRamanujanBound_def {X : Type*} [Fintype X]
    (T : BrandtSpace X →L[ℂ] BrandtSpace X) (p : ℕ) :
    HasBrandtCuspidalRamanujanBound T p =
      (∀ (lam : ℂ) (v : BrandtSpace X),
        v ∈ brandtCuspidalSubmodule X → v ≠ 0 → T v = lam • v → ‖lam‖ ≤ 2 * Real.sqrt p) := rfl

@[simp, grind =]
theorem hasBrandtCuspidalRamanujanBound_iff {X : Type*} [Fintype X]
    (T : BrandtSpace X →L[ℂ] BrandtSpace X) (p : ℕ) :
    HasBrandtCuspidalRamanujanBound T p ↔
      ∀ (lam : ℂ) (v : BrandtSpace X),
        v ∈ brandtCuspidalSubmodule X → v ≠ 0 → T v = lam • v → ‖lam‖ ≤ 2 * Real.sqrt p :=
  Iff.rfl

/-- `HasBrandtCuspidalSatake T p` implies `HasBrandtCuspidalRamanujanBound T p`. -/
theorem HasBrandtCuspidalSatake.hasBrandtCuspidalRamanujanBound {X : Type*} [Fintype X]
    {T : BrandtSpace X →L[ℂ] BrandtSpace X} {p : ℕ} (h : HasBrandtCuspidalSatake T p) :
    HasBrandtCuspidalRamanujanBound T p :=
  fun lam v hv hv0 heig ↦
    (norm_le_two_mul_sqrt_of_hasParallelWeightTwoSatake (h lam v hv hv0 heig)).1

/-- For any symmetric (self-adjoint) operator `T` on `BrandtSpace X`,
`HasBrandtCuspidalSatake T p` is equivalent to `HasBrandtCuspidalRamanujanBound T p`. -/
theorem hasBrandtCuspidalSatake_iff_ramanujanBound_of_isSymmetric {X : Type*} [Fintype X]
    {T : BrandtSpace X →L[ℂ] BrandtSpace X}
    (hT : (T : BrandtSpace X →ₗ[ℂ] BrandtSpace X).IsSymmetric) (p : ℕ) :
    HasBrandtCuspidalSatake T p ↔ HasBrandtCuspidalRamanujanBound T p := by
  refine ⟨HasBrandtCuspidalSatake.hasBrandtCuspidalRamanujanBound, fun h lam v hv hv0 heig ↦ ?_⟩
  have him : lam.im = 0 :=
    InnerProductSpace.im_eigenvalue_eq_zero_of_isSelfAdjoint hT heig hv0
  have hre : (lam.re : ℂ) = lam := Complex.ext rfl him.symm
  have habs : |lam.re| ≤ 2 * Real.sqrt p := by
    calc
      |lam.re| = ‖(lam.re : ℂ)‖ := (Complex.norm_real lam.re).symm
      _ = ‖lam‖ := by rw [hre]
      _ ≤ 2 * Real.sqrt p := h lam v hv hv0 heig
  exact (hasParallelWeightTwoSatake_iff_abs_re_le p lam).mpr ⟨him, habs⟩

/-! ### 5. Spectral Consequences: Degree Simplicity, Absence of `-(p + 1)`, and Norm Bound -/

/-- For every integer `p ≥ 2`, `2 * √p < p + 1`. -/
theorem two_mul_sqrt_lt_add_one {p : ℕ} (hp : 2 ≤ p) :
    2 * Real.sqrt p < (p : ℝ) + 1 := by
  have hp_ge : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hsq_pos : 0 < (Real.sqrt p - 1) ^ 2 := by
    refine sq_pos_of_ne_zero ?_
    intro h0
    have h1 : Real.sqrt p = 1 := sub_eq_zero.mp h0
    have hp1 : (p : ℝ) = 1 := by
      have := congrArg (· ^ 2) h1
      rw [Real.sq_sqrt (Nat.cast_nonneg p), one_pow] at this
      exact this
    linarith
  have hexp : (Real.sqrt p - 1) ^ 2 = (p : ℝ) + 1 - 2 * Real.sqrt p := by
    calc
      (Real.sqrt p - 1) ^ 2 = (Real.sqrt p) ^ 2 - 2 * Real.sqrt p + 1 := by ring
      _ = (p : ℝ) + 1 - 2 * Real.sqrt p := by
          rw [Real.sq_sqrt (Nat.cast_nonneg p)]; ring
  linarith

/-- **Simplicity of the trivial eigenvalue `p + 1`**: if `T` satisfies
`T 1 = (p + 1) • 1` and `HasBrandtCuspidalRamanujanBound T p` with `p ≥ 2` and `Nonempty X`, then
every eigenvector `v` of `T` with eigenvalue `p + 1` lies in `brandtConstSubmodule X` (i.e., is
constant). -/
theorem eq_const_of_eigenvalue_add_one_of_cuspidalRamanujan {X : Type*} [Fintype X] [Nonempty X]
    {T : BrandtSpace X →L[ℂ] BrandtSpace X} {p : ℕ} (hp : 2 ≤ p)
    (h1 : T (brandtConstOne X) = ((p : ℂ) + 1) • brandtConstOne X)
    (hram : HasBrandtCuspidalRamanujanBound T p)
    {v : BrandtSpace X} (heig : T v = ((p : ℂ) + 1) • v) :
    v ∈ brandtConstSubmodule X := by
  have hcard_pos : (0 : ℂ) ≠ (Fintype.card X : ℂ) := by
    exact_mod_cast (Fintype.card_pos (α := X)).ne
  let c : ℂ := (∑ x : X, v x) / (Fintype.card X : ℂ)
  let w : BrandtSpace X := v - c • brandtConstOne X
  have hw_cusp : w ∈ brandtCuspidalSubmodule X := by
    rw [mem_brandtCuspidalSubmodule_iff]
    simp only [w, PiLp.sub_apply, PiLp.smul_apply, brandtConstOne_apply, smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [c]
    rw [mul_div_cancel₀ _ hcard_pos.symm, sub_self]
  have hw_eig : T w = ((p : ℂ) + 1) • w := by
    dsimp [w]
    rw [map_sub, map_smul, heig, h1, smul_sub, smul_comm]
  by_cases hw0 : w = 0
  · rw [mem_brandtConstSubmodule_iff]
    refine ⟨c, fun x ↦ ?_⟩
    have hx := congrArg (fun u : BrandtSpace X ↦ u x) (sub_eq_zero.mp hw0)
    simpa using hx
  · exfalso
    have hbound := hram ((p : ℂ) + 1) w hw_cusp hw0 hw_eig
    have hnorm : ‖((p : ℂ) + 1)‖ = (p : ℝ) + 1 := by
      rw [show ((p : ℂ) + 1) = (((p : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [two_mul_sqrt_lt_add_one hp]

/-- **Absence of the bipartite eigenvalue `-(p + 1)`**: if `T` satisfies
`∑ x, (T v) x = (p + 1) * ∑ x, v x` and `HasBrandtCuspidalRamanujanBound T p` for `p ≥ 2`, then
`-(p + 1)` is not an eigenvalue of `T` on all of `BrandtSpace X`. -/
theorem not_eigenvalue_neg_add_one_of_cuspidalRamanujan {X : Type*} [Fintype X]
    {T : BrandtSpace X →L[ℂ] BrandtSpace X} {p : ℕ} (hp : 2 ≤ p)
    (hsum : ∀ v : BrandtSpace X, ∑ x : X, T v x = ((p : ℂ) + 1) * ∑ x : X, v x)
    (hram : HasBrandtCuspidalRamanujanBound T p)
    {v : BrandtSpace X} (hv : v ≠ 0) :
    T v ≠ -((p : ℂ) + 1) • v := by
  intro heig
  have hv_cusp : v ∈ brandtCuspidalSubmodule X := by
    rw [mem_brandtCuspidalSubmodule_iff]
    have hs := hsum v
    have heig_sum : (∑ x : X, T v x) = -((p : ℂ) + 1) * ∑ x : X, v x := by
      have h1 : ∀ x : X, T v x = -((p : ℂ) + 1) * v x := fun x ↦ by
        have hx := congrArg (fun u : BrandtSpace X ↦ u x) heig
        simpa using hx
      simp_rw [h1, ← Finset.mul_sum]
    rw [heig_sum] at hs
    have h2 : (2 * ((p : ℂ) + 1)) * ∑ x : X, v x = 0 := by linear_combination -hs
    have hne : (2 * ((p : ℂ) + 1) : ℂ) ≠ 0 := by
      exact_mod_cast (show (2 * (p + 1) : ℕ) ≠ 0 by omega)
    exact (mul_eq_zero.mp h2).resolve_left hne
  have hbound := hram (-((p : ℂ) + 1)) v hv_cusp hv heig
  have hnorm : ‖-((p : ℂ) + 1)‖ = (p : ℝ) + 1 := by
    rw [norm_neg, show ((p : ℂ) + 1) = (((p : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have heig' : T v = (-((p : ℂ) + 1)) • v := by simpa [neg_smul] using heig
  have hbound' := hram (-((p : ℂ) + 1)) v hv_cusp hv heig'
  linarith [two_mul_sqrt_lt_add_one hp]

/-- **Norm bound on `brandtCuspidalSubmodule X`**: for any symmetric operator `T` preserving
`brandtCuspidalSubmodule X` and satisfying `HasBrandtCuspidalRamanujanBound T p`, every cuspidal
vector `v ∈ brandtCuspidalSubmodule X` obeys `‖T v‖ ≤ 2 * √p * ‖v‖`. -/
theorem norm_apply_le_two_mul_sqrt_of_cuspidalRamanujan {X : Type*} [Fintype X]
    {T : BrandtSpace X →L[ℂ] BrandtSpace X}
    (hT : (T : BrandtSpace X →ₗ[ℂ] BrandtSpace X).IsSymmetric)
    (hinv : ∀ v ∈ brandtCuspidalSubmodule X, T v ∈ brandtCuspidalSubmodule X)
    {p : ℕ} (hram : HasBrandtCuspidalRamanujanBound T p)
    {v : BrandtSpace X} (hv : v ∈ brandtCuspidalSubmodule X) :
    ‖T v‖ ≤ 2 * Real.sqrt p * ‖v‖ := by
  let W : Submodule ℂ (BrandtSpace X) := brandtCuspidalSubmodule X
  let TW : W →ₗ[ℂ] W := (T : BrandtSpace X →ₗ[ℂ] BrandtSpace X).restrict hinv
  have hTW_sym : TW.IsSymmetric := fun x y ↦ hT x.1 y.1
  let k : ℕ := Module.finrank ℂ W
  have hfin : Module.finrank ℂ W = k := rfl
  let b : OrthonormalBasis (Fin k) ℂ W := hTW_sym.eigenvectorBasis hfin
  let lam : Fin k → ℝ := hTW_sym.eigenvalues hfin
  let w : W := ⟨v, hv⟩
  have hTw_repr : ∀ i : Fin k, b.repr (TW w) i = (lam i : ℂ) * b.repr w i := by
    intro i
    rw [b.repr_apply_apply, ← hTW_sym (b i) w]
    have hbi : TW (b i) = (lam i : ℂ) • b i := hTW_sym.apply_eigenvectorBasis hfin i
    rw [hbi, inner_smul_left, Complex.conj_ofReal, ← b.repr_apply_apply]
  have heig_le : ∀ i : Fin k, |(lam i : ℝ)| ≤ 2 * Real.sqrt p := by
    intro i
    have hbi_ne : (b i : BrandtSpace X) ≠ 0 := fun h0 ↦
      (hTW_sym.hasEigenvector_eigenvectorBasis hfin i).2 (Subtype.ext h0)
    have hbi_eig : T (b i : BrandtSpace X) = (lam i : ℂ) • (b i : BrandtSpace X) :=
      congrArg Subtype.val (hTW_sym.apply_eigenvectorBasis hfin i)
    have hnorm := hram (lam i : ℂ) (b i) (b i).2 hbi_ne hbi_eig
    simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm
  have hnorm_Tw_sq : ‖T v‖ ^ 2 = ∑ i : Fin k, ‖b.repr (TW w) i‖ ^ 2 := by
    change ‖TW w‖ ^ 2 = _
    rw [← b.repr.norm_map (TW w), EuclideanSpace.norm_sq_eq]
  have hnorm_w_sq : ‖v‖ ^ 2 = ∑ i : Fin k, ‖b.repr w i‖ ^ 2 := by
    change ‖w‖ ^ 2 = _
    rw [← b.repr.norm_map w, EuclideanSpace.norm_sq_eq]
  have hsq_le : ‖T v‖ ^ 2 ≤ (2 * Real.sqrt p * ‖v‖) ^ 2 := by
    rw [hnorm_Tw_sq, mul_pow, hnorm_w_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hTw_repr i, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hi : |lam i| ^ 2 ≤ (2 * Real.sqrt p) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (heig_le i) 2
    exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  exact le_of_sq_le_sq hsq_le (by positivity)

/-! ### 6. Unconditional Base Cases and Sharpness Counterexamples (under standard Lean axioms) -/

/-- **Unconditional level-zero base case**: when the ideal-class set `X` is a subsingleton
(`|Cl(ℰ₀)| = 1`), the cuspidal subspace `brandtCuspidalSubmodule X` equals `⊥`, so every operator
`T` unconditionally satisfies `HasBrandtCuspidalSatake T p`. -/
theorem hasBrandtCuspidalSatake_of_subsingleton {X : Type*} [Fintype X] [Subsingleton X]
    (T : BrandtSpace X →L[ℂ] BrandtSpace X) (p : ℕ) :
    HasBrandtCuspidalSatake T p := by
  intro lam v hv hv0 _
  exfalso
  apply hv0
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    have huniq : Finset.univ = ({x₀} : Finset X) := by
      ext x; simp [Subsingleton.elim x x₀]
    rw [mem_brandtCuspidalSubmodule_iff, huniq, Finset.sum_singleton] at hv
    ext x
    rw [Subsingleton.elim x x₀]
    simpa using hv
  · ext x
    exact (hne ⟨x⟩).elim

/-- Unconditional subsingleton base case for `HasBrandtCuspidalRamanujanBound`. -/
theorem hasBrandtCuspidalRamanujanBound_of_subsingleton {X : Type*} [Fintype X] [Subsingleton X]
    (T : BrandtSpace X →L[ℂ] BrandtSpace X) (p : ℕ) :
    HasBrandtCuspidalRamanujanBound T p :=
  (hasBrandtCuspidalSatake_of_subsingleton T p).hasBrandtCuspidalRamanujanBound

/-- **Unconditional nontrivial `2`-vertex witness**: on `X = Fin 2` (`|X| = 2`), the `2`-branch
correspondence with one identity branch and one swap branch acts by `0` on
`brandtCuspidalSubmodule (Fin 2)` (`dim = 1`, spanned by `(1, -1)`), hence unconditionally satisfies
`HasBrandtCuspidalSatake` for every `p : ℕ`. -/
theorem hasBrandtCuspidalSatake_swapTwo (p : ℕ) :
    let branch : Fin 2 → Equiv.Perm (Fin 2) :=
      ![Equiv.refl (Fin 2), Equiv.swap 0 1]
    HasBrandtCuspidalSatake (brandtHeckeCLM branch) p ∧
      ∃ v ∈ brandtCuspidalSubmodule (Fin 2), v ≠ 0 := by
  intro branch
  refine ⟨fun lam v hv hv0 heig ↦ ?_, ?_⟩
  · rw [mem_brandtCuspidalSubmodule_iff, Fin.sum_univ_two] at hv
    have hTv0 : brandtHeckeCLM branch v = 0 := by
      ext i
      rw [brandtHeckeCLM_apply, Fin.sum_univ_two]
      fin_cases i <;> simpa [branch, add_comm] using hv
    rw [hTv0] at heig
    have hlam0 : lam = 0 := (smul_eq_zero.mp heig.symm).resolve_right hv0
    subst hlam0
    exact (hasParallelWeightTwoSatake_iff_abs_re_le p 0).mpr
      ⟨rfl, by rw [Complex.zero_re, abs_zero]; positivity⟩
  · refine ⟨WithLp.toLp 2 ![1, -1], ?_, ?_⟩
    · rw [mem_brandtCuspidalSubmodule_iff, Fin.sum_univ_two]; simp
    · intro h0
      have := congrArg (fun u : BrandtSpace (Fin 2) ↦ u 0) h0
      simp at this

/-- **Sharpness counterexample 1 (necessity of restricting to `1ᗮ`)**: for any nonempty finite `X`,
any `(p + 1)`-branch correspondence `branch : Fin (p + 1) → Equiv.Perm X` with `p ≥ 2` violates the
Ramanujan bound `‖lam‖ ≤ 2 * √p` on the full space `BrandtSpace X`, because `1` is a nonzero
eigenvector with eigenvalue `p + 1 > 2 * √p`. -/
theorem not_allSpace_ramanujan_of_constOne {X : Type*} [Fintype X] [Nonempty X]
    {p : ℕ} (hp : 2 ≤ p) (branch : Fin (p + 1) → Equiv.Perm X) :
    ∃ (lam : ℂ) (v : BrandtSpace X),
      v ≠ 0 ∧ brandtHeckeCLM branch v = lam • v ∧ 2 * Real.sqrt p < ‖lam‖ := by
  refine ⟨(p : ℂ) + 1, brandtConstOne X, brandtConstOne_ne_zero X, ?_, ?_⟩
  · simp [Nat.cast_add, Nat.cast_one]
  · rw [show ((p : ℂ) + 1) = (((p : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact two_mul_sqrt_lt_add_one hp

/-- **Sharpness counterexample 2 (necessity of norm-character triviality / connectedness)**: on
`X = Fin 2`, when all `p + 1` branches act trivially (admitting a nonconstant norm character in
`1ᗮ`), `brandtCuspidalSubmodule` contains a nonzero eigenvector with eigenvalue `p + 1 > 2 * √p`,
so `HasBrandtCuspidalRamanujanBound` fails for every `p ≥ 2`. -/
theorem exists_nonconst_normCharacter_and_not_cuspidalRamanujan {p : ℕ} (hp : 2 ≤ p) :
    let branch : Fin (p + 1) → Equiv.Perm (Fin 2) := fun _ ↦ Equiv.refl (Fin 2)
    ¬ HasBrandtCuspidalRamanujanBound (brandtHeckeCLM branch) p := by
  intro branch hram
  let v : BrandtSpace (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hv_cusp : v ∈ brandtCuspidalSubmodule (Fin 2) := by
    rw [mem_brandtCuspidalSubmodule_iff, Fin.sum_univ_two]; simp [v]
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrArg (fun u : BrandtSpace (Fin 2) ↦ u 0) h0
    simp [v] at this
  have heig : brandtHeckeCLM branch v = ((p : ℂ) + 1) • v := by
    ext i
    rw [brandtHeckeCLM_apply]
    simp [branch, Nat.cast_add, Nat.cast_one]
  have hle := hram ((p : ℂ) + 1) v hv_cusp hv_ne heig
  rw [show ((p : ℂ) + 1) = (((p : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
  linarith [two_mul_sqrt_lt_add_one hp]

/-! ### 7. Adelic Right-Ideal Class Sets and Eichler's Definite Mass Formula -/

section RightClassSet

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
  {B : Type*} [Ring B] [Algebra A B] [Algebra F B] [IsScalarTower A F B]
  (Λ : Subalgebra A B) (hΛ : Submodule.span F (Λ : Set B) = ⊤)

/-- The adelic right-ideal class set `Cl(Λ) := Bˣ \ J_f(Λ) / U_f(Λ)` of a full `A`-order `Λ` in an
`F`-algebra `B`, modeled directly as `DoubleCoset.Quotient` on
`TauCeti.OrderIdeles.FiniteIdeles F Λ` (Kirschmer–Voight 2010, §1 & §5). -/
abbrev RightClassSet : Type _ :=
  DoubleCoset.Quotient
    ((TauCeti.OrderIdeles.principal F Λ hΛ).range : Set (TauCeti.OrderIdeles.FiniteIdeles F Λ))
    (TauCeti.OrderIdeles.unitIdeles F Λ : Set (TauCeti.OrderIdeles.FiniteIdeles F Λ))

/-- Canonical quotient map `J_f(Λ) → RightClassSet F Λ hΛ` sending a finite idele `α` to the right
ideal class `[I(α)]`. -/
noncomputable def rightClassMk (α : TauCeti.OrderIdeles.FiniteIdeles F Λ) :
    RightClassSet F Λ hΛ :=
  DoubleCoset.mk (TauCeti.OrderIdeles.principal F Λ hΛ).range
    (TauCeti.OrderIdeles.unitIdeles F Λ) α

theorem rightClassMk_def (α : TauCeti.OrderIdeles.FiniteIdeles F Λ) :
    rightClassMk F Λ hΛ α =
      DoubleCoset.mk (TauCeti.OrderIdeles.principal F Λ hΛ).range
        (TauCeti.OrderIdeles.unitIdeles F Λ) α := rfl

/-- Two finite ideles represent the same right-ideal class in `RightClassSet F Λ hΛ` iff they differ
on the left by a global unit `b ∈ Bˣ` and on the right by a unit idele `u ∈ U_f(Λ)`. -/
theorem rightClassMk_eq_iff (α β : TauCeti.OrderIdeles.FiniteIdeles F Λ) :
    rightClassMk F Λ hΛ α = rightClassMk F Λ hΛ β ↔
      ∃ (b : Bˣ) (u : TauCeti.OrderIdeles.FiniteIdeles F Λ),
        u ∈ TauCeti.OrderIdeles.unitIdeles F Λ ∧
          α = TauCeti.OrderIdeles.principal F Λ hΛ b * β * u := by
  rw [rightClassMk_def, rightClassMk_def, TauCeti.doubleCosetMk_eq_mk_iff_mem,
    DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, u, hu, rfl⟩
    exact ⟨b, u, hu, rfl⟩
  · rintro ⟨b, u, hu, rfl⟩
    exact ⟨_, ⟨b, rfl⟩, u, hu, rfl⟩

/-- **Definite Eichler mass-formula property** on a finite class set `X`: `X` is finite and the sum
of reciprocal projective unit-stabilizer orders `(w x : ℂ)⁻¹` (`w x ≥ 1`) over `[I] ∈ X` equals the
analytic mass `mass : ℂ` (Kirschmer–Voight 2010, §5, equations (5.1)–(5.2)). -/
def HasRightClassMassFormula (X : Type*) (w : X → ℕ) (mass : ℂ) : Prop :=
  Finite X ∧ (∀ x : X, 1 ≤ w x) ∧ ∑' x : X, ((w x : ℂ))⁻¹ = mass

theorem hasRightClassMassFormula_def (X : Type*) (w : X → ℕ) (mass : ℂ) :
    HasRightClassMassFormula X w mass =
      (Finite X ∧ (∀ x : X, 1 ≤ w x) ∧ ∑' x : X, ((w x : ℂ))⁻¹ = mass) := rfl

theorem hasRightClassMassFormula_iff (X : Type*) (w : X → ℕ) (mass : ℂ) :
    HasRightClassMassFormula X w mass ↔
      Finite X ∧ (∀ x : X, 1 ≤ w x) ∧ ∑' x : X, ((w x : ℂ))⁻¹ = mass := Iff.rfl

/-- When all projective unit stabilizers are trivial (`∀ x, w x = 1`), the definite Eichler mass
formula `HasRightClassMassFormula X w (m : ℂ)` yields the exact unweighted class number
`Nat.card X = m`. -/
theorem natCard_rightClassSet_eq_of_massFormula {X : Type*} {w : X → ℕ} {m : ℕ}
    (hmass : HasRightClassMassFormula X w (m : ℂ)) (hw : ∀ x : X, w x = 1) :
    Nat.card X = m := by
  rcases hmass with ⟨hfin, _, hsum⟩
  cases nonempty_fintype X
  rw [tsum_fintype] at hsum
  simp only [hw, Nat.cast_one, inv_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hsum
  rw [Nat.card_eq_fintype_card]
  exact Nat.cast_injective (R := ℂ) hsum

/-- When all projective unit stabilizers are trivial and the total mass is `1`, `X` has exactly one
element (`Subsingleton X`). -/
theorem subsingleton_rightClassSet_of_mass_one {X : Type*} {w : X → ℕ}
    (hmass : HasRightClassMassFormula X w 1) (hw : ∀ x : X, w x = 1) :
    Subsingleton X := by
  have hcard : Nat.card X = 1 := by
    simpa using natCard_rightClassSet_eq_of_massFormula (m := 1) (by simpa using hmass) hw
  have hfin : Finite X := hmass.1
  exact Finite.card_le_one_iff_subsingleton.mp (by omega)

/-- **Adelic principalization from mass `1`**: if `RightClassSet F Λ hΛ` satisfies
`HasRightClassMassFormula` with total mass `1` and trivial projective unit stabilizers `w x = 1`,
then every finite idele `α ∈ J_f(Λ)` factors as `principal b * u` with `b ∈ Bˣ` and
`u ∈ U_f(Λ)` (`\widehat{D}ˣ = Dˣ \mathcal{U}_0`). -/
theorem exists_principal_mul_unitIdeles_of_mass_one
    {w : RightClassSet F Λ hΛ → ℕ}
    (hmass : HasRightClassMassFormula (RightClassSet F Λ hΛ) w 1)
    (hw : ∀ x, w x = 1)
    (α : TauCeti.OrderIdeles.FiniteIdeles F Λ) :
    ∃ (b : Bˣ) (u : TauCeti.OrderIdeles.FiniteIdeles F Λ),
      u ∈ TauCeti.OrderIdeles.unitIdeles F Λ ∧
        α = TauCeti.OrderIdeles.principal F Λ hΛ b * u := by
  have hsub : Subsingleton (RightClassSet F Λ hΛ) :=
    subsingleton_rightClassSet_of_mass_one hmass hw
  have heq : rightClassMk F Λ hΛ α = rightClassMk F Λ hΛ 1 := Subsingleton.elim _ _
  rcases (rightClassMk_eq_iff F Λ hΛ α 1).mp heq with ⟨b, u, hu, hα⟩
  exact ⟨b, u, hu, by simpa using hα⟩

/-- **Sharpness witness (necessity of trivial projective unit stabilizers)**: on `X = Fin 2`
(`Nat.card (Fin 2) = 2`), assigning stabilizer order `w x = 2` to both classes satisfies
`HasRightClassMassFormula (Fin 2) (fun _ ↦ 2) 1` (`1/2 + 1/2 = 1`) while `Nat.card (Fin 2) ≠ 1`. -/
theorem mass_one_with_weight_two_on_finTwo :
    HasRightClassMassFormula (Fin 2) (fun _ ↦ 2) 1 ∧ Nat.card (Fin 2) = 2 := by
  refine ⟨⟨inferInstance, fun _ ↦ Nat.le_succ 1, ?_⟩, by simp⟩
  rw [tsum_fintype, Fin.sum_univ_two]
  norm_num

end RightClassSet

end ModularForm
