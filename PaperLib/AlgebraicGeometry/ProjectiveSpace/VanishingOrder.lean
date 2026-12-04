/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.DecomposableArrangements.Flats
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Vanishing Order of Homogeneous Polynomials Along Projective Linear Subspaces

For a field $K$ and a finite coordinate index type $\sigma$, this module develops dual linear forms,
homogeneous subspace vanishing ideals, ideal-adic vanishing orders of multivariate polynomials
$f \in K[X_\sigma]$ along linear subspaces $W \le K^\sigma$ and at projective points
$p \in \mathbb{P}(K^\sigma)$, valuation laws, ambient Taylor characterizations, and the
characteristic-zero partial-derivative criterion.

## Main declarations

- `MvPolynomial.linearFormOfDual`, `MvPolynomial.subspaceVanishingIdeal`: dual linear forms and
  homogeneous subspace vanishing ideals, with descriptions for `⊤`, `⊥`, kernels/hyperplanes,
  lines, and infinite-field zero loci
  (`MvPolynomial.mem_subspaceVanishingIdeal_iff_forall_eval_eq_zero`).
- `MvPolynomial.vanishingOrderSubspace`, `MvPolynomial.projOrderAt`: ideal-adic vanishing order
  along $W \le K^\sigma$ and at $p \in \mathbb{P}(K^\sigma)$, valuation laws, ambient Taylor
  bridge (`MvPolynomial.projOrderAt_mk_eq_orderAt`, `MvPolynomial.projOrderAt_eq_orderAt_rep`),
  and partial-derivative criterion (`MvPolynomial.le_projOrderAt_iff_eval_foldl_pderiv`).
-/

public section

namespace MvPolynomial

open scoped LinearAlgebra.Projectivization
open PaperLib.Projectivization (hyperplane hyperplane_mk)

section LinearFormsAndIdeals

variable {K σ τ : Type*} [Field K]

/-- The homogeneous linear form in `MvPolynomial σ K` representing `φ : Module.Dual K (σ → K)`
via `∑ i, C (φ (Pi.single i 1)) * X i`. -/
noncomputable def linearFormOfDual [Fintype σ] (φ : Module.Dual K (σ → K)) :
    MvPolynomial σ K := by
  classical exact ∑ i, C (φ (Pi.single i 1)) * X i

/-- Explicit coordinate-sum formula for `MvPolynomial.linearFormOfDual`. -/
theorem linearFormOfDual_def [Fintype σ] [DecidableEq σ] (φ : Module.Dual K (σ → K)) :
    linearFormOfDual φ = ∑ i, C (φ (Pi.single i 1)) * X i := by
  rw [linearFormOfDual]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 3; ext j; simp [Pi.single_apply]

@[simp]
theorem eval_linearFormOfDual [Fintype σ] (φ : Module.Dual K (σ → K)) (v : σ → K) :
    eval v (linearFormOfDual φ) = φ v := by
  classical
  have hv : v = ∑ i, v i • Pi.single i 1 := by ext i; simp [Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  rw [linearFormOfDual_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Every dual linear form `linearFormOfDual φ` is homogeneous of degree `1`. -/
theorem isHomogeneous_linearFormOfDual [Fintype σ] (φ : Module.Dual K (σ → K)) :
    (linearFormOfDual φ).IsHomogeneous 1 := by
  classical
  rw [linearFormOfDual_def]
  exact IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X _ i

@[simp]
theorem linearFormOfDual_zero [Fintype σ] :
    linearFormOfDual (0 : Module.Dual K (σ → K)) = 0 := by
  classical simp [linearFormOfDual_def]

theorem linearFormOfDual_add [Fintype σ] (φ ψ : Module.Dual K (σ → K)) :
    linearFormOfDual (φ + ψ) = linearFormOfDual φ + linearFormOfDual ψ := by
  classical simp [linearFormOfDual_def, add_mul, Finset.sum_add_distrib]

theorem linearFormOfDual_smul [Fintype σ] (c : K) (φ : Module.Dual K (σ → K)) :
    linearFormOfDual (c • φ) = C c * linearFormOfDual φ := by
  classical simp [linearFormOfDual_def, Finset.mul_sum, mul_assoc]

private theorem linearFormOfDual_proj [Fintype σ] (i : σ) :
    linearFormOfDual (LinearMap.proj i : Module.Dual K (σ → K)) = X i := by
  classical
  rw [linearFormOfDual_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
  · simp

/-- The map `linearFormOfDual` from dual functionals to multivariate polynomials is injective. -/
theorem linearFormOfDual_injective [Fintype σ] :
    Function.Injective (linearFormOfDual (K := K) (σ := σ)) := fun _ _ h ↦
  LinearMap.ext fun v ↦ by simpa using congrArg (eval v) h

@[simp]
theorem linearFormOfDual_eq_zero_iff [Fintype σ] {φ : Module.Dual K (σ → K)} :
    linearFormOfDual φ = 0 ↔ φ = 0 :=
  ⟨fun h ↦ linearFormOfDual_injective (h.trans linearFormOfDual_zero.symm),
    fun h ↦ h ▸ linearFormOfDual_zero⟩

/-- A nonzero dual functional defines a linear form of total degree `1`. -/
theorem totalDegree_linearFormOfDual [Fintype σ] {φ : Module.Dual K (σ → K)} (hφ : φ ≠ 0) :
    (linearFormOfDual φ).totalDegree = 1 :=
  (isHomogeneous_linearFormOfDual φ).totalDegree (linearFormOfDual_eq_zero_iff.not.mpr hφ)

/-- A nonzero dual functional defines an irreducible linear form in `MvPolynomial σ K`. -/
theorem irreducible_linearFormOfDual [Fintype σ] {φ : Module.Dual K (σ → K)} (hφ : φ ≠ 0) :
    Irreducible (linearFormOfDual φ) := by
  have h0 : linearFormOfDual φ ≠ 0 := linearFormOfDual_eq_zero_iff.not.mpr hφ
  have hdeg : (linearFormOfDual φ).totalDegree = 1 := totalDegree_linearFormOfDual hφ
  refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨q, hq⟩ := hu.exists_right_inv
    have := congrArg totalDegree hq
    rw [totalDegree_mul_of_isDomain h0 (right_ne_zero_of_mul_eq_one hq), hdeg,
      totalDegree_one] at this; omega
  · have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact h0 hab
    have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact h0 hab
    have hsum := congrArg totalDegree hab
    rw [hdeg, totalDegree_mul_of_isDomain ha0 hb0] at hsum
    rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with ha | hb
    · have haC := totalDegree_eq_zero_iff_eq_C.mp ha
      exact Or.inl <| haC ▸ (Ne.isUnit fun hc ↦ ha0 (by rw [haC, hc, C_0])).map C
    · have hbC := totalDegree_eq_zero_iff_eq_C.mp hb
      exact Or.inr <| hbC ▸ (Ne.isUnit fun hc ↦ hb0 (by rw [hbC, hc, C_0])).map C

/-- The homogeneous vanishing ideal of a linear subspace `W ≤ σ → K`, generated by all linear
forms `linearFormOfDual φ` whose functionals `φ` vanish identically on `W`. -/
noncomputable def subspaceVanishingIdeal [Fintype σ] (W : Submodule K (σ → K)) :
    Ideal (MvPolynomial σ K) :=
  Ideal.span {linearFormOfDual φ | (φ : Module.Dual K (σ → K)) (_ : ∀ w ∈ W, φ w = 0)}

/-- Definitional unfolding of `MvPolynomial.subspaceVanishingIdeal`. -/
theorem subspaceVanishingIdeal_def [Fintype σ] (W : Submodule K (σ → K)) :
    subspaceVanishingIdeal W =
      Ideal.span {linearFormOfDual φ | (φ : Module.Dual K (σ → K)) (_ : ∀ w ∈ W, φ w = 0)} :=
  by rfl

/-- Every linear form vanishing on `W` belongs to `subspaceVanishingIdeal W`. -/
theorem linearFormOfDual_mem_subspaceVanishingIdeal [Fintype σ] {W : Submodule K (σ → K)}
    {φ : Module.Dual K (σ → K)} (hφ : ∀ w ∈ W, φ w = 0) :
    linearFormOfDual φ ∈ subspaceVanishingIdeal W :=
  Ideal.subset_span ⟨φ, hφ, rfl⟩

@[simp]
theorem subspaceVanishingIdeal_top [Fintype σ] :
    subspaceVanishingIdeal (⊤ : Submodule K (σ → K)) = ⊥ := by
  rw [subspaceVanishingIdeal_def, Ideal.span_eq_bot]
  rintro _ ⟨φ, hφ, rfl⟩; simp [show φ = 0 from LinearMap.ext fun v ↦ hφ v trivial]

@[simp]
theorem subspaceVanishingIdeal_bot [Fintype σ] :
    subspaceVanishingIdeal (⊥ : Submodule K (σ → K)) = idealOfVars σ K := by
  classical
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦
    linearFormOfDual_proj (K := K) i ▸ linearFormOfDual_mem_subspaceVanishingIdeal (by simp)))
  rintro _ ⟨φ, -, rfl⟩; rw [linearFormOfDual_def]
  exact Ideal.sum_mem _ fun i _ ↦
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

/-- Inclusion of linear subspaces reverses inclusion of their homogeneous vanishing ideals. -/
theorem subspaceVanishingIdeal_anti [Fintype σ] {W₁ W₂ : Submodule K (σ → K)} (h : W₁ ≤ W₂) :
    subspaceVanishingIdeal W₂ ≤ subspaceVanishingIdeal W₁ :=
  Ideal.span_mono fun _ ⟨φ, hφ, hp⟩ ↦ ⟨φ, fun w hw ↦ hφ w (h hw), hp⟩

/-- Every polynomial in `subspaceVanishingIdeal W` vanishes at every point of `W`. -/
theorem eval_eq_zero_of_mem_subspaceVanishingIdeal [Fintype σ] {W : Submodule K (σ → K)}
    {f : MvPolynomial σ K} (hf : f ∈ subspaceVanishingIdeal W) {v : σ → K} (hv : v ∈ W) :
    eval v f = 0 := by
  change f ∈ RingHom.ker (eval v); refine Ideal.span_le.mpr ?_ hf
  rintro _ ⟨φ, hφ, rfl⟩; simp [RingHom.mem_ker, hφ v hv]

/-- The vanishing ideal of `LinearMap.ker φ` is generated by `linearFormOfDual φ`. -/
theorem subspaceVanishingIdeal_ker [Fintype σ] (φ : Module.Dual K (σ → K)) :
    subspaceVanishingIdeal (LinearMap.ker φ) = Ideal.span {linearFormOfDual φ} := by
  refine le_antisymm (Ideal.span_le.mpr ?_)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (linearFormOfDual_mem_subspaceVanishingIdeal fun _ h ↦ h)))
  rintro _ ⟨ψ, hψ, rfl⟩
  have hmem : ψ ∈ LinearMap.range φ.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]; exact hψ
  obtain ⟨α, rfl⟩ := hmem
  have hψ' : φ.dualMap α = α 1 • φ := LinearMap.ext fun v ↦ by
    have h := α.map_smul (φ v) 1; simp only [smul_eq_mul, mul_one] at h
    rw [LinearMap.dualMap_apply, LinearMap.smul_apply, smul_eq_mul, h, mul_comm]
  rw [hψ', linearFormOfDual_smul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

@[simp]
theorem subspaceVanishingIdeal_hyperplane [Fintype σ] (H : ℙ K (Module.Dual K (σ → K))) :
    subspaceVanishingIdeal (hyperplane H) = Ideal.span {linearFormOfDual H.rep} := by
  have hH : hyperplane H = LinearMap.ker H.rep := by
    conv_lhs => rw [← H.mk_rep]; exact hyperplane_mk H.rep_ne_zero
  rw [hH, subspaceVanishingIdeal_ker]

/-- For `v ≠ 0`, `subspaceVanishingIdeal (K ∙ v)` is generated by the linear forms
`C (v j) * X i - C (v i) * X j`. -/
theorem subspaceVanishingIdeal_span_singleton [Fintype σ] {v : σ → K} (hv : v ≠ 0) :
    subspaceVanishingIdeal (K ∙ v) =
      Ideal.span {p | ∃ i j : σ, C (v j) * X i - C (v i) * X j = p} := by
  classical
  apply le_antisymm
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
    rw [subspaceVanishingIdeal_def, Ideal.span_le]; rintro _ ⟨φ, hφ, rfl⟩
    have hφv : ∑ i, φ (Pi.single i 1) * v i = 0 := by
      have hv0 := hφ v (Submodule.mem_span_singleton_self v)
      rw [← eval_linearFormOfDual, linearFormOfDual_def, map_sum] at hv0; simpa using hv0
    have hmul : C (v j₀) * linearFormOfDual φ =
        ∑ i, C (φ (Pi.single i 1)) * (C (v j₀) * X i - C (v i) * X j₀) := by
      rw [linearFormOfDual_def, Finset.mul_sum, ← sub_zero (∑ i, _), ← zero_mul (X j₀),
        ← C_0, ← hφv, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; ring
    have hmem : C (v j₀) * linearFormOfDual φ ∈
        Ideal.span {p | ∃ i j : σ, C (v j) * X i - C (v i) * X j = p} :=
      hmul ▸ Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, j₀, rfl⟩)
    simpa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hj₀] using Ideal.mul_mem_left _ (C (v j₀)⁻¹) hmem
  · rw [Ideal.span_le]; rintro _ ⟨i, j, rfl⟩
    let φ : Module.Dual K (σ → K) := v j • LinearMap.proj i + (-v i) • LinearMap.proj j
    have hφ : ∀ w ∈ (K ∙ v), φ w = 0 := fun w hw ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      simp only [φ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        Pi.smul_apply, smul_eq_mul]; ring
    have hform : linearFormOfDual φ = C (v j) * X i - C (v i) * X j := by
      rw [linearFormOfDual_add, linearFormOfDual_smul, linearFormOfDual_smul,
        linearFormOfDual_proj, linearFormOfDual_proj, map_neg, neg_mul, ← sub_eq_add_neg]
    exact hform ▸ linearFormOfDual_mem_subspaceVanishingIdeal hφ

/-! ### Private coordinate-pullback and adapted-basis infrastructure -/

private noncomputable def pullbackAlgHom [Fintype τ] (L : (τ → K) →ₗ[K] (σ → K)) :
    MvPolynomial σ K →ₐ[K] MvPolynomial τ K :=
  aeval fun i ↦ linearFormOfDual ((LinearMap.proj i).comp L)

private theorem pullbackAlgHom_X [Fintype τ] (L : (τ → K) →ₗ[K] (σ → K)) (i : σ) :
    pullbackAlgHom L (X i) = linearFormOfDual ((LinearMap.proj i).comp L) := aeval_X _ i

private theorem eval_pullbackAlgHom [Fintype τ] (L : (τ → K) →ₗ[K] (σ → K))
    (c : τ → K) (f : MvPolynomial σ K) : eval c (pullbackAlgHom L f) = eval (L c) f := by
  simp only [← aeval_eq_eval, ← AlgHom.comp_apply]
  exact AlgHom.congr_fun (algHom_ext fun i ↦ by simp [pullbackAlgHom_X]) f

private theorem pullbackAlgHom_linearFormOfDual [Fintype σ] [Fintype τ]
    (L : (τ → K) →ₗ[K] (σ → K)) (φ : Module.Dual K (σ → K)) :
    pullbackAlgHom L (linearFormOfDual φ) = linearFormOfDual (φ.comp L) := by
  classical
  have hlin : (∑ i, φ (Pi.single i 1) • ((LinearMap.proj i).comp L)) = φ.comp L :=
    LinearMap.ext fun c ↦ by
      have hc : L c = ∑ i, L c i • Pi.single i 1 := by ext i; simp [Pi.single_apply]
      conv_rhs => rw [LinearMap.comp_apply, hc, map_sum]
      simp [mul_comm]
  rw [← hlin, linearFormOfDual_def, map_sum]
  have hsum : ∀ s : Finset σ,
      linearFormOfDual (∑ i ∈ s, φ (Pi.single i 1) • ((LinearMap.proj i).comp L)) =
        ∑ i ∈ s, C (φ (Pi.single i 1)) *
          linearFormOfDual ((LinearMap.proj i).comp L) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, linearFormOfDual_add, linearFormOfDual_smul, ih,
        Finset.sum_insert hat]
  rw [hsum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [pullbackAlgHom_X]

private theorem pullbackAlgHom_id [Fintype σ] :
    pullbackAlgHom (LinearMap.id : (σ → K) →ₗ[K] (σ → K)) = AlgHom.id K _ :=
  algHom_ext fun i ↦ by rw [pullbackAlgHom_X, LinearMap.comp_id, linearFormOfDual_proj]; rfl

private theorem pullbackAlgHom_comp {υ : Type*} [Fintype τ] [Fintype υ]
    (L₁ : (τ → K) →ₗ[K] (σ → K)) (L₂ : (υ → K) →ₗ[K] (τ → K)) :
    pullbackAlgHom (L₁.comp L₂) = (pullbackAlgHom L₂).comp (pullbackAlgHom L₁) :=
  algHom_ext fun i ↦ by
    simp only [AlgHom.comp_apply, pullbackAlgHom_X, pullbackAlgHom_linearFormOfDual,
      LinearMap.comp_assoc]

private noncomputable def pullbackAlgEquiv [Fintype σ] [Fintype τ]
    (e : (τ → K) ≃ₗ[K] (σ → K)) : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K :=
  AlgEquiv.ofAlgHom (pullbackAlgHom e.toLinearMap) (pullbackAlgHom e.symm.toLinearMap)
    (by rw [← pullbackAlgHom_comp, e.symm_comp, pullbackAlgHom_id])
    (by rw [← pullbackAlgHom_comp, e.comp_symm, pullbackAlgHom_id])

private theorem pullbackAlgEquiv_apply [Fintype σ] [Fintype τ]
    (e : (τ → K) ≃ₗ[K] (σ → K)) (f : MvPolynomial σ K) :
    pullbackAlgEquiv e f = pullbackAlgHom e.toLinearMap f := by rfl

private theorem isHomogeneous_pullbackAlgHom [Fintype τ] (L : (τ → K) →ₗ[K] (σ → K))
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) :
    (pullbackAlgHom L f).IsHomogeneous d := by
  rw [pullbackAlgHom, ← one_mul d]; exact hf.aeval _ fun i ↦ isHomogeneous_linearFormOfDual _

private theorem map_pullbackAlgEquiv_subspaceVanishingIdeal [Fintype σ] [Fintype τ]
    (e : (τ → K) ≃ₗ[K] (σ → K)) (W : Submodule K (σ → K)) :
    (subspaceVanishingIdeal W).map (pullbackAlgEquiv e).toRingHom =
      subspaceVanishingIdeal (W.comap e.toLinearMap) := by
  rw [subspaceVanishingIdeal_def, subspaceVanishingIdeal_def, Ideal.map_span]
  congr 1; ext p; constructor
  · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
    exact ⟨φ.comp e.toLinearMap, fun c hc ↦ hφ (e c) hc,
      (pullbackAlgHom_linearFormOfDual e.toLinearMap φ).symm⟩
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨linearFormOfDual (ψ.comp e.symm.toLinearMap),
      ⟨ψ.comp e.symm.toLinearMap, fun w hw ↦ hψ (e.symm w) (by simpa using hw), rfl⟩, ?_⟩
    change pullbackAlgHom e.toLinearMap _ = _
    rw [pullbackAlgHom_linearFormOfDual, LinearMap.comp_assoc, e.symm_comp, LinearMap.comp_id]

private theorem mem_map_ringEquiv_iff {R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    (e : R₁ ≃+* R₂) (I : Ideal R₁) (x : R₁) : e x ∈ I.map e.toRingHom ↔ x ∈ I := by
  change x ∈ Ideal.comap e.toRingHom (Ideal.map e.toRingHom I) ↔ x ∈ I
  rw [I.comap_map_of_bijective e.toRingHom e.bijective]

private theorem mem_pow_subspaceVanishingIdeal_pullbackAlgEquiv_iff [Fintype σ] [Fintype τ]
    (e : (τ → K) ≃ₗ[K] (σ → K)) (W : Submodule K (σ → K)) (f : MvPolynomial σ K) (k : ℕ) :
    pullbackAlgEquiv e f ∈ subspaceVanishingIdeal (W.comap e.toLinearMap) ^ k ↔
      f ∈ subspaceVanishingIdeal W ^ k := by
  rw [← map_pullbackAlgEquiv_subspaceVanishingIdeal, ← Ideal.map_pow]
  exact mem_map_ringEquiv_iff (pullbackAlgEquiv e).toRingEquiv _ f

variable (K) in
private def fstSubspace (ι₁ ι₂ : Type*) : Submodule K ((ι₁ ⊕ ι₂) → K) :=
  ⨅ j : ι₂, LinearMap.ker (LinearMap.proj (R := K) (Sum.inr j))

private theorem mem_fstSubspace_iff {ι₁ ι₂ : Type*} {c : (ι₁ ⊕ ι₂) → K} :
    c ∈ fstSubspace K ι₁ ι₂ ↔ ∀ j : ι₂, c (Sum.inr j) = 0 := by
  simp [fstSubspace, Submodule.mem_iInf]

private theorem subspaceVanishingIdeal_fst {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] :
    subspaceVanishingIdeal (fstSubspace K ι₁ ι₂) =
      Ideal.span (Set.range fun j : ι₂ ↦ (X (Sum.inr j) : MvPolynomial (ι₁ ⊕ ι₂) K)) := by
  classical
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j ↦
    linearFormOfDual_proj (K := K) (Sum.inr j : ι₁ ⊕ ι₂) ▸
      linearFormOfDual_mem_subspaceVanishingIdeal fun _ hc ↦ mem_fstSubspace_iff.mp hc j))
  rintro _ ⟨φ, hφ, rfl⟩; rw [linearFormOfDual_def, Fintype.sum_sum_type]
  have hinl : ∑ i : ι₁, C (φ (Pi.single (Sum.inl i : ι₁ ⊕ ι₂) 1)) *
      X (Sum.inl i : ι₁ ⊕ ι₂) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [hφ _ (mem_fstSubspace_iff.mpr fun j ↦ by simp), C_0, zero_mul]
  rw [hinl, zero_add]
  exact Ideal.sum_mem _ fun j _ ↦
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))

private noncomputable def splitAlgEquiv (ι₁ ι₂ : Type*) :
    MvPolynomial (ι₁ ⊕ ι₂) K ≃ₐ[K] MvPolynomial ι₂ (MvPolynomial ι₁ K) :=
  (renameEquiv K (Equiv.sumComm ι₁ ι₂)).trans (sumAlgEquiv K ι₂ ι₁)

private theorem splitAlgEquiv_C {ι₁ ι₂ : Type*} (a : K) :
    splitAlgEquiv (K := K) ι₁ ι₂ (C a) = C (C a) := by simp [splitAlgEquiv]

private theorem splitAlgEquiv_X_inl {ι₁ ι₂ : Type*} (i : ι₁) :
    splitAlgEquiv (K := K) ι₁ ι₂ (X (Sum.inl i)) = C (X i) := by simp [splitAlgEquiv]

private theorem splitAlgEquiv_X_inr {ι₁ ι₂ : Type*} (j : ι₂) :
    splitAlgEquiv (K := K) ι₁ ι₂ (X (Sum.inr j)) = X j := by simp [splitAlgEquiv]

private theorem splitAlgEquiv_rename_inl {ι₁ ι₂ : Type*} (q : MvPolynomial ι₁ K) :
    splitAlgEquiv (K := K) ι₁ ι₂ (rename Sum.inl q) = C q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [splitAlgEquiv_C]
  | add q₁ q₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X q i hq => simp [hq, splitAlgEquiv_X_inl]

private theorem splitAlgEquiv_rename_mul_prod {ι₁ ι₂ : Type*}
    (q : MvPolynomial ι₁ K) (α' : ι₂ →₀ ℕ) :
    splitAlgEquiv (K := K) ι₁ ι₂
      (rename Sum.inl q *
        (α'.prod fun j k ↦ (X (Sum.inr j) : MvPolynomial (ι₁ ⊕ ι₂) K) ^ k)) =
      monomial α' q := by
  rw [map_mul, splitAlgEquiv_rename_inl, Finsupp.prod, map_prod]
  simp only [map_pow, splitAlgEquiv_X_inr]
  have hα' : (∏ x ∈ α'.support, (X x : MvPolynomial ι₂ (MvPolynomial ι₁ K)) ^ α' x) =
      monomial α' 1 := by simp [monomial_eq]
  rw [hα', C_mul_monomial, mul_one]

private theorem monomial_sumElim_eq {ι₁ ι₂ : Type*} (u' : ι₁ →₀ ℕ) (α' : ι₂ →₀ ℕ) (a : K) :
    monomial (Finsupp.sumElim u' α') a =
      rename Sum.inl (monomial u' a) *
        (α'.prod fun j k ↦ (X (Sum.inr j) : MvPolynomial (ι₁ ⊕ ι₂) K) ^ k) := by
  classical
  rw [monomial_eq, monomial_eq, map_mul, rename_C, mul_assoc]; congr 1
  have hsupp : (u'.sumElim α').support =
      u'.support.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        α'.support.map ⟨Sum.inr, Sum.inr_injective⟩ := by ext x; cases x <;> simp
  rw [Finsupp.prod, hsupp, Finset.prod_union (by simp [Finset.disjoint_left]),
    Finset.prod_map, Finset.prod_map, Finsupp.prod, Finsupp.prod, map_prod]; simp

private theorem coeff_coeff_splitAlgEquiv {ι₁ ι₂ : Type*}
    (p : MvPolynomial (ι₁ ⊕ ι₂) K) (u : ι₁ →₀ ℕ) (α : ι₂ →₀ ℕ) :
    ((splitAlgEquiv (K := K) ι₁ ι₂ p).coeff α).coeff u = p.coeff (Finsupp.sumElim u α) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | monomial s a =>
    obtain ⟨u', α', rfl⟩ : ∃ u' α', Finsupp.sumElim u' α' = s :=
      ⟨s.comapDomain Sum.inl Sum.inl_injective.injOn,
        s.comapDomain Sum.inr Sum.inr_injective.injOn, by ext x; cases x <;> simp⟩
    have hmon : splitAlgEquiv (K := K) ι₁ ι₂ (monomial (Finsupp.sumElim u' α') a) =
        monomial α' (monomial u' a) := by rw [monomial_sumElim_eq, splitAlgEquiv_rename_mul_prod]
    have hinj : Finsupp.sumElim u' α' = Finsupp.sumElim u α ↔ u' = u ∧ α' = α :=
      ⟨fun h ↦ ⟨Finsupp.ext fun i ↦ by simpa using DFunLike.congr_fun h (Sum.inl i),
        Finsupp.ext fun j ↦ by simpa using DFunLike.congr_fun h (Sum.inr j)⟩,
        fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
    rw [hmon, coeff_monomial]; split_ifs with h1
    · subst h1; simp [coeff_monomial, hinj]
    · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_monomial]
      split_ifs with h2
      · exact absurd (hinj.mp h2).2 h1
      · rfl

private theorem mem_pow_span_X_inr_iff_orderAt {ι₁ ι₂ : Type*}
    (p : MvPolynomial (ι₁ ⊕ ι₂) K) (k : ℕ) :
    p ∈ Ideal.span (Set.range fun j : ι₂ ↦ (X (Sum.inr j) : MvPolynomial (ι₁ ⊕ ι₂) K)) ^ k ↔
      (k : ℕ∞) ≤ (splitAlgEquiv (K := K) ι₁ ι₂ p).orderAt 0 := by
  have hspan :
      (Ideal.span (Set.range fun j : ι₂ ↦ (X (Sum.inr j) : MvPolynomial (ι₁ ⊕ ι₂) K))).map
          (splitAlgEquiv (K := K) ι₁ ι₂).toRingHom =
        idealOfVars ι₂ (MvPolynomial ι₁ K) := by
    rw [Ideal.map_span, idealOfVars]; congr 1; ext q; simp [splitAlgEquiv_X_inr]
  have hmap :
      p ∈ Ideal.span (Set.range fun j : ι₂ ↦ (X (Sum.inr j) : MvPolynomial (ι₁ ⊕ ι₂) K)) ^ k ↔
        splitAlgEquiv (K := K) ι₁ ι₂ p ∈ idealOfVars ι₂ (MvPolynomial ι₁ K) ^ k := by
    rw [← hspan, ← Ideal.map_pow]
    exact (mem_map_ringEquiv_iff (splitAlgEquiv (K := K) ι₁ ι₂).toRingEquiv _ p).symm
  rw [hmap, mem_pow_idealOfVars_iff', le_orderAt_iff, taylor_zero]
  exact forall_congr' fun d ↦ by rw [Nat.cast_lt]

private theorem adaptedLinearEquiv_of_basis {ι₁ : Type*} [Finite σ] [Finite ι₁]
    (W : Submodule K (σ → K)) (b₁ : Module.Basis ι₁ K W) :
    ∃ (ι₂ : Type) (_ : Fintype ι₂) (e : ((ι₁ ⊕ ι₂) → K) ≃ₗ[K] (σ → K)),
      (∀ c₁ : ι₁ → K, e (Sum.elim c₁ 0) = (b₁.equivFun.symm c₁ : σ → K)) ∧
        W.comap e.toLinearMap = fstSubspace K ι₁ ι₂ := by
  classical
  let _ := Fintype.ofFinite σ; let _ := Fintype.ofFinite ι₁
  obtain ⟨W', hWW'⟩ := Submodule.exists_isCompl W
  let b₂ := Module.finBasis K W'
  let esum := LinearEquiv.sumArrowLequivProdArrow ι₁ (Fin (Module.finrank K W')) K K
  let eprod : ((ι₁ → K) × (Fin (Module.finrank K W') → K)) ≃ₗ[K] (σ → K) :=
    (b₁.equivFun.symm.prodCongr b₂.equivFun.symm).trans (Submodule.prodEquivOfIsCompl W W' hWW')
  refine ⟨Fin (Module.finrank K W'), inferInstance, esum.trans eprod, fun c₁ ↦ ?_, ?_⟩
  · have hp1 : (esum (Sum.elim c₁ 0)).1 = c₁ := by ext i; simp [esum]
    have hp2 : (esum (Sum.elim c₁ 0)).2 = 0 := by ext j; simp [esum]
    simp [eprod, hp1, hp2]
  · ext c; rw [Submodule.mem_comap, mem_fstSubspace_iff]
    change (b₁.equivFun.symm (esum c).1 : σ → K) + (b₂.equivFun.symm (esum c).2 : σ → K) ∈ W ↔ _
    refine ⟨fun hmem j ↦ ?_, fun hj ↦ ?_⟩
    · have hbot : (b₂.equivFun.symm (esum c).2 : σ → K) ∈ W ⊓ W' :=
        ⟨by simpa using W.sub_mem hmem (b₁.equivFun.symm (esum c).1).2,
          (b₂.equivFun.symm (esum c).2).2⟩
      rw [hWW'.inf_eq_bot, Submodule.mem_bot] at hbot
      exact congrFun (b₂.equivFun.symm.map_eq_zero_iff.mp (Subtype.ext hbot)) j
    · have hz : (esum c).2 = 0 := by ext j; exact hj j
      rw [hz, map_zero, ZeroMemClass.coe_zero, add_zero]
      exact (b₁.equivFun.symm (esum c).1).2

private theorem exists_adaptedLinearEquiv [Finite σ] (W : Submodule K (σ → K)) :
    ∃ (ι₁ ι₂ : Type) (_ : Fintype ι₁) (_ : Fintype ι₂) (e : ((ι₁ ⊕ ι₂) → K) ≃ₗ[K] (σ → K)),
      W.comap e.toLinearMap = fstSubspace K ι₁ ι₂ := by
  let _ := Fintype.ofFinite σ
  obtain ⟨ι₂, _, e, _, he⟩ := adaptedLinearEquiv_of_basis W (Module.finBasis K W)
  exact ⟨Fin (Module.finrank K W), ι₂, inferInstance, ‹_›, e, he⟩

/-- Over an infinite field, a polynomial belongs to `subspaceVanishingIdeal W` if and only if it
vanishes at every point of `W`. -/
theorem mem_subspaceVanishingIdeal_iff_forall_eval_eq_zero [Fintype σ] [Infinite K]
    {W : Submodule K (σ → K)} {f : MvPolynomial σ K} :
    f ∈ subspaceVanishingIdeal W ↔ ∀ v ∈ W, eval v f = 0 := by
  refine ⟨fun hf v hv ↦ eval_eq_zero_of_mem_subspaceVanishingIdeal hf hv, fun h ↦ ?_⟩
  obtain ⟨ι₁, ι₂, _, _, e, he⟩ := exists_adaptedLinearEquiv W
  rw [← pow_one (subspaceVanishingIdeal W),
    ← mem_pow_subspaceVanishingIdeal_pullbackAlgEquiv_iff e,
    he, subspaceVanishingIdeal_fst, mem_pow_span_X_inr_iff_orderAt, Nat.cast_one,
    Order.one_le_iff_pos, orderAt_pos_iff]
  refine MvPolynomial.funext fun c₁ ↦ ?_
  have h0 : eval (Sum.elim c₁ 0) (pullbackAlgEquiv e f) =
      eval c₁ (eval (0 : ι₂ → MvPolynomial ι₁ K)
        (splitAlgEquiv (K := K) ι₁ ι₂ (pullbackAlgEquiv e f))) := by
    induction (pullbackAlgEquiv e f) using MvPolynomial.induction_on with
    | C a => simp [splitAlgEquiv]
    | add p q hp hq => simp [hp, hq]
    | mul_X p s hp => cases s <;> simp [hp, splitAlgEquiv_X_inl, splitAlgEquiv_X_inr]
  have hw : e (Sum.elim c₁ 0) ∈ W := by
    change Sum.elim c₁ 0 ∈ W.comap e.toLinearMap; rw [he, mem_fstSubspace_iff]; simp
  rw [map_zero, ← h0, pullbackAlgEquiv_apply, eval_pullbackAlgHom]; exact h _ hw

end LinearFormsAndIdeals

section VanishingOrder

variable {K σ : Type*} [Field K]

/-- The order of vanishing of `f : MvPolynomial σ K` along a linear subspace
`W : Submodule K (σ → K)`, defined as `sSup {(k : ℕ∞) | ∃ m : ℕ, ↑m = k ∧ f ∈ I(W) ^ m}`. -/
noncomputable def vanishingOrderSubspace [Fintype σ] (W : Submodule K (σ → K))
    (f : MvPolynomial σ K) : ℕ∞ :=
  sSup {(k : ℕ∞) | ∃ m : ℕ, (m : ℕ∞) = k ∧ f ∈ subspaceVanishingIdeal W ^ m}

/-- Definitional unfolding of `MvPolynomial.vanishingOrderSubspace`. -/
theorem vanishingOrderSubspace_def [Fintype σ] (W : Submodule K (σ → K))
    (f : MvPolynomial σ K) :
    vanishingOrderSubspace W f =
      sSup {(k : ℕ∞) | ∃ m : ℕ, (m : ℕ∞) = k ∧ f ∈ subspaceVanishingIdeal W ^ m} := by rfl

/-- The order of vanishing of `f : MvPolynomial σ K` at a projective point `p : ℙ K (σ → K)`. -/
noncomputable def projOrderAt [Fintype σ] (p : ℙ K (σ → K)) (f : MvPolynomial σ K) : ℕ∞ :=
  vanishingOrderSubspace p.submodule f

/-- Definitional unfolding of `MvPolynomial.projOrderAt`. -/
theorem projOrderAt_def [Fintype σ] (p : ℙ K (σ → K)) (f : MvPolynomial σ K) :
    projOrderAt p f = vanishingOrderSubspace p.submodule f := by rfl

private theorem vanishingOrderSubspace_eq_orderAt_split {ι₁ ι₂ : Type*} [Fintype σ]
    [Fintype ι₁] [Fintype ι₂] {W : Submodule K (σ → K)}
    (e : ((ι₁ ⊕ ι₂) → K) ≃ₗ[K] (σ → K)) (he : W.comap e.toLinearMap = fstSubspace K ι₁ ι₂)
    (f : MvPolynomial σ K) :
    vanishingOrderSubspace W f =
      (splitAlgEquiv (K := K) ι₁ ι₂ (pullbackAlgEquiv e f)).orderAt 0 := by
  have hmem (m : ℕ) : f ∈ subspaceVanishingIdeal W ^ m ↔
      (m : ℕ∞) ≤ (splitAlgEquiv (K := K) ι₁ ι₂ (pullbackAlgEquiv e f)).orderAt 0 := by
    rw [← mem_pow_subspaceVanishingIdeal_pullbackAlgEquiv_iff e, he,
      subspaceVanishingIdeal_fst, mem_pow_span_X_inr_iff_orderAt]
  rw [vanishingOrderSubspace_def]
  refine le_antisymm (sSup_le fun _ ⟨m, hmk, hm⟩ ↦ hmk ▸ (hmem m).mp hm) ?_
  set x := (splitAlgEquiv (K := K) ι₁ ι₂ (pullbackAlgEquiv e f)).orderAt 0
  rcases eq_or_ne x ⊤ with hx | hx
  · rw [hx]; by_contra! hlt
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    have hmem_n : ((n + 1 : ℕ) : ℕ∞) ∈
        {(k : ℕ∞) | ∃ m : ℕ, (m : ℕ∞) = k ∧ f ∈ subspaceVanishingIdeal W ^ m} :=
      ⟨n + 1, rfl, (hmem (n + 1)).mpr (hx ▸ le_top)⟩
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ sSup _ := le_sSup hmem_n
    rw [← hn] at hle; exact absurd (Nat.cast_le.mp hle) (by omega)
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hx
    exact hm ▸ le_sSup (⟨m, rfl, (hmem m).mpr (hm ▸ le_rfl)⟩ :
      ((m : ℕ∞) ∈ {(k : ℕ∞) | ∃ m' : ℕ, (m' : ℕ∞) = m ∧ f ∈ subspaceVanishingIdeal W ^ m'}))

/-- `vanishingOrderSubspace W f ≥ k` holds iff `f ∈ subspaceVanishingIdeal W ^ k`. -/
theorem le_vanishingOrderSubspace_iff [Fintype σ] {W : Submodule K (σ → K)}
    {f : MvPolynomial σ K} {k : ℕ} :
    (k : ℕ∞) ≤ vanishingOrderSubspace W f ↔ f ∈ subspaceVanishingIdeal W ^ k := by
  obtain ⟨ι₁, ι₂, _, _, e, he⟩ := exists_adaptedLinearEquiv W
  rw [vanishingOrderSubspace_eq_orderAt_split e he,
    ← mem_pow_subspaceVanishingIdeal_pullbackAlgEquiv_iff e,
    he, subspaceVanishingIdeal_fst, mem_pow_span_X_inr_iff_orderAt]

@[simp]
theorem vanishingOrderSubspace_zero [Fintype σ] (W : Submodule K (σ → K)) :
    vanishingOrderSubspace W 0 = ⊤ := by
  obtain ⟨ι₁, ι₂, _, _, e, he⟩ := exists_adaptedLinearEquiv W
  rw [vanishingOrderSubspace_eq_orderAt_split e he, map_zero, map_zero, orderAt_zero]

/-- Along `⊤`, every nonzero polynomial has vanishing order `0`. -/
theorem vanishingOrderSubspace_top_of_ne_zero [Fintype σ] {f : MvPolynomial σ K}
    (hf : f ≠ 0) : vanishingOrderSubspace (⊤ : Submodule K (σ → K)) f = 0 := by
  rw [← nonpos_iff_eq_zero]; by_contra! hpos
  have h1 : ((1 : ℕ) : ℕ∞) ≤ vanishingOrderSubspace (⊤ : Submodule K (σ → K)) f := by
    simpa using Order.one_le_iff_pos.mpr hpos
  rw [le_vanishingOrderSubspace_iff, subspaceVanishingIdeal_top, pow_one, Ideal.mem_bot] at h1
  exact hf h1

@[simp]
theorem vanishingOrderSubspace_eq_top_iff [Fintype σ] {W : Submodule K (σ → K)}
    {f : MvPolynomial σ K} : vanishingOrderSubspace W f = ⊤ ↔ f = 0 := by
  obtain ⟨ι₁, ι₂, _, _, e, he⟩ := exists_adaptedLinearEquiv W
  rw [vanishingOrderSubspace_eq_orderAt_split e he, orderAt_eq_top_iff]
  exact ⟨fun h ↦ (pullbackAlgEquiv e).injective
    ((splitAlgEquiv (K := K) ι₁ ι₂).injective (by simpa using h)), fun h ↦ by simp [h]⟩

/-- The subspace vanishing order along `W` is at most the Taylor order at any `v ∈ W`. -/
theorem vanishingOrderSubspace_le_orderAt [Fintype σ] {W : Submodule K (σ → K)}
    (f : MvPolynomial σ K) {v : σ → K} (hv : v ∈ W) :
    vanishingOrderSubspace W f ≤ f.orderAt v := by
  rw [vanishingOrderSubspace_def]
  refine sSup_le fun _ ⟨m, hmk, hm⟩ ↦ hmk ▸ ?_
  have hsub : (subspaceVanishingIdeal W).map (taylor v).toRingHom ≤ idealOfVars σ K := by
    rw [subspaceVanishingIdeal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
    rw [← ker_constantCoeff]; change constantCoeff (taylor v (linearFormOfDual φ)) = 0
    rw [constantCoeff_taylor, eval_linearFormOfDual]; exact hφ v hv
  have hm' := Ideal.mem_map_of_mem (taylor v).toRingHom hm
  rw [Ideal.map_pow] at hm'
  exact le_orderAt_iff.mpr fun d hd ↦
    (mem_pow_idealOfVars_iff' m _).mp (Ideal.pow_right_mono hsub m hm') d (Nat.cast_lt.mp hd)

/-- Every nonzero polynomial vanishes along `W` to order at most its total degree. -/
theorem vanishingOrderSubspace_le_totalDegree [Fintype σ] {W : Submodule K (σ → K)}
    {f : MvPolynomial σ K} (hf : f ≠ 0) : vanishingOrderSubspace W f ≤ f.totalDegree :=
  (vanishingOrderSubspace_le_orderAt f W.zero_mem).trans (orderAt_le_totalDegree hf 0)

/-- Inclusion of subspaces reverses vanishing order. -/
theorem vanishingOrderSubspace_anti [Fintype σ] {W₁ W₂ : Submodule K (σ → K)}
    (h : W₁ ≤ W₂) (f : MvPolynomial σ K) :
    vanishingOrderSubspace W₂ f ≤ vanishingOrderSubspace W₁ f :=
  sSup_le fun _ ⟨m, hmk, hm⟩ ↦ hmk ▸ le_vanishingOrderSubspace_iff.mpr
    (Ideal.pow_right_mono (subspaceVanishingIdeal_anti h) m hm)

/-- Vanishing order along a linear subspace is additive on products. -/
theorem vanishingOrderSubspace_mul [Fintype σ] (W : Submodule K (σ → K))
    (f g : MvPolynomial σ K) :
    vanishingOrderSubspace W (f * g) =
      vanishingOrderSubspace W f + vanishingOrderSubspace W g := by
  obtain ⟨ι₁, ι₂, _, _, e, he⟩ := exists_adaptedLinearEquiv W
  simp only [vanishingOrderSubspace_eq_orderAt_split e he, map_mul, orderAt_mul]

/-- Vanishing order along a linear subspace multiplies by `n` under `n`-th powers. -/
theorem vanishingOrderSubspace_pow [Fintype σ] (W : Submodule K (σ → K))
    (f : MvPolynomial σ K) (n : ℕ) :
    vanishingOrderSubspace W (f ^ n) = n • vanishingOrderSubspace W f := by
  obtain ⟨ι₁, ι₂, _, _, e, he⟩ := exists_adaptedLinearEquiv W
  simp only [vanishingOrderSubspace_eq_orderAt_split e he, map_pow, orderAt_pow]

/-- Vanishing order along a linear subspace turns finite products into sums. -/
theorem vanishingOrderSubspace_prod [Fintype σ] {ι : Type*} (W : Submodule K (σ → K))
    (s : Finset ι) (f : ι → MvPolynomial σ K) :
    vanishingOrderSubspace W (∏ i ∈ s, f i) = ∑ i ∈ s, vanishingOrderSubspace W (f i) := by
  obtain ⟨ι₁, ι₂, _, _, e, he⟩ := exists_adaptedLinearEquiv W
  simp only [vanishingOrderSubspace_eq_orderAt_split e he, map_prod, orderAt_prod]

/-- Ultrametric subadditivity of subspace vanishing order on sums. -/
theorem min_le_vanishingOrderSubspace_add [Fintype σ] (W : Submodule K (σ → K))
    (f g : MvPolynomial σ K) :
    min (vanishingOrderSubspace W f) (vanishingOrderSubspace W g) ≤
      vanishingOrderSubspace W (f + g) := by
  obtain ⟨ι₁, ι₂, _, _, e, he⟩ := exists_adaptedLinearEquiv W
  simp only [vanishingOrderSubspace_eq_orderAt_split e he, map_add, min_orderAt_le_orderAt_add]

/-- Divisibility by `linearFormOfDual φ ^ m` characterizes order `≥ m` along `LinearMap.ker φ`. -/
theorem pow_linearFormOfDual_dvd_iff_le_vanishingOrder_ker [Fintype σ]
    (φ : Module.Dual K (σ → K)) (f : MvPolynomial σ K) (m : ℕ) :
    linearFormOfDual φ ^ m ∣ f ↔ (m : ℕ∞) ≤ vanishingOrderSubspace (LinearMap.ker φ) f := by
  rw [le_vanishingOrderSubspace_iff, subspaceVanishingIdeal_ker, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

/-- Divisibility by `linearFormOfDual H.rep ^ m` characterizes order `≥ m` along
`hyperplane H`. -/
theorem pow_linearFormOfDual_dvd_iff_le_vanishingOrder_hyperplane [Fintype σ]
    (H : ℙ K (Module.Dual K (σ → K))) (f : MvPolynomial σ K) (m : ℕ) :
    linearFormOfDual H.rep ^ m ∣ f ↔ (m : ℕ∞) ≤ vanishingOrderSubspace (hyperplane H) f := by
  rw [le_vanishingOrderSubspace_iff, subspaceVanishingIdeal_hyperplane,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]

@[simp]
theorem projOrderAt_zero [Fintype σ] (p : ℙ K (σ → K)) : projOrderAt p 0 = ⊤ :=
  vanishingOrderSubspace_zero p.submodule

@[simp]
theorem projOrderAt_eq_top_iff [Fintype σ] {p : ℙ K (σ → K)} {f : MvPolynomial σ K} :
    projOrderAt p f = ⊤ ↔ f = 0 := vanishingOrderSubspace_eq_top_iff

theorem projOrderAt_mul [Fintype σ] (p : ℙ K (σ → K)) (f g : MvPolynomial σ K) :
    projOrderAt p (f * g) = projOrderAt p f + projOrderAt p g :=
  vanishingOrderSubspace_mul p.submodule f g

theorem projOrderAt_pow [Fintype σ] (p : ℙ K (σ → K)) (f : MvPolynomial σ K) (n : ℕ) :
    projOrderAt p (f ^ n) = n • projOrderAt p f := vanishingOrderSubspace_pow p.submodule f n

theorem projOrderAt_prod [Fintype σ] {ι : Type*} (p : ℙ K (σ → K)) (s : Finset ι)
    (f : ι → MvPolynomial σ K) :
    projOrderAt p (∏ i ∈ s, f i) = ∑ i ∈ s, projOrderAt p (f i) :=
  vanishingOrderSubspace_prod p.submodule s f

theorem min_le_projOrderAt_add [Fintype σ] (p : ℙ K (σ → K)) (f g : MvPolynomial σ K) :
    min (projOrderAt p f) (projOrderAt p g) ≤ projOrderAt p (f + g) :=
  min_le_vanishingOrderSubspace_add p.submodule f g

/-- For `p.rep ∈ W`, `vanishingOrderSubspace W f ≤ projOrderAt p f`. -/
theorem vanishingOrderSubspace_le_projOrderAt [Fintype σ] {W : Submodule K (σ → K)}
    {p : ℙ K (σ → K)} (hp : p.rep ∈ W) (f : MvPolynomial σ K) :
    vanishingOrderSubspace W f ≤ projOrderAt p f :=
  vanishingOrderSubspace_anti
    (p.submodule_eq ▸ (Submodule.span_singleton_le_iff_mem _ _).mpr hp) f

/-! ### Exact bridge to `MvPolynomial.orderAt` on homogeneous polynomials -/

private theorem orderAt_le_pullbackAlgHom {τ : Type*} [Fintype τ]
    (L : (τ → K) →ₗ[K] (σ → K)) (x : τ → K) (p : MvPolynomial σ K) :
    p.orderAt (L x) ≤ (pullbackAlgHom L p).orderAt x := by
  have hcenter : (fun i ↦ eval x (linearFormOfDual ((LinearMap.proj i).comp L))) = L x := by
    ext i; simp
  have h := orderAt_le_orderAt_aeval (fun i ↦ linearFormOfDual ((LinearMap.proj i).comp L)) x p
  rwa [hcenter] at h

private theorem orderAt_pullbackAlgEquiv {τ : Type*} [Fintype σ] [Fintype τ]
    (e : (τ → K) ≃ₗ[K] (σ → K)) (c : τ → K) (f : MvPolynomial σ K) :
    (pullbackAlgEquiv e f).orderAt c = f.orderAt (e c) := by
  refine le_antisymm ?_ (orderAt_le_pullbackAlgHom e.toLinearMap c f)
  have h := orderAt_le_pullbackAlgHom e.symm.toLinearMap (e c) (pullbackAlgEquiv e f)
  have hsymm : pullbackAlgHom e.symm.toLinearMap (pullbackAlgEquiv e f) = f :=
    (pullbackAlgEquiv e).symm_apply_apply f
  simpa [hsymm] using h

/-- For a homogeneous polynomial `f`, `projOrderAt (mk K v hv) f` equals `f.orderAt v`. -/
theorem projOrderAt_mk_eq_orderAt [Fintype σ] {f : MvPolynomial σ K} {d : ℕ}
    (hf : f.IsHomogeneous d) {v : σ → K} (hv : v ≠ 0) :
    projOrderAt (Projectivization.mk K v hv) f = f.orderAt v := by
  classical
  rw [projOrderAt_def, Projectivization.submodule_mk]
  refine le_antisymm
    (vanishingOrderSubspace_le_orderAt f (Submodule.mem_span_singleton_self v)) ?_
  have hli : LinearIndependent K (fun _ : Unit ↦ v) := linearIndependent_unique_iff.mpr hv
  let b₁ : Module.Basis Unit K (K ∙ v) :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ (by simp))
  obtain ⟨ι₂, _, e, he_inl, he⟩ := adaptedLinearEquiv_of_basis (K ∙ v) b₁
  let e₀ : (Unit ⊕ ι₂) → K := Sum.elim (fun _ ↦ 1) 0
  have he₀ : e e₀ = v := by
    rw [he_inl, b₁.equivFun_symm_apply]; simp [b₁, Module.Basis.span_apply]
  rw [vanishingOrderSubspace_eq_orderAt_split e he, ← he₀, ← orderAt_pullbackAlgEquiv]
  set q := pullbackAlgEquiv e f
  have hq : q.IsHomogeneous d := isHomogeneous_pullbackAlgHom e.toLinearMap hf
  rcases eq_or_ne f 0 with rfl | hf0
  · simp [q]
  have hq0 : q ≠ 0 := fun h0 ↦ hf0 ((pullbackAlgEquiv e).injective (h0.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ :=
    ENat.ne_top_iff_exists.mp ((orderAt_eq_top_iff (p := q) (a := e₀)).not.mpr hq0)
  rw [← hk, ← mem_pow_span_X_inr_iff_orderAt]
  have htay : taylor e₀ q ∈ idealOfVars (Unit ⊕ ι₂) K ^ k :=
    (mem_pow_idealOfVars_iff' k _).mpr fun m hm ↦ le_orderAt_iff.mp hk.le m (Nat.cast_lt.mpr hm)
  let π : MvPolynomial (Unit ⊕ ι₂) K →ₐ[K] MvPolynomial (Unit ⊕ ι₂) K :=
    aeval (Sum.elim (fun _ ↦ 0) (fun j ↦ X (Sum.inr j)))
  let I := Ideal.span (Set.range fun j : ι₂ ↦ (X (Sum.inr j) : MvPolynomial (Unit ⊕ ι₂) K))
  have hπI : (idealOfVars (Unit ⊕ ι₂) K).map π.toRingHom ≤ I := by
    rw [idealOfVars, Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    cases s with
    | inl _ => simp [π]
    | inr j =>
      change π (X (Sum.inr j)) ∈ I; simp only [π, aeval_X, Sum.elim_inr]
      exact Ideal.subset_span (Set.mem_range_self j)
  have hm' := Ideal.mem_map_of_mem π.toRingHom htay
  rw [Ideal.map_pow] at hm'
  have hdehom_mem : aeval (Sum.elim (fun _ ↦ 1) (fun j ↦ X (Sum.inr j))) q ∈ I ^ k := by
    convert Ideal.pow_right_mono hπI k hm' using 1
    change _ = π (taylor e₀ q); rw [taylor_apply, ← AlgHom.comp_apply]
    exact AlgHom.congr_fun (algHom_ext fun s ↦ by cases s <;> simp [π, e₀]) q
  rw [mem_pow_span_X_inr_iff_orderAt, le_orderAt_iff, taylor_zero] at hdehom_mem ⊢
  intro α hα
  have hα0 : ∀ r : MvPolynomial (Unit ⊕ ι₂) K,
      splitAlgEquiv (K := K) Unit ι₂
          (aeval (Sum.elim (fun _ ↦ 1) (fun j ↦ X (Sum.inr j))) r) =
      MvPolynomial.map (C.comp (eval (fun _ : Unit ↦ (1 : K))))
        (splitAlgEquiv (K := K) Unit ι₂ r) := fun r ↦ by
    induction r using MvPolynomial.induction_on with
    | C a => simp [splitAlgEquiv_C]
    | add r₁ r₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X r s hr => cases s <;> simp [hr, splitAlgEquiv_X_inl, splitAlgEquiv_X_inr]
  have hev0 := hdehom_mem α hα
  rw [hα0 q, coeff_map, RingHom.comp_apply, C_eq_zero] at hev0
  ext m; simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; by_contra hm0
  have hdeg_m : ∀ u ∈ ((splitAlgEquiv (K := K) Unit ι₂ q).coeff α).support, u = m := by
    intro u hu
    have h1 := hq (by rwa [← coeff_coeff_splitAlgEquiv])
    have h2 := hq (by rw [← coeff_coeff_splitAlgEquiv]; exact mem_support_iff.mp hu)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h1 h2
    have hsum_eq (w : Unit →₀ ℕ) :
        (Finsupp.sumElim w α).sum (fun _ n ↦ n) = w default + α.sum (fun _ n ↦ n) := by
      rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, Finsupp.sumElim_inl]
      simp only [Finsupp.sumElim_inr]; rw [Finsupp.sum_fintype α _ fun _ ↦ rfl]
    rw [hsum_eq m] at h1; rw [hsum_eq u] at h2; ext; omega
  rw [eval_eq, Finset.sum_eq_single m] at hev0
  · simp only [one_pow, Finset.prod_const_one, mul_one] at hev0; exact hm0 hev0
  · exact fun u hu hum ↦ absurd (hdeg_m u hu) hum
  · exact fun hm_not ↦ absurd (mem_support_iff.mpr hm0) hm_not

/-- For a homogeneous polynomial `f`, `projOrderAt p f` equals `f.orderAt p.rep`. -/
theorem projOrderAt_eq_orderAt_rep [Fintype σ] {f : MvPolynomial σ K} {d : ℕ}
    (hf : f.IsHomogeneous d) (p : ℙ K (σ → K)) : projOrderAt p f = f.orderAt p.rep := by
  conv_lhs => rw [← p.mk_rep]; exact projOrderAt_mk_eq_orderAt hf p.rep_ne_zero

/-- Over a field of characteristic zero, `projOrderAt p f ≥ k` for homogeneous `f` holds iff all
iterated partial derivatives of order `< k` vanish at `p.rep`. -/
theorem le_projOrderAt_iff_eval_foldl_pderiv [Fintype σ] [CharZero K] {f : MvPolynomial σ K}
    {d : ℕ} (hf : f.IsHomogeneous d) (p : ℙ K (σ → K)) {k : ℕ} :
    (k : ℕ∞) ≤ projOrderAt p f ↔
      ∀ l : List σ, l.length < k → eval p.rep (l.foldl (fun q i ↦ pderiv i q) f) = 0 := by
  rw [projOrderAt_eq_orderAt_rep hf, le_orderAt_iff_eval_foldl_pderiv]

end VanishingOrder

end MvPolynomial
