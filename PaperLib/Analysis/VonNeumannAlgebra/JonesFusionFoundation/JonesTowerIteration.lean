/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.JonesBasicConstruction

import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import PaperLib.Analysis.OperatorAlgebraClassification.NormalTrace
import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Algebra.UniformRing
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Genuine Subfactor Index, Markov Trace, and Next-Step Basic Construction

Building on `PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.JonesBasicConstruction`,
this module constructs the genuine Murray–von Neumann / Jones subfactor index $[A_1 : A_0]$,
proves its spatial unitary invariance and self-index normalization, establishes the Markov trace
identity on the basic construction, and derives the Temperley–Lieb–Jones projection relations,
partial isometry equivalence $e_1 \sim e_2$, and projection-finiteness of the next basic
construction step under standard Lean axioms.
-/

public section

open scoped ComplexOrder ENNReal InnerProductSpace InnerProduct ContinuousLinearMap Topology
  Pointwise
open TauCeti VonNeumannAlgebra

namespace PaperLib.VonNeumannAlgebra

private lemma sah_mul {A B : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A →⋆ₐ[ℂ] B) (x y : A) : f (x * y) = f x * f y := f.map_mul' x y

private lemma sah_add {A B : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A →⋆ₐ[ℂ] B) (x y : A) : f (x + y) = f x + f y := f.map_add' x y

private lemma sah_sub {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A →⋆ₐ[ℂ] B) (x y : A) : f (x - y) = f x - f y :=
  f.toAlgHom.toLinearMap.map_sub x y

private lemma sah_smul {A B : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A →⋆ₐ[ℂ] B) (c : ℂ) (x : A) : f (c • x) = c • f x :=
  f.toAlgHom.toLinearMap.map_smul c x

private lemma sah_star {A B : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A →⋆ₐ[ℂ] B) (x : A) : f (star x) = star (f x) := f.map_star' x

private lemma sah_zero {A B : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A →⋆ₐ[ℂ] B) : f 0 = 0 := f.map_zero'

private lemma sah_one {A B : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A →⋆ₐ[ℂ] B) : f 1 = 1 := f.map_one'

private lemma sae_mul {A B : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A ≃⋆ₐ[ℂ] B) (x y : A) : f (x * y) = f x * f y := f.map_mul' x y

private lemma sae_add {A B : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A ≃⋆ₐ[ℂ] B) (x y : A) : f (x + y) = f x + f y := f.map_add' x y

private lemma sae_smul {A B : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A ≃⋆ₐ[ℂ] B) (c : ℂ) (x : A) : f (c • x) = c • f x :=
  f.toAlgEquiv.toLinearMap.map_smul c x

private lemma sae_star {A B : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    [Star A] [Star B] (f : A ≃⋆ₐ[ℂ] B) (x : A) : f (star x) = star (f x) := f.map_star' x

/-! ### Section 1: Genuine Subfactor Index and Unitary Invariance -/

section SubfactorIndex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def pullbackPositiveLinearMap {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Φ : A →⋆ₐ[ℂ] B) (τ : B →ₚ[ℂ] ℂ) : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (τ.toLinearMap.comp Φ.toAlgHom.toLinearMap) fun a ha ↦ by
    change 0 ≤ τ (Φ a)
    rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at ha
    rcases ha with ⟨y, rfl⟩
    rw [map_mul, map_star]
    exact τ.map_nonneg (star_mul_self_nonneg (Φ y))

private lemma isTracialState_pullbackPositiveLinearMap {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Φ : A →⋆ₐ[ℂ] B) {τ : B →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    (pullbackPositiveLinearMap Φ τ).IsTracialState :=
  ⟨by change τ (Φ 1) = 1; rw [map_one]; exact hτ.map_one,
   fun a b ↦ by
     change τ (Φ (a * b)) = τ (Φ (b * a))
     rw [map_mul Φ a b, map_mul Φ b a]; exact hτ.map_mul_comm (Φ a) (Φ b)⟩

private noncomputable def mapVNAStarAlgEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : VonNeumannAlgebra H₁) :
    M ≃⋆ₐ[ℂ] M.mapLinearIsometryEquiv U where
  toFun x := ⟨U.conjStarAlgEquiv x.1, by
    rw [mem_mapLinearIsometryEquiv_iff]; simpa only [StarAlgEquiv.symm_apply_apply] using x.2⟩
  invFun y := ⟨U.conjStarAlgEquiv.symm y.1, mem_mapLinearIsometryEquiv_iff.mp y.2⟩
  left_inv x := Subtype.ext (U.conjStarAlgEquiv.symm_apply_apply x.1)
  right_inv y := Subtype.ext (U.conjStarAlgEquiv.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul U.conjStarAlgEquiv x.1 y.1)
  map_add' x y := Subtype.ext (map_add U.conjStarAlgEquiv x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul U.conjStarAlgEquiv c x.1)
  map_star' x := Subtype.ext (map_star U.conjStarAlgEquiv x.1)

private noncomputable def unitaryOfTracePreservingEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {Ω₁ : H₁} (hΩ₁ : IsTracialCyclicVector M₁ Ω₁)
    {M₂ : VonNeumannAlgebra H₂} {Ω₂ : H₂} (hΩ₂ : IsTracialCyclicVector M₂ Ω₂)
    (Φ : M₁ ≃⋆ₐ[ℂ] M₂) (htr : ∀ x : M₁, vectorTrace M₂ Ω₂ (Φ x) = vectorTrace M₁ Ω₁ x) :
    { W : H₁ ≃ₗᵢ[ℂ] H₂ // ∀ x : M₁, W (x.1 Ω₁) = (Φ x).1 Ω₂ } := by
  have hnorm_eq : ∀ x : M₁, ‖(Φ x).1 Ω₂‖ = ‖x.1 Ω₁‖ := fun x ↦ by
    have h1 : ((‖(Φ x).1 Ω₂‖ ^ 2 : ℝ) : ℂ) = vectorTrace M₂ Ω₂ (star (Φ x) * Φ x) := by
      rw [vectorTrace_apply]
      change ((‖(Φ x).1 Ω₂‖ ^ 2 : ℝ) : ℂ) = ⟪Ω₂, (star (Φ x).1 * (Φ x).1) Ω₂⟫_ℂ
      rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, star_star, inner_self_eq_norm_sq_to_K,
        Complex.ofReal_pow]; rfl
    have h2 : ((‖x.1 Ω₁‖ ^ 2 : ℝ) : ℂ) = vectorTrace M₁ Ω₁ (star x * x) := by
      rw [vectorTrace_apply]
      change ((‖x.1 Ω₁‖ ^ 2 : ℝ) : ℂ) = ⟪Ω₁, (star x.1 * x.1) Ω₁⟫_ℂ
      rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, star_star, inner_self_eq_norm_sq_to_K,
        Complex.ofReal_pow]; rfl
    have hΦmul : star (Φ x) * Φ x = Φ (star x * x) := by
      change star (Φ.toStarAlgHom x) * Φ.toStarAlgHom x = Φ.toStarAlgHom (star x * x)
      rw [map_mul, map_star]
    have hsq : ‖(Φ x).1 Ω₂‖ ^ 2 = ‖x.1 Ω₁‖ ^ 2 :=
      Complex.ofReal_injective (by rw [h1, h2, hΦmul, htr])
    nlinarith [norm_nonneg ((Φ x).1 Ω₂), norm_nonneg (x.1 Ω₁)]
  let orb₁ : Submodule ℂ H₁ :=
    M₁.toStarSubalgebra.toSubalgebra.toSubmodule.map
      (ContinuousLinearMap.apply ℂ H₁ Ω₁).toLinearMap
  have hdense₁ : DenseRange orb₁.subtypeL := by
    have h := hΩ₁.isCyclic; rw [isCyclicVector_iff, cyclicSubspace_def] at h
    intro v; have hv : v ∈ (orb₁.topologicalClosure : Set H₁) := by rw [h]; trivial
    rw [Submodule.topologicalClosure_coe] at hv
    simpa only [Submodule.coe_subtypeL, Submodule.coe_subtype, Subtype.range_coe_subtype,
      SetLike.setOfPred_mem_eq] using hv
  have hwd : ∀ x y : M₁, x.1 Ω₁ = y.1 Ω₁ → (Φ x).1 Ω₂ = (Φ y).1 Ω₂ := fun x y hxy ↦ by
    have h0 : (x - y).1 Ω₁ = 0 := by change x.1 Ω₁ - y.1 Ω₁ = 0; rw [hxy, sub_self]
    rw [sub_eq_zero.mp (Subtype.ext (hΩ₁.isSeparatingVector (x - y).2 h0) : x - y = 0)]
  let f₀ : orb₁ →ₗᵢ[ℂ] H₂ :=
    { toFun := fun v ↦ (Φ ⟨v.2.choose, v.2.choose_spec.1⟩).1 Ω₂
      map_add' := fun u v ↦ by
        let xu : M₁ := ⟨u.2.choose, u.2.choose_spec.1⟩
        let xv : M₁ := ⟨v.2.choose, v.2.choose_spec.1⟩
        let xuv : M₁ := ⟨(u + v).2.choose, (u + v).2.choose_spec.1⟩
        have h := hwd xuv (xu + xv) (by
          change (u + v).2.choose Ω₁ = u.2.choose Ω₁ + v.2.choose Ω₁
          have h1 : (u + v).2.choose Ω₁ = (u + v).1 := (u + v).2.choose_spec.2
          have h2 : u.2.choose Ω₁ = u.1 := u.2.choose_spec.2
          have h3 : v.2.choose Ω₁ = v.1 := v.2.choose_spec.2
          rw [h1, h2, h3]; rfl)
        have hadd : Φ (xu + xv) = Φ xu + Φ xv := sae_add Φ xu xv
        rw [hadd] at h; exact h
      map_smul' := fun c u ↦ by
        let xu : M₁ := ⟨u.2.choose, u.2.choose_spec.1⟩
        let xcu : M₁ := ⟨(c • u).2.choose, (c • u).2.choose_spec.1⟩
        have h := hwd xcu (c • xu) (by
          change (c • u).2.choose Ω₁ = c • (u.2.choose Ω₁)
          have h1 : (c • u).2.choose Ω₁ = (c • u).1 := (c • u).2.choose_spec.2
          have h2 : u.2.choose Ω₁ = u.1 := u.2.choose_spec.2
          rw [h1, h2]; rfl)
        have hsm : Φ (c • xu) = c • Φ xu := sae_smul Φ c xu
        rw [hsm] at h; exact h
      norm_map' := fun u ↦ by
        let xu : M₁ := ⟨u.2.choose, u.2.choose_spec.1⟩
        have hu : xu.1 Ω₁ = u.1 := u.2.choose_spec.2
        change ‖(Φ xu).1 Ω₂‖ = ‖u.1‖; rw [hnorm_eq xu, hu] }
  let W_clm : H₁ →L[ℂ] H₂ := f₀.toContinuousLinearMap.extend orb₁.subtypeL
  have hW_orbit : ∀ x : M₁, W_clm (x.1 Ω₁) = (Φ x).1 Ω₂ := fun x ↦ by
    have hxmem : x.1 Ω₁ ∈ orb₁ := ⟨x.1, x.2, rfl⟩
    have h1 := f₀.toContinuousLinearMap.extend_eq hdense₁
      orb₁.subtypeₗᵢ.isometry.isUniformInducing ⟨x.1 Ω₁, hxmem⟩
    change W_clm (orb₁.subtypeL ⟨x.1 Ω₁, hxmem⟩) = _
    rw [h1]; exact hwd ⟨hxmem.choose, hxmem.choose_spec.1⟩ x hxmem.choose_spec.2
  have hW_norm : ∀ ξ : H₁, ‖W_clm ξ‖ = ‖ξ‖ := fun ξ ↦
    congrFun (hΩ₁.isCyclic.denseRange_orbit.equalizer
      (continuous_norm.comp W_clm.continuous) continuous_norm
      (funext fun x ↦ by simp only [Function.comp_apply, hW_orbit x, hnorm_eq x])) ξ
  let W_iso : H₁ →ₗᵢ[ℂ] H₂ := ⟨W_clm.toLinearMap, hW_norm⟩
  have hW_surj : Function.Surjective W_iso := by
    have hclosed : IsClosed (Set.range W_iso) :=
      W_iso.isometry.isUniformInducing.isComplete_range.isClosed
    have hdense_ran : Dense (Set.range W_iso) := by
      refine hΩ₂.isCyclic.denseRange_orbit.mono ?_
      rintro _ ⟨y, rfl⟩
      exact ⟨(Φ.symm y).1 Ω₁, by
        change W_clm ((Φ.symm y).1 Ω₁) = _; rw [hW_orbit, Φ.apply_symm_apply]⟩
    intro η; have hmem : η ∈ closure (Set.range W_iso) := hdense_ran η
    rwa [hclosed.closure_eq] at hmem
  exact ⟨LinearIsometryEquiv.ofSurjective W_iso hW_surj, hW_orbit⟩

private lemma unitary_intertwines_basicConstruction {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {N₁ M₁ : VonNeumannAlgebra H₁} {Ω₁ : H₁} (hΩ₁ : IsTracialCyclicVector M₁ Ω₁) (hLe₁ : N₁ ≤ M₁)
    {N₂ M₂ : VonNeumannAlgebra H₂} {Ω₂ : H₂} (hΩ₂ : IsTracialCyclicVector M₂ Ω₂) (hLe₂ : N₂ ≤ M₂)
    (Φ : M₁ ≃⋆ₐ[ℂ] M₂) (hΦN : ∀ x : M₁, x.1 ∈ N₁ ↔ (Φ x).1 ∈ N₂)
    (W : H₁ ≃ₗᵢ[ℂ] H₂) (hW_orbit : ∀ x : M₁, W (x.1 Ω₁) = (Φ x).1 Ω₂) :
    W.conjStarAlgEquiv (basicConstructionProj hΩ₁ hLe₁) = basicConstructionProj hΩ₂ hLe₂ ∧
      (basicConstructionVNA hΩ₁ hLe₁).mapLinearIsometryEquiv W =
        basicConstructionVNA hΩ₂ hLe₂ := by
  have hsub_map : Submodule.map W.toLinearMap (N₁.cyclicSubspace Ω₁) = N₂.cyclicSubspace Ω₂ := by
    apply SetLike.coe_injective
    change W.toHomeomorph '' (N₁.cyclicSubspace Ω₁ : Set H₁) = (N₂.cyclicSubspace Ω₂ : Set H₂)
    rw [coe_cyclicSubspace, coe_cyclicSubspace, W.toHomeomorph.image_closure]
    congr 1; ext η; constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨(Φ ⟨a, hLe₁ ha⟩).1, (hΦN ⟨a, hLe₁ ha⟩).mp ha, (hW_orbit ⟨a, hLe₁ ha⟩).symm⟩
    · rintro ⟨b, hb, rfl⟩
      let x : M₁ := Φ.symm ⟨b, hLe₂ hb⟩
      have hxN : x.1 ∈ N₁ := (hΦN x).mpr (by simp only [x, Φ.apply_symm_apply]; exact hb)
      refine ⟨x.1 Ω₁, ⟨x.1, hxN, rfl⟩, ?_⟩
      change W (x.1 Ω₁) = b Ω₂; rw [hW_orbit]; simp only [x, Φ.apply_symm_apply]
  have hW_proj : W.conjStarAlgEquiv (basicConstructionProj hΩ₁ hLe₁) =
      basicConstructionProj hΩ₂ hLe₂ := by
    ext η
    have h1 : ∀ u ∈ N₂.cyclicSubspace Ω₂,
        W.conjStarAlgEquiv (basicConstructionProj hΩ₁ hLe₁) u =
          basicConstructionProj hΩ₂ hLe₂ u := fun u hu ↦ by
      have hu1 : W.symm u ∈ N₁.cyclicSubspace Ω₁ := by
        rw [← hsub_map] at hu; rcases hu with ⟨v, hv, rfl⟩
        change W.symm (W v) ∈ _; rwa [W.symm_apply_apply]
      change W (basicConstructionProj hΩ₁ hLe₁ (W.symm u)) = basicConstructionProj hΩ₂ hLe₂ u
      rw [basicConstructionProj_def, basicConstructionProj_def,
        Submodule.starProjection_eq_self_iff.mpr hu1,
        Submodule.starProjection_eq_self_iff.mpr hu, W.apply_symm_apply]
    have h2 : ∀ u ∈ (N₂.cyclicSubspace Ω₂)ᗮ,
        W.conjStarAlgEquiv (basicConstructionProj hΩ₁ hLe₁) u =
          basicConstructionProj hΩ₂ hLe₂ u := fun u hu ↦ by
      have hu1 : W.symm u ∈ (N₁.cyclicSubspace Ω₁)ᗮ := by
        rw [Submodule.mem_orthogonal] at hu ⊢; intro v hv
        rw [← W.inner_map_map v (W.symm u), W.apply_symm_apply]
        exact hu (W v) (by rw [← hsub_map]; exact ⟨v, hv, rfl⟩)
      change W (basicConstructionProj hΩ₁ hLe₁ (W.symm u)) = basicConstructionProj hΩ₂ hLe₂ u
      rw [basicConstructionProj_def, basicConstructionProj_def,
        (Submodule.starProjection_apply_eq_zero_iff (N₁.cyclicSubspace Ω₁)).mpr hu1,
        (Submodule.starProjection_apply_eq_zero_iff (N₂.cyclicSubspace Ω₂)).mpr hu, map_zero]
    rw [← Submodule.starProjection_add_starProjection_orthogonal (K := N₂.cyclicSubspace Ω₂) η,
      map_add, map_add, h1 _ (Submodule.starProjection_apply_mem _ η),
      h2 _ (Submodule.starProjection_apply_mem _ η)]
  have hW_right : ∀ a : N₁,
      W.conjStarAlgEquiv (tracialRightMul hΩ₁ (inclusion hLe₁ a)) =
        tracialRightMul hΩ₂ (inclusion hLe₂ ⟨(Φ (inclusion hLe₁ a)).1,
          (hΦN (inclusion hLe₁ a)).mp (show (inclusion hLe₁ a).1 ∈ N₁ from a.2)⟩) := fun a ↦ by
    have hOn : ∀ y : M₂,
        W.conjStarAlgEquiv (tracialRightMul hΩ₁ (inclusion hLe₁ a)) (y.1 Ω₂) =
          tracialRightMul hΩ₂ (inclusion hLe₂ ⟨(Φ (inclusion hLe₁ a)).1,
            (hΦN (inclusion hLe₁ a)).mp (show (inclusion hLe₁ a).1 ∈ N₁ from a.2)⟩) (y.1 Ω₂) :=
      fun y ↦ by
        let x : M₁ := Φ.symm y
        have hy : y.1 Ω₂ = W (x.1 Ω₁) := by rw [hW_orbit]; simp only [x, Φ.apply_symm_apply]
        conv_lhs => rw [hy]
        change W (tracialRightMul hΩ₁ (inclusion hLe₁ a) (W.symm (W (x.1 Ω₁)))) = _
        rw [W.symm_apply_apply, tracialRightMul_apply_orbit hΩ₁ (inclusion hLe₁ a) x]
        have hmul : (x.1 * (inclusion hLe₁ a).1) Ω₁ = (x * inclusion hLe₁ a).1 Ω₁ := rfl
        have hΦm : Φ (x * inclusion hLe₁ a) = Φ x * Φ (inclusion hLe₁ a) :=
          sae_mul Φ x (inclusion hLe₁ a)
        rw [hmul, hW_orbit, hΦm, Φ.apply_symm_apply]
        exact (tracialRightMul_apply_orbit hΩ₂ _ y).symm
    exact ContinuousLinearMap.ext fun v ↦
      congrFun (hΩ₂.isCyclic.denseRange_orbit.equalizer
        (W.conjStarAlgEquiv (tracialRightMul hΩ₁ (inclusion hLe₁ a))).continuous
        (tracialRightMul hΩ₂ _).continuous (funext hOn)) v
  have hcomm_eq : ((basicConstructionVNA hΩ₁ hLe₁).mapLinearIsometryEquiv W).commutant =
      (basicConstructionVNA hΩ₂ hLe₂).commutant := by
    have hcomm_map : ((basicConstructionVNA hΩ₁ hLe₁).mapLinearIsometryEquiv W).commutant =
        (basicConstructionVNA hΩ₁ hLe₁).commutant.mapLinearIsometryEquiv W := by
      ext S; simp only [mem_commutant_iff, mem_mapLinearIsometryEquiv_iff]; constructor
      · intro hS X hX
        have h := hS (W.conjStarAlgEquiv X) (by simpa only [StarAlgEquiv.symm_apply_apply] using hX)
        simpa only [map_mul, StarAlgEquiv.symm_apply_apply] using congrArg W.conjStarAlgEquiv.symm h
      · intro hS Y hY
        simpa only [map_mul, StarAlgEquiv.apply_symm_apply] using
          congrArg W.conjStarAlgEquiv (hS (W.conjStarAlgEquiv.symm Y) hY)
    ext T
    rw [hcomm_map, mem_mapLinearIsometryEquiv_iff,
      mem_commutant_basicConstructionVNA_iff hΩ₁ hLe₁,
      mem_commutant_basicConstructionVNA_iff hΩ₂ hLe₂]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨⟨(Φ (inclusion hLe₁ a)).1, (hΦN (inclusion hLe₁ a)).mp a.2⟩, ?_⟩
      simpa only [StarAlgEquiv.apply_symm_apply, hW_right a] using congrArg W.conjStarAlgEquiv ha
    · rintro ⟨b, rfl⟩
      let x : M₁ := Φ.symm (inclusion hLe₂ b)
      have hxN : x.1 ∈ N₁ := (hΦN x).mpr (by simp only [x, Φ.apply_symm_apply]; exact b.2)
      refine ⟨⟨x.1, hxN⟩, ?_⟩
      have h := hW_right ⟨x.1, hxN⟩
      have hxb : inclusion hLe₂ ⟨(Φ (inclusion hLe₁ ⟨x.1, hxN⟩)).1,
          (hΦN (inclusion hLe₁ ⟨x.1, hxN⟩)).mp hxN⟩ = inclusion hLe₂ b := by
        apply Subtype.ext; change (Φ x).1 = b.1; simp only [x, Φ.apply_symm_apply]; rfl
      rw [hxb] at h
      simpa only [StarAlgEquiv.symm_apply_apply] using congrArg W.conjStarAlgEquiv.symm h.symm
  exact ⟨hW_proj, by
    have h := congrArg VonNeumannAlgebra.commutant hcomm_eq
    simpa only [commutant_commutant] using h⟩

private noncomputable def basicConstructionIndex {N M : VonNeumannAlgebra H} {Ω : H}
    (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    (hT₀ : ∃ D₀ : N → ℝ≥0∞, StarProjection.IsTypeII1Factor N D₀)
    (hT₁ : ∃ D₁ : M → ℝ≥0∞, StarProjection.IsTypeII1Factor M D₁) : ℝ≥0∞ := by
  classical
  exact if hfin : StarProjection.IsProjectionFinite (basicConstructionVNA hΩ hNM) then
    let hT₂ := exists_isTypeII1Factor_basicConstructionVNA hΩ hNM hT₀.choose_spec
      hT₁.choose_spec hfin
    let τ₂ := (exists_normal_faithful_tracialState_of_isTypeII1Factor hT₂.choose_spec).choose
    ENNReal.ofReal ((τ₂ ⟨basicConstructionProj hΩ hNM,
      basicConstructionProj_mem_basicConstructionVNA hΩ hNM⟩).re)⁻¹
  else ⊤

private lemma basicConstructionIndex_eq_of_fin {N M : VonNeumannAlgebra H} {Ω : H}
    (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    (hT₀ : ∃ D₀ : N → ℝ≥0∞, StarProjection.IsTypeII1Factor N D₀)
    (hT₁ : ∃ D₁ : M → ℝ≥0∞, StarProjection.IsTypeII1Factor M D₁)
    (hfin : StarProjection.IsProjectionFinite (basicConstructionVNA hΩ hNM))
    {τ₂ : basicConstructionVNA hΩ hNM →ₚ[ℂ] ℂ} (hτ₂ : τ₂.IsTracialState) :
    basicConstructionIndex hΩ hNM hT₀ hT₁ =
      ENNReal.ofReal ((τ₂ ⟨basicConstructionProj hΩ hNM,
        basicConstructionProj_mem_basicConstructionVNA hΩ hNM⟩).re)⁻¹ := by
  unfold basicConstructionIndex; split_ifs with hf
  · let hT₂ := exists_isTypeII1Factor_basicConstructionVNA hΩ hNM hT₀.choose_spec hT₁.choose_spec hf
    have hτeq := eq_of_isTracialState_of_isTypeII1Factor hT₂.choose_spec
      (exists_normal_faithful_tracialState_of_isTypeII1Factor hT₂.choose_spec).choose_spec.1 hτ₂
    change ENNReal.ofReal (((exists_normal_faithful_tracialState_of_isTypeII1Factor
      hT₂.choose_spec).choose _).re)⁻¹ = _
    rw [hτeq]
  · exact (hf hfin).elim

private lemma basicConstructionIndex_eq_top_of_not_fin {N M : VonNeumannAlgebra H} {Ω : H}
    (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    (hT₀ : ∃ D₀ : N → ℝ≥0∞, StarProjection.IsTypeII1Factor N D₀)
    (hT₁ : ∃ D₁ : M → ℝ≥0∞, StarProjection.IsTypeII1Factor M D₁)
    (hfin : ¬ StarProjection.IsProjectionFinite (basicConstructionVNA hΩ hNM)) :
    basicConstructionIndex hΩ hNM hT₀ hT₁ = ⊤ := by
  unfold basicConstructionIndex; split_ifs with hf
  · exact (hfin hf).elim
  · rfl

private lemma basicConstructionIndex_eq_of_starAlgEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {N₁ M₁ : VonNeumannAlgebra H₁} {Ω₁ : H₁} (hΩ₁ : IsTracialCyclicVector M₁ Ω₁) (hLe₁ : N₁ ≤ M₁)
    (hT₀₁ : ∃ D₀ : N₁ → ℝ≥0∞, StarProjection.IsTypeII1Factor N₁ D₀)
    (hT₁₁ : ∃ D₁ : M₁ → ℝ≥0∞, StarProjection.IsTypeII1Factor M₁ D₁)
    {N₂ M₂ : VonNeumannAlgebra H₂} {Ω₂ : H₂} (hΩ₂ : IsTracialCyclicVector M₂ Ω₂) (hLe₂ : N₂ ≤ M₂)
    (hT₀₂ : ∃ D₀ : N₂ → ℝ≥0∞, StarProjection.IsTypeII1Factor N₂ D₀)
    (hT₁₂ : ∃ D₁ : M₂ → ℝ≥0∞, StarProjection.IsTypeII1Factor M₂ D₁)
    (Φ : M₁ ≃⋆ₐ[ℂ] M₂) (hΦN : ∀ x : M₁, x.1 ∈ N₁ ↔ (Φ x).1 ∈ N₂) :
    basicConstructionIndex hΩ₁ hLe₁ hT₀₁ hT₁₁ = basicConstructionIndex hΩ₂ hLe₂ hT₀₂ hT₁₂ := by
  have htr : ∀ x : M₁, vectorTrace M₂ Ω₂ (Φ x) = vectorTrace M₁ Ω₁ x := fun x ↦
    congrArg (fun f : M₁ →ₚ[ℂ] ℂ ↦ f x) (eq_of_isTracialState_of_isTypeII1Factor hT₁₁.choose_spec
      (isTracialState_pullbackPositiveLinearMap Φ.toStarAlgHom hΩ₂.isTracialState_vectorTrace)
      hΩ₁.isTracialState_vectorTrace)
  obtain ⟨W, hW_orbit⟩ := unitaryOfTracePreservingEquiv hΩ₁ hΩ₂ Φ htr
  obtain ⟨hW_proj, hW_basic⟩ :=
    unitary_intertwines_basicConstruction hΩ₁ hLe₁ hΩ₂ hLe₂ Φ hΦN W hW_orbit
  let eqvEq : (basicConstructionVNA hΩ₁ hLe₁).mapLinearIsometryEquiv W ≃⋆ₐ[ℂ]
      basicConstructionVNA hΩ₂ hLe₂ :=
    { toFun := fun x ↦ ⟨x.1, hW_basic ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, hW_basic.symm ▸ y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl, map_star' := fun _ ↦ Subtype.ext rfl }
  let Ψ : basicConstructionVNA hΩ₁ hLe₁ ≃⋆ₐ[ℂ] basicConstructionVNA hΩ₂ hLe₂ :=
    (mapVNAStarAlgEquiv W (basicConstructionVNA hΩ₁ hLe₁)).trans eqvEq
  have hΨ_e : Ψ ⟨basicConstructionProj hΩ₁ hLe₁,
      basicConstructionProj_mem_basicConstructionVNA hΩ₁ hLe₁⟩ =
      ⟨basicConstructionProj hΩ₂ hLe₂,
      basicConstructionProj_mem_basicConstructionVNA hΩ₂ hLe₂⟩ := Subtype.ext hW_proj
  have hfin_iff : StarProjection.IsProjectionFinite (basicConstructionVNA hΩ₁ hLe₁) ↔
      StarProjection.IsProjectionFinite (basicConstructionVNA hΩ₂ hLe₂) :=
    ⟨isProjectionFinite_of_starAlgEquiv Ψ, isProjectionFinite_of_starAlgEquiv Ψ.symm⟩
  by_cases hfin₁ : StarProjection.IsProjectionFinite (basicConstructionVNA hΩ₁ hLe₁)
  · have hfin₂ := hfin_iff.mp hfin₁
    obtain ⟨D₂₂, hT₂₂⟩ :=
      exists_isTypeII1Factor_basicConstructionVNA hΩ₂ hLe₂ hT₀₂.choose_spec hT₁₂.choose_spec hfin₂
    obtain ⟨τ₂₂, hτ₂₂_tr, _, _, _⟩ := exists_normal_faithful_tracialState_of_isTypeII1Factor hT₂₂
    rw [basicConstructionIndex_eq_of_fin hΩ₁ hLe₁ hT₀₁ hT₁₁ hfin₁
        (isTracialState_pullbackPositiveLinearMap Ψ.toStarAlgHom hτ₂₂_tr),
      basicConstructionIndex_eq_of_fin hΩ₂ hLe₂ hT₀₂ hT₁₂ hfin₂ hτ₂₂_tr]
    change ENNReal.ofReal ((τ₂₂ (Ψ _)).re)⁻¹ = _; rw [hΨ_e]
  · have hfin₂ : ¬ StarProjection.IsProjectionFinite (basicConstructionVNA hΩ₂ hLe₂) :=
      fun h ↦ hfin₁ (hfin_iff.mpr h)
    rw [basicConstructionIndex_eq_top_of_not_fin hΩ₁ hLe₁ hT₀₁ hT₁₁ hfin₁,
      basicConstructionIndex_eq_top_of_not_fin hΩ₂ hLe₂ hT₀₂ hT₁₂ hfin₂]

private noncomputable def gnsBasicConstructionIndex {A₀ A₁ : VonNeumannAlgebra H}
    (hLe : A₀ ≤ A₁)
    (hT₀ : ∃ D₀ : A₀ → ℝ≥0∞, StarProjection.IsTypeII1Factor A₀ D₀)
    (hT₁ : ∃ D₁ : A₁ → ℝ≥0∞, StarProjection.IsTypeII1Factor A₁ D₁) : ℝ≥0∞ :=
  let hτ := exists_normal_faithful_tracialState_of_isTypeII1Factor hT₁.choose_spec
  let hΩ := isTracialCyclicVector_gnsVector hτ.choose_spec.1 hτ.choose_spec.2.1 hτ.choose_spec.2.2.2
  let hLeg := gnsSubfactorVNA_le hLe hτ.choose_spec.1 hτ.choose_spec.2.1 hτ.choose_spec.2.2.2
  basicConstructionIndex hΩ hLeg
    ⟨_, isTypeII1Factor_of_starAlgEquiv (gnsSubfactorStarAlgEquiv hLe hτ.choose_spec.1
      hτ.choose_spec.2.1 hτ.choose_spec.2.2.2) hT₀.choose_spec⟩
    ⟨_, isTypeII1Factor_of_starAlgEquiv (gnsStarAlgEquiv hτ.choose_spec.2.1
      hτ.choose_spec.2.2.2) hT₁.choose_spec⟩

private lemma basicConstructionIndex_gns_eq_of_tracial {A₀ A₁ : VonNeumannAlgebra H}
    (hLe : A₀ ≤ A₁)
    {D₀ : A₀ → ℝ≥0∞} {D₁ : A₁ → ℝ≥0∞}
    (hT₀ : StarProjection.IsTypeII1Factor A₀ D₀) (hT₁ : StarProjection.IsTypeII1Factor A₁ D₁)
    {τ : A₁ →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hτ_faith : τ.IsFaithful)
    (hτ_approx : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : A₁, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖)
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {N₂ M₂ : VonNeumannAlgebra H₂} {Ω₂ : H₂} (hΩ₂ : IsTracialCyclicVector M₂ Ω₂) (hLe₂ : N₂ ≤ M₂)
    (hT₀₂ : ∃ D₀ : N₂ → ℝ≥0∞, StarProjection.IsTypeII1Factor N₂ D₀)
    (hT₁₂ : ∃ D₁ : M₂ → ℝ≥0∞, StarProjection.IsTypeII1Factor M₂ D₁)
    (Φ : A₁ ≃⋆ₐ[ℂ] M₂) (hΦ : ∀ x : A₁, x.1 ∈ A₀ ↔ (Φ x).1 ∈ N₂) :
    basicConstructionIndex (isTracialCyclicVector_gnsVector hτ_tr hτ_faith hτ_approx)
      (gnsSubfactorVNA_le hLe hτ_tr hτ_faith hτ_approx)
      ⟨_, isTypeII1Factor_of_starAlgEquiv (gnsSubfactorStarAlgEquiv hLe hτ_tr hτ_faith hτ_approx)
        hT₀⟩
      ⟨_, isTypeII1Factor_of_starAlgEquiv (gnsStarAlgEquiv hτ_faith hτ_approx) hT₁⟩ =
      basicConstructionIndex hΩ₂ hLe₂ hT₀₂ hT₁₂ := by
  refine (basicConstructionIndex_eq_of_starAlgEquiv hΩ₂ hLe₂ hT₀₂ hT₁₂
    (isTracialCyclicVector_gnsVector hτ_tr hτ_faith hτ_approx)
    (gnsSubfactorVNA_le hLe hτ_tr hτ_faith hτ_approx) _ _
    (Φ.symm.trans (gnsStarAlgEquiv hτ_faith hτ_approx)) fun y ↦ ?_).symm
  have hy : (Φ (Φ.symm y)).1 = y.1 := congrArg Subtype.val (Φ.apply_symm_apply y)
  have h1 : y.1 ∈ N₂ ↔ (Φ.symm y).1 ∈ A₀ := by
    have h := (hΦ (Φ.symm y)).symm; rwa [hy] at h
  exact h1.trans (mem_gnsSubfactorVNA_gnsStarAlgEquiv_iff hLe hτ_tr hτ_faith hτ_approx
    (Φ.symm y)).symm

private lemma gnsBasicConstructionIndex_eq_of_tracial {A₀ A₁ : VonNeumannAlgebra H}
    (hLe : A₀ ≤ A₁)
    (hT₀ : ∃ D₀ : A₀ → ℝ≥0∞, StarProjection.IsTypeII1Factor A₀ D₀)
    (hT₁ : ∃ D₁ : A₁ → ℝ≥0∞, StarProjection.IsTypeII1Factor A₁ D₁)
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {N₂ M₂ : VonNeumannAlgebra H₂} {Ω₂ : H₂} (hΩ₂ : IsTracialCyclicVector M₂ Ω₂) (hLe₂ : N₂ ≤ M₂)
    (hT₀₂ : ∃ D₀ : N₂ → ℝ≥0∞, StarProjection.IsTypeII1Factor N₂ D₀)
    (hT₁₂ : ∃ D₁ : M₂ → ℝ≥0∞, StarProjection.IsTypeII1Factor M₂ D₁)
    (Φ : A₁ ≃⋆ₐ[ℂ] M₂) (hΦ : ∀ x : A₁, x.1 ∈ A₀ ↔ (Φ x).1 ∈ N₂) :
    gnsBasicConstructionIndex hLe hT₀ hT₁ = basicConstructionIndex hΩ₂ hLe₂ hT₀₂ hT₁₂ := by
  unfold gnsBasicConstructionIndex
  let hτ := exists_normal_faithful_tracialState_of_isTypeII1Factor hT₁.choose_spec
  exact basicConstructionIndex_gns_eq_of_tracial hLe hT₀.choose_spec hT₁.choose_spec
    hτ.choose_spec.1 hτ.choose_spec.2.1 hτ.choose_spec.2.2.2 hΩ₂ hLe₂ hT₀₂ hT₁₂ Φ hΦ

/-- **Genuine Murray–von Neumann / Jones subfactor index** $[A_1 : A_0] \in [1, \infty]$. -/
noncomputable def subfactorIndex (A₀ A₁ : VonNeumannAlgebra H) : ℝ≥0∞ := by
  classical
  exact if h : A₀ ≤ A₁ ∧ (∃ D₀ : A₀ → ℝ≥0∞, StarProjection.IsTypeII1Factor A₀ D₀) ∧
      (∃ D₁ : A₁ → ℝ≥0∞, StarProjection.IsTypeII1Factor A₁ D₁) then
    gnsBasicConstructionIndex h.1 h.2.1 h.2.2
  else ⊤

private lemma subfactorIndex_eq_basicConstructionIndex_aux {N M : VonNeumannAlgebra H} {Ω : H}
    (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    {D₀ : N → ℝ≥0∞} {D₁ : M → ℝ≥0∞}
    (hT₀ : StarProjection.IsTypeII1Factor N D₀) (hT₁ : StarProjection.IsTypeII1Factor M D₁) :
    subfactorIndex N M = basicConstructionIndex hΩ hNM ⟨D₀, hT₀⟩ ⟨D₁, hT₁⟩ := by
  have hcond : N ≤ M ∧ (∃ D₀ : N → ℝ≥0∞, StarProjection.IsTypeII1Factor N D₀) ∧
      (∃ D₁ : M → ℝ≥0∞, StarProjection.IsTypeII1Factor M D₁) := ⟨hNM, ⟨D₀, hT₀⟩, ⟨D₁, hT₁⟩⟩
  unfold subfactorIndex; split_ifs with hc
  · exact gnsBasicConstructionIndex_eq_of_tracial hNM ⟨D₀, hT₀⟩ ⟨D₁, hT₁⟩ hΩ hNM ⟨D₀, hT₀⟩
      ⟨D₁, hT₁⟩ (StarAlgEquiv.refl ℂ M) fun _ ↦ Iff.rfl
  · exact (hc hcond).elim

/-- Evaluation of `subfactorIndex` in any tracial cyclic representation $(M, \Omega)$ when the
basic construction $M_2 = (J N J)'$ is projection-finite: $[M : N] =
(\mathrm{Re}(\tau_2(e_1)))^{-1}$
for the unique tracial state $\tau_2$ on $M_2$. -/
theorem subfactorIndex_eq_of_isProjectionFinite {N M : VonNeumannAlgebra H} {Ω : H}
    (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    {D₀ : N → ℝ≥0∞} {D₁ : M → ℝ≥0∞}
    (hT₀ : StarProjection.IsTypeII1Factor N D₀) (hT₁ : StarProjection.IsTypeII1Factor M D₁)
    (hfin : StarProjection.IsProjectionFinite (basicConstructionVNA hΩ hNM))
    {τ₂ : basicConstructionVNA hΩ hNM →ₚ[ℂ] ℂ} (hτ₂ : τ₂.IsTracialState) :
    subfactorIndex N M =
      ENNReal.ofReal ((τ₂ ⟨basicConstructionProj hΩ hNM,
        basicConstructionProj_mem_basicConstructionVNA hΩ hNM⟩).re)⁻¹ := by
  rw [subfactorIndex_eq_basicConstructionIndex_aux hΩ hNM hT₀ hT₁]
  exact basicConstructionIndex_eq_of_fin hΩ hNM ⟨D₀, hT₀⟩ ⟨D₁, hT₁⟩ hfin hτ₂

/-- If the basic construction $M_2 = (J N J)'$ of a Type $\mathrm{II}_1$ subfactor $N \le M$ is
not projection-finite, then $[M : N] = \infty$. -/
theorem subfactorIndex_eq_top_of_not_isProjectionFinite {N M : VonNeumannAlgebra H} {Ω : H}
    (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    {D₀ : N → ℝ≥0∞} {D₁ : M → ℝ≥0∞}
    (hT₀ : StarProjection.IsTypeII1Factor N D₀) (hT₁ : StarProjection.IsTypeII1Factor M D₁)
    (hnf : ¬ StarProjection.IsProjectionFinite (basicConstructionVNA hΩ hNM)) :
    subfactorIndex N M = ⊤ := by
  rw [subfactorIndex_eq_basicConstructionIndex_aux hΩ hNM hT₀ hT₁]
  exact basicConstructionIndex_eq_top_of_not_fin hΩ hNM ⟨D₀, hT₀⟩ ⟨D₁, hT₁⟩ hnf

private lemma basicConstructionIndex_self {M : VonNeumannAlgebra H} {Ω : H}
    (hΩ : IsTracialCyclicVector M Ω) {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) :
    basicConstructionIndex hΩ (le_rfl : M ≤ M) ⟨D, hT⟩ ⟨D, hT⟩ = 1 := by
  have he₁_one : basicConstructionProj hΩ (le_rfl : M ≤ M) = 1 := by
    rw [basicConstructionProj_def]
    exact ContinuousLinearMap.ext fun ξ ↦
      Submodule.starProjection_eq_self_iff.mpr (by rw [isCyclicVector_iff.mp hΩ.isCyclic]; trivial)
  have hM₂_eq : basicConstructionVNA hΩ (le_rfl : M ≤ M) = M := by
    have hcomm_eq : (basicConstructionVNA hΩ (le_rfl : M ≤ M)).commutant = M.commutant := by
      ext T
      rw [mem_commutant_basicConstructionVNA_iff hΩ (le_rfl : M ≤ M),
        mem_commutant_iff_exists_tracialRightMul hΩ]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx⟩⟩
    have h := congrArg VonNeumannAlgebra.commutant hcomm_eq
    simpa only [commutant_commutant] using h
  have hfin : StarProjection.IsProjectionFinite (basicConstructionVNA hΩ (le_rfl : M ≤ M)) := by
    rw [hM₂_eq]
    exact isProjectionFinite_of_isTracialState_isFaithful hΩ.isTracialState_vectorTrace
      hΩ.isFaithful_vectorTrace
  obtain ⟨D₂, hT₂⟩ := exists_isTypeII1Factor_basicConstructionVNA hΩ (le_rfl : M ≤ M) hT hT hfin
  obtain ⟨τ₂, hτ₂_tr, _, _, _⟩ := exists_normal_faithful_tracialState_of_isTypeII1Factor hT₂
  rw [basicConstructionIndex_eq_of_fin hΩ (le_rfl : M ≤ M) ⟨D, hT⟩ ⟨D, hT⟩ hfin hτ₂_tr]
  have he₁_eq : (⟨basicConstructionProj hΩ (le_rfl : M ≤ M),
      basicConstructionProj_mem_basicConstructionVNA hΩ (le_rfl : M ≤ M)⟩ :
      basicConstructionVNA hΩ (le_rfl : M ≤ M)) = 1 := Subtype.ext he₁_one
  rw [he₁_eq, hτ₂_tr.map_one, Complex.one_re, inv_one, ENNReal.ofReal_one]

/-- Normalization $[M : M] = 1$ for every Type $\mathrm{II}_1$ factor $M$. -/
theorem subfactorIndex_self (M : VonNeumannAlgebra H) {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) : subfactorIndex M M = 1 := by
  obtain ⟨τ, hτ_tr, hτ_faith, _, hτ_approx⟩ :=
    exists_normal_faithful_tracialState_of_isTypeII1Factor hT
  let eG := gnsStarAlgEquiv hτ_faith hτ_approx
  let D' : gnsVonNeumannAlgebra hτ_faith hτ_approx → ℝ≥0∞ := fun y ↦ D (eG.symm y)
  have hT' : StarProjection.IsTypeII1Factor (gnsVonNeumannAlgebra hτ_faith hτ_approx) D' :=
    isTypeII1Factor_of_starAlgEquiv eG hT
  have hcond : M ≤ M ∧ (∃ D₀, StarProjection.IsTypeII1Factor M D₀) ∧
      (∃ D₁, StarProjection.IsTypeII1Factor M D₁) := ⟨le_rfl, ⟨D, hT⟩, ⟨D, hT⟩⟩
  unfold subfactorIndex; split_ifs with hc
  · rw [gnsBasicConstructionIndex_eq_of_tracial hc.1 hc.2.1 hc.2.2
      (isTracialCyclicVector_gnsVector hτ_tr hτ_faith hτ_approx) le_rfl ⟨D', hT'⟩ ⟨D', hT'⟩
      eG fun x ↦ ⟨fun _ ↦ (eG x).2, fun _ ↦ x.2⟩]
    exact basicConstructionIndex_self (isTracialCyclicVector_gnsVector hτ_tr hτ_faith hτ_approx) hT'
  · exact (hc hcond).elim

/-- **Unconditional spatial unitary invariance of `subfactorIndex`**: for every unitary
$U : H_1 \simeq_{\mathrm{li}} H_2$ and all concrete von Neumann algebras
$A_0, A_1 \le \mathcal{B}(H_1)$, $[U A_1 U^* : U A_0 U^*] = [A_1 : A_0]$. -/
theorem subfactorIndex_mapLinearIsometryEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A₀ A₁ : VonNeumannAlgebra H₁) :
    subfactorIndex (mapLinearIsometryEquiv U A₀) (mapLinearIsometryEquiv U A₁) =
      subfactorIndex A₀ A₁ := by
  have hle_iff : mapLinearIsometryEquiv U A₀ ≤ mapLinearIsometryEquiv U A₁ ↔ A₀ ≤ A₁ :=
    ⟨fun h T hT ↦ by
       have h' := h (by rw [mem_mapLinearIsometryEquiv_iff]
                        simpa only [StarAlgEquiv.symm_apply_apply] using hT :
         U.conjStarAlgEquiv T ∈ mapLinearIsometryEquiv U A₀)
       rw [mem_mapLinearIsometryEquiv_iff] at h'
       simpa only [StarAlgEquiv.symm_apply_apply] using h',
     fun h T hT ↦ by rw [mem_mapLinearIsometryEquiv_iff] at hT ⊢; exact h hT⟩
  have hII1_iff : ∀ M : VonNeumannAlgebra H₁,
      (∃ D, StarProjection.IsTypeII1Factor (mapLinearIsometryEquiv U M) D) ↔
        (∃ D, StarProjection.IsTypeII1Factor M D) := fun M ↦
    ⟨fun ⟨D, hD⟩ ↦ ⟨_, isTypeII1Factor_of_starAlgEquiv (mapVNAStarAlgEquiv U M).symm hD⟩,
     fun ⟨D, hD⟩ ↦ ⟨_, isTypeII1Factor_of_starAlgEquiv (mapVNAStarAlgEquiv U M) hD⟩⟩
  have hcond_iff :
      (mapLinearIsometryEquiv U A₀ ≤ mapLinearIsometryEquiv U A₁ ∧
        (∃ D₀, StarProjection.IsTypeII1Factor (mapLinearIsometryEquiv U A₀) D₀) ∧
        (∃ D₁, StarProjection.IsTypeII1Factor (mapLinearIsometryEquiv U A₁) D₁)) ↔
      (A₀ ≤ A₁ ∧ (∃ D₀, StarProjection.IsTypeII1Factor A₀ D₀) ∧
        (∃ D₁, StarProjection.IsTypeII1Factor A₁ D₁)) :=
    and_congr hle_iff (and_congr (hII1_iff A₀) (hII1_iff A₁))
  unfold subfactorIndex; split_ifs with h' h h
  · obtain ⟨τ, hτ_tr, hτ_faith, _, hτ_approx⟩ :=
      exists_normal_faithful_tracialState_of_isTypeII1Factor h.2.2.choose_spec
    let hΩ := isTracialCyclicVector_gnsVector hτ_tr hτ_faith hτ_approx
    let hLe := gnsSubfactorVNA_le h.1 hτ_tr hτ_faith hτ_approx
    let hT₀g : ∃ D, StarProjection.IsTypeII1Factor _ D :=
      ⟨_, isTypeII1Factor_of_starAlgEquiv (gnsSubfactorStarAlgEquiv h.1 hτ_tr hτ_faith hτ_approx)
        h.2.1.choose_spec⟩
    let hT₁g : ∃ D, StarProjection.IsTypeII1Factor _ D :=
      ⟨_, isTypeII1Factor_of_starAlgEquiv (gnsStarAlgEquiv hτ_faith hτ_approx) h.2.2.choose_spec⟩
    rw [gnsBasicConstructionIndex_eq_of_tracial h.1 h.2.1 h.2.2 hΩ hLe hT₀g hT₁g
        (gnsStarAlgEquiv hτ_faith hτ_approx)
        (fun x ↦ (mem_gnsSubfactorVNA_gnsStarAlgEquiv_iff h.1 hτ_tr hτ_faith hτ_approx x).symm)]
    exact gnsBasicConstructionIndex_eq_of_tracial h'.1 h'.2.1 h'.2.2 hΩ hLe hT₀g hT₁g
      ((mapVNAStarAlgEquiv U A₁).symm.trans (gnsStarAlgEquiv hτ_faith hτ_approx))
      fun x ↦ by
        rw [StarAlgEquiv.trans_apply,
          mem_gnsSubfactorVNA_gnsStarAlgEquiv_iff h.1 hτ_tr hτ_faith hτ_approx]
        exact mem_mapLinearIsometryEquiv_iff
  · exact (h (hcond_iff.mp h')).elim
  · exact (h' (hcond_iff.mpr h)).elim
  · rfl

/-- Invariance of `subfactorIndex` under a `⋆`-algebra isomorphism preserving the Type
$\mathrm{II}_1$ subfactor pair. -/
theorem subfactorIndex_eq_of_starAlgEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {A₀ A₁ : VonNeumannAlgebra H₁} {B₀ B₁ : VonNeumannAlgebra H₂}
    {D₀ : A₀ → ℝ≥0∞} {D₁ : A₁ → ℝ≥0∞} {E₀ : B₀ → ℝ≥0∞} {E₁ : B₁ → ℝ≥0∞}
    (hA : A₀ ≤ A₁) (hB : B₀ ≤ B₁)
    (hTA₀ : StarProjection.IsTypeII1Factor A₀ D₀) (hTA₁ : StarProjection.IsTypeII1Factor A₁ D₁)
    (hTB₀ : StarProjection.IsTypeII1Factor B₀ E₀) (hTB₁ : StarProjection.IsTypeII1Factor B₁ E₁)
    (Φ : A₁ ≃⋆ₐ[ℂ] B₁) (hΦ : ∀ x : A₁, (Φ x).1 ∈ B₀ ↔ x.1 ∈ A₀) :
    subfactorIndex A₀ A₁ = subfactorIndex B₀ B₁ := by
  have hcondA : A₀ ≤ A₁ ∧ (∃ D, StarProjection.IsTypeII1Factor A₀ D) ∧
      (∃ D, StarProjection.IsTypeII1Factor A₁ D) := ⟨hA, ⟨D₀, hTA₀⟩, ⟨D₁, hTA₁⟩⟩
  have hcondB : B₀ ≤ B₁ ∧ (∃ D, StarProjection.IsTypeII1Factor B₀ D) ∧
      (∃ D, StarProjection.IsTypeII1Factor B₁ D) := ⟨hB, ⟨E₀, hTB₀⟩, ⟨E₁, hTB₁⟩⟩
  obtain ⟨τ, hτ_tr, hτ_faith, _, hτ_approx⟩ :=
    exists_normal_faithful_tracialState_of_isTypeII1Factor hTB₁
  let hΩ := isTracialCyclicVector_gnsVector hτ_tr hτ_faith hτ_approx
  let hLe := gnsSubfactorVNA_le hB hτ_tr hτ_faith hτ_approx
  let hT₀g : ∃ D, StarProjection.IsTypeII1Factor _ D :=
    ⟨_, isTypeII1Factor_of_starAlgEquiv (gnsSubfactorStarAlgEquiv hB hτ_tr hτ_faith hτ_approx) hTB₀⟩
  let hT₁g : ∃ D, StarProjection.IsTypeII1Factor _ D :=
    ⟨_, isTypeII1Factor_of_starAlgEquiv (gnsStarAlgEquiv hτ_faith hτ_approx) hTB₁⟩
  have hA_eq : subfactorIndex A₀ A₁ = gnsBasicConstructionIndex hcondA.1 hcondA.2.1 hcondA.2.2 := by
    unfold subfactorIndex; split_ifs with h
    · rfl
    · exact (h hcondA).elim
  have hB_eq : subfactorIndex B₀ B₁ = gnsBasicConstructionIndex hcondB.1 hcondB.2.1 hcondB.2.2 := by
    unfold subfactorIndex; split_ifs with h
    · rfl
    · exact (h hcondB).elim
  rw [hA_eq, hB_eq]
  rw [gnsBasicConstructionIndex_eq_of_tracial hB hcondB.2.1 hcondB.2.2 hΩ hLe hT₀g hT₁g
      (gnsStarAlgEquiv hτ_faith hτ_approx)
      (fun x ↦ (mem_gnsSubfactorVNA_gnsStarAlgEquiv_iff hB hτ_tr hτ_faith hτ_approx x).symm)]
  exact gnsBasicConstructionIndex_eq_of_tracial hA hcondA.2.1 hcondA.2.2 hΩ hLe hT₀g hT₁g
    (Φ.trans (gnsStarAlgEquiv hτ_faith hτ_approx))
    fun x ↦ by
      rw [StarAlgEquiv.trans_apply,
        mem_gnsSubfactorVNA_gnsStarAlgEquiv_iff hB hτ_tr hτ_faith hτ_approx]
      exact (hΦ x).symm

end SubfactorIndex

/-! ### Section 2: Markov Trace and Next-Step Basic Construction -/

section MarkovAndNextStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Markov trace property on the basic construction**: for Type $\mathrm{II}_1$ factors
$N \le M$ with tracial cyclic vector $\Omega$ and projection-finite basic construction
$M_2 = (J N J)'$ with unique tracial state $\tau_2$, letting $\beta =
(\mathrm{Re}(\tau_2(e_1)))^{-1}$:
$1 \le \beta$, $\tau_2(e_1) = \beta^{-1}$, $\tau_2|_M = \tau_\Omega$, and
$\tau_2(x e_1) = \beta^{-1} \tau_\Omega(x)$ for every $x \in M$. -/
theorem markovTrace_basicConstructionVNA {N M : VonNeumannAlgebra H} {Ω : H}
    (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    {D₀ : N → ℝ≥0∞} {D₁ : M → ℝ≥0∞}
    (hT₀ : StarProjection.IsTypeII1Factor N D₀) (hT₁ : StarProjection.IsTypeII1Factor M D₁)
    {τ₂ : basicConstructionVNA hΩ hNM →ₚ[ℂ] ℂ}
    (hτ₂_tr : τ₂.IsTracialState) (hτ₂_faith : τ₂.IsFaithful) :
    let e₁ : basicConstructionVNA hΩ hNM :=
      ⟨basicConstructionProj hΩ hNM, basicConstructionProj_mem_basicConstructionVNA hΩ hNM⟩
    let β : ℝ := ((τ₂ e₁).re)⁻¹
    1 ≤ β ∧
      τ₂ e₁ = ((β : ℂ)⁻¹) ∧
      (∀ x : M, τ₂ ⟨x.1, le_basicConstructionVNA hΩ hNM x.2⟩ = vectorTrace M Ω x) ∧
      (∀ x : M, τ₂ (⟨x.1, le_basicConstructionVNA hΩ hNM x.2⟩ * e₁) =
        ((β : ℂ)⁻¹) * vectorTrace M Ω x) := by
  intro e₁ β
  have he₁_proj : IsStarProjection e₁ :=
    ⟨Subtype.ext (isStarProjection_basicConstructionProj hΩ hNM).1.eq,
      Subtype.ext (isStarProjection_basicConstructionProj hΩ hNM).2.star_eq⟩
  have hnn := positiveLinearMap_map_proj_nonneg_im_zero τ₂ he₁_proj
  have hre_pos : 0 < (τ₂ e₁).re := by
    refine lt_of_le_of_ne hnn.1 fun h0 ↦ ?_
    have hτ0 : τ₂ (star e₁ * e₁) = 0 := by
      rw [he₁_proj.2.star_eq, he₁_proj.1.eq]; exact Complex.ext h0.symm hnn.2
    exact basicConstructionProj_ne_zero hΩ hNM (congrArg Subtype.val (hτ₂_faith e₁ hτ0))
  have hre_le : (τ₂ e₁).re ≤ 1 := by
    have h1 : IsStarProjection (1 : basicConstructionVNA hΩ hNM) :=
      ⟨by change (1 : _) * 1 = 1; exact one_mul 1, by change star (1 : _) = 1; exact star_one _⟩
    have hle := positiveLinearMap_re_le_of_projLe τ₂ he₁_proj h1
      (StarProjection.projLe_iff.mpr (mul_one e₁))
    rw [hτ₂_tr.map_one, Complex.one_re] at hle; exact hle
  have h1β : 1 ≤ β := (one_le_inv₀ hre_pos).mpr hre_le
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one h1β
  have hτe₁ : τ₂ e₁ = ((β : ℂ)⁻¹) := by
    apply Complex.ext
    · simp only [β, Complex.inv_re, Complex.ofReal_re, Complex.normSq_ofReal]
      field_simp [hre_pos.ne']
    · simp only [hnn.2, Complex.inv_im, Complex.ofReal_im, neg_zero, zero_div]
  have hτ₂_M : ∀ x : M, τ₂ ⟨x.1, le_basicConstructionVNA hΩ hNM x.2⟩ = vectorTrace M Ω x := fun x ↦
    congrArg (fun f : M →ₚ[ℂ] ℂ ↦ f x) (eq_of_isTracialState_of_isTypeII1Factor hT₁
      (isTracialState_pullbackPositiveLinearMap (inclusion (le_basicConstructionVNA hΩ hNM)) hτ₂_tr)
      hΩ.isTracialState_vectorTrace)
  let ιN : N →⋆ₐ[ℂ] basicConstructionVNA hΩ hNM :=
    inclusion (hNM.trans (le_basicConstructionVNA hΩ hNM))
  have hcomm_N : ∀ a : N, ιN a * e₁ = e₁ * ιN a := fun a ↦
    Subtype.ext (mem_commutant_iff.mp (basicConstructionProj_mem_commutant hΩ hNM) a.1 a.2)
  let φ : N →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀
      ({ toFun := fun a ↦ (β : ℂ) * τ₂ (ιN a * e₁)
         map_add' := fun a b ↦ by rw [map_add, add_mul, map_add, mul_add]
         map_smul' := fun c a ↦ by
           simp only [map_smul, smul_mul_assoc, RingHom.id_apply, smul_eq_mul]; ring } : N →ₗ[ℂ] ℂ)
      fun a ha ↦ by
        rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at ha; rcases ha with ⟨b, rfl⟩
        have hsq : ιN (star b * b) * e₁ = star (ιN b * e₁) * (ιN b * e₁) := by
          rw [map_mul ιN (star b) b, map_star ιN b, star_mul, he₁_proj.2.star_eq]
          calc star (ιN b) * ιN b * e₁ = star (ιN b) * ιN b * (e₁ * e₁) := by rw [he₁_proj.1.eq]
            _ = star (ιN b) * (ιN b * e₁) * e₁ := by simp only [mul_assoc]
            _ = star (ιN b) * (e₁ * ιN b) * e₁ := by rw [hcomm_N b]
            _ = (star (ιN b) * e₁) * (ιN b * e₁) := by simp only [mul_assoc]
            _ = (e₁ * star (ιN b)) * (ιN b * e₁) := by
                  rw [← map_star ιN b, hcomm_N (star b), map_star ιN b]
        change 0 ≤ (β : ℂ) * τ₂ (ιN (star b * b) * e₁); rw [hsq]
        exact mul_nonneg (Complex.zero_le_real.mpr hβ_pos.le)
          (τ₂.map_nonneg (star_mul_self_nonneg _))
  have hφ_tr : φ.IsTracialState :=
    ⟨by change (β : ℂ) * τ₂ (ιN 1 * e₁) = 1
        rw [map_one, one_mul, hτe₁, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hβ_pos.ne')],
     fun a b ↦ by
        change (β : ℂ) * τ₂ (ιN (a * b) * e₁) = (β : ℂ) * τ₂ (ιN (b * a) * e₁)
        rw [map_mul ιN a b, map_mul ιN b a, mul_assoc (ιN a), hτ₂_tr.map_mul_comm (ιN a),
          mul_assoc, ← hcomm_N a, ← mul_assoc]⟩
  have hφ_eq := eq_of_isTracialState_of_isTypeII1Factor hT₀ hφ_tr
    (isTracialState_pullbackPositiveLinearMap (inclusion hNM) hΩ.isTracialState_vectorTrace)
  have hmarkov_N : ∀ a : N, τ₂ (ιN a * e₁) = ((β : ℂ)⁻¹) * vectorTrace M Ω (inclusion hNM a) := by
    intro a
    have h : (β : ℂ) * τ₂ (ιN a * e₁) = vectorTrace M Ω (inclusion hNM a) :=
      congrArg (fun f : N →ₚ[ℂ] ℂ ↦ f a) hφ_eq
    have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_pos.ne'
    calc τ₂ (ιN a * e₁) = ((β : ℂ)⁻¹) * ((β : ℂ) * τ₂ (ιN a * e₁)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hβ0, one_mul]
      _ = ((β : ℂ)⁻¹) * vectorTrace M Ω (inclusion hNM a) := by rw [h]
  refine ⟨h1β, hτe₁, hτ₂_M, fun x ↦ ?_⟩
  let x₂ : basicConstructionVNA hΩ hNM := ⟨x.1, le_basicConstructionVNA hΩ hNM x.2⟩
  have hcov : e₁ * x₂ * e₁ = ιN (tracialCondExp hΩ hNM x) * e₁ :=
    Subtype.ext (basicConstructionProj_mul_mul_basicConstructionProj hΩ hNM x)
  calc τ₂ (x₂ * e₁) = τ₂ ((x₂ * e₁) * e₁) := by rw [mul_assoc, he₁_proj.1.eq]
    _ = τ₂ (e₁ * x₂ * e₁) := by rw [hτ₂_tr.map_mul_comm (x₂ * e₁) e₁, mul_assoc]
    _ = τ₂ (ιN (tracialCondExp hΩ hNM x) * e₁) := by rw [hcov]
    _ = ((β : ℂ)⁻¹) * vectorTrace M Ω (inclusion hNM (tracialCondExp hΩ hNM x)) := hmarkov_N _
    _ = ((β : ℂ)⁻¹) * vectorTrace M Ω x := by rw [vectorTrace_tracialCondExp]

private lemma one_le_basicConstructionIndex {N M : VonNeumannAlgebra H} {Ω : H}
    (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    {D₀ : N → ℝ≥0∞} {D₁ : M → ℝ≥0∞}
    (hT₀ : StarProjection.IsTypeII1Factor N D₀) (hT₁ : StarProjection.IsTypeII1Factor M D₁) :
    1 ≤ basicConstructionIndex hΩ hNM ⟨D₀, hT₀⟩ ⟨D₁, hT₁⟩ := by
  by_cases hfin : StarProjection.IsProjectionFinite (basicConstructionVNA hΩ hNM)
  · obtain ⟨D₂, hT₂⟩ := exists_isTypeII1Factor_basicConstructionVNA hΩ hNM hT₀ hT₁ hfin
    obtain ⟨τ₂, hτ₂_tr, hτ₂_faith, _, _⟩ :=
      exists_normal_faithful_tracialState_of_isTypeII1Factor hT₂
    rw [basicConstructionIndex_eq_of_fin hΩ hNM ⟨D₀, hT₀⟩ ⟨D₁, hT₁⟩ hfin hτ₂_tr]
    obtain ⟨h1β, _, _, _⟩ :=
      markovTrace_basicConstructionVNA hΩ hNM hT₀ hT₁ hτ₂_tr hτ₂_faith
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h1β
  · rw [basicConstructionIndex_eq_top_of_not_fin hΩ hNM ⟨D₀, hT₀⟩ ⟨D₁, hT₁⟩ hfin]; exact le_top

/-- Lower bound $1 \le [A_1 : A_0]$ for all concrete von Neumann algebras $A_0, A_1$. -/
theorem one_le_subfactorIndex (A₀ A₁ : VonNeumannAlgebra H) :
    1 ≤ subfactorIndex A₀ A₁ := by
  unfold subfactorIndex; split_ifs with h
  · obtain ⟨τ, hτ_tr, hτ_faith, _, hτ_approx⟩ :=
      exists_normal_faithful_tracialState_of_isTypeII1Factor h.2.2.choose_spec
    let eG₀ := gnsSubfactorStarAlgEquiv h.1 hτ_tr hτ_faith hτ_approx
    let eG₁ := gnsStarAlgEquiv hτ_faith hτ_approx
    let D₀g : gnsSubfactorVNA h.1 hτ_tr hτ_faith hτ_approx → ℝ≥0∞ := fun y ↦
      h.2.1.choose (eG₀.symm y)
    let D₁g : gnsVonNeumannAlgebra hτ_faith hτ_approx → ℝ≥0∞ := fun y ↦
      h.2.2.choose (eG₁.symm y)
    have hT₀g : StarProjection.IsTypeII1Factor _ D₀g :=
      isTypeII1Factor_of_starAlgEquiv eG₀ h.2.1.choose_spec
    have hT₁g : StarProjection.IsTypeII1Factor _ D₁g :=
      isTypeII1Factor_of_starAlgEquiv eG₁ h.2.2.choose_spec
    rw [gnsBasicConstructionIndex_eq_of_tracial h.1 h.2.1 h.2.2
        (isTracialCyclicVector_gnsVector hτ_tr hτ_faith hτ_approx)
        (gnsSubfactorVNA_le h.1 hτ_tr hτ_faith hτ_approx) ⟨D₀g, hT₀g⟩ ⟨D₁g, hT₁g⟩ eG₁
        (fun x ↦ (mem_gnsSubfactorVNA_gnsStarAlgEquiv_iff h.1 hτ_tr hτ_faith hτ_approx x).symm)]
    exact one_le_basicConstructionIndex (isTracialCyclicVector_gnsVector hτ_tr hτ_faith hτ_approx)
      (gnsSubfactorVNA_le h.1 hτ_tr hτ_faith hτ_approx) hT₀g hT₁g
  · exact le_top

private lemma continuous_wot_finset_sum {n : ℕ} (η : Fin n → H) (A : H →L[ℂ] H) :
    Continuous (fun T : H →WOT[ℂ] H ↦
      ∑ j : Fin n, ⟪η j, ContinuousLinearMapWOT.toCLM T (A (η j))⟫_ℂ) := by
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (ContinuousLinearMapWOT.continuous_dual_apply (A (η j))
      (InnerProductSpace.toDual ℂ H (η j))).add ih

private lemma inner_eq_zero_of_orth_subalgebra {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {S : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hSM : (S : Set (H →L[ℂ] H)) ⊆ (M : Set (H →L[ℂ] H)))
    (hSbic : (S : Set (H →L[ℂ] H)).centralizer.centralizer = (M : Set (H →L[ℂ] H)))
    {M' : VonNeumannAlgebra K} {Ω' : K} (hΩ' : IsTracialCyclicVector M' Ω')
    (Φ : M →⋆ₐ[ℂ] M') (hΦ_surj : Function.Surjective Φ) (hΦ_norm : ∀ y : M, ‖(Φ y).1‖ ≤ ‖y.1‖)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : M, ‖vectorTrace M' Ω' (Φ x) - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖)
    {u : K} (huS : ∀ t (ht : t ∈ S), ⟪u, (Φ ⟨t, hSM ht⟩).1 Ω'⟫_ℂ = 0)
    (x : M) (hx1 : ‖x.1‖ ≤ 1) : ⟪u, (Φ x).1 Ω'⟫_ℂ = 0 := by
  refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
  by_contra hδ; push Not at hδ
  set δ : ℝ := ‖⟪u, (Φ x).1 Ω'⟫_ℂ‖
  have hdense : DenseRange (fun y : M ↦ (Φ y).1 Ω') :=
    Dense.mono (show Set.range (fun y : M' ↦ y.1 Ω') ⊆ Set.range (fun y : M ↦ (Φ y).1 Ω') from
      fun _ ⟨y, hy⟩ ↦ by obtain ⟨z, rfl⟩ := hΦ_surj y; exact ⟨z, hy⟩) hΩ'.isCyclic.denseRange_orbit
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp hdense u (δ / 4) (by positivity)
  rw [dist_eq_norm] at ha
  obtain ⟨n, η, hη⟩ := happrox (δ / (4 * (‖star a‖ + 1))) (by positivity)
  let F : (H →WOT[ℂ] H) → ℂ := fun T ↦
    ∑ j : Fin n, ⟪η j, ContinuousLinearMapWOT.toCLM T ((star a).1 (η j))⟫_ℂ
  have hF_cont : Continuous F := continuous_wot_finset_sum η (star a).1
  have herr : ∀ y : M, ‖y.1‖ ≤ 1 → ‖⟪u, (Φ y).1 Ω'⟫_ℂ - F (ContinuousLinearMapWOT.ofCLM y.1)‖ <
      δ / 2 := fun y hy1 ↦ by
    have hty : ‖(Φ y).1 Ω'‖ ≤ 1 :=
      ((Φ y).1.le_opNorm Ω').trans (by
        rw [hΩ'.norm_eq_one, mul_one]; exact (hΦ_norm y).trans hy1)
    have h1 : ‖⟪u, (Φ y).1 Ω'⟫_ℂ - vectorTrace M' Ω' (Φ (y * star a))‖ < δ / 4 := by
      have htr : vectorTrace M' Ω' (Φ (y * star a)) = ⟪(Φ a).1 Ω', (Φ y).1 Ω'⟫_ℂ := by
        rw [map_mul, map_star, hΩ'.isTracialState_vectorTrace.map_mul_comm, vectorTrace_apply]
        change ⟪Ω', (star (Φ a).1 * (Φ y).1) Ω'⟫_ℂ = _
        rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, star_star]
      rw [htr, ← inner_sub_left]
      calc ‖⟪u - (Φ a).1 Ω', (Φ y).1 Ω'⟫_ℂ‖ ≤ ‖u - (Φ a).1 Ω'‖ * ‖(Φ y).1 Ω'‖ :=
              norm_inner_le_norm _ _
        _ ≤ ‖u - (Φ a).1 Ω'‖ * 1 := mul_le_mul_of_nonneg_left hty (norm_nonneg _)
        _ < δ / 4 := by rw [mul_one]; exact ha
    have h2 : ‖vectorTrace M' Ω' (Φ (y * star a)) - F (ContinuousLinearMapWOT.ofCLM y.1)‖ ≤
        δ / 4 := by
      have hy1' : ‖y‖ ≤ 1 := hy1
      calc _ ≤ (δ / (4 * (‖star a‖ + 1))) * ‖y * star a‖ := hη (y * star a)
        _ ≤ (δ / (4 * (‖star a‖ + 1))) * (1 * (‖star a‖ + 1)) := by
              gcongr
              exact (norm_mul_le y (star a)).trans
                (mul_le_mul hy1' (by linarith) (norm_nonneg _) zero_le_one)
        _ = δ / 4 := by field_simp
    have htri := norm_add_le (⟪u, (Φ y).1 Ω'⟫_ℂ - vectorTrace M' Ω' (Φ (y * star a)))
      (vectorTrace M' Ω' (Φ (y * star a)) - F (ContinuousLinearMapWOT.ofCLM y.1))
    rw [sub_add_sub_cancel] at htri; linarith
  have hx_mem : ContinuousLinearMapWOT.ofCLM x.1 ∈
      closure (ContinuousLinearMapWOT.ofCLM ''
        ((S : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)) := by
    rw [S.closure_image_ofCLM_inter_closedBall, hSbic]
    exact ⟨x.1, ⟨x.2, by simpa only [Metric.mem_closedBall, dist_zero_right] using hx1⟩, rfl⟩
  have hFx : ‖F (ContinuousLinearMapWOT.ofCLM x.1)‖ ≤ δ / 2 := by
    refine closure_minimal ?_ (isClosed_le (continuous_norm.comp hF_cont) continuous_const) hx_mem
    rintro _ ⟨t, ⟨htS, ht1⟩, rfl⟩
    have ht1' : ‖(⟨t, hSM htS⟩ : M).1‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using ht1
    have h := herr ⟨t, hSM htS⟩ ht1'
    rw [huS t htS, zero_sub, norm_neg] at h; exact h.le
  have htri : δ ≤ ‖⟪u, (Φ x).1 Ω'⟫_ℂ - F (ContinuousLinearMapWOT.ofCLM x.1)‖ +
      ‖F (ContinuousLinearMapWOT.ofCLM x.1)‖ := by
    simpa only [δ] using
      norm_le_norm_sub_add ⟪u, (Φ x).1 Ω'⟫_ℂ (F (ContinuousLinearMapWOT.ofCLM x.1))
  linarith [herr x hx1]

/-- If a surjective contractive `⋆`-algebra homomorphism from a von Neumann algebra $M$ onto
$M'$ is normal with respect to a tracial cyclic vector $\Omega'$ of $M'$ and sends a
von Neumann generating set $U \subseteq M$ into a subalgebra $A \le M'$, then $A = M'$. -/
theorem adjoin_image_eq_of_normal {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {U : Set (H →L[ℂ] H)}
    (hUM : U ⊆ (M : Set (H →L[ℂ] H))) (hUgen : adjoin U = M)
    {M' : VonNeumannAlgebra K} {Ω' : K} (hΩ' : IsTracialCyclicVector M' Ω')
    (Φ : M →⋆ₐ[ℂ] M') (hΦ_surj : Function.Surjective Φ) (hΦ_norm : ∀ y : M, ‖(Φ y).1‖ ≤ ‖y.1‖)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : M, ‖vectorTrace M' Ω' (Φ x) - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖)
    {A : VonNeumannAlgebra K} (hAM : A ≤ M')
    (hUA : ∀ x (hx : x ∈ U), (Φ ⟨x, hUM hx⟩).1 ∈ A) : A = M' := by
  apply le_antisymm hAM
  let S : StarSubalgebra ℂ (H →L[ℂ] H) := StarAlgebra.adjoin ℂ U
  have hSM : (S : Set (H →L[ℂ] H)) ⊆ (M : Set (H →L[ℂ] H)) := StarAlgebra.adjoin_le hUM
  have hSbic : (S : Set (H →L[ℂ] H)).centralizer.centralizer = (M : Set (H →L[ℂ] H)) := by
    have h1 : adjoin (S : Set (H →L[ℂ] H)) = M := le_antisymm
      ((GaloisConnection.le_iff_le VonNeumannAlgebra.gc).mpr hSM)
      (by rw [← hUgen]; exact adjoin_mono (StarAlgebra.subset_adjoin ℂ U))
    have hstarS : (S : Set (H →L[ℂ] H)) ∪ star (S : Set (H →L[ℂ] H)) = (S : Set (H →L[ℂ] H)) :=
      Set.union_eq_left.mpr fun X (hX : star X ∈ S) ↦ by
        have h := star_mem hX; rw [star_star] at h; exact h
    have h := congrArg SetLike.coe h1; rwa [coe_adjoin, hstarS] at h
  have hSA : ∀ s (hs : s ∈ S), (Φ ⟨s, hSM hs⟩).1 ∈ A := fun s hs ↦ by
    have hmem : ∀ t ∈ S, ∃ ht : t ∈ M, (Φ ⟨t, ht⟩).1 ∈ A := fun t ht ↦ by
      refine StarAlgebra.adjoin_induction ?_ ?_ ?_ ?_ ?_ ht
      · intro x hxU; exact ⟨hUM hxU, hUA x hxU⟩
      · intro c; exact ⟨M.algebraMap_mem c, by
          have h1 : (⟨algebraMap ℂ (H →L[ℂ] H) c, M.algebraMap_mem c⟩ : M) = algebraMap ℂ M c := rfl
          rw [h1, show Φ (algebraMap ℂ M c) = algebraMap ℂ M' c from Φ.toAlgHom.commutes c]
          exact A.algebraMap_mem c⟩
      · intro x y _ _ ⟨hx, hxA⟩ ⟨hy, hyA⟩
        exact ⟨M.add_mem hx hy, by
          have h1 : (⟨x + y, M.add_mem hx hy⟩ : M) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
          rw [h1, show Φ (⟨x, hx⟩ + ⟨y, hy⟩) = Φ ⟨x, hx⟩ + Φ ⟨y, hy⟩ from
            Φ.toAlgHom.map_add ⟨x, hx⟩ ⟨y, hy⟩]
          exact A.add_mem hxA hyA⟩
      · intro x y _ _ ⟨hx, hxA⟩ ⟨hy, hyA⟩
        exact ⟨M.mul_mem hx hy, by
          have h1 : (⟨x * y, M.mul_mem hx hy⟩ : M) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
          rw [h1, show Φ (⟨x, hx⟩ * ⟨y, hy⟩) = Φ ⟨x, hx⟩ * Φ ⟨y, hy⟩ from
            Φ.toAlgHom.map_mul ⟨x, hx⟩ ⟨y, hy⟩]
          exact A.mul_mem hxA hyA⟩
      · intro x _ ⟨hx, hxA⟩
        exact ⟨star_mem hx, by
          have h1 : (⟨star x, star_mem hx⟩ : M) = star ⟨x, hx⟩ := rfl
          rw [h1, map_star]; exact star_mem hxA⟩
    exact (hmem s hs).2
  have hsub_top : A.cyclicSubspace Ω' = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro u hu; rw [Submodule.mem_bot]
    have huS : ∀ t (ht : t ∈ S), ⟪u, (Φ ⟨t, hSM ht⟩).1 Ω'⟫_ℂ = 0 := fun t ht ↦
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hu _
        (apply_mem_cyclicSubspace (hSA t ht) Ω'))
    have horth : ∀ x : M, ⟪u, (Φ x).1 Ω'⟫_ℂ = 0 := fun x ↦ by
      set r : ℝ := ‖x.1‖ + 1; have hr : 0 < r := by positivity
      have hxs : ‖(((r⁻¹ : ℝ) : ℂ) • x).1‖ ≤ 1 := by
        change ‖((r⁻¹ : ℝ) : ℂ) • x.1‖ ≤ 1
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        calc r⁻¹ * ‖x.1‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hr.le)
          _ = 1 := inv_mul_cancel₀ hr.ne'
      have hx_eq : x = (r : ℂ) • (((r⁻¹ : ℝ) : ℂ) • x) := by
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
      rw [hx_eq, show Φ ((r : ℂ) • (((r⁻¹ : ℝ) : ℂ) • x)) =
          (r : ℂ) • Φ (((r⁻¹ : ℝ) : ℂ) • x) from Φ.toAlgHom.toLinearMap.map_smul _ _]
      change ⟪u, (r : ℂ) • (Φ (((r⁻¹ : ℝ) : ℂ) • x)).1 Ω'⟫_ℂ = 0
      rw [inner_smul_right,
        inner_eq_zero_of_orth_subalgebra hSM hSbic hΩ' Φ hΦ_surj hΦ_norm happrox huS _ hxs,
          mul_zero]
    have hdense : DenseRange (fun y : M ↦ (Φ y).1 Ω') :=
      Dense.mono (show Set.range (fun y : M' ↦ y.1 Ω') ⊆ Set.range (fun y : M ↦ (Φ y).1 Ω') from
        fun _ ⟨y, hy⟩ ↦ by obtain ⟨z, rfl⟩ := hΦ_surj y; exact ⟨z, hy⟩)
        hΩ'.isCyclic.denseRange_orbit
    have hu0 : ⟪u, u⟫_ℂ = 0 :=
      (show Set.EqOn (fun v : K ↦ ⟪u, v⟫_ℂ) (fun _ ↦ (0 : ℂ)) (Set.range fun y : M ↦ (Φ y).1 Ω')
        from fun _ ⟨x, hx⟩ ↦ hx ▸ horth x).closure
        (Continuous.inner continuous_const continuous_id) continuous_const (hdense u)
    exact inner_self_eq_zero.mp hu0
  intro T hT
  have hE := tracialCondExp_apply_vec hΩ' hAM ⟨T, hT⟩
  have hP : (A.cyclicSubspace Ω').starProjection (T Ω') = T Ω' :=
    Submodule.starProjection_eq_self_iff.mpr (by rw [hsub_top]; trivial)
  rw [hP] at hE
  have heq : (tracialCondExp hΩ' hAM ⟨T, hT⟩).1 = T := sub_eq_zero.mp (hΩ'.isSeparatingVector
    (M'.sub_mem (hAM (tracialCondExp hΩ' hAM ⟨T, hT⟩).2) hT) (by rw [sub_apply, hE, sub_self]))
  rw [← heq]; exact (tracialCondExp hΩ' hAM ⟨T, hT⟩).2

private lemma tracialCondExp_eq_smul_one_of_markov {M₁ M₂ : VonNeumannAlgebra H} {Ω : H}
    (hΩ : IsTracialCyclicVector M₂ Ω) (hLe : M₁ ≤ M₂) (e₁ : M₂) (β : ℝ)
    (hmarkov : ∀ a : M₁,
      vectorTrace M₂ Ω (inclusion hLe a * e₁) = ((β : ℂ)⁻¹) * vectorTrace M₂ Ω (inclusion hLe a)) :
    tracialCondExp hΩ hLe e₁ = ((β : ℂ)⁻¹) • 1 := by
  have horb : ∀ a : M₁,
      ⟪cyclicLeftMul Ω a (tracialCyclicVec M₁ Ω),
        ⟨(tracialCondExp hΩ hLe e₁).1 Ω,
          apply_mem_cyclicSubspace (tracialCondExp hΩ hLe e₁).2 Ω⟩⟫_ℂ =
      ⟪cyclicLeftMul Ω a (tracialCyclicVec M₁ Ω),
        ⟨(((β : ℂ)⁻¹) • (1 : M₁)).1 Ω,
          apply_mem_cyclicSubspace (((β : ℂ)⁻¹) • (1 : M₁)).2 Ω⟩⟫_ℂ := fun a ↦ by
    change ⟪((cyclicLeftMul Ω a (tracialCyclicVec M₁ Ω) : M₁.cyclicSubspace Ω) : H),
        (tracialCondExp hΩ hLe e₁).1 Ω⟫_ℂ =
      ⟪((cyclicLeftMul Ω a (tracialCyclicVec M₁ Ω) : M₁.cyclicSubspace Ω) : H),
        (((β : ℂ)⁻¹) • (1 : M₁)).1 Ω⟫_ℂ
    rw [cyclicLeftMul_apply_coe, tracialCyclicVec_coe]
    have hL : ⟪a.1 Ω, (tracialCondExp hΩ hLe e₁).1 Ω⟫_ℂ =
        vectorTrace M₂ Ω (inclusion hLe (star a * tracialCondExp hΩ hLe e₁)) := by
      rw [vectorTrace_apply]
      symm
      change ⟪Ω, (star a.1 * (tracialCondExp hΩ hLe e₁).1) Ω⟫_ℂ = _
      rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, star_star]
    have hR : ⟪a.1 Ω, (((β : ℂ)⁻¹) • (1 : M₁)).1 Ω⟫_ℂ =
        ((β : ℂ)⁻¹) * vectorTrace M₂ Ω (inclusion hLe (star a)) := by
      rw [vectorTrace_apply]
      change ⟪a.1 Ω, ((β : ℂ)⁻¹) • Ω⟫_ℂ = ((β : ℂ)⁻¹) * ⟪Ω, (star a.1) Ω⟫_ℂ
      rw [inner_smul_right, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    rw [hL, hR, ← tracialCondExp_mul_left hΩ hLe (star a) e₁, vectorTrace_tracialCondExp hΩ hLe,
      hmarkov (star a)]
  have hvec_eq : (tracialCondExp hΩ hLe e₁).1 Ω = (((β : ℂ)⁻¹) • (1 : M₁)).1 Ω :=
    congrArg Subtype.val (eq_of_inner_cyclicSubspace_orbit horb)
  exact Subtype.ext (sub_eq_zero.mp (hΩ.isSeparatingVector
    (M₂.sub_mem (hLe (tracialCondExp hΩ hLe e₁).2) (hLe (((β : ℂ)⁻¹) • (1 : M₁)).2))
    (by rw [sub_apply, hvec_eq, sub_self])))

private lemma dense_span_basicConstruction_abstract {M₁ M₂ : VonNeumannAlgebra H} {Ω : H}
    (hΩ : IsTracialCyclicVector M₂ Ω) (hLe : M₁ ≤ M₂) (hfac : M₂.IsFactor)
    (e₁ : M₂) (he₁_star : star e₁ = e₁) (he₁_ne : e₁ ≠ 0)
    (hgen : adjoin ((M₁ : Set (H →L[ℂ] H)) ∪ {e₁.1}) = M₂)
    (hcov : ∀ a : M₁, ∃ ea : M₁, e₁ * inclusion hLe a * e₁ = inclusion hLe ea * e₁ ∧
      inclusion hLe ea * e₁ = e₁ * inclusion hLe ea) :
    (Submodule.span ℂ {v : H | ∃ a b : M₁,
      v = (inclusion hLe a * e₁ * inclusion hLe b).1 Ω}).topologicalClosure = ⊤ := by
  let ι : M₁ →⋆ₐ[ℂ] M₂ := inclusion hLe
  let K₀ : Submodule ℂ H :=
    Submodule.span ℂ {v : H | ∃ a b : M₁, v = (ι a * e₁ * ι b).1 Ω}
  let K : Submodule ℂ H := K₀.topologicalClosure
  let P : H →L[ℂ] H := K.starProjection
  have hP_star : star P = P := isStarProjection_starProjection.2.star_eq
  have hinv_to_comm : ∀ T : H →L[ℂ] H,
      (∀ v ∈ K₀, T v ∈ K₀) → (∀ v ∈ K₀, (star T) v ∈ K₀) → T * P = P * T := fun T hT hTs ↦ by
    have hcl : ∀ (U : H →L[ℂ] H), (∀ v ∈ K₀, U v ∈ K₀) → ∀ v ∈ K, U v ∈ K := fun U hU v hv ↦
      closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hU w hw)
        (image_closure_subset_closure_image U.continuous ⟨v, hv, rfl⟩)
    have hcomm : T * P = P * T * P := ContinuousLinearMap.ext fun v ↦
      (Submodule.starProjection_eq_self_iff.mpr
        (hcl T hT _ (Submodule.starProjection_apply_mem K v))).symm
    have hcomm_s : star T * P = P * star T * P := ContinuousLinearMap.ext fun v ↦
      (Submodule.starProjection_eq_self_iff.mpr
        (hcl (star T) hTs _ (Submodule.starProjection_apply_mem K v))).symm
    have h2 := congrArg star hcomm_s
    simp only [star_mul, star_star, hP_star, mul_assoc] at h2
    rw [hcomm, mul_assoc, ← h2]
  have hleft_inv : ∀ y : M₂, (∀ a b : M₁, ∃ a' b' : M₁, y * (ι a * e₁ * ι b) = ι a' * e₁ * ι b') →
      ∀ v ∈ K₀, y.1 v ∈ K₀ := fun y hy v hv ↦ by
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact K₀.zero_mem)
      (fun u w _ _ hu hw ↦ by rw [map_add]; exact K₀.add_mem hu hw)
      (fun c u _ hu ↦ by rw [map_smul]; exact K₀.smul_mem c hu) hv
    rintro _ ⟨a, b, rfl⟩; obtain ⟨a', b', hab'⟩ := hy a b
    change (y * (ι a * e₁ * ι b)).1 Ω ∈ K₀; rw [hab']; exact Submodule.subset_span ⟨a', b', rfl⟩
  have hright_inv : ∀ y : M₂,
      (∀ a b : M₁, ∃ a' b' : M₁, (ι a * e₁ * ι b) * y = ι a' * e₁ * ι b') →
      ∀ v ∈ K₀, tracialRightMul hΩ y v ∈ K₀ := fun y hy v hv ↦ by
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact K₀.zero_mem)
      (fun u w _ _ hu hw ↦ by rw [map_add]; exact K₀.add_mem hu hw)
      (fun c u _ hu ↦ by rw [map_smul]; exact K₀.smul_mem c hu) hv
    rintro _ ⟨a, b, rfl⟩; obtain ⟨a', b', hab'⟩ := hy a b
    rw [tracialRightMul_apply_orbit hΩ y (ι a * e₁ * ι b)]
    change ((ι a * e₁ * ι b) * y).1 Ω ∈ K₀; rw [hab']; exact Submodule.subset_span ⟨a', b', rfl⟩
  have hcomm_adjoin : ∀ (Q : H →L[ℂ] H) (S : Set (H →L[ℂ] H)),
      (∀ X ∈ S, X * Q = Q * X ∧ star X * Q = Q * star X) → Q ∈ (adjoin S).commutant := by
    intro Q S hS
    have hQ : Q ∈ (S ∪ star S).centralizer := by
      rintro X (hX | (hX : star X ∈ S))
      · exact (hS X hX).1
      · simpa only [star_star] using (hS (star X) hX).2
    rw [mem_commutant_iff]; intro Y hY
    have hY' : Y ∈ (S ∪ star S).centralizer.centralizer := by rwa [← coe_adjoin]
    exact (hY' Q hQ).symm
  have hcov_L : ∀ a b : M₁, ∃ a' b' : M₁, e₁ * (ι a * e₁ * ι b) = ι a' * e₁ * ι b' := fun a b ↦ by
    obtain ⟨ea, hea, _⟩ := hcov a
    exact ⟨ea, b, by rw [← mul_assoc e₁, ← mul_assoc e₁, hea]⟩
  have hcov_R : ∀ a b : M₁, ∃ a' b' : M₁, (ι a * e₁ * ι b) * e₁ = ι a' * e₁ * ι b' := fun a b ↦ by
    obtain ⟨eb, heb, hcomm⟩ := hcov b
    exact ⟨a, eb, by rw [mul_assoc (ι a), mul_assoc (ι a), heb, hcomm, ← mul_assoc]⟩
  have hP_comm_left : ∀ X ∈ (M₁ : Set (H →L[ℂ] H)) ∪ {e₁.1}, X * P = P * X := by
    rintro X (hX | rfl)
    · exact hinv_to_comm X
        (hleft_inv (ι ⟨X, hX⟩) fun a b ↦ ⟨⟨X, hX⟩ * a, b, by rw [map_mul]; simp only [mul_assoc]⟩)
        (hleft_inv (ι (star ⟨X, hX⟩)) fun a b ↦
          ⟨star ⟨X, hX⟩ * a, b, by rw [map_mul]; simp only [mul_assoc]⟩)
    · exact hinv_to_comm e₁.1 (hleft_inv e₁ hcov_L) (by
        change ∀ v ∈ K₀, (star e₁).1 v ∈ K₀; rw [he₁_star]; exact hleft_inv e₁ hcov_L)
  have hP_comm_right : ∀ X ∈ (M₁ : Set (H →L[ℂ] H)) ∪ {e₁.1},
      X * tomitaConj hΩ P = tomitaConj hΩ P * X := by
    have hswap : ∀ y : M₂, tracialRightMul hΩ (star y) * P = P * tracialRightMul hΩ (star y) →
        y.1 * tomitaConj hΩ P = tomitaConj hΩ P * y.1 := fun y hy ↦ by
      rw [tracialRightMul_eq_tomitaConj] at hy
      have hst : star (star y).1 = y.1 := star_star y.1
      rw [hst] at hy
      have h := congrArg (tomitaConj hΩ) hy
      rw [tomitaConj_mul, tomitaConj_mul, tomitaConj_invol] at h; exact h
    have hrm_star : ∀ y : M₂, star (tracialRightMul hΩ (star y)) = tracialRightMul hΩ y :=
      fun y ↦ by
      rw [tracialRightMul_eq_tomitaConj, tracialRightMul_eq_tomitaConj, ← tomitaConj_star]
      have hst : star (star y).1 = y.1 := star_star y.1
      rw [hst]
    rintro X (hX | rfl)
    · refine hswap (ι ⟨X, hX⟩) (hinv_to_comm _
        (hright_inv (star (ι ⟨X, hX⟩)) fun a b ↦ ⟨a, b * star ⟨X, hX⟩, by
          rw [map_mul, map_star, mul_assoc]⟩)
        (by rw [hrm_star]; exact hright_inv (ι ⟨X, hX⟩) fun a b ↦ ⟨a, b * ⟨X, hX⟩, by
          rw [map_mul, mul_assoc]⟩))
    · refine hswap e₁ (hinv_to_comm _
        (hright_inv (star e₁) fun a b ↦ by rw [he₁_star]; exact hcov_R a b)
        (by rw [hrm_star]; exact hright_inv e₁ hcov_R))
  have hstar_closed : ∀ X ∈ (M₁ : Set (H →L[ℂ] H)) ∪ {e₁.1},
      star X ∈ (M₁ : Set (H →L[ℂ] H)) ∪ {e₁.1} := by
    rintro X (hX | rfl)
    · exact Or.inl (star_mem hX)
    · exact Or.inr (congrArg Subtype.val he₁_star)
  have hM₂_comm : M₂.commutant = (adjoin ((M₁ : Set (H →L[ℂ] H)) ∪ {e₁.1})).commutant :=
    congrArg VonNeumannAlgebra.commutant hgen.symm
  have hP_comm : P ∈ M₂.commutant := by
    rw [hM₂_comm]; exact hcomm_adjoin P _ fun X hX ↦ ⟨hP_comm_left X hX,
      hP_comm_left _ (hstar_closed X hX)⟩
  have hJP_comm : tomitaConj hΩ P ∈ M₂.commutant := by
    rw [hM₂_comm]; exact hcomm_adjoin _ _ fun X hX ↦ ⟨hP_comm_right X hX,
      hP_comm_right _ (hstar_closed X hX)⟩
  have hP_mem : P ∈ M₂ := by
    rw [← commutant_commutant M₂, mem_commutant_iff]; intro Q hQ
    rcases (mem_commutant_iff_exists_tracialRightMul hΩ).mp hQ with ⟨y, rfl⟩
    have h := congrArg (tomitaConj hΩ) (mem_commutant_iff.mp hJP_comm (star y).1 (star y).2)
    rw [tomitaConj_mul, tomitaConj_mul, tomitaConj_invol] at h
    have hst : (star y).1 = star y.1 := rfl
    rwa [hst, ← tracialRightMul_eq_tomitaConj] at h
  have hP_center : P ∈ M₂.center := mem_center_iff.mpr ⟨hP_mem, hP_comm⟩
  rw [hfac, mem_bot] at hP_center; rcases hP_center with ⟨c, hc⟩
  have he₁_in_K : e₁.1 Ω ∈ K :=
    Submodule.le_topologicalClosure K₀
      (Submodule.subset_span ⟨1, 1, by rw [map_one, one_mul, mul_one]⟩)
  have he₁_vec_ne : e₁.1 Ω ≠ 0 := fun h0 ↦ he₁_ne (Subtype.ext (hΩ.isSeparatingVector e₁.2 h0))
  have hPe : P (e₁.1 Ω) = e₁.1 Ω := Submodule.starProjection_eq_self_iff.mpr he₁_in_K
  have hc1 : c = 1 := smul_left_injective ℂ he₁_vec_ne (by
    dsimp only
    calc c • e₁.1 Ω = (algebraMap ℂ (H →L[ℂ] H) c) (e₁.1 Ω) := by
            simp only [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
      _ = P (e₁.1 Ω) := by rw [hc]
      _ = e₁.1 Ω := hPe
      _ = 1 • e₁.1 Ω := (one_smul ℂ _).symm)
  have hP1 : P = 1 := by rw [← hc, hc1]; ext v; simp only [Algebra.algebraMap_eq_smul_one, one_smul]
  rw [eq_top_iff]; intro v _
  have hv : P v ∈ K := Submodule.starProjection_apply_mem K v
  rwa [hP1, one_apply_eq_self] at hv

private lemma tlj_proj_relations_abstract {M₁ M₂ : VonNeumannAlgebra H} {Ω : H}
    (hΩ : IsTracialCyclicVector M₂ Ω) (hLe : M₁ ≤ M₂) (hfac : M₂.IsFactor)
    (e₁ : M₂) (he₁_star : star e₁ = e₁) (he₁_ne : e₁ ≠ 0) (β : ℝ)
    (hgen : adjoin ((M₁ : Set (H →L[ℂ] H)) ∪ {e₁.1}) = M₂)
    (hE_e₁ : tracialCondExp hΩ hLe e₁ = ((β : ℂ)⁻¹) • 1)
    (hcov : ∀ a : M₁, ∃ ea : M₁, e₁ * inclusion hLe a * e₁ = inclusion hLe ea * e₁ ∧
      inclusion hLe ea * e₁ = e₁ * inclusion hLe ea) :
    basicConstructionProj hΩ hLe * e₁.1 * basicConstructionProj hΩ hLe =
        ((β : ℂ)⁻¹) • basicConstructionProj hΩ hLe ∧
      e₁.1 * basicConstructionProj hΩ hLe * e₁.1 = ((β : ℂ)⁻¹) • e₁.1 := by
  let ι : M₁ →⋆ₐ[ℂ] M₂ := inclusion hLe
  have he₂e₁e₂ : basicConstructionProj hΩ hLe * e₁.1 * basicConstructionProj hΩ hLe =
      ((β : ℂ)⁻¹) • basicConstructionProj hΩ hLe := by
    rw [basicConstructionProj_mul_mul_basicConstructionProj hΩ hLe e₁, hE_e₁,
      SetLike.val_smul, OneMemClass.coe_one, smul_mul_assoc, one_mul]
  refine ⟨he₂e₁e₂, ?_⟩
  let K₀ : Submodule ℂ H :=
    Submodule.span ℂ {v : H | ∃ a b : M₁, v = (ι a * e₁ * ι b).1 Ω}
  have hK_top := dense_span_basicConstruction_abstract hΩ hLe hfac e₁ he₁_star he₁_ne hgen hcov
  let L : H →L[ℂ] H := e₁.1 * basicConstructionProj hΩ hLe * e₁.1
  let R : H →L[ℂ] H := ((β : ℂ)⁻¹) • e₁.1
  have hon_K₀ : Set.EqOn L R (K₀ : Set H) := by
    intro v hv
    refine Submodule.span_induction ?_ (by rw [map_zero, map_zero])
      (fun u w _ _ hu hw ↦ by rw [map_add, map_add, hu, hw])
      (fun c u _ hu ↦ by rw [map_smul, map_smul, hu]) hv
    rintro _ ⟨a, b, rfl⟩
    obtain ⟨ea, hea, hcomm⟩ := hcov a
    have hcov_ab : e₁ * (ι a * e₁ * ι b) = ι ea * e₁ * ι b := by
      rw [← mul_assoc e₁, ← mul_assoc e₁, hea]
    have hE_prod : tracialCondExp hΩ hLe (ι ea * e₁ * ι b) = ((β : ℂ)⁻¹) • (ea * b) := by
      rw [tracialCondExp_mul_right, tracialCondExp_mul_left, hE_e₁,
        mul_smul_comm, smul_mul_assoc, mul_one]
    change e₁.1 (basicConstructionProj hΩ hLe ((e₁ * (ι a * e₁ * ι b)).1 Ω)) =
      ((β : ℂ)⁻¹) • ((e₁ * (ι a * e₁ * ι b)).1 Ω)
    rw [hcov_ab, basicConstructionProj_def, ← tracialCondExp_apply_vec hΩ hLe, hE_prod]
    change e₁.1 (((β : ℂ)⁻¹) • ((ι ea * ι b).1 Ω)) = ((β : ℂ)⁻¹) • ((ι ea * e₁ * ι b).1 Ω)
    rw [map_smul]; congr 1
    change (e₁ * (ι ea * ι b)).1 Ω = _
    rw [← mul_assoc, ← hcomm]
  have hcl := hon_K₀.closure L.continuous R.continuous
  exact ContinuousLinearMap.ext fun ξ ↦ hcl (by
    have hv : ξ ∈ (K₀.topologicalClosure : Set H) := by rw [hK_top]; trivial
    rwa [Submodule.topologicalClosure_coe] at hv)

private lemma murrayVonNeumannEquiv_of_tlj {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {e₁ e₂ : A} {β : ℝ} (hβ : 0 < β) (he₁ : IsStarProjection e₁)
    (he₂ : IsStarProjection e₂) (h₂₁₂ : e₂ * e₁ * e₂ = ((β : ℂ)⁻¹) • e₂)
    (h₁₂₁ : e₁ * e₂ * e₁ = ((β : ℂ)⁻¹) • e₁) :
    StarProjection.MurrayVonNeumannEquiv e₁ e₂ := by
  have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hsqrt_sq : (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) = (β : ℂ) := by
    norm_cast; rw [← sq, Real.sq_sqrt hβ.le]
  refine ⟨(Real.sqrt β : ℂ) • (e₂ * e₁), ?_, ?_⟩
  · rw [star_smul, star_mul, he₁.2.star_eq, he₂.2.star_eq, RCLike.star_def, Complex.conj_ofReal,
      smul_mul_assoc, mul_smul_comm, smul_smul, hsqrt_sq]
    calc (β : ℂ) • (e₁ * e₂ * (e₂ * e₁)) = (β : ℂ) • (e₁ * (e₂ * e₂) * e₁) := by
          simp only [mul_assoc]
      _ = (β : ℂ) • (((β : ℂ)⁻¹) • e₁) := by rw [he₂.1.eq, h₁₂₁]
      _ = e₁ := by rw [smul_smul, mul_inv_cancel₀ hβ0, one_smul]
  · rw [star_smul, star_mul, he₁.2.star_eq, he₂.2.star_eq, RCLike.star_def, Complex.conj_ofReal,
      smul_mul_assoc, mul_smul_comm, smul_smul, hsqrt_sq]
    calc (β : ℂ) • (e₂ * e₁ * (e₁ * e₂)) = (β : ℂ) • (e₂ * (e₁ * e₁) * e₂) := by
          simp only [mul_assoc]
      _ = (β : ℂ) • (((β : ℂ)⁻¹) • e₂) := by rw [he₁.1.eq, h₂₁₂]
      _ = e₂ := by rw [smul_smul, mul_inv_cancel₀ hβ0, one_smul]

private lemma isProjectionFinite_of_equiv_subproj {M₂ M₃ : VonNeumannAlgebra H}
    (hLe : M₂ ≤ M₃) {D₂ : M₂ → ℝ≥0∞} (hT₂ : StarProjection.IsTypeII1Factor M₂ D₂)
    (hPC₃ : StarProjection.IsProjectionCentral M₃) {e₁ : M₂} (he₁ : IsStarProjection e₁)
    {β : ℝ} (hβ : 0 < β) (hD_e₁ : D₂ e₁ = ENNReal.ofReal β⁻¹)
    (he₁_fin : StarProjection.IsFiniteProjection (inclusion hLe e₁)) :
    StarProjection.IsProjectionFinite M₃ := by
  set n : ℕ := Nat.ceil β; have hn_pos : 0 < n := Nat.ceil_pos.mpr hβ
  have hinv_le : ((n : ℝ≥0∞)⁻¹) ≤ D₂ e₁ := by
    rw [hD_e₁, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn_pos)]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ hβ (Nat.le_ceil β))
  obtain ⟨q, hq_proj, hq_le, hq_dim⟩ := exists_projLe_with_dimension hT₂ he₁ hinv_le
  obtain ⟨v, hv0, hv_star, hv_mul, hv_sum, hv_proj, _⟩ :=
    exists_matrixUnits_of_dimension_inv hT₂ hn_pos hq_proj hq_dim
  let ι : M₂ →⋆ₐ[ℂ] M₃ := inclusion hLe
  have hq_fin : StarProjection.IsFiniteProjection (ι q) :=
    isFiniteProjection_of_projLe he₁_fin
      ⟨by rw [IsIdempotentElem, ← map_mul, hq_proj.1.eq],
        by rw [IsSelfAdjoint, ← map_star, hq_proj.2.star_eq]⟩
      (StarProjection.projLe_iff.mpr (by rw [← map_mul, hq_le.mul_eq]))
  have hf_fin : ∀ i : Fin n, StarProjection.IsFiniteProjection (ι (v i i)) := fun i ↦ by
    have hi_proj : IsStarProjection (ι (v i i)) :=
      ⟨by rw [IsIdempotentElem, ← map_mul, (hv_proj i).1.eq],
        by rw [IsSelfAdjoint, ← map_star, (hv_proj i).2.star_eq]⟩
    refine isFiniteProjection_of_murrayVonNeumannEquiv hq_fin hi_proj ⟨ι (v i ⟨0, hn_pos⟩),
      by rw [← map_star, ← map_mul, hv_star, hv_mul, ite_eq_left rfl, hv0],
      by rw [← map_star, ← map_mul, hv_star, hv_mul, ite_eq_left rfl]⟩
  have hsum_fin := isFiniteProjection_finset_sum_of_isProjectionCentral hPC₃ Finset.univ
    (fun i : Fin n ↦ ι (v i i)) (fun i _ ↦ hf_fin i)
    (fun i _ j _ hij ↦ by rw [← map_mul, hv_mul i i j j, ite_eq_right hij, map_zero])
  rw [StarProjection.isProjectionFinite_iff]
  have hsum_one : ∑ i : Fin n, ι (v i i) = (1 : M₃) := by rw [← map_sum, hv_sum, map_one]
  rwa [hsum_one] at hsum_fin

/-- **Next-step conditional expectation, TLJ relations, Murray–von Neumann equivalence
$e_1 \sim e_2$, and projection-finiteness of the iterated basic construction $M_3$**. -/
theorem nextBasicConstruction_of_markov {M₁ M₂ : VonNeumannAlgebra H} {Ω : H}
    (hΩ : IsTracialCyclicVector M₂ Ω) (hLe : M₁ ≤ M₂)
    {D₁ : M₁ → ℝ≥0∞} {D₂ : M₂ → ℝ≥0∞}
    (hT₁ : StarProjection.IsTypeII1Factor M₁ D₁) (hT₂ : StarProjection.IsTypeII1Factor M₂ D₂)
    (e₁ : M₂) (he₁ : IsStarProjection e₁) (he₁_ne : e₁ ≠ 0) (β : ℝ) (hβ : 0 < β)
    (hgen : adjoin ((M₁ : Set (H →L[ℂ] H)) ∪ {e₁.1}) = M₂)
    (hmarkov : ∀ a : M₁,
      vectorTrace M₂ Ω (inclusion hLe a * e₁) = ((β : ℂ)⁻¹) * vectorTrace M₂ Ω (inclusion hLe a))
    (hcov : ∀ a : M₁, ∃ ea : M₁, e₁ * inclusion hLe a * e₁ = inclusion hLe ea * e₁ ∧
      inclusion hLe ea * e₁ = e₁ * inclusion hLe ea) :
    let M₃ := basicConstructionVNA hΩ hLe
    tracialCondExp hΩ hLe e₁ = ((β : ℂ)⁻¹) • 1 ∧
      basicConstructionProj hΩ hLe * e₁.1 * basicConstructionProj hΩ hLe =
        ((β : ℂ)⁻¹) • basicConstructionProj hΩ hLe ∧
      e₁.1 * basicConstructionProj hΩ hLe * e₁.1 = ((β : ℂ)⁻¹) • e₁.1 ∧
      StarProjection.MurrayVonNeumannEquiv
        (⟨e₁.1, le_basicConstructionVNA hΩ hLe e₁.2⟩ : M₃)
        (⟨basicConstructionProj hΩ hLe, basicConstructionProj_mem_basicConstructionVNA hΩ hLe⟩ :
          M₃) ∧
      StarProjection.IsProjectionFinite M₃ := by
  intro M₃
  have hE_e₁ := tracialCondExp_eq_smul_one_of_markov hΩ hLe e₁ β hmarkov
  obtain ⟨he₂e₁e₂, he₁e₂e₁⟩ := tlj_proj_relations_abstract hΩ hLe (isFactor_of_isTypeII1Factor hT₂)
    e₁ he₁.2.star_eq he₁_ne β hgen hE_e₁ hcov
  let e₁_M₃ : M₃ := ⟨e₁.1, le_basicConstructionVNA hΩ hLe e₁.2⟩
  let e₂_M₃ : M₃ := ⟨basicConstructionProj hΩ hLe,
    basicConstructionProj_mem_basicConstructionVNA hΩ hLe⟩
  have he₁_M₃_proj : IsStarProjection e₁_M₃ :=
    ⟨Subtype.ext (congrArg (Subtype.val : M₂ → H →L[ℂ] H) he₁.1.eq),
     Subtype.ext (congrArg (Subtype.val : M₂ → H →L[ℂ] H) he₁.2.star_eq)⟩
  have he₂_M₃_proj : IsStarProjection e₂_M₃ :=
    ⟨Subtype.ext (isStarProjection_basicConstructionProj hΩ hLe).1.eq,
     Subtype.ext (isStarProjection_basicConstructionProj hΩ hLe).2.star_eq⟩
  have heqv : StarProjection.MurrayVonNeumannEquiv e₁_M₃ e₂_M₃ :=
    murrayVonNeumannEquiv_of_tlj hβ he₁_M₃_proj he₂_M₃_proj
      (Subtype.ext he₂e₁e₂) (Subtype.ext he₁e₂e₁)
  have hfin_M₁ : StarProjection.IsProjectionFinite M₁ :=
    isProjectionFinite_of_isTracialState_isFaithful
      (isTracialState_pullbackPositiveLinearMap (inclusion hLe) hΩ.isTracialState_vectorTrace)
      (fun a ha ↦ Subtype.ext (congrArg (Subtype.val : M₂ → H →L[ℂ] H)
        (hΩ.isFaithful_vectorTrace (inclusion hLe a) (by
          change vectorTrace M₂ Ω (inclusion hLe (star a * a)) = 0 at ha
          rwa [map_mul, map_star] at ha))))
  have he₁_fin : StarProjection.IsFiniteProjection e₁_M₃ :=
    isFiniteProjection_of_murrayVonNeumannEquiv
      (isFiniteProjection_basicConstructionProj_basicConstructionVNA hΩ hLe hfin_M₁)
      he₁_M₃_proj heqv.symm
  have hD₂_e₁ : D₂ e₁ = ENNReal.ofReal β⁻¹ := by
    have htr_e₁ := trace_eq_dim_toReal hT₂ hΩ.isTracialState_vectorTrace he₁
    have hval : vectorTrace M₂ Ω e₁ = ((β : ℂ)⁻¹) := by
      have h1 := hmarkov 1
      rw [map_one, one_mul, hΩ.isTracialState_vectorTrace.map_one, mul_one] at h1; exact h1
    rw [hval] at htr_e₁
    have hre : (D₂ e₁).toReal = β⁻¹ := by
      have h1 := congrArg Complex.re htr_e₁
      simp only [Complex.ofReal_re, Complex.inv_re, Complex.normSq_ofReal] at h1
      rw [show β / (β * β) = β⁻¹ by field_simp [hβ.ne']] at h1
      exact h1.symm
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      (dim_le_one_of_isTypeII1Factor hT₂ he₁)), hre]
  have hPC_M₃ : StarProjection.IsProjectionCentral M₃ := by
    have : Nontrivial H := ⟨⟨Ω, 0, fun h0 ↦ by
      have := hΩ.norm_eq_one; rw [h0, norm_zero] at this; norm_num at this⟩⟩
    exact (isFactor_basicConstructionVNA hΩ hLe
      (isFactor_of_isTypeII1Factor hT₁)).isProjectionCentral
  exact ⟨hE_e₁, he₂e₁e₂, he₁e₂e₁, heqv,
    isProjectionFinite_of_equiv_subproj (le_basicConstructionVNA hΩ hLe) hT₂ hPC_M₃
      he₁ hβ hD₂_e₁ he₁_fin⟩

end MarkovAndNextStep

end PaperLib.VonNeumannAlgebra
