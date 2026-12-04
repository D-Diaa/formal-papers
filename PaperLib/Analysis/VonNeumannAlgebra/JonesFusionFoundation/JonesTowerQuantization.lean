/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.JonesTowerIteration
public import PaperLib.Analysis.VonNeumannAlgebra.JonesIndexRigidity
public import PaperLib.Analysis.VonNeumannAlgebra.SubfactorPlanarAlgebra

import PaperLib.Analysis.CStarAlgebra.SeqInductiveLimit
import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.ConnesAmenableBridge
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Iterated Jones Tower, Inductive-Limit Representation, and Index Quantization

Building on `PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.JonesTowerIteration`,
this module iterates the Jones basic construction on finite-index Type $\mathrm{II}_1$ subfactors,
builds the coherent tower of Type $\mathrm{II}_1$ factors and its inductive-limit GNS Hilbert space
representation (with nonzero Jones projections, exact initial index, and pair-preserving
$*$-isomorphism), and proves Jones's index quantization theorem
$[A_1 : A_0] \in \{4 \cos^2(\pi / n) : n \ge 3\} \cup [4, \infty)$ under standard Lean axioms.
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

/-! ### Section 3: Iterated Jones Tower, Inductive-Limit GNS Representation, and Quantization -/

section IteratedTowerAndQuantization

private lemma gns_subfactor_inc {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (hNM : N ≤ M) {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hτ_faith : τ.IsFaithful)
    (hτ_approx : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : M, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) (x : N) :
    inclusion (gnsSubfactorVNA_le hNM hτ_tr hτ_faith hτ_approx)
      (gnsSubfactorStarAlgEquiv hNM hτ_tr hτ_faith hτ_approx x) =
      gnsStarAlgEquiv hτ_faith hτ_approx ⟨x.1, hNM x.2⟩ :=
  Subtype.ext ((gnsSubfactorStarAlgEquiv_apply hNM hτ_tr hτ_faith hτ_approx x).trans
    (gnsStarAlgEquiv_apply hτ_faith hτ_approx ⟨x.1, hNM x.2⟩).symm)

private lemma gns_vectorTrace_eq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_faith : τ.IsFaithful)
    (hτ_approx : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : M, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) (y : M) :
    vectorTrace (gnsVonNeumannAlgebra hτ_faith hτ_approx) τ.gnsVector
      (gnsStarAlgEquiv hτ_faith hτ_approx y) = τ y := by
  rw [vectorTrace_apply, gnsStarAlgEquiv_apply, gnsStarAlgHom_apply_gnsVector,
    PositiveLinearMap.toGNS_apply, τ.inner_gnsVector_coe]

private lemma gns_norm_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_faith : τ.IsFaithful)
    (hτ_approx : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : M, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) (y : M) :
    ‖(gnsStarAlgEquiv hτ_faith hτ_approx y).1‖ ≤ ‖y.1‖ := by
  rw [gnsStarAlgEquiv_apply, norm_gnsStarAlgHom hτ_faith y]; rfl

private structure TowerStage (β : ℝ) where
  H : Type
  instNACG : NormedAddCommGroup H
  instIPS : InnerProductSpace ℂ H
  instCS : CompleteSpace H
  instSep : TopologicalSpace.SeparableSpace H
  M₀ : VonNeumannAlgebra H
  M₁ : VonNeumannAlgebra H
  hLe : M₀ ≤ M₁
  Ω : H
  hΩ : IsTracialCyclicVector M₁ Ω
  hT₀ : ∃ D₀ : M₀ → ℝ≥0∞, StarProjection.IsTypeII1Factor M₀ D₀
  hT₁ : ∃ D₁ : M₁ → ℝ≥0∞, StarProjection.IsTypeII1Factor M₁ D₁
  hfin₂ : StarProjection.IsProjectionFinite (basicConstructionVNA hΩ hLe)
  τ₂ : basicConstructionVNA hΩ hLe →ₚ[ℂ] ℂ
  hτ₂_tr : τ₂.IsTracialState
  hτ₂_faith : τ₂.IsFaithful
  hτ₂_approx : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
    ∀ x : basicConstructionVNA hΩ hLe,
      ‖τ₂ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖
  h1β : 1 ≤ β
  hβ : β = ((τ₂ ⟨basicConstructionProj hΩ hLe,
    basicConstructionProj_mem_basicConstructionVNA hΩ hLe⟩).re)⁻¹

private noncomputable local instance instNACG_stage {β : ℝ} (S : TowerStage β) :
    NormedAddCommGroup S.H := S.instNACG

private noncomputable local instance instIPS_stage {β : ℝ} (S : TowerStage β) :
    InnerProductSpace ℂ S.H := S.instIPS

private noncomputable local instance instCS_stage {β : ℝ} (S : TowerStage β) :
    CompleteSpace S.H := S.instCS

private local instance instSep_stage {β : ℝ} (S : TowerStage β) :
    TopologicalSpace.SeparableSpace S.H := S.instSep

private lemma exists_nextStage_of_abstract {β : ℝ} (S : TowerStage β)
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]
    {M₁' M₂' : VonNeumannAlgebra K} {Ω' : K} (hΩ' : IsTracialCyclicVector M₂' Ω')
    (hLe' : M₁' ≤ M₂')
    (eG₁ : S.M₁ ≃⋆ₐ[ℂ] M₁')
    (eG₂ : basicConstructionVNA S.hΩ S.hLe ≃⋆ₐ[ℂ] M₂')
    (hinc : ∀ x : S.M₁,
      inclusion hLe' (eG₁ x) = eG₂ ⟨x.1, le_basicConstructionVNA S.hΩ S.hLe x.2⟩)
    (hvec : ∀ y : basicConstructionVNA S.hΩ S.hLe, vectorTrace M₂' Ω' (eG₂ y) = S.τ₂ y)
    (hnorm : ∀ y : basicConstructionVNA S.hΩ S.hLe, ‖(eG₂ y).1‖ ≤ ‖y.1‖) :
    ∃ (S' : TowerStage β) (eM₁ : S.M₁ ≃⋆ₐ[ℂ] S'.M₀)
      (eM₂ : basicConstructionVNA S.hΩ S.hLe ≃⋆ₐ[ℂ] S'.M₁),
      (∀ x : S.M₁,
        inclusion S'.hLe (eM₁ x) = eM₂ ⟨x.1, le_basicConstructionVNA S.hΩ S.hLe x.2⟩) ∧
      (∀ y : basicConstructionVNA S.hΩ S.hLe, vectorTrace S'.M₁ S'.Ω (eM₂ y) = S.τ₂ y) ∧
      (let e₁ : basicConstructionVNA S.hΩ S.hLe := ⟨basicConstructionProj S.hΩ S.hLe,
          basicConstructionProj_mem_basicConstructionVNA S.hΩ S.hLe⟩;
        basicConstructionProj S'.hΩ S'.hLe * (eM₂ e₁).1 * basicConstructionProj S'.hΩ S'.hLe =
            ((β : ℂ)⁻¹) • basicConstructionProj S'.hΩ S'.hLe ∧
          (eM₂ e₁).1 * basicConstructionProj S'.hΩ S'.hLe * (eM₂ e₁).1 =
            ((β : ℂ)⁻¹) • (eM₂ e₁).1) := by
  let e₁ : basicConstructionVNA S.hΩ S.hLe := ⟨basicConstructionProj S.hΩ S.hLe,
    basicConstructionProj_mem_basicConstructionVNA S.hΩ S.hLe⟩
  let e₁' : M₂' := eG₂ e₁
  obtain ⟨D₀, hT₀⟩ := S.hT₀
  obtain ⟨D₁, hT₁⟩ := S.hT₁
  obtain ⟨_, hτe₁, hτ₂_M, hmarkov⟩ :=
    markovTrace_basicConstructionVNA S.hΩ S.hLe hT₀ hT₁ S.hτ₂_tr S.hτ₂_faith
  rw [← S.hβ] at hmarkov
  have hT₁' : StarProjection.IsTypeII1Factor M₁' (fun y ↦ D₁ (eG₁.symm y)) :=
    isTypeII1Factor_of_starAlgEquiv eG₁ hT₁
  obtain ⟨D₂, hT₂⟩ := exists_isTypeII1Factor_basicConstructionVNA S.hΩ S.hLe hT₀ hT₁ S.hfin₂
  have hT₂' : StarProjection.IsTypeII1Factor M₂' (fun y ↦ D₂ (eG₂.symm y)) :=
    isTypeII1Factor_of_starAlgEquiv eG₂ hT₂
  have he₁'_proj : IsStarProjection e₁' :=
    ⟨by rw [IsIdempotentElem, ← sae_mul eG₂,
        show e₁ * e₁ =
          e₁ from Subtype.ext (isStarProjection_basicConstructionProj S.hΩ S.hLe).1.eq],
     by rw [IsSelfAdjoint, ← sae_star eG₂,
        show star e₁ = e₁ from
          Subtype.ext (isStarProjection_basicConstructionProj S.hΩ S.hLe).2.star_eq]⟩
  have he₁'_ne : e₁' ≠ 0 := fun h0 ↦ basicConstructionProj_ne_zero S.hΩ S.hLe
    (congrArg Subtype.val (eG₂.injective (h0.trans eG₂.toStarAlgHom.map_zero'.symm)))
  have hgen : adjoin ((M₁' : Set (K →L[ℂ] K)) ∪ {e₁'.1}) = M₂' := by
    let U : Set (S.H →L[ℂ] S.H) := (S.M₁ : Set (S.H →L[ℂ] S.H)) ∪ {basicConstructionProj S.hΩ S.hLe}
    have hUM : U ⊆ (basicConstructionVNA S.hΩ S.hLe : Set _) := fun x hx ↦
      hx.elim (le_basicConstructionVNA S.hΩ S.hLe ·)
        (fun h ↦ h ▸ basicConstructionProj_mem_basicConstructionVNA S.hΩ S.hLe)
    refine adjoin_image_eq_of_normal hUM (adjoin_union_basicConstructionProj S.hΩ S.hLe) hΩ'
      eG₂.toStarAlgHom eG₂.surjective hnorm
      (fun ε hε ↦ by
        obtain ⟨n, η, hη⟩ := S.hτ₂_approx ε hε
        exact ⟨n, η, fun x ↦ by rw [show vectorTrace M₂' Ω' (eG₂.toStarAlgHom x) = S.τ₂ x from
                                  hvec x]; exact hη x⟩)
      ((GaloisConnection.le_iff_le VonNeumannAlgebra.gc).mpr fun T hT ↦
        hT.elim (hLe' ·) (fun h ↦ h ▸ e₁'.2))
      (fun x hx ↦ hx.elim
        (fun hxM ↦ subset_adjoin _ (Or.inl (by
          have h := congrArg Subtype.val (hinc ⟨x, hxM⟩)
          change (eG₂ ⟨x, le_basicConstructionVNA S.hΩ S.hLe hxM⟩).1 ∈ M₁'
          rw [← h]; exact (eG₁ ⟨x, hxM⟩).2)))
        (fun hxe ↦ subset_adjoin _ (Or.inr (by
          change (eG₂ ⟨x, _⟩).1 = e₁'.1; congr 2; exact Subtype.ext hxe))))
  have hmarkov' : ∀ a : M₁', vectorTrace M₂' Ω' (inclusion hLe' a * e₁') =
      ((β : ℂ)⁻¹) * vectorTrace M₂' Ω' (inclusion hLe' a) := fun a ↦ by
    set x : S.M₁ := eG₁.symm a
    have ha : a = eG₁ x := (eG₁.apply_symm_apply a).symm
    rw [ha, hinc x, ← sae_mul eG₂, hvec, hvec, hmarkov x, hτ₂_M x]
  have hcov' : ∀ a : M₁', ∃ ea : M₁', e₁' * inclusion hLe' a * e₁' = inclusion hLe' ea * e₁' ∧
      inclusion hLe' ea * e₁' = e₁' * inclusion hLe' ea := fun a ↦ by
    set x : S.M₁ := eG₁.symm a
    have ha : a = eG₁ x := (eG₁.apply_symm_apply a).symm
    let ea : S.M₁ := inclusion S.hLe (tracialCondExp S.hΩ S.hLe x)
    refine ⟨eG₁ ea, ?_, ?_⟩
    · rw [ha, hinc x, hinc ea, ← sae_mul eG₂, ← sae_mul eG₂, ← sae_mul eG₂]
      exact congrArg eG₂ (Subtype.ext
        (basicConstructionProj_mul_mul_basicConstructionProj S.hΩ S.hLe x))
    · rw [hinc ea, ← sae_mul eG₂, ← sae_mul eG₂]
      exact congrArg eG₂ (Subtype.ext (mem_commutant_iff.mp
        (basicConstructionProj_mem_commutant S.hΩ S.hLe)
        (tracialCondExp S.hΩ S.hLe x).1 (tracialCondExp S.hΩ S.hLe x).2))
  obtain ⟨_, h212, h121, ⟨v, hv1, hv2⟩, hfin₃⟩ := nextBasicConstruction_of_markov hΩ' hLe' hT₁' hT₂'
    e₁' he₁'_proj he₁'_ne β (lt_of_lt_of_le zero_lt_one S.h1β) hgen hmarkov' hcov'
  obtain ⟨D₃, hT₃⟩ := exists_isTypeII1Factor_basicConstructionVNA hΩ' hLe' hT₁' hT₂' hfin₃
  obtain ⟨τ₃, hτ₃_tr, hτ₃_faith, _, hτ₃_approx⟩ :=
    exists_normal_faithful_tracialState_of_isTypeII1Factor hT₃
  obtain ⟨_, _, hτ₃_M₂', _⟩ :=
    markovTrace_basicConstructionVNA hΩ' hLe' hT₁' hT₂' hτ₃_tr hτ₃_faith
  have hβ₃ : β = ((τ₃ ⟨basicConstructionProj hΩ' hLe',
      basicConstructionProj_mem_basicConstructionVNA hΩ' hLe'⟩).re)⁻¹ := by
    have htr_eq : τ₃ ⟨basicConstructionProj hΩ' hLe',
        basicConstructionProj_mem_basicConstructionVNA hΩ' hLe'⟩ =
        τ₃ ⟨e₁'.1, le_basicConstructionVNA hΩ' hLe' e₁'.2⟩ := by
      rw [← hv2, hτ₃_tr.map_mul_comm, hv1]
    rw [htr_eq, hτ₃_M₂' e₁', hvec e₁, hτe₁, ← S.hβ]
    have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one S.h1β
    simp only [Complex.inv_re, Complex.ofReal_re, Complex.normSq_ofReal]
    field_simp [hβ_pos.ne']
  exact ⟨{ H := K, instNACG := inferInstance, instIPS := inferInstance
           instCS := inferInstance, instSep := inferInstance
           M₀ := M₁', M₁ := M₂', hLe := hLe', Ω := Ω', hΩ := hΩ'
           hT₀ := ⟨_, hT₁'⟩, hT₁ := ⟨_, hT₂'⟩, hfin₂ := hfin₃
           τ₂ := τ₃, hτ₂_tr := hτ₃_tr, hτ₂_faith := hτ₃_faith, hτ₂_approx := hτ₃_approx
           h1β := S.h1β, hβ := hβ₃ },
    eG₁, eG₂, hinc, hvec, h212, h121⟩

private structure NextStageData {β : ℝ} (S : TowerStage β) where
  stage : TowerStage β
  isoM1 : S.M₁ ≃⋆ₐ[ℂ] stage.M₀
  isoM2 : basicConstructionVNA S.hΩ S.hLe ≃⋆ₐ[ℂ] stage.M₁
  inc : ∀ x : S.M₁,
    inclusion stage.hLe (isoM1 x) = isoM2 ⟨x.1, le_basicConstructionVNA S.hΩ S.hLe x.2⟩
  vec : ∀ y : basicConstructionVNA S.hΩ S.hLe,
    vectorTrace stage.M₁ stage.Ω (isoM2 y) = S.τ₂ y
  tlj : let e₁ : basicConstructionVNA S.hΩ S.hLe := ⟨basicConstructionProj S.hΩ S.hLe,
          basicConstructionProj_mem_basicConstructionVNA S.hΩ S.hLe⟩
        basicConstructionProj stage.hΩ stage.hLe * (isoM2 e₁).1 *
            basicConstructionProj stage.hΩ stage.hLe =
          ((β : ℂ)⁻¹) • basicConstructionProj stage.hΩ stage.hLe ∧
        (isoM2 e₁).1 * basicConstructionProj stage.hΩ stage.hLe * (isoM2 e₁).1 =
          ((β : ℂ)⁻¹) • (isoM2 e₁).1

private lemma nonempty_nextStageData {β : ℝ} (S : TowerStage β) :
    Nonempty (NextStageData S) := by
  let _ : TopologicalSpace.SeparableSpace S.τ₂.GNS := separableSpace_gns S.hτ₂_approx
  obtain ⟨S', eM₁, eM₂, hinc, hvec, htlj⟩ := exists_nextStage_of_abstract S
    (isTracialCyclicVector_gnsVector S.hτ₂_tr S.hτ₂_faith S.hτ₂_approx)
    (gnsSubfactorVNA_le (le_basicConstructionVNA S.hΩ S.hLe) S.hτ₂_tr S.hτ₂_faith S.hτ₂_approx)
    (gnsSubfactorStarAlgEquiv (le_basicConstructionVNA S.hΩ S.hLe)
      S.hτ₂_tr S.hτ₂_faith S.hτ₂_approx)
    (gnsStarAlgEquiv S.hτ₂_faith S.hτ₂_approx)
    (gns_subfactor_inc (le_basicConstructionVNA S.hΩ S.hLe) S.hτ₂_tr S.hτ₂_faith S.hτ₂_approx)
    (gns_vectorTrace_eq S.hτ₂_faith S.hτ₂_approx)
    (gns_norm_le S.hτ₂_faith S.hτ₂_approx)
  exact ⟨⟨S', eM₁, eM₂, hinc, hvec, htlj⟩⟩

private noncomputable def nextStageData {β : ℝ} (S : TowerStage β) : NextStageData S :=
  Classical.choice (nonempty_nextStageData S)

private noncomputable def nextStage {β : ℝ} (S : TowerStage β) : TowerStage β :=
  (nextStageData S).stage

private noncomputable def stageIsoM1 {β : ℝ} (S : TowerStage β) :
    S.M₁ ≃⋆ₐ[ℂ] (nextStage S).M₀ :=
  (nextStageData S).isoM1

private noncomputable def stageIsoM2 {β : ℝ} (S : TowerStage β) :
    basicConstructionVNA S.hΩ S.hLe ≃⋆ₐ[ℂ] (nextStage S).M₁ :=
  (nextStageData S).isoM2

private lemma stageIso_inc {β : ℝ} (S : TowerStage β) (x : S.M₁) :
    inclusion (nextStage S).hLe (stageIsoM1 S x) =
      stageIsoM2 S ⟨x.1, le_basicConstructionVNA S.hΩ S.hLe x.2⟩ :=
  (nextStageData S).inc x

private lemma stageIso_vec {β : ℝ} (S : TowerStage β) (y : basicConstructionVNA S.hΩ S.hLe) :
    vectorTrace (nextStage S).M₁ (nextStage S).Ω (stageIsoM2 S y) = S.τ₂ y :=
  (nextStageData S).vec y

private lemma stageIso_tlj {β : ℝ} (S : TowerStage β) :
    let e₁ : basicConstructionVNA S.hΩ S.hLe := ⟨basicConstructionProj S.hΩ S.hLe,
      basicConstructionProj_mem_basicConstructionVNA S.hΩ S.hLe⟩
    let S' := nextStage S
    basicConstructionProj S'.hΩ S'.hLe * (stageIsoM2 S e₁).1 * basicConstructionProj S'.hΩ S'.hLe =
        ((β : ℂ)⁻¹) • basicConstructionProj S'.hΩ S'.hLe ∧
      (stageIsoM2 S e₁).1 * basicConstructionProj S'.hΩ S'.hLe * (stageIsoM2 S e₁).1 =
        ((β : ℂ)⁻¹) • (stageIsoM2 S e₁).1 :=
  (nextStageData S).tlj

private noncomputable def stageAt {β : ℝ} (S₀ : TowerStage β) : ℕ → TowerStage β
  | 0 => S₀
  | k + 1 => nextStage (stageAt S₀ k)

private noncomputable abbrev towerVNA {β : ℝ} (S₀ : TowerStage β) (n : ℕ) :
    VonNeumannAlgebra (stageAt S₀ n).H := (stageAt S₀ n).M₀

private noncomputable def towerStepHom {β : ℝ} (S₀ : TowerStage β) (n : ℕ) :
    towerVNA S₀ n →⋆ₐ[ℂ] towerVNA S₀ (n + 1) :=
  (stageIsoM1 (stageAt S₀ n)).toStarAlgHom.comp (inclusion (stageAt S₀ n).hLe)

private lemma towerStepHom_injective {β : ℝ} (S₀ : TowerStage β) (n : ℕ) :
    Function.Injective (towerStepHom S₀ n) := fun x y h ↦ by
  have h1 : inclusion (stageAt S₀ n).hLe x = inclusion (stageAt S₀ n).hLe y :=
    (stageIsoM1 (stageAt S₀ n)).injective h
  exact Subtype.ext (congrArg (fun z : (stageAt S₀ n).M₁ ↦ z.1) h1)

private noncomputable def towerTrace {β : ℝ} (S₀ : TowerStage β) (n : ℕ) :
    towerVNA S₀ n →ₚ[ℂ] ℂ :=
  pullbackPositiveLinearMap (inclusion (stageAt S₀ n).hLe)
    (vectorTrace (stageAt S₀ n).M₁ (stageAt S₀ n).Ω)

private lemma isTracialState_towerTrace {β : ℝ} (S₀ : TowerStage β) (n : ℕ) :
    (towerTrace S₀ n).IsTracialState :=
  isTracialState_pullbackPositiveLinearMap (inclusion (stageAt S₀ n).hLe)
    (stageAt S₀ n).hΩ.isTracialState_vectorTrace

private lemma norm_towerTrace_le {β : ℝ} (S₀ : TowerStage β) (n : ℕ) (x : towerVNA S₀ n) :
    ‖towerTrace S₀ n x‖ ≤ ‖x‖ := by
  let S := stageAt S₀ n
  change ‖vectorTrace S.M₁ S.Ω (inclusion S.hLe x)‖ ≤ ‖x‖
  rw [vectorTrace_apply]
  exact (norm_inner_le_norm _ _).trans (by
    rw [S.hΩ.norm_eq_one, one_mul]
    exact (x.1.le_opNorm S.Ω).trans (by rw [S.hΩ.norm_eq_one, mul_one]; rfl))

private lemma towerTrace_stageIsoM1 {β : ℝ} (S₀ : TowerStage β) (n : ℕ)
    (x : (stageAt S₀ n).M₁) :
    towerTrace S₀ (n + 1) (stageIsoM1 (stageAt S₀ n) x) =
      vectorTrace (stageAt S₀ n).M₁ (stageAt S₀ n).Ω x := by
  let S := stageAt S₀ n
  obtain ⟨_, hT₀⟩ := S.hT₀; obtain ⟨_, hT₁⟩ := S.hT₁
  obtain ⟨_, _, hτ₂_M, _⟩ :=
    markovTrace_basicConstructionVNA S.hΩ S.hLe hT₀ hT₁ S.hτ₂_tr S.hτ₂_faith
  change vectorTrace (nextStage S).M₁ (nextStage S).Ω
    (inclusion (nextStage S).hLe (stageIsoM1 S x)) = _
  rw [stageIso_inc S x, stageIso_vec S, hτ₂_M x]

private lemma towerTrace_step {β : ℝ} (S₀ : TowerStage β) (n : ℕ) (x : towerVNA S₀ n) :
    towerTrace S₀ (n + 1) (towerStepHom S₀ n x) = towerTrace S₀ n x :=
  towerTrace_stageIsoM1 S₀ n (inclusion (stageAt S₀ n).hLe x)

private lemma towerTrace_seqConnect {β : ℝ} (S₀ : TowerStage β) {m n : ℕ} (hmn : m ≤ n)
    (x : towerVNA S₀ m) :
    towerTrace S₀ n (CStarAlgebra.seqConnect (towerStepHom S₀) hmn x) = towerTrace S₀ m x := by
  induction hmn with
  | refl => rw [CStarAlgebra.seqConnect_refl]; rfl
  | @step n hmn ih =>
    rw [CStarAlgebra.seqConnect_step (towerStepHom S₀) hmn, StarAlgHom.comp_apply,
      towerTrace_step, ih]

private noncomputable def towerProj {β : ℝ} (S₀ : TowerStage β) (k : ℕ) :
    towerVNA S₀ (k + 2) :=
  let S := stageAt S₀ k
  stageIsoM1 (stageAt S₀ (k + 1)) (stageIsoM2 S
    ⟨basicConstructionProj S.hΩ S.hLe, basicConstructionProj_mem_basicConstructionVNA S.hΩ S.hLe⟩)

private lemma isStarProjection_towerProj {β : ℝ} (S₀ : TowerStage β) (k : ℕ) :
    IsStarProjection (towerProj S₀ k) := by
  let S := stageAt S₀ k
  let ψ := (stageIsoM1 (stageAt S₀ (k + 1))).toStarAlgHom.comp (stageIsoM2 S).toStarAlgHom
  let e : basicConstructionVNA S.hΩ S.hLe := ⟨basicConstructionProj S.hΩ S.hLe,
    basicConstructionProj_mem_basicConstructionVNA S.hΩ S.hLe⟩
  refine ⟨?_, ?_⟩
  · change ψ e * ψ e = ψ e; rw [← sah_mul ψ]
    exact congrArg ψ (Subtype.ext (isStarProjection_basicConstructionProj S.hΩ S.hLe).1.eq)
  · change star (ψ e) = ψ e; rw [← sah_star ψ]
    exact congrArg ψ (Subtype.ext (isStarProjection_basicConstructionProj S.hΩ S.hLe).2.star_eq)

private lemma towerProj_comm_alg {β : ℝ} (S₀ : TowerStage β) (k : ℕ) (x : towerVNA S₀ k) :
    CStarAlgebra.seqConnect (towerStepHom S₀) (show k ≤ k + 2 by omega) x * towerProj S₀ k =
      towerProj S₀ k * CStarAlgebra.seqConnect (towerStepHom S₀) (show k ≤ k + 2 by omega) x := by
  let S := stageAt S₀ k
  have hsc : CStarAlgebra.seqConnect (towerStepHom S₀) (show k ≤ k + 2 by omega) x =
      stageIsoM1 (nextStage S) (stageIsoM2 S
        ⟨x.1, le_basicConstructionVNA S.hΩ S.hLe (S.hLe x.2)⟩) := by
    rw [← CStarAlgebra.seqConnect_apply_seqConnect (towerStepHom S₀) (Nat.le_succ k)
        (Nat.le_succ (k + 1)), CStarAlgebra.seqConnect_succ, CStarAlgebra.seqConnect_succ]
    exact congrArg (stageIsoM1 (nextStage S)) (stageIso_inc S (inclusion S.hLe x))
  let ψ := (stageIsoM1 (nextStage S)).toStarAlgHom.comp (stageIsoM2 S).toStarAlgHom
  rw [hsc]
  change ψ _ * ψ _ = ψ _ * ψ _
  rw [← sah_mul ψ, ← sah_mul ψ]
  exact congrArg ψ (Subtype.ext (mem_commutant_iff.mp (basicConstructionProj_mem_commutant
    S.hΩ S.hLe) x.1 x.2))

private lemma towerProj_tlj {β : ℝ} (S₀ : TowerStage β) (k : ℕ) :
    towerProj S₀ (k + 1) * towerStepHom S₀ (k + 2) (towerProj S₀ k) * towerProj S₀ (k + 1) =
        ((β : ℂ)⁻¹) • towerProj S₀ (k + 1) ∧
      towerStepHom S₀ (k + 2) (towerProj S₀ k) * towerProj S₀ (k + 1) *
          towerStepHom S₀ (k + 2) (towerProj S₀ k) =
        ((β : ℂ)⁻¹) • towerStepHom S₀ (k + 2) (towerProj S₀ k) := by
  let S := stageAt S₀ k
  obtain ⟨h212, h121⟩ := stageIso_tlj S
  let ψ : basicConstructionVNA (nextStage S).hΩ (nextStage S).hLe →⋆ₐ[ℂ] towerVNA S₀ (k + 3) :=
    (stageIsoM1 (nextStage (nextStage S))).toStarAlgHom.comp
      (stageIsoM2 (nextStage S)).toStarAlgHom
  let e₁ : basicConstructionVNA S.hΩ S.hLe := ⟨basicConstructionProj S.hΩ S.hLe,
    basicConstructionProj_mem_basicConstructionVNA S.hΩ S.hLe⟩
  let a₁ : basicConstructionVNA (nextStage S).hΩ (nextStage S).hLe :=
    ⟨(stageIsoM2 S e₁).1, le_basicConstructionVNA (nextStage S).hΩ (nextStage S).hLe
      (stageIsoM2 S e₁).2⟩
  let a₂ : basicConstructionVNA (nextStage S).hΩ (nextStage S).hLe :=
    ⟨basicConstructionProj (nextStage S).hΩ (nextStage S).hLe,
      basicConstructionProj_mem_basicConstructionVNA (nextStage S).hΩ (nextStage S).hLe⟩
  have hstep : towerStepHom S₀ (k + 2) (towerProj S₀ k) = ψ a₁ :=
    congrArg (stageIsoM1 (nextStage (nextStage S))) (stageIso_inc (nextStage S) (stageIsoM2 S e₁))
  have hp2 : towerProj S₀ (k + 1) = ψ a₂ := rfl
  rw [hstep, hp2]
  constructor
  · change ψ a₂ * ψ a₁ * ψ a₂ = ((β : ℂ)⁻¹) • ψ a₂
    rw [← sah_mul ψ, ← sah_mul ψ, ← sah_smul ψ]; exact congrArg ψ (Subtype.ext h212)
  · change ψ a₁ * ψ a₂ * ψ a₁ = ((β : ℂ)⁻¹) • ψ a₁
    rw [← sah_mul ψ, ← sah_mul ψ, ← sah_smul ψ]; exact congrArg ψ (Subtype.ext h121)

private lemma towerTrace_mul_towerProj {β : ℝ} (S₀ : TowerStage β) (k : ℕ)
    (w : towerVNA S₀ (k + 1)) :
    towerTrace S₀ (k + 2) (towerStepHom S₀ (k + 1) w * towerProj S₀ k) =
      ((β : ℂ)⁻¹) * towerTrace S₀ (k + 1) w := by
  let S := stageAt S₀ k
  obtain ⟨_, hT₀⟩ := S.hT₀; obtain ⟨_, hT₁⟩ := S.hT₁
  obtain ⟨_, _, _, hmarkov⟩ :=
    markovTrace_basicConstructionVNA S.hΩ S.hLe hT₀ hT₁ S.hτ₂_tr S.hτ₂_faith
  rw [← S.hβ] at hmarkov
  set x : S.M₁ := (stageIsoM1 S).symm w
  have hw : w = stageIsoM1 S x := ((stageIsoM1 S).apply_symm_apply w).symm
  have hprod : towerStepHom S₀ (k + 1) w * towerProj S₀ k =
      stageIsoM1 (nextStage S) (stageIsoM2 S
        (⟨x.1, le_basicConstructionVNA S.hΩ S.hLe x.2⟩ *
          ⟨basicConstructionProj S.hΩ S.hLe,
            basicConstructionProj_mem_basicConstructionVNA S.hΩ S.hLe⟩)) := by
    rw [hw]
    change stageIsoM1 (nextStage S) (inclusion (nextStage S).hLe (stageIsoM1 S x)) *
      stageIsoM1 (nextStage S) (stageIsoM2 S _) = _
    rw [← sae_mul (stageIsoM1 (nextStage S)), sae_mul (stageIsoM2 S), stageIso_inc S x]
  rw [hprod]
  have h1 := towerTrace_stageIsoM1 S₀ (k + 1) (stageIsoM2 S
    (⟨x.1, le_basicConstructionVNA S.hΩ S.hLe x.2⟩ *
      ⟨basicConstructionProj S.hΩ S.hLe,
        basicConstructionProj_mem_basicConstructionVNA S.hΩ S.hLe⟩))
  change towerTrace S₀ (k + 2) (stageIsoM1 (stageAt S₀ (k + 1)) _) = _
  rw [h1, hw, towerTrace_stageIsoM1 S₀ k x]
  exact (stageIso_vec S _).trans (hmarkov x)

private lemma mem_jonesIndexValues_of_towerStage {β : ℝ} (S₀ : TowerStage β) :
    β ∈ TauCeti.TemperleyLieb.jonesIndexValues := by
  rw [TauCeti.TemperleyLieb.mem_jonesIndexValues_iff_forall_exists_cstar_tlj
    (lt_of_lt_of_le zero_lt_one S₀.h1β)]
  intro N hN
  have hcong : ∀ {a b : ℕ} (ha : a + 2 ≤ N + 1) (hb : b + 2 ≤ N + 1), a = b →
      CStarAlgebra.seqConnect (towerStepHom S₀) ha (towerProj S₀ a) =
        CStarAlgebra.seqConnect (towerStepHom S₀) hb (towerProj S₀ b) := by
    rintro a _ ha hb rfl; rfl
  refine ⟨towerVNA S₀ (N + 1), inferInstance, inferInstance, inferInstance,
    towerTrace S₀ (N + 1),
    fun j : Fin N ↦ CStarAlgebra.seqConnect (towerStepHom S₀) (by omega : j.1 + 2 ≤ N + 1)
      (towerProj S₀ j.1),
    isTracialState_towerTrace S₀ (N + 1), ?_, ?_⟩
  · refine ⟨lt_of_lt_of_le zero_lt_one S₀.h1β, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · exact ⟨by rw [IsIdempotentElem, ← sah_mul, (isStarProjection_towerProj S₀ i.1).1.eq],
             by rw [IsSelfAdjoint, ← sah_star, (isStarProjection_towerProj S₀ i.1).2.star_eq]⟩
    · have hcomm : ∀ a b : Fin N, a.1 + 2 ≤ b.1 →
          CStarAlgebra.seqConnect (towerStepHom S₀) (by omega : a.1 + 2 ≤
            N + 1) (towerProj S₀ a.1) *
            CStarAlgebra.seqConnect (towerStepHom S₀) (by omega : b.1 + 2 ≤ N + 1)
              (towerProj S₀ b.1) =
          CStarAlgebra.seqConnect (towerStepHom S₀) (by omega : b.1 + 2 ≤
            N + 1) (towerProj S₀ b.1) *
            CStarAlgebra.seqConnect (towerStepHom S₀) (by omega : a.1 + 2 ≤ N + 1)
              (towerProj S₀ a.1) := fun a b hab ↦ by
        let x : towerVNA S₀ b.1 :=
          CStarAlgebra.seqConnect (towerStepHom S₀) hab (towerProj S₀ a.1)
        have hx : CStarAlgebra.seqConnect (towerStepHom S₀) (by omega : a.1 + 2 ≤ N + 1)
            (towerProj S₀ a.1) =
            CStarAlgebra.seqConnect (towerStepHom S₀) (by omega : b.1 + 2 ≤ N + 1)
              (CStarAlgebra.seqConnect (towerStepHom S₀) (by omega : b.1 ≤ b.1 + 2) x) := by
          simp only [x, CStarAlgebra.seqConnect_apply_seqConnect]
        rw [hx, ← sah_mul, ← sah_mul, towerProj_comm_alg S₀ b.1 x]
      rcases hij with h | h
      · exact hcomm i j h
      · exact (hcomm j i h).symm
    · dsimp only
      have hstep : ∀ a : ℕ, (ha : a + 3 ≤ N + 1) →
          CStarAlgebra.seqConnect (towerStepHom S₀) (by omega : a + 2 ≤ N + 1) (towerProj S₀ a) =
            CStarAlgebra.seqConnect (towerStepHom S₀) ha
              (towerStepHom S₀ (a + 2) (towerProj S₀ a)) := fun a ha ↦ by
        rw [← CStarAlgebra.seqConnect_succ (towerStepHom S₀) (a + 2),
          CStarAlgebra.seqConnect_apply_seqConnect]
      rcases hij with h | h
      · have ha : i.1 + 3 ≤ N + 1 := by omega
        have h2 := hcong (by omega : j.1 + 2 ≤ N + 1) ha h.symm
        rw [hstep i.1 ha, h2, ← sah_mul, ← sah_mul, ← sah_smul, (towerProj_tlj S₀ i.1).2]
      · have ha : j.1 + 3 ≤ N + 1 := by omega
        have h2 := hcong (by omega : i.1 + 2 ≤ N + 1) ha h.symm
        rw [hstep j.1 ha, h2, ← sah_mul, ← sah_mul, ← sah_smul, (towerProj_tlj S₀ j.1).1]
  · intro k hk1 hkN w hw
    have hsub : StarAlgebra.adjoin ℂ (Set.range fun j : Fin (k - 1) ↦
        CStarAlgebra.seqConnect (towerStepHom S₀) (by omega : j.1 + 2 ≤ N + 1)
          (towerProj S₀ j.1)) ≤
        (CStarAlgebra.seqConnect (towerStepHom S₀) (by omega : k ≤ N + 1)).range := by
      refine StarAlgebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨CStarAlgebra.seqConnect (towerStepHom S₀) (by omega : j.1 + 2 ≤ k) (towerProj S₀ j.1),
        CStarAlgebra.seqConnect_apply_seqConnect (towerStepHom S₀) _ _ _⟩
    obtain ⟨w₀, rfl⟩ := hsub hw
    change towerTrace S₀ (N + 1)
      (CStarAlgebra.seqConnect (towerStepHom S₀) (by omega : k ≤ N + 1) w₀ *
        CStarAlgebra.seqConnect (towerStepHom S₀) (by omega : k - 1 + 2 ≤ N + 1)
          (towerProj S₀ (k - 1))) =
      ((β : ℂ)⁻¹) * towerTrace S₀ (N + 1)
        (CStarAlgebra.seqConnect (towerStepHom S₀) (by omega : k ≤ N + 1) w₀)
    have hw_eq : CStarAlgebra.seqConnect (towerStepHom S₀) (by omega : k ≤ N + 1) w₀ =
        CStarAlgebra.seqConnect (towerStepHom S₀) (by omega : k - 1 + 2 ≤ N + 1)
          (towerStepHom S₀ (k - 1 + 1)
            (CStarAlgebra.seqConnect (towerStepHom S₀) (by omega : k ≤ k - 1 + 1) w₀)) := by
      rw [← CStarAlgebra.seqConnect_succ (towerStepHom S₀) (k - 1 + 1),
        CStarAlgebra.seqConnect_apply_seqConnect, CStarAlgebra.seqConnect_apply_seqConnect]
    rw [hw_eq, ← sah_mul, towerTrace_seqConnect, towerTrace_mul_towerProj,
      towerTrace_seqConnect, towerTrace_seqConnect, towerTrace_step, towerTrace_seqConnect]

private noncomputable def towerStepCondExp {β : ℝ} (S₀ : TowerStage β) (k : ℕ)
    (x : towerVNA S₀ (k + 1)) : towerVNA S₀ k :=
  tracialCondExp (stageAt S₀ k).hΩ (stageAt S₀ k).hLe ((stageIsoM1 (stageAt S₀ k)).symm x)

private lemma towerTrace_mul_step_eq_condExp {β : ℝ} (S₀ : TowerStage β) (k : ℕ)
    (x : towerVNA S₀ (k + 1)) (a : towerVNA S₀ k) :
    towerTrace S₀ (k + 1) (x * towerStepHom S₀ k a) =
      towerTrace S₀ k (towerStepCondExp S₀ k x * a) := by
  let S := stageAt S₀ k
  set y : S.M₁ := (stageIsoM1 S).symm x
  have hx : x = stageIsoM1 S y := ((stageIsoM1 S).apply_symm_apply x).symm
  rw [hx]; change towerTrace S₀ (k + 1) (stageIsoM1 S y * stageIsoM1 S (inclusion S.hLe a)) = _
  rw [← sae_mul (stageIsoM1 S), towerTrace_stageIsoM1 S₀ k]
  dsimp only [towerStepCondExp]
  rw [(stageIsoM1 S).symm_apply_apply]
  change vectorTrace S.M₁ S.Ω (y * inclusion S.hLe a) =
    vectorTrace S.M₁ S.Ω (inclusion S.hLe (tracialCondExp S.hΩ S.hLe y * a))
  rw [← tracialCondExp_mul_right S.hΩ S.hLe y a, vectorTrace_tracialCondExp]

private lemma exists_towerCondExpLe {β : ℝ} (S₀ : TowerStage β) {k m : ℕ} (hkm : k ≤ m)
    (x : towerVNA S₀ m) :
    ∃ w : towerVNA S₀ k, ∀ a : towerVNA S₀ k,
      towerTrace S₀ m (x * CStarAlgebra.seqConnect (towerStepHom S₀) hkm a) =
        towerTrace S₀ k (w * a) := by
  induction hkm with
  | refl => exact ⟨x, fun a ↦ by rw [CStarAlgebra.seqConnect_refl]; rfl⟩
  | @step m hkm ih =>
    obtain ⟨w, hw⟩ := ih (towerStepCondExp S₀ m x)
    exact ⟨w, fun a ↦ by
      rw [CStarAlgebra.seqConnect_step (towerStepHom S₀) hkm, StarAlgHom.comp_apply,
        towerTrace_mul_step_eq_condExp, hw a]⟩

private lemma exists_inductiveLimit_trace_abstract {β : ℝ} (S₀ : TowerStage β)
    {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (emb : ∀ n : ℕ, towerVNA S₀ n →⋆ₐ[ℂ] A)
    (hemb_conn : ∀ {m n : ℕ} (hmn : m ≤ n) (x : towerVNA S₀ m),
      emb n (CStarAlgebra.seqConnect (towerStepHom S₀) hmn x) = emb m x)
    (hemb_iso : ∀ n : ℕ, Isometry (emb n))
    (hemb_dense : Dense (⋃ n : ℕ, Set.range (emb n))) :
    ∃ τInf : A →ₚ[ℂ] ℂ, τInf.IsTracialState ∧
      ∀ n (x : towerVNA S₀ n), τInf (emb n x) = towerTrace S₀ n x := by
  have hemb_norm : ∀ n (x : towerVNA S₀ n), ‖emb n x‖ = ‖x‖ := fun n x ↦ by
    simpa only [dist_zero_right, sah_zero] using (hemb_iso n).dist_eq x 0
  let U : Submodule ℂ A := ⨆ n : ℕ, LinearMap.range (emb n).toAlgHom.toLinearMap
  have hmem_U : ∀ y : A, y ∈ U ↔ ∃ n x, emb n x = y := fun y ↦ by
    have hdir : Directed (· ≤ ·) (fun n : ℕ ↦ LinearMap.range (emb n).toAlgHom.toLinearMap) :=
      fun m n ↦ ⟨max m n,
        fun _ ⟨x, hx⟩ ↦ ⟨CStarAlgebra.seqConnect (towerStepHom S₀) (le_max_left m n) x, by
          change emb _ _ = _; rw [hemb_conn]; exact hx⟩,
        fun _ ⟨x, hx⟩ ↦ ⟨CStarAlgebra.seqConnect (towerStepHom S₀) (le_max_right m n) x, by
          change emb _ _ = _; rw [hemb_conn]; exact hx⟩⟩
    rw [Submodule.mem_iSup_of_directed _ hdir]
    exact ⟨fun ⟨n, x, hx⟩ ↦ ⟨n, x, hx⟩, fun ⟨n, x, hx⟩ ↦ ⟨n, x, hx⟩⟩
  have hwd : ∀ m n (x : towerVNA S₀ m) (y : towerVNA S₀ n),
      emb m x = emb n y → towerTrace S₀ m x = towerTrace S₀ n y := fun m n x y hxy ↦ by
    set k := max m n
    have h1 : emb k (CStarAlgebra.seqConnect (towerStepHom S₀) (le_max_left m n) x) =
        emb k (CStarAlgebra.seqConnect (towerStepHom S₀) (le_max_right m n) y) := by
      rw [hemb_conn, hemb_conn, hxy]
    have heq := (hemb_iso k).injective h1
    rw [← towerTrace_seqConnect S₀ (le_max_left m n) x, heq,
      towerTrace_seqConnect S₀ (le_max_right m n) y]
  let τ₀_fun : U → ℂ := fun u ↦
    let h := (hmem_U u.1).mp u.2; towerTrace S₀ h.choose h.choose_spec.choose
  have hτ₀_val : ∀ (u : U) (m : ℕ) (x : towerVNA S₀ m), emb m x = u.1 →
      τ₀_fun u = towerTrace S₀ m x := fun u m x hx ↦
    hwd _ m _ x (((hmem_U u.1).mp u.2).choose_spec.choose_spec.trans hx.symm)
  let τ₀_lm : U →ₗ[ℂ] ℂ :=
    { toFun := τ₀_fun
      map_add' := fun u v ↦ by
        obtain ⟨m, x, hx⟩ := (hmem_U u.1).mp u.2; obtain ⟨n, y, hy⟩ := (hmem_U v.1).mp v.2
        set k := max m n
        let xk := CStarAlgebra.seqConnect (towerStepHom S₀) (le_max_left m n) x
        let yk := CStarAlgebra.seqConnect (towerStepHom S₀) (le_max_right m n) y
        have huv : emb k (xk + yk) = (u + v).1 := by
          rw [sah_add, hemb_conn, hemb_conn, hx, hy]; rfl
        rw [hτ₀_val (u + v) k (xk + yk) huv, hτ₀_val u m x hx, hτ₀_val v n y hy,
          map_add (towerTrace S₀ k) xk yk, towerTrace_seqConnect, towerTrace_seqConnect]
      map_smul' := fun c u ↦ by
        obtain ⟨m, x, hx⟩ := (hmem_U u.1).mp u.2
        have hcu : emb m (c • x) = (c • u).1 := by rw [sah_smul, hx]; rfl
        rw [hτ₀_val (c • u) m (c • x) hcu, hτ₀_val u m x hx,
          map_smul (towerTrace S₀ m) c x]; rfl }
  let τ₀ : U →L[ℂ] ℂ := τ₀_lm.mkContinuous 1 fun u ↦ by
    obtain ⟨m, x, hx⟩ := (hmem_U u.1).mp u.2
    change ‖τ₀_fun u‖ ≤ 1 * ‖u.1‖
    rw [one_mul, hτ₀_val u m x hx, ← hx, hemb_norm m x]
    exact norm_towerTrace_le S₀ m x
  have hdense_U : DenseRange U.subtypeL :=
    Dense.mono (fun y hy ↦ by
      rw [Set.mem_iUnion] at hy; rcases hy with ⟨n, x, rfl⟩
      exact ⟨⟨emb n x, (hmem_U _).mpr ⟨n, x, rfl⟩⟩, rfl⟩) hemb_dense
  let τ_clm : A →L[ℂ] ℂ := τ₀.extend U.subtypeL
  have hτ_emb : ∀ n (x : towerVNA S₀ n), τ_clm (emb n x) = towerTrace S₀ n x := fun n x ↦ by
    let u : U := ⟨emb n x, (hmem_U _).mpr ⟨n, x, rfl⟩⟩
    change τ_clm (U.subtypeL u) = _
    rw [τ₀.extend_eq hdense_U U.subtypeₗᵢ.isometry.isUniformInducing u]
    exact hτ₀_val u n x rfl
  have hτ_pos : ∀ a : A, 0 ≤ a → 0 ≤ τ_clm a := fun a ha ↦ by
    rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at ha; rcases ha with ⟨y, rfl⟩
    have hcl : IsClosed {z : ℂ | 0 ≤ z} := by
      have hset : {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} := by
        ext z; exact ⟨fun h ↦ ⟨(Complex.le_def.mp h).1, (Complex.le_def.mp h).2.symm⟩,
          fun ⟨h1, h2⟩ ↦ Complex.le_def.mpr ⟨h1, h2.symm⟩⟩
      rw [hset]
      exact (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_eq Complex.continuous_im continuous_const)
    exact closure_minimal (by
      rintro z hz; rw [Set.mem_iUnion] at hz; rcases hz with ⟨n, x, rfl⟩
      change 0 ≤ τ_clm (star (emb n x) * emb n x)
      rw [← sah_star, ← sah_mul, hτ_emb n (star x * x)]
      exact (towerTrace S₀ n).map_nonneg (star_mul_self_nonneg x))
      (hcl.preimage (τ_clm.continuous.comp (continuous_star.mul continuous_id))) (hemb_dense y)
  let τInf : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ τ_clm.toLinearMap hτ_pos
  have hτInf_tr : τInf.IsTracialState := by
    refine ⟨by change τ_clm 1 = 1
               rw [← sah_one (emb 0), hτ_emb 0 1, (isTracialState_towerTrace S₀ 0).map_one],
      fun a b ↦ ?_⟩
    have hfor_a : ∀ n (x : towerVNA S₀ n), τInf (emb n x * b) = τInf (b * emb n x) := fun n x ↦
      (show Set.EqOn (fun z : A ↦ τ_clm (emb n x * z))
          (fun z : A ↦ τ_clm (z * emb n x)) (⋃ m, Set.range (emb m)) from
        fun z hz ↦ by
          rw [Set.mem_iUnion] at hz; rcases hz with ⟨m, y, rfl⟩
          set k := max n m
          have hx : emb n x = emb k (CStarAlgebra.seqConnect (towerStepHom S₀)
              (le_max_left n m) x) := (hemb_conn _ _).symm
          have hy : emb m y = emb k (CStarAlgebra.seqConnect (towerStepHom S₀)
              (le_max_right n m) y) := (hemb_conn _ _).symm
          dsimp only
          rw [hx, hy, ← sah_mul, ← sah_mul, hτ_emb, hτ_emb,
            (isTracialState_towerTrace S₀ k).map_mul_comm]).closure
        (τ_clm.continuous.comp (continuous_const.mul continuous_id))
        (τ_clm.continuous.comp (continuous_id.mul continuous_const)) (hemb_dense b)
    exact (show Set.EqOn (fun z : A ↦ τ_clm (z * b))
        (fun z : A ↦ τ_clm (b * z)) (⋃ n, Set.range (emb n)) from
      fun z hz ↦ by rw [Set.mem_iUnion] at hz; rcases hz with ⟨n, x, rfl⟩; exact hfor_a n x).closure
      (τ_clm.continuous.comp (continuous_id.mul continuous_const))
      (τ_clm.continuous.comp (continuous_const.mul continuous_id)) (hemb_dense a)
  exact ⟨τInf, hτInf_tr, hτ_emb⟩

private lemma exists_stage_isometry_abstract {β : ℝ} (S₀ : TowerStage β)
    {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (emb : ∀ n : ℕ, towerVNA S₀ n →⋆ₐ[ℂ] A)
    {τInf : A →ₚ[ℂ] ℂ}
    (hτInf_emb : ∀ n (x : towerVNA S₀ n), τInf (emb n x) = towerTrace S₀ n x)
    (k : ℕ) :
    ∃ V : (stageAt S₀ k).H →ₗᵢ[ℂ] τInf.GNS,
      ∀ x : (stageAt S₀ k).M₁,
        V (x.1 (stageAt S₀ k).Ω) = τInf.toGNS (emb (k + 1) (stageIsoM1 (stageAt S₀ k) x)) := by
  let S := stageAt S₀ k
  let emb' : (nextStage S).M₀ →⋆ₐ[ℂ] A := emb (k + 1)
  have hnorm : ∀ x : S.M₁, ‖τInf.toGNS (emb' (stageIsoM1 S x))‖ = ‖x.1 S.Ω‖ := fun x ↦ by
    have h1 : ‖τInf.toGNS (emb' (stageIsoM1 S x))‖ ^ 2 =
        (vectorTrace S.M₁ S.Ω (star x * x)).re := by
      rw [norm_toGNS_sq_eq_re, ← sah_star emb', ← sah_mul emb',
        show τInf (emb' (star (stageIsoM1 S x) * stageIsoM1 S x)) =
          towerTrace S₀ (k + 1) (star (stageIsoM1 S x) * stageIsoM1 S x) from
          hτInf_emb (k + 1) _,
        ← sae_star (stageIsoM1 S), ← sae_mul (stageIsoM1 S), towerTrace_stageIsoM1 S₀ k]
    have h2 : ‖x.1 S.Ω‖ ^ 2 = (vectorTrace S.M₁ S.Ω (star x * x)).re := by
      have hc : ((‖x.1 S.Ω‖ ^ 2 : ℝ) : ℂ) = vectorTrace S.M₁ S.Ω (star x * x) := by
        rw [vectorTrace_apply]
        change ((‖x.1 S.Ω‖ ^ 2 : ℝ) : ℂ) = ⟪S.Ω, (star x.1 * x.1) S.Ω⟫_ℂ
        rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, star_star, inner_self_eq_norm_sq_to_K,
          Complex.ofReal_pow]; rfl
      exact (congrArg Complex.re hc).trans rfl
    nlinarith [norm_nonneg (τInf.toGNS (emb' (stageIsoM1 S x))), norm_nonneg (x.1 S.Ω)]
  let orb : Submodule ℂ S.H :=
    S.M₁.toStarSubalgebra.toSubalgebra.toSubmodule.map
      (ContinuousLinearMap.apply ℂ S.H S.Ω).toLinearMap
  have hdense_orb : DenseRange orb.subtypeL := by
    have h := S.hΩ.isCyclic; rw [isCyclicVector_iff, cyclicSubspace_def] at h
    intro v; have hv : v ∈ (orb.topologicalClosure : Set S.H) := by rw [h]; trivial
    rw [Submodule.topologicalClosure_coe] at hv
    simpa only [Submodule.coe_subtypeL, Submodule.coe_subtype, Subtype.range_coe_subtype,
      SetLike.setOfPred_mem_eq] using hv
  have hwdV : ∀ x y : S.M₁, x.1 S.Ω = y.1 S.Ω →
      τInf.toGNS (emb' (stageIsoM1 S x)) = τInf.toGNS (emb' (stageIsoM1 S y)) :=
    fun x y hxy ↦ by
      have h0 : (x - y).1 S.Ω = 0 := by change x.1 S.Ω - y.1 S.Ω = 0; rw [hxy, sub_self]
      rw [sub_eq_zero.mp (Subtype.ext (S.hΩ.isSeparatingVector (x - y).2 h0) : x - y = 0)]
  let f₀ : orb →ₗᵢ[ℂ] τInf.GNS :=
    { toFun := fun v ↦ τInf.toGNS (emb' (stageIsoM1 S ⟨v.2.choose, v.2.choose_spec.1⟩))
      map_add' := fun u v ↦ by
        let xu : S.M₁ := ⟨u.2.choose, u.2.choose_spec.1⟩
        let xv : S.M₁ := ⟨v.2.choose, v.2.choose_spec.1⟩
        let xuv : S.M₁ := ⟨(u + v).2.choose, (u + v).2.choose_spec.1⟩
        have h1 : (u + v).2.choose S.Ω = (u + v).1 := (u + v).2.choose_spec.2
        have h2 : u.2.choose S.Ω = u.1 := u.2.choose_spec.2
        have h3 : v.2.choose S.Ω = v.1 := v.2.choose_spec.2
        have h : τInf.toGNS (emb' (stageIsoM1 S xuv)) =
            τInf.toGNS (emb' (stageIsoM1 S (xu + xv))) :=
          hwdV xuv (xu + xv) (by change (u + v).2.choose S.Ω = u.2.choose S.Ω + v.2.choose S.Ω
                                 rw [h1, h2, h3]; rfl)
        rw [h, sae_add (stageIsoM1 S), sah_add emb', map_add]
      map_smul' := fun c u ↦ by
        let xu : S.M₁ := ⟨u.2.choose, u.2.choose_spec.1⟩
        let xcu : S.M₁ := ⟨(c • u).2.choose, (c • u).2.choose_spec.1⟩
        have h1 : (c • u).2.choose S.Ω = (c • u).1 := (c • u).2.choose_spec.2
        have h2 : u.2.choose S.Ω = u.1 := u.2.choose_spec.2
        have h : τInf.toGNS (emb' (stageIsoM1 S xcu)) =
            τInf.toGNS (emb' (stageIsoM1 S (c • xu))) :=
          hwdV xcu (c • xu) (by change (c • u).2.choose S.Ω = c • (u.2.choose S.Ω)
                                rw [h1, h2]; rfl)
        rw [h, sae_smul (stageIsoM1 S), sah_smul emb', map_smul]; rfl
      norm_map' := fun u ↦ by
        let xu : S.M₁ := ⟨u.2.choose, u.2.choose_spec.1⟩
        have h2 : xu.1 S.Ω = u.1 := u.2.choose_spec.2
        change ‖τInf.toGNS (emb' (stageIsoM1 S xu))‖ = ‖u.1‖
        rw [hnorm xu, h2] }
  let V_clm : S.H →L[ℂ] τInf.GNS := f₀.toContinuousLinearMap.extend orb.subtypeL
  have hV_orb : ∀ x : S.M₁, V_clm (x.1 S.Ω) = τInf.toGNS (emb' (stageIsoM1 S x)) :=
    fun x ↦ by
    have hxmem : x.1 S.Ω ∈ orb := ⟨x.1, x.2, rfl⟩
    change V_clm (orb.subtypeL ⟨x.1 S.Ω, hxmem⟩) = _
    rw [f₀.toContinuousLinearMap.extend_eq hdense_orb orb.subtypeₗᵢ.isometry.isUniformInducing]
    exact hwdV ⟨hxmem.choose, hxmem.choose_spec.1⟩ x hxmem.choose_spec.2
  have hV_norm : ∀ ξ : S.H, ‖V_clm ξ‖ = ‖ξ‖ := fun ξ ↦
    congrFun (S.hΩ.isCyclic.denseRange_orbit.equalizer
      (continuous_norm.comp V_clm.continuous) continuous_norm
      (funext fun x ↦ by
        dsimp only [Function.comp_apply]
        rw [hV_orb x, hnorm x])) ξ
  exact ⟨⟨V_clm.toLinearMap, hV_norm⟩, hV_orb⟩

private lemma inductiveLimit_stage_bicommutant_abstract {β : ℝ} (S₀ : TowerStage β)
    {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (emb : ∀ n : ℕ, towerVNA S₀ n →⋆ₐ[ℂ] A)
    (hemb_conn : ∀ {m n : ℕ} (hmn : m ≤ n) (x : towerVNA S₀ m),
      emb n (CStarAlgebra.seqConnect (towerStepHom S₀) hmn x) = emb m x)
    (hemb_iso : ∀ n : ℕ, Isometry (emb n))
    (hemb_dense : Dense (⋃ n : ℕ, Set.range (emb n)))
    {τInf : A →ₚ[ℂ] ℂ} (hτInf_tr : τInf.IsTracialState)
    (hτInf_emb : ∀ n (x : towerVNA S₀ n), τInf (emb n x) = towerTrace S₀ n x)
    (n : ℕ) :
    let π := τInf.gnsStarAlgHom.comp (emb n)
    (∀ a : towerVNA S₀ n, ‖π a‖ = ‖a‖) ∧
      (Set.range π).centralizer.centralizer = Set.range π := by
  intro π
  have hemb_norm : ∀ m (x : towerVNA S₀ m), ‖emb m x‖ = ‖x‖ := fun m x ↦ by
    simpa only [dist_zero_right, sah_zero] using (hemb_iso m).dist_eq x 0
  have hπ_norm : ∀ a : towerVNA S₀ n, ‖π a‖ = ‖a‖ := fun a ↦ by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun ξ ↦ ?_
      have hle : ∀ b : A, ‖π a (τInf.toGNS b)‖ ≤ ‖a‖ * ‖τInf.toGNS b‖ := fun b ↦ by
        change ‖τInf.gnsStarAlgHom (emb n a) (τInf.toGNS b)‖ ≤ _
        rw [gnsStarAlgHom_apply_toGNS]
        exact (norm_toGNS_mul_le_left τInf (emb n a) b).trans (by rw [hemb_norm n a])
      exact (isClosed_le (continuous_norm.comp (π a).continuous)
        (continuous_const.mul continuous_norm)).closure_subset_iff.mpr
        (by rintro _ ⟨b, rfl⟩; exact hle b) (τInf.denseRange_toGNS ξ)
    · let S := stageAt S₀ n
      obtain ⟨V, hV⟩ := exists_stage_isometry_abstract S₀ emb hτInf_emb n
      have hinter : ∀ ξ : S.H, π a (V ξ) = V (a.1 ξ) := fun ξ ↦
        congrFun (S.hΩ.isCyclic.denseRange_orbit.equalizer
          ((π a).continuous.comp V.continuous) (V.continuous.comp a.1.continuous)
          (funext fun y ↦ by
            dsimp only [Function.comp_apply]
            have hVy : V (y.1 S.Ω) = τInf.toGNS (emb (n + 1) (stageIsoM1 S y)) := hV y
            have hVay : V ((inclusion S.hLe a * y).1 S.Ω) =
                τInf.toGNS (emb (n + 1) (stageIsoM1 S (inclusion S.hLe a * y))) :=
              hV (inclusion S.hLe a * y)
            have ha : emb n a = emb (n + 1) (towerStepHom S₀ n a) := by
              rw [← CStarAlgebra.seqConnect_succ (towerStepHom S₀) n, hemb_conn]
            change τInf.gnsStarAlgHom (emb n a) (V (y.1 S.Ω)) = V ((inclusion S.hLe a * y).1 S.Ω)
            rw [hVy, hVay, ha, gnsStarAlgHom_apply_toGNS]
            let emb' : (nextStage S).M₀ →⋆ₐ[ℂ] A := emb (n + 1)
            change τInf.toGNS (emb' (stageIsoM1 S (inclusion S.hLe a)) * emb' (stageIsoM1 S y)) =
              τInf.toGNS (emb' (stageIsoM1 S (inclusion S.hLe a * y)))
            rw [← sah_mul emb', ← sae_mul (stageIsoM1 S)])) ξ
      change ‖a.1‖ ≤ ‖π a‖
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
      rw [← V.norm_map (a.1 ξ), ← hinter ξ]
      exact ((π a).le_opNorm (V ξ)).trans (by rw [V.norm_map ξ])
  refine ⟨hπ_norm, ?_⟩
  let D : Set τInf.GNS := τInf.toGNS '' (⋃ m : ℕ, Set.range (emb m))
  have hD_dense : Dense D :=
    DenseRange.dense_image τInf.denseRange_toGNS
      (ContinuousLinearMap.continuous (τInf.toGNS.mkContinuous 1 fun a ↦ by
        rw [one_mul]; exact norm_toGNS_le hτInf_tr.map_one a)) hemb_dense
  refine centralizer_centralizer_eq_of_isometric_wot_ball π hπ_norm hD_dense
    fun u hu v hv ε hε ↦ ?_
  rcases hu with ⟨_, hu', rfl⟩; rw [Set.mem_iUnion] at hu'; rcases hu' with ⟨m₁, y₁, rfl⟩
  rcases hv with ⟨_, hv', rfl⟩; rw [Set.mem_iUnion] at hv'; rcases hv' with ⟨m₂, y₂, rfl⟩
  set m := max n (max m₁ m₂)
  let y₁' := CStarAlgebra.seqConnect (towerStepHom S₀) (le_trans (le_max_left m₁ m₂)
    (le_max_right n _)) y₁
  let y₂' := CStarAlgebra.seqConnect (towerStepHom S₀) (le_trans (le_max_right m₁ m₂)
    (le_max_right n _)) y₂
  obtain ⟨w, hw⟩ := exists_towerCondExpLe S₀ (le_max_left n _) (y₂' * star y₁')
  let S := stageAt S₀ n
  refine ⟨1, fun _ ↦ (star w).1 S.Ω, fun _ ↦ S.Ω, fun x ↦ ?_⟩
  rw [Finset.univ_unique, Finset.sum_singleton]
  have hinner : ⟪τInf.toGNS (emb m₁ y₁), π x (τInf.toGNS (emb m₂ y₂))⟫_ℂ =
      ⟪(star w).1 S.Ω, x.1 S.Ω⟫_ℂ := by
    change ⟪τInf.toGNS (emb m₁ y₁), τInf.gnsStarAlgHom (emb n x) (τInf.toGNS (emb m₂ y₂))⟫_ℂ = _
    rw [gnsStarAlgHom_apply_toGNS, inner_toGNS]
    have h1 : emb m₁ y₁ = emb m y₁' := (hemb_conn _ _).symm
    have h2 : emb m₂ y₂ = emb m y₂' := (hemb_conn _ _).symm
    have hx : emb n x = emb m (CStarAlgebra.seqConnect (towerStepHom S₀) (le_max_left n _) x) :=
      (hemb_conn _ _).symm
    rw [h1, h2, hx, ← sah_star, ← sah_mul, ← sah_mul, hτInf_emb m,
      (isTracialState_towerTrace S₀ m).map_mul_comm (star y₁'), mul_assoc,
      (isTracialState_towerTrace S₀ m).map_mul_comm _ (y₂' * star y₁'), hw x]
    change vectorTrace S.M₁ S.Ω (inclusion S.hLe (w * x)) = _
    rw [vectorTrace_apply]
    change ⟪S.Ω, (w.1 * x.1) S.Ω⟫_ℂ = ⟪(star w.1) S.Ω, x.1 S.Ω⟫_ℂ
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint]
  rw [hinner, sub_self, norm_zero]; positivity

private lemma separableSpace_inductiveLimit_gns {β : ℝ} (S₀ : TowerStage β)
    {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (emb : ∀ n : ℕ, towerVNA S₀ n →⋆ₐ[ℂ] A)
    (hemb_conn : ∀ {m n : ℕ} (hmn : m ≤ n) (x : towerVNA S₀ m),
      emb n (CStarAlgebra.seqConnect (towerStepHom S₀) hmn x) = emb m x)
    (hemb_dense : Dense (⋃ n : ℕ, Set.range (emb n)))
    {τInf : A →ₚ[ℂ] ℂ} (hτInf_tr : τInf.IsTracialState)
    (hτInf_emb : ∀ n (x : towerVNA S₀ n), τInf (emb n x) = towerTrace S₀ n x) :
    TopologicalSpace.SeparableSpace τInf.GNS := by
  have hV_ex := fun k ↦ exists_stage_isometry_abstract S₀ emb hτInf_emb k
  have hU_sep : TopologicalSpace.IsSeparable (⋃ k : ℕ, Set.range (hV_ex k).choose) :=
    TopologicalSpace.isSeparable_iUnion.mpr fun k ↦
      TopologicalSpace.isSeparable_range (hV_ex k).choose.continuous
  have hU_dense : Dense (⋃ k : ℕ, Set.range (hV_ex k).choose) := by
    have h1 : Dense (τInf.toGNS '' (⋃ n : ℕ, Set.range (emb n))) :=
      DenseRange.dense_image τInf.denseRange_toGNS
        (ContinuousLinearMap.continuous (τInf.toGNS.mkContinuous 1 fun a ↦ by
          rw [one_mul]; exact norm_toGNS_le hτInf_tr.map_one a)) hemb_dense
    refine h1.mono ?_
    rintro _ ⟨_, hy, rfl⟩
    rw [Set.mem_iUnion] at hy; rcases hy with ⟨n, x, rfl⟩
    refine Set.mem_iUnion.mpr ⟨n, (inclusion (stageAt S₀ n).hLe x).1 (stageAt S₀ n).Ω, ?_⟩
    rw [(hV_ex n).choose_spec (inclusion (stageAt S₀ n).hLe x)]
    change τInf.toGNS (emb (n + 1) (towerStepHom S₀ n x)) = τInf.toGNS (emb n x)
    rw [← CStarAlgebra.seqConnect_succ (towerStepHom S₀) n, hemb_conn]
  obtain ⟨C, hCc, hCd⟩ := hU_sep
  exact ⟨⟨C, hCc, fun v ↦ closure_minimal hCd isClosed_closure (hU_dense v)⟩⟩

private lemma exists_inductiveLimit_tower_of_rep {β : ℝ} (S₀ : TowerStage β)
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : ∀ n : ℕ, towerVNA S₀ n →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hπ_conn : ∀ {m n : ℕ} (hmn : m ≤ n) (x : towerVNA S₀ m),
      π n (CStarAlgebra.seqConnect (towerStepHom S₀) hmn x) = π m x)
    (hπ_norm : ∀ n (a : towerVNA S₀ n), ‖π n a‖ = ‖a‖)
    (hπ_bic : ∀ n, (Set.range (π n)).centralizer.centralizer = Set.range (π n)) :
    ∃ T : JonesSubfactorTower K β,
      (∀ i : ℕ, T.proj i ≠ 0) ∧
      subfactorIndex (T.alg 0) (T.alg 1) = ENNReal.ofReal β ∧
      ∃ e : T.alg 1 ≃⋆ₐ[ℂ] S₀.M₁,
        ∀ x : T.alg 1, (e x : S₀.H →L[ℂ] S₀.H) ∈ S₀.M₀ ↔ (x : K →L[ℂ] K) ∈ T.alg 0 := by
  let alg : ℕ → VonNeumannAlgebra K := fun n ↦
    { (π n).range with centralizer_centralizer' := hπ_bic n }
  have halg_mono : Monotone alg := fun m n hmn T ⟨x, hx⟩ ↦
    ⟨CStarAlgebra.seqConnect (towerStepHom S₀) hmn x, by
      change π n _ = T; rw [hπ_conn]; exact hx⟩
  let proj : ℕ → K →L[ℂ] K := fun i ↦ π (i + 2) (towerProj S₀ i)
  let hT_tower : JonesSubfactorTower K β :=
    { one_le_index := S₀.h1β
      alg := alg, alg_mono := halg_mono, proj := proj
      isStarProjection_proj := fun i ↦
        ⟨by rw [IsIdempotentElem, ← sah_mul, (isStarProjection_towerProj S₀ i).1.eq],
         by rw [IsSelfAdjoint, ← sah_star, (isStarProjection_towerProj S₀ i).2.star_eq]⟩
      proj_mem_alg := fun i ↦ ⟨towerProj S₀ i, rfl⟩
      proj_mem_commutant := fun i ↦ mem_commutant_iff.mpr fun X hX ↦ by
        rcases hX with ⟨x, rfl⟩
        have hx : π i x = π (i + 2) (CStarAlgebra.seqConnect (towerStepHom S₀)
            (show i ≤ i + 2 by omega) x) := (hπ_conn _ _).symm
        change π i x * proj i = proj i * π i x
        rw [hx]; change π (i + 2) _ * π (i + 2) _ = π (i + 2) _ * π (i + 2) _
        rw [← sah_mul, ← sah_mul, towerProj_comm_alg S₀ i x]
      proj_comm_of_add_two_le := fun {i j} hij ↦ by
        have hi : proj i = π (j + 2) (CStarAlgebra.seqConnect (towerStepHom S₀)
            (show j ≤ j + 2 by omega) (CStarAlgebra.seqConnect (towerStepHom S₀) hij
              (towerProj S₀ i))) := by
          change π (i + 2) (towerProj S₀ i) = _
          rw [hπ_conn, hπ_conn]
        rw [hi]; change π (j + 2) _ * π (j + 2) _ = π (j + 2) _ * π (j + 2) _
        rw [← sah_mul, ← sah_mul, towerProj_comm_alg S₀ j _]
      proj_mul_succ_mul := fun i ↦ by
        have hi : proj i = π (i + 3) (towerStepHom S₀ (i + 2) (towerProj S₀ i)) := by
          change π (i + 2) _ = _
          rw [← CStarAlgebra.seqConnect_succ (towerStepHom S₀) (i + 2), hπ_conn]
        rw [hi]; change π (i + 3) _ * π (i + 3) _ * π (i + 3) _ = β⁻¹ • π (i + 3) _
        rw [← sah_mul, ← sah_mul, (towerProj_tlj S₀ i).2, sah_smul, ← Complex.coe_smul,
          Complex.ofReal_inv]
      succ_mul_proj_mul := fun i ↦ by
        have hi : proj i = π (i + 3) (towerStepHom S₀ (i + 2) (towerProj S₀ i)) := by
          change π (i + 2) _ = _
          rw [← CStarAlgebra.seqConnect_succ (towerStepHom S₀) (i + 2), hπ_conn]
        rw [hi]; change π (i + 3) _ * π (i + 3) _ * π (i + 3) _ = β⁻¹ • π (i + 3) _
        rw [← sah_mul, ← sah_mul, (towerProj_tlj S₀ i).1, sah_smul, ← Complex.coe_smul,
          Complex.ofReal_inv] }
  have hπ_inj : ∀ n, Function.Injective (π n) := fun n x y hxy ↦
    sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hπ_norm n (x -
      y), sah_sub, hxy, sub_self, norm_zero]))
  let heqv : ∀ n : ℕ, alg n ≃⋆ₐ[ℂ] towerVNA S₀ n := fun n ↦
    (StarAlgEquiv.ofBijective
      ({ toFun := fun x ↦ ⟨π n x, ⟨x, rfl⟩⟩
         map_one' := Subtype.ext (sah_one (π n))
         map_mul' := fun x y ↦ Subtype.ext (sah_mul (π n) x y)
         map_zero' := Subtype.ext (sah_zero (π n))
         map_add' := fun x y ↦ Subtype.ext (sah_add (π n) x y)
         commutes' := fun c ↦ Subtype.ext ((π n).commutes c)
         map_star' := fun x ↦ Subtype.ext (sah_star (π n) x) } : towerVNA S₀ n →⋆ₐ[ℂ] alg n)
      ⟨fun x y h ↦ hπ_inj n (congrArg (fun z : alg n ↦ z.1) h),
       fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩).symm
  have hproj_ne : ∀ i : ℕ, hT_tower.proj i ≠ 0 := fun i h0 ↦ by
    have htp0 : towerProj S₀ i = 0 := norm_eq_zero.mp <| by
      rw [← hπ_norm (i + 2) (towerProj S₀ i)]
      change ‖hT_tower.proj i‖ = 0
      rw [h0, norm_zero]
    let S := stageAt S₀ i
    have h1 := (stageIsoM1 (stageAt S₀ (i + 1))).injective
      (htp0.trans (stageIsoM1 (stageAt S₀ (i + 1))).toStarAlgHom.map_zero'.symm)
    have h2 := (stageIsoM2 S).injective (h1.trans (stageIsoM2 S).toStarAlgHom.map_zero'.symm)
    exact basicConstructionProj_ne_zero S.hΩ S.hLe (congrArg Subtype.val h2)
  let e₁ : hT_tower.alg 1 ≃⋆ₐ[ℂ] S₀.M₁ := (heqv 1).trans (stageIsoM1 S₀).symm
  have hπ_heqv : ∀ (n : ℕ) (x : alg n), π n (heqv n x) = x.1 := fun n x ↦
    congrArg Subtype.val ((heqv n).symm_apply_apply x)
  have he₁_sub : ∀ x : hT_tower.alg 1,
      (e₁ x : S₀.H →L[ℂ] S₀.H) ∈ S₀.M₀ ↔ (x : K →L[ℂ] K) ∈ hT_tower.alg 0 := fun x ↦ by
    have h_e₁_eq : stageIsoM1 S₀ (e₁ x) = heqv 1 x :=
      (stageIsoM1 S₀).apply_symm_apply (heqv 1 x : (nextStage S₀).M₀)
    constructor
    · intro hx
      let a : towerVNA S₀ 0 := ⟨(e₁ x).1, hx⟩
      have hinc : inclusion S₀.hLe a = e₁ x := Subtype.ext rfl
      refine ⟨a, ?_⟩
      change π 0 a = x.1
      rw [← hπ_conn (Nat.le_succ 0) a, CStarAlgebra.seqConnect_succ]
      change π 1 (stageIsoM1 S₀ (inclusion S₀.hLe a)) = x.1
      rw [hinc, h_e₁_eq, hπ_heqv 1 x]
    · rintro ⟨a, ha⟩
      have h1 : π 1 (towerStepHom S₀ 0 a) = π 1 (heqv 1 x) := by
        rw [← CStarAlgebra.seqConnect_succ (towerStepHom S₀) 0, hπ_conn (Nat.le_succ 0) a,
          hπ_heqv 1 x]
        exact ha
      have h2 : stageIsoM1 S₀ (inclusion S₀.hLe a) = stageIsoM1 S₀ (e₁ x) :=
        (hπ_inj 1 h1).trans h_e₁_eq.symm
      have h3 : inclusion S₀.hLe a = e₁ x := (stageIsoM1 S₀).injective h2
      rw [← congrArg Subtype.val h3]
      exact a.2
  have hidx : subfactorIndex (hT_tower.alg 0) (hT_tower.alg 1) = ENNReal.ofReal β := by
    obtain ⟨D₀, hD₀⟩ := S₀.hT₀
    obtain ⟨D₁, hD₁⟩ := S₀.hT₁
    rw [subfactorIndex_eq_of_starAlgEquiv (hT_tower.alg_mono (Nat.zero_le 1)) S₀.hLe
        (isTypeII1Factor_of_starAlgEquiv (heqv 0).symm hD₀)
        (isTypeII1Factor_of_starAlgEquiv e₁.symm hD₁) hD₀ hD₁ e₁ he₁_sub,
      subfactorIndex_eq_of_isProjectionFinite S₀.hΩ S₀.hLe hD₀ hD₁ S₀.hfin₂ S₀.hτ₂_tr, ← S₀.hβ]
  exact ⟨hT_tower, hproj_ne, hidx, e₁, he₁_sub⟩

private abbrev HasSeparableJonesTower {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A₀ A₁ : VonNeumannAlgebra H) (β : ℝ) : Prop :=
  ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (_ : TopologicalSpace.SeparableSpace K) (T : JonesSubfactorTower K β),
    (∀ i : ℕ, T.proj i ≠ 0) ∧
    subfactorIndex (T.alg 0) (T.alg 1) = ENNReal.ofReal β ∧
    ∃ e : T.alg 1 ≃⋆ₐ[ℂ] A₁,
      ∀ x : T.alg 1, (e x : H →L[ℂ] H) ∈ A₀ ↔ (x : K →L[ℂ] K) ∈ T.alg 0

private lemma exists_inductiveLimit_tower_abstract {β : ℝ} (S₀ : TowerStage β)
    {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (emb : ∀ n : ℕ, towerVNA S₀ n →⋆ₐ[ℂ] A)
    (hemb_conn : ∀ {m n : ℕ} (hmn : m ≤ n) (x : towerVNA S₀ m),
      emb n (CStarAlgebra.seqConnect (towerStepHom S₀) hmn x) = emb m x)
    (hemb_iso : ∀ n : ℕ, Isometry (emb n))
    (hemb_dense : Dense (⋃ n : ℕ, Set.range (emb n))) :
    HasSeparableJonesTower S₀.M₀ S₀.M₁ β := by
  obtain ⟨τInf, hτInf_tr, hτInf_emb⟩ :=
    exists_inductiveLimit_trace_abstract S₀ emb hemb_conn hemb_iso hemb_dense
  let _ : TopologicalSpace.SeparableSpace τInf.GNS :=
    separableSpace_inductiveLimit_gns S₀ emb hemb_conn hemb_dense hτInf_tr hτInf_emb
  have hbic := fun n ↦ inductiveLimit_stage_bicommutant_abstract S₀ emb hemb_conn hemb_iso
    hemb_dense hτInf_tr hτInf_emb n
  obtain ⟨T, hproj, hidx, e, he⟩ := exists_inductiveLimit_tower_of_rep S₀
    (fun n ↦ τInf.gnsStarAlgHom.comp (emb n))
    (fun hmn x ↦ by change τInf.gnsStarAlgHom (emb _ _) = _; rw [hemb_conn]; rfl)
    (fun n ↦ (hbic n).1) (fun n ↦ (hbic n).2)
  exact ⟨τInf.GNS, inferInstance, inferInstance, inferInstance, inferInstance,
    T, hproj, hidx, e, he⟩

private lemma exists_inductiveLimit_tower {β : ℝ} (S₀ : TowerStage β) :
    HasSeparableJonesTower S₀.M₀ S₀.M₁ β := by
  let _ : PartialOrder (CStarAlgebra.SeqInductiveLimit (towerStepHom S₀)) :=
    CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (CStarAlgebra.SeqInductiveLimit (towerStepHom S₀)) :=
    CStarAlgebra.spectralOrderedRing _
  exact exists_inductiveLimit_tower_abstract S₀
    (CStarAlgebra.SeqInductiveLimit.embed (towerStepHom S₀))
    (fun hmn x ↦ CStarAlgebra.SeqInductiveLimit.embed_seqConnect (towerStepHom S₀) hmn x)
    (fun n ↦ CStarAlgebra.SeqInductiveLimit.isometry_embed (towerStepHom_injective S₀) n)
    (CStarAlgebra.SeqInductiveLimit.dense_iUnion_range_embed (φ := towerStepHom S₀))

private lemma subfactorIndex_quantization_and_tower_of_tracial {K₀ : Type}
    [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    [TopologicalSpace.SeparableSpace K₀]
    {M₀ M₁ : VonNeumannAlgebra K₀} {Ω : K₀} (hΩ : IsTracialCyclicVector M₁ Ω)
    (hLe : M₀ ≤ M₁) {D₀ : M₀ → ℝ≥0∞} {D₁ : M₁ → ℝ≥0∞}
    (hT₀ : StarProjection.IsTypeII1Factor M₀ D₀)
    (hT₁ : StarProjection.IsTypeII1Factor M₁ D₁)
    (hfin : subfactorIndex M₀ M₁ < ⊤) :
    let β := (subfactorIndex M₀ M₁).toReal
    β ∈ TauCeti.TemperleyLieb.jonesIndexValues ∧ HasSeparableJonesTower M₀ M₁ β := by
  intro β
  have hfin₂ : StarProjection.IsProjectionFinite (basicConstructionVNA hΩ hLe) := by
    by_contra hnf
    rw [subfactorIndex_eq_top_of_not_isProjectionFinite hΩ hLe hT₀ hT₁ hnf] at hfin
    exact lt_irrefl ⊤ hfin
  obtain ⟨D₂, hT₂⟩ := exists_isTypeII1Factor_basicConstructionVNA hΩ hLe hT₀ hT₁ hfin₂
  obtain ⟨τ₂, hτ₂_tr, hτ₂_faith, _, hτ₂_approx⟩ :=
    exists_normal_faithful_tracialState_of_isTypeII1Factor hT₂
  obtain ⟨h1β', _, _, _⟩ :=
    markovTrace_basicConstructionVNA hΩ hLe hT₀ hT₁ hτ₂_tr hτ₂_faith
  have hβ_eq : β = ((τ₂ ⟨basicConstructionProj hΩ hLe,
      basicConstructionProj_mem_basicConstructionVNA hΩ hLe⟩).re)⁻¹ := by
    change (subfactorIndex M₀ M₁).toReal = _
    rw [subfactorIndex_eq_of_isProjectionFinite hΩ hLe hT₀ hT₁ hfin₂ hτ₂_tr,
      ENNReal.toReal_ofReal (le_trans zero_le_one h1β')]
  let S₀ : TowerStage β :=
    { H := K₀, instNACG := inferInstance, instIPS := inferInstance
      instCS := inferInstance, instSep := inferInstance
      M₀ := M₀, M₁ := M₁, hLe := hLe, Ω := Ω, hΩ := hΩ
      hT₀ := ⟨D₀, hT₀⟩, hT₁ := ⟨D₁, hT₁⟩, hfin₂ := hfin₂
      τ₂ := τ₂, hτ₂_tr := hτ₂_tr, hτ₂_faith := hτ₂_faith, hτ₂_approx := hτ₂_approx
      h1β := hβ_eq ▸ h1β', hβ := hβ_eq }
  exact ⟨mem_jonesIndexValues_of_towerStage S₀, exists_inductiveLimit_tower S₀⟩

/-- **Jones index quantization and separable Jones subfactor tower**: for any finite-index
inclusion $A_0 \le A_1$ of Type $\mathrm{II}_1$ factors on a separable Hilbert space $H$, the
genuine index $\beta = [A_1 : A_0] \in \mathbb{R}$ belongs to the Jones spectrum
$\{4\cos^2(\pi/n) : n \ge 3\} \cup [4, \infty)$, and there exists a separable Hilbert space $K$
carrying a `JonesSubfactorTower K β` with nonzero Jones projections, index $[T_1 : T_0] = \beta$,
and a pair-preserving $*$-isomorphism `T.alg 1 ≃⋆ₐ[ℂ] A₁` identifying `T.alg 0` with `A₀`. -/
private theorem subfactorIndex_quantization_and_tower_zero {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {A₀ A₁ : VonNeumannAlgebra H} {D₀ : A₀ → ℝ≥0∞} {D₁ : A₁ → ℝ≥0∞}
    (hLe : A₀ ≤ A₁) (hT₀ : StarProjection.IsTypeII1Factor A₀ D₀)
    (hT₁ : StarProjection.IsTypeII1Factor A₁ D₁)
    (hfin : subfactorIndex A₀ A₁ < ⊤) :
    let β := (subfactorIndex A₀ A₁).toReal
    β ∈ TauCeti.TemperleyLieb.jonesIndexValues ∧ HasSeparableJonesTower A₀ A₁ β := by
  obtain ⟨τ₁, hτ₁_tr, hτ₁_faith, _, hτ₁_approx⟩ :=
    exists_normal_faithful_tracialState_of_isTypeII1Factor hT₁
  let _ : TopologicalSpace.SeparableSpace τ₁.GNS := separableSpace_gns hτ₁_approx
  let eG₀ := gnsSubfactorStarAlgEquiv hLe hτ₁_tr hτ₁_faith hτ₁_approx
  let eG₁ := gnsStarAlgEquiv hτ₁_faith hτ₁_approx
  let M₀g := gnsSubfactorVNA hLe hτ₁_tr hτ₁_faith hτ₁_approx
  let M₁g := gnsVonNeumannAlgebra hτ₁_faith hτ₁_approx
  let hLeg := gnsSubfactorVNA_le hLe hτ₁_tr hτ₁_faith hτ₁_approx
  let hΩg := isTracialCyclicVector_gnsVector hτ₁_tr hτ₁_faith hτ₁_approx
  have hT₀g := isTypeII1Factor_of_starAlgEquiv eG₀ hT₀
  have hT₁g := isTypeII1Factor_of_starAlgEquiv eG₁ hT₁
  have hidx_g : subfactorIndex A₀ A₁ = subfactorIndex M₀g M₁g :=
    subfactorIndex_eq_of_starAlgEquiv hLe hLeg hT₀ hT₁ hT₀g hT₁g eG₁ fun x ↦
      mem_gnsSubfactorVNA_gnsStarAlgEquiv_iff hLe hτ₁_tr hτ₁_faith hτ₁_approx x
  rw [hidx_g] at hfin ⊢
  obtain ⟨hq, K, i1, i2, i3, i4, T, hproj, hidx, e, he⟩ :=
    subfactorIndex_quantization_and_tower_of_tracial hΩg hLeg hT₀g hT₁g hfin
  refine ⟨hq, K, i1, i2, i3, i4, T, hproj, hidx, e.trans eG₁.symm, fun x ↦ ?_⟩
  rw [StarAlgEquiv.trans_apply,
    ← mem_gnsSubfactorVNA_gnsStarAlgEquiv_iff hLe hτ₁_tr hτ₁_faith hτ₁_approx (eG₁.symm (e x)),
    eG₁.apply_symm_apply]
  exact he x

/-- **Subfactor index quantization and concrete Jones tower realization**: for any finite-index
inclusion $A_0 \le A_1$ of Type $\mathrm{II}_1$ factors on a separable Hilbert space $H$, the
genuine index $\beta = [A_1 : A_0] \in \mathbb{R}$ belongs to the Jones spectrum
$\{4\cos^2(\pi/n) : n \ge 3\} \cup [4, \infty)$, and there exists a separable Hilbert space $K$
carrying a `JonesSubfactorTower K β` with nonzero Jones projections, index $[T_1 : T_0] = \beta$,
and a pair-preserving $*$-isomorphism `T.alg 1 ≃⋆ₐ[ℂ] A₁` identifying `T.alg 0` with `A₀`. -/
theorem subfactorIndex_quantization_and_tower.{u} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {A₀ A₁ : VonNeumannAlgebra H} {D₀ : A₀ → ℝ≥0∞} {D₁ : A₁ → ℝ≥0∞}
    (hLe : A₀ ≤ A₁) (hT₀ : StarProjection.IsTypeII1Factor A₀ D₀)
    (hT₁ : StarProjection.IsTypeII1Factor A₁ D₁)
    (hfin : subfactorIndex A₀ A₁ < ⊤) :
    let β := (subfactorIndex A₀ A₁).toReal
    β ∈ TauCeti.TemperleyLieb.jonesIndexValues ∧
      ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (_ : TopologicalSpace.SeparableSpace K) (T : JonesSubfactorTower K β),
        (∀ i : ℕ, T.proj i ≠ 0) ∧
        subfactorIndex (T.alg 0) (T.alg 1) = ENNReal.ofReal β ∧
        (∃ e : T.alg 1 ≃⋆ₐ[ℂ] A₁,
          ∀ x : T.alg 1, (e x : H →L[ℂ] H) ∈ A₀ ↔ (x : K →L[ℂ] K) ∈ T.alg 0) := by
  have hinf : ¬ FiniteDimensional ℂ H := fun hfinH ↦
    not_finiteDimensional_of_isTypeII1Factor hT₁
      (FiniteDimensional.of_injective A₁.toSubalgebra.val.toLinearMap Subtype.val_injective)
  obtain ⟨U⟩ := exists_linearIsometryEquiv_lp_nat hinf
  let _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
    lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  have hLeU : mapLinearIsometryEquiv U A₀ ≤ mapLinearIsometryEquiv U A₁ := fun T hT ↦ by
    rw [mem_mapLinearIsometryEquiv_iff] at hT ⊢
    exact hLe hT
  have hT₀U := isTypeII1Factor_mapLinearIsometryEquiv U hT₀
  have hT₁U := isTypeII1Factor_mapLinearIsometryEquiv U hT₁
  have hidxU : subfactorIndex (mapLinearIsometryEquiv U A₀) (mapLinearIsometryEquiv U A₁) =
      subfactorIndex A₀ A₁ := subfactorIndex_mapLinearIsometryEquiv U A₀ A₁
  dsimp only
  rw [← hidxU] at hfin ⊢
  obtain ⟨hq, K, i1, i2, i3, i4, T, hproj, hidx, e, he⟩ :=
    subfactorIndex_quantization_and_tower_zero hLeU hT₀U hT₁U hfin
  refine ⟨hq, K, i1, i2, i3, i4, T, hproj, hidx,
    e.trans (mapLinearIsometryEquivStarAlgEquiv U A₁).symm, fun x ↦ ?_⟩
  rw [StarAlgEquiv.trans_apply, coe_mapLinearIsometryEquivStarAlgEquiv_symm_apply,
    ← mem_mapLinearIsometryEquiv_iff]
  exact he x

/-- **Unconditional proof of the Murray–von Neumann / Jones subfactor index and quantization
theorem** under standard Lean axioms, stated directly for the canonical `subfactorIndex`:
normalization $[M : M] = 1$, spatial unitary invariance across arbitrary universes, and for every
finite-index Type $\mathrm{II}_1$ subfactor $A_0 \le A_1$, Jones index quantization together with
a separable Jones subfactor tower with nonzero projections, matching index $[T_1 : T_0] =
[A_1 : A_0]$, and a pair-preserving $*$-isomorphism `T.alg 1 ≃⋆ₐ[ℂ] A₁` identifying `T.alg 0` with
`A₀`. -/
theorem murrayVonNeumann_jones_subfactor_index_proved.{u, v} :
    (∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H]
        (M : VonNeumannAlgebra H) {D : M → ℝ≥0∞},
        StarProjection.IsTypeII1Factor M D → subfactorIndex M M = 1) ∧
    (∀ {H₁ : Type u} {H₂ : Type v}
        [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
        [TopologicalSpace.SeparableSpace H₁]
        [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
        [TopologicalSpace.SeparableSpace H₂]
        (U : H₁ ≃ₗᵢ[ℂ] H₂) (A₀ A₁ : VonNeumannAlgebra H₁),
        subfactorIndex (mapLinearIsometryEquiv U A₀) (mapLinearIsometryEquiv U A₁) =
          subfactorIndex A₀ A₁) ∧
    (∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H]
        {A₀ A₁ : VonNeumannAlgebra H} {D₀ : A₀ → ℝ≥0∞} {D₁ : A₁ → ℝ≥0∞},
        A₀ ≤ A₁ → StarProjection.IsTypeII1Factor A₀ D₀ → StarProjection.IsTypeII1Factor A₁ D₁ →
        subfactorIndex A₀ A₁ < ⊤ →
        (subfactorIndex A₀ A₁).toReal ∈ TauCeti.TemperleyLieb.jonesIndexValues ∧
        ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
          (_ : TopologicalSpace.SeparableSpace K)
          (T : JonesSubfactorTower K (subfactorIndex A₀ A₁).toReal),
          (∀ i : ℕ, T.proj i ≠ 0) ∧
          subfactorIndex (T.alg 0) (T.alg 1) = subfactorIndex A₀ A₁ ∧
          ∃ e : T.alg 1 ≃⋆ₐ[ℂ] A₁,
            ∀ x : T.alg 1, (e x : H →L[ℂ] H) ∈ A₀ ↔ (x : K →L[ℂ] K) ∈ T.alg 0) := by
  refine ⟨fun {_ _ _ _ _} M {_} hT ↦ subfactorIndex_self M hT,
    fun {_ _ _ _ _ _ _ _ _ _} U A₀ A₁ ↦ subfactorIndex_mapLinearIsometryEquiv U A₀ A₁,
    fun {_ _ _ _ _ _ _ _ _} hLe hT₀ hT₁ hfin ↦ ?_⟩
  obtain ⟨hq, K, i1, i2, i3, i4, T, hproj, hidx, e, he⟩ :=
    subfactorIndex_quantization_and_tower hLe hT₀ hT₁ hfin
  exact ⟨hq, K, i1, i2, i3, i4, T, hproj, hidx.trans (ENNReal.ofReal_toReal hfin.ne), e, he⟩

end IteratedTowerAndQuantization

end PaperLib.VonNeumannAlgebra
