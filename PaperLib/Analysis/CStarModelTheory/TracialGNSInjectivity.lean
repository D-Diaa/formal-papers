module

public import PaperLib.Analysis.CStarAlgebra.Irreducible
public import PaperLib.Analysis.CStarModelTheory.EffrosLance
public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import PaperLib.Analysis.VonNeumannAlgebra.PropertyGamma
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic

import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import PaperLib.Analysis.OperatorAlgebraClassification.StandardHypertrace
import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
import PaperLib.Analysis.VonNeumannAlgebra.SemifiniteFactor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Unique-Trace GNS Factors, Property $\Gamma$, and Asymptotically Central Contractions

This module analyzes the GNS von Neumann algebra $\pi_\tau(B)''$ associated to the unique tracial
state $\tau$ of a unital complex $C^*$-algebra $B$. It establishes factoriality and Type
$\mathrm{II}_1$ structure when the GNS Hilbert space $\mathcal{H}_\tau$ is infinite-dimensional,
and combines Effros–Lance injectivity (`PaperLib.Analysis.CStarModelTheory.EffrosLance`) with
Connes–Murray–von Neumann Property $\Gamma$ to produce asymptotically central contractions of
near-unit $L^2(\tau)$-norm and vanishing trace in separable unital CPAP $C^*$-algebras.

## Main declarations

* `CStarAlgebra.gnsVonNeumannAlgebra`, `CStarAlgebra.gnsVonNeumannAlgebraTrace`: the GNS von
  Neumann algebra $\pi_\tau(B)''$ on `τ.GNS` and its GNS vector state.
* `CStarAlgebra.isFactor_gnsVonNeumannAlgebra_of_unique_tracialState`,
  `CStarAlgebra.isTypeII1Factor_gnsVonNeumannAlgebra_of_unique_tracialState`: factoriality and
  Type $\mathrm{II}_1$ structure when `τ` is the unique tracial state and `τ.GNS` is
  infinite-dimensional.
* `CStarAlgebra.hasPropertyGamma_gnsVonNeumannAlgebra_of_hasUnitalCPAP`,
  `CStarAlgebra.exists_approxCentral_contraction_of_hasUnitalCPAP`: Property $\Gamma$ and
  asymptotically central contractions for separable unital CPAP $C^*$-algebras with unique trace.
-/

@[expose] public section

open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace NNReal Topology
open Filter Metric TauCeti

namespace CStarAlgebra

local instance instStarOrderedRingVNA {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) : StarOrderedRing M :=
  Subtype.starOrderedRing (𝕜 := ℂ) M

/-! ### 1. Contraction lifting and weak-operator closure utilities -/

section Utilities

private lemma norm_one_le_one_cstar {B : Type*} [CStarAlgebra B] : ‖(1 : B)‖ ≤ 1 := by
  by_cases h1 : (1 : B) = 0; · simp [h1]
  have h0 := CStarRing.norm_star_mul_self (x := (1 : B)); simp only [star_one, mul_one] at h0
  exact (mul_eq_zero.mp (by linarith : ‖(1 : B)‖ * (‖(1 : B)‖ - 1) = 0)).elim
    (fun ha ↦ absurd (norm_eq_zero.mp ha) h1) fun hb ↦ by linarith [sub_eq_zero.mp hb]

private noncomputable def cfcLiftContraction {B : Type*} [CStarAlgebra B] (b₀ : B) : B :=
  b₀ * cfc (fun t : ℝ ↦ (Real.sqrt (max 1 t))⁻¹) (star b₀ * b₀)

private lemma cfcLiftContraction_spec {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
    (π : B →⋆ₐ[ℂ] C) {b₀ : B} (hb₀ : ‖π b₀‖ ≤ 1) :
    ‖cfcLiftContraction b₀‖ ≤ 1 ∧ π (cfcLiftContraction b₀) = π b₀ := by
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  let P₀ : B := star b₀ * b₀
  have hP₀_sa : IsSelfAdjoint P₀ := (star_mul_self_nonneg b₀).isSelfAdjoint
  let f : ℝ → ℝ := fun t ↦ (Real.sqrt (max 1 t))⁻¹
  have hf_cont : Continuous f :=
    Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_const.max continuous_id)) fun t ↦
      ne_of_gt <| Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 t))
  let h : B := cfc f P₀
  have hh_sa : IsSelfAdjoint h := by rw [IsSelfAdjoint, ← cfc_star f P₀]; rfl
  have hhPh_le : h * P₀ * h ≤ 1 := by
    have h1 : h * P₀ = cfc (fun t : ℝ ↦ f t * t) P₀ := by
      rw [show P₀ = cfc (fun t : ℝ ↦ t) P₀ from (cfc_id' ℝ P₀ hP₀_sa).symm]
      change cfc f P₀ * cfc (fun t : ℝ ↦ t) P₀ = _
      rw [← cfc_mul f (fun t : ℝ ↦ t) P₀ hf_cont.continuousOn continuous_id.continuousOn]
      rw [← show P₀ = cfc (fun t : ℝ ↦ t) P₀ from (cfc_id' ℝ P₀ hP₀_sa).symm]
    rw [h1, (cfc_mul (fun t : ℝ ↦ f t * t) f P₀
      (hf_cont.mul continuous_id).continuousOn hf_cont.continuousOn).symm]
    refine cfc_le_one _ P₀ fun t _ ↦ ?_
    have hm : 0 < max 1 t := lt_of_lt_of_le zero_lt_one (le_max_left 1 t)
    have hsq : f t * f t = (max 1 t)⁻¹ := by simp only [f, ← mul_inv, Real.mul_self_sqrt hm.le]
    calc f t * t * f t = (max 1 t)⁻¹ * t := by linear_combination t * hsq
      _ ≤ (max 1 t)⁻¹ * max 1 t :=
          mul_le_mul_of_nonneg_left (le_max_right 1 t) (inv_nonneg.mpr hm.le)
      _ = 1 := inv_mul_cancel₀ hm.ne'
  have hstar_mul : star (cfcLiftContraction b₀) * cfcLiftContraction b₀ = h * P₀ * h := by
    change star (b₀ * h) * (b₀ * h) = h * P₀ * h
    rw [star_mul, hh_sa.star_eq, mul_assoc, ← mul_assoc (star b₀), ← mul_assoc h]
  have hnorm_sq : ‖cfcLiftContraction b₀‖ ^ 2 ≤ 1 := by
    rw [sq, ← CStarRing.norm_star_mul_self]
    exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg (hstar_mul ▸ hhPh_le)
      (star_mul_self_nonneg _)).trans norm_one_le_one_cstar
  refine ⟨by nlinarith [norm_nonneg (cfcLiftContraction b₀)], ?_⟩
  rcases subsingleton_or_nontrivial C with hsub | hnt; · exact Subsingleton.elim _ _
  have _ : NormOneClass C := ⟨by
    have h0 := CStarRing.norm_star_mul_self (x := (1 : C)); simp only [star_one, mul_one] at h0
    exact (mul_eq_zero.mp (by linarith : ‖(1 : C)‖ * (‖(1 : C)‖ - 1) = 0)).elim
      (fun ha ↦ absurd (norm_eq_zero.mp ha) one_ne_zero) sub_eq_zero.mp⟩
  let _ : PartialOrder C := CStarAlgebra.spectralOrder C
  have _ : StarOrderedRing C := CStarAlgebra.spectralOrderedRing C
  have hπP₀_nn : (0 : C) ≤ π P₀ := by
    simp [P₀, map_mul, map_star]
  have hπP₀_norm : ‖π P₀‖ ≤ 1 := by
    rw [show π P₀ = star (π b₀) * π b₀ by simp [P₀, map_mul, map_star],
      CStarRing.norm_star_mul_self]; nlinarith [norm_nonneg (π b₀)]
  have hπh : π (cfc f P₀) = 1 := by
    refine (π.map_cfc f P₀ hf_cont.continuousOn (map_continuous π) hP₀_sa
      hπP₀_nn.isSelfAdjoint).trans ((cfc_congr fun t ht ↦ ?_).trans (cfc_one ℝ (π P₀)))
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hπP₀_nn ht
    have hle : ‖(t : ℂ)‖ ≤ ‖π P₀‖ := spectrum.norm_le_norm_of_mem (spectrum.algebraMap_mem ℂ ht)
    rw [Complex.norm_real, Real.norm_of_nonneg ht0] at hle
    simp [f, max_eq_left (hle.trans hπP₀_norm)]
  change π (b₀ * cfc f P₀) = π b₀; rw [map_mul, hπh, mul_one]

private lemma isClosed_image_ofCLM_vonNeumannAlgebra {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N : VonNeumannAlgebra H) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' (N : Set (H →L[ℂ] H))) := by
  rw [show (N : Set (H →L[ℂ] H)) = (N.commutant : Set (H →L[ℂ] H)).centralizer by
    rw [← VonNeumannAlgebra.coe_commutant, N.commutant_commutant]]
  exact (N.commutant : Set (H →L[ℂ] H)).isClosed_image_ofCLM_centralizer

private lemma wot_eqOn_of_adjoin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : StarSubalgebra ℂ (H →L[ℂ] H)) {f₁ f₂ : (H →WOT[ℂ] H) → ℂ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (heq : ∀ x ∈ S, f₁ (ContinuousLinearMapWOT.ofCLM x) = f₂ (ContinuousLinearMapWOT.ofCLM x))
    {T : H →L[ℂ] H} (hT : T ∈ VonNeumannAlgebra.adjoin (S : Set (H →L[ℂ] H))) :
    f₁ (ContinuousLinearMapWOT.ofCLM T) = f₂ (ContinuousLinearMapWOT.ofCLM T) := by
  have hN_cc := VonNeumannAlgebra.coe_adjoin_of_star_subset (StarMemClass.star_coe_eq S).subset
  have hTwot : ContinuousLinearMapWOT.ofCLM T ∈
      closure (ContinuousLinearMapWOT.ofCLM '' (S : Set (H →L[ℂ] H))) := by
    rw [S.closure_image_ofCLM]; exact ⟨T, hN_cc ▸ hT, rfl⟩
  exact closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact heq x hx) (isClosed_eq hf₁ hf₂) hTwot

private lemma re_inner_self_eq_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : H) : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
  simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) u

private lemma starAlgHom_monotone {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (π : A →⋆ₐ[ℂ] B) : Monotone π := fun x y hxy ↦ by
  rw [← sub_nonneg, CStarAlgebra.nonneg_iff_eq_star_mul_self] at hxy ⊢
  obtain ⟨s, hs⟩ := hxy; exact ⟨π s, by rw [← map_sub, hs, map_mul, map_star]⟩

private lemma cyclicSubspace_vonNeumannAlgebra_eq {B H : Type*} [CStarAlgebra B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ξ : H) : (π.toNonUnitalStarAlgHom.vonNeumannAlgebra.cyclicSubspace ξ : Set H) =
      closure (Set.range (fun b : B ↦ π b ξ)) := by
  let M := π.toNonUnitalStarAlgHom.vonNeumannAlgebra; rw [M.coe_cyclicSubspace ξ]
  refine Set.Subset.antisymm (closure_minimal ?_ isClosed_closure) (closure_mono ?_)
  · rintro _ ⟨T, hTM, rfl⟩; let S : StarSubalgebra ℂ (H →L[ℂ] H) := π.range
    have hM_cc := VonNeumannAlgebra.coe_adjoin_of_star_subset (StarMemClass.star_coe_eq S).subset
    have hTsot : ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H T ∈
        closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
          (S : Set (H →L[ℂ] H))) := by
      rw [S.closure_image_toPointwiseConvergenceCLM]; exact ⟨T, hM_cc ▸ hTM, rfl⟩
    have hmem := image_closure_subset_closure_image
      (continuous_eval_const ξ : Continuous fun A : H →Lₚₜ[ℂ] H ↦ (A : H →L[ℂ] H) ξ)
      ⟨_, hTsot, rfl⟩
    have himg : (fun A : H →Lₚₜ[ℂ] H ↦ (A : H →L[ℂ] H) ξ) ''
        (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
          (S : Set (H →L[ℂ] H))) = Set.range (fun b : B ↦ π b ξ) := by
      ext v; exact ⟨by rintro ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩; exact ⟨b, rfl⟩,
        by rintro ⟨b, rfl⟩; exact ⟨_, ⟨π b, ⟨b, rfl⟩, rfl⟩, rfl⟩⟩
    rwa [himg] at hmem
  · rintro _ ⟨b, rfl⟩
    exact ⟨π b, NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra π.toNonUnitalStarAlgHom b, rfl⟩

end Utilities

/-! ### 2. GNS von Neumann algebra, tracial vector state, and unique-trace factoriality -/

section UniqueTraceFactor

/-- The concrete von Neumann algebra $\pi_\tau(B)'' \subseteq \mathcal{B}(\mathcal{H}_\tau)$
generated by the GNS representation of a positive linear functional $\tau$ on a unital
$C^*$-algebra $B$. -/
noncomputable def gnsVonNeumannAlgebra {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (τ : B →ₚ[ℂ] ℂ) : VonNeumannAlgebra τ.GNS :=
  τ.gnsNonUnitalStarAlgHom.vonNeumannAlgebra

/-- The positive linear functional on `gnsVonNeumannAlgebra τ` induced by the GNS cyclic
vector `τ.gnsVector`. -/
noncomputable def gnsVonNeumannAlgebraTrace {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (τ : B →ₚ[ℂ] ℂ) : gnsVonNeumannAlgebra τ →ₚ[ℂ] ℂ where
  toFun x := ⟪τ.gnsVector, x.1 τ.gnsVector⟫_ℂ
  map_add' x y := inner_add_right τ.gnsVector (x.1 τ.gnsVector) (y.1 τ.gnsVector)
  map_smul' c x := inner_smul_right τ.gnsVector (x.1 τ.gnsVector) c
  monotone' x y hxy := by
    have hsub : (0 : τ.GNS →L[ℂ] τ.GNS) ≤ (y - x).1 :=
      Subtype.coe_le_coe.mpr (sub_nonneg.mpr hxy)
    have hpos := (ContinuousLinearMap.isPositive_iff_complex (y.1 - x.1)).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hsub) τ.gnsVector
    have h0 : (0 : ℂ) ≤ ⟪τ.gnsVector, (y.1 - x.1) τ.gnsVector⟫_ℂ := by
      rw [← inner_conj_symm, ← hpos.1, Complex.conj_ofReal]
      exact Complex.nonneg_iff.mpr ⟨hpos.2, rfl⟩
    rw [sub_apply, inner_sub_right] at h0
    exact sub_nonneg.mp h0

@[simp]
private lemma gnsTrace_apply {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (τ : B →ₚ[ℂ] ℂ) (x : gnsVonNeumannAlgebra τ) :
    gnsVonNeumannAlgebraTrace τ x = ⟪τ.gnsVector, x.1 τ.gnsVector⟫_ℂ := rfl

private lemma isCyclicVector_gnsVector {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (τ : B →ₚ[ℂ] ℂ) :
    (gnsVonNeumannAlgebra τ).IsCyclicVector τ.gnsVector := by
  rw [VonNeumannAlgebra.isCyclicVector_iff, eq_top_iff]; intro v _
  have hcl : v ∈ closure (Set.range (fun b : B ↦ τ.gnsStarAlgHom b τ.gnsVector)) :=
    τ.denseRange_gnsStarAlgHom_gnsVector v
  rwa [← cyclicSubspace_vonNeumannAlgebra_eq τ.gnsStarAlgHom τ.gnsVector] at hcl

private lemma isTracialState_gnsVonNeumannAlgebraTrace {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {τ : B →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    (gnsVonNeumannAlgebraTrace τ).IsTracialState := by
  let S : StarSubalgebra ℂ (τ.GNS →L[ℂ] τ.GNS) := τ.gnsStarAlgHom.range
  have hwot_cont (u v : τ.GNS) :
      Continuous fun A : τ.GNS →WOT[ℂ] τ.GNS ↦ ⟪u, (ContinuousLinearMapWOT.toCLM A) v⟫_ℂ :=
    continuous_iff_continuousAt.mpr fun A ↦
      (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp
        (continuous_id.tendsto A)) v u
  have hstep1 (b : B) (x : gnsVonNeumannAlgebra τ) :
      ⟪τ.gnsVector, (x.1 * τ.gnsNonUnitalStarAlgHom b) τ.gnsVector⟫_ℂ =
        ⟪τ.gnsVector, (τ.gnsNonUnitalStarAlgHom b * x.1) τ.gnsVector⟫_ℂ := by
    have h := wot_eqOn_of_adjoin S
      (hwot_cont τ.gnsVector (τ.gnsNonUnitalStarAlgHom b τ.gnsVector))
      (hwot_cont ((τ.gnsNonUnitalStarAlgHom b).adjoint τ.gnsVector) τ.gnsVector)
      (fun A hA ↦ by
        obtain ⟨a, ha⟩ := hA; have ha' : τ.gnsStarAlgHom a = A := ha; subst ha'
        change ⟪τ.gnsVector, τ.gnsStarAlgHom a (τ.gnsStarAlgHom b τ.gnsVector)⟫_ℂ =
          ⟪(τ.gnsStarAlgHom b).adjoint τ.gnsVector, τ.gnsStarAlgHom a τ.gnsVector⟫_ℂ
        rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star,
          τ.inner_gnsStarAlgHom_gnsVector (star b) a, star_star,
          show ⟪τ.gnsVector, τ.gnsStarAlgHom a (τ.gnsStarAlgHom b τ.gnsVector)⟫_ℂ = τ (a * b) by
            simpa only [map_mul, mul_apply_eq_comp, map_one, star_one, one_mul,
              one_apply_eq_self] using τ.inner_gnsStarAlgHom_gnsVector 1 (a * b),
          hτ.map_mul_comm a b])
      (x.2 : x.1 ∈ VonNeumannAlgebra.adjoin (S : Set (τ.GNS →L[ℂ] τ.GNS)))
    simpa only [ContinuousLinearMapWOT.toCLM_ofCLM, mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left] using h
  refine ⟨by rw [gnsTrace_apply]; change ⟪τ.gnsVector, τ.gnsVector⟫_ℂ = 1
             rw [inner_self_eq_norm_sq_to_K, τ.norm_gnsVector hτ.map_one]; norm_num, fun x y ↦ ?_⟩
  have h := wot_eqOn_of_adjoin S (hwot_cont (x.1.adjoint τ.gnsVector) τ.gnsVector)
    (hwot_cont τ.gnsVector (x.1 τ.gnsVector)) (fun A hA ↦ by
      obtain ⟨b, hb⟩ := hA; have hb' : τ.gnsNonUnitalStarAlgHom b = A := hb; subst hb'
      change ⟪x.1.adjoint τ.gnsVector, τ.gnsNonUnitalStarAlgHom b τ.gnsVector⟫_ℂ =
        ⟪τ.gnsVector, τ.gnsNonUnitalStarAlgHom b (x.1 τ.gnsVector)⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left]; exact hstep1 b x)
    (y.2 : y.1 ∈ VonNeumannAlgebra.adjoin (S : Set (τ.GNS →L[ℂ] τ.GNS)))
  rw [gnsTrace_apply, gnsTrace_apply]
  simpa only [ContinuousLinearMapWOT.toCLM_ofCLM, MulMemClass.coe_mul, mul_apply_eq_comp,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left] using h

private lemma isSeparatingVector_gnsVector {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {τ : B →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    (gnsVonNeumannAlgebra τ).IsSeparatingVector τ.gnsVector := by
  rw [VonNeumannAlgebra.isSeparatingVector_iff]; intro x hx hx0
  have htr := isTracialState_gnsVonNeumannAlgebraTrace hτ
  have horbit (y : gnsVonNeumannAlgebra τ) : x (y.1 τ.gnsVector) = 0 := by
    let X : gnsVonNeumannAlgebra τ := ⟨x, hx⟩
    have h0 : gnsVonNeumannAlgebraTrace τ (star (X * y) * (X * y)) = 0 := by
      rw [show star (X * y) * (X * y) = star y * (star X * X) * y by simp [star_mul, mul_assoc],
        htr.map_mul_comm _ y, ← mul_assoc, gnsTrace_apply]
      change ⟪τ.gnsVector, (y * star y * star X).1 (x τ.gnsVector)⟫_ℂ = 0
      rw [hx0, map_zero, inner_zero_right]
    rw [gnsTrace_apply] at h0
    change ⟪τ.gnsVector, (star (x * y.1) * (x * y.1)) τ.gnsVector⟫_ℂ = 0 at h0
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] at h0
    exact inner_self_eq_zero.mp h0
  have hker : (gnsVonNeumannAlgebra τ).cyclicSubspace τ.gnsVector ≤
      LinearMap.ker (x : τ.GNS →ₗ[ℂ] τ.GNS) :=
    Submodule.topologicalClosure_minimal _ (by rintro _ ⟨y, hy, rfl⟩; exact horbit ⟨y, hy⟩)
      x.isClosed_ker
  rw [VonNeumannAlgebra.isCyclicVector_iff.mp (isCyclicVector_gnsVector τ), top_le_iff] at hker
  ext v; exact LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top : v ∈ LinearMap.ker _)

private lemma gnsTrace_eq_zero_iff_of_nonneg {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {τ : B →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {x : gnsVonNeumannAlgebra τ} (hx : 0 ≤ x) : gnsVonNeumannAlgebraTrace τ x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  rw [hy, gnsTrace_apply] at h0
  change ⟪τ.gnsVector, (star y.1 * y.1) τ.gnsVector⟫_ℂ = 0 at h0
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right] at h0
  have hy0 : y.1 = 0 := VonNeumannAlgebra.isSeparatingVector_iff.mp
    (isSeparatingVector_gnsVector hτ) y.2 (inner_self_eq_zero.mp h0)
  rw [hy, show y = 0 from Subtype.ext hy0, mul_zero]

private noncomputable def gnsCentralProjLinearMap {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (τ : B →ₚ[ℂ] ℂ) (z : gnsVonNeumannAlgebra τ) (c : ℝ) : B →ₗ[ℂ] ℂ where
  toFun b := ((c⁻¹ : ℝ) : ℂ) * gnsVonNeumannAlgebraTrace τ
    (z * ⟨τ.gnsStarAlgHom b,
      NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra τ.gnsNonUnitalStarAlgHom b⟩)
  map_add' a b := by
    let πM (x : B) : gnsVonNeumannAlgebra τ := ⟨τ.gnsStarAlgHom x,
      NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra τ.gnsNonUnitalStarAlgHom x⟩
    change ((c⁻¹ : ℝ) : ℂ) * gnsVonNeumannAlgebraTrace τ (z * πM (a + b)) =
      ((c⁻¹ : ℝ) : ℂ) * gnsVonNeumannAlgebraTrace τ (z * πM a) +
        ((c⁻¹ : ℝ) : ℂ) * gnsVonNeumannAlgebraTrace τ (z * πM b)
    rw [show πM (a + b) = πM a + πM b from Subtype.ext (map_add τ.gnsStarAlgHom a b),
      mul_add, map_add, mul_add]
  map_smul' r a := by
    let πM (x : B) : gnsVonNeumannAlgebra τ := ⟨τ.gnsStarAlgHom x,
      NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra τ.gnsNonUnitalStarAlgHom x⟩
    change ((c⁻¹ : ℝ) : ℂ) * gnsVonNeumannAlgebraTrace τ (z * πM (r • a)) =
      r * (((c⁻¹ : ℝ) : ℂ) * gnsVonNeumannAlgebraTrace τ (z * πM a))
    rw [show πM (r • a) = r • πM a from Subtype.ext (map_smul τ.gnsStarAlgHom r a),
      mul_smul_comm, map_smul, smul_eq_mul, mul_left_comm]

private lemma gnsCentralProjState_isTracialState {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {τ : B →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {z : gnsVonNeumannAlgebra τ}
    (hz : StarProjection.IsCentralStarProjection z) (hz0 : z ≠ 0) :
    ∃ φ : B →ₚ[ℂ] ℂ, φ.IsTracialState ∧
      ∀ b : B, ((gnsVonNeumannAlgebraTrace τ z).re : ℂ) * φ b = gnsVonNeumannAlgebraTrace τ
        (z * ⟨τ.gnsStarAlgHom b,
          NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra τ.gnsNonUnitalStarAlgHom b⟩) := by
  have htrM := isTracialState_gnsVonNeumannAlgebraTrace hτ; have hz_proj := hz.isStarProjection
  have hz_nn : (0 : gnsVonNeumannAlgebra τ) ≤ z :=
    (by rw [hz_proj.isSelfAdjoint.star_eq, hz_proj.isIdempotentElem.eq] : star z * z = z) ▸
      star_mul_self_nonneg z
  have hz_tr_nn := Complex.nonneg_iff.mp (map_nonneg (gnsVonNeumannAlgebraTrace τ) hz_nn)
  have hz_pos : 0 < (gnsVonNeumannAlgebraTrace τ z).re := lt_of_le_of_ne hz_tr_nn.1 fun hre0 ↦
    hz0 ((gnsTrace_eq_zero_iff_of_nonneg hτ hz_nn).mp (Complex.ext hre0.symm hz_tr_nn.2.symm))
  let c : ℝ := (gnsVonNeumannAlgebraTrace τ z).re
  let πM (b : B) : gnsVonNeumannAlgebra τ := ⟨τ.gnsStarAlgHom b,
    NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra τ.gnsNonUnitalStarAlgHom b⟩
  let φ : B →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ (gnsCentralProjLinearMap τ z c) fun b hb ↦ by
    have hπb : (0 : gnsVonNeumannAlgebra τ) ≤ πM b := by
      have h0 : (0 : τ.GNS →L[ℂ] τ.GNS) ≤ τ.gnsStarAlgHom b := by
        simpa [map_zero] using starAlgHom_monotone τ.gnsStarAlgHom hb
      exact Subtype.coe_le_coe.mp h0
    have hzp : z * πM b = z * πM b * z := by
      calc z * πM b = (z * z) * πM b := by rw [hz_proj.isIdempotentElem.eq]
        _ = z * (z * πM b) := by rw [mul_assoc]
        _ = z * (πM b * z) := by rw [hz.mul_comm (πM b)]
        _ = z * πM b * z := by rw [mul_assoc]
    exact mul_nonneg
      (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hz_pos.le, (Complex.ofReal_im c⁻¹).symm⟩)
      (hzp ▸ map_nonneg (gnsVonNeumannAlgebraTrace τ)
        (hz_proj.isSelfAdjoint.conjugate_nonneg hπb))
  refine ⟨φ, ⟨?_, fun a b ↦ ?_⟩, fun b ↦ ?_⟩
  · change ((c⁻¹ : ℝ) : ℂ) * gnsVonNeumannAlgebraTrace τ (z * πM 1) = 1
    rw [show πM 1 = 1 from Subtype.ext (map_one τ.gnsStarAlgHom), mul_one,
      show gnsVonNeumannAlgebraTrace τ z = (c : ℂ) from Complex.ext rfl hz_tr_nn.2.symm,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hz_pos.ne', Complex.ofReal_one]
  · change ((c⁻¹ : ℝ) : ℂ) * gnsVonNeumannAlgebraTrace τ (z * πM (a * b)) =
      ((c⁻¹ : ℝ) : ℂ) * gnsVonNeumannAlgebraTrace τ (z * πM (b * a))
    congr 1; rw [show πM (a * b) = πM a * πM b from Subtype.ext (map_mul τ.gnsStarAlgHom a b),
      show πM (b * a) = πM b * πM a from Subtype.ext (map_mul τ.gnsStarAlgHom b a),
      ← mul_assoc, htrM.map_mul_comm (z * πM a) (πM b), ← mul_assoc, hz.mul_comm (πM b),
      mul_assoc]
  · change (c : ℂ) * (((c⁻¹ : ℝ) : ℂ) * gnsVonNeumannAlgebraTrace τ (z * πM b)) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hz_pos.ne',
      Complex.ofReal_one, one_mul]

private lemma central_proj_eq_smul_one_of_trace_mul_eq {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {τ : B →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {z : gnsVonNeumannAlgebra τ} (hz_sa : IsSelfAdjoint z) (c : ℝ)
    (hspec : ∀ b : B, (c : ℂ) * τ b = gnsVonNeumannAlgebraTrace τ
      (z * ⟨τ.gnsStarAlgHom b,
        NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra τ.gnsNonUnitalStarAlgHom b⟩)) :
    z = (c : ℂ) • (1 : gnsVonNeumannAlgebra τ) := by
  let w : gnsVonNeumannAlgebra τ := z - (c : ℂ) • 1
  let πM (b : B) : gnsVonNeumannAlgebra τ := ⟨τ.gnsStarAlgHom b,
    NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra τ.gnsNonUnitalStarAlgHom b⟩
  have hdiff0 : ∀ b : B, gnsVonNeumannAlgebraTrace τ (w * πM b) = 0 := fun b ↦ by
    have hτb : gnsVonNeumannAlgebraTrace τ (πM b) = τ b := by
      rw [gnsTrace_apply]; change ⟪τ.gnsVector, τ.gnsNonUnitalStarAlgHom b τ.gnsVector⟫_ℂ = τ b
      rw [τ.gnsNonUnitalStarAlgHom_apply_gnsVector, τ.inner_gnsVector_coe]
    change gnsVonNeumannAlgebraTrace τ ((z - (c : ℂ) • 1) * πM b) = 0
    rw [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul, ← hspec b,
      hτb, sub_self]
  let S : StarSubalgebra ℂ (τ.GNS →L[ℂ] τ.GNS) := τ.gnsStarAlgHom.range
  have hwot0 : ∀ x : gnsVonNeumannAlgebra τ, gnsVonNeumannAlgebraTrace τ (w * x) = 0 := fun x ↦ by
    have h := wot_eqOn_of_adjoin S
      (f₁ := fun A : τ.GNS →WOT[ℂ] τ.GNS ↦
        ⟪w.1.adjoint τ.gnsVector, (ContinuousLinearMapWOT.toCLM A) τ.gnsVector⟫_ℂ)
      (continuous_iff_continuousAt.mpr fun A ↦
        (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp
          (continuous_id.tendsto A)) τ.gnsVector (w.1.adjoint τ.gnsVector))
      continuous_const (fun A hA ↦ by
        obtain ⟨b, hb⟩ := hA; have hb' : τ.gnsStarAlgHom b = A := hb; subst hb'
        change ⟪w.1.adjoint τ.gnsVector, τ.gnsStarAlgHom b τ.gnsVector⟫_ℂ = 0
        rw [ContinuousLinearMap.adjoint_inner_left]; exact hdiff0 b)
      (x.2 : x.1 ∈ VonNeumannAlgebra.adjoin (S : Set (τ.GNS →L[ℂ] τ.GNS)))
    rw [ContinuousLinearMapWOT.toCLM_ofCLM] at h
    rw [gnsTrace_apply, show (w * x).1 = w.1 * x.1 from rfl, mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_left]
    exact h
  have hsq0 := hwot0 (star w)
  have hsa : star w = w := by
    dsimp [w]
    rw [star_sub, hz_sa.star_eq, star_smul, star_one, star_trivial]
  rw [show w * star w = star w * w by rw [hsa]] at hsq0
  exact sub_eq_zero.mp <| star_mul_self_eq_zero.mp
    ((gnsTrace_eq_zero_iff_of_nonneg hτ (star_mul_self_nonneg w)).mp hsq0)

private lemma central_proj_trivial_of_unique_tracialState {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {τ : B →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (huniq : ∀ φ : B →ₚ[ℂ] ℂ, φ.IsTracialState → φ = τ)
    {z : gnsVonNeumannAlgebra τ} (hz : StarProjection.IsCentralStarProjection z) :
    z = 0 ∨ z = 1 := by
  by_cases hz0 : z = 0; · exact Or.inl hz0
  right; obtain ⟨φ, hφ_tr, hφ_spec⟩ := gnsCentralProjState_isTracialState hτ hz hz0
  rw [huniq φ hφ_tr] at hφ_spec; let c : ℝ := (gnsVonNeumannAlgebraTrace τ z).re
  have hzc :=
    central_proj_eq_smul_one_of_trace_mul_eq hτ hz.isStarProjection.isSelfAdjoint c hφ_spec
  have hidem : gnsVonNeumannAlgebraTrace τ (z * z) = gnsVonNeumannAlgebraTrace τ z := by
    rw [hz.isStarProjection.isIdempotentElem.eq]
  rw [hzc, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, map_smul, map_smul,
    (isTracialState_gnsVonNeumannAlgebraTrace hτ).map_one, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one, ← Complex.ofReal_mul] at hidem
  have heq_c : c * c = c := Complex.ofReal_injective hidem
  rcases mul_eq_zero.mp
      (by rw [mul_sub, mul_one, heq_c, sub_self] : c * (c - 1) = 0) with hc0 | hc1
  · exact (hz0 (by rw [hzc, hc0, Complex.ofReal_zero, zero_smul])).elim
  · rw [hzc, sub_eq_zero.mp hc1, Complex.ofReal_one, one_smul]

private lemma vna_le_bot_of_forall_proj_mem_bot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Z : VonNeumannAlgebra H}
    (hproj : ∀ p : Z, IsStarProjection p → p.1 ∈ (⊥ : VonNeumannAlgebra H)) :
    Z ≤ (⊥ : VonNeumannAlgebra H) := by
  have hclosed : IsClosed ((⊥ : VonNeumannAlgebra H) : Set (H →L[ℂ] H)) := by
    convert (isClosed_image_ofCLM_vonNeumannAlgebra (⊥ : VonNeumannAlgebra H)).preimage
      (ContinuousLinearMapWOT.continuous_ofPointwiseConvergenceCLM.comp
        (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H).continuous) using 1
    ext T; simp [ContinuousLinearMapWOT.ofCLM_injective.mem_set_image]
  have hpos_mem : ∀ y : Z, 0 ≤ y → y.1 ∈ (⊥ : VonNeumannAlgebra H) := fun y hy ↦ by
    by_cases hy0 : y = 0; · rw [show y.1 = 0 from congrArg Subtype.val hy0]; exact zero_mem _
    let C : ℝ := ‖y‖; have hC : 0 < C := norm_pos_iff.mpr hy0
    have hy_le : y ≤ (C : ℂ) • (1 : Z) := by
      have h := hy.isSelfAdjoint.le_algebraMap_norm_self; rw [Algebra.algebraMap_eq_smul_one] at h
      exact Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr h)
    rw [← SetLike.mem_coe, Metric.mem_of_closed' hclosed]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
    have hN_pos : 0 < N := by
      by_contra h0; push Not at h0; interval_cases N; simp at hN; linarith [div_pos hC hε]
    obtain ⟨hlo, hhi⟩ := VonNeumannAlgebra.spectral_sandwich hy hC hy_le hN_pos
    let s : Z := ((C / N : ℝ) : ℂ) •
      ∑ k ∈ Finset.range N, VonNeumannAlgebra.spectralProjGt y hy ((k : ℝ) * C / N)
    have hs_bot : s.1 ∈ (⊥ : VonNeumannAlgebra H) := by
      have hsum : ∀ S : Finset ℕ, (∑ k ∈ S,
          VonNeumannAlgebra.spectralProjGt y hy ((k : ℝ) * C / N) : Z).1 ∈
            (⊥ : VonNeumannAlgebra H) := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simp [zero_mem]
        | @insert k S hk ih =>
          rw [Finset.sum_insert hk]
          exact add_mem (hproj _ (VonNeumannAlgebra.isStarProjection_spectralProjGt y hy _)) ih
      exact SMulMemClass.smul_mem _ (hsum _)
    refine ⟨s.1, hs_bot, ?_⟩; rw [dist_eq_norm, norm_sub_rev]
    let q0 : Z := 1 - VonNeumannAlgebra.spectralProjGt y hy ((0 : ℝ) * C / N)
    have hq0 := (VonNeumannAlgebra.isStarProjection_spectralProjGt y hy ((0 : ℝ) * C / N)).one_sub
    have h0_le : VonNeumannAlgebra.spectralProjGt y hy ((0 : ℝ) * C / N) ≤ (1 : Z) := by
      have h0q : 0 ≤ q0 := by
        rw [show q0 = star q0 * q0 from (by rw [hq0.isSelfAdjoint.star_eq,
          hq0.isIdempotentElem.eq])]
        exact star_mul_self_nonneg q0
      exact sub_nonneg.mp h0q
    have hsub_le : s - (((C / N : ℝ) : ℂ) • ∑ k ∈ Finset.Ico 1 N,
        VonNeumannAlgebra.spectralProjGt y hy ((k : ℝ) * C / N)) ≤
          ((C / N : ℝ) : ℂ) • (1 : Z) := by
      dsimp only [s]; rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hN_pos,
        Nat.cast_zero, smul_add, add_sub_cancel_right]
      have hrs (a : Z) : ((C / N : ℝ) : ℂ) • a = (C / N : ℝ) • a :=
        Subtype.ext (ContinuousLinearMap.ext fun _ ↦ rfl)
      rw [hrs, hrs]; exact smul_le_smul_of_nonneg_left h0_le (by positivity)
    have hnorm_le : ‖s - y‖ ≤ C / N :=
      (CStarAlgebra.norm_le_iff_le_algebraMap (s - y) (by positivity) (sub_nonneg.mpr hhi)).mpr <|
        by rw [Algebra.algebraMap_eq_smul_one]; exact (sub_le_sub_left hlo s).trans hsub_le
    exact hnorm_le.trans_lt ((div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr
      (by simpa [mul_comm] using (div_lt_iff₀ hε).mp hN))
  have hsa_mem : ∀ y : Z, IsSelfAdjoint y → y.1 ∈ (⊥ : VonNeumannAlgebra H) := fun y hy ↦ by
    have hy_pos : 0 ≤ y + ((‖y‖ : ℝ) : ℂ) • (1 : Z) := by
      have h1 := hy.neg.le_algebraMap_norm_self
      rw [norm_neg, Algebra.algebraMap_eq_smul_one] at h1
      have h2 := sub_nonneg.mpr (by simpa [Complex.real_smul] using h1 :
        -y ≤ ((‖y‖ : ℝ) : ℂ) • (1 : Z))
      rwa [sub_neg_eq_add, add_comm] at h2
    rw [show y.1 = (y + ((‖y‖ : ℝ) : ℂ) • (1 : Z)).1 - (((‖y‖ : ℝ) : ℂ) • (1 : Z)).1 by
      change y.1 = y.1 + ((‖y‖ : ℝ) : ℂ) • 1 - ((‖y‖ : ℝ) : ℂ) • 1; abel]
    exact sub_mem (hpos_mem _ hy_pos) (SMulMemClass.smul_mem _ (one_mem _))
  intro x hx; let X : Z := ⟨x, hx⟩
  let b₁ : Z := (2⁻¹ : ℂ) • (X + star X); let b₂ : Z := (-(2⁻¹ : ℂ) * Complex.I) • (X - star X)
  have hb₁ : IsSelfAdjoint b₁ := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]; simp [b₁]
  have hb₂ : IsSelfAdjoint b₂ := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_star,
      show star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I by simp,
      ← neg_sub X (star X), smul_neg, ← neg_smul]; congr 1; ring
  have hX_eq : x = b₁.1 + Complex.I • b₂.1 := by
    change X.1 = (b₁ + Complex.I • b₂).1; congr 1
    simp only [b₁, b₂, smul_smul, smul_add, smul_sub]
    rw [show Complex.I * (-2⁻¹ * Complex.I) = 2⁻¹ by
      calc _ = -2⁻¹ * (Complex.I * Complex.I) := by ring
        _ = 2⁻¹ := by rw [Complex.I_mul_I]; ring]
    have hhalf : (2⁻¹ : ℂ) • X + (2⁻¹ : ℂ) • X = X := by rw [← add_smul]; norm_num
    calc X = ((2⁻¹ : ℂ) • X + (2⁻¹ : ℂ) • X) + ((2⁻¹ : ℂ) • star X - (2⁻¹ : ℂ) • star X) := by
          rw [hhalf, sub_self, add_zero]
      _ = _ := by abel
  rw [hX_eq]; exact add_mem (hsa_mem b₁ hb₁) (SMulMemClass.smul_mem _ (hsa_mem b₂ hb₂))

/-- **Unique-trace factoriality.** If $\tau$ is the unique tracial state on a unital complex
$C^*$-algebra $B$, then the GNS von Neumann algebra `gnsVonNeumannAlgebra τ` is a factor. -/
theorem isFactor_gnsVonNeumannAlgebra_of_unique_tracialState
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (τ : B →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState)
    (huniq : ∀ φ : B →ₚ[ℂ] ℂ, φ.IsTracialState → φ = τ) :
    (gnsVonNeumannAlgebra τ).IsFactor := by
  rw [VonNeumannAlgebra.isFactor_iff, eq_bot_iff]
  refine vna_le_bot_of_forall_proj_mem_bot fun p hp ↦ ?_
  have ⟨hpM, hpC⟩ := VonNeumannAlgebra.mem_center_iff.mp p.2
  let p' : gnsVonNeumannAlgebra τ := ⟨p.1, hpM⟩
  have hp'_proj : IsStarProjection p' :=
    ⟨Subtype.ext (by change p.1 * p.1 = p.1; exact congrArg Subtype.val hp.isIdempotentElem.eq),
      Subtype.ext (by change star p.1 = p.1; exact congrArg Subtype.val hp.isSelfAdjoint.star_eq)⟩
  have hcent : StarProjection.IsCentralStarProjection p' :=
    ⟨hp'_proj, fun a ↦ Subtype.ext (VonNeumannAlgebra.mem_commutant_iff.mp hpC a.1 a.2)⟩
  rcases central_proj_trivial_of_unique_tracialState hτ huniq hcent with h0 | h1
  · rw [show p.1 = 0 from congrArg Subtype.val h0]; exact zero_mem _
  · rw [show p.1 = 1 from congrArg Subtype.val h1]; exact one_mem _

private lemma isNormalFaithfulSemifiniteTrace_gnsTrace {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {τ : B →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    VonNeumannAlgebra.IsNormalFaithfulSemifiniteTrace (gnsVonNeumannAlgebra τ)
      (fun x ↦ ENNReal.ofReal (gnsVonNeumannAlgebraTrace τ x).re) := by
  let M := gnsVonNeumannAlgebra τ; let τM := gnsVonNeumannAlgebraTrace τ
  let D : M → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (τM x).re
  have htrM := isTracialState_gnsVonNeumannAlgebraTrace hτ
  have hre_nn : ∀ {x : M}, 0 ≤ x → 0 ≤ (τM x).re := fun hx ↦
    (Complex.nonneg_iff.mp (map_nonneg τM hx)).1
  rw [VonNeumannAlgebra.isNormalFaithfulSemifiniteTrace_iff]
  refine ⟨by rw [map_zero, Complex.zero_re, ENNReal.ofReal_zero],
      fun hx hy ↦ ?_, fun r {x} hx ↦ ?_, fun x ↦ ?_,
      fun {x} hx h0 ↦ ?_, fun S x hne hpos hdir hlub ↦ ?_,
      fun hx hne ↦ ⟨_, hx, le_rfl, hne, ENNReal.ofReal_lt_top⟩⟩
  · rw [map_add, Complex.add_re, ENNReal.ofReal_add (hre_nn hx) (hre_nn hy)]
  · rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  · change ENNReal.ofReal (τM (star x * x)).re = ENNReal.ofReal (τM (x * star x)).re
    rw [htrM.map_mul_comm (star x) x]
  · have hm_x := Complex.nonneg_iff.mp (map_nonneg τM hx)
    exact (gnsTrace_eq_zero_iff_of_nonneg hτ hx).mp
      (Complex.ext (le_antisymm (ENNReal.ofReal_eq_zero.mp h0) hm_x.1) hm_x.2.symm)
  · have hle_sup : ⨆ s : S, D s.1 ≤ D x := iSup_le fun s ↦ ENNReal.ofReal_le_ofReal <| by
      have hsub := hre_nn (sub_nonneg.mpr (hlub.1 s.2)); rw [map_sub, Complex.sub_re] at hsub
      linarith
    refine le_antisymm ?_ hle_sup
    by_contra hlt; have hstrict : ⨆ s : S, D s.1 < D x := lt_of_not_ge hlt
    let H := τ.GNS; let ofCLM : (H →L[ℂ] H) → (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM
    let K_WOT : Set (H →WOT[ℂ] H) :=
      (ofCLM '' (M : Set (H →L[ℂ] H))) ∩ (ofCLM '' Set.Icc (0 : H →L[ℂ] H) x.1)
    have hK_compact : IsCompact K_WOT :=
      (ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall
        (0 : H →L[ℂ] H) ‖x‖).of_isClosed_subset
        ((isClosed_image_ofCLM_vonNeumannAlgebra M).inter
          (ContinuousLinearMapWOT.isClosed_image_ofCLM_Icc (E := H)))
        fun w hw ↦ by
        rcases hw.2 with ⟨T, hT_mem, hTw⟩
        refine ⟨T, ?_, hTw⟩; rw [Metric.mem_closedBall, dist_zero_right]
        have hx_nn : (0 : H →L[ℂ] H) ≤ x.1 :=
          Subtype.coe_le_coe.mpr ((hpos _ hne.some_mem).trans (hlub.1 hne.some_mem))
        exact (CStarAlgebra.norm_le_iff_le_algebraMap T (norm_nonneg x) hT_mem.1).mpr
          (hT_mem.2.trans (by simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using
            hx_nn.isSelfAdjoint.le_algebraMap_norm_self))
    let tails : S → Set (H →WOT[ℂ] H) := fun s ↦
      closure (ofCLM '' {T : H →L[ℂ] H | ∃ a ∈ S, a.1 = T ∧ s.1 ≤ a})
    have ht_fin : ∀ F : Finset S, (K_WOT ∩ ⋂ s ∈ F, tails s).Nonempty := fun F ↦ by
      have hbound : ∃ t ∈ S, ∀ s ∈ F, s.1 ≤ t := by
        classical
        induction F using Finset.induction_on with
        | empty => exact ⟨hne.some, hne.some_mem, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | @insert a F' _ ih =>
            obtain ⟨t, htS, hFt⟩ := ih; obtain ⟨u, huS, hau, htu⟩ := hdir a.1 a.2 t htS
            exact ⟨u, huS, fun s hs ↦ (Finset.mem_insert.mp hs).elim (fun h ↦ h ▸ hau)
              fun hsF ↦ (hFt s hsF).trans htu⟩
      obtain ⟨t, htS, hFt⟩ := hbound
      exact ⟨ofCLM t.1, ⟨⟨t.1, t.2, rfl⟩, ⟨t.1, ⟨Subtype.coe_le_coe.mpr (hpos t htS),
          Subtype.coe_le_coe.mpr (hlub.1 htS)⟩, rfl⟩⟩,
        Set.mem_iInter₂.mpr fun s hs ↦ subset_closure ⟨t.1, ⟨t, htS, rfl, hFt s hs⟩, rfl⟩⟩
    have hnonempty : (K_WOT ∩ ⋂ s : S, tails s).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
      obtain ⟨F, hF⟩ := (isCompact_iff_finite_subfamily_closed.mp hK_compact) tails
        (fun _ ↦ isClosed_closure) hempty
      exact (ht_fin F).ne_empty (Set.disjoint_iff_inter_eq_empty.mp hF)
    obtain ⟨w, ⟨⟨y₀, hy₀_M, hy₀_w⟩, ⟨y₁, hy₁_icc, hy₁_w⟩⟩, hw_all⟩ := hnonempty
    let y : M := ⟨y₀, hy₀_M⟩
    have hy₀_eq : y₀ = y₁ := ContinuousLinearMapWOT.ofCLM_injective (hy₀_w.trans hy₁_w.symm)
    have hsy : ∀ s ∈ S, s ≤ y := fun s hs ↦ by
      have hsub_ici : ofCLM '' {T : H →L[ℂ] H | ∃ a ∈ S, a.1 = T ∧ s ≤ a} ⊆
          ofCLM '' Set.Ici s.1 := by
        rintro _ ⟨T, ⟨a, _, rfl, hsa⟩, rfl⟩; exact ⟨a.1, Subtype.coe_le_coe.mpr hsa, rfl⟩
      have hmem_ici : ofCLM y₀ ∈ ofCLM '' Set.Ici s.1 :=
        (ContinuousLinearMapWOT.isClosed_image_ofCLM_Ici (E := H) (a := s.1)).closure_eq ▸
          closure_mono hsub_ici (hy₀_w ▸ Set.mem_iInter.mp hw_all ⟨s, hs⟩)
      obtain ⟨T, hT_ici, hT_eq⟩ := hmem_ici
      exact Subtype.coe_le_coe.mp
        (show s.1 ≤ y₀ from ContinuousLinearMapWOT.ofCLM_injective hT_eq ▸ hT_ici)
    have hyx : y = x := le_antisymm
      (Subtype.coe_le_coe.mp (show y₀ ≤ x.1 from hy₀_eq ▸ hy₁_icc.2)) (hlub.2 hsy)
    have hx_cl : ofCLM x.1 ∈ closure (ofCLM '' (Subtype.val '' S)) := by
      rw [← show y.1 = x.1 from congrArg Subtype.val hyx, hy₀_w]
      refine closure_mono ?_ (Set.mem_iInter.mp hw_all ⟨hne.some, hne.some_mem⟩)
      rintro _ ⟨T, ⟨a, haS, rfl, _⟩, rfl⟩; exact ⟨a.1, ⟨a, haS, rfl⟩, rfl⟩
    let φ : (H →WOT[ℂ] H) → ℝ≥0∞ := fun T ↦
      ENNReal.ofReal (⟪τ.gnsVector, ContinuousLinearMapWOT.toCLM T τ.gnsVector⟫_ℂ).re
    have hφ_cont : Continuous φ :=
      ENNReal.continuous_ofReal.comp <| Complex.continuous_re.comp <|
        ContinuousLinearMapWOT.continuous_inner_apply continuous_id τ.gnsVector τ.gnsVector
    have hsub_le : ofCLM '' (Subtype.val '' S) ⊆ φ ⁻¹' Set.Iic (⨆ s : S, D s.1) := by
      rintro _ ⟨_, ⟨s, hsS, rfl⟩, rfl⟩
      exact le_iSup (fun t : S ↦ D t.1) ⟨s, hsS⟩
    have hx_le : φ (ofCLM x.1) ≤ ⨆ s : S, D s.1 :=
      (isClosed_Iic.preimage hφ_cont).closure_subset_iff.mpr hsub_le hx_cl
    exact not_le_of_gt hstrict hx_le

private lemma isProjectionCentral_of_isFactor_vna {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {M : VonNeumannAlgebra H}
    (hM : M.IsFactor) : StarProjection.IsProjectionCentral M := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H); rw [StarProjection.isProjectionCentral_iff]
  refine ⟨fun h10 ↦ hv ?_, fun z hz ↦ ?_⟩
  · simpa using congrArg (fun T : H →L[ℂ] H ↦ T v) (congrArg Subtype.val h10)
  have hz_c : z.1 ∈ M.center := VonNeumannAlgebra.mem_center_iff.mpr
    ⟨z.2, VonNeumannAlgebra.mem_commutant_iff.mpr fun x hx ↦
      congrArg Subtype.val (hz.mul_comm ⟨x, hx⟩)⟩
  rw [VonNeumannAlgebra.isFactor_iff.mp hM] at hz_c
  obtain ⟨c, hc⟩ := VonNeumannAlgebra.mem_bot.mp hz_c
  have hz_eq : z = algebraMap ℂ M c := Subtype.ext hc.symm
  have hidem : (c * c) • v = c • v := by
    have hsq : z.1 * z.1 = z.1 := congrArg Subtype.val hz.isStarProjection.isIdempotentElem
    rw [← hc, ← map_mul, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hsq
    simpa using congrArg (fun T : H →L[ℂ] H ↦ T v) hsq
  have hmul : c * (c - 1) = 0 := by
    have hsub : (c * c - c) • v = 0 := by rw [sub_smul, hidem, sub_self]
    linear_combination (smul_eq_zero.mp hsub).resolve_right hv
  rcases mul_eq_zero.mp hmul with rfl | hc1
  · left; rw [hz_eq, map_zero]
  · right; rw [hz_eq, sub_eq_zero.mp hc1, map_one]

private lemma corner_eq_scalar_of_isMinimalProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {p : M}
    (hp : StarProjection.IsMinimalProjection p) (z : M) : ∃ c : ℂ, p * z * p = c • p := by
  let hp' := VonNeumannAlgebra.isStarProjection_coe hp.isStarProjection
  let ι := VonNeumannAlgebra.cornerEmbed M p.2 hp'
  have hι_inj := VonNeumannAlgebra.cornerEmbed_injective M p.2 hp'
  let N := VonNeumannAlgebra.cornerVonNeumannAlgebra M p.2 hp'
  have hN_le_bot : N ≤ (⊥ : VonNeumannAlgebra (VonNeumannAlgebra.cornerSubspace p.1)) :=
    vna_le_bot_of_forall_proj_mem_bot fun q hq ↦ by
      rcases hp.eq_zero_or_eq_of_projLe (hq.map ι)
          (Subtype.ext (VonNeumannAlgebra.mul_liftCornerOp_eq hp' q.1).2) with h0 | h1
      · rw [show q.1 = 0 from congrArg Subtype.val (hι_inj (h0.trans (map_zero ι).symm))]
        exact zero_mem _
      · have hι1 : ι (1 : N) = p := Subtype.ext (VonNeumannAlgebra.liftCornerOp_one hp')
        rw [show q.1 = 1 from congrArg Subtype.val (hι_inj (h1.trans hι1.symm))]
        exact one_mem _
  let zN : N := ⟨VonNeumannAlgebra.compressOp p.1 z.1,
    VonNeumannAlgebra.compressOp_mem_cornerVonNeumannAlgebra p.2 hp' z.2⟩
  obtain ⟨c, hc⟩ := VonNeumannAlgebra.mem_bot.mp (hN_le_bot zN.2)
  have hlift := congrArg ι (Subtype.ext (by rw [← hc, Algebra.algebraMap_eq_smul_one]; rfl) :
    zN = c • (1 : N))
  rw [map_smul, show ι zN = p * z * p from Subtype.ext (VonNeumannAlgebra.liftCornerOp_compressOp
    hp' z.1), show ι 1 = p from Subtype.ext (VonNeumannAlgebra.liftCornerOp_one hp')] at hlift
  exact ⟨c, hlift⟩

private lemma isTypeII1Factor_gnsTrace_dim {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (τ : B →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState)
    (huniq : ∀ φ : B →ₚ[ℂ] ℂ, φ.IsTracialState → φ = τ) (hinf : ¬ FiniteDimensional ℂ τ.GNS) :
    StarProjection.IsTypeII1Factor (gnsVonNeumannAlgebra τ)
      (fun x ↦ ENNReal.ofReal (gnsVonNeumannAlgebraTrace τ x).re) := by
  classical
  have : Nontrivial τ.GNS := ⟨⟨τ.gnsVector, 0, fun h ↦ by
    have h1 := τ.norm_gnsVector hτ.map_one; rw [h, norm_zero] at h1; norm_num at h1⟩⟩
  let M := gnsVonNeumannAlgebra τ; let τM := gnsVonNeumannAlgebraTrace τ
  let D : M → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (τM x).re
  have htrM := isTracialState_gnsVonNeumannAlgebraTrace hτ
  have hD1 : D 1 = 1 := by change ENNReal.ofReal (τM 1).re = 1; rw [htrM.map_one]; simp
  have hfac := isFactor_gnsVonNeumannAlgebra_of_unique_tracialState τ hτ huniq
  have hnfs := isNormalFaithfulSemifiniteTrace_gnsTrace hτ
  have hsemi : VonNeumannAlgebra.IsSemifiniteFactor M D := ⟨hfac, hnfs⟩
  have hnotI : ¬ VonNeumannAlgebra.IsTypeIFactor M := by
    rintro ⟨p₀, hp₀⟩
    obtain ⟨n, _, f, hf_min, _, hf_sum⟩ := VonNeumannAlgebra.exists_nat_mul_of_isTypeIFactor
      hsemi hp₀ ⟨mul_one 1, star_one _⟩ (hD1 ▸ ENNReal.one_lt_top)
    have heqv : ∀ i j : Fin n, StarProjection.MurrayVonNeumannEquiv (f i) (f j) := fun i j ↦
      (VonNeumannAlgebra.murrayVonNeumannEquiv_iff_trace_eq_of_lt_top hsemi
        (hf_min i).isStarProjection (hf_min j).isStarProjection
        (VonNeumannAlgebra.trace_lt_top_of_isMinimalProjection hnfs (hf_min i)).2).mpr
        (VonNeumannAlgebra.trace_eq_of_isMinimalProjection hsemi (hf_min i) (hf_min j))
    let w : Fin n → Fin n → M := fun i j ↦ (heqv i j).normalizedWitness
    have hw_span : Submodule.span ℂ (Set.range (fun q : Fin n × Fin n ↦ w q.1 q.2)) = ⊤ := by
      rw [eq_top_iff]; intro x _
      rw [show x = ∑ i : Fin n, ∑ j : Fin n, f i * x * f j by
        calc x = (∑ i, f i) * x * (∑ j, f j) := by rw [hf_sum, one_mul, mul_one]
          _ = ∑ i, ∑ j, f i * x * f j := by
                simp only [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
      have hwj := (heqv j i).normalizedWitness_mul_star_self (hf_min j).isStarProjection
        (hf_min i).isStarProjection
      have hwR := (heqv j i).normalizedWitness_mul_right (hf_min j).isStarProjection
      have hsf : f j * star (w j i) = star (w j i) := by
        simpa [star_mul, (hf_min j).isStarProjection.isSelfAdjoint.star_eq] using
          congrArg star hwR
      obtain ⟨c, hc⟩ := corner_eq_scalar_of_isMinimalProjection (hf_min j) (star (w j i) * x)
      have hcorner : f i * x * f j = w j i * (f j * (star (w j i) * x) * f j) := by
        calc f i * x * f j = (w j i * star (w j i)) * x * f j := by rw [hwj]
          _ = w j i * (star (w j i) * x * f j) := by simp only [mul_assoc]
          _ = w j i * ((f j * star (w j i)) * x * f j) := by rw [hsf]
          _ = w j i * (f j * (star (w j i) * x) * f j) := by simp only [mul_assoc]
      rw [hcorner, hc, mul_smul_comm, hwR]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(j, i), rfl⟩)
    have hfd_M : FiniteDimensional ℂ M :=
      Module.Finite.of_fg_top (hw_span ▸ Submodule.fg_span (Set.finite_range _))
    let evalMap : M →ₗ[ℂ] τ.GNS :=
      { toFun := fun x ↦ x.1 τ.gnsVector, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hrange_eq :
        (LinearMap.range evalMap).topologicalClosure = M.cyclicSubspace τ.gnsVector :=
      SetLike.coe_injective <| by
        rw [Submodule.topologicalClosure_coe, M.coe_cyclicSubspace]; congr 1; ext v
        exact ⟨by rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩,
          by rintro ⟨T, hTM, rfl⟩; exact ⟨⟨T, hTM⟩, rfl⟩⟩
    rw [(Submodule.isClosed_of_finiteDimensional
        (LinearMap.range evalMap)).submodule_topologicalClosure_eq,
      show M.cyclicSubspace τ.gnsVector = ⊤ from isCyclicVector_gnsVector τ] at hrange_eq
    exact hinf <| Module.Finite.of_fg_top <|
      hrange_eq ▸ LinearMap.range_eq_map evalMap ▸ (Module.Finite.fg_top (R := ℂ) (M := M)).map _
  refine ⟨isProjectionCentral_of_isFactor_vna hfac,
    VonNeumannAlgebra.isTypeIIFactor_iff_not_isTypeIFactor.mpr hnotI,
    hnfs.isDimensionFunction, ?_⟩
  ext r; simp only [StarProjection.mem_dimensionRange_iff, StarProjection.mem_typeII1Range_iff]
  refine ⟨?_, fun hr ↦ ?_⟩
  · rintro ⟨p, hp, rfl⟩
    have hp_nn : (0 : M) ≤ p :=
      (by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] : star p * p = p) ▸
        star_mul_self_nonneg p
    have h1p_nn : (0 : M) ≤ 1 - p :=
      (by rw [hp.one_sub.isSelfAdjoint.star_eq, hp.one_sub.isIdempotentElem.eq] :
        star (1 - p) * (1 - p) = 1 - p) ▸ star_mul_self_nonneg (1 - p)
    exact (hnfs.mono hp_nn (sub_nonneg.mp h1p_nn)).trans_eq hD1
  · by_cases hr1 : r = 1; · subst hr1; exact ⟨1, ⟨mul_one 1, star_one _⟩, hD1⟩
    obtain ⟨q, hq, _, hDq⟩ := VonNeumannAlgebra.exists_projLe_of_le_of_isTypeIIFactor hsemi hnotI
      ⟨mul_one 1, star_one _⟩ (hD1.symm ▸ hr) (lt_of_le_of_lt hr ENNReal.one_lt_top)
    exact ⟨q, hq, hDq⟩

/-- **Type $\mathrm{II}_1$ structure of the unique-trace GNS factor.** If $\tau$ is the unique
tracial state on a unital complex $C^*$-algebra $B$ and $\mathcal{H}_\tau$ is
infinite-dimensional, then `gnsVonNeumannAlgebra τ` admits a Murray–von Neumann dimension function
making it a Type $\mathrm{II}_1$ factor. -/
theorem isTypeII1Factor_gnsVonNeumannAlgebra_of_unique_tracialState
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (τ : B →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState)
    (huniq : ∀ φ : B →ₚ[ℂ] ℂ, φ.IsTracialState → φ = τ)
    (hinf : ¬ FiniteDimensional ℂ τ.GNS) :
    ∃ D : gnsVonNeumannAlgebra τ → ℝ≥0∞,
      StarProjection.IsTypeII1Factor (gnsVonNeumannAlgebra τ) D :=
  ⟨_, isTypeII1Factor_gnsTrace_dim τ hτ huniq hinf⟩

end UniqueTraceFactor

/-! ### 3. Property $\Gamma$ and asymptotically central contractions -/

section PropertyGammaObstruction

/-- **Property $\Gamma$ for separable unital CPAP $C^*$-algebras with unique trace.** If $B$ is a
separable unital complex $C^*$-algebra satisfying `HasUnitalCPAP B` with a unique tracial state
$\tau$ whose GNS Hilbert space $\mathcal{H}_\tau$ is infinite-dimensional, then
`(gnsVonNeumannAlgebra τ, gnsVonNeumannAlgebraTrace τ)` has Murray–von Neumann Property $\Gamma$.
-/
theorem hasPropertyGamma_gnsVonNeumannAlgebra_of_hasUnitalCPAP
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [TopologicalSpace.SeparableSpace B] (hB : HasUnitalCPAP B)
    (τ : B →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState)
    (huniq : ∀ φ : B →ₚ[ℂ] ℂ, φ.IsTracialState → φ = τ)
    (hinf : ¬ FiniteDimensional ℂ τ.GNS) :
    VonNeumannAlgebra.HasPropertyGamma (gnsVonNeumannAlgebra τ)
      (gnsVonNeumannAlgebraTrace τ) := by
  have : TopologicalSpace.SeparableSpace τ.GNS :=
    τ.denseRange_toGNS.separableSpace τ.toGNS.continuous
  have hM_inj : (gnsVonNeumannAlgebra τ).IsInjective :=
    isInjective_vonNeumannAlgebra_of_hasUnitalCPAP hB τ.gnsStarAlgHom
  exact VonNeumannAlgebra.hasPropertyGamma_of_isInjective_isTypeII1Factor
    hM_inj (isTypeII1Factor_gnsTrace_dim τ hτ huniq hinf)
    (isTracialState_gnsVonNeumannAlgebraTrace hτ)
    (fun p hp ↦ by
      have hp_nn : (0 : gnsVonNeumannAlgebra τ) ≤ p :=
        (by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] : star p * p = p) ▸
          star_mul_self_nonneg p
      have hnn := Complex.nonneg_iff.mp (map_nonneg (gnsVonNeumannAlgebraTrace τ) hp_nn)
      rw [ENNReal.toReal_ofReal hnn.1]; exact Complex.ext rfl hnn.2.symm)
    (fun ε hε ↦ ⟨1, fun _ ↦ τ.gnsVector, fun x ↦ by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, gnsTrace_apply]
      rw [sub_self, norm_zero]; positivity⟩)

/-- **Asymptotically central contractions from unital CPAP and unique trace.** If $B$ is a
separable unital complex $C^*$-algebra satisfying `HasUnitalCPAP B` with a unique tracial state
$\tau$ and infinite-dimensional GNS Hilbert space $\mathcal{H}_\tau$, then for every finite subset
$F \subseteq B$ and $\varepsilon > 0$ there exists a contraction $b \in B$ ($\|b\| \le 1$) with
$\|b\|_{2,\tau} > 1 - \varepsilon$, $|\tau(b)| < \varepsilon$, and
$\|[b, x]\|_{2,\tau} < \varepsilon$ for all $x \in F$. -/
theorem exists_approxCentral_contraction_of_hasUnitalCPAP
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [TopologicalSpace.SeparableSpace B] (hB : HasUnitalCPAP B)
    (τ : B →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState)
    (huniq : ∀ φ : B →ₚ[ℂ] ℂ, φ.IsTracialState → φ = τ)
    (hinf : ¬ FiniteDimensional ℂ τ.GNS)
    (F : Finset B) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : B, ‖b‖ ≤ 1 ∧ 1 - ε < ‖τ.toGNS b‖ ∧ ‖τ b‖ < ε ∧
      ∀ x ∈ F, ‖τ.toGNS (b * x - x * b)‖ < ε := by
  classical
  let M := gnsVonNeumannAlgebra τ; let τM := gnsVonNeumannAlgebraTrace τ
  let πM (x : B) : M := ⟨τ.gnsStarAlgHom x,
    NonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra τ.gnsNonUnitalStarAlgHom x⟩
  obtain ⟨u, hu1, _, hτu, hcomm⟩ :=
    hasPropertyGamma_gnsVonNeumannAlgebra_of_hasUnitalCPAP hB τ hτ huniq hinf (F.image πM) (ε / 3)
      (by positivity)
  have hΩ_norm : ‖τ.gnsVector‖ = 1 := τ.norm_gnsVector hτ.map_one
  have huΩ_norm : ‖u.1 τ.gnsVector‖ = 1 := by
    have hsq : ‖u.1 τ.gnsVector‖ ^ 2 = 1 := by
      rw [← re_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp,
        show star u.1 * u.1 = 1 from congrArg Subtype.val hu1, one_apply_eq_self,
        re_inner_self_eq_norm_sq, hΩ_norm]; norm_num
    nlinarith [norm_nonneg (u.1 τ.gnsVector)]
  have hnt : Nontrivial τ.GNS := ⟨⟨τ.gnsVector, 0, fun h ↦ by
    rw [h, norm_zero] at hΩ_norm; norm_num at hΩ_norm⟩⟩
  have hu_opnorm : ‖u.1‖ ≤ 1 := by
    have hsq : ‖u.1‖ ^ 2 = 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self,
        show star u.1 * u.1 = 1 from congrArg Subtype.val hu1, norm_one]
    nlinarith [norm_nonneg u.1]
  let C : ℝ := 1 + ∑ x ∈ F, ‖x‖
  have hC_ge1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge1
  let δ : ℝ := ε / (3 * C); have hδ : 0 < δ := div_pos hε (by positivity)
  have hδ_lt_ε : δ < ε :=
    (div_lt_div_of_pos_left hε zero_lt_one (by linarith)).trans_eq (div_one ε)
  let S : StarSubalgebra ℂ (τ.GNS →L[ℂ] τ.GNS) := τ.gnsStarAlgHom.range
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) τ.GNS τ.GNS
  have hu_sot : q u.1 ∈ closure (q '' ((S : Set (τ.GNS →L[ℂ] τ.GNS)) ∩ closedBall 0 1)) := by
    have hM_cc := VonNeumannAlgebra.coe_adjoin_of_star_subset (StarMemClass.star_coe_eq S).subset
    rw [S.closure_image_toPointwiseConvergenceCLM_inter_closedBall]
    exact ⟨u.1, ⟨hM_cc ▸ u.2, mem_closedBall_zero_iff.mpr hu_opnorm⟩, rfl⟩
  let Vset : Finset τ.GNS := insert τ.gnsVector (F.image (fun x ↦ τ.gnsStarAlgHom x τ.gnsVector))
  let Uopen : Set (τ.GNS →Lₚₜ[ℂ] τ.GNS) :=
    ⋂ v ∈ Vset, (fun A : τ.GNS →Lₚₜ[ℂ] τ.GNS ↦ (A : τ.GNS →L[ℂ] τ.GNS) v) ⁻¹' ball (u.1 v) δ
  obtain ⟨_, hAU, T₀, ⟨⟨b₀, hb₀_eq⟩, hT₀_ball⟩, rfl⟩ := mem_closure_iff.mp hu_sot Uopen
    (isOpen_biInter_finset fun v _ ↦ isOpen_ball.preimage (continuous_eval_const v)) <| by
      simp only [Uopen, Set.mem_iInter, Set.mem_preimage, mem_ball]
      intro v _; change dist (u.1 v) (u.1 v) < δ; rw [dist_self]; exact hδ
  have hb₀_eq' : τ.gnsStarAlgHom b₀ = T₀ := hb₀_eq
  let b : B := cfcLiftContraction b₀
  obtain ⟨hb_norm, hb_rep⟩ := cfcLiftContraction_spec τ.gnsStarAlgHom
    (hb₀_eq' ▸ mem_closedBall_zero_iff.mp hT₀_ball)
  have happrox_v : ∀ v ∈ Vset, ‖τ.gnsStarAlgHom b v - u.1 v‖ < δ := fun v hv ↦ by
    rw [hb_rep, hb₀_eq', ← dist_eq_norm]; exact Set.mem_iInter₂.mp hAU v hv
  have happrox_Ω : ‖τ.toGNS b - u.1 τ.gnsVector‖ < δ := by
    rw [τ.toGNS_apply, ← τ.gnsNonUnitalStarAlgHom_apply_gnsVector]
    exact happrox_v τ.gnsVector (Finset.mem_insert_self _ _)
  refine ⟨b, hb_norm, ?_, ?_, fun x hx ↦ ?_⟩
  · have h := norm_sub_norm_le (u.1 τ.gnsVector) (u.1 τ.gnsVector - τ.toGNS b)
    rw [sub_sub_cancel, norm_sub_rev] at h; linarith [huΩ_norm]
  · rw [show τ b = ⟪τ.gnsVector, τ.toGNS b - u.1 τ.gnsVector⟫_ℂ by
      rw [inner_sub_right, show ⟪τ.gnsVector, u.1 τ.gnsVector⟫_ℂ = 0 from hτu, sub_zero,
        τ.toGNS_apply, τ.inner_gnsVector_coe]]
    exact ((norm_inner_le_norm _ _).trans_eq (by rw [hΩ_norm, one_mul])).trans_lt
      (happrox_Ω.trans hδ_lt_ε)
  · have hL2_u : ‖(u.1 * τ.gnsStarAlgHom x - τ.gnsStarAlgHom x * u.1) τ.gnsVector‖ < ε / 3 := by
      have hc := hcomm (πM x) (Finset.mem_image_of_mem _ hx)
      let w : M := u * πM x - πM x * u
      have hsq : (τM (star w * w)).re = ‖w.1 τ.gnsVector‖ ^ 2 := by
        rw [gnsTrace_apply]; change (⟪τ.gnsVector, (star w.1 * w.1) τ.gnsVector⟫_ℂ).re = _
        rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, re_inner_self_eq_norm_sq]
      rwa [VonNeumannAlgebra.tracialL2Norm_def, hsq, Real.sqrt_sq (norm_nonneg _)] at hc
    have happrox_x : ‖(τ.gnsStarAlgHom b - u.1) (τ.gnsStarAlgHom x τ.gnsVector)‖ < δ := by
      rw [sub_apply]; exact happrox_v _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
    have h2 : ‖τ.gnsStarAlgHom x ((τ.gnsStarAlgHom b - u.1) τ.gnsVector)‖ ≤ ‖x‖ * δ :=
      ((τ.gnsStarAlgHom x).le_opNorm _).trans <| mul_le_mul
        (NonUnitalStarAlgHom.norm_apply_le τ.gnsNonUnitalStarAlgHom x)
        (by rw [sub_apply]; exact (happrox_v τ.gnsVector (Finset.mem_insert_self _ _)).le)
        (norm_nonneg _) (norm_nonneg x)
    have hdecomp : τ.toGNS (b * x - x * b) =
        (τ.gnsStarAlgHom b - u.1) (τ.gnsStarAlgHom x τ.gnsVector) -
          τ.gnsStarAlgHom x ((τ.gnsStarAlgHom b - u.1) τ.gnsVector) +
          (u.1 * τ.gnsStarAlgHom x - τ.gnsStarAlgHom x * u.1) τ.gnsVector := by
      rw [τ.toGNS_apply, ← τ.gnsNonUnitalStarAlgHom_apply_gnsVector]
      change τ.gnsStarAlgHom (b * x - x * b) τ.gnsVector = _
      rw [map_sub, map_mul, map_mul]; simp only [sub_apply, mul_apply_eq_comp, map_sub]; abel
    have hδ_sum : δ + ‖x‖ * δ ≤ ε / 3 := by
      calc δ + ‖x‖ * δ = (1 + ‖x‖) * (ε / (3 * C)) := by dsimp [δ]; ring
        _ ≤ C * (ε / (3 * C)) := mul_le_mul_of_nonneg_right
              (by linarith [Finset.single_le_sum (fun y _ ↦ norm_nonneg y) hx]) hδ.le
        _ = ε / 3 := by field_simp [hC_pos.ne']
    rw [hdecomp]
    have htri := (norm_add_le
      ((τ.gnsStarAlgHom b - u.1) (τ.gnsStarAlgHom x τ.gnsVector) -
        τ.gnsStarAlgHom x ((τ.gnsStarAlgHom b - u.1) τ.gnsVector))
      ((u.1 * τ.gnsStarAlgHom x - τ.gnsStarAlgHom x * u.1) τ.gnsVector)).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    linarith

end PropertyGammaObstruction

end CStarAlgebra
