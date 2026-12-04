/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.GaffneyL2Hodge
public import PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.Integral

import PaperLib.NumberTheory.Iwasawa.BorelRegulator.SymmetricTraceForms
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.SmoothSingular.Stokes

/-!
# Borel's Invariant-Form Homomorphism and Logarithmic-Growth $L^2$ Criterion

Following A. Borel (*Ann. Sci. Éc. Norm. Supér.* (4) **7** (1974), 235–272, §§2–7) and
C. A. Weibel (*The K-Book*, GSM 145, AMS, 2013, Chapter VI.7), this module builds on
`PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel`,
`PaperLib.Algebra.KTheory.VoronoiTorsion.HermitianGeodesic`,
`PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms`, and
`PaperLib.Algebra.KTheory.BorelRegulator.GaffneyL2Hodge` under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`):

1. **Geodesic/Cone Simplices and Borel's Homomorphism $j_N$**:
   constructs affine cone simplices `coneSimplex` inside `ArchPosCone F₀ N` via convexity
   (`HermitianGeodesic.posHerm_linComb`), proves exact face compatibility `delta_coneSimplex` and
   $G$-equivariance `map_archConeAct_coneSimplex`, establishes Stokes's cochain-map law
   `cochainOfForm_mextDeriv`, and defines
   `borelStableMap : InvCartanForm F₀ N q →ₗ[ℝ] H^q(SL_N(𝓞 F₀); ℝ)`.
2. **Borel's Logarithmic-Growth Subcomplex $\Omega^*_{\log}$ and Siegel $L^2$ Integrability**:
   defines `logGauge`, `frameEval`, `HasPointwiseLogGrowth`, `logGrowthForms`, `logGrowthComplex`,
   and `logGrowthCohomology`, proving closure under `d` and `∧`, containment of invariant forms,
   exact factorization `borelStableMap_eq_comp`, and universal $L^2$ integrability on every
   cusp Siegel translate `θ⁻¹ • BalSiegel` and finite union thereof for `12 ≤ N` via
   `ArchimedeanProductSiegel.moment_shift_siegel`.
3. **Ground Witnesses and Non-$L^2$ Sharpness**:
   proves `borelStableMap_zero_injective`, `invCartanForm_five_nontrivial` (via `sl3SymmBasis`),
   `ground_borel_stable_cohomology` over `ℚ` at rank `12`, and `sharpness_nonL2_exact_realLine`.
-/

public noncomputable section

open Bundle CategoryTheory Filter Function Matrix MeasureTheory NumberField Set Simplicial
  Opposite TopologicalSpace Topology
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelShellMoment
open PaperLib.Algebra.KTheory.BorelRegulator.GaffneyL2Hodge
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix MatrixGroups
  Matrix.Norms.L2Operator NNReal Pointwise
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel

namespace PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology

attribute [local instance] Matrix.l2OpNormedAlgebraReal

section OpaqueHelpers

private theorem alt_norm_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ} :
    ‖(0 : E [⋀^Fin q]→L[ℝ] ℝ)‖ = 0 := norm_zero

private theorem alt_norm_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
    (a : E [⋀^Fin q]→L[ℝ] ℝ) : 0 ≤ ‖a‖ := norm_nonneg a

private theorem alt_norm_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
    (a b : E [⋀^Fin q]→L[ℝ] ℝ) : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b

private theorem alt_norm_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
    (c : ℝ) (a : E [⋀^Fin q]→L[ℝ] ℝ) : ‖c • a‖ ≤ ‖c‖ * ‖a‖ := norm_smul_le c a

private theorem smoothForm_d_comp_d {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} {q : ℕ} (η : SmoothForm 𝓘(ℝ, E) U ℝ q) :
    mextDerivₗ 𝓘(ℝ, E) (q + 1) (mextDerivₗ 𝓘(ℝ, E) q η) = 0 := by
  have h := LinearMap.congr_fun
    (mextDerivₗ_comp_mextDerivₗ 𝓘(ℝ, E) (M := U) (F := ℝ) q) η
  exact h

private def evalAtModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} {q : ℕ} (x : U) (η : SmoothForm 𝓘(ℝ, E) U ℝ q) : E [⋀^Fin q]→L[ℝ] ℝ :=
  η.1 x

private theorem smoothForm_mpullback_zero_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} {f : U → U} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (x : U) {q : ℕ} :
    evalAtModel x (SmoothForm.mpullback f hf (0 : SmoothForm 𝓘(ℝ, E) U ℝ q)) = 0 := by
  rw [map_zero]
  rfl

private theorem smoothForm_mpullback_add_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} {f : U → U} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (x : U) {q : ℕ}
    (η₁ η₂ : SmoothForm 𝓘(ℝ, E) U ℝ q) :
    evalAtModel x (SmoothForm.mpullback f hf (η₁ + η₂)) =
      evalAtModel x (SmoothForm.mpullback f hf η₁) +
      evalAtModel x (SmoothForm.mpullback f hf η₂) := by
  rw [map_add]
  rfl

private theorem smoothForm_mpullback_smul_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} {f : U → U} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (x : U) {q : ℕ}
    (c : ℝ) (η : SmoothForm 𝓘(ℝ, E) U ℝ q) :
    evalAtModel x (SmoothForm.mpullback f hf (c • η)) =
      c • evalAtModel x (SmoothForm.mpullback f hf η) := by
  rw [map_smul]
  rfl

private theorem smoothForm_mpullback_wedge_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} {f : U → U} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (x : U) {p q : ℕ}
    (η₁ : SmoothForm 𝓘(ℝ, E) U ℝ p) (η₂ : SmoothForm 𝓘(ℝ, E) U ℝ q) :
    evalAtModel x (SmoothForm.mpullback f hf (SmoothForm.wedge η₁ η₂)) =
      (evalAtModel x (SmoothForm.mpullback f hf η₁)).wedge
        (evalAtModel x (SmoothForm.mpullback f hf η₂)) := by
  ext v
  let v' : Fin (p + q) → TangentSpace 𝓘(ℝ, E) x := v
  have hL : evalAtModel x (SmoothForm.mpullback f hf (SmoothForm.wedge η₁ η₂)) v =
      (SmoothForm.wedge (SmoothForm.mpullback f hf η₁)
        (SmoothForm.mpullback f hf η₂)).1 x v' := by
    rw [evalAtModel, SmoothForm.mpullback_wedge]
    rfl
  rw [hL, SmoothForm.wedge_apply, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.pairedWedge_apply]
  simp only [ContinuousLinearMap.mul_apply']
  rfl

private theorem evalAtModel_mpullback_wedge_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} {f : U → U} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (x : U) {p q : ℕ}
    (η₁ : SmoothForm 𝓘(ℝ, E) U ℝ p) (η₂ : SmoothForm 𝓘(ℝ, E) U ℝ q) :
    ‖evalAtModel x (SmoothForm.mpullback f hf (SmoothForm.wedge η₁ η₂))‖ ≤
      ((p + q).choose p : ℝ) *
        ‖evalAtModel x (SmoothForm.mpullback f hf η₁)‖ *
        ‖evalAtModel x (SmoothForm.mpullback f hf η₂)‖ := by
  rw [smoothForm_mpullback_wedge_at hf x η₁ η₂]
  exact ContinuousAlternatingMap.norm_wedge_le _ _

private theorem smoothForm_zero_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} (η : SmoothForm 𝓘(ℝ, E) U ℝ 0) (x : U)
    (u v : Fin 0 → TangentSpace 𝓘(ℝ, E) x) : η.1 x u = η.1 x v :=
  congrArg (η.1 x) (Subsingleton.elim u v)

private theorem smoothSimplex_integral_equiv₀_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Opens E}
    (η : SmoothForm 𝓘(ℝ, E) U ℝ 0) (x : U) :
    ((SmoothSimplex.equiv₀ 𝓘(ℝ, E) U).symm x).integral η.1 = η.1 x 0 := by
  rw [RoughForm.eq_ofFunction η.1, SmoothSimplex.integral_equiv₀_symm_ofFunction,
    RoughForm.ofFunction_apply]

private theorem real_wedge_bound {K a b₁ b₂ C₁ C₂ g : ℝ} {k₁ k₂ : ℕ}
    (hK : 0 ≤ K) (hb₁0 : 0 ≤ b₁) (hb₂0 : 0 ≤ b₂)
    (hle : a ≤ K * b₁ * b₂) (hb₁ : b₁ ≤ C₁ * g ^ k₁) (hb₂ : b₂ ≤ C₂ * g ^ k₂) :
    a ≤ K * (C₁ * C₂) * g ^ (k₁ + k₂) := by
  have hg₁ : 0 ≤ C₁ * g ^ k₁ := hb₁0.trans hb₁
  calc a ≤ K * b₁ * b₂ := hle
    _ = K * (b₁ * b₂) := mul_assoc K b₁ b₂
    _ ≤ K * ((C₁ * g ^ k₁) * (C₂ * g ^ k₂)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hb₁ hb₂ hb₂0 hg₁) hK
    _ = K * (C₁ * C₂) * g ^ (k₁ + k₂) := by
        rw [pow_add]
        ring

private theorem smoothForm_mpullback_wedge_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} {f : U → U} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) {p q : ℕ}
    (η₁ : SmoothForm 𝓘(ℝ, E) U ℝ p) (η₂ : SmoothForm 𝓘(ℝ, E) U ℝ q)
    (h₁ : SmoothForm.mpullback f hf η₁ = η₁) (h₂ : SmoothForm.mpullback f hf η₂ = η₂) :
    SmoothForm.mpullback f hf (SmoothForm.wedge η₁ η₂) = SmoothForm.wedge η₁ η₂ := by
  rw [SmoothForm.mpullback_wedge, h₁, h₂]

private theorem lintegral_biUnion_finset_le {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset β) (t : β → Set α) (f : α → ℝ≥0∞) :
    (∫⁻ x in ⋃ b ∈ s, t b, f x ∂μ) ≤ ∑ b ∈ s, ∫⁻ x in t b, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (MeasureTheory.lintegral_union_le f (t a) (⋃ b ∈ s, t b)).trans
        (add_le_add le_rfl ih)

end OpaqueHelpers

/-! ### 1. Geodesic/Cone Simplices, Stokes Cochain Map, and Borel's Homomorphism $j_N$ -/

section ConeSimplicesAndBorelMap

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

private def coneSimplexAmbient {q : ℕ} (P : Fin (q + 1) → ArchPosCone F₀ N)
    (x : EuclideanSpace ℝ (Fin q)) : ArchHermSpace F₀ N :=
  (1 - ∑ i : Fin q, x i) • (P 0).1 + ∑ i : Fin q, x i • (P i.succ).1

private theorem coneSimplexAmbient_eq_barycentric {q : ℕ} (P : Fin (q + 1) → ArchPosCone F₀ N)
    (x : fullSimplex q) :
    coneSimplexAmbient P x.1 =
      ∑ j : Fin (q + 1), (fullSimplexEquivStdSimplex q x).weights j • (P j).1 := by
  rw [Fin.sum_univ_succ, fullSimplexEquivStdSimplex_weights_zero]
  simp_rw [fullSimplexEquivStdSimplex_weights_succ]
  rfl

private theorem coneSimplexAmbient_mem {q : ℕ} (P : Fin (q + 1) → ArchPosCone F₀ N)
    {x : EuclideanSpace ℝ (Fin q)} (hx : x ∈ fullSimplex q) :
    coneSimplexAmbient P x ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := by
  rw [coneSimplexAmbient_eq_barycentric P ⟨x, hx⟩]
  have hsum : ∑ j : Fin (q + 1), (fullSimplexEquivStdSimplex q ⟨x, hx⟩).weights j = 1 := by
    rw [Fin.sum_univ_succ, fullSimplexEquivStdSimplex_weights_zero]
    simp_rw [fullSimplexEquivStdSimplex_weights_succ]
    ring
  exact (convex_archPosConeOpens F₀ N).sum_mem
    (fun j _ ↦ (fullSimplexEquivStdSimplex q ⟨x, hx⟩).weights_nonneg j)
    hsum (fun j _ ↦ (P j).2)

private theorem contDiff_coneSimplexAmbient {q : ℕ} (P : Fin (q + 1) → ArchPosCone F₀ N) :
    ContDiff ℝ ∞ (coneSimplexAmbient P) := by
  unfold coneSimplexAmbient
  have hsum : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin q) ↦ ∑ i : Fin q, x i) :=
    ContDiff.sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin q) i).contDiff
  exact ((contDiff_const.sub hsum).smul contDiff_const).add
    (ContDiff.sum fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin q) i).contDiff).smul contDiff_const)

private def coneSimplexMap {q : ℕ} (P : Fin (q + 1) → ArchPosCone F₀ N)
    (x : EuclideanSpace ℝ (Fin q)) : ArchPosCone F₀ N := by
  classical
  exact if hx : coneSimplexAmbient P x ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) then
    ⟨coneSimplexAmbient P x, hx⟩
  else archConeBasepoint F₀ N

private theorem coneSimplex_nhds {q : ℕ} (P : Fin (q + 1) → ArchPosCone F₀ N) :
    coneSimplexAmbient P ⁻¹' (archPosConeOpens F₀ N) ∈ 𝓝ˢ (fullSimplex q) :=
  ((archPosConeOpens F₀ N).isOpen.preimage
    (contDiff_coneSimplexAmbient P).continuous).mem_nhdsSet.mpr
    fun _ hx ↦ coneSimplexAmbient_mem P hx

private theorem contMDiffOn_coneSimplexMap {q : ℕ} (P : Fin (q + 1) → ArchPosCone F₀ N) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) 𝓘(ℝ, ArchHermSpace F₀ N) ∞
      (coneSimplexMap P) (coneSimplexAmbient P ⁻¹' (archPosConeOpens F₀ N)) := by
  intro x hx
  apply (TauCeti.ContMDiffWithinAt.subtypeVal_comp_iff (archPosConeOpens F₀ N)
    (coneSimplexMap P) _ x).1
  exact (((contDiff_coneSimplexAmbient P).contMDiff x).contMDiffWithinAt).congr
    (fun y hy ↦ by
      have hy' : coneSimplexAmbient P y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := hy
      simp only [Function.comp_apply, coneSimplexMap, hy', ↓reduceDIte])
    (by
      have hx' : coneSimplexAmbient P x ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := hx
      simp only [Function.comp_apply, coneSimplexMap, hx', ↓reduceDIte])

/-- Smooth affine geodesic-cone simplex spanned by `q + 1` points of `ArchPosCone F₀ N`, staying
inside the convex positive-definite cone via `HermitianGeodesic.posHerm_linComb`
(`\label{def:br-bscm-conesimplex}`). -/
def coneSimplex {q : ℕ} (P : Fin (q + 1) → ArchPosCone F₀ N) :
    SmoothSimplex 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) q :=
  SmoothSimplex.ofContMDiffOn (contMDiffOn_coneSimplexMap P) (coneSimplex_nhds P)

/-- Barycentric evaluation of `coneSimplex P` in the ambient Hermitian space
(`\label{lem:br-bscm-simplex-faces}`). -/
theorem coe_coneSimplex_apply {q : ℕ} (P : Fin (q + 1) → ArchPosCone F₀ N)
    (x : fullSimplex q) :
    ((coneSimplex P).toContinuousMap x : ArchHermSpace F₀ N) =
      ∑ j : Fin (q + 1), (fullSimplexEquivStdSimplex q x).weights j • (P j).1 := by
  have hx : coneSimplexAmbient P x.1 ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
    coneSimplexAmbient_mem P x.2
  rw [coneSimplex, SmoothSimplex.toContinuousMap_ofContMDiffOn_apply, coneSimplexMap]
  simp only [hx, ↓reduceDIte]
  exact coneSimplexAmbient_eq_barycentric P x

/-- Exact face compatibility `δ_m (coneSimplex P) = coneSimplex (P ∘ m.succAbove)`
(`\label{lem:br-bscm-simplex-faces}`). -/
theorem delta_coneSimplex {q : ℕ} (P : Fin (q + 2) → ArchPosCone F₀ N) (m : Fin (q + 2)) :
    (smoothSingularSubcomplex 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) : SSet).δ m
      (coneSimplex P) = coneSimplex (P ∘ m.succAbove) := by
  ext x : 1
  apply Subtype.ext
  rw [SmoothSimplex.toContinuousMap_δ_apply, coe_coneSimplex_apply, coe_coneSimplex_apply,
    Fin.sum_univ_succAbove _ m, fullSimplexEquivStdSimplex_simplexFace_self, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fullSimplexEquivStdSimplex_simplexFace_succAbove]
  rfl

/-- Exact $G$-equivariance of `coneSimplex` under `archConeAct`
(`\label{lem:br-bscm-simplex-faces}`). -/
theorem map_archConeAct_coneSimplex {q : ℕ} (g : ArchProd F₀ N)
    (P : Fin (q + 1) → ArchPosCone F₀ N) :
    (smoothSingularSubcomplexMap (archConeAct g) (contMDiff_archConeAct g)).app (op ⦋q⦌)
        (coneSimplex P) =
      coneSimplex (fun i ↦ archConeAct g (P i)) := by
  ext x : 1
  apply Subtype.ext
  rw [SmoothSimplex.toContinuousMap_smoothSingularSubcomplexMap_app]
  change (archConeAct g ((coneSimplex P).toContinuousMap x) : ArchHermSpace F₀ N) = _
  rw [coe_archConeAct, coe_coneSimplex_apply, coe_coneSimplex_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, coe_archConeAct]

/-- Prefix products `(1, g₀, g₀ g₁, ..., g₀ ⋯ g_{q-1})` of a `q`-tuple in a monoid
(`\label{def:br-bscm-cochain}`). -/
@[expose]
def barPrefix {G : Type*} [Monoid G] {q : ℕ} (g : Fin q → G) : Fin (q + 1) → G :=
  match q, g with
  | 0, _ => fun _ ↦ 1
  | _ + 1, g => Fin.cases 1 (fun j ↦ g 0 * barPrefix (fun k ↦ g k.succ) j)

/-- Zeroth face shift identity for `barPrefix` (`\label{def:br-bscm-cochain}`). -/
theorem barPrefix_succAbove_zero {G : Type*} [Monoid G] {q : ℕ}
    (g : Fin (q + 1) → G) (k : Fin (q + 1)) :
    barPrefix g ((0 : Fin (q + 2)).succAbove k) = g 0 * barPrefix (fun i ↦ g i.succ) k :=
  rfl

/-- Successor face contraction identity for `barPrefix` (`\label{def:br-bscm-cochain}`). -/
theorem barPrefix_succAbove_succ {G : Type*} [Monoid G] {q : ℕ}
    (g : Fin (q + 1) → G) (j : Fin (q + 1)) (k : Fin (q + 1)) :
    barPrefix g (j.succ.succAbove k) = barPrefix (Fin.contractNth j (· * ·) g) k := by
  induction q with
  | zero =>
    fin_cases j
    fin_cases k
    rfl
  | succ q ih =>
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · refine Fin.cases rfl (fun r ↦ ?_) k
      have h0 : Fin.contractNth (0 : Fin (q + 2)) (· * ·) g 0 = g 0 * g 1 := by
        simpa using Fin.contractNth_apply_of_eq (0 : Fin (q + 2)) (· * ·) g 0 rfl
      have htail : (fun i : Fin q ↦ Fin.contractNth (0 : Fin (q + 2)) (· * ·) g i.succ) =
          fun i : Fin q ↦ g i.succ.succ := by
        funext i
        exact Fin.contractNth_apply_of_gt (0 : Fin (q + 2)) (· * ·) g i.succ (Nat.succ_pos _)
      change g 0 * (g 1 * barPrefix (fun i ↦ g i.succ.succ) r) =
        Fin.contractNth 0 (· * ·) g 0 *
          barPrefix (fun i ↦ Fin.contractNth 0 (· * ·) g i.succ) r
      rw [h0, htail, mul_assoc]
    · refine Fin.cases rfl (fun r ↦ ?_) k
      have h0 : Fin.contractNth j'.succ (· * ·) g 0 = g 0 :=
        Fin.contractNth_apply_of_lt j'.succ (· * ·) g 0 (Nat.succ_pos _)
      have htail : (fun i : Fin q ↦ Fin.contractNth j'.succ (· * ·) g i.succ) =
          Fin.contractNth j' (· * ·) (fun i ↦ g i.succ) := by
        funext i
        rcases lt_trichotomy (i : ℕ) j' with h | h | h
        · rw [Fin.contractNth_apply_of_lt j'.succ _ _ i.succ (Nat.succ_lt_succ h),
            Fin.contractNth_apply_of_lt j' _ _ i h]
          rfl
        · rw [Fin.contractNth_apply_of_eq j'.succ _ _ i.succ (congrArg Nat.succ h),
            Fin.contractNth_apply_of_eq j' _ _ i h]
          rfl
        · rw [Fin.contractNth_apply_of_gt j'.succ _ _ i.succ (Nat.succ_lt_succ h),
            Fin.contractNth_apply_of_gt j' _ _ i h]
      rw [Fin.succ_succAbove_succ]
      change g 0 * barPrefix (fun i ↦ g i.succ) (j'.succ.succAbove r) =
        Fin.contractNth j'.succ (· * ·) g 0 *
          barPrefix (fun i ↦ Fin.contractNth j'.succ (· * ·) g i.succ) r
      rw [h0, htail, ih]

variable (F₀ N) in
/-- Submodule of $\Gamma$-invariant smooth $q$-forms on `ArchPosCone F₀ N`, where
$\Gamma = \mathrm{SL}_N(\mathcal{O}_{F_0})$ acts via `archEmbed F₀ N`
(`\label{def:br-bscm-cochain}`). -/
def gammaInvForms (q : ℕ) :
    Submodule ℝ (SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q) where
  carrier := { η | ∀ γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀),
    SmoothForm.mpullback (archConeAct (archEmbed F₀ N γ))
      (contMDiff_archConeAct (archEmbed F₀ N γ)) η = η }
  zero_mem' := fun _ ↦ map_zero _
  add_mem' ha hb γ := by rw [map_add, ha γ, hb γ]
  smul_mem' c _ ha γ := by rw [map_smul, ha γ]

/-- Inhomogeneous group cochain obtained by integrating a smooth $q$-form over the affine cone
simplex spanned by the $\Gamma$-orbit of the basepoint (`\label{def:br-bscm-cochain}`). -/
@[expose]
def cochainOfForm {q : ℕ}
    (η : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q)
    (g : Fin q → Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) : ℝ :=
  (coneSimplex (fun i ↦ archConeAct (archEmbed F₀ N (barPrefix g i))
    (archConeBasepoint F₀ N))).integral η.1

variable (F₀ N) in
/-- Linearity of `cochainOfForm` (`\label{lem:br-bscm-stokes}`). -/
def cochainOfFormLinear (q : ℕ) :
    SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q →ₗ[ℝ]
      ((Fin q → Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) → ℝ) where
  toFun := cochainOfForm
  map_add' η₁ η₂ := funext fun _ ↦
    SmoothSimplex.integral_add _ (η₁.isSmoothForm.of_le bot_le) (η₂.isSmoothForm.of_le bot_le)
  map_smul' c η := funext fun _ ↦ SmoothSimplex.integral_smul _ c η.1

/-- **Stokes Cochain-Map Law**: on $\Gamma$-invariant smooth forms, `cochainOfForm` intertwines
the exterior derivative `d` with the inhomogeneous group-cohomology differential
`inhomogeneousCochains.d` (`\label{thm:br-bscm-stokes}`). -/
theorem cochainOfForm_mextDeriv {q : ℕ}
    {η : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q}
    (hη : η ∈ gammaInvForms F₀ N q) :
    cochainOfForm (mextDerivₗ 𝓘(ℝ, ArchHermSpace F₀ N) q η) =
      inhomogeneousCochains.d
        (Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ) q
        (cochainOfForm η) := by
  funext g
  let P : Fin (q + 2) → ArchPosCone F₀ N :=
    fun i ↦ archConeAct (archEmbed F₀ N (barPrefix g i)) (archConeBasepoint F₀ N)
  change (coneSimplex P).integral (mextDerivₗ 𝓘(ℝ, ArchHermSpace F₀ N) q η).1 =
    (inhomogeneousCochains.d
      (Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ) q).hom
      (cochainOfForm η) g
  rw [inhomogeneousCochains.d_hom_apply]
  change (coneSimplex P).integral (mextDerivₗ 𝓘(ℝ, ArchHermSpace F₀ N) q η).1 =
    cochainOfForm η (fun i ↦ g i.succ) +
      ∑ j : Fin (q + 1), (-1 : ℝ) ^ ((j : ℕ) + 1) •
        cochainOfForm η (Fin.contractNth j (· * ·) g)
  rw [SmoothSimplex.integral_mextDerivₗ, Fin.sum_univ_succ]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul, delta_coneSimplex]
    have h0 : P ∘ (0 : Fin (q + 2)).succAbove =
        fun k ↦ archConeAct (archEmbed F₀ N (g 0))
          (archConeAct (archEmbed F₀ N (barPrefix (fun i ↦ g i.succ) k))
            (archConeBasepoint F₀ N)) := by
      funext k
      simp only [Function.comp_apply, P, barPrefix_succAbove_zero, map_mul, archConeAct_mul]
    rw [h0, ← map_archConeAct_coneSimplex,
      SmoothSimplex.integral_smoothSingularSubcomplexMap_app]
    have hinv := congrArg Subtype.val (hη (g 0))
    rw [SmoothForm.coe_mpullback] at hinv
    rw [hinv]
    rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_succ, delta_coneSimplex]
    congr 2
    exact congrArg coneSimplex <| funext fun k ↦ by
      simp only [Function.comp_apply, P, barPrefix_succAbove_succ]

/-- The inhomogeneous cochain of `invSmoothForm φ` is a group cocycle
(`\label{def:br-bscm-borelmap}`). -/
theorem cochainOfForm_invSmoothForm_isCocycle {q : ℕ} (φ : InvCartanForm F₀ N q) :
    inhomogeneousCochains.d
      (Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ) q
      (cochainOfForm (invSmoothForm φ)) = 0 := by
  have h1 := cochainOfForm_mextDeriv (F₀ := F₀) (N := N) (q := q)
    (η := invSmoothForm φ) (fun _ ↦ mpullback_archConeAct_invSmoothForm _ φ)
  have h2 : cochainOfForm (0 : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (q + 1)) =
      0 := map_zero (cochainOfFormLinear F₀ N (q + 1))
  rw [mextDerivₗ_invSmoothForm_eq_zero, h2] at h1
  exact h1.symm

private theorem cochainOfForm_invSmoothForm_add {q : ℕ} (φ₁ φ₂ : InvCartanForm F₀ N q) :
    cochainOfForm (invSmoothForm (φ₁ + φ₂)) =
      cochainOfForm (invSmoothForm φ₁) + cochainOfForm (invSmoothForm φ₂) :=
  (congrArg (cochainOfFormLinear F₀ N q) (invSmoothForm.map_add φ₁ φ₂)).trans
    ((cochainOfFormLinear F₀ N q).map_add (invSmoothForm φ₁) (invSmoothForm φ₂))

private theorem cochainOfForm_invSmoothForm_smul {q : ℕ} (c : ℝ) (φ : InvCartanForm F₀ N q) :
    cochainOfForm (invSmoothForm (c • φ)) = c • cochainOfForm (invSmoothForm φ) :=
  (congrArg (cochainOfFormLinear F₀ N q) (invSmoothForm.map_smul c φ)).trans
    ((cochainOfFormLinear F₀ N q).map_smul c (invSmoothForm φ))

private theorem borelStableMap_add {q : ℕ} (φ₁ φ₂ : InvCartanForm F₀ N q) :
    (groupCohomology.π (Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ) q).hom
      (groupCohomology.cocyclesMk (cochainOfForm (invSmoothForm (φ₁ + φ₂)))
        (cochainOfForm_invSmoothForm_isCocycle (φ₁ + φ₂))) =
    (groupCohomology.π (Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ) q).hom
      (groupCohomology.cocyclesMk (cochainOfForm (invSmoothForm φ₁))
        (cochainOfForm_invSmoothForm_isCocycle φ₁)) +
    (groupCohomology.π (Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ) q).hom
      (groupCohomology.cocyclesMk (cochainOfForm (invSmoothForm φ₂))
        (cochainOfForm_invSmoothForm_isCocycle φ₂)) := by
  rw [← map_add]
  congr 1
  apply ConcreteCategory.injective_of_mono_of_preservesPullback (groupCohomology.iCocycles _ q)
  let A := Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ
  have h1 := groupCohomology.iCocycles_mk (A := A) (n := q)
    (cochainOfForm (invSmoothForm (φ₁ + φ₂)))
    (cochainOfForm_invSmoothForm_isCocycle (φ₁ + φ₂))
  have h2 := groupCohomology.iCocycles_mk (A := A) (n := q)
    (cochainOfForm (invSmoothForm φ₁))
    (cochainOfForm_invSmoothForm_isCocycle φ₁)
  have h3 := groupCohomology.iCocycles_mk (A := A) (n := q)
    (cochainOfForm (invSmoothForm φ₂))
    (cochainOfForm_invSmoothForm_isCocycle φ₂)
  exact (h1.trans (cochainOfForm_invSmoothForm_add φ₁ φ₂)).trans
    (((groupCohomology.iCocycles A q).hom.map_add _ _).trans
      (congrArg₂ (· + ·) h2 h3)).symm

private theorem borelStableMap_smul {q : ℕ} (c : ℝ) (φ : InvCartanForm F₀ N q) :
    (groupCohomology.π (Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ) q).hom
      (groupCohomology.cocyclesMk (cochainOfForm (invSmoothForm (c • φ)))
        (cochainOfForm_invSmoothForm_isCocycle (c • φ))) =
    c • (groupCohomology.π (Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ) q).hom
      (groupCohomology.cocyclesMk (cochainOfForm (invSmoothForm φ))
        (cochainOfForm_invSmoothForm_isCocycle φ)) := by
  rw [← map_smul]
  congr 1
  apply ConcreteCategory.injective_of_mono_of_preservesPullback (groupCohomology.iCocycles _ q)
  let A := Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ
  have h1 := groupCohomology.iCocycles_mk (A := A) (n := q)
    (cochainOfForm (invSmoothForm (c • φ)))
    (cochainOfForm_invSmoothForm_isCocycle (c • φ))
  have h2 := groupCohomology.iCocycles_mk (A := A) (n := q)
    (cochainOfForm (invSmoothForm φ))
    (cochainOfForm_invSmoothForm_isCocycle φ)
  exact (h1.trans (cochainOfForm_invSmoothForm_smul c φ)).trans
    (((groupCohomology.iCocycles A q).hom.map_smul c _).trans
      (congrArg (c • ·) h2)).symm

variable (F₀ N) in
/-- **Borel's Invariant-Form Homomorphism**
$j_N : \mathrm{Hom}_{K_\infty}(\Lambda^q \mathfrak{p}, \mathbb{R}) \to
H^q(\mathrm{SL}_N(\mathcal{O}_{F_0}); \mathbb{R})$ (`\label{def:br-bscm-borelmap}`). -/
def borelStableMap (q : ℕ) :
    InvCartanForm F₀ N q →ₗ[ℝ]
      groupCohomology (Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ) q where
  toFun φ :=
    (groupCohomology.π (Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ) q).hom
      (groupCohomology.cocyclesMk (cochainOfForm (invSmoothForm φ))
        (cochainOfForm_invSmoothForm_isCocycle φ))
  map_add' := borelStableMap_add
  map_smul' c φ := borelStableMap_smul c φ

/-- Defining cocycle-class evaluation formula for `borelStableMap`
(`\label{def:br-bscm-borelmap}`). -/
theorem borelStableMap_apply {q : ℕ} (φ : InvCartanForm F₀ N q) :
    borelStableMap F₀ N q φ =
      (groupCohomology.π (Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ) q).hom
        (groupCohomology.cocyclesMk (cochainOfForm (invSmoothForm φ))
          (cochainOfForm_invSmoothForm_isCocycle φ)) := by rfl

end ConeSimplicesAndBorelMap

/-! ### 2. Logarithmic-Growth Subcomplex $\Omega^*_{\log}$ and Siegel $L^2$ Integrability -/

section LogarithmicGrowth

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Logarithmic growth gauge $1 + \log(1 + \mathrm{archEnv}(x))$ on `ArchProd F₀ N`
(`\label{def:br-bscm-loggauge}`). -/
def logGauge (x : ArchProd F₀ N) : ℝ :=
  1 + Real.log (1 + archEnv x)

/-- Lower bound `1 ≤ logGauge x` (`\label{lem:br-bscm-loggauge}`). -/
theorem one_le_logGauge (x : ArchProd F₀ N) : 1 ≤ logGauge x :=
  le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (archEnv_nonneg x)))

/-- Inversion symmetry `logGauge x⁻¹ = logGauge x` (`\label{lem:br-bscm-loggauge}`). -/
@[simp]
theorem logGauge_inv (x : ArchProd F₀ N) : logGauge x⁻¹ = logGauge x := by
  simp [logGauge]

/-- Subadditivity `logGauge (x * y) ≤ logGauge x + logGauge y`
(`\label{lem:br-bscm-loggauge}`). -/
theorem logGauge_mul (x y : ArchProd F₀ N) : logGauge (x * y) ≤ logGauge x + logGauge y := by
  have hx : 0 < 1 + archEnv x := by linarith [archEnv_nonneg x]
  have hy : 0 < 1 + archEnv y := by linarith [archEnv_nonneg y]
  have hxy : 0 < 1 + archEnv (x * y) := by linarith [archEnv_nonneg (x * y)]
  have hlog : Real.log (1 + archEnv (x * y)) ≤
      Real.log (1 + archEnv x) + Real.log (1 + archEnv y) := by
    rw [← Real.log_mul hx.ne' hy.ne']
    exact Real.log_le_log hxy (archEnv_mul x y)
  unfold logGauge
  linarith

/-- Polynomial-logarithmic domination by the fourth-moment envelope:
`(logGauge x) ^ m ≤ (1 + (m : ℝ) / 4) ^ m * (1 + archEnv x) ^ 4` for all `m : ℕ`
(`\label{lem:br-bscm-log-fourth}`). -/
theorem logGauge_pow_le_fourth (x : ArchProd F₀ N) (m : ℕ) :
    (logGauge x) ^ m ≤ (1 + (m : ℝ) / 4) ^ m * (1 + archEnv x) ^ 4 := by
  have hu1 : 1 ≤ 1 + archEnv x := le_add_of_nonneg_right (archEnv_nonneg x)
  have hu0 : 0 < 1 + archEnv x := lt_of_lt_of_le zero_lt_one hu1
  rcases m with _ | m
  · simp [one_le_pow₀ hu1]
  · set k : ℕ := m + 1
    have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    set t : ℝ := (4 / (k : ℝ)) * Real.log (1 + archEnv x)
    have hexp_ge : 1 + t ≤ (1 + archEnv x) ^ ((4 : ℝ) / (k : ℝ)) := by
      rw [Real.rpow_def_of_pos hu0, mul_comm (Real.log _)]
      linarith [Real.add_one_le_exp t]
    have hrpow_ge_one : 1 ≤ (1 + archEnv x) ^ ((4 : ℝ) / (k : ℝ)) :=
      Real.one_le_rpow hu1 (by positivity)
    have hbase :
        logGauge x ≤ (1 + (k : ℝ) / 4) * (1 + archEnv x) ^ ((4 : ℝ) / (k : ℝ)) := by
      have hlog_le : Real.log (1 + archEnv x) ≤
          ((k : ℝ) / 4) * (1 + archEnv x) ^ ((4 : ℝ) / (k : ℝ)) := by
        have ht : t ≤ (1 + archEnv x) ^ ((4 : ℝ) / (k : ℝ)) := by linarith
        have := mul_le_mul_of_nonneg_left ht (show 0 ≤ (k : ℝ) / 4 by positivity)
        have hcancel : ((k : ℝ) / 4) * t = Real.log (1 + archEnv x) := by
          simp only [t]
          field_simp [hk.ne']
        rwa [hcancel] at this
      unfold logGauge
      linarith
    have hpow := pow_le_pow_left₀ (le_trans zero_le_one (one_le_logGauge x)) hbase k
    rw [mul_pow, ← Real.rpow_natCast ((1 + archEnv x) ^ _),
      ← Real.rpow_mul hu0.le, div_mul_cancel₀ _ hk.ne',
      show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
    exact hpow

/-- Left-translated frame evaluation of a smooth form at the basepoint `I`
(`\label{def:br-bscm-logcomplex}`). -/
def frameEval {q : ℕ} (η : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q)
    (x : ArchProd F₀ N) : ArchHermSpace F₀ N [⋀^Fin q]→L[ℝ] ℝ :=
  evalAtModel (archConeBasepoint F₀ N)
    (SmoothForm.mpullback (archConeAct x) (contMDiff_archConeAct x) η)

/-- Invariant forms have constant `frameEval` (`\label{lem:br-bscm-logcomplex}`). -/
theorem frameEval_invSmoothForm {q : ℕ} (φ : InvCartanForm F₀ N q) (x : ArchProd F₀ N) :
    frameEval (invSmoothForm φ) x = frameEval (invSmoothForm φ) 1 := by
  simp only [frameEval, mpullback_archConeAct_invSmoothForm]

/-- Pointwise logarithmic growth on every cusp translate `θ⁻¹ • BalSiegel F₀ N c₀ M B`
(`\label{def:br-bscm-logcomplex}`). -/
def HasPointwiseLogGrowth {q : ℕ}
    (η : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q) : Prop :=
  ∀ (θ : ArchProd F₀ N) {c₀ M B : ℝ}, 0 < c₀ → 0 ≤ M → 0 < B →
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ x ∈ θ⁻¹ • BalSiegel F₀ N c₀ M B, ‖frameEval η x‖ ≤ C * (logGauge x) ^ k

private theorem hasPointwiseLogGrowth_zero {q : ℕ} :
    HasPointwiseLogGrowth
      (0 : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q) := by
  intro _ _ _ _ _ _ _
  refine ⟨0, 0, le_rfl, fun x _ ↦ ?_⟩
  have h0 : frameEval (0 : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q) x = 0 :=
    smoothForm_mpullback_zero_at (contMDiff_archConeAct x) (archConeBasepoint F₀ N)
  rw [h0, alt_norm_zero, zero_mul]

private theorem hasPointwiseLogGrowth_add {q : ℕ}
    {η₁ η₂ : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q}
    (h₁ : HasPointwiseLogGrowth η₁) (h₂ : HasPointwiseLogGrowth η₂) :
    HasPointwiseLogGrowth (η₁ + η₂) := by
  intro θ c₀ M B hc₀ hM hB
  obtain ⟨C₁, k₁, hC₁, hb₁⟩ := h₁ θ hc₀ hM hB
  obtain ⟨C₂, k₂, hC₂, hb₂⟩ := h₂ θ hc₀ hM hB
  refine ⟨C₁ + C₂, max k₁ k₂, add_nonneg hC₁ hC₂, fun x hx ↦ ?_⟩
  have hg : 1 ≤ logGauge x := one_le_logGauge x
  have hpow₁ : (logGauge x) ^ k₁ ≤ (logGauge x) ^ max k₁ k₂ :=
    pow_le_pow_right₀ hg (le_max_left k₁ k₂)
  have hpow₂ : (logGauge x) ^ k₂ ≤ (logGauge x) ^ max k₁ k₂ :=
    pow_le_pow_right₀ hg (le_max_right k₁ k₂)
  have hframe : frameEval (η₁ + η₂) x = frameEval η₁ x + frameEval η₂ x :=
    smoothForm_mpullback_add_at (contMDiff_archConeAct x) (archConeBasepoint F₀ N) η₁ η₂
  rw [hframe]
  calc ‖frameEval η₁ x + frameEval η₂ x‖
      ≤ ‖frameEval η₁ x‖ + ‖frameEval η₂ x‖ := alt_norm_add_le _ _
    _ ≤ C₁ * (logGauge x) ^ k₁ + C₂ * (logGauge x) ^ k₂ :=
        add_le_add (hb₁ x hx) (hb₂ x hx)
    _ ≤ C₁ * (logGauge x) ^ max k₁ k₂ + C₂ * (logGauge x) ^ max k₁ k₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hpow₁ hC₁)
          (mul_le_mul_of_nonneg_left hpow₂ hC₂)
    _ = (C₁ + C₂) * (logGauge x) ^ max k₁ k₂ := (add_mul _ _ _).symm

private theorem hasPointwiseLogGrowth_smul {q : ℕ} (c : ℝ)
    {η : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q}
    (h : HasPointwiseLogGrowth η) : HasPointwiseLogGrowth (c • η) := by
  intro θ c₀ M B hc₀ hM hB
  obtain ⟨C, k, hC, hb⟩ := h θ hc₀ hM hB
  refine ⟨‖c‖ * C, k, mul_nonneg (norm_nonneg c) hC, fun x hx ↦ ?_⟩
  have hframe : frameEval (c • η) x = c • frameEval η x :=
    smoothForm_mpullback_smul_at (contMDiff_archConeAct x) (archConeBasepoint F₀ N) c η
  rw [hframe, mul_assoc]
  exact (alt_norm_smul_le c (frameEval η x)).trans
    (mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg c))

private theorem frameEval_wedge_norm_le {p q : ℕ}
    (η₁ : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ p)
    (η₂ : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q)
    (x : ArchProd F₀ N) :
    ‖frameEval (SmoothForm.wedge η₁ η₂) x‖ ≤
      ((p + q).choose p : ℝ) * ‖frameEval η₁ x‖ * ‖frameEval η₂ x‖ :=
  evalAtModel_mpullback_wedge_norm_le (contMDiff_archConeAct x)
    (archConeBasepoint F₀ N) η₁ η₂

private theorem hasPointwiseLogGrowth_of_mul_le {p q r : ℕ}
    {η : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ r}
    {η₁ : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ p}
    {η₂ : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q}
    (K : ℝ) (hK : 0 ≤ K)
    (hle : ∀ x, ‖frameEval η x‖ ≤ K * ‖frameEval η₁ x‖ * ‖frameEval η₂ x‖)
    (h₁ : HasPointwiseLogGrowth η₁) (h₂ : HasPointwiseLogGrowth η₂) :
    HasPointwiseLogGrowth η := by
  intro θ c₀ M B hc₀ hM hB
  obtain ⟨C₁, k₁, hC₁, hb₁⟩ := h₁ θ hc₀ hM hB
  obtain ⟨C₂, k₂, hC₂, hb₂⟩ := h₂ θ hc₀ hM hB
  exact ⟨K * (C₁ * C₂), k₁ + k₂, mul_nonneg hK (mul_nonneg hC₁ hC₂), fun x hx ↦
    real_wedge_bound hK (alt_norm_nonneg _) (alt_norm_nonneg _) (hle x) (hb₁ x hx) (hb₂ x hx)⟩

private theorem hasPointwiseLogGrowth_wedge {p q : ℕ}
    {η₁ : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ p}
    {η₂ : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q}
    (h₁ : HasPointwiseLogGrowth η₁) (h₂ : HasPointwiseLogGrowth η₂) :
    HasPointwiseLogGrowth (SmoothForm.wedge η₁ η₂) :=
  hasPointwiseLogGrowth_of_mul_le ((p + q).choose p : ℝ) (Nat.cast_nonneg _)
    (frameEval_wedge_norm_le η₁ η₂) h₁ h₂

private theorem hasPointwiseLogGrowth_cast {a b : ℕ} (h : a = b)
    {η : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ a}
    (hη : HasPointwiseLogGrowth η) :
    HasPointwiseLogGrowth
      (LinearEquiv.cast (R := ℝ)
        (M := fun q ↦ SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q)
        h η) := by
  subst h
  exact hη

variable (F₀ N) in
/-- **Borel's Logarithmic-Growth Subcomplex** $\Omega^q_{\log}(\Gamma \backslash X_N)$:
$\Gamma$-invariant smooth $q$-forms $\eta$ such that both $\eta$ and $d\eta$ satisfy pointwise
logarithmic growth on every cusp translate of every balanced Siegel domain
(`\label{def:br-bscm-logcomplex}`). -/
def logGrowthForms (q : ℕ) :
    Submodule ℝ (SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q) where
  carrier := { η | η ∈ gammaInvForms F₀ N q ∧ HasPointwiseLogGrowth η ∧
    HasPointwiseLogGrowth (mextDerivₗ 𝓘(ℝ, ArchHermSpace F₀ N) q η) }
  zero_mem' := ⟨zero_mem _, hasPointwiseLogGrowth_zero, by
    rw [map_zero]
    exact hasPointwiseLogGrowth_zero⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, hasPointwiseLogGrowth_add ha.2.1 hb.2.1, by
    rw [map_add]
    exact hasPointwiseLogGrowth_add ha.2.2 hb.2.2⟩
  smul_mem' c _ ha := ⟨Submodule.smul_mem _ c ha.1, hasPointwiseLogGrowth_smul c ha.2.1, by
    rw [map_smul]
    exact hasPointwiseLogGrowth_smul c ha.2.2⟩

variable (F₀ N) in
/-- The exterior derivative maps `logGrowthForms F₀ N q` into `logGrowthForms F₀ N (q + 1)`
(`\label{prop:br-bscm-logcomplex}`). -/
def logGrowthDeriv (q : ℕ) :
    logGrowthForms F₀ N q →ₗ[ℝ] logGrowthForms F₀ N (q + 1) where
  toFun η := ⟨mextDerivₗ 𝓘(ℝ, ArchHermSpace F₀ N) q η.1,
    ⟨fun γ ↦ by rw [← SmoothForm.mextDerivₗ_mpullback, η.2.1 γ],
     η.2.2.2,
     by
       rw [smoothForm_d_comp_d η.1]
       exact hasPointwiseLogGrowth_zero⟩⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Closure of `logGrowthForms` under the exterior wedge product, forming a differential graded
subalgebra (`\label{prop:br-bscm-logcomplex}`). -/
theorem wedge_mem_logGrowthForms {p q : ℕ}
    {η₁ : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ p}
    {η₂ : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q}
    (h₁ : η₁ ∈ logGrowthForms F₀ N p) (h₂ : η₂ ∈ logGrowthForms F₀ N q) :
    SmoothForm.wedge η₁ η₂ ∈ logGrowthForms F₀ N (p + q) := by
  refine ⟨fun γ ↦ smoothForm_mpullback_wedge_eq (contMDiff_archConeAct _) η₁ η₂ (h₁.1 γ) (h₂.1 γ),
    hasPointwiseLogGrowth_wedge h₁.2.1 h₂.2.1, ?_⟩
  rw [SmoothForm.mextDerivₗ_wedge]
  exact hasPointwiseLogGrowth_add
    (hasPointwiseLogGrowth_cast _ (hasPointwiseLogGrowth_wedge h₁.2.2 h₂.2.1))
    (hasPointwiseLogGrowth_smul _
      (hasPointwiseLogGrowth_cast _ (hasPointwiseLogGrowth_wedge h₁.2.1 h₂.2.2)))

/-- Every $G$-invariant form `invSmoothForm φ` is uniformly bounded and lies in
`logGrowthForms F₀ N q` (`\label{prop:br-bscm-logcomplex}`). -/
theorem invSmoothForm_mem_logGrowthForms {q : ℕ} (φ : InvCartanForm F₀ N q) :
    invSmoothForm φ ∈ logGrowthForms F₀ N q := by
  refine ⟨fun γ ↦ mpullback_archConeAct_invSmoothForm (archEmbed F₀ N γ) φ, ?_, ?_⟩
  · intro _ _ _ _ _ _ _
    refine ⟨‖frameEval (invSmoothForm φ) 1‖, 0, alt_norm_nonneg _, fun x _ ↦ ?_⟩
    rw [frameEval_invSmoothForm φ x, pow_zero, mul_one]
  · rw [mextDerivₗ_invSmoothForm_eq_zero]
    exact hasPointwiseLogGrowth_zero

variable (F₀ N) in
/-- Borel's logarithmic-growth cochain complex $\Omega^*_{\log}(\Gamma \backslash X_N)$
(`\label{def:br-bscm-logcomplex}`). -/
def logGrowthComplex :
    CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of (fun q ↦ ModuleCat.of ℝ (logGrowthForms F₀ N q))
    (fun q ↦ ModuleCat.ofHom (logGrowthDeriv F₀ N q))
    (fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun η ↦ Subtype.ext <| smoothForm_d_comp_d η.1)

variable (F₀ N) in
/-- Logarithmic-growth cohomology $H^q(\Omega^*_{\log}(\Gamma \backslash X_N))$
(`\label{def:br-bscm-logcomplex}`). -/
abbrev logGrowthCohomology (q : ℕ) : Type _ :=
  (logGrowthComplex F₀ N).homology q

variable (F₀ N) in
/-- Canonical cochain morphism $\Omega^*_{\log}(\Gamma \backslash X_N) \to C^*(\Gamma; \mathbb{R})$
induced by `cochainOfForm` (`\label{def:br-bscm-logcomplex}`). -/
def logGrowthToInhomogeneousCochains :
    logGrowthComplex F₀ N ⟶
      groupCohomology.inhomogeneousCochains
        (Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ) where
  f q := ModuleCat.ofHom ((cochainOfFormLinear F₀ N q).comp (logGrowthForms F₀ N q).subtype)
  comm' i j hij := by
    rcases hij with rfl
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro η
    change (groupCohomology.inhomogeneousCochains
        (Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ)).d i (i + 1)
        (cochainOfForm η.1) =
      cochainOfForm (((logGrowthComplex F₀ N).d i (i + 1) η).1)
    simp only [logGrowthComplex, groupCohomology.inhomogeneousCochains, CochainComplex.of_d,
      ModuleCat.hom_ofHom, logGrowthDeriv]
    exact (cochainOfForm_mextDeriv η.2.1).symm

variable (F₀ N) in
/-- Canonical map $H^q(\Omega^*_{\log}) \to H^q(\mathrm{SL}_N(\mathcal{O}_{F_0}); \mathbb{R})$
(`\label{def:br-bscm-logcomplex}`). -/
def logGrowthToGroupCohomology (q : ℕ) :
    logGrowthCohomology F₀ N q →ₗ[ℝ]
      groupCohomology (Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ) q :=
  (HomologicalComplex.homologyMap (logGrowthToInhomogeneousCochains F₀ N) q).hom

variable (F₀ N) in
private def invToLogGrowth (q : ℕ) :
    InvCartanForm F₀ N q →ₗ[ℝ] logGrowthForms F₀ N q where
  toFun φ := ⟨invSmoothForm φ, invSmoothForm_mem_logGrowthForms φ⟩
  map_add' φ₁ φ₂ := Subtype.ext (invSmoothForm.map_add φ₁ φ₂)
  map_smul' c φ := Subtype.ext (invSmoothForm.map_smul c φ)

variable (F₀ N) in
private def invToLogGrowthHom (q : ℕ) :
    ModuleCat.of ℝ (InvCartanForm F₀ N q) ⟶ (logGrowthComplex F₀ N).X q :=
  ModuleCat.ofHom (invToLogGrowth F₀ N q)

variable (F₀ N) in
private theorem invToLogGrowth_comp_d (q : ℕ) :
    invToLogGrowthHom F₀ N q ≫ (logGrowthComplex F₀ N).d q (q + 1) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  simp only [ModuleCat.hom_comp, invToLogGrowthHom, ModuleCat.hom_ofHom, logGrowthComplex,
    CochainComplex.of_d, logGrowthDeriv, invToLogGrowth]
  exact mextDerivₗ_invSmoothForm_eq_zero φ

variable (F₀ N) in
/-- Canonical map $\mathrm{Hom}_{K_\infty}(\Lambda^q \mathfrak{p}, \mathbb{R}) \to
H^q(\Omega^*_{\log})$ (`\label{def:br-bscm-logcomplex}`). -/
def borelToLogGrowthCohomology (q : ℕ) :
    InvCartanForm F₀ N q →ₗ[ℝ] logGrowthCohomology F₀ N q :=
  ((logGrowthComplex F₀ N).homologyπ q).hom.comp
    ((logGrowthComplex F₀ N).liftCycles (i := q) (invToLogGrowthHom F₀ N q)
      (q + 1) (by simp) (invToLogGrowth_comp_d F₀ N q)).hom

variable (F₀ N) in
/-- **Factorization of Borel's Map through Logarithmic-Growth Cohomology**
(`\label{thm:br-bscm-factor}`). -/
theorem borelStableMap_eq_comp (q : ℕ) :
    borelStableMap F₀ N q =
      (logGrowthToGroupCohomology F₀ N q).comp (borelToLogGrowthCohomology F₀ N q) := by
  ext φ
  simp only [LinearMap.comp_apply, borelStableMap, borelToLogGrowthCohomology,
    logGrowthToGroupCohomology, LinearMap.coe_mk, AddHom.coe_mk]
  let A := Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ
  let z := ((logGrowthComplex F₀ N).liftCycles (i := q) (invToLogGrowthHom F₀ N q)
    (q + 1) (by simp) (invToLogGrowth_comp_d F₀ N q)).hom φ
  have hnat := congrArg (fun f ↦ f.hom)
    (HomologicalComplex.homologyπ_naturality (logGrowthToInhomogeneousCochains F₀ N) q)
  have hnat_ap := LinearMap.congr_fun hnat z
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat_ap
  change (groupCohomology.π A q).hom _ =
    (HomologicalComplex.homologyMap (logGrowthToInhomogeneousCochains F₀ N) q).hom
      (((logGrowthComplex F₀ N).homologyπ q).hom z)
  rw [hnat_ap]
  change (groupCohomology.π A q).hom _ = (groupCohomology.π A q).hom _
  congr 1
  apply ConcreteCategory.injective_of_mono_of_preservesPullback (groupCohomology.iCocycles A q)
  have hci := congrArg (fun f ↦ f.hom)
    (HomologicalComplex.cyclesMap_i (logGrowthToInhomogeneousCochains F₀ N) q)
  have hci_ap := LinearMap.congr_fun hci z
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hci_ap
  have hmk := groupCohomology.iCocycles_mk (A := A) (n := q)
    (cochainOfForm (invSmoothForm φ))
    (cochainOfForm_invSmoothForm_isCocycle φ)
  rw [hmk]
  change cochainOfForm (invSmoothForm φ) =
    (groupCohomology.iCocycles A q).hom
      ((HomologicalComplex.cyclesMap (logGrowthToInhomogeneousCochains F₀ N) q).hom z)
  rw [show (groupCohomology.iCocycles A q).hom _ = _ from hci_ap]
  have hli := congrArg (fun f ↦ f.hom)
    (HomologicalComplex.liftCycles_i (logGrowthComplex F₀ N) (i := q)
      (invToLogGrowthHom F₀ N q) (q + 1) (by simp) (invToLogGrowth_comp_d F₀ N q))
  have hli_ap := LinearMap.congr_fun hli φ
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hli_ap
  change cochainOfForm (invSmoothForm φ) =
    ((logGrowthToInhomogeneousCochains F₀ N).f q).hom (((logGrowthComplex F₀ N).iCycles q).hom z)
  rw [show ((logGrowthComplex F₀ N).iCycles q).hom z = invToLogGrowth F₀ N q φ from hli_ap]
  rfl

private theorem continuous_finset_sum_aux {α ι : Type} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
      have hfs : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
        funext fun x ↦ Finset.sum_insert ha
      rw [heq]
      exact hfa.add hfs

private theorem continuous_archEnv : Continuous (archEnv (F₀ := F₀) (N := N)) := by
  have hmat {𝕜 : Type} [RCLike 𝕜] :
      Continuous (matNorm : Matrix.SpecialLinearGroup (Fin N) 𝕜 → ℝ) := by
    have heq : (matNorm : Matrix.SpecialLinearGroup (Fin N) 𝕜 → ℝ) =
        fun g ↦ ∑ i : Fin N, ∑ j : Fin N, ‖g.1 i j‖ := funext matNorm_def
    rw [heq]
    exact continuous_finset_sum_aux Finset.univ _ fun i _ ↦
      continuous_finset_sum_aux Finset.univ _ fun j _ ↦
        continuous_norm.comp
          ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
  have hsl {𝕜 : Type} [RCLike 𝕜] :
      Continuous (slEnv : Matrix.SpecialLinearGroup (Fin N) 𝕜 → ℝ) := by
    have heq : (slEnv : Matrix.SpecialLinearGroup (Fin N) 𝕜 → ℝ) =
        fun g ↦ matNorm g * matNorm g⁻¹ := funext slEnv_def
    rw [heq]
    exact hmat.mul (hmat.comp continuous_inv)
  exact (continuous_finset_sum_aux Finset.univ _ fun w _ ↦
      hsl.comp ((continuous_apply w).comp continuous_fst)).add
    (continuous_finset_sum_aux Finset.univ _ fun w _ ↦
      hsl.comp ((continuous_apply w).comp continuous_snd))

/-- **Universal $L^2$ Integrability on Cusp Siegel Translates (`12 ≤ N`)**: every smooth form of
pointwise logarithmic growth has finite squared-norm Haar integral on every left cusp translate
`θ⁻¹ • BalSiegel F₀ N c₀ M B` (`\label{thm:br-bscm-siegel-l2}`). -/
theorem lintegral_sq_frameEval_lt_top_of_logGrowth {q : ℕ} (hN : 12 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    {η : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q}
    (hη : HasPointwiseLogGrowth η) (θ : ArchProd F₀ N)
    {c₀ M B : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hB : 0 < B) :
    (∫⁻ x in θ⁻¹ • BalSiegel F₀ N c₀ M B,
      ENNReal.ofReal (‖frameEval η x‖ ^ 2) ∂μ) < ⊤ := by
  obtain ⟨C, k, _, hbound⟩ := hη θ hc₀ hM hB
  let K : ℝ := C ^ 2 * (1 + ((2 * k : ℕ) : ℝ) / 4) ^ (2 * k)
  have hK_nn : 0 ≤ K := by positivity
  have hmeas : Measurable (fun x : ArchProd F₀ N ↦ ENNReal.ofReal K * fourthArch x) :=
    ((ENNReal.continuous_ofReal.comp
      ((continuous_const.add continuous_archEnv).pow 4)).measurable).const_mul (ENNReal.ofReal K)
  calc ∫⁻ x in θ⁻¹ • BalSiegel F₀ N c₀ M B,
        ENNReal.ofReal (‖frameEval η x‖ ^ 2) ∂μ
      ≤ ∫⁻ x in θ⁻¹ • BalSiegel F₀ N c₀ M B,
          ENNReal.ofReal K * fourthArch x ∂μ := by
        refine setLIntegral_mono hmeas fun x hx ↦ ?_
        have h1 : ‖frameEval η x‖ ^ 2 ≤ (C * (logGauge x) ^ k) ^ 2 :=
          pow_le_pow_left₀ (alt_norm_nonneg _) (hbound x hx) 2
        have h2 : (C * (logGauge x) ^ k) ^ 2 = C ^ 2 * (logGauge x) ^ (2 * k) := by
          rw [mul_pow, ← pow_mul, mul_comm k 2]
        have h3 := logGauge_pow_le_fourth x (2 * k)
        have h4 : ‖frameEval η x‖ ^ 2 ≤ K * (1 + archEnv x) ^ 4 := by
          calc ‖frameEval η x‖ ^ 2
              ≤ C ^ 2 * (logGauge x) ^ (2 * k) := h2 ▸ h1
            _ ≤ C ^ 2 * ((1 + ((2 * k : ℕ) : ℝ) / 4) ^ (2 * k) * (1 + archEnv x) ^ 4) :=
                mul_le_mul_of_nonneg_left h3 (sq_nonneg C)
            _ = K * (1 + archEnv x) ^ 4 := by ring
        rw [fourthArch_apply, ← ENNReal.ofReal_mul hK_nn]
        exact ENNReal.ofReal_le_ofReal h4
    _ = ENNReal.ofReal K * ∫⁻ x in θ⁻¹ • BalSiegel F₀ N c₀ M B, fourthArch x ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (moment_shift_siegel F₀ hN μ θ hc₀ hM)

/-- Both $\eta$ and $d\eta$ for every $\eta \in \Omega^q_{\log}$ are $L^2$-integrable over any
finite union of Siegel cusp translates at rank `12 ≤ N` (`\label{cor:br-bscm-siegel-l2}`). -/
theorem lintegral_sq_frameEval_biUnion_lt_top_of_mem_logGrowthForms {q : ℕ} (hN : 12 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    {η : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q}
    (hη : η ∈ logGrowthForms F₀ N q) (s : Finset (ArchProd F₀ N))
    {c₀ M B : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hB : 0 < B) :
    (∫⁻ x in ⋃ θ ∈ s, θ⁻¹ • BalSiegel F₀ N c₀ M B,
      ENNReal.ofReal (‖frameEval η x‖ ^ 2) ∂μ) < ⊤ ∧
    (∫⁻ x in ⋃ θ ∈ s, θ⁻¹ • BalSiegel F₀ N c₀ M B,
      ENNReal.ofReal
        (‖frameEval (mextDerivₗ 𝓘(ℝ, ArchHermSpace F₀ N) q η) x‖ ^ 2) ∂μ)
      < ⊤ := by
  have hfin {r : ℕ} {φ : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ r}
      (hφ : HasPointwiseLogGrowth φ) :
      (∫⁻ x in ⋃ θ ∈ s, θ⁻¹ • BalSiegel F₀ N c₀ M B,
        ENNReal.ofReal (‖frameEval φ x‖ ^ 2) ∂μ) < ⊤ := by
    calc ∫⁻ x in ⋃ θ ∈ s, θ⁻¹ • BalSiegel F₀ N c₀ M B,
          ENNReal.ofReal (‖frameEval φ x‖ ^ 2) ∂μ
        ≤ ∑ θ ∈ s, ∫⁻ x in θ⁻¹ • BalSiegel F₀ N c₀ M B,
            ENNReal.ofReal (‖frameEval φ x‖ ^ 2) ∂μ := lintegral_biUnion_finset_le μ s _ _
      _ < ⊤ := ENNReal.sum_lt_top.2 fun θ _ ↦
            lintegral_sq_frameEval_lt_top_of_logGrowth hN μ hφ θ hc₀ hM hB
  exact ⟨hfin hη.2.1, hfin hη.2.2⟩

/-- Explicit finite $L^2$ norm of every $G$-invariant form `invSmoothForm φ` on any cusp Siegel
translate at rank `12 ≤ N` (`\label{cor:br-bscm-siegel-l2}`). -/
theorem lintegral_sq_frameEval_invSmoothForm_lt_top {q : ℕ} (hN : 12 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (φ : InvCartanForm F₀ N q) (θ : ArchProd F₀ N)
    {c₀ M B : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hB : 0 < B) :
    (∫⁻ x in θ⁻¹ • BalSiegel F₀ N c₀ M B,
      ENNReal.ofReal (‖frameEval (invSmoothForm φ) x‖ ^ 2) ∂μ) < ⊤ :=
  lintegral_sq_frameEval_lt_top_of_logGrowth hN μ (invSmoothForm_mem_logGrowthForms φ).2.1 θ
    hc₀ hM hB

end LogarithmicGrowth

/-! ### 3. Nonvanishing, Ground Witness over `ℚ` at Rank `12`, and Sharpness -/

section GroundAndSharpness

open PaperLib.NumberTheory.Iwasawa.BorelRegulator.SymmetricTraceForms

private theorem cochainOfForm_zero_invSmoothForm_eq (F₀ : Type) [Field F₀] [NumberField F₀]
    (N : ℕ) (φ : InvCartanForm F₀ N 0) :
    cochainOfForm (invSmoothForm φ) Fin.elim0 = φ.1 0 := by
  have h0 : coneSimplex (fun i : Fin 1 ↦
      archConeAct (archEmbed F₀ N (barPrefix Fin.elim0 i))
        (archConeBasepoint F₀ N)) =
      (SmoothSimplex.equiv₀ 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N)).symm
        (archConeBasepoint F₀ N) := by
    ext x : 1
    apply Subtype.ext
    rw [coe_coneSimplex_apply, SmoothSimplex.toContinuousMap_equiv₀_symm_apply]
    simp [barPrefix, archConeAct_one]
  have hint : cochainOfForm (invSmoothForm φ) Fin.elim0 =
      (invSmoothForm φ).1 (archConeBasepoint F₀ N) 0 := by
    unfold cochainOfForm
    rw [h0]
    exact smoothSimplex_integral_equiv₀_symm (invSmoothForm φ) (archConeBasepoint F₀ N)
  have hbase : (invSmoothForm φ).1 (archConeBasepoint F₀ N) 0 = φ.1 0 :=
    (smoothForm_zero_apply_eq (invSmoothForm φ) (archConeBasepoint F₀ N) 0
      (fun i ↦ archCartanIncl F₀ N ((0 : Fin 0 → _) i))).trans
      (invSmoothForm_apply_basepoint φ 0)
  exact hint.trans hbase

/-- Injectivity of `borelStableMap F₀ N 0` in degree `0` for every number field `F₀` and rank
`N` (`\label{prop:br-bscm-ground}`). -/
theorem borelStableMap_zero_injective (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    Function.Injective (borelStableMap F₀ N 0) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  have hval : cochainOfForm (invSmoothForm φ) Fin.elim0 = 0 := by
    let A := Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ
    have hcy : groupCohomology.cocyclesMk (A := A) (n := 0) (cochainOfForm (invSmoothForm φ))
        (cochainOfForm_invSmoothForm_isCocycle φ) = 0 := by
      have h0 : (CochainComplex.isoHomologyπ₀ (groupCohomology.inhomogeneousCochains A)).hom
          (groupCohomology.cocyclesMk (A := A) (n := 0) (cochainOfForm (invSmoothForm φ))
            (cochainOfForm_invSmoothForm_isCocycle φ)) = 0 := hφ
      have hinj : Function.Injective
          (CochainComplex.isoHomologyπ₀ (groupCohomology.inhomogeneousCochains A)).hom :=
        (ModuleCat.mono_iff_injective _).1 inferInstance
      exact hinj (h0.trans (map_zero _).symm)
    have heq := congrArg (fun z ↦ groupCohomology.iCocycles A 0 z Fin.elim0) hcy
    rw [groupCohomology.iCocycles_mk, map_zero] at heq
    exact heq
  have hconst : φ.1 0 = 0 := (cochainOfForm_zero_invSmoothForm_eq F₀ N φ).symm.trans hval
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  rw [Subsingleton.elim v 0, hconst]
  rfl

/-- Nontriviality of `InvCartanForm F₀ N 5` whenever `F₀` has a real place and `3 ≤ N`,
realized by lifting `alternatingTraceForm ℝ N 5` and evaluating on `sl3SymmBasis`
(`\label{prop:br-bscm-ground}`). -/
theorem invCartanForm_five_nontrivial {F₀ : Type} [Field F₀]
    (w₀ : RealPlace F₀) {N : ℕ} (hN : 3 ≤ N) :
    Nontrivial (InvCartanForm F₀ N 5) := by
  let proj : ArchCartanSpace F₀ N →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    { toFun := fun X ↦ (X.1 w₀).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let φ : InvCartanForm F₀ N 5 :=
    ⟨(alternatingTraceForm ℝ N 5).compLinearMap proj, (mem_invCartanForm _).2 fun k v ↦ by
      set U : Matrix (Fin N) (Fin N) ℝ := (k.1.1 w₀).1
      have hU : U ∈ Matrix.unitaryGroup (Fin N) ℝ :=
        ((mem_archCompactSubgroup k.1).1 k.2).1 w₀
      have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU
      have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
      let uGL : GL (Fin N) ℝ := ⟨U, Uᴴ, hUU, hU'U⟩
      have hconj := alternatingTraceForm_conj_units ℝ N 5 uGL (fun i ↦ proj (v i))
      rw [AlternatingMap.compLinearMap_apply, AlternatingMap.compLinearMap_apply, ← hconj]
      exact congrArg (alternatingTraceForm ℝ N 5) <| funext fun i ↦ by
        change ((archCartanAct k (v i)).1 w₀).1 = U * ((v i).1 w₀).1 * Uᴴ
        exact archCartanAct_fst_val k (v i) w₀⟩
  obtain ⟨X, hX, hne⟩ :=
    exists_traceless_symm_alternatingTraceForm_five_ne_zero_of_le hN
  classical
  let V : Fin 5 → ArchCartanSpace F₀ N := fun i ↦
    (fun w ↦
      if w = w₀ then ⟨X i, (mem_tracelessHerm (X i)).2
        ⟨Matrix.isHermitian_iff_isSelfAdjoint.1 (hX i).1, (hX i).2⟩⟩ else 0,
     fun _ ↦ 0)
  have hV : (fun i : Fin 5 ↦ proj (V i)) = X := funext fun i ↦ by simp [proj, V]
  refine ⟨⟨φ, 0, fun h0 ↦ hne ?_⟩⟩
  have hφV : φ.1 V = alternatingTraceForm ℝ N 5 X := by
    have h1 : φ.1 V = ((alternatingTraceForm ℝ N 5).compLinearMap proj) V := rfl
    rw [h1, AlternatingMap.compLinearMap_apply]
    exact congrArg (alternatingTraceForm ℝ N 5) hV
  have hv : φ.1 V = 0 := congrArg (fun α : InvCartanForm F₀ N 5 ↦ α.1 V) h0
  exact hφV.symm.trans hv

/-- **Ground Witness over `ℚ` at Rank `12`**: verifies nontriviality of `InvCartanForm ℚ 12 5`,
injectivity of `borelStableMap ℚ 12 0`, basepoint Siegel membership
`1 ∈ BalSiegel ℚ 12 1 0 1`, and `L^2` finiteness of every invariant form on
`BalSiegel ℚ 12 1 0 1` (`\label{thm:br-bscm-ground}`). -/
theorem ground_borel_stable_cohomology :
    Nontrivial (InvCartanForm ℚ 12 5) ∧
      Function.Injective (borelStableMap ℚ 12 0) ∧
      (1 : ArchProd ℚ 12) ∈ BalSiegel ℚ 12 1 0 1 ∧
      1 ≤ logGauge (1 : ArchProd ℚ 12) ∧
      (∀ [MeasurableSpace (ArchProd ℚ 12)] [BorelSpace (ArchProd ℚ 12)]
        (μ : Measure (ArchProd ℚ 12)) [μ.IsHaarMeasure] (q : ℕ) (φ : InvCartanForm ℚ 12 q),
        (∫⁻ x in BalSiegel ℚ 12 1 0 1,
          ENNReal.ofReal (‖frameEval (invSmoothForm φ) x‖ ^ 2) ∂μ) < ⊤) := by
  have hw₀ : Nonempty (RealPlace ℚ) := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace ℚ))
    refine ⟨⟨w, ?_⟩⟩
    rw [InfinitePlace.isReal_iff]
    exact Subsingleton.elim _ _
  obtain ⟨w₀⟩ := hw₀
  refine ⟨invCartanForm_five_nontrivial w₀ (by omega), borelStableMap_zero_injective ℚ 12,
    one_mem_balSiegel ℚ 12, one_le_logGauge 1, fun μ _ q φ ↦ ?_⟩
  have h1 := lintegral_sq_frameEval_invSmoothForm_lt_top (F₀ := ℚ) (N := 12) (by omega) μ φ 1
    one_pos le_rfl one_pos
  simpa using h1

/-- **Non-$L^2$ Sharpness Counterexample** exported alongside the Borel map: on infinite-volume
`ℝ`, the nonzero closed $1$-form `dx` is exact, proving that finite-volume / $L^2$ integrability
is indispensable (`\label{prop:br-bscm-sharpness}`). -/
theorem sharpness_nonL2_exact_realLine :
    SmoothForm.realLineCoordForm ≠ 0 ∧
      mextDerivₗ 𝓘(ℝ, ℝ) 1 SmoothForm.realLineCoordForm = 0 ∧
      SmoothForm.realLineCoordForm ∈ exactForms 𝓘(ℝ, ℝ) ℝ 1 ∧
      (∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂volume) = ⊤ :=
  sharpness_nonL2_harmonic_exact_realLine

end GroundAndSharpness

end PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology

end
