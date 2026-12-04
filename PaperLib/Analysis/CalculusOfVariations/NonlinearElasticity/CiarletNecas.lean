/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.NonlinearElasticity.SupercriticalArea
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Topology.Algebra.Module.WeakSpace

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Holder.Inclusion
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Compact Morrey Extension, Boundary Nullity, and Ciarlet–Nečas Global Injectivity

Under standard Lean axioms, this module develops the boundary regularity, compact Morrey
extension, boundary image nullity, upper semicontinuity of compact image volume, Ciarlet–Nečas
global almost-everywhere injectivity theorem, weak sequential stability of the Ciarlet–Nečas
condition, and nonlinear/double-cover witnesses for supercritical Sobolev deformations
$y \in W^{1,p}(\Omega; \mathbb{R}^n)$ ($n \ge 1$, $n < p < \infty$) on bounded convex open domains
$\Omega \subset \mathbb{R}^n$.

## Main declarations

* `PaperLib.NonlinearElasticity.existsUnique_isCompactOperator_toBoundedContinuousFunction`:
  unique compact continuous linear boundary-extension operator
  `T : W^{1,p}(Ω; ℝ^n) →L[ℝ] (closure Ω →ᵇ ℝ^n)` on bounded open convex domains, agreeing
  everywhere on $\Omega$ with `preciseRep`, converting weak convergence in
  $W^{1,p}(\Omega; \mathbb{R}^n)$ to uniform convergence on $\overline{\Omega}$, and mapping
  $\partial\Omega$ to a Lebesgue-null set so that
  `volume (Set.range (T y)) = volume (preciseRep y '' Ω)`.
* `PaperLib.MeasureTheory.limsup_volume_range_le_of_tendsto`:
  upper semicontinuity $\limsup_{k \to \infty} \mathrm{vol}(f_k(K)) \le \mathrm{vol}(f(K))$ for
  sequences $f_k \to f$ in $(K \to_b \mathbb{R}^m)$ on a compact space $K$.
* `PaperLib.NonlinearElasticity.integrableOn_det_jacobianMatrix`,
  `PaperLib.NonlinearElasticity.ciarletNecas_ae_injective`,
  `PaperLib.NonlinearElasticity.ciarletNecas_le_of_tendsto_weak`:
  integrability of $\det \nabla y \in L^1(\Omega)$ on bounded domains for $p \ge n$, the
  Ciarlet–Nečas global almost-everywhere injectivity theorem (energy-volume equality, a.e.
  singleton fibers in $\overline{\Omega}$, and injectivity on a full-measure measurable subset
  $S \subseteq \overline{\Omega}$), and sequential stability of
  $\int_\Omega \det \nabla y \le \mathrm{vol}((Ty)(\overline{\Omega}))$ under weak $W^{1,p}$ and
  weak $L^1$ determinant convergence.
* `PaperLib.NonlinearElasticity.nonlinearCubeShearMap`,
  `PaperLib.NonlinearElasticity.polarDoubleCoverMap`:
  nonlinear orientation-preserving diffeomorphism witness on $(0, 1)^n$ and planar polar
  double-cover witness on $(1, 2) \times (0, 3\pi)$ showing Ciarlet–Nečas sharpness.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Gradient InnerProductSpace NNReal
  RealInnerProductSpace Topology
open PaperLib _root_.TauCeti _root_.TauCeti.MeasureTheory

namespace PaperLib.NonlinearElasticity

/-! ### 1. Compact Morrey Boundary-Extension Operator and Boundary Nullity on Convex Domains -/

section ConvexCompactMorrey

private def euclideanSingleL {n : ℕ} (i : Fin n) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ ℝ) i)

private lemma euclideanSingleL_apply {n : ℕ} (i : Fin n) (a : ℝ) (j : Fin n) :
    euclideanSingleL i a j = if j = i then a else 0 := by
  change (Pi.single i a : Fin n → ℝ) j = _
  exact Pi.single_apply i a j

private lemma norm_euclideanSingleL {n : ℕ} (i : Fin n) (a : ℝ) :
    ‖euclideanSingleL i a‖ = ‖a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    Finset.sum_eq_single i]
  · simp [euclideanSingleL_apply]
  · intro j _ hj; simp [euclideanSingleL_apply, hj]
  · intro h; exact absurd (Finset.mem_univ i) h

private def singleCoordBCF {X : Type*} [TopologicalSpace X] {n : ℕ} (i : Fin n) :
    (X →ᵇ ℝ) →L[ℝ] (X →ᵇ EuclideanSpace ℝ (Fin n)) :=
  LinearMap.mkContinuous
    { toFun f := ⟨⟨fun x ↦ euclideanSingleL i (f x),
        (euclideanSingleL i).continuous.comp f.continuous⟩,
        ⟨2 * ‖f‖, fun x z ↦ by
          rw [dist_eq_norm, ← map_sub, norm_euclideanSingleL, ← dist_eq_norm]
          exact f.dist_le_two_norm x z⟩⟩
      map_add' f g := by ext x j; simp [← map_add]
      map_smul' c f := by ext x j; simp [← map_smul] }
    1 fun f ↦ by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun x ↦ ?_
      change ‖euclideanSingleL i (f x)‖ ≤ ‖f‖
      rw [norm_euclideanSingleL]
      exact f.norm_coe_le_norm x

private lemma singleCoordBCF_apply {X : Type*} [TopologicalSpace X] {n : ℕ} (i : Fin n)
    (f : X →ᵇ ℝ) (x : X) (j : Fin n) :
    singleCoordBCF i f x j = if j = i then f x else 0 :=
  euclideanSingleL_apply i (f x) j

attribute [irreducible] singleCoordBCF

private lemma scalar_ext_convex {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ E : W1p volume Ω p →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) p,
      ∀ u, W1p.restrictL le_top (E u) = u := by
  let e := PDE.euclideanSplitEquiv hn
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :=
    ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin n))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hb' : IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) :=
    e.lipschitzWith.isBounded_image hbdd
  obtain ⟨L, hLip'⟩ :=
    hconv.exists_isLipschitzDomainWith_image_of_isBounded Ω.isOpen hbdd e.toAffineIsometryEquiv
  have hLip'' :
      (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))).IsLipschitzDomainWith L :=
    hLip'
  have hΩ'_pre : (Ω' : Set _) = e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    ext z; exact ⟨fun ⟨x, hx, hzx⟩ ↦ by simpa [← hzx] using hx,
      fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩
  have hΩ_pre : (Ω : Set (EuclideanSpace ℝ (Fin n))) = e ⁻¹' (Ω' : Set _) :=
    (preimage_image_eq _ e.injective).symm
  have hmp : MeasurePreserving e (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (volume.restrict (Ω' : Set _)) := by
    have hres := e.measurePreserving.restrict_preimage_emb e.toHomeomorph.measurableEmbedding
      (Ω' : Set _)
    rwa [← hΩ_pre] at hres
  let pushΩ : W1p volume Ω p →L[ℝ] W1p volume Ω' p :=
    W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv.symm hΩ'_pre
  obtain ⟨E₀, hE₀⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := p) hLip'' hb'
  have htop_pre : ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) =
      e.toAffineIsometryEquiv ⁻¹'
        ((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) : Set _) := by simp
  let pullTop : W1p volume (⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) p →L[ℝ]
      W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) p :=
    W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv htop_pre
  refine ⟨pullTop.comp (E₀.comp pushΩ), fun u ↦ W1p.ext_value (Lp.ext ?_)⟩
  have hE₀u : W1p.restrictL (le_top : Ω' ≤ ⊤) (E₀ (pushΩ u)) = pushΩ u :=
    congrArg (· (pushΩ u)) hE₀.1
  have hpull_Ω : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value (pullTop (E₀ (pushΩ u))) x = W1p.value (E₀ (pushΩ u)) (e x) :=
    ae_restrict_of_ae_restrict_of_subset (subset_univ _)
      (W1p.value_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv htop_pre (E₀ (pushΩ u)))
  have hae_model : ∀ᵐ z ∂volume.restrict (Ω' : Set _),
      W1p.value (E₀ (pushΩ u)) z = W1p.value u (e.symm z) := by
    filter_upwards [W1p.value_restrictL_ae (le_top : Ω' ≤ ⊤) (E₀ (pushΩ u)),
      hE₀u ▸ W1p.value_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv.symm hΩ'_pre u]
      with z hz1 hz2
    exact hz1.symm.trans hz2
  filter_upwards [W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (pullTop (E₀ (pushΩ u))),
    hpull_Ω, hmp.quasiMeasurePreserving.ae hae_model] with x hx1 hx2 hx3
  exact hx1.trans (hx2.trans (by simpa [e] using hx3))

private noncomputable def bcfCompCLM {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) : (Y →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.compContinuous g
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1 fun f ↦ by rw [one_mul]; exact BoundedContinuousFunction.norm_compContinuous_le f g

@[simp]
private lemma bcfCompCLM_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (f : Y →ᵇ ℝ) (x : X) :
    bcfCompCLM g f x = f (g x) :=
  rfl

private lemma scalar_compact_morrey_convex {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤) :
    ∃ K : W1p volume Ω p →L[ℝ] (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ ℝ),
      IsCompactOperator K ∧
        ∀ u : W1p volume Ω p, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
          K u ⟨x, subset_closure hx⟩ = W1p.value u x := by
  revert hp1
  cases p with
  | top => exact absurd rfl hptop
  | coe pnn =>
    intro hp1
    have : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      isCompact_iff_compactSpace.1 hbdd.isCompact_closure
    let e := PDE.euclideanSplitEquiv hn
    let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :=
      ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin n))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
    have hb' : IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) :=
      e.lipschitzWith.isBounded_image hbdd
    have : CompactSpace (closure (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))))) :=
      isCompact_iff_compactSpace.1 hb'.isCompact_closure
    obtain ⟨L, hLip'⟩ :=
      hconv.exists_isLipschitzDomainWith_image_of_isBounded Ω.isOpen hbdd e.toAffineIsometryEquiv
    have hLip'' :
        (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))).IsLipschitzDomainWith L :=
      hLip'
    have hΩ'_pre : (Ω' : Set _) = e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
      ext z; exact ⟨fun ⟨x, hx, hzx⟩ ↦ by simpa [← hzx] using hx,
        fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩
    have hΩ_pre : (Ω : Set (EuclideanSpace ℝ (Fin n))) = e ⁻¹' (Ω' : Set _) :=
      (preimage_image_eq _ e.injective).symm
    have hmp : MeasurePreserving e (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (volume.restrict (Ω' : Set _)) := by
      have hres := e.measurePreserving.restrict_preimage_emb e.toHomeomorph.measurableEmbedding
        (Ω' : Set _)
      rwa [← hΩ_pre] at hres
    let pushΩ : W1p volume Ω (pnn : ℝ≥0∞) →L[ℝ] W1p volume Ω' (pnn : ℝ≥0∞) :=
      W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv.symm hΩ'_pre
    have hrank : finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) = n := by
      rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace, Fintype.card_fin]
    have hpnn : (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) < pnn := by
      rw [hrank]; exact_mod_cast hp
    have hpos_exp : (0 : ℝ≥0) <
        1 - (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) / pnn := by
      rw [tsub_pos_iff_lt, div_lt_one (zero_le.trans_lt hpnn)]; exact hpnn
    obtain ⟨K₀, hK₀_cpt, hK₀_ae⟩ :=
      W1p.exists_isCompactOperator_holder_of_isLipschitzDomainWith hpnn hLip'' hb' (β := 0) hpos_exp
    let S' := closure (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))))
    have he_cl : ∀ x : closure (Ω : Set (EuclideanSpace ℝ (Fin n))), e x.1 ∈ S' := fun x ↦
      image_closure_subset_closure_image e.continuous (mem_image_of_mem e x.2)
    let eCl : C(closure (Ω : Set (EuclideanSpace ℝ (Fin n))), S') :=
      ⟨fun x ↦ ⟨e x.1, he_cl x⟩, (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let pullBCF := bcfCompCLM eCl
    let toBCF : HolderSpace (0 : ℝ≥0) S' ℝ →L[ℝ] (S' →ᵇ ℝ) :=
      HolderSpace.toBoundedContinuousFunctionCLM
    let K : W1p volume Ω (pnn : ℝ≥0∞) →L[ℝ] (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ ℝ) :=
      (pullBCF.comp toBCF).comp (K₀.comp pushΩ)
    have hK_cpt : IsCompactOperator K :=
      (hK₀_cpt.comp_clm pushΩ).clm_comp (pullBCF.comp toBCF)
    have hK_ae : ∀ u : W1p volume Ω (pnn : ℝ≥0∞), ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
        K u ⟨x, subset_closure hx⟩ = W1p.value u x := fun u ↦ by
      have h1 := e.measurePreserving.quasiMeasurePreserving.ae (hK₀_ae (pushΩ u))
      have hv := (ae_restrict_iff' Ω.isOpen.measurableSet).1 (hmp.quasiMeasurePreserving.ae
        (W1p.value_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv.symm hΩ'_pre u))
      filter_upwards [h1, hv] with x hx1 hx2 hxΩ
      have hexΩ' : e x ∈ Ω' := ⟨x, hxΩ, rfl⟩
      have hK_app : K u ⟨x, subset_closure hxΩ⟩ =
          K₀ (pushΩ u) ⟨e x, subset_closure hexΩ'⟩ := by
        simp only [K, pullBCF, bcfCompCLM_apply, toBCF, ContinuousLinearMap.comp_apply,
          eCl, ContinuousMap.coe_mk, HolderSpace.toBoundedContinuousFunctionCLM_apply,
          HolderSpace.toBoundedContinuousFunction_apply]
      rw [hK_app, hx1 hexΩ']
      exact (hx2 hxΩ).trans (congrArg (W1p.value u) (e.toAffineIsometryEquiv.symm_apply_apply x))
    exact ⟨K, hK_cpt, hK_ae⟩

private lemma clm_bcf_add_apply {E X : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {n : ℕ}
    (F₁ F₂ : E →L[ℝ] (X →ᵇ EuclideanSpace ℝ (Fin n))) (y : E) (z : X) (j : Fin n) :
    ((F₁ + F₂) y z) j = (F₁ y z) j + (F₂ y z) j :=
  rfl

private noncomputable def vecMorreyOp {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (K : W1p volume Ω p →L[ℝ] (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ ℝ)) :
    W1pVec volume Ω p n →L[ℝ]
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ EuclideanSpace ℝ (Fin n)) :=
  ∑ i : Fin n, (singleCoordBCF i).comp (K.comp (PiLp.proj 2 (fun _ : Fin n ↦ W1p volume Ω p) i))

private lemma vecMorreyOp_coord {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (K : W1p volume Ω p →L[ℝ] (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ ℝ))
    (y : W1pVec volume Ω p n)
    (z : closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) (j : Fin n) :
    vecMorreyOp K y z j = K (y j) z := by
  let projW (i : Fin n) : W1pVec volume Ω p n →L[ℝ] W1p volume Ω p :=
    PiLp.proj 2 (fun _ : Fin n ↦ W1p volume Ω p) i
  have hterm : ∀ i : Fin n,
      (((singleCoordBCF i).comp (K.comp (projW i))) y z) j =
        if j = i then K (y i) z else 0 := fun i ↦
    singleCoordBCF_apply i (K (y i)) z j
  have hsum : ∀ s : Finset (Fin n),
      ((∑ i ∈ s, (singleCoordBCF i).comp (K.comp (projW i))) y z) j =
        ∑ i ∈ s, if j = i then K (y i) z else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (clm_bcf_add_apply _ _ y z j).trans (congrArg₂ (· + ·) (hterm a) ih)
  simpa [vecMorreyOp, projW] using hsum Finset.univ

private lemma vecMorreyOp_isCompactOperator {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (K : W1p volume Ω p →L[ℝ] (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ ℝ))
    (hK_cpt : IsCompactOperator K) :
    IsCompactOperator (vecMorreyOp K) := by
  let F (i : Fin n) : W1pVec volume Ω p n →L[ℝ]
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ EuclideanSpace ℝ (Fin n)) :=
    (singleCoordBCF i).comp (K.comp (PiLp.proj 2 (fun _ : Fin n ↦ W1p volume Ω p) i))
  have hsum_cpt : ∀ s : Finset (Fin n), IsCompactOperator ⇑(∑ i ∈ s, F i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isCompactOperator_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ((hK_cpt.comp_clm _).clm_comp (singleCoordBCF a)).add ih
  exact hsum_cpt Finset.univ

attribute [irreducible] vecMorreyOp

private lemma vecMorreyOp_bdy {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤)
    (E : W1p volume Ω p →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) p)
    (hE : ∀ u, W1p.restrictL le_top (E u) = u)
    (T : W1pVec volume Ω p n →L[ℝ]
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ EuclideanSpace ℝ (Fin n)))
    (hT_ae : ∀ y : W1pVec volume Ω p n, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      T y ⟨x, subset_closure hx⟩ = W1pVec.value y x)
    (hT_prec : ∀ y : W1pVec volume Ω p n, ∀ x (hx : x ∈ Ω),
      T y ⟨x, subset_closure hx⟩ = preciseRep y x)
    (y : W1pVec volume Ω p n) :
    volume ((fun z : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ↦ T y z) ''
      {z | (z : EuclideanSpace ℝ (Fin n)) ∈
        frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))}) = 0 ∧
    volume (Set.range (T y) \
      (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n))))) = 0 ∧
    volume (Set.range (T y)) =
      volume (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hp_dim : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞) < p := by
    simpa [finrank_euclideanSpace] using hp
  let Ey : W1pVec volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) p n :=
    WithLp.toLp 2 fun i ↦ E (y i)
  have hEy_cont : Continuous (preciseRep Ey) :=
    continuousOn_univ.1 (continuousOn_preciseRep hp_dim Ey)
  have hEy_ae : ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      preciseRep Ey x = T y ⟨x, subset_closure hx⟩ := by
    have h1 : ∀ i : Fin n,
        W1p.value (E (y i)) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
          W1p.value (y i) := fun i ↦ by
      simpa [hE (y i)] using (W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (E (y i))).symm
    have h3 : W1pVec.value Ey =ᵐ[volume] preciseRep Ey := by
      simpa using value_ae_eq_preciseRep Ey
    have h4 : ∀ᵐ x ∂volume, ∀ i : Fin n, W1pVec.value Ey x i = W1p.value (E (y i)) x := by
      simpa using W1pVec.value_apply_ae Ey
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 (ae_all_iff.2 h1),
      h3, h4,
      (ae_restrict_iff' Ω.isOpen.measurableSet).1 (W1pVec.value_apply_ae y),
      hT_ae y] with x hx2 hx3 hx4 hx5 hxT hxΩ
    rw [← hx3, hxT hxΩ]; ext i; rw [hx4 i, hx2 hxΩ i, ← hx5 hxΩ i]
  have hEy_cl : ∀ z : closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
      T y z = preciseRep Ey z.1 :=
    congrFun <| Ω.isOpen.ext_closure_of_ae_eq (μ := volume) (T y).continuous
      (hEy_cont.comp continuous_subtype_val) (hEy_ae.mono fun _ hx hxΩ ↦ (hx hxΩ).symm)
  have hbdy0 : volume ((fun z : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ↦ T y z) ''
      {z | (z : EuclideanSpace ℝ (Fin n)) ∈
        frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))}) = 0 := by
    refine measure_mono_null ?_
      (satisfiesLusinN_preciseRep hp hptop Ey
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) (subset_univ _)
        (hconv.addHaar_frontier volume))
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.1, hz, (hEy_cl z).symm⟩
  have hdiff0 : volume (Set.range (T y) \
      (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n))))) = 0 := by
    refine measure_mono_null ?_ hbdy0
    rintro _ ⟨⟨z, rfl⟩, hnot⟩
    refine ⟨z, ?_, rfl⟩
    rw [Ω.isOpen.frontier_eq]
    exact ⟨z.2, fun hzΩ ↦ hnot ⟨z.1, hzΩ, (hT_prec y z.1 hzΩ).symm⟩⟩
  have hvol_eq : volume (Set.range (T y)) =
      volume (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    classical
    refine le_antisymm ?_ (measure_mono ?_)
    · calc volume (Set.range (T y))
          ≤ volume ((preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∪
              (Set.range (T y) \
                (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n)))))) :=
            measure_mono fun w hw ↦
              if h : w ∈ preciseRep y '' Ω then Or.inl h else Or.inr ⟨hw, h⟩
        _ ≤ volume (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n)))) +
            volume (Set.range (T y) \
              (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n))))) :=
            measure_union_le _ _
        _ = _ := by rw [hdiff0, add_zero]
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, subset_closure hx⟩, hT_prec y x hx⟩
  exact ⟨hbdy0, hdiff0, hvol_eq⟩

private lemma vecMorreyOp_ae {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (K : W1p volume Ω p →L[ℝ] (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ ℝ))
    (hK_ae : ∀ u : W1p volume Ω p, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      K u ⟨x, subset_closure hx⟩ = W1p.value u x)
    (y : W1pVec volume Ω p n) :
    ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      vecMorreyOp K y ⟨x, subset_closure hx⟩ = W1pVec.value y x := by
  filter_upwards [ae_all_iff.2 fun j ↦ hK_ae (y j),
    (ae_restrict_iff' Ω.isOpen.measurableSet).1 (W1pVec.value_apply_ae y)]
    with x hxc hxv hxΩ
  ext j; rw [vecMorreyOp_coord K, hxc j hxΩ, ← hxv hxΩ j]

private lemma vecMorreyOp_prec {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : W1pVec volume Ω p n →L[ℝ]
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ EuclideanSpace ℝ (Fin n)))
    (hT_ae : ∀ y : W1pVec volume Ω p n, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      T y ⟨x, subset_closure hx⟩ = W1pVec.value y x)
    (y : W1pVec volume Ω p n) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) :
    T y ⟨x, subset_closure hx⟩ = preciseRep y x := by
  classical
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun w ↦
    if hw : w ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))) then T y ⟨w, hw⟩ else 0
  have hg_cont : ContinuousOn g (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    refine (continuousOn_iff_continuous_domRestrict.2 ?_).mono subset_closure
    have hfg : (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))).domRestrict g = ⇑(T y) := by
      funext z; simp only [Set.domRestrict_apply, g, dite_eq_left z.2]
    rw [hfg]; exact (T y).continuous
  have hg_ae : W1pVec.value y =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] g :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).2 <|
      (hT_ae y).mono fun _ hw hwΩ ↦ by
        dsimp only [g]; rw [dite_eq_left (subset_closure hwΩ), hw hwΩ]
  simpa only [g, dite_eq_left (subset_closure hx)] using
    (eqOn_preciseRep_of_continuousOn y hg_ae hg_cont hx).symm

private lemma vecMorreyOp_dp {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : W1pVec volume Ω p n →L[ℝ]
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ EuclideanSpace ℝ (Fin n)))
    (hT_cpt : IsCompactOperator T)
    (yk : ℕ → W1pVec volume Ω p n) (y : W1pVec volume Ω p n)
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ (W1pVec volume Ω p n) (yk k))
      atTop (𝓝 (toWeakSpace ℝ (W1pVec volume Ω p n) y))) :
    Tendsto (fun k ↦ T (yk k)) atTop (𝓝 (T y)) :=
  ContinuousLinearMap.isDunfordPettis_def.1
    (IsCompactOperator.isDunfordPettis (𝕜 := ℝ) (T := T) hT_cpt) hlim

private lemma vecMorreyOp_unique {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T T' : W1pVec volume Ω p n →L[ℝ]
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ EuclideanSpace ℝ (Fin n)))
    (hT_ae : ∀ y : W1pVec volume Ω p n, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      T y ⟨x, subset_closure hx⟩ = W1pVec.value y x)
    (hT' : ∀ y : W1pVec volume Ω p n, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      T' y ⟨x, subset_closure hx⟩ = W1pVec.value y x) :
    T' = T :=
  ContinuousLinearMap.ext fun y ↦ BoundedContinuousFunction.ext fun z ↦
    congrFun (Ω.isOpen.ext_closure_of_ae_eq (μ := volume) (T' y).continuous (T y).continuous
      ((hT' y).mp ((hT_ae y).mono fun _ hxT hxT' hxΩ ↦ (hxT' hxΩ).trans (hxT hxΩ).symm))) z

/-- **Compact Morrey boundary-extension operator and boundary image nullity on convex domains**:
for $n \ge 1$, $n < p < \infty$, and any bounded open convex domain
$\Omega \subseteq \mathbb{R}^n$, there exists a continuous linear operator
`T : W^{1,p}(Ω; ℝ^n) →L[ℝ] (closure Ω →ᵇ ℝ^n)` agreeing with `W1pVec.value y` a.e. on $\Omega$,
uniquely determined by that property, such that:
1. `(T y) ⟨x, subset_closure hx⟩ = preciseRep y x` for every $x \in \Omega$;
2. `T` is a compact linear operator, so weak convergence $y_k \rightharpoonup y$ in
   $W^{1,p}(\Omega; \mathbb{R}^n)$ implies uniform convergence $T y_k \to T y$ on
   $\overline{\Omega}$;
3. `T y` maps $\partial\Omega$ to a Lebesgue-null set, so
   `volume (Set.range (T y) \ (preciseRep y '' Ω)) = 0` and
   `volume (Set.range (T y)) = volume (preciseRep y '' Ω)`. -/
theorem existsUnique_isCompactOperator_toBoundedContinuousFunction
    {n : ℕ} (hn : 0 < n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤) :
    ∃ T : W1pVec volume Ω p n →L[ℝ]
        (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ EuclideanSpace ℝ (Fin n)),
      (∀ y : W1pVec volume Ω p n, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
        T y ⟨x, subset_closure hx⟩ = W1pVec.value y x) ∧
      (∀ y : W1pVec volume Ω p n, ∀ x (hx : x ∈ Ω),
        T y ⟨x, subset_closure hx⟩ = preciseRep y x) ∧
      IsCompactOperator T ∧
      (∀ (yk : ℕ → W1pVec volume Ω p n) (y : W1pVec volume Ω p n),
        Tendsto (fun k ↦ toWeakSpace ℝ (W1pVec volume Ω p n) (yk k))
          atTop (𝓝 (toWeakSpace ℝ (W1pVec volume Ω p n) y)) →
        Tendsto (fun k ↦ T (yk k)) atTop (𝓝 (T y))) ∧
      (∀ y : W1pVec volume Ω p n,
        volume ((fun z : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ↦ T y z) ''
          {z | (z : EuclideanSpace ℝ (Fin n)) ∈
            frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))}) = 0 ∧
        volume (Set.range (T y) \
          (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n))))) = 0 ∧
        volume (Set.range (T y)) =
          volume (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n))))) ∧
      (∀ T' : W1pVec volume Ω p n →L[ℝ]
          (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ EuclideanSpace ℝ (Fin n)),
        (∀ y : W1pVec volume Ω p n, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
          T' y ⟨x, subset_closure hx⟩ = W1pVec.value y x) → T' = T) := by
  refine (scalar_ext_convex (Ω := Ω) hn hconv hbdd (p := p)).elim fun E hE ↦ ?_
  refine (scalar_compact_morrey_convex (Ω := Ω) hn hconv hbdd hp hptop).elim fun K hK ↦ ?_
  have hT_ae := vecMorreyOp_ae K hK.2
  have hT_prec := vecMorreyOp_prec (vecMorreyOp K) hT_ae
  have hT_cpt := vecMorreyOp_isCompactOperator K hK.1
  exact ⟨vecMorreyOp K, hT_ae, hT_prec, hT_cpt, vecMorreyOp_dp (vecMorreyOp K) hT_cpt,
    vecMorreyOp_bdy hconv hp hptop E hE (vecMorreyOp K) hT_ae hT_prec,
    fun T' hT' ↦ vecMorreyOp_unique (vecMorreyOp K) T' hT_ae hT'⟩

end ConvexCompactMorrey

end PaperLib.NonlinearElasticity

/-! ### 2. Upper Semicontinuity of Compact Image Volume under Uniform Convergence -/

namespace PaperLib.MeasureTheory

section ImageVolumeUSC

/-- **Upper semicontinuity of compact image volume under uniform convergence**:
if $K$ is a compact topological space and $f_k \to f$ in $(K \to_b \mathbb{R}^m)$, then
$\limsup_{k \to \infty} \mathrm{vol}(f_k(K)) \le \mathrm{vol}(f(K))$. -/
theorem limsup_volume_range_le_of_tendsto {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {m : ℕ} {fk : ℕ → (K →ᵇ EuclideanSpace ℝ (Fin m))} {f : K →ᵇ EuclideanSpace ℝ (Fin m)}
    (hlim : Tendsto fk atTop (𝓝 f)) :
    limsup (fun k ↦ volume (Set.range (fk k))) atTop ≤ volume (Set.range f) := by
  have hM_cpt : IsCompact (Set.range f) := isCompact_range f.continuous
  have hM_fin : volume (Set.range f) ≠ ⊤ := hM_cpt.isBounded.measure_lt_top.ne
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨U, hMU, hU_open, hU_lt⟩ :=
    (Set.range f).exists_isOpen_lt_add hM_fin (ENNReal.coe_pos.2 hε).ne'
  obtain ⟨δ, hδ_pos, hthick⟩ := hM_cpt.exists_thickening_subset_open hU_open hMU
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Metric.tendsto_nhds.1 hlim δ hδ_pos] with k hk
  have hsub : Set.range (fk k) ⊆ U := by
    rintro _ ⟨x, rfl⟩
    exact hthick (mem_thickening_iff.2
      ⟨f x, mem_range_self x, (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt hk⟩)
  exact (measure_mono hsub).trans hU_lt.le

end ImageVolumeUSC

end PaperLib.MeasureTheory

/-! ### 3. Ciarlet–Nečas Global Almost-Everywhere Injectivity and Weak Stability -/

namespace PaperLib.NonlinearElasticity

section CiarletNecas

/-- On a bounded open domain $\Omega \subseteq \mathbb{R}^n$ ($n \ge 1$, $n \le p \le \infty$),
the Jacobian determinant $x \mapsto \det(\nabla y(x))$ of $y \in W^{1,p}(\Omega; \mathbb{R}^n)$
is Lebesgue integrable on $\Omega$. -/
theorem integrableOn_det_jacobianMatrix {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hnp : (n : ℝ≥0∞) ≤ p)
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p n) :
    IntegrableOn (fun x ↦ (jacobianMatrix y x).det)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  have haesm_entry : ∀ i j : Fin n,
      AEStronglyMeasurable (fun x ↦ jacobianMatrix y x i j)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := fun i j ↦ by
    let p_i : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      PiLp.proj 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n)) i
    let p_j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
    exact (p_j.continuous.comp p_i.continuous).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1pVec.gradient y))
  have haesm_det : AEStronglyMeasurable (fun x ↦ (jacobianMatrix y x).det)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    have heq : (fun x ↦ (jacobianMatrix y x).det) =
        fun x ↦ ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, jacobianMatrix y x (σ i) i := by
      ext x; rw [Matrix.det_apply]; simp [Units.smul_def]
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun (σ : Equiv.Perm (Fin n)) _ ↦
      aestronglyMeasurable_const.mul <| by
        have hprod : ∀ s : Finset (Fin n),
            AEStronglyMeasurable (fun x ↦ ∏ i ∈ s, jacobianMatrix y x (σ i) i)
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using aestronglyMeasurable_const
          | insert a s ha ih =>
            have hmul : (fun x ↦ ∏ i ∈ insert a s, jacobianMatrix y x (σ i) i) =
                (fun x ↦ jacobianMatrix y x (σ a) a) *
                  (fun x ↦ ∏ i ∈ s, jacobianMatrix y x (σ i) i) := by
              ext x; exact Finset.prod_insert ha
            rw [hmul]
            exact (haesm_entry (σ a) a).mul ih
        exact hprod Finset.univ
  have hint_pow : Integrable (fun x ↦ ‖W1pVec.gradient y x‖ ^ n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    simpa using ((Lp.memLp (W1pVec.gradient y)).mono_exponent hnp).integrable_norm_pow hn.ne'
  refine Integrable.mono' hint_pow haesm_det (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, ← det_jacobianLin]
  have h1 : |(jacobianLin y x).det| ≤ ‖jacobianLin y x‖ ^ n := by
    simpa [finrank_euclideanSpace] using (jacobianLin y x).abs_det_le_opNorm_pow
  have hop_le : ‖jacobianLin y x‖ ≤ ‖W1pVec.gradient y x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have hsq : ‖jacobianLin y x v‖ ^ 2 ≤ (‖W1pVec.gradient y x‖ * ‖v‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin n, ‖jacobianLin y x v i‖ ^ 2
          ≤ ∑ i : Fin n, ‖W1pVec.gradient y x i‖ ^ 2 * ‖v‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [jacobianLin_apply_coord, Real.norm_eq_abs, ← mul_pow]
              exact sq_le_sq₀ (abs_nonneg _) (by positivity)
                |>.2 (abs_real_inner_le_norm (W1pVec.gradient y x i) v)
        _ = (‖W1pVec.gradient y x‖ * ‖v‖) ^ 2 := by
            rw [← Finset.sum_mul, ← PiLp.norm_sq_eq_of_L2, mul_pow]
    exact le_of_sq_le_sq hsq (by positivity)
  exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hop_le n)

private lemma nullMeasurableSet_image_preciseRep_of_bdy
    {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (y : W1pVec volume Ω p n)
    (Ty : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ EuclideanSpace ℝ (Fin n))
    (hprec : ∀ x (hx : x ∈ Ω), Ty ⟨x, subset_closure hx⟩ = preciseRep y x)
    (hdiff0 : volume (Set.range Ty \
      (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n))))) = 0) :
    NullMeasurableSet (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n)))) volume := by
  have : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isCompact_iff_compactSpace.1 hbdd.isCompact_closure
  have hmeas_r : NullMeasurableSet (Set.range Ty) volume :=
    (isCompact_range Ty.continuous).isClosed.measurableSet.nullMeasurableSet
  refine hmeas_r.congr (ae_eq_set.2 ⟨hdiff0, ?_⟩)
  rw [Set.sdiff_eq_empty.2]
  · exact measure_empty
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, subset_closure hx⟩, hprec x hx⟩

private lemma ciarletNecas_eq_and_ae_fiber_one {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤)
    (y : W1pVec volume Ω p n)
    (Ty : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ EuclideanSpace ℝ (Fin n))
    (hprec : ∀ x (hx : x ∈ Ω), Ty ⟨x, subset_closure hx⟩ = preciseRep y x)
    (hbdy0 : volume ((fun z : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ↦ Ty z) ''
      {z | (z : EuclideanSpace ℝ (Fin n)) ∈
        frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))}) = 0)
    (hdiff0 : volume (Set.range Ty \
      (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n))))) = 0)
    (hvol_eq : volume (Set.range Ty) =
      volume (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hdet_pos : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      0 < (jacobianMatrix y x).det)
    (hCN : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (jacobianMatrix y x).det ≤
      volume.real (Set.range Ty)) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (jacobianMatrix y x).det =
      volume.real (Set.range Ty)) ∧
    (∀ᵐ v ∂volume.restrict (Set.range Ty), ({z | Ty z = v}).encard = 1) := by
  have : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isCompact_iff_compactSpace.1 hbdd.isCompact_closure
  have hrange_cpt : IsCompact (Set.range Ty) := isCompact_range Ty.continuous
  have hrange_fin : volume (Set.range Ty) ≠ ⊤ := hrange_cpt.isBounded.measure_lt_top.ne
  have himg_fin : volume (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≠ ⊤ :=
    hvol_eq ▸ hrange_fin
  have hint_det := integrableOn_det_jacobianMatrix hn hbdd hp.le y
  have habs_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |(jacobianMatrix y x).det| = (jacobianMatrix y x).det :=
    hdet_pos.mono fun _ hx ↦ abs_of_pos hx
  let oneFun : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 1
  have hint_lhs : IntegrableOn
      (fun x ↦ |(jacobianMatrix y x).det| • oneFun (preciseRep y x))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    hint_det.congr_fun_ae (habs_ae.mono fun _ hx ↦ by simp [oneFun, hx])
  obtain ⟨hfin_fib, hint_enc⟩ :=
    (integrableOn_abs_det_jacobianMatrix_smul_iff hp hptop y oneFun).1 hint_lhs
  have hcov := integral_comp_preciseRep_abs_det_jacobianMatrix_smul
    (f := oneFun) hp hptop y hint_lhs
  simp only [oneFun, smul_eq_mul, mul_one] at hint_enc hcov
  rw [integral_congr_ae (habs_ae.mono fun _ hx ↦ hx)] at hcov
  have hnull_img := nullMeasurableSet_image_preciseRep_of_bdy hbdd y Ty hprec hdiff0
  have hae_one_le : ∀ᵐ v ∂volume.restrict
      (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      (1 : ℝ) ≤ ((preciseRep y ⁻¹' {v} ∩
        (Ω : Set (EuclideanSpace ℝ (Fin n)))).encard : ℝ≥0∞).toReal := by
    filter_upwards [(ae_restrict_iff'₀ hnull_img).2 (Eventually.of_forall fun _ ↦ id),
      hfin_fib] with v hv hfin
    rcases hfin with hzero | hfin'
    · exact absurd hzero one_ne_zero
    · obtain ⟨x, hxΩ, rfl⟩ := hv
      have hpos : 1 ≤ (preciseRep y ⁻¹' {preciseRep y x} ∩
          (Ω : Set (EuclideanSpace ℝ (Fin n)))).encard :=
        Set.one_le_encard_iff_nonempty.2 ⟨x, rfl, hxΩ⟩
      have hne_top : ((preciseRep y ⁻¹' {preciseRep y x} ∩
          (Ω : Set (EuclideanSpace ℝ (Fin n)))).encard : ℝ≥0∞) ≠ ⊤ := by
        simpa using hfin'.encard_lt_top.ne
      exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hne_top
        |>.2 (by exact_mod_cast hpos)).trans_eq' ENNReal.toReal_one.symm
  have hint_one : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
      (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n)))) volume :=
    integrableOn_const himg_fin
  have hint_one_val :
      ∫ _v in preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n))), (1 : ℝ) =
        volume.real (Set.range Ty) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, measureReal_def, hvol_eq]
  have hCN_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (jacobianMatrix y x).det = volume.real (Set.range Ty) :=
    le_antisymm hCN (hcov ▸ hint_one_val ▸ integral_mono_ae hint_one hint_enc hae_one_le)
  have hae_eq_one_img : ∀ᵐ v ∂volume.restrict
      (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      (preciseRep y ⁻¹' {v} ∩ (Ω : Set (EuclideanSpace ℝ (Fin n)))).encard = 1 := by
    have hae_real_eq := (integral_eq_iff_of_ae_le hint_one hint_enc hae_one_le).1
      (hint_one_val.trans (hCN_eq.symm.trans hcov))
    filter_upwards [hae_real_eq, hfin_fib] with v hv_eq hfin
    rcases hfin with hzero | _
    · exact absurd hzero one_ne_zero
    · exact_mod_cast (ENNReal.toReal_eq_one_iff _).1 hv_eq.symm
  refine ⟨hCN_eq, (ae_restrict_iff' hrange_cpt.isClosed.measurableSet).2 ?_⟩
  filter_upwards [(ae_restrict_iff'₀ hnull_img).1 hae_eq_one_img,
    measure_eq_zero_iff_ae_notMem.1 hdiff0,
    measure_eq_zero_iff_ae_notMem.1 hbdy0] with v hv1 hv2 hv3 hvr
  have hvin : v ∈ preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    by_contra fun hnin ↦ hv2 ⟨hvr, hnin⟩
  obtain ⟨x₀, hx₀⟩ := Set.encard_eq_one.1 (hv1 hvin)
  have hx₀_mem : x₀ ∈ preciseRep y ⁻¹' {v} ∩ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    hx₀.symm ▸ Set.mem_singleton x₀
  refine Set.encard_eq_one.2 ⟨⟨x₀, subset_closure hx₀_mem.2⟩, ?_⟩
  ext z; simp only [mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun hzv ↦ ?_, fun h ↦ h ▸ (hprec x₀ hx₀_mem.2).trans hx₀_mem.1⟩
  have hz_in_Ω : z.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    by_contra fun hz_not ↦ hv3 ⟨z, Ω.isOpen.frontier_eq ▸ ⟨z.2, hz_not⟩, hzv⟩
  have hz_pre : z.1 ∈ preciseRep y ⁻¹' {v} ∩ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    ⟨(hprec z.1 hz_in_Ω).symm.trans hzv, hz_in_Ω⟩
  rw [hx₀, mem_singleton_iff] at hz_pre
  exact Subtype.ext hz_pre

/-- **Ciarlet–Nečas Global Almost-Everywhere Injectivity Theorem**:
let $n \ge 1$, $n < p < \infty$, let $\Omega \subset \mathbb{R}^n$ be a bounded open convex domain,
let $y \in W^{1,p}(\Omega; \mathbb{R}^n)$, and let
`T_y : closure Ω →ᵇ ℝ^n` agree with `W1pVec.value y` a.e. on $\Omega$ (as supplied by
`existsUnique_isCompactOperator_toBoundedContinuousFunction`). If
`(jacobianMatrix y x).det > 0` for a.e. $x \in \Omega$ and
`∫ x in Ω, (jacobianMatrix y x).det ≤ volume.real (Set.range T_y)`, then:
1. `∫ x in Ω, (jacobianMatrix y x).det = volume.real (Set.range T_y)`;
2. for Lebesgue-almost every $v \in \mathrm{range}\,T_y$, the fiber `{z : closure Ω | T_y z = v}`
   has cardinality $1$;
3. there exists a measurable subset $S \subseteq \overline{\Omega}$ with
   `volume (closure Ω \ S) = 0` such that `T_y` is injective on `{z : closure Ω | z.1 ∈ S}`
   (and `preciseRep y` is injective on $S$, with $S \subseteq \Omega$). -/
theorem ciarletNecas_ae_injective {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤)
    (y : W1pVec volume Ω p n)
    (Ty : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ EuclideanSpace ℝ (Fin n))
    (hTy_ae : ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, Ty ⟨x, subset_closure hx⟩ = W1pVec.value y x)
    (hdet_pos : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      0 < (jacobianMatrix y x).det)
    (hCN : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (jacobianMatrix y x).det ≤
      volume.real (Set.range Ty)) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (jacobianMatrix y x).det =
      volume.real (Set.range Ty)) ∧
    (∀ᵐ v ∂volume.restrict (Set.range Ty), ({z | Ty z = v}).encard = 1) ∧
    (∃ S : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet S ∧ S ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      volume (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) \ S) = 0 ∧
      Set.InjOn Ty {z : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) | z.1 ∈ S} ∧
      Set.InjOn (preciseRep y) S) := by
  obtain ⟨T, hT_ae, hT_prec, _, _, hT_bdy, _⟩ :=
    existsUnique_isCompactOperator_toBoundedContinuousFunction hn hconv hbdd hp hptop
  have hTy_eq_T : Ty = T y :=
    BoundedContinuousFunction.ext fun z ↦ congrFun
      (Ω.isOpen.ext_closure_of_ae_eq (μ := volume) Ty.continuous (T y).continuous
        (hTy_ae.mp ((hT_ae y).mono fun _ hxT hxTy hxΩ ↦ (hxTy hxΩ).trans (hxT hxΩ).symm))) z
  rw [hTy_eq_T] at hCN ⊢
  obtain ⟨hbdy0, hdiff0, hvol_eq⟩ := hT_bdy y
  obtain ⟨hCN_eq, hae_range_one⟩ := ciarletNecas_eq_and_ae_fiber_one hn hbdd hp hptop y (T y)
    (hT_prec y) hbdy0 hdiff0 hvol_eq hdet_pos hCN
  let B₀ : Set (EuclideanSpace ℝ (Fin n)) :=
    {v ∈ Set.range (T y) |
      ({z : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) | T y z = v}).encard ≠ 1}
  let B : Set (EuclideanSpace ℝ (Fin n)) := toMeasurable volume B₀
  have hB_null : volume B = 0 := by
    rw [measure_toMeasurable]
    have h := ae_imp_of_ae_restrict hae_range_one
    rw [ae_iff] at h; simpa [B₀, not_imp, Set.ofPred_and] using h
  have hp_dim : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞) < p := by
    simpa [finrank_euclideanSpace] using hp
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    (Ω : Set (EuclideanSpace ℝ (Fin n))) \ (preciseRep y ⁻¹' B)
  have hS_meas : MeasurableSet S := by
    have hcont_sub :
        Continuous ((Ω : Set (EuclideanSpace ℝ (Fin n))).domRestrict (preciseRep y)) :=
      continuousOn_iff_continuous_domRestrict.1 (continuousOn_preciseRep hp_dim y)
    have hpre_meas : MeasurableSet
        (preciseRep y ⁻¹' B ∩ (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
      have heq_im : Subtype.val ''
          ((Ω : Set (EuclideanSpace ℝ (Fin n))).domRestrict (preciseRep y) ⁻¹' B) =
          preciseRep y ⁻¹' B ∩ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
        ext x; constructor
        · rintro ⟨z, hzb, rfl⟩; exact ⟨hzb, z.2⟩
        · exact fun ⟨hxB, hxΩ⟩ ↦ ⟨⟨x, hxΩ⟩, hxB, rfl⟩
      rw [← heq_im]
      exact MeasurableSet.subtype_image Ω.isOpen.measurableSet
        (hcont_sub.measurable (measurableSet_toMeasurable _ _))
    have hS_eq : S = (Ω : Set (EuclideanSpace ℝ (Fin n))) \
        (preciseRep y ⁻¹' B ∩ (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
      ext x; simp [S]
    rw [hS_eq]
    exact Ω.isOpen.measurableSet.diff hpre_meas
  have hcl_diff_null : volume (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) \ S) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null (hconv.addHaar_frontier volume)
      (volume_preimage_preciseRep_inter_eq_zero hp hptop y
        (hdet_pos.mono fun _ hx ↦ hx.ne') hB_null))
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · exact Or.inr ⟨by_contra fun hxB ↦ hx.2 ⟨hxΩ, hxB⟩, hxΩ⟩
    · rw [Ω.isOpen.frontier_eq]; exact Or.inl ⟨hx.1, hxΩ⟩
  have hT_inj : Set.InjOn (T y)
      {z : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) | z.1 ∈ S} := by
    intro z₁ hz₁ z₂ _ heq
    have henc1 :
        ({z : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) | T y z = T y z₁}).encard = 1 := by
      by_contra hne1
      have hmemB : T y z₁ ∈ B := subset_toMeasurable volume B₀ ⟨⟨z₁, rfl⟩, hne1⟩
      rw [hT_prec y z₁.1 hz₁.1] at hmemB
      exact hz₁.2 hmemB
    obtain ⟨z₀, hz₀⟩ := Set.encard_eq_one.1 henc1
    have h₁ : z₁ ∈ ({z₀} : Set (closure (Ω : Set (EuclideanSpace ℝ (Fin n))))) := by
      rw [← hz₀]; exact rfl
    have h₂ : z₂ ∈ ({z₀} : Set (closure (Ω : Set (EuclideanSpace ℝ (Fin n))))) := by
      rw [← hz₀]; exact heq.symm
    exact (mem_singleton_iff.1 h₁).trans (mem_singleton_iff.1 h₂).symm
  have hprec_inj : Set.InjOn (preciseRep y) S := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hz := hT_inj hx₁ hx₂
      ((hT_prec y x₁ hx₁.1).trans (heq.trans (hT_prec y x₂ hx₂.1).symm))
    exact congrArg Subtype.val hz
  exact ⟨hCN_eq, hae_range_one, ⟨S, hS_meas, sdiff_subset, hcl_diff_null, hT_inj, hprec_inj⟩⟩

/-- **Weak sequential stability of the Ciarlet–Nečas injectivity condition**:
let $n \ge 1$, $n < p < \infty$, let $\Omega \subset \mathbb{R}^n$ be a bounded open convex domain,
and let `T : W^{1,p}(Ω; ℝ^n) →L[ℝ] (closure Ω →ᵇ ℝ^n)` be the compact Morrey boundary-extension
operator. If $y_k \rightharpoonup y$ weakly in $W^{1,p}(\Omega; \mathbb{R}^n)$,
$\int_\Omega \det \nabla y_k \to \int_\Omega \det \nabla y$ (e.g. from weak $L^1(\Omega)$
convergence of Jacobian determinants), and each $y_k$ satisfies
`∫ x in Ω, (jacobianMatrix (yk k) x).det ≤ volume.real (Set.range (T (yk k)))`,
then `∫ x in Ω, (jacobianMatrix y x).det ≤ volume.real (Set.range (T y))`. -/
theorem ciarletNecas_le_of_tendsto_weak {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤)
    {yk : ℕ → W1pVec volume Ω p n} {y : W1pVec volume Ω p n}
    (T : W1pVec volume Ω p n →L[ℝ]
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) →ᵇ EuclideanSpace ℝ (Fin n)))
    (hT_ae : ∀ u : W1pVec volume Ω p n, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      T u ⟨x, subset_closure hx⟩ = W1pVec.value u x)
    (hy_weak : Tendsto (fun k ↦ toWeakSpace ℝ (W1pVec volume Ω p n) (yk k))
      atTop (𝓝 (toWeakSpace ℝ (W1pVec volume Ω p n) y)))
    (hdet_int : Tendsto (fun k ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (jacobianMatrix (yk k) x).det)
      atTop (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (jacobianMatrix y x).det)))
    (hCN_k : ∀ k, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (jacobianMatrix (yk k) x).det ≤ volume.real (Set.range (T (yk k)))) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (jacobianMatrix y x).det ≤
      volume.real (Set.range (T y)) := by
  have : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isCompact_iff_compactSpace.1 hbdd.isCompact_closure
  obtain ⟨T₀, _, _, _, hT₀_weak, _, hT₀_uniq⟩ :=
    existsUnique_isCompactOperator_toBoundedContinuousFunction hn hconv hbdd hp hptop
  have hT_eq : T = T₀ := hT₀_uniq T hT_ae
  rw [hT_eq] at hCN_k ⊢
  have hlimsup_enn :=
    PaperLib.MeasureTheory.limsup_volume_range_le_of_tendsto (hT₀_weak yk y hy_weak)
  have hfin_y : volume (Set.range (T₀ y)) ≠ ⊤ :=
    (isCompact_range (T₀ y).continuous).isBounded.measure_lt_top.ne
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev_enn := eventually_lt_of_limsup_lt
    (lt_of_le_of_lt hlimsup_enn (ENNReal.lt_add_right hfin_y (ENNReal.ofReal_pos.2 hε).ne'))
    ⟨⊤, Eventually.of_forall fun _ ↦ le_top⟩
  refine le_of_tendsto hdet_int (hev_enn.mono fun k hk ↦ (hCN_k k).trans ?_)
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin_y, ENNReal.ofReal_ne_top⟩) hk.le
  rwa [ENNReal.toReal_add hfin_y ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le,
    ← measureReal_def, ← measureReal_def] at h1

end CiarletNecas

end PaperLib.NonlinearElasticity

/-! ### 4. Nonlinear Diffeomorphism Witness and Planar Double-Cover Sharpness Counterexample -/

namespace PaperLib.NonlinearElasticity

open PaperLib.W1pVec

section AreaWitnesses

private lemma smooth_map_to_w1pVec {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hΩK : (Ω : Set _) ⊆ K)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ∀ i : Fin n, ContDiff ℝ 1 (fun x ↦ F x i)) :
    ∃ y : W1pVec volume Ω p n,
      (∀ x ∈ Ω, preciseRep y x = F x) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set _), ∀ i : Fin n,
        W1pVec.gradient y x i = ∇ (fun w ↦ F w i) x) := by
  choose y_c hy_val hy_grad using fun i : Fin n ↦
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω) (p := p)
      isOpen_univ (hF i).contDiffOn hK hΩK (subset_univ _)
  let y : W1pVec volume Ω p n := WithLp.toLp 2 y_c
  have hF_cont : Continuous F :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (hF i).continuous)
  have hy_prec : ∀ x ∈ Ω, preciseRep y x = F x := by
    refine eqOn_preciseRep_of_continuousOn y ?_ hF_cont.continuousOn
    filter_upwards [W1pVec.value_apply_ae y, ae_all_iff.2 hy_val] with x hx1 hx2
    ext i; exact (hx1 i).trans (hx2 i)
  refine ⟨y, hy_prec, ?_⟩
  filter_upwards [W1pVec.gradient_apply_ae y, ae_all_iff.2 hy_grad] with x hx1 hx2 i
  exact (hx1 i).trans (hx2 i)

private lemma gradient_coord_eq_of_hasFDerivAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hf : HasFDerivAt f L x) (j : Fin n) :
    ∇ f x j = L (euclideanSingleL j 1) := by
  have h1 : ⟪∇ f x, euclideanSingleL j 1⟫ = L (euclideanSingleL j 1) := by
    rw [inner_gradient_left, hf.fderiv]
  have h2 : ⟪∇ f x, euclideanSingleL j 1⟫ = ∇ f x j := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · simp [euclideanSingleL_apply]
    · intro k _ hk; simp [euclideanSingleL_apply, hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  exact h2.symm.trans h1

/-- Smooth nonlinear orientation-preserving deformation
$y(x) = (x_0 + \frac{1}{2} x_0^2, x_1, \dots, x_{n-1})$ on $\mathbb{R}^n$ ($n \ge 1$) with
nonconstant Jacobian $\det \nabla y(x) = 1 + x_0$. -/
def nonlinearCubeShearMap {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if i = ⟨0, hn⟩ then x ⟨0, hn⟩ + (1 / 2 : ℝ) * (x ⟨0, hn⟩) ^ 2 else x i

/-- Definitional unfolding of `PaperLib.NonlinearElasticity.nonlinearCubeShearMap`. -/
lemma nonlinearCubeShearMap_def {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    nonlinearCubeShearMap hn x =
      WithLp.toLp 2 fun i : Fin n ↦
        if i = ⟨0, hn⟩ then x ⟨0, hn⟩ + (1 / 2 : ℝ) * (x ⟨0, hn⟩) ^ 2 else x i := by
  rfl

/-- Coordinate evaluation of `PaperLib.NonlinearElasticity.nonlinearCubeShearMap`. -/
@[simp, grind =]
lemma nonlinearCubeShearMap_apply {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    nonlinearCubeShearMap hn x i =
      if i = ⟨0, hn⟩ then x ⟨0, hn⟩ + (1 / 2 : ℝ) * (x ⟨0, hn⟩) ^ 2 else x i := by
  rfl

/-- **Nonlinear orientation-preserving Ciarlet–Nečas witness on the open unit cube $(0, 1)^n$**:
for $n \ge 1$ and $n < p < \infty$, `nonlinearCubeShearMap hn` restricts to a Sobolev deformation
$y \in W^{1,p}((0, 1)^n; \mathbb{R}^n)$ on the nonempty bounded convex open unit cube
$\Omega = (0, 1)^n$ with nonconstant Jacobian $\det \nabla y(x) = 1 + x_0 > 0$ a.e. on $\Omega$,
globally injective on $\overline{\Omega} = [0, 1]^n$, and satisfying exact energy-volume equality
$\int_\Omega \det \nabla y(x)\,dx = \frac{3}{2} = \mathrm{vol}(y(\overline{\Omega}))$. -/
theorem exists_w1pVec_nonlinearCubeShearMap {n : ℕ} (hn : 0 < n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤) :
    let Ω_set : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | ∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1}
    ∃ (hopen : IsOpen Ω_set),
      Convex ℝ Ω_set ∧ IsBounded Ω_set ∧ Ω_set.Nonempty ∧
      ∃ y : W1pVec volume ⟨Ω_set, hopen⟩ p n,
        (∀ x ∈ Ω_set, preciseRep y x = nonlinearCubeShearMap hn x) ∧
        (∀ᵐ x ∂volume.restrict Ω_set,
          (jacobianMatrix y x).det = 1 + x ⟨0, hn⟩) ∧
        (∫ x in Ω_set, (jacobianMatrix y x).det = (3 / 2 : ℝ)) ∧
        volume.real (nonlinearCubeShearMap hn '' closure Ω_set) = (3 / 2 : ℝ) ∧
        Set.InjOn (nonlinearCubeShearMap hn) (closure Ω_set) := by
  intro Ω_set
  let i₀ : Fin n := ⟨0, hn⟩
  let homeo := (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).symm
  have h1 : Ω_set = homeo '' Set.pi Set.univ (fun _ : Fin n ↦ Ioo (0 : ℝ) 1) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, homeo.apply_symm_apply x⟩,
      fun ⟨_f, hf, hfx⟩ i ↦ hfx ▸ hf i trivial⟩
  have hopen : IsOpen Ω_set :=
    h1 ▸ homeo.isOpenMap _ (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
  have hconv : Convex ℝ Ω_set := fun x hx z hz a b ha hb hab i ↦
    convex_Ioo 0 1 (hx i) (hz i) ha hb hab
  let K_cl : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1}
  have h2 : K_cl = homeo '' Set.pi Set.univ (fun _ : Fin n ↦ Icc (0 : ℝ) 1) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, homeo.apply_symm_apply x⟩,
      fun ⟨_f, hf, hfx⟩ i ↦ hfx ▸ hf i trivial⟩
  have hK_cpt : IsCompact K_cl :=
    h2 ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image homeo.continuous
  have hbdd : IsBounded Ω_set := hK_cpt.isBounded.subset fun x hx i ↦ Ioo_subset_Icc_self (hx i)
  have hne : Ω_set.Nonempty := ⟨WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ), fun _ ↦ by norm_num⟩
  have hcl_eq : closure Ω_set = K_cl := by
    rw [h1, h2, ← homeo.image_closure, closure_pi_set]
    congr 1; ext f; simp [closure_Ioo (zero_ne_one' ℝ)]
  have hcoord_smooth : ∀ i : Fin n, ContDiff ℝ 1 (fun x ↦ nonlinearCubeShearMap hn x i) := by
    intro i
    by_cases hi : i = i₀
    · have hfn : (fun x ↦ nonlinearCubeShearMap hn x i) =
          fun x : EuclideanSpace ℝ (Fin n) ↦ x i₀ + (1 / 2 : ℝ) * (x i₀) ^ 2 := by
        ext x; simp [nonlinearCubeShearMap_apply, hi, i₀]
      rw [hfn]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff.add
        (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff.pow 2))
    · have hfn : (fun x ↦ nonlinearCubeShearMap hn x i) =
          fun x : EuclideanSpace ℝ (Fin n) ↦ x i := by
        ext x; simp [nonlinearCubeShearMap_apply, hi, i₀]
      rw [hfn]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω_set, hopen⟩
  obtain ⟨y, hy_prec, hy_grad⟩ :=
    smooth_map_to_w1pVec (Ω := Ω) (p := p) hK_cpt (hcl_eq ▸ subset_closure)
      hcoord_smooth
  have hgrad_coord : ∀ (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)),
      ∇ (fun w ↦ nonlinearCubeShearMap hn w i) x j =
        if i = j then (if i = i₀ then 1 + x i₀ else 1) else 0 := by
    intro i j x
    by_cases hi : i = i₀
    · subst hi
      have hfn : (fun w ↦ nonlinearCubeShearMap hn w i₀) =
          fun w : EuclideanSpace ℝ (Fin n) ↦ w i₀ + (1 / 2 : ℝ) * (w i₀) ^ 2 := by
        ext w; simp [nonlinearCubeShearMap_apply, i₀]
      let Pi₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i₀
      have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w i₀) Pi₀ x := Pi₀.hasFDerivAt
      have hfd : HasFDerivAt (fun w ↦ nonlinearCubeShearMap hn w i₀) ((1 + x i₀) • Pi₀) x := by
        rw [hfn]
        refine (hp0.add ((hp0.pow 2).const_mul (1 / 2 : ℝ))).congr_fderiv ?_
        ext v
        simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Pi₀]
        ring
      rw [gradient_coord_eq_of_hasFDerivAt hfd j]
      change (1 + x i₀) * euclideanSingleL j 1 i₀ = _
      simp only [ite_true]
      by_cases hij : i₀ = j
      · subst hij; simp [euclideanSingleL_apply]
      · simp [hij, euclideanSingleL_apply]
    · have hfn : (fun w ↦ nonlinearCubeShearMap hn w i) =
          fun w : EuclideanSpace ℝ (Fin n) ↦ w i := by
        ext w; simp [nonlinearCubeShearMap_apply, hi, i₀]
      let Pi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
      have hfd : HasFDerivAt (fun w ↦ nonlinearCubeShearMap hn w i) Pi x := by
        rw [hfn]; exact Pi.hasFDerivAt
      rw [gradient_coord_eq_of_hasFDerivAt hfd j]
      change euclideanSingleL j 1 i = _
      simp only [ite_eq_right hi]
      by_cases hij : i = j
      · subst hij; simp [euclideanSingleL_apply]
      · simp [hij, euclideanSingleL_apply]
  have hdet_ae : ∀ᵐ x ∂volume.restrict Ω_set,
      (jacobianMatrix y x).det = 1 + x i₀ := by
    filter_upwards [hy_grad] with x hx
    have hmat : jacobianMatrix y x =
        Matrix.diagonal (fun i : Fin n ↦ if i = i₀ then 1 + x i₀ else 1) := by
      ext i j; rw [jacobianMatrix_apply, hx i, hgrad_coord i j x, Matrix.diagonal_apply]
    rw [hmat, Matrix.det_diagonal, Finset.prod_eq_single i₀]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinj_cl : Set.InjOn (nonlinearCubeShearMap hn) (closure Ω_set) := by
    rw [hcl_eq]; intro x hx z hz heq; ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) heq
    by_cases h0 : i = i₀
    · subst h0; simp only [nonlinearCubeShearMap_apply, ite_true, i₀] at hi
      nlinarith [(hx ⟨0, hn⟩).1, (hz ⟨0, hn⟩).1]
    · simpa [nonlinearCubeShearMap_apply, h0, i₀] using hi
  let Target_cl : Set (EuclideanSpace ℝ (Fin n)) :=
    {w | ∀ i : Fin n, w i ∈ if i = i₀ then Icc (0 : ℝ) (3 / 2) else Icc (0 : ℝ) 1}
  have himg_cl : nonlinearCubeShearMap hn '' closure Ω_set = Target_cl := by
    rw [hcl_eq]; ext w; constructor
    · rintro ⟨x, hx, rfl⟩ i
      by_cases h0 : i = i₀
      · subst h0; simp only [nonlinearCubeShearMap_apply, ite_true, i₀]
        exact ⟨by nlinarith [(hx ⟨0, hn⟩).1], by nlinarith [(hx ⟨0, hn⟩).1, (hx ⟨0, hn⟩).2]⟩
      · simp only [nonlinearCubeShearMap_apply, ite_eq_right h0, i₀]
        simpa [h0, i₀] using hx i
    · intro hw
      have hw0 : w i₀ ∈ Icc (0 : ℝ) (3 / 2) := by simpa [i₀] using hw i₀
      set t : ℝ := -1 + Real.sqrt (1 + 2 * w i₀)
      have ht_ge0 : 0 ≤ t := by
        have : 1 ≤ Real.sqrt (1 + 2 * w i₀) := by
          simpa using Real.sqrt_le_sqrt (by linarith [hw0.1] : 1 ≤ 1 + 2 * w i₀)
        linarith
      have ht_le1 : t ≤ 1 := by
        have : Real.sqrt (1 + 2 * w i₀) ≤ 2 :=
          (Real.sqrt_le_sqrt (by linarith [hw0.2] : 1 + 2 * w i₀ ≤ 2 ^ 2)).trans_eq
            (Real.sqrt_sq (by positivity))
        linarith
      have ht_eq : t + (1 / 2 : ℝ) * t ^ 2 = w i₀ := by
        have hsq := Real.sq_sqrt (by linarith [hw0.1] : 0 ≤ 1 + 2 * w i₀)
        dsimp only [t]; nlinarith
      refine ⟨WithLp.toLp 2 fun i ↦ if i = i₀ then t else w i, fun i ↦ ?_, ?_⟩
      · by_cases h0 : i = i₀ <;> [simp [h0, ht_ge0, ht_le1]; simpa [h0] using hw i]
      · ext i
        by_cases h0 : i = i₀
        · subst h0
          change (if i₀ = i₀ then t else w i₀) +
            (1 / 2 : ℝ) * (if i₀ = i₀ then t else w i₀) ^ 2 = w i₀
          rw [ite_eq_left rfl, ht_eq]
        · simp [h0, i₀]
  have hvol_target : volume.real (nonlinearCubeShearMap hn '' closure Ω_set) = (3 / 2 : ℝ) := by
    rw [himg_cl]
    let f_pi : Fin n → Set ℝ := fun i ↦ if i = i₀ then Icc (0 : ℝ) (3 / 2) else Icc (0 : ℝ) 1
    have hpre_T : Target_cl = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' Set.pi Set.univ f_pi := by
      ext w; simp [Target_cl, f_pi]
    have hmeas_pi : MeasurableSet (Set.pi Set.univ f_pi) :=
      MeasurableSet.univ_pi fun i ↦ by dsimp only [f_pi]; split_ifs <;> exact measurableSet_Icc
    have hmp_ofLp : MeasurePreserving (@WithLp.ofLp 2 (Fin n → ℝ)) volume volume :=
      PiLp.volume_preserving_ofLp (Fin n)
    have hvol_T : volume Target_cl = ENNReal.ofReal (3 / 2 : ℝ) := by
      rw [hpre_T, hmp_ofLp.measure_preimage hmeas_pi.nullMeasurableSet,
        volume_pi_pi, Finset.prod_eq_single i₀]
      · simp [f_pi, Real.volume_Icc]
      · intro i _ hi; simp [f_pi, hi, Real.volume_Icc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [measureReal_def, hvol_T, ENNReal.toReal_ofReal (by positivity)]
  obtain ⟨T, _, hT_prec, _, _, hT_bdy, _⟩ :=
    existsUnique_isCompactOperator_toBoundedContinuousFunction (Ω := Ω) hn hconv hbdd hp
      hptop
  have hmap_cont : Continuous (nonlinearCubeShearMap hn) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (hcoord_smooth i).continuous)
  have hT_eq_map : ∀ z : closure Ω_set, T y z = nonlinearCubeShearMap hn z.1 :=
    congrFun <| hopen.ext_closure_of_ae_eq (μ := volume) (T y).continuous
      (hmap_cont.comp continuous_subtype_val)
      (Eventually.of_forall fun x hxΩ ↦ (hT_prec y x hxΩ).trans (hy_prec x hxΩ))
  have hrange_T : Set.range (T y) = nonlinearCubeShearMap hn '' closure Ω_set := by
    ext w; constructor
    · rintro ⟨z, hwz⟩
      exact ⟨z.1, z.2, hwz ▸ (hT_eq_map z).symm⟩
    · rintro ⟨x, hx, hwx⟩
      exact ⟨⟨x, hx⟩, (hT_eq_map ⟨x, hx⟩).trans hwx⟩
  have harea1 := lintegral_comp_preciseRep_mul_abs_det_jacobianMatrix hp hptop y
    (f := 1) measurable_const
  simp only [Pi.one_apply, one_mul] at harea1
  have hdet_nn : ∀ᵐ x ∂volume.restrict Ω_set, 0 ≤ (jacobianMatrix y x).det := by
    filter_upwards [hdet_ae, ae_restrict_mem hopen.measurableSet] with x hx hxΩ
    rw [hx]; linarith [(hxΩ i₀).1]
  have hdet_int : IntegrableOn (fun x ↦ (jacobianMatrix y x).det) Ω_set volume :=
    integrableOn_det_jacobianMatrix (Ω := Ω) hn hbdd hp.le y
  have hlint_lhs :
      ∫⁻ x in Ω_set, ENNReal.ofReal |(jacobianMatrix y x).det| =
        ENNReal.ofReal (∫ x in Ω_set, (jacobianMatrix y x).det) := by
    rw [lintegral_congr_ae (hdet_nn.mono fun _ hx ↦ by rw [abs_of_nonneg hx]),
      ← ofReal_integral_eq_lintegral_ofReal hdet_int hdet_nn]
  obtain ⟨_, hdiff0, hvol_eq⟩ := hT_bdy y
  have hvol_eq' : volume (Set.range (T y)) = volume (preciseRep y '' Ω_set) := hvol_eq
  have hnull_img :=
    nullMeasurableSet_image_preciseRep_of_bdy (Ω := Ω) hbdd y (T y) (hT_prec y) hdiff0
  have hae_one : ∀ᵐ v ∂volume.restrict (preciseRep y '' Ω_set),
      ((preciseRep y ⁻¹' {v} ∩ Ω_set).encard : ℝ≥0∞) = 1 := by
    filter_upwards [(ae_restrict_iff'₀ hnull_img).2 (Eventually.of_forall fun _ ↦ id)]
      with v hv
    obtain ⟨x, hxΩ, hvx⟩ := hv
    have henc : (preciseRep y ⁻¹' {v} ∩ Ω_set).encard = 1 := by
      refine Set.encard_eq_one.2 ⟨x, ?_⟩
      ext z; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨hz1, hz2⟩ ↦ hinj_cl (subset_closure hz2) (subset_closure hxΩ)
        ((hy_prec z hz2).symm.trans (hz1.trans (hvx.symm.trans (hy_prec x hxΩ)))),
        fun h ↦ h ▸ ⟨hvx, hxΩ⟩⟩
    simp [henc]
  have harea1' : ∫⁻ x in Ω_set, ENNReal.ofReal |(jacobianMatrix y x).det| =
      ∫⁻ v in preciseRep y '' Ω_set,
        ((preciseRep y ⁻¹' {v} ∩ Ω_set).encard : ℝ≥0∞) := harea1
  rw [hlint_lhs, lintegral_congr_ae hae_one, setLIntegral_one, ← hvol_eq', hrange_T] at harea1'
  have hint_eq_32 : ∫ x in Ω_set, (jacobianMatrix y x).det = (3 / 2 : ℝ) := by
    have htoR := congrArg ENNReal.toReal harea1'
    rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hdet_nn), ← measureReal_def,
      hvol_target] at htoR
  refine ⟨hopen, ⟨hconv, hbdd, hne, y, ?_, hdet_ae, hint_eq_32, hvol_target, hinj_cl⟩⟩
  exact fun x hx ↦ hy_prec x hx

/-- Smooth planar polar double-cover map $y(r, \theta) = (r \cos \theta, r \sin \theta)$ on
$\mathbb{R}^2$. -/
def polarDoubleCoverMap (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 * Real.cos (x 1), x 0 * Real.sin (x 1)]

/-- Definitional unfolding of `PaperLib.NonlinearElasticity.polarDoubleCoverMap`. -/
lemma polarDoubleCoverMap_def (x : EuclideanSpace ℝ (Fin 2)) :
    polarDoubleCoverMap x =
      WithLp.toLp 2 ![x 0 * Real.cos (x 1), x 0 * Real.sin (x 1)] := by
  rfl

/-- First coordinate of `PaperLib.NonlinearElasticity.polarDoubleCoverMap`. -/
@[simp, grind =]
lemma polarDoubleCoverMap_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    polarDoubleCoverMap x 0 = x 0 * Real.cos (x 1) := by
  rfl

/-- Second coordinate of `PaperLib.NonlinearElasticity.polarDoubleCoverMap`. -/
@[simp, grind =]
lemma polarDoubleCoverMap_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    polarDoubleCoverMap x 1 = x 0 * Real.sin (x 1) := by
  rfl

/-- **Sharpness of the Ciarlet–Nečas inequality (planar polar double-cover counterexample)**:
on the nonempty bounded convex open rectangle $\Omega = (1, 2) \times (0, 3\pi) \subset
\mathbb{R}^2$ with $2 < p < \infty$, `polarDoubleCoverMap` defines a Sobolev deformation
$y \in W^{1,p}(\Omega; \mathbb{R}^2)$ whose Jacobian determinant is strictly positive on $\Omega$
($\det \nabla y(r, \theta) = r \ge 1 > 0$ a.e. on $\Omega$), yet violates the Ciarlet–Nečas
inequality for its continuous boundary extension $T_y \in C(\overline{\Omega}; \mathbb{R}^2)$
($\int_\Omega \det \nabla y = \frac{9\pi}{2} > 3\pi = \mathrm{vol}(T_y(\overline{\Omega}))$)
and fails almost-everywhere injectivity on $\Omega$. -/
theorem exists_w1pVec_polarDoubleCover_not_ae_injective
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (2 : ℝ≥0∞) < p) (hptop : p ≠ ⊤) :
    let Ω_set : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Ioo (1 : ℝ) 2 ∧ x 1 ∈ Ioo (0 : ℝ) (3 * Real.pi)}
    ∃ (hopen : IsOpen Ω_set),
      Convex ℝ Ω_set ∧ IsBounded Ω_set ∧ Ω_set.Nonempty ∧
      ∃ y : W1pVec volume ⟨Ω_set, hopen⟩ p 2,
        (∀ x ∈ Ω_set, preciseRep y x = polarDoubleCoverMap x) ∧
        (∀ᵐ x ∂volume.restrict Ω_set,
          (jacobianMatrix y x).det = x 0 ∧ 0 < (jacobianMatrix y x).det) ∧
        (∃ Ty : closure Ω_set →ᵇ EuclideanSpace ℝ (Fin 2),
          (∀ᵐ x ∂volume, ∀ hx : x ∈ Ω_set, Ty ⟨x, subset_closure hx⟩ = W1pVec.value y x) ∧
          Set.range Ty = polarDoubleCoverMap '' closure Ω_set) ∧
        volume.real (polarDoubleCoverMap '' closure Ω_set) = 3 * Real.pi ∧
        ∫ x in Ω_set, (jacobianMatrix y x).det = (9 / 2 : ℝ) * Real.pi ∧
        volume.real (polarDoubleCoverMap '' closure Ω_set) <
          ∫ x in Ω_set, (jacobianMatrix y x).det ∧
        (¬ ∃ S ⊆ Ω_set, volume (Ω_set \ S) = 0 ∧ Set.InjOn polarDoubleCoverMap S) := by
  intro Ω_set
  have hpi : 0 < Real.pi := Real.pi_pos
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let homeo := (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).symm
  let box_open : Set (Fin 2 → ℝ) :=
    Set.pi Set.univ (fun i : Fin 2 ↦ if i = 0 then Ioo (1 : ℝ) 2 else Ioo (0 : ℝ) (3 * Real.pi))
  let box_closed : Set (Fin 2 → ℝ) :=
    Set.pi Set.univ (fun i : Fin 2 ↦ if i = 0 then Icc (1 : ℝ) 2 else Icc (0 : ℝ) (3 * Real.pi))
  have h1 : Ω_set = homeo '' box_open := by
    ext x; refine ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ ?_, homeo.apply_symm_apply x⟩,
      fun ⟨f, hf, hfx⟩ ↦ hfx ▸ ⟨hf 0 trivial, hf 1 trivial⟩⟩
    fin_cases i <;> [exact hx.1; exact hx.2]
  let K_cl : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Icc (1 : ℝ) 2 ∧ x 1 ∈ Icc (0 : ℝ) (3 * Real.pi)}
  have h2 : K_cl = homeo '' box_closed := by
    ext x; refine ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ ?_, homeo.apply_symm_apply x⟩,
      fun ⟨f, hf, hfx⟩ ↦ hfx ▸ ⟨hf 0 trivial, hf 1 trivial⟩⟩
    fin_cases i <;> [exact hx.1; exact hx.2]
  have hopen : IsOpen Ω_set :=
    (isOpen_Ioo.preimage P0.continuous).inter (isOpen_Ioo.preimage P1.continuous)
  have hconv : Convex ℝ Ω_set := fun x hx z hz a b ha hb hab ↦
    ⟨convex_Ioo 1 2 hx.1 hz.1 ha hb hab, convex_Ioo 0 (3 * Real.pi) hx.2 hz.2 ha hb hab⟩
  have hK_cpt : IsCompact K_cl := by
    rw [h2]
    exact (isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc).image homeo.continuous
  have hbdd : IsBounded Ω_set :=
    hK_cpt.isBounded.subset fun x hx ↦ ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
  have hne : Ω_set.Nonempty := by
    let p₀ : EuclideanSpace ℝ (Fin 2) := euclideanSingleL 0 (3 / 2 : ℝ) + euclideanSingleL 1 Real.pi
    have hp0 : p₀ 0 = 3 / 2 := by simp [p₀, euclideanSingleL_apply]
    have hp1 : p₀ 1 = Real.pi := by simp [p₀, euclideanSingleL_apply]
    refine ⟨p₀, ?_, ?_⟩
    · rw [hp0]; norm_num
    · rw [hp1]; exact ⟨hpi, by linarith⟩
  have hcl_eq : closure Ω_set = K_cl := by
    rw [h1, h2, ← homeo.image_closure, closure_pi_set]
    congr 1; ext f; simp only [mem_univ_pi]
    refine forall_congr' fun i ↦ ?_
    by_cases hi : i = 0
    · simp [hi, closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]
    · simp [hi, closure_Ioo (by positivity : (0 : ℝ) < 3 * Real.pi).ne]
  have hcoord_smooth : ∀ i : Fin 2, ContDiff ℝ 1 (fun x ↦ polarDoubleCoverMap x i) := fun i ↦ by
    fin_cases i
    · exact P0.contDiff.mul (Real.contDiff_cos.comp P1.contDiff)
    · exact P0.contDiff.mul (Real.contDiff_sin.comp P1.contDiff)
  obtain ⟨y, hy_prec, hy_grad⟩ :=
    smooth_map_to_w1pVec (Ω := ⟨Ω_set, hopen⟩) (p := p) hK_cpt (hcl_eq ▸ subset_closure)
      hcoord_smooth
  have hfd0 : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun w ↦ polarDoubleCoverMap w 0)
        (Real.cos (x 1) • P0 - (x 0 * Real.sin (x 1)) • P1) x := fun x ↦ by
    have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) P0 x := P0.hasFDerivAt
    have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) P1 x := P1.hasFDerivAt
    refine (hp0.mul ((Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x hp1)).congr_fderiv ?_
    ext v
    change x 0 * (-Real.sin (x 1) * v 1) + Real.cos (x 1) * v 0 =
      Real.cos (x 1) * v 0 - x 0 * Real.sin (x 1) * v 1
    ring
  have hfd1 : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun w ↦ polarDoubleCoverMap w 1)
        (Real.sin (x 1) • P0 + (x 0 * Real.cos (x 1)) • P1) x := fun x ↦ by
    have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) P0 x := P0.hasFDerivAt
    have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) P1 x := P1.hasFDerivAt
    refine (hp0.mul ((Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x hp1)).congr_fderiv ?_
    ext v
    change x 0 * (Real.cos (x 1) * v 1) + Real.sin (x 1) * v 0 =
      Real.sin (x 1) * v 0 + x 0 * Real.cos (x 1) * v 1
    ring
  have hdet_ae : ∀ᵐ x ∂volume.restrict Ω_set,
      (jacobianMatrix y x).det = x 0 ∧ 0 < (jacobianMatrix y x).det := by
    filter_upwards [hy_grad, ae_restrict_mem hopen.measurableSet] with x hx hxΩ
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hg00 : ∇ (fun w ↦ polarDoubleCoverMap w 0) x 0 = Real.cos (x 1) := by
      rw [gradient_coord_eq_of_hasFDerivAt (hfd0 x) 0]
      simp [P0, P1, sub_apply, smul_apply, euclideanSingleL_apply, h10]
    have hg01 : ∇ (fun w ↦ polarDoubleCoverMap w 0) x 1 = -(x 0 * Real.sin (x 1)) := by
      rw [gradient_coord_eq_of_hasFDerivAt (hfd0 x) 1]
      simp [P0, P1, sub_apply, smul_apply, euclideanSingleL_apply, h10.symm]
    have hg10 : ∇ (fun w ↦ polarDoubleCoverMap w 1) x 0 = Real.sin (x 1) := by
      rw [gradient_coord_eq_of_hasFDerivAt (hfd1 x) 0]
      simp [P0, P1, add_apply, smul_apply, euclideanSingleL_apply, h10]
    have hg11 : ∇ (fun w ↦ polarDoubleCoverMap w 1) x 1 = x 0 * Real.cos (x 1) := by
      rw [gradient_coord_eq_of_hasFDerivAt (hfd1 x) 1]
      simp [P0, P1, add_apply, smul_apply, euclideanSingleL_apply, h10.symm]
    have hdet_x : (jacobianMatrix y x).det = x 0 := by
      rw [Matrix.det_fin_two]
      simp only [jacobianMatrix_apply, hx 0, hx 1, hg00, hg01, hg10, hg11]
      linear_combination x 0 * Real.cos_sq_add_sin_sq (x 1)
    exact ⟨hdet_x, hdet_x ▸ zero_lt_one.trans hxΩ.1.1⟩
  have himg_annulus : polarDoubleCoverMap '' closure Ω_set =
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \
        ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [hcl_eq]; ext w; constructor
    · rintro ⟨x, hx, rfl⟩
      have hnorm_sq : ‖polarDoubleCoverMap x‖ ^ 2 = (x 0) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, polarDoubleCoverMap_apply_zero, polarDoubleCoverMap_apply_one]
        linear_combination (x 0) ^ 2 * Real.cos_sq_add_sin_sq (x 1)
      have hnorm_eq : ‖polarDoubleCoverMap x‖ = x 0 := by
        nlinarith [norm_nonneg (polarDoubleCoverMap x), zero_le_one.trans hx.1.1]
      simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, hnorm_eq, not_lt]
      exact ⟨hx.1.2, hx.1.1⟩
    · rintro ⟨hw2, hw1⟩
      simp only [mem_closedBall, mem_ball, dist_zero_right, not_lt] at hw2 hw1
      set r := ‖w‖
      have hr_pos : 0 < r := zero_lt_one.trans_le hw1
      let z : ℂ := ⟨w 0, w 1⟩
      have hz_norm : ‖z‖ = r := by
        have h1 : Complex.normSq z = r ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
            sq_abs, sq_abs]
          simp [z, Complex.normSq_apply, sq]
        rw [Complex.norm_def, h1, Real.sqrt_sq hr_pos.le]
      set θ₀ : ℝ := Complex.arg z
      set θ : ℝ := if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
      have hθ_range : θ ∈ Icc (0 : ℝ) (3 * Real.pi) := by
        dsimp only [θ]; split_ifs with h0
        · exact ⟨h0, by linarith [Complex.arg_le_pi z]⟩
        · exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith [Complex.arg_le_pi z]⟩
      have hcos_θ : Real.cos θ = Real.cos θ₀ := by
        dsimp only [θ]; split_ifs <;> [rfl; exact Real.cos_add_two_pi θ₀]
      have hsin_θ : Real.sin θ = Real.sin θ₀ := by
        dsimp only [θ]; split_ifs <;> [rfl; exact Real.sin_add_two_pi θ₀]
      let x_wit : EuclideanSpace ℝ (Fin 2) := euclideanSingleL 0 r + euclideanSingleL 1 θ
      have hx0 : x_wit 0 = r := by simp [x_wit, euclideanSingleL_apply]
      have hx1 : x_wit 1 = θ := by simp [x_wit, euclideanSingleL_apply]
      refine ⟨x_wit, ⟨by rw [hx0]; exact ⟨hw1, hw2⟩, by rw [hx1]; exact hθ_range⟩, ?_⟩
      ext i; fin_cases i
      · change polarDoubleCoverMap x_wit 0 = w 0
        rw [polarDoubleCoverMap_apply_zero, hx0, hx1, hcos_θ, ← hz_norm]
        exact Complex.norm_mul_cos_arg z
      · change polarDoubleCoverMap x_wit 1 = w 1
        rw [polarDoubleCoverMap_apply_one, hx0, hx1, hsin_θ, ← hz_norm]
        exact Complex.norm_mul_sin_arg z
  have hvol_annulus : volume.real (polarDoubleCoverMap '' closure Ω_set) = 3 * Real.pi := by
    rw [himg_annulus]
    have hsub_b : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
    have hvol_diff :
        volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \
          ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = ENNReal.ofReal (3 * Real.pi) := by
      rw [measure_sdiff hsub_b isOpen_ball.nullMeasurableSet measure_ball_lt_top.ne,
        EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_ball_fin_two,
        ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1; ring
    rw [measureReal_def, hvol_diff, ENNReal.toReal_ofReal (by positivity)]
  have hint_val : ∫ x in Ω_set, (jacobianMatrix y x).det = (9 / 2 : ℝ) * Real.pi := by
    rw [integral_congr_ae (hdet_ae.mono fun _ hx ↦ hx.1)]
    let e_fin2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
    have hmp_fin2 : MeasurePreserving e_fin2 volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
        (volume_preserving_finTwoArrow ℝ)
    have he_fst : ∀ x : EuclideanSpace ℝ (Fin 2), (e_fin2 x).1 = x 0 := fun _ ↦ rfl
    have he_snd : ∀ x : EuclideanSpace ℝ (Fin 2), (e_fin2 x).2 = x 1 := fun _ ↦ rfl
    have hpre_rect : Ω_set = e_fin2 ⁻¹' (Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) (3 * Real.pi)) := by
      ext x; simp [Ω_set, mem_prod, he_fst, he_snd]
    have hfun_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) = fun x ↦ (e_fin2 x).1 := by
      ext x; exact (he_fst x).symm
    rw [hfun_eq, hpre_rect, hmp_fin2.setIntegral_preimage_emb e_fin2.measurableEmbedding
      (fun p : ℝ × ℝ ↦ p.1) (Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) (3 * Real.pi)),
      Measure.volume_eq_prod]
    have hmul_int : ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) (3 * Real.pi), p.1 ∂volume.prod volume =
        (∫ r in Ioo (1 : ℝ) 2, r) * ∫ _θ in Ioo (0 : ℝ) (3 * Real.pi), (1 : ℝ) := by
      have := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (fun r : ℝ ↦ r) (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (1 : ℝ) 2) (Ioo (0 : ℝ) (3 * Real.pi))
      simpa using this
    rw [hmul_int]
    have hint1 : ∫ r in Ioo (1 : ℝ) 2, r = (3 / 2 : ℝ) := by
      rw [restrict_Ioo_eq_restrict_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num), integral_id]
      norm_num
    have hint2 : ∫ _θ in Ioo (0 : ℝ) (3 * Real.pi), (1 : ℝ) = 3 * Real.pi := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by positivity),
        sub_zero]
    rw [hint1, hint2]; ring
  have hnot_inj : ¬ ∃ S ⊆ Ω_set, volume (Ω_set \ S) = 0 ∧ Set.InjOn polarDoubleCoverMap S := by
    rintro ⟨S, _, hS_null, hS_inj⟩
    let U₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Ioo (1 : ℝ) 2 ∧ x 1 ∈ Ioo (0 : ℝ) Real.pi}
    let shift : EuclideanSpace ℝ (Fin 2) := euclideanSingleL 1 (2 * Real.pi)
    let τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x + shift
    have hshift0 : shift 0 = 0 := by simp [shift, euclideanSingleL_apply]
    have hshift1 : shift 1 = 2 * Real.pi := by simp [shift, euclideanSingleL_apply]
    have hU₁_sub : U₁ ⊆ Ω_set := fun x hx ↦ ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
    have hτU₁_sub : τ '' U₁ ⊆ Ω_set := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨by simpa [τ, hshift0] using hx.1, ?_⟩
      simp only [τ, PiLp.add_apply, hshift1, mem_Ioo]
      exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have hU₁_open : IsOpen U₁ :=
      (isOpen_Ioo.preimage P0.continuous).inter (isOpen_Ioo.preimage P1.continuous)
    have hU₁_ne : U₁.Nonempty := by
      let q₀ : EuclideanSpace ℝ (Fin 2) :=
        euclideanSingleL 0 (3 / 2 : ℝ) + euclideanSingleL 1 (Real.pi / 2)
      have hq0 : q₀ 0 = 3 / 2 := by simp [q₀, euclideanSingleL_apply]
      have hq1 : q₀ 1 = Real.pi / 2 := by simp [q₀, euclideanSingleL_apply]
      refine ⟨q₀, ?_, ?_⟩
      · rw [hq0]; norm_num
      · rw [hq1]; exact ⟨by positivity, by linarith⟩
    have hU₁_pos : 0 < volume U₁ := hU₁_open.measure_pos volume hU₁_ne
    have hdiff1_null : volume (U₁ \ S) = 0 :=
      measure_mono_null (sdiff_subset_sdiff_left hU₁_sub) hS_null
    have hmp_τ : MeasurePreserving τ volume volume := measurePreserving_add_right volume shift
    have hdiff2_null : volume (U₁ \ (τ ⁻¹' S)) = 0 := by
      have hsub_pre : U₁ \ (τ ⁻¹' S) ⊆ τ ⁻¹' (Ω_set \ S) := fun x hx ↦
        ⟨hτU₁_sub ⟨x, hx.1, rfl⟩, hx.2⟩
      refine measure_mono_null hsub_pre ?_
      refine measure_mono_null (preimage_mono (subset_toMeasurable volume (Ω_set \ S))) ?_
      rw [hmp_τ.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
        measure_toMeasurable]
      exact hS_null
    have hgood_ne : (U₁ ∩ S ∩ (τ ⁻¹' S)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hU₁_cov : U₁ ⊆ (U₁ \ S) ∪ (U₁ \ (τ ⁻¹' S)) := fun x hx ↦ by
        by_cases hxS : x ∈ S
        · by_cases hτS : x ∈ τ ⁻¹' S
          · exfalso
            have hmem : x ∈ U₁ ∩ S ∩ (τ ⁻¹' S) := ⟨⟨hx, hxS⟩, hτS⟩
            rw [hempty] at hmem
            exact hmem
          · exact Or.inr ⟨hx, hτS⟩
        · exact Or.inl ⟨hx, hxS⟩
      exact hU₁_pos.ne' (measure_mono_null hU₁_cov (measure_union_null hdiff1_null hdiff2_null))
    obtain ⟨z, ⟨_, hzS⟩, hτzS⟩ := hgood_ne
    have hy_eq : polarDoubleCoverMap (τ z) = polarDoubleCoverMap z := by
      ext i; fin_cases i
      · simp [τ, hshift0, hshift1, Real.cos_add_two_pi]
      · simp [τ, hshift0, hshift1, Real.sin_add_two_pi]
    have h1eq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hS_inj hτzS hzS hy_eq)
    simp only [τ, PiLp.add_apply, hshift1] at h1eq
    linarith
  obtain ⟨T, hT_ae, hT_prec, _, _, _, _⟩ :=
    existsUnique_isCompactOperator_toBoundedContinuousFunction (Ω := ⟨Ω_set, hopen⟩)
      (by decide : 0 < 2) hconv hbdd hp hptop
  have hmap_cont : Continuous polarDoubleCoverMap :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (hcoord_smooth i).continuous)
  have hT_eq_map : ∀ z : closure Ω_set, T y z = polarDoubleCoverMap z.1 :=
    congrFun <| hopen.ext_closure_of_ae_eq (μ := volume) (T y).continuous
      (hmap_cont.comp continuous_subtype_val)
      (Eventually.of_forall fun x hxΩ ↦ (hT_prec y x hxΩ).trans (hy_prec x hxΩ))
  have hTy_range : Set.range (T y) = polarDoubleCoverMap '' closure Ω_set := by
    ext w; constructor
    · rintro ⟨z, hwz⟩; exact ⟨z.1, z.2, hwz ▸ (hT_eq_map z).symm⟩
    · rintro ⟨x, hx, hwx⟩; exact ⟨⟨x, hx⟩, (hT_eq_map ⟨x, hx⟩).trans hwx⟩
  exact ⟨hopen, hconv, hbdd, hne, y, hy_prec, hdet_ae, ⟨T y, hT_ae y, hTy_range⟩,
    hvol_annulus, hint_val, by rw [hvol_annulus, hint_val]; linarith, hnot_inj⟩

end AreaWitnesses

end PaperLib.NonlinearElasticity
