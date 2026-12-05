/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Smooth Density and Extension in $W^{1,r}$ on Bounded Lipschitz Domains in $\mathbb{R}^n$

This module establishes globally smooth compactly supported density
$C_c^\infty(\mathbb{R}^n) \hookrightarrow W^{1,r}(D)$ and bounded linear Sobolev extension
$W^{1,r}(D) \to W^{1,r}(\mathbb{R}^n)$ for arbitrary bounded Lipschitz domains
$D \subseteq \mathbb{R}^n$ ($n \ge 1$) and $1 \le r < \infty$, together with the coordinate-wise
characterization of weak Fr\'echet derivatives on open subsets of $\mathbb{R}^n$. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Analysis.Sobolev.hasWeakFDerivOn_of_coord_weak_deriv`: equivalence between
  coordinate-wise distributional partial derivatives and `TauCeti.HasWeakFDerivOn` on any open
  subset of $\mathbb{R}^n$.
* `PaperLib.Analysis.Sobolev.exists_w1p_of_coord_weak_deriv`: constructs a `TauCeti.W1p` element
  directly on an open subset of $\mathbb{R}^n$ from $L^r$ coordinate weak derivatives.
* `PaperLib.Analysis.Sobolev.exists_w1p_extension_lipschitzDomain`: bounded linear
  nonnegativity-preserving extension operator $W^{1,r}(D) \to W^{1,r}(\mathbb{R}^n)$ on any bounded
  Lipschitz domain $D \subseteq \mathbb{R}^n$.
* `PaperLib.Analysis.Sobolev.exists_smooth_approx_w1p_lipschitzDomain`: $C_c^\infty(\mathbb{R}^n)$
  approximation in $W^{1,r}(D)$ for any bounded Lipschitz domain $D \subseteq \mathbb{R}^n$ and
  $1 \le r < \infty$ from `TauCeti.HasWeakFDerivOn`.
* `PaperLib.Analysis.Sobolev.exists_smooth_approx_w1p_coord_lipschitzDomain`:
  $C_c^\infty(\mathbb{R}^n)$ approximation in $W^{1,r}(D)$ directly from coordinate weak partial
  derivatives.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics **19**,
  American Mathematical Society, 2010, doi:10.1090/gsm/019.
* W. P. Ziemer, *Weakly Differentiable Functions: Sobolev Spaces and Functions of Bounded
  Variation*, Graduate Texts in Mathematics **120**, Springer, 1989,
  doi:10.1007/978-1-4612-1015-3.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  Mathematical Series **30**, Princeton University Press, 1970, ISBN 978-0-691-08079-6.
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

private abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

private abbrev ProdEuc (n : ℕ) : Type := WithLp 2 (ℝ × Euc (n - 1))

private lemma fact_one_le_ofReal {r : ℝ} (hr : 1 ≤ r) : Fact (1 ≤ ENNReal.ofReal r) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr⟩

private lemma memLp_locallyIntegrableOn_open {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    {μ : Measure E} [IsLocallyFiniteMeasure μ] {U : Set E} (hU : IsOpen U) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : E → F} (hf : MemLp f p (μ.restrict U)) : LocallyIntegrableOn f U μ :=
  fun x hx ↦ by
    obtain ⟨t, ht, hint⟩ := hf.locallyIntegrable hp x
    obtain ⟨s, hst, hs_open, hxs⟩ := _root_.mem_nhds_iff.mp ht
    refine ⟨s ∩ U, nhdsWithin_le_nhds ((hs_open.inter hU).mem_nhds ⟨hxs, hx⟩), ?_⟩
    have h1 : IntegrableOn f s (μ.restrict U) := hint.mono_set hst
    rwa [IntegrableOn, Measure.restrict_restrict hs_open.measurableSet] at h1

/-! ### Coordinate-Splitting Isometry $\mathbb{R}^n \simeq \mathbb{R} \times \mathbb{R}^{n-1}$ -/

private def eucSplitEquiv {n : ℕ} (hn : 0 < n) : Euc n ≃ₗᵢ[ℝ] ProdEuc n where
  toFun x := WithLp.toLp 2 (verticalCoord x, tangentialCoord x)
  invFun y := @euclideanSplitJoin n y.snd y.fst
  left_inv x := euclideanSplitJoin_tangentialCoord_verticalCoord x
  right_inv y := by
    apply (WithLp.ext_iff _).2
    exact Prod.ext (verticalCoord_euclideanSplitJoin hn y.snd y.fst)
      (tangentialCoord_euclideanSplitJoin y.snd y.fst)
  map_add' x y := by
    apply (WithLp.ext_iff _).2
    exact Prod.ext (verticalCoord_add x y) (tangentialCoord_add x y)
  map_smul' c x := by
    apply (WithLp.ext_iff _).2
    refine Prod.ext ?_ ?_
    · change verticalCoord (c • x) = c • verticalCoord x
      simp [verticalCoord_apply_of_pos hn]
    · change tangentialCoord (c • x) = c • tangentialCoord x
      ext i; simp [tangentialCoord_apply]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    have hsq := norm_sq_euclideanSplitJoin hn (tangentialCoord x) (verticalCoord x)
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
    change ‖verticalCoord x‖ ^ 2 + ‖tangentialCoord x‖ ^ 2 = ‖x‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]; linarith

private lemma eucSplitEquiv_fst {n : ℕ} (hn : 0 < n) (x : Euc n) :
    (eucSplitEquiv hn x).fst = verticalCoord x := rfl

private lemma eucSplitEquiv_snd {n : ℕ} (hn : 0 < n) (x : Euc n) :
    (eucSplitEquiv hn x).snd = tangentialCoord x := rfl

private lemma eucSplitEquiv_symm_apply {n : ℕ} (hn : 0 < n) (y : ProdEuc n) :
    (eucSplitEquiv hn).symm y = @euclideanSplitJoin n y.snd y.fst := rfl

private lemma mem_normalCylinder_eucSplitEquiv_iff {n : ℕ} (hn : 0 < n) {r₀ M : ℝ} {y : Euc n} :
    eucSplitEquiv hn y ∈ normalCylinder ((2 * M + 2) * r₀) r₀ ↔ y ∈ boundaryCylinder n r₀ M := by
  rw [mem_normalCylinder, mem_boundaryCylinder]
  simp only [eucSplitEquiv_fst, eucSplitEquiv_snd, abs_lt]
  tauto

private lemma isLipschitzDomainWith_image_eucSplitEquiv {n : ℕ} {D : Set (Euc n)} {r₀ M : ℝ}
    (hL : HasLipschitzBoundary r₀ M D) :
    (eucSplitEquiv (hasLipschitzBoundary_iff.mp hL).1 '' D).IsLipschitzDomainWith
      (Real.toNNReal M) := by
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hn, hr₀, hM, hopen, hcharts⟩
  let e := eucSplitEquiv hn
  refine (Set.isLipschitzDomainWith_iff ..).mpr ⟨e.toHomeomorph.isOpenMap D hopen, fun x hx ↦ ?_⟩
  have hfr : e.symm x ∈ frontier D := by
    have hpre : frontier (e '' D) = e '' frontier D := by
      simpa using (e.toHomeomorph.image_frontier D).symm
    rw [hpre] at hx
    rcases hx with ⟨z, hz, rfl⟩
    simpa using hz
  obtain ⟨C, hcent, h0, hlip, hmatch⟩ := hcharts (e.symm x) hfr
  let eAff : ProdEuc n ≃ᵃⁱ[ℝ] ProdEuc n :=
    e.symm.toAffineIsometryEquiv.trans
      ((AffineIsometryEquiv.vaddConst ℝ (-C.center)).trans
        (C.rotation.toAffineIsometryEquiv.trans e.toAffineIsometryEquiv))
  have he_apply : ∀ w, eAff w = e (C.toCoord (e.symm w)) := fun w ↦ by
    simp [eAff, BoundaryGraphChart.toCoord_apply, vadd_eq_add, sub_eq_add_neg]
  have he_symm_apply : ∀ z, eAff.symm z = e (C.fromCoord (e.symm z)) := fun z ↦ by
    apply eAff.injective
    rw [AffineIsometryEquiv.apply_symm_apply, he_apply, LinearIsometryEquiv.symm_apply_apply,
      BoundaryGraphChart.toCoord_fromCoord, LinearIsometryEquiv.apply_symm_apply]
  have hex : eAff x = 0 := by
    rw [he_apply, ← hcent]; simp [BoundaryGraphChart.toCoord_apply]
  refine (Set.isLipschitzDomainAtWith_iff ..).mpr ⟨eAff, C.profile, (2 * M + 2) * r₀, r₀, hex, ?_⟩
  rw [Set.isLipschitzChartWith_iff]
  refine ⟨by positivity, hr₀, h0, ?_, fun z hz ↦ ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le] using hlip a b
  · rw [he_symm_apply, e.injective.mem_set_image]
    have hcyl : e.symm z ∈ boundaryCylinder n r₀ M := by
      rwa [← mem_normalCylinder_eucSplitEquiv_iff hn, LinearIsometryEquiv.apply_symm_apply]
    rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨h1, _⟩
    have h1z := Set.ext_iff.mp h1 (e.symm z)
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hcyl, and_true, true_and] at h1z
    simpa [e, eucSplitEquiv_symm_apply, verticalCoord_euclideanSplitJoin hn] using h1z

private lemma measurePreserving_restrict_image {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) {D : Set E₁} (hD : IsOpen D) :
    MeasurePreserving e (volume.restrict D) (volume.restrict (e '' D)) := by
  have hpre : e ⁻¹' (e '' D) = D := Set.preimage_image_eq D e.injective
  have hopen : IsOpen (e '' D) := e.toHomeomorph.isOpenMap D hD
  have h := e.measurePreserving.restrict_preimage hopen.measurableSet
  rwa [hpre] at h

private lemma measurePreserving_symm_restrict_image {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) {D : Set E₁} (hD : IsOpen D) :
    MeasurePreserving e.symm (volume.restrict (e '' D)) (volume.restrict D) := by
  have hpre : e.symm ⁻¹' D = e '' D := by
    ext y; refine ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩; simpa using hx
  rw [← hpre]; exact e.symm.measurePreserving.restrict_preimage hD.measurableSet

/-! ### Section 1: Coordinate Weak Derivatives and Weak Fr\'echet Derivatives -/

/-- Coordinate-wise distributional partial derivatives on an open subset $D \subseteq \mathbb{R}^n$
yield the weak Fr\'echet derivative `TauCeti.HasWeakFDerivOn`. -/
theorem hasWeakFDerivOn_of_coord_weak_deriv {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_loc : LocallyIntegrableOn f D volume) (hg_loc : LocallyIntegrableOn g D volume)
    (hweak : ∀ (k : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      HasCompactSupport φ → ContDiff ℝ ∞ φ → tsupport φ ⊆ D →
      ∫ x in D, f x * fderiv ℝ φ x (EuclideanSpace.single k 1) = -∫ x in D, g x k * φ x) :
    HasWeakFDerivOn (volume : Measure (EuclideanSpace ℝ (Fin n))) ⟨D, hD⟩ f
      (fun x ↦ innerSL ℝ (g x)) := by
  rw [TauCeti.hasWeakFDerivOn_iff]; intro v
  have hloc_g : LocallyIntegrableOn (fun x ↦ (innerSL ℝ (g x)) v) D volume :=
    ((ContinuousLinearMap.apply ℝ ℝ v).comp
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin n)))).locallyIntegrableOn_comp hg_loc
  rw [TauCeti.hasWeakLineDerivOn_iff hf_loc hloc_g]
  intro φ hφ_cd hφ_cs hφ_ts
  have hv_eq : v = ∑ k : Fin n, v k • EuclideanSpace.single k (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hline (x : EuclideanSpace ℝ (Fin n)) :
      lineDeriv ℝ φ x v = ∑ k : Fin n, v k * fderiv ℝ φ x (EuclideanSpace.single k 1) := by
    have hd := (hφ_cd.differentiable (by simp) x).hasFDerivAt
    rw [hd.differentiableAt.lineDeriv_eq_fderiv]
    conv_lhs => rw [hv_eq]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
  have hmul (x : EuclideanSpace ℝ (Fin n)) :
      inner ℝ (g x) v = ∑ k : Fin n, v k * g x k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hdk_cont (k : Fin n) : Continuous fun x ↦ fderiv ℝ φ x (EuclideanSpace.single k (1 : ℝ)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
      (hφ_cd.fderiv_right (m := 1) (by simp))).continuous
  have hdk_cs (k : Fin n) :
      HasCompactSupport fun x ↦ fderiv ℝ φ x (EuclideanSpace.single k (1 : ℝ)) :=
    HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun x hx ↦ by
      by_contra hnot
      have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have h0 : fderiv ℝ φ x (EuclideanSpace.single k (1 : ℝ)) = 0 := by rw [hev.fderiv_eq]; simp
      exact hx h0
  have hdk_ts (k : Fin n) :
      tsupport (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single k (1 : ℝ))) ⊆ D := by
    refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport φ)).trans hφ_ts
    by_contra hnot
    have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have h0 : fderiv ℝ φ x (EuclideanSpace.single k (1 : ℝ)) = 0 := by rw [hev.fderiv_eq]; simp
    exact hx h0
  have hint1 (k : Fin n) :
      Integrable (fun x ↦ v k * (f x * fderiv ℝ φ x (EuclideanSpace.single k 1)))
        (volume.restrict D) :=
    (hf_loc.integrable_smul_right_of_hasCompactSupport
      (hdk_cont k) (hdk_cs k) (hdk_ts k)).integrableOn.const_mul (v k)
  have hint2 (k : Fin n) : Integrable (fun x ↦ v k * (g x k * φ x)) (volume.restrict D) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) k :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).locallyIntegrableOn_comp
      hg_loc).integrable_smul_right_of_hasCompactSupport
        hφ_cd.continuous hφ_cs hφ_ts).integrableOn.const_mul (v k)
  calc ∫ x : EuclideanSpace ℝ (Fin n), lineDeriv ℝ φ x v • f x
      = ∫ x in D, f x * ∑ k : Fin n, v k * fderiv ℝ φ x (EuclideanSpace.single k 1) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) fun x hx ↦ by
          have hts : x ∉ tsupport φ := fun hm ↦ hx (hφ_ts hm)
          have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hts
          have h0 : lineDeriv ℝ φ x v = 0 := by
            rw [(hφ_cd.differentiable (by simp) x).lineDeriv_eq_fderiv, hev.fderiv_eq]; simp
          simp [h0]]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          simp only [smul_eq_mul, mul_comm, hline])
    _ = ∑ k : Fin n, v k * ∫ x in D, f x * fderiv ℝ φ x (EuclideanSpace.single k 1) := by
        have heq : (fun x ↦ f x * ∑ k : Fin n, v k * fderiv ℝ φ x (EuclideanSpace.single k 1)) =
            fun x ↦ ∑ k : Fin n, v k * (f x * fderiv ℝ φ x (EuclideanSpace.single k 1)) := by
          ext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [heq, integral_finsetSum Finset.univ fun k _ ↦ hint1 k]
        exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    _ = -∑ k : Fin n, v k * ∫ x in D, g x k * φ x := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hweak k φ hφ_cs hφ_cd hφ_ts]; ring
    _ = -(∫ x in D, (∑ k : Fin n, v k * g x k) * φ x) := by
        congr 1; simp_rw [Finset.sum_mul, mul_assoc, ← integral_const_mul]
        exact (integral_finsetSum Finset.univ fun k _ ↦ hint2 k).symm
    _ = -(∫ x : EuclideanSpace ℝ (Fin n), φ x • ((innerSL ℝ (g x)) v)) := by
        congr 1; symm
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ hx (hφ_ts hm)]]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          simp only [innerSL_apply_apply, hmul, smul_eq_mul, mul_comm])

/-- Construct a `TauCeti.W1p` element directly on an open subset $D \subseteq \mathbb{R}^n$ from
$L^r$ coordinate weak derivatives. -/
theorem exists_w1p_of_coord_weak_deriv {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : MemLp f (ENNReal.ofReal r) (volume.restrict D))
    (hg : MemLp g (ENNReal.ofReal r) (volume.restrict D))
    (hweak : ∀ (k : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      HasCompactSupport φ → ContDiff ℝ ∞ φ → tsupport φ ⊆ D →
      ∫ x in D, f x * fderiv ℝ φ x (EuclideanSpace.single k 1) = -∫ x in D, g x k * φ x) :
    ∃ w : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⟨D, hD⟩ (ENNReal.ofReal r),
      (W1p.value w =ᵐ[volume.restrict D] f) ∧ (W1p.gradient w =ᵐ[volume.restrict D] g) := by
  have hfd := hasWeakFDerivOn_of_coord_weak_deriv hD
    (memLp_locallyIntegrableOn_open hD Fact.out hf)
    (memLp_locallyIntegrableOn_open hD Fact.out hg) hweak
  let w : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⟨D, hD⟩ (ENNReal.ofReal r) :=
    W1p.mk (hf.toLp f) (hg.toLp g)
      ((hfd.congr_ae hf.coeFn_toLp.symm).congr_ae_deriv
        (hg.coeFn_toLp.symm.mono fun x hx ↦ congrArg (innerSL ℝ) hx))
  exact ⟨w, by rw [W1p.value_mk]; exact hf.coeFn_toLp,
    by rw [W1p.gradient_mk]; exact hg.coeFn_toLp⟩

/-! ### Section 2: $W^{1,r}$ Extension and Smooth Density on Bounded Lipschitz Domains -/

private lemma hasWeakFDerivOn_comp_linearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) {D : Set E₁} (hD : IsOpen D) {f : E₁ → ℝ} {g : E₁ → E₁}
    (hf_loc : LocallyIntegrableOn f D volume) (hg_loc : LocallyIntegrableOn g D volume)
    (hweak : HasWeakFDerivOn (volume : Measure E₁) ⟨D, hD⟩ f (fun x ↦ innerSL ℝ (g x))) :
    HasWeakFDerivOn (volume : Measure E₂) ⟨e '' D, e.toHomeomorph.isOpenMap D hD⟩
      (f ∘ e.symm) (fun y ↦ innerSL ℝ (e (g (e.symm y)))) := by
  let U : Opens E₂ := ⟨e '' D, e.toHomeomorph.isOpenMap D hD⟩
  have hmp_s : MeasurePreserving e.symm (volume.restrict (U : Set E₂)) (volume.restrict D) :=
    measurePreserving_symm_restrict_image e hD
  have hfU : LocallyIntegrableOn (f ∘ e.symm) (U : Set E₂) volume := fun y hy ↦ by
    have hyD : e.symm y ∈ D := by rcases hy with ⟨x, hx, rfl⟩; simpa using hx
    obtain ⟨s, hs_nhds, hs_int⟩ := hf_loc (e.symm y) hyD
    obtain ⟨t, ht_open, hyt, hts⟩ := _root_.mem_nhdsWithin.mp hs_nhds
    refine ⟨e '' (t ∩ D),
      nhdsWithin_le_nhds ((e.toHomeomorph.isOpenMap _ (ht_open.inter hD)).mem_nhds
        ⟨e.symm y, ⟨hyt, hyD⟩, e.apply_symm_apply y⟩), ?_⟩
    have hpre : e.symm ⁻¹' (t ∩ D) = e '' (t ∩ D) := by
      ext z; refine ⟨fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩; simpa using hx
    have hmp_t : MeasurePreserving e.symm (volume.restrict (e '' (t ∩ D)))
        (volume.restrict (t ∩ D)) := by
      rw [← hpre]; exact e.symm.measurePreserving.restrict_preimage (ht_open.inter hD).measurableSet
    exact hmp_t.integrable_comp_of_integrable (hs_int.mono_set hts)
  have hgU : LocallyIntegrableOn (fun y ↦ e (g (e.symm y))) (U : Set E₂) volume := fun y hy ↦ by
    have hyD : e.symm y ∈ D := by rcases hy with ⟨x, hx, rfl⟩; simpa using hx
    obtain ⟨s, hs_nhds, hs_int⟩ := hg_loc (e.symm y) hyD
    obtain ⟨t, ht_open, hyt, hts⟩ := _root_.mem_nhdsWithin.mp hs_nhds
    refine ⟨e '' (t ∩ D),
      nhdsWithin_le_nhds ((e.toHomeomorph.isOpenMap _ (ht_open.inter hD)).mem_nhds
        ⟨e.symm y, ⟨hyt, hyD⟩, e.apply_symm_apply y⟩), ?_⟩
    have hpre : e.symm ⁻¹' (t ∩ D) = e '' (t ∩ D) := by
      ext z; refine ⟨fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩; simpa using hx
    have hmp_t : MeasurePreserving e.symm (volume.restrict (e '' (t ∩ D)))
        (volume.restrict (t ∩ D)) := by
      rw [← hpre]; exact e.symm.measurePreserving.restrict_preimage (ht_open.inter hD).measurableSet
    exact e.toContinuousLinearMap.integrable_comp
      (hmp_t.integrable_comp_of_integrable (hs_int.mono_set hts))
  rw [TauCeti.hasWeakFDerivOn_iff] at hweak ⊢; intro v
  have hloc_gv :
      LocallyIntegrableOn (fun y ↦ (innerSL ℝ (e (g (e.symm y)))) v) (U : Set E₂) volume :=
    ((ContinuousLinearMap.apply ℝ ℝ v).comp (innerSL ℝ (E := E₂))).locallyIntegrableOn_comp hgU
  rw [TauCeti.hasWeakLineDerivOn_iff hfU hloc_gv]
  intro φ hφ_cd hφ_cs hφ_ts
  let w := e.symm v
  have hw_loc : LocallyIntegrableOn (fun x ↦ (innerSL ℝ (g x)) w) D volume :=
    ((ContinuousLinearMap.apply ℝ ℝ w).comp (innerSL ℝ (E := E₁))).locallyIntegrableOn_comp hg_loc
  have hwk_w := (TauCeti.hasWeakLineDerivOn_iff hf_loc hw_loc).mp (hweak w)
  let φ₁ : E₁ → ℝ := φ ∘ e
  have hφ₁_cd : ContDiff ℝ ∞ φ₁ := hφ_cd.comp e.contDiff
  have hφ₁_cs : HasCompactSupport φ₁ := hφ_cs.comp_homeomorph e.toHomeomorph
  have hφ₁_ts : tsupport φ₁ ⊆ D := fun x hx ↦ by
    have hts : e x ∈ tsupport φ := (tsupport_comp_subset_preimage φ e.continuous) hx
    obtain ⟨x', hx', heq⟩ := hφ_ts hts
    exact e.injective heq ▸ hx'
  have hline (x : E₁) : lineDeriv ℝ φ₁ x w = lineDeriv ℝ φ (e x) v := by
    have hd := (hφ_cd.differentiable (by simp) (e x)).hasFDerivAt
    have hcomp := hd.comp x e.toContinuousLinearMap.hasFDerivAt
    rw [hcomp.differentiableAt.lineDeriv_eq_fderiv, hd.differentiableAt.lineDeriv_eq_fderiv,
      hcomp.fderiv]
    simp [w]
  have hch1 := hmp_s.integral_comp e.symm.toHomeomorph.measurableEmbedding
    (fun x ↦ lineDeriv ℝ φ₁ x w • f x)
  have hch2 := hmp_s.integral_comp e.symm.toHomeomorph.measurableEmbedding
    (fun x ↦ φ₁ x • (innerSL ℝ (g x)) w)
  calc ∫ y : E₂, lineDeriv ℝ φ y v • (f ∘ e.symm) y
      = ∫ y in (U : Set E₂), lineDeriv ℝ φ₁ (e.symm y) w • f (e.symm y) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set E₂)) fun y hy ↦ by
          have hts : y ∉ tsupport φ := fun hm ↦ hy (hφ_ts hm)
          have hev : φ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hts
          have h0 : lineDeriv ℝ φ y v = 0 := by
            rw [(hφ_cd.differentiable (by simp) y).lineDeriv_eq_fderiv, hev.fderiv_eq]; simp
          simp [h0]]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by
          simp only [Function.comp_apply, hline, e.apply_symm_apply])
    _ = ∫ x in D, lineDeriv ℝ φ₁ x w • f x := hch1
    _ = ∫ x : E₁, lineDeriv ℝ φ₁ x w • f x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hts : x ∉ tsupport φ₁ := fun hm ↦ hx (hφ₁_ts hm)
          have hev : φ₁ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hts
          have h0 : lineDeriv ℝ φ₁ x w = 0 := by
            rw [(hφ₁_cd.differentiable (by simp) x).lineDeriv_eq_fderiv, hev.fderiv_eq]; simp
          simp [h0]
    _ = -(∫ x : E₁, φ₁ x • (innerSL ℝ (g x)) w) := hwk_w φ₁ hφ₁_cd hφ₁_cs hφ₁_ts
    _ = -(∫ x in D, φ₁ x • (innerSL ℝ (g x)) w) := by
        congr 1; exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport (f := φ₁) fun hm ↦ hx (hφ₁_ts hm)]).symm
    _ = -(∫ y in (U : Set E₂), φ₁ (e.symm y) • (innerSL ℝ (g (e.symm y))) w) := by
        congr 1; exact hch2.symm
    _ = -(∫ y : E₂, φ y • ((innerSL ℝ (e (g (e.symm y)))) v)) := by
        congr 1; symm
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set E₂)) fun y hy ↦ by
          simp [image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ hy (hφ_ts hm)]]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only [φ₁, Function.comp_apply, e.apply_symm_apply, innerSL_apply_apply, w]
        congr 1
        rw [← e.inner_map_map, e.apply_symm_apply]

private lemma w1p_conj_extension {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    {μ₁ : Measure E₁} [μ₁.IsAddHaarMeasure]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    {μ₂ : Measure E₂} [μ₂.IsAddHaarMeasure]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (hmp_e : MeasurePreserving e μ₁ μ₂)
    (hmp_es : MeasurePreserving e.symm μ₂ μ₁)
    {D₀ : Opens E₁} {U : Opens E₂}
    (hpre_to : (U : Set E₂) = e.symm ⁻¹' (D₀ : Set E₁))
    (hpre_fwd : (D₀ : Set E₁) = e ⁻¹' (U : Set E₂))
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ExtU : W1p μ₂ U p →L[ℝ] W1p μ₂ ⊤ p)
    (hExtU_id : W1p.restrictL (le_top : U ≤ ⊤) ∘SL ExtU = ContinuousLinearMap.id ℝ _)
    (hExtU_nn : ∀ u : W1p μ₂ U p,
      (∀ᵐ y ∂μ₂.restrict (U : Set E₂), 0 ≤ W1p.value u y) →
      ∀ᵐ y ∂μ₂, 0 ≤ W1p.value (ExtU u) y) :
    ∃ T : W1p μ₁ D₀ p →L[ℝ] W1p μ₁ ⊤ p,
      W1p.restrictL (le_top : D₀ ≤ ⊤) ∘SL T = ContinuousLinearMap.id ℝ _ ∧
      ∀ u : W1p μ₁ D₀ p,
        (∀ᵐ x ∂μ₁.restrict (D₀ : Set E₁), 0 ≤ W1p.value u x) →
        ∀ᵐ x ∂μ₁, 0 ≤ W1p.value (T u) x := by
  have hpre_from : ((⊤ : Opens E₁) : Set E₁) = e ⁻¹' ((⊤ : Opens E₂) : Set E₂) := by simp
  have hfd_es : ∀ y ∈ (U : Set E₂), ‖fderiv ℝ e.symm y‖ ≤ (1 : ℝ) := fun y _ ↦ by
    have h := e.symm.toContinuousLinearMap.hasFDerivAt (x := y)
    change ‖fderiv ℝ e.symm.toContinuousLinearMap y‖ ≤ 1
    rw [h.fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  have hfd_e : ∀ x ∈ ((⊤ : Opens E₁) : Set E₁), ‖fderiv ℝ e x‖ ≤ (1 : ℝ) := fun x _ ↦ by
    have h := e.toContinuousLinearMap.hasFDerivAt (x := x)
    change ‖fderiv ℝ e.toContinuousLinearMap x‖ ≤ 1
    rw [h.fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  have hlip_e : LocallyLipschitzOn ((⊤ : Opens E₁) : Set E₁) e :=
    e.lipschitzWith.locallyLipschitz.locallyLipschitzOn
  have hlip_es : LocallyLipschitzOn (U : Set E₂) e.symm :=
    e.symm.lipschitzWith.locallyLipschitz.locallyLipschitzOn
  let toU := W1p.compMeasurePreservingL (p := p) (U := U) (V := D₀) hmp_es hpre_to hlip_es hfd_es
  let fromTop := W1p.compMeasurePreservingL (p := p) (U := ⊤) (V := ⊤) hmp_e hpre_from hlip_e hfd_e
  let T := fromTop.comp (ExtU.comp toU)
  have hT_val (u : W1p μ₁ D₀ p) :
      W1p.value (T u) =ᵐ[μ₁] fun x ↦ W1p.value (ExtU (toU u)) (e x) := by
    have h := W1p.value_compMeasurePreservingL_ae (p := p) (U := ⊤) (V := ⊤)
      hmp_e hpre_from hlip_e hfd_e (ExtU (toU u))
    exact ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]) h
  have htoU_val (u : W1p μ₁ D₀ p) :
      W1p.value (toU u) =ᵐ[μ₂.restrict (U : Set E₂)] fun y ↦ W1p.value u (e.symm y) :=
    W1p.value_compMeasurePreservingL_ae (p := p) (U := U) (V := D₀)
      hmp_es hpre_to hlip_es hfd_es u
  have hmp_to :
      MeasurePreserving e.symm (μ₂.restrict (U : Set E₂)) (μ₁.restrict (D₀ : Set E₁)) := by
    rw [hpre_to]; exact hmp_es.restrict_preimage D₀.2.measurableSet
  have hmp_fwd : MeasurePreserving e (μ₁.restrict (D₀ : Set E₁)) (μ₂.restrict (U : Set E₂)) := by
    rw [hpre_fwd]; exact hmp_e.restrict_preimage U.2.measurableSet
  refine ⟨T, ?_, fun u hu ↦ ?_⟩
  · ext1 u
    apply W1p.ext_value
    apply Lp.ext
    have h1 := W1p.value_restrictL_ae (le_top : D₀ ≤ ⊤) (T u)
    have h3 : W1p.value (W1p.restrictL (le_top : U ≤ ⊤) (ExtU (toU u)))
        =ᵐ[μ₂.restrict (U : Set E₂)] W1p.value (ExtU (toU u)) :=
      W1p.value_restrictL_ae (le_top : U ≤ ⊤) (ExtU (toU u))
    have h4 : W1p.restrictL (le_top : U ≤ ⊤) (ExtU (toU u)) = toU u :=
      DFunLike.congr_fun hExtU_id (toU u)
    rw [h4] at h3
    have h6 : W1p.value (ExtU (toU u)) =ᵐ[μ₂.restrict (U : Set E₂)]
        fun y ↦ W1p.value u (e.symm y) := h3.symm.trans (htoU_val u)
    have h7 := hmp_fwd.quasiMeasurePreserving.ae h6
    filter_upwards [h1, ae_mono Measure.restrict_le_self (hT_val u), h7] with x hx1 hx2 hx7
    simpa [hx1, hx2, Function.comp_apply] using hx7
  · have huU : ∀ᵐ y ∂μ₂.restrict (U : Set E₂), 0 ≤ W1p.value (toU u) y := by
      filter_upwards [htoU_val u, hmp_to.quasiMeasurePreserving.ae hu] with y hy5 hyu
      simpa [hy5, Function.comp_apply] using hyu
    have hExt_pos := hExtU_nn (toU u) huU
    filter_upwards [hT_val u, hmp_e.quasiMeasurePreserving.ae hExt_pos] with x hx2 hxp
    simpa [hx2, Function.comp_apply] using hxp

/-- Bounded linear nonnegativity-preserving extension operator
$T \colon W^{1,r}(D) \to W^{1,r}(\mathbb{R}^n)$ on any bounded Lipschitz domain
$D \subseteq \mathbb{R}^n$ for $1 \le r < \infty$. -/
theorem exists_w1p_extension_lipschitzDomain {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain D) {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)] :
    ∃ T : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⟨D, hD.isOpen⟩ (ENNReal.ofReal r) →L[ℝ]
        W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal r),
      W1p.restrictL (le_top : (⟨D, hD.isOpen⟩ : Opens _) ≤ ⊤) ∘SL T =
        ContinuousLinearMap.id ℝ _ ∧
      ∀ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⟨D, hD.isOpen⟩ (ENNReal.ofReal r),
        (∀ᵐ x ∂volume.restrict D, 0 ≤ W1p.value u x) →
        ∀ᵐ x : EuclideanSpace ℝ (Fin n), 0 ≤ W1p.value (T u) x := by
  rcases isBoundedLipschitzDomain_iff.mp hD with ⟨hbdd, r₀, M, hL⟩
  have hn : 0 < n := (hasLipschitzBoundary_iff.mp hL).1
  let e : Euc n ≃ₗᵢ[ℝ] ProdEuc n := eucSplitEquiv hn
  let D₀ : Opens (Euc n) := ⟨D, hL.isOpen⟩
  let U : Opens (ProdEuc n) := ⟨e '' D, e.toHomeomorph.isOpenMap D hL.isOpen⟩
  obtain ⟨ExtU, hExtU_id, hExtU_nn⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith
    (p := ENNReal.ofReal r) (Ω := U) (isLipschitzDomainWith_image_eucSplitEquiv hL)
    (e.lipschitzWith.isBounded_image hbdd)
  exact w1p_conj_extension e e.measurePreserving e.symm.measurePreserving
    (by ext y; refine ⟨?_, fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
        rintro ⟨x, hx, rfl⟩; simpa [D₀] using hx)
    (Set.preimage_image_eq D e.injective).symm
    ExtU hExtU_id hExtU_nn

/-- Globally smooth compactly supported approximation $C_c^\infty(\mathbb{R}^n; \mathbb{R})$ in
$W^{1,r}(D)$ for any bounded Lipschitz domain $D \subseteq \mathbb{R}^n$ and $1 \le r < \infty$. -/
theorem exists_smooth_approx_w1p_lipschitzDomain {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain D) {r : ℝ} (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hweak : HasWeakFDerivOn (volume : Measure (EuclideanSpace ℝ (Fin n))) ⟨D, hD.isOpen⟩ f
      (fun x ↦ innerSL ℝ (g x)))
    (hf : MemLp f (ENNReal.ofReal r) (volume.restrict D))
    (hg : MemLp g (ENNReal.ofReal r) (volume.restrict D)) :
    ∃ φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, HasCompactSupport (φ m) ∧ ContDiff ℝ ∞ (φ m)) ∧
      Tendsto (fun m ↦ lpNorm (fun x ↦ φ m x - f x) (ENNReal.ofReal r) (volume.restrict D))
        atTop (𝓝 0) ∧
      Tendsto (fun m ↦ lpNorm (fun x ↦ ∇ (φ m) x - g x) (ENNReal.ofReal r) (volume.restrict D))
        atTop (𝓝 0) := by
  have : Fact (1 ≤ ENNReal.ofReal r) := fact_one_le_ofReal hr
  rcases isBoundedLipschitzDomain_iff.mp hD with ⟨hbdd, r₀, M, hL⟩
  have hn : 0 < n := (hasLipschitzBoundary_iff.mp hL).1
  let e : Euc n ≃ₗᵢ[ℝ] ProdEuc n := eucSplitEquiv hn
  let U : Opens (ProdEuc n) := ⟨e '' D, e.toHomeomorph.isOpenMap D hL.isOpen⟩
  have hmp_s : MeasurePreserving e.symm (volume.restrict (U : Set (ProdEuc n)))
      (volume.restrict D) := measurePreserving_symm_restrict_image e hL.isOpen
  have hfU : MemLp (f ∘ e.symm) (ENNReal.ofReal r) (volume.restrict (U : Set (ProdEuc n))) :=
    hf.comp_measurePreserving hmp_s
  have hgU : MemLp (fun y ↦ e (g (e.symm y))) (ENNReal.ofReal r)
      (volume.restrict (U : Set (ProdEuc n))) :=
    e.toContinuousLinearMap.comp_memLp' (hg.comp_measurePreserving hmp_s)
  have hfdU := hasWeakFDerivOn_comp_linearIsometryEquiv e hL.isOpen
    (memLp_locallyIntegrableOn_open hL.isOpen Fact.out hf)
    (memLp_locallyIntegrableOn_open hL.isOpen Fact.out hg) hweak
  let w : W1p (volume : Measure (ProdEuc n)) U (ENNReal.ofReal r) :=
    W1p.mk (hfU.toLp _) (hgU.toLp _)
      ((hfdU.congr_ae hfU.coeFn_toLp.symm).congr_ae_deriv
        (hgU.coeFn_toLp.symm.mono fun y hy ↦ congrArg (innerSL ℝ) hy))
  have hw_v : W1p.value w =ᵐ[volume.restrict (U : Set (ProdEuc n))] fun y ↦ f (e.symm y) := by
    rw [W1p.value_mk]; exact hfU.coeFn_toLp
  have hw_g : W1p.gradient w =ᵐ[volume.restrict (U : Set (ProdEuc n))]
      fun y ↦ e (g (e.symm y)) := by
    rw [W1p.gradient_mk]; exact hgU.coeFn_toLp
  have hdense := W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := ENNReal.ofReal r) (Ω := U)
    ENNReal.ofReal_ne_top (isLipschitzDomainWith_image_eucSplitEquiv hL)
    (e.lipschitzWith.isBounded_image hbdd)
  have hex (m : ℕ) : ∃ ψ : 𝓓((⊤ : Opens (ProdEuc n)), ℝ),
      ‖W1p.restrictL (le_top : U ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal r) ψ) - w‖ <
        1 / ((m : ℝ) + 1) := by
    obtain ⟨_, ⟨ψ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hdense w)
      (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨ψ, by rwa [dist_eq_norm, norm_sub_rev] at hdist⟩
  choose ψ hψ using hex
  let φ : ℕ → Euc n → ℝ := fun m x ↦ ψ m (e x)
  have hgrad_eq (m : ℕ) (x : Euc n) :
      ∇ (ψ m : ProdEuc n → ℝ) (e x) = e (∇ (φ m) x) := by
    apply ext_inner_right ℝ; intro v
    have hd := ((ψ m).contDiff.differentiable (by simp) (e x)).hasFDerivAt
    have hcomp := hd.comp x e.toContinuousLinearMap.hasFDerivAt
    have hL1 : inner ℝ (∇ (ψ m : ProdEuc n → ℝ) (e x)) v =
        fderiv ℝ (ψ m : ProdEuc n → ℝ) (e x) v := by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    have hL2 : inner ℝ (∇ (φ m) x) (e.symm v) = fderiv ℝ (φ m) x (e.symm v) := by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    rw [hL1, show v = e (e.symm v) from (e.apply_symm_apply v).symm, e.inner_map_map, hL2]
    change (fderiv ℝ (ψ m : ProdEuc n → ℝ) (e x)) (e (e.symm v)) =
      (fderiv ℝ ((ψ m : ProdEuc n → ℝ) ∘ e) x) (e.symm v)
    rw [hcomp.fderiv]; rfl
  have htn : Tendsto (fun m ↦ ‖W1p.restrictL (le_top : U ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal r) (ψ m)) - w‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (hψ m).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨φ, fun m ↦ ⟨(ψ m).hasCompactSupport.comp_homeomorph e.toHomeomorph,
      (ψ m).contDiff.comp e.contDiff⟩, ?_, ?_⟩
  · refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun m ↦ ?_) htn
    let um := W1p.restrictL (le_top : U ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal r) (ψ m))
    have hae : W1p.value (um - w) =ᵐ[volume.restrict (U : Set (ProdEuc n))]
        (fun x ↦ φ m x - f x) ∘ e.symm := by
      have hψv_top : W1p.value (W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal r) (ψ m)) =ᵐ[volume]
          (ψ m : ProdEuc n → ℝ) := by
        rw [W1p.value_ofTestFunctionₗ]
        have h := testFunctionLp_apply_ae (mu := (volume : Measure (ProdEuc n)))
          (ENNReal.ofReal r) (ψ m)
        simp only [Opens.coe_top, Measure.restrict_univ] at h
        exact h
      have hψv : W1p.value um =ᵐ[volume.restrict (U : Set (ProdEuc n))] (ψ m : ProdEuc n → ℝ) :=
        (W1p.value_restrictL_ae (le_top : U ≤ ⊤) _).trans (ae_mono Measure.restrict_le_self hψv_top)
      filter_upwards [W1p.value_sub_ae um w, hψv, hw_v] with y h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; dsimp only [Function.comp_apply, φ]
      rw [e.apply_symm_apply]
    have hsm : AEStronglyMeasurable (fun x ↦ φ m x - f x) (volume.restrict D) :=
      ((ψ m).continuous.comp e.continuous).aestronglyMeasurable.sub hf.aestronglyMeasurable
    have hnorm : lpNorm (fun x ↦ φ m x - f x) (ENNReal.ofReal r) (volume.restrict D) =
        ‖W1p.value (um - w)‖ := by
      rw [Lp.norm_def, lpNorm, eLpNorm_congr_ae hae, eLpNorm_comp_measurePreserving hsm hmp_s]
    exact hnorm.le.trans (W1p.norm_value_le (um - w))
  · refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun m ↦ ?_) htn
    let um := W1p.restrictL (le_top : U ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal r) (ψ m))
    have hae : W1p.gradient (um - w) =ᵐ[volume.restrict (U : Set (ProdEuc n))]
        fun y ↦ e (∇ (φ m) (e.symm y) - g (e.symm y)) := by
      have hψg_top : W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal r) (ψ m))
          =ᵐ[volume] ∇ (ψ m : ProdEuc n → ℝ) := by
        rw [W1p.gradient_ofTestFunctionₗ]
        have h := gradientTestFunctionLp_apply_ae (mu := (volume : Measure (ProdEuc n)))
          (ENNReal.ofReal r) (ψ m)
        simp only [Opens.coe_top, Measure.restrict_univ] at h
        exact h
      have hψg : W1p.gradient um =ᵐ[volume.restrict (U : Set (ProdEuc n))]
          ∇ (ψ m : ProdEuc n → ℝ) :=
        (W1p.gradient_restrictL_ae (le_top : U ≤ ⊤) _).trans
          (ae_mono Measure.restrict_le_self hψg_top)
      have hsub : W1p.gradient (um - w) =ᵐ[volume.restrict (U : Set (ProdEuc n))]
          fun y ↦ W1p.gradient um y - W1p.gradient w y := by
        rw [W1p.gradient_sub]; exact Lp.coeFn_sub _ _
      filter_upwards [hsub, hψg, hw_g] with y h1 h2 h3
      rw [h1, h2, h3, map_sub, ← hgrad_eq m (e.symm y), e.apply_symm_apply]
    have hgrad_cont : Continuous (∇ (φ m)) := by
      have h1 : ContDiff ℝ ∞ (φ m) := (ψ m).contDiff.comp e.contDiff
      have h2 : Continuous fun x ↦ (InnerProductSpace.toDual ℝ (Euc n)).symm (fderiv ℝ (φ m) x) :=
        (InnerProductSpace.toDual ℝ (Euc n)).symm.continuous.comp
          (h1.fderiv_right (m := 1) (by simp)).continuous
      exact h2.congr fun x ↦ rfl
    have hsm : AEStronglyMeasurable (fun x ↦ ∇ (φ m) x - g x) (volume.restrict D) :=
      hgrad_cont.aestronglyMeasurable.sub hg.aestronglyMeasurable
    have heq : eLpNorm (W1p.gradient (um - w)) (ENNReal.ofReal r)
        (volume.restrict (U : Set (ProdEuc n))) =
        eLpNorm (fun x ↦ ∇ (φ m) x - g x) (ENNReal.ofReal r) (volume.restrict D) := by
      rw [eLpNorm_congr_ae hae]
      have hsm_c := hsm.comp_measurePreserving hmp_s
      have hnm : eLpNorm (fun y ↦ e (∇ (φ m) (e.symm y) - g (e.symm y))) (ENNReal.ofReal r)
          (volume.restrict (U : Set (ProdEuc n))) =
          eLpNorm ((fun x ↦ ∇ (φ m) x - g x) ∘ e.symm) (ENNReal.ofReal r)
            (volume.restrict (U : Set (ProdEuc n))) :=
        eLpNorm_congr_norm_ae (e.continuous.comp_aestronglyMeasurable hsm_c) hsm_c
          (Eventually.of_forall fun y ↦ e.norm_map _)
      rw [hnm, eLpNorm_comp_measurePreserving hsm hmp_s]
    have hnorm : lpNorm (fun x ↦ ∇ (φ m) x - g x) (ENNReal.ofReal r) (volume.restrict D) =
        ‖W1p.gradient (um - w)‖ := by
      rw [Lp.norm_def, lpNorm, heq]
    exact hnorm.le.trans (W1p.norm_gradient_le (um - w))

/-- Globally smooth compactly supported approximation $C_c^\infty(\mathbb{R}^n; \mathbb{R})$ in
$W^{1,r}(D)$ for any bounded Lipschitz domain $D \subseteq \mathbb{R}^n$ and $1 \le r < \infty$,
starting from coordinate weak partial derivatives. -/
theorem exists_smooth_approx_w1p_coord_lipschitzDomain {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain D) {r : ℝ} (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hweak : ∀ (k : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      HasCompactSupport φ → ContDiff ℝ ∞ φ → tsupport φ ⊆ D →
      ∫ x in D, f x * fderiv ℝ φ x (EuclideanSpace.single k 1) = -∫ x in D, g x k * φ x)
    (hf : MemLp f (ENNReal.ofReal r) (volume.restrict D))
    (hg : MemLp g (ENNReal.ofReal r) (volume.restrict D)) :
    ∃ φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, HasCompactSupport (φ m) ∧ ContDiff ℝ ∞ (φ m)) ∧
      Tendsto (fun m ↦ lpNorm (fun x ↦ φ m x - f x) (ENNReal.ofReal r) (volume.restrict D))
        atTop (𝓝 0) ∧
      Tendsto (fun m ↦ lpNorm (fun x ↦ ∇ (φ m) x - g x) (ENNReal.ofReal r) (volume.restrict D))
        atTop (𝓝 0) :=
  exists_smooth_approx_w1p_lipschitzDomain hD hr
    (hasWeakFDerivOn_of_coord_weak_deriv hD.isOpen
      (memLp_locallyIntegrableOn_open hD.isOpen (fact_one_le_ofReal hr).out hf)
      (memLp_locallyIntegrableOn_open hD.isOpen (fact_one_le_ofReal hr).out hg) hweak)
    hf hg

/-! ### Non-Vacuity Witness -/

/-- Positive non-vacuity witness: the unit ball in $\mathbb{R}^3$ satisfies the hypotheses of
`exists_smooth_approx_w1p_lipschitzDomain` for a nonzero smooth bump function. -/
example :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsBoundedLipschitzDomain D ∧ f 0 = 1 ∧
      ∃ φ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ,
        (∀ m, HasCompactSupport (φ m) ∧ ContDiff ℝ ∞ (φ m)) ∧
        Tendsto (fun m ↦ lpNorm (fun x ↦ φ m x - f x) (ENNReal.ofReal 2) (volume.restrict D))
          atTop (𝓝 0) ∧
        Tendsto (fun m ↦ lpNorm (fun x ↦ ∇ (φ m) x - g x) (ENNReal.ofReal 2) (volume.restrict D))
          atTop (𝓝 0) := by
  have hB : IsBoundedLipschitzDomain (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isBoundedLipschitzDomain_ball3 0 zero_lt_one
  have : Fact (1 ≤ ENNReal.ofReal 2) := fact_one_le_ofReal (by norm_num)
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cpt, _⟩ :=
    (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin 3)))).exists_contDiff_cutoff
      (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := 1)) (by simp)
  let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) :=
    ⟨χ, hχ_cd, hχ_cpt, by simp [Opens.coe_top]⟩
  let u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      ⟨ball 0 1, isOpen_ball⟩ (ENNReal.ofReal 2) :=
    W1p.restrictL le_top (W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal 2) ψ)
  have hχv : W1p.value u =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)] χ := by
    have htop : W1p.value (W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal 2) ψ) =ᵐ[volume] χ := by
      rw [W1p.value_ofTestFunctionₗ]
      have h := testFunctionLp_apply_ae (mu := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
        (ENNReal.ofReal 2) ψ
      simp only [Opens.coe_top, Measure.restrict_univ] at h
      exact h
    exact (W1p.value_restrictL_ae le_top _).trans (ae_mono Measure.restrict_le_self htop)
  have hχg : W1p.gradient u =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)] ∇ χ := by
    have htop :
        W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal 2) ψ) =ᵐ[volume] ∇ χ := by
      rw [W1p.gradient_ofTestFunctionₗ]
      have h := gradientTestFunctionLp_apply_ae
        (mu := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (ENNReal.ofReal 2) ψ
      simp only [Opens.coe_top, Measure.restrict_univ] at h
      exact h
    exact (W1p.gradient_restrictL_ae le_top _).trans (ae_mono Measure.restrict_le_self htop)
  have hweak : HasWeakFDerivOn (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      ⟨ball 0 1, isOpen_ball⟩ χ (fun x ↦ innerSL ℝ (∇ χ x)) :=
    ((W1p.hasWeakFDerivOn u).congr_ae hχv).congr_ae_deriv
      (hχg.mono fun x hx ↦ congrArg (innerSL ℝ) hx)
  exact ⟨ball 0 1, χ, ∇ χ, hB, interior_subset (hχ_one rfl),
    exists_smooth_approx_w1p_lipschitzDomain hB (by norm_num : (1 : ℝ) ≤ 2) hweak
      ((Lp.memLp (W1p.value u)).ae_eq hχv) ((Lp.memLp (W1p.gradient u)).ae_eq hχg)⟩

end PaperLib.Analysis.Sobolev
