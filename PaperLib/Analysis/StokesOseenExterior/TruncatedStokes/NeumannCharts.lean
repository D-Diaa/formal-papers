/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.TruncatedStokes.BoundaryStripCutoff

import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.WholeSpaceSolver
import PaperLib.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Trace.Extension
import TauCeti.Analysis.Sobolev.Trace.HalfSpace
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bent Half-Space $H^1$ Uniqueness and Interior Neumann Localization

This module builds on `BoundaryStripCutoff.lean` to provide, under standard Lean axioms:
* `PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.bentHalfSpace_h1_unique`:
  $H^1(\mathbb{R}^3_+)$ uniqueness for the homogeneous bent half-space Neumann resolvent
  ($\lambda > 0$), proved via reflection extension density and coercivity of $I + B(\nabla'\psi)$
  for any uniformly bounded slope bound $M$.
* `PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.interior_neumann_localize`: interior cutoff
  localization of a weak Neumann resolvent solution to the whole-space resolvent problem in
  `WholeSpaceSolver.lean`, yielding $W^{2,q}(D)$ regularity and a $\lambda$-uniform a priori
  estimate for every $1 < q < \infty$.

## References

* S. Agmon, A. Douglis, and L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions. I*, Comm. Pure Appl. Math.
  **12** (1959), 623–727 (`doi:10.1002/cpa.3160120405`).
* R. Farwig and H. Sohr, *Generalized resolvent estimates for the Stokes system in bounded and
  unbounded domains*, J. Math. Soc. Japan **46** (1994), 607–643 (`doi:10.2969/jmsj/04640607`).
* Y. Shibata and S. Shimizu, *On the $L^p$-$L^q$ maximal regularity of the Neumann problem for
  the Stokes equations in a bounded domain*, J. Reine Angew. Math. **615** (2008), 157–209
  (`doi:10.1515/crelle.2008.013`).
-/

public section

noncomputable section

namespace PaperLib.Analysis.StokesOseenExterior.TruncatedStokes

open PaperLib.Analysis.PDE
open Filter _root_.MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE
open PaperLib.MeasureTheory.Lp
open scoped ContDiff Distributions ENNReal Gradient
open scoped InnerProductSpace RealInnerProductSpace Topology

private abbrev μ₃ : Measure Euclid3 := volume

private abbrev μHs : Measure Euclid3 := volume.restrict halfSpace3

private abbrev e3 (k : Fin 3) : Euclid3 := EuclideanSpace.single k 1

private abbrev e2 (α : Fin 2) : Euc2 := EuclideanSpace.single α 1

private abbrev pQ (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private lemma fact_pQ_ge_one {q : ℝ} (hq : 1 ≤ q) : Fact (1 ≤ pQ q) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq⟩

private lemma ofReal_q_gt_one {q : ℝ} (hq : 1 < q) : (1 : ℝ≥0∞) < pQ q := by
  rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq

private lemma multiIndexAbs_unit (k : Fin 3) : multiIndexAbs (unitMultiIndex k) = 1 := by
  simp [multiIndexAbs, unitMultiIndex]

private lemma grad_apply_eq_partialDerivReal (f : Euclid3 → ℝ) (x : Euclid3) (k : Fin 3) :
    (∇ f x) k = partialDerivReal k f x := by
  rw [partialDerivReal_apply, ← toDual_gradient (f := f) (x := x),
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]; simp

private lemma halfSpace_img_eq :
    tsEuc3ToProd '' halfSpace3 =
      (normalHalfSpace (E := Euc2) 0 : Set (WithLp 2 (ℝ × Euc2))) := by
  ext y
  simp only [Set.mem_image, mem_halfSpace3_iff, SetLike.mem_coe, mem_normalHalfSpace]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h : (WithLp.ofLp (tsEuc3ToProd x)).1 = x 2 := verticalCoord_apply_of_pos (by omega) x
    change 0 < (WithLp.ofLp (tsEuc3ToProd x)).1; rwa [h]
  · intro hy; refine ⟨tsEuc3ToProd.symm y, ?_, tsEuc3ToProd.apply_symm_apply y⟩
    have h := verticalCoord_euclideanSplitJoin (n := 3) (by omega) y.snd y.fst
    rw [← tsEuc3ToProd_symm_apply, verticalCoord_apply_of_pos (by omega : 0 < 3)] at h
    change 0 < (tsEuc3ToProd.symm y).ofLp ⟨3 - 1, by omega⟩; rwa [h]

private lemma exists_w1p_normalHalfSpace
    {u : Euclid3 → ℝ} {Du : Euclid3 → Euclid3}
    (hu_m : MemLp u 2 μHs) (hDu_m : MemLp Du 2 μHs)
    (hwk : ∀ k : Fin 3, HasMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k) u (fun x ↦ Du x k)) :
    let U : Opens (WithLp 2 (ℝ × Euc2)) := normalHalfSpace (E := Euc2) 0
    have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    ∃ w : W1p volume U 2,
      (W1p.value w =ᵐ[volume.restrict (U : Set (WithLp 2 (ℝ × Euc2)))]
        fun y ↦ u (tsEuc3ToProd.symm y)) ∧
      (W1p.gradient w =ᵐ[volume.restrict (U : Set (WithLp 2 (ℝ × Euc2)))]
        fun y ↦ tsEuc3ToProd (Du (tsEuc3ToProd.symm y))) := by
  intro U; have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hpre : tsEuc3ToProd.symm ⁻¹' halfSpace3 = (U : Set (WithLp 2 (ℝ × Euc2))) := by
    rw [← halfSpace_img_eq]; ext y
    refine ⟨fun hy ↦ ⟨tsEuc3ToProd.symm y, hy, tsEuc3ToProd.apply_symm_apply y⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩; simpa using hx
  have hmp_s : MeasurePreserving tsEuc3ToProd.symm
      (volume.restrict (U : Set (WithLp 2 (ℝ × Euc2)))) μHs := by
    rw [← hpre]; exact measurePreserving_euclid3ToProd_symm.restrict_preimage
      isOpen_halfSpace3.measurableSet
  have hfU : MemLp (u ∘ tsEuc3ToProd.symm) 2
      (volume.restrict (U : Set (WithLp 2 (ℝ × Euc2)))) := hu_m.comp_measurePreserving hmp_s
  have hgU : MemLp (fun y ↦ tsEuc3ToProd (Du (tsEuc3ToProd.symm y))) 2
      (volume.restrict (U : Set (WithLp 2 (ℝ × Euc2)))) :=
    tsEuc3ToProd.toContinuousLinearMap.comp_memLp' (hDu_m.comp_measurePreserving hmp_s)
  have hfd : HasWeakFDerivOn (volume : Measure (WithLp 2 (ℝ × Euc2))) U
      (u ∘ tsEuc3ToProd.symm)
      (fun y ↦ innerSL ℝ (tsEuc3ToProd (Du (tsEuc3ToProd.symm y)))) := by
    rw [TauCeti.hasWeakFDerivOn_iff]; intro v
    have hloc_f : LocallyIntegrableOn (u ∘ tsEuc3ToProd.symm) (U : Set _) volume :=
      memLp_locallyIntegrableOn_open U.2 Fact.out hfU
    have hloc_g : LocallyIntegrableOn
        (fun y ↦ (innerSL ℝ (tsEuc3ToProd (Du (tsEuc3ToProd.symm y)))) v) (U : Set _) volume :=
      memLp_locallyIntegrableOn_open U.2 Fact.out
        (((ContinuousLinearMap.apply ℝ ℝ v).comp
          (innerSL ℝ (E := WithLp 2 (ℝ × Euc2)))).comp_memLp' hgU)
    rw [TauCeti.hasWeakLineDerivOn_iff hloc_f hloc_g]
    intro φ hφ_cd hφ_cs hφ_ts
    let φ3 : Euclid3 → ℝ := fun x ↦ φ (tsEuc3ToProd x)
    have hφ3 : IsSmoothCompactSupportedOn halfSpace3 φ3 := by
      refine ⟨hφ_cs.comp_homeomorph tsEuc3ToProd.toHomeomorph,
        hφ_cd.comp tsEuc3ToProd.contDiff, fun x hx ↦ ?_⟩
      have hts : tsEuc3ToProd x ∈ tsupport φ :=
        (tsupport_comp_subset_preimage φ tsEuc3ToProd.continuous) hx
      have hUmem : tsEuc3ToProd x ∈ (U : Set (WithLp 2 (ℝ × Euc2))) := hφ_ts hts
      rw [← halfSpace_img_eq] at hUmem
      obtain ⟨x', hx', heq⟩ := hUmem; exact tsEuc3ToProd.injective heq ▸ hx'
    let w : Euclid3 := tsEuc3ToProd.symm v
    have hline (x : Euclid3) :
        lineDeriv ℝ φ (tsEuc3ToProd x) v = ∑ k : Fin 3, w k * partialDerivReal k φ3 x := by
      have hd := (hφ_cd.differentiable (by simp) (tsEuc3ToProd x)).hasFDerivAt
      have hcomp := hd.comp x tsEuc3ToProd.toContinuousLinearMap.hasFDerivAt
      have hv_eq : v = ∑ k : Fin 3, w k • tsEuc3ToProd (e3 k) := by
        have hw_eq : w = ∑ k : Fin 3, w k • e3 k := by ext k; simp [e3, Pi.single_apply]
        calc v = tsEuc3ToProd w := (tsEuc3ToProd.apply_symm_apply v).symm
          _ = tsEuc3ToProd (∑ k : Fin 3, w k • e3 k) := congrArg tsEuc3ToProd hw_eq
          _ = ∑ k : Fin 3, w k • tsEuc3ToProd (e3 k) := by rw [map_sum]; simp [map_smul]
      rw [hd.differentiableAt.lineDeriv_eq_fderiv, hv_eq, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, partialDerivReal_apply]
      change w k * (fderiv ℝ φ (tsEuc3ToProd x)) (tsEuc3ToProd (e3 k)) =
        w k * (fderiv ℝ (φ ∘ tsEuc3ToProd) x) (e3 k)
      rw [hcomp.fderiv]; rfl
    have hmul (x : Euclid3) :
        inner ℝ (tsEuc3ToProd (Du x)) v = ∑ k : Fin 3, w k * Du x k := by
      rw [show v = tsEuc3ToProd w from (tsEuc3ToProd.apply_symm_apply v).symm,
        tsEuc3ToProd.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    have hch1 := hmp_s.integral_comp tsEuc3ToProd.symm.toHomeomorph.measurableEmbedding
      (fun x ↦ u x * ∑ k : Fin 3, w k * partialDerivReal k φ3 x)
    have hch2 := hmp_s.integral_comp tsEuc3ToProd.symm.toHomeomorph.measurableEmbedding
      (fun x ↦ (∑ k : Fin 3, w k * Du x k) * φ3 x)
    have hint1 (k : Fin 3) : Integrable (fun x ↦ w k * (u x * partialDerivReal k φ3 x)) μHs :=
      (hu_m.integrable_mul
        ((((hφ3.partialDerivReal k).2.1.continuous.memLp_of_hasCompactSupport (p := 2)
          (hφ3.partialDerivReal k).1).restrict halfSpace3))).const_mul (w k)
    have hint2 (k : Fin 3) : Integrable (fun x ↦ w k * (Du x k * φ3 x)) μHs :=
      (((EuclideanSpace.proj (𝕜 := ℝ) k : Euclid3 →L[ℝ] ℝ).comp_memLp' hDu_m).integrable_mul
        (((hφ3.2.1.continuous.memLp_of_hasCompactSupport (p := 2) hφ3.1).restrict
          halfSpace3))).const_mul (w k)
    calc ∫ y : WithLp 2 (ℝ × Euc2),
          lineDeriv ℝ φ y v • (u ∘ tsEuc3ToProd.symm) y
        = ∫ y in (U : Set (WithLp 2 (ℝ × Euc2))),
            u (tsEuc3ToProd.symm y) *
              ∑ k : Fin 3, w k * partialDerivReal k φ3 (tsEuc3ToProd.symm y) := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set _)) fun y hy ↦ by
            have hts : y ∉ tsupport φ := fun hm ↦ hy (hφ_ts hm)
            have hev : φ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hts
            have hfd0 : fderiv ℝ φ y = 0 := by rw [hev.fderiv_eq]; simp
            have h0 : lineDeriv ℝ φ y v = 0 := by
              rw [(hφ_cd.differentiable (by simp) y).lineDeriv_eq_fderiv, hfd0]; simp
            simp [h0]]
          exact integral_congr_ae (Eventually.of_forall fun y ↦ by
            simp only [Function.comp_apply, smul_eq_mul, mul_comm, ← hline,
              tsEuc3ToProd.apply_symm_apply])
      _ = ∫ x in halfSpace3, u x * ∑ k : Fin 3, w k * partialDerivReal k φ3 x := hch1
      _ = ∑ k : Fin 3, w k * ∫ x in halfSpace3, u x * partialDerivReal k φ3 x := by
          have heq : (fun x ↦ u x * ∑ k : Fin 3, w k * partialDerivReal k φ3 x) =
              fun x ↦ ∑ k : Fin 3, w k * (u x * partialDerivReal k φ3 x) := by
            ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [heq, integral_finsetSum Finset.univ fun k _ ↦ hint1 k]
          exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      _ = -∑ k : Fin 3, w k * ∫ x in halfSpace3, Du x k * φ3 x := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hw := (hwk k).2.2 φ3 hφ3
          rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unit] at hw
          simp only [pow_one, neg_mul, one_mul] at hw
          rw [hw]; ring
      _ = -(∫ x in halfSpace3, (∑ k : Fin 3, w k * Du x k) * φ3 x) := by
          congr 1; simp_rw [Finset.sum_mul, mul_assoc, ← integral_const_mul]
          exact (integral_finsetSum Finset.univ fun k _ ↦ hint2 k).symm
      _ = -(∫ y : WithLp 2 (ℝ × Euc2),
            φ y • ((innerSL ℝ) (tsEuc3ToProd (Du (tsEuc3ToProd.symm y)))) v) := by
          congr 1; symm
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set _)) fun y hy ↦ by
            have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hφ_ts hm)
            simp [h0], ← hch2]
          exact integral_congr_ae (Eventually.of_forall fun y ↦ by
            simp only [innerSL_apply_apply, hmul, φ3,
              tsEuc3ToProd.apply_symm_apply, smul_eq_mul, mul_comm])
  let w : W1p volume U 2 := W1p.mk (hfU.toLp _) (hgU.toLp _)
    ((hfd.congr_ae hfU.coeFn_toLp.symm).congr_ae_deriv
      (hgU.coeFn_toLp.symm.mono fun y hy ↦ congrArg (innerSL ℝ) hy))
  exact ⟨w, by rw [W1p.value_mk]; exact hfU.coeFn_toLp,
    by rw [W1p.gradient_mk]; exact hgU.coeFn_toLp⟩

private lemma halfSpace_test_approx_h1 {u : Euclid3 → ℝ} {Du : Euclid3 → Euclid3}
    (hu_m : MemLp u 2 μHs) (hDu_m : MemLp Du 2 μHs)
    (hwk : ∀ k : Fin 3, HasMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k) u (fun x ↦ Du x k)) :
    ∃ φn : ℕ → Euclid3 → ℝ, (∀ n, IsSmoothCompactSupportedOn Set.univ (φn n)) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ φn n x - u x) 2 μHs) atTop (𝓝 0) ∧
      ∀ k : Fin 3, Tendsto (fun n ↦ lpNorm (fun x ↦ partialDerivReal k (φn n) x - Du x k)
        2 μHs) atTop (𝓝 0) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hmp_s : MeasurePreserving tsEuc3ToProd.symm
      (volume.restrict (normalHalfSpace (E := Euc2) 0 : Set (WithLp 2 (ℝ × Euc2)))) μHs := by
    have hpre : tsEuc3ToProd.symm ⁻¹' halfSpace3 =
        (normalHalfSpace (E := Euc2) 0 : Set (WithLp 2 (ℝ × Euc2))) := by
      rw [← halfSpace_img_eq]; ext y
      refine ⟨fun hy ↦ ⟨tsEuc3ToProd.symm y, hy, tsEuc3ToProd.apply_symm_apply y⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩; simpa using hx
    rw [← hpre]; exact measurePreserving_euclid3ToProd_symm.restrict_preimage
      isOpen_halfSpace3.measurableSet
  obtain ⟨w, hw_v, hw_g⟩ := exists_w1p_normalHalfSpace hu_m hDu_m hwk
  let W := W1p.extendByReflectionL 0 w
  have hW_res : W1p.restrictL (le_top : normalHalfSpace (E := Euc2) 0 ≤ ⊤) W = w :=
    W1p.restrictL_extendByReflectionL 0 w
  have hex (n : ℕ) : ∃ φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × Euc2))), ℝ),
      ‖W1p.ofTestFunctionₗ volume ⊤ 2 φ - W‖ < 1 / ((n : ℝ) + 1) := by
    have hmem := W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := (2 : ℝ≥0∞))
      (by norm_num) W
    obtain ⟨_, ⟨φ, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hmem (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨φ, by rwa [dist_eq_norm, norm_sub_rev] at hd⟩
  choose φseq hφseq using hex
  let φn : ℕ → Euclid3 → ℝ := fun n x ↦ φseq n (tsEuc3ToProd x)
  have hφn_s (n : ℕ) : IsSmoothCompactSupportedOn Set.univ (φn n) :=
    ⟨(φseq n).hasCompactSupport.comp_homeomorph tsEuc3ToProd.toHomeomorph,
      (φseq n).contDiff.comp tsEuc3ToProd.contDiff, fun _ _ ↦ trivial⟩
  have hφ_lim : Tendsto (fun n ↦ ‖W1p.restrictL (le_top : normalHalfSpace (E := Euc2) 0 ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ 2 (φseq n)) - w‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [← hW_res, ← map_sub]
      exact (W1p.norm_restrictL_le _ _).trans (hφseq n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hgrad_eq (n : ℕ) (x : Euclid3) :
      ∇ (φseq n : WithLp 2 (ℝ × Euc2) → ℝ) (tsEuc3ToProd x) =
        tsEuc3ToProd (WithLp.toLp 2 fun k : Fin 3 ↦ partialDerivReal k (φn n) x) := by
    apply ext_inner_right ℝ; intro z
    have hd := ((φseq n).contDiff.differentiable (by simp) (tsEuc3ToProd x)).hasFDerivAt
    have hcomp := hd.comp x tsEuc3ToProd.toContinuousLinearMap.hasFDerivAt
    let p := tsEuc3ToProd.symm z
    have hp_eq : p = ∑ k : Fin 3, p k • e3 k := by ext k; simp [e3, Pi.single_apply]
    have hz_eq : tsEuc3ToProd p = ∑ k : Fin 3, p k • tsEuc3ToProd (e3 k) := by
      calc tsEuc3ToProd p = tsEuc3ToProd (∑ k : Fin 3, p k • e3 k) := congrArg tsEuc3ToProd hp_eq
        _ = ∑ k : Fin 3, p k • tsEuc3ToProd (e3 k) := by rw [map_sum]; simp [map_smul]
    have hL : inner ℝ (∇ (φseq n : WithLp 2 (ℝ × Euc2) → ℝ) (tsEuc3ToProd x)) z =
        fderiv ℝ (φseq n : WithLp 2 (ℝ × Euc2) → ℝ) (tsEuc3ToProd x) z := by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    rw [hL, show z = tsEuc3ToProd p from (tsEuc3ToProd.apply_symm_apply z).symm,
      tsEuc3ToProd.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    conv_lhs => rw [hz_eq, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, star_trivial]
    change p k * (fderiv ℝ (φseq n : WithLp 2 (ℝ × Euc2) → ℝ) (tsEuc3ToProd x))
        (tsEuc3ToProd (e3 k)) = p k * partialDerivReal k (φn n) x
    rw [partialDerivReal_apply]
    change p k * (fderiv ℝ (φseq n : WithLp 2 (ℝ × Euc2) → ℝ) (tsEuc3ToProd x))
        (tsEuc3ToProd (e3 k)) =
      p k * (fderiv ℝ ((φseq n : WithLp 2 (ℝ × Euc2) → ℝ) ∘ tsEuc3ToProd) x) (e3 k)
    rw [hcomp.fderiv]; rfl
  refine ⟨φn, hφn_s, ?_, fun k ↦ ?_⟩
  · refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) hφ_lim
    let wn := W1p.restrictL (le_top : normalHalfSpace (E := Euc2) 0 ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ 2 (φseq n))
    have htop : W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 (φseq n)) =ᵐ[volume]
        (φseq n : WithLp 2 (ℝ × Euc2) → ℝ) := by
      rw [W1p.value_ofTestFunctionₗ]
      have h := testFunctionLp_apply_ae (mu := (volume : Measure (WithLp 2 (ℝ × Euc2))))
        2 (φseq n)
      simp only [Opens.coe_top, Measure.restrict_univ] at h; exact h
    have hv1 := (W1p.value_restrictL_ae (le_top : normalHalfSpace (E := Euc2) 0 ≤ ⊤) _).trans
      (ae_mono Measure.restrict_le_self htop)
    have hae : W1p.value (wn - w) =ᵐ[volume.restrict
        (normalHalfSpace (E := Euc2) 0 : Set (WithLp 2 (ℝ × Euc2)))]
        (fun x ↦ φn n x - u x) ∘ tsEuc3ToProd.symm := by
      filter_upwards [W1p.value_sub_ae wn w, hv1, hw_v] with y h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; dsimp only [Function.comp_apply, φn]
      rw [tsEuc3ToProd.apply_symm_apply]
    have hsm : AEStronglyMeasurable (fun x ↦ φn n x - u x) μHs :=
      ((φseq n).continuous.comp tsEuc3ToProd.continuous).aestronglyMeasurable.sub
        hu_m.aestronglyMeasurable
    have hnorm : lpNorm (fun x ↦ φn n x - u x) 2 μHs = ‖W1p.value (wn - w)‖ := by
      rw [Lp.norm_def, lpNorm, eLpNorm_congr_ae hae, eLpNorm_comp_measurePreserving hsm hmp_s]
    exact hnorm.le.trans (W1p.norm_value_le (wn - w))
  · refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) hφ_lim
    let wn := W1p.restrictL (le_top : normalHalfSpace (E := Euc2) 0 ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ 2 (φseq n))
    have htop : W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 (φseq n)) =ᵐ[volume]
        ∇ (φseq n : WithLp 2 (ℝ × Euc2) → ℝ) := by
      rw [W1p.gradient_ofTestFunctionₗ]
      have h := gradientTestFunctionLp_apply_ae
        (mu := (volume : Measure (WithLp 2 (ℝ × Euc2)))) 2 (φseq n)
      simp only [Opens.coe_top, Measure.restrict_univ] at h; exact h
    have hg1 := (W1p.gradient_restrictL_ae (le_top : normalHalfSpace (E := Euc2) 0 ≤ ⊤) _).trans
      (ae_mono Measure.restrict_le_self htop)
    have hgsub : W1p.gradient (wn - w) =ᵐ[volume.restrict
        (normalHalfSpace (E := Euc2) 0 : Set (WithLp 2 (ℝ × Euc2)))]
        fun y ↦ W1p.gradient wn y - W1p.gradient w y := by
      rw [W1p.gradient_sub]; exact Lp.coeFn_sub _ _
    have hae : W1p.gradient (wn - w) =ᵐ[volume.restrict
        (normalHalfSpace (E := Euc2) 0 : Set (WithLp 2 (ℝ × Euc2)))]
        fun y ↦ tsEuc3ToProd
          (WithLp.toLp 2 (fun j : Fin 3 ↦ partialDerivReal j (φn n) (tsEuc3ToProd.symm y)) -
            Du (tsEuc3ToProd.symm y)) := by
      filter_upwards [hgsub, hg1, hw_g] with y h1 h2 h3
      rw [h1, h2, h3, map_sub, ← hgrad_eq n (tsEuc3ToProd.symm y), tsEuc3ToProd.apply_symm_apply]
    have hcd (j : Fin 3) : Continuous (partialDerivReal j (φn n)) :=
      ((hφn_s n).partialDerivReal j).2.1.continuous
    have hsm : AEStronglyMeasurable
        (fun x ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ partialDerivReal j (φn n) x) - Du x) μHs :=
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi hcd)).aestronglyMeasurable.sub
        hDu_m.aestronglyMeasurable
    have heq : eLpNorm (W1p.gradient (wn - w)) 2
        (volume.restrict (normalHalfSpace (E := Euc2) 0 : Set (WithLp 2 (ℝ × Euc2)))) =
        eLpNorm (fun x ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ partialDerivReal j (φn n) x) - Du x)
          2 μHs := by
      rw [eLpNorm_congr_ae hae]
      have hsm_c := hsm.comp_measurePreserving hmp_s
      have hnm : eLpNorm (fun y ↦ tsEuc3ToProd
            (WithLp.toLp 2 (fun j : Fin 3 ↦ partialDerivReal j (φn n) (tsEuc3ToProd.symm y)) -
              Du (tsEuc3ToProd.symm y))) 2
            (volume.restrict (normalHalfSpace (E := Euc2) 0 : Set (WithLp 2 (ℝ × Euc2)))) =
          eLpNorm ((fun x ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ partialDerivReal j (φn n) x) - Du x) ∘
            tsEuc3ToProd.symm) 2
            (volume.restrict (normalHalfSpace (E := Euc2) 0 : Set (WithLp 2 (ℝ × Euc2)))) :=
        eLpNorm_congr_norm_ae (p := 2)
          (tsEuc3ToProd.continuous.comp_aestronglyMeasurable hsm_c) hsm_c
          (Eventually.of_forall fun y ↦ tsEuc3ToProd.norm_map _)
      rw [hnm, eLpNorm_comp_measurePreserving hsm hmp_s]
    have hle : lpNorm (fun x ↦ partialDerivReal k (φn n) x - Du x k) 2 μHs ≤
        lpNorm (fun x ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ partialDerivReal j (φn n) x) - Du x)
          2 μHs :=
      ENNReal.toReal_mono (by rw [← heq]; exact (Lp.memLp _).eLpNorm_ne_top)
        (eLpNorm_mono_ae ((hcd k).aestronglyMeasurable.sub
          ((EuclideanSpace.proj (𝕜 := ℝ) k : Euclid3 →L[ℝ] ℝ).comp_memLp'
            hDu_m).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
              (WithLp.toLp 2 (fun j : Fin 3 ↦ partialDerivReal j (φn n) x) - Du x) k))
    have hwn_le : lpNorm (fun x ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ partialDerivReal j (φn n) x) -
        Du x) 2 μHs ≤ ‖wn - w‖ := by
      calc lpNorm (fun x ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ partialDerivReal j (φn n) x) -
            Du x) 2 μHs
          = (eLpNorm (W1p.gradient (wn - w)) 2
              (volume.restrict
                (normalHalfSpace (E := Euc2) 0 : Set (WithLp 2 (ℝ × Euc2))))).toReal := by
            rw [lpNorm, heq]
        _ = ‖W1p.gradient (wn - w)‖ := (Lp.norm_def _).symm
        _ ≤ ‖wn - w‖ := W1p.norm_gradient_le (wn - w)
    exact hle.trans hwn_le

/-- $H^1(\mathbb{R}^3_+)$ uniqueness for the homogeneous bent half-space Neumann resolvent
($\lambda > 0$), proved by reflection-extension density of $C_c^\infty(\mathbb{R}^3)$ in
$H^1(\mathbb{R}^3_+)$ and pointwise coercivity of $I + B(\nabla'\psi)$. -/
theorem bentHalfSpace_h1_unique {lam : ℝ} (hlam : 0 < lam)
    {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    {M : ℝ} (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ M)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hv : MemLp v 2 (volume.restrict halfSpace3))
    (hDv : MemLp Dv 2 (volume.restrict halfSpace3))
    (hsol : IsBentHalfSpaceNeumann ψ lam 0 0 0 v Dv) :
    v =ᵐ[volume.restrict halfSpace3] 0 ∧ Dv =ᵐ[volume.restrict halfSpace3] 0 := by
  have hM_nn : 0 ≤ M := (norm_nonneg (fderiv ℝ ψ 0)).trans (hDψ_bd 0)
  have hC_nn : 0 ≤ M + 2 * M ^ 2 := by positivity
  have hslope_bd (α : Fin 2) (x : Euclid3) : |bentSlope ψ α x| ≤ M := by
    change |fderiv ℝ ψ (tangentialCoord x) (e2 α)| ≤ M
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa [e2] using hDψ_bd _)
  have hcoeff_bd (j k : Fin 3) (x : Euclid3) : |bentCoeff ψ j k x| ≤ M + 2 * M ^ 2 := by
    fin_cases j <;> fin_cases k
    · change |(0 : ℝ)| ≤ M + 2 * M ^ 2; rw [abs_zero]; exact hC_nn
    · change |(0 : ℝ)| ≤ M + 2 * M ^ 2; rw [abs_zero]; exact hC_nn
    · change |-bentSlope ψ 0 x| ≤ M + 2 * M ^ 2
      rw [abs_neg]; nlinarith [hslope_bd 0 x, sq_nonneg M]
    · change |(0 : ℝ)| ≤ M + 2 * M ^ 2; rw [abs_zero]; exact hC_nn
    · change |(0 : ℝ)| ≤ M + 2 * M ^ 2; rw [abs_zero]; exact hC_nn
    · change |-bentSlope ψ 1 x| ≤ M + 2 * M ^ 2
      rw [abs_neg]; nlinarith [hslope_bd 1 x, sq_nonneg M]
    · change |-bentSlope ψ 0 x| ≤ M + 2 * M ^ 2
      rw [abs_neg]; nlinarith [hslope_bd 0 x, sq_nonneg M]
    · change |-bentSlope ψ 1 x| ≤ M + 2 * M ^ 2
      rw [abs_neg]; nlinarith [hslope_bd 1 x, sq_nonneg M]
    · change |(bentSlope ψ 0 x) ^ 2 + (bentSlope ψ 1 x) ^ 2| ≤ M + 2 * M ^ 2
      rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      nlinarith [sq_abs (bentSlope ψ 0 x), sq_abs (bentSlope ψ 1 x),
        abs_nonneg (bentSlope ψ 0 x), abs_nonneg (bentSlope ψ 1 x),
        hslope_bd 0 x, hslope_bd 1 x, hM_nn]
  have hcoeff_cont (j k : Fin 3) : Continuous (bentCoeff ψ j k) := by
    have hsc (α : Fin 2) : Continuous (bentSlope ψ α) := by
      have htan : Continuous (tangentialCoord : Euclid3 → Euc2) :=
        ((WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap).continuous
      exact ((ContinuousLinearMap.apply ℝ ℝ (e2 α)).continuous.comp
        ((hψ_cd.continuous_fderiv one_ne_zero).comp htan))
    fin_cases j <;> fin_cases k
    · exact continuous_const
    · exact continuous_const
    · exact (hsc 0).neg
    · exact continuous_const
    · exact continuous_const
    · exact (hsc 1).neg
    · exact (hsc 0).neg
    · exact (hsc 1).neg
    · exact ((hsc 0).pow 2).add ((hsc 1).pow 2)
  have hpart (part : ℂ →L[ℝ] ℝ)
      (hwk : ∀ k : Fin 3, HasMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k)
        (fun x ↦ part (v x)) (fun x ↦ part (Dv x k))) :
      (fun x ↦ part (v x)) =ᵐ[μHs] 0 ∧
      ∀ k : Fin 3, (fun x ↦ part (Dv x k)) =ᵐ[μHs] 0 := by
    let u : Euclid3 → ℝ := fun x ↦ part (v x)
    let Du : Euclid3 → Euclid3 := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Dv x k)
    have hu_m : MemLp u 2 μHs := part.comp_memLp' hv
    have hDu_m : MemLp Du 2 μHs :=
      memLp_piLp_iff.mpr fun k ↦ part.comp_memLp' (memLp_piLp_apply hDv k)
    obtain ⟨φn, hφn_s, hφ_u, hφ_Du⟩ := halfSpace_test_approx_h1 hu_m hDu_m hwk
    have hpair_lim {a : Euclid3 → ℝ} (ha : MemLp a 2 μHs) {bn : ℕ → Euclid3 → ℝ}
        {b : Euclid3 → ℝ} (hbn : ∀ n, MemLp (bn n) 2 μHs) (hb : MemLp b 2 μHs)
        (ht : Tendsto (fun n ↦ lpNorm (fun x ↦ bn n x - b x) 2 μHs) atTop (𝓝 0)) :
        Tendsto (fun n ↦ ∫ x in halfSpace3, a x * bn n x) atTop
          (𝓝 (∫ x in halfSpace3, a x * b x)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have hzero : Tendsto (fun n ↦ lpNorm a 2 μHs *
          lpNorm (fun x ↦ bn n x - b x) 2 μHs) atTop (𝓝 0) := by
        simpa using ht.const_mul (lpNorm a 2 μHs)
      filter_upwards [(Metric.tendsto_nhds.mp hzero) ε hε] with n hn
      rw [Real.dist_eq, ← integral_sub (f := fun x ↦ a x * bn n x) (g := fun x ↦ a x * b x)
        (ha.integrable_mul (hbn n)) (ha.integrable_mul hb)]
      have heq : (fun x ↦ a x * bn n x - a x * b x) = fun x ↦ a x * (bn n x - b x) := by
        ext x; ring
      rw [heq]
      have hle : |∫ x in halfSpace3, a x * (bn n x - b x)| ≤
          lpNorm a 2 μHs * lpNorm (fun x ↦ bn n x - b x) 2 μHs := by
        simpa only [Real.norm_eq_abs] using
          (integrable_mul_and_norm_integral_le (f := a) (g := fun x ↦ bn n x - b x)
            ha ((hbn n).sub hb)).2
      exact hle.trans_lt ((le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hn))
    have hmem_s (h : Euclid3 → ℝ) (hh : IsSmoothCompactSupportedOn Set.univ h) :
        MemLp h 2 μHs :=
      (hh.2.1.continuous.memLp_of_hasCompactSupport hh.1).restrict halfSpace3
    have hDu_k (k : Fin 3) : MemLp (fun x ↦ Du x k) 2 μHs :=
      (EuclideanSpace.proj (𝕜 := ℝ) k : Euclid3 →L[ℝ] ℝ).comp_memLp' hDu_m
    have hbc_Du (j k : Fin 3) : MemLp (fun x ↦ bentCoeff ψ j k x * Du x k) 2 μHs :=
      (lpNorm_smul_real_le hC_nn (hcoeff_cont j k).aestronglyMeasurable
        (Eventually.of_forall (hcoeff_bd j k)) (hDu_k k)).1
    have hEq_n (n : ℕ) : (∫ x in halfSpace3, lam * u x * φn n x) +
        (∑ k : Fin 3, ∫ x in halfSpace3, Du x k * partialDerivReal k (φn n) x) +
        ∑ j : Fin 3, ∑ k : Fin 3,
          ∫ x in halfSpace3, (bentCoeff ψ j k x * Du x k) * partialDerivReal j (φn n) x = 0 := by
      have hc := hsol.2.2 (φn n) (hφn_s n)
      simp only [Pi.zero_apply, WithLp.ofLp_zero, zero_mul, add_zero, integral_zero] at hc
      have hi_c : Integrable (fun x ↦ (lam : ℂ) * v x * (φn n x : ℂ) +
          ∑ k : Fin 3, Dv x k * (partialDerivReal k (φn n) x : ℂ) +
          ∑ j : Fin 3, ∑ k : Fin 3, (bentCoeff ψ j k x : ℂ) * Dv x k *
            (partialDerivReal j (φn n) x : ℂ)) μHs :=
        ((hv.const_mul (lam : ℂ)).integrable_mul
          (Complex.ofRealCLM.comp_memLp' (hmem_s _ (hφn_s n)))).add
          (integrable_finsetSum Finset.univ fun k _ ↦
            (memLp_piLp_apply hDv k).integrable_mul
              (Complex.ofRealCLM.comp_memLp' (hmem_s _ ((hφn_s n).partialDerivReal k)))) |>.add
          (integrable_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun k _ ↦
              ((lpNorm_mul_real_le hC_nn (hcoeff_cont j k).aestronglyMeasurable
                (Eventually.of_forall (hcoeff_bd j k)) (memLp_piLp_apply hDv k)).1).integrable_mul
                (Complex.ofRealCLM.comp_memLp' (hmem_s _ ((hφn_s n).partialDerivReal j))))
      have hp0 := (part.integral_comp_comm hi_c).trans (by rw [hc, map_zero])
      have hmap_r (r : ℝ) (z : ℂ) : part ((r : ℂ) * z) = r * part z := by
        simpa only [Complex.real_smul, smul_eq_mul] using part.map_smul r z
      have hmap_r' (z : ℂ) (r : ℝ) : part (z * (r : ℂ)) = part z * r := by
        rw [mul_comm, hmap_r, mul_comm]
      have hsimp : (fun x ↦ part ((lam : ℂ) * v x * (φn n x : ℂ) +
          ∑ k : Fin 3, Dv x k * (partialDerivReal k (φn n) x : ℂ) +
          ∑ j : Fin 3, ∑ k : Fin 3, (bentCoeff ψ j k x : ℂ) * Dv x k *
            (partialDerivReal j (φn n) x : ℂ))) =
          fun x ↦ lam * u x * φn n x + ∑ k : Fin 3, Du x k * partialDerivReal k (φn n) x +
            ∑ j : Fin 3, ∑ k : Fin 3,
              (bentCoeff ψ j k x * Du x k) * partialDerivReal j (φn n) x := by
        ext x; simp only [map_add, map_sum, hmap_r', hmap_r]; rfl
      rw [hsimp] at hp0
      have hi0 : Integrable (fun x ↦ lam * u x * φn n x) μHs :=
        (hu_m.const_mul lam).integrable_mul (hmem_s _ (hφn_s n))
      have hi1 (k : Fin 3) : Integrable (fun x ↦ Du x k * partialDerivReal k (φn n) x) μHs :=
        (hDu_k k).integrable_mul (hmem_s _ ((hφn_s n).partialDerivReal k))
      have hi2 (j k : Fin 3) :
          Integrable (fun x ↦ (bentCoeff ψ j k x * Du x k) * partialDerivReal j (φn n) x) μHs :=
        (hbc_Du j k).integrable_mul (hmem_s _ ((hφn_s n).partialDerivReal j))
      have hi1s : Integrable (fun x ↦ ∑ k : Fin 3, Du x k * partialDerivReal k (φn n) x) μHs :=
        integrable_finsetSum Finset.univ fun k _ ↦ hi1 k
      have hi01 : Integrable (fun x ↦ lam * u x * φn n x +
          ∑ k : Fin 3, Du x k * partialDerivReal k (φn n) x) μHs := hi0.add hi1s
      have hi2s : Integrable (fun x ↦ ∑ j : Fin 3, ∑ k : Fin 3,
          (bentCoeff ψ j k x * Du x k) * partialDerivReal j (φn n) x) μHs :=
        integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
          hi2 j k
      rw [integral_add hi01 hi2s, integral_add hi0 hi1s,
        integral_finsetSum Finset.univ fun k _ ↦ hi1 k,
        integral_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦ hi2 j k] at hp0
      simpa only [integral_finsetSum Finset.univ fun k _ ↦ hi2 _ k] using hp0
    have hT0 := hpair_lim (hu_m.const_mul lam) (fun n ↦ hmem_s _ (hφn_s n)) hu_m hφ_u
    have hT1 := tendsto_finsetSum Finset.univ fun k : Fin 3 ↦ fun _ ↦
      hpair_lim (hDu_k k) (fun n ↦ hmem_s _ ((hφn_s n).partialDerivReal k)) (hDu_k k) (hφ_Du k)
    have hT2 := tendsto_finsetSum Finset.univ fun j : Fin 3 ↦ fun _ ↦
      tendsto_finsetSum Finset.univ fun k : Fin 3 ↦ fun _ ↦
        hpair_lim (hbc_Du j k) (fun n ↦ hmem_s _ ((hφn_s n).partialDerivReal j))
          (hDu_k j) (hφ_Du j)
    have hlim0 := tendsto_nhds_unique ((hT0.add hT1).add hT2 |>.congr hEq_n) tendsto_const_nhds
    have hi0 : Integrable (fun x ↦ lam * u x * u x) μHs := (hu_m.const_mul lam).integrable_mul hu_m
    have hi1 (k : Fin 3) : Integrable (fun x ↦ Du x k * Du x k) μHs :=
      (hDu_k k).integrable_mul (hDu_k k)
    have hi2 (j k : Fin 3) : Integrable (fun x ↦ (bentCoeff ψ j k x * Du x k) * Du x j) μHs :=
      (hbc_Du j k).integrable_mul (hDu_k j)
    have hi1s : Integrable (fun x ↦ ∑ k : Fin 3, Du x k * Du x k) μHs :=
      integrable_finsetSum Finset.univ fun k _ ↦ hi1 k
    have hi01 : Integrable (fun x ↦ lam * u x * u x + ∑ k : Fin 3, Du x k * Du x k) μHs :=
      hi0.add hi1s
    have hi2s : Integrable (fun x ↦ ∑ j : Fin 3, ∑ k : Fin 3,
        (bentCoeff ψ j k x * Du x k) * Du x j) μHs :=
      integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦ hi2 j k
    have hquad (x : Euclid3) : lam * u x * u x + ∑ k : Fin 3, Du x k * Du x k +
        ∑ j : Fin 3, ∑ k : Fin 3, (bentCoeff ψ j k x * Du x k) * Du x j =
        lam * (u x) ^ 2 + (Du x 0 - bentSlope ψ 0 x * Du x 2) ^ 2 +
          (Du x 1 - bentSlope ψ 1 x * Du x 2) ^ 2 + (Du x 2) ^ 2 := by
      have h00 : bentCoeff ψ 0 0 x = 0 := rfl
      have h01 : bentCoeff ψ 0 1 x = 0 := rfl
      have h02 : bentCoeff ψ 0 2 x = -bentSlope ψ 0 x := rfl
      have h10 : bentCoeff ψ 1 0 x = 0 := rfl
      have h11 : bentCoeff ψ 1 1 x = 0 := rfl
      have h12 : bentCoeff ψ 1 2 x = -bentSlope ψ 1 x := rfl
      have h20 : bentCoeff ψ 2 0 x = -bentSlope ψ 0 x := rfl
      have h21 : bentCoeff ψ 2 1 x = -bentSlope ψ 1 x := rfl
      have h22 : bentCoeff ψ 2 2 x = (bentSlope ψ 0 x) ^ 2 + (bentSlope ψ 1 x) ^ 2 := rfl
      simp only [Fin.sum_univ_three, Fin.isValue, h00, h01, h02, h10, h11, h12, h20, h21, h22]
      ring
    have hcomb : ∫ x in halfSpace3,
        (lam * (u x) ^ 2 + (Du x 0 - bentSlope ψ 0 x * Du x 2) ^ 2 +
          (Du x 1 - bentSlope ψ 1 x * Du x 2) ^ 2 + (Du x 2) ^ 2) = 0 := by
      have hre : (∫ x in halfSpace3, lam * u x * u x) +
          (∑ k : Fin 3, ∫ x in halfSpace3, Du x k * Du x k) +
          ∑ j : Fin 3, ∑ k : Fin 3, ∫ x in halfSpace3, (bentCoeff ψ j k x * Du x k) * Du x j =
          ∫ x in halfSpace3,
            (lam * (u x) ^ 2 + (Du x 0 - bentSlope ψ 0 x * Du x 2) ^ 2 +
              (Du x 1 - bentSlope ψ 1 x * Du x 2) ^ 2 + (Du x 2) ^ 2) := by
        simp_rw [← integral_finsetSum Finset.univ fun k _ ↦ hi2 _ k]
        rw [← integral_finsetSum Finset.univ fun j _ ↦
              integrable_finsetSum Finset.univ fun k _ ↦ hi2 j k,
          ← integral_finsetSum Finset.univ fun k _ ↦ hi1 k,
          ← integral_add hi0 hi1s, ← integral_add hi01 hi2s]
        exact integral_congr_ae (Eventually.of_forall hquad)
      exact hre.symm.trans hlim0
    have hint_comb : Integrable (fun x ↦ lam * (u x) ^ 2 +
        (Du x 0 - bentSlope ψ 0 x * Du x 2) ^ 2 +
        (Du x 1 - bentSlope ψ 1 x * Du x 2) ^ 2 + (Du x 2) ^ 2) μHs :=
      (hi01.add hi2s).congr (Eventually.of_forall hquad)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ by
      positivity) hint_comb).mp hcomb
    refine ⟨hae0.mono fun x hx ↦ ?_, fun k ↦ hae0.mono fun x hx ↦ ?_⟩
    · dsimp only [Pi.zero_apply] at hx ⊢
      have hsq : (u x) ^ 2 = 0 := by
        nlinarith [sq_nonneg (u x), sq_nonneg (Du x 0 - bentSlope ψ 0 x * Du x 2),
          sq_nonneg (Du x 1 - bentSlope ψ 1 x * Du x 2), sq_nonneg (Du x 2)]
      exact sq_eq_zero_iff.mp hsq
    · dsimp only [Pi.zero_apply] at hx ⊢
      have h2z : Du x 2 = 0 := sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg (u x), sq_nonneg (Du x 0 - bentSlope ψ 0 x * Du x 2),
          sq_nonneg (Du x 1 - bentSlope ψ 1 x * Du x 2), sq_nonneg (Du x 2)])
      fin_cases k
      · have h0z : Du x 0 - bentSlope ψ 0 x * Du x 2 = 0 := sq_eq_zero_iff.mp (by
          nlinarith [sq_nonneg (u x), sq_nonneg (Du x 0 - bentSlope ψ 0 x * Du x 2),
            sq_nonneg (Du x 1 - bentSlope ψ 1 x * Du x 2), sq_nonneg (Du x 2)])
        rw [h2z, mul_zero, sub_zero] at h0z; exact h0z
      · have h1z : Du x 1 - bentSlope ψ 1 x * Du x 2 = 0 := sq_eq_zero_iff.mp (by
          nlinarith [sq_nonneg (u x), sq_nonneg (Du x 0 - bentSlope ψ 0 x * Du x 2),
            sq_nonneg (Du x 1 - bentSlope ψ 1 x * Du x 2), sq_nonneg (Du x 2)])
        rw [h2z, mul_zero, sub_zero] at h1z; exact h1z
      · exact h2z
  obtain ⟨hre_v, hre_Dv⟩ := hpart Complex.reCLM (fun k ↦ (hsol.1 k).1)
  obtain ⟨him_v, him_Dv⟩ := hpart Complex.imCLM (fun k ↦ (hsol.1 k).2)
  refine ⟨?_, ?_⟩
  · filter_upwards [hre_v, him_v] with x h1 h2; exact Complex.ext h1 h2
  · filter_upwards [ae_all_iff.mpr hre_Dv, ae_all_iff.mpr him_Dv] with x h1 h2
    ext k; exact Complex.ext (h1 k) (h2 k)

/-- Distributional PDE on $\mathbb{R}^3$ satisfied by `D.indicator (η₀ * v)` when `v` solves the
truncated Neumann resolvent problem on `D` and `η₀ ∈ C_c^∞(D)`. -/
private lemma interior_localize_distributional_pde {D : Set Euclid3} (hD : IsOpen D)
    {q lam : ℝ} (hq : 1 < q) {η₀ : Euclid3 → ℝ} (hη₀ : IsSmoothCompactSupportedOn D η₀)
    {g v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hsol : IsTruncatedNeumannResolvent D lam g v Dv)
    (hg : MemLp g (pQ q) (volume.restrict D)) (hv : MemLp v (pQ q) (volume.restrict D))
    (hDv : MemLp Dv (pQ q) (volume.restrict D))
    (φ : Euclid3 → ℝ) (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    let w0 : Euclid3 → ℂ := D.indicator fun x ↦ (η₀ x : ℂ) * v x
    let F0 : Euclid3 → ℂ := D.indicator fun x ↦ (η₀ x : ℂ) * g x -
      2 * ∑ k : Fin 3, (partialDerivReal k η₀ x : ℂ) * Dv x k -
      ((∑ k : Fin 3, multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x : ℝ) : ℂ) *
        v x
    ∫ x : Euclid3, w0 x * ((lam : ℂ) * (φ x : ℂ) -
      ∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) =
    ∫ x : Euclid3, F0 x * (φ x : ℂ) := by
  intro w0 F0; set μD := volume.restrict D
  have : (pQ q).HolderConjugate (pQ (q / (q - 1))) := holderConjugate_ofReal_div hq
  have hηφ : IsSmoothCompactSupportedOn D (fun x ↦ η₀ x * φ x) :=
    ⟨hη₀.1.mul_right, hη₀.2.1.mul hφ.2.1, tsupport_mul_subset_left.trans hη₀.2.2⟩
  have hηφ_u : IsSmoothCompactSupportedOn Set.univ (fun x ↦ η₀ x * φ x) :=
    ⟨hηφ.1, hηφ.2.1, fun _ _ ↦ trivial⟩
  have hsm_q' (h : Euclid3 → ℝ) (hh : IsSmoothCompactSupportedOn Set.univ h) :
      MemLp (fun x ↦ (h x : ℂ)) (pQ (q / (q - 1))) μD :=
    (Complex.ofRealCLM.comp_memLp' (hh.2.1.continuous.memLp_of_hasCompactSupport hh.1)).restrict D
  have hprod_d (k : Fin 3) (x : Euclid3) :
      partialDerivReal k (fun y ↦ η₀ y * φ y) x =
        partialDerivReal k η₀ x * φ x + η₀ x * partialDerivReal k φ x := by
    have hd1 := (hη₀.2.1.differentiable (by simp) x).hasFDerivAt
    have hd2 := (hφ.2.1.differentiable (by simp) x).hasFDerivAt
    rw [partialDerivReal_apply, (hd1.fun_mul hd2).fderiv]
    simp [partialDerivReal_apply]; ring
  have hwk_ibp (k : Fin 3) :
      ∫ x in D, v x *
        ((η₀ x * multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℝ) : ℂ) =
      -∫ x in D, (Dv x k * (η₀ x : ℂ) + v x * (partialDerivReal k η₀ x : ℂ)) *
        (partialDerivReal k φ x : ℂ) := by
    have hψk : IsSmoothCompactSupportedOn D (fun x ↦ η₀ x * partialDerivReal k φ x) :=
      ⟨hη₀.1.mul_right, hη₀.2.1.mul (hφ.partialDerivReal k).2.1,
        tsupport_mul_subset_left.trans hη₀.2.2⟩
    have h1 := (hsol.hasWeakGrad k).setIntegral_mul_eq hψk
    rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unit] at h1
    simp only [pow_one, neg_mul, one_mul] at h1
    have hd_prod (x : Euclid3) :
        partialDerivReal k (fun y ↦ η₀ y * partialDerivReal k φ y) x =
          partialDerivReal k η₀ x * partialDerivReal k φ x +
          η₀ x * multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x := by
      have hd1 := (hη₀.2.1.differentiable (by simp) x).hasFDerivAt
      have hd2 := ((hφ.partialDerivReal k).2.1.differentiable (by simp) x).hasFDerivAt
      rw [partialDerivReal_apply, (hd1.fun_mul hd2).fderiv,
        multiIndexPartialDeriv_add _ _ hφ.2.1,
        multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex]
      simp [partialDerivReal_apply]; ring
    simp_rw [hd_prod] at h1
    have hi_a : Integrable (fun x ↦ v x * ((partialDerivReal k η₀ x *
        partialDerivReal k φ x : ℝ) : ℂ)) μD :=
      (integrable_mul_and_norm_integral_le hv (hsm_q' _ ⟨(hη₀.partialDerivReal k).1.mul_right,
        (hη₀.partialDerivReal k).2.1.mul (hφ.partialDerivReal k).2.1, fun _ _ ↦ trivial⟩)).1
    have hi_b : Integrable (fun x ↦ v x * ((η₀ x *
        multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℝ) : ℂ)) μD :=
      (integrable_mul_and_norm_integral_le hv (hsm_q' _ ⟨hη₀.1.mul_right,
        hη₀.2.1.mul (hφ.multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)).2.1,
        fun _ _ ↦ trivial⟩)).1
    have hi_c : Integrable (fun x ↦ Dv x k * ((η₀ x * partialDerivReal k φ x : ℝ) : ℂ)) μD :=
      (integrable_mul_and_norm_integral_le (memLp_piLp_apply hDv k)
        (hsm_q' _ ⟨hψk.1, hψk.2.1, fun _ _ ↦ trivial⟩)).1
    have hsp1 : (fun x ↦ v x * ((partialDerivReal k η₀ x * partialDerivReal k φ x +
        η₀ x * multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℝ) : ℂ)) =
        fun x ↦ v x * ((partialDerivReal k η₀ x * partialDerivReal k φ x : ℝ) : ℂ) +
          v x * ((η₀ x *
            multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℝ) : ℂ) := by
      ext x; push_cast; ring
    rw [hsp1, integral_add hi_a hi_b] at h1
    have hsp2 : (fun x ↦ (Dv x k * (η₀ x : ℂ) + v x * (partialDerivReal k η₀ x : ℂ)) *
        (partialDerivReal k φ x : ℂ)) =
        fun x ↦ Dv x k * ((η₀ x * partialDerivReal k φ x : ℝ) : ℂ) +
          v x * ((partialDerivReal k η₀ x * partialDerivReal k φ x : ℝ) : ℂ) := by
      ext x; push_cast; ring
    rw [hsp2, integral_add hi_c hi_a]; linear_combination h1
  have hwk_ibp2 (k : Fin 3) :
      ∫ x in D, v x * ((partialDerivReal k η₀ x * partialDerivReal k φ x : ℝ) : ℂ) =
      -∫ x in D, (Dv x k * (partialDerivReal k η₀ x : ℂ) +
        v x * (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x : ℂ)) *
        (φ x : ℂ) := by
    have hψk : IsSmoothCompactSupportedOn D (fun x ↦ partialDerivReal k η₀ x * φ x) :=
      ⟨(hη₀.partialDerivReal k).1.mul_right, (hη₀.partialDerivReal k).2.1.mul hφ.2.1,
        tsupport_mul_subset_left.trans (hη₀.partialDerivReal k).2.2⟩
    have h1 := (hsol.hasWeakGrad k).setIntegral_mul_eq hψk
    rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unit] at h1
    simp only [pow_one, neg_mul, one_mul] at h1
    have hd_prod (x : Euclid3) :
        partialDerivReal k (fun y ↦ partialDerivReal k η₀ y * φ y) x =
          multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x * φ x +
          partialDerivReal k η₀ x * partialDerivReal k φ x := by
      have hd1 := ((hη₀.partialDerivReal k).2.1.differentiable (by simp) x).hasFDerivAt
      have hd2 := (hφ.2.1.differentiable (by simp) x).hasFDerivAt
      rw [partialDerivReal_apply, (hd1.fun_mul hd2).fderiv,
        multiIndexPartialDeriv_add _ _ hη₀.2.1,
        multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex]
      simp [partialDerivReal_apply]; ring
    simp_rw [hd_prod] at h1
    have hi_a : Integrable (fun x ↦ v x *
        ((multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x * φ x : ℝ) : ℂ)) μD :=
      (integrable_mul_and_norm_integral_le hv
        (hsm_q' _ ⟨(hη₀.multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)).1.mul_right,
          (hη₀.multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)).2.1.mul hφ.2.1,
          fun _ _ ↦ trivial⟩)).1
    have hi_b : Integrable (fun x ↦ v x *
        ((partialDerivReal k η₀ x * partialDerivReal k φ x : ℝ) : ℂ)) μD :=
      (integrable_mul_and_norm_integral_le hv
        (hsm_q' _ ⟨(hη₀.partialDerivReal k).1.mul_right,
          (hη₀.partialDerivReal k).2.1.mul (hφ.partialDerivReal k).2.1, fun _ _ ↦ trivial⟩)).1
    have hi_c : Integrable (fun x ↦ Dv x k * ((partialDerivReal k η₀ x * φ x : ℝ) : ℂ)) μD :=
      (integrable_mul_and_norm_integral_le (memLp_piLp_apply hDv k)
        (hsm_q' _ ⟨hψk.1, hψk.2.1, fun _ _ ↦ trivial⟩)).1
    have hsp1 : (fun x ↦ v x * ((multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x *
        φ x + partialDerivReal k η₀ x * partialDerivReal k φ x : ℝ) : ℂ)) =
        fun x ↦ v x * ((multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x *
            φ x : ℝ) : ℂ) +
          v x * ((partialDerivReal k η₀ x * partialDerivReal k φ x : ℝ) : ℂ) := by
      ext x; push_cast; ring
    rw [hsp1, integral_add hi_a hi_b] at h1
    have hsp2 : (fun x ↦ (Dv x k * (partialDerivReal k η₀ x : ℂ) +
        v x * (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x : ℂ)) *
        (φ x : ℂ)) =
        fun x ↦ Dv x k * ((partialDerivReal k η₀ x * φ x : ℝ) : ℂ) +
          v x * ((multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x *
            φ x : ℝ) : ℂ) := by
      ext x; push_cast; ring
    rw [hsp2, integral_add hi_c hi_a]; linear_combination h1
  have hNeum := hsol.weak_eq (fun x ↦ η₀ x * φ x) hηφ_u
  simp_rw [hprod_d] at hNeum
  have hL_ind : ∫ x : Euclid3, w0 x * ((lam : ℂ) * (φ x : ℂ) -
      ∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) =
      ∫ x in D, ((η₀ x : ℂ) * v x) * ((lam : ℂ) * (φ x : ℂ) -
        ∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) := by
    rw [← integral_indicator hD.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ D <;> simp [w0, hx]
  have hR_ind : ∫ x : Euclid3, F0 x * (φ x : ℂ) =
      ∫ x in D, ((η₀ x : ℂ) * g x - 2 * ∑ k : Fin 3, (partialDerivReal k η₀ x : ℂ) * Dv x k -
        ((∑ k : Fin 3, multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x : ℝ) : ℂ) *
          v x) * (φ x : ℂ) := by
    rw [← integral_indicator hD.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ D <;> simp [F0, hx]
  rw [hL_ind, hR_ind]
  have hi_lv : Integrable (fun x ↦ (lam : ℂ) * v x * ((η₀ x * φ x : ℝ) : ℂ)) μD :=
    (integrable_mul_and_norm_integral_le (hv.const_mul (lam : ℂ)) (hsm_q' _ hηφ_u)).1
  have hi_d1 (k : Fin 3) :
      Integrable (fun x ↦ Dv x k * ((partialDerivReal k η₀ x * φ x : ℝ) : ℂ)) μD :=
    (integrable_mul_and_norm_integral_le (memLp_piLp_apply hDv k)
      (hsm_q' _ ⟨(hη₀.partialDerivReal k).1.mul_right,
        (hη₀.partialDerivReal k).2.1.mul hφ.2.1, fun _ _ ↦ trivial⟩)).1
  have hi_d2 (k : Fin 3) :
      Integrable (fun x ↦ Dv x k * ((η₀ x * partialDerivReal k φ x : ℝ) : ℂ)) μD :=
    (integrable_mul_and_norm_integral_le (memLp_piLp_apply hDv k)
      (hsm_q' _ ⟨hη₀.1.mul_right, hη₀.2.1.mul (hφ.partialDerivReal k).2.1,
        fun _ _ ↦ trivial⟩)).1
  have hi_v2 (k : Fin 3) : Integrable (fun x ↦ v x * ((η₀ x *
      multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℝ) : ℂ)) μD :=
    (integrable_mul_and_norm_integral_le hv
      (hsm_q' _ ⟨hη₀.1.mul_right,
        hη₀.2.1.mul (hφ.multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)).2.1,
        fun _ _ ↦ trivial⟩)).1
  have hi_v1 (k : Fin 3) :
      Integrable (fun x ↦ v x * ((partialDerivReal k η₀ x * partialDerivReal k φ x : ℝ) : ℂ)) μD :=
    (integrable_mul_and_norm_integral_le hv
      (hsm_q' _ ⟨(hη₀.partialDerivReal k).1.mul_right,
        (hη₀.partialDerivReal k).2.1.mul (hφ.partialDerivReal k).2.1, fun _ _ ↦ trivial⟩)).1
  have hi_v3 (k : Fin 3) : Integrable (fun x ↦ v x *
      ((multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x * φ x : ℝ) : ℂ)) μD :=
    (integrable_mul_and_norm_integral_le hv
      (hsm_q' _ ⟨(hη₀.multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)).1.mul_right,
        (hη₀.multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)).2.1.mul hφ.2.1,
        fun _ _ ↦ trivial⟩)).1
  have hi_g : Integrable (fun x ↦ g x * ((η₀ x * φ x : ℝ) : ℂ)) μD :=
    (integrable_mul_and_norm_integral_le hg (hsm_q' _ hηφ_u)).1
  have hi_d1s : Integrable
      (fun x ↦ ∑ k : Fin 3, Dv x k * ((partialDerivReal k η₀ x * φ x : ℝ) : ℂ)) μD :=
    integrable_finsetSum Finset.univ fun k _ ↦ hi_d1 k
  have hi_d2s : Integrable
      (fun x ↦ ∑ k : Fin 3, Dv x k * ((η₀ x * partialDerivReal k φ x : ℝ) : ℂ)) μD :=
    integrable_finsetSum Finset.univ fun k _ ↦ hi_d2 k
  have hi_v2s : Integrable (fun x ↦ ∑ k : Fin 3, v x * ((η₀ x *
      multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℝ) : ℂ)) μD :=
    integrable_finsetSum Finset.univ fun k _ ↦ hi_v2 k
  have hi_v3s : Integrable (fun x ↦ ∑ k : Fin 3, v x *
      ((multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x * φ x : ℝ) : ℂ)) μD :=
    integrable_finsetSum Finset.univ fun k _ ↦ hi_v3 k
  have hL_sp : ∫ x in D, ((η₀ x : ℂ) * v x) * ((lam : ℂ) * (φ x : ℂ) -
      ∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) =
      (∫ x in D, (lam : ℂ) * v x * ((η₀ x * φ x : ℝ) : ℂ)) -
      ∑ k : Fin 3, ∫ x in D, v x *
        ((η₀ x * multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℝ) : ℂ) := by
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hi_v2 k, ← integral_sub hi_lv hi_v2s]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Fin.sum_univ_three]; push_cast; ring
  have hR_sp : ∫ x in D, ((η₀ x : ℂ) * g x -
      2 * ∑ k : Fin 3, (partialDerivReal k η₀ x : ℂ) * Dv x k -
      ((∑ k : Fin 3, multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x : ℝ) : ℂ) *
        v x) * (φ x : ℂ) =
      (∫ x in D, g x * ((η₀ x * φ x : ℝ) : ℂ)) -
      (2 * ∑ k : Fin 3, ∫ x in D, Dv x k * ((partialDerivReal k η₀ x * φ x : ℝ) : ℂ)) -
      ∑ k : Fin 3, ∫ x in D, v x *
        ((multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x * φ x : ℝ) : ℂ) := by
    have hi_2d1 : Integrable (fun x ↦ (2 : ℂ) *
        ∑ k : Fin 3, Dv x k * ((partialDerivReal k η₀ x * φ x : ℝ) : ℂ)) μD :=
      hi_d1s.const_mul 2
    have hi_gd1 : Integrable (fun x ↦ g x * ((η₀ x * φ x : ℝ) : ℂ) -
        (2 : ℂ) * ∑ k : Fin 3, Dv x k * ((partialDerivReal k η₀ x * φ x : ℝ) : ℂ)) μD :=
      hi_g.sub hi_2d1
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hi_d1 k, ← integral_const_mul (2 : ℂ),
      ← integral_finsetSum Finset.univ fun k _ ↦ hi_v3 k,
      ← integral_sub hi_g hi_2d1, ← integral_sub hi_gd1 hi_v3s]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Fin.sum_univ_three]; push_cast; ring
  have hNeum_sp : (∫ x in D, (lam : ℂ) * v x * ((η₀ x * φ x : ℝ) : ℂ)) +
      ∑ k : Fin 3, (∫ x in D, Dv x k * ((partialDerivReal k η₀ x * φ x : ℝ) : ℂ)) +
      ∑ k : Fin 3, (∫ x in D, Dv x k * ((η₀ x * partialDerivReal k φ x : ℝ) : ℂ)) =
      ∫ x in D, g x * ((η₀ x * φ x : ℝ) : ℂ) := by
    have hi_ld1 : Integrable (fun x ↦ (lam : ℂ) * v x * ((η₀ x * φ x : ℝ) : ℂ) +
        ∑ k : Fin 3, Dv x k * ((partialDerivReal k η₀ x * φ x : ℝ) : ℂ)) μD :=
      hi_lv.add hi_d1s
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hi_d1 k,
      ← integral_finsetSum Finset.univ fun k _ ↦ hi_d2 k,
      ← integral_add hi_lv hi_d1s, ← integral_add hi_ld1 hi_d2s]
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans hNeum
    push_cast; simp only [mul_add, Finset.sum_add_distrib]; ring
  rw [hL_sp, hR_sp]
  have hsum_ibp : -∑ k : Fin 3, ∫ x in D, v x *
      ((η₀ x * multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℝ) : ℂ) =
      ∑ k : Fin 3, (∫ x in D, Dv x k * ((η₀ x * partialDerivReal k φ x : ℝ) : ℂ)) -
      ∑ k : Fin 3, (∫ x in D, Dv x k * ((partialDerivReal k η₀ x * φ x : ℝ) : ℂ)) -
      ∑ k : Fin 3, ∫ x in D, v x *
        ((multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x * φ x : ℝ) : ℂ) := by
    simp_rw [hwk_ibp, Finset.sum_neg_distrib, neg_neg]
    have hterm (k : Fin 3) : ∫ x in D,
        (Dv x k * (η₀ x : ℂ) + v x * (partialDerivReal k η₀ x : ℂ)) *
          (partialDerivReal k φ x : ℂ) =
        (∫ x in D, Dv x k * ((η₀ x * partialDerivReal k φ x : ℝ) : ℂ)) -
        (∫ x in D, Dv x k * ((partialDerivReal k η₀ x * φ x : ℝ) : ℂ)) -
        ∫ x in D, v x *
          ((multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x * φ x : ℝ) : ℂ) := by
      have h1 : (fun x ↦ (Dv x k * (η₀ x : ℂ) + v x * (partialDerivReal k η₀ x : ℂ)) *
          (partialDerivReal k φ x : ℂ)) =
          fun x ↦ Dv x k * ((η₀ x * partialDerivReal k φ x : ℝ) : ℂ) +
            v x * ((partialDerivReal k η₀ x * partialDerivReal k φ x : ℝ) : ℂ) := by
        ext x; push_cast; ring
      have h2 : (fun x ↦ (Dv x k * (partialDerivReal k η₀ x : ℂ) +
          v x * (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x : ℂ)) *
          (φ x : ℂ)) =
          fun x ↦ Dv x k * ((partialDerivReal k η₀ x * φ x : ℝ) : ℂ) +
            v x * ((multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x *
              φ x : ℝ) : ℂ) := by
        ext x; push_cast; ring
      rw [h1, integral_add (hi_d2 k) (hi_v1 k), hwk_ibp2 k, h2, integral_add (hi_d1 k) (hi_v3 k)]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib]
  linear_combination hNeum_sp + hsum_ibp

/-- **Interior Neumann localization**: multiplying a weak Neumann solution on $D$ by an interior
cutoff $\eta_0 \in C_c^\infty(D)$ yields a whole-space distributional solution of
$(\lambda - \Delta)(\eta_0 v) = F_0$, giving $W^{2,q}(D)$ regularity and a $\lambda$-uniform
a priori estimate directly from `WholeSpaceSolver.lean` (for all $1 < q < \infty$ and $\lambda > 0$,
without assuming $D^2 v \in L^q$ a priori). -/
theorem interior_neumann_localize {D : Set Euclid3} (hD : IsOpen D) {q : ℝ} (hq : 1 < q)
    {η₀ : Euclid3 → ℝ} (hη₀ : IsSmoothCompactSupportedOn D η₀) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (lam : ℝ), 0 < lam →
      ∀ (g v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C),
        IsTruncatedNeumannResolvent D lam g v Dv →
        MemLp g (ENNReal.ofReal q) (volume.restrict D) →
        MemLp v (ENNReal.ofReal q) (volume.restrict D) →
        MemLp Dv (ENNReal.ofReal q) (volume.restrict D) →
        let w : Euclid3 → ℂ := fun x ↦ (η₀ x : ℂ) * v x
        let Dw : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
          (η₀ x : ℂ) * Dv x k + v x * (partialDerivReal k η₀ x : ℂ)
        ∃ D2w : Euclid3 → Mat3C,
          HasWeakSpatialGradVec D Dw D2w ∧
          MemLp w (ENNReal.ofReal q) (volume.restrict D) ∧
          MemLp Dw (ENNReal.ofReal q) (volume.restrict D) ∧
          MemLp D2w (ENNReal.ofReal q) (volume.restrict D) ∧
          lam * lpNorm w (ENNReal.ofReal q) (volume.restrict D) +
            Real.sqrt lam * lpNorm Dw (ENNReal.ofReal q) (volume.restrict D) +
            lpNorm D2w (ENNReal.ofReal q) (volume.restrict D) ≤
            C₀ * (lpNorm g (ENNReal.ofReal q) (volume.restrict D) +
              lpNorm v (ENNReal.ofReal q) (volume.restrict D) +
              lpNorm Dv (ENNReal.ofReal q) (volume.restrict D)) := by
  have : Fact (1 ≤ pQ q) := fact_pQ_ge_one hq.le
  have : (pQ q).HolderConjugate (pQ (q / (q - 1))) := holderConjugate_ofReal_div hq
  have hpq : (1 : ℝ≥0∞) < pQ q := ofReal_q_gt_one hq
  obtain ⟨Cws, hCws_pos, hRes_bd, _⟩ := exists_wholeSpaceRes_opNorm_le hpq ENNReal.ofReal_ne_top
  obtain ⟨B₀, hB₀⟩ := hη₀.1.exists_bound_of_continuous hη₀.2.1.continuous
  choose B1 hB1 using fun k : Fin 3 ↦
    (hη₀.partialDerivReal k).1.exists_bound_of_continuous (hη₀.partialDerivReal k).2.1.continuous
  have hlap_s : IsSmoothCompactSupportedOn D
      (fun x ↦ ∑ k : Fin 3, multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x) := by
    have h2 (k : Fin 3) := hη₀.multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
    refine ⟨?_, ContDiff.sum fun k _ ↦ (h2 k).2.1, fun x hx ↦ ?_⟩
    · convert HasCompactSupport.finset_sum (s := Finset.univ) fun k _ ↦ (h2 k).1 using 1
      ext y; simp
    · by_contra hxD
      have hall : ∀ k : Fin 3,
          multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ =ᶠ[𝓝 x] 0 := fun k ↦
        notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hxD ((h2 k).2.2 hm)
      have hev : (fun y ↦ ∑ k : Fin 3,
          multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hall 0, hall 1, hall 2] with y h0 h1 h2'
        simp [Fin.sum_univ_three, h0, h1, h2']
      exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hx
  obtain ⟨B2, hB2⟩ := hlap_s.1.exists_bound_of_continuous hlap_s.2.1.continuous
  let B : ℝ := max 1 (max B₀ (max B2 (∑ k : Fin 3, max (B1 k) 0)))
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB₀_le : ∀ x, |η₀ x| ≤ B := fun x ↦ by
    have h := hB₀ x; rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hB1_le (k : Fin 3) (x : Euclid3) : |partialDerivReal k η₀ x| ≤ B := by
    have h := hB1 k x; rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left (B1 k) 0).trans ((Finset.single_le_sum
      (fun j _ ↦ le_max_right (B1 j) 0) (Finset.mem_univ k)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hB2_le (x : Euclid3) :
      |∑ k : Fin 3, multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x| ≤ B := by
    have h := hB2 x; rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨13 * Cws * (8 * B), by positivity, fun lam hlam g v Dv hsol hg hv hDv ↦ ?_⟩
  set μD := volume.restrict D
  let w : Euclid3 → ℂ := fun x ↦ (η₀ x : ℂ) * v x
  let Dw : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
    (η₀ x : ℂ) * Dv x k + v x * (partialDerivReal k η₀ x : ℂ)
  let w0 : Euclid3 → ℂ := D.indicator w
  let F0 : Euclid3 → ℂ := D.indicator fun x ↦ (η₀ x : ℂ) * g x -
    2 * ∑ k : Fin 3, (partialDerivReal k η₀ x : ℂ) * Dv x k -
    ((∑ k : Fin 3, multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x : ℝ) : ℂ) * v x
  have hw_m : MemLp w (pQ q) μD :=
    (lpNorm_mul_real_le hB_pos.le hη₀.2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall hB₀_le) hv).1
  have hDw_k (k : Fin 3) : MemLp (fun x ↦ Dw x k) (pQ q) μD :=
    ((lpNorm_mul_real_le hB_pos.le hη₀.2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall hB₀_le) (memLp_piLp_apply hDv k)).1).add
      (((lpNorm_mul_real_le hB_pos.le (hη₀.partialDerivReal k).2.1.continuous.aestronglyMeasurable
        (Eventually.of_forall (hB1_le k)) hv).1).ae_eq (Eventually.of_forall fun x ↦ mul_comm _ _))
  have hDw_m : MemLp Dw (pQ q) μD := memLp_piLp_iff.mpr hDw_k
  have hw0_m : MemLp w0 (pQ q) μ₃ :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).mpr hw_m
  have hF0_D : MemLp (fun x ↦ (η₀ x : ℂ) * g x -
      2 * ∑ k : Fin 3, (partialDerivReal k η₀ x : ℂ) * Dv x k -
      ((∑ k : Fin 3, multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η₀ x : ℝ) : ℂ) *
        v x) (pQ q) μD := by
    have ht1 := (lpNorm_mul_real_le hB_pos.le hη₀.2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall hB₀_le) hg).1
    have ht2 : MemLp (fun x ↦ 2 * ∑ k : Fin 3, (partialDerivReal k η₀ x : ℂ) * Dv x k)
        (pQ q) μD :=
      (memLp_finsetSum Finset.univ fun k _ ↦
        (lpNorm_mul_real_le hB_pos.le (hη₀.partialDerivReal k).2.1.continuous.aestronglyMeasurable
          (Eventually.of_forall (hB1_le k)) (memLp_piLp_apply hDv k)).1).const_mul 2
    have ht3 := (lpNorm_mul_real_le hB_pos.le hlap_s.2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall hB2_le) hv).1
    exact (ht1.sub ht2).sub ht3
  have hF0_m : MemLp F0 (pQ q) μ₃ :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).mpr hF0_D
  have hF0_norm : lpNorm F0 (pQ q) μ₃ ≤
      8 * B * (lpNorm g (pQ q) μD + lpNorm v (pQ q) μD + lpNorm Dv (pQ q) μD) := by
    rw [lpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hD.measurableSet.nullMeasurableSet]
    have ht1 := lpNorm_mul_real_le hB_pos.le hη₀.2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall hB₀_le) hg
    have ht2k (k : Fin 3) := lpNorm_mul_real_le hB_pos.le
      (hη₀.partialDerivReal k).2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall (hB1_le k)) (memLp_piLp_apply hDv k)
    have ht2_m : MemLp (fun x ↦ 2 * ∑ k : Fin 3, (partialDerivReal k η₀ x : ℂ) * Dv x k)
        (pQ q) μD :=
      (memLp_finsetSum Finset.univ fun k _ ↦ (ht2k k).1).const_mul 2
    have ht2_n : lpNorm (fun x ↦ 2 * ∑ k : Fin 3, (partialDerivReal k η₀ x : ℂ) * Dv x k)
        (pQ q) μD ≤ 6 * B * lpNorm Dv (pQ q) μD := by
      have h1 : lpNorm (fun x ↦ 2 * ∑ k : Fin 3, (partialDerivReal k η₀ x : ℂ) * Dv x k)
          (pQ q) μD ≤
          2 * ∑ k : Fin 3, lpNorm (fun x ↦ (partialDerivReal k η₀ x : ℂ) * Dv x k) (pQ q) μD := by
        have hsc : lpNorm (fun x ↦ (2 : ℂ) * ∑ k : Fin 3, (partialDerivReal k η₀ x : ℂ) * Dv x k)
            (pQ q) μD = 2 * lpNorm (fun x ↦ ∑ k : Fin 3, (partialDerivReal k η₀ x : ℂ) * Dv x k)
              (pQ q) μD := by
          rw [lpNorm, lpNorm, show (fun x ↦ (2 : ℂ) * ∑ k : Fin 3,
              (partialDerivReal k η₀ x : ℂ) * Dv x k) = (2 : ℂ) • (fun x ↦ ∑ k : Fin 3,
              (partialDerivReal k η₀ x : ℂ) * Dv x k) by ext x; simp,
            eLpNorm_const_smul, ENNReal.toReal_mul]; simp
        rw [hsc]; refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        have hs := eLpNorm_sum_le (μ := μD) (s := Finset.univ)
          (f := fun k x ↦ (partialDerivReal k η₀ x : ℂ) * Dv x k) (fact_pQ_ge_one hq.le).out
        have hsum_fn : (∑ k : Fin 3, fun x ↦ (partialDerivReal k η₀ x : ℂ) * Dv x k) =
            fun x ↦ ∑ k : Fin 3, (partialDerivReal k η₀ x : ℂ) * Dv x k := by ext x; simp
        rw [hsum_fn] at hs
        have hfin : ∑ k : Fin 3, eLpNorm (fun x ↦ (partialDerivReal k η₀ x : ℂ) * Dv x k)
            (pQ q) μD ≠ ⊤ := ENNReal.sum_ne_top.mpr fun k _ ↦ (ht2k k).1.eLpNorm_ne_top
        exact (ENNReal.toReal_mono hfin hs).trans_eq
          (ENNReal.toReal_sum fun k _ ↦ (ht2k k).1.eLpNorm_ne_top)
      refine h1.trans ?_
      have hsum : ∑ k : Fin 3, lpNorm (fun x ↦ (partialDerivReal k η₀ x : ℂ) * Dv x k) (pQ q) μD ≤
          ∑ _k : Fin 3, (B * lpNorm Dv (pQ q) μD) :=
        Finset.sum_le_sum fun k _ ↦ (ht2k k).2.trans
          (mul_le_mul_of_nonneg_left (lpNorm_piLp_apply_le hDv k) hB_pos.le)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hsum
      nlinarith [h1, hsum]
    have ht3 := lpNorm_mul_real_le hB_pos.le hlap_s.2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall hB2_le) hv
    have htri : lpNorm ((fun x ↦ (η₀ x : ℂ) * g x) -
          (fun x ↦ 2 * ∑ k : Fin 3, (partialDerivReal k η₀ x : ℂ) * Dv x k) -
          (fun x ↦ ((∑ k : Fin 3, multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
            η₀ x : ℝ) : ℂ) * v x)) (pQ q) μD ≤
        lpNorm (fun x ↦ (η₀ x : ℂ) * g x) (pQ q) μD +
          lpNorm (fun x ↦ 2 * ∑ k : Fin 3, (partialDerivReal k η₀ x : ℂ) * Dv x k) (pQ q) μD +
          lpNorm (fun x ↦ ((∑ k : Fin 3, multiIndexPartialDeriv
            (unitMultiIndex k + unitMultiIndex k) η₀ x : ℝ) : ℂ) * v x) (pQ q) μD :=
      (MeasureTheory.lpNorm_sub_le (ht1.1.sub ht2_m) Fact.out).trans
        (add_le_add (MeasureTheory.lpNorm_sub_le ht1.1 Fact.out) le_rfl)
    have h1 : lpNorm (fun x ↦ (η₀ x : ℂ) * g x) (pQ q) μD ≤ B * lpNorm g (pQ q) μD := ht1.2
    have h3 : lpNorm (fun x ↦ ((∑ k : Fin 3, multiIndexPartialDeriv
        (unitMultiIndex k + unitMultiIndex k) η₀ x : ℝ) : ℂ) * v x) (pQ q) μD ≤
        B * lpNorm v (pQ q) μD := ht3.2
    have hg0 : 0 ≤ lpNorm g (pQ q) μD := ENNReal.toReal_nonneg
    have hv0 : 0 ≤ lpNorm v (pQ q) μD := ENNReal.toReal_nonneg
    have hDv0 : 0 ≤ lpNorm Dv (pQ q) μD := ENNReal.toReal_nonneg
    change lpNorm ((fun x ↦ (η₀ x : ℂ) * g x) -
        (fun x ↦ 2 * ∑ k : Fin 3, (partialDerivReal k η₀ x : ℂ) * Dv x k) -
        (fun x ↦ ((∑ k : Fin 3, multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
          η₀ x : ℝ) : ℂ) * v x)) (pQ q) μD ≤ _
    nlinarith [h1, ht2_n, h3, htri, hB_pos]
  have hlamC : (0 : ℝ) < ((lam : ℂ)).re := by simpa using hlam
  let fLp : Lp ℂ (pQ q) μ₃ := hF0_m.toLp F0
  let R0 := wholeSpaceResBase hpq ENNReal.ofReal_ne_top hlamC fLp
  let R1 := fun k : Fin 3 ↦ wholeSpaceResGrad hpq ENNReal.ofReal_ne_top hlamC k fLp
  let R2 := fun k l : Fin 3 ↦ wholeSpaceResHess hpq ENNReal.ofReal_ne_top hlamC k l fLp
  have hR_wd := wholeSpaceRes_weak_derivs hq hlamC fLp
  have hw0_eq_R0 : w0 =ᵐ[μ₃] R0 := by
    have hdiff := ae_eq_zero_of_distributional_resolvent_univ hq hlamC
      (hw0_m.sub (Lp.memLp R0)) fun φ hφ ↦ by
      have hsub : (fun x : Euclid3 ↦ (w0 - (R0 : Euclid3 → ℂ)) x * ((lam : ℂ) * (φ x : ℂ) -
          ∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ))) =
          fun x ↦ w0 x * ((lam : ℂ) * (φ x : ℂ) -
            ∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) -
          R0 x * ((lam : ℂ) * (φ x : ℂ) -
            ∑ k : Fin 3,
              (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) := by
        ext x; dsimp only [Pi.sub_apply]; ring
      have hψ_m : MemLp (fun x ↦ (lam : ℂ) * (φ x : ℂ) -
          ∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ))
          (pQ (q / (q - 1))) μ₃ :=
        ((Complex.ofRealCLM.comp_memLp'
          (hφ.2.1.continuous.memLp_of_hasCompactSupport hφ.1)).const_mul (lam : ℂ)).sub
          (memLp_finsetSum Finset.univ fun k _ ↦ Complex.ofRealCLM.comp_memLp'
            ((hφ.multiIndexPartialDeriv
              (unitMultiIndex k + unitMultiIndex k)).2.1.continuous.memLp_of_hasCompactSupport
              (hφ.multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)).1))
      rw [hsub, integral_sub (integrable_mul_and_norm_integral_le hw0_m hψ_m).1
        (integrable_mul_and_norm_integral_le (Lp.memLp R0) hψ_m).1,
        interior_localize_distributional_pde hD hq hη₀ hsol hg hv hDv φ hφ,
        wholeSpaceResBase_distributional_pde hq hlamC fLp hφ]
      have hfeq : ∫ x : Euclid3, F0 x * (φ x : ℂ) = ∫ x : Euclid3, fLp x * (φ x : ℂ) :=
        integral_congr_ae (hF0_m.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [hfeq, sub_self]
    exact hdiff.mono fun x hx ↦ sub_eq_zero.mp hx
  have hw_D_eq : w =ᵐ[μD] R0 := by
    filter_upwards [ae_restrict_mem hD.measurableSet, ae_restrict_of_ae hw0_eq_R0] with x hx h
    simpa [w0, hx] using h
  have hη₀_lip : LipschitzWith ⟨3 * B, by positivity⟩ η₀ :=
    lipschitzWith_of_nnNorm_fderiv_le (hη₀.2.1.differentiable (by simp)) fun x ↦ by
      refine NNReal.coe_le_coe.mp ?_
      rw [coe_nnNorm, ← norm_gradient_eq_norm_fderiv]
      change ‖∇ η₀ x‖ ≤ 3 * B
      have hsq : ‖∇ η₀ x‖ ^ 2 = ∑ j : Fin 3, |partialDerivReal j η₀ x| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [grad_apply_eq_partialDerivReal, Real.norm_eq_abs]
      have hle := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        fun j : Fin 3 ↦ fun _ ↦ abs_nonneg (partialDerivReal j η₀ x)
      have hsum : ∑ j : Fin 3, |partialDerivReal j η₀ x| ≤ 3 * B := by
        calc ∑ j : Fin 3, |partialDerivReal j η₀ x| ≤ ∑ _j : Fin 3, B :=
              Finset.sum_le_sum fun j _ ↦ hB1_le j x
          _ = 3 * B := by simp
      rw [← hsq] at hle
      nlinarith [norm_nonneg (∇ η₀ x), Finset.sum_nonneg (s := Finset.univ)
        fun j _ ↦ abs_nonneg (partialDerivReal j η₀ x)]
  have hDw_wk (k : Fin 3) :
      HasComplexMultiIndexWeakDeriv D (unitMultiIndex k) w (fun x ↦ Dw x k) := by
    have hprod := hasComplexWeakDeriv_lipschitz_mul_on hD hη₀_lip (hsol.hasWeakGrad k)
    refine ⟨?_, ?_⟩
    · refine ⟨hprod.1.1,
        memLp_locallyIntegrableOn_open hD Fact.out (Complex.reCLM.comp_memLp' (hDw_k k)),
        fun φ hφ ↦ (hprod.1.2.2 φ hφ).trans (congrArg _ (integral_congr_ae (Eventually.of_forall
          fun x ↦ ?_)))⟩
      have hd : lineDeriv ℝ η₀ x (e3 k) = partialDerivReal k η₀ x := by
        rw [partialDerivReal_apply, (hη₀.2.1.differentiable (by simp) x).lineDeriv_eq_fderiv]
      simp only [Dw, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, hd]; ring
    · refine ⟨hprod.2.1,
        memLp_locallyIntegrableOn_open hD Fact.out (Complex.imCLM.comp_memLp' (hDw_k k)),
        fun φ hφ ↦ (hprod.2.2.2 φ hφ).trans (congrArg _ (integral_congr_ae (Eventually.of_forall
          fun x ↦ ?_)))⟩
      have hd : lineDeriv ℝ η₀ x (e3 k) = partialDerivReal k η₀ x := by
        rw [partialDerivReal_apply, (hη₀.2.1.differentiable (by simp) x).lineDeriv_eq_fderiv]
      simp only [Dw, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_add, hd]; ring
  have hR_res {α : Fin 3 → ℕ} {f g : Euclid3 → ℂ}
      (h : HasComplexMultiIndexWeakDeriv Set.univ α f g) :
      HasComplexMultiIndexWeakDeriv D α f g := by
    have hpart_r {fr gr : Euclid3 → ℝ} (hr : HasMultiIndexWeakDeriv Set.univ α fr gr) :
        HasMultiIndexWeakDeriv D α fr gr :=
      ⟨hr.1.mono_set (subset_univ D), hr.2.1.mono_set (subset_univ D), fun φ hφ ↦ by
        have h1 := hr.2.2 φ ⟨hφ.1, hφ.2.1, fun _ _ ↦ trivial⟩
        rw [Measure.restrict_univ] at h1
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
            simp [image_eq_zero_of_notMem_tsupport (f := multiIndexPartialDeriv α φ) fun hm ↦
              hx ((hφ.multiIndexPartialDeriv α).2.2 hm)]),
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
            simp [image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ hx (hφ.2.2 hm)])]
        exact h1⟩
    exact ⟨hpart_r h.1, hpart_r h.2⟩
  have hDw_eq (k : Fin 3) : (fun x ↦ Dw x k) =ᵐ[μD] (R1 k : Euclid3 → ℂ) := by
    have hR1_D := hR_res (hR_wd.1 k)
    have hpart (part : ℂ →L[ℝ] ℝ)
        (h1 : HasMultiIndexWeakDeriv D (unitMultiIndex k) (fun x ↦ part (w x))
          (fun x ↦ part (Dw x k)))
        (h2 : HasMultiIndexWeakDeriv D (unitMultiIndex k) (fun x ↦ part (R0 x))
          (fun x ↦ part (R1 k x))) :
        (fun x ↦ part (Dw x k) - part (R1 k x)) =ᵐ[μD] 0 :=
      (ae_restrict_iff' hD.measurableSet).mpr
        (hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h1.2.1.sub h2.2.1)
          fun φ hφ_cd hφ_cs hφ_sub ↦ by
            have hφ : IsSmoothCompactSupportedOn D φ := ⟨hφ_cs, hφ_cd, hφ_sub⟩
            have hw_eq : ∫ x in D, part (w x) * partialDerivReal k φ x =
                ∫ x in D, part (R0 x) * partialDerivReal k φ x :=
              integral_congr_ae (hw_D_eq.mono fun x hx ↦ by dsimp only; rw [hx])
            have ha := h1.2.2 φ hφ; have hb := h2.2.2 φ hφ
            rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unit] at ha hb
            simp only [pow_one, neg_mul, one_mul] at ha hb
            have h_eq : ∫ x in D, part (Dw x k) * φ x = ∫ x in D, part (R1 k x) * φ x := by
              linarith [ha, hb, hw_eq]
            have hφ_m : MemLp (fun x ↦ (φ x : ℂ)) (pQ (q / (q - 1))) μD :=
              (Complex.ofRealCLM.comp_memLp'
                (hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cs)).restrict D
            have hmul_r {f : Euclid3 → ℂ} (hf : MemLp f (pQ q) μD) :
                Integrable (fun x ↦ part (f x) * φ x) μD := by
              have hci := (integrable_mul_and_norm_integral_le hf hφ_m).1
              have hp := part.integrable_comp hci
              refine hp.congr (Eventually.of_forall fun x ↦ ?_)
              dsimp only [Function.comp_apply]
              rw [mul_comm, ← Complex.real_smul, part.map_smul, smul_eq_mul, mul_comm]
            have hi1 : Integrable (fun x ↦ part (Dw x k) * φ x) μD := hmul_r (hDw_k k)
            have hi2 : Integrable (fun x ↦ part (R1 k x) * φ x) μD :=
              hmul_r ((Lp.memLp (R1 k)).restrict D)
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) fun x hx ↦ by
              simp [image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ hx (hφ_sub hm)]]
            have hsp : (fun x ↦ φ x • (part (Dw x k) - part (R1 k x))) =
                fun x ↦ part (Dw x k) * φ x - part (R1 k x) * φ x := by
              ext x; simp [smul_eq_mul]; ring
            rw [hsp, integral_sub hi1 hi2, h_eq, sub_self])
    filter_upwards [hpart Complex.reCLM (hDw_wk k).1 hR1_D.1,
      hpart Complex.imCLM (hDw_wk k).2 hR1_D.2] with x hre him
    exact Complex.ext (sub_eq_zero.mp hre) (sub_eq_zero.mp him)
  let D2w : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun kl : Fin 3 × Fin 3 ↦ R2 kl.1 kl.2 x
  have hD2w_wk : HasWeakSpatialGradVec D Dw D2w := fun k l ↦ by
    have hR2_D := hR_res (hR_wd.2.2 k l)
    have hcongr (part : ℂ →L[ℝ] ℝ)
        (h : HasMultiIndexWeakDeriv D (unitMultiIndex l) (fun x ↦ part (R1 k x))
          (fun x ↦ part (R2 k l x))) :
        HasMultiIndexWeakDeriv D (unitMultiIndex l) (fun x ↦ part (Dw x k))
          (fun x ↦ part (D2w x (k, l))) :=
      ⟨memLp_locallyIntegrableOn_open hD Fact.out (part.comp_memLp' (hDw_k k)), h.2.1,
        fun φ hφ ↦ (integral_congr_ae ((hDw_eq k).mono fun x hx ↦ by
          dsimp only at hx ⊢; rw [hx])).trans (h.2.2 φ hφ)⟩
    exact ⟨hcongr Complex.reCLM hR2_D.1, hcongr Complex.imCLM hR2_D.2⟩
  have hD2w_m : MemLp D2w (pQ q) μD :=
    memLp_piLp_iff.mpr fun kl ↦ (Lp.memLp (R2 kl.1 kl.2)).restrict D
  obtain ⟨hCb, hCg, hCh⟩ := hRes_bd (lam : ℂ) hlamC
  have hlam_norm : ‖(lam : ℂ)‖ = lam := by rw [Complex.norm_real, Real.norm_of_nonneg hlam.le]
  rw [hlam_norm] at hCb hCg
  have hfLp_n : ‖fLp‖ = lpNorm F0 (pQ q) μ₃ := by
    rw [Lp.norm_def, lpNorm, eLpNorm_congr_ae hF0_m.coeFn_toLp]
  have hres_le {f : Lp ℂ (pQ q) μ₃} : lpNorm (f : Euclid3 → ℂ) (pQ q) μD ≤ ‖f‖ := by
    rw [Lp.norm_def, lpNorm]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hb0 : lam * lpNorm w (pQ q) μD ≤ Cws * ‖fLp‖ := by
    rw [lpNorm_congr_ae hw_D_eq]
    calc lam * lpNorm (R0 : Euclid3 → ℂ) (pQ q) μD ≤ lam * ‖R0‖ :=
          mul_le_mul_of_nonneg_left hres_le hlam.le
      _ ≤ lam * (‖wholeSpaceResBase hpq ENNReal.ofReal_ne_top hlamC‖ * ‖fLp‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ fLp) hlam.le
      _ = (lam * ‖wholeSpaceResBase hpq ENNReal.ofReal_ne_top hlamC‖) * ‖fLp‖ := by ring
      _ ≤ Cws * ‖fLp‖ := mul_le_mul_of_nonneg_right hCb (norm_nonneg _)
  have hb1 : Real.sqrt lam * lpNorm Dw (pQ q) μD ≤ 3 * Cws * ‖fLp‖ := by
    have hsum := lpNorm_piLp_le_sum (f := Dw) (μ := μD) (fact_pQ_ge_one hq.le).out
    have hk (k : Fin 3) : Real.sqrt lam * lpNorm (fun x ↦ Dw x k) (pQ q) μD ≤ Cws * ‖fLp‖ := by
      rw [lpNorm_congr_ae (hDw_eq k)]
      calc Real.sqrt lam * lpNorm (R1 k : Euclid3 → ℂ) (pQ q) μD ≤ Real.sqrt lam * ‖R1 k‖ :=
            mul_le_mul_of_nonneg_left hres_le (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt lam * (‖wholeSpaceResGrad hpq ENNReal.ofReal_ne_top hlamC k‖ * ‖fLp‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ fLp) (Real.sqrt_nonneg _)
        _ = (Real.sqrt lam * ‖wholeSpaceResGrad hpq ENNReal.ofReal_ne_top hlamC k‖) * ‖fLp‖ := by
            ring
        _ ≤ Cws * ‖fLp‖ := mul_le_mul_of_nonneg_right (hCg k) (norm_nonneg _)
    calc Real.sqrt lam * lpNorm Dw (pQ q) μD
        ≤ ∑ k : Fin 3, Real.sqrt lam * lpNorm (fun x ↦ Dw x k) (pQ q) μD := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
      _ ≤ ∑ _k : Fin 3, (Cws * ‖fLp‖) := Finset.sum_le_sum fun k _ ↦ hk k
      _ = 3 * Cws * ‖fLp‖ := by simp; ring
  have hb2 : lpNorm D2w (pQ q) μD ≤ 9 * Cws * ‖fLp‖ := by
    have hsum := lpNorm_piLp_le_sum (f := D2w) (μ := μD) (fact_pQ_ge_one hq.le).out
    have hkl (kl : Fin 3 × Fin 3) : lpNorm (fun x ↦ D2w x kl) (pQ q) μD ≤ Cws * ‖fLp‖ :=
      hres_le.trans ((ContinuousLinearMap.le_opNorm _ fLp).trans
        (mul_le_mul_of_nonneg_right (hCh kl.1 kl.2) (norm_nonneg _)))
    calc lpNorm D2w (pQ q) μD
        ≤ ∑ _kl : Fin 3 × Fin 3, (Cws * ‖fLp‖) := hsum.trans (Finset.sum_le_sum fun kl _ ↦ hkl kl)
      _ = 9 * Cws * ‖fLp‖ := by simp; ring
  refine ⟨D2w, hD2w_wk, hw_m, hDw_m, hD2w_m, ?_⟩
  have htot : lam * lpNorm w (pQ q) μD + Real.sqrt lam * lpNorm Dw (pQ q) μD +
      lpNorm D2w (pQ q) μD ≤ 13 * Cws * lpNorm F0 (pQ q) μ₃ := by rw [← hfLp_n]; linarith
  exact htot.trans ((mul_le_mul_of_nonneg_left hF0_norm (by positivity)).trans_eq (by ring))

end PaperLib.Analysis.StokesOseenExterior.TruncatedStokes
