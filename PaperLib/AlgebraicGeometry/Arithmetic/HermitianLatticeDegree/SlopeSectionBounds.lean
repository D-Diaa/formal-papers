/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.SmallSectionBounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Rank-One and Slope-Bounded Upper Bounds on Small Sections

Building on `SmallSectionBounds`, this module establishes:

* **Rank-one norm-product and vanishing bounds**:
  `HermitianLattice.exp_neg_arakelovDeg_le_prod_placeNorm_of_rank_one`,
  `HermitianLattice.globalNormSq_ge_of_rank_one`,
  `HermitianLattice.smallSections_eq_singleton_of_rank_one_of_lt`, and
  `HermitianLattice.smallSectionCount_eq_one_of_rank_one_of_lt`.
* **Slope-bounded minimum distance and upper bounds**:
  `HermitianLattice.globalNormSq_ge_of_subspace_slope_le`,
  `HermitianLattice.smallSectionCount_le_of_subspace_slope_le`,
  `HermitianLattice.smallSectionCount_le_of_rank_one`,
  `HermitianLattice.logSmallSectionCount_le_of_subspace_slope_le`,
  `HermitianLattice.thetaCount_le_of_subspace_slope_le`, and
  `HermitianLattice.h0Hat_le_of_subspace_slope_le`.

## Main results

- Rank-one bounds in `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice`:
  `exp_neg_arakelovDeg_le_prod_placeNorm_of_rank_one`, `globalNormSq_ge_of_rank_one`,
  `smallSections_eq_singleton_of_rank_one_of_lt`, and
  `smallSectionCount_eq_one_of_rank_one_of_lt`.
- Slope-bounded estimates in `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice`:
  `globalNormSq_ge_of_subspace_slope_le`, `smallSectionCount_le_of_subspace_slope_le`,
  `smallSectionCount_le_of_rank_one`, `logSmallSectionCount_le_of_subspace_slope_le`,
  `thetaCount_le_of_subspace_slope_le`, and `h0Hat_le_of_subspace_slope_le`.

## References

* H. Gillet and C. Soulé, *On the number of lattice points in convex symmetric bodies and their
  duals*, Israel J. Math. **74** (1991), 347--357.
* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903--1027.
* S. Zhang, *Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. **8** (1995),
  187--221.
* A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. **244**, Amer. Math. Soc., 2014.
-/

public section

open IsDedekindDomain MeasureTheory Module NumberField NumberField.InfinitePlace
open scoped Pointwise RealInnerProductSpace nonZeroDivisors ENNReal

namespace PaperLib.AlgebraicGeometry.Hermitian

namespace HermitianLattice

section RankOneAndSlopeBounds

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

private lemma innerProductCore_ext {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    {c₁ c₂ : InnerProductSpace.Core 𝕜 F} (h : ∀ x y, c₁.inner x y = c₂.inner x y) :
    c₁ = c₂ := by
  rcases c₁ with ⟨⟨⟨f₁⟩, _⟩, _⟩; rcases c₂ with ⟨⟨⟨f₂⟩, _⟩, _⟩
  have hfn : f₁ = f₂ := funext fun x ↦ funext (h x)
  subst hfn; rfl

omit [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] in
private lemma rankOne_core_inner_eq {𝕜 : Type*} [RCLike 𝕜] {φ : K →+* 𝕜}
    (c : InnerProductSpace.Core 𝕜 (PlaceFiber φ K)) (val : 𝕜)
    (h1 : c.inner ((1 : ScalarLift φ) ⊗ₜ[K] (1 : K))
      ((1 : ScalarLift φ) ⊗ₜ[K] (1 : K)) = val)
    (x y : PlaceFiber φ K) :
    c.inner x y = starRingEnd 𝕜 (placeFiberSelf φ x) * placeFiberSelf φ y * val := by
  let _ : NormedAddCommGroup (PlaceFiber φ K) := c.toNormedAddCommGroup
  let _ : InnerProductSpace 𝕜 (PlaceFiber φ K) := InnerProductSpace.ofCore c.toCore
  let e0 : PlaceFiber φ K := (1 : ScalarLift φ) ⊗ₜ[K] (1 : K)
  have hx : x = placeFiberSelf φ x • e0 :=
    (placeFiberSelf φ).injective (by simp [e0, ScalarLift.val_one])
  have hy : y = placeFiberSelf φ y • e0 :=
    (placeFiberSelf φ).injective (by simp [e0, ScalarLift.val_one])
  have h1' : inner 𝕜 e0 e0 = val := h1
  conv_lhs => rw [hx, hy]
  change inner 𝕜 (placeFiberSelf φ x • e0) (placeFiberSelf φ y • e0) = _
  rw [inner_smul_left, inner_smul_right, h1']; ring

/-- Rank-one norm-product lower bound: for any rank-1 adelic Hermitian lattice `E` and any
nonzero `v ∈ E.lattice`,
$\exp(-\widehat{\deg}(\overline{E})) \le \prod_{w \mid \infty} \lVert v \rVert_w^{n_w}$. -/
theorem exp_neg_arakelovDeg_le_prod_placeNorm_of_rank_one (E : HermitianLattice K V)
    (h1 : E.rank = 1) {v : V} (hv : v ∈ E.lattice) (hv0 : v ≠ 0) :
    Real.exp (-E.arakelovDeg) ≤ ∏ w : InfinitePlace K, E.placeNorm w v ^ w.mult := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let f : K →ₗ[K] V := LinearMap.toSpanSingleton K V v
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp (LinearMap.ker_toSpanSingleton K hv0)
  let e : K ≃ₗ[K] V := LinearEquiv.ofBijective f ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_self, ← E.rank_def, h1])).mp hinj⟩
  have he1 : e 1 = v := by change f 1 = v; simp [f]
  let E' : HermitianLattice K K := E.comapEquiv e
  let r : InfinitePlace K → ℝ := fun w ↦ E.placeNorm w v
  have hr : ∀ w : InfinitePlace K, 0 < r w := fun w ↦
    lt_of_le_of_ne (E.placeNorm_nonneg w v) (Ne.symm ((E.placeNorm_eq_zero_iff w v).ne.mpr hv0))
  let E₀ : HermitianLattice K K := (HermitianLattice.trivial K).scaleMetric r hr
  have hm : E₀.metric = E'.metric := by
    apply HermitianMetric.ext <;> funext w <;> apply innerProductCore_ext <;> intro x y
    · have h0_eq : (E₀.metric.realCore w).inner ((1 : ScalarLift _) ⊗ₜ[K] (1 : K))
          ((1 : ScalarLift _) ⊗ₜ[K] (1 : K)) = r w.1 ^ 2 := by
        rw [scaleMetric_metric, HermitianMetric.scale_realCore_inner, trivial_def,
          ofArakelovDivisor_metric, HermitianMetric.ofArakelovDivisor_realCore_inner]
        simp [ScalarLift.val_one]
      have h'_eq : (E'.metric.realCore w).inner ((1 : ScalarLift _) ⊗ₜ[K] (1 : K))
          ((1 : ScalarLift _) ⊗ₜ[K] (1 : K)) = r w.1 ^ 2 := by
        have hpn : E'.placeNorm w.1 1 = r w.1 := by
          dsimp only [E', r]; rw [placeNorm_comapEquiv, he1]
        rw [← hpn, E'.placeNorm_of_isReal w.2, norm_sq_eq_re_inner (𝕜 := ℝ),
          RCLike.re_to_real, ArchRealFiber.inner_of_eq]
      exact (rankOne_core_inner_eq (E₀.metric.realCore w) (r w.1 ^ 2) h0_eq x y).trans
        (rankOne_core_inner_eq (E'.metric.realCore w) (r w.1 ^ 2) h'_eq x y).symm
    · have h0_eq : (E₀.metric.complexCore w).inner ((1 : ScalarLift _) ⊗ₜ[K] (1 : K))
          ((1 : ScalarLift _) ⊗ₜ[K] (1 : K)) = ((r w.1 ^ 2 : ℝ) : ℂ) := by
        rw [scaleMetric_metric, HermitianMetric.scale_complexCore_inner, trivial_def,
          ofArakelovDivisor_metric, HermitianMetric.ofArakelovDivisor_complexCore_inner]
        simp [ScalarLift.val_one]
      have h'_eq : (E'.metric.complexCore w).inner ((1 : ScalarLift _) ⊗ₜ[K] (1 : K))
          ((1 : ScalarLift _) ⊗ₜ[K] (1 : K)) = ((r w.1 ^ 2 : ℝ) : ℂ) := by
        have hpn : E'.placeNorm w.1 1 = r w.1 := by
          dsimp only [E', r]; rw [placeNorm_comapEquiv, he1]
        have hre : RCLike.re ((E'.metric.complexCore w).inner ((1 : ScalarLift _) ⊗ₜ[K] (1 : K))
            ((1 : ScalarLift _) ⊗ₜ[K] (1 : K))) = r w.1 ^ 2 := by
          rw [← hpn, E'.placeNorm_of_isComplex w.2, norm_sq_eq_re_inner (𝕜 := ℂ),
            ArchComplexFiber.inner_of_eq]
        have him : ((E'.metric.complexCore w).inner ((1 : ScalarLift _) ⊗ₜ[K] (1 : K))
            ((1 : ScalarLift _) ⊗ₜ[K] (1 : K))).im = 0 :=
          Complex.conj_eq_iff_im.mp ((E'.metric.complexCore w).conj_inner_symm _ _)
        exact Complex.ext hre him
      exact (rankOne_core_inner_eq (E₀.metric.complexCore w) ((r w.1 ^ 2 : ℝ) : ℂ) h0_eq x y).trans
        (rankOne_core_inner_eq (E'.metric.complexCore w) ((r w.1 ^ 2 : ℝ) : ℂ) h'_eq x y).symm
  have hle : E₀.lattice ≤ E'.lattice := by
    intro a ha
    have ha1 : a ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
      simpa [E₀, scaleMetric_lattice, trivial_def, ofArakelovDivisor_lattice,
        ArakelovDivisor.fractionalIdeal_zero] using ha
    obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp ha1
    dsimp only [E']
    rw [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe, ← mul_one (algebraMap (𝓞 K) K c), ← smul_eq_mul, map_smul, he1,
      algebraMap_smul]
    exact E.lattice.smul_mem c hv
  have hdeg_le : E₀.arakelovDeg ≤ E'.arakelovDeg := by
    rw [arakelovDeg_of_lattice_le hm hle]
    have hpos : (1 : ℝ) ≤ Nat.card (E'.lattice ⧸ E₀.lattice.submoduleOf E'.lattice) := by
      exact_mod_cast natCard_quotient_pos_of_lattice_le hm hle
    linarith [Real.log_nonneg hpos]
  have hdeg0 : E₀.arakelovDeg = -∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (r w) := by
    dsimp only [E₀]
    rw [arakelovDeg_scaleMetric, arakelovDeg_trivial,
      show (HermitianLattice.trivial K).rank = 1 by rw [rank_def, Module.finrank_self],
      Nat.cast_one, one_mul, zero_sub]
  dsimp only [E'] at hdeg_le
  rw [arakelovDeg_comapEquiv, hdeg0] at hdeg_le
  calc Real.exp (-E.arakelovDeg)
      ≤ Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (r w)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = ∏ w : InfinitePlace K, Real.exp ((w.mult : ℝ) * Real.log (r w)) := Real.exp_sum _ _
    _ = ∏ w : InfinitePlace K, r w ^ w.mult := by
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        rw [Real.exp_nat_mul, Real.exp_log (hr w)]

/-- AM-GM lower bound on `globalNormSq` in rank 1:
$[K:\mathbb{Q}] \cdot \exp(-2 \widehat{\deg}(\overline{E}) / [K:\mathbb{Q}]) \le
E.\mathrm{globalNormSq}\; v$. -/
theorem globalNormSq_ge_of_rank_one (E : HermitianLattice K V) (h1 : E.rank = 1)
    {v : V} (hv : v ∈ E.lattice) (hv0 : v ≠ 0) :
    (Module.finrank ℚ K : ℝ) * Real.exp (-2 * E.arakelovDeg / (Module.finrank ℚ K : ℝ)) ≤
      E.globalNormSq v := by
  have hprod := E.exp_neg_arakelovDeg_le_prod_placeNorm_of_rank_one h1 hv hv0
  have hsum_mult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (Module.finrank ℚ K : ℝ) := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hK_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have ham := Real.geom_mean_le_arith_mean Finset.univ
    (fun w : InfinitePlace K ↦ (w.mult : ℝ))
    (fun w : InfinitePlace K ↦ E.placeNorm w v ^ 2)
    (fun w _ ↦ Nat.cast_nonneg _) (by rwa [hsum_mult]) (fun w _ ↦ sq_nonneg _)
  rw [hsum_mult, ← E.globalNormSq_def v] at ham
  have hprod_sq : (∏ w : InfinitePlace K, (E.placeNorm w v ^ 2) ^ (w.mult : ℝ)) =
      (∏ w : InfinitePlace K, E.placeNorm w v ^ w.mult) ^ (2 : ℝ) := by
    rw [← Real.finsetProd_rpow Finset.univ _ (fun w _ ↦ pow_nonneg (E.placeNorm_nonneg w v) _)]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [Real.rpow_natCast, Real.rpow_two, ← pow_mul, ← pow_mul, mul_comm 2 w.mult]
  have hexp_le : Real.exp (-2 * E.arakelovDeg / (Module.finrank ℚ K : ℝ)) ≤
      (∏ w : InfinitePlace K, (E.placeNorm w v ^ 2) ^ (w.mult : ℝ)) ^
        (Module.finrank ℚ K : ℝ)⁻¹ := by
    rw [hprod_sq, ← Real.rpow_mul (Finset.prod_nonneg fun w _ ↦
      pow_nonneg (E.placeNorm_nonneg w v) _)]
    have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hprod
      (by positivity : (0 : ℝ) ≤ 2 * (Module.finrank ℚ K : ℝ)⁻¹)
    rw [← Real.exp_mul] at hpow
    refine hpow.trans_eq' ?_; congr 1; ring
  exact (mul_le_mul_of_nonneg_left (hexp_le.trans ham) hK_pos.le).trans_eq
    (mul_div_cancel₀ _ hK_pos.ne')

/-- Rank-one small-section set vanishing: if `E.rank = 1`, `0 ≤ R`, and
$R^{[K:\mathbb{Q}]} < \exp(-\widehat{\deg}(\overline{E}))$, then $S(\overline{E}, R) = \{0\}$. -/
theorem smallSections_eq_singleton_of_rank_one_of_lt (E : HermitianLattice K V)
    (h1 : E.rank = 1) {R : ℝ} (hR : 0 ≤ R)
    (hlt : R ^ Module.finrank ℚ K < Real.exp (-E.arakelovDeg)) :
    E.smallSections R = {(0 : E.lattice)} := by
  ext v; simp only [Set.mem_singleton_iff, mem_smallSections]
  refine ⟨fun hv ↦ ?_, fun hv w ↦ by rw [hv]; simp [hR]⟩
  by_contra hv0
  have hv0' : (v : V) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have hprod_le : (∏ w : InfinitePlace K, E.placeNorm w (v : V) ^ w.mult) ≤
      R ^ Module.finrank ℚ K := by
    calc ∏ w : InfinitePlace K, E.placeNorm w (v : V) ^ w.mult
        ≤ ∏ w : InfinitePlace K, R ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (E.placeNorm_nonneg w _) _)
            (fun w _ ↦ pow_le_pow_left₀ (E.placeNorm_nonneg w _) (hv w) _)
      _ = R ^ (∑ w : InfinitePlace K, w.mult) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = R ^ Module.finrank ℚ K := by rw [InfinitePlace.sum_mult_eq]
  linarith [E.exp_neg_arakelovDeg_le_prod_placeNorm_of_rank_one h1 v.2 hv0']

/-- Rank-one small-section count vanishing: if `E.rank = 1`, `0 ≤ R`, and
$R^{[K:\mathbb{Q}]} < \exp(-\widehat{\deg}(\overline{E}))$, then
`E.smallSectionCount R = 1`. -/
theorem smallSectionCount_eq_one_of_rank_one_of_lt (E : HermitianLattice K V)
    (h1 : E.rank = 1) {R : ℝ} (hR : 0 ≤ R)
    (hlt : R ^ Module.finrank ℚ K < Real.exp (-E.arakelovDeg)) :
    E.smallSectionCount R = 1 := by
  rw [smallSectionCount_def, E.smallSections_eq_singleton_of_rank_one_of_lt h1 hR hlt,
    Set.ncard_singleton]

/-- Subspace-slope minimum distance lower bound: if every nonzero submodule `U ≤ V` satisfies
$\widehat{\mu}(\overline{E}_U) \le M$, then every nonzero lattice vector `v ∈ E.lattice`
satisfies $E.\mathrm{globalNormSq}\; v \ge [K:\mathbb{Q}] \cdot \exp(-2 M / [K:\mathbb{Q}])$. -/
theorem globalNormSq_ge_of_subspace_slope_le (E : HermitianLattice K V) {M : ℝ}
    (hM : ∀ U : Submodule K V, U ≠ ⊥ → (E.subspace U).muHat ≤ M)
    {v : V} (hv : v ∈ E.lattice) (hv0 : v ≠ 0) :
    (Module.finrank ℚ K : ℝ) * Real.exp (-2 * M / (Module.finrank ℚ K : ℝ)) ≤
      E.globalNormSq v := by
  let U : Submodule K V := K ∙ v
  have hU_ne : U ≠ ⊥ := fun h ↦
    hv0 ((Submodule.mem_bot K).mp (h ▸ Submodule.mem_span_singleton_self v))
  have hU_rk : (E.subspace U).rank = 1 := by rw [rank_def]; exact finrank_span_singleton hv0
  have hmu : (E.subspace U).arakelovDeg ≤ M := by simpa [muHat_def, hU_rk] using hM U hU_ne
  let u : U := ⟨v, Submodule.mem_span_singleton_self v⟩
  have hge := (E.subspace U).globalNormSq_ge_of_rank_one hU_rk ((E.mem_subspace_lattice U u).mpr hv)
    (fun h ↦ hv0 (congrArg Subtype.val h))
  rw [E.globalNormSq_subspace U u] at hge
  have hexp : -2 * M / (Module.finrank ℚ K : ℝ) ≤
      -2 * (E.subspace U).arakelovDeg / (Module.finrank ℚ K : ℝ) := by
    rw [div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Module.finrank_pos)]; linarith
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Nat.cast_nonneg _)).trans hge

private lemma volume_ambientArchSpace_ball (E : HermitianLattice K V) (hrk : 0 < E.rank)
    (x : ambientArchSpace E.metric) {δ : ℝ} (hδ : 0 ≤ δ) :
    let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    volume (Metric.ball x δ) = ENNReal.ofReal
      ((Real.pi ^ (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2) /
          Real.Gamma (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2 + 1)) *
        δ ^ (Module.finrank ℚ K * E.rank)) := by
  dsimp only
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have _ : Nontrivial (ambientArchSpace E.metric) := E.ambientArchSpace_nontrivial hrk
  rw [← MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball volume x δ]
  let o : OrthonormalBasis (Fin (Module.finrank ℚ K * E.rank)) ℝ (ambientArchSpace E.metric) :=
    (stdOrthonormalBasis ℝ (ambientArchSpace E.metric)).reindex
      (finCongr E.finrank_ambientArchSpace)
  have hpre : o.repr ⁻¹' Metric.closedBall (o.repr x) δ = Metric.closedBall x δ := by
    ext y; simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
    rw [← map_sub, o.repr.norm_map]
  rw [← hpre, o.measurePreserving_repr.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    MeasureTheory.Measure.addHaar_closedBall_center volume (o.repr x) δ,
    volume_euclideanSpace_closedBall_eq_ofReal (Module.finrank ℚ K * E.rank) hδ]

private lemma slope_ball_radius_sq (d : ℕ) (hd : 0 < (d : ℝ)) (M : ℝ) :
    4 * ((1 / 2 : ℝ) * Real.sqrt d * Real.exp (-M / (d : ℝ))) ^ 2 =
      (d : ℝ) * Real.exp (-2 * M / (d : ℝ)) := by
  rw [mul_pow, mul_pow, Real.sq_sqrt hd.le, ← Real.exp_nat_mul]
  calc 4 * ((1 / 2 : ℝ) ^ 2 * (d : ℝ) * Real.exp ((2 : ℕ) * (-M / (d : ℝ))))
      = (d : ℝ) * Real.exp ((2 : ℕ) * (-M / (d : ℝ))) := by ring
    _ = (d : ℝ) * Real.exp (-2 * M / (d : ℝ)) := by congr 2; push_cast; ring

private lemma pairwiseDisjoint_ball_of_subspace_slope_le (E : HermitianLattice K V) {M : ℝ}
    (hM : ∀ U : Submodule K V, U ≠ ⊥ → (E.subspace U).muHat ≤ M) (S : Finset E.lattice) :
    (S : Set E.lattice).PairwiseDisjoint (fun v ↦ Metric.ball (E.archEmbed (v : V))
      ((1 / 2 : ℝ) * Real.sqrt (Module.finrank ℚ K) *
        Real.exp (-M / (Module.finrank ℚ K : ℝ)))) := by
  set d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  set δ : ℝ := (1 / 2 : ℝ) * Real.sqrt d * Real.exp (-M / (d : ℝ))
  intro u _ v _ huv
  rw [Function.onFun, Set.disjoint_left]
  intro y hyu hyv
  rw [Metric.mem_ball, dist_eq_norm] at hyu hyv
  have hdiff_lt : ‖E.archEmbed ((u - v : E.lattice) : V)‖ < 2 * δ := by
    have heq : E.archEmbed ((u - v : E.lattice) : V) =
        E.archEmbed (u : V) - E.archEmbed (v : V) :=
      map_sub E.archEmbed (u : V) (v : V)
    rw [heq]
    calc ‖E.archEmbed (u : V) - E.archEmbed (v : V)‖
        = ‖(y - E.archEmbed (v : V)) - (y - E.archEmbed (u : V))‖ := by congr 1; abel
      _ ≤ ‖y - E.archEmbed (v : V)‖ + ‖y - E.archEmbed (u : V)‖ := norm_sub_le _ _
      _ < δ + δ := add_lt_add hyv hyu
      _ = 2 * δ := by ring
  have hsq_lt : E.globalNormSq ((u - v : E.lattice) : V) < 4 * δ ^ 2 := by
    rw [← E.norm_archEmbed_sq]
    nlinarith [norm_nonneg (E.archEmbed ((u - v : E.lattice) : V))]
  have h4δ : 4 * δ ^ 2 = (Module.finrank ℚ K : ℝ) * Real.exp (-2 * M / (Module.finrank ℚ K : ℝ)) :=
    slope_ball_radius_sq d hd_pos M
  have huv0 : ((u - v : E.lattice) : V) ≠ 0 := fun h0 ↦ huv (sub_eq_zero.mp (Subtype.ext h0))
  have hge := E.globalNormSq_ge_of_subspace_slope_le hM (u - v).2 huv0
  linarith [hsq_lt.trans_eq h4δ]

private lemma norm_realPart_le_norm (E : HermitianLattice K V)
    (z : ambientArchSpace E.metric) (w : {w : InfinitePlace K // w.IsReal}) :
    ‖z.realPart w‖ ≤ ‖z‖ := by
  classical
  let _ : Fintype {w : InfinitePlace K // w.IsReal} := Fintype.ofFinite _
  let _ : Fintype {w : InfinitePlace K // w.IsComplex} := Fintype.ofFinite _
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ambientArchSpace.norm_sq_eq]
  have := Finset.single_le_sum (fun (u : {u : InfinitePlace K // u.IsReal}) _ ↦
    sq_nonneg ‖z.realPart u‖) (Finset.mem_univ w)
  linarith [Finset.sum_nonneg (s := Finset.univ)
    fun (u : {u : InfinitePlace K // u.IsComplex}) _ ↦ sq_nonneg ‖z.complexPart u‖]

private lemma norm_complexPart_le_norm (E : HermitianLattice K V)
    (z : ambientArchSpace E.metric) (w : {w : InfinitePlace K // w.IsComplex}) :
    ‖z.complexPart w‖ ≤ ‖z‖ := by
  classical
  let _ : Fintype {w : InfinitePlace K // w.IsReal} := Fintype.ofFinite _
  let _ : Fintype {w : InfinitePlace K // w.IsComplex} := Fintype.ofFinite _
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ambientArchSpace.norm_sq_eq]
  have := Finset.single_le_sum (fun (u : {u : InfinitePlace K // u.IsComplex}) _ ↦
    sq_nonneg ‖z.complexPart u‖) (Finset.mem_univ w)
  linarith [Finset.sum_nonneg (s := Finset.univ)
    fun (u : {u : InfinitePlace K // u.IsReal}) _ ↦ sq_nonneg ‖z.realPart u‖]

/-- **Slope-bounded small-section upper bound**: if every nonzero submodule `U ≤ V` satisfies
$\widehat{\mu}(\overline{E}_U) \le M$, then for every $R \ge 0$,
$\lvert S(\overline{E}, R) \rvert \le \frac{\mathrm{polydiscVolumeFactor}(K, r)}{V_{d r}}
\left(1 + \frac{2 R \exp(M / d)}{\sqrt{d}}\right)^{d r}$,
where $d = [K:\mathbb{Q}]$ and $r = \mathrm{rk}(\overline{E})$. -/
theorem smallSectionCount_le_of_subspace_slope_le (E : HermitianLattice K V) {R M : ℝ}
    (hR : 0 ≤ R) (hM : ∀ U : Submodule K V, U ≠ ⊥ → (E.subspace U).muHat ≤ M) :
    (E.smallSectionCount R : ℝ) ≤
      polydiscVolumeFactor K E.rank /
        (Real.pi ^ (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2) /
          Real.Gamma (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2 + 1)) *
        (1 + 2 * R * Real.exp (M / (Module.finrank ℚ K : ℝ)) /
          Real.sqrt (Module.finrank ℚ K)) ^ (Module.finrank ℚ K * E.rank) := by
  classical
  rcases Nat.eq_zero_or_pos E.rank with h0 | hrk
  · rw [E.smallSectionCount_of_rank_zero h0 hR, h0, polydiscVolumeFactor_zero, mul_zero]; norm_num
  · have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    set d : ℕ := Module.finrank ℚ K
    set D : ℕ := d * E.rank
    have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    set δ : ℝ := (1 / 2 : ℝ) * Real.sqrt d * Real.exp (-M / (d : ℝ))
    have hδ : 0 < δ := by positivity
    let S₀ : Finset E.lattice := (E.finite_smallSections R).toFinset
    let B : E.lattice → Set (ambientArchSpace E.metric) :=
      fun v ↦ Metric.ball (E.archEmbed (v : V)) δ
    have hdisj := E.pairwiseDisjoint_ball_of_subspace_slope_le hM S₀
    have hsub : (⋃ v ∈ S₀, B v) ⊆
        (E.unitPolydiscBody (show 0 ≤ R + δ by linarith) : Set (ambientArchSpace E.metric)) := by
      intro y hy
      rcases Set.mem_iUnion₂.mp hy with ⟨v, hvS, hyv⟩
      have hxv := (E.archEmbed_mem_unitPolydiscBody_iff hR v).mpr
        ((E.finite_smallSections R).mem_toFinset.mp hvS)
      rw [mem_unitPolydiscBody_iff] at hxv
      rw [SetLike.mem_coe, mem_unitPolydiscBody_iff]
      rw [Metric.mem_ball, dist_eq_norm] at hyv
      refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
      · have hw_le : ‖(y - E.archEmbed (v : V)).realPart w‖ ≤ δ :=
          (E.norm_realPart_le_norm (y - E.archEmbed (v : V)) w).trans hyv.le
        calc ‖y.realPart w‖
            = ‖(y - E.archEmbed (v : V)).realPart w + (E.archEmbed (v : V)).realPart w‖ := by
              congr 1; change y.realPart w = (y.realPart w - (E.archEmbed (v : V)).realPart w) +
                (E.archEmbed (v : V)).realPart w; abel
          _ ≤ ‖(y - E.archEmbed (v : V)).realPart w‖ + ‖(E.archEmbed (v : V)).realPart w‖ :=
              norm_add_le _ _
          _ ≤ R + δ := by linarith [hxv.1 w]
      · have hw_le : ‖(y - E.archEmbed (v : V)).complexPart w‖ ≤ δ :=
          (E.norm_complexPart_le_norm (y - E.archEmbed (v : V)) w).trans hyv.le
        have h12 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        calc ‖y.complexPart w‖
            = ‖(y - E.archEmbed (v : V)).complexPart w + (E.archEmbed (v : V)).complexPart w‖ := by
              congr 1
              change y.complexPart w = (y.complexPart w - (E.archEmbed (v : V)).complexPart w) +
                (E.archEmbed (v : V)).complexPart w
              abel
          _ ≤ ‖(y - E.archEmbed (v : V)).complexPart w‖ + ‖(E.archEmbed (v : V)).complexPart w‖ :=
              norm_add_le _ _
          _ ≤ δ + Real.sqrt 2 * R := add_le_add hw_le (hxv.2 w)
          _ ≤ Real.sqrt 2 * (R + δ) := by nlinarith
    have hvol_union : ∑ v ∈ S₀, volume (B v) ≤
        volume (E.unitPolydiscBody (show 0 ≤ R + δ by linarith) :
          Set (ambientArchSpace E.metric)) := by
      rw [← MeasureTheory.measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
      exact measure_mono hsub
    set V_ball : ℝ := Real.pi ^ ((D : ℝ) / 2) / Real.Gamma ((D : ℝ) / 2 + 1)
    have hV_ball : 0 < V_ball :=
      div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))
    have hB_vol : ∀ v : E.lattice, volume (B v) = ENNReal.ofReal (V_ball * δ ^ D) := fun v ↦
      E.volume_ambientArchSpace_ball hrk (E.archEmbed (v : V)) hδ.le
    simp_rw [hB_vol, Finset.sum_const, nsmul_eq_mul,
      E.volume_unitPolydiscBody (show 0 ≤ R + δ by linarith)] at hvol_union
    rw [← ENNReal.ofReal_natCast S₀.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (polydiscVolumeFactor_pos K E.rank).le
        (pow_nonneg (by linarith) _)), ← E.smallSectionCount_eq_card_toFinset R] at hvol_union
    have hden_pos : 0 < V_ball * δ ^ D := mul_pos hV_ball (pow_pos hδ D)
    rw [← le_div_iff₀ hden_pos] at hvol_union
    refine hvol_union.trans_eq ?_
    have hfrac : (R + δ) / δ = 1 + 2 * R * Real.exp (M / (d : ℝ)) / Real.sqrt d := by
      rw [add_div, div_self hδ.ne', add_comm]
      congr 1; dsimp only [δ]
      have hsqd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      rw [show -M / (d : ℝ) = -(M / (d : ℝ)) by ring, Real.exp_neg]
      field_simp [hsqd, Real.exp_ne_zero]
    rw [← hfrac, div_pow]; ring

private lemma subspace_eq_comapEquiv_of_eq_top (E : HermitianLattice K V) {U : Submodule K V}
    (htop : U = ⊤) : E.subspace U = E.comapEquiv (LinearEquiv.ofTop U htop) := by
  let e : U ≃ₗ[K] V := LinearEquiv.ofTop U htop
  have hmap : ∀ {𝕜 : Type} [RCLike 𝕜] {φ : K →+* 𝕜} (x : PlaceFiber φ U),
      placeFiberMap φ U.subtype x = placeFiberEquiv φ e x := by
    intro 𝕜 _ φ x
    induction x using TensorProduct.inductionOn with
    | tmul a u => simp [e]
    | add x y hx hy => simp [map_add, hx, hy]
  ext1
  · ext u; simp [subspace_lattice, comapEquiv_lattice]
  · apply HermitianMetric.ext <;> funext w <;> apply innerProductCore_ext <;> intro x y
    · rw [subspace_metric, comapEquiv_metric, HermitianMetric.subspace_realCore_inner,
        HermitianMetric.comapLinearEquiv_realCore_inner, hmap x, hmap y]
    · rw [subspace_metric, comapEquiv_metric, HermitianMetric.subspace_complexCore_inner,
        HermitianMetric.comapLinearEquiv_complexCore_inner, hmap x, hmap y]

/-- **Rank-one unconditional small-section upper bound**: for any rank-1 adelic Hermitian
lattice `E` and any $R \ge 0$,
$\lvert S(\overline{E}, R) \rvert \le \frac{\mathrm{polydiscVolumeFactor}(K, 1)}{V_d}
\left(1 + \frac{2 R \exp(\widehat{\deg}(\overline{E}) / d)}{\sqrt{d}}\right)^d$. -/
theorem smallSectionCount_le_of_rank_one (E : HermitianLattice K V) (h1 : E.rank = 1)
    {R : ℝ} (hR : 0 ≤ R) :
    (E.smallSectionCount R : ℝ) ≤
      polydiscVolumeFactor K 1 /
        (Real.pi ^ ((Module.finrank ℚ K : ℝ) / 2) /
          Real.Gamma ((Module.finrank ℚ K : ℝ) / 2 + 1)) *
        (1 + 2 * R * Real.exp (E.arakelovDeg / (Module.finrank ℚ K : ℝ)) /
          Real.sqrt (Module.finrank ℚ K)) ^ Module.finrank ℚ K := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hM : ∀ U : Submodule K V, U ≠ ⊥ → (E.subspace U).muHat ≤ E.arakelovDeg := by
    intro U hU
    have _ : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
    have hU_rk_pos : 0 < Module.finrank K U := Module.finrank_pos
    have hU_eq : U = ⊤ := by
      by_contra hnt
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hnt)
      rw [finrank_top, ← E.rank_def, h1] at hlt
      omega
    have hsub_rk : (E.subspace U).rank = 1 := by
      rw [rank_def, hU_eq, finrank_top, ← E.rank_def, h1]
    rw [muHat_def, hsub_rk, Nat.cast_one, div_one, E.subspace_eq_comapEquiv_of_eq_top hU_eq,
      arakelovDeg_comapEquiv]
  simpa [h1] using E.smallSectionCount_le_of_subspace_slope_le hR hM

/-- Logarithmic small-section upper bound under a subspace slope bound `≤ M`. -/
theorem logSmallSectionCount_le_of_subspace_slope_le (E : HermitianLattice K V) {R M : ℝ}
    (hR : 0 ≤ R) (hM : ∀ U : Submodule K V, U ≠ ⊥ → (E.subspace U).muHat ≤ M) :
    E.logSmallSectionCount R ≤
      Real.log (polydiscVolumeFactor K E.rank /
        (Real.pi ^ (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2) /
          Real.Gamma (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2 + 1))) +
        ((Module.finrank ℚ K * E.rank : ℕ) : ℝ) *
          Real.log (1 + 2 * R * Real.exp (M / (Module.finrank ℚ K : ℝ)) /
            Real.sqrt (Module.finrank ℚ K)) := by
  have hpos : (0 : ℝ) < (E.smallSectionCount R : ℝ) := by
    exact_mod_cast E.smallSectionCount_pos hR
  set C : ℝ := polydiscVolumeFactor K E.rank /
    (Real.pi ^ (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2) /
      Real.Gamma (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2 + 1))
  set B : ℝ := 1 + 2 * R * Real.exp (M / (Module.finrank ℚ K : ℝ)) / Real.sqrt (Module.finrank ℚ K)
  have hC : 0 < C := div_pos (polydiscVolumeFactor_pos K E.rank)
    (div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity)))
  have hB : 0 < B := by positivity
  have hlog := Real.log_le_log hpos (E.smallSectionCount_le_of_subspace_slope_le hR hM)
  rw [← E.logSmallSectionCount_def, Real.log_mul hC.ne' (pow_pos hB _).ne', Real.log_pow] at hlog
  exact hlog

private lemma lintegral_exp_neg_c_norm_sq (E : HermitianLattice K V) :
    let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    ∫⁻ y : ambientArchSpace E.metric, ENNReal.ofReal (Real.exp (-(2 * Real.pi / 9) * ‖y‖ ^ 2)) =
      ENNReal.ofReal ((3 / Real.sqrt 2) ^ (Module.finrank ℚ K * E.rank)) := by
  dsimp only
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  set D : ℕ := Module.finrank ℚ K * E.rank
  set c : ℝ := 2 * Real.pi / 9
  have hc : 0 < c := by positivity
  let o : OrthonormalBasis (Fin D) ℝ (ambientArchSpace E.metric) :=
    (stdOrthonormalBasis ℝ (ambientArchSpace E.metric)).reindex
      (finCongr E.finrank_ambientArchSpace)
  have hm_eq : ∫⁻ y : ambientArchSpace E.metric, ENNReal.ofReal (Real.exp (-c * ‖y‖ ^ 2)) =
      ∫⁻ z : Fin D → ℝ, ENNReal.ofReal (∏ i : Fin D, Real.exp (-c * (z i) ^ 2)) := by
    have hcomp : ∫⁻ y : ambientArchSpace E.metric, ENNReal.ofReal (Real.exp (-c * ‖y‖ ^ 2)) =
        ∫⁻ w : EuclideanSpace ℝ (Fin D), ENNReal.ofReal (Real.exp (-c * ‖w‖ ^ 2)) := by
      rw [← o.measurePreserving_repr.lintegral_comp_emb o.repr.toHomeomorph.measurableEmbedding]
      exact lintegral_congr fun y ↦ by rw [o.repr.norm_map]
    rw [hcomp, ← (PiLp.volume_preserving_ofLp (Fin D)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin D → ℝ)).symm.measurableEmbedding]
    refine lintegral_congr fun w ↦ ?_
    have hnw : ‖w‖ ^ 2 = ∑ i : Fin D, (WithLp.ofLp w i) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [sq_abs]
    rw [hnw, Finset.mul_sum, Real.exp_sum]
  have hint_pi : Integrable (fun z : Fin D →
    ℝ ↦ ∏ i : Fin D, Real.exp (-c * (z i) ^ 2)) volume := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq hc
  rw [hm_eq, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_pi
    (Filter.Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le),
    MeasureTheory.integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ Real.exp (-c * t ^ 2)),
    Fintype.card_fin, integral_gaussian c]
  congr 1
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [show Real.pi / c = 9 / 2 by dsimp only [c]; field_simp [Real.pi_pos.ne'],
    Real.sqrt_div (by norm_num), h9]

/-- **Slope-bounded upper bound on the Gillet–Soulé theta sum**: if every nonzero submodule
`U ≤ V` satisfies $\widehat{\mu}(\overline{E}_U) \le M$, then
$k^0_{\mathrm{GS}}(\overline{E}) \le 1 + \frac{(3\sqrt{2}/\sqrt{d})^{d r}}{V_{d r}}
\exp(r M)$. -/
theorem thetaCount_le_of_subspace_slope_le (E : HermitianLattice K V) {M : ℝ}
    (hM : ∀ U : Submodule K V, U ≠ ⊥ → (E.subspace U).muHat ≤ M) :
    E.thetaCount ≤ 1 +
      (3 * Real.sqrt 2 / Real.sqrt (Module.finrank ℚ K)) ^ (Module.finrank ℚ K * E.rank) /
        (Real.pi ^ (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2) /
          Real.Gamma (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2 + 1)) *
        Real.exp ((E.rank : ℝ) * M) := by
  classical
  rcases Nat.eq_zero_or_pos E.rank with h0 | hrk
  · have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    have hbot : E.thetaCount = 1 := by
      rw [E.thetaCount_def]
      have hsub : Subsingleton E.lattice := by
        rw [rank_def, Module.finrank_zero_iff] at h0
        exact ⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩
      rw [tsum_eq_single (0 : E.lattice) fun v hv ↦ absurd (Subsingleton.elim v 0) hv]; simp
    rw [hbot, h0]; simp only [mul_zero, Nat.cast_zero, zero_div, Real.rpow_zero, pow_zero,
      zero_mul, Real.exp_zero, mul_one, le_add_iff_nonneg_right]
    positivity
  · have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    set d : ℕ := Module.finrank ℚ K
    set D : ℕ := d * E.rank
    have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    set δ : ℝ := (1 / 2 : ℝ) * Real.sqrt d * Real.exp (-M / (d : ℝ))
    have hδ : 0 < δ := by positivity
    set c : ℝ := 2 * Real.pi / 9
    have hc : 0 < c := by positivity
    set V_ball : ℝ := Real.pi ^ ((D : ℝ) / 2) / Real.Gamma ((D : ℝ) / 2 + 1)
    have hV_ball : 0 < V_ball :=
      div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))
    have hgauss_int := E.lintegral_exp_neg_c_norm_sq
    have hfinite_sum : ∀ F : Finset E.lattice,
        ∑ v ∈ F, Real.exp (-Real.pi * E.globalNormSq (v : V)) ≤
          1 + (3 * Real.sqrt 2 / Real.sqrt d) ^ D / V_ball * Real.exp ((E.rank : ℝ) * M) := by
      intro F
      let F₀ := F.erase 0
      have hsplit : ∑ v ∈ F, Real.exp (-Real.pi * E.globalNormSq (v : V)) ≤
          1 + ∑ v ∈ F₀, Real.exp (-Real.pi * E.globalNormSq (v : V)) := by
        by_cases h0F : (0 : E.lattice) ∈ F
        · rw [← Finset.add_sum_erase F _ h0F]; simp [F₀]
        · have hF₀ : F₀ = F := Finset.erase_eq_of_notMem h0F
          rw [hF₀]; linarith
      refine hsplit.trans (add_le_add le_rfl ?_)
      let B : E.lattice → Set (ambientArchSpace E.metric) :=
        fun v ↦ Metric.ball (E.archEmbed (v : V)) δ
      have hdisj := E.pairwiseDisjoint_ball_of_subspace_slope_le hM F₀
      have hterm_le : ∀ v ∈ F₀, ∀ y ∈ B v,
          Real.exp (-Real.pi * E.globalNormSq (v : V)) ≤ Real.exp (-c * ‖y‖ ^ 2) := by
        intro v hv y hy
        have hv0 : (v : V) ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hv) (Subtype.ext h0)
        have hge : 4 * δ ^ 2 ≤ ‖E.archEmbed (v : V)‖ ^ 2 := by
          rw [E.norm_archEmbed_sq, slope_ball_radius_sq d hd_pos M]
          exact E.globalNormSq_ge_of_subspace_slope_le hM v.2 hv0
        have h2δ : 2 * δ ≤ ‖E.archEmbed (v : V)‖ := by
          nlinarith [norm_nonneg (E.archEmbed (v : V)), hδ]
        rw [Metric.mem_ball, dist_eq_norm] at hy
        have hy_le : ‖y‖ ≤ 3 / 2 * ‖E.archEmbed (v : V)‖ := by
          calc ‖y‖ = ‖(y - E.archEmbed (v : V)) + E.archEmbed (v : V)‖ := by congr 1; abel
            _ ≤ ‖y - E.archEmbed (v : V)‖ + ‖E.archEmbed (v : V)‖ := norm_add_le _ _
            _ ≤ 3 / 2 * ‖E.archEmbed (v : V)‖ := by linarith [hy.le]
        have hy_sq : ‖y‖ ^ 2 ≤ (9 / 4 : ℝ) * ‖E.archEmbed (v : V)‖ ^ 2 := by
          nlinarith [norm_nonneg y, norm_nonneg (E.archEmbed (v : V))]
        have hsq_le : c * ‖y‖ ^ 2 ≤ Real.pi * E.globalNormSq (v : V) := by
          calc c * ‖y‖ ^ 2 ≤ c * ((9 / 4 : ℝ) * ‖E.archEmbed (v : V)‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hy_sq hc.le
            _ = (Real.pi / 2) * E.globalNormSq (v : V) := by
                rw [← E.norm_archEmbed_sq]; dsimp only [c]; ring
            _ ≤ Real.pi * E.globalNormSq (v : V) := by
                nlinarith [Real.pi_pos, E.globalNormSq_nonneg (v : V)]
        exact Real.exp_le_exp.mpr (by linarith)
      have hlintegral_le :
          ∑ v ∈ F₀, volume (B v) * ENNReal.ofReal (Real.exp (-Real.pi * E.globalNormSq (v : V))) ≤
            ∫⁻ y : ambientArchSpace E.metric, ENNReal.ofReal (Real.exp (-c * ‖y‖ ^ 2)) := by
        calc ∑ v ∈ F₀, volume (B v) *
              ENNReal.ofReal (Real.exp (-Real.pi * E.globalNormSq (v : V)))
            = ∑ v ∈ F₀, ∫⁻ _ in B v,
                ENNReal.ofReal (Real.exp (-Real.pi * E.globalNormSq (v : V))) :=
              Finset.sum_congr rfl fun v _ ↦ by rw [MeasureTheory.setLIntegral_const, mul_comm]
          _ ≤ ∑ v ∈ F₀, ∫⁻ y in B v, ENNReal.ofReal (Real.exp (-c * ‖y‖ ^ 2)) :=
              Finset.sum_le_sum fun v hv ↦ MeasureTheory.setLIntegral_mono' measurableSet_ball
                fun y hy ↦ ENNReal.ofReal_le_ofReal (hterm_le v hv y hy)
          _ = ∫⁻ y in ⋃ v ∈ F₀, B v, ENNReal.ofReal (Real.exp (-c * ‖y‖ ^ 2)) := by
              rw [← MeasureTheory.lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
          _ ≤ ∫⁻ y : ambientArchSpace E.metric, ENNReal.ofReal (Real.exp (-c * ‖y‖ ^ 2)) :=
              MeasureTheory.setLIntegral_le_lintegral _ _
      have hB_vol : ∀ v : E.lattice, volume (B v) = ENNReal.ofReal (V_ball * δ ^ D) := fun v ↦
        E.volume_ambientArchSpace_ball hrk (E.archEmbed (v : V)) hδ.le
      simp_rw [hB_vol] at hlintegral_le
      rw [← Finset.mul_sum, hgauss_int,
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (mul_nonneg hV_ball.le (pow_nonneg hδ.le D)),
        ENNReal.ofReal_le_ofReal_iff (pow_nonneg (by positivity) D)] at hlintegral_le
      have hden_pos : 0 < V_ball * δ ^ D := mul_pos hV_ball (pow_pos hδ D)
      rw [← le_div_iff₀' hden_pos] at hlintegral_le
      refine hlintegral_le.trans_eq ?_
      have hsqrt_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      have hr2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hbase : (3 / Real.sqrt 2) / δ =
          (3 * Real.sqrt 2 / Real.sqrt d) * Real.exp (M / (d : ℝ)) := by
        dsimp only [δ]
        rw [show -M / (d : ℝ) = -(M / (d : ℝ)) by ring, Real.exp_neg]
        field_simp [hsqrt_ne, hr2_ne, Real.exp_ne_zero]
        rw [Real.sq_sqrt zero_le_two]
      have hδ_pow : (3 / Real.sqrt 2) ^ D / δ ^ D =
          (3 * Real.sqrt 2 / Real.sqrt d) ^ D * Real.exp ((E.rank : ℝ) * M) := by
        rw [← div_pow, hbase, mul_pow, ← Real.exp_nat_mul]
        congr 2; dsimp only [D]; rw [Nat.cast_mul]; field_simp [hd_pos.ne']
      rw [div_mul_eq_div_div_swap, hδ_pow]; ring
    rw [E.thetaCount_def]
    exact E.summable_thetaCount.tsum_le_of_sum_le hfinite_sum

/-- **Slope-bounded upper bound on $h^0_{\mathrm{GS}}(\overline{E})$**: if every nonzero
submodule `U ≤ V` satisfies $\widehat{\mu}(\overline{E}_U) \le M$, then
$h^0_{\mathrm{GS}}(\overline{E}) \le \mathrm{rk}(\overline{E}) \max(M, 0) +
\log\left(1 + \frac{(3\sqrt{2}/\sqrt{d})^{d r}}{V_{d r}}\right)$. -/
theorem h0Hat_le_of_subspace_slope_le (E : HermitianLattice K V) {M : ℝ}
    (hM : ∀ U : Submodule K V, U ≠ ⊥ → (E.subspace U).muHat ≤ M) :
    E.h0Hat ≤ (E.rank : ℝ) * max M 0 +
      Real.log (1 + (3 * Real.sqrt 2 / Real.sqrt (Module.finrank ℚ K)) ^
          (Module.finrank ℚ K * E.rank) /
        (Real.pi ^ (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2) /
          Real.Gamma (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2 + 1))) := by
  set C : ℝ := (3 * Real.sqrt 2 / Real.sqrt (Module.finrank ℚ K)) ^
      (Module.finrank ℚ K * E.rank) /
    (Real.pi ^ (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2) /
      Real.Gamma (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2 + 1))
  have hC : 0 ≤ C := by positivity
  have hle := E.thetaCount_le_of_subspace_slope_le hM
  have hexp_ge : 1 ≤ Real.exp ((E.rank : ℝ) * max M 0) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
  have hmul : 1 + C * Real.exp ((E.rank : ℝ) * M) ≤
      (1 + C) * Real.exp ((E.rank : ℝ) * max M 0) := by
    have hexp_mono : Real.exp ((E.rank : ℝ) * M) ≤ Real.exp ((E.rank : ℝ) * max M 0) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
    nlinarith
  have hlog := Real.log_le_log E.thetaCount_pos (hle.trans hmul)
  rw [← E.h0Hat_def, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith

end RankOneAndSlopeBounds

section Witness

/-- Non-degeneracy witness for slope-bounded small-section and theta estimates over `ℚ²`: the
standard rank-2 trivial orthogonal sum lattice satisfies `∀ U ≠ ⊥, (E.subspace U).muHat ≤ 0`,
alongside explicit `h0Hat` and `smallSectionCount 1` upper bounds. -/
private theorem exists_nondegenerate_slope_section_witness :
    ∃ (E : HermitianLattice ℚ (Fin 2 → ℚ)),
      E.rank = 2 ∧
      (∀ U : Submodule ℚ (Fin 2 → ℚ), U ≠ ⊥ → (E.subspace U).muHat ≤ 0) ∧
      (E.smallSectionCount 1 : ℝ) ≤
        polydiscVolumeFactor ℚ 2 / (Real.pi ^ ((2 : ℝ) / 2) / Real.Gamma ((2 : ℝ) / 2 + 1)) *
          (1 + 2 : ℝ) ^ 2 ∧
      E.h0Hat ≤
        Real.log (1 + (3 * Real.sqrt 2) ^ 2 /
          (Real.pi ^ ((2 : ℝ) / 2) / Real.Gamma ((2 : ℝ) / 2 + 1))) := by
  classical
  let E : HermitianLattice ℚ (Fin 2 → ℚ) :=
    ((HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ)).comapEquiv
      (LinearEquiv.finTwoArrow ℚ ℚ)
  have hE_rk : E.rank = 2 := by rw [rank_def, Module.finrank_fin_fun]
  have hE_cov : E.covolume = 1 := by
    rw [covolume_comapEquiv, covolume_orthSum, covolume_trivial, NumberField.discr_rat]; simp
  have hslope : ∀ U : Submodule ℚ (Fin 2 → ℚ), U ≠ ⊥ → (E.subspace U).muHat ≤ 0 := by
    intro U hU
    have _ : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
    have hU_rk_pos : 0 < Module.finrank ℚ U := Module.finrank_pos
    by_cases htop : U = ⊤
    · have hdeg0 : E.arakelovDeg = 0 := by
        rw [arakelovDeg_def, chiHat_def, hE_cov, Real.log_one, neg_zero, NumberField.discr_rat,
          Int.cast_one, abs_one, Real.log_one, mul_zero, mul_zero, add_zero]
      rw [muHat_def, E.subspace_eq_comapEquiv_of_eq_top htop, arakelovDeg_comapEquiv, hdeg0,
        zero_div]
    · have hU_rk1 : Module.finrank ℚ U = 1 := by
        have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr htop)
        rw [finrank_top, Module.finrank_fin_fun] at hlt; omega
      let _ : FiniteDimensional ℚ U := inferInstance
      let _ : Module.Free ℤ (E.subspace U).realLattice := inferInstance
      let b := Free.chooseBasis ℤ (E.subspace U).realLattice
      have hcard_idx : Fintype.card (Module.Free.ChooseBasisIndex ℤ (E.subspace U).realLattice) =
          1 := by
        rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ (E.subspace U).realLattice,
          (E.subspace U).finrank_ambientArchSpace, Module.finrank_self, one_mul, rank_def, hU_rk1]
      obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard_idx
      have hcov_sq : (E.subspace U).covolume ^ 2 =
          ‖(b i₀ : ambientArchSpace (E.subspace U).metric)‖ ^ 2 := by
        rw [covolume_def, ambientVolume_def,
          ZLattice.covolume_sq_eq_det_gram (E.subspace U).realLattice b]
        have heq : (Matrix.gram ℝ fun i ↦ (b i : ambientArchSpace (E.subspace U).metric)) =
            Matrix.diagonal fun _ ↦ ‖(b i₀ : ambientArchSpace (E.subspace U).metric)‖ ^ 2 := by
          ext i j
          rw [hi₀ i, hi₀ j, Matrix.gram_apply, Matrix.diagonal_apply_eq, real_inner_self_eq_norm_sq]
        rw [heq, Matrix.det_diagonal, Finset.prod_eq_single i₀
          (fun i _ hi ↦ absurd (hi₀ i) hi) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      obtain ⟨u, huL, hu_eq⟩ := ((E.subspace U).mem_realLattice _).mp (b i₀).2
      have hu0 : (u : Fin 2 → ℚ) ≠ 0 := fun h0 ↦ b.ne_zero i₀ <| by
        ext1; rw [← hu_eq, show u = 0 from Subtype.ext h0, map_zero, Submodule.coe_zero]
      have huE : (u : Fin 2 → ℚ) ∈ E.lattice := (E.mem_subspace_lattice U u).mp huL
      simp only [E, comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
        LinearEquiv.coe_coe, LinearEquiv.finTwoArrow_apply, orthSum_lattice, Submodule.mem_prod,
        trivial_def, ofArakelovDivisor_lattice, ArakelovDivisor.fractionalIdeal_zero,
        Units.val_one, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_one_iff] at huE
      obtain ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩ := huE
      obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp x₀.2
      obtain ⟨bZ, hbZ⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp x₁.2
      have ha' : ((u : Fin 2 → ℚ) 0) = (a : ℚ) := by rw [← hx₀]; exact ha.symm
      have hb' : ((u : Fin 2 → ℚ) 1) = (bZ : ℚ) := by rw [← hx₁]; exact hbZ.symm
      have hab1 : (1 : ℝ) ≤ ((u : Fin 2 → ℚ) 0 : ℝ) ^ 2 + ((u : Fin 2 → ℚ) 1 : ℝ) ^ 2 := by
        have hab0 : a ^ 2 + bZ ^ 2 ≠ 0 := fun hsq ↦ hu0 <| by
          have ha0 : a = 0 := by nlinarith
          have hb0 : bZ = 0 := by nlinarith
          ext i; fin_cases i <;> simp [ha', hb', ha0, hb0]
        have habZ : (1 : ℤ) ≤ a ^ 2 + bZ ^ 2 := by
          by_contra hlt; exact hab0 (by nlinarith)
        rw [ha', hb']; exact_mod_cast habZ
      have hu_norm_ge : (1 : ℝ) ≤ ‖(b i₀ : ambientArchSpace (E.subspace U).metric)‖ ^ 2 := by
        rw [← hu_eq, (E.subspace U).norm_archEmbed_sq, E.globalNormSq_subspace, E.globalNormSq_def]
        have hsingle := Finset.single_le_sum
          (fun (w : InfinitePlace ℚ) _ ↦ mul_nonneg (Nat.cast_nonneg w.mult)
            (sq_nonneg (E.placeNorm w (u : Fin 2 → ℚ)))) (Finset.mem_univ Rat.infinitePlace)
        have hpn : E.placeNorm Rat.infinitePlace (u : Fin 2 → ℚ) ^ 2 =
            ((u : Fin 2 → ℚ) 0 : ℝ) ^ 2 + ((u : Fin 2 → ℚ) 1 : ℝ) ^ 2 := by
          change (((HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ)).comapEquiv
            (LinearEquiv.finTwoArrow ℚ ℚ)).placeNorm Rat.infinitePlace (u : Fin 2 → ℚ) ^ 2 = _
          rw [placeNorm_comapEquiv]
          change ((HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ)).placeNorm
            Rat.infinitePlace ((u : Fin 2 → ℚ) 0, (u : Fin 2 → ℚ) 1) ^ 2 = _
          rw [placeNorm_orthSum_sq, trivial_def, placeNorm_ofArakelovDivisor,
            placeNorm_ofArakelovDivisor, ArakelovDivisor.zero_archNormAt,
            ArakelovDivisor.zero_archNormAt, Rat.infinitePlace_apply, Rat.infinitePlace_apply]
          push_cast; rw [sq_abs, sq_abs]
        rw [InfinitePlace.mult_isReal ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩,
          Nat.cast_one, one_mul, hpn] at hsingle
        linarith only [hsingle, hab1]
      have hcov_sq_ge1 : (1 : ℝ) ≤ (E.subspace U).covolume ^ 2 := hcov_sq ▸ hu_norm_ge
      have hcov_ge1 : (1 : ℝ) ≤ (E.subspace U).covolume := by
        nlinarith only [hcov_sq_ge1, (E.subspace U).covolume_pos]
      have hdeg_le0 : (E.subspace U).arakelovDeg ≤ 0 := by
        rw [arakelovDeg_def, chiHat_def, NumberField.discr_rat, Int.cast_one, abs_one,
          Real.log_one, mul_zero, mul_zero, add_zero]
        linarith only [Real.log_nonneg hcov_ge1]
      rw [muHat_def]
      exact div_nonpos_of_nonpos_of_nonneg hdeg_le0 (Nat.cast_nonneg _)
  have hcnt := E.smallSectionCount_le_of_subspace_slope_le zero_le_one hslope
  have hh0 := E.h0Hat_le_of_subspace_slope_le hslope
  simp only [hE_rk, Module.finrank_self, one_mul, Nat.cast_ofNat, zero_div, Real.exp_zero,
    mul_one, max_self] at hcnt hh0
  exact ⟨E, hE_rk, hslope, by simpa using hcnt, by simpa using hh0⟩

end Witness

end HermitianLattice

end PaperLib.AlgebraicGeometry.Hermitian
