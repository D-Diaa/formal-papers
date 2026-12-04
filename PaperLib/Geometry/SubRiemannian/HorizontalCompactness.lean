module

public import PaperLib.Geometry.SubRiemannian.HorizontalSubmodularity

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Right-Translation `L¹` Bounds, `BV_ℍ` Compactness, and CC-Ball Slicing in `ℍ¹`

Global right-translation `L¹` bounds for functions of bounded horizontal variation, strong
Rellich--Kondrachov compactness for sets of uniformly bounded horizontal perimeter, and
Carnot--Carathéodory ball slicing inequalities on `ℝ × ℝ × ℝ`:

1. **Right-translation `L¹` bounds**: horizontal axis estimates, the 6-step commutator
   factorization, and the global `ccDist` `L¹` difference bound.
2. **Right-invariant Heisenberg convolution and `BV_ℍ` compactness**: mollification `L¹` rate and
   local/global strong `L¹` compactness under uniform horizontal perimeter bounds.
3. **Carnot--Carathéodory ball slicing and ball perimeter bounds**: geodesic ball closure,
   Lipschitz horizontal gradient preservation, inner/outer slicing, and `ccBall` perimeter bounds.

## Main declarations

- `Heisenberg.lintegral_abs_comp_symmMul_x_sub_le`,
  `Heisenberg.lintegral_abs_comp_symmMul_y_sub_le`, `Heisenberg.symmMul_commutator_factorization`,
  `Heisenberg.lintegral_abs_comp_symmMul_sub_le`.
- `Heisenberg.rightHeisenbergConv`, `Heisenberg.rightHeisenbergConv_def`,
  `Heisenberg.rightHeisenbergConv_eq_integral_left`,
  `Heisenberg.lintegral_abs_rightHeisenbergConv_sub_le`,
  `Heisenberg.exists_subseq_tendsto_of_horizPerim_le`,
  `Heisenberg.exists_subseq_tendsto_global_of_horizPerim_le`.
- `Heisenberg.closure_ccBall`, `Heisenberg.monotone_volume_inter_ccBall_toReal`,
  `Heisenberg.horizNorm_horizGrad_heisenbergConv_le_of_ccDist_lipschitz`,
  `Heisenberg.horizPerim_inter_ccBall_le_of_hasDerivAt`,
  `Heisenberg.horizPerim_sdiff_ccBall_le_of_hasDerivAt`,
  `Heisenberg.ae_horizPerim_inter_ccBall_le`, `Heisenberg.ae_horizPerim_sdiff_ccBall_le`.
- `Heisenberg.horizPerim_ccBall_eq`, `Heisenberg.horizPerim_ccBall_unit_le`,
  `Heisenberg.horizPerim_ccBall_unit_lt_top`, `Heisenberg.horizPerim_ccBall_lt_top`,
  `Heisenberg.horizPerim_ccBall_le`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal symmDiff BoundedContinuousFunction

noncomputable section

namespace Heisenberg

/-! ### 1. Right-Translation `L¹` Bounds for Functions of Bounded Horizontal Variation -/

section RightTranslationBounds

private def stdBump (n : ℕ) : ContDiffBump (0 : ℝ × ℝ × ℝ) :=
  ⟨1 / (2 * (n + 2 : ℝ)), 1 / (n + 2 : ℝ), by positivity, by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith⟩

private abbrev stdMollifier (n : ℕ) : ℝ × ℝ × ℝ → ℝ := (stdBump n).normed volume

private lemma stdMollifier_tsupport_ball (n : ℕ) :
    tsupport (stdMollifier n) ⊆ Metric.ball 0 (2 / (n + 2 : ℝ)) :=
  ((stdBump n).tsupport_normed_eq (μ := volume)).subset.trans (Metric.closedBall_subset_ball (by
    change (1 : ℝ) / (n + 2 : ℝ) < 2 / (n + 2 : ℝ)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith))

private lemma tendsto_one_div_add (c : ℕ) :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + (c + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat c)).congr fun n ↦ by
    dsimp [Function.comp]; push_cast; ring_nf

private lemma tendsto_two_div_add_two :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv, mul_zero] using (tendsto_one_div_add 1).const_mul 2

private lemma ofReal_abs_sub_le_three (a b c d : ℝ) :
    ENNReal.ofReal |a - d| ≤
      ENNReal.ofReal |b - a| + ENNReal.ofReal |b - c| + ENNReal.ofReal |c - d| := by
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by
    have h1 := abs_sub_le a b c; rw [abs_sub_comm a b] at h1; linarith [abs_sub_le a c d])

private lemma continuous_symmMul_prod :
    Continuous (fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ symmMul pq.1 pq.2) := by
  change Continuous (fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ (pq.1.1 + pq.2.1, pq.1.2.1 + pq.2.2.1,
    pq.1.2.2 + pq.2.2.2 + (pq.1.1 * pq.2.2.1 - pq.2.1 * pq.1.2.1) / 2)); fun_prop

private lemma continuous_symmInvMul_prod :
    Continuous (fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ symmMul (symmInv pq.1) pq.2) := by
  change Continuous (fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ (-pq.1.1 + pq.2.1, -pq.1.2.1 + pq.2.2.1,
    -pq.1.2.2 + pq.2.2.2 + ((-pq.1.1) * pq.2.2.1 - pq.2.1 * (-pq.1.2.1)) / 2)); fun_prop

private def symmRightMulHomeomorph (q : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) where
  toFun := symmRightMul q
  invFun := symmRightMul (symmInv q)
  left_inv _ := by
    rw [symmRightMul_def, symmRightMul_def, symmMul_assoc, symmMul_inv_self, symmMul_zero]
  right_inv _ := by
    rw [symmRightMul_def, symmRightMul_def, symmMul_assoc, symmInv_mul_self, symmMul_zero]
  continuous_toFun := continuous_symmMul_prod.comp (continuous_id.prodMk continuous_const)
  continuous_invFun := continuous_symmMul_prod.comp (continuous_id.prodMk continuous_const)

private def symmLeftMulHomeomorph (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) where
  toFun := symmLeftMul p
  invFun := symmLeftMul (symmInv p)
  left_inv := symmLeftMul_inv_cancel p
  right_inv := symmLeftMul_cancel_inv p
  continuous_toFun := (contDiff_symmLeftMul (n := 1) p).continuous
  continuous_invFun := (contDiff_symmLeftMul (n := 1) (symmInv p)).continuous

private lemma isOpen_ccBall (p : ℝ × ℝ × ℝ) (r : ℝ) : IsOpen (ccBall p r) := by
  rw [show ccBall p r = WithCCMetric.homeomorphProd.symm ⁻¹' Metric.ball (toCC p) r by
    ext q; simp [Metric.mem_ball, ccDist_comm]]
  exact Metric.isOpen_ball.preimage WithCCMetric.homeomorphProd.symm.continuous

private lemma continuous_horizGrad {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (horizGrad f) := by
  have hX : Continuous vecX := by rw [funext vecX_def]; fun_prop
  have hY : Continuous vecY := by rw [funext vecY_def]; fun_prop
  exact ((hf.continuous_fderiv one_ne_zero).clm_apply hX).prodMk
    ((hf.continuous_fderiv one_ne_zero).clm_apply hY)

private lemma lintegral_abs_comp_symmMul_axis_sub_le_of_contDiff {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (dir : ℝ → ℝ × ℝ × ℝ) (df : ℝ × ℝ × ℝ → ℝ)
    (hdir_zero : dir 0 = 0) (hdir_add : ∀ a b, symmMul (dir a) (dir b) = dir (a + b))
    (hdir_cont : Continuous dir) (hdf_cont : Continuous df)
    (hdf_le : ∀ r, |df r| ≤ horizNorm (horizGrad f r))
    (hderiv0 : ∀ p, HasDerivAt (fun u ↦ f (symmMul p (dir u))) (df p) 0) (t : ℝ) :
    ∫⁻ p, ENNReal.ofReal |f (symmMul p (dir t)) - f p| ∂volume ≤
      ENNReal.ofReal |t| * horizVar f univ := by
  have hderiv : ∀ p s,
      HasDerivAt (fun u ↦ f (symmMul p (dir u))) (df (symmMul p (dir s))) s := fun p s ↦ by
    have h0 : HasDerivAt (fun u ↦ f (symmMul (symmMul p (dir s)) (dir u)))
        (df (symmMul p (dir s))) (s - s) := by rw [sub_self]; exact hderiv0 _
    have hshift := h0.comp (h := fun u : ℝ ↦ u - s) s (by simpa using (hasDerivAt_id s).sub_const s)
    rw [mul_one] at hshift
    exact hshift.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      dsimp only [Function.comp_def]; rw [symmMul_assoc, hdir_add, add_sub_cancel])
  have hstep_nonneg : ∀ a : ℝ, 0 ≤ a →
      ∫⁻ p, ENNReal.ofReal |f (symmMul p (dir a)) - f p| ∂volume ≤
        ENNReal.ofReal a * horizVar f univ := fun a ha ↦ by
    have hpt : ∀ p, ENNReal.ofReal |f (symmMul p (dir a)) - f p| ≤
        ∫⁻ s in Ioc (0 : ℝ) a, ENNReal.ofReal |df (symmMul p (dir s))| ∂volume := fun p ↦ by
      have hc : Continuous (fun s : ℝ ↦ df (symmMul p (dir s))) :=
        hdf_cont.comp (continuous_symmMul_prod.comp (continuous_const.prodMk hdir_cont))
      have hftc : ∫ s in (0 : ℝ)..a, df (symmMul p (dir s)) = f (symmMul p (dir a)) - f p := by
        simpa [hdir_zero, symmMul_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hderiv p s) (hc.intervalIntegrable 0 a)
      exact (ENNReal.ofReal_le_ofReal (by
        rw [← hftc, intervalIntegral.integral_of_le ha]; exact abs_integral_le_integral_abs)
        ).trans_eq (ofReal_integral_eq_lintegral_ofReal hc.abs.integrableOn_Ioc
          (ae_of_all _ fun _ ↦ abs_nonneg _))
    have hmeas : Measurable (Function.uncurry fun p (s : ℝ) ↦
        ENNReal.ofReal |df (symmMul p (dir s))|) :=
      (continuous_abs.comp (hdf_cont.comp (continuous_symmMul_prod.comp
        (continuous_fst.prodMk (hdir_cont.comp continuous_snd))))).measurable.ennreal_ofReal
    calc ∫⁻ p, ENNReal.ofReal |f (symmMul p (dir a)) - f p| ∂volume
        ≤ ∫⁻ p, ∫⁻ s in Ioc (0 : ℝ) a, ENNReal.ofReal |df (symmMul p (dir s))| ∂volume
            ∂volume := lintegral_mono hpt
      _ = ∫⁻ s in Ioc (0 : ℝ) a,
            (∫⁻ p, ENNReal.ofReal |df (symmMul p (dir s))| ∂volume) ∂volume :=
          lintegral_lintegral_swap hmeas.aemeasurable
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) a, horizVar f univ ∂volume := lintegral_mono fun s ↦ by
          have hchg : ∫⁻ p, ENNReal.ofReal |df (symmMul p (dir s))| ∂volume =
              ∫⁻ r, ENNReal.ofReal |df r| ∂volume :=
            (measurePreserving_symmRightMul (dir s)).lintegral_comp_emb
              (symmRightMulHomeomorph (dir s)).measurableEmbedding (fun r ↦ ENNReal.ofReal |df r|)
          rw [hchg, horizVar_eq_lintegral_horizGrad isOpen_univ hf, Measure.restrict_univ]
          exact lintegral_mono fun r ↦ ENNReal.ofReal_le_ofReal (hdf_le r)
      _ = ENNReal.ofReal a * horizVar f univ := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact hstep_nonneg t ht
  · have hchg : ∫⁻ p, ENNReal.ofReal |f (symmMul p (dir t)) - f p| ∂volume =
        ∫⁻ r, ENNReal.ofReal |f (symmMul r (dir (-t))) - f r| ∂volume := by
      rw [← (measurePreserving_symmRightMul (dir t)).lintegral_comp_emb
        (symmRightMulHomeomorph (dir t)).measurableEmbedding
        (fun r ↦ ENNReal.ofReal |f (symmMul r (dir (-t))) - f r|)]
      refine lintegral_congr fun p ↦ ?_
      change ENNReal.ofReal |f (symmMul p (dir t)) - f p| =
        ENNReal.ofReal |f (symmMul (symmMul p (dir t)) (dir (-t))) - f (symmMul p (dir t))|
      rw [symmMul_assoc, hdir_add, add_neg_cancel, hdir_zero, symmMul_zero, abs_sub_comm]
    rw [hchg, abs_of_nonpos ht]; exact hstep_nonneg (-t) (neg_nonneg.mpr ht)

private lemma lintegral_abs_comp_symmMul_sub_le_of_smooth_bound {f : ℝ × ℝ × ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (q : ℝ × ℝ × ℝ) {C : ℝ≥0∞}
    (hsmooth : ∀ g : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ 1 g →
      ∫⁻ p, ENNReal.ofReal |g (symmMul p q) - g p| ∂volume ≤ C * horizVar g univ) :
    ∫⁻ p, ENNReal.ofReal |f (symmMul p q) - f p| ∂volume ≤ C * horizVar f univ := by
  let fn : ℕ → ℝ × ℝ × ℝ → ℝ := fun n ↦ heisenbergConv (stdMollifier n) f
  have hfn_cd : ∀ n, ContDiff ℝ 1 (fn n) := fun n ↦
    contDiff_heisenbergConv ((stdBump n).contDiff_normed (n := (1 : ℕ)))
      (stdBump n).hasCompactSupport_normed hf
  have hfn_var : ∀ n, horizVar (fn n) univ ≤ horizVar f univ := fun n ↦
    horizVar_heisenbergConv_univ_le (stdBump n).nonneg_normed (stdBump n).integrable_normed
      (stdBump n).integral_normed (stdBump n).hasCompactSupport_normed hf
  have hfn_conv : ∀ K : Set (ℝ × ℝ × ℝ), IsCompact K →
      Tendsto (fun n ↦ ∫⁻ p in K, ENNReal.ofReal |fn n p - f p| ∂volume) atTop (𝓝 0) :=
    fun K hKc ↦ tendsto_setLIntegral_heisenbergConv_sub
      (fun n ↦ ((stdBump n).contDiff_normed (n := (1 : ℕ))).continuous)
      (fun n x ↦ (stdBump n).nonneg_normed x) (fun n ↦ (stdBump n).integrable_normed)
      (fun n ↦ (stdBump n).integral_normed) (fun n ↦ (stdBump n).hasCompactSupport_normed)
      stdMollifier_tsupport_ball tendsto_two_div_add_two hf hKc
  have hball_le : ∀ k : ℕ,
      ∫⁻ p in Metric.closedBall (0 : ℝ × ℝ × ℝ) (k : ℝ),
        ENNReal.ofReal |f (symmMul p q) - f p| ∂volume ≤ C * horizVar f univ := fun k ↦ by
    let K := Metric.closedBall (0 : ℝ × ℝ × ℝ) (k : ℝ); let Kq := symmRightMul q '' K
    have hKc : IsCompact K := isCompact_closedBall 0 _
    have hshift_conv : Tendsto (fun n ↦ ∫⁻ p in K,
        ENNReal.ofReal |fn n (symmMul p q) - f (symmMul p q)| ∂volume) atTop (𝓝 0) := by
      have heq : ∀ n, ∫⁻ p in K, ENNReal.ofReal |fn n (symmMul p q) - f (symmMul p q)| ∂volume =
          ∫⁻ r in Kq, ENNReal.ofReal |fn n r - f r| ∂volume := fun n ↦ by
        have h1 := (measurePreserving_symmRightMul q).setLIntegral_comp_preimage_emb
          (symmRightMulHomeomorph q).measurableEmbedding (fun r ↦ ENNReal.ofReal |fn n r - f r|) Kq
        rwa [show symmRightMul q ⁻¹' Kq = K from
          (symmRightMulHomeomorph q).injective.preimage_image K] at h1
      simpa only [heq] using hfn_conv Kq (hKc.image (symmRightMulHomeomorph q).continuous)
    refine ge_of_tendsto' (by simpa only [zero_add, add_zero] using
      (hshift_conv.add tendsto_const_nhds).add (hfn_conv K hKc) :
      Tendsto (fun n ↦ (∫⁻ p in K, ENNReal.ofReal |fn n (symmMul p q) - f (symmMul p q)| ∂volume) +
        C * horizVar f univ + (∫⁻ p in K, ENNReal.ofReal |fn n p - f p| ∂volume))
        atTop (𝓝 (C * horizVar f univ))) fun n ↦ ?_
    have hm2 : AEMeasurable (fun p ↦ ENNReal.ofReal |fn n (symmMul p q) - fn n p|)
        (volume.restrict K) := ((((hfn_cd n).continuous.comp
      (symmRightMulHomeomorph q).continuous).sub
        (hfn_cd n).continuous).abs.measurable.ennreal_ofReal).aemeasurable
    have hm3 : AEMeasurable (fun p ↦ ENNReal.ofReal |fn n p - f p|) (volume.restrict K) :=
      (((hfn_cd n).continuous.aestronglyMeasurable.sub
        hf.aestronglyMeasurable).restrict.norm.aemeasurable).ennreal_ofReal
    have hmid : ∫⁻ p in K, ENNReal.ofReal |fn n (symmMul p q) - fn n p| ∂volume ≤
        C * horizVar f univ := (setLIntegral_le_lintegral K _).trans
      ((hsmooth (fn n) (hfn_cd n)).trans (mul_le_mul_right (hfn_var n) C))
    refine ((lintegral_mono fun _ ↦ ofReal_abs_sub_le_three _ _ _ _).trans_eq
      (by rw [lintegral_add_right' _ hm3, lintegral_add_right' _ hm2])).trans ?_; gcongr
  let F : ℕ → ℝ × ℝ × ℝ → ℝ≥0∞ := fun k ↦
    (Metric.closedBall (0 : ℝ × ℝ × ℝ) (k : ℝ)).indicator
      (fun p ↦ ENNReal.ofReal |f (symmMul p q) - f p|)
  have hF_am : ∀ k, AEMeasurable (F k) volume := fun k ↦
    (((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_symmRightMul q).quasiMeasurePreserving).sub
        hf.aestronglyMeasurable).norm.aemeasurable.ennreal_ofReal).indicator
      measurableSet_closedBall
  have hF_sup : (fun p ↦ ENNReal.ofReal |f (symmMul p q) - f p|) = fun p ↦ ⨆ k, F k p := by
    ext p; refine le_antisymm ?_ (iSup_le fun k ↦ indicator_le_self _ _ p)
    obtain ⟨k, hk⟩ := exists_nat_ge (dist p 0)
    exact (indicator_of_mem (Metric.mem_closedBall.mpr hk) _).symm.trans_le
      (le_iSup (fun m ↦ F m p) k)
  rw [hF_sup, lintegral_iSup' hF_am (ae_of_all _ fun p m n hmn ↦
    indicator_le_indicator_of_subset (Metric.closedBall_subset_closedBall (by exact_mod_cast hmn))
      (fun _ ↦ bot_le) p)]
  exact iSup_le fun k ↦ by
    dsimp only [F]; rw [lintegral_indicator measurableSet_closedBall]; exact hball_le k

/-- Global `L¹` right-translation estimate in the `X`-direction for locally integrable functions
of bounded horizontal variation. -/
theorem lintegral_abs_comp_symmMul_x_sub_le {f : ℝ × ℝ × ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (t : ℝ) :
    ∫⁻ p, ENNReal.ofReal |f (symmMul p (t, 0, 0)) - f p| ∂volume ≤
      ENNReal.ofReal |t| * horizVar f univ :=
  lintegral_abs_comp_symmMul_sub_le_of_smooth_bound hf (t, 0, 0) fun g hg ↦
    lintegral_abs_comp_symmMul_axis_sub_le_of_contDiff hg (fun s ↦ (s, 0, 0)) (derivX g)
      rfl (fun a b ↦ by ext <;> simp) (by fun_prop) (continuous_fst.comp (continuous_horizGrad hg))
      (fun r ↦ by rw [← Real.sqrt_sq_eq_abs, horizNorm_def, horizGrad_def]; exact
        Real.sqrt_le_sqrt (by linarith [sq_nonneg (derivY g r)]))
      (fun p ↦ hasDerivAt_comp_symmMul_x p (hg.differentiable one_ne_zero p)) t

/-- Global `L¹` right-translation estimate in the `Y`-direction for locally integrable functions
of bounded horizontal variation. -/
theorem lintegral_abs_comp_symmMul_y_sub_le {f : ℝ × ℝ × ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (t : ℝ) :
    ∫⁻ p, ENNReal.ofReal |f (symmMul p (0, t, 0)) - f p| ∂volume ≤
      ENNReal.ofReal |t| * horizVar f univ :=
  lintegral_abs_comp_symmMul_sub_le_of_smooth_bound hf (0, t, 0) fun g hg ↦
    lintegral_abs_comp_symmMul_axis_sub_le_of_contDiff hg (fun s ↦ (0, s, 0)) (derivY g)
      rfl (fun a b ↦ by ext <;> simp) (by fun_prop) (continuous_snd.comp (continuous_horizGrad hg))
      (fun r ↦ by rw [← Real.sqrt_sq_eq_abs, horizNorm_def, horizGrad_def]; exact
        Real.sqrt_le_sqrt (by linarith [sq_nonneg (derivX g r)]))
      (fun p ↦ hasDerivAt_comp_symmMul_y p (hg.differentiable one_ne_zero p)) t

/-- 6-step horizontal commutator factorization of an arbitrary element `q = (x, y, z)` in `ℍ¹`:
`(x, 0, 0) · (0, y, 0) · (a, 0, 0) · (0, b, 0) · (-a, 0, 0) · (0, -b, 0) = (x, y, z)`,
where `a = √|z - x y / 2|` and `b = sgn(z - x y / 2) * a`. -/
theorem symmMul_commutator_factorization (q : ℝ × ℝ × ℝ) :
    let d : ℝ := q.2.2 - q.1 * q.2.1 / 2; let a : ℝ := √|d|; let b : ℝ := if 0 ≤ d then a else -a
    symmMul (symmMul (symmMul (symmMul (symmMul (q.1, 0, 0) (0, q.2.1, 0))
      (a, 0, 0)) (0, b, 0)) (-a, 0, 0)) (0, -b, 0) = q := by
  intro d a b
  have hab : a * b = d := by
    by_cases hd : 0 ≤ d
    · simp only [b, hd, ↓reduceIte, a]; rw [Real.mul_self_sqrt (abs_nonneg d), abs_of_nonneg hd]
    · simp only [b, hd, ↓reduceIte, a, mul_neg]
      rw [Real.mul_self_sqrt (abs_nonneg d), abs_of_neg (lt_of_not_ge hd), neg_neg]
  refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
  simp only [symmMul_fst, symmMul_snd_fst, symmMul_snd_snd]
  linarith [show d = q.2.2 - q.1 * q.2.1 / 2 from rfl]

private lemma lintegral_abs_comp_symmMul_step {f : ℝ × ℝ × ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (u v : ℝ × ℝ × ℝ) :
    ∫⁻ p, ENNReal.ofReal |f (symmMul p (symmMul u v)) - f p| ∂volume ≤
      (∫⁻ p, ENNReal.ofReal |f (symmMul p v) - f p| ∂volume) +
      (∫⁻ p, ENNReal.ofReal |f (symmMul p u) - f p| ∂volume) := by
  have hm1 : AEMeasurable
      (fun p ↦ ENNReal.ofReal |f (symmMul (symmMul p u) v) - f (symmMul p u)|) volume := by
    have hq := measurePreserving_symmRightMul u
    exact (((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      ((measurePreserving_symmRightMul v).comp hq).quasiMeasurePreserving).sub
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        hq.quasiMeasurePreserving)).norm.aemeasurable).ennreal_ofReal
  have hchg : ∫⁻ p, ENNReal.ofReal |f (symmMul (symmMul p u) v) - f (symmMul p u)| ∂volume =
      ∫⁻ r, ENNReal.ofReal |f (symmMul r v) - f r| ∂volume :=
    (measurePreserving_symmRightMul u).lintegral_comp_emb
      (symmRightMulHomeomorph u).measurableEmbedding
      (fun r ↦ ENNReal.ofReal |f (symmMul r v) - f r|)
  exact (lintegral_mono fun p ↦ by
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← symmMul_assoc]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)).trans_eq
    ((lintegral_add_left' hm1 _).trans (by rw [hchg]))

/-- Global `L¹` right-translation bound in terms of the Carnot--Carathéodory distance:
`∫⁻ p, |f (p · q) - f p| ≤ 24 * d_CC(0, q) * Var_ℍ(f; univ)`. -/
theorem lintegral_abs_comp_symmMul_sub_le {f : ℝ × ℝ × ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (q : ℝ × ℝ × ℝ) :
    ∫⁻ p, ENNReal.ofReal |f (symmMul p q) - f p| ∂volume ≤
      ENNReal.ofReal (24 * ccDist 0 q) * horizVar f univ := by
  let d : ℝ := q.2.2 - q.1 * q.2.1 / 2; let a : ℝ := √|d|; let b : ℝ := if 0 ≤ d then a else -a
  let q1 := (q.1, (0 : ℝ), (0 : ℝ)); let q2 := symmMul q1 (0, q.2.1, 0)
  let q3 := symmMul q2 (a, 0, 0); let q4 := symmMul q3 (0, b, 0); let q5 := symmMul q4 (-a, 0, 0)
  have hfac : symmMul q5 (0, -b, 0) = q := symmMul_commutator_factorization q
  have hb_abs : |b| = a := by by_cases hd : 0 ≤ d <;> simp [b, hd, a]
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have h1 := lintegral_abs_comp_symmMul_step hf q5 (0, -b, 0); rw [hfac] at h1
  have hsum : ∫⁻ p, ENNReal.ofReal |f (symmMul p q) - f p| ∂volume ≤
      ENNReal.ofReal (|q.1| + |q.2.1| + 4 * a) * horizVar f univ := by
    have ha1 := lintegral_abs_comp_symmMul_x_sub_le hf a
    have ha2 := lintegral_abs_comp_symmMul_x_sub_le hf (-a)
    have hb1 := lintegral_abs_comp_symmMul_y_sub_le hf b
    have hb2 := lintegral_abs_comp_symmMul_y_sub_le hf (-b)
    rw [abs_of_nonneg ha_nn] at ha1; rw [abs_neg, abs_of_nonneg ha_nn] at ha2
    rw [hb_abs] at hb1; rw [abs_neg, hb_abs] at hb2
    refine (h1.trans (add_le_add hb2 ((lintegral_abs_comp_symmMul_step hf q4 (-a, 0, 0)).trans
      (add_le_add ha2 ((lintegral_abs_comp_symmMul_step hf q3 (0, b, 0)).trans (add_le_add hb1
        ((lintegral_abs_comp_symmMul_step hf q2 (a, 0, 0)).trans (add_le_add ha1
          ((lintegral_abs_comp_symmMul_step hf q1 (0, q.2.1, 0)).trans (add_le_add
            (lintegral_abs_comp_symmMul_y_sub_le hf q.2.1)
            (lintegral_abs_comp_symmMul_x_sub_le hf q.1))))))))))).trans_eq ?_
    simp_rw [← add_mul]; congr 1
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hreal_le : |q.1| + |q.2.1| + 4 * a ≤ 24 * ccDist 0 q := by
    have hbn_nn : 0 ≤ boxNorm q := boxNorm_nonneg q
    have hx_le : |q.1| ≤ boxNorm q :=
      (Real.abs_le_sqrt (by linarith [sq_nonneg q.2.1])).trans (le_max_left _ _)
    have hy_le : |q.2.1| ≤ boxNorm q :=
      (Real.abs_le_sqrt (by linarith [sq_nonneg q.1])).trans (le_max_left _ _)
    have ha_le : a ≤ boxNorm q := by
      have htri : |d| ≤ |q.2.2| + |q.1 * q.2.1 / 2| := by
        simpa only [d, sub_eq_add_neg, abs_neg] using abs_add_le q.2.2 (-(q.1 * q.2.1 / 2))
      have hz2 : |q.2.2| ≤ boxNorm q ^ 2 / 4 := by
        have hsq : (2 * √|q.2.2|) ^ 2 ≤ boxNorm q ^ 2 :=
          pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _)] at hsq; linarith
      have hxy : |q.1 * q.2.1 / 2| ≤ boxNorm q ^ 2 / 2 := by
        rw [abs_div, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
        have := mul_le_mul hx_le hy_le (abs_nonneg _) hbn_nn; linarith [sq (boxNorm q)]
      exact (Real.sqrt_le_sqrt (by linarith [sq_nonneg (boxNorm q)])).trans_eq (Real.sqrt_sq hbn_nn)
    have h1 : koranyiNormSymm q / 3 ≤ ccDist 0 q := by
      simpa [symmInv_zero, zero_symmMul] using koranyiNormSymm_div_three_le_ccDist 0 q
    linarith [boxNorm_le_koranyiNormSymm q]
  exact hsum.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hreal_le) _)

end RightTranslationBounds

/-! ### 2. Right-Invariant Convolution and `BV_ℍ` Compactness -/

section BVCompactness

/-- Right-invariant Heisenberg group convolution:
`(g *_R ρ)(p) = ∫ q, ρ(q) * g(p · q) dq = ∫ r, ρ(p⁻¹ · r) * g(r) dr`. -/
def rightHeisenbergConv (ρ g : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  ∫ q, ρ q * g (symmMul p q) ∂volume

/-- Unfolding lemma for `rightHeisenbergConv`. -/
lemma rightHeisenbergConv_def (ρ g : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    rightHeisenbergConv ρ g p = ∫ q, ρ q * g (symmMul p q) ∂volume := rfl

/-- Left-translation change-of-variables form
`rightHeisenbergConv ρ g p = ∫ r, ρ (p⁻¹ · r) * g r ∂volume`. -/
lemma rightHeisenbergConv_eq_integral_left (ρ g : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    rightHeisenbergConv ρ g p = ∫ r, ρ (symmMul (symmInv p) r) * g r ∂volume := by
  rw [rightHeisenbergConv_def]; let e := (symmLeftMulHomeomorph p).toMeasurableEquiv
  rw [show (fun q ↦ ρ q * g (symmMul p q)) =
      fun q ↦ (fun r ↦ ρ (symmMul (symmInv p) r) * g r) (e q) by
    ext q; change ρ q * g (symmMul p q) = ρ (symmMul (symmInv p) (symmMul p q)) * g (symmMul p q)
    rw [← symmMul_assoc, symmInv_mul_self, zero_symmMul]]
  exact (measurePreserving_symmLeftMul p : MeasurePreserving e volume volume).integral_comp'
    (fun r ↦ ρ (symmMul (symmInv p) r) * g r)

/-- Global `L¹` approximation rate for right-invariant mollification of a `BV_ℍ` function:
if `ρ ≥ 0`, `∫ ρ = 1`, `tsupport ρ ⊆ ccBall 0 δ`, and `g` is bounded and measurable, then
`∫⁻ p, |rightHeisenbergConv ρ g p - g p| ≤ 24 * δ * Var_ℍ(g; univ)`. -/
theorem lintegral_abs_rightHeisenbergConv_sub_le {ρ g : ℝ × ℝ × ℝ → ℝ} {δ : ℝ}
    (hρcont : Continuous ρ) (hρnn : ∀ q, 0 ≤ ρ q) (hρint : Integrable ρ volume)
    (hρone : ∫ q, ρ q ∂volume = 1) (hρsupp : tsupport ρ ⊆ ccBall 0 δ)
    (hg_meas : AEStronglyMeasurable g volume) {B : ℝ} (hg_bdd : ∀ p, |g p| ≤ B) :
    ∫⁻ p, ENNReal.ofReal |rightHeisenbergConv ρ g p - g p| ∂volume ≤
      ENNReal.ofReal (24 * δ) * horizVar g univ := by
  have hg_loc : LocallyIntegrable g volume := fun x ↦ by
    obtain ⟨s, hsc, hs⟩ := exists_compact_mem_nhds x
    exact ⟨s, hs, (integrableOn_const hsc.measure_lt_top.ne :
        IntegrableOn (fun _ ↦ B) s volume).mono' hg_meas.restrict
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hg_bdd p)⟩
  let g₀ := hg_meas.mk g
  have hg₀_sm : StronglyMeasurable g₀ := hg_meas.stronglyMeasurable_mk
  have hg₀_ae : g =ᵐ[volume] g₀ := hg_meas.ae_eq_mk
  have hpt : ∀ p, ENNReal.ofReal |rightHeisenbergConv ρ g p - g p| ≤
      ∫⁻ q, ENNReal.ofReal (ρ q) * ENNReal.ofReal |g (symmMul p q) - g p| ∂volume := fun p ↦ by
    have hg_comp : AEStronglyMeasurable (fun q ↦ g (symmMul p q)) volume :=
      hg_meas.comp_quasiMeasurePreserving (measurePreserving_symmLeftMul p).quasiMeasurePreserving
    have hi1 : Integrable (fun q ↦ ρ q * g (symmMul p q)) volume := by
      simpa only [mul_comm] using hρint.bdd_mul hg_comp
        (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hg_bdd _)
    have hi2 : Integrable (fun q ↦ ρ q * g p) volume := hρint.mul_const (g p)
    have hdiff : rightHeisenbergConv ρ g p - g p = ∫ q, ρ q * (g (symmMul p q) - g p) ∂volume := by
      have hgp : g p = ∫ q, ρ q * g p ∂volume := by rw [integral_mul_const, hρone, one_mul]
      rw [show rightHeisenbergConv ρ g p - g p = (∫ q, ρ q * g (symmMul p q) ∂volume) -
          (∫ q, ρ q * g p ∂volume) by rw [rightHeisenbergConv_def, ← hgp], ← integral_sub hi1 hi2]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp; ring)
    have hi_abs : Integrable (fun q ↦ ρ q * |g (symmMul p q) - g p|) volume :=
      (hi1.sub hi2).abs.congr (ae_of_all _ fun q ↦ by
        simp only [Pi.sub_apply, ← mul_sub, abs_mul, abs_of_nonneg (hρnn q)])
    have habs : |rightHeisenbergConv ρ g p - g p| ≤
        ∫ q, ρ q * |g (symmMul p q) - g p| ∂volume := by
      rw [hdiff]; exact abs_integral_le_integral_abs.trans_eq (integral_congr_ae
        (ae_of_all _ fun q ↦ by dsimp only; rw [abs_mul, abs_of_nonneg (hρnn q)]))
    rw [← lintegral_congr fun q ↦ ENNReal.ofReal_mul (hρnn q),
      ← ofReal_integral_eq_lintegral_ofReal hi_abs
        (ae_of_all _ fun q ↦ mul_nonneg (hρnn q) (abs_nonneg _))]
    exact ENNReal.ofReal_le_ofReal habs
  have hH_meas : Measurable (Function.uncurry fun p q : ℝ × ℝ × ℝ ↦
      ENNReal.ofReal (ρ q) * ENNReal.ofReal |g₀ (symmMul p q) - g₀ p|) :=
    ((hρcont.comp continuous_snd).measurable.ennreal_ofReal).mul
      ((continuous_abs.measurable.comp ((hg₀_sm.measurable.comp
        continuous_symmMul_prod.measurable).sub
        (hg₀_sm.measurable.comp measurable_fst))).ennreal_ofReal)
  have hae_p : ∀ᵐ p ∂volume,
      (∫⁻ q, ENNReal.ofReal (ρ q) * ENNReal.ofReal |g (symmMul p q) - g p| ∂volume) =
      ∫⁻ q, ENNReal.ofReal (ρ q) * ENNReal.ofReal |g₀ (symmMul p q) - g₀ p| ∂volume := by
    filter_upwards [hg₀_ae] with p hp; refine lintegral_congr_ae ?_
    filter_upwards [(measurePreserving_symmLeftMul p).quasiMeasurePreserving.ae hg₀_ae] with q hq
    change g (symmMul p q) = g₀ (symmMul p q) at hq; rw [hp, hq]
  calc ∫⁻ p, ENNReal.ofReal |rightHeisenbergConv ρ g p - g p| ∂volume
      ≤ ∫⁻ p, ∫⁻ q, ENNReal.ofReal (ρ q) * ENNReal.ofReal |g (symmMul p q) - g p| ∂volume
          ∂volume := lintegral_mono hpt
    _ = ∫⁻ q, ∫⁻ p, ENNReal.ofReal (ρ q) * ENNReal.ofReal |g₀ (symmMul p q) - g₀ p| ∂volume
          ∂volume :=
        (lintegral_congr_ae hae_p).trans (lintegral_lintegral_swap hH_meas.aemeasurable)
    _ ≤ ∫⁻ q, ENNReal.ofReal (ρ q) * (ENNReal.ofReal (24 * δ) * horizVar g univ) ∂volume := by
        refine lintegral_mono fun q ↦ ?_
        have hmq : Measurable (fun p ↦ ENNReal.ofReal |g₀ (symmMul p q) - g₀ p|) :=
          (continuous_abs.measurable.comp ((hg₀_sm.measurable.comp
            (symmRightMulHomeomorph q).continuous.measurable).sub hg₀_sm.measurable)).ennreal_ofReal
        rw [lintegral_const_mul _ hmq]
        by_cases hq : q ∈ tsupport ρ
        · refine mul_le_mul_right ?_ _
          rw [show (∫⁻ p, ENNReal.ofReal |g₀ (symmMul p q) - g₀ p| ∂volume) =
              ∫⁻ p, ENNReal.ofReal |g (symmMul p q) - g p| ∂volume from lintegral_congr_ae (by
            filter_upwards [hg₀_ae,
              (measurePreserving_symmRightMul q).quasiMeasurePreserving.ae hg₀_ae] with p hp1 hp2
            change g (symmMul p q) = g₀ (symmMul p q) at hp2; rw [hp1, hp2])]
          exact (lintegral_abs_comp_symmMul_sub_le hg_loc q).trans (mul_le_mul_left
            (ENNReal.ofReal_le_ofReal (by linarith [(mem_ccBall.mp (hρsupp hq)).le])) _)
        · simp [image_eq_zero_of_notMem_tsupport hq]
    _ = (∫⁻ q, ENNReal.ofReal (ρ q) ∂volume) * (ENNReal.ofReal (24 * δ) * horizVar g univ) :=
        lintegral_mul_const _ hρcont.measurable.ennreal_ofReal
    _ = ENNReal.ofReal (24 * δ) * horizVar g univ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hρint (ae_of_all _ hρnn), hρone,
          ENNReal.ofReal_one, one_mul]

private lemma exists_stdMollifier_tsupport_ccBall {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, tsupport (stdMollifier k) ⊆ ccBall 0 δ := by
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp (isOpen_ccBall 0 δ) 0 (by simp [hδ])
  obtain ⟨k, hk⟩ := eventually_atTop.mp (tendsto_two_div_add_two.eventually (gt_mem_nhds hrpos))
  exact ⟨k, (stdMollifier_tsupport_ball k).trans
    ((Metric.ball_subset_ball (hk k le_rfl).le).trans hrsub)⟩

private lemma rightHeisenbergConv_indicator_bdd_and_equicont (k : ℕ)
    (E : ℕ → Set (ℝ × ℝ × ℝ)) (hE : ∀ n, NullMeasurableSet (E n) volume)
    (K : Set (ℝ × ℝ × ℝ)) (hK : IsCompact K) :
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∃ F : ℕ → K →ᵇ ℝ,
      (∀ n (x : K), F n x = rightHeisenbergConv (stdMollifier k)
        ((E n).indicator (fun _ ↦ (1 : ℝ))) x.1) ∧
      IsCompact (closure (range F)) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK; let ρ := stdMollifier k
  have hρcont : Continuous ρ := ((stdBump k).contDiff_normed (n := (1 : ℕ))).continuous
  have hρnn : ∀ q, 0 ≤ ρ q := (stdBump k).nonneg_normed
  have hρint : Integrable ρ volume := (stdBump k).integrable_normed
  let S := (fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ symmMul pq.1 pq.2) '' (K ×ˢ tsupport ρ)
  have hS : IsCompact S :=
    (hK.prod (stdBump k).hasCompactSupport_normed.isCompact).image continuous_symmMul_prod
  have huc : UniformContinuousOn
      (fun pr : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ ρ (symmMul (symmInv pr.1) pr.2)) (K ×ˢ S) :=
    (hK.prod hS).uniformContinuousOn_of_continuous
      (hρcont.comp continuous_symmInvMul_prod).continuousOn
  have hmod : ∀ ε : ℝ, 0 < ε → ∃ η > 0, ∀ n (x y : K), dist x y < η →
      |rightHeisenbergConv ρ ((E n).indicator (fun _ ↦ (1 : ℝ))) x.1 -
       rightHeisenbergConv ρ ((E n).indicator (fun _ ↦ (1 : ℝ))) y.1| < ε := fun ε hε ↦ by
    let cS : ℝ := (volume S).toReal + 1
    obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / cS) (by positivity)
    refine ⟨η, hηpos, fun n x y hxy ↦ ?_⟩
    let χ : ℝ × ℝ × ℝ → ℝ := (E n).indicator (fun _ ↦ (1 : ℝ))
    have hχ_bdd : ∀ r, |χ r| ≤ 1 := fun r ↦ by by_cases hr : r ∈ E n <;> simp [χ, hr]
    have hcont_diff : ContinuousOn
        (fun r ↦ |ρ (symmMul (symmInv x.1) r) - ρ (symmMul (symmInv y.1) r)|) S :=
      (((hρcont.comp (symmLeftMulHomeomorph (symmInv x.1)).continuous).sub
        (hρcont.comp (symmLeftMulHomeomorph (symmInv y.1)).continuous)).abs).continuousOn
    have hint_pt : ∀ z : K, IntegrableOn (fun r ↦ ρ (symmMul (symmInv z.1) r) * χ r) S volume :=
      fun z ↦ (((hρcont.comp (symmLeftMulHomeomorph (symmInv z.1)).continuous
          : Continuous (fun r ↦ ρ (symmMul (symmInv z.1) r))).continuousOn.integrableOn_compact
        hS).bdd_mul (aestronglyMeasurable_const.indicator₀ (hE n)).restrict
        (ae_of_all _ fun r ↦ by rw [Real.norm_eq_abs]; exact hχ_bdd r)).congr
        (ae_of_all _ fun _ ↦ mul_comm _ _)
    have hEq_S : ∀ z : K, rightHeisenbergConv ρ χ z.1 =
        ∫ r in S, ρ (symmMul (symmInv z.1) r) * χ r ∂volume := fun z ↦ by
      rw [rightHeisenbergConv_eq_integral_left, ← integral_indicator hS.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      by_cases hr : r ∈ S
      · simp [hr]
      · have hnot : symmMul (symmInv z.1) r ∉ tsupport ρ := fun hm ↦ hr
          ⟨(z.1, symmMul (symmInv z.1) r), ⟨z.2, hm⟩, by
            dsimp; rw [← symmMul_assoc, symmMul_inv_self, zero_symmMul]⟩
        simp [hr, image_eq_zero_of_notMem_tsupport hnot]
    have hdiff_le : |rightHeisenbergConv ρ χ x.1 - rightHeisenbergConv ρ χ y.1| ≤
        ∫ r in S, |ρ (symmMul (symmInv x.1) r) - ρ (symmMul (symmInv y.1) r)| ∂volume := by
      rw [hEq_S x, hEq_S y, ← integral_sub (hint_pt x) (hint_pt y)]
      exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ abs_nonneg _) (hcont_diff.integrableOn_compact hS)
        (ae_of_all _ fun r ↦ by
          dsimp only; rw [← sub_mul, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hχ_bdd r)))
    have hint_le : ∫ r in S, |ρ (symmMul (symmInv x.1) r) - ρ (symmMul (symmInv y.1) r)| ∂volume ≤
        (volume S).toReal * (ε / cS) :=
      (setIntegral_mono_on (hcont_diff.integrableOn_compact hS)
        (integrableOn_const hS.measure_lt_top.ne : IntegrableOn (fun _ ↦ ε / cS) S volume)
        hS.measurableSet fun r hr ↦ by
          have hdist : dist (x.1, r) (y.1, r) < η := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact Subtype.dist_eq x y ▸ hxy
          exact (Real.dist_eq _ _ ▸ hη (x.1, r) ⟨x.2, hr⟩ (y.1, r) ⟨y.2, hr⟩ hdist).le).trans_eq
        (by rw [setIntegral_const, smul_eq_mul]; rfl)
    have hstrict : (volume S).toReal * (ε / cS) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < cS)]
      nlinarith [show (volume S).toReal < cS by dsimp [cS]; linarith]
    linarith
  let F : ℕ → K →ᵇ ℝ := fun n ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun x ↦ rightHeisenbergConv ρ ((E n).indicator (fun _ ↦ (1 : ℝ))) x.1, by
      rw [Metric.continuous_iff]; intro x ε hε; obtain ⟨η, hηpos, hη⟩ := hmod ε hε
      exact ⟨η, hηpos, fun y hy ↦ by rw [Real.dist_eq]; exact hη n y x hy⟩⟩
  refine ⟨F, fun _ _ ↦ rfl,
    BoundedContinuousFunction.arzela_ascoli (Icc (0 : ℝ) 1) isCompact_Icc (range F) ?_ ?_⟩
  · rintro _ x ⟨n, rfl⟩
    let χ : ℝ × ℝ × ℝ → ℝ := (E n).indicator (fun _ ↦ (1 : ℝ))
    have hχ01 : ∀ r, χ r ∈ Icc (0 : ℝ) 1 := fun r ↦ by by_cases hr : r ∈ E n <;> simp [χ, hr]
    have hχ_meas : AEStronglyMeasurable (fun q ↦ χ (symmMul x.1 q)) volume :=
      (aestronglyMeasurable_const.indicator₀ (hE n)).comp_quasiMeasurePreserving
        (measurePreserving_symmLeftMul x.1).quasiMeasurePreserving
    have hi : Integrable (fun q ↦ ρ q * χ (symmMul x.1 q)) volume :=
      (hρint.bdd_mul hχ_meas (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 _).1]; exact (hχ01 _).2)).congr
        (ae_of_all _ fun _ ↦ mul_comm _ _)
    exact ⟨integral_nonneg fun q ↦ mul_nonneg (hρnn q) (hχ01 _).1,
      (integral_mono hi hρint fun q ↦ mul_le_of_le_one_right (hρnn q) (hχ01 _).2).trans_eq
        (stdBump k).integral_normed⟩
  · intro x; rw [Metric.equicontinuousAt_iff]; intro ε hε; obtain ⟨η, hηpos, hη⟩ := hmod ε hε
    exact ⟨η, hηpos, fun y hy ⟨_, n, rfl⟩ ↦ by rw [Real.dist_eq, abs_sub_comm]; exact hη n y x hy⟩

private lemma exists_subseq_l1_cauchy_step {E : ℕ → Set (ℝ × ℝ × ℝ)} {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hE : ∀ n, NullMeasurableSet (E n) volume) (hP : ∀ n, horizPerim (E n) univ ≤ M)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i j,
      volume ((E (ψ i) ∆ E (ψ j)) ∩ K) ≤ ENNReal.ofReal ε := by
  let Mr : ℝ := M.toReal + 1; have hMr_pos : 0 < Mr := by positivity
  let δ : ℝ := ε / (96 * Mr); have hδ_pos : 0 < δ := by positivity
  obtain ⟨k, hk⟩ := exists_stdMollifier_tsupport_ccBall hδ_pos
  obtain ⟨F, hF_eq, hF_comp⟩ := rightHeisenbergConv_indicator_bdd_and_equicont k E hE K hK
  obtain ⟨g, -, ψ₀, hψ₀_mono, hψ₀_tend⟩ := hF_comp.tendsto_subseq (fun n ↦ subset_closure ⟨n, rfl⟩)
  let cK : ℝ := (volume K).toReal + 1
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hψ₀_tend.cauchySeq (ε / (2 * cK)) (by positivity)
  let ψ : ℕ → ℕ := fun i ↦ ψ₀ (N + i)
  refine ⟨ψ, fun i j hij ↦ hψ₀_mono (Nat.add_lt_add_left hij N), fun i j ↦ ?_⟩
  let χ : ℕ → ℝ × ℝ × ℝ → ℝ := fun n ↦ (E n).indicator (fun _ ↦ (1 : ℝ)); let ρ := stdMollifier k
  have happrox : ∀ n, ∫⁻ p in K, ENNReal.ofReal |rightHeisenbergConv ρ (χ n) p - χ n p| ∂volume ≤
      ENNReal.ofReal (ε / 4) := fun n ↦ by
    have hbdd : ∀ p, |χ n p| ≤ 1 := fun p ↦ by by_cases hp : p ∈ E n <;> simp [χ, hp]
    refine ((setLIntegral_le_lintegral K _).trans (lintegral_abs_rightHeisenbergConv_sub_le
      ((stdBump k).contDiff_normed (n := (1 : ℕ))).continuous (stdBump k).nonneg_normed
      (stdBump k).integrable_normed (stdBump k).integral_normed hk
      (aestronglyMeasurable_const.indicator₀ (hE n)) hbdd)).trans
      ((mul_le_mul_right ((hP n).trans_eq (ENNReal.ofReal_toReal hM).symm) _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
    have hcalc : 24 * δ * Mr = ε / 4 := by dsimp [δ]; field_simp [hMr_pos.ne']; ring
    nlinarith [show M.toReal ≤ Mr by dsimp [Mr]; linarith, show (0 : ℝ) ≤ 24 * δ by positivity]
  have hmid : ∫⁻ p in K, ENNReal.ofReal
      |rightHeisenbergConv ρ (χ (ψ i)) p - rightHeisenbergConv ρ (χ (ψ j)) p| ∂volume ≤
      ENNReal.ofReal (ε / 2) := by
    have hdist_F : dist (F (ψ i)) (F (ψ j)) < ε / (2 * cK) :=
      hN (N + i) (Nat.le_add_right N i) (N + j) (Nat.le_add_right N j)
    refine ((setLIntegral_mono_ae' hK.measurableSet (ae_of_all _ fun p hp ↦
      ENNReal.ofReal_le_ofReal (by
        have h1 := BoundedContinuousFunction.dist_coe_le_dist (⟨p, hp⟩ : K)
          (f := F (ψ i)) (g := F (ψ j))
        rw [Real.dist_eq, hF_eq, hF_eq] at h1; exact h1.trans hdist_F.le))).trans_eq
      (setLIntegral_const K _)).trans ?_
    rw [← ENNReal.ofReal_toReal hK.measure_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (volume K).toReal ≤ cK by dsimp [cK]; linarith]
  have hsymm_eq : volume ((E (ψ i) ∆ E (ψ j)) ∩ K) =
      ∫⁻ p in K, ENNReal.ofReal |χ (ψ i) p - χ (ψ j) p| ∂volume := by
    have hnm : NullMeasurableSet (E (ψ i) ∆ E (ψ j)) (volume.restrict K) :=
      ((hE (ψ i)).symmDiff (hE (ψ j))).mono_ac Measure.restrict_le_self.absolutelyContinuous
    rw [show (fun p ↦ ENNReal.ofReal |χ (ψ i) p - χ (ψ j) p|) =
      (E (ψ i) ∆ E (ψ j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) by
        ext p; by_cases h1 : p ∈ E (ψ i) <;> by_cases h2 : p ∈ E (ψ j) <;>
          simp [χ, Set.mem_symmDiff, h1, h2],
      lintegral_indicator₀ hnm, setLIntegral_const, Measure.restrict_apply₀ hnm, one_mul]
  have hcont_conv : ∀ n, ContinuousOn (fun p ↦ rightHeisenbergConv ρ (χ n) p) K := fun n ↦
    continuousOn_iff_continuous_domRestrict.mpr ((F n).continuous.congr fun x ↦ hF_eq n x)
  have hm2 : AEMeasurable (fun p ↦ ENNReal.ofReal
      |rightHeisenbergConv ρ (χ (ψ i)) p - rightHeisenbergConv ρ (χ (ψ j)) p|)
      (volume.restrict K) := ((((hcont_conv (ψ i)).sub (hcont_conv (ψ j))).abs).aestronglyMeasurable
    hK.measurableSet).aemeasurable.ennreal_ofReal
  have hm3 : AEMeasurable (fun p ↦ ENNReal.ofReal |rightHeisenbergConv ρ (χ (ψ j)) p - χ (ψ j) p|)
      (volume.restrict K) := ((((hcont_conv (ψ j)).aestronglyMeasurable hK.measurableSet).sub
    (aestronglyMeasurable_const.indicator₀ (hE (ψ j))).restrict).norm.aemeasurable).ennreal_ofReal
  rw [hsymm_eq]
  refine ((lintegral_mono fun _ ↦ ofReal_abs_sub_le_three _ _ _ _).trans_eq
    (by rw [lintegral_add_right' _ hm3, lintegral_add_right' _ hm2])).trans
    ((add_le_add (add_le_add (happrox (ψ i)) hmid) (happrox (ψ j))).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private lemma exists_diag_subseq_l1_geom {E : ℕ → Set (ℝ × ℝ × ℝ)} {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hE : ∀ n, NullMeasurableSet (E n) volume) (hP : ∀ n, horizPerim (E n) univ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m i j, m ≤ i → m ≤ j →
      volume ((E (φ i) ∆ E (φ j)) ∩ Metric.closedBall (0 : ℝ × ℝ × ℝ) (m + 1 : ℝ)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ))) := by
  have hstep : ∀ (m : ℕ) (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ i j,
        volume ((E (σ (τ i)) ∆ E (σ (τ j))) ∩ Metric.closedBall (0 : ℝ × ℝ × ℝ) (m + 1 : ℝ)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ))) := fun m σ _ ↦
    exists_subseq_l1_cauchy_step (E := fun n ↦ E (σ n)) hM
      (fun n ↦ hE (σ n)) (fun n ↦ hP (σ n)) (isCompact_closedBall 0 _) (by positivity)
  let SType (m : ℕ) := {σ : ℕ → ℕ // StrictMono σ ∧ ∀ k ≤ m, ∀ i j,
    volume ((E (σ i) ∆ E (σ j)) ∩ Metric.closedBall (0 : ℝ × ℝ × ℝ) (k + 1 : ℝ)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ)))}
  let stepFn (m : ℕ) (prev : SType m) : SType (m + 1) :=
    let hnext := hstep (m + 1) prev.1 prev.2.1
    ⟨prev.1 ∘ hnext.choose, prev.2.1.comp hnext.choose_spec.1, fun k hk i j ↦ by
      rcases Nat.of_le_succ hk with hkm | rfl
      · exact prev.2.2 k hkm (hnext.choose i) (hnext.choose j)
      · exact hnext.choose_spec.2 i j⟩
  let base0 : SType 0 :=
    let h0 := hstep 0 id strictMono_id
    ⟨h0.choose, h0.choose_spec.1, fun k hk i j ↦ Nat.le_zero.mp hk ▸ h0.choose_spec.2 i j⟩
  let build : (m : ℕ) → SType m := Nat.rec base0 stepFn
  have hsub_range : ∀ m n, m ≤ n → ∃ α : ℕ → ℕ, StrictMono α ∧ (build n).1 = (build m).1 ∘ α := by
    intro m n hmn; induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step k _ ih =>
      obtain ⟨α, hα, heq⟩ := ih
      refine ⟨α ∘ (hstep (k + 1) (build k).1 (build k).2.1).choose,
        hα.comp (hstep (k + 1) (build k).1 (build k).2.1).choose_spec.1, ?_⟩
      change (build k).1 ∘ (hstep (k + 1) (build k).1 (build k).2.1).choose = _
      exact funext fun _ ↦ congrFun heq _
  let φ : ℕ → ℕ := fun n ↦ (build n).1 n
  refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦ ?_, fun m i j hmi hmj ↦ ?_⟩
  · obtain ⟨α, hα, heq⟩ := hsub_range n (n + 1) (Nat.le_succ n); dsimp only [φ]; rw [heq]
    exact (build n).2.1 (lt_of_lt_of_le (Nat.lt_succ_self n) (hα.id_le (n + 1)))
  · obtain ⟨αi, -, heqi⟩ := hsub_range m i hmi; obtain ⟨αj, -, heqj⟩ := hsub_range m j hmj
    have hi : φ i = (build m).1 (αi i) := by dsimp only [φ]; rw [heqi]; rfl
    have hj : φ j = (build m).1 (αj j) := by dsimp only [φ]; rw [heqj]; rfl
    rw [hi, hj]; exact (build m).2.2 m le_rfl (αi i) (αj j)

/-- **Strong compactness in `BV_ℍ` (local form)**: every sequence of measurable sets `E n` with
uniformly bounded horizontal perimeter `P_ℍ(E n; univ) ≤ M < ⊤` admits a strictly increasing
subsequence `E (φ n)` converging locally in `L¹` and pointwise almost everywhere to a measurable
set `E_∞` with `P_ℍ(E_∞; univ) ≤ M`. -/
theorem exists_subseq_tendsto_of_horizPerim_le {E : ℕ → Set (ℝ × ℝ × ℝ)} {M : ℝ≥0∞}
    (hM : M < ⊤) (hE : ∀ n, MeasurableSet (E n)) (hP : ∀ n, horizPerim (E n) univ ≤ M) :
    ∃ (φ : ℕ → ℕ) (E_inf : Set (ℝ × ℝ × ℝ)),
      StrictMono φ ∧ MeasurableSet E_inf ∧ horizPerim E_inf univ ≤ M ∧
      (∀ K : Set (ℝ × ℝ × ℝ), Bornology.IsBounded K →
        Tendsto (fun n ↦ volume ((E (φ n) ∆ E_inf) ∩ K)) atTop (𝓝 0)) ∧
      (∀ᵐ p ∂volume, Tendsto (fun n ↦ (E (φ n)).indicator (fun _ ↦ (1 : ℝ)) p) atTop
        (𝓝 (E_inf.indicator (fun _ ↦ (1 : ℝ)) p))) := by
  obtain ⟨φ, hφ_mono, hgeom⟩ :=
    exists_diag_subseq_l1_geom hM.ne (fun n ↦ (hE n).nullMeasurableSet) hP
  let E_inf : Set (ℝ × ℝ × ℝ) := ⋃ N : ℕ, ⋂ n ≥ N, E (φ n)
  have hEinf_meas : MeasurableSet E_inf := MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ hE (φ n)
  have hae_ball : ∀ m : ℕ, ∀ᵐ p ∂volume,
      p ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) (m + 1 : ℝ) →
        ∃ N, ∀ n ≥ N, (p ∈ E (φ n) ↔ p ∈ E_inf) := fun m ↦ by
    let B := Metric.closedBall (0 : ℝ × ℝ × ℝ) (m + 1 : ℝ)
    let A : ℕ → Set (ℝ × ℝ × ℝ) := fun k ↦ (E (φ (m + k)) ∆ E (φ (m + k + 1))) ∩ B
    have hsum_ne_top : (∑' k : ℕ, volume (A k)) ≠ ⊤ := by
      have hle_geom : ∀ k : ℕ, volume (A k) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k ↦ by
        refine ((measure_mono (inter_subset_inter_right _ (Metric.closedBall_subset_closedBall
          (by push_cast; linarith) : B ⊆ Metric.closedBall 0 ((m + k : ℕ) + 1 : ℝ)))).trans
          (hgeom (m + k) (m + k) (m + k + 1) le_rfl (Nat.le_succ _))).trans
          (ENNReal.ofReal_le_ofReal ?_)
        rw [zpow_neg, zpow_natCast, one_div, inv_pow, pow_add,
          inv_le_inv₀ (by positivity) (by positivity)]
        nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := m), pow_pos (zero_lt_two' ℝ) k]
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle_geom)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geometric_of_lt_one (by positivity) (by norm_num))]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum_ne_top] with p hp hpB
    obtain ⟨K, hK⟩ := eventually_atTop.mp hp
    have hconst : ∀ n, m + K ≤ n → (p ∈ E (φ n) ↔ p ∈ E (φ (m + K))) := fun n hn ↦ by
      refine Nat.le_induction Iff.rfl (fun k hmk ih ↦ ?_) n hn
      have hnotSymm : p ∉ E (φ k) ∆ E (φ (k + 1)) := fun hmem ↦
        hK (k - m) (by omega) ⟨by rwa [show m + (k - m) = k by omega], hpB⟩
      simp only [Set.mem_symmDiff, not_or, not_and, not_not] at hnotSymm
      exact ⟨fun h ↦ ih.mp (hnotSymm.2 h), fun h ↦ hnotSymm.1 (ih.mpr h)⟩
    refine ⟨m + K, fun n hn ↦ ?_⟩; rw [hconst n hn]
    refine ⟨fun hmem ↦ mem_iUnion.mpr ⟨m + K,
        mem_iInter.mpr fun j ↦ mem_iInter.mpr fun hj ↦ (hconst j hj).mpr hmem⟩, fun hmem ↦ ?_⟩
    obtain ⟨N', hN'⟩ := mem_iUnion.mp hmem
    exact (hconst (max N' (m + K)) (le_max_right _ _)).mp
      (mem_iInter.mp (mem_iInter.mp hN' (max N' (m + K))) (le_max_left _ _))
  have hae_all : ∀ᵐ p ∂volume, ∃ N, ∀ n ≥ N, (p ∈ E (φ n) ↔ p ∈ E_inf) := by
    filter_upwards [ae_all_iff.mpr hae_ball] with p hp
    obtain ⟨m, hm⟩ := exists_nat_ge (dist p 0); exact hp m (Metric.mem_closedBall.mpr (by linarith))
  have hae_ind : ∀ᵐ p ∂volume, Tendsto (fun n ↦ (E (φ n)).indicator (fun _ ↦ (1 : ℝ)) p) atTop
      (𝓝 (E_inf.indicator (fun _ ↦ (1 : ℝ)) p)) := by
    filter_upwards [hae_all] with p ⟨N, hN⟩; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    by_cases hp : p ∈ E_inf <;> simp [hp, (hN n hn).mpr, mt (hN n hn).mp]
  have hball_tend : ∀ m : ℕ, Tendsto
      (fun n ↦ volume ((E (φ n) ∆ E_inf) ∩ Metric.closedBall (0 : ℝ × ℝ × ℝ) (m + 1 : ℝ)))
      atTop (𝓝 0) := fun m ↦ by
    let B := Metric.closedBall (0 : ℝ × ℝ × ℝ) (m + 1 : ℝ)
    let F : ℕ → ℝ × ℝ × ℝ → ℝ≥0∞ :=
      fun n ↦ ((E (φ n) ∆ E_inf) ∩ B).indicator (fun _ ↦ (1 : ℝ≥0∞))
    have hF_int : ∀ n, volume ((E (φ n) ∆ E_inf) ∩ B) = ∫⁻ p, F n p ∂volume := fun n ↦ by
      rw [lintegral_indicator (((hE (φ n)).symmDiff hEinf_meas).inter measurableSet_closedBall),
        setLIntegral_const, one_mul]
    have hbound_int : ∫⁻ p, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂volume ≠ ⊤ := by
      rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const, one_mul]
      exact (isCompact_closedBall (0 : ℝ × ℝ × ℝ) _).measure_lt_top.ne
    have hlim : Tendsto (fun n ↦ ∫⁻ p, F n p ∂volume) atTop
        (𝓝 (∫⁻ _ : ℝ × ℝ × ℝ, 0 ∂volume)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun p ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p)
        (fun n ↦ measurable_const.indicator
          (((hE (φ n)).symmDiff hEinf_meas).inter measurableSet_closedBall))
        (fun n ↦ ae_of_all _ fun p ↦ indicator_le_indicator_of_subset inter_subset_right
          (fun _ ↦ bot_le) p) hbound_int ?_
      filter_upwards [hae_all] with p ⟨N, hN⟩; refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnot : p ∉ E (φ n) ∆ E_inf := by
        simp only [Set.mem_symmDiff, not_or, not_and, not_not]; exact ⟨(hN n hn).mp, (hN n hn).mpr⟩
      exact (indicator_of_notMem (s := (E (φ n) ∆ E_inf) ∩ B) (fun h ↦ hnot h.1) _).symm
    rw [lintegral_zero] at hlim; exact hlim.congr fun n ↦ (hF_int n).symm
  have hloc : ∀ K : Set (ℝ × ℝ × ℝ), Bornology.IsBounded K →
      Tendsto (fun n ↦ volume ((E (φ n) ∆ E_inf) ∩ K)) atTop (𝓝 0) := fun K hK ↦ by
    obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : ℝ × ℝ × ℝ); obtain ⟨m, hm⟩ := exists_nat_ge R
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hball_tend m)
      (fun _ ↦ bot_le) fun n ↦ measure_mono (inter_subset_inter_right _
        (hR.trans (Metric.closedBall_subset_closedBall (by linarith))))
  have hP_inf : horizPerim E_inf univ ≤ M :=
    (horizPerim_le_liminf (Ω := univ) (E := fun n ↦ E (φ n)) (F := E_inf)
      (fun n ↦ (hE (φ n)).nullMeasurableSet) hEinf_meas.nullMeasurableSet
      (fun K hKc _ ↦ hloc K hKc.isBounded)).trans
      ((liminf_le_liminf (Eventually.of_forall fun n ↦ hP (φ n))).trans_eq (liminf_const M))
  exact ⟨φ, E_inf, hφ_mono, hEinf_meas, hP_inf, hloc, hae_ind⟩

/-- **Strong compactness in `BV_ℍ` (global form for uniformly bounded sets)**: if `Ω` is bounded,
`E n ⊆ Ω`, and `P_ℍ(E n; univ) ≤ M < ⊤` for all `n`, then a subsequence converges globally in `L¹`
(and pointwise a.e.) to a measurable set `E_∞ ⊆ closure Ω` with `P_ℍ(E_∞; univ) ≤ M`. -/
theorem exists_subseq_tendsto_global_of_horizPerim_le {E : ℕ → Set (ℝ × ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ × ℝ)} {M : ℝ≥0∞}
    (hM : M < ⊤) (hΩ : Bornology.IsBounded Ω) (hE : ∀ n, MeasurableSet (E n))
    (hsub : ∀ n, E n ⊆ Ω) (hP : ∀ n, horizPerim (E n) univ ≤ M) :
    ∃ (φ : ℕ → ℕ) (E_inf : Set (ℝ × ℝ × ℝ)),
      StrictMono φ ∧ MeasurableSet E_inf ∧ E_inf ⊆ closure Ω ∧ horizPerim E_inf univ ≤ M ∧
      Tendsto (fun n ↦ volume (E (φ n) ∆ E_inf)) atTop (𝓝 0) ∧
      (∀ᵐ p ∂volume, Tendsto (fun n ↦ (E (φ n)).indicator (fun _ ↦ (1 : ℝ)) p) atTop
        (𝓝 (E_inf.indicator (fun _ ↦ (1 : ℝ)) p))) := by
  obtain ⟨φ, E₀, hφ_mono, hE₀_meas, hP₀, hloc, hae⟩ :=
    exists_subseq_tendsto_of_horizPerim_le hM hE hP
  let E_inf : Set (ℝ × ℝ × ℝ) := E₀ ∩ closure Ω
  have hsymm_eq : volume (E₀ ∆ E_inf) = 0 := by
    have hsub_null : ∀ᵐ p ∂volume, p ∉ E₀ \ closure Ω := by
      filter_upwards [hae] with p hp hpdiff
      have hzero : ∀ n, (E (φ n)).indicator (fun _ ↦ (1 : ℝ)) p = 0 := fun n ↦
        indicator_of_notMem (fun hmem ↦ hpdiff.2 (subset_closure (hsub (φ n) hmem))) _
      have hone : E₀.indicator (fun _ ↦ (1 : ℝ)) p = 1 := indicator_of_mem hpdiff.1 _
      simp only [hzero, hone] at hp; exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hp)
    rw [show E₀ ∆ E_inf = E₀ \ closure Ω by
      ext p; simp only [E_inf, Set.mem_symmDiff, Set.mem_sdiff, mem_inter_iff]; tauto]
    rwa [ae_iff, show {p | ¬ p ∉ E₀ \ closure Ω} = E₀ \ closure Ω by ext; simp] at hsub_null
  have hP_inf : horizPerim E_inf univ ≤ M := by
    rwa [← horizPerim_congr_ae (E := E₀) (F := E_inf) MeasurableSet.univ
      (by simpa [inter_univ] using hsymm_eq)]
  have hglob : Tendsto (fun n ↦ volume (E (φ n) ∆ E_inf)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hloc (closure Ω) hΩ.closure) (fun _ ↦ bot_le) fun n ↦ ?_
    have hsub_s : E (φ n) ∆ E_inf ⊆ ((E (φ n) ∆ E₀) ∩ closure Ω) ∪ (E₀ ∆ E_inf) := fun p hp ↦ by
      have hcl : p ∈ closure Ω :=
        hp.elim (fun h1 ↦ subset_closure (hsub (φ n) h1.1)) fun h2 ↦ h2.1.2
      by_cases h1 : p ∈ E₀ ∆ E_inf
      · exact Or.inr h1
      · left; refine ⟨?_, hcl⟩
        simp only [Set.mem_symmDiff, not_or, not_and, not_not] at h1
        exact hp.elim (fun h ↦ Or.inl ⟨h.1, mt h1.1 h.2⟩) (fun h ↦ Or.inr ⟨h1.2 h.1, h.2⟩)
    exact ((measure_mono hsub_s).trans (measure_union_le _ _)).trans_eq (by rw [hsymm_eq, add_zero])
  have hae_inf : ∀ᵐ p ∂volume, Tendsto (fun n ↦ (E (φ n)).indicator (fun _ ↦ (1 : ℝ)) p) atTop
      (𝓝 (E_inf.indicator (fun _ ↦ (1 : ℝ)) p)) := by
    have hnot : ∀ᵐ p ∂volume, p ∉ E₀ ∆ E_inf := by
      rw [ae_iff, show {p | ¬ p ∉ E₀ ∆ E_inf} = E₀ ∆ E_inf by ext; simp]; exact hsymm_eq
    filter_upwards [hae, hnot] with p hp hnp
    simp only [Set.mem_symmDiff, not_or, not_and, not_not] at hnp
    rwa [show E_inf.indicator (fun _ ↦ (1 : ℝ)) p = E₀.indicator (fun _ ↦ (1 : ℝ)) p by
      by_cases h0 : p ∈ E₀ <;> simp [h0, hnp.1, mt hnp.2]]
  exact ⟨φ, E_inf, hφ_mono, hE₀_meas.inter isClosed_closure.measurableSet, inter_subset_right,
    hP_inf, hglob, hae_inf⟩

end BVCompactness

/-! ### 3. Carnot--Carathéodory Ball Slicing Inequalities -/

section CCBallSlicing

private lemma isClosed_ccClosedBall (p : ℝ × ℝ × ℝ) (r : ℝ) : IsClosed (ccClosedBall p r) := by
  rw [show ccClosedBall p r = WithCCMetric.homeomorphProd.symm ⁻¹' Metric.closedBall (toCC p) r by
    ext q; simp [Metric.mem_closedBall, ccDist_comm]]
  exact Metric.isClosed_closedBall.preimage WithCCMetric.homeomorphProd.symm.continuous

/-- Closure of an open Carnot--Carathéodory ball of positive radius equals the closed
Carnot--Carathéodory ball: `closure (ccBall p r) = ccClosedBall p r` for `0 < r`. -/
theorem closure_ccBall (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    closure (ccBall p r) = ccClosedBall p r := by
  refine subset_antisymm
    (closure_minimal (fun _ h ↦ le_of_lt (mem_ccBall.mp h)) (isClosed_ccClosedBall p r)) ?_
  intro q hq
  rcases lt_or_eq_of_le (mem_ccClosedBall.mp hq) with hlt | heq
  · exact subset_closure hlt
  · have hmem : toCC q ∈ closure (ofCC ⁻¹' ccBall p r) := by
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (toCC p) (toCC q)
      let t : ℝ := max 0 (1 - ε / (2 * r))
      have ht0 : 0 ≤ t := le_max_left _ _
      have ht1 : t < 1 := max_lt one_pos (sub_lt_self 1 (by positivity))
      refine ⟨γ t, ?_, ?_⟩
      · change ccDist p (ofCC (γ t)) < r
        calc ccDist p (ofCC (γ t)) = dist (γ 0) (γ t) := by rw [hγ.source]; rfl
          _ = |0 - t| * dist (toCC p) (toCC q) :=
              hγ.dist_eq 0 (left_mem_Icc.mpr zero_le_one) t ⟨ht0, ht1.le⟩
          _ = t * r := by rw [zero_sub, abs_neg, abs_of_nonneg ht0, dist_toCC, heq]
          _ < r := by nlinarith
      · calc dist (toCC q) (γ t) = dist (γ 1) (γ t) := by rw [hγ.target]
          _ = |1 - t| * dist (toCC p) (toCC q) :=
              hγ.dist_eq 1 (right_mem_Icc.mpr zero_le_one) t ⟨ht0, ht1.le⟩
          _ = (1 - t) * r := by rw [abs_of_nonneg (sub_nonneg.mpr ht1.le), dist_toCC, heq]
          _ ≤ (ε / (2 * r)) * r := mul_le_mul_of_nonneg_right
              (by linarith [le_max_right (0 : ℝ) (1 - ε / (2 * r))]) hr.le
          _ < ε := by
              rw [show ε / (2 * r) * r = ε / 2 by field_simp [hr.ne']]; exact half_lt_self hε
    change toCC q ∈ WithCCMetric.homeomorphProd ⁻¹' closure (ccBall p r)
    rwa [WithCCMetric.homeomorphProd.preimage_closure (ccBall p r)]

private lemma ccDist_symmMul_horiz_le (p : ℝ × ℝ × ℝ) (t θ : ℝ) :
    ccDist p (symmMul p (t * Real.cos θ, t * Real.sin θ, 0)) ≤ |t| := by
  have h1 : ccDist p (symmMul p (t * Real.cos θ, t * Real.sin θ, 0)) =
      ccDist 0 (t * Real.cos θ, t * Real.sin θ, 0) := by
    simpa [symmMul_zero] using ccDist_symmMul_left p 0 (t * Real.cos θ, t * Real.sin θ, 0)
  rw [h1, ← show symmRot θ (t, 0, 0) = (t * Real.cos θ, t * Real.sin θ, 0) by
    ext <;> simp [symmRot_def] <;> ring, ← symmRot_apply_zero θ, ccDist_symmRot]
  simpa [zero_symmMul] using ccDist_symmMul_x_le 0 t

private lemma hasDerivAt_comp_symmMul_horiz (p : ℝ × ℝ × ℝ) (θ : ℝ) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t : ℝ ↦ f (symmMul p (t * Real.cos θ, t * Real.sin θ, 0)))
      (Real.cos θ * derivX f p + Real.sin θ * derivY f p) 0 := by
  have hlin : ∀ a b : ℝ, HasDerivAt (fun t : ℝ ↦ a + b * t) b 0 := fun a b ↦ by
    simpa using (hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id 0).const_mul b)
  have hcurve : HasDerivAt (fun t : ℝ ↦ symmMul p (t * Real.cos θ, t * Real.sin θ, 0))
      (Real.cos θ • vecX p + Real.sin θ • vecY p) 0 := by
    rw [show (fun t : ℝ ↦ symmMul p (t * Real.cos θ, t * Real.sin θ, 0)) =
        fun t ↦ (p.1 + Real.cos θ * t, p.2.1 + Real.sin θ * t,
          p.2.2 + (Real.cos θ * (-p.2.1 / 2) + Real.sin θ * (p.1 / 2)) * t) by
        funext t; ext <;> simp <;> ring,
      show Real.cos θ • vecX p + Real.sin θ • vecY p =
        (Real.cos θ, Real.sin θ, Real.cos θ * (-p.2.1 / 2) + Real.sin θ * (p.1 / 2)) by
        rw [vecX_def, vecY_def]; ext <;> simp]
    exact (hlin _ _).prodMk ((hlin _ _).prodMk (hlin _ _))
  have hf0 : HasFDerivAt f (fderiv ℝ f p) (symmMul p (0 * Real.cos θ, 0 * Real.sin θ, 0)) := by
    rw [show symmMul p (0 * Real.cos θ, 0 * Real.sin θ, 0) = p by
      rw [zero_mul, zero_mul]; exact symmMul_zero p]; exact hf.hasFDerivAt
  have hcomp := hf0.comp_hasDerivAt 0 hcurve
  rwa [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← derivX_def, ← derivY_def] at hcomp

/-- Left-mollifying an `L`-Lipschitz function with respect to `ccDist` produces a `C¹` function
whose horizontal gradient satisfies `|∇_ℍ (ρ * η)(p)| ≤ L` everywhere. -/
theorem horizNorm_horizGrad_heisenbergConv_le_of_ccDist_lipschitz
    {ρ η : ℝ × ℝ × ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hρcd : ContDiff ℝ 1 ρ) (hρnn : ∀ q, 0 ≤ ρ q) (hρint : Integrable ρ volume)
    (hρone : ∫ q, ρ q ∂volume = 1) (hρc : HasCompactSupport ρ)
    (hη_lip : ∀ x y, |η x - η y| ≤ L * ccDist x y) (p : ℝ × ℝ × ℝ) :
    horizNorm (horizGrad (heisenbergConv ρ η) p) ≤ L := by
  have hη_cont : Continuous η := by
    have hc : Continuous (η ∘ WithCCMetric.homeomorphProd) := by
      rw [Metric.continuous_iff]; intro x ε hε; refine ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩
      change |η (ofCC y) - η (ofCC x)| < ε
      have h1 := (hη_lip (ofCC y) (ofCC x)).trans (mul_le_mul_of_nonneg_left (le_of_lt hy) hL)
      have h2 : L * (ε / (L + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    simpa [Function.comp_def] using hc.comp WithCCMetric.homeomorphProd.symm.continuous
  have hconv_cd : ContDiff ℝ 1 (heisenbergConv ρ η) :=
    contDiff_heisenbergConv hρcd hρc hη_cont.locallyIntegrable
  have hlip_conv : ∀ x y, |heisenbergConv ρ η x - heisenbergConv ρ η y| ≤ L * ccDist x y :=
      fun x y ↦ by
    have hint : ∀ z : ℝ × ℝ × ℝ, Integrable (fun q ↦ ρ q * η (symmMul (symmInv q) z)) volume :=
      fun z ↦ (hρcd.continuous.mul (hη_cont.comp (continuous_symmInvMul_prod.comp
        (continuous_id.prodMk continuous_const)))).integrable_of_hasCompactSupport hρc.mul_right
    have hi_diff : Integrable
        (fun q ↦ ρ q * (η (symmMul (symmInv q) x) - η (symmMul (symmInv q) y))) volume :=
      ((hint x).sub (hint y)).congr (ae_of_all _ fun q ↦ by dsimp; ring)
    rw [show heisenbergConv ρ η x - heisenbergConv ρ η y =
        ∫ q, ρ q * (η (symmMul (symmInv q) x) - η (symmMul (symmInv q) y)) ∂volume by
      rw [heisenbergConv_def, heisenbergConv_def, ← integral_sub (hint x) (hint y)]
      exact integral_congr_ae (ae_of_all _ fun q ↦ by dsimp; ring)]
    refine abs_integral_le_integral_abs.trans
      ((integral_mono hi_diff.abs (hρint.mul_const (L * ccDist x y)) fun q ↦ by
        dsimp only; rw [abs_mul, abs_of_nonneg (hρnn q)]
        refine mul_le_mul_of_nonneg_left ?_ (hρnn q)
        simpa [ccDist_symmMul_left] using hη_lip (symmMul (symmInv q) x)
          (symmMul (symmInv q) y)).trans_eq (by rw [integral_mul_const, hρone, one_mul]))
  have hdir_le : ∀ θ : ℝ,
      |Real.cos θ * derivX (heisenbergConv ρ η) p +
       Real.sin θ * derivY (heisenbergConv ρ η) p| ≤ L := fun θ ↦ by
    let g : ℝ → ℝ := fun t ↦ heisenbergConv ρ η (symmMul p (t * Real.cos θ, t * Real.sin θ, 0))
    have habs_tend : Tendsto (fun t : ℝ ↦ |t⁻¹ * (g t - g 0)|) (𝓝[>] 0)
        (𝓝 |Real.cos θ * derivX (heisenbergConv ρ η) p +
          Real.sin θ * derivY (heisenbergConv ρ η) p|) :=
      (continuous_abs.continuousAt.tendsto.comp
        (hasDerivAt_comp_symmMul_horiz p θ
          (hconv_cd.differentiable one_ne_zero p)).tendsto_slope_zero_right).congr
        fun t ↦ by dsimp only [Function.comp_def, g, smul_eq_mul]; rw [zero_add]
    refine le_of_tendsto habs_tend ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht_pos : 0 < t)
    have h0 : g 0 = heisenbergConv ρ η p := by
      dsimp only [g]; rw [zero_mul, zero_mul]; exact congrArg _ (symmMul_zero p)
    rw [abs_mul, abs_inv, abs_of_pos ht_pos, h0]
    have h1 := hlip_conv (symmMul p (t * Real.cos θ, t * Real.sin θ, 0)) p; rw [ccDist_comm] at h1
    exact (mul_le_mul_of_nonneg_left (h1.trans ((mul_le_mul_of_nonneg_left
      (ccDist_symmMul_horiz_le p t θ) hL).trans_eq (by rw [abs_of_pos ht_pos])))
      (inv_nonneg.mpr ht_pos.le)).trans_eq (by field_simp [ht_pos.ne'])
  set a := derivX (heisenbergConv ρ η) p; set b := derivY (heisenbergConv ρ η) p
  set r := horizNorm (a, b)
  by_cases hr0 : r = 0
  · change r ≤ L; rw [hr0]; exact hL
  · have hr_pos : 0 < r := lt_of_le_of_ne (horizNorm_nonneg _) (Ne.symm hr0)
    have hcos_le : a / r ∈ Icc (-1 : ℝ) 1 := by
      have ha_le : |a| ≤ r := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
      rw [mem_Icc, le_div_iff₀ hr_pos, div_le_iff₀ hr_pos]
      exact ⟨by linarith [(abs_le.mp ha_le).1], by linarith [(abs_le.mp ha_le).2]⟩
    let θ := if 0 ≤ b then Real.arccos (a / r) else -Real.arccos (a / r)
    have hsq : r ^ 2 = a ^ 2 + b ^ 2 := horizNorm_sq (a, b)
    have hcos : Real.cos θ = a / r := by
      by_cases hb : 0 ≤ b <;> simp [θ, hb, Real.cos_arccos hcos_le.1 hcos_le.2]
    have hsin_sq : (1 : ℝ) - (a / r) ^ 2 = (b / r) ^ 2 := by field_simp [hr_pos.ne']; linarith
    have hsin : Real.sin θ = b / r := by
      by_cases hb : 0 ≤ b
      · simp only [θ, hb, ↓reduceIte, Real.sin_arccos, hsin_sq]
        exact Real.sqrt_sq (div_nonneg hb hr_pos.le)
      · simp only [θ, hb, ↓reduceIte, Real.sin_neg, Real.sin_arccos, hsin_sq]
        rw [Real.sqrt_sq_eq_abs,
          abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) hr_pos.le), neg_neg]
    have hbound := hdir_le θ; change |Real.cos θ * a + Real.sin θ * b| ≤ L at hbound
    rwa [show Real.cos θ * a + Real.sin θ * b = r by
      rw [hcos, hsin]; field_simp [hr_pos.ne']; linarith, abs_of_pos hr_pos] at hbound

private lemma volume_inter_ccBall_ne_top (E : Set (ℝ × ℝ × ℝ)) (p : ℝ × ℝ × ℝ) (r : ℝ) :
    volume (E ∩ ccBall p r) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := volume (ccBall p (max r 0))) ?_
    (measure_mono (inter_subset_right.trans fun q hq ↦
      mem_ccBall.mpr ((mem_ccBall.mp hq).trans_le (le_max_left r 0))))
  rw [volume_ccBall p (le_max_right r 0)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_ccBall_unit_ne_top

/-- Monotonicity of the ball-volume profile `r ↦ (volume (E ∩ ccBall p r)).toReal`. -/
theorem monotone_volume_inter_ccBall_toReal (E : Set (ℝ × ℝ × ℝ)) (p : ℝ × ℝ × ℝ) :
    Monotone (fun r : ℝ ↦ (volume (E ∩ ccBall p r)).toReal) := fun _ r₂ hr ↦
  ENNReal.toReal_mono (volume_inter_ccBall_ne_top E p r₂)
    (measure_mono (inter_subset_inter_right E fun _ hq ↦
      mem_ccBall.mpr ((mem_ccBall.mp hq).trans_le hr)))

private lemma continuous_ccDist_from (p : ℝ × ℝ × ℝ) : Continuous (fun q ↦ ccDist p q) :=
  ((continuous_const.dist continuous_id :
    Continuous (fun x : WithCCMetric ↦ dist (toCC p) x)).comp
      WithCCMetric.homeomorphProd.symm.continuous)

private lemma exists_stdMollifier_ccDist_shift_lt (p : ℝ × ℝ × ℝ) {B : Set (ℝ × ℝ × ℝ)}
    (hB : IsCompact B) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, ∀ s ∈ tsupport (stdMollifier k), ∀ q ∈ B,
      |ccDist p (symmMul (symmInv s) q) - ccDist p q| < η := by
  have huc : UniformContinuousOn
      (fun sq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ ccDist p (symmMul (symmInv sq.1) sq.2))
      (Metric.closedBall (0 : ℝ × ℝ × ℝ) 1 ×ˢ B) :=
    ((isCompact_closedBall (0 : ℝ × ℝ × ℝ) 1).prod hB).uniformContinuousOn_of_continuous
      ((continuous_ccDist_from p).comp continuous_symmInvMul_prod).continuousOn
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    (tendsto_two_div_add_two.eventually (gt_mem_nhds (lt_min hδpos one_pos)))
  refine ⟨k, fun s hs q hq ↦ ?_⟩
  have hdist : dist (s, q) ((0 : ℝ × ℝ × ℝ), q) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact Metric.mem_ball.mp (Metric.ball_subset_ball
      (lt_of_lt_of_le (hk k le_rfl) (min_le_left _ _)).le (stdMollifier_tsupport_ball k hs))
  simpa only [symmInv_zero, zero_symmMul, Real.dist_eq] using
    hδ (s, q) ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball
      (lt_of_lt_of_le (hk k le_rfl) (min_le_right _ _)).le (stdMollifier_tsupport_ball k hs)), hq⟩
      (0, q) ⟨Metric.mem_closedBall_self zero_le_one, hq⟩ hdist

private lemma abs_clamp_sub_le (a b : ℝ) : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| :=
  ((abs_min_sub_min_le_max (1 : ℝ) (max 0 a) 1 (max 0 b)).trans_eq
    (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)])).trans
    ((abs_max_sub_max_le_max (0 : ℝ) a 0 b).trans_eq
      (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]))

private lemma horizPerim_slice_core {E Ω : Set (ℝ × ℝ × ℝ)} (hE : NullMeasurableSet E volume)
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hφ : IsHorizTestField univ φ) {A S : Set (ℝ × ℝ × ℝ)}
    (hA : NullMeasurableSet A volume) (hS : NullMeasurableSet S volume) (hS_fin : volume S ≠ ⊤)
    {ηk : ℝ × ℝ × ℝ → ℝ} (hηk_cd : ContDiff ℝ 1 ηk) (hηk01 : ∀ q, ηk q ∈ Icc (0 : ℝ) 1)
    {L Cφ : ℝ} (hL : 0 ≤ L) (hCφ : 0 ≤ Cφ)
    (hηk_grad : ∀ q, horizNorm (horizGrad ηk q) ≤ L) (hφ_div_bdd : ∀ q, |horizDiv φ q| ≤ Cφ)
    (hsupp_Ω : tsupport (fun q ↦ ηk q • φ q) ⊆ Ω)
    (hηk_zero_complA : ∀ q, q ∈ tsupport φ → q ∉ A → ηk q = 0)
    (hηk_one_A_diffS : ∀ q, q ∈ tsupport φ → q ∈ A → q ∉ S → ηk q = 1)
    (hgrad_zero_complS : ∀ q, q ∈ tsupport φ → q ∉ S → horizGrad ηk q = 0) :
    ENNReal.ofReal (∫ q, (E ∩ A).indicator (fun _ ↦ (1 : ℝ)) q * horizDiv φ q ∂volume) ≤
      horizPerim E Ω + ENNReal.ofReal ((L + Cφ) * (volume (E ∩ S)).toReal) := by
  have htest : IsHorizTestField Ω (fun q ↦ ηk q • φ q) :=
    ⟨hηk_cd.smul hφ.1, HasCompactSupport.of_support_subset_isCompact hφ.2.1
      (fun q hq ↦ subset_tsupport φ fun h0 ↦ hq (by simp [h0])), hsupp_Ω, fun q ↦ by
        rw [horizNorm_smul, abs_of_nonneg (hηk01 q).1]
        exact (mul_le_of_le_one_left (horizNorm_nonneg _) (hηk01 q).2).trans (hφ.2.2.2 q)⟩
  have hES_fin : volume (E ∩ S) ≠ ⊤ := ne_top_of_le_ne_top hS_fin (measure_mono inter_subset_right)
  have hES_nm : NullMeasurableSet (E ∩ S) volume := hE.inter hS
  have hind_int : ∀ (X : Set (ℝ × ℝ × ℝ)) (g : ℝ × ℝ × ℝ → ℝ),
      NullMeasurableSet X volume → Integrable g volume →
        Integrable (fun q ↦ X.indicator (fun _ ↦ (1 : ℝ)) q * g q) volume := fun X g hX hg ↦ by
    rw [show (fun q ↦ X.indicator (fun _ ↦ (1 : ℝ)) q * g q) = X.indicator g by
      ext q; by_cases h : q ∈ X <;> simp [h]]; exact hg.indicator₀ hX
  have hint_E_test : Integrable (fun q ↦ E.indicator (fun _ ↦ (1 : ℝ)) q *
      horizDiv (fun x ↦ ηk x • φ x) q) volume :=
    hind_int E _ hE (htest.continuous_horizDiv.integrable_of_hasCompactSupport
      htest.hasCompactSupport_horizDiv)
  have hint_grad : Integrable (fun q ↦ E.indicator (fun _ ↦ (1 : ℝ)) q *
      (derivX ηk q * (φ q).1 + derivY ηk q * (φ q).2)) volume :=
    hind_int E _ hE ((((continuous_fst.comp (continuous_horizGrad hηk_cd)).mul
      (continuous_fst.comp hφ.1.continuous)).add ((continuous_snd.comp (continuous_horizGrad
      hηk_cd)).mul (continuous_snd.comp hφ.1.continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hφ.2.1 fun q hq ↦
        subset_tsupport φ fun h0 ↦ hq (by simp [h0])))
  have hint_rem : Integrable (fun q ↦ (E ∩ A).indicator (fun _ ↦ (1 : ℝ)) q *
      ((1 - ηk q) * horizDiv φ q)) volume :=
    hind_int (E ∩ A) _ (hE.inter hA) (((continuous_const.sub hηk_cd.continuous).mul
      hφ.continuous_horizDiv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hφ.hasCompactSupport_horizDiv.isCompact
        fun q hq ↦ subset_tsupport (horizDiv φ) fun h0 ↦ hq (by simp [h0])))
  have hint_eq : ∫ q, (E ∩ A).indicator (fun _ ↦ (1 : ℝ)) q * horizDiv φ q ∂volume =
      (∫ q, E.indicator (fun _ ↦ (1 : ℝ)) q * horizDiv (fun x ↦ ηk x • φ x) q ∂volume) -
      (∫ q, E.indicator (fun _ ↦ (1 : ℝ)) q *
        (derivX ηk q * (φ q).1 + derivY ηk q * (φ q).2) ∂volume) +
      (∫ q, (E ∩ A).indicator (fun _ ↦ (1 : ℝ)) q * ((1 - ηk q) * horizDiv φ q) ∂volume) := by
    have hsub_int : Integrable (fun q ↦
        E.indicator (fun _ ↦ (1 : ℝ)) q * horizDiv (fun x ↦ ηk x • φ x) q -
        E.indicator (fun _ ↦ (1 : ℝ)) q *
          (derivX ηk q * (φ q).1 + derivY ηk q * (φ q).2)) volume := hint_E_test.sub hint_grad
    rw [← integral_sub hint_E_test hint_grad, ← integral_add hsub_int hint_rem]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); dsimp only
    rw [horizDiv_smul (hηk_cd.differentiable one_ne_zero q) (hφ.1.differentiable one_ne_zero q)]
    by_cases hqφ : q ∈ tsupport φ
    · by_cases hqE : q ∈ E
      · by_cases hqA : q ∈ A
        · simp [hqE, hqA]; ring
        · simp [hqE, hqA, hηk_zero_complA q hqφ hqA]
      · simp [hqE]
    · simp [image_eq_zero_of_notMem_tsupport hqφ,
        image_eq_zero_of_notMem_tsupport fun hm ↦ hqφ (tsupport_horizDiv_subset hm)]
  have hint_const : ∀ c : ℝ, ∫ q, (E ∩ S).indicator (fun _ ↦ c) q ∂volume =
      c * (volume (E ∩ S)).toReal := fun _ ↦ by
    rw [integral_indicator₀ hES_nm, setIntegral_const, smul_eq_mul, mul_comm]; rfl
  have hgrad_bound : -(∫ q, E.indicator (fun _ ↦ (1 : ℝ)) q *
        (derivX ηk q * (φ q).1 + derivY ηk q * (φ q).2) ∂volume) ≤
      L * (volume (E ∩ S)).toReal := by
    refine ((neg_le_abs _).trans abs_integral_le_integral_abs).trans
      ((integral_mono hint_grad.abs ((integrableOn_const hES_fin).integrable_indicator₀ hES_nm)
        fun q ↦ ?_).trans_eq (hint_const L))
    dsimp only
    by_cases hqφ : q ∈ tsupport φ
    · by_cases hqE : q ∈ E
      · by_cases hqS : q ∈ S
        · rw [indicator_of_mem hqE, indicator_of_mem (⟨hqE, hqS⟩ : q ∈ E ∩ S), one_mul]
          exact (abs_inner_le_horizNorm (horizGrad ηk q) (φ q)).trans
            ((mul_le_of_le_one_right (horizNorm_nonneg _) (hφ.2.2.2 q)).trans (hηk_grad q))
        · have hg0 := hgrad_zero_complS q hqφ hqS
          have h1 : derivX ηk q = 0 := congrArg Prod.fst hg0
          have h2 : derivY ηk q = 0 := congrArg Prod.snd hg0
          simp [hqE, hqS, h1, h2]
      · simp [hqE]
    · simp only [image_eq_zero_of_notMem_tsupport hqφ, Prod.fst_zero, Prod.snd_zero,
        mul_zero, add_zero, abs_zero]
      by_cases h : q ∈ E ∩ S <;> simp [h, hL]
  have hrem_bound : ∫ q, (E ∩ A).indicator (fun _ ↦ (1 : ℝ)) q *
        ((1 - ηk q) * horizDiv φ q) ∂volume ≤ Cφ * (volume (E ∩ S)).toReal := by
    refine (integral_mono hint_rem ((integrableOn_const hES_fin).integrable_indicator₀ hES_nm)
      fun q ↦ ?_).trans_eq (hint_const Cφ)
    dsimp only
    by_cases hqφ : q ∈ tsupport φ
    · by_cases hqE : q ∈ E
      · by_cases hqA : q ∈ A
        · by_cases hqS : q ∈ S
          · rw [indicator_of_mem (⟨hqE, hqA⟩ : q ∈ E ∩ A),
              indicator_of_mem (⟨hqE, hqS⟩ : q ∈ E ∩ S), one_mul]
            exact ((le_abs_self _).trans_eq (by
              rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hηk01 q).2)])).trans
              ((mul_le_mul (by linarith [(hηk01 q).1]) (hφ_div_bdd q)
                (abs_nonneg _) zero_le_one).trans_eq (one_mul Cφ))
          · simp [hqE, hqA, hqS, hηk_one_A_diffS q hqφ hqA hqS]
        · simp only [indicator_of_notMem (fun h : q ∈ E ∩ A ↦ hqA h.2), zero_mul]
          by_cases h : q ∈ E ∩ S <;> simp [h, hCφ]
      · simp [hqE]
    · simp only [image_eq_zero_of_notMem_tsupport
        fun hm ↦ hqφ (tsupport_horizDiv_subset hm), mul_zero]
      by_cases h : q ∈ E ∩ S <;> simp [h, hCφ]
  exact (ENNReal.ofReal_le_ofReal (by rw [hint_eq]; linarith)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add_left (ofReal_integral_le_horizVar htest) _))

private lemma exists_ball_and_div_bound {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hφ : IsHorizTestField univ φ) :
    ∃ (R Cφ : ℝ), 0 < R ∧ 0 ≤ Cφ ∧
      tsupport φ ⊆ Metric.ball (0 : ℝ × ℝ × ℝ) R ∧ ∀ q, |horizDiv φ q| ≤ Cφ := by
  obtain ⟨R₀, hR₀⟩ := hφ.2.1.isBounded.subset_closedBall (0 : ℝ × ℝ × ℝ)
  obtain ⟨M, hM⟩ := hφ.2.1.exists_bound_of_continuousOn hφ.continuous_horizDiv.continuousOn
  refine ⟨max R₀ 0 + 1, max M 0, by positivity, le_max_right _ _,
    hR₀.trans (Metric.closedBall_subset_ball (by linarith [le_max_left R₀ 0])), fun q ↦ ?_⟩
  by_cases hq : q ∈ tsupport φ
  · exact (Real.norm_eq_abs _ ▸ hM q hq).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hq (tsupport_horizDiv_subset hm), abs_zero]
    exact le_max_right _ _

private lemma horizPerim_slice_shell_bound {E : Set (ℝ × ℝ × ℝ)} (hE : NullMeasurableSet E volume)
    (p : ℝ × ℝ × ℝ) {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hφ : IsHorizTestField univ φ)
    {Cφ R : ℝ} (hCφ : 0 ≤ Cφ) (hRsub : tsupport φ ⊆ Metric.ball (0 : ℝ × ℝ × ℝ) R)
    (hφ_bdd : ∀ q, |horizDiv φ q| ≤ Cφ)
    {r₁ r₂ : ℝ} (hr₁₂ : r₁ < r₂) (hr₂ : 0 ≤ r₂) (inner : Bool) :
    let Ω : Set (ℝ × ℝ × ℝ) := if inner then ccBall p r₂ else (ccClosedBall p r₁)ᶜ
    let A : Set (ℝ × ℝ × ℝ) := if inner then ccBall p r₂ else (ccBall p r₁)ᶜ
    let S : Set (ℝ × ℝ × ℝ) := ccBall p r₂ \ ccBall p r₁
    ENNReal.ofReal (∫ q, (E ∩ A).indicator (fun _ ↦ (1 : ℝ)) q * horizDiv φ q ∂volume) ≤
      horizPerim E Ω + ENNReal.ofReal (((r₂ - r₁)⁻¹ + Cφ) * (volume (E ∩ S)).toReal) := by
  intro Ω A S
  have hε : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  have hS_nm : NullMeasurableSet S volume :=
    (isOpen_ccBall p r₂).nullMeasurableSet.diff (isOpen_ccBall p r₁).nullMeasurableSet
  have hS_fin : volume S ≠ ⊤ := ne_top_of_le_ne_top (b := volume (ccBall p r₂))
    (by rw [volume_ccBall p hr₂]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_ccBall_unit_ne_top)
    (measure_mono Set.sdiff_subset)
  have hA_nm : NullMeasurableSet A volume := by
    cases inner <;> [(exact (isOpen_ccBall p r₁).isClosed_compl.nullMeasurableSet);
      (exact (isOpen_ccBall p r₂).nullMeasurableSet)]
  have hstep_delta : ∀ δ : ℝ, 0 < δ → δ < (r₂ - r₁) / 4 →
      ENNReal.ofReal (∫ q, (E ∩ A).indicator (fun _ ↦ (1 : ℝ)) q * horizDiv φ q ∂volume) ≤
        horizPerim E Ω +
          ENNReal.ofReal ((((r₂ - r₁) - 2 * δ)⁻¹ + Cφ) * (volume (E ∩ S)).toReal) := by
    intro δ hδ hδlt
    have hε2 : 0 < (r₂ - r₁) - 2 * δ := by linarith
    let raw : ℝ × ℝ × ℝ → ℝ := fun q ↦
      if inner then (r₂ - δ - ccDist p q) / ((r₂ - r₁) - 2 * δ)
      else (ccDist p q - (r₁ + δ)) / ((r₂ - r₁) - 2 * δ)
    let η : ℝ × ℝ × ℝ → ℝ := fun q ↦ min 1 (max 0 (raw q))
    have hη_lip : ∀ x y, |η x - η y| ≤ ((r₂ - r₁) - 2 * δ)⁻¹ * ccDist x y := fun x y ↦ by
      refine (abs_clamp_sub_le (raw x) (raw y)).trans ?_
      have hraw : |raw x - raw y| = ((r₂ - r₁) - 2 * δ)⁻¹ * |ccDist p x - ccDist p y| := by
        cases inner
        · simp only [raw, Bool.false_eq_true, ↓reduceIte]
          rw [← sub_div, abs_div, abs_of_pos hε2, div_eq_inv_mul]; congr 1; ring_nf
        · simp only [raw, ↓reduceIte]
          rw [← sub_div, abs_div, abs_of_pos hε2, div_eq_inv_mul,
            show r₂ - δ - ccDist p x - (r₂ - δ - ccDist p y) = -(ccDist p x - ccDist p y) by ring,
            abs_neg]
      rw [hraw]; exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr
        ⟨by linarith [ccDist_triangle p y x, ccDist_comm x y],
          by linarith [ccDist_triangle p x y]⟩) (inv_nonneg.mpr hε2.le)
    have hη_cont : Continuous η := by
      cases inner <;> [exact continuous_const.min (continuous_const.max
        (((continuous_ccDist_from p).sub continuous_const).div_const _));
        exact continuous_const.min (continuous_const.max
        ((continuous_const.sub (continuous_ccDist_from p)).div_const _))]
    obtain ⟨k, hk⟩ := exists_stdMollifier_ccDist_shift_lt p
      (isCompact_closedBall (0 : ℝ × ℝ × ℝ) R) (by positivity : (0 : ℝ) < δ / 2)
    let ηk : ℝ × ℝ × ℝ → ℝ := heisenbergConv (stdMollifier k) η
    have hηk_const_eq : ∀ (c : ℝ) (q : ℝ × ℝ × ℝ),
        (∀ s ∈ tsupport (stdMollifier k), η (symmMul (symmInv s) q) = c) → ηk q = c :=
      fun c q hc ↦ by
        change ∫ s, stdMollifier k s * η (symmMul (symmInv s) q) ∂volume = c
        rw [integral_congr_ae (ae_of_all _ fun s ↦ by
          dsimp only; by_cases hs : s ∈ tsupport (stdMollifier k)
          · rw [hc s hs]
          · rw [image_eq_zero_of_notMem_tsupport hs, zero_mul, zero_mul]
          : (fun s ↦ stdMollifier k s * η (symmMul (symmInv s) q)) =ᵐ[volume]
            fun s ↦ stdMollifier k s * c), integral_mul_const, (stdBump k).integral_normed, one_mul]
    have hlow : ∀ q ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) R,
        ccDist p q ≤ r₁ + δ / 2 → ηk q = if inner then 1 else 0 := fun q hqB hq ↦
      hηk_const_eq _ q fun s hs ↦ by
        have hle : ccDist p (symmMul (symmInv s) q) ≤ r₁ + δ := by
          linarith [(abs_sub_le_iff.mp (hk s hs q hqB).le).1]
        cases inner
        · have h0 : raw (symmMul (symmInv s) q) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) hε2.le
          simp [η, max_eq_left h0]
        · have h1 : 1 ≤ raw (symmMul (symmInv s) q) := by
            simp only [raw, ↓reduceIte]; rw [one_le_div hε2]; linarith
          simp [η, max_eq_right (zero_le_one.trans h1), min_eq_left h1]
    have hhigh : ∀ q ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) R,
        r₂ - δ / 2 ≤ ccDist p q → ηk q = if inner then 0 else 1 := fun q hqB hq ↦
      hηk_const_eq _ q fun s hs ↦ by
        have hge : r₂ - δ ≤ ccDist p (symmMul (symmInv s) q) := by
          linarith [(abs_sub_le_iff.mp (hk s hs q hqB).le).2]
        cases inner
        · have h1 : 1 ≤ raw (symmMul (symmInv s) q) := by
            simp only [raw, Bool.false_eq_true, ↓reduceIte]; rw [one_le_div hε2]; linarith
          simp [η, max_eq_right (zero_le_one.trans h1), min_eq_left h1]
        · have h0 : raw (symmMul (symmInv s) q) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) hε2.le
          simp [η, max_eq_left h0]
    refine horizPerim_slice_core (ηk := ηk) hE hφ hA_nm hS_nm hS_fin
      (contDiff_heisenbergConv ((stdBump k).contDiff_normed (n := (1 : ℕ)))
        (stdBump k).hasCompactSupport_normed hη_cont.locallyIntegrable)
      (fun q ↦ heisenbergConv_mem_Icc (stdBump k).nonneg_normed (stdBump k).integrable_normed
        (stdBump k).integral_normed (fun _ ↦ ⟨le_min zero_le_one (le_max_left _ _),
          min_le_left _ _⟩) hη_cont.aestronglyMeasurable q)
      (inv_nonneg.mpr hε2.le) hCφ
      (fun q ↦ horizNorm_horizGrad_heisenbergConv_le_of_ccDist_lipschitz (inv_nonneg.mpr hε2.le)
        ((stdBump k).contDiff_normed (n := (1 : ℕ))) (stdBump k).nonneg_normed
        (stdBump k).integrable_normed (stdBump k).integral_normed
        (stdBump k).hasCompactSupport_normed hη_lip q) hφ_bdd ?_ ?_ ?_ ?_
    · cases inner
      · refine (closure_minimal (fun q hq ↦ ?_)
          (isOpen_ccBall p (r₁ + δ / 2)).isClosed_compl).trans
          (fun q hq hle ↦ hq (mem_ccBall.mpr (by linarith [mem_ccClosedBall.mp hle])))
        intro hmem; by_cases hqφ : q ∈ tsupport φ
        · exact hq (by simp [hlow q (Metric.ball_subset_closedBall (hRsub hqφ))
            (mem_ccBall.mp hmem).le])
        · exact hq (by simp [image_eq_zero_of_notMem_tsupport hqφ])
      · refine (closure_minimal (fun q hq ↦ by_contra fun hnot ↦ ?_)
          (isClosed_ccClosedBall p (r₂ - δ / 2))).trans
          (fun q hq ↦ mem_ccBall.mpr (by linarith [mem_ccClosedBall.mp hq]))
        by_cases hqφ : q ∈ tsupport φ
        · exact hq (by simp [hhigh q (Metric.ball_subset_closedBall (hRsub hqφ))
            (lt_of_not_ge hnot).le])
        · exact hq (by simp [image_eq_zero_of_notMem_tsupport hqφ])
    · intro q hqφ hqnot; cases inner
      · have hlt : ccDist p q < r₁ := not_not.mp hqnot
        exact hlow q (Metric.ball_subset_closedBall (hRsub hqφ)) (by linarith)
      · exact hhigh q (Metric.ball_subset_closedBall (hRsub hqφ))
          (by linarith [le_of_not_gt (mt mem_ccBall.mpr hqnot)])
    · intro q hqφ hqA hqnotS; cases inner
      · exact hhigh q (Metric.ball_subset_closedBall (hRsub hqφ)) (by
          have : r₂ ≤ ccDist p q := by
            by_contra hlt; exact hqnotS ⟨mem_ccBall.mpr (lt_of_not_ge hlt), hqA⟩
          linarith)
      · exact hlow q (Metric.ball_subset_closedBall (hRsub hqφ)) (by
          have : ccDist p q < r₁ := by by_contra hnot; exact hqnotS ⟨hqA, hnot⟩
          linarith)
    · intro q hqφ hqnot
      have hgrad_of_const : ∀ c : ℝ, ηk =ᶠ[𝓝 q] (fun _ ↦ c) → horizGrad ηk q = 0 := fun c hev ↦ by
        simp [horizGrad_def, derivX_def, derivY_def, hev.fderiv_eq, fderiv_const_apply]
      by_cases hlt : ccDist p q < r₁
      · refine hgrad_of_const (if inner then 1 else 0) ?_
        filter_upwards [(Metric.isOpen_ball.inter (isOpen_ccBall p (r₁ + δ / 2))).mem_nhds
          ⟨hRsub hqφ, mem_ccBall.mpr (by linarith)⟩] with x hx
        exact hlow x (Metric.ball_subset_closedBall hx.1) (mem_ccBall.mp hx.2).le
      · have hge : r₂ ≤ ccDist p q := by
          by_contra hlt2; exact hqnot ⟨mem_ccBall.mpr (lt_of_not_ge hlt2), hlt⟩
        refine hgrad_of_const (if inner then 0 else 1) ?_
        filter_upwards [(Metric.isOpen_ball.inter
          (isClosed_ccClosedBall p (r₂ - δ / 2)).isOpen_compl).mem_nhds
          ⟨hRsub hqφ, by change ¬ ccDist p q ≤ r₂ - δ / 2; linarith⟩] with x hx
        exact hhigh x (Metric.ball_subset_closedBall hx.1) (lt_of_not_ge hx.2).le
  have htend_δ : Tendsto (fun n : ℕ ↦ horizPerim E Ω +
      ENNReal.ofReal ((((r₂ - r₁) - 2 * ((r₂ - r₁) / (n + 5 : ℝ)))⁻¹ + Cφ) *
        (volume (E ∩ S)).toReal)) atTop
      (𝓝 (horizPerim E Ω + ENNReal.ofReal (((r₂ - r₁)⁻¹ + Cφ) * (volume (E ∩ S)).toReal))) := by
    refine tendsto_const_nhds.add (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_)
    have hdiv0 : Tendsto (fun n : ℕ ↦ (r₂ - r₁) / (n + 5 : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_zero] using (tendsto_one_div_add 4).const_mul (r₂ - r₁)
    exact ((((by simpa using tendsto_const_nhds.sub (hdiv0.const_mul 2) :
      Tendsto (fun n : ℕ ↦ (r₂ - r₁) - 2 * ((r₂ - r₁) / (n + 5 : ℝ))) atTop (𝓝 (r₂ - r₁))).inv₀
        hε.ne').add tendsto_const_nhds).mul_const _)
  refine ge_of_tendsto' htend_δ fun n ↦ hstep_delta ((r₂ - r₁) / (n + 5 : ℝ)) (by positivity) ?_
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith

private lemma volume_inter_shell_toReal {E : Set (ℝ × ℝ × ℝ)} (hE : NullMeasurableSet E volume)
    (p : ℝ × ℝ × ℝ) {r₁ r₂ : ℝ} (hr₁₂ : r₁ ≤ r₂) :
    (volume (E ∩ (ccBall p r₂ \ ccBall p r₁))).toReal =
      (volume (E ∩ ccBall p r₂)).toReal - (volume (E ∩ ccBall p r₁)).toReal := by
  have hsub : E ∩ ccBall p r₁ ⊆ E ∩ ccBall p r₂ :=
    inter_subset_inter_right E fun _ hq ↦ mem_ccBall.mpr ((mem_ccBall.mp hq).trans_le hr₁₂)
  rw [show E ∩ (ccBall p r₂ \ ccBall p r₁) = (E ∩ ccBall p r₂) \ (E ∩ ccBall p r₁) by
      ext q; simp only [mem_inter_iff, Set.mem_sdiff]; tauto,
    measure_sdiff hsub (hE.inter (isOpen_ccBall p r₁).nullMeasurableSet)
      (volume_inter_ccBall_ne_top E p r₁),
    ENNReal.toReal_sub_of_le (measure_mono hsub) (volume_inter_ccBall_ne_top E p r₂)]

/-- Pointwise inner Carnot--Carathéodory ball slicing bound at any positive differentiability
radius `r` of the ball-volume profile `s ↦ (volume (E ∩ ccBall p s)).toReal`. -/
theorem horizPerim_inter_ccBall_le_of_hasDerivAt {E : Set (ℝ × ℝ × ℝ)}
    (hE : NullMeasurableSet E volume) (p : ℝ × ℝ × ℝ) {r d : ℝ} (hr : 0 < r)
    (hd : HasDerivAt (fun s : ℝ ↦ (volume (E ∩ ccBall p s)).toReal) d r) :
    horizPerim (E ∩ ccBall p r) univ ≤ horizPerim E (ccBall p r) + ENNReal.ofReal d := by
  let m : ℝ → ℝ := fun s ↦ (volume (E ∩ ccBall p s)).toReal
  refine horizVar_le_iff.mpr fun φ hφ ↦ ?_
  obtain ⟨R, Cφ, -, hCφ, hRsub, hφ_bdd⟩ := exists_ball_and_div_bound hφ
  have hslope : Tendsto (fun n : ℕ ↦
      (r / (n + 2 : ℝ))⁻¹ * (m r - m (r - r / (n + 2 : ℝ)))) atTop (𝓝 d) := by
    have hseq : Tendsto (fun n : ℕ ↦ -(r / (n + 2 : ℝ))) atTop (𝓝[<] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [div_eq_mul_inv, mul_zero] using ((tendsto_one_div_add 1).const_mul r).neg)
        (Eventually.of_forall fun _ ↦ neg_lt_zero.mpr (by positivity))
    refine (hd.tendsto_slope_zero_left.comp hseq).congr fun n ↦ ?_
    dsimp only [Function.comp_def, smul_eq_mul, m]; rw [inv_neg, ← sub_eq_add_neg]; ring
  have hdiff0 : Tendsto (fun n : ℕ ↦ Cφ * (m r - m (r - r / (n + 2 : ℝ)))) atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ ↦ r - r / (n + 2 : ℝ)) atTop (𝓝 r) := by
      simpa [div_eq_mul_inv, mul_zero] using
        tendsto_const_nhds.sub ((tendsto_one_div_add 1).const_mul r)
    simpa only [Function.comp_def, m, sub_self, mul_zero] using
      ((tendsto_const_nhds (x := m r)).sub (hd.continuousAt.tendsto.comp harg)).const_mul Cφ
  refine ge_of_tendsto' (tendsto_const_nhds.add (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (by simpa only [add_zero] using (hslope.add hdiff0).congr fun _ ↦ by ring)) :
    Tendsto (fun n : ℕ ↦ horizPerim E (ccBall p r) +
      ENNReal.ofReal (((r / (n + 2 : ℝ))⁻¹ + Cφ) * (m r - m (r - r / (n + 2 : ℝ)))))
      atTop (𝓝 (horizPerim E (ccBall p r) + ENNReal.ofReal d))) fun n ↦ ?_
  have hε : 0 < r / (n + 2 : ℝ) := by positivity
  have h1 := horizPerim_slice_shell_bound hE p hφ hCφ hRsub hφ_bdd
    (r₁ := r - r / (n + 2 : ℝ)) (r₂ := r) (by linarith) hr.le true
  simp only [↓reduceIte, sub_sub_cancel] at h1
  rwa [volume_inter_shell_toReal hE p (by linarith)] at h1

/-- Pointwise outer Carnot--Carathéodory ball slicing bound at any positive differentiability
radius `r` of the ball-volume profile `s ↦ (volume (E ∩ ccBall p s)).toReal`. -/
theorem horizPerim_sdiff_ccBall_le_of_hasDerivAt {E : Set (ℝ × ℝ × ℝ)}
    (hE : NullMeasurableSet E volume) (p : ℝ × ℝ × ℝ) {r d : ℝ} (hr : 0 < r)
    (hd : HasDerivAt (fun s : ℝ ↦ (volume (E ∩ ccBall p s)).toReal) d r) :
    horizPerim (E \ ccBall p r) univ ≤ horizPerim E (ccClosedBall p r)ᶜ + ENNReal.ofReal d := by
  let m : ℝ → ℝ := fun s ↦ (volume (E ∩ ccBall p s)).toReal
  refine horizVar_le_iff.mpr fun φ hφ ↦ ?_
  obtain ⟨R, Cφ, -, hCφ, hRsub, hφ_bdd⟩ := exists_ball_and_div_bound hφ
  have hslope : Tendsto (fun n : ℕ ↦
      ((1 : ℝ) / (n + 1 : ℝ))⁻¹ * (m (r + 1 / (n + 1 : ℝ)) - m r)) atTop (𝓝 d) :=
    (hd.tendsto_slope_zero_right.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun _ ↦ one_div_pos.mpr (by positivity)))).congr fun _ ↦ rfl
  have hdiff0 : Tendsto (fun n : ℕ ↦ Cφ * (m (r + 1 / (n + 1 : ℝ)) - m r)) atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ ↦ r + (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 r) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Function.comp_def, m, sub_self, mul_zero] using
      ((hd.continuousAt.tendsto.comp harg).sub (tendsto_const_nhds (x := m r))).const_mul Cφ
  refine ge_of_tendsto' (tendsto_const_nhds.add (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (by simpa only [add_zero] using (hslope.add hdiff0).congr fun _ ↦ by ring)) :
    Tendsto (fun n : ℕ ↦ horizPerim E (ccClosedBall p r)ᶜ +
      ENNReal.ofReal ((((1 : ℝ) / (n + 1 : ℝ))⁻¹ + Cφ) * (m (r + 1 / (n + 1 : ℝ)) - m r)))
      atTop (𝓝 (horizPerim E (ccClosedBall p r)ᶜ + ENNReal.ofReal d))) fun n ↦ ?_
  have hε : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
  have h1 := horizPerim_slice_shell_bound hE p hφ hCφ hRsub hφ_bdd
    (r₁ := r) (r₂ := r + 1 / (n + 1 : ℝ)) (by linarith) (by positivity) false
  simp only [Bool.false_eq_true, ↓reduceIte, add_sub_cancel_left] at h1
  rw [volume_inter_shell_toReal hE p (by linarith)] at h1; simpa only [Set.sdiff_eq] using h1

/-- Almost-everywhere inner Carnot--Carathéodory ball slicing inequality on `(0, ∞)`. -/
theorem ae_horizPerim_inter_ccBall_le {E : Set (ℝ × ℝ × ℝ)}
    (hE : NullMeasurableSet E volume) (p : ℝ × ℝ × ℝ) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), horizPerim (E ∩ ccBall p r) univ ≤
      horizPerim E (ccBall p r) +
        ENNReal.ofReal (deriv (fun s : ℝ ↦ (volume (E ∩ ccBall p s)).toReal) r) := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [(monotone_volume_inter_ccBall_toReal E p).ae_hasDerivAt] with r hr hrpos
  exact horizPerim_inter_ccBall_le_of_hasDerivAt hE p hrpos (by rwa [hr.deriv])

/-- Almost-everywhere outer Carnot--Carathéodory ball slicing inequality on `(0, ∞)`. -/
theorem ae_horizPerim_sdiff_ccBall_le {E : Set (ℝ × ℝ × ℝ)}
    (hE : NullMeasurableSet E volume) (p : ℝ × ℝ × ℝ) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), horizPerim (E \ ccBall p r) univ ≤
      horizPerim E (ccClosedBall p r)ᶜ +
        ENNReal.ofReal (deriv (fun s : ℝ ↦ (volume (E ∩ ccBall p s)).toReal) r) := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [(monotone_volume_inter_ccBall_toReal E p).ae_hasDerivAt] with r hr hrpos
  exact horizPerim_sdiff_ccBall_le_of_hasDerivAt hE p hrpos (by rwa [hr.deriv])

/-- Homogeneous degree-3 scaling of the global horizontal perimeter of open Carnot--Carathéodory
balls: `P_ℍ(ccBall p r; univ) = r³ * P_ℍ(ccBall 0 1; univ)` for `0 < r`. -/
theorem horizPerim_ccBall_eq (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    horizPerim (ccBall p r) univ = ENNReal.ofReal (r ^ 3) * horizPerim (ccBall 0 1) univ := by
  have hEq : ccBall p r = symmLeftMul p '' (symmDilation r '' ccBall 0 1) := by
    ext q; simp only [mem_ccBall, mem_image]
    refine ⟨fun hq ↦ ⟨symmMul (symmInv p) q, ⟨symmDilation r⁻¹ (symmMul (symmInv p) q), ?_,
      by rw [symmDilation_symmDilation, mul_inv_cancel₀ hr.ne', symmDilation_one]⟩,
      symmLeftMul_cancel_inv p q⟩, ?_⟩
    · have hd : ccDist 0 (symmDilation r⁻¹ (symmMul (symmInv p) q)) = |r⁻¹| * ccDist p q := by
        calc ccDist 0 (symmDilation r⁻¹ (symmMul (symmInv p) q))
            = |r⁻¹| * ccDist 0 (symmMul (symmInv p) q) := by
              simpa [symmDilation_apply_zero] using ccDist_symmDilation r⁻¹ 0 _
          _ = |r⁻¹| * ccDist p q := by
              rw [show ccDist 0 (symmMul (symmInv p) q) = ccDist p q by
                simpa [symmInv_mul_self] using ccDist_symmMul_left (symmInv p) p q]
      rwa [hd, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr, mul_one]
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have h1 : ccDist p (symmLeftMul p (symmDilation r w)) = |r| * ccDist 0 w := by
        rw [show ccDist p (symmLeftMul p (symmDilation r w)) = ccDist 0 (symmDilation r w) by
          simpa [symmLeftMul_def, symmMul_zero] using ccDist_symmMul_left p 0 (symmDilation r w)]
        simpa [symmDilation_apply_zero] using ccDist_symmDilation r 0 w
      rw [h1, abs_of_pos hr]; exact (mul_lt_mul_of_pos_left hw hr).trans_eq (mul_one r)
  rw [hEq, horizPerim_image_symmLeftMul_univ, horizPerim_image_symmDilation_univ hr.ne',
    abs_of_pos hr]

/-- The global horizontal perimeter of the open unit Carnot--Carathéodory ball satisfies
`P_ℍ(ccBall 0 1; univ) ≤ 4 * volume (ccBall 0 1)`. -/
theorem horizPerim_ccBall_unit_le : horizPerim (ccBall 0 1) univ ≤ 4 * volume (ccBall 0 1) := by
  have hd : HasDerivAt (fun s : ℝ ↦ (volume (univ ∩ ccBall 0 s)).toReal)
      (4 * (volume (ccBall 0 1)).toReal) 1 := by
    refine (by simpa using (hasDerivAt_pow 4 (1 : ℝ)).mul_const (volume (ccBall 0 1)).toReal :
      HasDerivAt (fun s : ℝ ↦ s ^ 4 * (volume (ccBall 0 1)).toReal)
        (4 * (volume (ccBall 0 1)).toReal) 1).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds one_pos] with s hs
    rw [univ_inter, volume_ccBall 0 hs.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hs.le 4)]
  simpa only [univ_inter, horizPerim_univ, zero_add,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_toReal volume_ccBall_unit_ne_top] using
    horizPerim_inter_ccBall_le_of_hasDerivAt MeasurableSet.univ.nullMeasurableSet 0 one_pos hd

/-- The open unit Carnot--Carathéodory ball has finite global horizontal perimeter. -/
theorem horizPerim_ccBall_unit_lt_top : horizPerim (ccBall 0 1) univ < ⊤ :=
  horizPerim_ccBall_unit_le.trans_lt (ENNReal.mul_lt_top (by simp) volume_ccBall_unit_ne_top.lt_top)

/-- Every open Carnot--Carathéodory ball has finite global horizontal perimeter. -/
theorem horizPerim_ccBall_lt_top (p : ℝ × ℝ × ℝ) (r : ℝ) : horizPerim (ccBall p r) univ < ⊤ := by
  rcases lt_or_ge 0 r with hr | hr
  · exact (horizPerim_ccBall_eq p hr).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top horizPerim_ccBall_unit_lt_top)
  · simp [show ccBall p r = ∅ by ext q; simp [not_lt.mpr (hr.trans (ccDist_nonneg p q))]]

/-- Homogeneous upper bound on the global horizontal perimeter of open Carnot--Carathéodory balls:
`P_ℍ(ccBall p r; univ) ≤ 4 r³ * volume (ccBall 0 1)` for `0 ≤ r`. -/
theorem horizPerim_ccBall_le (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    horizPerim (ccBall p r) univ ≤ ENNReal.ofReal (4 * r ^ 3) * volume (ccBall 0 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [show ccBall p 0 = ∅ by ext q; simp [ccDist_nonneg]]
  · rw [horizPerim_ccBall_eq p hr_pos, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_ofNat, mul_comm 4, mul_assoc]
    exact mul_le_mul_right horizPerim_ccBall_unit_le _

end CCBallSlicing

end Heisenberg
