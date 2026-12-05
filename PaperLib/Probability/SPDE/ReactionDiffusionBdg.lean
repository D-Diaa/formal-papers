module

public import PaperLib.Probability.StochasticPartialDifferentialEquation.ReactionDiffusion

import PaperLib.Probability.SPDE.DirichletSineBasis
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.DirichletHeatSemigroup
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.MildConvolutionFactorization
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.CylindricalGirsanovKL
import PaperLib.Probability.VariationalSPDE.CylindricalStop
import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial BDG and Sobolev Maximal Estimate for Reaction–Diffusion Mild Convolutions

Unconditional proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
the Cerrai (2003, Theorem 4.2) spatial Burkholder–Davis–Gundy and Sobolev maximal $L^p$ moment
estimate for stopped damped one-dimensional Dirichlet reaction–diffusion mild stochastic
convolutions in `RDStateSpace r` ($C([0, 1]; \mathbb{R}^r)$ equipped with the $\ell^2$-supremum
norm), proved via Da Prato–Zabczyk stochastic factorization, Dirichlet sine Fourier partial sums,
Hölder's inequality against the one-dimensional Dirichlet heat kernel, Fatou's lemma, Tonelli's
theorem, and the all-exponent Hilbert-space BDG inequality.

## Main results

- `PaperLib.ProbabilityTheory.rdMildConv_spatial_bdg`: for `r > 0` and `α ∈ (0, 1 / 4)`, there
  exists `p_star ≥ 2` such that for all `p ≥ p_star` and `T > 0`, there exists `C_cerrai > 0`
  controlling `E[(sup_{t ≤ τ} ‖Γ t‖) ^ p]` by
  `C_cerrai * (∫ s in Ioo 0 T, s ^ (-(2 * α + 1 / 2)) * exp (-2 * lam * s)) ^ (p / 2) * E[M_Φ ^ p]`
  for every stopped damped reaction–diffusion mild convolution `Γ` of a strongly progressive
  integrand `Φ` bounded by `M_Φ` on `(0, τ]`.

## References

- S. Cerrai, *Stochastic reaction-diffusion systems with multiplicative noise and non-Lipschitz
  reaction term*, Probab. Theory Relat. Fields **125** (2003), 271–304,
  https://doi.org/10.1007/s00440-002-0230-6.
- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, https://doi.org/10.1017/cbo9781107295513.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology lp

namespace PaperLib.ProbabilityTheory

/-! ### 1. Elementary Helpers: Measurability, Reduction, and Kernel Integrals -/

section Helpers

private abbrev l2Space : Type := lp (fun _ : ℕ ↦ ℝ) 2

private abbrev l2Basis : HilbertBasis ℕ ℝ l2Space :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ l2Space)

private abbrev proj01 (ξ : ℝ) : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one ξ

private lemma continuous_proj01 : Continuous proj01 := continuous_projIcc (h := zero_le_one)

private lemma l2Basis_repr_eq (x : l2Space) : l2Basis.repr x = x := rfl

private lemma inner_l2Basis_left (x : l2Space) (k : ℕ) : ⟪l2Basis k, x⟫_ℝ = (x : ℕ → ℝ) k := by
  rw [← l2Basis.repr_apply_apply x k, l2Basis_repr_eq]

private lemma inner_l2Basis_eq (x : l2Space) (k : ℕ) : ⟪x, l2Basis k⟫_ℝ = (x : ℕ → ℝ) k := by
  rw [real_inner_comm, inner_l2Basis_left]

private lemma innerSL_l2Basis_apply (k : ℕ) (x : l2Space) :
    innerSL ℝ (l2Basis k) x = (x : ℕ → ℝ) k := inner_l2Basis_left x k

private def cerraiHolderExp (α p : ℝ) : ℝ :=
  (p / (p - 1)) * (α - 1) - ((p / (p - 1)) - 1) / 2

private def cerraiHolderConst (α p T : ℝ) : ℝ :=
  let q := p / (p - 1); let γ := cerraiHolderExp α p
  (Real.sin (α * Real.pi) / Real.pi) *
    ((Real.sqrt 2) ^ (q - 1) * (T ^ (γ + 1) / (γ + 1))) ^ (1 / q)

private def rdTimeKernel (α lam T : ℝ) : ℝ :=
  ∫ s in Ioo (0 : ℝ) T, s ^ (-(2 * α + 1 / 2)) * Real.exp (-2 * lam * s)

private lemma cerraiHolderExp_gt_neg_one {α p : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 4))
    (hp : 2 / α ≤ p) : -1 < cerraiHolderExp α p := by
  have hp_gt8 : 8 < p := ((lt_div_iff₀ hα.1).mpr (by linarith [hα.2])).trans_le hp
  have hp1 : 0 < p - 1 := by linarith
  have h2le : 2 ≤ p * α := by linarith [(div_le_iff₀ hα.1).mp hp]
  have hγ1 : cerraiHolderExp α p + 1 = (p * α - 3 / 2) / (p - 1) := by
    dsimp only [cerraiHolderExp]; field_simp [hp1.ne']; ring
  linarith [div_pos (by linarith : (0 : ℝ) < p * α - 3 / 2) hp1]

private lemma cerraiHolderConst_pos {α p T : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 4))
    (hp : 2 / α ≤ p) (hT : 0 < T) : 0 < cerraiHolderConst α p T := by
  have hsin : 0 < Real.sin (α * Real.pi) / Real.pi :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hα.1 Real.pi_pos)
      (by nlinarith [hα.2, Real.pi_pos])) Real.pi_pos
  have hγ1 : 0 < cerraiHolderExp α p + 1 := by linarith [cerraiHolderExp_gt_neg_one hα hp]
  exact mul_pos hsin (Real.rpow_pos_of_pos
    (mul_pos (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr two_pos) _)
      (div_pos (Real.rpow_pos_of_pos hT _) hγ1)) _)

private lemma rdTimeKernel_nonneg (α lam T : ℝ) : 0 ≤ rdTimeKernel α lam T :=
  setIntegral_nonneg measurableSet_Ioo fun _ hs ↦
    mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.exp_pos _).le

private lemma sineFourierMode_apply_eq (k : ℕ) (ξ : unitInterval) :
    sineFourierMode k ξ = dirichletSineMode k ξ := by
  let g : C(unitInterval, ℝ) := ⟨dirichletSineMode k, continuous_dirichletSineMode k⟩
  have hmap : sineFourierMap g = sineFourierMap (sineFourierMode k) := by
    rw [sineFourierMap_sineFourierMode]; ext j
    rw [sineFourierMap_apply, show (∫ ζ in Ioo (0 : ℝ) 1,
      g (proj01 ζ) * dirichletSineMode j (proj01 ζ)) = if k = j then 1 else 0 from
      integral_dirichletSineMode_mul k j]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [lp.single_apply, Ne.symm hkj, hkj]
  exact congrArg (fun f : C(unitInterval, ℝ) ↦ f ξ) (injective_sineFourierMap hmap).symm

private lemma dirichletHeatKernel_symm (t : ℝ) (ξ η : unitInterval) :
    dirichletHeatKernel t ξ η = dirichletHeatKernel t η ξ := by
  simp only [dirichletHeatKernel_def]; congr 1; funext k; ring

private lemma isNormalCylindricalBrownian_coord {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {r : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ (fun q : Fin r × ℕ ↦ W q.1 q.2) P) (i : Fin r) :
    IsNormalCylindricalBrownian ℱ (W i) P :=
  ⟨hW.isProbabilityMeasure,
    hW.isCylindricalPreBrownian.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2,
    fun k ω ↦ hW.continuous_path (i, k) ω,
    hW.iIndepFun.precomp fun _ _ h ↦ (Prod.mk.inj h).2,
    fun _ h1 h2 ↦ hW.measurableSet_zero_of_null h1 h2, hW.isRightContinuous⟩

private lemma measurable_stop_of_bdd {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {τ : Ω → ℝ≥0}
    (hτ_le : ∀ ω, τ ω ≤ T) (hτ_meas : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) :
    Measurable τ := by
  refine measurable_of_Iic fun t ↦ ?_
  by_cases ht : t ≤ T
  · exact ℱ.le t _ (hτ_meas t ht)
  · rw [show τ ⁻¹' Iic t = Set.univ by ext ω; simp [(hτ_le ω).trans (le_of_not_ge ht)]]
    exact MeasurableSet.univ

private lemma measurable_sSup_norm_Iic_stop {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {Γ : ℝ≥0 → Ω → E} {τ : Ω → ℝ≥0}
    (hΓ_adapt : StronglyAdapted ℱ Γ) (hΓ_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Γ t ω))
    (hτ_le : ∀ ω, τ ω ≤ T) (hτ_meas : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) :
    Measurable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Γ t ω‖) '' Iic (τ ω))) := by
  have hτ_m : Measurable τ := measurable_stop_of_bdd hτ_le hτ_meas
  refine measurable_of_Ioi fun c ↦ ?_
  have hset : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Γ t ω‖) '' Iic (τ ω))) ⁻¹' Ioi c =
      ⋃ q : {q : ℚ // 0 ≤ q},
        {ω | (q.1 : ℝ).toNNReal ≤ τ ω ∧ c < ‖Γ (q.1 : ℝ).toNNReal ω‖} := by
    ext ω
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq, Subtype.exists]
    have hcomp : IsCompact (Iic (τ ω)) := by rw [← Set.Icc_bot]; exact isCompact_Icc
    have hne : ((fun t : ℝ≥0 ↦ ‖Γ t ω‖) '' Iic (τ ω)).Nonempty :=
      ⟨‖Γ 0 ω‖, 0, Set.mem_Iic.mpr (zero_le (a := τ ω)), rfl⟩
    have hbdd : BddAbove ((fun t : ℝ≥0 ↦ ‖Γ t ω‖) '' Iic (τ ω)) :=
      (hcomp.image (hΓ_cont ω).norm).bddAbove
    constructor
    · intro hlt
      obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hc⟩ := (lt_csSup_iff hbdd hne).mp hlt
      by_cases ht₀0 : t₀ = 0
      · subst ht₀0; exact ⟨0, le_rfl, by simp, by simpa using hc⟩
      · have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht₀0)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
          (((hΓ_cont ω).norm).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hc))
        obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (max_lt ht₀_pos (sub_lt_self (t₀ : ℝ) hδ_pos))
        have hq_pos : (0 : ℝ) < (q : ℝ) := (le_max_left _ _).trans_lt hq_lo
        have hq_le_t₀ : (q : ℝ).toNNReal ≤ t₀ := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_pos.le]; exact hq_hi.le
        have hdist : dist ((q : ℝ).toNNReal) t₀ < δ := by
          rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_pos.le,
            abs_of_neg (sub_neg.mpr hq_hi), neg_sub]
          linarith [(le_max_right _ _).trans_lt hq_lo]
        exact ⟨q, by exact_mod_cast hq_pos.le, hq_le_t₀.trans ht₀, hδ hdist⟩
    · rintro ⟨q, _, hq_le, hq_gt⟩
      exact hq_gt.trans_le (le_csSup hbdd ⟨(q : ℝ).toNNReal, hq_le, rfl⟩)
  rw [hset]
  refine MeasurableSet.iUnion fun q ↦ ?_
  have h1 : MeasurableSet {ω | (q.1 : ℝ).toNNReal ≤ τ ω} := hτ_m measurableSet_Ici
  exact h1.inter ((((hΓ_adapt (q.1 : ℝ).toNNReal).mono (ℱ.le _)).norm.measurable) measurableSet_Ioi)

private lemma rpow_sSup_rdStateSpace_le_sum {r : ℕ} {p : ℝ} (hp : 0 < p)
    {τ : ℝ≥0} {Γ : ℝ≥0 → RDStateSpace r} (hΓ_cont : Continuous Γ) :
    (sSup ((fun t : ℝ≥0 ↦ ‖Γ t‖) '' Iic τ)) ^ p ≤
      (r : ℝ) ^ p * ∑ i : Fin r, (sSup ((fun t : ℝ≥0 ↦ ‖(Γ t).ofLp i‖) '' Iic τ)) ^ p := by
  let S := sSup ((fun t : ℝ≥0 ↦ ‖Γ t‖) '' Iic τ)
  let Si : Fin r → ℝ := fun i ↦ sSup ((fun t : ℝ≥0 ↦ ‖(Γ t).ofLp i‖) '' Iic τ)
  have hcomp : IsCompact (Iic τ) := by rw [← Set.Icc_bot]; exact isCompact_Icc
  have hS_nn : 0 ≤ S := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  have hSi_nn : ∀ i, 0 ≤ Si i := fun i ↦ Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  have hS_le_sum : S ≤ ∑ i : Fin r, Si i := by
    refine csSup_le ⟨‖Γ 0‖, 0, Set.mem_Iic.mpr (zero_le (a := τ)), rfl⟩ fun _ ⟨t, ht, hEq⟩ ↦
      hEq ▸ ?_
    have hnorm_le : ‖Γ t‖ ≤ ∑ i : Fin r, ‖(Γ t).ofLp i‖ := by
      have hsq : ‖Γ t‖ ^ 2 ≤ (∑ i : Fin r, ‖(Γ t).ofLp i‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
      have hsum_nn : 0 ≤ ∑ i : Fin r, ‖(Γ t).ofLp i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      nlinarith [norm_nonneg (Γ t), sq_nonneg (‖Γ t‖ - ∑ i : Fin r, ‖(Γ t).ofLp i‖)]
    refine hnorm_le.trans (Finset.sum_le_sum fun i _ ↦ le_csSup (hcomp.image
      (((PiLp.continuous_apply 2 (fun _ : Fin r ↦ C(unitInterval, ℝ)) i).comp
        hΓ_cont).norm)).bddAbove ⟨t, ht, rfl⟩)
  set sumP : ℝ := ∑ i : Fin r, Si i ^ p
  have hsumP_nn : 0 ≤ sumP := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hSi_nn i) _
  have hsum_le : ∑ i : Fin r, Si i ≤ (r : ℝ) * sumP ^ (1 / p) := by
    calc ∑ i : Fin r, Si i ≤ ∑ _i : Fin r, sumP ^ (1 / p) := Finset.sum_le_sum fun i _ ↦ by
          have hi : Si i ^ p ≤ sumP :=
            Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (hSi_nn j) p) (Finset.mem_univ i)
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (hSi_nn i) p) hi
            (by positivity : 0 ≤ 1 / p)
          rwa [← Real.rpow_mul (hSi_nn i), mul_one_div_cancel hp.ne', Real.rpow_one] at h1
      _ = (r : ℝ) * sumP ^ (1 / p) := by simp
  refine (Real.rpow_le_rpow hS_nn (hS_le_sum.trans hsum_le) hp.le).trans_eq ?_
  rw [Real.mul_rpow (Nat.cast_nonneg r) (Real.rpow_nonneg hsumP_nn _),
    ← Real.rpow_mul hsumP_nn, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma ennreal_rpow_liminf_eq {p : ℝ} (hp : 0 < p) (f : ℕ → ℝ≥0∞) :
    (Filter.liminf f atTop) ^ p = Filter.liminf (fun n ↦ f n ^ p) atTop := by
  let e : ℝ≥0∞ ≃o ℝ≥0∞ :=
    { toFun := fun x ↦ x ^ p, invFun := fun x ↦ x ^ (1 / p)
      left_inv := fun x ↦ by
        dsimp only; rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
      right_inv := fun x ↦ by
        dsimp only; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
      map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ by
        change a ^ p ≤ b ^ p at h
        have h' := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1 / p)
        rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
          ENNReal.rpow_one, ENNReal.rpow_one] at h', fun h ↦ ENNReal.rpow_le_rpow h hp.le⟩ }
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat]
  change e (⨆ n, ⨅ i, ⨅ (_ : i ≥ n), f i) = ⨆ n, ⨅ i, ⨅ (_ : i ≥ n), e (f i)
  simp_rw [map_iSup e, map_iInf e]

private lemma aemeasurable_dirichletHeatKernel_prod {t : ℝ} (ξ : unitInterval) :
    AEMeasurable (fun q : ℝ × ℝ ↦ dirichletHeatKernel (t - q.1) ξ (proj01 q.2))
      ((volume.restrict (Ioo (0 : ℝ) t)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have hpart : ∀ N : ℕ, AEMeasurable (fun q : ℝ × ℝ ↦ ∑ k ∈ Finset.range N,
      Real.exp (-dirichletEigenvalue k * (t - q.1)) *
        dirichletSineMode k ξ * dirichletSineMode k (proj01 q.2))
      ((volume.restrict (Ioo (0 : ℝ) t)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := fun N ↦
    (Finset.measurable_sum _ fun k _ ↦ (((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_fst))).mul continuous_const).mul
      ((continuous_dirichletSineMode k).comp (continuous_proj01.comp continuous_snd))).measurable
      ).aemeasurable
  refine aemeasurable_of_tendsto_metrizable_ae' hpart ?_
  have hmem : ∀ᵐ q ∂((volume.restrict (Ioo (0 : ℝ) t)).prod (volume.restrict (Ioo (0 : ℝ) 1))),
      q.1 ∈ Ioo (0 : ℝ) t := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact Eventually.of_forall fun _ ↦ hs
  filter_upwards [hmem] with q hq
  rw [dirichletHeatKernel_def]
  exact (summable_dirichletHeatKernel_series (sub_pos.mpr hq.2) ξ
    (proj01 q.2)).hasSum.tendsto_sum_nat

private lemma lintegral_heatKernel_rpow_le {α p T t : ℝ} (hp : 1 < p)
    (hγ : -1 < cerraiHolderExp α p) (ht0 : 0 < t) (htT : t ≤ T) (ξ : unitInterval) :
    let q := p / (p - 1); let γ := cerraiHolderExp α p
    ∫⁻ q_pt : ℝ × ℝ, (ENNReal.ofReal ((t - q_pt.1) ^ (α - 1) *
        dirichletHeatKernel (t - q_pt.1) ξ (proj01 q_pt.2))) ^ q
      ∂((volume.restrict (Ioo (0 : ℝ) t)).prod (volume.restrict (Ioo (0 : ℝ) 1))) ≤
      ENNReal.ofReal ((Real.sqrt 2) ^ (q - 1) * (T ^ (γ + 1) / (γ + 1))) := by
  intro q γ
  have hq_gt1 : 1 < q := by dsimp only [q]; rw [one_lt_div (sub_pos.mpr hp)]; linarith
  have hq0 : 0 < q := zero_lt_one.trans hq_gt1
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq_gt1
  have hγ1 : 0 < γ + 1 := by linarith
  let G : ℝ → ℝ → ℝ := fun s η ↦ dirichletHeatKernel (t - s) ξ (proj01 η)
  have hmeas : AEMeasurable (fun q_pt : ℝ × ℝ ↦
      (ENNReal.ofReal ((t - q_pt.1) ^ (α - 1) * G q_pt.1 q_pt.2)) ^ q)
      ((volume.restrict (Ioo (0 : ℝ) t)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
    ((((measurable_const.sub measurable_fst).pow_const (α - 1)).aemeasurable.mul
      (aemeasurable_dirichletHeatKernel_prod ξ)).ennreal_ofReal).pow_const q
  rw [lintegral_prod _ hmeas]
  have hinner : ∀ s ∈ Ioo (0 : ℝ) t,
      ∫⁻ η in Ioo (0 : ℝ) 1, (ENNReal.ofReal ((t - s) ^ (α - 1) * G s η)) ^ q ≤
        ENNReal.ofReal ((Real.sqrt 2) ^ (q - 1)) * ENNReal.ofReal ((t - s) ^ γ) := by
    intro s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hker_le : ∀ η : ℝ, (ENNReal.ofReal ((t - s) ^ (α - 1) * G s η)) ^ q ≤
        ENNReal.ofReal ((Real.sqrt 2) ^ (q - 1) * (t - s) ^ γ) * ENNReal.ofReal (G s η) := by
      intro η
      have hG_nn : 0 ≤ G s η := dirichletHeatKernel_nonneg hts ξ (proj01 η)
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hts.le _) hG_nn) hq0.le,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
          (Real.rpow_nonneg hts.le _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.mul_rpow (Real.rpow_nonneg hts.le _) hG_nn, ← Real.rpow_mul hts.le]
      have hGq : G s η ^ q = G s η ^ (q - 1) * G s η := by
        conv_lhs => rw [show q = (q - 1) + 1 by ring]
        by_cases hG0 : G s η = 0
        · simp [hG0, Real.zero_rpow hq0.ne', Real.zero_rpow hqm1.ne']
        · rw [Real.rpow_add (lt_of_le_of_ne hG_nn (Ne.symm hG0)), Real.rpow_one]
      have hGq_le : G s η ^ (q - 1) ≤ (Real.sqrt 2) ^ (q - 1) * (t - s) ^ (-(q - 1) / 2) := by
        refine (Real.rpow_le_rpow hG_nn (dirichletHeatKernel_le_rpow hts ξ (proj01 η))
          hqm1.le).trans_eq ?_
        rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg hts.le _),
          ← Real.rpow_mul hts.le]; congr 2; ring
      have hpow : (t - s) ^ ((α - 1) * q) * (t - s) ^ (-(q - 1) / 2) = (t - s) ^ γ := by
        rw [← Real.rpow_add hts]; congr 1; dsimp only [γ, cerraiHolderExp, q]; ring
      calc (t - s) ^ ((α - 1) * q) * G s η ^ q
          ≤ (t - s) ^ ((α - 1) * q) *
              (((Real.sqrt 2) ^ (q - 1) * (t - s) ^ (-(q - 1) / 2)) * G s η) := by rw [hGq]; gcongr
        _ = (Real.sqrt 2) ^ (q - 1) * (t - s) ^ γ * G s η := by rw [← hpow]; ring
    have hintG : IntegrableOn (G s) (Ioo (0 : ℝ) 1) :=
      integrableOn_projIcc_continuous
        ((continuous_dirichletHeatKernel_of_pos hts).comp (continuous_const.prodMk continuous_id))
    calc ∫⁻ η in Ioo (0 : ℝ) 1, (ENNReal.ofReal ((t - s) ^ (α - 1) * G s η)) ^ q
        ≤ ENNReal.ofReal ((Real.sqrt 2) ^ (q - 1) * (t - s) ^ γ) *
            ENNReal.ofReal (∫ η in Ioo (0 : ℝ) 1, G s η) := by
          refine (lintegral_mono hker_le).trans_eq ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ofReal_integral_eq_lintegral_ofReal
            hintG (Eventually.of_forall fun η ↦ dirichletHeatKernel_nonneg hts ξ (proj01 η))]
      _ ≤ ENNReal.ofReal ((Real.sqrt 2) ^ (q - 1) * (t - s) ^ γ) * ENNReal.ofReal 1 := by
          gcongr; exact integral_dirichletHeatKernel_le_one hts ξ
      _ = ENNReal.ofReal ((Real.sqrt 2) ^ (q - 1)) * ENNReal.ofReal ((t - s) ^ γ) := by
          rw [ENNReal.ofReal_one, mul_one,
            ENNReal.ofReal_mul (Real.rpow_nonneg (Real.sqrt_nonneg _) _)]
  have hsub_int : ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ γ) =
      ENNReal.ofReal (t ^ (γ + 1) / (γ + 1)) := by
    have hint_sub : IntegrableOn (fun s : ℝ ↦ (t - s) ^ γ) (Ioo (0 : ℝ) t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mp (by
        simpa [sub_zero, sub_self] using
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) hγ).comp_sub_left t).symm)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sub
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
        Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)]
    congr 1
    have hval : ∫ s in (0 : ℝ)..t, (t - s) ^ γ = ∫ u in (0 : ℝ)..t, u ^ γ := by
      simpa [sub_zero, sub_self] using
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ γ) t (a := 0) (b := t)
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht0.le,
      hval, integral_rpow (Or.inl hγ), Real.zero_rpow hγ1.ne', sub_zero]
  calc ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ η in Ioo (0 : ℝ) 1,
        (ENNReal.ofReal ((t - s) ^ (α - 1) * G s η)) ^ q
      ≤ ENNReal.ofReal ((Real.sqrt 2) ^ (q - 1)) * ENNReal.ofReal (t ^ (γ + 1) / (γ + 1)) := by
        refine (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hinner)).trans_eq ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hsub_int]
    _ ≤ ENNReal.ofReal ((Real.sqrt 2) ^ (q - 1) * (T ^ (γ + 1) / (γ + 1))) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.sqrt_nonneg _) _)]
        refine ENNReal.ofReal_le_ofReal ?_; gcongr

private lemma integral_rpow_exp_sub_le {α lam T s : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) (1 / 4)) (hlam : 0 ≤ lam) (hs0 : 0 < s) (hsT : s ≤ T) :
    IntegrableOn (fun u : ℝ ↦ (s - u) ^ (-(2 * α + 1 / 2)) * Real.exp (-2 * lam * (s - u)))
      (Ioo 0 s) volume ∧
    ∫ u in Ioo (0 : ℝ) s, (s - u) ^ (-(2 * α + 1 / 2)) * Real.exp (-2 * lam * (s - u)) ≤
      rdTimeKernel α lam T := by
  have hintT : IntegrableOn (fun r : ℝ ↦ r ^ (-(2 * α + 1 / 2)) * Real.exp (-2 * lam * r))
      (Ioo 0 T) volume := by
    have hdom : IntegrableOn (fun r : ℝ ↦ r ^ (-(2 * α + 1 / 2))) (Ioo 0 T) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (hs0.trans_le hsT).le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [hα.2]))
    refine hdom.mono' ((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hr.1.le _)
      (Real.exp_le_one_iff.mpr (by nlinarith [hr.1]))
  have hints_ii : IntervalIntegrable
      (fun r : ℝ ↦ r ^ (-(2 * α + 1 / 2)) * Real.exp (-2 * lam * r)) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs0.le).mpr
      (hintT.mono_set (Ioo_subset_Ioo_right hsT))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hs0.le).mp
    (by simpa [sub_zero, sub_self] using (hints_ii.comp_sub_left s).symm), ?_⟩
  have heq : ∫ u in Ioo (0 : ℝ) s, (s - u) ^ (-(2 * α + 1 / 2)) * Real.exp (-2 * lam * (s - u)) =
      ∫ r in Ioo (0 : ℝ) s, r ^ (-(2 * α + 1 / 2)) * Real.exp (-2 * lam * r) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs0.le,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs0.le]
    simpa [sub_zero, sub_self] using intervalIntegral.integral_comp_sub_left
      (fun r : ℝ ↦ r ^ (-(2 * α + 1 / 2)) * Real.exp (-2 * lam * r)) s (a := 0) (b := s)
  rw [heq]
  exact setIntegral_mono_set hintT ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
    mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.exp_pos _).le)
    (Eventually.of_forall (Ioo_subset_Ioo_right hsT))

end Helpers

/-! ### 2. Componentwise Multiplication Operator and Mild Convolution Bridge -/

section MultiplicationOperator

private def rdMulOp (u : C(unitInterval, ℝ)) : C(unitInterval, ℝ) →L[ℝ] l2Space :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ sineFourierMap (u * v)
      map_add' := fun v w ↦ by rw [mul_add, map_add]
      map_smul' := fun c v ↦ by rw [mul_smul_comm, map_smul, RingHom.id_apply] }
    ‖u‖ fun v ↦ (norm_sineFourierMap_apply_le (u * v)).trans (norm_mul_le u v)

private lemma rdMulOp_apply (u v : C(unitInterval, ℝ)) : rdMulOp u v = sineFourierMap (u * v) := rfl

private lemma norm_rdMulOp_le (u : C(unitInterval, ℝ)) : ‖rdMulOp u‖ ≤ ‖u‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg u) _

private lemma isSymmetricOnBasis_rdMulOp (u : C(unitInterval, ℝ)) :
    IsSymmetricOnBasis l2Basis sineFourierMode (rdMulOp u) := by
  rw [isSymmetricOnBasis_iff]; intro j k
  rw [inner_l2Basis_eq, real_inner_comm, inner_l2Basis_eq,
    rdMulOp_apply, rdMulOp_apply, sineFourierMap_apply, sineFourierMap_apply]
  refine setIntegral_congr_fun measurableSet_Ioo fun ξ _ ↦ ?_
  simp only [ContinuousMap.mul_apply, sineFourierMode_apply_eq]; ring

private lemma rdMulOp_sineFourierMode_eq {r : ℕ} (x : RDStateSpace r) (i : Fin r) (k : ℕ) :
    rdMulOp (x.ofLp i) (sineFourierMode k) = rdSineCouplingVec x i k := by
  ext j; rw [rdMulOp_apply, sineFourierMap_apply, rdSineCouplingVec_apply]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
    simp only [ContinuousMap.mul_apply, sineFourierMode_apply_eq]

private lemma continuous_rdMulOp_eval {r : ℕ} (i : Fin r) (j : ℕ) :
    Continuous (fun x : RDStateSpace r ↦ rdMulOp (x.ofLp i) (sineFourierMode j)) :=
  sineFourierMap.continuous.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ C(unitInterval, ℝ)) i).mul continuous_const)

private lemma isMildStochasticConv_sineFourierMap {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {r : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {lam : ℝ} {Φ Γ : ℝ≥0 → Ω → RDStateSpace r}
    (hΓ : IsReactionDiffusionMildConv ℱ P W lam Φ Γ) (i : Fin r) :
    IsMildStochasticConv ℱ P (W i) l2Basis dirichletEigenvalue sineFourierMode lam
      (fun s ω ↦ rdMulOp ((Φ s ω).ofLp i)) (fun t ω ↦ sineFourierMap ((Γ t ω).ofLp i)) := by
  rcases isReactionDiffusionMildConv_iff.mp hΓ with ⟨hΓ_adapt, hΓ_cont, hΓ0, hΓ_wiener⟩
  rw [isMildStochasticConv_iff]
  have hmap_cont : Continuous (fun x : RDStateSpace r ↦ sineFourierMap (x.ofLp i)) :=
    sineFourierMap.continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin r ↦ C(unitInterval, ℝ)) i)
  refine ⟨fun t ↦ hmap_cont.comp_stronglyMeasurable (hΓ_adapt t),
    fun ω ↦ hmap_cont.comp (hΓ_cont ω), fun ω ↦ by simp [hΓ0 ω], fun t k ↦ ?_⟩
  obtain ⟨J, hJ_ae, hJ_wiener⟩ := hΓ_wiener i t k
  refine ⟨J, ?_, ?_⟩
  · convert hJ_wiener using 2; funext ω; rw [rdMulOp_sineFourierMode_eq]
  · filter_upwards [hJ_ae] with ω hω
    rw [inner_l2Basis_eq, sineFourierMap_apply]; exact hω

private lemma integrableOn_factorizationOp_integrand {p α lam T t : ℝ} (hp : 1 < p)
    (hα0 : 1 / p < α) (hlam : 0 ≤ lam) (ht0 : 0 < t) (htT : t ≤ T)
    {f : ℝ → l2Space} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_lp : IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume) :
    let hev := (isSpectralEmbedding_iff.mp isSpectralEmbedding_sineFourier).1.nonneg_at
    IntegrableOn (fun s ↦ (t - s) ^ (α - 1) • (Real.exp (-lam * (t - s)) •
      l2Basis.spectralSemigroupOp dirichletEigenvalue hev (t - s) (f s))) (Ioo 0 t) volume := by
  intro hev
  refine ((integrableOn_rpow_sub_mul_norm_and_le hp hα0 ht0
    (hf_meas.mono_set (Ioo_subset_Ioo_right htT))
    (hf_lp.mono_set (Ioo_subset_Ioo_right htT))).1).mono' ?_
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
  · refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun N s ↦ (t - s) ^ (α - 1) •
      (Real.exp (-lam * (t - s)) • ∑ k ∈ Finset.range N,
        (Real.exp (-dirichletEigenvalue k * max (t - s) 0) * l2Basis.repr (f s) k) • l2Basis k))
      (fun N ↦ (((measurable_const.sub measurable_id).pow_const (α - 1)).aestronglyMeasurable).smul
        (((Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_const.sub measurable_id))).aestronglyMeasurable).smul
          (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
            (((Real.continuous_exp.measurable.comp (measurable_const.mul
              ((measurable_const.sub measurable_id).max measurable_const))).aestronglyMeasurable
              ).mul (((innerSL ℝ (l2Basis k)).continuous.comp_aestronglyMeasurable
                (hf_meas.mono_set (Ioo_subset_Ioo_right htT))).congr
                (Eventually.of_forall fun _ ↦ innerSL_l2Basis_apply k _))).smul
              aestronglyMeasurable_const))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
    refine (((l2Basis.tendsto_galerkinProj _).const_smul _).const_smul _).congr fun N ↦ ?_
    congr 2; rw [l2Basis.galerkinProj_eq_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [l2Basis.repr_spectralSemigroupOp]
  · have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
    have hexp : Real.exp (-lam * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsem : ‖l2Basis.spectralSemigroupOp dirichletEigenvalue hev (t - s) (f s)‖ ≤ ‖f s‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans <| (mul_le_mul_of_nonneg_right
        (l2Basis.norm_spectralSemigroupOp_le_one dirichletEigenvalue hev (t - s))
        (norm_nonneg _)).trans_eq (one_mul _)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hts _),
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) hexp).trans hsem) (Real.rpow_nonneg hts _)

end MultiplicationOperator

/-! ### 3. Deterministic Hölder Step, Fourier Partial Sums, and BDG Estimate -/

section SpatialBdgCore

private def sinePartialSum {Ω : Type*} (Z : ℝ≥0 → Ω → l2Space)
    (N : ℕ) (s : ℝ) (ω : Ω) (ξ : unitInterval) : ℝ :=
  ∑ k ∈ Finset.range N, (Z s.toNNReal ω : ℕ → ℝ) k * dirichletSineMode k ξ

private lemma deterministic_holder_partialSum_bound {Ω : Type*} {α p lam T : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) (1 / 4)) (hp : 1 < p) (hα0 : 1 / p < α)
    (hγ : -1 < cerraiHolderExp α p) (hlam : 0 ≤ lam) (hT : 0 < T)
    {u : C(unitInterval, ℝ)} {Z : ℝ≥0 → Ω → l2Space} {ω : Ω} {t : ℝ≥0} (htT : (t : ℝ) ≤ T)
    (hZ_meas : AEStronglyMeasurable (fun s : ℝ ↦ Z s.toNNReal ω) (volume.restrict (Ioo 0 T)))
    (hZ_lp : IntegrableOn (fun s : ℝ ↦ ‖Z s.toNNReal ω‖ ^ p) (Ioo 0 T) volume)
    (hfac : sineFourierMap u = (Real.sin (α * Real.pi) / Real.pi) •
      factorizationOp l2Basis dirichletEigenvalue
        (isSpectralEmbedding_iff.mp isSpectralEmbedding_sineFourier).1.nonneg_at
        α lam (fun s ↦ Z s.toNNReal ω) (t : ℝ))
    (N : ℕ) (ξ : unitInterval) :
    ENNReal.ofReal |∑ k ∈ Finset.range N, (sineFourierMap u : ℕ → ℝ) k * dirichletSineMode k ξ| ≤
      ENNReal.ofReal (cerraiHolderConst α p T) *
        (∫⁻ s in Ioo (0 : ℝ) T, ∫⁻ η in Ioo (0 : ℝ) 1,
          ‖sinePartialSum Z N s ω (proj01 η)‖ₑ ^ p) ^ (1 / p) := by
  by_cases ht0 : t = 0
  · subst ht0; simp [show sineFourierMap u = 0 by simpa [factorizationOp_zero] using hfac]
  have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
  have hsin_pos : 0 < Real.sin (α * Real.pi) / Real.pi :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hα.1 Real.pi_pos)
      (by nlinarith [hα.2, Real.pi_pos])) Real.pi_pos
  have hint_fac := integrableOn_factorizationOp_integrand hp hα0 hlam ht_pos htT hZ_meas hZ_lp
  have hcoord : ∀ k : ℕ, (sineFourierMap u : ℕ → ℝ) k =
      (Real.sin (α * Real.pi) / Real.pi) * ∫ s in Ioo (0 : ℝ) (t : ℝ),
        (t - s) ^ (α - 1) * Real.exp (-lam * (t - s)) *
          Real.exp (-dirichletEigenvalue k * (t - s)) * (Z s.toNNReal ω : ℕ → ℝ) k := fun k ↦ by
    rw [← inner_l2Basis_eq, hfac, real_inner_smul_left, factorizationOp_apply]
    congr 1; rw [real_inner_comm]
    change (innerSL ℝ (l2Basis k)) _ = _
    rw [← (innerSL ℝ (l2Basis k)).integral_comp_comm hint_fac]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    simp only [innerSL_apply_apply, real_inner_smul_right]
    rw [inner_l2Basis_left, ← l2Basis_repr_eq (l2Basis.spectralSemigroupOp _ _ _ _),
      l2Basis.repr_spectralSemigroupOp, max_eq_left (sub_nonneg.mpr hs.2.le), l2Basis_repr_eq]
    ring
  let g_in : ℝ → ℝ → ℝ := fun s η ↦
    dirichletHeatKernel (t - s) ξ (proj01 η) * sinePartialSum Z N s ω (proj01 η)
  have hkern_eq : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ),
      (∑ k ∈ Finset.range N, Real.exp (-dirichletEigenvalue k * (t - s)) *
        (Z s.toNNReal ω : ℕ → ℝ) k * dirichletSineMode k ξ) =
      ∫ η in Ioo (0 : ℝ) 1, g_in s η := by
    intro s hs
    have hts : 0 < (t : ℝ) - s := sub_pos.mpr hs.2
    rw [show ∫ η in Ioo (0 : ℝ) 1, g_in s η =
        ∑ k ∈ Finset.range N, ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - s) ξ (proj01 η) *
          ((Z s.toNNReal ω : ℕ → ℝ) k * dirichletSineMode k (proj01 η)) by
      dsimp only [g_in]; simp_rw [sinePartialSum, Finset.mul_sum]
      refine integral_finsetSum _ fun k _ ↦ integrableOn_projIcc_continuous
        (φ := fun η : unitInterval ↦ dirichletHeatKernel (t - s) ξ η *
          ((Z s.toNNReal ω : ℕ → ℝ) k * dirichletSineMode k η))
        (((continuous_dirichletHeatKernel_of_pos hts).comp
          (continuous_const.prodMk continuous_id)).mul
          (continuous_const.mul (continuous_dirichletSineMode k)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrew : ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - s) ξ (proj01 η) *
          ((Z s.toNNReal ω : ℕ → ℝ) k * dirichletSineMode k (proj01 η)) =
        (Z s.toNNReal ω : ℕ → ℝ) k * ∫ η in Ioo (0 : ℝ) 1,
          dirichletSineMode k (proj01 η) * dirichletHeatKernel (t - s) (proj01 η) ξ := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by rw [dirichletHeatKernel_symm]; ring
    rw [hrew, integral_dirichletSineMode_mul_heatKernel k hts ξ]; ring
  have hsum_eq : ∑ k ∈ Finset.range N, (sineFourierMap u : ℕ → ℝ) k * dirichletSineMode k ξ =
      (Real.sin (α * Real.pi) / Real.pi) * ∫ s in Ioo (0 : ℝ) (t : ℝ),
        (t - s) ^ (α - 1) * Real.exp (-lam * (t - s)) * ∫ η in Ioo (0 : ℝ) 1, g_in s η := by
    have hterm_s_int : ∀ k : ℕ, IntegrableOn (fun s : ℝ ↦
        (t - s) ^ (α - 1) * Real.exp (-lam * (t - s)) *
          Real.exp (-dirichletEigenvalue k * (t - s)) * (Z s.toNNReal ω : ℕ → ℝ) k *
            dirichletSineMode k ξ) (Ioo 0 (t : ℝ)) volume := fun k ↦
      (((innerSL ℝ (l2Basis k)).integrable_comp hint_fac).mul_const (dirichletSineMode k ξ)).congr
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          simp only [innerSL_apply_apply, real_inner_smul_right]
          rw [inner_l2Basis_left, ← l2Basis_repr_eq (l2Basis.spectralSemigroupOp _ _ _ _),
            l2Basis.repr_spectralSemigroupOp, max_eq_left (sub_nonneg.mpr hs.2.le),
            l2Basis_repr_eq]; ring)
    calc ∑ k ∈ Finset.range N, (sineFourierMap u : ℕ → ℝ) k * dirichletSineMode k ξ
        = (Real.sin (α * Real.pi) / Real.pi) * ∑ k ∈ Finset.range N,
            ∫ s in Ioo (0 : ℝ) (t : ℝ), (t - s) ^ (α - 1) * Real.exp (-lam * (t - s)) *
              Real.exp (-dirichletEigenvalue k * (t - s)) * (Z s.toNNReal ω : ℕ → ℝ) k *
                dirichletSineMode k ξ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hcoord k, mul_assoc, ← integral_mul_const]
      _ = (Real.sin (α * Real.pi) / Real.pi) * ∫ s in Ioo (0 : ℝ) (t : ℝ),
            ∑ k ∈ Finset.range N, (t - s) ^ (α - 1) * Real.exp (-lam * (t - s)) *
              Real.exp (-dirichletEigenvalue k * (t - s)) * (Z s.toNNReal ω : ℕ → ℝ) k *
                dirichletSineMode k ξ := by
          rw [← integral_finsetSum _ fun k _ ↦ hterm_s_int k]
      _ = _ := congrArg _ (setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
            rw [← hkern_eq s hs, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [hsum_eq, abs_mul, abs_of_pos hsin_pos, ENNReal.ofReal_mul hsin_pos.le]
  set μ_t : Measure (ℝ × ℝ) :=
    (volume.restrict (Ioo (0 : ℝ) (t : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))
  set f₁ : ℝ × ℝ → ℝ≥0∞ := fun q_pt ↦
    ENNReal.ofReal ((t - q_pt.1) ^ (α - 1) * dirichletHeatKernel (t - q_pt.1) ξ (proj01 q_pt.2))
  set f₂ : ℝ × ℝ → ℝ≥0∞ := fun q_pt ↦ ‖sinePartialSum Z N q_pt.1 ω (proj01 q_pt.2)‖ₑ
  have hf₁_meas : AEMeasurable f₁ μ_t :=
    (((measurable_const.sub measurable_fst).pow_const (α - 1)).aemeasurable.mul
      (aemeasurable_dirichletHeatKernel_prod ξ)).ennreal_ofReal
  have hf₂_meas : AEMeasurable f₂ μ_t := by
    have hZ_t := (hZ_meas.mono_set (Ioo_subset_Ioo_right htT)).comp_fst
      (ν := volume.restrict (Ioo (0 : ℝ) 1))
    refine (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_).eNorm
    have hk : AEStronglyMeasurable (fun q_pt : ℝ × ℝ ↦ (Z q_pt.1.toNNReal ω : ℕ → ℝ) k) μ_t :=
      ((innerSL ℝ (l2Basis k)).continuous.comp_aestronglyMeasurable hZ_t).congr
        (Eventually.of_forall fun _ ↦ innerSL_l2Basis_apply k _)
    exact hk.mul (((continuous_dirichletSineMode k).comp
      (continuous_proj01.comp continuous_snd)).aestronglyMeasurable)
  have hstep1 : ENNReal.ofReal |∫ s in Ioo (0 : ℝ) (t : ℝ),
        (t - s) ^ (α - 1) * Real.exp (-lam * (t - s)) * ∫ η in Ioo (0 : ℝ) 1, g_in s η| ≤
      ∫⁻ q_pt, f₂ q_pt * f₁ q_pt ∂μ_t := by
    have hle1 : ENNReal.ofReal |∫ s in Ioo (0 : ℝ) (t : ℝ),
          (t - s) ^ (α - 1) * Real.exp (-lam * (t - s)) * ∫ η in Ioo (0 : ℝ) 1, g_in s η| ≤
        ∫⁻ s in Ioo (0 : ℝ) (t : ℝ),
          ‖(t - s) ^ (α - 1) * Real.exp (-lam * (t - s)) * ∫ η in Ioo (0 : ℝ) 1, g_in s η‖ₑ := by
      rw [← Real.eNorm_eq_ofReal_abs]; exact eNorm_integral_le_lintegral_eNorm _
    refine hle1.trans ?_
    rw [lintegral_prod (fun q_pt ↦ f₂ q_pt * f₁ q_pt) (hf₂_meas.mul hf₁_meas)]
    refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun s hs ↦ ?_)
    have hts : 0 < (t : ℝ) - s := sub_pos.mpr hs.2
    have hexp_le : Real.exp (-lam * ((t : ℝ) - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hinner := eNorm_integral_le_lintegral_eNorm
      (f := g_in s) (μ := volume.restrict (Ioo (0 : ℝ) 1))
    calc ‖(t - s) ^ (α - 1) * Real.exp (-lam * (t - s)) * ∫ η in Ioo (0 : ℝ) 1, g_in s η‖ₑ
        = ENNReal.ofReal ((t - s) ^ (α - 1)) * ENNReal.ofReal (Real.exp (-lam * (t - s))) *
            ‖∫ η in Ioo (0 : ℝ) 1, g_in s η‖ₑ := by
          rw [eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal (Real.rpow_nonneg hts.le _),
            Real.eNorm_eq_ofReal (Real.exp_pos _).le]
      _ ≤ ENNReal.ofReal ((t - s) ^ (α - 1)) * ENNReal.ofReal 1 *
            ∫⁻ η in Ioo (0 : ℝ) 1, ‖g_in s η‖ₑ := by gcongr
      _ = ∫⁻ η in Ioo (0 : ℝ) 1, f₂ (s, η) * f₁ (s, η) := by
          rw [ENNReal.ofReal_one, mul_one, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun η ↦ ?_
          dsimp only [f₁, f₂, g_in]
          rw [eNorm_mul, Real.eNorm_eq_ofReal (dirichletHeatKernel_nonneg hts ξ (proj01 η)),
            ENNReal.ofReal_mul (Real.rpow_nonneg hts.le _)]; ring
  let q := p / (p - 1)
  have hq0 : 0 < q := div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, by
    dsimp only [q]; field_simp [(sub_pos.mpr hp).ne']; ring⟩
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ_t hpq hf₂_meas hf₁_meas
  have hf₁_bd := lintegral_heatKernel_rpow_le hp hγ ht_pos htT ξ
  have hf₂_bd : ∫⁻ q_pt, f₂ q_pt ^ p ∂μ_t ≤
      ∫⁻ s in Ioo (0 : ℝ) T, ∫⁻ η in Ioo (0 : ℝ) 1,
        ‖sinePartialSum Z N s ω (proj01 η)‖ₑ ^ p := by
    rw [lintegral_prod _ (hf₂_meas.pow_const p)]
    exact lintegral_mono_set (Ioo_subset_Ioo_right htT)
  have hbase_nn : 0 ≤ (Real.sqrt 2) ^ (q - 1) *
      (T ^ (cerraiHolderExp α p + 1) / (cerraiHolderExp α p + 1)) :=
    mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      (div_nonneg (Real.rpow_nonneg hT.le _) (by linarith))
  calc ENNReal.ofReal (Real.sin (α * Real.pi) / Real.pi) *
        ENNReal.ofReal |∫ s in Ioo (0 : ℝ) (t : ℝ),
          (t - s) ^ (α - 1) * Real.exp (-lam * (t - s)) * ∫ η in Ioo (0 : ℝ) 1, g_in s η|
      ≤ ENNReal.ofReal (Real.sin (α * Real.pi) / Real.pi) *
          ((∫⁻ q_pt, f₂ q_pt ^ p ∂μ_t) ^ (1 / p) * (∫⁻ q_pt, f₁ q_pt ^ q ∂μ_t) ^ (1 / q)) := by
        gcongr; exact hstep1.trans hholder
    _ ≤ ENNReal.ofReal (Real.sin (α * Real.pi) / Real.pi) *
          ((∫⁻ s in Ioo (0 : ℝ) T, ∫⁻ η in Ioo (0 : ℝ) 1,
              ‖sinePartialSum Z N s ω (proj01 η)‖ₑ ^ p) ^ (1 / p) *
            (ENNReal.ofReal ((Real.sqrt 2) ^ (q - 1) *
              (T ^ (cerraiHolderExp α p + 1) / (cerraiHolderExp α p + 1)))) ^ (1 / q)) := by gcongr
    _ = ENNReal.ofReal (cerraiHolderConst α p T) *
          (∫⁻ s in Ioo (0 : ℝ) T, ∫⁻ η in Ioo (0 : ℝ) 1,
            ‖sinePartialSum Z N s ω (proj01 η)‖ₑ ^ p) ^ (1 / p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hbase_nn (by positivity : 0 ≤ 1 / q),
          mul_comm ((∫⁻ s in Ioo (0 : ℝ) T, _) ^ (1 / p)), ← mul_assoc,
          ← ENNReal.ofReal_mul hsin_pos.le]; rfl

private lemma norm_sq_rdMulOp_weighted_sum_le (u : C(unitInterval, ℝ))
    {r : ℝ} (hr : 0 < r) (N : ℕ) (η : unitInterval) :
    ‖∑ k ∈ Finset.range N, (Real.exp (-dirichletEigenvalue k * r) * dirichletSineMode k η) •
        rdMulOp u (sineFourierMode k)‖ ^ 2 ≤ r ^ (-1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  let c : ℕ → ℝ := fun k ↦ Real.exp (-dirichletEigenvalue k * r) * dirichletSineMode k η
  let hN : C(unitInterval, ℝ) := ∑ k ∈ Finset.range N, c k • sineFourierMode k
  have hvec : (∑ k ∈ Finset.range N, c k • rdMulOp u (sineFourierMode k)) =
      sineFourierMap (u * hN) := by
    have h1 : (∑ k ∈ Finset.range N, c k • rdMulOp u (sineFourierMode k)) = rdMulOp u hN := by
      simp [hN, map_sum, map_smul]
    rw [h1, rdMulOp_apply]
  rw [hvec, norm_sineFourierMap_sq_eq]
  have hpoint : ∀ ζ : ℝ, ((u * hN) (proj01 ζ)) ^ 2 ≤ ‖u‖ ^ 2 * (hN (proj01 ζ)) ^ 2 := fun ζ ↦ by
    rw [ContinuousMap.mul_apply, mul_pow]
    have hu_sq : (u (proj01 ζ)) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← sq_abs (u (proj01 ζ))]
      exact pow_le_pow_left₀ (abs_nonneg _) (ContinuousMap.norm_coe_le_norm u _) 2
    exact mul_le_mul_of_nonneg_right hu_sq (sq_nonneg _)
  have hint_orth : ∫ ζ in Ioo (0 : ℝ) 1, (hN (proj01 ζ)) ^ 2 = ∑ k ∈ Finset.range N, c k ^ 2 := by
    have hsq_exp : ∀ ζ : ℝ, (hN (proj01 ζ)) ^ 2 = ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (c k * c j) * (dirichletSineMode k (proj01 ζ) * dirichletSineMode j (proj01 ζ)) := by
      intro ζ
      simp only [hN, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, sineFourierMode_apply_eq, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hsq_exp]
    rw [integral_finsetSum _ fun k _ ↦ integrableOn_projIcc_continuous
      (φ := fun ζ : unitInterval ↦ ∑ j ∈ Finset.range N,
        (c k * c j) * (dirichletSineMode k ζ * dirichletSineMode j ζ))
      (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
        ((continuous_dirichletSineMode k).mul (continuous_dirichletSineMode j)))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ integrableOn_projIcc_continuous
      (φ := fun ζ : unitInterval ↦ (c k * c j) * (dirichletSineMode k ζ * dirichletSineMode j ζ))
      (continuous_const.mul
        ((continuous_dirichletSineMode k).mul (continuous_dirichletSineMode j)))]
    simp_rw [integral_const_mul, integral_dirichletSineMode_mul]; simp [hk, sq]
  have htrace : ∑ k ∈ Finset.range N, c k ^ 2 ≤ r ^ (-1 / 2 : ℝ) := by
    calc ∑ k ∈ Finset.range N, c k ^ 2
        ≤ ∑ k ∈ Finset.range N, 2 * Real.exp (-2 * dirichletEigenvalue k * r) :=
          Finset.sum_le_sum fun k _ ↦ by
            dsimp only [c]; rw [mul_pow, ← Real.exp_nat_mul]
            have he2 : (dirichletSineMode k η) ^ 2 ≤ 2 := by
              rw [← sq_abs (dirichletSineMode k η)]
              exact (pow_le_pow_left₀ (abs_nonneg _) (abs_dirichletSineMode_le k η) 2).trans_eq
                (Real.sq_sqrt (by norm_num))
            rw [show Real.exp ((2 : ℕ) * (-dirichletEigenvalue k * r)) =
              Real.exp (-2 * dirichletEigenvalue k * r) by congr 1; push_cast; ring]
            nlinarith [Real.exp_pos (-2 * dirichletEigenvalue k * r)]
      _ = 2 * ∑ k ∈ Finset.range N, Real.exp (-2 * dirichletEigenvalue k * r) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * ∑' k : ℕ, Real.exp (-2 * dirichletEigenvalue k * r) := by
          gcongr
          exact (summable_exp_neg_two_dirichletEigenvalue hr).sum_le_tsum (Finset.range N)
            (fun k _ ↦ (Real.exp_pos _).le)
      _ ≤ r ^ (-1 / 2 : ℝ) := two_mul_tsum_exp_neg_two_dirichletEigenvalue_le hr
  calc ∫ ζ in Ioo (0 : ℝ) 1, ((u * hN) (proj01 ζ)) ^ 2
      ≤ ∫ ζ in Ioo (0 : ℝ) 1, ‖u‖ ^ 2 * (hN (proj01 ζ)) ^ 2 :=
        setIntegral_mono_on
          (integrableOn_projIcc_continuous (φ := fun ζ : unitInterval ↦ ((u * hN) ζ) ^ 2)
            ((u * hN).continuous.pow 2))
          ((integrableOn_projIcc_continuous (φ := fun ζ : unitInterval ↦ (hN ζ) ^ 2)
            (hN.continuous.pow 2)).const_mul _) measurableSet_Ioo (fun ζ _ ↦ hpoint ζ)
    _ = ‖u‖ ^ 2 * ∑ k ∈ Finset.range N, c k ^ 2 := by rw [integral_const_mul, hint_orth]
    _ ≤ ‖u‖ ^ 2 * r ^ (-1 / 2 : ℝ) := by gcongr
    _ = r ^ (-1 / 2 : ℝ) * ‖u‖ ^ 2 := mul_comm _ _

private lemma lintegral_enorm_sinePartialSum_rpow_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {r : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ (fun q : Fin r × ℕ ↦ W q.1 q.2) P)
    {α p lam T : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 4)) (hp : 0 < p) (hlam : 0 ≤ lam) (_hT : 0 < T)
    {Φ : ℝ≥0 → Ω → RDStateSpace r} {M_Φ : Ω → ℝ} {τ : Ω → ℝ≥0} (hM_nn : ∀ ω, 0 ≤ M_Φ ω)
    (hΦ_bd : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, 0 < (u : ℝ) → u ≤ τ ω → ‖Φ u ω‖ ≤ M_Φ ω)
    (i : Fin r) {Z : ℝ≥0 → Ω → l2Space}
    (hZ_conv : IsSingularMildStochasticConv ℱ P (W i) l2Basis dirichletEigenvalue sineFourierMode
      α lam
      (fun u ω ↦ if (u : ℝ) ≤ T then (if u ≤ τ ω then rdMulOp ((Φ u ω).ofLp i) else 0) else 0) Z)
    (N : ℕ) {s : ℝ} (hs : s ∈ Ioo 0 T) (η : unitInterval) :
    ∫⁻ ω, ‖sinePartialSum Z N s ω η‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (hilbertBdgConst p * (rdTimeKernel α lam T) ^ (p / 2)) *
        ∫⁻ ω, ENNReal.ofReal (M_Φ ω ^ p) ∂P := by
  have hWi : IsNormalCylindricalBrownian ℱ (W i) P := isNormalCylindricalBrownian_coord hW i
  let _ : IsProbabilityMeasure P := hWi.isProbabilityMeasure
  let _ : TopologicalSpace.SeparableSpace l2Space := separableSpace_of_hilbertBasis l2Basis
  let s₀ : ℝ≥0 := s.toNNReal
  have hs₀_coe : (s₀ : ℝ) = s := Real.coe_toNNReal s hs.1.le
  let Φ_cut : ℝ≥0 → Ω → (C(unitInterval, ℝ) →L[ℝ] l2Space) :=
    fun u ω ↦ if (u : ℝ) ≤ T then (if u ≤ τ ω then rdMulOp ((Φ u ω).ofLp i) else 0) else 0
  let Ψ : ℕ → ℝ≥0 → Ω → (l2Space →L[ℝ] ℝ) := fun m u ω ↦ ∑ k ∈ Finset.range m,
    dirichletSineMode k η • (if u < s₀ then (((s₀ : ℝ) - (u : ℝ)) ^ (-α) *
      Real.exp (-(dirichletEigenvalue k + lam) * ((s₀ : ℝ) - (u : ℝ)))) •
        innerSL ℝ (Φ_cut u ω (sineFourierMode k)) else 0)
  have hZ_conv' := isSingularMildStochasticConv_iff.mp hZ_conv
  have hWiener_sum : ∀ m : ℕ, ∃ J_m : ℝ≥0 → Ω → ℝ,
      IsCylindricalHSWienerIntegral ℱ P (W i) l2Basis s₀ (Ψ m) J_m ∧
      (∀ᵐ ω ∂P, sinePartialSum Z m s ω η = J_m s₀ ω) := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, ?_, Eventually.of_forall fun ω ↦ by simp [sinePartialSum]⟩
      simpa [Ψ] using isCylindricalHSWienerIntegral_zero (ℱ := ℱ) (P := P) (β := W i)
        hWi.isCylindricalPreBrownian l2Basis s₀ (H := ℝ)
    | succ m ihm =>
      obtain ⟨J_m, hJm_w, hJm_ae⟩ := ihm
      obtain ⟨J_k, hJk_w, hJk_ae⟩ := hZ_conv'.2.2 s₀ m
      refine ⟨fun t ω ↦ J_m t ω + dirichletSineMode m η * J_k t ω, ?_, ?_⟩
      · have hadd := hJm_w.wAdd hWi (hJk_w.wSmul hWi (dirichletSineMode m η))
        convert hadd using 2; funext ω; exact Finset.sum_range_succ _ m
      · filter_upwards [hJm_ae, hJk_ae] with ω hωm hωk
        dsimp only [sinePartialSum] at hωm ⊢
        rw [Finset.sum_range_succ, hωm, ← inner_l2Basis_eq, hωk]; ring
  obtain ⟨J_N, hJN_w, hJN_ae⟩ := hWiener_sum N
  have hbdg := PaperLib.ProbabilityTheory.IsCylindricalHSWienerIntegral.lintegral_enorm_rpow_le_bdg
    hWi le_rfl hJN_w hp
  have heq_lhs : ∫⁻ ω, ‖sinePartialSum Z N s ω η‖ₑ ^ p ∂P = ∫⁻ ω, ‖J_N s₀ ω‖ₑ ^ p ∂P :=
    lintegral_congr_ae (hJN_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
  rw [heq_lhs]
  refine hbdg.trans ?_
  have hE_nn : 0 ≤ rdTimeKernel α lam T := rdTimeKernel_nonneg α lam T
  have hquad_ae : ∀ᵐ ω ∂P,
      ENNReal.ofReal (∫ u in Icc (0 : ℝ) (s₀ : ℝ), (Ψ N u.toNNReal ω).hilbertSchmidtNorm ^ 2) ^
        (p / 2) ≤
      ENNReal.ofReal ((rdTimeKernel α lam T) ^ (p / 2)) * ENNReal.ofReal (M_Φ ω ^ p) := by
    filter_upwards [hΦ_bd, (isCylindricalHSWienerIntegral_iff.mp hJN_w).2.2.1] with ω hω_bd hω_int
    have hsub := integral_rpow_exp_sub_le hα hlam hs.1 hs.2.le
    have hpoint_u : ∀ u ∈ Ioo (0 : ℝ) s, (Ψ N u.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
        (s - u) ^ (-(2 * α + 1 / 2)) * Real.exp (-2 * lam * (s - u)) * M_Φ ω ^ 2 := by
      intro u hu
      have hu_coe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu.1.le
      have hu_lt : u.toNNReal < s₀ := by rw [← NNReal.coe_lt_coe, hu_coe, hs₀_coe]; exact hu.2
      have hsu : 0 < s - u := sub_pos.mpr hu.2
      let v : l2Space := ∑ k ∈ Finset.range N,
        (Real.exp (-dirichletEigenvalue k * (s - u)) * dirichletSineMode k η) •
          Φ_cut u.toNNReal ω (sineFourierMode k)
      have hop_eq : Ψ N u.toNNReal ω =
          innerSL ℝ (((s - u) ^ (-α) * Real.exp (-lam * (s - u))) • v) := by
        ext x
        simp only [Ψ, hu_lt, ↓reduceIte, hu_coe, hs₀_coe, FunLike.coe_sum, Finset.sum_apply,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left,
          v, sum_inner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show Real.exp (-(dirichletEigenvalue k + lam) * (s - u)) =
          Real.exp (-lam * (s - u)) * Real.exp (-dirichletEigenvalue k * (s - u)) by
            rw [← Real.exp_add]; congr 1; ring]; ring
      rw [hop_eq, hilbertSchmidtNorm_innerSL_sq, norm_smul, mul_pow,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hsu.le _) (Real.exp_pos _).le),
        mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hsu.le, ← Real.exp_nat_mul]
      have hv_bd : ‖v‖ ^ 2 ≤ (s - u) ^ (-1 / 2 : ℝ) * M_Φ ω ^ 2 := by
        have huT : (u.toNNReal : ℝ) ≤ T := by rw [hu_coe]; exact hu.2.le.trans hs.2.le
        by_cases hu_tau : u.toNNReal ≤ τ ω
        · have hΦu : Φ_cut u.toNNReal ω = rdMulOp ((Φ u.toNNReal ω).ofLp i) := by
            simp only [Φ_cut, huT, ↓reduceIte, hu_tau]
          rw [show v = ∑ k ∈ Finset.range N,
              (Real.exp (-dirichletEigenvalue k * (s - u)) * dirichletSineMode k η) •
                rdMulOp ((Φ u.toNNReal ω).ofLp i) (sineFourierMode k) by simp [v, hΦu]]
          refine (norm_sq_rdMulOp_weighted_sum_le ((Φ u.toNNReal ω).ofLp i) hsu N η).trans ?_
          have hnorm_sq : ‖(Φ u.toNNReal ω).ofLp i‖ ^ 2 ≤ M_Φ ω ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le (Φ u.toNNReal ω) i).trans
              (hω_bd u.toNNReal (by rw [hu_coe]; exact hu.1) hu_tau)) 2
          gcongr
        · have hΦu : Φ_cut u.toNNReal ω = 0 := by simp only [Φ_cut, huT, ↓reduceIte, hu_tau]
          rw [show v = 0 by simp [v, hΦu], norm_zero, zero_pow two_ne_zero]
          exact mul_nonneg (Real.rpow_nonneg hsu.le _) (sq_nonneg _)
      have hpow_add : (s - u) ^ (-α * (2 : ℕ)) * (s - u) ^ (-1 / 2 : ℝ) =
          (s - u) ^ (-(2 * α + 1 / 2)) := by rw [← Real.rpow_add hsu]; congr 1; push_cast; ring
      have hexp_eq : Real.exp ((2 : ℕ) * (-lam * (s - u))) = Real.exp (-2 * lam * (s - u)) := by
        congr 1; push_cast; ring
      calc (s - u) ^ (-α * (2 : ℕ)) * Real.exp ((2 : ℕ) * (-lam * (s - u))) * ‖v‖ ^ 2
          ≤ (s - u) ^ (-α * (2 : ℕ)) * Real.exp ((2 : ℕ) * (-lam * (s - u))) *
              ((s - u) ^ (-1 / 2 : ℝ) * M_Φ ω ^ 2) := by gcongr
        _ = (s - u) ^ (-(2 * α + 1 / 2)) * Real.exp (-2 * lam * (s - u)) * M_Φ ω ^ 2 := by
            rw [← hpow_add, ← hexp_eq]; ring
    have hint_le : ∫ u in Icc (0 : ℝ) (s₀ : ℝ), (Ψ N u.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
        rdTimeKernel α lam T * M_Φ ω ^ 2 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioo]
      have hIoo_eq : Ioo (0 : ℝ) (s₀ : ℝ) = Ioo (0 : ℝ) s := by rw [hs₀_coe]
      rw [hIoo_eq]
      calc ∫ u in Ioo (0 : ℝ) s, (Ψ N u.toNNReal ω).hilbertSchmidtNorm ^ 2
          ≤ ∫ u in Ioo (0 : ℝ) s,
              (s - u) ^ (-(2 * α + 1 / 2)) * Real.exp (-2 * lam * (s - u)) * M_Φ ω ^ 2 := by
            refine setIntegral_mono_on ?_ (hsub.1.mul_const _) measurableSet_Ioo hpoint_u
            rw [← hIoo_eq]; exact hω_int.mono_set Ioo_subset_Icc_self
        _ = (∫ u in Ioo (0 : ℝ) s,
              (s - u) ^ (-(2 * α + 1 / 2)) * Real.exp (-2 * lam * (s - u))) * M_Φ ω ^ 2 :=
            integral_mul_const _ _
        _ ≤ rdTimeKernel α lam T * M_Φ ω ^ 2 := by gcongr; exact hsub.2
    calc ENNReal.ofReal (∫ u in Icc (0 : ℝ) (s₀ : ℝ), (Ψ N u.toNNReal ω).hilbertSchmidtNorm ^ 2) ^
            (p / 2)
        ≤ ENNReal.ofReal (rdTimeKernel α lam T * M_Φ ω ^ 2) ^ (p / 2) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hint_le) (by positivity)
      _ = ENNReal.ofReal ((rdTimeKernel α lam T) ^ (p / 2)) * ENNReal.ofReal (M_Φ ω ^ p) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hE_nn (sq_nonneg _)) (by positivity),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hE_nn _)]
          congr 1
          rw [Real.mul_rpow hE_nn (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul (hM_nn ω)]
          congr 2; push_cast; ring
  calc ENNReal.ofReal (hilbertBdgConst p) *
        ∫⁻ ω, ENNReal.ofReal (∫ u in Icc (0 : ℝ) (s₀ : ℝ),
          (Ψ N u.toNNReal ω).hilbertSchmidtNorm ^ 2) ^ (p / 2) ∂P
      ≤ ENNReal.ofReal (hilbertBdgConst p) *
          ∫⁻ ω, ENNReal.ofReal ((rdTimeKernel α lam T) ^ (p / 2)) *
            ENNReal.ofReal (M_Φ ω ^ p) ∂P :=
        mul_le_mul_right (lintegral_mono_ae hquad_ae) _
    _ = ENNReal.ofReal (hilbertBdgConst p * (rdTimeKernel α lam T) ^ (p / 2)) *
          ∫⁻ ω, ENNReal.ofReal (M_Φ ω ^ p) ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (hilbertBdgConst_nonneg p)]

private lemma aemeasurable_sinePartialSum_prod {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {p T : ℝ}
    {Z : ℝ≥0 → Ω → l2Space} (hZ_prog : IsStronglyProgressiveOn ℱ T.toNNReal Z) (N : ℕ) :
    AEMeasurable (fun x : (ℝ × Ω) × ℝ ↦ ‖sinePartialSum Z N x.1.1 x.1.2 (proj01 x.2)‖ₑ ^ p)
      (((volume.restrict (Ioo (0 : ℝ) T)).prod P).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  unfold sinePartialSum
  refine (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
    (((innerSL ℝ (l2Basis k)).continuous.comp_aestronglyMeasurable
      (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hZ_prog).1).congr
      (Eventually.of_forall fun _ ↦ innerSL_l2Basis_apply k _)).comp_fst.mul
    (((continuous_dirichletSineMode k).comp continuous_proj01).aestronglyMeasurable).comp_snd
    ).eNorm.pow_const p

private lemma aemeasurable_sinePartialSum_slice {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {p s : ℝ} {Z : ℝ≥0 → Ω → l2Space}
    (hZs : StronglyMeasurable[mΩ] (Z s.toNNReal)) (N : ℕ) :
    AEMeasurable (fun x : Ω × ℝ ↦ ‖sinePartialSum Z N s x.1 (proj01 x.2)‖ₑ ^ p)
      (P.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  unfold sinePartialSum
  refine (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
    (((innerSL ℝ (l2Basis k)).continuous.comp_stronglyMeasurable hZs).aestronglyMeasurable.congr
      (Eventually.of_forall fun _ ↦ innerSL_l2Basis_apply k _)).comp_fst.mul
    (((continuous_dirichletSineMode k).comp continuous_proj01).aestronglyMeasurable).comp_snd
    ).eNorm.pow_const p

private lemma lintegral_sinePartialSum_prod_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {r : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ (fun q : Fin r × ℕ ↦ W q.1 q.2) P)
    {α p lam T : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 4)) (hp : 0 < p) (hlam : 0 ≤ lam) (hT : 0 < T)
    {Φ : ℝ≥0 → Ω → RDStateSpace r} {M_Φ : Ω → ℝ} {τ : Ω → ℝ≥0} (hM_nn : ∀ ω, 0 ≤ M_Φ ω)
    (hΦ_bd : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, 0 < (u : ℝ) → u ≤ τ ω → ‖Φ u ω‖ ≤ M_Φ ω)
    (i : Fin r) {Z : ℝ≥0 → Ω → l2Space} (hZ_prog : IsStronglyProgressiveOn ℱ T.toNNReal Z)
    (hZ_conv : IsSingularMildStochasticConv ℱ P (W i) l2Basis dirichletEigenvalue sineFourierMode
      α lam
      (fun u ω ↦ if (u : ℝ) ≤ T then (if u ≤ τ ω then rdMulOp ((Φ u ω).ofLp i) else 0) else 0) Z)
    (N : ℕ) :
    AEMeasurable (fun ω ↦ ∫⁻ s in Ioo (0 : ℝ) T, ∫⁻ η in Ioo (0 : ℝ) 1,
      ‖sinePartialSum Z N s ω (proj01 η)‖ₑ ^ p) P ∧
    ∫⁻ ω, (∫⁻ s in Ioo (0 : ℝ) T, ∫⁻ η in Ioo (0 : ℝ) 1,
      ‖sinePartialSum Z N s ω (proj01 η)‖ₑ ^ p) ∂P ≤
      ENNReal.ofReal (T * hilbertBdgConst p * (rdTimeKernel α lam T) ^ (p / 2)) *
        ∫⁻ ω, ENNReal.ofReal (M_Φ ω ^ p) ∂P := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hZN_meas := aemeasurable_sinePartialSum_prod (P := P) (p := p) hZ_prog N
  have hinner_m : AEMeasurable (fun q : ℝ × Ω ↦
      ∫⁻ η in Ioo (0 : ℝ) 1, ‖sinePartialSum Z N q.1 q.2 (proj01 η)‖ₑ ^ p)
      ((volume.restrict (Ioo (0 : ℝ) T)).prod P) := hZN_meas.lintegral_prod_right'
  refine ⟨hinner_m.lintegral_prod_left', ?_⟩
  have hswap1 := lintegral_lintegral_swap
    (f := fun s ω ↦ ∫⁻ η in Ioo (0 : ℝ) 1, ‖sinePartialSum Z N s ω (proj01 η)‖ₑ ^ p) hinner_m
  rw [← hswap1]
  set C_bdg_E : ℝ≥0∞ := ENNReal.ofReal (hilbertBdgConst p * (rdTimeKernel α lam T) ^ (p / 2)) *
    ∫⁻ ω, ENNReal.ofReal (M_Φ ω ^ p) ∂P
  have hs_bound : ∀ s ∈ Ioo (0 : ℝ) T,
      ∫⁻ ω, (∫⁻ η in Ioo (0 : ℝ) 1, ‖sinePartialSum Z N s ω (proj01 η)‖ₑ ^ p) ∂P ≤ C_bdg_E := by
    intro s hs
    have hslice_m := aemeasurable_sinePartialSum_slice (P := P) (p := p) (s := s)
      (((isSingularMildStochasticConv_iff.mp hZ_conv).1 s.toNNReal).mono (ℱ.le _)) N
    have hswap2 := lintegral_lintegral_swap
      (f := fun ω η ↦ ‖sinePartialSum Z N s ω (proj01 η)‖ₑ ^ p) hslice_m
    rw [hswap2]
    calc ∫⁻ η in Ioo (0 : ℝ) 1, ∫⁻ ω, ‖sinePartialSum Z N s ω (proj01 η)‖ₑ ^ p ∂P
        ≤ ∫⁻ _η in Ioo (0 : ℝ) 1, C_bdg_E := lintegral_mono fun η ↦
          lintegral_enorm_sinePartialSum_rpow_le hW hα hp hlam hT hM_nn hΦ_bd i
            hZ_conv N hs (proj01 η)
      _ = C_bdg_E := by simp [Real.volume_Ioo]
  calc ∫⁻ s in Ioo (0 : ℝ) T,
        ∫⁻ ω, (∫⁻ η in Ioo (0 : ℝ) 1, ‖sinePartialSum Z N s ω (proj01 η)‖ₑ ^ p) ∂P
      ≤ ∫⁻ _s in Ioo (0 : ℝ) T, C_bdg_E :=
        setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hs_bound)
    _ = ENNReal.ofReal T * C_bdg_E := by simp [Real.volume_Ioo, sub_zero, mul_comm]
    _ = ENNReal.ofReal (T * hilbertBdgConst p * (rdTimeKernel α lam T) ^ (p / 2)) *
          ∫⁻ ω, ENNReal.ofReal (M_Φ ω ^ p) ∂P := by
        dsimp only [C_bdg_E]; rw [← mul_assoc, ← ENNReal.ofReal_mul hT.le, mul_assoc T]

private lemma component_lintegral_sSup_rpow_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {r : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ (fun q : Fin r × ℕ ↦ W q.1 q.2) P)
    {α p lam T : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 4)) (hp : 2 / α ≤ p)
    (hlam : 0 ≤ lam) (hT : 0 < T)
    {Φ Γ : ℝ≥0 → Ω → RDStateSpace r} {M_Φ : Ω → ℝ} {τ : Ω → ℝ≥0}
    (hΦ_prog : IsStronglyProgressiveOn ℱ T.toNNReal Φ)
    (hΓ : IsReactionDiffusionMildConv ℱ P W lam Φ Γ)
    (hτ_le : ∀ ω, τ ω ≤ T.toNNReal)
    (hτ_meas : ∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | τ ω ≤ t})
    (hM_nn : ∀ ω, 0 ≤ M_Φ ω) (hM_int : Integrable (fun ω ↦ M_Φ ω ^ p) P)
    (hΦ_bd : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ τ ω → ‖Φ s ω‖ ≤ M_Φ ω) (i : Fin r) :
    ∫⁻ ω, ENNReal.ofReal ((sSup ((fun t : ℝ≥0 ↦ ‖(Γ t ω).ofLp i‖) '' Iic (τ ω))) ^ p) ∂P ≤
      ENNReal.ofReal ((cerraiHolderConst α p T) ^ p * T * hilbertBdgConst p *
        (rdTimeKernel α lam T) ^ (p / 2)) * ∫⁻ ω, ENNReal.ofReal (M_Φ ω ^ p) ∂P := by
  have hWi : IsNormalCylindricalBrownian ℱ (W i) P := isNormalCylindricalBrownian_coord hW i
  let _ : IsProbabilityMeasure P := hWi.isProbabilityMeasure
  have hp_gt8 : 8 < p := ((lt_div_iff₀ hα.1).mpr (by linarith [hα.2])).trans_le hp
  have hp2 : 2 ≤ p := by linarith
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hα_lo : 1 / p < α := by rw [div_lt_iff₀ hp0]; linarith [(div_le_iff₀ hα.1).mp hp]
  have hγ := cerraiHolderExp_gt_neg_one hα hp
  have hK_pos := cerraiHolderConst_pos hα hp hT
  let Φ_stop : ℝ≥0 → Ω → (C(unitInterval, ℝ) →L[ℝ] l2Space) :=
    fun s ω ↦ if s ≤ τ ω then rdMulOp ((Φ s ω).ofLp i) else 0
  have hΦ_stop_prog : ∀ j : ℕ,
      IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ_stop s ω (sineFourierMode j)) := fun j ↦ by
    have hfun : (fun s ω ↦ Φ_stop s ω (sineFourierMode j)) =
        (fun s ω ↦ if s ≤ τ ω then rdMulOp ((Φ s ω).ofLp i) (sineFourierMode j) else 0) := by
      funext s ω; dsimp only [Φ_stop]; split_ifs <;> rfl
    rw [hfun]
    exact isStronglyProgressiveOn_indicator_le_stop
      (hΦ_prog.comp_continuous (continuous_rdMulOp_eval i j)) hτ_meas
  have hΦ_stop_symm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T →
      IsSymmetricOnBasis l2Basis sineFourierMode (Φ_stop s ω) := fun s ω _ _ ↦ by
    dsimp only [Φ_stop]; split_ifs
    · exact isSymmetricOnBasis_rdMulOp _
    · exact isSymmetricOnBasis_zero _ _
  have hΦ_stop_bd : ∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) T, ‖Φ_stop s.toNNReal ω‖ ≤ M_Φ ω := by
    filter_upwards [hΦ_bd] with ω hω s hs
    dsimp only [Φ_stop]; split_ifs with hle
    · exact (norm_rdMulOp_le _).trans <| (PiLp.norm_apply_le _ i).trans
        (hω s.toNNReal (by rw [Real.coe_toNNReal s hs.1.le]; exact hs.1) hle)
    · simpa using hM_nn ω
  obtain ⟨I, Z, hI_conv, hZ_conv, hZ_prog, hZ_slice, hZ_ae_lp, _, hI_fac⟩ :=
    mildConvFactorization_of_isSpectralEmbedding isSpectralEmbedding_sineFourier hp2
      hWi hα_lo (by linarith [hα.2]) hlam hT hΦ_stop_prog hΦ_stop_symm hM_nn hM_int hΦ_stop_bd
  have hI_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ ω → sineFourierMap ((Γ t ω).ofLp i) = I t ω :=
    isMildStochasticConv_ae_eq_stopped hWi hT hτ_le hτ_meas
      (isMildStochasticConv_sineFourierMap hΓ i) hI_conv
  let K := cerraiHolderConst α p T
  let E := rdTimeKernel α lam T
  let S_i : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖(Γ t ω).ofLp i‖) '' Iic (τ ω))
  let A : ℕ → Ω → ℝ≥0∞ := fun N ω ↦
    ∫⁻ s in Ioo (0 : ℝ) T, ∫⁻ η in Ioo (0 : ℝ) 1, ‖sinePartialSum Z N s ω (proj01 η)‖ₑ ^ p
  have hpoint_ae : ∀ᵐ ω ∂P, ENNReal.ofReal (S_i ω ^ p) ≤
      Filter.liminf (fun N ↦ ENNReal.ofReal (K ^ p) * A N ω) atTop := by
    filter_upwards [hI_eq, hI_fac, hZ_ae_lp] with ω hω_eq hω_fac hω_lp
    have hsup_le : ENNReal.ofReal (S_i ω) ≤
        Filter.liminf (fun N ↦ ENNReal.ofReal K * (A N ω) ^ (1 / p)) atTop := by
      have hall : ∀ t ≤ τ ω, ENNReal.ofReal ‖(Γ t ω).ofLp i‖ ≤
          Filter.liminf (fun N ↦ ENNReal.ofReal K * (A N ω) ^ (1 / p)) atTop := fun t ht ↦
        ofReal_norm_le_liminf_sinePartialSum ((Γ t ω).ofLp i) _ fun N ξ ↦ by
          have htT : (t : ℝ) ≤ T := by
            have := ht.trans (hτ_le ω)
            rwa [← NNReal.coe_le_coe, Real.coe_toNNReal T hT.le] at this
          have hfac_t : sineFourierMap ((Γ t ω).ofLp i) = (Real.sin (α * Real.pi) / Real.pi) •
              factorizationOp l2Basis dirichletEigenvalue
                (isSpectralEmbedding_iff.mp isSpectralEmbedding_sineFourier).1.nonneg_at
                α lam (fun s ↦ Z s.toNNReal ω) (t : ℝ) := by
            rw [hω_eq t ht]; simpa using hω_fac (t : ℝ) ⟨t.coe_nonneg, htT⟩
          exact deterministic_holder_partialSum_bound hα hp1 hα_lo hγ hlam hT htT
            (hZ_slice ω) hω_lp hfac_t N ξ
      set L := Filter.liminf (fun N ↦ ENNReal.ofReal K * (A N ω) ^ (1 / p)) atTop
      by_cases hL : L = ⊤
      · rw [hL]; exact le_top
      · rw [ENNReal.ofReal_le_iff_le_toReal hL]
        exact csSup_le ⟨‖(Γ 0 ω).ofLp i‖, 0, Set.mem_Iic.mpr (zero_le (a := τ ω)), rfl⟩
          fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ (ENNReal.ofReal_le_iff_le_toReal hL).mp (hall t ht)
    have hS_nn : 0 ≤ S_i ω := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
    calc ENNReal.ofReal (S_i ω ^ p)
        = (ENNReal.ofReal (S_i ω)) ^ p := (ENNReal.ofReal_rpow_of_nonneg hS_nn hp0.le).symm
      _ ≤ (Filter.liminf (fun N ↦ ENNReal.ofReal K * (A N ω) ^ (1 / p)) atTop) ^ p :=
          ENNReal.rpow_le_rpow hsup_le hp0.le
      _ = Filter.liminf (fun N ↦ ENNReal.ofReal (K ^ p) * A N ω) atTop := by
          rw [ennreal_rpow_liminf_eq hp0]; congr 1; funext N
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ENNReal.ofReal_rpow_of_nonneg hK_pos.le hp0.le,
            ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hprod : ∀ N : ℕ, AEMeasurable (A N) P ∧ ∫⁻ ω, A N ω ∂P ≤
      ENNReal.ofReal (T * hilbertBdgConst p * E ^ (p / 2)) *
        ∫⁻ ω, ENNReal.ofReal (M_Φ ω ^ p) ∂P :=
    fun N ↦ lintegral_sinePartialSum_prod_le hW hα hp0 hlam hT hM_nn hΦ_bd i hZ_prog hZ_conv N
  calc ∫⁻ ω, ENNReal.ofReal (S_i ω ^ p) ∂P
      ≤ Filter.liminf (fun N ↦ ∫⁻ ω, ENNReal.ofReal (K ^ p) * A N ω ∂P) atTop :=
        (lintegral_mono_ae hpoint_ae).trans
          (lintegral_liminf_le' fun N ↦ (hprod N).1.const_mul _)
    _ ≤ Filter.liminf (fun _ : ℕ ↦ ENNReal.ofReal (K ^ p * T * hilbertBdgConst p * E ^ (p / 2)) *
          ∫⁻ ω, ENNReal.ofReal (M_Φ ω ^ p) ∂P) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun N ↦ ?_)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul_right (hprod N).2 _).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hK_pos.le _)]; congr 2; ring
    _ = ENNReal.ofReal (K ^ p * T * hilbertBdgConst p * E ^ (p / 2)) *
          ∫⁻ ω, ENNReal.ofReal (M_Φ ω ^ p) ∂P := liminf_const _

end SpatialBdgCore

/-! ### 4. Main Spatial BDG Theorem and Non-Degenerate Witness -/

section MainTheorem

/-- **Spatial Burkholder–Davis–Gundy and Sobolev maximal estimate for damped 1D Dirichlet
reaction–diffusion mild stochastic convolutions** (Cerrai, 2003, Theorem 4.2), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem rdMildConv_spatial_bdg.{u} {r : ℕ} (hr : 0 < r) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ∃ p_star : ℝ, 2 ≤ p_star ∧
      ∀ p : ℝ, p_star ≤ p → ∀ T : ℝ, 0 < T → ∃ C_cerrai : ℝ, 0 < C_cerrai ∧
        ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
          {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ},
          IsNormalCylindricalBrownian ℱ (fun q : Fin r × ℕ ↦ W q.1 q.2) P →
          ∀ {lam : ℝ}, 0 ≤ lam →
          ∀ {Φ Γ : ℝ≥0 → Ω → RDStateSpace r} {M_Φ : Ω → ℝ} {τ : Ω → ℝ≥0},
            IsStronglyProgressiveOn ℱ T.toNNReal Φ →
            IsReactionDiffusionMildConv ℱ P W lam Φ Γ →
            (∀ ω, τ ω ≤ T.toNNReal) →
            (∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) →
            (∀ ω, 0 ≤ M_Φ ω) → Integrable (fun ω ↦ M_Φ ω ^ p) P →
            (∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ τ ω → ‖Φ s ω‖ ≤ M_Φ ω) →
            Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖Γ t ω‖) '' Set.Iic (τ ω))) ^ p) P ∧
            ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖Γ t ω‖) '' Set.Iic (τ ω))) ^ p ∂P ≤
              C_cerrai *
                (∫ s in Set.Ioo 0 T, s ^ (-(2 * α + 1 / 2)) * Real.exp (-2 * lam * s)) ^ (p / 2) *
                ∫ ω, M_Φ ω ^ p ∂P := by
  refine ⟨2 / α, (le_div_iff₀ hα.1).mpr (by linarith [hα.2]), fun p hp T hT ↦ ?_⟩
  have hp0 : 0 < p := by
    have : 8 < 2 / α := (lt_div_iff₀ hα.1).mpr (by linarith [hα.2]); linarith
  have hK_pos := cerraiHolderConst_pos hα hp hT
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let K := cerraiHolderConst α p T
  let C_cerrai : ℝ := (r : ℝ) ^ (p + 1) * K ^ p * T * hilbertBdgConst p
  have hC_pos : 0 < C_cerrai :=
    mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hr_pos _) (Real.rpow_pos_of_pos hK_pos _)) hT)
      (hilbertBdgConst_pos p)
  refine ⟨C_cerrai, hC_pos, ?_⟩
  intro Ω mΩ ℱ P W hW lam hlam Φ Γ M_Φ τ hΦ_prog hΓ hτ_le hτ_meas hM_nn hM_int hΦ_bd
  have hΓ' := isReactionDiffusionMildConv_iff.mp hΓ
  let E := rdTimeKernel α lam T
  have hE_nn : 0 ≤ E := rdTimeKernel_nonneg α lam T
  let S_Γ : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Γ t ω‖) '' Iic (τ ω))
  let S_i : Fin r → Ω → ℝ := fun i ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖(Γ t ω).ofLp i‖) '' Iic (τ ω))
  have hS_nn : ∀ ω, 0 ≤ S_Γ ω := fun ω ↦
    Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ norm_nonneg _
  have hS_meas : Measurable (fun ω ↦ S_Γ ω ^ p) :=
    (measurable_sSup_norm_Iic_stop hΓ'.1 hΓ'.2.1 hτ_le hτ_meas).pow_const p
  have hlint_bd : ∫⁻ ω, ENNReal.ofReal (S_Γ ω ^ p) ∂P ≤
      ENNReal.ofReal (C_cerrai * E ^ (p / 2) * ∫ ω, M_Φ ω ^ p ∂P) := by
    have hM_lint : ∫⁻ ω, ENNReal.ofReal (M_Φ ω ^ p) ∂P = ENNReal.ofReal (∫ ω, M_Φ ω ^ p ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hM_int
        (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hM_nn ω) _)).symm
    have hcomp_sum : ∫⁻ ω, ENNReal.ofReal (S_Γ ω ^ p) ∂P ≤
        ENNReal.ofReal ((r : ℝ) ^ p) * ∑ i : Fin r, ∫⁻ ω, ENNReal.ofReal (S_i i ω ^ p) ∂P := by
      have hpw : ∀ ω, ENNReal.ofReal (S_Γ ω ^ p) ≤
          ENNReal.ofReal ((r : ℝ) ^ p) * ∑ i : Fin r, ENNReal.ofReal (S_i i ω ^ p) := fun ω ↦ by
        have hSi_nn : ∀ i : Fin r, 0 ≤ S_i i ω := fun i ↦
          Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ norm_nonneg _
        refine (ENNReal.ofReal_le_ofReal
          (rpow_sSup_rdStateSpace_le_sum hp0 (hΓ'.2.1 ω) (τ := τ ω))).trans_eq ?_
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg r) _),
          ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (hSi_nn i) _]
      refine (lintegral_mono hpw).trans_eq ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      refine lintegral_finsetSum _ fun i _ ↦ ?_
      have hGi_a : StronglyAdapted ℱ (fun t ω ↦ (Γ t ω).ofLp i) := fun t ↦
        (PiLp.continuous_apply 2 (fun _ : Fin r ↦ C(unitInterval, ℝ))
          i).comp_stronglyMeasurable (hΓ'.1 t)
      have hGi_c : ∀ ω, Continuous (fun t : ℝ≥0 ↦ (Γ t ω).ofLp i) := fun ω ↦
        (PiLp.continuous_apply 2 (fun _ : Fin r ↦ C(unitInterval, ℝ)) i).comp (hΓ'.2.1 ω)
      exact ((measurable_sSup_norm_Iic_stop hGi_a hGi_c hτ_le hτ_meas).pow_const p).ennreal_ofReal
    calc ∫⁻ ω, ENNReal.ofReal (S_Γ ω ^ p) ∂P
        ≤ ENNReal.ofReal ((r : ℝ) ^ p) * ∑ _i : Fin r,
            (ENNReal.ofReal (K ^ p * T * hilbertBdgConst p * E ^ (p / 2)) *
              ∫⁻ ω, ENNReal.ofReal (M_Φ ω ^ p) ∂P) :=
          hcomp_sum.trans (mul_le_mul_right (Finset.sum_le_sum fun i _ ↦
            component_lintegral_sSup_rpow_le hW hα hp hlam hT hΦ_prog hΓ hτ_le hτ_meas
              hM_nn hM_int hΦ_bd i) _)
      _ = ENNReal.ofReal ((r : ℝ) ^ p) * ((r : ℝ≥0∞) *
            (ENNReal.ofReal (K ^ p * T * hilbertBdgConst p * E ^ (p / 2)) *
              ENNReal.ofReal (∫ ω, M_Φ ω ^ p ∂P))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hM_lint]
      _ = ENNReal.ofReal (C_cerrai * E ^ (p / 2) * ∫ ω, M_Φ ω ^ p ∂P) := by
          rw [(ENNReal.ofReal_natCast r).symm, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _),
            ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hr_pos.le _) hr_pos.le),
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le _) hr_pos.le)
              (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hK_pos.le _) hT.le)
                (hilbertBdgConst_nonneg p)) (Real.rpow_nonneg hE_nn _)))]
          congr 1
          have hr_pow : (r : ℝ) ^ p * (r : ℝ) = (r : ℝ) ^ (p + 1) := by
            rw [Real.rpow_add hr_pos, Real.rpow_one]
          dsimp only [C_cerrai]
          rw [mul_assoc ((r : ℝ) ^ p * (r : ℝ)), ← mul_assoc ((r : ℝ) ^ p * (r : ℝ)), hr_pow]
          ring
  have hS_int : Integrable (fun ω ↦ S_Γ ω ^ p) P := by
    refine ⟨hS_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral,
      lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg (hS_nn ω) _)]
    exact lt_of_le_of_lt hlint_bd ENNReal.ofReal_lt_top
  refine ⟨hS_int, ?_⟩
  have hS_ofReal := ofReal_integral_eq_lintegral_ofReal hS_int
    (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hS_nn ω) _)
  have hrhs_nn : 0 ≤ C_cerrai * E ^ (p / 2) * ∫ ω, M_Φ ω ^ p ∂P :=
    mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hE_nn _))
      (integral_nonneg fun ω ↦ Real.rpow_nonneg (hM_nn ω) _)
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp (hS_ofReal.trans_le hlint_bd)

/-- Private non-degenerate witness for `rdMildConv_spatial_bdg` on a nontrivial filtered
probability space (`r = 1`, `α = 1 / 8`, `T = 1`, `lam = 0`, `M_Φ = 1`). -/
private theorem witness_rdMildConv_spatial_bdg :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ) (W : Fin 1 → ℕ → ℝ≥0 → Ω → ℝ)
      (p C_cerrai : ℝ),
      2 ≤ p ∧ 0 < C_cerrai ∧
      IsNormalCylindricalBrownian ℱ (fun q : Fin 1 × ℕ ↦ W q.1 q.2) P ∧
      IsReactionDiffusionMildConv ℱ P W 0 (0 : ℝ≥0 → Ω → RDStateSpace 1)
        (0 : ℝ≥0 → Ω → RDStateSpace 1) ∧
      0 < ∫ _ω, (1 : ℝ) ^ p ∂P ∧
      0 < ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (-(2 * (1 / 8 : ℝ) + 1 / 2)) * Real.exp (-2 * 0 * s) ∧
      Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖(0 : ℝ≥0 → Ω → RDStateSpace 1) t ω‖) ''
        Set.Iic (1 : ℝ).toNNReal)) ^ p) P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖(0 : ℝ≥0 → Ω → RDStateSpace 1) t ω‖) ''
        Set.Iic (1 : ℝ).toNNReal)) ^ p ∂P ≤
        C_cerrai *
          (∫ s in Set.Ioo (0 : ℝ) 1,
            s ^ (-(2 * (1 / 8 : ℝ) + 1 / 2)) * Real.exp (-2 * 0 * s)) ^ (p / 2) *
          ∫ _ω, (1 : ℝ) ^ p ∂P := by
  obtain ⟨Ω, mΩ, hnt, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian (Fin 1 × ℕ)
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let W : Fin 1 → ℕ → ℝ≥0 → Ω → ℝ := fun i k ↦ β (i, k)
  have hW : IsNormalCylindricalBrownian ℱ (fun q : Fin 1 × ℕ ↦ W q.1 q.2) P := hβ
  obtain ⟨p_star, hp_star, hmain⟩ :=
    rdMildConv_spatial_bdg.{0} (r := 1) one_pos (α := 1 / 8) (by norm_num)
  obtain ⟨C_cerrai, hC_pos, hbd⟩ := hmain p_star le_rfl 1 one_pos
  have hconv0 := isReactionDiffusionMildConv_zero hW 0
  have ⟨hint, hineq⟩ := hbd hW le_rfl (isStronglyProgressiveOn_const ℱ (1 : ℝ).toNNReal 0)
    hconv0 (fun _ ↦ le_rfl) (fun t _ ↦ by by_cases h : (1 : ℝ).toNNReal ≤ t <;> simp)
    (fun _ ↦ zero_le_one) (integrable_const _) (Eventually.of_forall fun _ _ _ _ ↦ by simp)
  have hE_pos : 0 < ∫ s in Set.Ioo (0 : ℝ) 1,
      s ^ (-(2 * (1 / 8 : ℝ) + 1 / 2)) * Real.exp (-2 * 0 * s) := by
    have hval : ∫ s in Set.Ioo (0 : ℝ) 1,
        s ^ (-(2 * (1 / 8 : ℝ) + 1 / 2)) * Real.exp (-2 * 0 * s) =
      ∫ s in (0 : ℝ)..1, s ^ (-3 / 4 : ℝ) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      exact intervalIntegral.integral_congr fun _ _ ↦ by norm_num
    rw [hval, integral_rpow (Or.inl (by norm_num))]; norm_num
  exact ⟨Ω, mΩ, hnt, ℱ, P, W, p_star, C_cerrai, hp_star, hC_pos, hβ, hconv0,
    by simp [Real.one_rpow], hE_pos, hint, hineq⟩

end MainTheorem

end PaperLib.ProbabilityTheory

end
