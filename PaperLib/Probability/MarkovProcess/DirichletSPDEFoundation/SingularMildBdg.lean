module

public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.HilbertMartingaleBdg
public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.SingularMildKernel

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.CylindricalGirsanovKL
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.StochasticFactorization
import PaperLib.Probability.VariationalSPDE.CylindricalBdg
import PaperLib.Probability.VariationalSPDE.CylindricalElem
import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Da Prato–Zabczyk Singular Mild Convolutions and $L^p$ BDG Estimates

Unconditional proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Da Prato–Zabczyk singular mild stochastic convolution existence and Burkholder–Davis–Gundy $L^p$
bounds (`exists_stronglyProgressive_singularMildStochasticConv_bdg`,
`singularMildConvBdg_of_isSpectralEmbedding`), together with reusable $L^p$ kernel integrability,
$L^2(P)$ Itô polarization (`IsCylindricalHSWienerIntegral.integral_mul_eq_innerSL`), and singular
convolution uniqueness (`ae_eq_of_isSingularMildStochasticConv_of_aestronglyMeasurable_prod`).

## Main results

- `PaperLib.ProbabilityTheory.exists_stronglyProgressive_singularMildStochasticConv_bdg`: existence
  of a strongly progressive singular mild stochastic convolution `Z` with full $L^p$ BDG bounds and
  constant `hilbertBdgConst p`.
- `PaperLib.ProbabilityTheory.singularMildConvBdg_of_isSpectralEmbedding`: unconditional
  realization of `SingularMildConvBdgClause` under standard Lean axioms.
- `PaperLib.ProbabilityTheory.integrableOn_rpow_sub_mul_norm_and_le`: Hölder-type weighted integral
  bound for singular Abel–Riemann–Liouville convolution kernels.
- `PaperLib.ProbabilityTheory.isStronglyProgressiveOn_aestronglyMeasurable_prod`: product and
  slice measurability of strongly progressive processes.
- `PaperLib.ProbabilityTheory.IsCylindricalHSWienerIntegral.integral_mul_eq_innerSL`: $L^2(P)$ Itô
  polarization for rank-one Hilbert–Schmidt stochastic integrals.
- `PaperLib.ProbabilityTheory.ae_eq_of_isSingularMildStochasticConv_of_aestronglyMeasurable_prod`:
  almost-everywhere identification of jointly measurable singular mild convolutions.

## References

- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, Theorem 4.36 and Chapter 5, DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

universe u v

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Strongly Progressive Singular Mild Stochastic Convolution and BDG Estimate -/

section SingularMildBdg

/-- **Existence of a strongly progressive singular mild stochastic convolution and $L^p$ BDG
estimate** (Da Prato & Zabczyk, 2014, Theorem 4.36), proved unconditionally under standard Lean
axioms with explicit BDG constant `hilbertBdgConst p`. -/
theorem exists_stronglyProgressive_singularMildStochasticConv_bdg {H H₀ : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) {p : ℝ} (hp : 2 ≤ p)
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β P)
    {α lam T : ℝ} (hα : α ∈ Ioo (0 : ℝ) (η₀ / 2)) (hlam : 0 ≤ lam) (hT : 0 < T)
    {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {M_Φ : Ω → ℝ}
    (hprog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ s ω (e₀ j)))
    (hsymm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ s ω))
    (hM_nn : ∀ ω, 0 ≤ M_Φ ω) (hM_int : Integrable (fun ω ↦ M_Φ ω ^ p) P)
    (hΦ_bd : ∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) T, ‖Φ s.toNNReal ω‖ ≤ M_Φ ω) :
    ∃ Z : ℝ≥0 → Ω → H,
      IsStronglyProgressiveOn ℱ T.toNNReal Z ∧
      IsSingularMildStochasticConv ℱ P β b ev e₀ α lam
        (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) Z ∧
      (∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ Z s.toNNReal ω) (volume.restrict (Ioo 0 T))) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Z s.toNNReal ω‖ ^ p) (Ioo 0 T) volume) ∧
      Integrable (fun q : ℝ × Ω ↦ ‖Z q.1.toNNReal q.2‖ ^ p)
        ((volume.restrict (Ioo 0 T)).prod P) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        Integrable (fun ω ↦ ‖Z t.toNNReal ω‖ ^ p) P ∧
        Integrable (fun ω ↦ (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
          ∑' j, ‖Real.exp (-lam * (t - s)) •
            b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
              (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2)) P ∧
        ∫ ω, ‖Z t.toNNReal ω‖ ^ p ∂P ≤ hilbertBdgConst p *
          ∫ ω, (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
            ∑' j, ‖Real.exp (-lam * (t - s)) •
              b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
                (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2) ∂P := by
  classical
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hev := (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
  have hα_ico : α ∈ Ico (0 : ℝ) (η₀ / 2) := ⟨hα.1.le, hα.2⟩
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  obtain ⟨G₀, hG₀_meas, hG₀_ae, hG₀_spec⟩ :=
    exists_null_mask_set hΦ_bd (fun ⦃N⦄ hN hPN ↦ hβ.measurableSet_zero_of_null hN hPN)
  let Φ_mask : ℝ≥0 → Ω → (H₀ →L[ℝ] H) := fun s ω ↦
    if ω ∈ G₀ then (if (s : ℝ) ≤ T then Φ s ω else 0) else 0
  have hΦm_prog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ_mask s ω (e₀ j)) :=
    fun j t ht ↦ by
      have hG_set : @MeasurableSet (Iic t × Ω) (Subtype.instMeasurableSpace.prod (ℱ t))
          {p : Iic t × Ω | p.2 ∈ G₀} :=
        (@measurable_snd (Iic t) Ω Subtype.instMeasurableSpace (ℱ t))
          (ℱ.mono (bot_le : 0 ≤ t) G₀ hG₀_meas)
      have hsm : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
          (fun p : Iic t × Ω ↦ if p.2 ∈ G₀ then Φ p.1 p.2 (e₀ j) else 0) :=
        StronglyMeasurable.ite hG_set (hprog j t ht) stronglyMeasurable_const
      rw [show (fun p : Iic t × Ω ↦ Φ_mask p.1 p.2 (e₀ j)) =
          (fun p : Iic t × Ω ↦ if p.2 ∈ G₀ then Φ p.1 p.2 (e₀ j) else 0) from funext fun p ↦ by
        have hp_le : (p.1 : ℝ) ≤ T := (NNReal.coe_le_coe.mpr (p.1.2.trans ht)).trans_eq hT_coe
        by_cases hG : p.2 ∈ G₀ <;> simp [Φ_mask, hp_le, hG]]
      exact hsm
  have hΦm_symm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ_mask s ω) :=
    fun s ω hs0 hsT ↦ by
      by_cases hG : ω ∈ G₀
      · simpa [Φ_mask, hG, hsT] using hsymm s ω hs0 hsT
      · simp [Φ_mask, hG]
  have hΦm_bd : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → ‖Φ_mask s ω‖ ≤ M_Φ ω :=
    fun s ω hs0 hsT ↦ by
      by_cases hG : ω ∈ G₀
      · simp only [Φ_mask, hG, ↓reduceIte, hsT]
        simpa [Real.toNNReal_coe] using hG₀_spec ω hG (s : ℝ) ⟨hs0, hsT⟩
      · simpa [Φ_mask, hG] using hM_nn ω
  have hM_meas : AEStronglyMeasurable M_Φ P := by
    have heq : M_Φ = fun ω ↦ (M_Φ ω ^ p) ^ (1 / p) := by
      ext ω
      rw [← Real.rpow_mul (hM_nn ω), mul_one_div_cancel (by linarith), Real.rpow_one]
    rw [heq]
    exact (hM_int.aemeasurable.pow_const (1 / p)).aestronglyMeasurable
  have hM_sq_int : Integrable (fun ω ↦ M_Φ ω ^ 2) P :=
    integrable_sq_of_nonneg_integrable_rpow hM_nn hp hM_meas hM_int
  have hΦm_ae : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, Φ_mask s ω = if (s : ℝ) ≤ T then Φ s ω else 0 :=
    hG₀_ae.mono fun ω hG s ↦ by simp [Φ_mask, hG]
  have hK_all : ∀ t : ℝ≥0, ∃ Y : ℝ≥0 → Ω → H,
      IsCylindricalHSWienerIntegral ℱ P β b (max T.toNNReal t)
        (singularOp b ev hev e₀ α lam T Φ_mask t) Y ∧
      Martingale Y ℱ P ∧ (∀ ω, Continuous (fun s ↦ Y s ω)) ∧
      (∀ s ω, Y s ω = Y (min s (max T.toNNReal t)) ω) := fun t ↦ by
    obtain ⟨hK_prog, hK_hs, hK_ae, r, hr, C, hC, h2αr, hbound⟩ :=
      singularOp_hsNorm_sq_integrable hemb hα_ico hlam hΦm_prog hΦm_symm hΦm_bd t (max T.toNNReal t)
    have hrpow_int : IntegrableOn (fun s : ℝ ↦ ((t : ℝ) - s) ^ (-(2 * α + r)))
        (Icc (0 : ℝ) (t : ℝ)) := by
      have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := (t : ℝ))
        (by linarith : -1 < -(2 * α + r))).comp_sub_left (t : ℝ)).symm
      rw [sub_self, sub_zero] at h1
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg).mp h1
    let Ct : ℝ := C * ∫ s in Icc (0 : ℝ) (t : ℝ), ((t : ℝ) - s) ^ (-(2 * α + r))
    have hK_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) (max T.toNNReal t : ℝ),
        (singularOp b ev hev e₀ α lam T Φ_mask t s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
      have hsm : StronglyMeasurable[ℱ (max T.toNNReal t)] (fun ω ↦
          ∫ s in Icc (0 : ℝ) (max T.toNNReal t : ℝ),
            (singularOp b ev hev e₀ α lam T Φ_mask t s.toNNReal ω).hilbertSchmidtNorm ^ 2) :=
        (isStronglyProgressiveOn_hilbertSchmidtNorm_sq b hK_prog
          hK_hs).stronglyMeasurable_setIntegral_Icc le_rfl
      refine (hM_sq_int.const_mul Ct).mono' (hsm.mono (ℱ.le _)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
      have hdom : IntegrableOn (fun s : ℝ ↦
          if s < (t : ℝ) then C * M_Φ ω ^ 2 * ((t : ℝ) - s) ^ (-(2 * α + r)) else 0)
          (Icc 0 (max T.toNNReal t : ℝ)) := by
        have h1 : IntegrableOn (fun s : ℝ ↦ C * M_Φ ω ^ 2 * ((t : ℝ) - s) ^ (-(2 * α + r)))
            (Icc (0 : ℝ) (t : ℝ)) := hrpow_int.const_mul _
        refine ((h1.integrable_indicator measurableSet_Icc).integrableOn.mono_set
          (subset_univ _)).congr_fun (fun s hsm ↦ ?_) measurableSet_Icc
        rw [Set.indicator_apply]
        by_cases hmem : s ∈ Icc (0 : ℝ) (t : ℝ) <;> by_cases hst : s < (t : ℝ)
        · simp [hmem, hst]
        · have hteq : s = (t : ℝ) := le_antisymm hmem.2 (not_lt.mp hst)
          subst hteq
          simp only [hmem, ↓reduceIte, lt_self_iff_false, sub_self]
          rw [Real.zero_rpow (by linarith [hα.1, hr.1])]; ring
        · exact False.elim (hmem ⟨hsm.1, hst.le⟩)
        · simp [hmem, hst]
      have hmono := setIntegral_mono_on (hK_ae ω) hdom measurableSet_Icc fun s hs ↦ hbound ω s hs
      have hdom_le : ∫ s in Icc (0 : ℝ) (max T.toNNReal t : ℝ),
            (if s < (t : ℝ) then C * M_Φ ω ^ 2 * ((t : ℝ) - s) ^ (-(2 * α + r)) else 0) ≤
          Ct * M_Φ ω ^ 2 := by
        have hIoc : ∫ s in Ioc (t : ℝ) (max T.toNNReal t : ℝ),
            (if s < (t : ℝ) then C * M_Φ ω ^ 2 * ((t : ℝ) - s) ^ (-(2 * α + r)) else 0) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [not_lt.mpr hs.1.le]
        have heq_t : ∫ s in Icc (0 : ℝ) (t : ℝ),
            (if s < (t : ℝ) then C * M_Φ ω ^ 2 * ((t : ℝ) - s) ^ (-(2 * α + r)) else 0) =
            ∫ s in Icc (0 : ℝ) (t : ℝ), C * M_Φ ω ^ 2 * ((t : ℝ) - s) ^ (-(2 * α + r)) := by
          refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
          by_cases hst : s < (t : ℝ)
          · simp [hst]
          · have hteq : s = (t : ℝ) := le_antisymm hs.2 (not_lt.mp hst)
            subst hteq
            simp only [lt_self_iff_false, ↓reduceIte, sub_self]
            rw [Real.zero_rpow (by linarith [hα.1, hr.1])]; ring
        have hunion : Icc (0 : ℝ) (t : ℝ) ∪ Ioc (t : ℝ) (max T.toNNReal t : ℝ) =
            Icc (0 : ℝ) (max T.toNNReal t : ℝ) :=
          Set.Icc_union_Ioc_eq_Icc t.coe_nonneg (NNReal.coe_le_coe.mpr (le_max_right _ _))
        have hdisj : Disjoint (Icc (0 : ℝ) (t : ℝ)) (Ioc (t : ℝ) (max T.toNNReal t : ℝ)) :=
          disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1.2
        rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
          (hdom.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (le_max_right _ _))))
          (hdom.mono_set (Ioc_subset_Icc_self.trans
            (Icc_subset_Icc_left t.coe_nonneg))),
          hIoc, add_zero, heq_t, integral_const_mul]
        dsimp [Ct]; ring_nf; exact le_rfl
      exact hmono.trans hdom_le
    exact hβ.exists_isCylindricalHSWienerIntegral b (max T.toNNReal t) hK_prog hK_hs
      (Eventually.of_forall hK_ae) hK_int
  choose Y hY_int hY_mart hY_cont hY_stop using hK_all
  let X_raw : ℝ≥0 → Ω → H := fun t ω ↦ Y t t ω
  have hX_adapt : ∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (X_raw t) := fun t ↦
    (hY_int t).hasContinuousSupMoment.stronglyAdapted (le_max_right _ _)
  have hX_zero : ∀ ω, X_raw 0 ω = 0 := fun ω ↦ (hY_int 0).eval_zero ω
  have hX_coord : ∀ (t : ℝ≥0) (k : ℕ), ∃ J : ℝ≥0 → Ω → ℝ,
      IsCylindricalHSWienerIntegral ℱ P β b t
        (fun s ω ↦ if s < t then
          (((t : ℝ) - (s : ℝ)) ^ (-α) * Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ)))) •
            innerSL ℝ ((if (s : ℝ) ≤ T then Φ s ω else 0) (e₀ k)) else 0) J ∧
      (∀ᵐ ω ∂P, ⟪X_raw t ω, b k⟫_ℝ = J t ω) := fun t k ↦ by
    let J : ℝ≥0 → Ω → ℝ := fun s ω ↦ ⟪b k, Y t s ω⟫_ℝ
    have hJ_comp : IsCylindricalHSWienerIntegral ℱ P β b t
        (fun s ω ↦ (innerSL ℝ (b k)).comp (singularOp b ev hev e₀ α lam T Φ_mask t s ω)) J :=
      isCylindricalHSWienerIntegral_mono_horizon (le_max_right _ _)
        ((hY_int t).inner_const hβ (b k))
    let Ψk : ℝ≥0 → Ω → (H →L[ℝ] ℝ) := fun s ω ↦ if s < t then
      (((t : ℝ) - (s : ℝ)) ^ (-α) * Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ)))) •
        innerSL ℝ ((if (s : ℝ) ≤ T then Φ s ω else 0) (e₀ k)) else 0
    have hΨk_prog : IsStronglyProgressiveOn ℱ t Ψk := by
      intro u hu
      let mU : MeasurableSpace (Iic u × Ω) := Subtype.instMeasurableSpace.prod (ℱ u)
      let Φ_cut : Iic u × Ω → H := fun p ↦
        if (p.1 : ℝ) ≤ T then Φ (min p.1.1 T.toNNReal) p.2 (e₀ k) else 0
      have hΦ_cut_sm : StronglyMeasurable[mU] Φ_cut := by
        have hcoe_mU : @Measurable (Iic u × Ω) ℝ mU inferInstance
            (fun p : Iic u × Ω ↦ (p.1 : ℝ)) :=
          (NNReal.continuous_coe.measurable.comp continuous_subtype_val.measurable).comp
            (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ u))
        have hset : @MeasurableSet (Iic u × Ω) mU {p : Iic u × Ω | (p.1 : ℝ) ≤ T} :=
          hcoe_mU measurableSet_Iic
        refine StronglyMeasurable.ite hset ?_ stronglyMeasurable_const
        by_cases huT : u ≤ T.toNNReal
        · rw [show (fun p : Iic u × Ω ↦ Φ (min p.1.1 T.toNNReal) p.2 (e₀ k)) =
              (fun p : Iic u × Ω ↦ Φ p.1.1 p.2 (e₀ k)) from funext fun p ↦ by
            congr 2; exact min_eq_left (p.1.2.trans huT)]
          exact hprog k u huT
        · let ψ : Iic u × Ω → Iic T.toNNReal × Ω :=
            fun p ↦ (⟨min p.1.1 T.toNNReal, min_le_right _ _⟩, p.2)
          have hTle : T.toNNReal ≤ u := le_of_not_ge huT
          have hψ : @Measurable (Iic u × Ω) (Iic T.toNNReal × Ω) mU
              (Subtype.instMeasurableSpace.prod (ℱ T.toNNReal)) ψ := by
            refine @Measurable.prodMk (Iic u × Ω) mU (Iic T.toNNReal) Ω
              Subtype.instMeasurableSpace (ℱ T.toNNReal) _ _ ?_ ?_
            · exact ((continuous_subtype_val.measurable.min measurable_const).comp
                (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ u))).subtype_mk
            · exact (@measurable_snd (Iic u) Ω Subtype.instMeasurableSpace (ℱ T.toNNReal)).mono
                (MeasurableSpace.prod_mono le_rfl (ℱ.mono hTle)) le_rfl
          exact (hprog k T.toNNReal le_rfl).comp_measurable hψ
      have _ : SecondCountableTopology H := secondCountableTopology_of_hilbertBasis b
      let mH : MeasurableSpace H := borel H
      have _ : BorelSpace H := ⟨rfl⟩
      have hpair : @Measurable (Iic u × Ω) (ℝ × H) mU inferInstance
          (fun p : Iic u × Ω ↦ ((p.1 : ℝ), Φ_cut p)) :=
        ((NNReal.continuous_coe.measurable.comp continuous_subtype_val.measurable).comp
          (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ u))).prodMk hΦ_cut_sm.measurable
      let sc : ℝ → ℝ := fun r ↦ ((t : ℝ) - r) ^ (-α) * Real.exp (-(ev k + lam) * ((t : ℝ) - r))
      have hsc_meas : Measurable sc :=
        ((measurable_const.sub measurable_id).pow_const (-α)).mul
          (Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub measurable_id)))
      have hsc_sm : StronglyMeasurable[mU] (fun p : Iic u × Ω ↦ sc (p.1 : ℝ)) :=
        (hsc_meas.comp ((NNReal.continuous_coe.measurable.comp
          continuous_subtype_val.measurable).comp
            (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ u)))).stronglyMeasurable
      have hlin_sm : StronglyMeasurable[mU] (fun p : Iic u × Ω ↦ innerSL ℝ (Φ_cut p)) :=
        (innerSL ℝ (E := H)).continuous.comp_stronglyMeasurable hΦ_cut_sm
      have hcond : @MeasurableSet (Iic u × Ω) mU {p : Iic u × Ω | p.1.1 < t} :=
        (continuous_subtype_val.measurable.comp
          (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ u))) measurableSet_Iio
      rw [show (fun p : Iic u × Ω ↦ Ψk p.1.1 p.2) =
          (fun p : Iic u × Ω ↦ if p.1.1 < t then sc (p.1 : ℝ) • innerSL ℝ (Φ_cut p) else 0) from
        funext fun p ↦ by
          by_cases hpt : p.1.1 < t
          · by_cases hpT : (p.1 : ℝ) ≤ T
            · have hle : p.1.1 ≤ T.toNNReal := NNReal.coe_le_coe.mp (hpT.trans_eq hT_coe.symm)
              simp [Ψk, hpt, Φ_cut, hpT, sc, min_eq_left hle]
            · simp [Ψk, hpt, Φ_cut, hpT]
          · simp [Ψk, hpt]]
      exact StronglyMeasurable.ite hcond (hsc_sm.smul hlin_sm) stronglyMeasurable_const
    have hΨk_hs : ∀ s ≤ t, ∀ ω, (Ψk s ω).IsHilbertSchmidt := fun s _ ω ↦ by
      by_cases hst : s < t
      · simp only [Ψk, hst, ↓reduceIte]
        let v := (if (s : ℝ) ≤ T then Φ s ω else 0) (e₀ k)
        let sc := ((t : ℝ) - (s : ℝ)) ^ (-α) * Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ)))
        rw [(sc • innerSL ℝ v).isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b,
          ContinuousLinearMap.hilbertSchmidtEnergy_def]
        have htsum : (∑' j : ℕ, ‖(sc • innerSL ℝ v) (b j)‖ₑ ^ 2) =
            ENNReal.ofReal (sc ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) := by
          have hterm : ∀ j : ℕ, ‖(sc • innerSL ℝ v) (b j)‖ₑ ^ 2 =
              ENNReal.ofReal (sc ^ 2) * ENNReal.ofReal (⟪b j, v⟫_ℝ ^ 2) := fun j ↦ by
            simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm v (b j)]
            rw [← eNorm_pow, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_pow,
              Real.norm_eq_abs, sq_abs, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
          have hsum_nn : Summable (fun j : ℕ ↦ ⟪b j, v⟫_ℝ ^ 2) :=
            (b.summable_norm_sq_inner v).congr fun j ↦ by simp [Real.norm_eq_abs, sq_abs]
          have htsum_eq : ∑' j : ℕ, ⟪b j, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
            simpa [Real.norm_eq_abs, sq_abs] using b.tsum_norm_sq_inner v
          simp_rw [hterm, ENNReal.tsum_mul_left]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_nn, htsum_eq]
        rw [htsum]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      · simp [Ψk, hst, ContinuousLinearMap.isHilbertSchmidt_zero]
    have hae_eq : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) t)),
        (innerSL ℝ (b k)).comp (singularOp b ev hev e₀ α lam T Φ_mask t s.toNNReal ω) =
          Ψk s.toNNReal ω := by
      have hne0 : ∀ᵐ s : ℝ ∂(volume.restrict (Icc (0 : ℝ) t)), s ≠ 0 :=
        ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
      have hnet : ∀ᵐ s : ℝ ∂(volume.restrict (Icc (0 : ℝ) t)), s ≠ (t : ℝ) :=
        ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
      filter_upwards [hΦm_ae] with ω hω
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne0, hnet] with s hs hs0 hst_ne
      have hs_pos : 0 < (s.toNNReal : ℝ) := by
        rw [Real.coe_toNNReal s hs.1]; exact lt_of_le_of_ne hs.1 hs0.symm
      have hs_lt : s.toNNReal < t := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs.1]
        exact lt_of_le_of_ne hs.2 hst_ne
      by_cases hsT : (s.toNNReal : ℝ) ≤ T
      · rw [singularOp_comp_inner_eq b hemb hα_ico hlam hΦm_symm hs_pos hs_lt hsT k, hω s.toNNReal]
        simp only [Ψk, hs_lt, hsT, ↓reduceIte]
      · have hzero : singularOp b ev hev e₀ α lam T Φ_mask t s.toNNReal ω = 0 :=
          singularOp_eq_zero b ev hev e₀ α lam T Φ_mask ω fun h ↦ hsT h.2.2
        rw [hzero, ContinuousLinearMap.comp_zero]
        simp only [Ψk, hs_lt, hsT, ↓reduceIte, zero_apply, map_zero, smul_zero]
    refine ⟨J, hJ_comp.congr_integrand_ae hΨk_prog hΨk_hs hae_eq,
      Eventually.of_forall fun ω ↦ real_inner_comm _ _⟩
  have hbdg : ∀ t ∈ Icc (0 : ℝ) T,
      Integrable (fun ω ↦ ‖X_raw t.toNNReal ω‖ ^ p) P ∧
      Integrable (fun ω ↦ (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
        ∑' j, ‖Real.exp (-lam * (t - s)) •
          b.spectralSemigroupOp ev hev (t - s) (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2)) P ∧
      ∫ ω, ‖X_raw t.toNNReal ω‖ ^ p ∂P ≤ hilbertBdgConst p *
        ∫ ω, (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
          ∑' j, ‖Real.exp (-lam * (t - s)) •
            b.spectralSemigroupOp ev hev (t - s) (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2) ∂P := by
    intro t ht
    obtain ⟨_, _, _, _, _, _, hbd_int_mask⟩ := integral_singular_semigroup_hilbertSchmidt_le hemb
      hα hlam hT hp hΦm_prog hΦm_symm hM_nn hM_int hΦm_bd
    have hint_mask := hbd_int_mask t ht
    have hae_rhs : (fun ω ↦ (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
          ∑' j, ‖Real.exp (-lam * (t - s)) •
            b.spectralSemigroupOp ev hev (t - s) (Φ_mask s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2)) =ᵐ[P]
        fun ω ↦ (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
          ∑' j, ‖Real.exp (-lam * (t - s)) •
            b.spectralSemigroupOp ev hev (t - s) (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2) := by
      filter_upwards [hΦm_ae] with ω hω
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hω s.toNNReal]
      have hsT : (s.toNNReal : ℝ) ≤ T := by
        rw [Real.coe_toNNReal s hs.1.le]; exact hs.2.le.trans ht.2
      simp only [hsT, ↓reduceIte]
    have hint_orig : Integrable (fun ω ↦ (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
        ∑' j, ‖Real.exp (-lam * (t - s)) •
          b.spectralSemigroupOp ev hev (t - s) (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2)) P :=
      hint_mask.congr hae_rhs
    have ht_le_M : t.toNNReal ≤ max T.toNNReal t.toNNReal := le_max_right _ _
    have hae_K : (fun ω ↦ (∫ s in Icc (0 : ℝ) (t.toNNReal : ℝ),
          (singularOp b ev hev e₀ α lam T Φ_mask t.toNNReal s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^
          (p / 2)) =ᵐ[P]
        fun ω ↦ (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
          ∑' j, ‖Real.exp (-lam * (t - s)) •
            b.spectralSemigroupOp ev hev (t - s) (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2) := by
      filter_upwards [hΦm_ae] with ω hω
      congr 1
      have htc : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
      rw [htc, integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [singularOp_hsNorm_sq_eq b hemb hα_ico hlam hΦm_symm t.toNNReal s.toNNReal ω]
      have hsc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
      have hs_lt : s.toNNReal < t.toNNReal := by rw [← NNReal.coe_lt_coe, hsc, htc]; exact hs.2
      have hsT : s ≤ T := hs.2.le.trans ht.2
      simp only [htc, hω s.toNNReal, hsc, hs.1, hs_lt, hsT, and_self, ↓reduceIte]
    have hK_p_int : Integrable (fun ω ↦ (∫ s in Icc (0 : ℝ) (t.toNNReal : ℝ),
        (singularOp b ev hev e₀ α lam T Φ_mask t.toNNReal s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^
        (p / 2)) P := hint_orig.congr hae_K.symm
    have hbdg_t := IsCylindricalHSWienerIntegral.memLp_and_integral_norm_rpow_le_bdg hβ ht_le_M
      (hY_int t.toNNReal) (by linarith : 0 < p) hK_p_int
    refine ⟨hbdg_t.2.2.1, hint_orig, ?_⟩
    calc ∫ ω, ‖X_raw t.toNNReal ω‖ ^ p ∂P
        ≤ hilbertBdgConst p * ∫ ω, (∫ s in Icc (0 : ℝ) (t.toNNReal : ℝ),
            (singularOp b ev hev e₀ α lam T Φ_mask t.toNNReal s.toNNReal ω).hilbertSchmidtNorm ^
              2) ^ (p / 2) ∂P := hbdg_t.2.2.2
      _ = hilbertBdgConst p * ∫ ω, (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
            ∑' j, ‖Real.exp (-lam * (t - s)) •
              b.spectralSemigroupOp ev hev (t - s) (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2) ∂P :=
          by rw [integral_congr_ae hae_K]
  have hX_cont : ∀ t ∈ Icc (0 : ℝ) T,
      Tendsto (fun u ↦ ∫ ω, ‖X_raw u.toNNReal ω - X_raw t.toNNReal ω‖ ^ p ∂P)
        (𝓝[Icc (0 : ℝ) T] t) (𝓝 0) :=
    singularOp_diff_Lp_tendsto hβ hemb hα_ico hlam hT hp hΦm_prog hΦm_symm hM_nn hM_int
      hΦm_bd hY_int
  obtain ⟨Z, hZ_prog, hZ_zero, hZ_ae, hZ_s_meas, hZ_ae_int, hZ_prod_int⟩ :=
    exists_isStronglyProgressiveOn_ae_eq_of_continuous_Lp hT (by linarith : 1 ≤ p)
      (X := fun t ω ↦ X_raw t.toNNReal ω)
      (fun t _ ↦ hX_adapt t.toNNReal) (fun ω ↦ by simpa using hX_zero ω)
      (fun t ht ↦ (hbdg t ht).1) hX_cont
  let Z_full : ℝ≥0 → Ω → H := fun t ω ↦ if (t : ℝ) ≤ T then Z t ω else X_raw t ω
  have hZf_prog : IsStronglyProgressiveOn ℱ T.toNNReal Z_full := fun u hu ↦ by
    rw [show (fun q : Iic u × Ω ↦ Z_full q.1.1 q.2) = (fun q : Iic u × Ω ↦ Z q.1.1 q.2) from
      funext fun q ↦ by
        have hq : (q.1.1 : ℝ) ≤ T := (NNReal.coe_le_coe.mpr (q.1.2.trans hu)).trans_eq hT_coe
        simp only [Z_full, hq, ↓reduceIte]]
    exact hZ_prog u hu
  have hZf_adapt : StronglyAdapted ℱ Z_full := fun t ↦ by
    by_cases ht : (t : ℝ) ≤ T
    · have hle_t : t ≤ T.toNNReal := NNReal.coe_le_coe.mp (ht.trans_eq hT_coe.symm)
      rw [show Z_full t = Z t from funext fun ω ↦ by simp only [Z_full, ht, ↓reduceIte]]
      exact hZ_prog.stronglyAdapted hle_t
    · rw [show Z_full t = X_raw t from funext fun ω ↦ by simp only [Z_full, ht, ↓reduceIte]]
      exact hX_adapt t
  have hZf_zero : ∀ ω, Z_full 0 ω = 0 := fun ω ↦ by simp [Z_full, hT.le, hZ_zero ω]
  have hZf_conv : IsSingularMildStochasticConv ℱ P β b ev e₀ α lam
      (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) Z_full := by
    rw [isSingularMildStochasticConv_iff]
    refine ⟨hZf_adapt, hZf_zero, fun t k ↦ ?_⟩
    obtain ⟨J, hJ_int, hJ_ae⟩ := hX_coord t k
    refine ⟨J, hJ_int, ?_⟩
    by_cases ht : (t : ℝ) ≤ T
    · have hae_Z := hZ_ae (t : ℝ) ⟨t.coe_nonneg, ht⟩
      rw [Real.toNNReal_coe] at hae_Z
      filter_upwards [hae_Z, hJ_ae] with ω hωZ hωJ
      simp only [Z_full, ht, ↓reduceIte]
      rw [hωZ, hωJ]
    · filter_upwards [hJ_ae] with ω hωJ
      simp only [Z_full, ht, ↓reduceIte]
      exact hωJ
  have hZf_Ioo_eq : ∀ s ∈ Ioo (0 : ℝ) T, ∀ ω, Z_full s.toNNReal ω = Z s.toNNReal ω :=
    fun s hs ω ↦ by
      have hsT : (s.toNNReal : ℝ) ≤ T := by
        rw [Real.coe_toNNReal s hs.1.le]; exact hs.2.le
      simp only [Z_full, hsT, ↓reduceIte]
  have hZf_s_meas : ∀ ω,
      AEStronglyMeasurable (fun s : ℝ ↦ Z_full s.toNNReal ω) (volume.restrict (Ioo 0 T)) :=
    fun ω ↦ (hZ_s_meas ω).congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hZf_Ioo_eq s hs ω).symm)
  have hZf_ae_int : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ ‖Z_full s.toNNReal ω‖ ^ p) (Ioo 0 T) volume :=
    hZ_ae_int.mono fun ω hω ↦ hω.congr_fun
      (fun s hs ↦ by rw [hZf_Ioo_eq s hs ω]) measurableSet_Ioo
  have hZf_prod_int : Integrable (fun q : ℝ × Ω ↦ ‖Z_full q.1.toNNReal q.2‖ ^ p)
      ((volume.restrict (Ioo 0 T)).prod P) := by
    refine hZ_prod_int.congr ?_
    have hae_q : ∀ᵐ q : ℝ × Ω ∂((volume.restrict (Ioo 0 T)).prod P), q.1 ∈ Ioo 0 T :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioo)
    exact hae_q.mono fun q hq ↦ by dsimp only; rw [hZf_Ioo_eq q.1 hq q.2]
  refine ⟨Z_full, hZf_prog, hZf_conv, hZf_s_meas, hZf_ae_int, hZf_prod_int, fun t ht ↦ ?_⟩
  have hae_t : Z_full t.toNNReal =ᵐ[P] X_raw t.toNNReal := by
    have ht' : (t.toNNReal : ℝ) ≤ T := by rw [Real.coe_toNNReal t ht.1]; exact ht.2
    filter_upwards [hZ_ae t ht] with ω hω
    simp only [Z_full, ht', ↓reduceIte]
    exact hω
  obtain ⟨h1, h2, h3⟩ := hbdg t ht
  refine ⟨h1.congr (hae_t.mono fun ω hω ↦ by simp [hω]), h2, ?_⟩
  calc ∫ ω, ‖Z_full t.toNNReal ω‖ ^ p ∂P
      = ∫ ω, ‖X_raw t.toNNReal ω‖ ^ p ∂P :=
        integral_congr_ae (hae_t.mono fun ω hω ↦ by simp [hω])
    _ ≤ _ := h3

/-- Unconditional realization of the Da Prato–Zabczyk singular mild convolution BDG clause under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem singularMildConvBdg_of_isSpectralEmbedding {H H₀ : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_bdg : ℝ, 0 < C_bdg ∧
      ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {β : ℕ → ℝ≥0 → Ω → ℝ}, IsNormalCylindricalBrownian ℱ β P →
        ∀ {α lam T : ℝ}, α ∈ Ioo (0 : ℝ) (η₀ / 2) → 0 ≤ lam → 0 < T →
        ∀ {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {M_Φ : Ω → ℝ},
          (∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ s ω (e₀ j))) →
          (∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ s ω)) →
          (∀ ω, 0 ≤ M_Φ ω) → Integrable (fun ω ↦ M_Φ ω ^ p) P →
          (∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) T, ‖Φ s.toNNReal ω‖ ≤ M_Φ ω) →
          ∃ Z : ℝ≥0 → Ω → H,
            IsSingularMildStochasticConv ℱ P β b ev e₀ α lam
              (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) Z ∧
            (∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ Z s.toNNReal ω)
              (volume.restrict (Ioo 0 T))) ∧
            (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Z s.toNNReal ω‖ ^ p) (Ioo 0 T) volume) ∧
            Integrable (fun q : ℝ × Ω ↦ ‖Z q.1.toNNReal q.2‖ ^ p)
              ((volume.restrict (Ioo 0 T)).prod P) ∧
            ∀ t ∈ Icc (0 : ℝ) T,
              Integrable (fun ω ↦ ‖Z t.toNNReal ω‖ ^ p) P ∧
              Integrable (fun ω ↦ (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
                ∑' j, ‖Real.exp (-lam * (t - s)) •
                  b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
                    (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2)) P ∧
              ∫ ω, ‖Z t.toNNReal ω‖ ^ p ∂P ≤ C_bdg *
                ∫ ω, (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
                  ∑' j, ‖Real.exp (-lam * (t - s)) •
                    b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
                      (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2) ∂P := by
  refine ⟨hilbertBdgConst p, hilbertBdgConst_pos p, ?_⟩
  intro Ω mΩ ℱ P β hβ α lam T hα hlam hT Φ M_Φ hprog hsymm hM_nn hM_int hΦ_bd
  obtain ⟨Z, _, h1, h2, h3, h4, h5⟩ :=
    exists_stronglyProgressive_singularMildStochasticConv_bdg hemb hp hβ hα hlam hT
      hprog hsymm hM_nn hM_int hΦ_bd
  exact ⟨Z, h1, h2, h3, h4, h5⟩

end SingularMildBdg

/-! ### 2. Reusable $L^p$ Kernel, Hilbert–Schmidt Rank-One, and Itô Polarization Helpers -/

section SingularMildHelpers

private lemma rpow_mul_le_add_rpow {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    a * b ≤ a ^ p + b ^ q := by
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < q := by positivity
  by_cases ha0 : a = 0
  · subst ha0; simp only [zero_mul, Real.zero_rpow hp0.ne', zero_add]
    exact Real.rpow_nonneg hb q
  by_cases hb0 : b = 0
  · subst hb0; simp only [mul_zero, Real.zero_rpow hq0.ne', add_zero]
    exact Real.rpow_nonneg ha p
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  by_cases hle : a ^ p ≤ b ^ q
  · have ha_le : a ≤ b ^ (q / p) := by
      calc a = (a ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul ha, mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ ≤ (b ^ q) ^ (1 / p) := Real.rpow_le_rpow (Real.rpow_nonneg ha p) hle (by positivity)
        _ = b ^ (q / p) := by rw [← Real.rpow_mul hb, mul_one_div]
    have hqp1 : q / p + 1 = q := by
      have hpq' : q * (1 / p + 1 / q) = q * 1 := congrArg (q * ·) hpq
      rw [mul_add, mul_one_div, mul_one_div_cancel hq0.ne', mul_one] at hpq'
      exact hpq'
    calc a * b ≤ b ^ (q / p) * b := mul_le_mul_of_nonneg_right ha_le hb
      _ = b ^ q := by
          conv_lhs => rhs; rw [← Real.rpow_one b]
          rw [← Real.rpow_add hb_pos, hqp1]
      _ ≤ a ^ p + b ^ q := le_add_of_nonneg_left (Real.rpow_nonneg ha p)
  · have hle' : b ^ q ≤ a ^ p := le_of_not_ge hle
    have hb_le : b ≤ a ^ (p / q) := by
      calc b = (b ^ q) ^ (1 / q) := by
              rw [← Real.rpow_mul hb, mul_one_div_cancel hq0.ne', Real.rpow_one]
        _ ≤ (a ^ p) ^ (1 / q) := Real.rpow_le_rpow (Real.rpow_nonneg hb q) hle' (by positivity)
        _ = a ^ (p / q) := by rw [← Real.rpow_mul ha, mul_one_div]
    have hpq1 : 1 + p / q = p := by
      have hpq' : p * (1 / p + 1 / q) = p * 1 := congrArg (p * ·) hpq
      rw [mul_add, mul_one_div_cancel hp0.ne', mul_one_div, mul_one] at hpq'
      linarith
    calc a * b ≤ a * a ^ (p / q) := mul_le_mul_of_nonneg_left hb_le ha
      _ = a ^ p := by
          conv_lhs => lhs; rw [← Real.rpow_one a]
          rw [← Real.rpow_add ha_pos, hpq1]
      _ ≤ a ^ p + b ^ q := le_add_of_nonneg_right (Real.rpow_nonneg hb q)

/-- Hölder-type weighted integral estimate on $(0, t)$ for singular kernel $(t - s)^{\alpha - 1}$
with $1 / p < \alpha$ and $p > 1$. -/
theorem integrableOn_rpow_sub_mul_norm_and_le {H : Type*} [NormedAddCommGroup H]
    {p α t : ℝ} (hp : 1 < p) (hα0 : 1 / p < α) (ht : 0 < t)
    {f : ℝ → H} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 t)))
    (hf_lp : IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 t) volume) :
    IntegrableOn (fun s ↦ (t - s) ^ (α - 1) * ‖f s‖) (Ioo 0 t) volume ∧
      (∫ s in Ioo 0 t, (t - s) ^ (α - 1) * ‖f s‖) ^ p ≤
        (2 * (∫ s in Ioo 0 t, (t - s) ^ ((p / (p - 1)) * (α - 1))) ^ ((p - 1) / p)) ^ p *
          ∫ s in Ioo 0 t, ‖f s‖ ^ p := by
  set q : ℝ := p / (p - 1)
  have hp0 : 0 < p := by positivity
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq : 1 < q := (one_lt_div hp1).mpr (by linarith)
  have hq0 : 0 < q := by positivity
  have hpq : 1 / p + 1 / q = 1 := by
    dsimp [q]; field_simp [hp0.ne', hp1.ne']; ring
  have h1q : 1 / q = (p - 1) / p := by
    dsimp [q]; field_simp [hp0.ne', hp1.ne']
  have hexp : -1 < q * (α - 1) := by
    have hmul : q * (α - 1) + 1 = q * (α - 1 / p) := by
      have hpq' : q * (1 / p + 1 / q) = q * 1 := congrArg (q * ·) hpq
      rw [mul_add, mul_one_div_cancel hq0.ne', mul_one] at hpq'
      linarith
    have hpos : 0 < q * (α - 1 / p) := mul_pos hq0 (sub_pos.mpr hα0)
    linarith
  have hq_int : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (q * (α - 1))) (Ioo 0 t) volume := by
    have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) hexp).comp_sub_left
      t).symm
    rw [sub_self, sub_zero] at h1
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp h1).mono_set
      Ioo_subset_Ioc_self
  have hsm_prod : AEStronglyMeasurable (fun s : ℝ ↦ (t - s) ^ (α - 1) * ‖f s‖)
      (volume.restrict (Ioo 0 t)) :=
    (((measurable_const.sub measurable_id).pow_const (α - 1)).aestronglyMeasurable).mul
      hf_meas.norm
  have hint_prod : IntegrableOn (fun s ↦ (t - s) ^ (α - 1) * ‖f s‖) (Ioo 0 t) volume := by
    refine (hf_lp.add hq_int).mono' hsm_prod
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
    have hnn : 0 ≤ (t - s) ^ (α - 1) := Real.rpow_nonneg hts _
    rw [Real.norm_of_nonneg (mul_nonneg hnn (norm_nonneg _)), mul_comm]
    have hle := rpow_mul_le_add_rpow (norm_nonneg (f s)) hnn hp hq hpq
    rw [← Real.rpow_mul hts, mul_comm (α - 1) q] at hle
    exact hle
  refine ⟨hint_prod, ?_⟩
  set Kq : ℝ := ∫ s in Ioo 0 t, (t - s) ^ (q * (α - 1))
  have hKq_pos : 0 < Kq := by
    have hsupp :
        0 < volume (Function.support (fun s : ℝ ↦ (t - s) ^ (q * (α - 1))) ∩ Ioo 0 t) := by
      have hsub : Ioo 0 t ⊆
          Function.support (fun s : ℝ ↦ (t - s) ^ (q * (α - 1))) ∩ Ioo 0 t := fun s hs ↦
        ⟨(Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).ne', hs⟩
      calc 0 < volume (Ioo 0 t) := by simp [Real.volume_Ioo, ht]
        _ ≤ _ := measure_mono hsub
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioo).mono
        fun s hs ↦ Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
      hq_int).mpr hsupp
  set U : ℝ := ∫ s in Ioo 0 t, ‖f s‖ ^ p
  have hU_nn : 0 ≤ U :=
    setIntegral_nonneg measurableSet_Ioo fun s _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rcases eq_or_lt_of_le hU_nn with hU0 | hU_pos
  · have hU0' : U = 0 := hU0.symm
    have hae_fp : (fun s ↦ ‖f s‖ ^ p) =ᵐ[volume.restrict (Ioo 0 t)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun s ↦ Real.rpow_nonneg (norm_nonneg _) _) hf_lp).mp hU0'
    have hae_fn : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), (t - s) ^ (α - 1) * ‖f s‖ = 0 :=
      hae_fp.mono fun s hs ↦ by
        have hns : ‖f s‖ = 0 :=
          (Real.rpow_eq_zero (norm_nonneg _) hp0.ne').mp (by simpa using hs)
        simp [hns]
    rw [integral_eq_zero_of_ae hae_fn, Real.zero_rpow hp0.ne']
    exact mul_nonneg (Real.rpow_nonneg (by positivity) p) hU_nn
  · set u : ℝ := U ^ (1 / p)
    set v : ℝ := Kq ^ (1 / q)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hU_pos _
    have hv_pos : 0 < v := Real.rpow_pos_of_pos hKq_pos _
    have hup : u ^ p = U := by
      dsimp [u]; rw [← Real.rpow_mul hU_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hvq : v ^ q = Kq := by
      dsimp [v]; rw [← Real.rpow_mul hKq_pos.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hpt_le : ∀ s ∈ Ioo 0 t,
        ((t - s) ^ (α - 1) * ‖f s‖) / (u * v) ≤
          ‖f s‖ ^ p / U + (t - s) ^ (q * (α - 1)) / Kq := fun s hs ↦ by
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
      have h1 := rpow_mul_le_add_rpow (div_nonneg (norm_nonneg (f s)) hu_pos.le)
        (div_nonneg (Real.rpow_nonneg hts (α - 1)) hv_pos.le) hp hq hpq
      rw [Real.div_rpow (norm_nonneg _) hu_pos.le, hup,
        Real.div_rpow (Real.rpow_nonneg hts (α - 1)) hv_pos.le, hvq,
        ← Real.rpow_mul hts, mul_comm (α - 1) q] at h1
      rw [show ((t - s) ^ (α - 1) * ‖f s‖) / (u * v) =
        (‖f s‖ / u) * ((t - s) ^ (α - 1) / v) by ring]
      exact h1
    have hint_rhs : IntegrableOn (fun s ↦ ‖f s‖ ^ p / U + (t - s) ^ (q * (α - 1)) / Kq)
        (Ioo 0 t) volume := (hf_lp.div_const U).add (hq_int.div_const Kq)
    have hmono :=
      setIntegral_mono_on (hint_prod.div_const (u * v)) hint_rhs measurableSet_Ioo hpt_le
    have hrhs_eq : ∫ s in Ioo 0 t, (‖f s‖ ^ p / U + (t - s) ^ (q * (α - 1)) / Kq) = 2 := by
      rw [integral_add (hf_lp.div_const U) (hq_int.div_const Kq),
        integral_div, integral_div, show ∫ s in Ioo 0 t, ‖f s‖ ^ p = U from rfl,
        show ∫ s in Ioo 0 t, (t - s) ^ (q * (α - 1)) = Kq from rfl,
        div_self hU_pos.ne', div_self hKq_pos.ne']; norm_num
    rw [integral_div, hrhs_eq, div_le_iff₀ (mul_pos hu_pos hv_pos)] at hmono
    have hmul_le : ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * ‖f s‖ ≤ (2 * v) * u := by linarith
    have hI_nn : 0 ≤ ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * ‖f s‖ :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (norm_nonneg _)
    calc (∫ s in Ioo 0 t, (t - s) ^ (α - 1) * ‖f s‖) ^ p
        ≤ ((2 * v) * u) ^ p := Real.rpow_le_rpow hI_nn hmul_le hp0.le
      _ = (2 * v) ^ p * u ^ p := Real.mul_rpow (by positivity) hu_pos.le
      _ = (2 * Kq ^ ((p - 1) / p)) ^ p * U := by
          rw [hup, show v = Kq ^ ((p - 1) / p) by simp [v, h1q]]

/-- A strongly progressive process on `[0, T]` induces an `AEStronglyMeasurable` product map on
`(Ioo 0 T) × Ω` as well as `AEStronglyMeasurable` slices for every `ω`. -/
theorem isStronglyProgressiveOn_aestronglyMeasurable_prod {H : Type*}
    [NormedAddCommGroup H] {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {T : ℝ} {Z : ℝ≥0 → Ω → H}
    (hZ : IsStronglyProgressiveOn ℱ T.toNNReal Z) :
    AEStronglyMeasurable (fun q : ℝ × Ω ↦ Z q.1.toNNReal q.2)
      ((volume.restrict (Ioo 0 T)).prod P) ∧
    ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ Z s.toNNReal ω) (volume.restrict (Ioo 0 T)) := by
  let ψ : ℝ × Ω → Iic T.toNNReal × Ω :=
    fun q ↦ (⟨min q.1.toNNReal T.toNNReal, min_le_right _ _⟩, q.2)
  have hψ_meas : @Measurable (ℝ × Ω) (Iic T.toNNReal × Ω)
      ((inferInstance : MeasurableSpace ℝ).prod mΩ)
      (Subtype.instMeasurableSpace.prod mΩ) ψ := by
    refine @Measurable.prodMk (ℝ × Ω) ((inferInstance : MeasurableSpace ℝ).prod mΩ)
      (Iic T.toNNReal) Ω Subtype.instMeasurableSpace mΩ _ _ ?_ ?_
    · exact ((continuous_real_toNNReal.measurable.min measurable_const).comp
        (@measurable_fst ℝ Ω _ mΩ)).subtype_mk
    · exact @measurable_snd ℝ Ω _ mΩ
  have hZm : StronglyMeasurable[Subtype.instMeasurableSpace.prod mΩ]
      (fun q : Iic T.toNNReal × Ω ↦ Z q.1.1 q.2) :=
    (hZ T.toNNReal le_rfl).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T.toNNReal))
  have hsm_cut : StronglyMeasurable (fun q : ℝ × Ω ↦ Z (min q.1.toNNReal T.toNNReal) q.2) :=
    hZm.comp_measurable hψ_meas
  have hae_q : ∀ᵐ q : ℝ × Ω ∂((volume.restrict (Ioo 0 T)).prod P), q.1 ∈ Ioo 0 T :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Ioo)
  refine ⟨hsm_cut.aestronglyMeasurable.congr (hae_q.mono fun q hq ↦ ?_), fun ω ↦ ?_⟩
  · have hle : q.1.toNNReal ≤ T.toNNReal := Real.toNNReal_mono hq.2.le
    dsimp only; rw [min_eq_left hle]
  · have hslice : StronglyMeasurable (fun s : ℝ ↦ Z (min s.toNNReal T.toNNReal) ω) :=
      hsm_cut.comp_measurable (measurable_id.prodMk measurable_const)
    refine hslice.aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    have hle : s.toNNReal ≤ T.toNNReal := Real.toNNReal_mono hs.2.le
    dsimp only; rw [min_eq_left hle]

/-- $L^2(P)$ Itô polarization identity for real-valued cylindrical Hilbert–Schmidt Wiener
integrals with rank-one integrands sharing the same vector process `v`. -/
theorem IsCylindricalHSWienerIntegral.integral_mul_eq_innerSL {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (b : HilbertBasis ℕ ℝ H) (t : ℝ≥0)
    {sc₁ sc₂ : ℝ≥0 → ℝ} {v : ℝ≥0 → Ω → H} {I₁ I₂ : ℝ≥0 → Ω → ℝ}
    (hI₁ : IsCylindricalHSWienerIntegral ℱ P β b t
      (fun s ω ↦ sc₁ s • innerSL ℝ (v s ω)) I₁)
    (hI₂ : IsCylindricalHSWienerIntegral ℱ P β b t
      (fun s ω ↦ sc₂ s • innerSL ℝ (v s ω)) I₂) :
    ∫ ω, I₁ t ω * I₂ t ω ∂P =
      ∫ ω, (∫ s in Icc (0 : ℝ) (t : ℝ),
        sc₁ s.toNNReal * sc₂ s.toNNReal * ‖v s.toNNReal ω‖ ^ 2) ∂P := by
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have h1_sq : Integrable (fun ω ↦ (I₁ t ω) ^ 2) P := by
    have h := (IsCylindricalHSWienerIntegral.memLp_and_integral_norm_rpow_le_bdg hβ le_rfl hI₁
      (by norm_num : (0 : ℝ) < 2)
      (by simpa using hI₁.integrable_integral_hilbertSchmidtNorm_sq)).2.2.1
    simpa [Real.norm_eq_abs, sq_abs] using h
  have h2_sq : Integrable (fun ω ↦ (I₂ t ω) ^ 2) P := by
    have h := (IsCylindricalHSWienerIntegral.memLp_and_integral_norm_rpow_le_bdg hβ le_rfl hI₂
      (by norm_num : (0 : ℝ) < 2)
      (by simpa using hI₂.integrable_integral_hilbertSchmidtNorm_sq)).2.2.1
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hadd := hI₁.wAdd hβ hI₂
  have hsub := hI₁.wSub hβ hI₂
  have hiso_add := hadd.integral_norm_sq_eq le_rfl
  have hiso_sub := hsub.integral_norm_sq_eq le_rfl
  have hprod_int : Integrable (fun ω ↦ I₁ t ω * I₂ t ω) P := by
    have h1m : AEStronglyMeasurable (I₁ t) P :=
      ((hI₁.hasContinuousSupMoment.stronglyAdapted le_rfl).mono (ℱ.le t)).aestronglyMeasurable
    have h2m : AEStronglyMeasurable (I₂ t) P :=
      ((hI₂.hasContinuousSupMoment.stronglyAdapted le_rfl).mono (ℱ.le t)).aestronglyMeasurable
    refine ((h1_sq.add h2_sq).div_const 2).mono' (h1m.mul h2m) (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|I₁ t ω| - |I₂ t ω|), sq_abs (I₁ t ω), sq_abs (I₂ t ω)]
  have hI_add_int : Integrable (fun ω ↦ ‖I₁ t ω + I₂ t ω‖ ^ 2) P := by
    have heq : (fun ω ↦ ‖I₁ t ω + I₂ t ω‖ ^ 2) =
        fun ω ↦ (I₁ t ω) ^ 2 + 2 * (I₁ t ω * I₂ t ω) + (I₂ t ω) ^ 2 := by
      ext ω; simp only [Real.norm_eq_abs, sq_abs]; ring
    rw [heq]; exact (h1_sq.add (hprod_int.const_mul 2)).add h2_sq
  have hI_sub_int : Integrable (fun ω ↦ ‖I₁ t ω - I₂ t ω‖ ^ 2) P := by
    have heq : (fun ω ↦ ‖I₁ t ω - I₂ t ω‖ ^ 2) =
        fun ω ↦ (I₁ t ω) ^ 2 - 2 * (I₁ t ω * I₂ t ω) + (I₂ t ω) ^ 2 := by
      ext ω; simp only [Real.norm_eq_abs, sq_abs]; ring
    rw [heq]; exact (h1_sq.sub (hprod_int.const_mul 2)).add h2_sq
  have hlin_add : ∀ s ω, (sc₁ s • innerSL ℝ (v s ω) + sc₂ s • innerSL ℝ (v s ω)) =
      innerSL ℝ ((sc₁ s + sc₂ s) • v s ω) := fun s ω ↦ by
    ext x
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  have hlin_sub : ∀ s ω, (sc₁ s • innerSL ℝ (v s ω) - sc₂ s • innerSL ℝ (v s ω)) =
      innerSL ℝ ((sc₁ s - sc₂ s) • v s ω) := fun s ω ↦ by
    ext x
    simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  have hpol_lhs : 4 * ∫ ω, I₁ t ω * I₂ t ω ∂P =
      ∫ ω, ‖I₁ t ω + I₂ t ω‖ ^ 2 ∂P - ∫ ω, ‖I₁ t ω - I₂ t ω‖ ^ 2 ∂P := by
    rw [← integral_sub hI_add_int hI_sub_int, ← integral_const_mul]
    congr 1; ext ω; simp only [Real.norm_eq_abs, sq_abs]; ring
  have hae_add := hadd.ae_integrableOn_hilbertSchmidtNorm_sq
  have hae_sub := hsub.ae_integrableOn_hilbertSchmidtNorm_sq
  have hae_eq : (fun ω ↦ (∫ s in Icc (0 : ℝ) (t : ℝ),
        (sc₁ s.toNNReal • innerSL ℝ (v s.toNNReal ω) +
          sc₂ s.toNNReal • innerSL ℝ (v s.toNNReal ω)).hilbertSchmidtNorm ^ 2) -
        (∫ s in Icc (0 : ℝ) (t : ℝ),
          (sc₁ s.toNNReal • innerSL ℝ (v s.toNNReal ω) -
            sc₂ s.toNNReal • innerSL ℝ (v s.toNNReal ω)).hilbertSchmidtNorm ^ 2)) =ᵐ[P]
      fun ω ↦ 4 * ∫ s in Icc (0 : ℝ) (t : ℝ),
        sc₁ s.toNNReal * sc₂ s.toNNReal * ‖v s.toNNReal ω‖ ^ 2 := by
    filter_upwards [hae_add, hae_sub] with ω hωa hωs
    rw [← integral_sub hωa hωs, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    rw [hlin_add, hlin_sub, hilbertSchmidtNorm_innerSL_sq, hilbertSchmidtNorm_innerSL_sq,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have hpol_rhs :
      (∫ ω, (∫ s in Icc (0 : ℝ) (t : ℝ),
        (sc₁ s.toNNReal • innerSL ℝ (v s.toNNReal ω) +
          sc₂ s.toNNReal • innerSL ℝ (v s.toNNReal ω)).hilbertSchmidtNorm ^ 2) ∂P) -
      (∫ ω, (∫ s in Icc (0 : ℝ) (t : ℝ),
        (sc₁ s.toNNReal • innerSL ℝ (v s.toNNReal ω) -
          sc₂ s.toNNReal • innerSL ℝ (v s.toNNReal ω)).hilbertSchmidtNorm ^ 2) ∂P) =
      4 * ∫ ω, (∫ s in Icc (0 : ℝ) (t : ℝ),
        sc₁ s.toNNReal * sc₂ s.toNNReal * ‖v s.toNNReal ω‖ ^ 2) ∂P := by
    rw [← integral_sub hadd.integrable_integral_hilbertSchmidtNorm_sq
      hsub.integrable_integral_hilbertSchmidtNorm_sq, integral_congr_ae hae_eq,
      integral_const_mul]
  linarith [hpol_lhs, hiso_add, hiso_sub, hpol_rhs]

/-- Two singular mild stochastic convolutions with the same integrand that are both jointly
`AEStronglyMeasurable` on `(Ioo 0 T) × Ω` agree for `P`-a.e. `ω` and `volume`-a.e. `s ∈ Ioo 0 T`. -/
theorem ae_eq_of_isSingularMildStochasticConv_of_aestronglyMeasurable_prod
    {H H₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {e₀ : ℕ → H₀}
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β P)
    {α lam T : ℝ}
    {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {Z₁ Z₂ : ℝ≥0 → Ω → H}
    (hZ₁ : IsSingularMildStochasticConv ℱ P β b ev e₀ α lam Φ Z₁)
    (hZ₂ : IsSingularMildStochasticConv ℱ P β b ev e₀ α lam Φ Z₂)
    (hm₁ : AEStronglyMeasurable (fun q : ℝ × Ω ↦ Z₁ q.1.toNNReal q.2)
      ((volume.restrict (Ioo 0 T)).prod P))
    (hm₂ : AEStronglyMeasurable (fun q : ℝ × Ω ↦ Z₂ q.1.toNNReal q.2)
      ((volume.restrict (Ioo 0 T)).prod P)) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), Z₁ s.toNNReal ω = Z₂ s.toNNReal ω := by
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hpt : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, Z₁ t ω = Z₂ t ω := fun t ↦ by
    have hcoord : ∀ k : ℕ, ∀ᵐ ω ∂P, ⟪Z₁ t ω, b k⟫_ℝ = ⟪Z₂ t ω, b k⟫_ℝ := fun k ↦ by
      obtain ⟨J₁, hJ₁, hae₁⟩ := (isSingularMildStochasticConv_iff.mp hZ₁).2.2 t k
      obtain ⟨J₂, hJ₂, hae₂⟩ := (isSingularMildStochasticConv_iff.mp hZ₂).2.2 t k
      have hae_J := hJ₁.ae_forall_eq_of_ae_eq hβ hJ₂
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [hae₁, hae₂, hae_J] with ω h₁ h₂ hJ
      rw [h₁, h₂, hJ t le_rfl]
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    apply b.repr.injective; ext k
    rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm, hω k, real_inner_comm]
  let F : ℝ × Ω → ℝ := fun q ↦ min 1 ‖Z₁ q.1.toNNReal q.2 - Z₂ q.1.toNNReal q.2‖
  have hF_meas : AEStronglyMeasurable F ((volume.restrict (Ioo 0 T)).prod P) :=
    (continuous_const.min continuous_id).comp_aestronglyMeasurable (hm₁.sub hm₂).norm
  have hF_int : Integrable F ((volume.restrict (Ioo 0 T)).prod P) :=
    (integrable_const (1 : ℝ)).mono' hF_meas (Eventually.of_forall fun q ↦ by
      rw [Real.norm_of_nonneg (le_min zero_le_one (norm_nonneg _))]
      exact min_le_left _ _)
  have hint_zero : ∫ q, F q ∂((volume.restrict (Ioo 0 T)).prod P) = 0 := by
    rw [integral_prod F hF_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ ?_)
    have hzero_ω : ∀ᵐ ω ∂P, F (s, ω) = 0 := (hpt s.toNNReal).mono fun ω hω ↦ by
      simp [F, hω]
    exact integral_eq_zero_of_ae hzero_ω
  rw [integral_prod_symm F hF_int] at hint_zero
  have hint_ω_zero : ∀ᵐ ω ∂P, ∫ s in Ioo 0 T, F (s, ω) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun ω ↦
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ le_min zero_le_one (norm_nonneg _))
      hF_int.integral_prod_right).mp hint_zero
  filter_upwards [hint_ω_zero, hF_int.prod_left_ae] with ω hω_int hω_intable
  have hae_zero : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), F (s, ω) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ le_min zero_le_one (norm_nonneg _)) hω_intable).mp hω_int
  exact hae_zero.mono fun s hs ↦ by
    have hmin : min (1 : ℝ) ‖Z₁ s.toNNReal ω - Z₂ s.toNNReal ω‖ = 0 := hs
    rcases min_eq_iff.mp hmin with h1 | ⟨h0, _⟩
    · linarith
    · exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Nontrivial $\ell^2(\mathbb{N}, \mathbb{R})$ positive witness for
`exists_stronglyProgressive_singularMildStochasticConv_bdg` with strictly positive $L^2$ energy. -/
private theorem witness_singularMildBdg_l2 :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : Nontrivial H) (b : HilbertBasis ℕ ℝ H),
      let ev := fun k : ℕ ↦ (((k : ℝ) + 1) * Real.pi) ^ 2
      ∃ (_ : IsSpectralEmbedding b ev (Real.pi ^ 2) (1 / 2)
          (ContinuousLinearMap.id ℝ H) (fun k ↦ b k) 1)
        (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
        (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : ℕ → ℝ≥0 → Ω → ℝ)
        (_ : IsNormalCylindricalBrownian ℱ β P) (Z : ℝ≥0 → Ω → H),
        IsStronglyProgressiveOn ℱ (1 : ℝ).toNNReal Z ∧
        IsSingularMildStochasticConv ℱ P β b ev (fun k ↦ b k) (3 / 16) 0
          (fun s _ ↦ if (s : ℝ) ≤ 1 then ContinuousLinearMap.id ℝ H else 0) Z ∧
        0 < ∫ ω, ⟪Z 1 ω, b 0⟫_ℝ ^ 2 ∂P := by
  obtain ⟨H, inst1, inst2, inst3, instN, b, hemb⟩ := isSpectralEmbedding_dirichlet_l2
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian.{0} ℕ
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hprog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ (1 : ℝ).toNNReal
      (fun _ (_ : Ω) ↦ (ContinuousLinearMap.id ℝ H) (b j)) := fun j u _ ↦
    stronglyMeasurable_const
  have hsymm : ∀ (s : ℝ≥0) (_ : Ω), 0 < (s : ℝ) → (s : ℝ) ≤ 1 →
      IsSymmetricOnBasis b (fun k ↦ b k) (ContinuousLinearMap.id ℝ H) := by
    intro _ _ _ _
    simp [isSymmetricOnBasis_iff]
  obtain ⟨Z, hZ_prog, hZ_conv, _, _, _, _⟩ :=
    exists_stronglyProgressive_singularMildStochasticConv_bdg hemb (p := 8) (by norm_num) hβ
      (α := 3 / 16) (lam := 0) (T := 1) (by norm_num) le_rfl one_pos
      (Φ := fun _ _ ↦ ContinuousLinearMap.id ℝ H) (M_Φ := fun _ ↦ 1)
      hprog hsymm (fun _ ↦ zero_le_one) (integrable_const _)
      (Eventually.of_forall fun _ _ _ ↦ ContinuousLinearMap.norm_id_le)
  have hZ_orig : IsSingularMildStochasticConv ℱ P β b
      (fun k : ℕ ↦ (((k : ℝ) + 1) * Real.pi) ^ 2) (fun k ↦ b k) (3 / 16) 0
      (fun s _ ↦ if (s : ℝ) ≤ 1 then ContinuousLinearMap.id ℝ H else 0) Z := hZ_conv
  obtain ⟨J, hJ, hae⟩ := (isSingularMildStochasticConv_iff.mp hZ_orig).2.2 1 0
  have hiso := hJ.integral_norm_sq_eq le_rfl
  have heq_sq : ∫ ω, ⟪Z 1 ω, b 0⟫_ℝ ^ 2 ∂P =
      ∫ s in Icc (0 : ℝ) 1, (if s.toNNReal < 1 then
        ((1 - (s.toNNReal : ℝ)) ^ (-(3 / 16 : ℝ)) *
          Real.exp (-((((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 *
            (1 - (s.toNNReal : ℝ)))) ^ 2 else 0) := by
    have heq_lhs : (fun ω ↦ ⟪Z 1 ω, b 0⟫_ℝ ^ 2) =ᵐ[P] fun ω ↦ ‖J 1 ω‖ ^ 2 :=
      hae.mono fun ω hω ↦ by simp [hω, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae heq_lhs, hiso]
    trans ∫ (_ : Ω), (∫ s in Icc (0 : ℝ) 1, (if s.toNNReal < 1 then
        ((1 - (s.toNNReal : ℝ)) ^ (-(3 / 16 : ℝ)) *
          Real.exp (-((((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 *
            (1 - (s.toNNReal : ℝ)))) ^ 2 else 0)) ∂P
    · congr 1; ext ω
      rw [NNReal.coe_one]
      refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
      by_cases hs1 : s.toNNReal < 1
      · have hle1 : (s.toNNReal : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hs1.le
        simp only [hs1, hle1, ↓reduceIte, add_zero, ContinuousLinearMap.id_apply]
        rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, mul_pow, hilbertSchmidtNorm_innerSL_sq,
          b.orthonormal.norm_eq_one 0, one_pow, mul_one, Real.norm_eq_abs, sq_abs]
      · simp [hs1, ContinuousLinearMap.hilbertSchmidtNorm_zero]
    · rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  have hpos : 0 < ∫ ω, ⟪Z 1 ω, b 0⟫_ℝ ^ 2 ∂P := by
    rw [heq_sq, integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
    have hlow : ∀ s ∈ Ioo (0 : ℝ) 1, Real.exp (-2 * Real.pi ^ 2) ≤
        if s.toNNReal < 1 then
          ((1 - (s.toNNReal : ℝ)) ^ (-(3 / 16 : ℝ)) *
            Real.exp (-((((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 *
              (1 - (s.toNNReal : ℝ)))) ^ 2
        else 0 := fun s hs ↦ by
      have hsc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
      have hs1 : s.toNNReal < 1 := by rw [← NNReal.coe_lt_coe, hsc]; exact hs.2
      simp only [hs1, ↓reduceIte, hsc, Nat.cast_zero, zero_add, one_mul]
      have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
      have h1s_le : 1 - s ≤ 1 := by linarith [hs.1]
      have hrp1 : 1 ≤ (1 - s) ^ (-(3 / 16 : ℝ)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1s_pos h1s_le (by norm_num)
      have hexp : Real.exp (-Real.pi ^ 2) ≤ Real.exp (-Real.pi ^ 2 * (1 - s)) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hs.1])
      calc Real.exp (-2 * Real.pi ^ 2)
          = Real.exp (-Real.pi ^ 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ (1 * Real.exp (-Real.pi ^ 2 * (1 - s))) ^ 2 := by
            rw [one_mul]
            exact pow_le_pow_left₀ (Real.exp_pos _).le hexp 2
        _ ≤ ((1 - s) ^ (-(3 / 16 : ℝ)) * Real.exp (-Real.pi ^ 2 * (1 - s))) ^ 2 := by
            have hle' := mul_le_mul_of_nonneg_right hrp1 (Real.exp_pos (-Real.pi ^ 2 * (1 - s))).le
            exact pow_le_pow_left₀ (by positivity) hle' 2
    have hint_f : IntegrableOn (fun s : ℝ ↦ if s.toNNReal < 1 then
        ((1 - (s.toNNReal : ℝ)) ^ (-(3 / 16 : ℝ)) *
          Real.exp (-((((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 *
            (1 - (s.toNNReal : ℝ)))) ^ 2
      else 0) (Ioo 0 1) volume := by
      have hi1 : IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (-(3 / 8 : ℝ))) (Ioo 0 1) volume := by
        have hi := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
          (by norm_num : -1 < -(3 / 8 : ℝ))).comp_sub_left 1).symm
        rw [sub_self, sub_zero] at hi
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi).mono_set
          Ioo_subset_Ioc_self
      have hsm : AEStronglyMeasurable (fun s : ℝ ↦ if s.toNNReal < 1 then
          ((1 - (s.toNNReal : ℝ)) ^ (-(3 / 16 : ℝ)) *
            Real.exp (-((((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 *
              (1 - (s.toNNReal : ℝ)))) ^ 2
        else 0) (volume.restrict (Ioo 0 1)) := by
        refine Measurable.aestronglyMeasurable ?_
        refine Measurable.ite (continuous_real_toNNReal.measurable measurableSet_Iio)
          ?_ measurable_const
        refine ((((measurable_const.sub NNReal.continuous_coe.measurable).pow_const _).mul
          (Real.measurable_exp.comp (measurable_const.mul
            (measurable_const.sub NNReal.continuous_coe.measurable)))).comp
          continuous_real_toNNReal.measurable).pow_const 2
      refine hi1.mono' hsm ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
      have hsc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
      have hs1 : s.toNNReal < 1 := by rw [← NNReal.coe_lt_coe, hsc]; exact hs.2
      simp only [hs1, ↓reduceIte, hsc, Nat.cast_zero, zero_add, one_mul,
        Real.norm_of_nonneg (sq_nonneg _)]
      have hsq : ((1 - s) ^ (-(3 / 16 : ℝ))) ^ 2 = (1 - s) ^ (-(3 / 8 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hs.2.le)]; norm_num
      have hexp1 : Real.exp (-Real.pi ^ 2 * (1 - s)) ^ 2 ≤ 1 := by
        rw [← Real.exp_nat_mul, Real.exp_le_one_iff]
        norm_num
        nlinarith [Real.pi_pos, hs.2]
      rw [mul_pow, hsq]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hexp1
    have hmono := setIntegral_mono_on
      (integrable_const (Real.exp (-2 * Real.pi ^ 2)) :
        Integrable _ (volume.restrict (Ioo (0 : ℝ) 1)))
      hint_f measurableSet_Ioo hlow
    have hc_pos : 0 < ∫ _ in Ioo (0 : ℝ) 1, Real.exp (-2 * Real.pi ^ 2) := by
      simp [Real.exp_pos]
    exact hc_pos.trans_le hmono
  exact ⟨H, inst1, inst2, inst3, instN, b, hemb, Ω, mΩ, hNontriv, ℱ, P, β, hβ,
    Z, hZ_prog, hZ_orig, hpos⟩

end SingularMildHelpers

end PaperLib.ProbabilityTheory

end
