module

public import PaperLib.Probability.SpinGlassConformalKPZ.MixedParisiUpper

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Mixed $p$-Spin Parisi Variational Upper Bound (Final Assembly)

Identifies the `r = 0` and `r = 1` endpoints of `guerraNoPertPhi` averaged over the Ruelle weight
state `ωW` with the truncated free energy plus Ruelle-vec expectations, applies
`ruelleVec_log_ratio_two_cosh_exp_iteratedLim` via `exists_of_iteratedLim_fin_ge`, and concludes
`eventually_pSpinFreeEnergy_le_parisiVariationalInf`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section UpperEndpoints

private lemma abs_log_finset_sum_le' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) :
    |Real.log (∑ i ∈ s, f i)| ≤ Real.log (s.card : ℝ) + ∑ i ∈ s, |Real.log (f i)| := by
  have ⟨i₀, hi₀⟩ := hs
  have hsum_pos : 0 < ∑ i ∈ s, f i := Finset.sum_pos hf hs
  have hlo : -|Real.log (f i₀)| ≤ Real.log (∑ i ∈ s, f i) := by
    have h1 := Real.log_le_log (hf i₀ hi₀)
      (Finset.single_le_sum (fun i hi ↦ (hf i hi).le) hi₀)
    linarith [neg_abs_le (Real.log (f i₀))]
  have hlo' : -(Real.log (s.card : ℝ) + ∑ i ∈ s, |Real.log (f i)|) ≤
      Real.log (∑ i ∈ s, f i) := by
    have hc : 0 ≤ Real.log (s.card : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hs.card_pos)
    have hsi : |Real.log (f i₀)| ≤ ∑ i ∈ s, |Real.log (f i)| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (Real.log (f j))) hi₀
    linarith
  set M := ∑ i ∈ s, |Real.log (f i)|
  have hhi_sum : ∑ i ∈ s, f i ≤ (s.card : ℝ) * Real.exp M := by
    calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, Real.exp M := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [← Real.exp_log (hf i hi)]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans
            (Finset.single_le_sum (fun j _ ↦ abs_nonneg (Real.log (f j))) hi))
      _ = (s.card : ℝ) * Real.exp M := by simp
  have hhi := Real.log_le_log hsum_pos hhi_sum
  rw [Real.log_mul (Nat.cast_pos.mpr hs.card_pos).ne' (Real.exp_ne_zero _), Real.log_exp] at hhi
  exact abs_le.mpr ⟨hlo', hhi⟩

private lemma integral_guerraNoPertPhi_zero_eq {N M k : ℕ} (hN : 1 ≤ N)
    {B : Fin k → ℕ} (hB : PosBranching B) (β : ℕ → ℝ) (m a₀ b₀ : Fin k → ℝ)
    (h : ℝ) :
    Integrable
      (fun ωW : RuelleWeightState k B ↦
        guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 0 - Real.log (ruelleTotalZ m B ωW))
      (ruelleWeightMeasure k B) ∧
    ∫ ωW : RuelleWeightState k B,
      (guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 0 - Real.log (ruelleTotalZ m B ωW))
      ∂ruelleWeightMeasure k B =
      (N : ℝ) * pSpinFreeEnergy
        (Measure.infinitePi fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
        (pSpinTruncWeights M β) (fun idx ω ↦ ω idx) h +
      ∫ ω : RuelleVecState k B 1,
        (Real.log (ruelleVecTreeZ m
            (fun r j ↦ Fin.lastCases (√(N : ℝ) * b₀ r) (fun _ ↦ 0) j) B
            (fun z ↦ (∏ i : Fin 0, 2 * Real.cosh (z (Fin.castSucc i))) *
              Real.exp (z (Fin.last 0)))
            (Fin.lastCases 0 Fin.elim0) ω) -
          Real.log (ruelleTotalZ m B (vecStateWeight ω)))
        ∂ruelleVecMeasure k B 1 := by
  let P_inf := Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
  let g_inf : PSpinCouplingIndex N → (PSpinCouplingIndex N → ℝ) → ℝ :=
    fun idx ω ↦ ω idx
  let PT := Measure.pi fun _ : TruncCouplingIdx N M ↦ gaussianReal 0 1
  let PG := ruelleGaussMeasure k B
  let PGN := Measure.pi fun _ : Fin N ↦ PG
  let P₀ := Measure.pi fun _ : GuerraIdx N M k B ↦ gaussianReal 0 1
  let e := guerraIdxSplitEquiv N M k B
  have hmp := measurePreserving_guerraIdxSplit N M k B
  let Zspin (qT : TruncCouplingIdx N M → ℝ) : ℝ :=
    ∑ σ : Fin N → Bool, Real.exp
      ((∑ pJ : TruncCouplingIdx N M, qT pJ *
          (pSpinTruncWeights M β (pJ.1.1 + 2) / (N : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2)) *
          ∏ r : Fin (pJ.1.1 + 2), isingSpin (σ (pJ.2 r))) +
        h * ∑ i : Fin N, isingSpin (σ i))
  have hZspin_pos (qT : TruncCouplingIdx N M → ℝ) : 0 < Zspin qT :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hlog_Zspin_int : Integrable (fun qT ↦ Real.log (Zspin qT)) PT := by
    have h1 := integrable_logSumExp_pi_gaussian
      (fun σ : Fin N → Bool ↦ h * ∑ i : Fin N, isingSpin (σ i))
      (fun (pJ : TruncCouplingIdx N M) (σ : Fin N → Bool) ↦
        (pSpinTruncWeights M β (pJ.1.1 + 2) / (N : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2)) *
          ∏ r : Fin (pJ.1.1 + 2), isingSpin (σ (pJ.2 r)))
    refine h1.congr (.of_forall fun qT ↦ ?_)
    dsimp only [Zspin]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ congrArg Real.exp ?_
    simp_rw [mul_assoc]
    ring
  have hZspin_eq : ∫ qT, Real.log (Zspin qT) ∂PT =
      (N : ℝ) * pSpinFreeEnergy P_inf (pSpinTruncWeights M β) g_inf h := by
    have hproj := map_truncCoupling_eq_pi' N M
    let proj : (PSpinCouplingIndex N → ℝ) → (TruncCouplingIdx N M → ℝ) :=
      fun ω p ↦ ω ⟨p.1.1, p.2⟩
    have hm_proj : Measurable proj :=
      measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (⟨p.1.1, p.2⟩ : PSpinCouplingIndex N)
    have hm_log : Measurable (fun qT ↦ Real.log (Zspin qT)) :=
      Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun σ _ ↦
        Real.continuous_exp.measurable.comp
          ((Finset.measurable_sum Finset.univ fun pJ _ ↦
            ((measurable_pi_apply pJ).mul measurable_const).mul measurable_const).add
            measurable_const))
    have hcomp : ∫ qT, Real.log (Zspin qT) ∂PT =
        ∫ ω : PSpinCouplingIndex N → ℝ, Real.log (Zspin (proj ω)) ∂P_inf := by
      dsimp only [PT, P_inf]
      rw [← hproj, integral_map hm_proj.aemeasurable
        (hproj.symm ▸ hm_log.aestronglyMeasurable)]
    rw [hcomp, pSpinFreeEnergy_def]
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, mul_one_div, div_self hN0, one_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ congrArg Real.log ?_)
    dsimp only [Zspin]
    rw [pSpinPartition_def]
    refine Finset.sum_congr rfl fun σ _ ↦ congrArg Real.exp ?_
    rw [pSpinHamiltonian_pSpinTruncWeights_eq_partialSum, pSpinPartialSum_def]
    have hsum_split :
        (∑ pJ : TruncCouplingIdx N M,
          proj ω pJ *
            (pSpinTruncWeights M β (pJ.1.1 + 2) / (N : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2)) *
            ∏ r : Fin (pJ.1.1 + 2), isingSpin (σ (pJ.2 r))) =
        ∑ j ∈ Finset.range M, pSpinTerm β g_inf j σ ω := by
      rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pSpinTerm_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hj : j.1 + 2 < M + 2 := by omega
      simp only [proj, g_inf, pSpinTruncWeights_def, hj, ↓reduceIte]
      ring
    rw [hsum_split]
  obtain ⟨α₀⟩ := nonempty_ruelleLeaf hB
  have hneL : (Finset.univ : Finset (RuelleLeaf k B)).Nonempty := ⟨α₀, Finset.mem_univ _⟩
  let Zruelle (ωW : RuelleWeightState k B) (ωG : RuelleGaussState k B) : ℝ :=
    ∑ α : RuelleLeaf k B,
      leafWeight m B ωW α * Real.exp (leafField (fun r ↦ √(N : ℝ) * b₀ r) ωG α)
  have hlog_Zr_int (ωW : RuelleWeightState k B) (hgood : RuelleWeightGood ωW) :
      Integrable (fun ωG ↦ Real.log (Zruelle ωW ωG)) PG := by
    have hZ_pos (ωG : RuelleGaussState k B) : 0 < Zruelle ωW ωG :=
      Finset.sum_pos (fun α _ ↦
        mul_pos (leafWeight_pos_of_good m B hB hgood α) (Real.exp_pos _)) hneL
    have hm_Zr : Measurable (fun ωG ↦ Zruelle ωW ωG) := by
      refine Finset.measurable_sum Finset.univ fun α _ ↦
        measurable_const.mul (Real.continuous_exp.measurable.comp ?_)
      simp_rw [leafField_eq_sum_ruelleNode]
      exact Finset.measurable_sum Finset.univ fun nd _ ↦
        measurable_const.mul ((measurable_pi_apply nd).comp (ruelleGaussEquiv k B).measurable)
    have hdom : Integrable (fun ωG ↦ Real.log (Fintype.card (RuelleLeaf k B) : ℝ) +
        ∑ α : RuelleLeaf k B,
          (|Real.log (leafWeight m B ωW α)| +
            |leafField (fun r ↦ √(N : ℝ) * b₀ r) ωG α|)) PG := by
      refine (integrable_const _).add (integrable_finsetSum Finset.univ fun α _ ↦
        (integrable_const _).add ?_)
      simp_rw [leafField_eq_sum_ruelleNode]
      have hm_lf : Measurable (fun ωG ↦
          |∑ nd : RuelleNode k B,
            (if ruelleNodeMem α nd then √(N : ℝ) * b₀ (ruelleNodeDepth nd) else 0) *
              ruelleGaussEquiv k B ωG nd|) := by
        refine continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun nd _ ↦
          measurable_const.mul ((measurable_pi_apply nd).comp (ruelleGaussEquiv k B).measurable))
      have hdom_nd : Integrable (fun ωG ↦ ∑ nd : RuelleNode k B,
          |(if ruelleNodeMem α nd then √(N : ℝ) * b₀ (ruelleNodeDepth nd) else 0)| *
            |ruelleGaussEquiv k B ωG nd|) PG := by
        refine integrable_finsetSum Finset.univ fun nd _ ↦ ?_
        have hnd_int : Integrable (fun ωG ↦ |ruelleGaussEquiv k B ωG nd|) PG :=
          ((measurePreserving_eval (fun _ : RuelleNode k B ↦ gaussianReal 0 1) nd).comp
            (measurePreserving_ruelleGaussEquiv k B)).integrable_comp_of_integrable
            (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
        exact hnd_int.const_mul _
      refine hdom_nd.mono' hm_lf.aestronglyMeasurable (.of_forall fun ωG ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun nd _ ↦ ?_)
      rw [abs_mul]
    refine hdom.mono' (Real.measurable_log.comp hm_Zr).aestronglyMeasurable
      (.of_forall fun ωG ↦ ?_)
    rw [Real.norm_eq_abs]
    have hposL : ∀ α ∈ Finset.univ,
        0 < leafWeight m B ωW α * Real.exp (leafField (fun r ↦ √(N : ℝ) * b₀ r) ωG α) :=
      fun α _ ↦ mul_pos (leafWeight_pos_of_good m B hB hgood α) (Real.exp_pos _)
    have hlogL := abs_log_finset_sum_le' Finset.univ hneL hposL
    simp only [Finset.card_univ] at hlogL
    refine hlogL.trans (add_le_add le_rfl (Finset.sum_le_sum fun α _ ↦ ?_))
    rw [Real.log_mul (leafWeight_pos_of_good m B hB hgood α).ne' (Real.exp_ne_zero _),
      Real.log_exp]
    exact abs_add_le _ _
  have hphi_split (ωW : RuelleWeightState k B) (hgood : RuelleWeightGood ωW) :
      guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 0 =
        (∫ qT, Real.log (Zspin qT) ∂PT) +
          ∫ ωG, Real.log (Zruelle ωW ωG) ∂PG := by
    have hZ_pos (ωG : RuelleGaussState k B) : 0 < Zruelle ωW ωG :=
      Finset.sum_pos (fun α _ ↦
        mul_pos (leafWeight_pos_of_good m B hB hgood α) (Real.exp_pos _)) hneL
    have hrew (g : GuerraIdx N M k B → ℝ) :
        (∑ s : GuerraSpin N k B,
          Real.exp (guerraH0 (N := N) (M := M) β m a₀ b₀ ωW h 0 g s)) =
        Zspin (e g).1 * Zruelle ωW (e g).2.1 := by
      rw [Fintype.sum_prod_type]
      have hterm (σ : Fin N → Bool) (α : RuelleLeaf k B) :
          Real.exp (guerraH0 (N := N) (M := M) β m a₀ b₀ ωW h 0 g (σ, α)) =
            Real.exp ((∑ pJ : TruncCouplingIdx N M, (e g).1 pJ *
                (pSpinTruncWeights M β (pJ.1.1 + 2) /
                  (N : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2)) *
                ∏ r : Fin (pJ.1.1 + 2), isingSpin (σ (pJ.2 r))) +
              h * ∑ i : Fin N, isingSpin (σ i)) *
            (leafWeight m B ωW α *
              Real.exp (leafField (fun r ↦ √(N : ℝ) * b₀ r) (e g).2.1 α)) := by
        have hsum_g :
            (∑ p : GuerraIdx N M k B,
              g p * (Real.sqrt (1 - 0) * guerraC1 β b₀ (Sum.inl p) (σ, α) +
                Real.sqrt 0 * guerraC2 a₀ (Sum.inl p) (σ, α))) =
            (∑ pJ : TruncCouplingIdx N M, (e g).1 pJ *
                (pSpinTruncWeights M β (pJ.1.1 + 2) /
                  (N : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2)) *
                ∏ r : Fin (pJ.1.1 + 2), isingSpin (σ (pJ.2 r))) +
              leafField (fun r ↦ √(N : ℝ) * b₀ r) (e g).2.1 α := by
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          have hzero3 : (∑ x : Fin N × RuelleNode k B,
              g (Sum.inr (Sum.inr x)) *
                (Real.sqrt (1 - 0) * guerraC1 (N := N) (M := M) β b₀
                  (Sum.inl (Sum.inr (Sum.inr x))) (σ, α) +
                  Real.sqrt 0 * guerraC2 (N := N) (M := M) a₀
                    (Sum.inl (Sum.inr (Sum.inr x))) (σ, α))) = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            rw [guerraC1_def, guerraC2_def]; simp
          have h1 : (∑ pJ : TruncCouplingIdx N M,
              g (Sum.inl pJ) *
                (Real.sqrt (1 - 0) * guerraC1 (N := N) (M := M) β b₀
                  (Sum.inl (Sum.inl pJ)) (σ, α) +
                  Real.sqrt 0 * guerraC2 (N := N) (M := M) a₀
                    (Sum.inl (Sum.inl pJ)) (σ, α))) =
              ∑ pJ : TruncCouplingIdx N M, (e g).1 pJ *
                (pSpinTruncWeights M β (pJ.1.1 + 2) /
                  (N : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2)) *
                ∏ r : Fin (pJ.1.1 + 2), isingSpin (σ (pJ.2 r)) := by
            refine Finset.sum_congr rfl fun pJ _ ↦ ?_
            dsimp only [e]
            rw [guerraIdxSplitEquiv_apply_fst, guerraC1_def, guerraC2_def]
            simp [mul_assoc]
          have h2 : (∑ nd : RuelleNode k B,
              g (Sum.inr (Sum.inl nd)) *
                (Real.sqrt (1 - 0) * guerraC1 (N := N) (M := M) β b₀
                  (Sum.inl (Sum.inr (Sum.inl nd))) (σ, α) +
                  Real.sqrt 0 * guerraC2 (N := N) (M := M) a₀
                    (Sum.inl (Sum.inr (Sum.inl nd))) (σ, α))) =
              leafField (fun r ↦ √(N : ℝ) * b₀ r) (e g).2.1 α := by
            rw [leafField_eq_sum_ruelleNode]
            refine Finset.sum_congr rfl fun nd _ ↦ ?_
            have heG : ruelleGaussEquiv k B (e g).2.1 nd = g (Sum.inr (Sum.inl nd)) := by
              change ruelleGaussEquiv k B ((ruelleGaussEquiv k B).symm _) nd = _
              simp
            rw [heG, guerraC1_def]
            simp only [sub_zero, Real.sqrt_one, one_mul, Real.sqrt_zero, zero_mul, add_zero]
            split_ifs <;> ring
          rw [h1, h2, hzero3, add_zero]
        rw [guerraH0_def, guerraBaseBias_def, hsum_g]
        set S_T : ℝ := ∑ pJ : TruncCouplingIdx N M, (e g).1 pJ *
          (pSpinTruncWeights M β (pJ.1.1 + 2) /
            (N : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2)) *
          ∏ r : Fin (pJ.1.1 + 2), isingSpin (σ (pJ.2 r))
        set S_h : ℝ := h * ∑ i : Fin N, isingSpin (σ i)
        set lf : ℝ := leafField (fun r ↦ √(N : ℝ) * b₀ r) (e g).2.1 α
        have hexp_w : Real.exp (Real.log (leafWeight m B ωW α)) = leafWeight m B ωW α :=
          Real.exp_log (leafWeight_pos_of_good m B hB hgood α)
        calc Real.exp (Real.log (leafWeight m B ωW α) + S_h + (S_T + lf))
            = Real.exp (Real.log (leafWeight m B ωW α)) * Real.exp ((S_T + S_h) + lf) := by
                rw [← Real.exp_add]; congr 1; ring
          _ = leafWeight m B ωW α * (Real.exp (S_T + S_h) * Real.exp lf) := by
                rw [hexp_w, Real.exp_add]
          _ = Real.exp (S_T + S_h) * (leafWeight m B ωW α * Real.exp lf) := by ring
      simp_rw [hterm]
      rw [← Finset.sum_mul_sum]
    have hlog_rew (g : GuerraIdx N M k B → ℝ) :
        Real.log (∑ s : GuerraSpin N k B,
          Real.exp (guerraH0 (N := N) (M := M) β m a₀ b₀ ωW h 0 g s)) =
        Real.log (Zspin (e g).1) + Real.log (Zruelle ωW (e g).2.1) := by
      rw [hrew g, Real.log_mul (hZspin_pos _).ne' (hZ_pos _).ne']
    have hcomp_eq :
        guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 0 =
          ∫ p : (TruncCouplingIdx N M → ℝ) ×
              (RuelleGaussState k B × (Fin N → RuelleGaussState k B)),
            (Real.log (Zspin p.1) + Real.log (Zruelle ωW p.2.1))
            ∂(PT.prod (PG.prod PGN)) := by
      rw [guerraNoPertPhi_def]
      have hcongr : (∫ g : GuerraIdx N M k B → ℝ,
          Real.log (∑ s : GuerraSpin N k B,
            Real.exp (guerraH0 (N := N) (M := M) β m a₀ b₀ ωW h 0 g s)) ∂P₀) =
          ∫ g : GuerraIdx N M k B → ℝ,
            (Real.log (Zspin (e g).1) + Real.log (Zruelle ωW (e g).2.1)) ∂P₀ :=
        integral_congr_ae (.of_forall hlog_rew)
      rw [hcongr, ← hmp.integral_comp']
    have hint1 : Integrable (fun p : (TruncCouplingIdx N M → ℝ) ×
        (RuelleGaussState k B × (Fin N → RuelleGaussState k B)) ↦ Real.log (Zspin p.1))
        (PT.prod (PG.prod PGN)) :=
      hlog_Zspin_int.comp_fst _
    have hint2 : Integrable (fun p : (TruncCouplingIdx N M → ℝ) ×
        (RuelleGaussState k B × (Fin N → RuelleGaussState k B)) ↦ Real.log (Zruelle ωW p.2.1))
        (PT.prod (PG.prod PGN)) :=
      ((hlog_Zr_int ωW hgood).comp_fst _).comp_snd _
    have hi1 : ∫ p : (TruncCouplingIdx N M → ℝ) ×
          (RuelleGaussState k B × (Fin N → RuelleGaussState k B)),
          Real.log (Zspin p.1) ∂(PT.prod (PG.prod PGN)) =
        ∫ qT, Real.log (Zspin qT) ∂PT := by
      rw [integral_prod _ hint1]
      simp [integral_const, probReal_univ]
    have hi2 : ∫ p : (TruncCouplingIdx N M → ℝ) ×
          (RuelleGaussState k B × (Fin N → RuelleGaussState k B)),
          Real.log (Zruelle ωW p.2.1) ∂(PT.prod (PG.prod PGN)) =
        ∫ ωG, Real.log (Zruelle ωW ωG) ∂PG := by
      rw [integral_prod _ hint2]
      have hconst : (fun _ : TruncCouplingIdx N M → ℝ ↦
          ∫ x : RuelleGaussState k B × (Fin N → RuelleGaussState k B),
            Real.log (Zruelle ωW x.1) ∂(PG.prod PGN)) =
          fun _ ↦ ∫ ωG, Real.log (Zruelle ωW ωG) ∂PG := funext fun _ ↦ by
        rw [integral_prod _ ((hlog_Zr_int ωW hgood).comp_fst _)]
        simp [integral_const, probReal_univ]
      rw [integral_congr_ae (.of_forall fun qT ↦ congrFun hconst qT), integral_const,
        probReal_univ, one_smul]
    rw [hcomp_eq, integral_add hint1 hint2, hi1, hi2]
  let G1 : (Fin 1 → ℝ) → ℝ := fun z ↦
    (∏ i : Fin 0, 2 * Real.cosh (z (Fin.castSucc i))) * Real.exp (z (Fin.last 0))
  let a1 : Fin k → Fin 1 → ℝ :=
    fun r j ↦ Fin.lastCases (√(N : ℝ) * b₀ r) (fun _ ↦ 0) j
  let x1 : Fin 1 → ℝ := Fin.lastCases 0 Fin.elim0
  let f0 : RuelleVecState k B 1 → ℝ := fun ω ↦
    Real.log (ruelleVecTreeZ m a1 B G1 x1 ω) - Real.log (ruelleTotalZ m B (vecStateWeight ω))
  have hf0_int : Integrable f0 (ruelleVecMeasure k B 1) := by
    have h1 := integrable_log_ruelleVecTreeZ m a1 B (admissibleVecLeaf_two_cosh_exp 0) hB x1
    have h2 := integrable_log_ruelleVecTreeZ m a1 B (admissibleVecLeaf_const_one 1) hB x1
    have h2' : Integrable (fun ω : RuelleVecState k B 1 ↦
        Real.log (ruelleTotalZ m B (vecStateWeight ω))) (ruelleVecMeasure k B 1) :=
      h2.congr (.of_forall fun ω ↦ congrArg Real.log (ruelleVecTreeZ_const_one _ _ _ _ _))
    exact h1.sub h2'
  let eV := ruelleVecStateSplit k B 1
  have hmpV := measurePreserving_ruelleVecStateSplit k B 1
  let PG1 : Measure (Fin 1 → RuelleGaussState k B) := Measure.pi fun _ ↦ PG
  have hsplit_int : Integrable
      (fun p : RuelleWeightState k B × (Fin 1 → RuelleGaussState k B) ↦ f0 (eV.symm p))
      ((ruelleWeightMeasure k B).prod PG1) :=
    hmpV.symm.integrable_comp_of_integrable hf0_int
  have hfib_int : Integrable (fun ωW : RuelleWeightState k B ↦
      ∫ ωGv : Fin 1 → RuelleGaussState k B, f0 (eV.symm (ωW, ωGv)) ∂PG1)
      (ruelleWeightMeasure k B) :=
    hsplit_int.integral_prod_left
  have hfib_eq (ωW : RuelleWeightState k B) (hgood : RuelleWeightGood ωW) :
      (∫ ωGv : Fin 1 → RuelleGaussState k B, f0 (eV.symm (ωW, ωGv)) ∂PG1) =
        (∫ ωG : RuelleGaussState k B, Real.log (Zruelle ωW ωG) ∂PG) -
          Real.log (ruelleTotalZ m B ωW) := by
    have hpt (ωGv : Fin 1 → RuelleGaussState k B) :
        f0 (eV.symm (ωW, ωGv)) =
          Real.log (Zruelle ωW (ωGv 0)) - Real.log (ruelleTotalZ m B ωW) := by
      have hw : vecStateWeight (eV.symm (ωW, ωGv)) = ωW := vecStateWeight_combine (ωW, ωGv)
      have hg : vecStateGauss (eV.symm (ωW, ωGv)) = ωGv := vecStateGauss_combine (ωW, ωGv)
      have hz : ruelleVecTreeZ m a1 B G1 x1 (eV.symm (ωW, ωGv)) = Zruelle ωW (ωGv 0) := by
        rw [ruelleVecTreeZ_eq_sum_leafWeight, hw, hg]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        congr 1
        dsimp only [G1]
        have hp0 : (∏ i : Fin 0,
            2 * Real.cosh (x1 i.castSucc +
              leafField (fun r ↦ a1 r i.castSucc) (ωGv i.castSucc) α)) = 1 :=
          Fin.prod_univ_zero _
        rw [hp0, one_mul]
        congr 1
        simp only [x1, a1, Fin.lastCases_last, zero_add]
        rfl
      dsimp only [f0]
      rw [hz, hw]
    have hmp0 : MeasurePreserving (fun ωGv : Fin 1 → RuelleGaussState k B ↦ ωGv 0) PG1 PG :=
      measurePreserving_eval (fun _ : Fin 1 ↦ PG) 0
    have hcomp0 : (∫ ωGv : Fin 1 → RuelleGaussState k B, f0 (eV.symm (ωW, ωGv)) ∂PG1) =
        ∫ ωG : RuelleGaussState k B,
          (Real.log (Zruelle ωW ωG) - Real.log (ruelleTotalZ m B ωW)) ∂PG := by
      have hae0 : AEStronglyMeasurable
          (fun ωG ↦ Real.log (Zruelle ωW ωG) - Real.log (ruelleTotalZ m B ωW))
          (PG1.map fun ωGv : Fin 1 → RuelleGaussState k B ↦ ωGv 0) :=
        hmp0.map_eq.symm ▸ ((hlog_Zr_int ωW hgood).sub (integrable_const _)).aestronglyMeasurable
      rw [integral_congr_ae (.of_forall hpt),
        ← integral_map hmp0.measurable.aemeasurable hae0, hmp0.map_eq]
    rw [hcomp0, integral_sub (hlog_Zr_int ωW hgood) (integrable_const _), integral_const,
      probReal_univ (μ := PG), one_smul]
  have hae_eq :
      (fun ωW : RuelleWeightState k B ↦
        guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 0 - Real.log (ruelleTotalZ m B ωW))
      =ᵐ[ruelleWeightMeasure k B]
      (fun ωW : RuelleWeightState k B ↦
        (N : ℝ) * pSpinFreeEnergy P_inf (pSpinTruncWeights M β) g_inf h +
          ∫ ωGv : Fin 1 → RuelleGaussState k B, f0 (eV.symm (ωW, ωGv)) ∂PG1) := by
    filter_upwards [ae_ruelleWeightGood B] with ωW hgood
    rw [hphi_split ωW hgood, hZspin_eq, hfib_eq ωW hgood]
    ring
  refine ⟨((integrable_const _).add hfib_int).congr hae_eq.symm, ?_⟩
  rw [integral_congr_ae hae_eq, integral_add (integrable_const _) hfib_int, integral_const,
    probReal_univ, one_smul, ← integral_prod _ hsplit_int, ← hmpV.symm.integral_comp']

private lemma integral_guerraNoPertPhi_one_eq {N M k : ℕ} (_hN : 1 ≤ N)
    {B : Fin k → ℕ} (hB : PosBranching B) (β : ℕ → ℝ) (m a₀ b₀ : Fin k → ℝ)
    (h : ℝ) :
    Integrable
      (fun ωW : RuelleWeightState k B ↦
        guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 1 - Real.log (ruelleTotalZ m B ωW))
      (ruelleWeightMeasure k B) ∧
    ∫ ωW : RuelleWeightState k B,
      (guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 1 - Real.log (ruelleTotalZ m B ωW))
      ∂ruelleWeightMeasure k B =
      ∫ ω : RuelleVecState k B (N + 1),
        (Real.log (ruelleVecTreeZ m (fun r j ↦ Fin.lastCases 0 (fun _ ↦ a₀ r) j) B
            (fun z ↦ (∏ i : Fin N, 2 * Real.cosh (z (Fin.castSucc i))) *
              Real.exp (z (Fin.last N)))
            (Fin.lastCases 0 (fun _ ↦ h)) ω) -
          Real.log (ruelleTotalZ m B (vecStateWeight ω)))
        ∂ruelleVecMeasure k B (N + 1) := by
  let PT := Measure.pi fun _ : TruncCouplingIdx N M ↦ gaussianReal 0 1
  let PG := ruelleGaussMeasure k B
  let PGN := Measure.pi fun _ : Fin N ↦ PG
  let P₀ := Measure.pi fun _ : GuerraIdx N M k B ↦ gaussianReal 0 1
  let e := guerraIdxSplitEquiv N M k B
  have hmp := measurePreserving_guerraIdxSplit N M k B
  obtain ⟨α₀⟩ := nonempty_ruelleLeaf hB
  have hneL : (Finset.univ : Finset (RuelleLeaf k B)).Nonempty := ⟨α₀, Finset.mem_univ _⟩
  let Z1 (ωW : RuelleWeightState k B) (ωGv : Fin N → RuelleGaussState k B) : ℝ :=
    ∑ α : RuelleLeaf k B,
      leafWeight m B ωW α * ∏ i : Fin N, 2 * Real.cosh (h + leafField a₀ (ωGv i) α)
  have hlog_Z1_int (ωW : RuelleWeightState k B) (hgood : RuelleWeightGood ωW) :
      Integrable (fun ωGv ↦ Real.log (Z1 ωW ωGv)) PGN := by
    have hZ_pos (ωGv : Fin N → RuelleGaussState k B) : 0 < Z1 ωW ωGv :=
      Finset.sum_pos (fun α _ ↦ mul_pos (leafWeight_pos_of_good m B hB hgood α)
        (Finset.prod_pos fun i _ ↦
          by linarith [Real.one_le_cosh (h + leafField a₀ (ωGv i) α)]))
        hneL
    have hm_Z1 : Measurable (fun ωGv ↦ Z1 ωW ωGv) := by
      refine Finset.measurable_sum Finset.univ fun α _ ↦
        measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦
          measurable_const.mul (Real.continuous_cosh.measurable.comp (measurable_const.add ?_)))
      simp_rw [leafField_eq_sum_ruelleNode]
      exact Finset.measurable_sum Finset.univ fun nd _ ↦
        measurable_const.mul ((measurable_pi_apply nd).comp
          ((ruelleGaussEquiv k B).measurable.comp (measurable_pi_apply i)))
    have hdom : Integrable (fun ωGv ↦ Real.log (Fintype.card (RuelleLeaf k B) : ℝ) +
        ∑ α : RuelleLeaf k B,
          (|Real.log (leafWeight m B ωW α)| + (N : ℝ) * (Real.log 2 + |h|) +
            ∑ i : Fin N, |leafField a₀ (ωGv i) α|)) PGN := by
      refine (integrable_const _).add (integrable_finsetSum Finset.univ fun α _ ↦
        (integrable_const _).add (integrable_finsetSum Finset.univ fun i _ ↦ ?_))
      simp_rw [leafField_eq_sum_ruelleNode]
      have hm_lf : Measurable (fun ωGv : Fin N → RuelleGaussState k B ↦
          |∑ nd : RuelleNode k B,
            (if ruelleNodeMem α nd then a₀ (ruelleNodeDepth nd) else 0) *
              ruelleGaussEquiv k B (ωGv i) nd|) :=
        continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun nd _ ↦
          measurable_const.mul ((measurable_pi_apply nd).comp
            ((ruelleGaussEquiv k B).measurable.comp (measurable_pi_apply i))))
      have hdom_nd : Integrable (fun ωGv : Fin N → RuelleGaussState k B ↦
          ∑ nd : RuelleNode k B,
            |(if ruelleNodeMem α nd then a₀ (ruelleNodeDepth nd) else 0)| *
              |ruelleGaussEquiv k B (ωGv i) nd|) PGN := by
        refine integrable_finsetSum Finset.univ fun nd _ ↦ ?_
        have hnd_int : Integrable (fun ωGv : Fin N → RuelleGaussState k B ↦
            |ruelleGaussEquiv k B (ωGv i) nd|) PGN :=
          (((measurePreserving_eval (fun _ : RuelleNode k B ↦ gaussianReal 0 1) nd).comp
            (measurePreserving_ruelleGaussEquiv k B)).comp
            (measurePreserving_eval (fun _ : Fin N ↦ PG) i)).integrable_comp_of_integrable
            (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
        exact hnd_int.const_mul _
      refine hdom_nd.mono' hm_lf.aestronglyMeasurable (.of_forall fun ωGv ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun nd _ ↦ ?_)
      rw [abs_mul]
    refine hdom.mono' (Real.measurable_log.comp hm_Z1).aestronglyMeasurable
      (.of_forall fun ωGv ↦ ?_)
    rw [Real.norm_eq_abs]
    have hposL : ∀ α ∈ Finset.univ, 0 < leafWeight m B ωW α *
        ∏ i : Fin N, 2 * Real.cosh (h + leafField a₀ (ωGv i) α) := fun α _ ↦
      mul_pos (leafWeight_pos_of_good m B hB hgood α)
        (Finset.prod_pos fun i _ ↦
          by linarith [Real.one_le_cosh (h + leafField a₀ (ωGv i) α)])
    have hlogL := abs_log_finset_sum_le' Finset.univ hneL hposL
    simp only [Finset.card_univ] at hlogL
    refine hlogL.trans (add_le_add le_rfl (Finset.sum_le_sum fun α _ ↦ ?_))
    have hprod_ne : (∏ i : Fin N, 2 * Real.cosh (h + leafField a₀ (ωGv i) α)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
        linarith [Real.one_le_cosh (h + leafField a₀ (ωGv i) α)]
    rw [Real.log_mul (leafWeight_pos_of_good m B hB hgood α).ne' hprod_ne,
      Real.log_prod fun i _ ↦ by linarith [Real.one_le_cosh (h + leafField a₀ (ωGv i) α)]]
    refine (abs_add_le _ _).trans ?_
    have hcosh_bd (u : ℝ) : |Real.log (2 * Real.cosh u)| ≤ Real.log 2 + |u| := by
      have h2_le : 2 ≤ 2 * Real.cosh u := by linarith [Real.one_le_cosh u]
      have hle_exp : 2 * Real.cosh u ≤ 2 * Real.exp |u| := by
        rw [Real.cosh_eq]
        have h1 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
        have h2 : Real.exp (-u) ≤ Real.exp |u| := Real.exp_le_exp.mpr (neg_le_abs u)
        linarith
      rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
      have hlog := Real.log_le_log (by linarith) hle_exp
      rwa [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp] at hlog
    have hsum_cosh : |∑ i : Fin N, Real.log (2 * Real.cosh (h + leafField a₀ (ωGv i) α))| ≤
        (N : ℝ) * (Real.log 2 + |h|) + ∑ i : Fin N, |leafField a₀ (ωGv i) α| := by
      calc |∑ i : Fin N, Real.log (2 * Real.cosh (h + leafField a₀ (ωGv i) α))|
          ≤ ∑ i : Fin N, |Real.log (2 * Real.cosh (h + leafField a₀ (ωGv i) α))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, (Real.log 2 + (|h| + |leafField a₀ (ωGv i) α|)) :=
            Finset.sum_le_sum fun i _ ↦ (hcosh_bd _).trans (add_le_add le_rfl (abs_add_le _ _))
        _ = (N : ℝ) * (Real.log 2 + |h|) + ∑ i : Fin N, |leafField a₀ (ωGv i) α| := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            ring
    linarith
  have hphi_eq (ωW : RuelleWeightState k B) (hgood : RuelleWeightGood ωW) :
      guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 1 =
        ∫ ωGv : Fin N → RuelleGaussState k B, Real.log (Z1 ωW ωGv) ∂PGN := by
    have hrew (g : GuerraIdx N M k B → ℝ) :
        (∑ s : GuerraSpin N k B,
          Real.exp (guerraH0 (N := N) (M := M) β m a₀ b₀ ωW h 1 g s)) =
        Z1 ωW (e g).2.2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hterm (σ : Fin N → Bool) :
          Real.exp (guerraH0 (N := N) (M := M) β m a₀ b₀ ωW h 1 g (σ, α)) =
            leafWeight m B ωW α *
              Real.exp (∑ i : Fin N, isingSpin (σ i) *
                (h + leafField a₀ ((e g).2.2 i) α)) := by
        have hsum_g :
            (∑ p : GuerraIdx N M k B,
              g p * (Real.sqrt (1 - 1) * guerraC1 β b₀ (Sum.inl p) (σ, α) +
                Real.sqrt 1 * guerraC2 a₀ (Sum.inl p) (σ, α))) =
            ∑ i : Fin N, isingSpin (σ i) * leafField a₀ ((e g).2.2 i) α := by
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          have hz1 : (∑ pJ : TruncCouplingIdx N M,
              g (Sum.inl pJ) * (Real.sqrt (1 - 1) *
                guerraC1 (N := N) (M := M) β b₀ (Sum.inl (Sum.inl pJ)) (σ, α) +
                Real.sqrt 1 * guerraC2 (N := N) (M := M) a₀
                  (Sum.inl (Sum.inl pJ)) (σ, α))) = 0 :=
            Finset.sum_eq_zero fun pJ _ ↦ by rw [guerraC1_def, guerraC2_def]; simp
          have hz2 : (∑ nd : RuelleNode k B,
              g (Sum.inr (Sum.inl nd)) * (Real.sqrt (1 - 1) *
                guerraC1 (N := N) (M := M) β b₀ (Sum.inl (Sum.inr (Sum.inl nd))) (σ, α) +
                Real.sqrt 1 * guerraC2 (N := N) (M := M) a₀
                  (Sum.inl (Sum.inr (Sum.inl nd))) (σ, α))) = 0 :=
            Finset.sum_eq_zero fun nd _ ↦ by rw [guerraC1_def, guerraC2_def]; simp
          have h3 : (∑ x : Fin N × RuelleNode k B,
              g (Sum.inr (Sum.inr x)) * (Real.sqrt (1 - 1) *
                guerraC1 (N := N) (M := M) β b₀ (Sum.inl (Sum.inr (Sum.inr x))) (σ, α) +
                Real.sqrt 1 * guerraC2 (N := N) (M := M) a₀
                  (Sum.inl (Sum.inr (Sum.inr x))) (σ, α))) =
              ∑ i : Fin N, isingSpin (σ i) * leafField a₀ ((e g).2.2 i) α := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [leafField_eq_sum_ruelleNode, Finset.mul_sum]
            refine Finset.sum_congr rfl fun nd _ ↦ ?_
            have heG : ruelleGaussEquiv k B ((e g).2.2 i) nd = g (Sum.inr (Sum.inr (i, nd))) := by
              change ruelleGaussEquiv k B ((ruelleGaussEquiv k B).symm _) nd = _
              simp
            rw [heG, guerraC2_def]
            simp only [sub_self, Real.sqrt_zero, zero_mul, Real.sqrt_one, one_mul, zero_add]
            split_ifs <;> ring
          rw [hz1, hz2, h3, zero_add, zero_add]
        rw [guerraH0_def, guerraBaseBias_def, hsum_g]
        have hexp_w : Real.exp (Real.log (leafWeight m B ωW α)) = leafWeight m B ωW α :=
          Real.exp_log (leafWeight_pos_of_good m B hB hgood α)
        calc Real.exp (Real.log (leafWeight m B ωW α) + h * ∑ i, isingSpin (σ i) +
              ∑ i, isingSpin (σ i) * leafField a₀ ((e g).2.2 i) α)
            = Real.exp (Real.log (leafWeight m B ωW α)) *
                Real.exp (∑ i : Fin N,
                  isingSpin (σ i) * (h + leafField a₀ ((e g).2.2 i) α)) := by
              rw [← Real.exp_add, add_assoc]; congr 1; congr 1
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = _ := by rw [hexp_w]
      simp_rw [hterm, ← Finset.mul_sum, sum_bool_exp_mul_eq_prod_two_cosh]
    rw [guerraNoPertPhi_def]
    have hcongr : (∫ g : GuerraIdx N M k B → ℝ,
        Real.log (∑ s : GuerraSpin N k B,
          Real.exp (guerraH0 (N := N) (M := M) β m a₀ b₀ ωW h 1 g s)) ∂P₀) =
        ∫ g : GuerraIdx N M k B → ℝ, Real.log (Z1 ωW (e g).2.2) ∂P₀ :=
      integral_congr_ae (.of_forall fun g ↦ congrArg Real.log (hrew g))
    have hint_prod : Integrable (fun p : (TruncCouplingIdx N M → ℝ) ×
        (RuelleGaussState k B × (Fin N → RuelleGaussState k B)) ↦ Real.log (Z1 ωW p.2.2))
        (PT.prod (PG.prod PGN)) :=
      ((hlog_Z1_int ωW hgood).comp_snd _).comp_snd _
    have hae_prod : AEStronglyMeasurable
        (fun p : (TruncCouplingIdx N M → ℝ) ×
            (RuelleGaussState k B × (Fin N → RuelleGaussState k B)) ↦ Real.log (Z1 ωW p.2.2))
        (P₀.map e) := by
      have hm := hint_prod.aestronglyMeasurable
      dsimp only [PT, PG, PGN] at hm
      dsimp only [P₀, e]
      rwa [hmp.map_eq]
    rw [hcongr]
    dsimp only [P₀, e] at hae_prod ⊢
    rw [← integral_map hmp.measurable.aemeasurable hae_prod, hmp.map_eq]
    rw [integral_prod _ hint_prod]
    have hconst : (fun _ : TruncCouplingIdx N M → ℝ ↦
        ∫ x : RuelleGaussState k B × (Fin N → RuelleGaussState k B),
          Real.log (Z1 ωW x.2) ∂(PG.prod PGN)) =
        fun _ ↦ ∫ ωGv : Fin N → RuelleGaussState k B, Real.log (Z1 ωW ωGv) ∂PGN :=
      funext fun _ ↦ by
        rw [integral_prod _ ((hlog_Z1_int ωW hgood).comp_snd _)]
        simp [integral_const, probReal_univ]
    rw [integral_congr_ae (.of_forall fun qT ↦ congrFun hconst qT), integral_const,
      probReal_univ, one_smul]
  let G1 : (Fin (N + 1) → ℝ) → ℝ := fun z ↦
    (∏ i : Fin N, 2 * Real.cosh (z (Fin.castSucc i))) * Real.exp (z (Fin.last N))
  let a1 : Fin k → Fin (N + 1) → ℝ := fun r j ↦ Fin.lastCases 0 (fun _ ↦ a₀ r) j
  let x1 : Fin (N + 1) → ℝ := Fin.lastCases 0 (fun _ ↦ h)
  let f1 : RuelleVecState k B (N + 1) → ℝ := fun ω ↦
    Real.log (ruelleVecTreeZ m a1 B G1 x1 ω) - Real.log (ruelleTotalZ m B (vecStateWeight ω))
  have hf1_int : Integrable f1 (ruelleVecMeasure k B (N + 1)) := by
    have h1 := integrable_log_ruelleVecTreeZ m a1 B (admissibleVecLeaf_two_cosh_exp N) hB x1
    have h2 := integrable_log_ruelleVecTreeZ m a1 B (admissibleVecLeaf_const_one (N + 1)) hB x1
    have h2' : Integrable (fun ω : RuelleVecState k B (N + 1) ↦
        Real.log (ruelleTotalZ m B (vecStateWeight ω))) (ruelleVecMeasure k B (N + 1)) :=
      h2.congr (.of_forall fun ω ↦ congrArg Real.log (ruelleVecTreeZ_const_one _ _ _ _ _))
    exact h1.sub h2'
  let eV := ruelleVecStateSplit k B (N + 1)
  have hmpV := measurePreserving_ruelleVecStateSplit k B (N + 1)
  let PG1 : Measure (Fin (N + 1) → RuelleGaussState k B) := Measure.pi fun _ ↦ PG
  have hsplit_int : Integrable (fun p : RuelleWeightState k B ×
      (Fin (N + 1) → RuelleGaussState k B) ↦ f1 (eV.symm p))
      ((ruelleWeightMeasure k B).prod PG1) :=
    hmpV.symm.integrable_comp_of_integrable hf1_int
  have hfib_int : Integrable (fun ωW : RuelleWeightState k B ↦
      ∫ ωGv : Fin (N + 1) → RuelleGaussState k B, f1 (eV.symm (ωW, ωGv)) ∂PG1)
      (ruelleWeightMeasure k B) :=
    hsplit_int.integral_prod_left
  have hfib_eq (ωW : RuelleWeightState k B) (hgood : RuelleWeightGood ωW) :
      (∫ ωGv : Fin (N + 1) → RuelleGaussState k B, f1 (eV.symm (ωW, ωGv)) ∂PG1) =
        (∫ ωGv : Fin N → RuelleGaussState k B, Real.log (Z1 ωW ωGv) ∂PGN) -
          Real.log (ruelleTotalZ m B ωW) := by
    let eLast := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ RuelleGaussState k B)
      (Fin.last N)
    have hmpLast : MeasurePreserving eLast PG1 (PG.prod PGN) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ PG) (Fin.last N)
    have hpt (ωGv : Fin (N + 1) → RuelleGaussState k B) :
        f1 (eV.symm (ωW, ωGv)) =
          Real.log (Z1 ωW (eLast ωGv).2) - Real.log (ruelleTotalZ m B ωW) := by
      have hw : vecStateWeight (eV.symm (ωW, ωGv)) = ωW := vecStateWeight_combine (ωW, ωGv)
      have hg : vecStateGauss (eV.symm (ωW, ωGv)) = ωGv := vecStateGauss_combine (ωW, ωGv)
      have hz : ruelleVecTreeZ m a1 B G1 x1 (eV.symm (ωW, ωGv)) = Z1 ωW (eLast ωGv).2 := by
        rw [ruelleVecTreeZ_eq_sum_leafWeight, hw, hg]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        congr 1
        dsimp only [G1]
        have hlast_zero : Real.exp (x1 (Fin.last N) +
            leafField (fun r ↦ a1 r (Fin.last N)) (ωGv (Fin.last N)) α) = 1 := by
          have hl : ∀ ωG, leafField (fun r ↦ a1 r (Fin.last N)) ωG α = 0 := by
            intro ωG
            rw [leafField_eq_sum_ruelleNode]
            exact Finset.sum_eq_zero fun nd _ ↦ by simp [a1]
          simp [x1, hl]
        rw [hlast_zero, mul_one]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hx : x1 (Fin.castSucc i) = h := Fin.lastCases_castSucc i
        have ha : (fun r ↦ a1 r (Fin.castSucc i)) = a₀ := by
          ext r; exact Fin.lastCases_castSucc i
        have he : (eLast ωGv).2 i = ωGv (Fin.castSucc i) := by simp [eLast]; rfl
        rw [hx, ha, he]
      dsimp only [f1]
      rw [hz, hw]
    have hint_diff : Integrable (fun ωGv : Fin N → RuelleGaussState k B ↦
        Real.log (Z1 ωW ωGv) - Real.log (ruelleTotalZ m B ωW)) PGN :=
      (hlog_Z1_int ωW hgood).sub (integrable_const _)
    have hcomp_last :
        (∫ ωGv : Fin (N + 1) → RuelleGaussState k B, f1 (eV.symm (ωW, ωGv)) ∂PG1) =
        ∫ ωGv : Fin N → RuelleGaussState k B,
          (Real.log (Z1 ωW ωGv) - Real.log (ruelleTotalZ m B ωW)) ∂PGN := by
      have hae_last : AEStronglyMeasurable
          (fun x : RuelleGaussState k B × (Fin N → RuelleGaussState k B) ↦
            Real.log (Z1 ωW x.2) - Real.log (ruelleTotalZ m B ωW))
          (PG1.map eLast) := by
        have hm := (hint_diff.comp_snd PG).aestronglyMeasurable
        dsimp only [PG, PGN] at hm
        dsimp only [PG1, eLast]
        rwa [hmpLast.map_eq]
      rw [integral_congr_ae (.of_forall hpt)]
      dsimp only [PG1, eLast] at hae_last ⊢
      rw [← integral_map hmpLast.measurable.aemeasurable hae_last, hmpLast.map_eq]
      rw [integral_prod _ (hint_diff.comp_snd _)]
      simp [integral_const, probReal_univ]
    rw [hcomp_last, integral_sub (hlog_Z1_int ωW hgood) (integrable_const _), integral_const,
      probReal_univ (μ := PGN), one_smul]
  have hae_eq :
      (fun ωW : RuelleWeightState k B ↦
        guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 1 - Real.log (ruelleTotalZ m B ωW))
      =ᵐ[ruelleWeightMeasure k B]
      (fun ωW : RuelleWeightState k B ↦
        ∫ ωGv : Fin (N + 1) → RuelleGaussState k B, f1 (eV.symm (ωW, ωGv)) ∂PG1) := by
    filter_upwards [ae_ruelleWeightGood B] with ωW hgood
    rw [hphi_eq ωW hgood, hfib_eq ωW hgood]
  refine ⟨hfib_int.congr hae_eq.symm, ?_⟩
  rw [integral_congr_ae hae_eq, ← integral_prod _ hsplit_int, ← hmpV.symm.integral_comp']

end UpperEndpoints

section MainUpperBound

/-- **Mixed $p$-Spin Guerra Variational Upper Bound**: for any admissible weight sequence `β`,
external field `h : ℝ`, and `ε > 0`, for all sufficiently large `N` and any standard Gaussian
disorder `(Ω, P, g)`, `pSpinFreeEnergy P β g h < parisiVariationalInf β h + ε`. -/
theorem eventually_pSpinFreeEnergy_le_parisiVariationalInf.{u} {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ {Ω : Type u} [MeasurableSpace Ω]
      (P : Measure Ω) (g : PSpinCouplingIndex N → Ω → ℝ),
      IsStandardGaussianDisorder P g →
      pSpinFreeEnergy P β g h < parisiVariationalInf β h + ε := by
  have ht_inf := Metric.tendsto_atTop.mp (tendsto_parisiVariationalInf_trunc hβ h)
    (ε / 6) (by positivity)
  have ht_cov := Metric.tendsto_atTop.mp
    (tendsto_pSpinCovSeries_pSpinTruncWeights hβ (by norm_num : |(1 : ℝ)| ≤ 1))
    (ε / 3) (by positivity)
  obtain ⟨M₁, hM₁⟩ := ht_inf
  obtain ⟨M₂, hM₂⟩ := ht_cov
  let M : ℕ := max M₁ M₂
  have hβM : IsAdmissiblePSpinWeights (pSpinTruncWeights M β) :=
    isAdmissiblePSpinWeights_pSpinTruncWeights M hβ
  have hpar_M : parisiVariationalInf (pSpinTruncWeights M β) h <
      parisiVariationalInf β h + ε / 6 := by
    have hd := hM₁ M (le_max_left M₁ M₂)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hcov_M : (1 / 2 : ℝ) * (pSpinCovSeries β 1 -
      pSpinCovSeries (pSpinTruncWeights M β) 1) < ε / 6 := by
    have hd := hM₂ M (le_max_right M₁ M₂)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hbdd_M : BddBelow (Set.range (parisiFunctional (pSpinTruncWeights M β) h)) := by
    simpa only [Set.image_univ] using
      (isCompact_univ.image (continuous_parisiFunctionalGen hβM h)).bddBelow
  have hne_M : (Set.range (parisiFunctional (pSpinTruncWeights M β) h)).Nonempty :=
    ⟨_, parisiDiracZero, rfl⟩
  obtain ⟨v₀, ⟨ζ, rfl⟩, hv₀_lt⟩ := exists_lt_of_csInf_lt hne_M
    (by rw [← parisiVariationalInf_def]
        exact lt_add_of_pos_right (parisiVariationalInf (pSpinTruncWeights M β) h)
          (by positivity : 0 < ε / 6))
  obtain ⟨n, η, hη0, hη1, hdyad⟩ :=
    exists_strictDyadic_parisiFunctional_lt hβM ζ h (ε := ε / 6) (by positivity)
  dsimp only at hdyad
  let k : ℕ := 2 ^ n
  let m : Fin k → ℝ := strictDyadicWeights ζ n η
  let βM := pSpinTruncWeights M β
  let q : Fin (k + 1) → ℝ := fun r ↦ (r.1 : ℝ) / (k : ℝ)
  let v : Fin k → ℝ :=
    fun r ↦ pSpinCovDeriv βM (q r.succ) - pSpinCovDeriv βM (q r.castSucc)
  let θ : Fin k → ℝ :=
    fun r ↦ pSpinCovTheta βM (q r.succ) - pSpinCovTheta βM (q r.castSucc)
  let a₀ : Fin k → ℝ := fun r ↦ √(v r)
  let b₀ : Fin k → ℝ := fun r ↦ √(θ r)
  have hm_strict : StrictRuelleWeights m :=
    strictRuelleWeights_strictDyadicWeights ζ n hη0 hη1
  have hm_nn : ∀ r : Fin k, 0 < m r ∧ m r ≤ 1 :=
    fun r ↦ ⟨(hm_strict.1 r).1, (hm_strict.1 r).2.le⟩
  have hq0 : q 0 = 0 := by simp [q]
  have hq_last : q (Fin.last k) = 1 := by
    have hk_pos : (0 : ℝ) < k := by positivity
    simp [q, hk_pos.ne']
  have hq_mono : Monotone q := fun i j hij ↦ by
    dsimp only [q]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg k)
  have hq_mem (r : Fin (k + 1)) : q r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hq0 ▸ hq_mono (Fin.zero_le r), hq_last ▸ hq_mono (Fin.le_last r)⟩
  have hv_nn (r : Fin k) : 0 ≤ v r :=
    sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβM (hq_mem _) (hq_mem _)
      (hq_mono (Fin.castSucc_le_succ r)))
  have hθ_nn (r : Fin k) : 0 ≤ θ r :=
    sub_nonneg.mpr (monotoneOn_pSpinCovTheta hβM (hq_mem _) (hq_mem _)
      (hq_mono (Fin.castSucc_le_succ r)))
  obtain ⟨N_g, hNg1, hNg_spec⟩ :=
    guerra_ruelle_noPert_bound M n hβ m h (ε := ε / 3) (by positivity)
  obtain ⟨N_p, hNp1, hNp_spec⟩ :=
    pertScale_sq_div_nat_lt (ε := 2 * ε / 3) (by positivity)
  refine ⟨max N_g N_p, le_trans hNg1 (le_max_left N_g N_p), fun N hN Ω _ P g hdis ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_trans hNg1 (le_max_left N_g N_p)).trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let P_inf := Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
  let g_inf : PSpinCouplingIndex N → (PSpinCouplingIndex N → ℝ) → ℝ :=
    fun idx ω ↦ ω idx
  have htrunc := pSpinFreeEnergy_sub_trunc_le hN1 hβ hdis h M
  have hFE_M_eq : pSpinFreeEnergy P (pSpinTruncWeights M β) g h =
      pSpinFreeEnergy P_inf βM g_inf h :=
    pSpinFreeEnergy_eq_infinitePi hβM hdis h
  let F_vec : Fin 2 → (Fin k → ℕ) → ℝ := fun idx B ↦
    if idx = 0 then
      ∫ ω : RuelleVecState k B 1,
        (Real.log (ruelleVecTreeZ m
            (fun r j ↦ Fin.lastCases (√(N : ℝ) * b₀ r) (fun _ ↦ 0) j) B
            (fun z ↦ (∏ i : Fin 0, 2 * Real.cosh (z (Fin.castSucc i))) *
              Real.exp (z (Fin.last 0)))
            (Fin.lastCases 0 Fin.elim0) ω) -
          Real.log (ruelleTotalZ m B (vecStateWeight ω)))
        ∂ruelleVecMeasure k B 1
    else
      ∫ ω : RuelleVecState k B (N + 1),
        (Real.log (ruelleVecTreeZ m (fun r j ↦ Fin.lastCases 0 (fun _ ↦ a₀ r) j) B
            (fun z ↦ (∏ i : Fin N, 2 * Real.cosh (z (Fin.castSucc i))) *
              Real.exp (z (Fin.last N)))
            (Fin.lastCases 0 (fun _ ↦ h)) ω) -
          Real.log (ruelleTotalZ m B (vecStateWeight ω)))
        ∂ruelleVecMeasure k B (N + 1)
  let L_vec : Fin 2 → ℝ := fun idx ↦
    if idx = 0 then
      (N : ℝ) * ((1 / 2 : ℝ) * ∑ r : Fin k, m r * θ r)
    else
      (N : ℝ) * parisiCascadeOp m v h
  have hlim (idx : Fin 2) : IteratedLim k (F_vec idx) (L_vec idx) := by
    fin_cases idx
    · have h0 := ruelleVec_log_ratio_two_cosh_exp_iteratedLim (N := 0)
        m (fun _ ↦ 0) (fun r ↦ √(N : ℝ) * b₀ r) hm_strict Fin.elim0 0
      have hL0 : ((∑ i : Fin 0,
          Real.log (cascadeExp m (fun _ ↦ 0) (fun u ↦ 2 * Real.cosh u) (Fin.elim0 i))) +
          Real.log (cascadeExp m (fun r ↦ √(N : ℝ) * b₀ r) Real.exp 0)) = L_vec 0 := by
        rw [Fin.sum_univ_zero _, zero_add,
          cascadeExp_exp_eq m (fun r ↦ √(N : ℝ) * b₀ r) hm_nn 0, Real.log_exp, zero_add]
        dsimp only [L_vec]
        simp only [↓reduceIte]
        have hsq : ∀ r : Fin k,
            m r * (√(N : ℝ) * b₀ r) ^ 2 = (N : ℝ) * (m r * θ r) := fun r ↦ by
          rw [mul_pow, Real.sq_sqrt hNpos.le, Real.sq_sqrt (hθ_nn r)]
          ring
        simp_rw [hsq, ← Finset.mul_sum]
        ring
      change IteratedLim k (F_vec 0) (L_vec 0)
      rw [← hL0]
      exact iteratedLim_congr (fun B _ ↦ by dsimp only [F_vec]; rfl) h0
    · have h1 := ruelleVec_log_ratio_two_cosh_exp_iteratedLim (N := N)
        m a₀ (fun _ ↦ 0) hm_strict (fun _ ↦ h) 0
      have hL1 : ((∑ i : Fin N,
          Real.log (cascadeExp m a₀ (fun u ↦ 2 * Real.cosh u) h)) +
          Real.log (cascadeExp m (fun _ ↦ 0) Real.exp 0)) = L_vec 1 := by
        have ha_nn : ∀ r : Fin k, 0 ≤ a₀ r := fun r ↦ Real.sqrt_nonneg _
        have hv_eq : (fun r : Fin k ↦ a₀ r ^ 2) = v := funext fun r ↦ Real.sq_sqrt (hv_nn r)
        rw [log_cascadeExp_two_cosh_eq_parisiCascadeOp m a₀ hm_nn ha_nn h, hv_eq,
          cascadeExp_exp_eq m (fun _ ↦ 0) hm_nn 0, Real.log_exp]
        simp [L_vec, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change IteratedLim k (F_vec 1) (L_vec 1)
      rw [← hL1]
      exact iteratedLim_congr (fun B _ ↦ by dsimp only [F_vec]; simp) h1
  obtain ⟨B, hB, herr⟩ := exists_of_iteratedLim_fin_ge (k := k) 1 le_rfl hlim
    (ε := (N : ℝ) * (ε / 12)) (by positivity)
  have herr0 : |F_vec 0 B - L_vec 0| < (N : ℝ) * (ε / 12) := herr 0
  have herr1 : |F_vec 1 B - L_vec 1| < (N : ℝ) * (ε / 12) := herr 1
  obtain ⟨hint0, h0_eq⟩ := integral_guerraNoPertPhi_zero_eq hN1 hB β m a₀ b₀ h
  obtain ⟨hint1, h1_eq⟩ := integral_guerraNoPertPhi_one_eq hN1 hB β m a₀ b₀ h
  have hguerra_avg :
      ∫ ωW : RuelleWeightState k B,
        ((guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 0 -
            Real.log (ruelleTotalZ m B ωW)) -
         (guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 1 -
            Real.log (ruelleTotalZ m B ωW)))
        ∂ruelleWeightMeasure k B ≤
      (2 / 3 : ℝ) * pertScale N ^ 2 + (N : ℝ) * ((ε / 3) / 4) := by
    have hint_sub :
        Integrable
          (fun ωW : RuelleWeightState k B ↦
            (guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 0 -
                Real.log (ruelleTotalZ m B ωW)) -
              (guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 1 -
                Real.log (ruelleTotalZ m B ωW)))
          (ruelleWeightMeasure k B) := hint0.sub hint1
    have hpt (ωW : RuelleWeightState k B) :
        (guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 0 -
            Real.log (ruelleTotalZ m B ωW)) -
          (guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 1 -
            Real.log (ruelleTotalZ m B ωW)) ≤
          (2 / 3 : ℝ) * pertScale N ^ 2 + (N : ℝ) * ((ε / 3) / 4) := by
      linarith [hNg_spec N ((le_max_left N_g N_p).trans hN) hB ωW]
    exact (integral_mono hint_sub (integrable_const _) hpt).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have hsub_eq :
      ∫ ωW : RuelleWeightState k B,
        ((guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 0 -
            Real.log (ruelleTotalZ m B ωW)) -
         (guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 1 -
            Real.log (ruelleTotalZ m B ωW)))
        ∂ruelleWeightMeasure k B =
      (N : ℝ) * pSpinFreeEnergy P_inf (pSpinTruncWeights M β) g_inf h +
        F_vec 0 B - F_vec 1 B := by
    rw [integral_sub hint0 hint1, h0_eq, h1_eq]
    dsimp only [F_vec]
    simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
    ring
  have hpert := hNp_spec N ((le_max_right N_g N_p).trans hN)
  have herr0_lt : L_vec 0 - F_vec 0 B < (N : ℝ) * (ε / 12) := by
    linarith [(abs_lt.mp herr0).1]
  have herr1_lt : F_vec 1 B - L_vec 1 < (N : ℝ) * (ε / 12) := by
    linarith [(abs_lt.mp herr1).2]
  have hN_trunc_lt :
      (N : ℝ) * pSpinFreeEnergy P_inf (pSpinTruncWeights M β) g_inf h <
        (N : ℝ) * (parisiCascadeOp m v h - (1 / 2 : ℝ) * ∑ r : Fin k, m r * θ r) +
          (N : ℝ) * (ε / 3) := by
    have hL_diff : L_vec 1 - L_vec 0 =
        (N : ℝ) * (parisiCascadeOp m v h - (1 / 2 : ℝ) * ∑ r : Fin k, m r * θ r) := by
      dsimp only [L_vec]
      simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
      ring
    linarith [hguerra_avg, hsub_eq, hpert, herr0_lt, herr1_lt, hL_diff]
  have hFE_M_lt :
      pSpinFreeEnergy P (pSpinTruncWeights M β) g h <
        (parisiCascadeOp m v h - (1 / 2 : ℝ) * ∑ r : Fin k, m r * θ r) + ε / 3 := by
    rw [hFE_M_eq]
    have hmul :
        (N : ℝ) * pSpinFreeEnergy P_inf βM g_inf h <
          (N : ℝ) *
            ((parisiCascadeOp m v h - (1 / 2 : ℝ) * ∑ r : Fin k, m r * θ r) + ε / 3) := by
      linarith [hN_trunc_lt]
    exact lt_of_mul_lt_mul_left hmul hNpos.le
  linarith [htrunc, hcov_M, hFE_M_lt, hdyad, hv₀_lt, hpar_M]

end MainUpperBound

end ProbabilityTheory
