module

public import PaperLib.Probability.SpinGlassConformalKPZ.InterpIBP
public import PaperLib.Probability.SpinGlassConformalKPZ.PSpinGG
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Interpolation Derivative Bound for Generalized Extended $p$-Spin Models

Proves `ruelleInterp_R_ibp`, combines all three Gaussian integration-by-parts identities with
uniform Talagrand positivity (`uniform_integral_pspinExtOverlapLawAt_negPart_lt`) to bound the
derivative of `ruelleInterpΦ`, and deduces `canonFreeEnergyK_le_ruelleProd_add`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal

namespace ProbabilityTheory

section RuelleInterpRIBP

private def envSplitREquiv (N K k : ℕ) (B : Fin k → ℕ) :
    RuelleInterpEnv N K k B ≃ᵐ
      (Fin N → RuelleGaussState k B) × RuelleInterpRestG N K k B where
  toFun env := (env.2.2.2.2.2, env.1, env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.1)
  invFun p := (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp measurable_snd)))).prodMk
      (measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
              (measurable_fst.comp (measurable_snd.comp
                (measurable_snd.comp (measurable_snd.comp measurable_snd))))))))
  measurable_invFun :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
          ((measurable_fst.comp (measurable_snd.comp
              (measurable_snd.comp (measurable_snd.comp measurable_snd)))).prodMk
            ((measurable_snd.comp (measurable_snd.comp
                (measurable_snd.comp (measurable_snd.comp measurable_snd)))).prodMk
              measurable_fst))))

private lemma measurePreserving_envSplitREquiv (N K k : ℕ) (B : Fin k → ℕ) :
    MeasurePreserving (envSplitREquiv N K k B) (ruelleInterpMeasure N K k B)
      ((Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B).prod
        ((canonMeasureK (N + 0) K).prod
          ((pertCouplingMeasure N N).prod
            ((pertParamMeasure N).prod
              ((ruelleWeightMeasure k B).prod
                (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B)))))) := by
  let μx := canonMeasureK (N + 0) K
  let μz := pertCouplingMeasure N N
  let μu := pertParamMeasure N
  let μW := ruelleWeightMeasure k B
  let μG := Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B
  have hw := (measurePreserving_pullSnd μW μG μG).comp
    ((MeasurePreserving.id μW).prod (Measure.measurePreserving_swap (μ := μG) (ν := μG)))
  have hu := (measurePreserving_pullSnd μu μG (μW.prod μG)).comp
    ((MeasurePreserving.id μu).prod hw)
  have hz := (measurePreserving_pullSnd μz μG (μu.prod (μW.prod μG))).comp
    ((MeasurePreserving.id μz).prod hu)
  have hx := (measurePreserving_pullSnd μx μG (μz.prod (μu.prod (μW.prod μG)))).comp
    ((MeasurePreserving.id μx).prod hz)
  exact hx.congr (envSplitREquiv N K k B).measurable (ae_of_all _ fun _ ↦ rfl)

lemma ruelleInterp_R_ibp {N : ℕ} (hN : 1 ≤ N) (K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    {q : Fin (k + 1) → ℝ} (hq : Monotone q) (hq0 : q 0 = 0) (hq1 : q (Fin.last k) = 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (2 * Real.sqrt t)⁻¹ * ∫ env,
        ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
          ruelleInterpW N K β h m B q t env σ α *
            ∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α
        ∂ruelleInterpMeasure N K k B =
      (1 / 2 : ℝ) * (N : ℝ) * ∫ env,
        (pSpinCovTheta (βTrunc K β) 1 -
          ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
            ∑ τ : Fin (N + 0) → Bool, ∑ γ : RuelleLeaf k B,
              ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
                pSpinCovTheta (βTrunc K β) (q (meetDepth α γ)))
        ∂ruelleInterpMeasure N K k B := by
  have ht0 : 0 < t := ht.1
  have hsqt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
  let μG := Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B
  let μrest := (canonMeasureK (N + 0) K).prod ((pertCouplingMeasure N N).prod
    ((pertParamMeasure N).prod ((ruelleWeightMeasure k B).prod μG)))
  let eqv := envSplitREquiv N K k B
  have hmp := measurePreserving_envSplitREquiv N K k B
  have hint_split : Integrable
      (fun p : (Fin N → RuelleGaussState k B) × RuelleInterpRestG N K k B ↦
        ∑ σ, ∑ α, ruelleInterpW N K β h m B q t (eqv.symm p) σ α *
          ∑ i : Fin N, leafField (pspinRadInc β K q) (p.1 i) α) (μG.prod μrest) :=
    (hmp.integrable_comp_emb eqv.measurableEmbedding).mp
      ((integrable_ruelleInterp_R_term N K β h m hB q t).congr
        (ae_of_all _ fun env ↦ by dsimp only [eqv, envSplitREquiv]; rfl))
  let S := (Fin (N + 0) → Bool) × RuelleLeaf k B
  let Mt : ℝ := ∑ α : RuelleLeaf k B, ∑ γ : RuelleLeaf k B,
    |pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))|
  have hrhs_int : Integrable (fun env : RuelleInterpEnv N K k B ↦
      pSpinCovTheta (βTrunc K β) 1 -
        ∑ σ, ∑ α, ∑ τ, ∑ γ,
          ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
            pSpinCovTheta (βTrunc K β) (q (meetDepth α γ)))
      (ruelleInterpMeasure N K k B) := by
    have hm : Measurable (fun env : RuelleInterpEnv N K k B ↦
        pSpinCovTheta (βTrunc K β) 1 -
          ∑ σ, ∑ α, ∑ τ, ∑ γ,
            ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
              pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))) :=
      measurable_const.sub (Finset.measurable_sum Finset.univ fun σ _ ↦
        Finset.measurable_sum Finset.univ fun α _ ↦
          Finset.measurable_sum Finset.univ fun τ _ ↦
            Finset.measurable_sum Finset.univ fun γ _ ↦
              (((measurable_ruelleInterpW N K β h m B q t σ α).mul
                (measurable_ruelleInterpW N K β h m B q t τ γ)).mul measurable_const))
    refine Integrable.of_bound hm.aestronglyMeasurable
      (|pSpinCovTheta (βTrunc K β) 1| + Mt) (ae_of_all _ fun env ↦ ?_)
    rw [Real.norm_eq_abs]
    have h4 : |∑ σ, ∑ α, ∑ τ, ∑ γ,
          ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
            pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))| ≤ Mt := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ σ, |∑ α, ∑ τ, ∑ γ,
            ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
              pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))| ≤
          ∑ α, ∑ τ, ∑ γ,
            ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
              |pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))| := fun σ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ ↦ by
              rw [abs_mul, abs_mul,
                abs_of_nonneg (ruelleInterpW_nonneg N K β h m hB q t env σ α),
                abs_of_nonneg (ruelleInterpW_nonneg N K β h m hB q t env τ γ)])))
      refine (Finset.sum_le_sum fun σ _ ↦ h1 σ).trans ?_
      calc ∑ σ, ∑ α, ∑ τ, ∑ γ,
            ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
              |pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))|
          = ∑ α, ∑ γ, (∑ σ, ruelleInterpW N K β h m B q t env σ α) *
              (∑ τ, ruelleInterpW N K β h m B q t env τ γ) *
              |pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))| := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
            conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
            congr 1
            exact (Finset.sum_mul Finset.univ
              (fun σ ↦ ruelleInterpW N K β h m B q t env σ α)
              (∑ i, ruelleInterpW N K β h m B q t env i γ)).symm
        _ ≤ Mt := by
            refine Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun γ _ ↦ ?_
            have ha : ∑ σ, ruelleInterpW N K β h m B q t env σ α ≤ 1 := by
              calc ∑ σ, ruelleInterpW N K β h m B q t env σ α
                  ≤ ∑ σ, ∑ α', ruelleInterpW N K β h m B q t env σ α' :=
                    Finset.sum_le_sum fun σ _ ↦ Finset.single_le_sum
                      (fun α' _ ↦ ruelleInterpW_nonneg N K β h m hB q t env σ α')
                      (Finset.mem_univ α)
                _ = 1 := sum_ruelleInterpW N K β h m hB q t env
            have hg : ∑ τ, ruelleInterpW N K β h m B q t env τ γ ≤ 1 := by
              calc ∑ τ, ruelleInterpW N K β h m B q t env τ γ
                  ≤ ∑ τ, ∑ γ', ruelleInterpW N K β h m B q t env τ γ' :=
                    Finset.sum_le_sum fun τ _ ↦ Finset.single_le_sum
                      (fun γ' _ ↦ ruelleInterpW_nonneg N K β h m hB q t env τ γ')
                      (Finset.mem_univ γ)
                _ = 1 := sum_ruelleInterpW N K β h m hB q t env
            have hm1 := mul_le_mul ha hg
              (Finset.sum_nonneg fun τ _ ↦ ruelleInterpW_nonneg N K β h m hB q t env τ γ)
              zero_le_one
            rw [one_mul] at hm1
            simpa using mul_le_mul_of_nonneg_right hm1 (abs_nonneg _)
    exact (abs_sub _ _).trans (add_le_add le_rfl h4)
  have hinner (rest : RuelleInterpRestG N K k B) :
      (∫ ωG : Fin N → RuelleGaussState k B,
          ∑ σ, ∑ α, ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) σ α *
            ∑ i : Fin N, leafField (pspinRadInc β K q) (ωG i) α ∂μG) =
        Real.sqrt t * (N : ℝ) * ∫ ωG : Fin N → RuelleGaussState k B,
          (pSpinCovTheta (βTrunc K β) 1 -
            ∑ σ, ∑ α, ∑ τ, ∑ γ,
              ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) σ α *
                ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) τ γ *
                pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))) ∂μG := by
    let c : S → ℝ := fun s ↦ ruelleLeafProbGood m B rest.2.2.2.1 s.2
    have hc : ∀ s, 0 ≤ c s := fun s ↦ ruelleLeafProbGood_nonneg m B hB rest.2.2.2.1 s.2
    have hne : ∃ s : S, 0 < c s := by
      by_contra hno; push Not at hno
      have hz : ∑ α : RuelleLeaf k B, ruelleLeafProbGood m B rest.2.2.2.1 α = 0 :=
        Finset.sum_eq_zero fun α _ ↦
          le_antisymm (hno (fun _ ↦ true, α)) (hc (fun _ ↦ true, α))
      linarith [sum_ruelleLeafProbGood_eq_one m B hB rest.2.2.2.1]
    let b : S → ℝ := fun s ↦
      canonHamiltonianK (fun r ↦ Real.sqrt t * β r) s.1 rest.1 +
        h * ∑ i : Fin N, isingSpin (s.1 (Fin.castAdd 0 i)) +
        Real.sqrt (1 - t) * ∑ i : Fin N, isingSpin (s.1 (Fin.castAdd 0 i)) *
          leafField (pspinInc β K q) (rest.2.2.2.2 i) s.2 +
        pertHamiltonian (pertScale N) rest.2.2.1 rest.2.1 (pertExtSpinRestr s.1)
    let d : Fin N → S → ℝ := fun _ _ ↦ Real.sqrt t
    let α_of : Fin N → S → RuelleLeaf k B := fun _ s ↦ s.2
    have hibp := ruelleGauss_pi_ibp_logWeightedSumExp B (pspinRadInc β K q) hc hne b d α_of
    have hW_eq (ωG : Fin N → RuelleGaussState k B) (s : S) :
        ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) s.1 s.2 =
          c s * Real.exp (b s + ∑ i, d i s * leafField (pspinRadInc β K q) (ωG i) (α_of i s)) /
            ∑ s' : S, c s' * Real.exp
              (b s' + ∑ i, d i s' * leafField (pspinRadInc β K q) (ωG i) (α_of i s')) := by
      have hexp (s' : S) :
          canonHamiltonianK (fun r ↦ Real.sqrt t * β r) s'.1 rest.1 +
              ruelleInterpF₀ N β K h B q t rest.2.2.2.2 ωG s'.1 s'.2 +
              pertHamiltonian (pertScale N) rest.2.2.1 rest.2.1 (pertExtSpinRestr s'.1) =
            b s' + ∑ i, d i s' * leafField (pspinRadInc β K q) (ωG i) (α_of i s') := by
        have h_R : Real.sqrt t *
            (∑ i : Fin N, leafField (pspinRadInc β K q) (ωG i) s'.2) =
            ∑ i, d i s' * leafField (pspinRadInc β K q) (ωG i) s'.2 := by
          rw [Finset.mul_sum]
        dsimp only [b, α_of]
        rw [ruelleInterpF₀_def, h_R]
        ring
      have hrest : eqv.symm (ωG, rest) =
          (rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2, ωG) := rfl
      dsimp only [S]
      simp only [ruelleInterpW_def, ruelleInterpZ_def, pspinExtPartition_def]
      rw [hrest, Fintype.sum_prod_type]
      congr 2
      · rw [hexp s]
      · ext σ
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hexp (σ, a)]
    have hcov (α γ : RuelleLeaf k B) :
        leafCov (pspinRadInc β K q) α γ =
          pSpinCovTheta (βTrunc K β) (q (meetDepth α γ)) := by
      rw [leafCov_pspinRadInc_eq hq (hq0 ▸ le_rfl), hq0, pSpinCovTheta_zero_right, sub_zero]
    have hL_eq (ωG : Fin N → RuelleGaussState k B) :
        Real.sqrt t * ∑ σ, ∑ α,
            ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) σ α *
              ∑ i : Fin N, leafField (pspinRadInc β K q) (ωG i) α =
          ∑ s : S,
            (c s * Real.exp (b s + ∑ i, d i s * leafField (pspinRadInc β K q) (ωG i) s.2) /
              ∑ s' : S, c s' * Real.exp
                (b s' + ∑ i, d i s' * leafField (pspinRadInc β K q) (ωG i) s'.2)) *
              ∑ i : Fin N, d i s * leafField (pspinRadInc β K q) (ωG i) s.2 := by
      dsimp only [S]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← hW_eq ωG (σ, α)]; dsimp only [d]; rw [mul_left_comm, Finset.mul_sum]
    have hR_eq (ωG : Fin N → RuelleGaussState k B) :
        (∑ s : S, (c s * Real.exp (b s + ∑ i, d i s *
                leafField (pspinRadInc β K q) (ωG i) s.2) /
              ∑ s' : S, c s' * Real.exp (b s' + ∑ i, d i s' *
                leafField (pspinRadInc β K q) (ωG i) s'.2)) *
              ∑ i : Fin N, d i s ^ 2 * leafCov (pspinRadInc β K q) s.2 s.2 -
          ∑ s : S, ∑ s' : S,
            (c s * Real.exp (b s + ∑ i, d i s * leafField (pspinRadInc β K q) (ωG i) s.2) /
                ∑ s'' : S, c s'' * Real.exp (b s'' + ∑ i, d i s'' *
                  leafField (pspinRadInc β K q) (ωG i) s''.2)) *
              (c s' * Real.exp (b s' + ∑ i, d i s' *
                  leafField (pspinRadInc β K q) (ωG i) s'.2) /
                ∑ s'' : S, c s'' * Real.exp (b s'' + ∑ i, d i s'' *
                  leafField (pspinRadInc β K q) (ωG i) s''.2)) *
              ∑ i : Fin N, d i s * d i s' * leafCov (pspinRadInc β K q) s.2 s'.2) =
          t * (N : ℝ) * (pSpinCovTheta (βTrunc K β) 1 -
            ∑ σ, ∑ α, ∑ τ, ∑ γ,
              ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) σ α *
                ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) τ γ *
                pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))) := by
      have hsub1 : (∑ s : S, (c s * Real.exp (b s + ∑ i, d i s *
              leafField (pspinRadInc β K q) (ωG i) s.2) /
            ∑ s' : S, c s' * Real.exp (b s' + ∑ i, d i s' *
              leafField (pspinRadInc β K q) (ωG i) s'.2)) *
            ∑ i : Fin N, d i s ^ 2 * leafCov (pspinRadInc β K q) s.2 s.2) =
          t * (N : ℝ) * pSpinCovTheta (βTrunc K β) 1 := by
        have hsum_i (s : S) : (∑ i : Fin N, d i s ^ 2 * leafCov (pspinRadInc β K q) s.2 s.2) =
            t * (N : ℝ) * pSpinCovTheta (βTrunc K β) 1 := by
          have hsq (i : Fin N) : d i s ^ 2 = t := Real.sq_sqrt ht0.le
          simp_rw [hsq, hcov s.2 s.2, meetDepth_self, hq1, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
        calc _ = ∑ s : S, ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) s.1 s.2 *
                (t * (N : ℝ) * pSpinCovTheta (βTrunc K β) 1) :=
              Finset.sum_congr rfl fun s _ ↦ by rw [← hW_eq ωG s, hsum_i s]
          _ = _ := by
              dsimp only [S]
              rw [← Finset.sum_mul, Fintype.sum_prod_type,
                sum_ruelleInterpW N K β h m hB q t (eqv.symm (ωG, rest)), one_mul]
      have hsub2 : (∑ s : S, ∑ s' : S,
            (c s * Real.exp (b s + ∑ i, d i s * leafField (pspinRadInc β K q) (ωG i) s.2) /
                ∑ s'' : S, c s'' * Real.exp (b s'' + ∑ i, d i s'' *
                  leafField (pspinRadInc β K q) (ωG i) s''.2)) *
              (c s' * Real.exp (b s' + ∑ i, d i s' *
                  leafField (pspinRadInc β K q) (ωG i) s'.2) /
                ∑ s'' : S, c s'' * Real.exp (b s'' + ∑ i, d i s'' *
                  leafField (pspinRadInc β K q) (ωG i) s''.2)) *
              ∑ i : Fin N, d i s * d i s' * leafCov (pspinRadInc β K q) s.2 s'.2) =
          t * (N : ℝ) * ∑ σ, ∑ α, ∑ τ, ∑ γ,
            ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) σ α *
              ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) τ γ *
              pSpinCovTheta (βTrunc K β) (q (meetDepth α γ)) := by
        have hsum_i (s s' : S) :
            (∑ i : Fin N, d i s * d i s' * leafCov (pspinRadInc β K q) s.2 s'.2) =
              (t * (N : ℝ)) * pSpinCovTheta (βTrunc K β) (q (meetDepth s.2 s'.2)) := by
          have hd (i : Fin N) : d i s * d i s' = t := Real.mul_self_sqrt ht0.le
          simp_rw [hd, hcov s.2 s'.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
        calc _ = ∑ s : S, ∑ s' : S,
                ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) s.1 s.2 *
                  ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) s'.1 s'.2 *
                  ((t * (N : ℝ)) * pSpinCovTheta (βTrunc K β) (q (meetDepth s.2 s'.2))) :=
              Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by
                rw [← hW_eq ωG s, ← hW_eq ωG s', hsum_i s s']
          _ = _ := by
              dsimp only [S]
              rw [Finset.mul_sum, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              rw [Finset.mul_sum, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun τ _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun γ _ ↦ by ring
      rw [hsub1, hsub2, ← mul_sub]
    have hmul_lhs : Real.sqrt t * ∫ ωG,
          ∑ σ, ∑ α, ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) σ α *
            ∑ i : Fin N, leafField (pspinRadInc β K q) (ωG i) α ∂μG =
        t * (N : ℝ) * ∫ ωG,
          (pSpinCovTheta (βTrunc K β) 1 -
            ∑ σ, ∑ α, ∑ τ, ∑ γ,
              ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) σ α *
                ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) τ γ *
                pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))) ∂μG := by
      rw [← integral_const_mul]
      calc _ = ∫ ωG, ∑ s : S, (c s * Real.exp (b s + ∑ i, d i s *
                leafField (pspinRadInc β K q) (ωG i) (α_of i s)) /
              ∑ s' : S, c s' * Real.exp (b s' + ∑ i, d i s' *
                leafField (pspinRadInc β K q) (ωG i) (α_of i s'))) *
              ∑ i : Fin N, d i s * leafField (pspinRadInc β K q) (ωG i) (α_of i s) ∂μG :=
            integral_congr_ae (ae_of_all _ hL_eq)
        _ = _ := hibp
        _ = ∫ ωG, t * (N : ℝ) * (pSpinCovTheta (βTrunc K β) 1 -
              ∑ σ, ∑ α, ∑ τ, ∑ γ,
                ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) σ α *
                  ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) τ γ *
                  pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))) ∂μG :=
            integral_congr_ae (ae_of_all _ hR_eq)
        _ = _ := integral_const_mul _ _
    have hdiv := congrArg ((Real.sqrt t)⁻¹ * ·) hmul_lhs
    have hsq_eq : (Real.sqrt t)⁻¹ * t = Real.sqrt t := by
      conv_lhs => rhs; rw [← Real.mul_self_sqrt ht0.le]
      rw [← mul_assoc, inv_mul_cancel₀ hsqt, one_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hsqt, one_mul, ← mul_assoc, ← mul_assoc, hsq_eq]
      at hdiv
    exact hdiv
  have hrhs_split : Integrable
      (fun p : (Fin N → RuelleGaussState k B) × RuelleInterpRestG N K k B ↦
        pSpinCovTheta (βTrunc K β) 1 -
          ∑ σ, ∑ α, ∑ τ, ∑ γ,
            ruelleInterpW N K β h m B q t (eqv.symm p) σ α *
              ruelleInterpW N K β h m B q t (eqv.symm p) τ γ *
              pSpinCovTheta (βTrunc K β) (q (meetDepth α γ)))
      (μG.prod μrest) :=
    (hmp.integrable_comp_emb eqv.measurableEmbedding).mp
      (hrhs_int.congr (ae_of_all _ fun env ↦ by dsimp only [eqv, envSplitREquiv]; rfl))
  have hmp' : MeasurePreserving eqv (ruelleInterpMeasure N K k B) (μG.prod μrest) := hmp
  have hL_comp :
      (∫ env : RuelleInterpEnv N K k B,
          ∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
            ∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α
          ∂ruelleInterpMeasure N K k B) =
        ∫ p : (Fin N → RuelleGaussState k B) × RuelleInterpRestG N K k B,
          ∑ σ, ∑ α, ruelleInterpW N K β h m B q t (eqv.symm p) σ α *
            ∑ i : Fin N, leafField (pspinRadInc β K q) (p.1 i) α ∂(μG.prod μrest) := by
    have hL0 := hmp'.integral_comp' (g := fun p : (Fin N → RuelleGaussState k B) ×
        RuelleInterpRestG N K k B ↦
      ∑ σ, ∑ α, ruelleInterpW N K β h m B q t (eqv.symm p) σ α *
        ∑ i : Fin N, leafField (pspinRadInc β K q) (p.1 i) α)
    simp only [MeasurableEquiv.symm_apply_apply] at hL0
    have hL_lhs : (∫ env : RuelleInterpEnv N K k B,
          ∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
            ∑ i : Fin N, leafField (pspinRadInc β K q) ((eqv env).1 i) α
          ∂ruelleInterpMeasure N K k B) =
        ∫ env : RuelleInterpEnv N K k B,
          ∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
            ∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α
          ∂ruelleInterpMeasure N K k B :=
      integral_congr_ae (ae_of_all _ fun _ ↦ rfl)
    exact hL_lhs.symm.trans hL0
  have hR_comp :
      (∫ env : RuelleInterpEnv N K k B,
          pSpinCovTheta (βTrunc K β) 1 -
            ∑ σ, ∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t env σ α *
              ruelleInterpW N K β h m B q t env τ γ *
              pSpinCovTheta (βTrunc K β) (q (meetDepth α γ)) ∂ruelleInterpMeasure N K k B) =
        ∫ p : (Fin N → RuelleGaussState k B) × RuelleInterpRestG N K k B,
          pSpinCovTheta (βTrunc K β) 1 -
            ∑ σ, ∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t (eqv.symm p) σ α *
              ruelleInterpW N K β h m B q t (eqv.symm p) τ γ *
              pSpinCovTheta (βTrunc K β) (q (meetDepth α γ)) ∂(μG.prod μrest) := by
    simpa only [MeasurableEquiv.symm_apply_apply] using
      hmp'.integral_comp' (g := fun p : (Fin N → RuelleGaussState k B) ×
        RuelleInterpRestG N K k B ↦ pSpinCovTheta (βTrunc K β) 1 -
          ∑ σ, ∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t (eqv.symm p) σ α *
            ruelleInterpW N K β h m B q t (eqv.symm p) τ γ *
            pSpinCovTheta (βTrunc K β) (q (meetDepth α γ)))
  rw [hL_comp, hR_comp, integral_prod_symm _ hint_split, integral_prod_symm _ hrhs_split,
    integral_congr_ae (ae_of_all _ hinner), integral_const_mul]
  have hc : (2 * Real.sqrt t)⁻¹ * (Real.sqrt t * (N : ℝ)) = (1 / 2 : ℝ) * (N : ℝ) := by
    field_simp [hsqt]
  rw [← mul_assoc, hc]

end RuelleInterpRIBP

section RuelleInterpDerivBound

private lemma pSpinCovSeries_βTrunc_scaled_le (β : ℕ → ℝ) (K : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    pSpinCovSeries (βTrunc K (fun r ↦ Real.sqrt t * β r)) 1 ≤
      pSpinCovSeries (βTrunc K β) 1 := by
  rw [pSpinCovSeries_one, pSpinCovSeries_one]
  have hz1 : ∀ k ∉ Finset.range K,
      (βTrunc K (fun r ↦ Real.sqrt t * β r) (k + 2)) ^ 2 = 0 := fun k hk ↦ by
    have hk' : ¬ k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
    simp [βTrunc_def, hk']
  have hz2 : ∀ k ∉ Finset.range K, (βTrunc K β (k + 2)) ^ 2 = 0 := fun k hk ↦ by
    have hk' : ¬ k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
    simp [βTrunc_def, hk']
  rw [tsum_eq_sum hz1, tsum_eq_sum hz2]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk' : k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
  simp only [βTrunc_def, hk', ↓reduceIte, mul_pow, Real.sq_sqrt ht.1.le]
  exact mul_le_of_le_one_left (sq_nonneg _) ht.2.le

private lemma measurable_ruelleInterpNegOverlap (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ) (t : ℝ) :
    Measurable (fun env : RuelleInterpEnv N K k B ↦
      ∑ σ : Fin (N + 0) → Bool, ∑ τ : Fin (N + 0) → Bool,
        (∑ α : RuelleLeaf k B, ruelleInterpW N K β h m B q t env σ α) *
          (∑ γ : RuelleLeaf k B, ruelleInterpW N K β h m B q t env τ γ) *
          max 0 (-pSpinOverlap σ τ)) :=
  Finset.measurable_sum Finset.univ fun σ _ ↦ Finset.measurable_sum Finset.univ fun τ _ ↦
    ((Finset.measurable_sum Finset.univ fun α _ ↦
        measurable_ruelleInterpW N K β h m B q t σ α).mul
      (Finset.measurable_sum Finset.univ fun γ _ ↦
        measurable_ruelleInterpW N K β h m B q t τ γ)).mul measurable_const

private lemma ruelleInterp_deriv_le_negOverlap {N : ℕ} (hN : 1 ≤ N) (K : ℕ) (β : ℕ → ℝ)
    (h : ℝ) {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    {q : Fin (k + 1) → ℝ} (hq : Monotone q) (hq0 : q 0 = 0) (hq1 : q (Fin.last k) = 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ D : ℝ, HasDerivAt (ruelleInterpΦ N K β h m B q) D t ∧
      D ≤ (1 / 2 : ℝ) * pSpinCovSeries (βTrunc K β) 1 *
        ∫ env : RuelleInterpEnv N K k B,
          ∑ σ : Fin (N + 0) → Bool, ∑ τ : Fin (N + 0) → Bool,
            (∑ α : RuelleLeaf k B, ruelleInterpW N K β h m B q t env σ α) *
              (∑ γ : RuelleLeaf k B, ruelleInterpW N K β h m B q t env τ γ) *
              max 0 (-pSpinOverlap σ τ) ∂ruelleInterpMeasure N K k B := by
  let μ := ruelleInterpMeasure N K k B
  have hD := hasDerivAt_ruelleInterpΦ N K β h m hB q ht
  refine ⟨_, hD, ?_⟩
  have hx_int := integrable_ruelleInterp_x_term N K β h m hB q t
  have hG_int := integrable_ruelleInterp_G_term N K β h m hB q t
  have hR_int := integrable_ruelleInterp_R_term N K β h m hB q t
  have hsplit : (∫ env, ruelleInterpDerivPt N K β h m B q t env ∂μ) =
      (2 * Real.sqrt t)⁻¹ * (∫ env, ∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
        canonHamiltonianK β σ env.1 ∂μ) -
      (2 * Real.sqrt (1 - t))⁻¹ *
        (∫ env, ∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
          ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
            leafField (pspinInc β K q) (env.2.2.2.2.1 i) α ∂μ) +
      (2 * Real.sqrt t)⁻¹ * (∫ env, ∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
        ∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α ∂μ) := by
    have hpt (env : RuelleInterpEnv N K k B) : ruelleInterpDerivPt N K β h m B q t env =
        (2 * Real.sqrt t)⁻¹ * (∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
          canonHamiltonianK β σ env.1) -
        (2 * Real.sqrt (1 - t))⁻¹ * (∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
          ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
            leafField (pspinInc β K q) (env.2.2.2.2.1 i) α) +
        (2 * Real.sqrt t)⁻¹ * (∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
          ∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α) := by
      rw [ruelleInterpDerivPt_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
    have hsub_int : Integrable (fun env ↦
        (2 * Real.sqrt t)⁻¹ * (∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
          canonHamiltonianK β σ env.1) -
        (2 * Real.sqrt (1 - t))⁻¹ * (∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
          ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
            leafField (pspinInc β K q) (env.2.2.2.2.1 i) α)) μ :=
      (hx_int.const_mul _).sub (hG_int.const_mul _)
    rw [integral_congr_ae (ae_of_all _ hpt),
      integral_add (f := fun env ↦
        (2 * Real.sqrt t)⁻¹ * (∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
          canonHamiltonianK β σ env.1) -
        (2 * Real.sqrt (1 - t))⁻¹ * (∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
          ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
            leafField (pspinInc β K q) (env.2.2.2.2.1 i) α))
        (g := fun env ↦ (2 * Real.sqrt t)⁻¹ *
          (∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
            ∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α))
        hsub_int (hR_int.const_mul _),
      integral_sub (f := fun env ↦ (2 * Real.sqrt t)⁻¹ *
          (∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
            canonHamiltonianK β σ env.1))
        (g := fun env ↦ (2 * Real.sqrt (1 - t))⁻¹ *
          (∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
            ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
              leafField (pspinInc β K q) (env.2.2.2.2.1 i) α))
        (hx_int.const_mul _) (hG_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hsplit, ruelleInterp_x_ibp hN K β h m hB q ht,
    ruelleInterp_G_ibp hN K β h m hB hq hq0 hq1 ht,
    ruelleInterp_R_ibp hN K β h m hB hq hq0 hq1 ht]
  have h1_zero : pSpinCovSeries (βTrunc K β) 1 - pSpinCovDeriv (βTrunc K β) 1 +
      pSpinCovTheta (βTrunc K β) 1 = 0 := by
    simpa using pSpinCovSeries_sub_deriv_add_theta_eq_zero β K 1
  let F_x (env : RuelleInterpEnv N K k B) : ℝ :=
    pSpinCovSeries (βTrunc K β) 1 - ∑ σ, ∑ α, ∑ τ, ∑ γ,
      ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
        pSpinCovSeries (βTrunc K β) (pSpinOverlap σ τ)
  let F_G (env : RuelleInterpEnv N K k B) : ℝ :=
    pSpinCovDeriv (βTrunc K β) 1 - ∑ σ, ∑ α, ∑ τ, ∑ γ,
      ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
        pSpinOverlap σ τ * pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ))
  let F_R (env : RuelleInterpEnv N K k B) : ℝ :=
    pSpinCovTheta (βTrunc K β) 1 - ∑ σ, ∑ α, ∑ τ, ∑ γ,
      ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
        pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))
  let F_neg (env : RuelleInterpEnv N K k B) : ℝ :=
    pSpinCovSeries (βTrunc K β) 1 *
      ∑ σ, ∑ τ, (∑ α, ruelleInterpW N K β h m B q t env σ α) *
        (∑ γ, ruelleInterpW N K β h m B q t env τ γ) * max 0 (-pSpinOverlap σ τ)
  have hpt_bd (env : RuelleInterpEnv N K k B) : F_x env - F_G env + F_R env ≤ F_neg env := by
    have hpt_sum : F_x env - F_G env + F_R env = ∑ σ, ∑ α, ∑ τ, ∑ γ,
        ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
          (-pSpinCovSeries (βTrunc K β) (pSpinOverlap σ τ) +
            pSpinOverlap σ τ * pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ)) -
            pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))) := by
      dsimp only [F_x, F_G, F_R]
      rw [show (pSpinCovSeries (βTrunc K β) 1 - _) - (pSpinCovDeriv (βTrunc K β) 1 - _) +
          (pSpinCovTheta (βTrunc K β) 1 - _) =
          (pSpinCovSeries (βTrunc K β) 1 - pSpinCovDeriv (βTrunc K β) 1 +
            pSpinCovTheta (βTrunc K β) 1) +
            (-∑ σ, ∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t env σ α *
              ruelleInterpW N K β h m B q t env τ γ *
              pSpinCovSeries (βTrunc K β) (pSpinOverlap σ τ) +
            ∑ σ, ∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t env σ α *
              ruelleInterpW N K β h m B q t env τ γ * pSpinOverlap σ τ *
              pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ)) -
            ∑ σ, ∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t env σ α *
              ruelleInterpW N K β h m B q t env τ γ *
              pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))) by ring, h1_zero, zero_add]
      simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun α _ ↦
        Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
    have hterm_le (σ τ : Fin (N + 0) → Bool) (α γ : RuelleLeaf k B) :
        -pSpinCovSeries (βTrunc K β) (pSpinOverlap σ τ) +
            pSpinOverlap σ τ * pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ)) -
            pSpinCovTheta (βTrunc K β) (q (meetDepth α γ)) ≤
          pSpinCovSeries (βTrunc K β) 1 * max 0 (-pSpinOverlap σ τ) := by
      have habs := abs_pSpinOverlap_le_one σ τ
      have hr1 : -1 ≤ pSpinOverlap σ τ := (abs_le.mp habs).1
      have hr2 : pSpinOverlap σ τ ≤ 1 := (abs_le.mp habs).2
      have hq0_le : 0 ≤ q (meetDepth α γ) := hq0 ▸ hq (Fin.zero_le _)
      have htan := neg_cov_mul_max_le_pSpinCovSeries_βTrunc_sub_tangent β K hr1 hr2 hq0_le
      have hth := pSpinCovSeries_sub_deriv_add_theta_eq_zero β K (q (meetDepth α γ))
      linarith
    have hsum_le : ∑ σ, ∑ α, ∑ τ, ∑ γ,
          ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
            (-pSpinCovSeries (βTrunc K β) (pSpinOverlap σ τ) +
              pSpinOverlap σ τ * pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ)) -
              pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))) ≤
        ∑ σ, ∑ α, ∑ τ, ∑ γ,
          ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
            (pSpinCovSeries (βTrunc K β) 1 * max 0 (-pSpinOverlap σ τ)) :=
      Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun α _ ↦
        Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun γ _ ↦
          mul_le_mul_of_nonneg_left (hterm_le σ τ α γ) (mul_nonneg
            (ruelleInterpW_nonneg N K β h m hB q t env σ α)
            (ruelleInterpW_nonneg N K β h m hB q t env τ γ))
    have hfact : ∑ σ, ∑ α, ∑ τ, ∑ γ,
          ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
            (pSpinCovSeries (βTrunc K β) 1 * max 0 (-pSpinOverlap σ τ)) = F_neg env := by
      dsimp only [F_neg]
      calc ∑ σ, ∑ α, ∑ τ, ∑ γ,
            ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
              (pSpinCovSeries (βTrunc K β) 1 * max 0 (-pSpinOverlap σ τ))
          = pSpinCovSeries (βTrunc K β) 1 * ∑ σ, ∑ τ, ∑ α, ∑ γ,
              ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
                max 0 (-pSpinOverlap σ τ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ ↦ by ring
        _ = _ := by
            congr 1; refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    exact hpt_sum ▸ hsum_le.trans_eq hfact
  have hbd_int : ∀ (g : RuelleInterpEnv N K k B → ℝ) (M : ℝ), Measurable g →
      (∀ env, |g env| ≤ M) → Integrable g μ := fun g M hm hM ↦
    Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun env ↦ by
      rw [Real.norm_eq_abs]; exact hM env)
  have hint_x : Integrable F_x μ := by
    refine hbd_int F_x (|pSpinCovSeries (βTrunc K β) 1| +
      |pSpinCovSeries (βTrunc K β) 1|) ?_ fun env ↦ ?_
    · exact measurable_const.sub (Finset.measurable_sum Finset.univ fun σ _ ↦
        Finset.measurable_sum Finset.univ fun α _ ↦
          Finset.measurable_sum Finset.univ fun τ _ ↦
            Finset.measurable_sum Finset.univ fun γ _ ↦
              ((measurable_ruelleInterpW N K β h m B q t σ α).mul
                (measurable_ruelleInterpW N K β h m B q t τ γ)).mul measurable_const)
    · have hcov_bd (r : ℝ) (hr : |r| ≤ 1) :
          |pSpinCovSeries (βTrunc K β) r| ≤ pSpinCovSeries (βTrunc K β) 1 := by
        rw [pSpinCovSeries_def, pSpinCovSeries_one]
        have hz1 : ∀ p ∉ Finset.range K,
            (βTrunc K β (p + 2)) ^ 2 * r ^ (p + 2) = 0 := fun p hp ↦ by
          have hp' : ¬ p + 2 < K + 2 := by rw [Finset.mem_range] at hp; omega
          simp [βTrunc_def, hp']
        have hz2 : ∀ p ∉ Finset.range K, (βTrunc K β (p + 2)) ^ 2 = 0 := fun p hp ↦ by
          have hp' : ¬ p + 2 < K + 2 := by rw [Finset.mem_range] at hp; omega
          simp [βTrunc_def, hp']
        rw [tsum_eq_sum hz1, tsum_eq_sum hz2]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg r) hr)
      have h1 : |∑ σ, ∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t env σ α *
            ruelleInterpW N K β h m B q t env τ γ *
            pSpinCovSeries (βTrunc K β) (pSpinOverlap σ τ)| ≤
          pSpinCovSeries (βTrunc K β) 1 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ σ, |∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t env σ α *
                ruelleInterpW N K β h m B q t env τ γ *
                pSpinCovSeries (βTrunc K β) (pSpinOverlap σ τ)|
            ≤ ∑ σ, ∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t env σ α *
                ruelleInterpW N K β h m B q t env τ γ * pSpinCovSeries (βTrunc K β) 1 := by
              refine Finset.sum_le_sum fun σ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun α _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun τ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun γ _ ↦ ?_)))
              rw [abs_mul, abs_mul,
                abs_of_nonneg (ruelleInterpW_nonneg N K β h m hB q t env σ α),
                abs_of_nonneg (ruelleInterpW_nonneg N K β h m hB q t env τ γ)]
              exact mul_le_mul_of_nonneg_left (hcov_bd _ (abs_pSpinOverlap_le_one σ τ))
                (mul_nonneg (ruelleInterpW_nonneg N K β h m hB q t env σ α)
                  (ruelleInterpW_nonneg N K β h m hB q t env τ γ))
          _ = pSpinCovSeries (βTrunc K β) 1 := by
              simp_rw [← Finset.sum_mul]
              have hs : (∑ σ, ∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t env σ α *
                  ruelleInterpW N K β h m B q t env τ γ) = 1 := by
                simp_rw [← Finset.mul_sum, sum_ruelleInterpW N K β h m hB q t env, mul_one,
                  sum_ruelleInterpW N K β h m hB q t env]
              rw [hs, one_mul]
      exact (abs_sub _ _).trans (add_le_add le_rfl (h1.trans (le_abs_self _)))
  have hint_G : Integrable F_G μ := by
    let Md : ℝ := ∑ α : RuelleLeaf k B, ∑ γ : RuelleLeaf k B,
      |pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ))|
    refine hbd_int F_G (|pSpinCovDeriv (βTrunc K β) 1| + Md) ?_ fun env ↦ ?_
    · exact measurable_const.sub (Finset.measurable_sum Finset.univ fun σ _ ↦
        Finset.measurable_sum Finset.univ fun α _ ↦
          Finset.measurable_sum Finset.univ fun τ _ ↦
            Finset.measurable_sum Finset.univ fun γ _ ↦
              (((measurable_ruelleInterpW N K β h m B q t σ α).mul
                (measurable_ruelleInterpW N K β h m B q t τ γ)).mul measurable_const).mul
                measurable_const)
    · have h4 : |∑ σ, ∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t env σ α *
            ruelleInterpW N K β h m B q t env τ γ *
            pSpinOverlap σ τ * pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ))| ≤ Md := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h1 : ∀ σ, |∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t env σ α *
              ruelleInterpW N K β h m B q t env τ γ * pSpinOverlap σ τ *
              pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ))| ≤
            ∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t env σ α *
              ruelleInterpW N K β h m B q t env τ γ *
              |pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ))| := fun σ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ ↦ by
                rw [abs_mul, abs_mul, abs_mul,
                  abs_of_nonneg (ruelleInterpW_nonneg N K β h m hB q t env σ α),
                  abs_of_nonneg (ruelleInterpW_nonneg N K β h m hB q t env τ γ)]
                calc _ ≤ ruelleInterpW N K β h m B q t env σ α *
                        ruelleInterpW N K β h m B q t env τ γ * 1 *
                        |pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ))| :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                        (abs_pSpinOverlap_le_one σ τ) (mul_nonneg
                          (ruelleInterpW_nonneg N K β h m hB q t env σ α)
                          (ruelleInterpW_nonneg N K β h m hB q t env τ γ))) (abs_nonneg _)
                  _ = _ := by ring)))
        refine (Finset.sum_le_sum fun σ _ ↦ h1 σ).trans ?_
        calc ∑ σ, ∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t env σ α *
              ruelleInterpW N K β h m B q t env τ γ *
              |pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ))|
            = ∑ α, ∑ γ, (∑ σ, ruelleInterpW N K β h m B q t env σ α) *
                (∑ τ, ruelleInterpW N K β h m B q t env τ γ) *
                |pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ))| := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
              conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
              congr 1
              exact (Finset.sum_mul Finset.univ
                (fun σ ↦ ruelleInterpW N K β h m B q t env σ α)
                (∑ i, ruelleInterpW N K β h m B q t env i γ)).symm
          _ ≤ Md := by
              refine Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun γ _ ↦ ?_
              have ha : ∑ σ, ruelleInterpW N K β h m B q t env σ α ≤ 1 := by
                calc ∑ σ, ruelleInterpW N K β h m B q t env σ α
                    ≤ ∑ σ, ∑ α', ruelleInterpW N K β h m B q t env σ α' :=
                      Finset.sum_le_sum fun σ _ ↦ Finset.single_le_sum
                        (fun α' _ ↦ ruelleInterpW_nonneg N K β h m hB q t env σ α')
                        (Finset.mem_univ α)
                  _ = 1 := sum_ruelleInterpW N K β h m hB q t env
              have hg : ∑ τ, ruelleInterpW N K β h m B q t env τ γ ≤ 1 := by
                calc ∑ τ, ruelleInterpW N K β h m B q t env τ γ
                    ≤ ∑ τ, ∑ γ', ruelleInterpW N K β h m B q t env τ γ' :=
                      Finset.sum_le_sum fun τ _ ↦ Finset.single_le_sum
                        (fun γ' _ ↦ ruelleInterpW_nonneg N K β h m hB q t env τ γ')
                        (Finset.mem_univ γ)
                  _ = 1 := sum_ruelleInterpW N K β h m hB q t env
              have hm1 := mul_le_mul ha hg
                (Finset.sum_nonneg fun τ _ ↦ ruelleInterpW_nonneg N K β h m hB q t env τ γ)
                zero_le_one
              rw [one_mul] at hm1
              simpa using mul_le_mul_of_nonneg_right hm1 (abs_nonneg _)
      exact (abs_sub _ _).trans (add_le_add le_rfl h4)
  have hint_R : Integrable F_R μ := by
    let Mt : ℝ := ∑ α : RuelleLeaf k B, ∑ γ : RuelleLeaf k B,
      |pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))|
    refine hbd_int F_R (|pSpinCovTheta (βTrunc K β) 1| + Mt) ?_ fun env ↦ ?_
    · exact measurable_const.sub (Finset.measurable_sum Finset.univ fun σ _ ↦
        Finset.measurable_sum Finset.univ fun α _ ↦
          Finset.measurable_sum Finset.univ fun τ _ ↦
            Finset.measurable_sum Finset.univ fun γ _ ↦
              ((measurable_ruelleInterpW N K β h m B q t σ α).mul
                (measurable_ruelleInterpW N K β h m B q t τ γ)).mul measurable_const)
    · have h4 : |∑ σ, ∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t env σ α *
            ruelleInterpW N K β h m B q t env τ γ *
            pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))| ≤ Mt := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h1 : ∀ σ, |∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t env σ α *
              ruelleInterpW N K β h m B q t env τ γ *
              pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))| ≤
            ∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t env σ α *
              ruelleInterpW N K β h m B q t env τ γ *
              |pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))| := fun σ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ ↦ by
                rw [abs_mul, abs_mul,
                  abs_of_nonneg (ruelleInterpW_nonneg N K β h m hB q t env σ α),
                  abs_of_nonneg (ruelleInterpW_nonneg N K β h m hB q t env τ γ)])))
        refine (Finset.sum_le_sum fun σ _ ↦ h1 σ).trans ?_
        calc ∑ σ, ∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t env σ α *
              ruelleInterpW N K β h m B q t env τ γ *
              |pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))|
            = ∑ α, ∑ γ, (∑ σ, ruelleInterpW N K β h m B q t env σ α) *
                (∑ τ, ruelleInterpW N K β h m B q t env τ γ) *
                |pSpinCovTheta (βTrunc K β) (q (meetDepth α γ))| := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
              conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
              congr 1
              exact (Finset.sum_mul Finset.univ
                (fun σ ↦ ruelleInterpW N K β h m B q t env σ α)
                (∑ i, ruelleInterpW N K β h m B q t env i γ)).symm
          _ ≤ Mt := by
              refine Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun γ _ ↦ ?_
              have ha : ∑ σ, ruelleInterpW N K β h m B q t env σ α ≤ 1 := by
                calc ∑ σ, ruelleInterpW N K β h m B q t env σ α
                    ≤ ∑ σ, ∑ α', ruelleInterpW N K β h m B q t env σ α' :=
                      Finset.sum_le_sum fun σ _ ↦ Finset.single_le_sum
                        (fun α' _ ↦ ruelleInterpW_nonneg N K β h m hB q t env σ α')
                        (Finset.mem_univ α)
                  _ = 1 := sum_ruelleInterpW N K β h m hB q t env
              have hg : ∑ τ, ruelleInterpW N K β h m B q t env τ γ ≤ 1 := by
                calc ∑ τ, ruelleInterpW N K β h m B q t env τ γ
                    ≤ ∑ τ, ∑ γ', ruelleInterpW N K β h m B q t env τ γ' :=
                      Finset.sum_le_sum fun τ _ ↦ Finset.single_le_sum
                        (fun γ' _ ↦ ruelleInterpW_nonneg N K β h m hB q t env τ γ')
                        (Finset.mem_univ γ)
                  _ = 1 := sum_ruelleInterpW N K β h m hB q t env
              have hm1 := mul_le_mul ha hg
                (Finset.sum_nonneg fun τ _ ↦ ruelleInterpW_nonneg N K β h m hB q t env τ γ)
                zero_le_one
              rw [one_mul] at hm1
              simpa using mul_le_mul_of_nonneg_right hm1 (abs_nonneg _)
      exact (abs_sub _ _).trans (add_le_add le_rfl h4)
  have hint_neg : Integrable F_neg μ := by
    refine hbd_int F_neg (pSpinCovSeries (βTrunc K β) 1)
      (measurable_const.mul (measurable_ruelleInterpNegOverlap N K β h m B q t)) fun env ↦ ?_
    have hnn : 0 ≤ F_neg env := mul_nonneg (pSpinCovSeries_one_nonneg _)
      (Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun τ _ ↦ mul_nonneg (mul_nonneg
        (Finset.sum_nonneg fun α _ ↦ ruelleInterpW_nonneg N K β h m hB q t env σ α)
        (Finset.sum_nonneg fun γ _ ↦ ruelleInterpW_nonneg N K β h m hB q t env τ γ))
        (le_max_left 0 _))
    rw [abs_of_nonneg hnn]
    calc F_neg env
        ≤ pSpinCovSeries (βTrunc K β) 1 * ∑ σ, ∑ τ,
            (∑ α, ruelleInterpW N K β h m B q t env σ α) *
              (∑ γ, ruelleInterpW N K β h m B q t env τ γ) * 1 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦
            Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left ?_ (mul_nonneg
              (Finset.sum_nonneg fun α _ ↦ ruelleInterpW_nonneg N K β h m hB q t env σ α)
              (Finset.sum_nonneg fun γ _ ↦ ruelleInterpW_nonneg N K β h m hB q t env τ γ)))
            (pSpinCovSeries_one_nonneg _)
          exact max_le zero_le_one (by linarith [(abs_le.mp (abs_pSpinOverlap_le_one σ τ)).1])
      _ = pSpinCovSeries (βTrunc K β) 1 := by
          have hsum_τ : ∀ σ, (∑ τ, (∑ α, ruelleInterpW N K β h m B q t env σ α) *
              (∑ γ, ruelleInterpW N K β h m B q t env τ γ)) =
              ∑ α, ruelleInterpW N K β h m B q t env σ α := fun σ ↦ by
            rw [← Finset.mul_sum, sum_ruelleInterpW N K β h m hB q t env, mul_one]
          simp_rw [mul_one, hsum_τ, sum_ruelleInterpW N K β h m hB q t env, mul_one]
  have hcomb : (N : ℝ)⁻¹ * ((1 / 2 : ℝ) * (N : ℝ) * ∫ env, F_x env ∂μ -
        (1 / 2 : ℝ) * (N : ℝ) * ∫ env, F_G env ∂μ +
        (1 / 2 : ℝ) * (N : ℝ) * ∫ env, F_R env ∂μ) =
      (1 / 2 : ℝ) * ∫ env, (F_x env - F_G env + F_R env) ∂μ := by
    have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    rw [integral_add (f := fun env ↦ F_x env - F_G env) (g := F_R) (hint_x.sub hint_G) hint_R,
      integral_sub hint_x hint_G]
    field_simp [hN0]
  rw [hcomb]
  have hmono := integral_mono ((hint_x.sub hint_G).add hint_R) hint_neg hpt_bd
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / 2)
  refine hmul.trans_eq ?_
  dsimp only [F_neg]
  rw [integral_const_mul, mul_assoc]

private def envGroupWGREquiv (N K k : ℕ) (B : Fin k → ℕ) :
    RuelleInterpEnv N K k B ≃ᵐ
      (RuelleWeightState k B × (Fin N → RuelleGaussState k B) ×
          (Fin N → RuelleGaussState k B)) ×
        ((Fin N → ℝ) × ((IdxK (N + 0) K → ℝ) × (PertSpinIdx N N → ℝ))) where
  toFun env := (env.2.2.2, (env.2.2.1, (env.1, env.2.1)))
  invFun p := (p.2.2.1, p.2.2.2, p.2.1, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    (measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  measurable_invFun :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_fst.comp measurable_snd).prodMk measurable_fst))

private lemma measurePreserving_envGroupWGREquiv (N K k : ℕ) (B : Fin k → ℕ) :
    MeasurePreserving (envGroupWGREquiv N K k B) (ruelleInterpMeasure N K k B)
      (((ruelleWeightMeasure k B).prod
          ((Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B).prod
            (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B))).prod
        ((pertParamMeasure N).prod (pspinExtXZMeasure N 0 K))) := by
  let μx := canonMeasureK (N + 0) K
  let μz := pertCouplingMeasure N N
  let μu := pertParamMeasure N
  let μWGR := (ruelleWeightMeasure k B).prod
    ((Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B).prod
      (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B))
  have h1 : MeasurePreserving
      (fun env : RuelleInterpEnv N K k B ↦ ((env.1, env.2.1), (env.2.2.1, env.2.2.2)))
      (ruelleInterpMeasure N K k B) ((μx.prod μz).prod (μu.prod μWGR)) :=
    (measurePreserving_prodAssoc μx μz (μu.prod μWGR)).symm
  have h2 : MeasurePreserving id ((μx.prod μz).prod (μu.prod μWGR))
      ((pspinExtXZMeasure N 0 K).prod (μu.prod μWGR)) := by
    rw [pspinExtXZMeasure_def]
    exact MeasurePreserving.id _
  have h3 := MeasurePreserving.prod (MeasurePreserving.id (pspinExtXZMeasure N 0 K))
    (Measure.measurePreserving_swap (μ := μu) (ν := μWGR))
  have h4 := Measure.measurePreserving_swap (μ := pspinExtXZMeasure N 0 K) (ν := μWGR.prod μu)
  have h5 := measurePreserving_prodAssoc μWGR μu (pspinExtXZMeasure N 0 K)
  exact (h5.comp (h4.comp (h3.comp (h2.comp h1)))).congr
    (envGroupWGREquiv N K k B).measurable (ae_of_all _ fun _ ↦ rfl)

private lemma integral_ruelleInterp_negOverlap_lt (N : ℕ) (hN : 1 ≤ N)
    (K : ℕ) (β : ℕ → ℝ) (h : ℝ) {k : ℕ} (m : Fin k → ℝ)
    {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) {δ : ℝ} (_hδ : 0 < δ)
    (hunif : ∀ (m_ext : ℕ), m_ext ≤ N → ∀ K' : ℕ, ∀ β_eff : ℕ → ℝ,
      pSpinCovSeries (βTrunc K' β_eff) 1 ≤ pSpinCovSeries (βTrunc K β) 1 →
      ∀ {A : Type} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
        (F₀ : (Fin (N + m_ext) → Bool) → A → ℝ),
        ∫ u, ∫ Q, max 0 (-(Q (0, 1) : ℝ))
            ∂(pspinExtOverlapLawAt N m_ext K' β_eff w hw0 hw1 F₀ u : Measure OverlapArray)
          ∂pertParamMeasure N < δ) :
    ∫ env : RuelleInterpEnv N K k B,
        ∑ σ : Fin (N + 0) → Bool, ∑ τ : Fin (N + 0) → Bool,
          (∑ α : RuelleLeaf k B, ruelleInterpW N K β h m B q t env σ α) *
            (∑ γ : RuelleLeaf k B, ruelleInterpW N K β h m B q t env τ γ) *
            max 0 (-pSpinOverlap σ τ) ∂ruelleInterpMeasure N K k B ≤ δ := by
  let μ := ruelleInterpMeasure N K k B
  let μWGR := (ruelleWeightMeasure k B).prod
    ((Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B).prod
      (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B))
  let eqv := envGroupWGREquiv N K k B
  have hmp := measurePreserving_envGroupWGREquiv N K k B
  let F : RuelleInterpEnv N K k B → ℝ := fun env ↦
    ∑ σ : Fin (N + 0) → Bool, ∑ τ : Fin (N + 0) → Bool,
      (∑ α : RuelleLeaf k B, ruelleInterpW N K β h m B q t env σ α) *
        (∑ γ : RuelleLeaf k B, ruelleInterpW N K β h m B q t env τ γ) *
        max 0 (-pSpinOverlap σ τ)
  have hF_bd (env : RuelleInterpEnv N K k B) : |F env| ≤ 1 := by
    have hnn : 0 ≤ F env := Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun τ _ ↦
      mul_nonneg (mul_nonneg
        (Finset.sum_nonneg fun α _ ↦ ruelleInterpW_nonneg N K β h m hB q t env σ α)
        (Finset.sum_nonneg fun γ _ ↦ ruelleInterpW_nonneg N K β h m hB q t env τ γ))
        (le_max_left 0 _)
    rw [abs_of_nonneg hnn]
    calc F env
        ≤ ∑ σ, ∑ τ, (∑ α, ruelleInterpW N K β h m B q t env σ α) *
            (∑ γ, ruelleInterpW N K β h m B q t env τ γ) * 1 := by
          refine Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun τ _ ↦
            mul_le_mul_of_nonneg_left
              (max_le zero_le_one
                (by linarith [(abs_le.mp (abs_pSpinOverlap_le_one σ τ)).1]))
              (mul_nonneg
                (Finset.sum_nonneg fun α _ ↦ ruelleInterpW_nonneg N K β h m hB q t env σ α)
                (Finset.sum_nonneg fun γ _ ↦ ruelleInterpW_nonneg N K β h m hB q t env τ γ))
      _ = 1 := by
          have hsum_τ : ∀ σ, (∑ τ, (∑ α, ruelleInterpW N K β h m B q t env σ α) *
              (∑ γ, ruelleInterpW N K β h m B q t env τ γ)) =
              ∑ α, ruelleInterpW N K β h m B q t env σ α := fun σ ↦ by
            rw [← Finset.mul_sum, sum_ruelleInterpW N K β h m hB q t env, mul_one]
          simp_rw [mul_one, hsum_τ, sum_ruelleInterpW N K β h m hB q t env]
  have hF_int : Integrable F μ :=
    Integrable.of_bound
      (measurable_ruelleInterpNegOverlap N K β h m B q t).aestronglyMeasurable
      1 (ae_of_all _ fun env ↦ by rw [Real.norm_eq_abs]; exact hF_bd env)
  have hsplit_int : Integrable (fun p ↦ F (eqv.symm p))
      (μWGR.prod ((pertParamMeasure N).prod (pspinExtXZMeasure N 0 K))) :=
    (hmp.integrable_comp_emb eqv.measurableEmbedding).mp
      (hF_int.congr (ae_of_all _ fun env ↦ by simp [eqv]))
  have hcomp := hmp.integral_comp' (g := fun p ↦ F (eqv.symm p))
  dsimp only [eqv] at hcomp
  simp only [MeasurableEquiv.symm_apply_apply] at hcomp
  rw [hcomp, integral_prod _ hsplit_int]
  have houter_int : Integrable (fun ωrest ↦
      ∫ p : (Fin N → ℝ) × ((IdxK (N + 0) K → ℝ) × (PertSpinIdx N N → ℝ)),
        F (eqv.symm (ωrest, p))
        ∂((pertParamMeasure N).prod (pspinExtXZMeasure N 0 K))) μWGR :=
    hsplit_int.integral_prod_left
  have hae_lt : ∀ᵐ ωrest ∂μWGR,
      (∫ p : (Fin N → ℝ) × ((IdxK (N + 0) K → ℝ) × (PertSpinIdx N N → ℝ)),
        F (eqv.symm (ωrest, p))
        ∂((pertParamMeasure N).prod (pspinExtXZMeasure N 0 K))) ≤ δ := by
    have haeW : ∀ᵐ ωrest ∂μWGR, RuelleWeightGood ωrest.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_ruelleWeightGood B)
    filter_upwards [haeW] with ωrest hW
    let w := ruelleLeafProbGood m B ωrest.1
    have hw0 : ∀ α, 0 ≤ w α := ruelleLeafProbGood_nonneg m B hB ωrest.1
    have hw1 : ∑ α, w α = 1 := sum_ruelleLeafProbGood_eq_one m B hB ωrest.1
    let β_eff : ℕ → ℝ := fun r ↦ Real.sqrt t * β r
    have hβ_le : pSpinCovSeries (βTrunc K β_eff) 1 ≤ pSpinCovSeries (βTrunc K β) 1 :=
      pSpinCovSeries_βTrunc_scaled_le β K ht
    let F₀ := ruelleInterpF₀ N β K h B q t ωrest.2.1 ωrest.2.2
    have heq_law (u : Fin N → ℝ) :
        (∫ xz : (IdxK (N + 0) K → ℝ) × (PertSpinIdx N N → ℝ),
            F (eqv.symm (ωrest, (u, xz))) ∂pspinExtXZMeasure N 0 K) =
          ∫ Q, max 0 (-(Q (0, 1) : ℝ))
            ∂(pspinExtOverlapLawAt N 0 K β_eff w hw0 hw1 F₀ u : Measure OverlapArray) := by
      let Φ : (Fin 2 × Fin 2 → Set.Icc (-1 : ℝ) 1) → ℝ :=
        fun B ↦ max 0 (-(B (0, 1) : ℝ))
      have hΦm : Measurable Φ :=
        measurable_const.max
          (continuous_subtype_val.comp (continuous_apply (0, 1))).measurable.neg
      have hΦb : ∃ M : ℝ, ∀ B, |Φ B| ≤ M := ⟨1, fun B ↦ by
        rw [abs_of_nonneg (le_max_left 0 _)]
        exact max_le zero_le_one (by linarith [(B (0, 1)).2.1])⟩
      have hpr := integral_pspinExtOverlapLawAt_principal hN 0 K β_eff w hw0 hw1 F₀ u 2 hΦm hΦb
      have hQ_eq : (∫ Q, Φ (overlapPrincipal 2 Q)
            ∂(pspinExtOverlapLawAt N 0 K β_eff w hw0 hw1 F₀ u : Measure OverlapArray)) =
          ∫ Q, max 0 (-(Q (0, 1) : ℝ))
            ∂(pspinExtOverlapLawAt N 0 K β_eff w hw0 hw1 F₀ u : Measure OverlapArray) :=
        integral_congr_ae (.of_forall fun Q ↦ by
          simp only [Φ, overlapPrincipal_apply, Fin.val_zero, Fin.val_one])
      rw [← hQ_eq, hpr]
      refine integral_congr_ae (.of_forall fun xz ↦ ?_)
      have hW_eq (σ : Fin (N + 0) → Bool) :
          (∑ α : RuelleLeaf k B,
              ruelleInterpW N K β h m B q t (eqv.symm (ωrest, (u, xz))) σ α) =
            pspinExtWeight β_eff w F₀ (pertScale N) u xz.1 xz.2 σ := by
        have hrest : eqv.symm (ωrest, (u, xz)) =
            (xz.1, xz.2, u, ωrest.1, ωrest.2.1, ωrest.2.2) := rfl
        rw [hrest]
        simp only [ruelleInterpW_def, ruelleInterpZ_def, pspinExtPartition_def, pspinExtWeight_def]
        dsimp only [β_eff, w, F₀]
        rw [← Finset.sum_div]
      let e2 : (Fin 2 → (Fin (N + 0) → Bool)) ≃
          (Fin (N + 0) → Bool) × (Fin (N + 0) → Bool) :=
        ⟨fun τ ↦ (τ 0, τ 1), fun p i ↦ if i = 0 then p.1 else p.2,
          fun τ ↦ by ext i; fin_cases i <;> rfl,
          fun p ↦ by ext <;> rfl⟩
      dsimp only [F]
      rw [Fintype.sum_equiv e2 _ (fun p ↦
        (pspinExtWeight β_eff w F₀ (pertScale N) u xz.1 xz.2 p.1 *
          pspinExtWeight β_eff w F₀ (pertScale N) u xz.1 xz.2 p.2) *
          max 0 (-pSpinOverlap p.1 p.2)) (fun τ ↦ ?_), Fintype.sum_prod_type]
      · refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [hW_eq σ, hW_eq τ]
      · dsimp only [Φ, e2]
        rw [Fin.prod_univ_two]
        congr 2
    have hev : Integrable
        (fun p : (Fin N → ℝ) × ((IdxK (N + 0) K → ℝ) × (PertSpinIdx N N → ℝ)) ↦
          F (eqv.symm (ωrest, p))) ((pertParamMeasure N).prod (pspinExtXZMeasure N 0 K)) :=
      Integrable.of_bound ((measurable_ruelleInterpNegOverlap N K β h m B q t).comp
        (eqv.symm.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        1 (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hF_bd _)
    rw [integral_prod _ hev]
    simp_rw [heq_law]
    exact (hunif 0 (Nat.zero_le N) K β_eff hβ_le w hw0 hw1 F₀).le
  have hconst_int : Integrable (fun _ :
      RuelleWeightState k B × (Fin N → RuelleGaussState k B) ×
        (Fin N → RuelleGaussState k B) ↦
      δ) μWGR := integrable_const _
  have hprob : IsProbabilityMeasure μWGR := by dsimp only [μWGR]; infer_instance
  exact (integral_mono_ae houter_int hconst_int hae_lt).trans_eq (by
    rw [integral_const, probReal_univ, one_smul])

theorem canonFreeEnergyK_le_ruelleProd_add (K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ {k : ℕ} (m : Fin k → ℝ)
      {B : Fin k → ℕ}, PosBranching B →
      ∀ (q : Fin (k + 1) → ℝ), Monotone q → q 0 = 0 → q (Fin.last k) = 1 →
        canonFreeEnergyK N K β h ≤
          (N : ℝ)⁻¹ * ∫ ω : RuelleProdState N k B,
            (Real.log (ruelleTreeZProd N m (pspinInc β K q) B
                (fun y ↦ 2 * Real.cosh y) (fun _ ↦ h) ω.1 ω.2) -
              Real.log (ruelleTreeZProd N m (pspinInc β K q) B
                (fun _ ↦ 1) (fun _ ↦ h) ω.1 ω.2))
            ∂ruelleProdMeasure N k B -
          (N : ℝ)⁻¹ * ∫ ω : RuelleProdState N k B,
            (Real.log (ruelleTreeZProd N m (pspinRadInc β K q) B
                Real.exp (fun _ ↦ 0) ω.1 ω.2) -
              Real.log (ruelleTreeZProd N m (pspinRadInc β K q) B
                (fun _ ↦ 1) (fun _ ↦ 0) ω.1 ω.2))
            ∂ruelleProdMeasure N k B + ε := by
  let δ : ℝ := ε / (pSpinCovSeries (βTrunc K β) 1 + 1)
  have hδ : 0 < δ := div_pos hε (by linarith [pSpinCovSeries_one_nonneg (βTrunc K β)])
  obtain ⟨N₀, hN₀⟩ := uniform_integral_pspinExtOverlapLawAt_negPart_lt.{0}
    (pSpinCovSeries (βTrunc K β) 1) hδ
  have hpert_lim :
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (2 / 3 * (pertScale N) ^ 2)) atTop (𝓝 0) := by
    have hrpow :
        Tendsto (fun N : ℕ ↦ (2 / 3 : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop |>.const_mul (2 / 3 : ℝ)
    refine hrpow.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    dsimp only
    rw [pertScale_def]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNpos.le]
    calc (2 / 3 : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ))
        = (N : ℝ) ^ (-1 : ℝ) * (2 / 3 * (N : ℝ) ^ ((3 : ℝ) / 8 * (2 : ℕ))) := by
          rw [mul_left_comm, ← Real.rpow_add hNpos]; congr 2; norm_num
      _ = (N : ℝ)⁻¹ * (2 / 3 * (N : ℝ) ^ ((3 : ℝ) / 8 * (2 : ℕ))) := by
          rw [Real.rpow_neg_one]
  obtain ⟨N₁, hN₁⟩ := (hpert_lim.eventually
    (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).exists_forall_of_atTop
  refine ⟨max (max N₀ N₁) 1, le_max_right _ _, fun N hN k m B hB q hq hq0 hq1 ↦ ?_⟩
  have hN_ge0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_ge1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNpos : 1 ≤ N := le_trans (le_max_right _ _) hN
  let f : ℝ → ℝ := fun t ↦ ruelleInterpΦ N K β h m B q t - (ε / 2) * t
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_ruelleInterpΦ N K β h m hB q).sub (continuousOn_const.mul continuousOn_id)
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc (0 : ℝ) 1)) := fun t ht ↦ by
    rw [interior_Icc] at ht
    exact ((hasDerivAt_ruelleInterpΦ N K β h m hB q ht).differentiableAt.sub
      ((hasDerivAt_id t).const_mul (ε / 2)).differentiableAt).differentiableWithinAt
  have hderiv_nonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), deriv f t ≤ 0 := fun t ht ↦ by
    rw [interior_Icc] at ht
    obtain ⟨D, hD, hD_le⟩ := ruelleInterp_deriv_le_negOverlap hNpos K β h m hB hq hq0 hq1 ht
    have hD_lt : D ≤ ε / 2 := by
      have hneg_le := integral_ruelleInterp_negOverlap_lt N hNpos K β h m hB q t ht
        hδ (hN₀ N hN_ge0)
      have hmul : (1 / 2 : ℝ) * pSpinCovSeries (βTrunc K β) 1 *
            ∫ env : RuelleInterpEnv N K k B,
              ∑ σ : Fin (N + 0) → Bool, ∑ τ : Fin (N + 0) → Bool,
                (∑ α : RuelleLeaf k B, ruelleInterpW N K β h m B q t env σ α) *
                  (∑ γ : RuelleLeaf k B, ruelleInterpW N K β h m B q t env τ γ) *
                  max 0 (-pSpinOverlap σ τ) ∂ruelleInterpMeasure N K k B ≤
          (1 / 2 : ℝ) * pSpinCovSeries (βTrunc K β) 1 * δ :=
        mul_le_mul_of_nonneg_left hneg_le
          (mul_nonneg (by positivity) (pSpinCovSeries_one_nonneg _))
      have hδ_lt : (1 / 2 : ℝ) * pSpinCovSeries (βTrunc K β) 1 * δ ≤ ε / 2 := by
        dsimp only [δ]
        have hpos : 0 < pSpinCovSeries (βTrunc K β) 1 + 1 :=
          by linarith [pSpinCovSeries_one_nonneg (βTrunc K β)]
        rw [mul_div_assoc', div_le_iff₀ hpos]
        nlinarith
      exact hD_le.trans (hmul.trans hδ_lt)
    have hfD : HasDerivAt f (D - ε / 2) t := by
      have hfD0 := (hD.sub ((hasDerivAt_id t).const_mul (ε / 2))).congr_of_eventuallyEq
        (f := f) (Eventually.of_forall fun _ ↦ rfl)
      simpa only [mul_one] using hfD0
    rw [hfD.deriv]
    linarith
  have hanti : AntitoneOn f (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont hdiff hderiv_nonpos
  have hf_le : f 1 ≤ f 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h1 := ruelleInterpΦ_one_ge hNpos K β h m hB q
  have h0 := ruelleInterpΦ_zero_le hNpos K β h m hB q
  have hpert_le : (N : ℝ)⁻¹ * (2 / 3 * (pertScale N) ^ 2) ≤ ε / 2 := hN₁ N hN_ge1
  dsimp only [f] at hf_le
  linarith

end RuelleInterpDerivBound

end ProbabilityTheory
