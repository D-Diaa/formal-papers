module

public import PaperLib.LinearAlgebra.TensorAlgebra.ReeTheorem
public import PaperLib.Probability.RoughPath.Signature.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Young Calculus, Ree's Shuffle Identities, and Sobolev Signature Flows

This module establishes the Young integration-by-parts and associativity laws, Ree's shuffle
relations and free nilpotent Lie logarithm membership for truncated signatures, the Bochner
differential-integral equation along Sobolev $H^1$ paths, exact exponential evaluation along linear
paths, and a concrete step-$2$ Lévy-area separation witness:

1. **Scalar Young calculus (`RoughPath.youngIntegral_mul_add_youngIntegral_mul`,
   `RoughPath.youngIntegral_comp_youngIntegral`)**: integration by parts and Young integral
   associativity for scalar continuous functions of bounded variation.
2. **Ree's shuffle identities and group-like / Lie membership
   (`RoughPath.hasShuffleRelations_truncatedSignature`,
   `RoughPath.truncatedSignature_mem_shuffleUnitsSubgroup`,
   `RoughPath.log_truncatedSignature_mem_freeNilpotentLie`)**: word-length induction showing that
   $S_N(x)_{s, t}$ satisfies Ree's shuffle relations on $[a, b]$, lies in
   `TruncatedTensor.shuffleUnitsSubgroup ℝ ι N`, and has logarithm in
   `TruncatedTensor.freeNilpotentLie ℝ ι N`.
3. **Sobolev $H^1$ ODE bridge, linear path exponential, and Lévy-area witness
   (`RoughPath.youngIntegral_eq_intervalIntegral_of_isSobolevH1On`,
   `RoughPath.truncatedSignature_eq_one_add_intervalIntegral_of_isSobolevH1On`,
   `RoughPath.truncatedSignature_linear`,
   `RoughPath.truncatedSignature_pathConcat_basis_levyArea`)**: identification of Young and Bochner
   integrals along $H^1$ paths, exact $S_N(r \mapsto r \bullet v)_{s, t} = \exp((t - s)\iota_1(v))$
   evaluation, and a non-abelian step-$2$ piecewise-linear Lévy-area witness.

## Main declarations

- `RoughPath.scalarMulCLM`, `RoughPath.scalarMulCLM_def`, `RoughPath.scalarMulCLM_apply`,
  `RoughPath.youngIntegral_mul_add_youngIntegral_mul`,
  `RoughPath.youngIntegral_comp_youngIntegral`.
- `RoughPath.hasShuffleRelations_truncatedSignature`,
  `RoughPath.truncatedSignature_mem_shuffleUnitsSubgroup`,
  `RoughPath.log_truncatedSignature_mem_freeNilpotentLie`.
- `RoughPath.youngIntegral_eq_intervalIntegral_of_isSobolevH1On`,
  `RoughPath.truncatedSignature_eq_one_add_intervalIntegral_of_isSobolevH1On`,
  `RoughPath.truncatedSignature_linear`,
  `RoughPath.truncatedSignature_pathConcat_basis_levyArea`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace RoughPath

/-! ### 1. Scalar multiplication and coordinate helpers -/

section SharedHelpers

/-- Continuous linear scalar multiplication `x ↦ c * x` on `ℝ`, used as the integrand operator
in scalar Young integration by parts and associativity. -/
noncomputable def scalarMulCLM (c : ℝ) : ℝ →L[ℝ] ℝ :=
  c • ContinuousLinearMap.id ℝ ℝ

/-- Explicit equational unfolding of `RoughPath.scalarMulCLM`. -/
theorem scalarMulCLM_def (c : ℝ) :
    scalarMulCLM c = c • ContinuousLinearMap.id ℝ ℝ := rfl

/-- Evaluation of `RoughPath.scalarMulCLM` at a real number `x`. -/
@[simp, grind =]
theorem scalarMulCLM_apply (c x : ℝ) : scalarMulCLM c x = c * x := rfl

private noncomputable def scalarMulLiftCLM : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun c ↦ scalarMulCLM c
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1 (fun c x ↦ by
      rw [one_mul]
      simp [Real.norm_eq_abs, norm_mul])

private lemma opNorm_scalarMulLiftCLM_le : ‖scalarMulLiftCLM‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

private lemma continuousOn_scalarMulCLM {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun r ↦ scalarMulCLM (f r)) s :=
  scalarMulLiftCLM.continuous.comp_continuousOn hf

private lemma hasFinitePVariationOn_scalarMulCLM {f : ℝ → ℝ} {s : Set ℝ}
    (hf : HasFinitePVariationOn 1 f s) :
    HasFinitePVariationOn 1 (fun r ↦ scalarMulCLM (f r)) s :=
  scalarMulLiftCLM.hasFinitePVariationOn_comp (zero_le_one : (0 : ℝ) ≤ 1) hf

private noncomputable def coordCLM {ι : Type*} (i : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp]
private lemma coordCLM_apply {ι : Type*} (i : ι) (v : EuclideanSpace ℝ ι) :
    coordCLM i v = v i := rfl

end SharedHelpers

/-! ### 2. Scalar Young IBP, associativity, and Ree's shuffle identities -/

section YoungIBPAndShuffle

/-- **Scalar Young integration by parts.** If $F, G : \mathbb{R} \to \mathbb{R}$ are continuous
and of bounded variation on $[s, t]$ ($s \le t$), then
$\int_s^t F(r)\,\mathrm{d}G(r) + \int_s^t G(r)\,\mathrm{d}F(r) = F(t)G(t) - F(s)G(s)$. -/
theorem youngIntegral_mul_add_youngIntegral_mul {F G : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hF_cont : ContinuousOn F (Icc s t)) (hF_bv : BoundedVariationOn F (Icc s t))
    (hG_cont : ContinuousOn G (Icc s t)) (hG_bv : BoundedVariationOn G (Icc s t)) :
    youngIntegral (fun r ↦ scalarMulCLM (F r)) G (s, t) +
        youngIntegral (fun r ↦ scalarMulCLM (G r)) F (s, t) =
      F t * G t - F s * G s := by
  have hF_var : HasFinitePVariationOn 1 F (Icc s t) :=
    (hasFinitePVariationOn_one_iff F (Icc s t)).mpr hF_bv
  have hG_var : HasFinitePVariationOn 1 G (Icc s t) :=
    (hasFinitePVariationOn_one_iff G (Icc s t)).mpr hG_bv
  have htwo : (1 : ℝ) < 1 / 1 + 1 / 1 := by norm_num
  have hs : s ∈ Icc s t := left_mem_Icc.mpr hst
  have ht : t ∈ Icc s t := right_mem_Icc.mpr hst
  have hlimF := tendsto_dyadicGermSum_sewingMap
    (isControlOn_youngVarControl zero_lt_one zero_lt_one (hasFinitePVariationOn_scalarMulCLM hF_var)
      hG_var)
    (continuousOn_youngVarControl zero_lt_one zero_lt_one (continuousOn_scalarMulCLM hF_cont)
      (hasFinitePVariationOn_scalarMulCLM hF_var) hG_cont hG_var)
    htwo zero_le_one (norm_germCoboundary_youngGerm_le_pVar zero_lt_one zero_lt_one
      (hasFinitePVariationOn_scalarMulCLM hF_var) hG_var) hs ht hst
  have hlimG := tendsto_dyadicGermSum_sewingMap
    (isControlOn_youngVarControl zero_lt_one zero_lt_one (hasFinitePVariationOn_scalarMulCLM hG_var)
      hF_var)
    (continuousOn_youngVarControl zero_lt_one zero_lt_one (continuousOn_scalarMulCLM hG_cont)
      (hasFinitePVariationOn_scalarMulCLM hG_var) hF_cont hF_var)
    htwo zero_le_one (norm_germCoboundary_youngGerm_le_pVar zero_lt_one zero_lt_one
      (hasFinitePVariationOn_scalarMulCLM hG_var) hF_var) hs ht hst
  rw [← youngIntegral_apply] at hlimF hlimG
  let rem : ℕ → ℝ := fun n ↦ ∑ i : Fin (2 ^ n),
    (F (dyadicInterpNode n s t i.succ) - F (dyadicInterpNode n s t i.castSucc)) *
      (G (dyadicInterpNode n s t i.succ) - G (dyadicInterpNode n s t i.castSucc))
  have hid : ∀ n,
      dyadicGermSum n (youngGerm (fun r ↦ scalarMulCLM (F r)) G) (s, t) +
          dyadicGermSum n (youngGerm (fun r ↦ scalarMulCLM (G r)) F) (s, t) =
        (F t * G t - F s * G s) - rem n := fun n ↦ by
    have htel : F t * G t - F s * G s =
        ∑ i : Fin (2 ^ n),
          (F (dyadicInterpNode n s t i.succ) * G (dyadicInterpNode n s t i.succ) -
           F (dyadicInterpNode n s t i.castSucc) * G (dyadicInterpNode n s t i.castSucc)) := by
      have h := partitionGermSum_chordalIncrement (fun r ↦ F r * G r) (dyadicInterpNode n s t)
      rw [partitionGermSum_def, dyadicInterpNode_zero, dyadicInterpNode_last] at h
      exact h.symm
    rw [htel, dyadicGermSum_apply, dyadicGermSum_apply, partitionGermSum_def,
      partitionGermSum_def, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [youngGerm_apply, scalarMulCLM_apply]
    ring
  have hrem0 : Tendsto rem atTop (𝓝 0) := by
    have huc : UniformContinuousOn F (Icc s t) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hF_cont
    rw [Metric.tendsto_atTop]
    intro ε hε
    let V := pVariationSeminorm 1 G (Icc s t) + 1
    have hV : 0 < V :=
      add_pos_of_nonneg_of_pos (pVariationSeminorm_nonneg 1 G (Icc s t)) zero_lt_one
    obtain ⟨δ, hδ, hdist⟩ :=
      Metric.uniformContinuousOn_iff.mp huc (ε / V) (div_pos hε hV)
    obtain ⟨N₀, hN₀⟩ := exists_dyadic_step_lt (s := s) (t := t) hδ
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hstep : (t - s) / (2 : ℝ) ^ n < δ := hN₀ n hn
    have hterm_le : ∀ i : Fin (2 ^ n),
        |(F (dyadicInterpNode n s t i.succ) - F (dyadicInterpNode n s t i.castSucc)) *
          (G (dyadicInterpNode n s t i.succ) - G (dyadicInterpNode n s t i.castSucc))| ≤
          (ε / V) * ‖G (dyadicInterpNode n s t i.succ) - G (dyadicInterpNode n s t i.castSucc)‖ :=
      fun i ↦ by
        rw [abs_mul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have h1 := dyadicInterpNode_mem_Icc n hst i.castSucc
        have h2 := dyadicInterpNode_mem_Icc n hst i.succ
        have hd : dist (dyadicInterpNode n s t i.succ) (dyadicInterpNode n s t i.castSucc) < δ := by
          rw [Real.dist_eq, dyadicInterpNode_succ_sub_castSucc,
            abs_of_nonneg (div_nonneg (sub_nonneg.mpr hst) (by positivity))]
          exact hstep
        exact (hdist _ h2 _ h1 hd).le
    have hsumG : ∑ i : Fin (2 ^ n),
        ‖G (dyadicInterpNode n s t i.succ) - G (dyadicInterpNode n s t i.castSucc)‖ ≤
          pVariationSeminorm 1 G (Icc s t) := by
      have hu : MonotoneOn (fun k : ℕ ↦ dyadicInterpNode n s t ⟨min k (2 ^ n),
          Nat.lt_succ_of_le (min_le_right k (2 ^ n))⟩) (Iic (2 ^ n)) := fun a _ b _ hab ↦
        monotone_dyadicInterpNode n hst (Fin.mk_le_mk.mpr (min_le_min_right _ hab))
      have hus : ∀ k ≤ 2 ^ n, dyadicInterpNode n s t ⟨min k (2 ^ n),
          Nat.lt_succ_of_le (min_le_right k (2 ^ n))⟩ ∈ Icc s t := fun _ _ ↦
        dyadicInterpNode_mem_Icc n hst _
      have hb := hG_var.sum_dist_rpow_le zero_lt_one hu hus
      simp only [Real.rpow_one, dist_eq_norm] at hb
      rw [← Fin.sum_univ_eq_sum_range] at hb
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le hb
      have hi1 : min (i.val + 1) (2 ^ n) = i.val + 1 := Nat.min_eq_left i.isLt
      have hi0 : min i.val (2 ^ n) = i.val := Nat.min_eq_left i.isLt.le
      simp only [hi1, hi0]; rfl
    rw [Real.dist_0_eq_abs]
    calc |rem n|
        ≤ ∑ i : Fin (2 ^ n),
            |(F (dyadicInterpNode n s t i.succ) - F (dyadicInterpNode n s t i.castSucc)) *
              (G (dyadicInterpNode n s t i.succ) - G (dyadicInterpNode n s t i.castSucc))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (2 ^ n), (ε / V) *
            ‖G (dyadicInterpNode n s t i.succ) - G (dyadicInterpNode n s t i.castSucc)‖ :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (ε / V) * ∑ i : Fin (2 ^ n),
            ‖G (dyadicInterpNode n s t i.succ) - G (dyadicInterpNode n s t i.castSucc)‖ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (ε / V) * pVariationSeminorm 1 G (Icc s t) :=
          mul_le_mul_of_nonneg_left hsumG (by positivity)
      _ < (ε / V) * V := mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
      _ = ε := div_mul_cancel₀ ε hV.ne'
  exact tendsto_nhds_unique (hlimF.add hlimG)
    (by simpa only [hid, sub_zero] using (tendsto_const_nhds.sub hrem0))

/-- **Scalar Young integral associativity.** If $f, \alpha, H : \mathbb{R} \to \mathbb{R}$ are
continuous and of bounded variation on $[s, t]$ ($s \le t$) and
$F(r) = F(s) + \int_s^r f(\tau)\,\mathrm{d}\alpha(\tau)$ for all $r \in [s, t]$, then
$\int_s^t H(r)\,\mathrm{d}F(r) = \int_s^t H(r) f(r)\,\mathrm{d}\alpha(r)$. -/
theorem youngIntegral_comp_youngIntegral {F f α H : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hf_cont : ContinuousOn f (Icc s t)) (hf_bv : BoundedVariationOn f (Icc s t))
    (hα_cont : ContinuousOn α (Icc s t)) (hα_bv : BoundedVariationOn α (Icc s t))
    (hH_cont : ContinuousOn H (Icc s t)) (hH_bv : BoundedVariationOn H (Icc s t))
    (hF : ∀ r ∈ Icc s t, F r = F s + youngIntegral (fun τ ↦ scalarMulCLM (f τ)) α (s, r)) :
    youngIntegral (fun r ↦ scalarMulCLM (H r)) F (s, t) =
      youngIntegral (fun r ↦ scalarMulCLM (H r * f r)) α (s, t) := by
  have hf_var : HasFinitePVariationOn 1 f (Icc s t) :=
    (hasFinitePVariationOn_one_iff f (Icc s t)).mpr hf_bv
  have hα_var : HasFinitePVariationOn 1 α (Icc s t) :=
    (hasFinitePVariationOn_one_iff α (Icc s t)).mpr hα_bv
  have hH_var : HasFinitePVariationOn 1 H (Icc s t) :=
    (hasFinitePVariationOn_one_iff H (Icc s t)).mpr hH_bv
  have htwo : (1 : ℝ) < 1 / 1 + 1 / 1 := by norm_num
  have hs : s ∈ Icc s t := left_mem_Icc.mpr hst
  have ht : t ∈ Icc s t := right_mem_Icc.mpr hst
  obtain ⟨hI_cont, hI_var⟩ := continuousOn_and_pVar_one_youngIntegral
    (continuousOn_scalarMulCLM hf_cont) (hasFinitePVariationOn_scalarMulCLM hf_var)
    hα_cont hα_var hs
  have hF_cont : ContinuousOn F (Icc s t) :=
    ((continuousOn_const (c := F s)).add hI_cont).congr fun r hr ↦ by
      change F r = F s + youngIntegral (fun τ ↦ scalarMulCLM (f τ)) α (s, r)
      exact hF r hr
  have hF_var : HasFinitePVariationOn 1 F (Icc s t) :=
    (hI_var.add_const (F s)).congr fun r hr ↦ by rw [hF r hr, add_comm]
  have hHf_cont : ContinuousOn (fun r ↦ H r * f r) (Icc s t) := hH_cont.mul hf_cont
  have hHf_var : HasFinitePVariationOn 1 (fun r ↦ H r * f r) (Icc s t) := by
    obtain ⟨MH, hMH⟩ := isCompact_Icc.exists_bound_of_continuousOn hH_cont
    obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
    exact hasFinitePVariationOn_bilinear le_rfl (ContinuousLinearMap.mul ℝ ℝ)
      (le_max_right MH 0) (le_max_right Mf 0)
      (fun r hr ↦ (hMH r hr).trans (le_max_left MH 0))
      (fun r hr ↦ (hMf r hr).trans (le_max_left Mf 0)) hH_var hf_var
  have hchasles := isChaslesAdditiveOn_youngIntegral_of_pVar zero_lt_one zero_lt_one htwo
    (continuousOn_scalarMulCLM hf_cont) (hasFinitePVariationOn_scalarMulCLM hf_var)
    hα_cont hα_var
  have hlimF := tendsto_dyadicGermSum_sewingMap
    (isControlOn_youngVarControl zero_lt_one zero_lt_one (hasFinitePVariationOn_scalarMulCLM hH_var)
      hF_var)
    (continuousOn_youngVarControl zero_lt_one zero_lt_one (continuousOn_scalarMulCLM hH_cont)
      (hasFinitePVariationOn_scalarMulCLM hH_var) hF_cont hF_var)
    htwo zero_le_one (norm_germCoboundary_youngGerm_le_pVar zero_lt_one zero_lt_one
      (hasFinitePVariationOn_scalarMulCLM hH_var) hF_var) hs ht hst
  have hlimHf := tendsto_dyadicGermSum_sewingMap
    (isControlOn_youngVarControl zero_lt_one zero_lt_one
      (hasFinitePVariationOn_scalarMulCLM hHf_var) hα_var)
    (continuousOn_youngVarControl zero_lt_one zero_lt_one (continuousOn_scalarMulCLM hHf_cont)
      (hasFinitePVariationOn_scalarMulCLM hHf_var) hα_cont hα_var)
    htwo zero_le_one (norm_germCoboundary_youngGerm_le_pVar zero_lt_one zero_lt_one
      (hasFinitePVariationOn_scalarMulCLM hHf_var) hα_var) hs ht hst
  rw [← youngIntegral_apply] at hlimF hlimHf
  let err : ℕ → ℝ := fun n ↦
    dyadicGermSum n (youngGerm (fun r ↦ scalarMulCLM (H r)) F) (s, t) -
      dyadicGermSum n (youngGerm (fun r ↦ scalarMulCLM (H r * f r)) α) (s, t)
  have herr0 : Tendsto err atTop (𝓝 0) := by
    obtain ⟨MH, hMH⟩ := isCompact_Icc.exists_bound_of_continuousOn hH_cont
    let M_H : ℝ := max MH 0
    have hMH0 : 0 ≤ M_H := le_max_right MH 0
    have hMH_le : ∀ r ∈ Icc s t, |H r| ≤ M_H := fun r hr ↦ (hMH r hr).trans (le_max_left MH 0)
    have hcont_ctrl : ContinuousOn (fun pq : ℝ × ℝ ↦ (pVariationControl 1 f pq : ℝ))
        (Icc s t ×ˢ Icc s t) :=
      NNReal.continuous_coe.comp_continuousOn
        (continuousOn_pVariationControl zero_lt_one hf_cont hf_var)
    have hsew_pos : 0 < sewingConst (1 / 1 + 1 / 1) := sewingConst_pos htwo
    let C := M_H * sewingConst (1 / 1 + 1 / 1)
    have hC0 : 0 ≤ C := mul_nonneg hMH0 hsew_pos.le
    rw [Metric.tendsto_atTop]
    intro ε hε
    let V := (C + 1) * (pVariationSeminorm 1 α (Icc s t) + 1)
    have hV : 0 < V := mul_pos (by linarith)
      (add_pos_of_nonneg_of_pos (pVariationSeminorm_nonneg 1 α (Icc s t)) zero_lt_one)
    have huc := isCompact_Icc.prod isCompact_Icc |>.uniformContinuousOn_of_continuous hcont_ctrl
    obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / V) (div_pos hε hV)
    obtain ⟨N₀, hN₀⟩ := exists_dyadic_step_lt (s := s) (t := t) hδ
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hstep : (t - s) / (2 : ℝ) ^ n < δ := hN₀ n hn
    have herr_eq : err n = ∑ i : Fin (2 ^ n),
        H (dyadicInterpNode n s t i.castSucc) *
          (youngIntegral (fun τ ↦ scalarMulCLM (f τ)) α
              (dyadicInterpNode n s t i.castSucc, dyadicInterpNode n s t i.succ) -
            f (dyadicInterpNode n s t i.castSucc) *
              (α (dyadicInterpNode n s t i.succ) - α (dyadicInterpNode n s t i.castSucc))) := by
      simp only [err, dyadicGermSum_apply, partitionGermSum_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 := dyadicInterpNode_mem_Icc n hst i.castSucc
      have h2 := dyadicInterpNode_mem_Icc n hst i.succ
      rw [youngGerm_apply, youngGerm_apply, scalarMulCLM_apply, scalarMulCLM_apply,
        hF _ h1, hF _ h2, add_sub_add_left_eq_sub, ← hchasles.eq_sub_of_basepoint hs h1 h2]
      ring
    have hterm_le : ∀ i : Fin (2 ^ n),
        |H (dyadicInterpNode n s t i.castSucc) *
          (youngIntegral (fun τ ↦ scalarMulCLM (f τ)) α
              (dyadicInterpNode n s t i.castSucc, dyadicInterpNode n s t i.succ) -
            f (dyadicInterpNode n s t i.castSucc) *
              (α (dyadicInterpNode n s t i.succ) - α (dyadicInterpNode n s t i.castSucc)))| ≤
          ((C + 1) * (ε / V)) * pVariationSeminorm 1 α
            (Icc (dyadicInterpNode n s t i.castSucc) (dyadicInterpNode n s t i.succ)) := fun i ↦ by
      have h1 := dyadicInterpNode_mem_Icc n hst i.castSucc
      have h2 := dyadicInterpNode_mem_Icc n hst i.succ
      have h12 : dyadicInterpNode n s t i.castSucc ≤ dyadicInterpNode n s t i.succ :=
        monotone_dyadicInterpNode n hst (Fin.castSucc_le_succ i)
      have hrem := norm_youngIntegral_sub_youngGerm_le_of_pVar zero_lt_one zero_lt_one htwo
        (continuousOn_scalarMulCLM hf_cont) (hasFinitePVariationOn_scalarMulCLM hf_var)
        hα_cont hα_var h1 h2 h12
      have hlip : pVariationSeminorm 1 (fun τ ↦ scalarMulCLM (f τ))
          (Icc (dyadicInterpNode n s t i.castSucc) (dyadicInterpNode n s t i.succ)) ≤
          pVariationSeminorm 1 f
            (Icc (dyadicInterpNode n s t i.castSucc) (dyadicInterpNode n s t i.succ)) :=
        (scalarMulLiftCLM.pVariationSeminorm_comp_le zero_lt_one
          (hf_var.mono (Icc_subset_Icc h1.1 h2.2))).trans
          (mul_le_of_le_one_left (pVariationSeminorm_nonneg _ _ _) opNorm_scalarMulLiftCLM_le)
      have hctrl_small : pVariationSeminorm 1 f
          (Icc (dyadicInterpNode n s t i.castSucc) (dyadicInterpNode n s t i.succ)) < ε / V := by
        have hd : dist (dyadicInterpNode n s t i.castSucc, dyadicInterpNode n s t i.succ)
            (dyadicInterpNode n s t i.castSucc, dyadicInterpNode n s t i.castSucc) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
            dyadicInterpNode_succ_sub_castSucc,
            abs_of_nonneg (div_nonneg (sub_nonneg.mpr hst) (by positivity))]
          exact hstep
        have hlt := hdist _ ⟨h1, h2⟩ _ ⟨h1, h1⟩ hd
        rw [Real.dist_eq, (isControlOn_pVariationControl zero_lt_one hf_var).diag_eq_zero h1,
          NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _),
          pVariationControl_of_le 1 f h12, Real.rpow_one] at hlt
        exact hlt
      have hα_nn : 0 ≤ pVariationSeminorm 1 α
          (Icc (dyadicInterpNode n s t i.castSucc) (dyadicInterpNode n s t i.succ)) :=
        pVariationSeminorm_nonneg _ _ _
      rw [abs_mul, ← Real.norm_eq_abs (youngIntegral _ _ _ - _)]
      calc |H (dyadicInterpNode n s t i.castSucc)| *
            ‖youngIntegral (fun τ ↦ scalarMulCLM (f τ)) α
                (dyadicInterpNode n s t i.castSucc, dyadicInterpNode n s t i.succ) -
              f (dyadicInterpNode n s t i.castSucc) *
                (α (dyadicInterpNode n s t i.succ) - α (dyadicInterpNode n s t i.castSucc))‖
          ≤ M_H * (sewingConst (1 / 1 + 1 / 1) *
              pVariationSeminorm 1 (fun τ ↦ scalarMulCLM (f τ))
                (Icc (dyadicInterpNode n s t i.castSucc) (dyadicInterpNode n s t i.succ)) *
              pVariationSeminorm 1 α
                (Icc (dyadicInterpNode n s t i.castSucc) (dyadicInterpNode n s t i.succ))) :=
            mul_le_mul (hMH_le _ h1) hrem (norm_nonneg _) hMH0
        _ ≤ C * (ε / V) * pVariationSeminorm 1 α
              (Icc (dyadicInterpNode n s t i.castSucc) (dyadicInterpNode n s t i.succ)) := by
            have h1' : sewingConst (1 / 1 + 1 / 1) *
                pVariationSeminorm 1 (fun τ ↦ scalarMulCLM (f τ))
                  (Icc (dyadicInterpNode n s t i.castSucc) (dyadicInterpNode n s t i.succ)) ≤
                sewingConst (1 / 1 + 1 / 1) * (ε / V) :=
              mul_le_mul_of_nonneg_left (hlip.trans hctrl_small.le) hsew_pos.le
            have h2' := mul_le_mul_of_nonneg_left h1' hMH0
            calc M_H * (sewingConst (1 / 1 + 1 / 1) * _ * _)
                = (M_H * (sewingConst (1 / 1 + 1 / 1) * _)) * _ := by ring
              _ ≤ (M_H * (sewingConst (1 / 1 + 1 / 1) * (ε / V))) * _ :=
                    mul_le_mul_of_nonneg_right h2' hα_nn
              _ = C * (ε / V) * _ := by dsimp only [C]; ring
        _ ≤ ((C + 1) * (ε / V)) * pVariationSeminorm 1 α
              (Icc (dyadicInterpNode n s t i.castSucc) (dyadicInterpNode n s t i.succ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
              hα_nn
    have hsum_ctrl : ∑ i : Fin (2 ^ n), pVariationSeminorm 1 α
        (Icc (dyadicInterpNode n s t i.castSucc) (dyadicInterpNode n s t i.succ)) ≤
        pVariationSeminorm 1 α (Icc s t) := by
      have hω := isControlOn_pVariationControl zero_lt_one hα_var
      let u : ℕ → ℝ := fun k ↦ dyadicInterpNode n s t ⟨min k (2 ^ n),
        Nat.lt_succ_of_le (min_le_right k (2 ^ n))⟩
      have hu : Monotone u := fun a b hab ↦
        monotone_dyadicInterpNode n hst (Fin.mk_le_mk.mpr (min_le_min_right _ hab))
      have hus : ∀ k ≤ 2 ^ n, u k ∈ Icc s t := fun _ _ ↦ dyadicInterpNode_mem_Icc n hst _
      have hcoe : (∑ i ∈ Finset.range (2 ^ n), (pVariationControl 1 α (u i, u (i + 1)) : ℝ)) ≤
          (pVariationControl 1 α (u 0, u (2 ^ n)) : ℝ) := by
        exact_mod_cast hω.sum_range_le (n := 2 ^ n) hus (fun i hi ↦ hu (Nat.le_succ i))
      have hu0 : u 0 = s := by simp [u]
      have hul : u (2 ^ n) = t := by
        simp only [u, min_self]
        exact dyadicInterpNode_last n s t
      rw [hu0, hul, pVariationControl_of_le 1 α hst, Real.rpow_one,
        ← Fin.sum_univ_eq_sum_range] at hcoe
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le hcoe
      have hi0 : min i.val (2 ^ n) = i.val := Nat.min_eq_left i.isLt.le
      have hi1 : min (i.val + 1) (2 ^ n) = i.val + 1 := Nat.min_eq_left i.isLt
      have hle' : dyadicInterpNode n s t i.castSucc ≤ dyadicInterpNode n s t i.succ :=
        monotone_dyadicInterpNode n hst (Fin.castSucc_le_succ i)
      have hctrl := pVariationControl_of_le 1 α hle'
      rw [Real.rpow_one] at hctrl
      rw [← hctrl]
      simp only [u, hi0, hi1]; rfl
    rw [Real.dist_0_eq_abs, herr_eq]
    calc |∑ i : Fin (2 ^ n), _|
        ≤ ∑ i : Fin (2 ^ n), |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (2 ^ n), ((C + 1) * (ε / V)) * pVariationSeminorm 1 α
            (Icc (dyadicInterpNode n s t i.castSucc) (dyadicInterpNode n s t i.succ)) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = ((C + 1) * (ε / V)) * ∑ i : Fin (2 ^ n), pVariationSeminorm 1 α
            (Icc (dyadicInterpNode n s t i.castSucc) (dyadicInterpNode n s t i.succ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((C + 1) * (ε / V)) * pVariationSeminorm 1 α (Icc s t) :=
          mul_le_mul_of_nonneg_left hsum_ctrl (by positivity)
      _ < ((C + 1) * (ε / V)) * (pVariationSeminorm 1 α (Icc s t) + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
      _ = ε := by
        have h1ne : pVariationSeminorm 1 α (Icc s t) + 1 ≠ 0 :=
          (add_pos_of_nonneg_of_pos (pVariationSeminorm_nonneg 1 α (Icc s t)) zero_lt_one).ne'
        have hCne : C + 1 ≠ 0 := by linarith
        dsimp only [V]
        field_simp [h1ne, hCne]
  exact tendsto_nhds_unique hlimF (by
    simpa only [err, add_sub_cancel, add_zero] using hlimHf.add herr0)

private lemma evalWord_truncatedSignature_append_singleton {ι : Type*} [Fintype ι] {N : ℕ}
    {x : ℝ → EuclideanSpace ℝ ι} {a b s t : ℝ}
    (hx_cont : ContinuousOn x (Icc a b)) (hx_bv : BoundedVariationOn x (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {w : List ι} {i : ι} (hw : (w ++ [i]).length ≤ N) :
    (truncatedSignature N x s t).evalWord (w ++ [i]) =
      youngIntegral (fun r ↦ scalarMulCLM ((truncatedSignature N x s r).evalWord w))
        (fun r ↦ x r i) (s, t) := by
  have hx_var : HasFinitePVariationOn 1 x (Icc a b) :=
    (hasFinitePVariationOn_one_iff x (Icc a b)).mpr hx_bv
  have hS_cont := continuousOn_truncatedSignature (N := N) hx_cont hx_bv hs
  have hS_var := hasFinitePVariationOn_one_truncatedSignature (N := N) hx_cont hx_bv hs
  have hlen : (w ++ [i]).length = w.length + 1 := by simp
  have hw_lt : w.length < N := by omega
  let k : Fin N := ⟨w.length, hw_lt⟩
  let wIdx : Fin (k.succ.val) → ι := fun r ↦ (w ++ [i])[r.val]'(by simp [k]; omega)
  let L : TruncatedTensor ℝ ι N →L[ℝ] ℝ := coeffCLM k.succ wIdx
  have hL_ev : ∀ S : TruncatedTensor ℝ ι N, L S = S.evalWord (w ++ [i]) := fun S ↦ by
    rw [TruncatedTensor.evalWord_of_length_le S hw]
    exact S.coeff_congr hlen.symm fun _ _ _ ↦ rfl
  have hxi_cont : ContinuousOn (fun r ↦ x r i) (Icc a b) :=
    (coordCLM i).continuous.comp_continuousOn hx_cont
  have hxi_var : HasFinitePVariationOn 1 (fun r ↦ x r i) (Icc a b) :=
    (coordCLM i).hasFinitePVariationOn_comp (zero_le_one : (0 : ℝ) ≤ 1) hx_var
  have hFw_cont : ContinuousOn (fun r ↦ (truncatedSignature N x s r).evalWord w) (Icc a b) :=
    (TruncatedTensor.continuous_evalWord w).comp_continuousOn hS_cont
  have hFw_var : HasFinitePVariationOn 1 (fun r ↦ (truncatedSignature N x s r).evalWord w)
      (Icc a b) := by
    let Lw : TruncatedTensor ℝ ι N →L[ℝ] ℝ := coeffCLM k.castSucc (fun r ↦ w[r.val])
    have heq : (fun r ↦ (truncatedSignature N x s r).evalWord w) =
        fun r ↦ Lw (truncatedSignature N x s r) := funext fun r ↦ by
      rw [TruncatedTensor.evalWord_of_length_le _ (by omega)]; rfl
    rw [heq]
    exact Lw.hasFinitePVariationOn_comp (zero_le_one : (0 : ℝ) ≤ 1) hS_var
  have hmap := map_youngIntegral_clm L
    (Y := fun r ↦ sigFieldCLM (truncatedSignature N x s r))
    (sigFieldCLM.continuous.comp_continuousOn hS_cont)
    (hasFinitePVariationOn_sigFieldCLM_comp hS_var) hx_cont hx_var hs ht
  have h1_zero : L 1 = 0 := by rw [hL_ev, TruncatedTensor.evalWord_one_of_ne_nil (by simp)]
  have heq_t : (truncatedSignature N x s t).evalWord (w ++ [i]) =
      L (youngIntegral (fun r ↦ sigFieldCLM (truncatedSignature N x s r)) x (s, t)) := by
    rw [← hL_ev, truncatedSignature_eq_one_add_youngIntegral hx_cont hx_bv hs ht, map_add, h1_zero,
      zero_add]
  rw [heq_t, hmap]
  have hsum : ∀ {u v : ℝ} (huv : u ≤ v), u ∈ Icc a b → v ∈ Icc a b →
      youngIntegral (fun r ↦ L.comp (sigFieldCLM (truncatedSignature N x s r))) x (u, v) =
        youngIntegral (fun r ↦ scalarMulCLM ((truncatedSignature N x s r).evalWord w))
          (fun r ↦ x r i) (u, v) := fun {u v} huv _ _ ↦ by
    rw [youngIntegral_apply, youngIntegral_apply]
    refine sewingMap_congr_dyadic huv huv fun n ↦ ?_
    rw [dyadicGermSum_apply, dyadicGermSum_apply, partitionGermSum_def, partitionGermSum_def]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [youngGerm_apply, ContinuousLinearMap.comp_apply]
    rw [hL_ev, TruncatedTensor.evalWord_of_length_le _ hw]
    have hcoeff_eq : (sigFieldCLM (truncatedSignature N x s (dyadicInterpNode n u v idx.castSucc))
        (x (dyadicInterpNode n u v idx.succ) - x (dyadicInterpNode n u v idx.castSucc))).coeff
        ⟨(w ++ [i]).length, Nat.lt_succ_of_le hw⟩ (fun r ↦ (w ++ [i])[r.val]) =
        (sigFieldCLM (truncatedSignature N x s (dyadicInterpNode n u v idx.castSucc))
          (x (dyadicInterpNode n u v idx.succ) - x (dyadicInterpNode n u v idx.castSucc))).coeff
          k.succ wIdx :=
      TruncatedTensor.coeff_congr _ hlen fun _ _ _ ↦ rfl
    rw [hcoeff_eq, coeff_sigFieldCLM_succ]
    have hinit : (truncatedSignature N x s (dyadicInterpNode n u v idx.castSucc)).coeff k.castSucc
        (Fin.init wIdx) =
        (truncatedSignature N x s (dyadicInterpNode n u v idx.castSucc)).evalWord w := by
      rw [TruncatedTensor.evalWord_of_length_le _ (by omega)]
      refine TruncatedTensor.coeff_congr _ rfl fun r hr₁ hr₂ ↦ ?_
      change wIdx (Fin.castSucc ⟨r, hr₁⟩) = w[r]
      simp only [wIdx, Fin.val_castSucc]
      exact List.getElem_append_left hr₂
    have hlast : wIdx (Fin.last k.val) = i := by
      change (w ++ [i])[k.val]'(by simp [k]) = i
      simp [k]
    rw [hinit, hlast]
    simp [scalarMulCLM_apply]
  rcases le_or_gt s t with hst | hts
  · exact hsum hst hs ht
  · have htwo : (1 : ℝ) < 1 / 1 + 1 / 1 := by norm_num
    have hLY_var : HasFinitePVariationOn 1
        (fun r ↦ L.comp (sigFieldCLM (truncatedSignature N x s r))) (Icc a b) := by
      let CL := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι) (TruncatedTensor ℝ ι N) ℝ L
      have h_eq : (fun r ↦ L.comp (sigFieldCLM (truncatedSignature N x s r))) =
          fun r ↦ CL (sigFieldCLM (truncatedSignature N x s r)) := rfl
      rw [h_eq]
      exact CL.hasFinitePVariationOn_comp (zero_le_one : (0 : ℝ) ≤ 1)
        (hasFinitePVariationOn_sigFieldCLM_comp hS_var)
    have hLY_cont : ContinuousOn
        (fun r ↦ L.comp (sigFieldCLM (truncatedSignature N x s r))) (Icc a b) := by
      let CL := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι) (TruncatedTensor ℝ ι N) ℝ L
      have h_eq : (fun r ↦ L.comp (sigFieldCLM (truncatedSignature N x s r))) =
          fun r ↦ CL (sigFieldCLM (truncatedSignature N x s r)) := rfl
      rw [h_eq]
      exact ContinuousLinearMap.continuous CL |>.comp_continuousOn
        (sigFieldCLM.continuous.comp_continuousOn hS_cont)
    rw [youngIntegral_swap_of_pVar zero_lt_one zero_lt_one htwo hLY_cont hLY_var
        hx_cont hx_var ht hs,
      hsum hts.le ht hs]
    rw [youngIntegral_swap_of_pVar zero_lt_one zero_lt_one htwo
        (continuousOn_scalarMulCLM hFw_cont) (hasFinitePVariationOn_scalarMulCLM hFw_var)
        hxi_cont hxi_var hs ht, neg_neg]

private lemma hasShuffleRelations_truncatedSignature_of_le {ι : Type*} [Fintype ι] {N : ℕ}
    {x : ℝ → EuclideanSpace ℝ ι} {a b s t : ℝ} (hx_cont : ContinuousOn x (Icc a b))
    (hx_bv : BoundedVariationOn x (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    (truncatedSignature N x s t).HasShuffleRelations := by
  rw [TruncatedTensor.hasShuffleRelations_iff_evalWord]
  refine ⟨by simp, fun u v huv ↦ ?_⟩
  have hx_var : HasFinitePVariationOn 1 x (Icc a b) :=
    (hasFinitePVariationOn_one_iff x (Icc a b)).mpr hx_bv
  have hS_cont := continuousOn_truncatedSignature (N := N) hx_cont hx_bv hs
  have hS_var := hasFinitePVariationOn_one_truncatedSignature (N := N) hx_cont hx_bv hs
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  suffices h : ∀ (n : ℕ) (u v : List ι), u.length + v.length = n → n ≤ N →
      ∀ r ∈ Icc s t,
        (truncatedSignature N x s r).evalWord u * (truncatedSignature N x s r).evalWord v =
          List.shufSum (truncatedSignature N x s r).evalWord u v from
    h (u.length + v.length) u v rfl huv t (right_mem_Icc.mpr hst)
  intro n
  induction n with
  | zero =>
    intro u v hlen _ r _
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu hv; simp
  | succ n ih =>
    intro u v hlen hnN r hr
    rcases List.eq_nil_or_concat u with rfl | ⟨u', a₁, rfl⟩
    · simp
    · rcases List.eq_nil_or_concat v with rfl | ⟨v', b₁, rfl⟩
      · simp
      · rw [List.concat_eq_append] at hlen ⊢
        rw [List.concat_eq_append] at hlen ⊢
        have ha_len : (u' ++ [a₁]).length ≤ N := by
          simp only [List.length_append, List.length_singleton] at hlen ⊢
          omega
        have hb_len : (v' ++ [b₁]).length ≤ N := by
          simp only [List.length_append, List.length_singleton] at hlen ⊢
          omega
        let Fu : ℝ → ℝ := fun τ ↦ (truncatedSignature N x s τ).evalWord (u' ++ [a₁])
        let Fv : ℝ → ℝ := fun τ ↦ (truncatedSignature N x s τ).evalWord (v' ++ [b₁])
        let fu : ℝ → ℝ := fun τ ↦ (truncatedSignature N x s τ).evalWord u'
        let fv : ℝ → ℝ := fun τ ↦ (truncatedSignature N x s τ).evalWord v'
        have h_eval_bv : ∀ (w : List ι) (hw : w.length ≤ N),
            BoundedVariationOn (fun τ ↦ (truncatedSignature N x s τ).evalWord w) (Icc s r) :=
          fun w hw ↦ by
            let Lw : TruncatedTensor ℝ ι N →L[ℝ] ℝ :=
              coeffCLM ⟨w.length, Nat.lt_succ_of_le hw⟩ (fun idx ↦ w[idx.val])
            have heq : (fun τ ↦ (truncatedSignature N x s τ).evalWord w) =
                fun τ ↦ Lw (truncatedSignature N x s τ) := funext fun τ ↦ by
              rw [TruncatedTensor.evalWord_of_length_le _ hw]; rfl
            rw [heq, ← hasFinitePVariationOn_one_iff]
            exact Lw.hasFinitePVariationOn_comp (zero_le_one : (0 : ℝ) ≤ 1)
              (hS_var.mono (Icc_subset_Icc hs.1 (hr.2.trans ht.2)))
        have h_cont : ∀ w : List ι,
            ContinuousOn (fun τ ↦ (truncatedSignature N x s τ).evalWord w) (Icc s r) := fun w ↦
          (TruncatedTensor.continuous_evalWord w).comp_continuousOn
            (hS_cont.mono (Icc_subset_Icc hs.1 (hr.2.trans ht.2)))
        have hxa_cont : ContinuousOn (fun τ ↦ x τ a₁) (Icc s r) :=
          (coordCLM a₁).continuous.comp_continuousOn
            (hx_cont.mono (Icc_subset_Icc hs.1 (hr.2.trans ht.2)))
        have hxa_bv : BoundedVariationOn (fun τ ↦ x τ a₁) (Icc s r) := by
          rw [← hasFinitePVariationOn_one_iff]
          exact (coordCLM a₁).hasFinitePVariationOn_comp (zero_le_one : (0 : ℝ) ≤ 1)
            (hx_var.mono (Icc_subset_Icc hs.1 (hr.2.trans ht.2)))
        have hxb_cont : ContinuousOn (fun τ ↦ x τ b₁) (Icc s r) :=
          (coordCLM b₁).continuous.comp_continuousOn
            (hx_cont.mono (Icc_subset_Icc hs.1 (hr.2.trans ht.2)))
        have hxb_bv : BoundedVariationOn (fun τ ↦ x τ b₁) (Icc s r) := by
          rw [← hasFinitePVariationOn_one_iff]
          exact (coordCLM b₁).hasFinitePVariationOn_comp (zero_le_one : (0 : ℝ) ≤ 1)
            (hx_var.mono (Icc_subset_Icc hs.1 (hr.2.trans ht.2)))
        have hFu_s : Fu s = 0 := by
          simp [Fu, truncatedSignature_self, TruncatedTensor.evalWord_one_of_ne_nil]
        have hFv_s : Fv s = 0 := by
          simp [Fv, truncatedSignature_self, TruncatedTensor.evalWord_one_of_ne_nil]
        have hibp := youngIntegral_mul_add_youngIntegral_mul hr.1
          (h_cont (u' ++ [a₁])) (h_eval_bv (u' ++ [a₁]) ha_len)
          (h_cont (v' ++ [b₁])) (h_eval_bv (v' ++ [b₁]) hb_len)
        change youngIntegral (fun τ ↦ scalarMulCLM (Fu τ)) Fv (s, r) +
            youngIntegral (fun τ ↦ scalarMulCLM (Fv τ)) Fu (s, r) =
          Fu r * Fv r - Fu s * Fv s at hibp
        rw [hFu_s, hFv_s, mul_zero, sub_zero] at hibp
        have hassoc1 := youngIntegral_comp_youngIntegral (F := Fv) hr.1
          (h_cont v') (h_eval_bv v' (by simp at hb_len; omega)) hxb_cont hxb_bv
          (h_cont (u' ++ [a₁])) (h_eval_bv (u' ++ [a₁]) ha_len) fun τ hτ ↦ by
            rw [hFv_s, zero_add]
            exact evalWord_truncatedSignature_append_singleton hx_cont hx_bv hs
              ⟨hs.1.trans hτ.1, hτ.2.trans (hr.2.trans ht.2)⟩ hb_len
        have hassoc2 := youngIntegral_comp_youngIntegral (F := Fu) hr.1
          (h_cont u') (h_eval_bv u' (by simp at ha_len; omega)) hxa_cont hxa_bv
          (h_cont (v' ++ [b₁])) (h_eval_bv (v' ++ [b₁]) hb_len) fun τ hτ ↦ by
            rw [hFu_s, zero_add]
            exact evalWord_truncatedSignature_append_singleton hx_cont hx_bv hs
              ⟨hs.1.trans hτ.1, hτ.2.trans (hr.2.trans ht.2)⟩ ha_len
        have hshuf_yi_gen : ∀ (L : List (List ι)) (c : ι), (∀ z ∈ L, z.length + 1 ≤ N) →
            youngIntegral (fun τ ↦ scalarMulCLM ((L.map (truncatedSignature N x s τ).evalWord).sum))
              (fun τ ↦ x τ c) (s, r) =
            (L.map fun z ↦ (truncatedSignature N x s r).evalWord (z ++ [c])).sum := by
          intro L c hL
          have hxc_cont : ContinuousOn (fun τ ↦ x τ c) (Icc a b) :=
            (coordCLM c).continuous.comp_continuousOn hx_cont
          have hxc_var : HasFinitePVariationOn 1 (fun τ ↦ x τ c) (Icc a b) :=
            (coordCLM c).hasFinitePVariationOn_comp (zero_le_one : (0 : ℝ) ≤ 1) hx_var
          induction L with
          | nil =>
            simp only [List.map_nil, List.sum_nil]
            have h0 : (fun _ : ℝ ↦ scalarMulCLM (0 : ℝ)) = (0 : ℝ → ℝ →L[ℝ] ℝ) := by
              ext; simp [scalarMulCLM]
            rw [h0, youngIntegral_zero_left]
          | cons z zs ihL =>
            simp only [List.map_cons, List.sum_cons]
            have hz_len : z.length + 1 ≤ N := hL z List.mem_cons_self
            have hzs_len : ∀ w ∈ zs, w.length + 1 ≤ N := fun w hw ↦ hL w (List.mem_cons_of_mem z hw)
            have hz_cont :
                ContinuousOn (fun τ ↦ scalarMulCLM ((truncatedSignature N x s τ).evalWord z))
                  (Icc a b) :=
              continuousOn_scalarMulCLM
                ((TruncatedTensor.continuous_evalWord z).comp_continuousOn hS_cont)
            have hz_var : HasFinitePVariationOn 1
                (fun τ ↦ scalarMulCLM ((truncatedSignature N x s τ).evalWord z)) (Icc a b) := by
              let Lz : TruncatedTensor ℝ ι N →L[ℝ] ℝ :=
                coeffCLM ⟨z.length, by omega⟩ (fun idx ↦ z[idx.val])
              have heq : (fun τ ↦ (truncatedSignature N x s τ).evalWord z) =
                  fun τ ↦ Lz (truncatedSignature N x s τ) := funext fun τ ↦ by
                rw [TruncatedTensor.evalWord_of_length_le _ (by omega)]; rfl
              exact hasFinitePVariationOn_scalarMulCLM
                (heq ▸ Lz.hasFinitePVariationOn_comp (zero_le_one : (0 : ℝ) ≤ 1) hS_var)
            have hzs_cont : ContinuousOn (fun τ ↦ scalarMulCLM
                ((zs.map (truncatedSignature N x s τ).evalWord).sum)) (Icc a b) := by
              refine continuousOn_scalarMulCLM ?_
              have hcont_sum : ∀ (M : List (List ι)),
                  Continuous (fun S : TruncatedTensor ℝ ι N ↦ (M.map S.evalWord).sum) := by
                intro M
                induction M with
                | nil => simp [continuous_const]
                | cons a' l' ihl =>
                  simp only [List.map_cons, List.sum_cons]
                  exact (TruncatedTensor.continuous_evalWord a').add ihl
              exact (hcont_sum zs).comp_continuousOn hS_cont
            have hzs_var : HasFinitePVariationOn 1 (fun τ ↦ scalarMulCLM
                ((zs.map (truncatedSignature N x s τ).evalWord).sum)) (Icc a b) := by
              refine hasFinitePVariationOn_scalarMulCLM ?_
              have hvar_sum : ∀ (M : List (List ι)), (∀ w ∈ M, w.length + 1 ≤ N) →
                  HasFinitePVariationOn 1
                    (fun τ ↦ (M.map (truncatedSignature N x s τ).evalWord).sum) (Icc a b) := by
                intro M hM
                induction M with
                | nil =>
                  simp only [List.map_nil, List.sum_nil]
                  exact hasFinitePVariationOn_const zero_lt_one (0 : ℝ) (Icc a b)
                | cons a' l' ihl =>
                  have ha'_len : a'.length + 1 ≤ N := hM a' List.mem_cons_self
                  let La' : TruncatedTensor ℝ ι N →L[ℝ] ℝ :=
                    coeffCLM ⟨a'.length, by omega⟩ (fun idx ↦ a'[idx.val])
                  have ha'_var : HasFinitePVariationOn 1
                      (fun τ ↦ (truncatedSignature N x s τ).evalWord a') (Icc a b) :=
                    (La'.hasFinitePVariationOn_comp (zero_le_one : (0 : ℝ) ≤ 1) hS_var).congr
                      fun τ _ ↦ by
                        change La' (truncatedSignature N x s τ) = _
                        rw [coeffCLM_apply, TruncatedTensor.evalWord_of_length_le _ (by omega)]
                  have hl'_var := ihl fun w hw ↦ hM w (List.mem_cons_of_mem a' hw)
                  simp only [List.map_cons, List.sum_cons]
                  exact ha'_var.add hl'_var le_rfl
              exact hvar_sum zs hzs_len
            have hadd_f : (fun τ ↦ scalarMulCLM ((truncatedSignature N x s τ).evalWord z +
                (zs.map (truncatedSignature N x s τ).evalWord).sum)) =
                (fun τ ↦ scalarMulCLM ((truncatedSignature N x s τ).evalWord z)) +
                (fun τ ↦ scalarMulCLM ((zs.map (truncatedSignature N x s τ).evalWord).sum)) := by
              ext τ; simp
            rw [hadd_f, youngIntegral_add_left_of_pVar zero_lt_one zero_lt_one
                (by norm_num : (1 : ℝ) < 1 / 1 + 1 / 1) hz_cont hz_var hzs_cont hzs_var
                hxc_cont hxc_var hs (hsub hr),
              ihL hzs_len,
              ← evalWord_truncatedSignature_append_singleton hx_cont hx_bv hs (hsub hr)
                (by simpa using hz_len)]
        have hshuf_yi1 :
            youngIntegral (fun τ ↦ scalarMulCLM (Fu τ * fv τ)) (fun τ ↦ x τ b₁) (s, r) =
              List.shufSum (fun z ↦ (truncatedSignature N x s r).evalWord (z ++ [b₁]))
                (u' ++ [a₁]) v' := by
          refine (youngIntegral_congr_uIcc (X₁ := fun τ ↦ x τ b₁) (X₂ := fun τ ↦ x τ b₁)
            (s := s) (t := r) (fun τ hτ _ ↦ ?_) fun _ _ ↦ rfl).trans (hshuf_yi_gen _ b₁ ?_)
          · rw [uIcc_of_le hr.1] at hτ
            rw [scalarMulCLM_apply, scalarMulCLM_apply,
              ih (u' ++ [a₁]) v' (by simp at hlen ⊢; omega) (by omega) τ ⟨hτ.1, hτ.2.trans hr.2⟩,
              List.shufSum_def]
          · intro z hz
            have := List.length_mem_shuffleWords hz
            simp only [List.length_append, List.length_singleton] at this hlen ⊢
            omega
        have hshuf_yi2 :
            youngIntegral (fun τ ↦ scalarMulCLM (Fv τ * fu τ)) (fun τ ↦ x τ a₁) (s, r) =
              List.shufSum (fun z ↦ (truncatedSignature N x s r).evalWord (z ++ [a₁]))
                u' (v' ++ [b₁]) := by
          refine (youngIntegral_congr_uIcc (X₁ := fun τ ↦ x τ a₁) (X₂ := fun τ ↦ x τ a₁)
            (s := s) (t := r) (fun τ hτ _ ↦ ?_) fun _ _ ↦ rfl).trans (hshuf_yi_gen _ a₁ ?_)
          · rw [uIcc_of_le hr.1] at hτ
            rw [scalarMulCLM_apply, scalarMulCLM_apply,
              ih (v' ++ [b₁]) u' (by simp at hlen ⊢; omega) (by omega) τ ⟨hτ.1, hτ.2.trans hr.2⟩,
              List.shufSum_comm, List.shufSum_def]
          · intro z hz
            have := List.length_mem_shuffleWords hz
            simp only [List.length_append, List.length_singleton] at this hlen ⊢
            omega
        rw [List.shufSum_append_singleton, ← hshuf_yi1, ← hshuf_yi2, ← hassoc1, ← hassoc2]
        exact hibp.symm.trans (add_comm _ _)

/-- **Ree's shuffle identity for truncated signatures.** For any continuous bounded-variation path
$x$ on $[a, b]$ and all $s, t \in [a, b]$, `truncatedSignature N x s t` satisfies Ree's shuffle
relations `TruncatedTensor.HasShuffleRelations`. -/
theorem hasShuffleRelations_truncatedSignature {ι : Type*} [Fintype ι] {N : ℕ}
    {x : ℝ → EuclideanSpace ℝ ι} {a b s t : ℝ} (hx_cont : ContinuousOn x (Icc a b))
    (hx_bv : BoundedVariationOn x (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (truncatedSignature N x s t).HasShuffleRelations := by
  rcases le_or_gt s t with hst | hts
  · exact hasShuffleRelations_truncatedSignature_of_le hx_cont hx_bv hs ht hst
  · have hmul : truncatedSignature N x s t * truncatedSignature N x t s = 1 := by
      rw [truncatedSignature_mul_truncatedSignature hx_cont hx_bv hs ht hs,
        truncatedSignature_self]
    have hts_shuf : (truncatedSignature N x t s).HasShuffleRelations :=
      hasShuffleRelations_truncatedSignature_of_le hx_cont hx_bv ht hs hts.le
    have hinv := hts_shuf.isAntipodeInvertible
    have heq : truncatedSignature N x s t = (truncatedSignature N x t s).antipode := by
      calc truncatedSignature N x s t
          = truncatedSignature N x s t *
              (truncatedSignature N x t s * (truncatedSignature N x t s).antipode) := by
            rw [hinv.2.1, mul_one]
        _ = (truncatedSignature N x s t * truncatedSignature N x t s) *
              (truncatedSignature N x t s).antipode := (mul_assoc _ _ _).symm
        _ = (truncatedSignature N x t s).antipode := by rw [hmul, one_mul]
    rw [heq]
    exact hts_shuf.antipode

/-- Group-like unit membership of `truncatedSignature N x s t` in
`TruncatedTensor.shuffleUnitsSubgroup ℝ ι N`. -/
theorem truncatedSignature_mem_shuffleUnitsSubgroup {ι : Type*} [Fintype ι] {N : ℕ}
    {x : ℝ → EuclideanSpace ℝ ι} {a b s t : ℝ} (hx_cont : ContinuousOn x (Icc a b))
    (hx_bv : BoundedVariationOn x (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (hasShuffleRelations_truncatedSignature hx_cont hx_bv hs ht).isAntipodeInvertible.toUnits ∈
      TruncatedTensor.shuffleUnitsSubgroup ℝ ι N :=
  hasShuffleRelations_truncatedSignature hx_cont hx_bv hs ht

/-- Logarithm Lie-algebra membership: `IsNilpotent.log (truncatedSignature N x s t)` belongs to
the step-$N$ free nilpotent Lie algebra `TruncatedTensor.freeNilpotentLie ℝ ι N`. -/
theorem log_truncatedSignature_mem_freeNilpotentLie {ι : Type*} [Fintype ι] {N : ℕ}
    {x : ℝ → EuclideanSpace ℝ ι} {a b s t : ℝ} (hx_cont : ContinuousOn x (Icc a b))
    (hx_bv : BoundedVariationOn x (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    IsNilpotent.log (truncatedSignature N x s t) ∈ TruncatedTensor.freeNilpotentLie ℝ ι N :=
  (TruncatedTensor.log_mem_freeNilpotentLie_iff_hasShuffleRelations
    (levelZero_truncatedSignature N x s t)).mpr
    (hasShuffleRelations_truncatedSignature hx_cont hx_bv hs ht)

end YoungIBPAndShuffle

/-! ### 3. Sobolev $H^1$ ODE bridge, linear path exponential, and Lévy-area witness -/

section SobolevAndLinear

/-- **Bochner-Young integral bridge along Sobolev $H^1$ paths.** If $x \in H^1([s_0, t_0], E)$
with derivative $a \in L^2([s_0, t_0], E)$, and $Y : \mathbb{R} \to E \to_L F$ is continuous of
bounded variation on $[s_0, t_0]$, then for all $s, t \in [s_0, t_0]$,
$\int_s^t Y(r)\,\mathrm{d}x_r = \int_s^t Y(r)(a(r))\,\mathrm{d}r$. -/
theorem youngIntegral_eq_intervalIntegral_of_isSobolevH1On {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {x a : ℝ → E} {s₀ t₀ s t : ℝ} (hx : IsSobolevH1On x a s₀ t₀)
    {Y : ℝ → E →L[ℝ] F} (hY_cont : ContinuousOn Y (Icc s₀ t₀))
    (hY_bv : BoundedVariationOn Y (Icc s₀ t₀)) (hs : s ∈ Icc s₀ t₀) (ht : t ∈ Icc s₀ t₀) :
    youngIntegral Y x (s, t) = ∫ r in s..t, Y r (a r) := by
  have ha_int : IntegrableOn a (Icc s₀ t₀) volume := hx.integrableOn
  have hY_var : HasFinitePVariationOn 1 Y (Icc s₀ t₀) :=
    (hasFinitePVariationOn_one_iff Y (Icc s₀ t₀)).mpr hY_bv
  have hx_var : HasFinitePVariationOn 1 x (Icc s₀ t₀) := hx.hasFinitePVariationOn_one
  have htwo : (1 : ℝ) < 1 / 1 + 1 / 1 := by norm_num
  have hle : ∀ ⦃u v : ℝ⦄, u ∈ Icc s₀ t₀ → v ∈ Icc s₀ t₀ → u ≤ v →
      youngIntegral Y x (u, v) = ∫ r in u..v, Y r (a r) := fun u v hu hv huv ↦ by
    have ha_uv : IntervalIntegrable a volume u v :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
        (ha_int.mono_set (Icc_subset_Icc hu.1 hv.2))
    have hYa_uv : IntervalIntegrable (fun r ↦ Y r (a r)) volume u v := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hY_cont
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
      refine ((ha_int.mono_set (Icc_subset_Icc hu.1 hv.2)).norm.const_mul (max M 0)).mono' ?_ ?_
      · exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E)
            (F := F)).continuous.comp_aestronglyMeasurable
          (((hY_cont.mono (Icc_subset_Icc hu.1 hv.2)).aestronglyMeasurable
            measurableSet_Icc).prodMk
            (ha_int.mono_set (Icc_subset_Icc hu.1 hv.2)).aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        exact ((Y r).le_opNorm (a r)).trans (mul_le_mul_of_nonneg_right
          ((hM r (Icc_subset_Icc hu.1 hv.2 hr)).trans (le_max_left M 0)) (norm_nonneg _))
    have hlim := tendsto_dyadicGermSum_sewingMap
      (isControlOn_youngVarControl zero_lt_one zero_lt_one hY_var hx_var)
      (continuousOn_youngVarControl zero_lt_one zero_lt_one hY_cont hY_var hx.continuousOn hx_var)
      htwo zero_le_one (norm_germCoboundary_youngGerm_le_pVar zero_lt_one zero_lt_one hY_var hx_var)
      hu hv huv
    let err : ℕ → F := fun n ↦
      dyadicGermSum n (youngGerm Y x) (u, v) - ∫ r in u..v, Y r (a r)
    have herr0 : Tendsto err atTop (𝓝 0) := by
      have huc : UniformContinuousOn Y (Icc u v) :=
        isCompact_Icc.uniformContinuousOn_of_continuous (hY_cont.mono (Icc_subset_Icc hu.1 hv.2))
      rw [Metric.tendsto_atTop]
      intro ε hε
      let V := (∫ r in u..v, ‖a r‖) + 1
      have hV : 0 < V := by
        have hint : 0 ≤ ∫ r in u..v, ‖a r‖ :=
          intervalIntegral.integral_nonneg huv fun _ _ ↦ norm_nonneg _
        linarith
      obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / V) (div_pos hε hV)
      obtain ⟨N₀, hN₀⟩ := exists_dyadic_step_lt (s := u) (t := v) hδ
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hstep : (v - u) / (2 : ℝ) ^ n < δ := hN₀ n hn
      have hsplit_int : ∫ r in u..v, Y r (a r) = ∑ i : Fin (2 ^ n),
          ∫ r in (dyadicInterpNode n u v i.castSucc)..(dyadicInterpNode n u v i.succ),
            Y r (a r) := by
        have hsum := intervalIntegral.sum_integral_adjacent_intervals
          (a := fun k ↦ dyadicInterpNode n u v ⟨min k (2 ^ n),
            Nat.lt_succ_of_le (min_le_right k (2 ^ n))⟩) (n := 2 ^ n) fun k _ ↦
          hYa_uv.mono_set (uIcc_subset_uIcc
            (by rw [uIcc_of_le huv]; exact dyadicInterpNode_mem_Icc n huv _)
            (by rw [uIcc_of_le huv]; exact dyadicInterpNode_mem_Icc n huv _))
        have h0 : dyadicInterpNode n u v ⟨min 0 (2 ^ n),
            Nat.lt_succ_of_le (min_le_right 0 (2 ^ n))⟩ = u := by
          simp
        have hl : dyadicInterpNode n u v ⟨min (2 ^ n) (2 ^ n),
            Nat.lt_succ_of_le (min_le_right (2 ^ n) (2 ^ n))⟩ = v := by
          simp only [min_self]
          exact dyadicInterpNode_last n u v
        rw [h0, hl, ← Fin.sum_univ_eq_sum_range] at hsum
        refine hsum.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        have hi0 : min i.val (2 ^ n) = i.val := Nat.min_eq_left i.isLt.le
        have hi1 : min (i.val + 1) (2 ^ n) = i.val + 1 := Nat.min_eq_left i.isLt
        simp only [hi0, hi1]; rfl
      have hterm_eq : ∀ i : Fin (2 ^ n),
          Y (dyadicInterpNode n u v i.castSucc)
              (x (dyadicInterpNode n u v i.succ) - x (dyadicInterpNode n u v i.castSucc)) -
            ∫ r in (dyadicInterpNode n u v i.castSucc)..(dyadicInterpNode n u v i.succ),
              Y r (a r) =
            ∫ r in (dyadicInterpNode n u v i.castSucc)..(dyadicInterpNode n u v i.succ),
              (Y (dyadicInterpNode n u v i.castSucc) - Y r) (a r) := fun i ↦ by
        have h1 := dyadicInterpNode_mem_Icc n huv i.castSucc
        have h2 := dyadicInterpNode_mem_Icc n huv i.succ
        have ha_sub : IntervalIntegrable a volume
            (dyadicInterpNode n u v i.castSucc) (dyadicInterpNode n u v i.succ) :=
          ha_uv.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le huv]) (by rwa [uIcc_of_le huv]))
        have hYa_sub : IntervalIntegrable (fun r ↦ Y r (a r)) volume
            (dyadicInterpNode n u v i.castSucc) (dyadicInterpNode n u v i.succ) :=
          hYa_uv.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le huv]) (by rwa [uIcc_of_le huv]))
        have hY0a_sub : IntervalIntegrable (fun r ↦ Y (dyadicInterpNode n u v i.castSucc) (a r))
            volume (dyadicInterpNode n u v i.castSucc) (dyadicInterpNode n u v i.succ) := by
          rw [intervalIntegrable_iff] at ha_sub ⊢
          exact (Y (dyadicInterpNode n u v i.castSucc)).integrable_comp ha_sub
        have hx_inc : x (dyadicInterpNode n u v i.succ) - x (dyadicInterpNode n u v i.castSucc) =
            ∫ r in (dyadicInterpNode n u v i.castSucc)..(dyadicInterpNode n u v i.succ), a r := by
          have h1' : dyadicInterpNode n u v i.castSucc ∈ Icc s₀ t₀ := Icc_subset_Icc hu.1 hv.2 h1
          have h2' : dyadicInterpNode n u v i.succ ∈ Icc s₀ t₀ := Icc_subset_Icc hu.1 hv.2 h2
          have ha_s0_2 : IntervalIntegrable a volume s₀ (dyadicInterpNode n u v i.succ) :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le h2'.1).mpr
              (ha_int.mono_set (Icc_subset_Icc le_rfl h2'.2))
          have ha_s0_1 : IntervalIntegrable a volume s₀ (dyadicInterpNode n u v i.castSucc) :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le h1'.1).mpr
              (ha_int.mono_set (Icc_subset_Icc le_rfl h1'.2))
          rw [hx.eq_add_intervalIntegral _ h2', hx.eq_add_intervalIntegral _ h1',
            add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left ha_s0_2 ha_s0_1]
        rw [hx_inc, ← ContinuousLinearMap.intervalIntegral_comp_comm _ ha_sub,
          ← intervalIntegral.integral_sub hY0a_sub hYa_sub]
        exact intervalIntegral.integral_congr fun r _ ↦ by simp
      have hterm_le : ∀ i : Fin (2 ^ n),
          ‖∫ r in (dyadicInterpNode n u v i.castSucc)..(dyadicInterpNode n u v i.succ),
              (Y (dyadicInterpNode n u v i.castSucc) - Y r) (a r)‖ ≤
            (ε / V) * ∫ r in (dyadicInterpNode n u v i.castSucc)..(dyadicInterpNode n u v i.succ),
              ‖a r‖ := fun i ↦ by
        have h1 := dyadicInterpNode_mem_Icc n huv i.castSucc
        have h2 := dyadicInterpNode_mem_Icc n huv i.succ
        have h12 : dyadicInterpNode n u v i.castSucc ≤ dyadicInterpNode n u v i.succ :=
          monotone_dyadicInterpNode n huv (Fin.castSucc_le_succ i)
        have ha_sub : IntervalIntegrable a volume
            (dyadicInterpNode n u v i.castSucc) (dyadicInterpNode n u v i.succ) :=
          ha_uv.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le huv]) (by rwa [uIcc_of_le huv]))
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.norm_integral_le_of_norm_le h12 ?_ (ha_sub.norm.const_mul _)
        refine Filter.Eventually.of_forall fun r hr ↦ ?_
        have hr_uv : r ∈ Icc u v := ⟨h1.1.trans hr.1.le, hr.2.trans h2.2⟩
        have hd : dist (dyadicInterpNode n u v i.castSucc) r < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.1.le)]
          have hsub' : r - dyadicInterpNode n u v i.castSucc ≤
              dyadicInterpNode n u v i.succ - dyadicInterpNode n u v i.castSucc :=
            sub_le_sub_right hr.2 _
          rw [dyadicInterpNode_succ_sub_castSucc] at hsub'
          exact hsub'.trans_lt hstep
        have hY_le : ‖Y (dyadicInterpNode n u v i.castSucc) - Y r‖ ≤ ε / V := by
          rw [← dist_eq_norm]
          exact (hdist _ h1 _ hr_uv hd).le
        exact ((Y _ - Y r).le_opNorm (a r)).trans (mul_le_mul_of_nonneg_right hY_le (norm_nonneg _))
      have herr_eq : err n = ∑ i : Fin (2 ^ n),
          ∫ r in (dyadicInterpNode n u v i.castSucc)..(dyadicInterpNode n u v i.succ),
            (Y (dyadicInterpNode n u v i.castSucc) - Y r) (a r) := by
        change dyadicGermSum n (youngGerm Y x) (u, v) - ∫ r in u..v, Y r (a r) = _
        rw [dyadicGermSum_apply, partitionGermSum_def, hsplit_int, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [youngGerm_apply, hterm_eq i]
      have hsum_norm : ∑ i : Fin (2 ^ n),
          ∫ r in (dyadicInterpNode n u v i.castSucc)..(dyadicInterpNode n u v i.succ), ‖a r‖ =
          ∫ r in u..v, ‖a r‖ := by
        have hsum := intervalIntegral.sum_integral_adjacent_intervals
          (a := fun k ↦ dyadicInterpNode n u v ⟨min k (2 ^ n),
            Nat.lt_succ_of_le (min_le_right k (2 ^ n))⟩) (n := 2 ^ n) (f := fun r ↦ ‖a r‖)
          fun k _ ↦ ha_uv.norm.mono_set (uIcc_subset_uIcc
            (by rw [uIcc_of_le huv]; exact dyadicInterpNode_mem_Icc n huv _)
            (by rw [uIcc_of_le huv]; exact dyadicInterpNode_mem_Icc n huv _))
        have h0 : dyadicInterpNode n u v ⟨min 0 (2 ^ n),
            Nat.lt_succ_of_le (min_le_right 0 (2 ^ n))⟩ = u := by
          simp
        have hl : dyadicInterpNode n u v ⟨min (2 ^ n) (2 ^ n),
            Nat.lt_succ_of_le (min_le_right (2 ^ n) (2 ^ n))⟩ = v := by
          simp only [min_self]
          exact dyadicInterpNode_last n u v
        rw [h0, hl, ← Fin.sum_univ_eq_sum_range] at hsum
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
        have hi0 : min i.val (2 ^ n) = i.val := Nat.min_eq_left i.isLt.le
        have hi1 : min (i.val + 1) (2 ^ n) = i.val + 1 := Nat.min_eq_left i.isLt
        simp only [hi0, hi1]; rfl
      rw [dist_zero_right, herr_eq]
      calc ‖∑ i : Fin (2 ^ n), _‖
          ≤ ∑ i : Fin (2 ^ n), ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin (2 ^ n), (ε / V) *
              ∫ r in (dyadicInterpNode n u v i.castSucc)..(dyadicInterpNode n u v i.succ),
                ‖a r‖ := Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = (ε / V) * ∫ r in u..v, ‖a r‖ := by rw [← Finset.mul_sum, hsum_norm]
        _ < (ε / V) * V := mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
        _ = ε := div_mul_cancel₀ ε hV.ne'
    have hlim_const : Tendsto (fun n ↦ dyadicGermSum n (youngGerm Y x) (u, v)) atTop
        (𝓝 (∫ r in u..v, Y r (a r))) := by
      have h1 := herr0.add_const (∫ r in u..v, Y r (a r))
      simpa only [err, sub_add_cancel, zero_add] using h1
    rw [← youngIntegral_apply] at hlim
    exact tendsto_nhds_unique hlim hlim_const
  rcases le_or_gt s t with hst | hts
  · exact hle hs ht hst
  · rw [youngIntegral_swap_of_pVar zero_lt_one zero_lt_one htwo hY_cont hY_var hx.continuousOn
      hx_var ht hs, hle ht hs hts.le, intervalIntegral.integral_symm, neg_neg]

/-- **$H^1$ signature differential-integral equation.** If $x \in H^1([s_0, t_0], E)$ with
derivative $a \in L^2([s_0, t_0], E)$, then for all $t \in [s_0, t_0]$,
$S_N(x)_{s_0, t} = 1 + \int_{s_0}^t S_N(x)_{s_0, r} \otimes \iota_1(a(r))\,\mathrm{d}r$. -/
theorem truncatedSignature_eq_one_add_intervalIntegral_of_isSobolevH1On {ι : Type*} [Fintype ι]
    {N : ℕ} {x a : ℝ → EuclideanSpace ℝ ι} {s₀ t₀ t : ℝ} (hx : IsSobolevH1On x a s₀ t₀)
    (ht : t ∈ Icc s₀ t₀) :
    truncatedSignature N x s₀ t =
      1 + ∫ r in s₀..t,
        truncatedSignature N x s₀ r * TruncatedTensor.inclEuclideanCLM ι N (a r) := by
  have hs₀ : s₀ ∈ Icc s₀ t₀ := left_mem_Icc.mpr hx.le
  have hS_cont := continuousOn_truncatedSignature (N := N) hx.continuousOn hx.boundedVariationOn hs₀
  have hS_var := hasFinitePVariationOn_one_truncatedSignature (N := N) hx.continuousOn
    hx.boundedVariationOn hs₀
  have hY_cont : ContinuousOn (fun r ↦ sigFieldCLM (truncatedSignature N x s₀ r)) (Icc s₀ t₀) :=
    sigFieldCLM.continuous.comp_continuousOn hS_cont
  have hY_bv : BoundedVariationOn (fun r ↦ sigFieldCLM (truncatedSignature N x s₀ r)) (Icc s₀ t₀) :=
    (hasFinitePVariationOn_one_iff _ _).mp (hasFinitePVariationOn_sigFieldCLM_comp hS_var)
  rw [truncatedSignature_eq_one_add_youngIntegral hx.continuousOn hx.boundedVariationOn hs₀ ht,
    youngIntegral_eq_intervalIntegral_of_isSobolevH1On hx hY_cont hY_bv hs₀ ht]
  rfl

/-- **Exact exponential evaluation along linear paths.** For every vector
$v \in \mathrm{EuclideanSpace}\ \mathbb{R}\ \iota$ and all $s, t \in \mathbb{R}$, the linear path
$r \mapsto r \bullet v$ has truncated signature
$S_N(r \mapsto r \bullet v)_{s, t} = \exp\bigl((t - s) \bullet \iota_1(v)\bigr)$. -/
theorem truncatedSignature_linear {ι : Type*} [Fintype ι] {N : ℕ} (v : EuclideanSpace ℝ ι)
    (s t : ℝ) :
    truncatedSignature N (fun r : ℝ ↦ r • v) s t =
      IsNilpotent.exp ((t - s) • TruncatedTensor.inclEuclideanCLM ι N v) := by
  let a := min s t
  let b := max s t
  have hs : s ∈ Icc a b := ⟨min_le_left s t, le_max_left s t⟩
  have ht : t ∈ Icc a b := ⟨min_le_right s t, le_max_right s t⟩
  have hx_cont : ContinuousOn (fun r : ℝ ↦ r • v) (Icc a b) :=
    (continuous_id.smul continuous_const).continuousOn
  have hx_lip : LipschitzWith ‖v‖₊ (fun r : ℝ ↦ r • v) :=
    LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, coe_nnNorm, Real.dist_eq, mul_comm]
  have hx_bv : BoundedVariationOn (fun r : ℝ ↦ r • v) (Icc a b) :=
    (hx_lip.lipschitzOnWith.absolutelyContinuousOnInterval).boundedVariationOn.mono
      (by rw [uIcc_of_le (min_le_max : a ≤ b)])
  let X : TruncatedTensor ℝ ι N := TruncatedTensor.inclEuclideanCLM ι N v
  have hX_aug : X ∈ TruncatedTensor.augIdeal ℝ ι N :=
    TruncatedTensor.inclLinearMap_mem_augIdeal (⇑v)
  let ξ : ℝ → TruncatedTensor ℝ ι N := fun r ↦ IsNilpotent.exp ((r - s) • X)
  have hξ_poly : ξ = fun r ↦ ∑ j ∈ Finset.range (N + 1),
      ((j.factorial : ℝ)⁻¹ * (r - s) ^ j) • X ^ j := by
    ext r j w
    have hrX : (r - s) • X ∈ TruncatedTensor.augIdeal ℝ ι N :=
      TruncatedTensor.smul_mem_truncTailIdeal (r - s) hX_aug
    have heq := TruncatedTensor.expPoly_eq_exp_of_mem_augIdeal hrX
    have hpoly : TruncatedTensor.expPoly ((r - s) • X) =
        ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℝ)⁻¹ * (r - s) ^ k) • X ^ k := by
      rw [TruncatedTensor.expPoly_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_pow, smul_smul]
    change (IsNilpotent.exp ((r - s) • X)).coeff j w = _
    rw [← heq, hpoly]
  have hξ_hasDeriv : ∀ r : ℝ, HasDerivAt ξ (ξ r * X) r := fun r ↦ by
    have hsum : HasDerivAt (fun τ : ℝ ↦ ∑ j ∈ Finset.range (N + 1),
          ((j.factorial : ℝ)⁻¹ * (τ - s) ^ j) • X ^ j)
        (∑ j ∈ Finset.range N, ((j.factorial : ℝ)⁻¹ * (r - s) ^ j) • X ^ (j + 1)) r := by
      have hterm : ∀ j ∈ Finset.range (N + 1),
          HasDerivAt (fun τ : ℝ ↦ ((j.factorial : ℝ)⁻¹ * (τ - s) ^ j) • X ^ j)
            (if j = 0 then 0 else (((j - 1).factorial : ℝ)⁻¹ * (r - s) ^ (j - 1)) • X ^ j) r := by
        intro j _
        cases j with
        | zero =>
          simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, ↓reduceIte]
          exact hasDerivAt_const r _
        | succ j =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hd := ((hasDerivAt_id r).sub_const s).pow (j + 1)
          have hsc := hd.const_mul (((j + 1).factorial : ℝ)⁻¹)
          refine (hsc.smul_const (X ^ (j + 1))).congr_deriv ?_
          have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hf_eq : ((j + 1).factorial : ℝ) = (j + 1 : ℝ) * (j.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
          simp only [id_eq, mul_one, Nat.add_sub_cancel, hf_eq]
          congr 1
          field_simp [hj_ne]
          simp
      have hderiv := HasDerivAt.fun_sum hterm
      refine hderiv.congr_deriv ?_
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel, pow_succ]
    have hmul_eq : ξ r * X =
        ∑ j ∈ Finset.range (N + 1), ((j.factorial : ℝ)⁻¹ * (r - s) ^ j) • X ^ (j + 1) := by
      rw [hξ_poly, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mul_assoc, pow_succ]
    have hvanish : ((N.factorial : ℝ)⁻¹ * (r - s) ^ N) • X ^ (N + 1) = 0 := by
      rw [TruncatedTensor.pow_succ_eq_zero_of_mem_augIdeal hX_aug, smul_zero]
    rw [← hξ_poly] at hsum
    refine hsum.congr_deriv ?_
    rw [hmul_eq, Finset.sum_range_succ, hvanish, add_zero]
  have hξ_cont : ContinuousOn ξ (Icc a b) :=
    (continuous_iff_continuousAt.mpr fun r ↦ (hξ_hasDeriv r).continuousAt).continuousOn
  have hξ_ac : AbsolutelyContinuousOnInterval ξ a b := by
    have hcont_d : Continuous (fun r ↦ ξ r * X) :=
      (continuous_iff_continuousAt.mpr fun r ↦ (hξ_hasDeriv r).continuousAt).mul continuous_const
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d.continuousOn
    have hlip : LipschitzOnWith (Real.toNNReal (max C 0)) ξ (Icc a b) :=
      (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun r _ ↦ (hξ_hasDeriv r).hasDerivWithinAt)
        (fun r hr ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
          exact (hC r hr).trans (le_max_left C 0))
    have hlip' : LipschitzOnWith (Real.toNNReal (max C 0)) ξ (uIcc a b) := by
      have heq : uIcc a b = Icc a b := uIcc_of_le (min_le_max : a ≤ b)
      rwa [heq]
    exact hlip'.absolutelyContinuousOnInterval
  have hξ_bv : BoundedVariationOn ξ (Icc a b) := by
    have hb := hξ_ac.boundedVariationOn
    rwa [uIcc_of_le (min_le_max : a ≤ b)] at hb
  have h_sobolev : IsSobolevH1On (fun r : ℝ ↦ r • v) (fun _ ↦ v) a b := by
    refine ⟨min_le_max, hx_cont, memLp_const _, fun r _ ↦ ?_⟩
    rw [intervalIntegral.integral_const, sub_smul]
    abel
  have hξ_eq : ∀ r ∈ Icc a b,
      ξ r = 1 + youngIntegral (fun τ ↦ sigFieldCLM (ξ τ)) (fun τ ↦ τ • v) (s, r) := fun r hr ↦ by
    have hY_cont : ContinuousOn (fun τ ↦ sigFieldCLM (ξ τ)) (Icc a b) :=
      sigFieldCLM.continuous.comp_continuousOn hξ_cont
    have hY_bv : BoundedVariationOn (fun τ ↦ sigFieldCLM (ξ τ)) (Icc a b) :=
      (hasFinitePVariationOn_one_iff _ _).mp
        (hasFinitePVariationOn_sigFieldCLM_comp ((hasFinitePVariationOn_one_iff _ _).mpr hξ_bv))
    rw [youngIntegral_eq_intervalIntegral_of_isSobolevH1On h_sobolev hY_cont hY_bv hs hr]
    have hmul_cont : Continuous (fun τ : ℝ ↦ ξ τ * X) :=
      (continuous_iff_continuousAt.mpr fun τ ↦ (hξ_hasDeriv τ).continuousAt).mul continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := r)
      (fun τ _ ↦ hξ_hasDeriv τ) (hmul_cont.intervalIntegrable s r)
    have hcongr : (∫ τ in s..r, sigFieldCLM (ξ τ) v) = ∫ τ in s..r, ξ τ * X := rfl
    rw [hcongr, hftc]
    have hξs : ξ s = 1 := by simp [ξ]
    rw [hξs]
    abel
  have heq := eqOn_truncatedSignature_of_youngIntegral_eq hx_cont hx_bv hs hξ_cont hξ_bv hξ_eq ht
  simpa only [one_mul, ξ] using heq.symm

/-- **Concrete non-abelian step-2 Lévy-area witness.** For $v_0 = e_0, v_1 = e_1 \in \mathbb{R}^2$,
the concatenated linear path $(r \mapsto r e_0) \sqcup_1 (r \mapsto r e_1)$ on $[0, 2]$ has
antisymmetric level-2 Lévy area
$S_2(x)_{0, 2}^{(2)}(0, 1) - S_2(x)_{0, 2}^{(2)}(1, 0) = 1 \ne 0$. -/
theorem truncatedSignature_pathConcat_basis_levyArea :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let S := truncatedSignature 2 (pathConcat (fun r : ℝ ↦ r • e₀) (fun r : ℝ ↦ r • e₁) 1) 0 2
    S.coeff 2 ![0, 1] - S.coeff 2 ![1, 0] = 1 := by
  intro e₀ e₁ S
  have h01 : ContinuousOn (fun r : ℝ ↦ r • e₀) (Icc 0 1) :=
    (continuous_id.smul continuous_const).continuousOn
  have h11 : ContinuousOn (fun r : ℝ ↦ r • e₁) (Icc 0 1) :=
    (continuous_id.smul continuous_const).continuousOn
  have hbv0 : BoundedVariationOn (fun r : ℝ ↦ r • e₀) (Icc 0 1) :=
    (LipschitzWith.of_dist_le_mul (K := ‖e₀‖₊) fun r₁ r₂ ↦ by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, coe_nnNorm, Real.dist_eq,
        mul_comm]).lipschitzOnWith.absolutelyContinuousOnInterval.boundedVariationOn.mono
      (by rw [uIcc_of_le zero_le_one])
  have hbv1 : BoundedVariationOn (fun r : ℝ ↦ r • e₁) (Icc 0 1) :=
    (LipschitzWith.of_dist_le_mul (K := ‖e₁‖₊) fun r₁ r₂ ↦ by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, coe_nnNorm, Real.dist_eq,
        mul_comm]).lipschitzOnWith.absolutelyContinuousOnInterval.boundedVariationOn.mono
      (by rw [uIcc_of_le zero_le_one])
  have hS : S = TruncatedTensor.expPoly (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e₀) *
      TruncatedTensor.expPoly (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e₁) := by
    dsimp only [S]
    rw [show (2 : ℝ) = 1 + 1 by norm_num,
      truncatedSignature_pathConcat zero_le_one zero_le_one h01 hbv0 h11 hbv1,
      truncatedSignature_linear, truncatedSignature_linear, sub_zero, one_smul]
    have h0 : IsNilpotent.exp (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e₀) =
        TruncatedTensor.expPoly (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e₀) :=
      (TruncatedTensor.expPoly_eq_exp_of_mem_augIdeal
        (TruncatedTensor.inclLinearMap_mem_augIdeal _)).symm
    have h1 : IsNilpotent.exp (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e₁) =
        TruncatedTensor.expPoly (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e₁) :=
      (TruncatedTensor.expPoly_eq_exp_of_mem_augIdeal
        (TruncatedTensor.inclLinearMap_mem_augIdeal _)).symm
    simpa [one_smul] using congrArg₂ (· * ·) h0 h1
  rw [hS]
  have h_exp : ∀ (e : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) (w : Fin j.val → Fin 2),
      (TruncatedTensor.expPoly (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e)).coeff j w =
        ((j.val.factorial : ℝ)⁻¹) * ∏ r : Fin j.val, e (w r) := fun e j w ↦ by
    have heq := TruncatedTensor.expPoly_eq_exp_of_mem_augIdeal
      (TruncatedTensor.inclLinearMap_mem_augIdeal (k := 2) (⇑e))
    change (TruncatedTensor.expPoly (TruncatedTensor.inclLinearMap ℝ (Fin 2) 2 (⇑e))).coeff j w = _
    rw [heq, TruncatedTensor.coeff_exp_inclLinearMap]
    simp [Rat.smul_def]
  have h_coeff : ∀ w : Fin 2 → Fin 2,
      ((TruncatedTensor.expPoly (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e₀) *
          TruncatedTensor.expPoly (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e₁)).coeff
        ⟨2, by omega⟩ w) =
      (TruncatedTensor.expPoly (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e₀)).coeff 0
          (Fin.take 0 (by omega) w) *
        (TruncatedTensor.expPoly (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e₁)).coeff 2
          (Fin.subword 0 2 (by omega) w) +
      ((TruncatedTensor.expPoly (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e₀)).coeff 1
          (Fin.take 1 (by omega) w) *
        (TruncatedTensor.expPoly (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e₁)).coeff 1
          (Fin.subword 1 1 (by omega) w) +
       (TruncatedTensor.expPoly (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e₀)).coeff 2
          (Fin.take 2 (by omega) w) *
        (TruncatedTensor.expPoly (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e₁)).coeff 0
          (Fin.subword 2 0 (by omega) w)) := fun w ↦ by
    rw [TruncatedTensor.coeff_mul, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    rfl
  have hc01 : ((TruncatedTensor.expPoly (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e₀) *
      TruncatedTensor.expPoly (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e₁)).coeff 2 ![0, 1]) =
        1 := by
    refine (h_coeff ![0, 1]).trans ?_
    simp only [h_exp, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul,
      Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two, Fin.take_apply, Fin.subword_apply,
      e₀, e₁]
    norm_num
  have hc10 : ((TruncatedTensor.expPoly (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e₀) *
      TruncatedTensor.expPoly (TruncatedTensor.inclEuclideanCLM (Fin 2) 2 e₁)).coeff 2 ![1, 0]) =
        0 := by
    refine (h_coeff ![1, 0]).trans ?_
    simp only [h_exp, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul,
      Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two, Fin.take_apply, Fin.subword_apply,
      e₀, e₁]
    norm_num
  rw [hc01, hc10, sub_zero]

end SobolevAndLinear

end RoughPath
