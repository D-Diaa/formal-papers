module

public import PaperLib.Analysis.FractionalCalculus.AtanganaBaleanuRight
public import PaperLib.Analysis.BanachAlgebra.MittagLefflerStability
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Vector Atangana–Baleanu Volterra Equivalence and Nonlinear Stability

Develops the operator variation-of-constants equivalence for linear inhomogeneous Atangana–Baleanu
(AB) Volterra equations and nonlinear Lyapunov and local asymptotic stability around Hurwitz-stable
equilibria on finite-dimensional real normed spaces under standard Lean axioms:
1. **AB resolvent and generator**: $R = (I - \frac{1 - \alpha}{B} A)^{-1}$ commutes with $A$,
   satisfies $I + \frac{1 - \alpha}{B} R A = R$, and gives Hurwitz $M = \frac{\alpha}{B} R A$.
2. **Operator Volterra equivalence**: Neumann-series characterization on $[0, T]$ via $E_\alpha$
   and $E_{\alpha, \alpha}$.
3. **Nonlinear local asymptotic stability**: Banach contraction in $C_b(\mathbb{R}; E)$ yields
   global solutions, Lyapunov stability, tube uniqueness, and $\|x(t) - x^*\| \to 0$.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace ContinuousLinearMap
section ABResolventGenerator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Atangana–Baleanu resolvent $(1 - \frac{1 - \alpha}{B} A)^{-1}$ of Hurwitz-stable $A$. -/
noncomputable def IsHurwitzStable.abResolvent {A : E →L[ℝ] E} (hA : A.IsHurwitzStable)
    {α B : ℝ} (hα1 : α < 1) (hB : 0 < B) : E →L[ℝ] E :=
  ↑(hA.isUnit_one_sub_smul (div_nonneg (sub_pos.mpr hα1).le hB.le)).unit⁻¹

/-- Definitional unfolding of `ContinuousLinearMap.IsHurwitzStable.abResolvent`. -/
theorem IsHurwitzStable.abResolvent_def {A : E →L[ℝ] E} (hA : A.IsHurwitzStable) {α B : ℝ}
    (hα1 : α < 1) (hB : 0 < B) : hA.abResolvent hα1 hB =
      ↑(hA.isUnit_one_sub_smul (div_nonneg (sub_pos.mpr hα1).le hB.le)).unit⁻¹ := by rfl

/-- The transformed Atangana–Baleanu generator $\frac{\alpha}{B} R A$ of Hurwitz-stable $A$. -/
noncomputable def IsHurwitzStable.abGenerator {A : E →L[ℝ] E} (hA : A.IsHurwitzStable)
    {α B : ℝ} (hα1 : α < 1) (hB : 0 < B) : E →L[ℝ] E := (α / B) • (hA.abResolvent hα1 hB * A)

/-- Definitional unfolding of `ContinuousLinearMap.IsHurwitzStable.abGenerator`. -/
theorem IsHurwitzStable.abGenerator_def {A : E →L[ℝ] E} (hA : A.IsHurwitzStable) {α B : ℝ} (hα1 :
    α < 1) (hB : 0 < B) : hA.abGenerator hα1 hB = (α / B) • (hA.abResolvent hα1 hB * A) := by rfl

/-- Right-inverse identity $(1 - \frac{1 - \alpha}{B} A) R = 1$ for `abResolvent`. -/
@[simp] theorem IsHurwitzStable.one_sub_smul_mul_abResolvent {A : E →L[ℝ] E}
    (hA : A.IsHurwitzStable) {α B : ℝ} (hα1 : α < 1) (hB : 0 < B) :
    (1 - ((1 - α) / B) • A) * hA.abResolvent hα1 hB = 1 := by
  let hu := hA.isUnit_one_sub_smul (div_nonneg (sub_pos.mpr hα1).le hB.le)
  rw [← hu.unit_spec, abResolvent_def]; exact Units.mul_inv hu.unit

/-- Left-inverse identity $R (1 - \frac{1 - \alpha}{B} A) = 1$ for `abResolvent`. -/
@[simp] theorem IsHurwitzStable.abResolvent_mul_one_sub_smul {A : E →L[ℝ] E}
    (hA : A.IsHurwitzStable) {α B : ℝ} (hα1 : α < 1) (hB : 0 < B) :
    hA.abResolvent hα1 hB * (1 - ((1 - α) / B) • A) = 1 := by
  let hu := hA.isUnit_one_sub_smul (div_nonneg (sub_pos.mpr hα1).le hB.le)
  rw [← hu.unit_spec, abResolvent_def]; exact Units.inv_mul hu.unit

/-- Every Hurwitz-stable operator commutes with its Atangana–Baleanu resolvent. -/
theorem IsHurwitzStable.commute_abResolvent {A : E →L[ℝ] E} (hA : A.IsHurwitzStable)
    {α B : ℝ} (hα1 : α < 1) (hB : 0 < B) : Commute A (hA.abResolvent hα1 hB) := by
  have hL : hA.abResolvent hα1 hB - ((1 - α) / B) • (hA.abResolvent hα1 hB * A) = 1 := by
    simpa [mul_sub, mul_one, mul_smul_comm] using hA.abResolvent_mul_one_sub_smul hα1 hB
  have hR : hA.abResolvent hα1 hB - ((1 - α) / B) • (A * hA.abResolvent hα1 hB) = 1 := by
    simpa [sub_mul, one_mul, smul_mul_assoc] using hA.one_sub_smul_mul_abResolvent hα1 hB
  exact smul_right_injective (E →L[ℝ] E) (div_pos (sub_pos.mpr hα1) hB).ne'
    (sub_right_injective (hR.trans hL.symm))

/-- Algebraic resolvent identity $1 + \frac{1 - \alpha}{B} (R A) = R$. -/
theorem IsHurwitzStable.one_add_smul_abResolvent_mul {A : E →L[ℝ] E} (hA : A.IsHurwitzStable)
    {α B : ℝ} (hα1 : α < 1) (hB : 0 < B) :
    1 + ((1 - α) / B) • (hA.abResolvent hα1 hB * A) = hA.abResolvent hα1 hB := by
  have hL : hA.abResolvent hα1 hB - ((1 - α) / B) • (hA.abResolvent hα1 hB * A) = 1 := by
    simpa [mul_sub, mul_one, mul_smul_comm] using hA.abResolvent_mul_one_sub_smul hα1 hB
  rw [← hL, sub_add_cancel]

/-- For $0 < \alpha < 1$ and $B > 0$, `abGenerator` preserves Hurwitz stability. -/
theorem IsHurwitzStable.isHurwitzStable_abGenerator {A : E →L[ℝ] E} (hA : A.IsHurwitzStable) {α B
  : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) : (hA.abGenerator hα1 hB).IsHurwitzStable :=
  hA.smul_inv_one_sub_smul_mul (div_pos hα0 hB) (div_nonneg (sub_pos.mpr hα1).le hB.le)
end ABResolventGenerator
end ContinuousLinearMap
section VolterraNeumannHelpers
open NormedSpace
private lemma tsum_eq_zero_add_succ {E : Type*} [NormedAddCommGroup E] {f : ℕ → E}
    (hf : Summable f) : (∑' k : ℕ, f k) = f 0 + ∑' k : ℕ, f (k + 1) := by
  have h := (hasSum_nat_add_iff' 1).mpr hf.hasSum
  rw [Finset.sum_range_one] at h; exact eq_add_of_sub_eq' h.tsum_eq.symm

private lemma integrableOn_rpow_sub_Ioo {α t : ℝ} (hα0 : 0 < α) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1)) (Ioo 0 t) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := α - 1)
    (by linarith)).comp_sub_left t
  rw [sub_zero, sub_self] at h
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp h.symm

private lemma summable_ml_maj {α : ℝ} (hα0 : 0 < α) (β C r : ℝ) (_hβ0 : 0 < β) (hr : 0 ≤ r) :
    Summable fun k : ℕ ↦ C * (r ^ k / Real.Gamma (α * (k : ℝ) + β)) :=
  ((summable_norm_mittagLeffler_term hα0 β r).mul_left C).congr fun k ↦ by
    have hG : 0 < Real.Gamma (α * (k : ℝ) + β) := Real.Gamma_pos_of_pos (by positivity)
    rw [smul_eq_mul, norm_mul, norm_inv, norm_pow, Real.norm_of_nonneg hG.le,
      Real.norm_of_nonneg hr, div_eq_mul_inv, mul_comm (r ^ k)]

private noncomputable def opC (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ :=
  ‖(1 : E →L[ℝ] E)‖ + 1

private lemma one_le_opC (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : 1 ≤ opC E :=
  le_add_of_nonneg_left (norm_nonneg _)

private lemma opC_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : 0 < opC E :=
  zero_lt_one.trans_le (one_le_opC E)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private noncomputable def rlOp (α : ℝ) (M : E →L[ℝ] E) (w : ℝ → E) (t : ℝ) : E :=
  riemannLiouvilleIntegral α 0 (M ∘ w) t

private lemma norm_pow_clm_le (M : E →L[ℝ] E) : ∀ k : ℕ, ‖M ^ k‖ ≤ opC E * ‖M‖ ^ k
  | 0 => by simp [opC]
  | m + 1 => (norm_pow_le' M (Nat.succ_pos m)).trans ((one_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right (one_le_opC E) (by positivity)))

private lemma hasSum_setIntegral_rpow_smul {α t : ℝ} (hα0 : 0 < α) (ht : 0 < t) {H : ℕ → ℝ → E} {h
  : ℝ → E} {c : ℕ → ℝ} (hc_sum : Summable c) (hH_cont : ∀ n, ContinuousOn (H n) (Ioo 0 t)) (hH_bd
  : ∀ n, ∀ s ∈ Ioo 0 t, ‖H n s‖ ≤ c n) (hpt : ∀ s ∈ Ioo 0 t, HasSum (fun n ↦ H n s) (h s)) :
  HasSum (fun n ↦ ∫ s in Ioo 0 t, (t - s) ^ (α - 1) • H n s) (∫ s in Ioo 0 t, (t - s) ^ (α - 1) •
  h s) := hasSum_integral_of_dominated_convergence (fun n s ↦ c n * (t - s) ^ (α - 1)) (fun n ↦
  (((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun s (hs : s ∈ Ioo 0 t) ↦
  Or.inl (sub_pos.mpr hs.2).ne').smul (hH_cont n)).aestronglyMeasurable measurableSet_Ioo)) (fun n
  ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hnn : 0 ≤ (t - s) ^ (α - 1) := Real.rpow_nonneg (sub_pos.mpr hs.2).le _
      rw [norm_smul, Real.norm_of_nonneg hnn, mul_comm]
      exact mul_le_mul_of_nonneg_right (hH_bd n s hs) hnn)
    (Eventually.of_forall fun _ ↦ hc_sum.mul_right _)
    (((integrableOn_rpow_sub_Ioo hα0 ht).const_mul (∑' n, c n)).congr
      (Eventually.of_forall fun _ ↦ tsum_mul_right.symm))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using
      (hpt s hs).const_smul ((t - s) ^ (α - 1)))

private lemma continuousOn_rlOp_iter {α T : ℝ} (hα0 : 0 < α) (hT : 0 ≤ T) (M : E →L[ℝ] E) {w : ℝ →
    E} (hw : ContinuousOn w (Icc 0 T)) : ∀ k : ℕ, ContinuousOn ((rlOp α M)^[k] w) (Icc 0 T)
  | 0 => hw
  | k + 1 => by
    rw [Function.iterate_succ_apply']; exact continuousOn_riemannLiouvilleIntegral hα0 hT
      (M.continuous.comp_continuousOn (continuousOn_rlOp_iter hα0 hT M hw k))
variable [CompleteSpace E]
private lemma clm_rlInt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {β t : ℝ} (hβ : 0 < β) {w : ℝ → E} (hw : ContinuousOn w (Icc 0 t)) :
    L (riemannLiouvilleIntegral β 0 w t) = riemannLiouvilleIntegral β 0 (L ∘ w) t := by
  have hint := riemannLiouvilleIntegrable_iff.mp (hw.riemannLiouvilleIntegrable hβ)
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← L.integral_comp_comm hint]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ L.map_smul _ _
section IccHelpers
variable {α T : ℝ} (hα0 : 0 < α) (M : E →L[ℝ] E)
include hα0
private lemma rlOp_iter_pos {w : ℝ → E} (hw : ContinuousOn w (Icc 0 T)) :
    ∀ k : ℕ, ∀ t ∈ Icc 0 T, (rlOp α M)^[k + 1] w t =
      riemannLiouvilleIntegral (((k + 1 : ℕ) : ℝ) * α) 0 ((M ^ (k + 1)) ∘ w) t
  | 0, _, _ => by simp [rlOp]
  | k + 1, t, ht => by
    have hk_pos : 0 < ((k + 1 : ℕ) : ℝ) * α := by positivity
    rw [Function.iterate_succ_apply', rlOp, riemannLiouvilleIntegral_congr
      (g := riemannLiouvilleIntegral (((k + 1 : ℕ) : ℝ) * α) 0 ((M ^ (k + 2)) ∘ w)) fun s hs ↦ by
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩; dsimp only [Function.comp_apply]
        rw [rlOp_iter_pos hw k s hsT, clm_rlInt M hk_pos
          (((M ^ (k + 1)).continuous.comp_continuousOn hw).mono (Icc_subset_Icc_right hsT.2))]
        exact riemannLiouvilleIntegral_congr fun u _ ↦ by
          simp only [Function.comp_apply, pow_succ' M (k + 1), mul_apply_eq_comp],
      riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 hk_pos
        ((M ^ (k + 2)).continuous.comp_continuousOn hw) ht]; congr 1; push_cast; ring

private lemma tsum_rlOp_const (v : E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∑' k : ℕ, (rlOp α M)^[k] (fun _ ↦ v) t) = mittagLefflerOne α (t ^ α • M) v := by
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E v
  refine (((hasSum_mittagLefflerOne hα0 (t ^ α • M)).map ev ev.continuous).congr_fun
    fun k ↦ ?_).tsum_eq
  rcases k with _ | m
  · simp [ev, Real.Gamma_one]
  · rw [rlOp_iter_pos hα0 M continuousOn_const m t ht,
      show ((M ^ (m + 1)) ∘ fun _ : ℝ ↦ v) = fun _ : ℝ ↦ (M ^ (m + 1)) v from rfl,
      riemannLiouvilleIntegral_const (by positivity) ht.1 ((M ^ (m + 1)) v), sub_zero]
    dsimp only [Function.comp_apply, ev]
    rw [show t ^ (((m + 1 : ℕ) : ℝ) * α) = (t ^ α) ^ (m + 1) by
        rw [← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.1, mul_comm],
      show Real.Gamma (((m + 1 : ℕ) : ℝ) * α + 1) = Real.Gamma (α * ((m + 1 : ℕ) : ℝ) + 1) by
        rw [mul_comm],
      smul_pow, ContinuousLinearMap.apply_apply, smul_apply, smul_apply, smul_smul, div_eq_inv_mul]
variable (hT : 0 ≤ T)
include hT
private lemma rlOp_iter_norm_le {W : ℝ} (hW0 : 0 ≤ W) {w : ℝ → E} (hw : ContinuousOn w (Icc 0 T))
    (hwW : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ W) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) : ‖(rlOp α M)^[k] w t‖ ≤
      W * opC E * ((T ^ α * ‖M‖) ^ k / Real.Gamma (α * (k : ℝ) + 1)) := by
  have hop : 0 ≤ opC E := (opC_pos E).le
  rcases k with _ | m
  · simp only [Function.iterate_zero, id_eq, pow_zero, Nat.cast_zero, mul_zero, zero_add,
      Real.Gamma_one, div_one, mul_one]
    exact (hwW t ht).trans ((mul_one W).symm.le.trans
      (mul_le_mul_of_nonneg_left (one_le_opC E) hW0))
  · have hm_pos : 0 < ((m + 1 : ℕ) : ℝ) * α := by positivity
    rw [rlOp_iter_pos hα0 M hw m t ht]
    have hrl := norm_riemannLiouvilleIntegral_le hm_pos ht.1 (M := W * opC E * ‖M‖ ^ (m + 1))
      fun s hs ↦ (((M ^ (m + 1)).le_opNorm (w s)).trans (mul_le_mul (norm_pow_clm_le M (m + 1))
        (hwW s ⟨hs.1.le, hs.2.le.trans ht.2⟩) (norm_nonneg _) (by positivity))).trans_eq (by ring)
    have hrpow : t ^ (((m + 1 : ℕ) : ℝ) * α) ≤ (T ^ α) ^ (m + 1) :=
      (Real.rpow_le_rpow ht.1 ht.2 hm_pos.le).trans_eq
        (by rw [← Real.rpow_natCast (T ^ α), ← Real.rpow_mul hT, mul_comm])
    have hG_pos : 0 < Real.Gamma (α * ((m + 1 : ℕ) : ℝ) + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    rw [sub_zero, show Real.Gamma (((m + 1 : ℕ) : ℝ) * α + 1) =
      Real.Gamma (α * ((m + 1 : ℕ) : ℝ) + 1) by rw [mul_comm]] at hrl
    exact hrl.trans ((by gcongr : _ ≤ W * opC E * ‖M‖ ^ (m + 1) * (T ^ α) ^ (m + 1) /
      Real.Gamma (α * ((m + 1 : ℕ) : ℝ) + 1)).trans_eq (by rw [mul_pow]; ring))

private lemma summable_rlOp_iter {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Summable fun k : ℕ ↦ (rlOp α M)^[k] g t := by
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact ((summable_ml_maj hα0 1 _ _ zero_lt_one (mul_nonneg (Real.rpow_nonneg hT α) (norm_nonneg M))
    ).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ rlOp_iter_norm_le hα0 M hT
      ((norm_nonneg _).trans (hW 0 ⟨le_rfl, hT⟩)) hg hW k ht).of_norm

private lemma neumann_rlOp_fixed {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) :
    let S : ℝ → E := fun t ↦ ∑' k : ℕ, (rlOp α M)^[k] f t
    ContinuousOn S (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, S t = f t + rlOp α M S t := by
  obtain ⟨Wf, hWf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hWf0 : 0 ≤ Wf := (norm_nonneg _).trans (hWf 0 ⟨le_rfl, hT⟩)
  let maj : ℕ → ℝ := fun k ↦ Wf * opC E * ((T ^ α * ‖M‖) ^ k / Real.Gamma (α * (k : ℝ) + 1))
  have hmaj_sum : Summable maj := summable_ml_maj hα0 1 _ _ zero_lt_one
    (mul_nonneg (Real.rpow_nonneg hT α) (norm_nonneg M))
  have hcont_k := continuousOn_rlOp_iter hα0 hT M hf
  have hbd_k : ∀ (k : ℕ) (t : ℝ), t ∈ Icc 0 T → ‖(rlOp α M)^[k] f t‖ ≤ maj k :=
    fun k _ ht ↦ rlOp_iter_norm_le hα0 M hT hWf0 hf hWf k ht
  let S : ℝ → E := fun t ↦ ∑' k : ℕ, (rlOp α M)^[k] f t
  refine ⟨continuousOn_tsum hcont_k hmaj_sum hbd_k, fun t ht ↦ ?_⟩
  have hSt_sum := summable_rlOp_iter hα0 M hT hf ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · dsimp only [S, rlOp]; rw [riemannLiouvilleIntegral_same, add_zero,
      tsum_eq_zero_add_succ hSt_sum]
    simp [Function.iterate_succ_apply', rlOp, riemannLiouvilleIntegral_same]
  · have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    have hhas_int := hasSum_setIntegral_rpow_smul hα0 ht_pos (H := fun k s ↦ (Real.Gamma α)⁻¹ • M
      ((rlOp α M)^[k] f s)) (h := fun s ↦ (Real.Gamma α)⁻¹ • M (S s)) (c := fun k ↦ (Real.Gamma
      α)⁻¹ * (‖M‖ * maj k)) (hmaj_sum.mul_left _ |>.mul_left _) (fun k ↦ continuousOn_const.smul
      (M.continuous.comp_continuousOn ((hcont_k k).mono (Icc_subset_Icc_right ht.2)
          |>.mono Ioo_subset_Icc_self)))
      (fun k s hs ↦ by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG.le)]
        exact mul_le_mul_of_nonneg_left ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (hbd_k k s ⟨hs.1.le, hs.2.le.trans ht.2⟩) (norm_nonneg M))) (inv_nonneg.mpr hG.le))
      (fun s hs ↦ (((summable_rlOp_iter hα0 M hT hf ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasSum.map M
        M.continuous).const_smul (Real.Gamma α)⁻¹))
    have hrl_eq : ∀ g : ℝ → E, rlOp α M g t =
        ∫ s in Ioo 0 t, (t - s) ^ (α - 1) • (Real.Gamma α)⁻¹ • M (g s) := fun g ↦ by
      rw [rlOp, riemannLiouvilleIntegral_def]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [smul_smul, div_eq_mul_inv]; rfl
    dsimp only [S]; rw [hrl_eq S, ← hhas_int.tsum_eq, tsum_eq_zero_add_succ hSt_sum]
    exact congrArg (f t + ·) (tsum_congr fun k ↦ by rw [Function.iterate_succ_apply', hrl_eq])

private lemma rlOp_fixed_iff {f y Y : ℝ → E} (hy : ContinuousOn y (Icc 0 T))
    (hY : ContinuousOn Y (Icc 0 T)) (hY_eq : ∀ t ∈ Icc 0 T, Y t = f t + rlOp α M Y t) :
    (∀ t ∈ Icc 0 T, y t = f t + rlOp α M y t) ↔ ∀ t ∈ Icc 0 T, y t = Y t := by
  refine ⟨fun hy_eq t ht ↦ ?_, fun hy_eq t ht ↦ ?_⟩
  · let d : ℝ → E := y - Y; have hd_cont : ContinuousOn d (Icc 0 T) := hy.sub hY
    obtain ⟨Wd, hWd⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
    have hd_step : ∀ s ∈ Icc 0 T, d s = rlOp α M d s := fun s hs ↦ by
      rw [show d s = rlOp α M y s - rlOp α M Y s by
        dsimp only [d, Pi.sub_apply]; rw [hy_eq s hs, hY_eq s hs]; abel]; dsimp only [rlOp]
      rw [← riemannLiouvilleIntegral_sub ((M.continuous.comp_continuousOn
        (hy.mono (Icc_subset_Icc_right hs.2))).riemannLiouvilleIntegrable hα0)
        ((M.continuous.comp_continuousOn (hY.mono (Icc_subset_Icc_right hs.2))
          ).riemannLiouvilleIntegrable hα0)]
      exact riemannLiouvilleIntegral_congr fun u _ ↦ (map_sub M (y u) (Y u)).symm
    have hd_iter : ∀ (N : ℕ), ∀ s ∈ Icc 0 T, d s = (rlOp α M)^[N] d s := fun N ↦ by
      induction N with
      | zero => intro _ _; rfl
      | succ N ih => intro s hs; rw [Function.iterate_succ_apply', hd_step s hs]; exact
          riemannLiouvilleIntegral_congr fun u hu ↦ congrArg M (ih u ⟨hu.1.le, hu.2.le.trans hs.2⟩)
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ((squeeze_zero_norm (fun N ↦
      rlOp_iter_norm_le hα0 M hT ((norm_nonneg _).trans (hWd 0 ⟨le_rfl, hT⟩)) hd_cont hWd N ht)
      ((summable_ml_maj hα0 1 _ _ zero_lt_one (mul_nonneg (Real.rpow_nonneg hT α) (norm_nonneg
      M))).tendsto_atTop_zero)).congr fun N ↦ (hd_iter N t ht).symm))
  · rw [hy_eq t ht]; exact (hY_eq t ht).trans (congrArg (f t + ·) (riemannLiouvilleIntegral_congr
      fun s hs ↦ congrArg M (hy_eq s ⟨hs.1.le, hs.2.le.trans ht.2⟩).symm))

private lemma tsum_rlOp_rlInt {v : ℝ → E} (hv : ContinuousOn v (Icc 0 T)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : (∑' m : ℕ, (rlOp α M)^[m] (riemannLiouvilleIntegral α 0 v) t) =
      ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) • mittagLeffler α α ((t - s) ^ α • M) (v s) := by
  have hterm : ∀ m : ℕ, (rlOp α M)^[m] (riemannLiouvilleIntegral α 0 v) t =
      riemannLiouvilleIntegral (((m + 1 : ℕ) : ℝ) * α) 0 ((M ^ m) ∘ v) t := fun m ↦ by
    rcases m with _ | n
    · simp only [Function.iterate_zero, id_eq, pow_zero, Nat.zero_add, Nat.cast_one, one_mul]
      congr 2
    · rw [rlOp_iter_pos hα0 M (continuousOn_riemannLiouvilleIntegral hα0 hT hv) n t ht,
        riemannLiouvilleIntegral_congr (g := riemannLiouvilleIntegral α 0 ((M ^ (n + 1)) ∘ v))
          fun s hs ↦ by dsimp only [Function.comp_apply]; exact clm_rlInt (M ^ (n + 1)) hα0
                          (hv.mono (Icc_subset_Icc_right (hs.2.le.trans ht.2))),
        riemannLiouvilleIntegral_riemannLiouvilleIntegral (by positivity) hα0
          ((M ^ (n + 1)).continuous.comp_continuousOn hv) ht]; congr 1; push_cast; ring
  rw [tsum_congr hterm]; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [riemannLiouvilleIntegral_same]
  · obtain ⟨V, hV⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
    let H : ℕ → ℝ → E := fun m s ↦ (Real.Gamma (α * (m : ℝ) + α))⁻¹ • (((t - s) ^ α • M) ^ m) (v s)
    have hc_op : ∀ m : ℕ, Continuous fun s : ℝ ↦ ((t - s) ^ α • M) ^ m := fun m ↦
      (((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hα0.le).smul
        continuous_const).pow m
    have hhas := hasSum_setIntegral_rpow_smul hα0 ht_pos (H := H) (h := fun s ↦ mittagLeffler α α
      ((t - s) ^ α • M) (v s)) (c := fun m ↦ V * opC E * ((t ^ α * ‖M‖) ^ m / Real.Gamma (α * (m :
      ℝ) + α))) (summable_ml_maj hα0 α _ _ hα0 (mul_nonneg (Real.rpow_nonneg ht_pos.le α)
      (norm_nonneg M))) (fun m ↦ continuousOn_const.smul <| ContinuousOn.clm_apply (hc_op
      m).continuousOn ((hv.mono (Icc_subset_Icc_right ht.2)).mono Ioo_subset_Icc_self)) (fun m s
      hs ↦ by
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have hG : 0 < Real.Gamma (α * (m : ℝ) + α) := Real.Gamma_pos_of_pos (by positivity)
        dsimp only [H]
        rw [smul_pow, smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG.le),
          Real.norm_of_nonneg (pow_nonneg (Real.rpow_nonneg hts.le α) m)]
        have hr_le : ((t - s) ^ α) ^ m ≤ (t ^ α) ^ m := pow_le_pow_left₀
          (Real.rpow_nonneg hts.le α) (Real.rpow_le_rpow hts.le (by linarith [hs.1]) hα0.le) m
        have hMv : ‖(M ^ m) (v s)‖ ≤ V * opC E * ‖M‖ ^ m := ((M ^ m).le_opNorm (v s)).trans
          ((mul_le_mul (norm_pow_clm_le M m) (hV s ⟨hs.1.le, hs.2.le.trans ht.2⟩) (norm_nonneg _)
            (mul_nonneg (opC_pos E).le (by positivity))).trans_eq (by ring))
        exact (mul_le_mul_of_nonneg_left (mul_le_mul hr_le hMv (norm_nonneg _)
          (pow_nonneg (Real.rpow_nonneg ht_pos.le α) m)) (inv_nonneg.mpr hG.le)).trans_eq
            (by rw [mul_pow, div_eq_mul_inv]; ring))
      (fun s _ ↦ ((hasSum_mittagLeffler hα0 α ((t - s) ^ α • M)).map
        (ContinuousLinearMap.apply ℝ E (v s)) (ContinuousLinearMap.apply ℝ E (v s)).continuous))
    rw [intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo, ← hhas.tsum_eq]
    refine tsum_congr fun m ↦ ?_; rw [riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 < t - s := sub_pos.mpr hs.2; dsimp only [H, Function.comp_apply]
    rw [show Real.Gamma (((m + 1 : ℕ) : ℝ) * α) = Real.Gamma (α * (m : ℝ) + α) by
        congr 1; push_cast; ring,
      show (t - s) ^ (((m + 1 : ℕ) : ℝ) * α - 1) = (t - s) ^ (α - 1) * ((t - s) ^ α) ^ m by
        rw [← Real.rpow_natCast ((t - s) ^ α), ← Real.rpow_mul hts.le, ← Real.rpow_add hts]
        congr 1; push_cast; ring,
      smul_pow, smul_apply, smul_smul, smul_smul, div_eq_mul_inv]; congr 1; ring
end IccHelpers
end VolterraNeumannHelpers
namespace MeasureTheory
section ABVolterraLinearEquivalence
/-- **Operator Atangana–Baleanu Volterra variation-of-constants equivalence.** -/
theorem abVolterra_linear_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {α B T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hT : 0 ≤ T) {A :
    E →L[ℝ] E} (hA : A.IsHurwitzStable) (y₀ : E) {y q : ℝ → E} (hy : ContinuousOn y (Icc 0 T)) (hq
    : ContinuousOn q (Icc 0 T)) : (∀ t ∈ Icc 0 T, y t = y₀ + abIntegral α B 0 (fun s ↦ A (y s) + q
    s) t) ↔ ∀ t ∈ Icc 0 T, y t = NormedSpace.mittagLefflerOne α (t ^ α • hA.abGenerator hα1 hB)
    (hA.abResolvent hα1 hB y₀) + ((1 - α) / B) • hA.abResolvent hα1 hB (q t) + (α / B) • ∫ s in (0
    : ℝ)..t, (t - s) ^ (α - 1) • NormedSpace.mittagLeffler α α ((t - s) ^ α • hA.abGenerator hα1
    hB) (hA.abResolvent hα1 hB (hA.abResolvent hα1 hB (q s))) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let c : ℝ := (1 - α) / B; let b : ℝ := α / B
  let R : E →L[ℝ] E := hA.abResolvent hα1 hB; let M : E →L[ℝ] E := hA.abGenerator hα1 hB
  let U : E →L[ℝ] E := 1 - c • A; let f₁ : ℝ → E := fun _ ↦ R y₀
  let f₂ : ℝ → E := fun t ↦ c • R (q t)
  let f₃ : ℝ → E := fun t ↦ b • riemannLiouvilleIntegral α 0 (R ∘ q) t
  let f : ℝ → E := fun t ↦ f₁ t + f₂ t + f₃ t
  have hf₂_cont : ContinuousOn f₂ (Icc 0 T) :=
    continuousOn_const.smul (R.continuous.comp_continuousOn hq)
  have hRU : Function.LeftInverse R U := fun v ↦ by
    change (R * U) v = v; rw [hA.abResolvent_mul_one_sub_smul hα1 hB, one_apply_eq_self]
  have hUR : ∀ v : E, U (R v) = v := fun v ↦ by
    change (U * R) v = v; rw [hA.one_sub_smul_mul_abResolvent hα1 hB, one_apply_eq_self]
  have rli {u : ℝ → E} (hu : ContinuousOn u (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :=
    (hu.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0
  have hstep1 : (∀ t ∈ Icc 0 T, y t = y₀ + abIntegral α B 0 (fun s ↦ A (y s) + q s) t) ↔
      ∀ t ∈ Icc 0 T, y t = f t + rlOp α M y t := by
    refine forall₂_congr fun t ht ↦ ?_
    have hab_exp : abIntegral α B 0 (fun s ↦ A (y s) + q s) t = c • A (y t) + c • q t +
        b • riemannLiouvilleIntegral α 0 (A ∘ y) t + b • riemannLiouvilleIntegral α 0 q t := by
      change abIntegral α B 0 ((A ∘ y) + q) t = _; rw [abIntegral_def, Pi.add_apply,
        Function.comp_apply, riemannLiouvilleIntegral_add (rli (A.continuous.comp_continuousOn hy)
          ht) (rli hq ht), smul_add, smul_add]; dsimp only [c, b]; abel
    have hR_Ay : b • R (riemannLiouvilleIntegral α 0 (A ∘ y) t) = rlOp α M y t := by
      rw [clm_rlInt R hα0 (A.continuous.comp_continuousOn (hy.mono (Icc_subset_Icc_right ht.2))),
        ← riemannLiouvilleIntegral_const_smul]
      exact riemannLiouvilleIntegral_congr fun s _ ↦ by
        simp [M, ContinuousLinearMap.IsHurwitzStable.abGenerator_def, R, b]
    have hR_q := clm_rlInt R hα0 (hq.mono (Icc_subset_Icc_right ht.2))
    rw [hab_exp, ← hRU.injective.eq_iff (a := y t) (b := f t + rlOp α M y t),
      show U (y t) = y t - c • A (y t) by simp [U, sub_apply, one_apply_eq_self, smul_apply],
      show U (f t + rlOp α M y t) = y₀ + c • q t +
        b • riemannLiouvilleIntegral α 0 (A ∘ y) t + b • riemannLiouvilleIntegral α 0 q t by
          dsimp only [f, f₁, f₂, f₃]; rw [← hR_Ay]
          simp only [map_add, map_smul, hUR, ← hR_q]; abel,
      sub_eq_iff_eq_add]; exact iff_of_eq (congrArg (y t = ·) (by abel))
  have hRRq_cont : ContinuousOn (fun s ↦ R (R (q s))) (Icc 0 T) :=
    R.continuous.comp_continuousOn (R.continuous.comp_continuousOn hq)
  let g₀ : ℝ → E := riemannLiouvilleIntegral α 0 (fun s ↦ R (R (q s)))
  obtain ⟨hS₁_cont, hS₁_eq⟩ :=
    neumann_rlOp_fixed hα0 M hT (continuousOn_const : ContinuousOn f₁ (Icc 0 T))
  obtain ⟨hS₃_cont, hS₃_eq⟩ :=
    neumann_rlOp_fixed hα0 M hT (continuousOn_riemannLiouvilleIntegral hα0 hT hRRq_cont)
  let S₁ : ℝ → E := fun t ↦ ∑' k : ℕ, (rlOp α M)^[k] f₁ t
  let S₃ : ℝ → E := fun t ↦ ∑' k : ℕ, (rlOp α M)^[k] g₀ t
  let Y : ℝ → E := fun t ↦ S₁ t + f₂ t + b • S₃ t
  have hY_cont : ContinuousOn Y (Icc 0 T) :=
    (hS₁_cont.add hf₂_cont).add (continuousOn_const.smul hS₃_cont)
  have hcM_b : c • M + b • (1 : E →L[ℝ] E) = b • R := by
    dsimp only [M]; rw [ContinuousLinearMap.IsHurwitzStable.abGenerator_def, smul_comm c b,
      ← smul_add, add_comm, hA.one_add_smul_abResolvent_mul hα1 hB]
  have hY_fixed : ∀ t ∈ Icc 0 T, Y t = f t + rlOp α M Y t := fun t ht ↦ by
    have hf₃_f₂ : f₃ t + rlOp α M f₂ t = b • g₀ t := by
      dsimp only [f₃, rlOp, g₀]; rw [← riemannLiouvilleIntegral_const_smul,
        ← riemannLiouvilleIntegral_add (rli ((R.continuous.comp_continuousOn hq).const_smul b) ht)
          (rli (M.continuous.comp_continuousOn hf₂_cont) ht), ← riemannLiouvilleIntegral_const_smul]
      refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
      dsimp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, f₂]
      rw [map_smul, show b • R (q s) + c • M (R (q s)) = (c • M + b • 1) (R (q s)) by
        rw [add_apply, smul_apply, smul_apply, one_apply_eq_self, add_comm], hcM_b, smul_apply]
    have hMY₁ := rli (M.continuous.comp_continuousOn hS₁_cont) ht
    have hMf₂ := rli (M.continuous.comp_continuousOn hf₂_cont) ht
    have hrl_Y : rlOp α M Y t = rlOp α M S₁ t + rlOp α M f₂ t + b • rlOp α M S₃ t := by
      dsimp only [rlOp]; rw [show (M ∘ Y) = (M ∘ S₁) + (M ∘ f₂) + b • (M ∘ S₃) from
        funext fun s ↦ by simp [Y, map_add, map_smul, add_assoc],
        riemannLiouvilleIntegral_add (hMY₁.add hMf₂)
          (rli ((M.continuous.comp_continuousOn hS₃_cont).const_smul b) ht),
        riemannLiouvilleIntegral_add hMY₁ hMf₂, riemannLiouvilleIntegral_const_smul]
    dsimp only [Y, f]; rw [hrl_Y, show f₁ t + f₂ t + f₃ t + (rlOp α M S₁ t + rlOp α M f₂ t +
      b • rlOp α M S₃ t) = (f₁ t + rlOp α M S₁ t) + f₂ t +
        ((f₃ t + rlOp α M f₂ t) + b • rlOp α M S₃ t) by abel,
      ← hS₁_eq t ht, hf₃_f₂, ← smul_add, ← hS₃_eq t ht]
  rw [hstep1, rlOp_fixed_iff hα0 M hT hy hY_cont hY_fixed]; refine forall₂_congr fun t ht ↦ ?_
  dsimp only [Y, S₁, S₃, f₁, f₂]
  rw [tsum_rlOp_const hα0 M (R y₀) ht, tsum_rlOp_rlInt hα0 M hT hRRq_cont ht]
end ABVolterraLinearEquivalence
end MeasureTheory

section StabilityHelpers
open NormedSpace
section NormedSpaceHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma continuousOn_ml_rpow [CompleteSpace E] {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β)
    (M : E →L[ℝ] E) : ContinuousOn (fun t : ℝ ↦ mittagLeffler α β (t ^ α • M)) (Ici 0) := by
  intro t₀ (ht₀ : 0 ≤ t₀); have hT : 0 ≤ t₀ + 1 := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ mittagLeffler α β (t ^ α • M)) (Icc 0 (t₀ + 1)) := by
    simp_rw [mittagLeffler_def]
    refine continuousOn_tsum (fun n ↦ ((((continuous_id.rpow_const fun _ ↦ Or.inr hα0.le).smul
      (continuous_const : Continuous fun _ : ℝ ↦ M)).pow n).const_smul (Real.Gamma (α * (n : ℝ) +
      β))⁻¹).continuousOn) (summable_ml_maj hα0 β (opC E) ((t₀ + 1) ^ α * ‖M‖) hβ0 (mul_nonneg
      (Real.rpow_nonneg hT α) (norm_nonneg M))) fun n t ht ↦ ?_
    have hG : 0 < Real.Gamma (α * (n : ℝ) + β) := Real.Gamma_pos_of_pos (by positivity)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG.le), smul_pow, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (Real.rpow_nonneg ht.1 α) n)]
    have hpow : (t ^ α) ^ n * ‖M ^ n‖ ≤ opC E * ((t₀ + 1) ^ α * ‖M‖) ^ n :=
      (mul_le_mul (pow_le_pow_left₀ (Real.rpow_nonneg ht.1 α)
        (Real.rpow_le_rpow ht.1 ht.2 hα0.le) n) (norm_pow_clm_le M n) (norm_nonneg _)
        (pow_nonneg (Real.rpow_nonneg hT α) n)).trans_eq (by rw [mul_pow]; ring)
    exact (mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hG.le)).trans_eq
      (by rw [div_eq_mul_inv]; ring)
  exact (hcont t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Iio (t₀ + 1), isOpen_Iio, by change t₀ < t₀ + 1; linarith, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩)

private noncomputable def mlConv (α : ℝ) (M : E →L[ℝ] E) (w : ℝ → E) (t : ℝ) : E :=
  ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) • mittagLeffler α α ((t - s) ^ α • M) (w s)

private noncomputable def mlInd (α : ℝ) (M : E →L[ℝ] E) (w : ℝ → E) (t u : ℝ) : E :=
  (Ioo 0 t).indicator (fun u ↦ u ^ (α - 1) • mittagLeffler α α (u ^ α • M) (w (t - u))) u

private lemma mlConv_eq_Ioi {α : ℝ} (M : E →L[ℝ] E) (w : ℝ → E) {t : ℝ} (ht : 0 ≤ t) :
    mlConv α M w t = ∫ u in Ioi 0, mlInd α M w t u := by
  dsimp only [mlConv, mlInd]; have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u ↦ u ^ (α - 1) • mittagLeffler α α (u ^ α • M) (w (t - u))) t (a := 0) (b := t)
  rw [sub_self, sub_zero] at hcomp
  rw [intervalIntegral.integral_congr (g := fun s ↦ (t - s) ^ (α - 1) •
      mittagLeffler α α ((t - s) ^ α • M) (w (t - (t - s))))
      (fun s _ ↦ by dsimp only; rw [sub_sub_cancel]), hcomp, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]

private lemma mlInd_meas_and_le [CompleteSpace E] {α t W : ℝ} (hα0 : 0 < α) (hW0 : 0 ≤ W) (M : E
    →L[ℝ] E) {w : ℝ → E} (hw_cont : ContinuousOn w (Icc 0 t)) (hw_bd : ∀ s ∈ Icc 0 t, ‖w s‖ ≤ W) :
    AEStronglyMeasurable (mlInd α M w t) (volume.restrict (Ioi 0)) ∧ ∀ u ∈ Ioi (0 : ℝ), ‖mlInd α M
    w t u‖ ≤ W * (u ^ (α - 1) * ‖mittagLeffler α α (u ^ α • M)‖) := by
  refine ⟨?_, fun u (hu : 0 < u) ↦ ?_⟩
  · rw [show mlInd α M w t = (Ioo 0 t).indicator
        (fun u ↦ u ^ (α - 1) • mittagLeffler α α (u ^ α • M) (w (t - u))) from rfl,
      aestronglyMeasurable_indicator_iff measurableSet_Ioo,
      Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
    exact (((ContinuousOn.rpow_const continuousOn_id fun u (hu : u ∈ Ioo 0 t) ↦ Or.inl hu.1.ne'
      ).smul (ContinuousOn.clm_apply ((continuousOn_ml_rpow hα0 hα0 M).mono fun _ hu ↦ hu.1.le)
      (hw_cont.comp (continuousOn_const.sub continuousOn_id) fun u (hu : u ∈ Ioo 0 t) ↦
      ⟨(sub_pos.mpr hu.2).le, sub_le_self t hu.1.le⟩)) ).aestronglyMeasurable measurableSet_Ioo)
  · dsimp only [mlInd]; by_cases hut : u ∈ Ioo 0 t
    · rw [indicator_of_mem hut, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _)]
      exact (mul_le_mul_of_nonneg_left (((mittagLeffler α α (u ^ α • M)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hw_bd (t - u) ⟨(sub_pos.mpr hut.2).le, by linarith [hut.1]⟩)
          (norm_nonneg _))) (Real.rpow_nonneg hu.le _)).trans_eq (by ring)
    · rw [indicator_of_notMem hut, norm_zero]
      exact mul_nonneg hW0 (mul_nonneg (Real.rpow_nonneg hu.le _) (norm_nonneg _))

private noncomputable def abForcing (α B : ℝ) (R M : E →L[ℝ] E) (q : ℝ → E) (t : ℝ) : E :=
  ((1 - α) / B) • R (q t) + (α / B) • mlConv α M (fun u ↦ R (R (q u))) t

private noncomputable def abGain (α B : ℝ) (R M : E →L[ℝ] E) : ℝ := ((1 - α) / B) * ‖R‖ +
  (α / B) * (∫ u in Ioi 0, u ^ (α - 1) * ‖mittagLeffler α α (u ^ α • M)‖) * ‖R‖ ^ 2

private lemma norm_clm_sq_le (R : E →L[ℝ] E) {v : E} {Q : ℝ} (hv : ‖v‖ ≤ Q) : ‖R (R v)‖ ≤ ‖R‖ ^ 2
  * Q := ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((R.le_opNorm v).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg R))) (norm_nonneg R))).trans_eq (by ring)
section HurwitzHelpers
variable [FiniteDimensional ℝ E] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {M : E →L[ℝ] E}
  (hM : M.IsHurwitzStable)
include hα0 hα1 hM
private lemma mlInd_integrable {t : ℝ} (ht : 0 ≤ t) {w : ℝ → E}
    (hw_cont : ContinuousOn w (Icc 0 t)) : IntegrableOn (mlInd α M w t) (Ioi 0) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  obtain ⟨hmeas, hle⟩ := mlInd_meas_and_le hα0 ((norm_nonneg _).trans (hW 0 ⟨le_rfl, ht⟩)) M
    hw_cont hW
  exact ((hM.integrableOn_rpow_norm_mittagLeffler hα0 hα1).const_mul W).mono' hmeas
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hle u hu)

private lemma mlConv_norm_le {t W : ℝ} (ht : 0 ≤ t) (hW0 : 0 ≤ W) {w : ℝ → E}
    (hw_cont : ContinuousOn w (Icc 0 t)) (hw_bd : ∀ s ∈ Icc 0 t, ‖w s‖ ≤ W) :
    ‖mlConv α M w t‖ ≤ (∫ u in Ioi 0, u ^ (α - 1) * ‖mittagLeffler α α (u ^ α • M)‖) * W := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [mlConv_eq_Ioi M w ht]; exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    (mlInd_integrable hα0 hα1 hM ht hw_cont).norm ((hM.integrableOn_rpow_norm_mittagLeffler hα0
    hα1).const_mul W) measurableSet_Ioi (mlInd_meas_and_le hα0 hW0 M hw_cont hw_bd).2).trans_eq
      (by rw [integral_const_mul, mul_comm]))

private lemma mlConv_sub {t : ℝ} (ht : 0 ≤ t) {w₁ w₂ : ℝ → E}
    (hw₁ : ContinuousOn w₁ (Icc 0 t)) (hw₂ : ContinuousOn w₂ (Icc 0 t)) :
    mlConv α M w₁ t - mlConv α M w₂ t = mlConv α M (w₁ - w₂) t := by
  rw [mlConv_eq_Ioi M w₁ ht, mlConv_eq_Ioi M w₂ ht, mlConv_eq_Ioi M (w₁ - w₂) ht,
    ← integral_sub (mlInd_integrable hα0 hα1 hM ht hw₁) (mlInd_integrable hα0 hα1 hM ht hw₂)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  by_cases h : u ∈ Ioo 0 t <;> simp [mlInd, h, map_sub, smul_sub]

private lemma mlConv_props {w : ℝ → E} (hw_cont : ContinuousOn w (Ici 0)) {W : ℝ} (hW0 : 0 ≤ W)
    (hw_bd : ∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ W) : ContinuousOn (mlConv α M w) (Ici 0) ∧
      (Tendsto w atTop (𝓝 0) → Tendsto (mlConv α M w) atTop (𝓝 0)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine ⟨fun t₀ (ht₀ : 0 ≤ t₀) ↦ ?_, fun hw_zero ↦ ?_⟩
  · have hT : 0 ≤ t₀ + 1 := by linarith
    have hw_T := hw_cont.mono (Icc_subset_Ici_self : Icc 0 (t₀ + 1) ⊆ Ici 0)
    have hcont_T : ContinuousOn (mlConv α M w) (Icc 0 (t₀ + 1)) :=
      ((neumann_rlOp_fixed hα0 M hT (continuousOn_riemannLiouvilleIntegral hα0 hT hw_T)).1).congr
        fun t ht ↦ (tsum_rlOp_rlInt hα0 M hT hw_T ht).symm
    exact (hcont_T t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Iio (t₀ + 1), isOpen_Iio, by change t₀ < t₀ + 1; linarith, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩)
  · have hind : ∀ t : ℝ, AEStronglyMeasurable (mlInd α M w t) (volume.restrict (Ioi 0)) ∧
        ∀ u ∈ Ioi (0 : ℝ), ‖mlInd α M w t u‖ ≤
          W * (u ^ (α - 1) * ‖mittagLeffler α α (u ^ α • M)‖) := fun t ↦
      mlInd_meas_and_le hα0 hW0 M (hw_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))
        fun s hs ↦ hw_bd s hs.1
    have htend := tendsto_integral_filter_of_dominated_convergence (F := mlInd α M w) (fun u ↦ W *
      (u ^ (α - 1) * ‖mittagLeffler α α (u ^ α • M)‖)) (Eventually.of_forall fun t ↦ (hind t).1)
      (Eventually.of_forall fun t ↦ by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
                                       exact (hind t).2 u hu)
      ((hM.integrableOn_rpow_norm_mittagLeffler hα0 hα1).const_mul W)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        have hsub : Tendsto (fun t : ℝ ↦ t - u) atTop atTop :=
          tendsto_atTop_add_const_right atTop (-u) tendsto_id
        have hlim : Tendsto (fun t : ℝ ↦ u ^ (α - 1) • mittagLeffler α α (u ^ α • M) (w (t - u)))
            atTop (𝓝 0) := by
          simpa using ((mittagLeffler α α (u ^ α • M)).continuous.tendsto 0
            |>.comp (hw_zero.comp hsub)).const_smul (u ^ (α - 1))
        exact hlim.congr' (by filter_upwards [eventually_gt_atTop u] with t htu; dsimp only [mlInd]
                              rw [indicator_of_mem (⟨hu, htu⟩ : u ∈ Ioo 0 t)]))
    rw [integral_zero] at htend
    exact htend.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using
      (mlConv_eq_Ioi M w ht).symm)

private lemma abForcing_sub {B t : ℝ} (ht : 0 ≤ t) (R : E →L[ℝ] E) {q₁ q₂ : ℝ → E}
    (hq₁ : ContinuousOn q₁ (Icc 0 t)) (hq₂ : ContinuousOn q₂ (Icc 0 t)) :
    abForcing α B R M q₁ t - abForcing α B R M q₂ t = abForcing α B R M (q₁ - q₂) t := by
  dsimp only [abForcing]; rw [add_sub_add_comm, ← smul_sub, ← smul_sub, ← map_sub R,
    mlConv_sub hα0 hα1 hM ht (w₁ := fun u ↦ R (R (q₁ u))) (w₂ := fun u ↦ R (R (q₂ u)))
      (R.continuous.comp_continuousOn (R.continuous.comp_continuousOn hq₁))
      (R.continuous.comp_continuousOn (R.continuous.comp_continuousOn hq₂)),
    show ((fun u ↦ R (R (q₁ u))) - fun u ↦ R (R (q₂ u))) = fun u ↦ R (R ((q₁ - q₂) u)) from
      funext fun u ↦ by simp [Pi.sub_apply, map_sub]]; rfl

private lemma norm_abForcing_le {B t Q : ℝ} (hB : 0 < B) (ht : 0 ≤ t) (hQ : 0 ≤ Q)
    (R : E →L[ℝ] E) {q : ℝ → E} (hq : ContinuousOn q (Icc 0 t)) (hq_bd : ∀ s ∈ Icc 0 t, ‖q s‖ ≤ Q) :
    ‖abForcing α B R M q t‖ ≤ abGain α B R M * Q := by
  have hc : 0 ≤ (1 - α) / B := div_nonneg (sub_pos.mpr hα1).le hB.le
  have hb : 0 ≤ α / B := div_nonneg hα0.le hB.le
  have hd1 : ‖((1 - α) / B) • R (q t)‖ ≤ ((1 - α) / B) * ‖R‖ * Q := by
    rw [norm_smul, Real.norm_of_nonneg hc]; exact (mul_le_mul_of_nonneg_left ((R.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hq_bd t ⟨ht, le_rfl⟩) (norm_nonneg R))) hc).trans_eq (by ring)
  have hconv := mlConv_norm_le hα0 hα1 hM ht (by positivity : 0 ≤ ‖R‖ ^ 2 * Q)
    (R.continuous.comp_continuousOn (R.continuous.comp_continuousOn hq))
    fun s hs ↦ norm_clm_sq_le R (hq_bd s hs)
  have hd2 : ‖(α / B) • mlConv α M (fun u ↦ R (R (q u))) t‖ ≤ (α / B) *
      (∫ u in Ioi 0, u ^ (α - 1) * ‖mittagLeffler α α (u ^ α • M)‖) * ‖R‖ ^ 2 * Q := by
    rw [norm_smul, Real.norm_of_nonneg hb]
    exact (mul_le_mul_of_nonneg_left hconv hb).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add hd1 hd2).trans_eq (by dsimp [abGain]; ring))

private lemma abForcing_ici_props {B Q : ℝ} (hB : 0 < B) (hQ : 0 ≤ Q) (R : E →L[ℝ] E) {q : ℝ → E}
    (hq_cont : ContinuousOn q (Ici 0)) (hq_bd : ∀ t : ℝ, 0 ≤ t → ‖q t‖ ≤ Q) : ContinuousOn
    (abForcing α B R M q) (Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → ‖abForcing α B R M q t‖ ≤ abGain α B R M *
    Q) ∧ (Tendsto q atTop (𝓝 0) → Tendsto (abForcing α B R M q) atTop (𝓝 0)) := by
  obtain ⟨hc_ml, ht_ml⟩ := mlConv_props hα0 hα1 hM (w := fun s ↦ R (R (q s)))
    (R.continuous.comp_continuousOn (R.continuous.comp_continuousOn hq_cont))
    (by positivity : 0 ≤ ‖R‖ ^ 2 * Q) fun t ht ↦ norm_clm_sq_le R (hq_bd t ht)
  refine ⟨(continuousOn_const.smul (R.continuous.comp_continuousOn hq_cont)).add
    (continuousOn_const.smul hc_ml), fun t ht ↦ norm_abForcing_le hα0 hα1 hM hB ht hQ R
      (hq_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)) fun s hs ↦ hq_bd s hs.1, fun hq0 ↦ ?_⟩
  have hRq : Tendsto (fun s ↦ R (q s)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (R.continuous.tendsto 0).comp hq0
  have hRRq : Tendsto (fun s ↦ R (R (q s))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (R.continuous.tendsto 0).comp hRq
  change Tendsto (fun x ↦ abForcing α B R M q x) atTop (𝓝 0)
  simpa only [abForcing, smul_zero, add_zero] using
    (hRq.const_smul ((1 - α) / B)).add ((ht_ml hRRq).const_smul (α / B))
end HurwitzHelpers
private lemma exists_lipschitz_rem {F : E → E} {xStar : E} (hF0 : F xStar = 0)
    (hF_diff : ContDiffAt ℝ 1 F xStar) {η : ℝ} (hη : 0 < η) : ∃ r₀ > 0,
      let g : E → E := fun y ↦ F (xStar + y) - fderiv ℝ F xStar y
      g 0 = 0 ∧ ContinuousOn g (Metric.closedBall 0 r₀) ∧ ∀ y₁ ∈ Metric.closedBall (0 : E) r₀,
        ∀ y₂ ∈ Metric.closedBall (0 : E) r₀, ‖g y₁ - g y₂‖ ≤ η * ‖y₁ - y₂‖ := by
  let A := fderiv ℝ F xStar; let g : E → E := fun y ↦ F (xStar + y) - A y
  have hev := (hF_diff.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.bound hη
  rw [Filter.Eventually, nhds_prod_eq] at hev
  obtain ⟨U, hU, hU_prod⟩ := Filter.mem_prod_same_iff.mp hev
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hU; let r₀ : ℝ := ρ / 2
  have hg_lip : ∀ y₁ ∈ Metric.closedBall (0 : E) r₀, ∀ y₂ ∈ Metric.closedBall (0 : E) r₀,
      ‖g y₁ - g y₂‖ ≤ η * ‖y₁ - y₂‖ := fun y₁ hy₁ y₂ hy₂ ↦ by
    have hmem : ∀ {y : E}, y ∈ Metric.closedBall (0 : E) r₀ → xStar + y ∈ U := fun {y} hy ↦
      hball (by rw [Metric.mem_ball, dist_self_add_left]; exact ((dist_zero_right y).symm.trans_le
        (Metric.mem_closedBall.mp hy)).trans_lt (half_lt_self hρ))
    have hbd : ‖F (xStar + y₁) - F (xStar + y₂) - A ((xStar + y₁) - (xStar + y₂))‖ ≤
        η * ‖(xStar + y₁) - (xStar + y₂)‖ := hU_prod (mk_mem_prod (hmem hy₁) (hmem hy₂))
    have hsub : (xStar + y₁) - (xStar + y₂) = y₁ - y₂ := by abel
    simpa only [show g y₁ - g y₂ = F (xStar + y₁) - F (xStar + y₂) - A ((xStar + y₁) - (xStar + y₂))
      by dsimp only [g]; rw [hsub, map_sub]; abel, hsub] using hbd
  refine ⟨r₀, half_pos hρ, by simp [hF0], (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal η)
    fun y₁ hy₁ y₂ hy₂ ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal _ hη.le] using hg_lip y₁ hy₁ y₂ hy₂).continuousOn,
    hg_lip⟩
end NormedSpaceHelpers
private lemma isClosed_ball_vanishing {E : Type*} [NormedAddCommGroup E] (r₀ : ℝ) :
    IsClosed {z : BoundedContinuousFunction ℝ E | ‖z‖ ≤ r₀ ∧ Tendsto z atTop (𝓝 0)} := by
  change IsClosed ({z : BoundedContinuousFunction ℝ E | ‖z‖ ≤ r₀} ∩ {z | Tendsto z atTop (𝓝 0)})
  refine (isClosed_le continuous_norm continuous_const).inter (closure_eq_iff_isClosed.mp
    (Subset.antisymm (fun z hz ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_) subset_closure))
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.mp hz (ε / 2) (half_pos hε)
  filter_upwards [(Metric.tendsto_nhds.mp hw) (ε / 2) (half_pos hε)] with t hwt
  rw [dist_zero_right] at hwt ⊢
  have hsub : ‖z t - w t‖ < ε / 2 := by
    simpa only [FunLike.coe_sub, Pi.sub_apply] using
      ((z - w).norm_coe_le_norm t).trans_lt (by simpa [dist_eq_norm] using hzw)
  exact (by simpa only [sub_add_cancel] using norm_add_le (z t - w t) (w t) :
    ‖z t‖ ≤ ‖z t - w t‖ + ‖w t‖).trans_lt ((add_lt_add hsub hwt).trans_eq (add_halves ε))
end StabilityHelpers
namespace MeasureTheory
section NonlinearABStability
open NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Global Atangana–Baleanu Volterra solution starting from $x_0 \in E$ on $[0, \infty)$. -/
def IsABVolterraGlobalSolution (α B : ℝ) (F : E → E) (x₀ : E) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici 0) ∧ ∀ t ≥ 0, x t = x₀ + abIntegral α B 0 (F ∘ x) t

/-- Definitional unfolding of `MeasureTheory.IsABVolterraGlobalSolution`. -/
theorem isABVolterraGlobalSolution_def (α B : ℝ) (F : E → E) (x₀ : E) (x : ℝ → E) :
    IsABVolterraGlobalSolution α B F x₀ x =
      (ContinuousOn x (Ici 0) ∧ ∀ t ≥ 0, x t = x₀ + abIntegral α B 0 (F ∘ x) t) := by rfl

/-- Characterization of `MeasureTheory.IsABVolterraGlobalSolution`. -/
@[simp, grind =] theorem isABVolterraGlobalSolution_iff {α B : ℝ} {F : E → E} {x₀ : E}
    {x : ℝ → E} : IsABVolterraGlobalSolution α B F x₀ x ↔
      ContinuousOn x (Ici 0) ∧ ∀ t ≥ 0, x t = x₀ + abIntegral α B 0 (F ∘ x) t := by rfl

/-- Any equilibrium $x^*$ with $F(x^*) = 0$ defines a constant global AB Volterra solution. -/
theorem isABVolterraGlobalSolution_const_of_eq_zero (α B : ℝ) {F : E → E} {xStar : E}
    (hF0 : F xStar = 0) : IsABVolterraGlobalSolution α B F xStar (fun _ ↦ xStar) :=
  ⟨continuousOn_const, fun _ _ ↦ by
    rw [show F ∘ (fun _ : ℝ ↦ xStar) = 0 from funext fun _ ↦ hF0, abIntegral_zero, add_zero]⟩

/-- Every $C^1$ solution of $\prescript{\mathrm{ABC}}{0}D^\alpha x = F \circ x$ is global AB. -/
theorem isABVolterraGlobalSolution_of_abcDeriv [CompleteSpace E] {α B : ℝ} (hα0 : 0 < α) (hα1 : α
    < 1) (hB : B ≠ 0) {F : E → E} {x : ℝ → E} (hx_cont : ContinuousOn x (Ici 0)) (hx_diff : ∀ s >
    0, DifferentiableAt ℝ x s) (hx_deriv : ContinuousOn (deriv x) (Ici 0)) (habc : ∀ t ≥ 0,
    abcDeriv α B 0 x t = F (x t)) : IsABVolterraGlobalSolution α B F (x 0) x := by
  refine ⟨hx_cont, fun t ht ↦ ?_⟩
  have hinv := abIntegral_abcDeriv hα0 hα1 hB
    (hx_cont.mono (Icc_subset_Ici_self : Icc 0 (t + 1) ⊆ Ici 0)) (fun s hs ↦ hx_diff s hs.1)
    (hx_deriv.mono (Icc_subset_Ici_self : Icc 0 (t + 1) ⊆ Ici 0)) ⟨ht, by linarith⟩
  rw [abIntegral_congr (g := F ∘ x) (habc t ht) fun s hs ↦ habc s hs.1.le] at hinv
  rw [← sub_add_cancel (x t) (x 0), ← hinv]; abel

/-- Local Lyapunov and asymptotic stability of $x^*$ for the AB Volterra system of $F$. -/
def IsLocallyAsymptoticallyStableAB (α B : ℝ) (F : E → E) (xStar : E) : Prop := F xStar = 0 ∧ (∀ ε
  > 0, ∃ δ > 0, ∀ x₀ : E, ‖x₀ - xStar‖ < δ → ∃ x : ℝ → E, IsABVolterraGlobalSolution α B F x₀ x ∧
  ∀ t ≥ 0, ‖x t - xStar‖ < ε) ∧ (∃ r₀ > 0, ∃ δ₀ > 0, (∀ x₀ : E, ‖x₀ - xStar‖ < δ₀ → ∃ x : ℝ → E,
  IsABVolterraGlobalSolution α B F x₀ x ∧ (∀ t ≥ 0, ‖x t - xStar‖ ≤ r₀) ∧ Tendsto (fun t ↦ ‖x t -
  xStar‖) atTop (𝓝 0)) ∧ (∀ (x₀ : E) (x : ℝ → E), ‖x₀ - xStar‖ < δ₀ → IsABVolterraGlobalSolution α
  B F x₀ x → (∀ t ≥ 0, ‖x t - xStar‖ ≤ r₀) → Tendsto (fun t ↦ ‖x t - xStar‖) atTop (𝓝 0)))

/-- Definitional unfolding of `MeasureTheory.IsLocallyAsymptoticallyStableAB`. -/
theorem isLocallyAsymptoticallyStableAB_def (α B : ℝ) (F : E → E) (xStar : E) :
    IsLocallyAsymptoticallyStableAB α B F xStar = (F xStar = 0 ∧ (∀ ε > 0, ∃ δ > 0, ∀ x₀ : E, ‖x₀
    - xStar‖ < δ → ∃ x : ℝ → E, IsABVolterraGlobalSolution α B F x₀ x ∧ ∀ t ≥ 0, ‖x t - xStar‖ <
    ε) ∧ (∃ r₀ > 0, ∃ δ₀ > 0, (∀ x₀ : E, ‖x₀ - xStar‖ < δ₀ → ∃ x : ℝ → E,
    IsABVolterraGlobalSolution α B F x₀ x ∧ (∀ t ≥ 0, ‖x t - xStar‖ ≤ r₀) ∧ Tendsto (fun t ↦ ‖x t
    - xStar‖) atTop (𝓝 0)) ∧ (∀ (x₀ : E) (x : ℝ → E), ‖x₀ - xStar‖ < δ₀ →
    IsABVolterraGlobalSolution α B F x₀ x → (∀ t ≥ 0, ‖x t - xStar‖ ≤ r₀) → Tendsto (fun t ↦ ‖x t
    - xStar‖) atTop (𝓝 0)))) := by rfl

/-- Characterization of `MeasureTheory.IsLocallyAsymptoticallyStableAB`. -/
@[simp] theorem isLocallyAsymptoticallyStableAB_iff {α B : ℝ} {F : E → E} {xStar : E} :
    IsLocallyAsymptoticallyStableAB α B F xStar ↔ F xStar = 0 ∧ (∀ ε > 0, ∃ δ > 0, ∀ x₀ : E, ‖x₀ -
    xStar‖ < δ → ∃ x : ℝ → E, IsABVolterraGlobalSolution α B F x₀ x ∧ ∀ t ≥ 0, ‖x t - xStar‖ < ε)
    ∧ (∃ r₀ > 0, ∃ δ₀ > 0, (∀ x₀ : E, ‖x₀ - xStar‖ < δ₀ → ∃ x : ℝ → E, IsABVolterraGlobalSolution
    α B F x₀ x ∧ (∀ t ≥ 0, ‖x t - xStar‖ ≤ r₀) ∧ Tendsto (fun t ↦ ‖x t - xStar‖) atTop (𝓝 0)) ∧ (∀
    (x₀ : E) (x : ℝ → E), ‖x₀ - xStar‖ < δ₀ → IsABVolterraGlobalSolution α B F x₀ x → (∀ t ≥ 0, ‖x
    t - xStar‖ ≤ r₀) → Tendsto (fun t ↦ ‖x t - xStar‖) atTop (𝓝 0))) := by rfl

/-- **Quantitative local existence, tube uniqueness, and decay for nonlinear AB systems.** -/
theorem exists_abVolterra_local_asymptotic_stability [FiniteDimensional ℝ E] {α B : ℝ} (hα0 : 0 <
    α) (hα1 : α < 1) (hB : 0 < B) {F : E → E} {xStar : E} (hF0 : F xStar = 0) (hF_diff :
    ContDiffAt ℝ 1 F xStar) (hHurwitz : (fderiv ℝ F xStar).IsHurwitzStable) : ∃ r₀ > 0, ∃ δ₀ > 0,
    ∃ K > 0, (∀ x₀ : E, ‖x₀ - xStar‖ < δ₀ → ∃ x : ℝ → E, IsABVolterraGlobalSolution α B F x₀ x ∧
    (∀ t ≥ 0, ‖x t - xStar‖ ≤ K * ‖x₀ - xStar‖) ∧ (∀ t ≥ 0, ‖x t - xStar‖ ≤ r₀) ∧ Tendsto (fun t ↦
    ‖x t - xStar‖) atTop (𝓝 0)) ∧ (∀ (x₀ : E) (x₁ x₂ : ℝ → E), ‖x₀ - xStar‖ < δ₀ →
    IsABVolterraGlobalSolution α B F x₀ x₁ → (∀ t ≥ 0, ‖x₁ t - xStar‖ ≤ r₀) →
    IsABVolterraGlobalSolution α B F x₀ x₂ → (∀ t ≥ 0, ‖x₂ t - xStar‖ ≤ r₀) → EqOn x₁ x₂ (Ici 0))
    := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let A : E →L[ℝ] E := fderiv ℝ F xStar; let R : E →L[ℝ] E := hHurwitz.abResolvent hα1 hB
  let M : E →L[ℝ] E := hHurwitz.abGenerator hα1 hB
  have hM : M.IsHurwitzStable := hHurwitz.isHurwitzStable_abGenerator hα0 hα1 hB
  obtain ⟨C₁, hC₁_pos, hC₁_bd⟩ := hM.exists_norm_mittagLefflerOne_le hα0 hα1
  have hml1_tend := hM.tendsto_mittagLefflerOne_zero hα0 hα1
  have hG_nn : 0 ≤ abGain α B R M := by
    have := div_nonneg (sub_pos.mpr hα1).le hB.le; have := div_nonneg hα0.le hB.le
    have : 0 ≤ ∫ u in Ioi 0, u ^ (α - 1) * ‖mittagLeffler α α (u ^ α • M)‖ := setIntegral_nonneg
      measurableSet_Ioi fun _ (hu : 0 < _) ↦ mul_nonneg (Real.rpow_nonneg hu.le _) (norm_nonneg _)
    dsimp [abGain]; positivity
  let L_op : ℝ := abGain α B R M + 1; have hL_op_pos : 0 < L_op := by positivity
  let η : ℝ := 1 / (2 * L_op); have hη_pos : 0 < η := by positivity
  have hlip_half : abGain α B R M * η ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη_pos.le).trans_eq
      (by change L_op * (1 / (2 * L_op)) = 1 / 2; field_simp [hL_op_pos.ne'])
  obtain ⟨r₀, hr₀, _, hg_cont, hg_lip⟩ := exists_lipschitz_rem hF0 hF_diff hη_pos
  let g : E → E := fun y ↦ F (xStar + y) - A y; have hg0 : g 0 = 0 := by simp [g, hF0]
  have hg_norm : ∀ y ∈ Metric.closedBall (0 : E) r₀, ‖g y‖ ≤ η * ‖y‖ := fun y hy ↦ by
    have h : ‖g y - g 0‖ ≤ η * ‖y - 0‖ := hg_lip y hy 0 (Metric.mem_closedBall_self hr₀.le)
    rwa [hg0, sub_zero, sub_zero] at h
  have hml1_bd : ∀ (v : E) (t : ℝ), 0 ≤ t →
      ‖mittagLefflerOne α (t ^ α • M) (R v)‖ ≤ C₁ * ‖R‖ * ‖v‖ := fun v t ht ↦ by
    have hml := (hC₁_bd t ht).trans (div_le_self hC₁_pos.le (by linarith [Real.rpow_nonneg ht α]))
    exact (((mittagLefflerOne α (t ^ α • M)).le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      (R.le_opNorm v) (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right hml
        (by positivity)))).trans_eq (by ring)
  have hnl_iff : ∀ (x₀ : E) {T : ℝ} (hT : 0 ≤ T) {y : ℝ → E} (hy : ContinuousOn y (Icc 0 T)) (hyr
      : ∀ s ∈ Icc 0 T, ‖y s‖ ≤ r₀), (∀ s ∈ Icc 0 T, xStar + y s = x₀ + abIntegral α B 0 (F ∘ fun u
      ↦ xStar + y u) s) ↔ ∀ s ∈ Icc 0 T, y s = mittagLefflerOne α (s ^ α • M) (R (x₀ - xStar)) +
      abForcing α B R M (fun u ↦ g (y u)) s := fun x₀ {T} hT {y} hy hyr ↦ by
    have hgy : ContinuousOn (fun u ↦ g (y u)) (Icc 0 T) := hg_cont.comp hy fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hyr s hs
    refine (forall₂_congr fun s _ ↦ ?_).trans ((abVolterra_linear_iff hα0 hα1 hB hT hHurwitz
      (x₀ - xStar) hy hgy).trans (forall₂_congr fun s _ ↦ by
        dsimp only [abForcing, mlConv]; rw [← add_assoc]))
    rw [show (F ∘ fun u ↦ xStar + y u) = fun u ↦ (fderiv ℝ F xStar) (y u) + g (y u) from
      funext fun u ↦ by dsimp only [Function.comp_apply, g, A]; abel]
    exact ⟨fun h ↦ by rw [← add_sub_cancel_left xStar (y s), h]; abel, fun h ↦ by rw [h]; abel⟩
  let M₀ : ℝ := C₁ * ‖R‖ + 1; let δ₀ : ℝ := r₀ / (2 * M₀); have hM₀_pos : 0 < M₀ := by positivity
  refine ⟨r₀, hr₀, δ₀, div_pos hr₀ (by positivity), 2 * M₀, by positivity,
    fun x₀ hx₀ ↦ ?_, fun x₀ x₁ x₂ _ hx₁ hr₁ hx₂ hr₂ T (hT : 0 ≤ T) ↦ ?_⟩
  · let y₀ : E := x₀ - xStar; have hcoe := @BoundedContinuousFunction.coe_ofNormedAddCommGroup
    have hy₀_bd : C₁ * ‖R‖ * ‖y₀‖ ≤ r₀ / 2 := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      zero_le_one) (norm_nonneg y₀)).trans ((mul_le_mul_of_nonneg_left hx₀.le hM₀_pos.le).trans_eq
          (by change M₀ * (r₀ / (2 * M₀)) = r₀ / 2; field_simp [hM₀_pos.ne']))
    let S₀ : Set (BoundedContinuousFunction ℝ E) := {z | ‖z‖ ≤ r₀ ∧ Tendsto z atTop (𝓝 0)}
    have : CompleteSpace S₀ := (isClosed_ball_vanishing r₀).completeSpace_coe
    let zeroS : S₀ := ⟨0, by simp [hr₀.le], tendsto_const_nhds.congr fun _ ↦ by simp⟩
    have : Nonempty S₀ := ⟨zeroS⟩
    let Φ_raw : (ℝ → E) → ℝ → E := fun w t ↦
      mittagLefflerOne α (t ^ α • M) (R y₀) + abForcing α B R M (g ∘ w) t
    have hz_ball : ∀ z : S₀, ∀ t : ℝ, z.1 t ∈ Metric.closedBall (0 : E) r₀ := fun z t ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (z.1.norm_coe_le_norm t).trans z.2.1
    have hΦ_S : ∀ z : S₀, ContinuousOn (Φ_raw z.1) (Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → ‖Φ_raw z.1 t‖ ≤ r₀) ∧ Tendsto (Φ_raw z.1) atTop (𝓝 0) := fun z ↦ by
      have hgz_cont : ContinuousOn (g ∘ z.1) (Ici 0) :=
        hg_cont.comp z.1.continuous.continuousOn fun t _ ↦ hz_ball z t
      have hgz_zero : Tendsto (g ∘ z.1) atTop (𝓝 0) := squeeze_zero_norm'
        (Eventually.of_forall fun t ↦ hg_norm _ (hz_ball z t)) (by
          simpa only [Function.comp_apply, mul_zero] using
            (tendsto_norm_zero.comp z.2.2).const_mul η)
      obtain ⟨hf_cont, hf_bd, hf_tend⟩ := abForcing_ici_props hα0 hα1 hM hB
        (mul_nonneg hη_pos.le hr₀.le) R hgz_cont fun t _ ↦ (hg_norm _ (hz_ball z t)).trans
          (mul_le_mul_of_nonneg_left ((z.1.norm_coe_le_norm t).trans z.2.1) hη_pos.le)
      have ht1_cont : ContinuousOn (fun t : ℝ ↦ mittagLefflerOne α (t ^ α • M) (R y₀)) (Ici 0) := by
        simp_rw [mittagLefflerOne_def]
        exact ContinuousOn.clm_apply (continuousOn_ml_rpow hα0 zero_lt_one M) continuousOn_const
      have ht1_zero : Tendsto (fun t : ℝ ↦ mittagLefflerOne α (t ^ α • M) (R y₀)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, map_zero] using
          ((ContinuousLinearMap.apply ℝ E (R y₀)).continuous.tendsto 0).comp hml1_tend
      refine ⟨ht1_cont.add hf_cont, fun t ht ↦ (norm_add_le _ _).trans
        ((add_le_add (hml1_bd y₀ t ht) ((hf_bd t ht).trans_eq (mul_assoc _ _ _).symm)).trans
          (by linarith [hy₀_bd, mul_le_mul_of_nonneg_right hlip_half hr₀.le])),
        by simpa only [add_zero] using ht1_zero.add (hf_tend hgz_zero)⟩
    let Φ : S₀ → S₀ := fun z ↦ ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun s : ℝ ↦ Φ_raw
      z.1 (max s 0)) ((hΦ_S z).1.comp_continuous (continuous_id.max continuous_const) fun _ ↦
      le_max_right _ _) r₀ (fun s ↦ (hΦ_S z).2.1 (max s 0) (le_max_right s 0)),
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hr₀.le _, (hΦ_S z).2.2.congr'
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; rw [hcoe, max_eq_left ht])⟩
    have hΦ_contract : ContractingWith (1 / 2 : ℝ≥0) Φ := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
      change dist (Φ z₁).1 (Φ z₂).1 ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist z₁.1 z₂.1
      rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun s ↦ ?_
      let ts : ℝ := max s 0; have hts : 0 ≤ ts := le_max_right s 0
      have hg₁_s := hg_cont.comp z₁.1.continuous.continuousOn
        fun u (_ : u ∈ Icc 0 ts) ↦ hz_ball z₁ u
      have hg₂_s := hg_cont.comp z₂.1.continuous.continuousOn
        fun u (_ : u ∈ Icc 0 ts) ↦ hz_ball z₂ u
      rw [hcoe, hcoe, dist_eq_norm]; dsimp only [Φ_raw]
      rw [(add_sub_add_left_eq_sub _ _ _).trans (abForcing_sub hα0 hα1 hM hts R hg₁_s hg₂_s)]
      refine (norm_abForcing_le hα0 hα1 hM hB hts
        (mul_nonneg hη_pos.le (dist_nonneg (x := z₁.1) (y := z₂.1))) R (hg₁_s.sub hg₂_s)
        fun u _ ↦ (hg_lip _ (hz_ball z₁ u) _ (hz_ball z₂ u)).trans (mul_le_mul_of_nonneg_left
          (by simpa [dist_eq_norm] using (z₁.1 - z₂.1).norm_coe_le_norm u) hη_pos.le)).trans
        ((by ring : _ = (abGain α B R M * η) * dist z₁.1 z₂.1).trans_le
          (mul_le_mul_of_nonneg_right hlip_half dist_nonneg))
    let zFix : S₀ := hΦ_contract.fixedPoint Φ
    have hzFix_eq : Φ zFix = zFix := hΦ_contract.fixedPoint_isFixedPt
    have hzFix_norm : ‖zFix.1‖ ≤ 2 * M₀ * ‖y₀‖ := by
      have hdist := hΦ_contract.dist_fixedPoint_le zeroS
      have hΦ0 : ‖(Φ zeroS).1‖ ≤ M₀ * ‖y₀‖ :=
        (BoundedContinuousFunction.norm_le (by positivity)).mpr fun s ↦ by
          rw [hcoe]; have hzero_g : g ∘ zeroS.1 = 0 := funext fun _ ↦ hg0
          dsimp only [Φ_raw, abForcing, mlConv]; simp only [hzero_g, Pi.zero_apply, map_zero,
            smul_zero, intervalIntegral.integral_zero, add_zero]
          exact (hml1_bd y₀ (max s 0) (le_max_right s 0)).trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg y₀))
      simp only [Subtype.dist_eq, zeroS, dist_zero_left, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat,
        show ‖(Φ zeroS).1‖ / (1 - (1 / 2 : ℝ)) = 2 * ‖(Φ zeroS).1‖ by ring] at hdist; linarith
    let x : ℝ → E := fun t ↦ xStar + zFix.1 t
    have hx_sub : ∀ t : ℝ, x t - xStar = zFix.1 t := fun _ ↦ add_sub_cancel_left _ _
    refine ⟨x, ⟨continuousOn_const.add zFix.1.continuous.continuousOn, fun t ht ↦ ?_⟩,
      fun t _ ↦ by rw [hx_sub]; exact (zFix.1.norm_coe_le_norm t).trans hzFix_norm,
      fun t _ ↦ by rw [hx_sub]; exact (zFix.1.norm_coe_le_norm t).trans zFix.2.1,
      (tendsto_norm_zero.comp zFix.2.2).congr fun t ↦ by rw [Function.comp_apply, hx_sub]⟩
    refine (hnl_iff x₀ ht zFix.1.continuous.continuousOn
      (fun s _ ↦ (zFix.1.norm_coe_le_norm s).trans zFix.2.1)).mpr (fun s hs ↦ ?_) t ⟨ht, le_rfl⟩
    have happ := (congrArg (fun u : S₀ ↦ u.1 s) hzFix_eq).symm
    dsimp only [Φ] at happ; rw [hcoe] at happ; dsimp only [Φ_raw] at happ
    rwa [max_eq_left hs.1] at happ
  · have hprep : ∀ {x : ℝ → E}, IsABVolterraGlobalSolution α B F x₀ x →
        (∀ s ≥ 0, ‖x s - xStar‖ ≤ r₀) → let y : ℝ → E := fun s ↦ x s - xStar
        ContinuousOn y (Icc 0 T) ∧ ContinuousOn (fun u ↦ g (y u)) (Icc 0 T) ∧
          ∀ s ∈ Icc 0 T, y s = mittagLefflerOne α (s ^ α • M) (R (x₀ - xStar)) +
            abForcing α B R M (fun u ↦ g (y u)) s := fun {x} hx hr ↦ by
      have hyc : ContinuousOn (fun s ↦ x s - xStar) (Icc 0 T) :=
        (hx.1.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0)).sub continuousOn_const
      refine ⟨hyc, hg_cont.comp hyc fun s hs ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hr s hs.1,
        (hnl_iff x₀ hT hyc fun s hs ↦ hr s hs.1).mp fun s hs ↦ by
          simpa only [add_sub_cancel] using hx.2 s hs.1⟩
    let y₁ : ℝ → E := fun s ↦ x₁ s - xStar; let y₂ : ℝ → E := fun s ↦ x₂ s - xStar
    obtain ⟨hy₁_cont, hgy₁_cont, hy₁_eq⟩ := hprep hx₁ hr₁
    obtain ⟨hy₂_cont, hgy₂_cont, hy₂_eq⟩ := hprep hx₂ hr₂
    obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩
      ((hy₁_cont.sub hy₂_cont).norm)
    let M_T : ℝ := ‖y₁ t_max - y₂ t_max‖
    have hM_T_bd : ∀ s ∈ Icc 0 T, ‖y₁ s - y₂ s‖ ≤ M_T := fun s hs ↦ isMaxOn_iff.mp hmax s hs
    have hM_T_half : M_T ≤ (1 / 2) * M_T := by
      have heq := ((congrArg₂ (· - ·) (hy₁_eq t_max ht_max) (hy₂_eq t_max ht_max)).trans
        (add_sub_add_left_eq_sub _ _ _)).trans (abForcing_sub hα0 hα1 hM ht_max.1 R
          (hgy₁_cont.mono (Icc_subset_Icc_right ht_max.2))
          (hgy₂_cont.mono (Icc_subset_Icc_right ht_max.2)))
      have h1 : M_T ≤ abGain α B R M * (η * M_T) := by
        change ‖y₁ t_max - y₂ t_max‖ ≤ _; rw [heq]
        exact norm_abForcing_le hα0 hα1 hM hB ht_max.1 (mul_nonneg hη_pos.le (norm_nonneg _)) R
          ((hgy₁_cont.sub hgy₂_cont).mono (Icc_subset_Icc_right ht_max.2)) fun s hs ↦
            (hg_lip (y₁ s) (by rw [Metric.mem_closedBall, dist_zero_right]; exact hr₁ s hs.1)
              (y₂ s) (by rw [Metric.mem_closedBall, dist_zero_right]; exact hr₂ s hs.1)).trans
              (mul_le_mul_of_nonneg_left (hM_T_bd s ⟨hs.1, hs.2.trans ht_max.2⟩) hη_pos.le)
      exact h1.trans ((by ring : _ = (abGain α B R M * η) * M_T).trans_le
        (mul_le_mul_of_nonneg_right hlip_half (norm_nonneg _)))
    have hM_T_zero : M_T = 0 := by linarith [norm_nonneg (y₁ t_max - y₂ t_max)]
    have hyT_zero : y₁ T - y₂ T = 0 := norm_eq_zero.mp
      (le_antisymm ((hM_T_bd T ⟨hT, le_rfl⟩).trans_eq hM_T_zero) (norm_nonneg _))
    exact sub_eq_zero.mp ((by dsimp only [y₁, y₂]; abel : x₁ T - x₂ T = y₁ T - y₂ T).trans hyT_zero)

/-- **Lyapunov and local asymptotic stability by Hurwitz linearization for AB systems.** -/
theorem isLocallyAsymptoticallyStableAB_of_fderiv_isHurwitzStable [FiniteDimensional ℝ E] {α B :
    ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) {F : E → E} {xStar : E} (hF0 : F xStar = 0)
    (hF_diff : ContDiffAt ℝ 1 F xStar) (hHurwitz : (fderiv ℝ F xStar).IsHurwitzStable) :
    IsLocallyAsymptoticallyStableAB α B F xStar := by
  obtain ⟨r₀, hr₀, δ₀, hδ₀, K, hK, hex, huniq⟩ :=
    exists_abVolterra_local_asymptotic_stability hα0 hα1 hB hF0 hF_diff hHurwitz
  refine ⟨hF0, fun ε hε ↦ ⟨min δ₀ (ε / (K + 1)), lt_min hδ₀ (div_pos hε (by positivity)),
    fun x₀ hx₀ ↦ ?_⟩, r₀, hr₀, δ₀, hδ₀, fun x₀ hx₀ ↦ ?_, fun x₀ x hx₀ hx_sol hx_r ↦ ?_⟩
  · obtain ⟨x, hx_sol, hx_K, _, _⟩ := hex x₀ (hx₀.trans_le (min_le_left _ _))
    exact ⟨x, hx_sol, fun t ht ↦ ((hx_K t ht).trans (mul_le_mul_of_nonneg_right (by linarith)
      (norm_nonneg _))).trans_lt ((mul_lt_mul_of_pos_left (hx₀.trans_le (min_le_right _ _))
        (by positivity)).trans_eq (mul_div_cancel₀ ε (by positivity)))⟩
  · obtain ⟨x, hx_sol, _, hx_r, hx_tend⟩ := hex x₀ hx₀; exact ⟨x, hx_sol, hx_r, hx_tend⟩
  · obtain ⟨x_can, hx_can_sol, _, hx_can_r, hx_can_tend⟩ := hex x₀ hx₀
    have heq := huniq x₀ x x_can hx₀ hx_sol hx_r hx_can_sol hx_can_r
    exact hx_can_tend.congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; rw [heq ht])

/-- Linear damping sanity theorem: for $\mu > 0$, $0$ is asymptotically stable for $-\mu I$. -/
theorem isLocallyAsymptoticallyStableAB_neg_smul_id [FiniteDimensional ℝ E] {α B μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hμ : 0 < μ) :
    IsLocallyAsymptoticallyStableAB α B (fun x : E ↦ -μ • x) 0 := by
  let L : E →L[ℝ] E := μ • (-ContinuousLinearMap.id ℝ E)
  rw [show (fun x : E ↦ -μ • x) = L from funext fun x ↦ by simp [L, neg_smul]]
  refine isLocallyAsymptoticallyStableAB_of_fderiv_isHurwitzStable hα0 hα1 hB
    (map_zero L) L.contDiff.contDiffAt ?_; rw [L.fderiv]
  have hneg := ContinuousLinearMap.isHurwitzStable_neg_id (E := E)
  have hu : (hneg.isUnit_one_sub_smul le_rfl).unit = 1 :=
    Units.ext ((hneg.isUnit_one_sub_smul le_rfl).unit_spec.trans (by simp))
  simpa [L, hu] using hneg.smul_inv_one_sub_smul_mul hμ le_rfl
end NonlinearABStability
end MeasureTheory

namespace Matrix
/-- **Matrix Jacobian criterion for local asymptotic stability of nonlinear AB systems.** -/
theorem IsHurwitzStable.isLocallyAsymptoticallyStableAB {ι : Type*} [Fintype ι] [DecidableEq ι] {J
    : Matrix ι ι ℝ} (hJ : J.IsHurwitzStable) {α B : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) {F
    : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {xStar : EuclideanSpace ℝ ι} (hF0 : F xStar = 0)
    (hF_diff : ContDiffAt ℝ 1 F xStar) (hfderiv : fderiv ℝ F xStar = Matrix.toEuclideanCLM (𝕜 :=
    ℝ) J) : MeasureTheory.IsLocallyAsymptoticallyStableAB α B F xStar := by
  refine MeasureTheory.isLocallyAsymptoticallyStableAB_of_fderiv_isHurwitzStable hα0 hα1 hB
    hF0 hF_diff ?_; rwa [hfderiv, Matrix.isHurwitzStable_toEuclideanCLM_iff]
end Matrix
end
