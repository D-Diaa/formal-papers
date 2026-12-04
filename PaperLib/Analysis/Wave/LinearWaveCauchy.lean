/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.LinearForwardMap

import PaperLib.Analysis.Wave.CausalSupport
import PaperLib.Analysis.Wave.CubicProductAlgebra
import PaperLib.Analysis.Wave.FreeWaveFourier
import PaperLib.Analysis.Wave.SpacetimeCompleteness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.CauSeqFilter

/-!
# Linear Variable-Coefficient Wave Cauchy Problem via Volterra Picard Iteration

This module solves the whole-space inhomogeneous variable-coefficient wave Cauchy problem
`(□ + V) u = F`, `u(0) = ∂_t u(0) = 0` on `(0, T) × ℝ³` under standard Lean axioms for every
`0 < T`, `2 ≤ s`, smooth potential `V ∈ C^∞(ℝ^{1+3})` bounded in `C^s` on
`spacetimeCylinderCompact T (R + T)`, and active source `F : TauCeti.obsSourceSubmodule R s T`:

1. **Causal Cone Submodule (`HyperbolicWave.causalConeSubmodule`)**:
   packages the closed Banach subspace of `TauCeti.obsSourceSubmodule (R + T) s T` consisting of
   fields vanishing continuously outside the speed-`1` forward light cone `‖x‖ ≤ R + t` on `[0, T]`.
2. **Weighted Bielecki Norm Contraction & Picard Existence
   (`HyperbolicWave.exists_isLinearWaveSolution_norm_le`)**:
   recovers `u = freeWaveDuhamel s T F - freeWaveDuhamel s T (V · u)` via Picard iteration in the
   weighted norm `∑_{k = 0}^s μ^k sup_{t ∈ [0, T]} e^{-λ t} ‖∂_t^k u(t)‖_{H^{s-k}(ℝ³)}`, with
   moving-ball causal cone invariance and an explicit linear energy constant `C_lin(T, M_V, s) > 0`.

## Main declarations

* `HyperbolicWave.causalConeSubmodule`
* `HyperbolicWave.mem_causalConeSubmodule_iff`
* `HyperbolicWave.isClosed_causalConeSubmodule`
* `HyperbolicWave.completeSpace_causalConeSubmodule`
* `HyperbolicWave.exists_isLinearWaveSolution_norm_le`

## Source correspondence

* L. C. Evans, *Partial Differential Equations*, 2nd ed. (AMS, 2010), §7.2.
* J. Rauch, *Hyperbolic Partial Differential Equations and Geometric Optics* (AMS, 2012), Ch. 4.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal

namespace HyperbolicWave

local instance instFactOneLeTwoLinearWaveCauchy : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section CausalConeSubmodule

/-- Closed linear subspace of `TauCeti.obsSourceSubmodule (R + T) s T` consisting of fields whose
continuous representative vanishes outside the speed-`1` forward light cone `R + q.snd < ‖q.fst‖`
for all `q.snd ∈ [0, T]`. -/
def causalConeSubmodule (R : ℝ) {s : ℕ} (hs : 2 ≤ s) (T : ℝ) :
    Submodule ℝ (TauCeti.obsSourceSubmodule (R + T) s T) where
  carrier := {u | ∀ q : TauCeti.Spacetime3,
    q.snd ∈ Set.Icc 0 T → R + q.snd < ‖q.fst‖ → u.1.continuousRep hs q = 0}
  zero_mem' q _ _ := by
    change (0 : TauCeti.SpacetimeSobolev ⊤ s T).continuousRep hs q = 0
    rw [TauCeti.SpacetimeSobolev.zero_continuousRep, Pi.zero_apply]
  add_mem' {u v} hu hv q hqt hqx := by
    change (u.1 + v.1).continuousRep hs q = 0
    rw [TauCeti.SpacetimeSobolev.add_continuousRep, Pi.add_apply, hu q hqt hqx, hv q hqt hqx,
      add_zero]
  smul_mem' c {u} hu q hqt hqx := by
    change (c • u.1).continuousRep hs q = 0
    rw [TauCeti.SpacetimeSobolev.smul_continuousRep, Pi.smul_apply, smul_eq_mul, hu q hqt hqx,
      mul_zero]

/-- Membership characterization for `HyperbolicWave.causalConeSubmodule`. -/
@[simp, grind =]
theorem mem_causalConeSubmodule_iff {R : ℝ} {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    {u : TauCeti.obsSourceSubmodule (R + T) s T} :
    u ∈ causalConeSubmodule R hs T ↔
      ∀ q : TauCeti.Spacetime3,
        q.snd ∈ Set.Icc 0 T → R + q.snd < ‖q.fst‖ → u.1.continuousRep hs q = 0 :=
  Iff.rfl

private lemma continuous_obsSourceContinuousRep (R : ℝ) {s : ℕ} (hs : 2 ≤ s) (T : ℝ)
    (q : TauCeti.Spacetime3) :
    Continuous (fun u : TauCeti.obsSourceSubmodule (R + T) s T ↦ u.1.continuousRep hs q) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  let emb :=
    TauCeti.Wkp.toZeroAtInfty (E := E3) (k := 2) TauCeti.SpacetimeSobolev.finrank_E3_lt_four
  refine ⟨ε / (‖emb‖ + 1), div_pos hε (by positivity), fun v huv ↦ ?_⟩
  rw [Real.dist_eq, ← Pi.sub_apply, ← TauCeti.SpacetimeSobolev.sub_continuousRep]
  have hle := (v.1 - u.1).abs_continuousRep_le hs q
  have hnorm : ‖v.1 - u.1‖ = dist v u := by
    change ‖v - u‖ = dist v u
    rw [dist_eq_norm v u]
  have hle' : |(v.1 - u.1).continuousRep hs q| ≤ ‖emb‖ * dist v u := by
    simpa only [emb, hnorm] using hle
  have hlt : ‖emb‖ * dist v u < (‖emb‖ + 1) * (ε / (‖emb‖ + 1)) := by
    rcases eq_or_lt_of_le (norm_nonneg emb) with h0 | hpos
    · rw [← h0, zero_mul, zero_add, one_mul, div_one]
      exact hε
    · exact (mul_lt_mul_of_pos_left huv hpos).trans
        (mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε (by positivity)))
  exact hle'.trans_lt (hlt.trans_eq (mul_div_cancel₀ ε (by positivity)))

/-- Closedness of `causalConeSubmodule R hs T` inside `obsSourceSubmodule (R + T) s T`. -/
theorem isClosed_causalConeSubmodule (R : ℝ) {s : ℕ} (hs : 2 ≤ s) (T : ℝ) :
    IsClosed (causalConeSubmodule R hs T : Set (TauCeti.obsSourceSubmodule (R + T) s T)) := by
  have heq : (causalConeSubmodule R hs T : Set (TauCeti.obsSourceSubmodule (R + T) s T)) =
      ⋂ q ∈ {p : TauCeti.Spacetime3 | p.snd ∈ Set.Icc 0 T ∧ R + p.snd < ‖p.fst‖},
        (fun u : TauCeti.obsSourceSubmodule (R + T) s T ↦ u.1.continuousRep hs q) ⁻¹' {0} := by
    ext u
    simp only [SetLike.mem_coe, mem_causalConeSubmodule_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_ofPred, and_imp]
  rw [heq]
  exact isClosed_biInter fun q _ ↦ isClosed_singleton.preimage
    (continuous_obsSourceContinuousRep R hs T q)

/-- Banach completeness of `HyperbolicWave.causalConeSubmodule`. -/
theorem completeSpace_causalConeSubmodule (R : ℝ) {s : ℕ} (hs : 2 ≤ s) (T : ℝ) :
    CompleteSpace (causalConeSubmodule R hs T) :=
  @IsClosed.completeSpace_coe _ _ (completeSpace_obsSourceSubmodule (R + T) s T) _
    (isClosed_causalConeSubmodule R hs T)

end CausalConeSubmodule

section VolterraPicard

private def wkpLaplacianNormSum (s : ℕ) : ℝ :=
  ∑ j : Fin (s + 1), ∑ i : Fin (s + 1),
    if h : j.1 + 2 ≤ i.1 then ‖wkpLaplacianGeneral (E := E3) h‖ else 0

private lemma wkpLaplacianNormSum_nonneg (s : ℕ) : 0 ≤ wkpLaplacianNormSum s :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

private lemma norm_wkpLaplacianGeneral_le {s k : ℕ} (hk : k + 2 ≤ s) :
    ‖wkpLaplacianGeneral (E := E3) (by omega : s - (k + 2) + 2 ≤ s - k)‖ ≤
      wkpLaplacianNormSum s := by
  let hlap : s - (k + 2) + 2 ≤ s - k := by omega
  let j : Fin (s + 1) := ⟨s - (k + 2), by omega⟩
  let i : Fin (s + 1) := ⟨s - k, by omega⟩
  let f : Fin (s + 1) → ℝ := fun a ↦ ∑ b : Fin (s + 1),
    if h : a.1 + 2 ≤ b.1 then ‖wkpLaplacianGeneral (E := E3) h‖ else 0
  have hj_le : f j ≤ wkpLaplacianNormSum s :=
    Finset.single_le_sum (f := f)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j)
  let g : Fin (s + 1) → ℝ := fun b ↦
    if h : j.1 + 2 ≤ b.1 then ‖wkpLaplacianGeneral (E := E3) h‖ else 0
  have hi_le : g i ≤ f j :=
    Finset.single_le_sum (f := g) (fun _ _ ↦ by dsimp [g]; split_ifs <;> positivity)
      (Finset.mem_univ i)
  have hif : g i = ‖wkpLaplacianGeneral (E := E3) hlap‖ := by
    dsimp only [g]; exact dite_eq_left hlap
  exact hif ▸ hi_le.trans hj_le

private def volterraCcle (s : ℕ) : ℝ :=
  ‖(wkpToRealFracSobolevCLE (E := E3) s).symm.toContinuousLinearMap‖ *
    ‖(wkpToRealFracSobolevCLE (E := E3) s).toContinuousLinearMap‖

private lemma volterraCcle_nonneg (s : ℕ) : 0 ≤ volterraCcle s := by
  dsimp only [volterraCcle]; positivity

private def volterraCV (s : ℕ) (M_V : ℝ) : ℝ :=
  2 ^ (s + 1) * M_V

private lemma volterraCV_nonneg (s : ℕ) {M_V : ℝ} (hMV : 0 ≤ M_V) : 0 ≤ volterraCV s M_V := by
  dsimp only [volterraCV]; positivity

private def volterraMu (s : ℕ) (M_V : ℝ) : ℝ :=
  1 / (4 * ((s : ℝ) + 1) * (volterraCV s M_V + wkpLaplacianNormSum s + 1) + 2)

private lemma volterraMu_pos (s : ℕ) {M_V : ℝ} (hMV : 0 ≤ M_V) : 0 < volterraMu s M_V := by
  have hcv := volterraCV_nonneg s hMV
  have hl := wkpLaplacianNormSum_nonneg s
  dsimp only [volterraMu]
  positivity

private lemma volterraMu_le_one (s : ℕ) {M_V : ℝ} (hMV : 0 ≤ M_V) : volterraMu s M_V ≤ 1 := by
  have hcv := volterraCV_nonneg s hMV
  have hl := wkpLaplacianNormSum_nonneg s
  have hden : (1 : ℝ) ≤ 4 * ((s : ℝ) + 1) * (volterraCV s M_V + wkpLaplacianNormSum s + 1) + 2 := by
    nlinarith [show (0 : ℝ) ≤ (s : ℝ) by positivity]
  dsimp only [volterraMu]
  exact div_le_one_of_le₀ hden (by linarith)

private lemma volterraMu_sq_mul_CV_le (s : ℕ) {M_V : ℝ} (hMV : 0 ≤ M_V) :
    volterraMu s M_V ^ 2 * volterraCV s M_V ≤ 1 / (4 * ((s : ℝ) + 1)) := by
  let μ := volterraMu s M_V
  let C_V := volterraCV s M_V
  have hμ0 : 0 < μ := volterraMu_pos s hMV
  have hμ1 : μ ≤ 1 := volterraMu_le_one s hMV
  have hcv0 : 0 ≤ C_V := volterraCV_nonneg s hMV
  have hl0 := wkpLaplacianNormSum_nonneg s
  have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hsq_le : μ ^ 2 ≤ μ := by nlinarith
  have hden : 4 * ((s : ℝ) + 1) * C_V ≤
      4 * ((s : ℝ) + 1) * (C_V + wkpLaplacianNormSum s + 1) + 2 := by
    nlinarith
  have hmul : μ * C_V ≤ 1 / (4 * ((s : ℝ) + 1)) := by
    rw [show μ = 1 / (4 * ((s : ℝ) + 1) * (C_V + wkpLaplacianNormSum s + 1) + 2) from rfl,
      one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    linarith
  exact (mul_le_mul_of_nonneg_right hsq_le hcv0).trans hmul

private lemma volterraMu_sq_mul_lap_le (s : ℕ) {M_V : ℝ} (hMV : 0 ≤ M_V) :
    volterraMu s M_V ^ 2 * wkpLaplacianNormSum s ≤ 1 / 2 := by
  let μ := volterraMu s M_V
  let L_lap := wkpLaplacianNormSum s
  have hμ0 : 0 < μ := volterraMu_pos s hMV
  have hμ1 : μ ≤ 1 := volterraMu_le_one s hMV
  have hcv0 := volterraCV_nonneg s hMV
  have hl0 : 0 ≤ L_lap := wkpLaplacianNormSum_nonneg s
  have hsq_le : μ ^ 2 ≤ μ := by nlinarith
  have hden : 2 * L_lap ≤ 4 * ((s : ℝ) + 1) * (volterraCV s M_V + L_lap + 1) + 2 := by
    nlinarith [show (0 : ℝ) ≤ (s : ℝ) by positivity]
  have hmul : μ * L_lap ≤ 1 / 2 := by
    rw [show μ = 1 / (4 * ((s : ℝ) + 1) * (volterraCV s M_V + L_lap + 1) + 2) from rfl,
      one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    linarith
  exact (mul_le_mul_of_nonneg_right hsq_le hl0).trans hmul

private def volterraLambda (s : ℕ) (T M_V : ℝ) : ℝ :=
  max 1 (2 * ((s : ℝ) + 1) * volterraCcle s * (T + 1) * volterraCV s M_V + 1)

private lemma one_le_volterraLambda (s : ℕ) (T M_V : ℝ) : 1 ≤ volterraLambda s T M_V :=
  le_max_left 1 _

private lemma volterraCcle_mul_CV_div_lambda_le (s : ℕ) (T M_V : ℝ) :
    volterraCcle s * (T + 1) * volterraCV s M_V / volterraLambda s T M_V ≤
      1 / (2 * ((s : ℝ) + 1)) := by
  let lam := volterraLambda s T M_V
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one (one_le_volterraLambda s T M_V)
  have hle : 2 * ((s : ℝ) + 1) * volterraCcle s * (T + 1) * volterraCV s M_V ≤ lam :=
    le_trans (by linarith) (le_max_right 1 _)
  rw [div_le_div_iff₀ hlam (by positivity), one_mul]
  linarith

private lemma integral_exp_mul_le {lam : ℝ} (t : ℝ) (hlam : 0 < lam) :
    ∫ τ in (0 : ℝ)..t, Real.exp (lam * τ) ≤ Real.exp (lam * t) / lam := by
  have hd : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x ↦ Real.exp (lam * x) / lam) (Real.exp (lam * τ)) τ := fun τ _ ↦ by
    have h := ((Real.hasDerivAt_exp (lam * τ)).comp τ
      ((hasDerivAt_id' τ).const_mul lam)).div_const lam
    refine h.congr_deriv ?_
    simp only [mul_one]
    field_simp [hlam.ne']
  have hi : IntervalIntegrable (fun τ ↦ Real.exp (lam * τ)) volume 0 t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, mul_zero, Real.exp_zero]
  have hdiv : 0 ≤ 1 / lam := div_nonneg zero_le_one hlam.le
  linarith

private def sliceWeightedSupNat (lam : ℝ) {s : ℕ} {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (k : ℕ) (hk : k ≤ s) : ℝ :=
  sSup ((fun t ↦ Real.exp (-lam * t) * ‖u.slice k hk t‖) '' Set.Icc 0 T)

private lemma sliceWeightedSupNat_nonneg (lam : ℝ) {s : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (k : ℕ) (hk : k ≤ s) :
    0 ≤ sliceWeightedSupNat lam u k hk := by
  have hcont : ContinuousOn (fun t ↦ Real.exp (-lam * t) * ‖u.slice k hk t‖) (Set.Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (u.continuous_slice k hk).norm).continuousOn
  have hbdd : BddAbove ((fun t ↦ Real.exp (-lam * t) * ‖u.slice k hk t‖) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hmem : Real.exp (-lam * 0) * ‖u.slice k hk 0‖ ∈
      (fun t ↦ Real.exp (-lam * t) * ‖u.slice k hk t‖) '' Set.Icc 0 T :=
    ⟨0, ⟨le_rfl, hT⟩, rfl⟩
  exact (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)).trans (le_csSup hbdd hmem)

private lemma norm_slice_le_exp_mul_sliceWeightedSupNat (lam : ℝ) {s : ℕ} {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (k : ℕ) (hk : k ≤ s) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖u.slice k hk t‖ ≤ Real.exp (lam * t) * sliceWeightedSupNat lam u k hk := by
  have hcont : ContinuousOn (fun τ ↦ Real.exp (-lam * τ) * ‖u.slice k hk τ‖) (Set.Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (u.continuous_slice k hk).norm).continuousOn
  have hbdd : BddAbove ((fun τ ↦ Real.exp (-lam * τ) * ‖u.slice k hk τ‖) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hsup := le_csSup hbdd ⟨t, ht, rfl⟩
  have hmul := mul_le_mul_of_nonneg_left hsup (Real.exp_nonneg (lam * t))
  calc ‖u.slice k hk t‖
      = Real.exp (lam * t) * (Real.exp (-lam * t) * ‖u.slice k hk t‖) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (lam * t) * sliceWeightedSupNat lam u k hk := hmul

private def bieleckiNorm (μ lam : ℝ) {s : ℕ} {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) : ℝ :=
  ∑ k : Fin (s + 1), μ ^ k.1 * sliceWeightedSupNat lam u k.1 (Nat.lt_succ_iff.mp k.isLt)

private lemma bieleckiNorm_nonneg {μ lam : ℝ} (hμ : 0 ≤ μ) {s : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u : TauCeti.SpacetimeSobolev ⊤ s T) : 0 ≤ bieleckiNorm μ lam u :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hμ k.1)
    (sliceWeightedSupNat_nonneg lam hT u k.1 _)

private lemma bieleckiNorm_le_norm {μ lam : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hlam : 0 ≤ lam)
    {s : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : TauCeti.SpacetimeSobolev ⊤ s T) :
    bieleckiNorm μ lam u ≤ ‖u‖ := by
  rw [bieleckiNorm, TauCeti.SpacetimeSobolev.norm_eq_sum_Icc hT]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let hk := Nat.lt_succ_iff.mp k.isLt
  have hne : ((fun t ↦ Real.exp (-lam * t) * ‖u.slice k.1 hk t‖) '' Set.Icc 0 T).Nonempty :=
    ⟨_, 0, ⟨le_rfl, hT⟩, rfl⟩
  have hsup_le : sliceWeightedSupNat lam u k.1 hk ≤
      sSup ((fun t ↦ ‖u.slice k.1 hk t‖) '' Set.Icc 0 T) := by
    refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    have hexp : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hbdd : BddAbove ((fun τ ↦ ‖u.slice k.1 hk τ‖) '' Set.Icc 0 T) :=
      (isCompact_Icc.image_of_continuousOn
        ((u.continuous_slice k.1 hk).norm.continuousOn)).bddAbove
    exact (mul_le_of_le_one_left (norm_nonneg _) hexp).trans (le_csSup hbdd ⟨t, ht, rfl⟩)
  have hpow : μ ^ k.1 ≤ 1 := pow_le_one₀ hμ0 hμ1
  exact (mul_le_mul hpow hsup_le (sliceWeightedSupNat_nonneg lam hT u k.1 hk)
    zero_le_one).trans_eq (one_mul _)

private lemma norm_le_const_mul_bieleckiNorm {μ lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hlam : 0 ≤ lam) {s : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : TauCeti.SpacetimeSobolev ⊤ s T) :
    ‖u‖ ≤ (((s : ℝ) + 1) * (Real.exp (lam * T) / μ ^ s)) * bieleckiNorm μ lam u := by
  rw [TauCeti.SpacetimeSobolev.norm_eq_sum_Icc hT]
  have hterm : ∀ k : Fin (s + 1),
      sSup ((fun t ↦ ‖u.slice k.1 (Nat.lt_succ_iff.mp k.isLt) t‖) '' Set.Icc 0 T) ≤
        (Real.exp (lam * T) / μ ^ s) * bieleckiNorm μ lam u := fun k ↦ by
    let hk := Nat.lt_succ_iff.mp k.isLt
    refine csSup_le ⟨‖u.slice k.1 hk 0‖, 0, ⟨le_rfl, hT⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 := norm_slice_le_exp_mul_sliceWeightedSupNat lam u k.1 hk ht
    have h2 : Real.exp (lam * t) ≤ Real.exp (lam * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam)
    have hpow_k : 0 < μ ^ k.1 := pow_pos hμ0 k.1
    have hpow_le : μ ^ s ≤ μ ^ k.1 := pow_le_pow_of_le_one hμ0.le hμ1 hk
    have hinv_le : 1 / μ ^ k.1 ≤ 1 / μ ^ s :=
      one_div_le_one_div_of_le (pow_pos hμ0 s) hpow_le
    have hsingle : μ ^ k.1 * sliceWeightedSupNat lam u k.1 hk ≤ bieleckiNorm μ lam u :=
      Finset.single_le_sum (f := fun j : Fin (s + 1) ↦
        μ ^ j.1 * sliceWeightedSupNat lam u j.1 (Nat.lt_succ_iff.mp j.isLt))
        (fun j _ ↦ mul_nonneg (pow_nonneg hμ0.le j.1)
          (sliceWeightedSupNat_nonneg lam hT u j.1 _))
        (Finset.mem_univ k)
    calc ‖u.slice k.1 hk t‖
        ≤ Real.exp (lam * t) * sliceWeightedSupNat lam u k.1 hk := h1
      _ ≤ Real.exp (lam * T) * sliceWeightedSupNat lam u k.1 hk :=
          mul_le_mul_of_nonneg_right h2 (sliceWeightedSupNat_nonneg lam hT u k.1 hk)
      _ = (Real.exp (lam * T) / μ ^ k.1) * (μ ^ k.1 * sliceWeightedSupNat lam u k.1 hk) := by
          field_simp [hpow_k.ne']
      _ ≤ (Real.exp (lam * T) / μ ^ s) * bieleckiNorm μ lam u :=
          mul_le_mul (div_le_div_of_nonneg_left (Real.exp_nonneg _) (pow_pos hμ0 s) hpow_le)
            hsingle (mul_nonneg hpow_k.le (sliceWeightedSupNat_nonneg lam hT u k.1 hk))
            (div_nonneg (Real.exp_nonneg _) (pow_nonneg hμ0.le s))
  calc ∑ k : Fin (s + 1),
        sSup ((fun t ↦ ‖u.slice k.1 (Nat.lt_succ_iff.mp k.isLt) t‖) '' Set.Icc 0 T)
      ≤ ∑ _ : Fin (s + 1), (Real.exp (lam * T) / μ ^ s) * bieleckiNorm μ lam u :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (((s : ℝ) + 1) * (Real.exp (lam * T) / μ ^ s)) * bieleckiNorm μ lam u := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
        ring

private lemma bieleckiNorm_duhamel_obsSourceSmoothMul_le (R : ℝ) {T : ℝ} (hT : 0 < T) (s : ℕ)
    {V : TauCeti.Spacetime3 → ℝ} (hV : ContDiff ℝ ∞ V) {M_V : ℝ} (hMV : 0 ≤ M_V)
    (hbnd : TauCeti.HasCompactCkBound s (TauCeti.spacetimeCylinderCompact T (R + T)) M_V V)
    (w : TauCeti.obsSourceSubmodule (R + T) s T) :
    bieleckiNorm (volterraMu s M_V) (volterraLambda s T M_V)
        (freeWaveDuhamel s T (obsSourceSmoothMul (R + T) hT.le s hV w).1) ≤
      (1 / 2 : ℝ) * bieleckiNorm (volterraMu s M_V) (volterraLambda s T M_V) w.1 := by
  let μ := volterraMu s M_V
  let lam := volterraLambda s T M_V
  let C_cle := volterraCcle s
  let C_V := volterraCV s M_V
  let L_lap := wkpLaplacianNormSum s
  let α : ℝ := 1 / (2 * ((s : ℝ) + 1))
  let T_mul := obsSourceSmoothMul (R + T) hT.le s hV
  let G : TauCeti.SpacetimeSobolev ⊤ s T := (T_mul w).1
  let u : TauCeti.SpacetimeSobolev ⊤ s T := freeWaveDuhamel s T G
  have hμ0 : 0 < μ := volterraMu_pos s hMV
  have hμ1 : μ ≤ 1 := volterraMu_le_one s hMV
  have hlam1 : 1 ≤ lam := one_le_volterraLambda s T M_V
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hCcle0 : 0 ≤ C_cle := volterraCcle_nonneg s
  have hCV0 : 0 ≤ C_V := volterraCV_nonneg s hMV
  have hL0 : 0 ≤ L_lap := wkpLaplacianNormSum_nonneg s
  have hBnn : 0 ≤ bieleckiNorm μ lam w.1 := bieleckiNorm_nonneg hμ0.le hT.le w.1
  have hmaxT : max 0 T = T := max_eq_right hT.le
  have hG_bound : ∀ (m : ℕ) (hm : m ≤ s) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) T),
      μ ^ m * ‖G.slice m hm τ‖ ≤ Real.exp (lam * τ) * C_V * bieleckiNorm μ lam w.1 := by
    intro m hm τ hτ
    have hsm := norm_slice_obsSourceSmoothMul_le (R + T) hT.le s hV hbnd w m hm τ
    have hsum_le : ∑ i : Fin (m + 1),
        μ ^ m * ‖w.1.slice i.1 (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hm) τ‖ ≤
        Real.exp (lam * τ) * bieleckiNorm μ lam w.1 := by
      have hterm : ∀ i : Fin (m + 1),
          μ ^ m * ‖w.1.slice i.1 (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hm) τ‖ ≤
            Real.exp (lam * τ) *
              (μ ^ i.1 * sliceWeightedSupNat lam w.1 i.1
                (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hm)) := fun i ↦ by
        let hi_le : i.1 ≤ m := Nat.lt_succ_iff.mp i.isLt
        let hi_s := Nat.le_trans hi_le hm
        have hslice := norm_slice_le_exp_mul_sliceWeightedSupNat lam w.1 i.1 hi_s hτ
        have hpow_le : μ ^ m ≤ μ ^ i.1 := pow_le_pow_of_le_one hμ0.le hμ1 hi_le
        calc μ ^ m * ‖w.1.slice i.1 hi_s τ‖
            ≤ μ ^ i.1 * ‖w.1.slice i.1 hi_s τ‖ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
          _ ≤ μ ^ i.1 * (Real.exp (lam * τ) * sliceWeightedSupNat lam w.1 i.1 hi_s) :=
              mul_le_mul_of_nonneg_left hslice (pow_nonneg hμ0.le i.1)
          _ = Real.exp (lam * τ) * (μ ^ i.1 * sliceWeightedSupNat lam w.1 i.1 hi_s) := by ring
      have hsum_sub : ∑ i : Fin (m + 1),
            μ ^ i.1 * sliceWeightedSupNat lam w.1 i.1
              (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hm) ≤
          bieleckiNorm μ lam w.1 := by
        let F_term : ℕ → ℝ := fun j ↦
          if hj : j ≤ s then μ ^ j * sliceWeightedSupNat lam w.1 j hj else 0
        have hF_nn : ∀ j : ℕ, 0 ≤ F_term j := fun j ↦ by
          dsimp only [F_term]
          split_ifs with hj
          · exact mul_nonneg (pow_nonneg hμ0.le j) (sliceWeightedSupNat_nonneg lam hT.le w.1 j hj)
          · exact le_rfl
        have hl : ∑ i : Fin (m + 1), μ ^ i.1 * sliceWeightedSupNat lam w.1 i.1
              (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hm) =
            ∑ j ∈ Finset.range (m + 1), F_term j := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [F_term]
          split_ifs with hj
          · rfl
          · exact absurd (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hm) hj
        have hr : bieleckiNorm μ lam w.1 = ∑ j ∈ Finset.range (s + 1), F_term j := by
          rw [bieleckiNorm, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [F_term]
          split_ifs with hj
          · rfl
          · exact absurd (Nat.lt_succ_iff.mp j.isLt) hj
        rw [hl, hr]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : m + 1 ≤ s + 1))
          fun j _ _ ↦ hF_nn j
      calc ∑ i : Fin (m + 1),
            μ ^ m * ‖w.1.slice i.1 (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hm) τ‖
          ≤ ∑ i : Fin (m + 1), Real.exp (lam * τ) *
              (μ ^ i.1 * sliceWeightedSupNat lam w.1 i.1
                (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hm)) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = Real.exp (lam * τ) * ∑ i : Fin (m + 1),
              μ ^ i.1 * sliceWeightedSupNat lam w.1 i.1
                (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hm) := (Finset.mul_sum ..).symm
        _ ≤ Real.exp (lam * τ) * bieleckiNorm μ lam w.1 :=
            mul_le_mul_of_nonneg_left hsum_sub (Real.exp_nonneg _)
    calc μ ^ m * ‖G.slice m hm τ‖
        ≤ μ ^ m * (C_V * ∑ i : Fin (m + 1),
            ‖w.1.slice i.1 (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hm) τ‖) :=
          mul_le_mul_of_nonneg_left hsm (pow_nonneg hμ0.le m)
      _ = C_V * ∑ i : Fin (m + 1),
            μ ^ m * ‖w.1.slice i.1 (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hm) τ‖ := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
      _ ≤ C_V * (Real.exp (lam * τ) * bieleckiNorm μ lam w.1) :=
          mul_le_mul_of_nonneg_left hsum_le hCV0
      _ = Real.exp (lam * τ) * C_V * bieleckiNorm μ lam w.1 := by ring
  have hslice_ind : ∀ (k : ℕ) (hk : k ≤ s),
      μ ^ k * sliceWeightedSupNat lam u k hk ≤ α * bieleckiNorm μ lam w.1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hne : ((fun t ↦ Real.exp (-lam * t) * ‖u.slice k hk t‖) '' Set.Icc 0 T).Nonempty :=
        ⟨_, 0, ⟨le_rfl, hT.le⟩, rfl⟩
      rw [sliceWeightedSupNat]
      have hsup_le : sSup ((fun t ↦ Real.exp (-lam * t) * ‖u.slice k hk t‖) '' Set.Icc 0 T) ≤
          (α * bieleckiNorm μ lam w.1) / μ ^ k := by
        refine csSup_le hne ?_
        rintro _ ⟨t, ht, rfl⟩
        rw [le_div_iff₀ (pow_pos hμ0 k), mul_comm]
        have ht' : t ∈ Set.Icc (0 : ℝ) (max 0 T) := hmaxT.symm ▸ ht
        rcases k with _ | _ | k
        · have hint_u := norm_slice_freeWaveDuhamel_zero_le s T G ht'
          rw [hmaxT] at hint_u
          have hi1 : IntervalIntegrable (fun τ ↦ ‖G.slice 0 (Nat.zero_le s) τ‖) volume 0 t :=
            (G.continuous_slice 0 (Nat.zero_le s)).norm.continuousOn.intervalIntegrable
          have hi2 : IntervalIntegrable (fun τ ↦ Real.exp (lam * τ) * C_V * bieleckiNorm μ lam w.1)
              volume 0 t :=
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
              continuous_const).mul continuous_const).continuousOn.intervalIntegrable
          have himono := intervalIntegral.integral_mono_on ht.1 hi1 hi2 fun τ hτ ↦ by
            simpa only [pow_zero, one_mul] using hG_bound 0 (Nat.zero_le s) ⟨hτ.1, hτ.2.trans ht.2⟩
          rw [show (fun τ ↦ Real.exp (lam * τ) * C_V * bieleckiNorm μ lam w.1) =
              fun τ ↦ Real.exp (lam * τ) * (C_V * bieleckiNorm μ lam w.1) from
                funext fun _ ↦ mul_assoc _ _ _,
            intervalIntegral.integral_mul_const] at himono
          have hexp_int := integral_exp_mul_le t hlam0
          have hT_le : T ≤ T + 1 := by linarith
          have hlam_bd := volterraCcle_mul_CV_div_lambda_le s T M_V
          have hprod_le : C_cle * T * (C_V / lam) ≤ α := by
            calc C_cle * T * (C_V / lam)
                ≤ C_cle * (T + 1) * (C_V / lam) := by gcongr
              _ = C_cle * (T + 1) * C_V / lam := by ring
              _ ≤ α := hlam_bd
          calc μ ^ 0 * (Real.exp (-lam * t) * ‖u.slice 0 hk t‖)
              = Real.exp (-lam * t) * ‖u.slice 0 hk t‖ := by rw [pow_zero, one_mul]
            _ ≤ Real.exp (-lam * t) *
                  (C_cle * T * ∫ τ in (0 : ℝ)..t, ‖G.slice 0 (Nat.zero_le s) τ‖) :=
                mul_le_mul_of_nonneg_left hint_u (Real.exp_nonneg _)
            _ ≤ Real.exp (-lam * t) * (C_cle * T *
                  ((Real.exp (lam * t) / lam) * (C_V * bieleckiNorm μ lam w.1))) := by
                gcongr
                exact himono.trans (mul_le_mul_of_nonneg_right hexp_int (by positivity))
            _ = (Real.exp (-lam * t) * Real.exp (lam * t)) *
                  (C_cle * T * (C_V / lam)) * bieleckiNorm μ lam w.1 := by ring
            _ = (C_cle * T * (C_V / lam)) * bieleckiNorm μ lam w.1 := by
                rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
            _ ≤ α * bieleckiNorm μ lam w.1 := mul_le_mul_of_nonneg_right hprod_le hBnn
        · have hint_u := norm_slice_freeWaveDuhamel_one_le s T G hk ht'
          have hi1 : IntervalIntegrable (fun τ ↦ ‖G.slice 0 (Nat.zero_le s) τ‖) volume 0 t :=
            (G.continuous_slice 0 (Nat.zero_le s)).norm.continuousOn.intervalIntegrable
          have hi2 : IntervalIntegrable (fun τ ↦ Real.exp (lam * τ) * C_V * bieleckiNorm μ lam w.1)
              volume 0 t :=
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
              continuous_const).mul continuous_const).continuousOn.intervalIntegrable
          have himono := intervalIntegral.integral_mono_on ht.1 hi1 hi2 fun τ hτ ↦ by
            simpa only [pow_zero, one_mul] using hG_bound 0 (Nat.zero_le s) ⟨hτ.1, hτ.2.trans ht.2⟩
          rw [show (fun τ ↦ Real.exp (lam * τ) * C_V * bieleckiNorm μ lam w.1) =
              fun τ ↦ Real.exp (lam * τ) * (C_V * bieleckiNorm μ lam w.1) from
                funext fun _ ↦ mul_assoc _ _ _,
            intervalIntegral.integral_mul_const] at himono
          have hexp_int := integral_exp_mul_le t hlam0
          have h1T : (1 : ℝ) ≤ T + 1 := by linarith [hT.le]
          have hlam_bd := volterraCcle_mul_CV_div_lambda_le s T M_V
          have hprod_le : C_cle * (C_V / lam) ≤ α := by
            calc C_cle * (C_V / lam)
                = C_cle * 1 * (C_V / lam) := by ring
              _ ≤ C_cle * (T + 1) * (C_V / lam) := by gcongr
              _ = C_cle * (T + 1) * C_V / lam := by ring
              _ ≤ α := hlam_bd
          calc μ ^ 1 * (Real.exp (-lam * t) * ‖u.slice 1 hk t‖)
              ≤ 1 * (Real.exp (-lam * t) * ‖u.slice 1 hk t‖) :=
                mul_le_mul_of_nonneg_right (by simpa using hμ1) (by positivity)
            _ ≤ Real.exp (-lam * t) *
                  (C_cle * ∫ τ in (0 : ℝ)..t, ‖G.slice 0 (Nat.zero_le s) τ‖) := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_left hint_u (Real.exp_nonneg _)
            _ ≤ Real.exp (-lam * t) * (C_cle *
                  ((Real.exp (lam * t) / lam) * (C_V * bieleckiNorm μ lam w.1))) := by
                gcongr
                exact himono.trans (mul_le_mul_of_nonneg_right hexp_int (by positivity))
            _ = (Real.exp (-lam * t) * Real.exp (lam * t)) *
                  (C_cle * (C_V / lam)) * bieleckiNorm μ lam w.1 := by ring
            _ = (C_cle * (C_V / lam)) * bieleckiNorm μ lam w.1 := by
                rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
            _ ≤ α * bieleckiNorm μ lam w.1 := mul_le_mul_of_nonneg_right hprod_le hBnn
        · have hadv := norm_slice_freeWaveDuhamel_add_two_le s T G hk t
          have hlap_le := norm_wkpLaplacianGeneral_le (s := s) (k := k) hk
          have hG_m := hG_bound k (by omega) ht
          have hG_m' : μ ^ (k + 2) * (Real.exp (-lam * t) * ‖G.slice k (by omega) t‖) ≤
              (1 / (4 * ((s : ℝ) + 1))) * bieleckiNorm μ lam w.1 := by
            have h1 : μ ^ (k + 2) * (Real.exp (-lam * t) * ‖G.slice k (by omega) t‖) =
                μ ^ 2 * (Real.exp (-lam * t) * (μ ^ k * ‖G.slice k (by omega) t‖)) := by ring
            rw [h1]
            calc μ ^ 2 * (Real.exp (-lam * t) * (μ ^ k * ‖G.slice k (by omega) t‖))
                ≤ μ ^ 2 * (Real.exp (-lam * t) *
                    (Real.exp (lam * t) * C_V * bieleckiNorm μ lam w.1)) := by
                  gcongr
              _ = (Real.exp (-lam * t) * Real.exp (lam * t)) * (μ ^ 2 * C_V) *
                    bieleckiNorm μ lam w.1 := by
                  ring
              _ = (μ ^ 2 * C_V) * bieleckiNorm μ lam w.1 := by
                  rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
              _ ≤ (1 / (4 * ((s : ℝ) + 1))) * bieleckiNorm μ lam w.1 :=
                  mul_le_mul_of_nonneg_right (volterraMu_sq_mul_CV_le s hMV) hBnn
          have hih := ih k (by omega) (by omega)
          have hu_m := norm_slice_le_exp_mul_sliceWeightedSupNat lam u k (by omega) ht
          have hL_m' : μ ^ (k + 2) * (Real.exp (-lam * t) *
                (‖wkpLaplacianGeneral (E := E3) (by omega : s - (k + 2) + 2 ≤ s - k)‖ *
                  ‖u.slice k (by omega) t‖)) ≤
              (1 / 2 : ℝ) * (α * bieleckiNorm μ lam w.1) := by
            calc μ ^ (k + 2) * (Real.exp (-lam * t) *
                  (‖wkpLaplacianGeneral (E := E3) (by omega : s - (k + 2) + 2 ≤ s - k)‖ *
                    ‖u.slice k (by omega) t‖))
                ≤ μ ^ (k + 2) * (Real.exp (-lam * t) * (L_lap * ‖u.slice k (by omega) t‖)) := by
                  gcongr
              _ ≤ μ ^ (k + 2) * (Real.exp (-lam * t) *
                    (L_lap * (Real.exp (lam * t) * sliceWeightedSupNat lam u k (by omega)))) := by
                  gcongr
              _ = (Real.exp (-lam * t) * Real.exp (lam * t)) * (μ ^ 2 * L_lap) *
                    (μ ^ k * sliceWeightedSupNat lam u k (by omega)) := by ring
              _ = (μ ^ 2 * L_lap) * (μ ^ k * sliceWeightedSupNat lam u k (by omega)) := by
                  rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
              _ ≤ (1 / 2 : ℝ) * (α * bieleckiNorm μ lam w.1) :=
                  mul_le_mul (volterraMu_sq_mul_lap_le s hMV) hih
                    (mul_nonneg (pow_nonneg hμ0.le k) (sliceWeightedSupNat_nonneg lam hT.le u k _))
                    (by norm_num)
          calc μ ^ (k + 2) * (Real.exp (-lam * t) * ‖u.slice (k + 2) hk t‖)
              ≤ μ ^ (k + 2) * (Real.exp (-lam * t) *
                  (‖G.slice k (by omega) t‖ +
                    ‖wkpLaplacianGeneral (E := E3) (by omega : s - (k + 2) + 2 ≤ s - k)‖ *
                      ‖u.slice k (by omega) t‖)) := by gcongr
            _ = μ ^ (k + 2) * (Real.exp (-lam * t) * ‖G.slice k (by omega) t‖) +
                  μ ^ (k + 2) * (Real.exp (-lam * t) *
                    (‖wkpLaplacianGeneral (E := E3) (by omega : s - (k + 2) + 2 ≤ s - k)‖ *
                      ‖u.slice k (by omega) t‖)) := by ring
            _ ≤ (1 / (4 * ((s : ℝ) + 1))) * bieleckiNorm μ lam w.1 +
                  (1 / 2 : ℝ) * (α * bieleckiNorm μ lam w.1) := add_le_add hG_m' hL_m'
            _ = α * bieleckiNorm μ lam w.1 := by
                have hs1_ne : (s : ℝ) + 1 ≠ 0 := by positivity
                dsimp only [α]
                field_simp [hs1_ne]
                ring
      exact (mul_le_mul_of_nonneg_left hsup_le (pow_nonneg hμ0.le k)).trans_eq
        (mul_div_cancel₀ _ (pow_pos hμ0 k).ne')
  calc bieleckiNorm μ lam u
      = ∑ k : Fin (s + 1),
          μ ^ k.1 * sliceWeightedSupNat lam u k.1 (Nat.lt_succ_iff.mp k.isLt) := rfl
    _ ≤ ∑ _ : Fin (s + 1), α * bieleckiNorm μ lam w.1 :=
        Finset.sum_le_sum fun k _ ↦ hslice_ind k.1 (Nat.lt_succ_iff.mp k.isLt)
    _ = (1 / 2 : ℝ) * bieleckiNorm μ lam w.1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
        dsimp only [α]
        have hne : ((s : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne]

private lemma mem_obsSourceSubmodule_of_continuousRep_cone {R T : ℝ} (hT : 0 < T) {s : ℕ}
    (hs : 2 ≤ s) {u : TauCeti.SpacetimeSobolev ⊤ s T}
    (h0 : u.evalTime 0 = 0)
    (hcone : ∀ q : TauCeti.Spacetime3,
      q.snd ∈ Set.Icc 0 T → R + q.snd < ‖q.fst‖ → u.continuousRep hs q = 0) :
    u ∈ TauCeti.obsSourceSubmodule (R + T) s T := by
  rw [TauCeti.mem_obsSourceSubmodule_iff]
  refine TauCeti.SpacetimeSobolev.eq_zero_of_evalTime_eq_zero hT _ fun t ht ↦ ?_
  rw [TauCeti.SpacetimeSobolev.restrictSpatial_evalTime]
  apply TauCeti.Wkp.ext s
  rw [← TauCeti.Wkp.valueL_apply s 0, map_zero]
  apply Lp.ext
  let W := TauCeti.extComplOpens (⊤ : Opens E3)
    (Metric.isClosed_closedBall (x := (0 : E3)) (ε := R + T))
  let hle := TauCeti.extComplOpens_le (⊤ : Opens E3)
    (Metric.isClosed_closedBall (x := (0 : E3)) (ε := R + T))
  have hae_zero : ∀ᵐ x : E3 ∂(volume : Measure E3).restrict (W : Set E3),
      u.continuousRep hs (TauCeti.mkSpacetime t x) = 0 := by
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hxW
    have hx_gt : R + T < ‖x‖ := by
      have hx_not := ((TauCeti.coe_extComplOpens (⊤ : Opens E3)
        (Metric.isClosed_closedBall (x := (0 : E3)) (ε := R + T))).subset hxW).1
      rwa [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx_not
    by_cases ht0 : t = 0
    · subst ht0
      have hval0 : TauCeti.Wkp.value s (u.evalTime 0) = 0 := by
        rw [h0, ← TauCeti.Wkp.valueL_apply, map_zero]
      have hae0 : (fun y : E3 ↦ u.continuousRep hs (TauCeti.mkSpacetime 0 y)) =ᵐ[volume] 0 := by
        have hz_ae : ((0 : Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))) :
            E3 → ℝ) =ᵐ[volume] 0 := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using
            Lp.coeFn_zero ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))
        filter_upwards [(u.evalTime_ae_eq_continuousRep hs 0).symm, hz_ae] with y hy1 hy2
        rw [hy1, hval0, hy2]
      have hcont_mk : Continuous (fun y : E3 ↦ TauCeti.mkSpacetime 0 y) := by
        have hmk : (fun y : E3 ↦ TauCeti.mkSpacetime 0 y) =
            fun y : E3 ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm (y, 0) :=
          funext fun y ↦ TauCeti.mkSpacetime_def 0 y
        rw [hmk]
        exact (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp
          (continuous_id.prodMk continuous_const)
      exact congrFun (((u.continuous_continuousRep hs).comp
        hcont_mk).ae_eq_iff_eq volume continuous_const |>.mp hae0) x
    · exact hcone (TauCeti.mkSpacetime t x)
        (by simpa only [TauCeti.mkSpacetime_snd] using ht)
        (by simpa only [TauCeti.mkSpacetime_snd, TauCeti.mkSpacetime_fst] using by linarith [ht.2])
  have hl0 : ((0 : Lp ℝ 2 ((volume : Measure E3).restrict (W : Set E3))) : E3 → ℝ) =ᵐ[
      (volume : Measure E3).restrict (W : Set E3)] 0 :=
    Lp.coeFn_zero ℝ 2 ((volume : Measure E3).restrict (W : Set E3))
  filter_upwards [TauCeti.Wkp.value_restrictL_ae (mu := volume) (p := 2) hle s (u.evalTime t),
    ae_restrict_of_ae (u.evalTime_ae_eq_continuousRep hs t), hae_zero, hl0] with x h1 h2 h3 h0'
  rw [h1, h2, h3, h0', Pi.zero_apply]

private lemma continuousRep_freeWaveDuhamel_vanish_cone {R T : ℝ} (hT : 0 < T) {s : ℕ}
    (hs : 2 ≤ s) {G : TauCeti.SpacetimeSobolev ⊤ s T}
    (hG : ∀ q : TauCeti.Spacetime3,
      q.snd ∈ Set.Icc 0 T → R + q.snd < ‖q.fst‖ → G.continuousRep hs q = 0) :
    ∀ q : TauCeti.Spacetime3, q.snd ∈ Set.Icc 0 T → R + q.snd < ‖q.fst‖ →
      (freeWaveDuhamel s T G).continuousRep hs q = 0 := by
  intro q hqt hqx
  let r₁ : ℝ := (‖q.fst‖ - (R + q.snd)) / 2
  have hr₁ : 0 < r₁ := by dsimp only [r₁]; linarith
  have hG0 : ∀ τ ∈ Set.Ioo (0 : ℝ) q.snd, ∀ᵐ y : E3 ∂volume,
      ‖y - q.fst‖ ≤ r₁ + (q.snd - τ) →
        (TauCeti.Wkp.value s (G.evalTime τ) : E3 → ℝ) y = 0 := fun τ hτ ↦ by
    filter_upwards [G.evalTime_ae_eq_continuousRep hs τ] with y hy hy_ball
    have htri : ‖q.fst‖ ≤ ‖y‖ + ‖y - q.fst‖ := by
      simpa only [sub_add_cancel] using norm_add_le (q.fst - y) y |>.trans_eq (by
        rw [add_comm, norm_sub_rev])
    have hfar : R + τ < ‖y‖ := by dsimp only [r₁] at hy_ball; linarith
    rw [hy]
    exact hG (TauCeti.mkSpacetime τ y)
      (by simpa only [TauCeti.mkSpacetime_snd] using ⟨hτ.1.le, hτ.2.le.trans hqt.2⟩)
      (by simpa only [TauCeti.mkSpacetime_snd, TauCeti.mkSpacetime_fst] using hfar)
  have hvan := isLinearWaveSolution_vanish_movingBall continuous_const hs hT hqt hr₁ q.fst
    (isLinearWaveSolution_freeWaveDuhamel hs T G) hG0 q.snd ⟨hqt.1, le_rfl⟩ q.fst
    (by simp only [sub_self, norm_zero, add_zero]; positivity)
  simpa only [TauCeti.mkSpacetime_snd_fst] using hvan

private def volterraClin (s : ℕ) (T M_V : ℝ) : ℝ :=
  2 * (((s : ℝ) + 1) * (Real.exp (volterraLambda s T M_V * T) / volterraMu s M_V ^ s)) *
    (freeWaveDuhamelBound s T + 1)

private lemma volterraClin_pos (s : ℕ) {M_V : ℝ} (hMV : 0 ≤ M_V) (T : ℝ) :
    0 < volterraClin s T M_V := by
  have hμ := volterraMu_pos s hMV
  have hL : 0 ≤ freeWaveDuhamelBound s T :=
    (norm_nonneg (freeWaveDuhamel s T)).trans (norm_freeWaveDuhamel_le s T)
  dsimp only [volterraClin]
  positivity

private lemma isLinearWaveSolution_of_freeWaveDuhamel_sub {R T : ℝ} (hT : 0 ≤ T) {s : ℕ}
    (hs : 2 ≤ s) {V : TauCeti.Spacetime3 → ℝ} (hV : ContDiff ℝ ∞ V)
    (F : TauCeti.obsSourceSubmodule R s T) (u : TauCeti.obsSourceSubmodule (R + T) s T)
    (hu : u.1 = freeWaveDuhamel s T F.1 -
      freeWaveDuhamel s T (obsSourceSmoothMul (R + T) hT s hV u).1) :
    TauCeti.IsLinearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T) u.1 := by
  let T_mul := obsSourceSmoothMul (R + T) hT s hV
  have hF_sol := isLinearWaveSolution_freeWaveDuhamel hs T F.1
  have hV_sol := isLinearWaveSolution_freeWaveDuhamel hs T (T_mul u).1
  have hsub_sol := hF_sol.sub hV_sol
  rw [← hu] at hsub_sol
  rw [TauCeti.isLinearWaveSolution_iff] at hsub_sol ⊢
  refine ⟨hsub_sol.1, hsub_sol.2.1, fun t ht ↦ ?_⟩
  have hval_sub : TauCeti.Wkp.value s ((F.1 - (T_mul u).1).evalTime t) =
      TauCeti.Wkp.value s (F.1.evalTime t) -
        TauCeti.Wkp.value s ((T_mul u).1.evalTime t) := by
    rw [TauCeti.SpacetimeSobolev.sub_evalTime,
      ← TauCeti.Wkp.valueL_apply (mu := (volume : Measure E3)) (Omega := (⊤ : Opens E3)) (p := 2),
      map_sub,
      TauCeti.Wkp.valueL_apply (mu := (volume : Measure E3)) (Omega := (⊤ : Opens E3)) (p := 2),
      TauCeti.Wkp.valueL_apply (mu := (volume : Measure E3)) (Omega := (⊤ : Opens E3)) (p := 2)]
  have hcoe_sub : ((TauCeti.Wkp.value s (F.1.evalTime t) -
        TauCeti.Wkp.value s ((T_mul u).1.evalTime t) :
        Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))) : E3 → ℝ)
      =ᵐ[volume] fun x ↦
        (TauCeti.Wkp.value s (F.1.evalTime t) : E3 → ℝ) x -
          (TauCeti.Wkp.value s ((T_mul u).1.evalTime t) : E3 → ℝ) x := by
    have hraw := Lp.coeFn_sub (TauCeti.Wkp.value s (F.1.evalTime t))
      (TauCeti.Wkp.value s ((T_mul u).1.evalTime t))
    simp only [Opens.coe_top, Measure.restrict_univ] at hraw
    filter_upwards [hraw] with x hx
    rw [hx, Pi.sub_apply]
  filter_upwards [hsub_sol.2.2 t ht, hcoe_sub,
    (T_mul u).1.evalTime_ae_eq_continuousRep hs t] with x hx hsub hrep
  rw [hval_sub, hsub] at hx
  have ht_icc : (TauCeti.mkSpacetime t x).snd ∈ Set.Icc (0 : ℝ) T := by
    simpa only [TauCeti.mkSpacetime_snd] using ⟨ht.1.le, ht.2.le⟩
  have hV_pt := continuousRep_obsSourceSmoothMul (R + T) hT hs hV u ht_icc
  rw [hV_pt] at hrep
  rw [hrep] at hx
  simp only [Pi.zero_apply, zero_mul, add_zero] at hx
  linarith

/-- **Existence and uniform energy bound for the linear variable-coefficient wave Cauchy problem**:
for every `R : ℝ`, `0 < T`, `0 ≤ M_V`, and `2 ≤ s`, there exists `C_lin > 0` depending only on
`(T, M_V, s)` such that for every smooth potential `V ∈ C^∞(ℝ^{1+3})` bounded by `M_V` in `C^s`
on `spacetimeCylinderCompact T (R + T)` and every active source `F : obsSourceSubmodule R s T`,
there exists `u : obsSourceSubmodule (R + T) s T` solving `□u + V u = F` with vanishing initial
data and satisfying `‖u‖ ≤ C_lin * ‖F‖`. -/
theorem exists_isLinearWaveSolution_norm_le {R T M_V : ℝ} (hT : 0 < T) (hMV : 0 ≤ M_V)
    {s : ℕ} (hs : 2 ≤ s) :
    ∃ C_lin : ℝ, 0 < C_lin ∧
      ∀ V : TauCeti.Spacetime3 → ℝ, ContDiff ℝ ∞ V →
        TauCeti.HasCompactCkBound s (TauCeti.spacetimeCylinderCompact T (R + T)) M_V V →
        ∀ F : TauCeti.obsSourceSubmodule R s T,
          ∃ u : TauCeti.obsSourceSubmodule (R + T) s T,
            TauCeti.IsLinearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T) u.1 ∧
              ‖u‖ ≤ C_lin * ‖F‖ := by
  let μ := volterraMu s M_V
  let lam := volterraLambda s T M_V
  let C_eq : ℝ := ((s : ℝ) + 1) * (Real.exp (lam * T) / μ ^ s)
  let C_lin : ℝ := volterraClin s T M_V
  have hμ0 : 0 < μ := volterraMu_pos s hMV
  have hμ1 : μ ≤ 1 := volterraMu_le_one s hMV
  have hlam0 : 0 ≤ lam := (le_trans zero_le_one (one_le_volterraLambda s T M_V))
  have hCeq0 : 0 < C_eq := by dsimp only [C_eq]; positivity
  refine ⟨C_lin, volterraClin_pos s hMV T, fun V hV hbnd F ↦ ?_⟩
  let T_mul := obsSourceSmoothMul (R + T) hT.le s hV
  let u_F_sp : TauCeti.SpacetimeSobolev ⊤ s T := freeWaveDuhamel s T F.1
  have huF_sol := isLinearWaveSolution_freeWaveDuhamel hs T F.1
  have huF_cone : ∀ q : TauCeti.Spacetime3, q.snd ∈ Set.Icc 0 T → R + q.snd < ‖q.fst‖ →
      u_F_sp.continuousRep hs q = 0 :=
    continuousRep_freeWaveDuhamel_vanish_cone hT hs fun q hqt hqx ↦
      TauCeti.obsSourceSubmodule_continuousRep_eq_zero hs F (by linarith [hqt.1])
  have huF_mem : u_F_sp ∈ TauCeti.obsSourceSubmodule (R + T) s T :=
    mem_obsSourceSubmodule_of_continuousRep_cone hT hs
      ((TauCeti.isLinearWaveSolution_iff _ _ _ _).mp huF_sol).1 huF_cone
  let u_F : causalConeSubmodule R hs T := ⟨⟨u_F_sp, huF_mem⟩, huF_cone⟩
  let L_op : causalConeSubmodule R hs T →L[ℝ] causalConeSubmodule R hs T :=
    LinearMap.mkContinuous
      { toFun := fun w ↦
          let lw := freeWaveDuhamel s T (T_mul w.1).1
          have hlw_sol := isLinearWaveSolution_freeWaveDuhamel hs T (T_mul w.1).1
          have hlw_cone : ∀ q : TauCeti.Spacetime3,
              q.snd ∈ Set.Icc 0 T → R + q.snd < ‖q.fst‖ → lw.continuousRep hs q = 0 :=
            continuousRep_freeWaveDuhamel_vanish_cone hT hs fun q hqt hqx ↦ by
              rw [continuousRep_obsSourceSmoothMul (R + T) hT.le hs hV w.1 hqt,
                (mem_causalConeSubmodule_iff hs).mp w.2 q hqt hqx, mul_zero]
          have hlw_mem : lw ∈ TauCeti.obsSourceSubmodule (R + T) s T :=
            mem_obsSourceSubmodule_of_continuousRep_cone hT hs
              ((TauCeti.isLinearWaveSolution_iff _ _ _ _).mp hlw_sol).1 hlw_cone
          ⟨⟨lw, hlw_mem⟩, hlw_cone⟩
        map_add' := fun w₁ w₂ ↦ Subtype.ext <| Subtype.ext <| by
          change freeWaveDuhamel s T (T_mul (w₁.1 + w₂.1)).1 =
            freeWaveDuhamel s T (T_mul w₁.1).1 + freeWaveDuhamel s T (T_mul w₂.1).1
          rw [map_add, Submodule.coe_add, map_add]
        map_smul' := fun c w ↦ Subtype.ext <| Subtype.ext <| by
          change freeWaveDuhamel s T (T_mul (c • w.1)).1 =
            c • freeWaveDuhamel s T (T_mul w.1).1
          rw [map_smul, Submodule.coe_smul, map_smul] }
      (freeWaveDuhamelBound s T * ‖T_mul‖)
      fun w ↦ by
        have hfb_nn : 0 ≤ freeWaveDuhamelBound s T :=
          (norm_nonneg (freeWaveDuhamel s T)).trans (norm_freeWaveDuhamel_le s T)
        change ‖freeWaveDuhamel s T (T_mul w.1).1‖ ≤ (freeWaveDuhamelBound s T * ‖T_mul‖) * ‖w‖
        calc ‖freeWaveDuhamel s T (T_mul w.1).1‖
            ≤ ‖freeWaveDuhamel s T‖ * ‖(T_mul w.1).1‖ := (freeWaveDuhamel s T).le_opNorm _
          _ ≤ freeWaveDuhamelBound s T * (‖T_mul‖ * ‖w.1‖) :=
              mul_le_mul (norm_freeWaveDuhamel_le s T) (T_mul.le_opNorm w.1) (norm_nonneg _)
                hfb_nn
          _ = (freeWaveDuhamelBound s T * ‖T_mul‖) * ‖w‖ := by
              rw [mul_assoc]; rfl
  let Φ : causalConeSubmodule R hs T → causalConeSubmodule R hs T := fun w ↦ u_F - L_op w
  let u_seq : ℕ → causalConeSubmodule R hs T := Nat.rec 0 (fun _ w ↦ Φ w)
  have huF_norm : ‖u_F.1.1‖ ≤ freeWaveDuhamelBound s T * ‖F‖ := by
    calc ‖u_F_sp‖ ≤ ‖freeWaveDuhamel s T‖ * ‖F.1‖ := (freeWaveDuhamel s T).le_opNorm F.1
      _ ≤ freeWaveDuhamelBound s T * ‖F‖ :=
          mul_le_mul_of_nonneg_right (norm_freeWaveDuhamel_le s T) (norm_nonneg F)
  have hB_step : ∀ n : ℕ,
      bieleckiNorm μ lam ((u_seq (n + 1)).1.1 - (u_seq n).1.1) ≤
        (1 / 2 : ℝ) ^ n * (freeWaveDuhamelBound s T * ‖F‖) := by
    intro n
    induction n with
    | zero =>
      have h0_eq : (u_seq (0 + 1)).1.1 - (u_seq 0).1.1 = u_F.1.1 := by
        change (u_F - L_op 0).1.1 - (0 : causalConeSubmodule R hs T).1.1 = u_F.1.1
        rw [map_zero, sub_zero, Submodule.coe_zero, Submodule.coe_zero, sub_zero]
      rw [h0_eq]
      exact (bieleckiNorm_le_norm hμ0.le hμ1 hlam0 hT.le u_F.1.1).trans
        (by simpa only [pow_zero, one_mul] using huF_norm)
    | succ n ih =>
      have hsub_u : u_seq (n + 2) - u_seq (n + 1) = -(L_op (u_seq (n + 1) - u_seq n)) := by
        change (u_F - L_op (u_seq (n + 1))) - (u_F - L_op (u_seq n)) = _
        rw [map_sub L_op (u_seq (n + 1)) (u_seq n)]
        abel
      have hdiff_eq : (u_seq (n + 2)).1.1 - (u_seq (n + 1)).1.1 =
          -(L_op (u_seq (n + 1) - u_seq n)).1.1 := by
        have h1 : (u_seq (n + 2)).1.1 - (u_seq (n + 1)).1.1 =
            (u_seq (n + 2) - u_seq (n + 1)).1.1 := rfl
        rw [h1, hsub_u]
        rfl
      have hneg_eq : (-(L_op (u_seq (n + 1) - u_seq n)).1.1 : TauCeti.SpacetimeSobolev ⊤ s T) =
          (-L_op (u_seq (n + 1) - u_seq n)).1.1 := rfl
      have hbn_neg : bieleckiNorm μ lam (-(L_op (u_seq (n + 1) - u_seq n)).1.1) =
          bieleckiNorm μ lam (L_op (u_seq (n + 1) - u_seq n)).1.1 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        refine congrArg sSup ?_
        ext y
        simp only [Set.mem_image, TauCeti.SpacetimeSobolev.neg_slice, norm_neg]
      rw [hdiff_eq, hbn_neg]
      have hcontr := bieleckiNorm_duhamel_obsSourceSmoothMul_le R hT s hV hMV hbnd
        (u_seq (n + 1) - u_seq n).1
      have hL_eq : (L_op (u_seq (n + 1) - u_seq n)).1.1 =
          freeWaveDuhamel s T (T_mul (u_seq (n + 1) - u_seq n).1).1 := rfl
      rw [hL_eq]
      calc bieleckiNorm μ lam (freeWaveDuhamel s T (T_mul (u_seq (n + 1) - u_seq n).1).1)
          ≤ (1 / 2 : ℝ) * bieleckiNorm μ lam ((u_seq (n + 1) - u_seq n).1.1) := hcontr
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * (freeWaveDuhamelBound s T * ‖F‖)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) * (freeWaveDuhamelBound s T * ‖F‖) := by
            rw [pow_succ]; ring
  let C_geom : ℝ := C_eq * (freeWaveDuhamelBound s T * ‖F‖)
  have hdist_step : ∀ n : ℕ, dist (u_seq n) (u_seq (n + 1)) ≤ C_geom * (1 / 2 : ℝ) ^ n := by
    intro n
    rw [dist_comm, dist_eq_norm]
    have hnorm_eq : ‖u_seq (n + 1) - u_seq n‖ = ‖(u_seq (n + 1)).1.1 - (u_seq n).1.1‖ := rfl
    rw [hnorm_eq]
    calc ‖(u_seq (n + 1)).1.1 - (u_seq n).1.1‖
        ≤ C_eq * bieleckiNorm μ lam ((u_seq (n + 1)).1.1 - (u_seq n).1.1) :=
          norm_le_const_mul_bieleckiNorm hμ0 hμ1 hlam0 hT.le _
      _ ≤ C_eq * ((1 / 2 : ℝ) ^ n * (freeWaveDuhamelBound s T * ‖F‖)) :=
          mul_le_mul_of_nonneg_left (hB_step n) hCeq0.le
      _ = C_geom * (1 / 2 : ℝ) ^ n := by dsimp only [C_geom]; ring
  have hcauchy : CauchySeq u_seq :=
    cauchySeq_of_le_geometric (1 / 2 : ℝ) C_geom (by norm_num) hdist_step
  have hcomp := completeSpace_causalConeSubmodule R hs T
  obtain ⟨u_lim, htend⟩ := @cauchySeq_tendsto_of_complete _ ℕ _ _ hcomp u_seq hcauchy
  have hΦ_cont : Continuous Φ := continuous_const.sub L_op.continuous
  have htend_shift : Tendsto (fun n ↦ u_seq (n + 1)) atTop (𝓝 u_lim) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have htend_Φ : Tendsto (fun n ↦ Φ (u_seq n)) atTop (𝓝 (Φ u_lim)) :=
    (hΦ_cont.tendsto u_lim).comp htend
  have hfix : Φ u_lim = u_lim := tendsto_nhds_unique htend_Φ htend_shift
  have hu_eq : u_lim.1.1 = u_F_sp - freeWaveDuhamel s T (T_mul u_lim.1).1 := by
    have h1 := congrArg (fun w : causalConeSubmodule R hs T ↦ w.1.1) hfix
    exact h1.symm
  have hsol : TauCeti.IsLinearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T) u_lim.1.1 :=
    isLinearWaveSolution_of_freeWaveDuhamel_sub hT.le hs hV F u_lim.1 hu_eq
  have hnorm_seq : ∀ n : ℕ, ‖u_seq n‖ ≤ 2 * C_geom := by
    intro n
    have htri : ‖u_seq n‖ ≤ ∑ i ∈ Finset.range n, dist (u_seq i) (u_seq (i + 1)) := by
      induction n with
      | zero => simp [u_seq]
      | succ n ihn =>
        rw [Finset.sum_range_succ]
        calc ‖u_seq (n + 1)‖
            = ‖u_seq n + (u_seq (n + 1) - u_seq n)‖ := by congr 1; abel
          _ ≤ ‖u_seq n‖ + ‖u_seq (n + 1) - u_seq n‖ := norm_add_le _ _
          _ ≤ (∑ i ∈ Finset.range n, dist (u_seq i) (u_seq (i + 1))) +
                dist (u_seq n) (u_seq (n + 1)) := by
              gcongr; rw [dist_comm, dist_eq_norm]
    have hsum_le : ∑ i ∈ Finset.range n, dist (u_seq i) (u_seq (i + 1)) ≤ 2 * C_geom := by
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) ↦ hdist_step i
      rw [← Finset.mul_sum] at h1
      have hgeom : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
        have hid := geom_sum_mul (1 / 2 : ℝ) n
        have hpos : (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) * (1 / 2 - 1) =
            (1 / 2 : ℝ) ^ n - 1 := hid
        have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        linarith
      have hCgeom_nn : 0 ≤ C_geom := by
        dsimp only [C_geom]
        have hf0 : 0 ≤ freeWaveDuhamelBound s T :=
          (norm_nonneg (freeWaveDuhamel s T)).trans (norm_freeWaveDuhamel_le s T)
        positivity
      exact h1.trans ((mul_le_mul_of_nonneg_left hgeom hCgeom_nn).trans_eq (mul_comm C_geom 2))
    exact htri.trans hsum_le
  have hnorm_lim : ‖u_lim‖ ≤ 2 * C_geom :=
    le_of_tendsto htend.norm (Eventually.of_forall hnorm_seq)
  have hnorm_clin : 2 * C_geom ≤ C_lin * ‖F‖ := by
    have h1 : 2 * C_geom = 2 * C_eq * freeWaveDuhamelBound s T * ‖F‖ := by
      dsimp only [C_geom]; ring
    have h2 : C_lin * ‖F‖ = 2 * C_eq * (freeWaveDuhamelBound s T + 1) * ‖F‖ := rfl
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (norm_nonneg F)
  refine ⟨u_lim.1, hsol, ?_⟩
  have hnorm_eq : ‖u_lim.1‖ = ‖u_lim‖ := rfl
  rw [hnorm_eq]
  exact hnorm_lim.trans hnorm_clin

end VolterraPicard

end HyperbolicWave

end
