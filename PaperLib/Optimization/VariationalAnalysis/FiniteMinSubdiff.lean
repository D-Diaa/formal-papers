/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import PaperLib.Optimization.VariationalAnalysis.BanachClarke
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Clarke Subdifferentials of Finite Minima, Weighted Sums, and Smooth Perturbations

Clarke generalized gradient and directional derivative rules extending
`PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity` and `HilbertClarke`:

1. **Finite and weighted sums of Clarke-regular functions**: `IsClarkeRegularAt.finset_sum`,
   `IsClarkeRegularAt.weightedSum_of_nonneg`, exact real normed-space dual formulas
   `clarkeSubdiff_finset_sum_eq_of_isClarkeRegularAt`,
   `clarkeSubdiff_weightedSum_eq_of_isClarkeRegularAt`, and complete Hilbert-space primal formulas
   `clarkeGradSubdiff_finset_sum_eq_of_isClarkeRegularAt`,
   `clarkeGradSubdiff_weightedSum_eq_of_isClarkeRegularAt`.
2. **Smooth-plus-nonsmooth sum rule**: `clarkeDirDeriv_add_hasStrictFDerivAt`,
   `clarkeSubdiff_add_hasStrictFDerivAt`, `clarkeSubdiff_hasStrictFDerivAt_add`,
   `clarkeSubdiff_sub_hasStrictFDerivAt`, and `isClarkeRegularAt_add_hasStrictFDerivAt_iff`.
3. **Finite pointwise minima (`Finset.inf'`)**: `isLocallyLipschitzAt_inf'`,
   `clarkeSubdiff_inf'_subset`, active-member inclusion
   `mem_clarkeSubdiff_inf'_of_active` and `mem_clarkeGradSubdiff_inf'_of_active`, and exact
   convex-hull formulas `clarkeSubdiff_inf'_eq_convexHull_of_hasStrictFDerivAt`,
   `clarkeGradSubdiff_inf'_eq_convexHull_of_hasStrictFDerivAt` (and the general Clarke-regular
   negation counterparts).
4. **Concrete finite-dimensional witnesses**: `clarkeGradSubdiff_min_fin2_witness` at the
   diagonal kink `0` and `clarkeGradSubdiff_min_fin2_offDiag_witness` at an off-diagonal point.

## Formalization notes

None.
-/

public section

open Filter Set PaperLib.VariationalAnalysis
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma innerSL_inj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Function.Injective (innerSL ℝ : H → H →L[ℝ] ℝ) := fun x y hxy ↦ by
  have h0 : ⟪x - y, x - y⟫_ℝ = 0 := by
    have h1 := DFunLike.congr_fun hxy (x - y)
    simp only [innerSL_apply_apply] at h1
    rw [inner_sub_left, h1, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

private lemma isLocallyLipschitzAt_of_hasStrictFDerivAt' {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (hf : HasStrictFDerivAt f L x) :
    IsLocallyLipschitzAt f x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hf.isLittleO.bound zero_lt_one)
  refine ⟨‖L‖ + 1, by positivity, Metric.ball x r, Metric.ball_mem_nhds x hr, fun y hy z hz ↦ ?_⟩
  have hbd : |f y - f z - L (y - z)| ≤ ‖y - z‖ := by
    have hmem : (y, z) ∈ Metric.ball (x, x) r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.1 hy) (Metric.mem_ball.1 hz)
    simpa [one_mul, Real.norm_eq_abs] using hball hmem
  have h1 : |f y - f z| ≤ |f y - f z - L (y - z)| + |L (y - z)| := by
    simpa [sub_add_cancel] using abs_add_le (f y - f z - L (y - z)) (L (y - z))
  have h2 : |L (y - z)| ≤ ‖L‖ * ‖y - z‖ := by
    simpa [Real.norm_eq_abs] using L.le_opNorm (y - z)
  linarith

private lemma neg_inf'_eq_sup'_neg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (ψ : ι → ℝ) :
    -(s.inf' hs ψ) = s.sup' hs (fun l ↦ -ψ l) := by
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun l hl ↦ neg_le_neg (Finset.inf'_le ψ hl))
  rw [neg_le]
  exact Finset.le_inf' hs _ fun l hl ↦ neg_le.1 (Finset.le_sup' (fun j ↦ -ψ j) hl)

private lemma limsup_slice_le_clarkeDirDeriv' {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (x v : E) :
    Filter.limsup (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
      clarkeDirDeriv f x v := by
  rw [clarkeDirDeriv_def, Filter.limsup_eq, Filter.limsup_eq]
  refine sInf_le_sInf fun a ha ↦ ?_
  have hlim : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[>] (0 : ℝ)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
    tendsto_const_nhds.prodMk tendsto_id
  exact hlim.eventually ha

private lemma ereal_le_limsup_slice_of_tendsto' {f : ℝ → ℝ} {l : ℝ}
    (hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 l)) :
    (l : EReal) ≤ Filter.limsup (fun t : ℝ ↦ ((f t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) := by
  have hc : Tendsto (fun t : ℝ ↦ ((f t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (l : EReal)) :=
    (EReal.continuous_coe_iff.2 continuous_id).tendsto l |>.comp hlim
  exact hc.limsup_eq.symm.le

private lemma clarkeDirDeriv_smul_of_nonneg' {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x) {c : ℝ}
    (hc : 0 ≤ c) (v : E) :
    clarkeDirDeriv (c • f) x v = (c : EReal) * clarkeDirDeriv f x v := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · obtain ⟨_, hK⟩ := hf
    rw [zero_smul, clarkeDirDeriv_zero_left, EReal.coe_zero, ← hK.coe_toReal_clarkeDirDeriv v]
    change (0 : EReal) = ((0 : ℝ) : EReal) * (((clarkeDirDeriv f x v).toReal : ℝ) : EReal)
    rw [← EReal.coe_mul, zero_mul, EReal.coe_zero]
  · exact clarkeDirDeriv_smul_left_of_pos hc_pos x v

private lemma isClarkeRegularAt_of_hasStrictFDerivAt' {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasStrictFDerivAt f f' x) :
    IsClarkeRegularAt f x :=
  (hasStrongDerivAt_of_hasStrictFDerivAt hf).isClarkeRegularAt

private lemma isClarkeRegularAt_smul_of_nonneg' {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : E} (hf : IsClarkeRegularAt f x) {c : ℝ}
    (hc : 0 ≤ c) : IsClarkeRegularAt (c • f) x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · intro v
    rw [zero_smul, clarkeDirDeriv_zero_left]
    simp only [Pi.zero_apply, sub_self, zero_div, EReal.coe_zero]
    exact tendsto_const_nhds
  · intro v
    rw [clarkeDirDeriv_smul_left_of_pos hc_pos x v]
    have hmul : Tendsto (fun z : EReal ↦ (c : EReal) * z)
        (𝓝 (clarkeDirDeriv f x v)) (𝓝 ((c : EReal) * clarkeDirDeriv f x v)) :=
      (EReal.tendsto_mul (Or.inl (EReal.coe_ne_zero.2 hc_pos.ne'))
        (Or.inl (EReal.coe_ne_zero.2 hc_pos.ne')) (Or.inl (EReal.coe_ne_bot c))
        (Or.inl (EReal.coe_ne_top c))).comp
        ((continuous_const.prodMk continuous_id).tendsto (clarkeDirDeriv f x v))
    refine (hmul.comp (hf v)).congr fun t ↦ ?_
    dsimp only [Function.comp_def]
    rw [← EReal.coe_mul]
    congr 1
    change c * ((f (x + t • v) - f x) / t) = (c * f (x + t • v) - c * f x) / t
    ring

private lemma isClarkeRegularAt_tendsto_slope' {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : E} (hf_lip : IsLocallyLipschitzAt f x)
    (hf : IsClarkeRegularAt f x) (v : E) :
    Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (clarkeDirDeriv f x v).toReal) :=
  hasRightDirDerivAt_iff.1 ((isClarkeRegularAt_iff_hasRightDirDerivAt hf_lip).1 hf v)

private lemma clarkeDirDeriv_add_of_isClarkeRegularAt' {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → ℝ} {x : E}
    (hf_lip : IsLocallyLipschitzAt f x) (hg_lip : IsLocallyLipschitzAt g x)
    (hf : IsClarkeRegularAt f x) (hg : IsClarkeRegularAt g x) (v : E) :
    clarkeDirDeriv (f + g) x v = clarkeDirDeriv f x v + clarkeDirDeriv g x v := by
  have ⟨_, hKf⟩ := hf_lip
  have ⟨_, hKg⟩ := hg_lip
  have ⟨_, hKfg⟩ := hf_lip.add hg_lip
  have hlim : Tendsto (fun t : ℝ ↦ ((f + g) (x + t • v) - (f + g) x) / t) (𝓝[>] (0 : ℝ))
      (𝓝 ((clarkeDirDeriv f x v).toReal + (clarkeDirDeriv g x v).toReal)) := by
    have hadd := (isClarkeRegularAt_tendsto_slope' hf_lip hf v).add
      (isClarkeRegularAt_tendsto_slope' hg_lip hg v)
    refine hadd.congr fun t ↦ ?_
    change (f (x + t • v) - f x) / t + (g (x + t • v) - g x) / t =
      ((f (x + t • v) + g (x + t • v)) - (f x + g x)) / t
    ring
  have hle : (clarkeDirDeriv f x v).toReal + (clarkeDirDeriv g x v).toReal ≤
      (clarkeDirDeriv (f + g) x v).toReal := by
    have h1 := (ereal_le_limsup_slice_of_tendsto' hlim).trans
      (limsup_slice_le_clarkeDirDeriv' (f + g) x v)
    rw [← hKfg.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff] at h1
    exact h1
  have heq : (clarkeDirDeriv (f + g) x v).toReal =
      (clarkeDirDeriv f x v).toReal + (clarkeDirDeriv g x v).toReal :=
    le_antisymm (toReal_clarkeDirDeriv_add_le_add hf_lip hg_lip v) hle
  rw [← hKfg.coe_toReal_clarkeDirDeriv v, heq, EReal.coe_add,
    hKf.coe_toReal_clarkeDirDeriv v, hKg.coe_toReal_clarkeDirDeriv v]

private lemma isClarkeRegularAt_add' {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf_lip : IsLocallyLipschitzAt f x) (hg_lip : IsLocallyLipschitzAt g x)
    (hf : IsClarkeRegularAt f x) (hg : IsClarkeRegularAt g x) :
    IsClarkeRegularAt (f + g) x := by
  refine (isClarkeRegularAt_iff_hasRightDirDerivAt (hf_lip.add hg_lip)).2 fun v ↦ ?_
  rw [hasRightDirDerivAt_iff, clarkeDirDeriv_add_of_isClarkeRegularAt' hf_lip hg_lip hf hg v]
  have ⟨_, hKf⟩ := hf_lip
  have ⟨_, hKg⟩ := hg_lip
  rw [← hKf.coe_toReal_clarkeDirDeriv v, ← hKg.coe_toReal_clarkeDirDeriv v, ← EReal.coe_add,
    EReal.toReal_coe]
  have hadd := (isClarkeRegularAt_tendsto_slope' hf_lip hf v).add
    (isClarkeRegularAt_tendsto_slope' hg_lip hg v)
  refine hadd.congr fun t ↦ ?_
  change (f (x + t • v) - f x) / t + (g (x + t • v) - g x) / t =
    ((f (x + t • v) + g (x + t • v)) - (f x + g x)) / t
  ring

private lemma clarkeSubdiff_add_eq_of_isClarkeRegularAt' {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → ℝ} {x : E}
    (hf_lip : IsLocallyLipschitzAt f x) (hg_lip : IsLocallyLipschitzAt g x)
    (hf : IsClarkeRegularAt f x) (hg : IsClarkeRegularAt g x) :
    clarkeSubdiff (f + g) x = clarkeSubdiff f x + clarkeSubdiff g x := by
  refine Subset.antisymm (clarkeSubdiff_add_subset hf_lip hg_lip) ?_
  rintro _ ⟨ξ, hξ, η, hη, rfl⟩ v
  rw [clarkeDirDeriv_add_of_isClarkeRegularAt' hf_lip hg_lip hf hg v]
  change ((ξ v + η v : ℝ) : EReal) ≤ _
  rw [EReal.coe_add]
  exact add_le_add (hξ v) (hη v)

private lemma clarkeGradSubdiff_add_eq_of_isClarkeRegularAt' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f g : H → ℝ} {x : H}
    (hf_lip : IsLocallyLipschitzAt f x) (hg_lip : IsLocallyLipschitzAt g x)
    (hf : IsClarkeRegularAt f x) (hg : IsClarkeRegularAt g x) :
    clarkeGradSubdiff (f + g) x = clarkeGradSubdiff f x + clarkeGradSubdiff g x := by
  refine Subset.antisymm (clarkeGradSubdiff_add_subset hf_lip hg_lip) ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [mem_clarkeGradSubdiff_iff_forall_inner_le]
  intro v
  rw [inner_add_left, EReal.coe_add, clarkeDirDeriv_add_of_isClarkeRegularAt' hf_lip hg_lip hf hg v]
  exact add_le_add (ha v) (hb v)

/-! ### Finite and Weighted Sums of Clarke-Regular Functions -/

section WeightedSums

section SeminormedWeightedSums

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonnegative scaling formula for `clarkeDirDeriv` of a locally Lipschitz function. -/
theorem clarkeDirDeriv_smul_of_nonneg {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x)
    {c : ℝ} (hc : 0 ≤ c) (v : E) :
    clarkeDirDeriv (c • f) x v = (c : EReal) * clarkeDirDeriv f x v :=
  clarkeDirDeriv_smul_of_nonneg' hf hc v

/-- Finite sum of locally Lipschitz Clarke-regular functions is Clarke regular at `x`, with
`clarkeDirDeriv` equal to the sum of the directional derivatives. -/
theorem IsClarkeRegularAt.finset_sum {ι : Type*} (s : Finset ι) {φ : ι → E → ℝ} {x : E}
    (hφ : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) x)
    (hreg : ∀ i ∈ s, IsClarkeRegularAt (φ i) x) :
    IsClarkeRegularAt (fun z ↦ ∑ i ∈ s, φ i z) x ∧
      ∀ v : E, clarkeDirDeriv (fun z ↦ ∑ i ∈ s, φ i z) x v =
        ∑ i ∈ s, clarkeDirDeriv (φ i) x v := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · change Tendsto (fun t : ℝ ↦ ((((0 : E → ℝ) (x + t • v) - (0 : E → ℝ) x) / t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 (clarkeDirDeriv (0 : E → ℝ) x v))
      simp [clarkeDirDeriv_zero_left]
    · change clarkeDirDeriv (0 : E → ℝ) x v = 0
      exact clarkeDirDeriv_zero_left x v
  | insert a s ha ih =>
    have hφ_s : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) x :=
      fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    have hreg_s : ∀ i ∈ s, IsClarkeRegularAt (φ i) x :=
      fun i hi ↦ hreg i (Finset.mem_insert_of_mem hi)
    obtain ⟨ih_reg, ih_dir⟩ := ih hφ_s hreg_s
    have hlip_s : IsLocallyLipschitzAt (fun z ↦ ∑ i ∈ s, φ i z) x :=
      isLocallyLipschitzAt_finset_sum hφ_s
    have hφ_a : IsLocallyLipschitzAt (φ a) x := hφ a (Finset.mem_insert_self a s)
    have hreg_a : IsClarkeRegularAt (φ a) x := hreg a (Finset.mem_insert_self a s)
    have hfun : (fun z ↦ ∑ i ∈ insert a s, φ i z) = φ a + fun z ↦ ∑ i ∈ s, φ i z := by
      ext z; exact Finset.sum_insert ha
    rw [hfun]
    refine ⟨isClarkeRegularAt_add' hφ_a hlip_s hreg_a ih_reg, fun v ↦ ?_⟩
    rw [clarkeDirDeriv_add_of_isClarkeRegularAt' hφ_a hlip_s hreg_a ih_reg v, ih_dir v,
      Finset.sum_insert ha]

/-- Nonnegative weighted finite sum of locally Lipschitz Clarke-regular functions is Clarke
regular at `x`, with `clarkeDirDeriv` equal to the weighted sum of directional derivatives. -/
theorem IsClarkeRegularAt.weightedSum_of_nonneg {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) {φ : ι → E → ℝ} {x : E}
    (hφ : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) x)
    (hreg : ∀ i ∈ s, IsClarkeRegularAt (φ i) x) :
    IsClarkeRegularAt (fun z ↦ ∑ i ∈ s, w i * φ i z) x ∧
      ∀ v : E, clarkeDirDeriv (fun z ↦ ∑ i ∈ s, w i * φ i z) x v =
        ∑ i ∈ s, (w i : EReal) * clarkeDirDeriv (φ i) x v := by
  have hψ_lip : ∀ i ∈ s, IsLocallyLipschitzAt (w i • φ i) x :=
    fun i hi ↦ isLocallyLipschitzAt_smul (hφ i hi) (w i)
  have hψ_reg : ∀ i ∈ s, IsClarkeRegularAt (w i • φ i) x :=
    fun i hi ↦ isClarkeRegularAt_smul_of_nonneg' (hreg i hi) (hw i hi)
  obtain ⟨hsum_reg, hsum_dir⟩ := IsClarkeRegularAt.finset_sum s hψ_lip hψ_reg
  refine ⟨hsum_reg, fun v ↦ ?_⟩
  change clarkeDirDeriv (fun z ↦ ∑ i ∈ s, (w i • φ i) z) x v = _
  rw [hsum_dir v]
  exact Finset.sum_congr rfl fun i hi ↦ clarkeDirDeriv_smul_of_nonneg' (hφ i hi) (hw i hi) v

end SeminormedWeightedSums

section NormedWeightedSums

/-- Exact dual-space sum rule in any real normed space for finite sums of locally Lipschitz
Clarke-regular functions. -/
theorem clarkeSubdiff_finset_sum_eq_of_isClarkeRegularAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (s : Finset ι)
    {φ : ι → E → ℝ} {x : E} (hφ : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) x)
    (hreg : ∀ i ∈ s, IsClarkeRegularAt (φ i) x) :
    clarkeSubdiff (fun z ↦ ∑ i ∈ s, φ i z) x = ∑ i ∈ s, clarkeSubdiff (φ i) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    change clarkeSubdiff (0 : E → ℝ) x = 0
    rw [clarkeSubdiff_zero]
    rfl
  | insert a s ha ih =>
    have hφ_s : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) x :=
      fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    have hreg_s : ∀ i ∈ s, IsClarkeRegularAt (φ i) x :=
      fun i hi ↦ hreg i (Finset.mem_insert_of_mem hi)
    have hfun : (fun z ↦ ∑ i ∈ insert a s, φ i z) = φ a + fun z ↦ ∑ i ∈ s, φ i z := by
      ext z; exact Finset.sum_insert ha
    rw [hfun, clarkeSubdiff_add_eq_of_isClarkeRegularAt' (hφ a (Finset.mem_insert_self a s))
      (isLocallyLipschitzAt_finset_sum hφ_s) (hreg a (Finset.mem_insert_self a s))
      (IsClarkeRegularAt.finset_sum s hφ_s hreg_s).1, ih hφ_s hreg_s, Finset.sum_insert ha]

/-- Exact dual-space weighted sum rule in any real normed space for nonnegative linear combinations
of locally Lipschitz Clarke-regular functions. -/
theorem clarkeSubdiff_weightedSum_eq_of_isClarkeRegularAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {φ : ι → E → ℝ} {x : E}
    (hφ : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) x)
    (hreg : ∀ i ∈ s, IsClarkeRegularAt (φ i) x) :
    clarkeSubdiff (fun z ↦ ∑ i ∈ s, w i * φ i z) x = ∑ i ∈ s, w i • clarkeSubdiff (φ i) x := by
  have hψ_lip : ∀ i ∈ s, IsLocallyLipschitzAt (w i • φ i) x :=
    fun i hi ↦ isLocallyLipschitzAt_smul (hφ i hi) (w i)
  have hψ_reg : ∀ i ∈ s, IsClarkeRegularAt (w i • φ i) x :=
    fun i hi ↦ isClarkeRegularAt_smul_of_nonneg' (hreg i hi) (hw i hi)
  change clarkeSubdiff (fun z ↦ ∑ i ∈ s, (w i • φ i) z) x = _
  rw [clarkeSubdiff_finset_sum_eq_of_isClarkeRegularAt s hψ_lip hψ_reg]
  exact Finset.sum_congr rfl fun i hi ↦ clarkeSubdiff_smul (hφ i hi) (w i)

end NormedWeightedSums

section HilbertWeightedSums

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact Hilbert-space primal sum rule for finite sums of locally Lipschitz Clarke-regular
functions. -/
theorem clarkeGradSubdiff_finset_sum_eq_of_isClarkeRegularAt {ι : Type*} (s : Finset ι)
    {φ : ι → H → ℝ} {x : H} (hφ : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) x)
    (hreg : ∀ i ∈ s, IsClarkeRegularAt (φ i) x) :
    clarkeGradSubdiff (fun z ↦ ∑ i ∈ s, φ i z) x = ∑ i ∈ s, clarkeGradSubdiff (φ i) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    change clarkeGradSubdiff (0 : H → ℝ) x = 0
    rw [clarkeGradSubdiff_zero]
    rfl
  | insert a s ha ih =>
    have hφ_s : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) x :=
      fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    have hreg_s : ∀ i ∈ s, IsClarkeRegularAt (φ i) x :=
      fun i hi ↦ hreg i (Finset.mem_insert_of_mem hi)
    have hfun : (fun z ↦ ∑ i ∈ insert a s, φ i z) = φ a + fun z ↦ ∑ i ∈ s, φ i z := by
      ext z; exact Finset.sum_insert ha
    rw [hfun, clarkeGradSubdiff_add_eq_of_isClarkeRegularAt' (hφ a (Finset.mem_insert_self a s))
      (isLocallyLipschitzAt_finset_sum hφ_s) (hreg a (Finset.mem_insert_self a s))
      (IsClarkeRegularAt.finset_sum s hφ_s hreg_s).1, ih hφ_s hreg_s, Finset.sum_insert ha]

/-- Exact Hilbert-space primal weighted sum rule for nonnegative linear combinations of locally
Lipschitz Clarke-regular functions. -/
theorem clarkeGradSubdiff_weightedSum_eq_of_isClarkeRegularAt {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {φ : ι → H → ℝ} {x : H}
    (hφ : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) x)
    (hreg : ∀ i ∈ s, IsClarkeRegularAt (φ i) x) :
    clarkeGradSubdiff (fun z ↦ ∑ i ∈ s, w i * φ i z) x =
      ∑ i ∈ s, w i • clarkeGradSubdiff (φ i) x := by
  have hψ_lip : ∀ i ∈ s, IsLocallyLipschitzAt (w i • φ i) x :=
    fun i hi ↦ isLocallyLipschitzAt_smul (hφ i hi) (w i)
  have hψ_reg : ∀ i ∈ s, IsClarkeRegularAt (w i • φ i) x :=
    fun i hi ↦ isClarkeRegularAt_smul_of_nonneg' (hreg i hi) (hw i hi)
  change clarkeGradSubdiff (fun z ↦ ∑ i ∈ s, (w i • φ i) z) x = _
  rw [clarkeGradSubdiff_finset_sum_eq_of_isClarkeRegularAt s hψ_lip hψ_reg]
  exact Finset.sum_congr rfl fun i hi ↦ clarkeGradSubdiff_smul (hφ i hi) (w i)

end HilbertWeightedSums

end WeightedSums

/-! ### Smooth-Plus-Nonsmooth Sum Rules -/

section SmoothPerturbation

private lemma hasStrictFDerivAt_neg' {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {h' : E →L[ℝ] ℝ} {x : E} (hh : HasStrictFDerivAt h h' x) :
    HasStrictFDerivAt (-h) (-h') x :=
  hasStrictFDerivAt_iff_isLittleO.2 (hh.isLittleO.neg_left.congr_left fun p ↦ by
    simp only [Pi.neg_apply, neg_apply]; ring)

/-- Clarke directional derivative of `f + h` when `h` has strict Fréchet derivative `h'` at `x`. -/
theorem clarkeDirDeriv_add_hasStrictFDerivAt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f h : E → ℝ} {h' : E →L[ℝ] ℝ} {x : E}
    (hh : HasStrictFDerivAt h h' x) (v : E) :
    clarkeDirDeriv (f + h) x v = clarkeDirDeriv f x v + (h' v : EReal) := by
  have hlip : IsLocallyLipschitzAt h x := isLocallyLipschitzAt_of_hasStrictFDerivAt' hh
  have h1 : clarkeDirDeriv (f + h) x v ≤ clarkeDirDeriv f x v + (h' v : EReal) := by
    simpa [hh.clarkeDirDeriv_eq v] using clarkeDirDeriv_add_le (f := f) (g := h) (.inr hlip) v
  have h2 : clarkeDirDeriv f x v ≤ clarkeDirDeriv (f + h) x v + ((-h' v : ℝ) : EReal) := by
    have hsub := clarkeDirDeriv_add_le (f := f + h) (g := -h) (.inr hlip.neg) v
    rw [add_neg_cancel_right, (hasStrictFDerivAt_neg' hh).clarkeDirDeriv_eq v] at hsub
    simpa using hsub
  have h3 : clarkeDirDeriv f x v + (h' v : EReal) ≤ clarkeDirDeriv (f + h) x v := by
    have := add_le_add h2 (le_rfl : (h' v : EReal) ≤ _)
    rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at this
  exact le_antisymm h1 h3

/-- Exact dual-space smooth-plus-nonsmooth sum rule: if `h : E → ℝ` has strict Fréchet
derivative `h'` at `x`, then `clarkeSubdiff (f + h) x = clarkeSubdiff f x + {h'}`. -/
theorem clarkeSubdiff_add_hasStrictFDerivAt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f h : E → ℝ} {h' : E →L[ℝ] ℝ} {x : E}
    (hh : HasStrictFDerivAt h h' x) :
    clarkeSubdiff (f + h) x = clarkeSubdiff f x + {h'} := by
  ext ξ
  rw [Set.mem_add, mem_clarkeSubdiff_iff]
  constructor
  · intro hξ
    refine ⟨ξ - h', mem_clarkeSubdiff_iff.2 fun v ↦ ?_, h', rfl, sub_add_cancel ξ h'⟩
    have hv := hξ v
    rw [clarkeDirDeriv_add_hasStrictFDerivAt hh v] at hv
    have hsub : ((ξ - h') v : EReal) = (ξ v : EReal) + ((-h' v : ℝ) : EReal) := by
      change ((ξ v - h' v : ℝ) : EReal) = _
      rw [← EReal.coe_add, sub_eq_add_neg]
    rw [hsub]
    calc (ξ v : EReal) + ((-h' v : ℝ) : EReal)
        ≤ (clarkeDirDeriv f x v + (h' v : EReal)) + ((-h' v : ℝ) : EReal) :=
          add_le_add hv le_rfl
      _ = clarkeDirDeriv f x v := by
          rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
  · rintro ⟨η, hη, y, hy, hξ_eq⟩ v
    rw [Set.mem_singleton_iff] at hy
    rw [← hξ_eq, hy, clarkeDirDeriv_add_hasStrictFDerivAt hh v]
    change ((η v + h' v : ℝ) : EReal) ≤ _
    rw [EReal.coe_add]
    exact add_le_add (hη v) le_rfl

/-- Symmetric smooth-plus-nonsmooth sum rule: `clarkeSubdiff (h + f) x = {h'} + clarkeSubdiff f x`.
-/
theorem clarkeSubdiff_hasStrictFDerivAt_add {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {h f : E → ℝ} {h' : E →L[ℝ] ℝ} {x : E}
    (hh : HasStrictFDerivAt h h' x) :
    clarkeSubdiff (h + f) x = {h'} + clarkeSubdiff f x := by
  rw [add_comm h f, add_comm ({h'} : Set (E →L[ℝ] ℝ)) (clarkeSubdiff f x)]
  exact clarkeSubdiff_add_hasStrictFDerivAt hh

/-- Exact dual-space smooth subtraction rule: `clarkeSubdiff (f - h) x = clarkeSubdiff f x + {-h'}`.
-/
theorem clarkeSubdiff_sub_hasStrictFDerivAt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f h : E → ℝ} {h' : E →L[ℝ] ℝ} {x : E}
    (hh : HasStrictFDerivAt h h' x) :
    clarkeSubdiff (f - h) x = clarkeSubdiff f x + {-h'} := by
  rw [sub_eq_add_neg]
  exact clarkeSubdiff_add_hasStrictFDerivAt (hasStrictFDerivAt_neg' hh)

/-- Clarke regularity is invariant under adding a function with a strict Fréchet derivative at `x`.
-/
theorem isClarkeRegularAt_add_hasStrictFDerivAt_iff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f h : E → ℝ} {h' : E →L[ℝ] ℝ} {x : E}
    (hf : IsLocallyLipschitzAt f x) (hh : HasStrictFDerivAt h h' x) :
    IsClarkeRegularAt (f + h) x ↔ IsClarkeRegularAt f x := by
  have hlip_h : IsLocallyLipschitzAt h x := isLocallyLipschitzAt_of_hasStrictFDerivAt' hh
  have hlip_fh : IsLocallyLipschitzAt (f + h) x := hf.add hlip_h
  refine ⟨fun hfh ↦ ?_, fun hf_reg ↦
    isClarkeRegularAt_add' hf hlip_h hf_reg (isClarkeRegularAt_of_hasStrictFDerivAt' hh)⟩
  have hsub := isClarkeRegularAt_add' hlip_fh hlip_h.neg hfh
    (isClarkeRegularAt_of_hasStrictFDerivAt' (hasStrictFDerivAt_neg' hh))
  simpa [add_neg_cancel_right] using hsub

end SmoothPerturbation

/-! ### Finite Pointwise Minima (`Finset.inf'`) -/

section FiniteMinCalculus

/-- Local Lipschitzness of a finite pointwise minimum `s.inf' hs (fun l ↦ φ l z)`. -/
theorem isLocallyLipschitzAt_inf' {E ι : Type*} [SeminormedAddCommGroup E] (s : Finset ι)
    (hs : s.Nonempty) {φ : ι → E → ℝ} {x : E} (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) x) :
    IsLocallyLipschitzAt (fun z ↦ s.inf' hs fun l ↦ φ l z) x := by
  have hneg : IsLocallyLipschitzAt (fun z ↦ s.sup' hs fun l ↦ -φ l z) x :=
    isLocallyLipschitzAt_finset_sup' hs fun l hl ↦ (hφ l hl).neg
  have hfun : (fun z ↦ s.inf' hs fun l ↦ φ l z) = -(fun z ↦ s.sup' hs fun l ↦ -φ l z) := by
    ext z; rw [Pi.neg_apply, ← neg_inf'_eq_sup'_neg s hs (fun l ↦ φ l z), neg_neg]
  rw [hfun]
  exact hneg.neg

/-- Normed-space pointwise minimum inclusion for Clarke generalized gradients: for locally
Lipschitz `φ l`, `clarkeSubdiff (inf' φ) x` is contained in the convex hull of the active
subdifferentials. -/
theorem clarkeSubdiff_inf'_subset {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (hs : s.Nonempty)
    {φ : ι → E → ℝ} {x : E} (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) x) :
    clarkeSubdiff (fun z ↦ s.inf' hs fun l ↦ φ l z) x ⊆
      convexHull ℝ (⋃ l ∈ s.filter (fun l ↦ φ l x = s.inf' hs fun j ↦ φ j x),
        clarkeSubdiff (φ l) x) := by
  classical
  let Φ : E → ℝ := fun z ↦ s.inf' hs fun l ↦ φ l z
  let s_act : Finset ι := s.filter (fun l ↦ φ l x = Φ x)
  have hnegΦ : -Φ = fun z ↦ s.sup' hs fun l ↦ (-φ l) z := by
    ext z; exact neg_inf'_eq_sup'_neg s hs (fun l ↦ φ l z)
  intro ξ hξ
  have hneg_ξ : -ξ ∈ clarkeSubdiff (fun z ↦ s.sup' hs fun l ↦ (-φ l) z) x := by
    rw [← hnegΦ, clarkeSubdiff_neg Φ x, Set.mem_neg, neg_neg]
    exact hξ
  obtain ⟨w, z, hw0, hw1, hcomp, hz_mem, hsum⟩ :=
    clarkeSubdiff_sup'_subset hs (fun l hl ↦ (hφ l hl).neg) hneg_ξ
  have hξ_sum : ξ = ∑ l ∈ s, w l • (-z l) := by
    have h1 : ξ = -(∑ l ∈ s, w l • z l) := by
      have := congrArg Neg.neg hsum
      rwa [neg_neg] at this
    rw [h1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ (smul_neg (w l) (z l)).symm
  have hsub_sum : ξ = ∑ l ∈ s_act, w l • (-z l) := by
    rw [hξ_sum]
    exact (Finset.sum_subset (Finset.filter_subset _ s) fun l hl hnot ↦ by
      have hne : -φ l x - s.sup' hs (fun j ↦ -φ j x) ≠ 0 := by
        rw [← neg_inf'_eq_sup'_neg s hs (fun j ↦ φ j x)]
        intro heq
        exact hnot (Finset.mem_filter.2 ⟨hl, by linarith⟩)
      have hw0_l : w l = 0 := (mul_eq_zero.1 (hcomp l hl)).resolve_right hne
      rw [hw0_l, zero_smul]).symm
  have hw_act_sum : ∑ l ∈ s_act, w l = 1 := by
    rw [← hw1]
    exact Finset.sum_subset (Finset.filter_subset _ s) fun l hl hnot ↦ by
      have hne : -φ l x - s.sup' hs (fun j ↦ -φ j x) ≠ 0 := by
        rw [← neg_inf'_eq_sup'_neg s hs (fun j ↦ φ j x)]
        intro heq
        exact hnot (Finset.mem_filter.2 ⟨hl, by linarith⟩)
      exact (mul_eq_zero.1 (hcomp l hl)).resolve_right hne
  have hcm : s_act.centerMass w (fun l ↦ -z l) = ∑ l ∈ s_act, w l • (-z l) := by
    rw [Finset.centerMass, hw_act_sum, inv_one, one_smul]
  rw [hsub_sum, ← hcm]
  refine s_act.centerMass_mem_convexHull (fun l hl ↦ hw0 l (Finset.mem_filter.1 hl).1)
    (by rw [hw_act_sum]; positivity) fun l hl ↦ mem_iUnion₂.2 ⟨l, hl, ?_⟩
  have hzl := hz_mem l (Finset.mem_filter.1 hl).1
  rwa [clarkeSubdiff_neg, Set.mem_neg] at hzl

private lemma hasFDerivAt_neg' {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {h' : E →L[ℝ] ℝ} {x : E} (hh : HasFDerivAt h h' x) :
    HasFDerivAt (-h) (-h') x :=
  hasFDerivAt_iff_isLittleO.2 (hh.isLittleO.neg_left.congr_left fun y ↦ by
    simp only [Pi.neg_apply, neg_apply]; ring)

/-- Active-branch Fréchet derivative membership for `clarkeSubdiff` of a finite pointwise minimum:
if `l₀ ∈ s` attains `φ l₀ x = s.inf' hs (fun j ↦ φ j x)` and `HasFDerivAt (φ l₀) dφ₀ x`, then
`dφ₀ ∈ clarkeSubdiff (fun z ↦ s.inf' hs fun l ↦ φ l z) x`. -/
theorem mem_clarkeSubdiff_inf'_of_hasFDerivAt_of_active {E ι : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (hs : s.Nonempty) {φ : ι → E → ℝ} {x : E}
    {l₀ : ι} (hl₀ : l₀ ∈ s) (hact : φ l₀ x = s.inf' hs fun j ↦ φ j x)
    {dφ₀ : E →L[ℝ] ℝ} (hdφ₀ : HasFDerivAt (φ l₀) dφ₀ x) :
    dφ₀ ∈ clarkeSubdiff (fun z ↦ s.inf' hs fun l ↦ φ l z) x := by
  let Φ : E → ℝ := fun z ↦ s.inf' hs fun l ↦ φ l z
  have hneg : -dφ₀ ∈ clarkeSubdiff (-Φ) x := by
    intro v
    have hgateaux := hasGateauxDerivAt_of_hasFDerivAt (hasFDerivAt_neg' hdφ₀) v
    have hreal : Tendsto (fun t : ℝ ↦ ((-φ l₀) (x + t • v) - (-φ l₀) x) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (-dφ₀ v)) := by
      simpa [div_eq_inv_mul] using hgateaux
    refine (ereal_le_limsup_slice_of_tendsto' hreal).trans ?_
    refine (Filter.limsup_le_limsup ?_).trans (limsup_slice_le_clarkeDirDeriv' (-Φ) x v)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    rw [EReal.coe_le_coe_iff]
    have hle_t : Φ (x + t • v) ≤ φ l₀ (x + t • v) :=
      Finset.inf'_le (fun l ↦ φ l (x + t • v)) hl₀
    have hnum : -φ l₀ (x + t • v) - -φ l₀ x ≤ -Φ (x + t • v) - -Φ x := by
      linarith [hact]
    exact div_le_div_of_nonneg_right hnum (le_of_lt ht)
  rw [clarkeSubdiff_neg Φ x, Set.mem_neg, neg_neg] at hneg
  exact hneg

/-- Active-branch strict Fréchet derivative membership for `clarkeSubdiff` of a finite pointwise
minimum. -/
theorem mem_clarkeSubdiff_inf'_of_active {E ι : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (hs : s.Nonempty) {φ : ι → E → ℝ} {x : E}
    {l₀ : ι} (hl₀ : l₀ ∈ s) (hact : φ l₀ x = s.inf' hs fun j ↦ φ j x)
    {dφ₀ : E →L[ℝ] ℝ} (hdφ₀ : HasStrictFDerivAt (φ l₀) dφ₀ x) :
    dφ₀ ∈ clarkeSubdiff (fun z ↦ s.inf' hs fun l ↦ φ l z) x :=
  mem_clarkeSubdiff_inf'_of_hasFDerivAt_of_active s hs hl₀ hact hdφ₀.hasFDerivAt

/-- Active-branch Fréchet gradient membership for `clarkeGradSubdiff` of a finite pointwise
minimum in any real inner product space. -/
theorem mem_clarkeGradSubdiff_inf'_of_hasFDerivAt_of_active {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (s : Finset ι) (hs : s.Nonempty) {φ : ι → H → ℝ} {x : H}
    {l₀ : ι} (hl₀ : l₀ ∈ s) (hact : φ l₀ x = s.inf' hs fun j ↦ φ j x)
    {g₀ : H} (hdφ₀ : HasFDerivAt (φ l₀) (innerSL ℝ g₀) x) :
    g₀ ∈ clarkeGradSubdiff (fun z ↦ s.inf' hs fun l ↦ φ l z) x :=
  mem_clarkeSubdiff_inf'_of_hasFDerivAt_of_active s hs hl₀ hact hdφ₀

/-- Active-branch strict gradient membership for `clarkeGradSubdiff` of a finite pointwise minimum
in any real inner product space. -/
theorem mem_clarkeGradSubdiff_inf'_of_active {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (s : Finset ι) (hs : s.Nonempty) {φ : ι → H → ℝ} {x : H}
    {l₀ : ι} (hl₀ : l₀ ∈ s) (hact : φ l₀ x = s.inf' hs fun j ↦ φ j x)
    {g₀ : H} (hdφ₀ : HasStrictFDerivAt (φ l₀) (innerSL ℝ g₀) x) :
    g₀ ∈ clarkeGradSubdiff (fun z ↦ s.inf' hs fun l ↦ φ l z) x :=
  mem_clarkeSubdiff_inf'_of_active s hs hl₀ hact hdφ₀

/-- Exact normed-space pointwise minimum rule for `clarkeSubdiff` when each active branch
has Clarke-regular negation `-φ l` at `x`. -/
theorem clarkeSubdiff_inf'_eq_convexHull_of_isClarkeRegularAt_neg {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι)
    (hs : s.Nonempty) {φ : ι → E → ℝ} {x : E}
    (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) x)
    (hreg : ∀ l ∈ s, φ l x = (s.inf' hs fun j ↦ φ j x) → IsClarkeRegularAt (-φ l) x) :
    clarkeSubdiff (fun z ↦ s.inf' hs fun l ↦ φ l z) x =
      convexHull ℝ (⋃ l ∈ s.filter (fun l ↦ φ l x = s.inf' hs fun j ↦ φ j x),
        clarkeSubdiff (φ l) x) := by
  let Φ : E → ℝ := fun z ↦ s.inf' hs fun l ↦ φ l z
  refine Subset.antisymm (clarkeSubdiff_inf'_subset s hs hφ)
    (convexHull_min ?_ (convex_clarkeSubdiff Φ x))
  rintro ξ hξ
  simp only [mem_iUnion, exists_prop] at hξ
  obtain ⟨l, hl, hξl⟩ := hξ
  obtain ⟨hls, hact⟩ := Finset.mem_filter.1 hl
  have hneg_mem : -ξ ∈ clarkeSubdiff (-Φ) x := by
    intro v
    have hlip_l : IsLocallyLipschitzAt (-φ l) x := (hφ l hls).neg
    have ⟨_, hK_l⟩ := hlip_l
    have hlim := isClarkeRegularAt_tendsto_slope' hlip_l (hreg l hls hact) v
    have hdir_le : clarkeDirDeriv (-φ l) x v ≤ clarkeDirDeriv (-Φ) x v := by
      rw [← hK_l.coe_toReal_clarkeDirDeriv v]
      refine (ereal_le_limsup_slice_of_tendsto' hlim).trans ?_
      refine (Filter.limsup_le_limsup ?_).trans (limsup_slice_le_clarkeDirDeriv' (-Φ) x v)
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      rw [EReal.coe_le_coe_iff]
      have hle_t : Φ (x + t • v) ≤ φ l (x + t • v) :=
        Finset.inf'_le (fun j ↦ φ j (x + t • v)) hls
      have hnum : -φ l (x + t • v) - -φ l x ≤ -Φ (x + t • v) - -Φ x := by
        change -φ l (x + t • v) - -φ l x ≤ -Φ (x + t • v) - -(s.inf' hs fun j ↦ φ j x)
        linarith [hact]
      exact div_le_div_of_nonneg_right hnum (le_of_lt ht)
    have hneg_ξl : -ξ ∈ clarkeSubdiff (-φ l) x := by
      rw [clarkeSubdiff_neg, Set.mem_neg, neg_neg]
      exact hξl
    exact (hneg_ξl v).trans hdir_le
  rw [clarkeSubdiff_neg Φ x, Set.mem_neg, neg_neg] at hneg_mem
  exact hneg_mem

/-- Exact Hilbert-space primal pointwise minimum rule for `clarkeGradSubdiff` in a complete
real inner product space when each active branch has Clarke-regular negation `-φ l` at `x`. -/
theorem clarkeGradSubdiff_inf'_eq_convexHull_of_isClarkeRegularAt_neg {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (s : Finset ι)
    (hs : s.Nonempty) {φ : ι → H → ℝ} {x : H}
    (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) x)
    (hreg : ∀ l ∈ s, φ l x = (s.inf' hs fun j ↦ φ j x) → IsClarkeRegularAt (-φ l) x) :
    clarkeGradSubdiff (fun z ↦ s.inf' hs fun l ↦ φ l z) x =
      convexHull ℝ (⋃ l ∈ s.filter (fun l ↦ φ l x = s.inf' hs fun j ↦ φ j x),
        clarkeGradSubdiff (φ l) x) := by
  let Φ : H → ℝ := fun z ↦ s.inf' hs fun l ↦ φ l z
  have hdual : clarkeSubdiff Φ x =
      convexHull ℝ (⋃ l ∈ s.filter (fun l ↦ φ l x = s.inf' hs fun j ↦ φ j x),
        clarkeSubdiff (φ l) x) :=
    clarkeSubdiff_inf'_eq_convexHull_of_isClarkeRegularAt_neg s hs hφ hreg
  have himg : (innerSL ℝ '' convexHull ℝ (⋃ l ∈ s.filter (fun l ↦ φ l x = s.inf' hs fun j ↦ φ j x),
      clarkeGradSubdiff (φ l) x)) =
      convexHull ℝ (⋃ l ∈ s.filter (fun l ↦ φ l x = s.inf' hs fun j ↦ φ j x),
        clarkeSubdiff (φ l) x) := by
    change ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).toLinearMap '' _) = _
    rw [LinearMap.image_convexHull]
    congr 1
    ext ξ
    simp only [mem_image, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨g, ⟨l, hl, hg⟩, rfl⟩
      exact ⟨l, hl, hg⟩
    · rintro ⟨l, hl, hξ⟩
      let g := (InnerProductSpace.toDual ℝ H).symm ξ
      have hg_eq : innerSL ℝ g = ξ := by
        have h1 : InnerProductSpace.toDual ℝ H g = ξ := LinearIsometryEquiv.apply_symm_apply _ ξ
        rwa [show InnerProductSpace.toDual ℝ H g = innerSL ℝ g from by ext v; rfl] at h1
      exact ⟨g, ⟨l, hl, by rwa [mem_clarkeGradSubdiff_iff, hg_eq]⟩, hg_eq⟩
  ext g
  rw [mem_clarkeGradSubdiff_iff, hdual, ← himg]
  exact innerSL_inj.mem_set_image

/-- Exact dual-space pointwise minimum rule in any real normed space `E` when every active branch
`φ l` (`φ l x = s.inf' hs (fun j ↦ φ j x)`) has strict Fréchet derivative `dφ l` at `x`. -/
theorem clarkeSubdiff_inf'_eq_convexHull_of_hasStrictFDerivAt {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (hs : s.Nonempty) {φ : ι → E → ℝ} {dφ : ι → E →L[ℝ] ℝ}
    {x : E} (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) x)
    (hdφ : ∀ l ∈ s, φ l x = (s.inf' hs fun j ↦ φ j x) → HasStrictFDerivAt (φ l) (dφ l) x) :
    clarkeSubdiff (fun z ↦ s.inf' hs fun l ↦ φ l z) x =
      convexHull ℝ (⋃ l ∈ s.filter (fun l ↦ φ l x = s.inf' hs fun j ↦ φ j x), {dφ l}) := by
  classical
  let Φ : E → ℝ := fun z ↦ s.inf' hs fun l ↦ φ l z
  let s_act : Finset ι := s.filter (fun l ↦ φ l x = Φ x)
  have hnegΦ : -Φ = fun z ↦ s.sup' hs fun l ↦ (-φ l) z := by
    ext z; exact neg_inf'_eq_sup'_neg s hs (fun l ↦ φ l z)
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_clarkeSubdiff Φ x))
  · intro ξ hξ
    have hneg_ξ : -ξ ∈ clarkeSubdiff (fun z ↦ s.sup' hs fun l ↦ (-φ l) z) x := by
      rw [← hnegΦ, clarkeSubdiff_neg Φ x, Set.mem_neg, neg_neg]
      exact hξ
    obtain ⟨w, z, hw0, hw1, hcomp, hz_mem, hsum⟩ :=
      clarkeSubdiff_sup'_subset hs (fun l hl ↦ (hφ l hl).neg) hneg_ξ
    have hξ_sum : ξ = ∑ l ∈ s, w l • (-z l) := by
      have h1 : ξ = -(∑ l ∈ s, w l • z l) := by
        have := congrArg Neg.neg hsum
        rwa [neg_neg] at this
      rw [h1, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ (smul_neg (w l) (z l)).symm
    have hsub_sum : ξ = ∑ l ∈ s_act, w l • dφ l := by
      rw [hξ_sum]
      calc ∑ l ∈ s, w l • (-z l)
          = ∑ l ∈ s_act, w l • (-z l) := (Finset.sum_subset (Finset.filter_subset _ s)
            fun l hl hnot ↦ by
              have hne : -φ l x - s.sup' hs (fun j ↦ -φ j x) ≠ 0 := by
                rw [← neg_inf'_eq_sup'_neg s hs (fun j ↦ φ j x)]
                intro heq
                exact hnot (Finset.mem_filter.2 ⟨hl, by linarith⟩)
              have hw0_l : w l = 0 := (mul_eq_zero.1 (hcomp l hl)).resolve_right hne
              rw [hw0_l, zero_smul]).symm
        _ = ∑ l ∈ s_act, w l • dφ l := Finset.sum_congr rfl fun l hl ↦ by
            have hl_mem := Finset.mem_filter.1 hl
            have hsing := (hdφ l hl_mem.1 hl_mem.2).neg.clarkeSubdiff_eq_singleton
            have hz_eq : z l = -dφ l := by simpa [hsing] using hz_mem l hl_mem.1
            rw [hz_eq, neg_neg]
    have hw_act_sum : ∑ l ∈ s_act, w l = 1 := by
      rw [← hw1]
      exact Finset.sum_subset (Finset.filter_subset _ s) fun l hl hnot ↦ by
        have hne : -φ l x - s.sup' hs (fun j ↦ -φ j x) ≠ 0 := by
          rw [← neg_inf'_eq_sup'_neg s hs (fun j ↦ φ j x)]
          intro heq
          exact hnot (Finset.mem_filter.2 ⟨hl, by linarith⟩)
        exact (mul_eq_zero.1 (hcomp l hl)).resolve_right hne
    have hcm : s_act.centerMass w dφ = ∑ l ∈ s_act, w l • dφ l := by
      rw [Finset.centerMass, hw_act_sum, inv_one, one_smul]
    rw [hsub_sum, ← hcm]
    refine s_act.centerMass_mem_convexHull (fun l hl ↦ hw0 l (Finset.mem_filter.1 hl).1)
      (by positivity) fun l hl ↦ mem_iUnion₂.2 ⟨l, hl, mem_singleton (dφ l)⟩
  · rintro ξ hξ
    simp only [mem_iUnion, mem_singleton_iff, exists_prop] at hξ
    obtain ⟨l, hl, rfl⟩ := hξ
    have hl_mem := Finset.mem_filter.1 hl
    exact mem_clarkeSubdiff_inf'_of_active s hs hl_mem.1 hl_mem.2 (hdφ l hl_mem.1 hl_mem.2)

/-- Exact Hilbert-space primal pointwise minimum rule for `clarkeGradSubdiff` in any real inner
product space `H` when every active branch `φ l` has strict Fréchet derivative `innerSL ℝ (g l)`
at `x`. -/
theorem clarkeGradSubdiff_inf'_eq_convexHull_of_hasStrictFDerivAt {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (s : Finset ι) (hs : s.Nonempty)
    {φ : ι → H → ℝ} {g : ι → H} {x : H} (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) x)
    (hdφ : ∀ l ∈ s, φ l x = (s.inf' hs fun j ↦ φ j x) →
      HasStrictFDerivAt (φ l) (innerSL ℝ (g l)) x) :
    clarkeGradSubdiff (fun z ↦ s.inf' hs fun l ↦ φ l z) x =
      convexHull ℝ (⋃ l ∈ s.filter (fun l ↦ φ l x = s.inf' hs fun j ↦ φ j x), {g l}) := by
  let Φ : H → ℝ := fun z ↦ s.inf' hs fun l ↦ φ l z
  have hdual := clarkeSubdiff_inf'_eq_convexHull_of_hasStrictFDerivAt s hs hφ hdφ
  have himg : (innerSL ℝ '' convexHull ℝ
      (⋃ l ∈ s.filter (fun l ↦ φ l x = s.inf' hs fun j ↦ φ j x), {g l})) =
      convexHull ℝ (⋃ l ∈ s.filter (fun l ↦ φ l x = s.inf' hs fun j ↦ φ j x),
        {innerSL ℝ (g l)}) := by
    change ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).toLinearMap '' _) = _
    rw [LinearMap.image_convexHull]
    congr 1
    ext ξ
    simp [eq_comm]
  ext γ
  rw [mem_clarkeGradSubdiff_iff, hdual, ← himg]
  exact innerSL_inj.mem_set_image

end FiniteMinCalculus

/-! ### Concrete Finite-Dimensional Witnesses -/

section Witnesses

private lemma innerSL_eucl2_single (i : Fin 2) :
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) =
      innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) := by
  ext v
  simp only [EuclideanSpace.proj, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · simp

/-- Concrete 2D pointwise-minimum witness at the diagonal kink `0`:
`clarkeGradSubdiff (fun u : EuclideanSpace ℝ (Fin 2) ↦ min (u 0) (u 1)) 0` equals the convex hull
of `{EuclideanSpace.single 0 1, EuclideanSpace.single 1 1}`. -/
theorem clarkeGradSubdiff_min_fin2_witness :
    clarkeGradSubdiff (fun u : EuclideanSpace ℝ (Fin 2) ↦ min (u 0) (u 1)) 0 =
      convexHull ℝ {EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)} := by
  let s : Finset (Fin 2) := Finset.univ
  have hs : s.Nonempty := ⟨0, Finset.mem_univ 0⟩
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i u ↦ u i
  have hmin_eq : (fun u : EuclideanSpace ℝ (Fin 2) ↦ min (u 0) (u 1)) =
      fun u ↦ s.inf' hs fun i ↦ φ i u := by
    ext u
    exact le_antisymm
      (Finset.le_inf' _ _ fun i _ ↦ by
        fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _])
      (le_min (Finset.inf'_le (fun i ↦ φ i u) (Finset.mem_univ 0))
        (Finset.inf'_le (fun i ↦ φ i u) (Finset.mem_univ 1)))
  have hsfd (i : Fin 2) :
      HasStrictFDerivAt (φ i) (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) 0 := by
    rw [← innerSL_eucl2_single i]
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasStrictFDerivAt
  have hφ_lip : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) 0 :=
    fun i _ ↦ isLocallyLipschitzAt_of_hasStrictFDerivAt' (hsfd i)
  rw [hmin_eq, clarkeGradSubdiff_inf'_eq_convexHull_of_hasStrictFDerivAt s hs hφ_lip
    fun i _ _ ↦ hsfd i]
  have hact : s.filter (fun i ↦ φ i 0 = s.inf' hs fun j ↦ φ j 0) = Finset.univ := by
    ext i; simp [s, φ]
  rw [hact]
  congr 1
  ext v
  simp [Fin.exists_fin_two, eq_comm]

/-- Off-diagonal 2D pointwise-minimum witness: at `x = EuclideanSpace.single 1 1`, only coordinate
`0` is active and `clarkeGradSubdiff` collapses to `{EuclideanSpace.single 0 1}`. -/
theorem clarkeGradSubdiff_min_fin2_offDiag_witness :
    clarkeGradSubdiff (fun u : EuclideanSpace ℝ (Fin 2) ↦ min (u 0) (u 1))
      (EuclideanSpace.single 1 (1 : ℝ)) = {EuclideanSpace.single 0 (1 : ℝ)} := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let s : Finset (Fin 2) := Finset.univ
  have hs : s.Nonempty := ⟨0, Finset.mem_univ 0⟩
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i u ↦ u i
  have hmin_eq : (fun u : EuclideanSpace ℝ (Fin 2) ↦ min (u 0) (u 1)) =
      fun u ↦ s.inf' hs fun i ↦ φ i u := by
    ext u
    exact le_antisymm
      (Finset.le_inf' _ _ fun i _ ↦ by
        fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _])
      (le_min (Finset.inf'_le (fun i ↦ φ i u) (Finset.mem_univ 0))
        (Finset.inf'_le (fun i ↦ φ i u) (Finset.mem_univ 1)))
  have hsfd (i : Fin 2) :
      HasStrictFDerivAt (φ i) (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) x₀ := by
    rw [← innerSL_eucl2_single i]
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasStrictFDerivAt
  have hφ_lip : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) x₀ :=
    fun i _ ↦ isLocallyLipschitzAt_of_hasStrictFDerivAt' (hsfd i)
  change clarkeGradSubdiff (fun u ↦ min (u 0) (u 1)) x₀ = _
  rw [hmin_eq, clarkeGradSubdiff_inf'_eq_convexHull_of_hasStrictFDerivAt s hs hφ_lip
    fun i _ _ ↦ hsfd i]
  have hinf_val : (s.inf' hs fun j ↦ φ j x₀) = 0 := by
    have h0 : φ 0 x₀ = 0 := by simp [φ, x₀]
    have h1 : φ 1 x₀ = 1 := by simp [φ, x₀]
    exact le_antisymm ((Finset.inf'_le (fun j ↦ φ j x₀) (Finset.mem_univ 0)).trans_eq h0)
      (Finset.le_inf' hs _ fun j _ ↦ by fin_cases j <;> simp [h0, h1])
  have hact : s.filter (fun i ↦ φ i x₀ = s.inf' hs fun j ↦ φ j x₀) = {0} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton, hinf_val]
    fin_cases i
    · simp [s, φ, x₀]
    · simp [s, φ, x₀]
  rw [hact]
  simp [convexHull_singleton]

/-- Concrete 1D smooth-plus-nonsmooth witness: `clarkeSubdiff (fun t : ℝ ↦ |t| + t) 0` shifts
`[-1, 1]` to `[0, 2]`. -/
theorem clarkeSubdiff_abs_add_id_witness :
    clarkeSubdiff (fun t : ℝ ↦ |t| + t) 0 = {ξ : ℝ →L[ℝ] ℝ | ξ 1 ∈ Set.Icc (0 : ℝ) 2} := by
  have hfun : (fun t : ℝ ↦ |t| + t) = (abs : ℝ → ℝ) + (id : ℝ → ℝ) := rfl
  have hid : HasStrictFDerivAt (id : ℝ → ℝ) (ContinuousLinearMap.id ℝ ℝ) 0 :=
    (ContinuousLinearMap.id ℝ ℝ).hasStrictFDerivAt
  rw [hfun, clarkeSubdiff_add_hasStrictFDerivAt hid]
  have habs : clarkeSubdiff (abs : ℝ → ℝ) 0 = {ξ : ℝ →L[ℝ] ℝ | ξ 1 ∈ Set.Icc (-1 : ℝ) 1} := by
    have hneg : clarkeSubdiff (fun t : ℝ ↦ -|t|) 0 = clarkeSubdiff (-(abs : ℝ → ℝ)) 0 := rfl
    rw [clarkeSubdiff_neg_abs_zero] at hneg
    rw [clarkeSubdiff_neg] at hneg
    ext ξ
    have hmem : (-ξ ∈ ({η : ℝ →L[ℝ] ℝ | η 1 ∈ Set.Icc (-1 : ℝ) 1} : Set (ℝ →L[ℝ] ℝ))) ↔
        (-ξ ∈ -clarkeSubdiff (abs : ℝ → ℝ) 0) :=
      Set.ext_iff.1 hneg (-ξ)
    rw [Set.neg_mem_neg] at hmem
    change (-1 ≤ (-ξ) 1 ∧ (-ξ) 1 ≤ 1) ↔ ξ ∈ clarkeSubdiff (abs : ℝ → ℝ) 0 at hmem
    have hneg1 : (-ξ) 1 = -(ξ 1) := rfl
    rw [hneg1] at hmem
    change _ ↔ (-1 ≤ ξ 1 ∧ ξ 1 ≤ 1)
    rw [← hmem]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [habs]
  ext ξ
  rw [Set.mem_add]
  change (∃ η, (-1 ≤ η 1 ∧ η 1 ≤ 1) ∧ ∃ y ∈ ({ContinuousLinearMap.id ℝ ℝ} : Set (ℝ →L[ℝ] ℝ)),
    η + y = ξ) ↔ (0 ≤ ξ 1 ∧ ξ 1 ≤ 2)
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨η, ⟨hlo, hhi⟩, rfl⟩
    have h1 : (η + ContinuousLinearMap.id ℝ ℝ) 1 = η 1 + 1 := rfl
    rw [h1]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨ξ - ContinuousLinearMap.id ℝ ℝ, ⟨?_, ?_⟩, sub_add_cancel _ _⟩
    · have h1 : (ξ - ContinuousLinearMap.id ℝ ℝ) 1 = ξ 1 - 1 := rfl
      linarith
    · have h1 : (ξ - ContinuousLinearMap.id ℝ ℝ) 1 = ξ 1 - 1 := rfl
      linarith

end Witnesses

end VariationalAnalysis
