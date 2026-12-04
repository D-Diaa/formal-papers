module

public import Mathlib.Geometry.Diffeology.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Calculus.CoordinateDeriv

/-!
# Smooth Zero-Extension, Curve Interpolation, and Boman's Theorem

This module develops three pillars of finite- and infinite-dimensional smooth calculus and
diffeological topology:

1. **Smooth zero-extension (`ContDiff.contDiff_zeroExtend_smul`,
   `ContDiff.contDiff_zeroExtend_mul`)**: multiplying a $C^\infty$ map `f` on an open set `U` by a
   global $C^\infty$ scalar cutoff `b` whose topological support `tsupport b` lies in `U`, and
   extending by `0` outside `U` (via `Set.indicator`), yields a globally $C^\infty$ map. A sharp
   counterexample on `ℝ` (`ContDiff.exists_not_contDiff_zeroExtend_mul_of_eq_zero_compl`) shows
   that merely assuming `∀ x ∉ U, b x = 0` without `tsupport b ⊆ U` fails.
2. **Smooth curve interpolation and curve-determined topology
   (`ContDiff.exists_contDiff_curve_through_seq`,
   `ContDiff.exists_contDiff_curve_affine_segments`,
   `ContDiff.isOpen_of_forall_contDiff_curve_preimage`,
   `ContDiff.isOpen_dTopology_iff_forall_onePlot`)**: every convergent sequence in a real normed
   space admits a subsequence lying on a smooth curve `γ : ℝ → E`, and fast-converging pairs of
   basepoints and directions admit a smooth curve containing prescribed affine segments. As a
   consequence, the norm topology on any real normed space is final with respect to smooth curves,
   and the $D$-topology of every diffeological space is determined by smooth $1$-plots (equivalently
   smooth curves `ℝ → X`).
3. **Boman's theorem (`ContDiff.contDiffOn_iff_comp_contDiff_curve`,
   `ContDiff.contDiff_iff_comp_contDiff_curve`)**: a function on an open subset of
   `EuclideanSpace ℝ (Fin n)` valued in `ℝ` (or any finite-dimensional real normed space) is
   $C^\infty$ if and only if its composition with every smooth curve `γ : ℝ → U` is $C^\infty$.

## Main declarations

* `ContDiff.contDiff_zeroExtend_smul`, `ContDiff.contDiff_zeroExtend_mul`: smooth zero-extension of
  products with a smooth cutoff supported in an open set `U`.
* `ContDiff.exists_not_contDiff_zeroExtend_mul_of_eq_zero_compl`: sharpness counterexample on `ℝ`
  showing that `∀ x ∉ U, b x = 0` does not suffice for smooth zero-extension.
* `ContDiff.exists_contDiff_curve_through_seq`: smooth curve interpolating a subsequence of any
  convergent sequence in a real normed space.
* `ContDiff.exists_contDiff_curve_affine_segments`: smooth curve interpolating affine segments
  around a fast-converging sequence of points and vectors.
* `ContDiff.isOpen_of_forall_contDiff_curve_preimage`: openness in a real normed space is detected
  by preimages under smooth curves.
* `ContDiff.isOpen_dTopology_iff_forall_onePlot`,
  `ContDiff.isOpen_dTopology_iff_forall_realCurve`: the $D$-topology of any diffeological space is
  determined by smooth $1$-plots (equivalently smooth curves `ℝ → X`).
* `ContDiff.contDiffOn_iff_comp_contDiff_curve`, `ContDiff.contDiff_iff_comp_contDiff_curve`:
  Boman's theorem on open subsets of `EuclideanSpace ℝ (Fin n)` and globally.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace ContDiff

/-! ### Section 1: Smooth zero-extension and sharpness counterexample -/

section ZeroExtension

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Multiplying a `C^∞` map `f : E → F` on an open set `U` by a globally `C^∞` scalar cutoff
`b : E → ℝ` with `tsupport b ⊆ U` and extending by `0` outside `U` yields a globally `C^∞` map. -/
theorem contDiff_zeroExtend_smul {U : Set E} (hU : IsOpen U) {f : E → F} {b : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hb : ContDiff ℝ ∞ b) (hsupp : tsupport b ⊆ U) :
    ContDiff ℝ ∞ (U.indicator (fun x ↦ b x • f x)) := by
  have heq : U.indicator (fun x ↦ b x • f x) = fun x ↦ b x • f x := by
    ext x
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsupp h)), zero_smul]
  rw [heq]
  exact hf.contDiff_smul_of_tsupport_subset hU hb.contDiffOn hsupp

/-- Scalar-valued version of `ContDiff.contDiff_zeroExtend_smul`. -/
theorem contDiff_zeroExtend_mul {U : Set E} (hU : IsOpen U) {f b : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hb : ContDiff ℝ ∞ b) (hsupp : tsupport b ⊆ U) :
    ContDiff ℝ ∞ (U.indicator (fun x ↦ b x * f x)) :=
  contDiff_zeroExtend_smul hU hf hb hsupp

/-- **Sharpness counterexample for smooth zero-extension**: assuming only `∀ t ∉ U, b t = 0`
instead of `tsupport b ⊆ U` does not guarantee that the zero-extension of `b * f` is smooth (or
even continuous). Witness: `U = (0, ∞)`, `b = expNegInvGlue`, `f(t) = exp(1 / t)`. -/
theorem exists_not_contDiff_zeroExtend_mul_of_eq_zero_compl :
    ∃ (U : Set ℝ) (b f : ℝ → ℝ), IsOpen U ∧ ContDiff ℝ ∞ b ∧ (∀ t ∉ U, b t = 0) ∧
      ContDiffOn ℝ ∞ f U ∧ ¬ ContDiff ℝ ∞ (U.indicator (fun t ↦ b t * f t)) := by
  refine ⟨Ioi (0 : ℝ), expNegInvGlue, fun t ↦ Real.exp (1 / t), isOpen_Ioi,
    expNegInvGlue.contDiff, fun t ht ↦ expNegInvGlue.zero_of_nonpos (not_lt.mp ht),
    Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.div contDiffOn_id fun _ ht ↦ ne_of_gt ht),
    fun hcd ↦ ?_⟩
  let g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun t ↦ expNegInvGlue t * Real.exp (1 / t))
  have hg_pos {t : ℝ} (ht : 0 < t) : g t = 1 := by
    have hmem : t ∈ Ioi (0 : ℝ) := ht
    have hnotle : ¬ t ≤ 0 := not_le.mpr ht
    simp only [g, indicator_of_mem hmem, expNegInvGlue, hnotle, ↓reduceIte, ← Real.exp_add]
    simp [one_div]
  have hlim1 : Tendsto (fun n : ℕ ↦ g ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n ↦ (hg_pos (by positivity)).symm
  have hlim0 : Tendsto (fun n : ℕ ↦ g ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have h0 : g 0 = 0 := indicator_of_notMem (lt_irrefl 0) _
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcomp : Tendsto (fun n : ℕ ↦ g ((n : ℝ) + 1)⁻¹) atTop (𝓝 (g 0)) :=
      (hcd.continuous.continuousAt (x := 0)).tendsto.comp hinv
    rwa [h0] at hcomp
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

end ZeroExtension

/-! ### Section 2: Smooth curve interpolation and curve-determined topology -/

section CurveInterpolation

/-- Standard unit smooth bump on `ℝ`: equal to `1` on `[-1/2, 1/2]` and supported in `(-1, 1)`. -/
private noncomputable def unitBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma unitBump_eq_one {u : ℝ} (hu : |u| ≤ 1 / 2) : unitBump u = 1 :=
  unitBump.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hu)

private lemma unitBump_eq_zero {u : ℝ} (hu : 1 ≤ |u|) : unitBump u = 0 := by
  by_contra hne
  have hmem : u ∈ ball (0 : ℝ) unitBump.rOut := unitBump.support_eq ▸ hne
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hmem
  exact not_lt_of_ge hu hmem

private lemma exists_bound_iteratedDeriv_compact {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hsupp : HasCompactSupport g) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j ≤ m, ∀ u : ℝ, |iteratedDeriv j g u| ≤ C := by
  obtain ⟨C, _, hC⟩ := hsupp.exists_bound_iteratedFDeriv hg m
  refine ⟨max C 1, le_max_right _ _, fun j hj u ↦ ?_⟩
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (hC j hj u).trans (le_max_left _ _)

private lemma norm_iteratedDeriv_affine_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a c : ℝ) (v : E) (j : ℕ) (t : ℝ) :
    ‖iteratedDeriv j (fun s : ℝ ↦ g (a * (s - c)) • v) t‖ =
      |a| ^ j * |iteratedDeriv j g (a * (t - c))| * ‖v‖ := by
  have hcomp : ContDiff ℝ ∞ (fun s : ℝ ↦ g (a * (s - c))) :=
    hg.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  rw [iteratedDeriv_smul_const (hcomp.contDiffAt.of_le (by exact_mod_cast le_top)) v, norm_smul,
    Real.norm_eq_abs]
  have hsub : iteratedDeriv j (fun s : ℝ ↦ g (a * (s - c))) t =
      iteratedDeriv j (fun s : ℝ ↦ g (a * s)) (t - c) := by
    simpa only [Function.comp_def] using
      congrFun (iteratedDeriv_comp_sub_const j (fun s : ℝ ↦ g (a * s)) c) t
  rw [hsub, iteratedDeriv_comp_const_mul (hg.of_le (by exact_mod_cast le_top)) a, abs_mul, abs_pow]

/-- Smoothly truncate a `C^∞` curve `γ : ℝ → E` with `γ t₀ ∈ U` (open) so that the reparametrized
curve stays in `U` globally and coincides with `γ` near `t₀`. -/
private lemma exists_cut_curve_in_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) {t₀ : ℝ} (ht₀ : γ t₀ ∈ U) :
    ∃ (ρ : ℝ) (cut : ℝ → ℝ), 0 < ρ ∧ ContDiff ℝ ∞ cut ∧ (∀ s, γ (cut s) ∈ U) ∧
      ∀ s, |s - t₀| ≤ ρ / 2 → cut s = s := by
  obtain ⟨ρ, hρpos, hρsub⟩ := Metric.isOpen_iff.mp (hU.preimage hγ.continuous) t₀ ht₀
  let cut : ℝ → ℝ := fun s ↦ t₀ + (s - t₀) * unitBump ((s - t₀) / ρ)
  refine ⟨ρ, cut, hρpos,
    contDiff_const.add ((contDiff_id.sub contDiff_const).mul
      (unitBump.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ρ))),
    fun s ↦ hρsub ?_, fun s hs ↦ ?_⟩
  · rw [mem_ball, Real.dist_eq]
    change |t₀ + (s - t₀) * unitBump ((s - t₀) / ρ) - t₀| < ρ
    rw [add_sub_cancel_left]
    by_cases hs : |s - t₀| < ρ
    · rw [abs_mul, abs_of_nonneg unitBump.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg _) unitBump.le_one).trans_lt hs
    · push Not at hs
      have hdiv : 1 ≤ |(s - t₀) / ρ| := by
        rw [abs_div, abs_of_pos hρpos, one_le_div hρpos]; exact hs
      simp [unitBump_eq_zero hdiv, hρpos]
  · have hdiv : |(s - t₀) / ρ| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hρpos, div_le_iff₀ hρpos]; linarith
    simp [cut, unitBump_eq_one hdiv]

private lemma dyadic_radius_le_quarter_center (k : ℕ) :
    (4 : ℝ)⁻¹ ^ (k + 1) ≤ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ k := by
  have hpow4 : (4 : ℝ)⁻¹ ^ (k + 1) = (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ 2 := by
    rw [pow_succ', ← pow_mul, mul_comm k 2, pow_mul]; norm_num
  rw [hpow4, sq]
  have h1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) k]

private lemma dyadic_bump_disjoint {k m : ℕ} (hkm : k ≠ m) (t : ℝ)
    (hk : |t - (2 : ℝ)⁻¹ ^ k| < (4 : ℝ)⁻¹ ^ (k + 1)) :
    (4 : ℝ)⁻¹ ^ (m + 1) ≤ |t - (2 : ℝ)⁻¹ ^ m| := by
  have hsep : (1 / 2 : ℝ) * max ((2 : ℝ)⁻¹ ^ k) ((2 : ℝ)⁻¹ ^ m) ≤
      |(2 : ℝ)⁻¹ ^ k - (2 : ℝ)⁻¹ ^ m| := by
    rcases lt_or_gt_of_ne hkm with hlt | hgt
    · have hm : (2 : ℝ)⁻¹ ^ m ≤ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ k :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt).trans_eq
          (by rw [pow_succ']; norm_num)
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
      rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]; linarith
    · have hk' : (2 : ℝ)⁻¹ ^ k ≤ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ m :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt).trans_eq
          (by rw [pow_succ']; norm_num)
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
      rw [max_eq_right (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have htri : |(2 : ℝ)⁻¹ ^ k - (2 : ℝ)⁻¹ ^ m| ≤ |t - (2 : ℝ)⁻¹ ^ k| + |t - (2 : ℝ)⁻¹ ^ m| := by
    have heq : (2 : ℝ)⁻¹ ^ k - (2 : ℝ)⁻¹ ^ m = (t - (2 : ℝ)⁻¹ ^ m) - (t - (2 : ℝ)⁻¹ ^ k) := by ring
    rw [heq]; linarith [abs_sub (t - (2 : ℝ)⁻¹ ^ m) (t - (2 : ℝ)⁻¹ ^ k)]
  have hsum : (4 : ℝ)⁻¹ ^ (k + 1) + (4 : ℝ)⁻¹ ^ (m + 1) ≤
      (1 / 2 : ℝ) * max ((2 : ℝ)⁻¹ ^ k) ((2 : ℝ)⁻¹ ^ m) := by
    linarith [dyadic_radius_le_quarter_center k, dyadic_radius_le_quarter_center m,
      le_max_left ((2 : ℝ)⁻¹ ^ k) ((2 : ℝ)⁻¹ ^ m), le_max_right ((2 : ℝ)⁻¹ ^ k) ((2 : ℝ)⁻¹ ^ m)]
  linarith

private lemma exists_nhds_dyadic_disjoint {t : ℝ} (ht : t ≠ 0) :
    ∃ W ∈ 𝓝 t, ∃ S : Finset ℕ, ∀ k ∉ S, ∀ s ∈ W, (4 : ℝ)⁻¹ ^ (k + 1) ≤ |s - (2 : ℝ)⁻¹ ^ k| := by
  have htpos : 0 < |t| := abs_pos.mpr ht
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < |t| / 4 by positivity)
    (show (2 : ℝ)⁻¹ < 1 by norm_num)
  refine ⟨ball t (|t| / 2), ball_mem_nhds t (by positivity), Finset.range N, fun k hk s hs ↦ ?_⟩
  have hkN : N ≤ k := by simpa [Finset.mem_range] using hk
  have hcenter : (2 : ℝ)⁻¹ ^ k < |t| / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkN).trans_lt hN
  rw [mem_ball, Real.dist_eq] at hs
  have hsabs : |t| / 2 < |s| := by
    have htri := abs_sub_abs_le_abs_sub t s
    rw [abs_sub_comm] at htri; linarith
  have hsub : |s| - (2 : ℝ)⁻¹ ^ k ≤ |s - (2 : ℝ)⁻¹ ^ k| := by
    have h := abs_sub_abs_le_abs_sub s ((2 : ℝ)⁻¹ ^ k)
    rwa [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k)] at h
  linarith [dyadic_radius_le_quarter_center k]

private lemma iteratedDeriv_zero_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (t : ℝ) : iteratedDeriv j (fun _ : ℝ ↦ (0 : E)) t = 0 := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv j (fun _ : ℝ ↦ (0 : E)) = fun _ ↦ 0 from funext ih,
      deriv_const]

/-- A single dyadic affine bump term centered at `2^(-k)` with half-width `4^(-(k+1))`. -/
private noncomputable def dyadicTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (k : ℕ) (t : ℝ) : E :=
  unitBump ((t - (2 : ℝ)⁻¹ ^ k) / (4 : ℝ)⁻¹ ^ (k + 1)) • u +
    ((t - (2 : ℝ)⁻¹ ^ k) * unitBump ((t - (2 : ℝ)⁻¹ ^ k) / (4 : ℝ)⁻¹ ^ (k + 1))) • v

private lemma dyadicTerm_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (k : ℕ) : ContDiff ℝ ∞ (dyadicTerm u v k) := by
  have hlin : ContDiff ℝ ∞ (fun t : ℝ ↦ (t - (2 : ℝ)⁻¹ ^ k) / (4 : ℝ)⁻¹ ^ (k + 1)) :=
    (contDiff_id.sub contDiff_const).div_const _
  exact ((unitBump.contDiff.comp hlin).smul contDiff_const).add
    (((contDiff_id.sub contDiff_const).mul (unitBump.contDiff.comp hlin)).smul contDiff_const)

private lemma dyadicTerm_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (k : ℕ) {t : ℝ} (ht : (4 : ℝ)⁻¹ ^ (k + 1) ≤ |t - (2 : ℝ)⁻¹ ^ k|) :
    dyadicTerm u v k t = 0 := by
  have hr : (0 : ℝ) < (4 : ℝ)⁻¹ ^ (k + 1) := by positivity
  have hdiv : 1 ≤ |(t - (2 : ℝ)⁻¹ ^ k) / (4 : ℝ)⁻¹ ^ (k + 1)| := by
    rw [abs_div, abs_of_pos hr, one_le_div hr]; exact ht
  simp only [dyadicTerm, unitBump_eq_zero hdiv, zero_smul, mul_zero, add_zero]

private lemma iteratedDeriv_dyadicTerm_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u v : E) (j k : ℕ) {t : ℝ}
    (ht : (4 : ℝ)⁻¹ ^ (k + 1) ≤ |t - (2 : ℝ)⁻¹ ^ k|) :
    iteratedDeriv j (dyadicTerm u v k) t = 0 := by
  have hopen : IsOpen {s : ℝ | (4 : ℝ)⁻¹ ^ (k + 1) < |s - (2 : ℝ)⁻¹ ^ k|} :=
    isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
  have hzero_gt {s : ℝ} (hs : (4 : ℝ)⁻¹ ^ (k + 1) < |s - (2 : ℝ)⁻¹ ^ k|) :
      iteratedDeriv j (dyadicTerm u v k) s = 0 := by
    have hev : dyadicTerm u v k =ᶠ[𝓝 s] fun _ ↦ (0 : E) := by
      filter_upwards [hopen.mem_nhds hs] with y hy
      exact dyadicTerm_eq_zero u v k hy.le
    rw [hev.iteratedDeriv_eq j, iteratedDeriv_zero_fun]
  by_cases hgt : (4 : ℝ)⁻¹ ^ (k + 1) < |t - (2 : ℝ)⁻¹ ^ k|
  · exact hzero_gt hgt
  · have hcont : Continuous (iteratedDeriv j (dyadicTerm u v k)) :=
      ((dyadicTerm_contDiff u v k).of_le
        (by exact_mod_cast le_top)).continuous_iteratedDeriv j le_rfl
    have heq : |t - (2 : ℝ)⁻¹ ^ k| = (4 : ℝ)⁻¹ ^ (k + 1) := le_antisymm (not_lt.mp hgt) ht
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseq : ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 t) ∧
        ∀ n, (4 : ℝ)⁻¹ ^ (k + 1) < |s n - (2 : ℝ)⁻¹ ^ k| := by
      rcases le_or_gt 0 (t - (2 : ℝ)⁻¹ ^ k) with hnn | hneg
      · refine ⟨fun n ↦ t + ((n : ℝ) + 1)⁻¹,
          by simpa only [add_zero] using (tendsto_const_nhds (x := t)).add hinv, fun n ↦ ?_⟩
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        dsimp only
        rw [abs_of_nonneg (by linarith)]
        rw [abs_of_nonneg hnn] at heq; linarith
      · refine ⟨fun n ↦ t - ((n : ℝ) + 1)⁻¹,
          by simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub hinv, fun n ↦ ?_⟩
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        dsimp only
        rw [abs_of_neg (by linarith)]
        rw [abs_of_neg hneg] at heq; linarith
    obtain ⟨s, hs_tend, hs_out⟩ := hseq
    exact tendsto_nhds_unique ((hcont.continuousAt (x := t)).tendsto.comp hs_tend)
      (tendsto_const_nhds.congr fun n ↦ (hzero_gt (hs_out n)).symm)

private lemma exists_bound_iteratedDeriv_dyadicTerm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ), j ≤ k → ∀ (u v : E),
      ‖u‖ ≤ (4 : ℝ)⁻¹ ^ ((k + 1) * (k + 2)) → ‖v‖ ≤ (4 : ℝ)⁻¹ ^ ((k + 1) * (k + 2)) →
      ∀ t : ℝ, ‖iteratedDeriv j (dyadicTerm u v k) t‖ ≤ C * (4 : ℝ)⁻¹ ^ (k + 1) := by
  obtain ⟨C₁, hC₁, hB₁⟩ := exists_bound_iteratedDeriv_compact unitBump.contDiff
    unitBump.hasCompactSupport j
  have hcd_id : ContDiff ℝ ∞ (fun s : ℝ ↦ s * unitBump s) := contDiff_id.mul unitBump.contDiff
  obtain ⟨C₂, hC₂, hB₂⟩ := exists_bound_iteratedDeriv_compact hcd_id
    unitBump.hasCompactSupport.mul_left j
  refine ⟨C₁ + C₂, by positivity, fun k hjk u v hu hv t ↦ ?_⟩
  let r : ℝ := (4 : ℝ)⁻¹ ^ (k + 1)
  have hr : 0 < r := by positivity
  let f₁ : ℝ → E := fun s ↦ unitBump (r⁻¹ * (s - (2 : ℝ)⁻¹ ^ k)) • u
  let f₂ : ℝ → E := fun s ↦
    (r⁻¹ * (s - (2 : ℝ)⁻¹ ^ k) * unitBump (r⁻¹ * (s - (2 : ℝ)⁻¹ ^ k))) • (r • v)
  have hterm_eq : dyadicTerm u v k = f₁ + f₂ := by
    ext s; simp only [dyadicTerm, f₁, f₂, Pi.add_apply, div_eq_inv_mul, smul_smul, r]
    congr 2; field_simp [hr.ne']
  have h1cd : ContDiffAt ℝ j f₁ t :=
    (((unitBump.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).smul
      contDiff_const).contDiffAt).of_le (by exact_mod_cast le_top)
  have h2cd : ContDiffAt ℝ j f₂ t :=
    (((hcd_id.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).smul
      contDiff_const).contDiffAt).of_le (by exact_mod_cast le_top)
  have hinv : r⁻¹ ^ j = (4 : ℝ) ^ ((k + 1) * j) := by
    simp only [r, inv_pow, inv_inv, ← pow_mul]
  have hpow : (4 : ℝ) ^ ((k + 1) * j) * (4 : ℝ)⁻¹ ^ ((k + 1) * (k + 2)) ≤ r := by
    have hsub : (k + 1) * j + (k + 1) ≤ (k + 1) * (k + 2) := by nlinarith
    simp only [r, inv_pow]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm ((4 : ℝ) ^ (k + 1))⁻¹,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hsub
  have hn1 : ‖iteratedDeriv j f₁ t‖ ≤ C₁ * r := by
    rw [norm_iteratedDeriv_affine_smul unitBump.contDiff r⁻¹ _ u j t, abs_of_pos (inv_pos.mpr hr),
      hinv]
    calc (4 : ℝ) ^ ((k + 1) * j) * |iteratedDeriv j (unitBump : ℝ → ℝ) _| * ‖u‖
        ≤ (4 : ℝ) ^ ((k + 1) * j) * C₁ * (4 : ℝ)⁻¹ ^ ((k + 1) * (k + 2)) := by
          gcongr; exact hB₁ j le_rfl _
      _ = C₁ * ((4 : ℝ) ^ ((k + 1) * j) * (4 : ℝ)⁻¹ ^ ((k + 1) * (k + 2))) := by ring
      _ ≤ C₁ * r := by gcongr
  have hn2 : ‖iteratedDeriv j f₂ t‖ ≤ C₂ * r := by
    rw [norm_iteratedDeriv_affine_smul hcd_id r⁻¹ _ (r • v) j t,
      abs_of_pos (inv_pos.mpr hr), norm_smul, Real.norm_eq_abs, abs_of_pos hr, hinv]
    have hr1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc (4 : ℝ) ^ ((k + 1) * j) * |iteratedDeriv j (fun s : ℝ ↦ s * unitBump s) _| * (r * ‖v‖)
        ≤ (4 : ℝ) ^ ((k + 1) * j) * C₂ * (1 * (4 : ℝ)⁻¹ ^ ((k + 1) * (k + 2))) := by
          gcongr; exact hB₂ j le_rfl _
      _ = C₂ * ((4 : ℝ) ^ ((k + 1) * j) * (4 : ℝ)⁻¹ ^ ((k + 1) * (k + 2))) := by ring
      _ ≤ C₂ * r := by gcongr
  rw [hterm_eq, iteratedDeriv_add h1cd h2cd]
  calc ‖iteratedDeriv j f₁ t + iteratedDeriv j f₂ t‖
      ≤ ‖iteratedDeriv j f₁ t‖ + ‖iteratedDeriv j f₂ t‖ := norm_add_le _ _
    _ ≤ C₁ * r + C₂ * r := add_le_add hn1 hn2
    _ = (C₁ + C₂) * (4 : ℝ)⁻¹ ^ (k + 1) := by ring

/-- Smoothness of a dyadic affine bump series in any real normed space (without completeness). -/
private theorem contDiff_dyadic_affine_series {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (x v : ℕ → E)
    (hx : ∀ k : ℕ, ‖x k - a‖ ≤ (4 : ℝ)⁻¹ ^ ((k + 1) * (k + 2)))
    (hv : ∀ k : ℕ, ‖v k‖ ≤ (4 : ℝ)⁻¹ ^ ((k + 1) * (k + 2))) :
    let γ : ℝ → E := fun t ↦ a + ∑' k : ℕ, dyadicTerm (x k - a) (v k) k t
    ContDiff ℝ ∞ γ ∧ γ 0 = a ∧
      ∀ k : ℕ, ∀ s : ℝ, |s| ≤ (4 : ℝ)⁻¹ ^ (k + 1) / 2 →
        γ ((2 : ℝ)⁻¹ ^ k + s) = x k + s • v k := by
  intro γ
  let term : ℕ → ℝ → E := fun k ↦ dyadicTerm (x k - a) (v k) k
  have hzero_ge (k : ℕ) : (4 : ℝ)⁻¹ ^ (k + 1) ≤ |(0 : ℝ) - (2 : ℝ)⁻¹ ^ k| := by
    rw [zero_sub, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k)]
    linarith [dyadic_radius_le_quarter_center k, show (0 : ℝ) < (2 : ℝ)⁻¹ ^ k by positivity]
  have hγ_zero : γ 0 = a := by
    have h0 (k : ℕ) : dyadicTerm (x k - a) (v k) k 0 = 0 :=
      dyadicTerm_eq_zero (x k - a) (v k) k (hzero_ge k)
    simp [γ, h0]
  have hγ_seg (k : ℕ) (s : ℝ) (hs : |s| ≤ (4 : ℝ)⁻¹ ^ (k + 1) / 2) :
      γ ((2 : ℝ)⁻¹ ^ k + s) = x k + s • v k := by
    have hr : (0 : ℝ) < (4 : ℝ)⁻¹ ^ (k + 1) := by positivity
    have hlt : |((2 : ℝ)⁻¹ ^ k + s) - (2 : ℝ)⁻¹ ^ k| < (4 : ℝ)⁻¹ ^ (k + 1) := by
      rw [add_sub_cancel_left]; linarith
    have htsum : ∑' m : ℕ, term m ((2 : ℝ)⁻¹ ^ k + s) = term k ((2 : ℝ)⁻¹ ^ k + s) :=
      tsum_eq_single k fun m hm ↦
        dyadicTerm_eq_zero _ _ m (dyadic_bump_disjoint hm.symm _ hlt)
    have hhalf : |s / (4 : ℝ)⁻¹ ^ (k + 1)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; linarith
    change a + ∑' m : ℕ, term m ((2 : ℝ)⁻¹ ^ k + s) = x k + s • v k
    rw [htsum]; simp only [term, dyadicTerm, add_sub_cancel_left, unitBump_eq_one hhalf, one_smul,
      mul_one]; abel
  let D : ℕ → ℝ → E := fun j t ↦
    match j with
    | 0 => γ t
    | j + 1 => ∑' k : ℕ, iteratedDeriv (j + 1) (term k) t
  have hD_small (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| < (2 : ℝ)⁻¹ ^ (j + 2) →
      ‖if j = 0 then D 0 t - a else D j t‖ ≤ C * |t| ^ 2 := by
    obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedDeriv_dyadicTerm (E := E) j
    refine ⟨64 * C, by positivity, fun t ht ↦ ?_⟩
    by_cases hex : ∃ k : ℕ, |t - (2 : ℝ)⁻¹ ^ k| < (4 : ℝ)⁻¹ ^ (k + 1)
    · obtain ⟨k, hk⟩ := hex
      have hts_lower : (3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ |t| := by
        have h1 := abs_sub_abs_le_abs_sub ((2 : ℝ)⁻¹ ^ k) t
        rw [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k), abs_sub_comm] at h1
        linarith [dyadic_radius_le_quarter_center k]
      have hkj : j ≤ k := by
        by_contra hlt; push Not at hlt
        have h2 : (2 : ℝ)⁻¹ ^ (j + 2) ≤ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ k :=
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : k + 2 ≤ j + 2)).trans_eq
            (by rw [pow_add]; norm_num; ring)
        linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ k by positivity]
      have htsum_eq : (if j = 0 then D 0 t - a else D j t) = iteratedDeriv j (term k) t := by
        rcases j with _ | j'
        · simp only [↓reduceIte, D, γ, add_sub_cancel_left, iteratedDeriv_zero]
          exact tsum_eq_single k fun m hm ↦
            dyadicTerm_eq_zero _ _ m (dyadic_bump_disjoint hm.symm t hk)
        · simp only [Nat.succ_ne_zero, ↓reduceIte, D]
          exact tsum_eq_single k fun m hm ↦
            iteratedDeriv_dyadicTerm_eq_zero _ _ (j' + 1) m (dyadic_bump_disjoint hm.symm t hk)
      rw [htsum_eq]
      have hsq : (4 : ℝ)⁻¹ ^ (k + 1) ≤ 64 * |t| ^ 2 := by
        have hpow4 : (4 : ℝ)⁻¹ ^ (k + 1) = (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ 2 := by
          rw [pow_succ', ← pow_mul, mul_comm k 2, pow_mul]; norm_num
        rw [hpow4]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k by positivity]
      calc ‖iteratedDeriv j (term k) t‖ ≤ C * (4 : ℝ)⁻¹ ^ (k + 1) := hC k hkj _ _ (hx k) (hv k) t
        _ ≤ C * (64 * |t| ^ 2) := by gcongr
        _ = 64 * C * |t| ^ 2 := by ring
    · push Not at hex
      have hzero : (if j = 0 then D 0 t - a else D j t) = 0 := by
        rcases j with _ | j'
        · have h0 (m : ℕ) : dyadicTerm (x m - a) (v m) m t = 0 :=
            dyadicTerm_eq_zero _ _ m (hex m)
          simp [D, γ, h0]
        · have h0 (m : ℕ) : iteratedDeriv (j' + 1) (term m) t = 0 :=
            iteratedDeriv_dyadicTerm_eq_zero _ _ (j' + 1) m (hex m)
          simp [D, h0]
      rw [hzero, norm_zero]; positivity
  have hD_hasDeriv (j : ℕ) (t : ℝ) : HasDerivAt (D j) (D (j + 1) t) t := by
    by_cases ht : t = 0
    · subst ht
      have hDsucc0 (m : ℕ) : D (m + 1) 0 = 0 := by
        have h0 (k : ℕ) : iteratedDeriv (m + 1) (term k) 0 = 0 :=
          iteratedDeriv_dyadicTerm_eq_zero _ _ (m + 1) k (hzero_ge k)
        simp [D, h0]
      rw [hDsucc0 j, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
      obtain ⟨C, hC0, hC⟩ := hD_small j
      intro ε hε
      have hδ : 0 < min ((2 : ℝ)⁻¹ ^ (j + 2)) (ε / (C + 1)) := by positivity
      filter_upwards [inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ))] with s ⟨hsne, hsball⟩
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hsball
      have hdiff : D j s - D j 0 = if j = 0 then D 0 s - a else D j s := by
        rcases j with _ | j'
        · simp [D, hγ_zero]
        · simp [hDsucc0 j']
      rw [dist_zero_right, zero_add, hdiff, norm_smul, norm_inv, Real.norm_eq_abs]
      have hsabs_pos : 0 < |s| := abs_pos.mpr hsne
      calc |s|⁻¹ * ‖if j = 0 then D 0 s - a else D j s‖
          ≤ |s|⁻¹ * (C * |s| ^ 2) := by gcongr; exact hC s (lt_of_lt_of_le hsball (min_le_left _ _))
        _ = C * |s| := by field_simp [hsabs_pos.ne']
        _ ≤ (C + 1) * |s| := by nlinarith
        _ < (C + 1) * (ε / (C + 1)) := by gcongr; exact lt_of_lt_of_le hsball (min_le_right _ _)
        _ = ε := by field_simp [(by positivity : C + 1 ≠ 0)]
    · obtain ⟨W, hW, S, hS⟩ := exists_nhds_dyadic_disjoint ht
      have hev : D j =ᶠ[𝓝 t] fun s ↦
          (if j = 0 then a else 0) + ∑ k ∈ S, iteratedDeriv j (term k) s := by
        filter_upwards [hW] with s hs
        rcases j with _ | j'
        · simp only [D, ↓reduceIte, γ, iteratedDeriv_zero]
          congr 1; exact tsum_eq_sum fun k hk ↦ dyadicTerm_eq_zero _ _ k (hS k hk s hs)
        · simp only [D, Nat.succ_ne_zero, ↓reduceIte, zero_add]
          exact tsum_eq_sum fun k hk ↦
            iteratedDeriv_dyadicTerm_eq_zero _ _ (j' + 1) k (hS k hk s hs)
      rw [show D (j + 1) t = ∑ k ∈ S, iteratedDeriv (j + 1) (term k) t from
        tsum_eq_sum fun k hk ↦
          iteratedDeriv_dyadicTerm_eq_zero _ _ (j + 1) k (hS k hk t (mem_of_mem_nhds hW))]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have hsum_hd : HasDerivAt (fun s ↦ ∑ k ∈ S, iteratedDeriv j (term k) s)
          (∑ k ∈ S, iteratedDeriv (j + 1) (term k) t) t :=
        HasDerivAt.fun_sum fun k _ ↦ by
          rw [iteratedDeriv_succ]
          exact (((dyadicTerm_contDiff _ _ k).of_le
            (by simp : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ ∞)).differentiable_iteratedDeriv
            j (by exact_mod_cast Nat.lt_succ_self j) t).hasDerivAt
      simpa only [zero_add] using hsum_hd.const_add (if j = 0 then a else 0)
  have hD_cd : ∀ m j : ℕ, ContDiff ℝ m (D j) := fun m ↦ by
    induction m with
    | zero => exact fun j ↦ contDiff_zero.mpr <|
        continuous_iff_continuousAt.mpr fun t ↦ (hD_hasDeriv j t).continuousAt
    | succ m ih =>
      intro j
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from by push_cast; rfl,
        contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hD_hasDeriv j t).differentiableAt, by simp, ?_⟩
      rw [show deriv (D j) = D (j + 1) from funext fun t ↦ (hD_hasDeriv j t).deriv]
      exact ih (j + 1)
  exact ⟨contDiff_iff_forall_nat_le.mpr fun m _ ↦ hD_cd m 0, hγ_zero, hγ_seg⟩

/-- **Smooth curve interpolation of a convergent sequence**: in any real normed space `E`, every
sequence `x : ℕ → E` converging to `a : E` admits a strictly increasing subsequence `φ : ℕ → ℕ`, a
`C^∞` curve `γ : ℝ → E`, and a positive sequence `t : ℕ → ℝ` tending to `0` such that `γ 0 = a` and
`γ (t k) = x (φ k)` for every `k : ℕ`. -/
theorem exists_contDiff_curve_through_seq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} {a : E} (hx : Tendsto x atTop (𝓝 a)) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → E) (t : ℕ → ℝ),
      StrictMono φ ∧ ContDiff ℝ ∞ γ ∧ (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
        γ 0 = a ∧ ∀ k, γ (t k) = x (φ k) := by
  have hpick (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ‖x n - a‖ ≤ (4 : ℝ)⁻¹ ^ ((k + 1) * (k + 2)) := by
    have hε : 0 < (4 : ℝ)⁻¹ ^ ((k + 1) * (k + 2)) := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx _ hε
    exact ⟨N, fun n hn ↦ by simpa [dist_eq_norm] using (hN n hn).le⟩
  choose N hN using hpick
  let φ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hx' (k : ℕ) : ‖x (φ k) - a‖ ≤ (4 : ℝ)⁻¹ ^ ((k + 1) * (k + 2)) :=
    hN k (φ k) (by cases k <;> [exact le_rfl; exact le_max_right _ _])
  obtain ⟨hγ_cd, hγ_zero, hγ_seg⟩ :=
    contDiff_dyadic_affine_series a (x ∘ φ) (fun _ ↦ 0) hx' (fun _ ↦ by rw [norm_zero]; positivity)
  refine ⟨φ, _, fun k ↦ (2 : ℝ)⁻¹ ^ k, hφ_mono, hγ_cd, fun _ ↦ by positivity,
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), hγ_zero, fun k ↦ ?_⟩
  simpa using hγ_seg k 0 (by rw [abs_zero]; positivity)

/-- **Affine-segment smooth curve interpolation**: in any real normed space `E`, given sequences
`x : ℕ → E` tending to `a` and `v : ℕ → E` tending to `0` at the superpolynomial rate
`(4 : ℝ)⁻¹ ^ ((k + 1) * (k + 2))`, there exists a `C^∞` curve `γ : ℝ → E` with `γ 0 = a` and
`γ ((2 : ℝ)⁻¹ ^ k + s) = x k + s • v k` for all `|s| ≤ (4 : ℝ)⁻¹ ^ (k + 1) / 2`. -/
theorem exists_contDiff_curve_affine_segments {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (x v : ℕ → E)
    (hx : ∀ k : ℕ, ‖x k - a‖ ≤ (4 : ℝ)⁻¹ ^ ((k + 1) * (k + 2)))
    (hv : ∀ k : ℕ, ‖v k‖ ≤ (4 : ℝ)⁻¹ ^ ((k + 1) * (k + 2))) :
    ∃ γ : ℝ → E, ContDiff ℝ ∞ γ ∧ γ 0 = a ∧
      ∀ k : ℕ, ∀ s : ℝ, |s| ≤ (4 : ℝ)⁻¹ ^ (k + 1) / 2 →
        γ ((2 : ℝ)⁻¹ ^ k + s) = x k + s • v k :=
  ⟨_, contDiff_dyadic_affine_series a x v hx hv⟩

/-- **Curve-determined topology of real normed spaces**: a subset `U` of any real normed space `E`
is open if and only if `γ ⁻¹' U` is open in `ℝ` for every `C^∞` curve `γ : ℝ → E`. -/
theorem isOpen_of_forall_contDiff_curve_preimage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} :
    IsOpen U ↔ ∀ γ : ℝ → E, ContDiff ℝ ∞ γ → IsOpen (γ ⁻¹' U) := by
  refine ⟨fun hU γ hγ ↦ hU.preimage hγ.continuous, fun h ↦ ?_⟩
  rw [← isClosed_compl_iff, ← isSeqClosed_iff_isClosed]
  intro x a hx hxa
  by_contra ha
  obtain ⟨φ, γ, t, _, hγ_cd, _, ht_tend, hγ0, hγt⟩ := exists_contDiff_curve_through_seq hxa
  have h0mem : (0 : ℝ) ∈ γ ⁻¹' U := by simpa [hγ0] using not_not.mp ha
  obtain ⟨k, hk⟩ := (ht_tend.eventually ((h γ hγ_cd).mem_nhds h0mem)).exists
  exact hx (φ k) (by simpa [hγt k] using hk)

/-- Canonical isometric equivalence between `ℝ` and `EuclideanSpace ℝ (Fin 1)`. -/
private noncomputable def realEquivEuclideanOne : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.symm

/-- **Christensen--Sinnamon--Wu characterization of the `D`-topology**: in any diffeological space
`X`, a set `U : Set X` is `D`-open if and only if `p ⁻¹' U` is open for every smooth `1`-plot
`p : EuclideanSpace ℝ (Fin 1) → X`. -/
theorem isOpen_dTopology_iff_forall_onePlot {X : Type*} [DiffeologicalSpace X] {U : Set X} :
    IsOpen[Diffeology.dTopology] U ↔
      ∀ p : EuclideanSpace ℝ (Fin 1) → X, Diffeology.IsPlot p → IsOpen (p ⁻¹' U) := by
  rw [Diffeology.isOpen_iff_preimages_plots]
  refine ⟨fun h p hp ↦ h 1 p hp, fun h n p hp ↦ ?_⟩
  rw [isOpen_of_forall_contDiff_curve_preimage]
  intro γ hγ
  have hq : IsOpen ((p ∘ γ ∘ realEquivEuclideanOne.symm) ⁻¹' U) :=
    h _ (Diffeology.isPlot_reparam hp (hγ.comp realEquivEuclideanOne.symm.contDiff))
  have heq : γ ⁻¹' (p ⁻¹' U) =
      realEquivEuclideanOne ⁻¹' ((p ∘ γ ∘ realEquivEuclideanOne.symm) ⁻¹' U) := by
    ext t; simp
  rw [heq]
  exact hq.preimage realEquivEuclideanOne.continuous

/-- Smooth-curve form of `ContDiff.isOpen_dTopology_iff_forall_onePlot`: in any diffeological space
`X`, a set `U : Set X` is `D`-open if and only if `c ⁻¹' U` is open for every diffeologically
smooth curve `c : ℝ → X`. -/
theorem isOpen_dTopology_iff_forall_realCurve {X : Type*} [DiffeologicalSpace X] {U : Set X} :
    IsOpen[Diffeology.dTopology] U ↔
      ∀ c : ℝ → X, Diffeology.DSmooth c → IsOpen (c ⁻¹' U) := by
  rw [isOpen_dTopology_iff_forall_onePlot]
  refine ⟨fun h c hc ↦ ?_, fun h p hp ↦ ?_⟩
  · have hopen := h _ (hc 1 realEquivEuclideanOne.symm realEquivEuclideanOne.symm.contDiff.isPlot)
    rw [show c ⁻¹' U = realEquivEuclideanOne ⁻¹' ((c ∘ realEquivEuclideanOne.symm) ⁻¹' U) from by
      ext t; simp]
    exact hopen.preimage realEquivEuclideanOne.continuous
  · have hopen := h _ (hp.dSmooth.comp realEquivEuclideanOne.contDiff.dSmooth)
    rw [show p ⁻¹' U = realEquivEuclideanOne.symm ⁻¹' ((p ∘ realEquivEuclideanOne) ⁻¹' U) from by
      ext t; simp]
    exact hopen.preimage realEquivEuclideanOne.symm.continuous

end CurveInterpolation

/-! ### Section 3: Boman's Theorem -/

section BomanTheorem

open MeasureTheory ContinuousLinearMap
open scoped Convolution BoundedContinuousFunction

/-- Forward `m`-th directional finite difference `Δ_v^m g(x)`. -/
private def fwdDiff {E : Type*} [AddCommMonoid E] (m : ℕ) (g : E → ℝ) (x v : E) : ℝ :=
  match m with
  | 0 => g x
  | m + 1 => fwdDiff m g (x + v) v - fwdDiff m g x v

private lemma fwdDiff_add {E : Type*} [AddCommMonoid E] (m : ℕ) (g₁ g₂ : E → ℝ) (x v : E) :
    fwdDiff m (fun y ↦ g₁ y + g₂ y) x v = fwdDiff m g₁ x v + fwdDiff m g₂ x v := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [fwdDiff, ih]; ring

private lemma fwdDiff_integral {E G : Type*} [AddCommMonoid E] [MeasurableSpace G]
    {μ : Measure G} (m : ℕ) (Φ : G → E → ℝ) (x v : E)
    (hint : ∀ j : ℕ, j ≤ m → Integrable (fun y ↦ Φ y (x + j • v)) μ) :
    fwdDiff m (fun z ↦ ∫ y, Φ y z ∂μ) x v = ∫ y, fwdDiff m (Φ y) x v ∂μ := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    have h1 : ∀ j ≤ m, Integrable (fun y ↦ Φ y ((x + v) + j • v)) μ := fun j hj ↦ by
      rw [show (x + v) + j • v = x + (j + 1) • v by rw [add_smul, one_smul]; abel]
      exact hint (j + 1) (by omega)
    have h0 : ∀ j ≤ m, Integrable (fun y ↦ Φ y (x + j • v)) μ := fun j hj ↦ hint j (by omega)
    have hint_fwd : ∀ (k : ℕ) (z : E), (∀ j ≤ k, Integrable (fun y ↦ Φ y (z + j • v)) μ) →
        Integrable (fun y ↦ fwdDiff k (Φ y) z v) μ := fun k ↦ by
      induction k with
      | zero => intro z hz; simpa [fwdDiff] using hz 0 le_rfl
      | succ k ihk =>
        intro z hz
        refine (ihk (z + v) fun j hj ↦ ?_).sub (ihk z fun j hj ↦ hz j (by omega))
        rw [show (z + v) + j • v = z + (j + 1) • v by rw [add_smul, one_smul]; abel]
        exact hz (j + 1) (by omega)
    simp only [fwdDiff]
    rw [ih (x + v) h1, ih x h0, ← integral_sub (hint_fwd m (x + v) h1) (hint_fwd m x h0)]

/-- Exact `1`-dimensional mean-value theorem for the `m`-th forward difference of a `C^m` function
`φ : ℝ → ℝ`: `Δ_h^m φ(t) = h^m * iteratedDeriv m φ ξ` for some `ξ ∈ [t, t + m * h]`. -/
private lemma exists_iteratedDeriv_eq_fwdDiff {m : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ m φ)
    (t : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ ξ ∈ Icc t (t + (m : ℝ) * h), fwdDiff m φ t h = h ^ m * iteratedDeriv m φ ξ := by
  induction m generalizing t φ with
  | zero => exact ⟨t, by simp, by simp [fwdDiff]⟩
  | succ m ih =>
    let g : ℝ → ℝ := fun u ↦ φ (u + h) - φ u
    have hg_cd : ContDiff ℝ m g :=
      ((hφ.comp (contDiff_id.add contDiff_const)).sub hφ).of_le (by exact_mod_cast Nat.le_succ m)
    have hstep : fwdDiff (m + 1) φ t h = fwdDiff m g t h := by
      have aux : ∀ k u, fwdDiff k (fun z ↦ φ (z + h)) u h = fwdDiff k φ (u + h) h := fun k ↦ by
        induction k with
        | zero => intro u; rfl
        | succ k ihk => intro u; simp only [fwdDiff, ihk (u + h), ihk u]
      have hneg : ∀ k u, fwdDiff k (fun z ↦ -(φ z)) u h = -fwdDiff k φ u h := fun k ↦ by
        induction k with
        | zero => intro u; rfl
        | succ k ihk => intro u; simp only [fwdDiff, ihk]; ring
      rw [show g = fun z ↦ φ (z + h) + -(φ z) from by ext z; simp [g, sub_eq_add_neg],
        fwdDiff_add, hneg, ← sub_eq_add_neg, aux]; rfl
    obtain ⟨ξ₁, hξ₁, hξ₁_eq⟩ := ih hg_cd t
    have hiter_g : iteratedDeriv m g ξ₁ = iteratedDeriv m φ (ξ₁ + h) - iteratedDeriv m φ ξ₁ := by
      have h1 : ContDiffAt ℝ m (fun z ↦ φ (z + h)) ξ₁ :=
        ((hφ.comp (contDiff_id.add contDiff_const)).contDiffAt).of_le
          (by exact_mod_cast Nat.le_succ m)
      have hsub_d : iteratedDeriv m g ξ₁ =
          iteratedDeriv m (fun z ↦ φ (z + h)) ξ₁ - iteratedDeriv m φ ξ₁ :=
        iteratedDeriv_sub h1 (hφ.contDiffAt.of_le (by exact_mod_cast Nat.le_succ m))
      rw [hsub_d]
      congr 1
      simpa only [Function.comp_def] using congrFun (iteratedDeriv_comp_add_const m φ h) ξ₁
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope (iteratedDeriv m φ)
      (iteratedDeriv (m + 1) φ) (by linarith : ξ₁ < ξ₁ + h)
      (hφ.continuous_iteratedDeriv m (by exact_mod_cast Nat.le_succ m)).continuousOn
      fun x _ ↦ by
        rw [iteratedDeriv_succ]
        have hdiff := hφ.differentiable_iteratedDeriv m (by exact_mod_cast Nat.lt_succ_self m) x
        exact hdiff.hasDerivAt
    refine ⟨ξ, ⟨by linarith [hξ₁.1, hξ_mem.1], by push_cast; linarith [hξ₁.2, hξ_mem.2]⟩, ?_⟩
    rw [hstep, hξ₁_eq, hiter_g]
    rw [add_sub_cancel_left] at hξ_slope
    have hmul : iteratedDeriv m φ (ξ₁ + h) - iteratedDeriv m φ ξ₁ =
        h * iteratedDeriv (m + 1) φ ξ := by rw [hξ_slope]; field_simp [hh.ne']
    rw [hmul, pow_succ']; ring

private lemma iteratedDeriv_comp_add_smul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {g : E → ℝ} (hg : ContDiff ℝ m g) (x v : E) :
    iteratedDeriv m (fun t : ℝ ↦ g (x + t • v)) 0 = iteratedFDeriv ℝ m g x (fun _ ↦ v) := by
  induction m generalizing g x with
  | zero => simp
  | succ m ih =>
    have hderiv_eq : deriv (fun t : ℝ ↦ g (x + t • v)) =
        fun t : ℝ ↦ fderiv ℝ g (x + t • v) v := by
      ext t
      have hfd := (hg.differentiable (by norm_cast) (x + t • v)).hasFDerivAt
      have hpath : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x
      exact (hfd.comp_hasDerivAt t hpath).deriv
    rw [iteratedDeriv_succ', hderiv_eq]
    have hfd_cd : ContDiff ℝ m (fderiv ℝ g) := hg.fderiv_right (m := m) (by norm_cast)
    rw [ih (hfd_cd.clm_apply contDiff_const) x, iteratedFDeriv_clm_apply_const_apply hfd_cd le_rfl,
      iteratedFDeriv_succ_apply_right]
    rfl

/-- Multilinear polarization identity for a symmetric `m`-linear map `M`. -/
private lemma multilinear_polarization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ)
    (hsymm : ∀ (σ : Equiv.Perm (Fin m)) (w : Fin m → E), M (w ∘ σ) = M w) (w : Fin m → E) :
    ∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) * M (fun _ ↦ ∑ i ∈ S, w i) =
      (m.factorial : ℝ) * M w := by
  classical
  have hexpand (S : Finset (Fin m)) :
      M (fun _ ↦ ∑ i ∈ S, w i) = ∑ f : Fin m → Fin m, if ∀ j, f j ∈ S then M (w ∘ f) else 0 := by
    calc M (fun _ ↦ ∑ i ∈ S, w i)
        = ∑ f ∈ Fintype.piFinset (fun _ : Fin m ↦ S), M (fun j ↦ w (f j)) :=
          M.map_sum_finset (g := fun _ i ↦ w i) (A := fun _ ↦ S)
      _ = ∑ f : Fin m → Fin m, if ∀ j, f j ∈ S then M (w ∘ f) else 0 := by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext f; simp [Fintype.mem_piFinset]) fun _ _ ↦ rfl
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoeff (f : Fin m → Fin m) :
      ∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) * (if ∀ j, f j ∈ S then M (w ∘ f) else 0) =
        if Function.Bijective f then M w else 0 := by
    let R : Finset (Fin m) := Finset.univ.image f
    have hcond (S : Finset (Fin m)) : (∀ j, f j ∈ S) ↔ R ⊆ S := by simp [R, Finset.subset_iff]
    simp_rw [hcond, mul_ite, mul_zero]; rw [← Finset.sum_filter]
    have hsum_eq : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ R ⊆ S),
        (-1 : ℝ) ^ (m - S.card) * M (w ∘ f) =
        (∑ T ∈ (Finset.univ \ R).powerset, (-1 : ℝ) ^ (m - (R ∪ T).card)) * M (w ∘ f) := by
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun S _ ↦ S \ R)
        (fun S _ ↦ Finset.mem_powerset.mpr fun a ha ↦ by simpa using (Finset.mem_sdiff.mp ha).2)
        (fun S₁ hS₁ S₂ hS₂ h ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
          rw [← Finset.union_sdiff_of_subset hS₁, ← Finset.union_sdiff_of_subset hS₂, h])
        (fun T hT ↦ ⟨R ∪ T, by simp, by
          ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hna⟩ ↦ h.resolve_left hna,
            fun haT ↦ ⟨Or.inr haT, (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT haT)).2⟩⟩⟩)
        (fun S hS ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          rw [Finset.union_sdiff_of_subset hS])
    rw [hsum_eq]
    by_cases hsurj : Function.Surjective f
    · have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      have hRuniv : R = Finset.univ := by ext a; simpa [R] using hsurj a
      simp only [hbij, ↓reduceIte, hRuniv, Finset.sdiff_self, Finset.powerset_empty,
        Finset.sum_singleton, Finset.union_empty, Finset.card_univ, Fintype.card_fin,
        Nat.sub_self, pow_zero, one_mul]
      exact hsymm (Equiv.ofBijective f hbij) w
    · have hnbij : ¬ Function.Bijective f := fun h ↦ hsurj h.2
      simp only [hnbij, ↓reduceIte]
      have hne : (Finset.univ \ R).Nonempty := by
        obtain ⟨a, ha⟩ := by simpa [Function.Surjective] using hsurj
        exact ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, by simpa [R] using ha⟩⟩
      have hcard_eq (T : Finset (Fin m)) (hT : T ∈ (Finset.univ \ R).powerset) :
          (-1 : ℝ) ^ (m - (R ∪ T).card) = (-1 : ℝ) ^ (m - R.card) * (-1 : ℝ) ^ T.card := by
        have hdisj : Disjoint R T := Finset.disjoint_left.mpr fun a haR haT ↦
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT haT)).2 haR
        rw [Finset.card_union_of_disjoint hdisj]
        have hle : R.card + T.card ≤ m := by
          calc R.card + T.card = (R ∪ T).card := (Finset.card_union_of_disjoint hdisj).symm
            _ ≤ Finset.univ.card := Finset.card_le_univ _
            _ = m := Fintype.card_fin m
        rw [show m - R.card = (m - (R.card + T.card)) + T.card by omega, pow_add, mul_assoc,
          ← pow_add, ← two_mul, pow_mul]; norm_num
      have hzR : (∑ T ∈ (Finset.univ \ R).powerset, (-1 : ℝ) ^ T.card) = 0 := by
        exact_mod_cast Finset.sum_powerset_neg_one_pow_card_of_nonempty hne
      rw [Finset.sum_congr rfl hcard_eq, ← Finset.mul_sum, hzR, mul_zero, zero_mul]
  simp_rw [hcoeff]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun f : Fin m → Fin m ↦ Function.Bijective f)).card =
      Fintype.card (Equiv.Perm (Fin m)) :=
    Finset.card_bij (fun f hf ↦ Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ funext fun x ↦ by exact_mod_cast DFunLike.congr_fun h x)
      (fun σ _ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, by ext x; rfl⟩)
  rw [hcard, Fintype.card_perm, Fintype.card_fin]

/-- **Multilinear polarization bound**: if the symmetric `m`-linear map `iteratedFDeriv ℝ m g x`
on `EuclideanSpace ℝ (Fin n)` satisfies `|D^m g(x)(v, …, v)| ≤ B * ‖v‖^m` for all `v`, then its
operator norm is bounded by `(n * 2 * m)^m / m! * B`. -/
private lemma norm_iteratedFDeriv_le_of_diag_bound {n m : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ m g) {x : EuclideanSpace ℝ (Fin n)} {B : ℝ} (hB : 0 ≤ B)
    (hdiag : ∀ v : EuclideanSpace ℝ (Fin n),
      |iteratedFDeriv ℝ m g x (fun _ ↦ v)| ≤ B * ‖v‖ ^ m) :
    ‖iteratedFDeriv ℝ m g x‖ ≤
      ((n : ℝ) ^ m * (2 : ℝ) ^ m * (m : ℝ) ^ m / (m.factorial : ℝ)) * B := by
  have hsymm : ∀ (σ : Equiv.Perm (Fin m)) (w : Fin m → EuclideanSpace ℝ (Fin n)),
      iteratedFDeriv ℝ m g x (w ∘ σ) = iteratedFDeriv ℝ m g x w := fun σ w ↦ by
    rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hg (w ∘ σ) x,
      ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hg w x]
    have hperm : (List.ofFn (w ∘ σ)).Perm (List.ofFn w) := by
      have hcomp : List.ofFn (w ∘ σ) = (List.ofFn σ).map w := by rw [List.map_ofFn]
      have hid : List.ofFn w = (List.finRange m).map w := List.ofFn_eq_map
      rw [hcomp, hid]
      refine List.Perm.map w (List.perm_iff_count.mpr fun a ↦ ?_)
      rw [List.count_ofFn, List.count_finRange, Finset.card_eq_one]
      exact ⟨σ.symm a, by ext i; simp [Equiv.eq_symm_apply]⟩
    exact congrFun (hperm.iteratedFDerivAlong_eq hg (by simp)) x
  let M := iteratedFDeriv ℝ m g x
  have hsingle (r : Fin m → Fin n) :
      |M (fun i ↦ EuclideanSpace.single (r i) (1 : ℝ))| ≤
        (2 : ℝ) ^ m * (m : ℝ) ^ m / (m.factorial : ℝ) * B := by
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    rw [div_mul_eq_mul_div, le_div_iff₀ hfac_pos, mul_comm, ← abs_of_pos hfac_pos, ← abs_mul,
      ← multilinear_polarization M hsymm]
    calc |∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) *
            M (fun _ ↦ ∑ i ∈ S, EuclideanSpace.single (r i) (1 : ℝ))|
        ≤ ∑ S : Finset (Fin m), |(-1 : ℝ) ^ (m - S.card) *
            M (fun _ ↦ ∑ i ∈ S, EuclideanSpace.single (r i) (1 : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S : Finset (Fin m), B * (m : ℝ) ^ m := by
          refine Finset.sum_le_sum fun S _ ↦ ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          refine (hdiag _).trans ?_
          gcongr
          calc ‖∑ i ∈ S, EuclideanSpace.single (r i) (1 : ℝ)‖
              ≤ ∑ i ∈ S, ‖EuclideanSpace.single (r i) (1 : ℝ)‖ := norm_sum_le _ _
            _ = (S.card : ℝ) := by simp
            _ ≤ (m : ℝ) := by exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
      _ = (2 : ℝ) ^ m * (m : ℝ) ^ m * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  refine M.norm_le_sum_single.trans ?_
  calc ∑ r : Fin m → Fin n, ‖M fun i ↦ EuclideanSpace.single (r i) (1 : ℝ)‖
      ≤ ∑ _r : Fin m → Fin n, ((2 : ℝ) ^ m * (m : ℝ) ^ m / (m.factorial : ℝ) * B) :=
        Finset.sum_le_sum fun r _ ↦ by simpa [Real.norm_eq_abs] using hsingle r
    _ = ((n : ℝ) ^ m * (2 : ℝ) ^ m * (m : ℝ) ^ m / (m.factorial : ℝ)) * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]; ring

/-- Continuity of a curve-smooth function on an open set `U` in any real normed space `E`. -/
private lemma continuousOn_of_comp_contDiff_curve {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ∀ γ : ℝ → E, ContDiff ℝ ∞ γ → (∀ t, γ t ∈ U) → ContDiff ℝ ∞ (f ∘ γ)) :
    ContinuousOn f U := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_def]
  intro V hV
  rw [isOpen_induced_iff]
  refine ⟨U ∩ f ⁻¹' V, ?_, by ext ⟨x, hx⟩; simp⟩
  rw [isOpen_of_forall_contDiff_curve_preimage]
  intro γ hγ
  rw [isOpen_iff_mem_nhds]
  intro t₀ ht₀
  obtain ⟨ρ, cut, hρpos, hcut_cd, hcut_inU, hcut_eq⟩ := exists_cut_curve_in_open hU hγ ht₀.1
  have hfg_open : IsOpen ((f ∘ (γ ∘ cut)) ⁻¹' V) :=
    hV.preimage (hf (γ ∘ cut) (hγ.comp hcut_cd) hcut_inU).continuous
  have ht₀V : t₀ ∈ (f ∘ (γ ∘ cut)) ⁻¹' V := by
    have h0 : cut t₀ = t₀ := hcut_eq t₀ (by rw [sub_self, abs_zero]; positivity)
    simpa [Function.comp_apply, h0] using ht₀.2
  refine mem_of_superset (inter_mem (ball_mem_nhds t₀ (by positivity : 0 < ρ / 2))
    (hfg_open.mem_nhds ht₀V)) fun s hs ↦ ?_
  have hcs : cut s = s := hcut_eq s (by simpa [mem_ball, Real.dist_eq] using hs.1.le)
  exact ⟨hcs ▸ hcut_inU s, by simpa [Function.comp_apply, hcs] using hs.2⟩

/-- Uniform local directional finite-difference bound for curve-smooth functions on an open set. -/
private lemma exists_local_fwdDiff_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ∀ γ : ℝ → E, ContDiff ℝ ∞ γ → (∀ t, γ t ∈ U) → ContDiff ℝ ∞ (f ∘ γ))
    {x₀ : E} (hx₀ : x₀ ∈ U) (m : ℕ) :
    ∃ r > 0, ∃ C ≥ 0, ball x₀ ((m + 2 : ℝ) * r) ⊆ U ∧
      ∀ x ∈ ball x₀ r, ∀ v : E, ‖v‖ < r → |fwdDiff m f x v| ≤ C * ‖v‖ ^ m := by
  obtain ⟨R, hRpos, hRsub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  rcases eq_or_ne m 0 with rfl | hm0
  · obtain ⟨r₁, hr₁pos, hr₁⟩ := Metric.continuousAt_iff.mp
      ((continuousOn_of_comp_contDiff_curve hU hf).continuousAt (hU.mem_nhds hx₀)) 1 zero_lt_one
    refine ⟨min (R / 3) r₁, by positivity, |f x₀| + 1, by positivity,
      (ball_subset_ball (by norm_num; linarith [min_le_left (R / 3) r₁])).trans hRsub,
      fun x hx _ _ ↦ ?_⟩
    have hlt := hr₁ (ball_subset_ball (min_le_right _ _) hx)
    rw [Real.dist_eq] at hlt
    simp only [fwdDiff, pow_zero, mul_one]
    linarith [abs_sub_abs_le_abs_sub (f x) (f x₀)]
  · have hm_pos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
    by_contra hno; push Not at hno
    let c : ℕ → ℝ := fun k ↦ (4 : ℝ)⁻¹ ^ ((k + 1) * (k + 2))
    let δ : ℕ → ℝ := fun k ↦
      min (R / (2 * (m + 2 : ℝ))) (c k * ((m + 1 : ℝ) * (4 : ℝ) ^ (k + 2))⁻¹)
    have hpick (k : ℕ) : ∃ x ∈ ball x₀ (δ k), ∃ v : E, ‖v‖ < δ k ∧
        (((k : ℝ) + 1) * (c k)⁻¹ ^ m) * ‖v‖ ^ m < |fwdDiff m f x v| := by
      refine hno (δ k) (by positivity) (((k : ℝ) + 1) * (c k)⁻¹ ^ m) (by positivity)
        ((ball_subset_ball ?_).trans hRsub)
      have hmul : (m + 2 : ℝ) * δ k ≤ R / 2 :=
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hm_pos.le).trans_eq
          (by field_simp [hm_pos.ne'])
      linarith
    choose x hx_ball v hv_lt hv_big using hpick
    have hv_pos (k : ℕ) : 0 < ‖v k‖ := by
      refine norm_pos_iff.mpr fun hv0 ↦ lt_irrefl 0 ?_
      rcases Nat.exists_eq_succ_of_ne_zero hm0 with ⟨m', rfl⟩
      have hbig := hv_big k; simp [hv0, fwdDiff] at hbig
    let h : ℕ → ℝ := fun k ↦ ‖v k‖ / c k
    have hh_pos (k : ℕ) : 0 < h k := div_pos (hv_pos k) (by positivity)
    let w : ℕ → E := fun k ↦ (c k / ‖v k‖) • v k
    have hw_norm (k : ℕ) : ‖w k‖ = c k := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) (hv_pos k))]
      field_simp [(hv_pos k).ne']
    have hhw (k : ℕ) : h k • w k = v k := by
      simp only [h, w, smul_smul]
      rw [show ‖v k‖ / c k * (c k / ‖v k‖) = 1 by
        field_simp [(hv_pos k).ne', (by positivity : c k ≠ 0)], one_smul]
    have hmh_le (k : ℕ) : (m : ℝ) * h k ≤ (4 : ℝ)⁻¹ ^ (k + 1) / 2 := by
      have hh_le : h k ≤ ((m + 1 : ℝ) * (4 : ℝ) ^ (k + 2))⁻¹ :=
        (div_le_iff₀ (by positivity : 0 < c k)).mpr
          (by linarith [(hv_lt k).le.trans (min_le_right _ _)])
      calc (m : ℝ) * h k ≤ (m + 1 : ℝ) * ((m + 1 : ℝ) * (4 : ℝ) ^ (k + 2))⁻¹ :=
            mul_le_mul (by linarith) hh_le (hh_pos k).le (by positivity)
        _ = ((4 : ℝ) ^ (k + 2))⁻¹ := by field_simp [(by positivity : (m + 1 : ℝ) ≠ 0)]
        _ ≤ (4 : ℝ)⁻¹ ^ (k + 1) / 2 := by
            rw [inv_pow, pow_succ', mul_inv, div_eq_mul_inv]
            nlinarith [show (0 : ℝ) < ((4 : ℝ) ^ (k + 1))⁻¹ by positivity]
    have hx_bound (k : ℕ) : ‖x k - x₀‖ ≤ c k := by
      have hinv1 : ((m + 1 : ℝ) * (4 : ℝ) ^ (k + 2))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := k + 2)])
      have hlt : ‖x k - x₀‖ < δ k := by simpa [mem_ball, dist_eq_norm] using hx_ball k
      exact hlt.le.trans ((min_le_right _ _).trans (mul_le_of_le_one_right (by positivity) hinv1))
    obtain ⟨γ, hγ_cd, hγ_zero, hγ_seg⟩ :=
      exists_contDiff_curve_affine_segments x₀ x w hx_bound (fun k ↦ (hw_norm k).le)
    obtain ⟨ρ, cut, hρpos, hcut_cd, hγcut_inU, hcut_id⟩ :=
      exists_cut_curve_in_open hU hγ_cd (hγ_zero.symm ▸ hx₀)
    have hfg_cd : ContDiff ℝ ∞ (f ∘ (γ ∘ cut)) := hf (γ ∘ cut) (hγ_cd.comp hcut_cd) hγcut_inU
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(ρ / 2)) (b := ρ / 2)).exists_bound_of_continuousOn
      ((hfg_cd.continuous_iteratedDeriv m (by simp)).continuousOn)
    obtain ⟨K₁, hK₁⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ρ / 4 by positivity)
      (show (2 : ℝ)⁻¹ < 1 by norm_num)
    let k : ℕ := max K₁ (Nat.ceil M + 1)
    have hkM : M < (k : ℝ) + 1 := by
      have h3 : ((Nat.ceil M + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      push_cast at h3; linarith [Nat.le_ceil M]
    let t₀ : ℝ := (2 : ℝ)⁻¹ ^ k
    have ht0_lt : t₀ < ρ / 4 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)).trans_lt hK₁
    have hrad : (4 : ℝ)⁻¹ ^ (k + 1) / 2 ≤ t₀ := by
      have hr := dyadic_radius_le_quarter_center k
      dsimp only [t₀]
      linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ k by positivity]
    have hseg_in (s : ℝ) (hs0 : 0 ≤ s) (hsm : s ≤ (m : ℝ) * h k) :
        (f ∘ (γ ∘ cut)) (t₀ + s) = f (x k + s • w k) := by
      have hs_le : s ≤ (4 : ℝ)⁻¹ ^ (k + 1) / 2 := hsm.trans (hmh_le k)
      have hcid : cut (t₀ + s) = t₀ + s :=
        hcut_id (t₀ + s) (by rw [sub_zero, abs_of_nonneg (by positivity)]; linarith)
      simp only [Function.comp_apply, hcid]
      exact congrArg f (hγ_seg k s (by rwa [abs_of_nonneg hs0]))
    have hfwd_eq : fwdDiff m (f ∘ (γ ∘ cut)) t₀ (h k) = fwdDiff m f (x k) (v k) := by
      have aux : ∀ j ≤ m, ∀ a : ℕ, a + j ≤ m →
          fwdDiff j (f ∘ (γ ∘ cut)) (t₀ + (a : ℝ) * h k) (h k) =
            fwdDiff j f (x k + (a : ℝ) • v k) (v k) := fun j ↦ by
        induction j with
        | zero =>
          intro _ a ha; simp only [fwdDiff]
          rw [hseg_in ((a : ℝ) * h k) (by positivity)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (hh_pos k).le), mul_smul, hhw k]
        | succ j ihj =>
          intro hj a ha; simp only [fwdDiff]
          rw [show t₀ + (a : ℝ) * h k + h k = t₀ + ((a + 1 : ℕ) : ℝ) * h k by push_cast; ring,
            show x k + (a : ℝ) • v k + v k = x k + ((a + 1 : ℕ) : ℝ) • v k by
              push_cast; rw [add_smul, one_smul, add_assoc],
            ihj (by omega) (a + 1) (by omega), ihj (by omega) a (by omega)]
      simpa using aux m le_rfl 0 (by omega)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
      exists_iteratedDeriv_eq_fwdDiff (hfg_cd.of_le (by simp)) t₀ (hh_pos k)
    have hξ_in : ξ ∈ Icc (-(ρ / 2)) (ρ / 2) :=
      ⟨by linarith [hξ_mem.1, show (0 : ℝ) < t₀ by positivity],
        by linarith [hξ_mem.2, hmh_le k, ht0_lt, hrad]⟩
    have hbound : |fwdDiff m f (x k) (v k)| ≤ M * (h k) ^ m := by
      rw [← hfwd_eq, hξ_eq, abs_mul, abs_of_pos (pow_pos (hh_pos k) m), mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM ξ hξ_in)
        (pow_pos (hh_pos k) m).le
    have hbig := hv_big k
    rw [mul_assoc, show (c k)⁻¹ ^ m * ‖v k‖ ^ m = (h k) ^ m by
      rw [← mul_pow, mul_comm, ← div_eq_mul_inv]] at hbig
    linarith [lt_of_mul_lt_mul_right (hbig.trans_le hbound) (pow_pos (hh_pos k) m).le]

/-- Forward-difference bound for the mollification `ρ.normed volume ⋆ g` of the indicator
`g = (closedBall x₀ (3 * r / 2)).indicator f` along small step `t • v`. -/
private lemma mollifier_fwdDiff_bound {n j : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {r r_j B₀ : ℝ}
    (hr : 0 < r) (hrj : r ≤ r_j) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hdiff : ∀ x ∈ ball x₀ r_j, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ < r_j →
      |fwdDiff j f x v| ≤ B₀ * ‖v‖ ^ j)
    (hg_int : Integrable ((closedBall x₀ (3 * r / 2)).indicator f) volume)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (hρ_le : ρ.rOut ≤ r / 4)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall x₀ (r / 4))
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 < t)
    (htv : t * ‖v‖ < r / (2 * (j + 1 : ℝ))) :
    |fwdDiff j (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] (closedBall x₀ (3 * r / 2)).indicator f)
      x (t • v)| ≤ B₀ * (t * ‖v‖) ^ j := by
  let g := (closedBall x₀ (3 * r / 2)).indicator f
  let fn := ρ.normed volume ⋆[lsmul ℝ ℝ, volume] g
  change |fwdDiff j fn x (t • v)| ≤ B₀ * (t * ‖v‖) ^ j
  have hint_z (z : EuclideanSpace ℝ (Fin n)) :
      Integrable (fun y ↦ ρ.normed volume y * g (z - y)) volume :=
    ρ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) ρ.continuous_normed
      hg_int.locallyIntegrable z
  have hcomm : fwdDiff j fn x (t • v) =
      ∫ y, ρ.normed volume y * fwdDiff j g (x - y) (t • v) ∂volume := by
    rw [show fn = fun z ↦ ∫ y, ρ.normed volume y * g (z - y) ∂volume from rfl,
      fwdDiff_integral j (fun y z ↦ ρ.normed volume y * g (z - y)) x (t • v) fun _ _ ↦ hint_z _]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hshift : ∀ (l : ℕ) (z : EuclideanSpace ℝ (Fin n)),
        fwdDiff l (fun w ↦ ρ.normed volume y * g (w - y)) z (t • v) =
          ρ.normed volume y * fwdDiff l g (z - y) (t • v) := fun l ↦ by
      induction l with
      | zero => intro _; rfl
      | succ l ihl =>
        intro z; simp only [fwdDiff, ihl]
        rw [show z + t • v - y = z - y + t • v by abel]; ring
    exact hshift j x
  rw [hcomm]
  have hpt (y : EuclideanSpace ℝ (Fin n)) :
      |ρ.normed volume y * fwdDiff j g (x - y) (t • v)| ≤
        ρ.normed volume y * (B₀ * (t * ‖v‖) ^ j) := by
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ.rOut
    · have hxy : x - y ∈ ball x₀ (r / 2) := by
        rw [mem_ball, dist_eq_norm]
        have hx' : ‖x - x₀‖ ≤ r / 4 := by simpa [mem_closedBall, dist_eq_norm] using hx
        have hy' : ‖y‖ < r / 4 := (mem_ball_zero_iff.mp hy).trans_le hρ_le
        calc ‖x - y - x₀‖ = ‖(x - x₀) - y‖ := by congr 1; abel
          _ ≤ ‖x - x₀‖ + ‖y‖ := norm_sub_le _ _
          _ < r / 2 := by linarith
      have hg_eq_f : fwdDiff j g (x - y) (t • v) = fwdDiff j f (x - y) (t • v) := by
        have aux : ∀ (l : ℕ) (z : EuclideanSpace ℝ (Fin n)),
            (∀ a ≤ l, z + (a : ℝ) • (t • v) ∈ closedBall x₀ (3 * r / 2)) →
            fwdDiff l g z (t • v) = fwdDiff l f z (t • v) := fun l ↦ by
          induction l with
          | zero => intro z hz; exact indicator_of_mem (by simpa using hz 0 le_rfl) f
          | succ l ihl =>
            intro z hz; simp only [fwdDiff]
            rw [ihl (z + t • v) fun a ha ↦ by
              have hadd : z + t • v + (a : ℝ) • (t • v) =
                  z + ((a + 1 : ℕ) : ℝ) • (t • v) := by
                push_cast; rw [add_smul, one_smul]; abel
              rw [hadd]; exact hz (a + 1) (by omega), ihl z fun a ha ↦ hz a (by omega)]
        refine aux j (x - y) fun a ha ↦ ?_
        rw [mem_closedBall, dist_eq_norm]
        have hxy_lt : ‖x - y - x₀‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hxy
        have ha_le : (a : ℝ) ≤ (j + 1 : ℝ) := by
          have : (a : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr ha
          linarith
        have hmul : (a : ℝ) * (t * ‖v‖) ≤ r / 2 :=
          (mul_le_mul ha_le htv.le (by positivity) (by positivity)).trans_eq
            (by field_simp [(by positivity : (j + 1 : ℝ) ≠ 0)])
        calc ‖x - y + (a : ℝ) • (t • v) - x₀‖ = ‖(x - y - x₀) + (a : ℝ) • (t • v)‖ := by
              congr 1; abel
          _ ≤ ‖x - y - x₀‖ + (a : ℝ) * (t * ‖v‖) := by
              refine (norm_add_le _ _).trans_eq ?_
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (Nat.cast_nonneg a), abs_of_pos ht]
          _ ≤ 3 * r / 2 := by linarith
      have htv_lt : ‖t • v‖ < r_j := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        exact htv.trans_le (((div_le_iff₀ (by positivity)).mpr (by nlinarith)).trans hrj)
      have hf_bd := hdiff (x - y) (ball_subset_ball (by linarith) hxy) (t • v) htv_lt
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hf_bd
      rw [abs_mul, abs_of_nonneg (ρ.nonneg_normed y), hg_eq_f]
      exact mul_le_mul_of_nonneg_left hf_bd (ρ.nonneg_normed y)
    · have hρ0 : ρ.normed volume y = 0 :=
        by_contra fun hne ↦ hy ((ρ.support_normed_eq (μ := volume)) ▸ hne)
      simp [hρ0]
  have hint_lhs :
      Integrable (fun y ↦ ρ.normed volume y * fwdDiff j g (x - y) (t • v)) volume := by
    have aux : ∀ (l : ℕ) (z : EuclideanSpace ℝ (Fin n)),
        Integrable (fun y ↦ ρ.normed volume y * fwdDiff l g (z - y) (t • v)) volume := by
      intro l
      induction l with
      | zero => exact hint_z
      | succ l ihl =>
        intro z
        have hsub (y : EuclideanSpace ℝ (Fin n)) :
            ρ.normed volume y * fwdDiff (l + 1) g (z - y) (t • v) =
              ρ.normed volume y * fwdDiff l g ((z + t • v) - y) (t • v) -
                ρ.normed volume y * fwdDiff l g (z - y) (t • v) := by
          simp only [fwdDiff, show z + t • v - y = z - y + t • v by abel]; ring
        simp_rw [hsub]; exact (ihl (z + t • v)).sub (ihl z)
    exact aux j x
  calc |∫ y, ρ.normed volume y * fwdDiff j g (x - y) (t • v) ∂volume|
      ≤ ∫ y, |ρ.normed volume y * fwdDiff j g (x - y) (t • v)| ∂volume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, ρ.normed volume y * (B₀ * (t * ‖v‖) ^ j) ∂volume :=
        integral_mono hint_lhs.abs (ρ.integrable_normed.mul_const _) hpt
    _ = B₀ * (t * ‖v‖) ^ j := by rw [integral_mul_const, ρ.integral_normed, one_mul]

/-- Transfer local forward-difference bounds of `f` to uniform diagonal derivative bounds for its
mollifications `(ρ k).normed volume ⋆ g`. -/
private lemma mollifier_diag_deriv_bound {n j : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {r r_j B₀ : ℝ}
    (hr : 0 < r) (hrj : r ≤ r_j) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hdiff : ∀ x ∈ ball x₀ r_j, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ < r_j →
      |fwdDiff j f x v| ≤ B₀ * ‖v‖ ^ j)
    (hg_int : Integrable ((closedBall x₀ (3 * r / 2)).indicator f) volume)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (hρ_le : ρ.rOut ≤ r / 4)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall x₀ (r / 4))
    (v : EuclideanSpace ℝ (Fin n)) :
    |iteratedFDeriv ℝ j (ρ.normed volume ⋆[lsmul ℝ ℝ, volume]
      (closedBall x₀ (3 * r / 2)).indicator f) x (fun _ ↦ v)| ≤ B₀ * ‖v‖ ^ j := by
  let fn := ρ.normed volume ⋆[lsmul ℝ ℝ, volume] (closedBall x₀ (3 * r / 2)).indicator f
  change |iteratedFDeriv ℝ j fn x (fun _ ↦ v)| ≤ B₀ * ‖v‖ ^ j
  have hfn_cd : ContDiff ℝ ∞ fn :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) ρ.contDiff_normed
      hg_int.locallyIntegrable
  by_cases hv0 : v = 0
  · subst hv0
    rcases eq_or_ne j 0 with rfl | hj0
    · have h0 := mollifier_fwdDiff_bound (j := 0) hr hrj hdiff hg_int ρ hρ_le hx
        (v := 0) zero_lt_one (by
          simp only [norm_zero, mul_zero, Nat.cast_zero, zero_add, mul_one]; positivity)
      simpa [fwdDiff, fn] using h0
    · rw [norm_zero, zero_pow hj0, mul_zero]
      have hzero : iteratedFDeriv ℝ j fn x (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n))) = 0 := by
        simpa using (iteratedFDeriv ℝ j fn x).map_coord_zero ⟨0, Nat.pos_of_ne_zero hj0⟩ rfl
      simp [hzero]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let φ : ℝ → ℝ := fun t ↦ fn (x + t • v)
    have hφ_cd : ContDiff ℝ ∞ φ :=
      hfn_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hfwd_eq (t : ℝ) : fwdDiff j φ 0 t = fwdDiff j fn x (t • v) := by
      have aux : ∀ (l a : ℕ),
          fwdDiff l φ ((a : ℝ) * t) t = fwdDiff l fn (x + (a : ℝ) • (t • v)) (t • v) := fun l ↦ by
        induction l with
        | zero => intro a; simp [fwdDiff, φ, mul_smul]
        | succ l ihl =>
          intro a; simp only [fwdDiff]
          rw [show (a : ℝ) * t + t = ((a + 1 : ℕ) : ℝ) * t by push_cast; ring,
            show x + (a : ℝ) • (t • v) + t • v = x + ((a + 1 : ℕ) : ℝ) • (t • v) by
              push_cast; rw [add_smul, one_smul, add_assoc], ihl (a + 1), ihl a]
      simpa using aux j 0
    let t_seq : ℕ → ℝ := fun m ↦ (r / (4 * (j + 1 : ℝ) * ‖v‖)) / ((m : ℝ) + 1)
    have hξ_pick (m : ℕ) : ∃ ξ ∈ Icc (0 : ℝ) ((j : ℝ) * t_seq m),
        |iteratedDeriv j φ ξ| ≤ B₀ * ‖v‖ ^ j := by
      have ht_pos : 0 < t_seq m := by positivity
      have ht_small : t_seq m * ‖v‖ < r / (2 * (j + 1 : ℝ)) := by
        have h1 : t_seq m ≤ r / (4 * (j + 1 : ℝ) * ‖v‖) :=
          div_le_self (by positivity) (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1)
        calc t_seq m * ‖v‖ ≤ r / (4 * (j + 1 : ℝ) * ‖v‖) * ‖v‖ := by gcongr
          _ = r / (4 * (j + 1 : ℝ)) := by field_simp [hv_pos.ne']
          _ < r / (2 * (j + 1 : ℝ)) :=
              (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_iteratedDeriv_eq_fwdDiff (hφ_cd.of_le (by simp)) 0 ht_pos
      refine ⟨ξ, by simpa using hξ_mem, ?_⟩
      have hbd : |fwdDiff j fn x (t_seq m • v)| ≤ B₀ * (t_seq m * ‖v‖) ^ j :=
        mollifier_fwdDiff_bound hr hrj hdiff hg_int ρ hρ_le hx ht_pos ht_small
      rw [← hfwd_eq (t_seq m), hξ_eq, abs_mul, abs_of_pos (pow_pos ht_pos j), mul_pow] at hbd
      exact le_of_mul_le_mul_left (by linarith) (pow_pos ht_pos j)
    choose ξ hξ_mem hξ_bd using hξ_pick
    have hts_tend : Tendsto t_seq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hξ_tend : Tendsto ξ atTop (𝓝 0) := by
      refine squeeze_zero (fun m ↦ (hξ_mem m).1) (fun m ↦ (hξ_mem m).2) ?_
      simpa only [mul_zero] using (tendsto_const_nhds (x := (j : ℝ))).mul hts_tend
    have hlim : Tendsto (fun m ↦ |iteratedDeriv j φ (ξ m)|) atTop (𝓝 |iteratedDeriv j φ 0|) :=
      (continuous_abs.continuousAt.comp
        ((hφ_cd.continuous_iteratedDeriv j (by simp)).continuousAt)).tendsto.comp hξ_tend
    rw [← iteratedDeriv_comp_add_smul_zero (hfn_cd.of_le (by simp)) x v]
    exact le_of_tendsto hlim (Eventually.of_forall hξ_bd)

/-- Arzelà–Ascoli subsequence extraction for `iteratedFDeriv ℝ j (fn k)` on a compact convex ball
`K := closedBall x₀ δ`, given uniform `C^j` and `C^(j+1)` bounds on `K`. -/
private lemma exists_subseq_tendstoUniformlyOn_iteratedFDeriv {n j : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    {fn : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hfn_cd : ∀ k, ContDiff ℝ ∞ (fn k))
    (hB₀_bd : ∀ k, ∀ x ∈ closedBall x₀ δ, ‖iteratedFDeriv ℝ j (fn k) x‖ ≤ B₀)
    (hB₁_bd : ∀ k, ∀ x ∈ closedBall x₀ δ, ‖iteratedFDeriv ℝ (j + 1) (fn k) x‖ ≤ B₁) :
    ∃ (τ : ℕ → ℕ) (L : EuclideanSpace ℝ (Fin n) →
        ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ),
      StrictMono τ ∧
      TendstoUniformlyOn (fun k x ↦ iteratedFDeriv ℝ j (fn (τ k)) x) L atTop (closedBall x₀ δ) := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin n)) := closedBall x₀ δ
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ δ)
  let eval (k : ℕ) : K →ᵇ ((Fin j → Fin n) → ℝ) :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x r ↦ iteratedFDeriv ℝ j (fn k) x.1 (fun i ↦ EuclideanSpace.single (r i) 1),
        continuous_pi fun r ↦ (continuous_eval_const (fun i ↦ EuclideanSpace.single (r i) 1)).comp
          (((hfn_cd k).continuous_iteratedFDeriv (by simp)).comp continuous_subtype_val)⟩
  have heval_mem (k : ℕ) (x : K) : eval k x ∈ closedBall (0 : (Fin j → Fin n) → ℝ) B₀ := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB₀]
    intro r
    simpa [eval] using ((iteratedFDeriv ℝ j (fn k) x.1).le_opNorm
      (fun i ↦ EuclideanSpace.single (r i) (1 : ℝ))).trans (by simpa using hB₀_bd k x.1 x.2)
  have hequi : Equicontinuous (fun (p : Set.range eval) (x : K) ↦
      (p.1 : K → (Fin j → Fin n) → ℝ) x) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (B₁ + 1), by positivity, fun y hy ⟨_, k, rfl⟩ ↦ ?_⟩
    have hmv : ‖iteratedFDeriv ℝ j (fn k) x.1 - iteratedFDeriv ℝ j (fn k) y.1‖ ≤
        B₁ * ‖x.1 - y.1‖ := by
      have hdiff : ∀ z ∈ K, DifferentiableAt ℝ (iteratedFDeriv ℝ j (fn k)) z := fun z _ ↦
        ((hfn_cd k).differentiable_iteratedFDeriv (m := j)
          (by exact_mod_cast WithTop.coe_lt_top j)) z
      have hbd : ∀ z ∈ K, ‖fderiv ℝ (iteratedFDeriv ℝ j (fn k)) z‖ ≤ B₁ := fun z hz ↦ by
        rw [norm_fderiv_iteratedFDeriv]; exact hB₁_bd k z hz
      simpa only [norm_sub_rev] using
        (convex_closedBall x₀ δ).norm_image_sub_le_of_norm_fderiv_le hdiff hbd y.2 x.2
    have hlip : Dist.dist (eval k x) (eval k y) ≤ B₁ * Dist.dist x y := by
      rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (mul_nonneg hB₁ dist_nonneg)]
      intro r
      have h2 := ((iteratedFDeriv ℝ j (fn k) x.1 - iteratedFDeriv ℝ j (fn k) y.1).le_opNorm
        (fun i ↦ EuclideanSpace.single (r i) (1 : ℝ))).trans (by simpa using hmv)
      simpa [eval, Subtype.dist_eq, dist_eq_norm] using h2
    calc Dist.dist (eval k x) (eval k y) ≤ B₁ * Dist.dist x y := hlip
      _ ≤ (B₁ + 1) * Dist.dist x y := by gcongr; linarith
      _ < (B₁ + 1) * (ε / (B₁ + 1)) := by gcongr; rwa [dist_comm]
      _ = ε := by field_simp [(by positivity : B₁ + 1 ≠ 0)]
  have hcomp_range : IsCompact (closure (Set.range eval)) :=
    BoundedContinuousFunction.arzela_ascoli
      (closedBall (0 : (Fin j → Fin n) → ℝ) B₀) (isCompact_closedBall _ _)
      (Set.range eval) (by rintro _ x ⟨k, rfl⟩; exact heval_mem k x) hequi
  obtain ⟨gLim, _, τ, hτ_mono, hτ_tend⟩ :=
    hcomp_range.tendsto_subseq (fun k ↦ subset_closure (mem_range_self k))
  have hτ_unif : TendstoUniformly (fun k x ↦ eval (τ k) x) gLim atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hτ_tend
  let buildCLM (c : (Fin j → Fin n) → ℝ) :
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ :=
    ∑ r : Fin j → Fin n, c r • (ContinuousMultilinearMap.mkPiRing ℝ (Fin j) (1 : ℝ)
      |>.compContinuousLinearMap (fun i ↦ EuclideanSpace.proj (r i)))
  have hbuild_eq (M : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
      buildCLM (fun r ↦ M (fun i ↦ EuclideanSpace.single (r i) 1)) = M := by
    ext w
    have hw : w = fun i ↦ ∑ s : Fin n, w i s • EuclideanSpace.single s (1 : ℝ) := funext fun i ↦ by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (w i)).symm
    conv_rhs => rw [hw, M.map_sum]
    simp only [buildCLM, sum_apply, smul_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply, PiLp.proj_apply, smul_eq_mul, mul_one]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [M.map_smul_univ, smul_eq_mul, mul_comm]
  let L : EuclideanSpace ℝ (Fin n) →
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ :=
    fun x ↦ if hx : x ∈ K then buildCLM (gLim ⟨x, hx⟩) else 0
  refine ⟨τ, L, hτ_mono, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  let C : ℝ := (Fintype.card (Fin j → Fin n) : ℝ) + 1
  obtain ⟨M₀, hM₀⟩ :=
    (Metric.tendstoUniformly_iff.mp hτ_unif (ε / C) (by positivity)).exists_forall_of_atTop
  refine eventually_atTop.mpr ⟨M₀, fun k hk x hx ↦ ?_⟩
  have hL_eq : L x = buildCLM (gLim ⟨x, hx⟩) := by
    have hxK : x ∈ K := hx
    simp only [L, hxK, ↓reduceDIte]
  have hdiff_build : L x - iteratedFDeriv ℝ j (fn (τ k)) x =
      buildCLM (gLim ⟨x, hx⟩ - eval (τ k) ⟨x, hx⟩) := by
    rw [hL_eq, ← hbuild_eq (iteratedFDeriv ℝ j (fn (τ k)) x)]
    ext w; simp [buildCLM, sub_mul, Finset.sum_sub_distrib, eval]
  rw [dist_eq_norm, hdiff_build]
  have hnorm_build (c : (Fin j → Fin n) → ℝ) : ‖buildCLM c‖ ≤ (C - 1) * ‖c‖ := by
    calc ‖buildCLM c‖
        ≤ ∑ r : Fin j → Fin n, ‖c r • ((ContinuousMultilinearMap.mkPiRing ℝ (Fin j) (1 : ℝ))
            |>.compContinuousLinearMap (fun i ↦ EuclideanSpace.proj (r i)))‖ := norm_sum_le _ _
      _ ≤ ∑ _r : Fin j → Fin n, ‖c‖ := Finset.sum_le_sum fun r _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          have h1 : ‖(ContinuousMultilinearMap.mkPiRing ℝ (Fin j) (1 : ℝ)).compContinuousLinearMap
              (fun i ↦ EuclideanSpace.proj (r i))‖ ≤ 1 :=
            ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun w ↦ by
              simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
                ContinuousMultilinearMap.mkPiRing_apply, PiLp.proj_apply,
                smul_eq_mul, mul_one, Real.norm_eq_abs, one_mul, Finset.abs_prod]
              gcongr with i _
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w i) (r i)
          exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm c r)
      _ = (C - 1) * ‖c‖ := by simp [C, Finset.sum_const, nsmul_eq_mul]
  have hdist_lt : ‖gLim ⟨x, hx⟩ - eval (τ k) ⟨x, hx⟩‖ < ε / C := by
    simpa only [dist_eq_norm] using hM₀ k hk ⟨x, hx⟩
  calc ‖buildCLM (gLim ⟨x, hx⟩ - eval (τ k) ⟨x, hx⟩)‖
      ≤ (C - 1) * ‖gLim ⟨x, hx⟩ - eval (τ k) ⟨x, hx⟩‖ := hnorm_build _
    _ ≤ C * ‖gLim ⟨x, hx⟩ - eval (τ k) ⟨x, hx⟩‖ := by gcongr; linarith
    _ < C * (ε / C) := by gcongr
    _ = ε := by field_simp [(by positivity : C ≠ 0)]

/-- Local `C^N` smoothness of a curve-smooth scalar function on `EuclideanSpace ℝ (Fin n)`. -/
private lemma contDiffAt_nat_of_comp_contDiff_curve {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ γ : ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ γ → (∀ t, γ t ∈ U) →
      ContDiff ℝ ∞ (f ∘ γ))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U) (N : ℕ) :
    ContDiffAt ℝ N f x₀ := by
  have hf_cont : ContinuousOn f U := continuousOn_of_comp_contDiff_curve hU hf
  choose r_j hr_j C_j hC_j hball_j hdiff_j using fun j ↦ exists_local_fwdDiff_bound hU hf hx₀ j
  let r : ℝ := (Finset.range (N + 2)).inf' ⟨0, by simp⟩ r_j
  have hr_pos : 0 < r := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hr_j j
  have hr_le (j : ℕ) (hj : j ≤ N + 1) : r ≤ r_j j :=
    Finset.inf'_le r_j (Finset.mem_range.mpr (by omega))
  have hclosed_U : closedBall x₀ (3 * r / 2) ⊆ U := by
    refine (closedBall_subset_ball (show 3 * r / 2 < 2 * r by linarith)).trans ?_
    exact (ball_subset_ball (by norm_num; linarith [hr_le 0 (by omega)])).trans (hball_j 0)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := (closedBall x₀ (3 * r / 2)).indicator f
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr <|
      (hf_cont.mono hclosed_U).integrableOn_compact (isCompact_closedBall x₀ (3 * r / 2))
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ContDiffBump.shrinking (show (0 : ℝ) < r / 4 by positivity)
  let fn : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k ↦ (ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] g
  have hfn_cd (k : ℕ) : ContDiff ℝ ∞ (fn k) :=
    (ρ k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ k).contDiff_normed hg_int.locallyIntegrable
  have hfn_bound (j : ℕ) (hj : j ≤ N + 1) : ∃ B ≥ 0, ∀ k, ∀ x ∈ closedBall x₀ (r / 4),
      ‖iteratedFDeriv ℝ j (fn k) x‖ ≤ B := by
    refine ⟨((n : ℝ) ^ j * (2 : ℝ) ^ j * (j : ℝ) ^ j / (j.factorial : ℝ)) * C_j j,
      by have := hC_j j; positivity, fun k x hx ↦ ?_⟩
    have hρ_le : (ρ k).rOut ≤ r / 4 := by
      simp only [ρ, ContDiffBump.rOut_shrinking]
      exact div_le_self (by positivity) (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)
    exact norm_iteratedFDeriv_le_of_diag_bound ((hfn_cd k).of_le (by simp)) (hC_j j) fun v ↦
      mollifier_diag_deriv_bound hr_pos (hr_le j hj) (hdiff_j j) hg_int (ρ k) hρ_le hx v
  have hfn_unif : TendstoUniformlyOn fn f atTop (closedBall x₀ (r / 4)) := by
    have hthick : thickening (r / 2) (closedBall x₀ (r / 4)) ⊆ closedBall x₀ (3 * r / 2) := by
      intro y hy
      obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.mp hy
      rw [mem_closedBall] at hz ⊢
      have htri := dist_triangle y z x₀
      linarith
    have huc_g : UniformContinuousOn g (thickening (r / 2) (closedBall x₀ (r / 4))) :=
      (((isCompact_closedBall x₀ (3 * r / 2)).uniformContinuousOn_of_continuous
        (hf_cont.mono hclosed_U)).mono hthick).congr fun y hy ↦
          (indicator_of_mem (hthick hy) f).symm
    exact (ContDiffBump.tendstoUniformlyOn_normed_convolution (μ := volume)
      (ContDiffBump.tendsto_rOut_shrinking (show (0 : ℝ) < r / 4 by positivity))
      (show (0 : ℝ) < r / 2 by positivity) huc_g hg_int.aestronglyMeasurable).congr_right
        fun x hx ↦ indicator_of_mem (closedBall_subset_closedBall (by linarith) hx) f
  have hextract : ∀ m ≤ N, ∃ (φ : ℕ → ℕ)
      (q : EuclideanSpace ℝ (Fin n) → FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin n)) ℝ),
      StrictMono φ ∧ ∀ j ≤ m, TendstoUniformlyOn (fun k x ↦ iteratedFDeriv ℝ j (fn (φ k)) x)
        (fun x ↦ q x j) atTop (closedBall x₀ (r / 4)) := fun m ↦ by
    induction m with
    | zero =>
      intro _
      obtain ⟨B₀, hB₀, hB₀_bd⟩ := hfn_bound 0 (by omega)
      obtain ⟨B₁, hB₁, hB₁_bd⟩ := hfn_bound 1 (by omega)
      obtain ⟨τ, L₀, hτ_mono, hτ_unif⟩ :=
        exists_subseq_tendstoUniformlyOn_iteratedFDeriv hB₀ hB₁ hfn_cd hB₀_bd hB₁_bd
      exact ⟨τ, fun x j ↦ if h : j = 0 then h ▸ L₀ x else 0, hτ_mono, fun j hj ↦ by
        obtain rfl := Nat.le_zero.mp hj; simpa using hτ_unif⟩
    | succ m ih =>
      intro hm
      obtain ⟨φ, q, hφ_mono, hφ_unif⟩ := ih (by omega)
      obtain ⟨B₀, hB₀, hB₀_bd⟩ := hfn_bound (m + 1) (by omega)
      obtain ⟨B₁, hB₁, hB₁_bd⟩ := hfn_bound (m + 2) (by omega)
      obtain ⟨τ, Lsucc, hτ_mono, hτ_unif⟩ :=
        exists_subseq_tendstoUniformlyOn_iteratedFDeriv hB₀ hB₁ (fun k ↦ hfn_cd (φ k))
          (fun k ↦ hB₀_bd (φ k)) (fun k ↦ hB₁_bd (φ k))
      refine ⟨φ ∘ τ, fun x j ↦ if h : j = m + 1 then h ▸ Lsucc x else q x j,
        hφ_mono.comp hτ_mono, fun j hj ↦ ?_⟩
      by_cases hjeq : j = m + 1
      · subst hjeq; simpa using hτ_unif
      · have hsub : TendstoUniformlyOn (fun k x ↦ iteratedFDeriv ℝ j (fn (φ (τ k))) x)
            (fun x ↦ q x j) atTop (closedBall x₀ (r / 4)) := by
          intro u hu
          obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hφ_unif j (by omega) u hu)
          exact eventually_atTop.mpr ⟨M₀, fun k hk x hx ↦
            hM₀ (τ k) (hk.trans (hτ_mono.id_le k)) x hx⟩
        simpa [hjeq] using hsub
  obtain ⟨φ, q, hφ_mono, hφ_unif⟩ := hextract N le_rfl
  have hts : HasFTaylorSeriesUpToOn N f q (ball x₀ (r / 4)) := by
    refine HasFTaylorSeriesUpToOn.of_tendstoLocallyUniformlyOn isOpen_ball
      (fᵢ := fun k ↦ fn (φ k)) (qᵢ := fun k ↦ _root_.ftaylorSeries ℝ (fn (φ k)))
      (fun k ↦ ((hfn_cd (φ k)).of_le (by simp)).ftaylorSeries.hasFTaylorSeriesUpToOn _)
      (fun m hm ↦
        ((hφ_unif m (by exact_mod_cast hm)).mono ball_subset_closedBall).tendstoLocallyUniformlyOn)
      (fun x hx ↦ (hfn_unif.tendsto_at (ball_subset_closedBall hx)).comp hφ_mono.tendsto_atTop)
  exact hts.contDiffOn.contDiffAt (ball_mem_nhds x₀ (by positivity))

/-- **Boman's Theorem (open domain, scalar-valued)**: a function `f : EuclideanSpace ℝ (Fin n) → ℝ`
is `C^∞` on an open set `U` if and only if `f ∘ γ` is `C^∞` for every `C^∞` curve `γ : ℝ → E`
taking values in `U`. -/
theorem contDiffOn_iff_comp_contDiff_curve_real {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    ContDiffOn ℝ ∞ f U ↔
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ γ → (∀ t, γ t ∈ U) →
        ContDiff ℝ ∞ (f ∘ γ) := by
  refine ⟨fun hf γ hγ hγU ↦ hf.comp_contDiff hγ hγU, fun hf ↦ ?_⟩
  rw [contDiffOn_infty]
  exact fun N x hx ↦ (contDiffAt_nat_of_comp_contDiff_curve hU hf hx N).contDiffWithinAt

/-- **Boman's Theorem (open domain, finite-dimensional codomain)**: a map
`f : EuclideanSpace ℝ (Fin n) → F` into a finite-dimensional real normed space `F` is `C^∞` on an
open set `U` if and only if `f ∘ γ` is `C^∞` for every `C^∞` curve
`γ : ℝ → EuclideanSpace ℝ (Fin n)` taking values in `U`. -/
theorem contDiffOn_iff_comp_contDiff_curve {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → F} :
    ContDiffOn ℝ ∞ f U ↔
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ γ → (∀ t, γ t ∈ U) →
        ContDiff ℝ ∞ (f ∘ γ) := by
  refine ⟨fun hf γ hγ hγU ↦ hf.comp_contDiff hγ hγU, fun hf ↦ ?_⟩
  let e : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  have hcomp : ContDiffOn ℝ ∞ (e ∘ f) U := contDiffOn_pi.mpr fun i ↦
    (contDiffOn_iff_comp_contDiff_curve_real hU).mpr fun γ hγ hγU ↦
      (contDiff_pi.mp (e.contDiff.comp (hf γ hγ hγU))) i
  rw [show f = e.symm ∘ (e ∘ f) from by ext x; simp]
  exact e.symm.contDiff.comp_contDiffOn hcomp

/-- **Boman's Theorem (global)**: a map `f : EuclideanSpace ℝ (Fin n) → F` into a
finite-dimensional real normed space `F` is globally `C^∞` if and only if `f ∘ γ` is `C^∞` for
every `C^∞` curve `γ : ℝ → EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_iff_comp_contDiff_curve {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : EuclideanSpace ℝ (Fin n) → F} :
    ContDiff ℝ ∞ f ↔
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ γ → ContDiff ℝ ∞ (f ∘ γ) := by
  rw [← contDiffOn_univ, contDiffOn_iff_comp_contDiff_curve isOpen_univ]
  simp

end BomanTheorem

end ContDiff
