/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceReflection
import all PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.WholeSpaceStokes
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Half-Space Density of $L^q \cap L^2$ Data and Divergence-Potential Triples

Provides the analytical density lemmas bridging the $L^2$ half-space Stokes boundary trace theorem
(`HalfSpaceBoundary`) to the full $1 < q < \infty$ half-space Stokes resolvent theory
(`HalfSpaceStokes`):

1. `exists_seq_vec_memLp_q_two_tendsto_halfSpace3`: truncation approximation of any
   $F \in L^q(\mathbb{R}^3_+; \mathbb{C}^3)$ by $F_n \in L^q \cap L^2$.
2. `exists_seq_divZeroNormal_tendsto_halfSpace3`: approximation of any divergence-potential triple
   $(g, Dg, G) \in L^q(\mathbb{R}^3_+)$ satisfying `HasWeakGradScalarOn halfSpace3 g Dg` and
   `HasDivWithZeroNormalTraceOnHalfSpace G g` by smooth compactly supported triples
   $(g_n, Dg_n, G_n) \in L^q \cap L^2$ preserving both identities, via `reflectHs3`-symmetrized
   bump mollification followed by radial `smoothTransition` cutoff.
-/

public section

open Filter MeasureTheory Metric Set Topology ContinuousLinearMap
open scoped Convolution ENNReal NNReal

namespace TauCeti.PDE

noncomputable section

private abbrev pQ3hd (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private abbrev μHs3hd : Measure Euclid3 := volume.restrict halfSpace3

private lemma ofReal_q_gt_one_hd {q : ℝ} (hq : 1 < q) : (1 : ℝ≥0∞) < pQ3hd q := by
  rw [pQ3hd, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq

private lemma fact_one_le_hd {q : ℝ} (hq : 1 < q) : Fact ((1 : ℝ≥0∞) ≤ pQ3hd q) :=
  ⟨(ofReal_q_gt_one_hd hq).le⟩

private lemma lpNorm_congr_ae_hd {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {μ : Measure Euclid3} {f g : Euclid3 → E} (h : f =ᵐ[μ] g) :
    lpNorm f p μ = lpNorm g p μ := by
  simp only [lpNorm, eLpNorm_congr_ae h]

private lemma lpNorm_add_le_hd {E : Type*} [NormedAddCommGroup E] {q : ℝ} (hq : 1 < q)
    {μ : Measure Euclid3} {f g : Euclid3 → E}
    (hf : MemLp f (pQ3hd q) μ) (hg : MemLp g (pQ3hd q) μ) :
    lpNorm (fun x ↦ f x + g x) (pQ3hd q) μ ≤ lpNorm f (pQ3hd q) μ + lpNorm g (pQ3hd q) μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ3hd q := (ofReal_q_gt_one_hd hq).le
  simp only [lpNorm]
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp1)

private lemma lpNorm_toLp_le_sum_hd {q : ℝ} (hq : 1 < q) {μ : Measure Euclid3}
    {f : Fin 3 → Euclid3 → ℂ} (hf : ∀ i, MemLp (f i) (pQ3hd q) μ) :
    lpNorm (fun x ↦ WithLp.toLp 2 fun i ↦ f i x) (pQ3hd q) μ ≤
      ∑ i : Fin 3, lpNorm (f i) (pQ3hd q) μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ3hd q := (ofReal_q_gt_one_hd hq).le
  have hsum_eq : (fun x ↦ WithLp.toLp 2 fun i ↦ f i x) =
      fun x ↦ ∑ i : Fin 3, f i x • EuclideanSpace.single i (1 : ℂ) := by
    ext x i; fin_cases i <;> simp [Fin.sum_univ_three]
  rw [hsum_eq]
  have hle : eLpNorm (fun x ↦ ∑ i : Fin 3, f i x • EuclideanSpace.single i (1 : ℂ)) (pQ3hd q) μ ≤
      ∑ i : Fin 3, eLpNorm (fun x ↦ f i x • EuclideanSpace.single i (1 : ℂ)) (pQ3hd q) μ := by
    have heq : (fun x ↦ ∑ i : Fin 3, f i x • EuclideanSpace.single i (1 : ℂ)) =
        ∑ i : Fin 3, fun x ↦ f i x • EuclideanSpace.single i (1 : ℂ) := by
      ext x; simp
    rw [heq]
    exact eLpNorm_sum_le (s := Finset.univ)
      (f := fun (i : Fin 3) (x : Euclid3) ↦ f i x • EuclideanSpace.single i (1 : ℂ)) (μ := μ) hp1
  have hnorm_s (i : Fin 3) :
      eLpNorm (fun x ↦ f i x • EuclideanSpace.single i (1 : ℂ)) (pQ3hd q) μ =
        eLpNorm (f i) (pQ3hd q) μ := by
    have hmi : AEStronglyMeasurable
        (fun x ↦ f i x • EuclideanSpace.single i (1 : ℂ)) μ :=
      (((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single i (1 : ℂ))).comp_memLp'
        (hf i)).aestronglyMeasurable
    refine eLpNorm_congr_norm_ae hmi (hf i).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hnorm1 : ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 := by
      fin_cases i <;> simp
    rw [norm_smul, hnorm1, mul_one]
  simp_rw [hnorm_s] at hle
  simp only [lpNorm]
  rw [← ENNReal.toReal_sum fun i _ ↦ (hf i).eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ (hf i).eLpNorm_ne_top) hle

private lemma lpNorm_restrict_le_univ_hd {E : Type*} [NormedAddCommGroup E] {q : ℝ}
    {f : Euclid3 → E} (hf : MemLp f (pQ3hd q) (volume : Measure Euclid3)) :
    lpNorm f (pQ3hd q) μHs3hd ≤ lpNorm f (pQ3hd q) volume :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f Measure.restrict_le_self)

private lemma memLp_bdd_mul_hd {q : ℝ} {μ : Measure Euclid3} {a : Euclid3 → ℝ}
    {f : Euclid3 → ℂ} (hf : MemLp f (pQ3hd q) μ) (ha_m : AEStronglyMeasurable a μ)
    {M : ℝ} (hM : 0 ≤ M) (ha_bd : ∀ x, |a x| ≤ M) :
    MemLp (fun x ↦ (a x : ℂ) * f x) (pQ3hd q) μ ∧
      lpNorm (fun x ↦ (a x : ℂ) * f x) (pQ3hd q) μ ≤ M * lpNorm f (pQ3hd q) μ := by
  have hm : MemLp (fun x ↦ (a x : ℂ) * f x) (pQ3hd q) μ :=
    (hf.norm.const_mul M).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable ha_m).mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (ha_bd x) (norm_nonneg _))
  refine ⟨hm, ?_⟩
  have hle : eLpNorm (fun x ↦ (a x : ℂ) * f x) (pQ3hd q) μ ≤
      ENNReal.ofReal M * eLpNorm f (pQ3hd q) μ := by
    have h1 := eLpNorm_mono_ae (p := pQ3hd q) (μ := μ) hm.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ show ‖(a x : ℂ) * f x‖ ≤ ‖(M • f) x‖ by
        rw [Pi.smul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul,
          Real.norm_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (ha_bd x) (norm_nonneg _))
    refine h1.trans ?_
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hM]
  simp only [lpNorm]
  calc (eLpNorm (fun x ↦ (a x : ℂ) * f x) (pQ3hd q) μ).toReal
      ≤ (ENNReal.ofReal M * eLpNorm f (pQ3hd q) μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) hle
    _ = M * (eLpNorm f (pQ3hd q) μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]

private lemma tendsto_lpNorm_sub_of_dominated_hd {E : Type*} [NormedAddCommGroup E] {q : ℝ}
    (hq : 1 < q) {μ : Measure Euclid3} {f : Euclid3 → E} {fn : ℕ → Euclid3 → E}
    (hf : MemLp f (pQ3hd q) μ) (hfn : ∀ n, AEStronglyMeasurable (fn n) μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ n, ∀ᵐ x ∂μ, ‖fn n x - f x‖ ≤ C * ‖f x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ fn n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ lpNorm (fun x ↦ fn n x - f x) (pQ3hd q) μ) atTop (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have hp0 : pQ3hd q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hp_top : pQ3hd q ≠ ∞ := ENNReal.ofReal_ne_top
  have htoR : (pQ3hd q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hfin : ∫⁻ x, (ENNReal.ofReal (C * ‖f x‖)) ^ q ∂μ ≠ ∞ := by
    have h1 : (fun x ↦ (ENNReal.ofReal (C * ‖f x‖)) ^ q) =
        fun x ↦ (ENNReal.ofReal C) ^ q * (‖f x‖ₑ) ^ q := by
      ext x
      rw [ENNReal.ofReal_mul hC, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ofReal_norm]
    rw [h1, lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)]
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top) ?_
    have he := hf.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable, htoR] at he
    exact ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hq0)).mp he).ne
  have hlt : Tendsto (fun n ↦ ∫⁻ x, (‖fn n x - f x‖ₑ) ^ q ∂μ) atTop
      (𝓝 (∫⁻ _x, (0 : ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence'
      (fun x ↦ (ENNReal.ofReal (C * ‖f x‖)) ^ q)
      (fun n ↦ (((hfn n).sub hf.aestronglyMeasurable).eNorm).pow_const q)
      (fun n ↦ (hdom n).mono fun x hx ↦ ?_) hfin ?_
    · dsimp only
      rw [← ofReal_norm]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) hq0.le
    · refine hlim.mono fun x hx ↦ ?_
      have hsub : Tendsto (fun n ↦ ‖fn n x - f x‖) atTop (𝓝 0) := by
        simpa [sub_self] using (hx.sub (tendsto_const_nhds (x := f x))).norm
      have hen : Tendsto (fun n ↦ ‖fn n x - f x‖ₑ) atTop (𝓝 0) := by
        simp_rw [← ofReal_norm]
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp hsub
      have hrp := (ENNReal.continuous_rpow_const (y := q)).tendsto 0 |>.comp hen
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hq0] using hrp
  rw [lintegral_zero] at hlt
  have he_tend : Tendsto (fun n ↦ eLpNorm (fun x ↦ fn n x - f x) (pQ3hd q) μ) atTop (𝓝 0) := by
    have hrp := (ENNReal.continuous_rpow_const (y := 1 / q)).tendsto 0 |>.comp hlt
    rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0)] at hrp
    refine hrp.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    have hmeas : AEStronglyMeasurable (fun x ↦ fn n x - f x) μ :=
      (hfn n).sub hf.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas, htoR]
  have h0 := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp he_tend
  simpa only [Function.comp_def, ENNReal.toReal_zero, lpNorm] using h0

private lemma hasCompactSupport_finset_sum_fun {ι : Type*} {s : Finset ι} {f : ι → Euclid3 → ℂ}
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x ↦ ∑ i ∈ s, f i x) := by
  have heq : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp
  rw [heq]
  exact HasCompactSupport.finset_sum hf

/-! ### Section 1: $L^q \cap L^2$ Truncation Approximation of Vector Fields -/

section VectorTruncation

/-- Every $F \in L^q(\mathbb{R}^3_+; \mathbb{C}^3)$ ($1 < q < \infty$) is an $L^q$ limit of
functions $F_n \in L^q(\mathbb{R}^3_+) \cap L^2(\mathbb{R}^3_+)$. -/
theorem exists_seq_vec_memLp_q_two_tendsto_halfSpace3 {q : ℝ} (hq : 1 < q)
    {F : Euclid3 → Vec3C} (hF : MemLp F (ENNReal.ofReal q) (volume.restrict halfSpace3)) :
    ∃ Fseq : ℕ → Euclid3 → Vec3C,
      (∀ n, MemLp (Fseq n) (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
        MemLp (Fseq n) (ENNReal.ofReal 2) (volume.restrict halfSpace3)) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ Fseq n x - F x) (ENNReal.ofReal q)
        (volume.restrict halfSpace3)) atTop (𝓝 0) := by
  let G := hF.aestronglyMeasurable.mk F
  have hG_sm : StronglyMeasurable G := hF.aestronglyMeasurable.stronglyMeasurable_mk
  have hFG : F =ᵐ[μHs3hd] G := hF.aestronglyMeasurable.ae_eq_mk
  let S (n : ℕ) : Set Euclid3 := {x | ‖x‖ ≤ (n : ℝ) + 1 ∧ ‖G x‖ ≤ (n : ℝ) + 1}
  let Fseq (n : ℕ) : Euclid3 → Vec3C := (S n).indicator G
  have hS_meas (n : ℕ) : MeasurableSet (S n) := by
    have h1 : MeasurableSet {x : Euclid3 | ‖x‖ ≤ (n : ℝ) + 1} :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    have h2 : MeasurableSet {x : Euclid3 | ‖G x‖ ≤ (n : ℝ) + 1} :=
      hG_sm.norm.measurable (isClosed_Iic (a := (n : ℝ) + 1)).measurableSet
    exact h1.inter h2
  have hmem (n : ℕ) (r : ℝ) : MemLp (Fseq n) (pQ3hd r) μHs3hd := by
    have hball_fin : μHs3hd (closedBall (0 : Euclid3) ((n : ℝ) + 1)) < ⊤ :=
      (Measure.restrict_apply_le _ _).trans_lt measure_closedBall_lt_top
    have hS_sub : S n ⊆ closedBall (0 : Euclid3) ((n : ℝ) + 1) := fun x hx ↦ by
      simpa [mem_closedBall, dist_zero_right] using hx.1
    have hS_fin : μHs3hd (S n) ≠ ⊤ := ((measure_mono hS_sub).trans_lt hball_fin).ne
    have hind_const : MemLp ((S n).indicator (fun _ : Euclid3 ↦ ((n : ℝ) + 1))) (pQ3hd r) μHs3hd :=
      memLp_indicator_const (pQ3hd r) (hS_meas n).nullMeasurableSet ((n : ℝ) + 1) (Or.inr hS_fin)
    exact hind_const.mono' (hG_sm.indicator (hS_meas n)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ S n
        · simp only [Fseq, indicator_of_mem hx]
          exact hx.2
        · simp [Fseq, indicator_of_notMem hx])
  refine ⟨Fseq, fun n ↦ ⟨hmem n q, hmem n 2⟩, ?_⟩
  refine tendsto_lpNorm_sub_of_dominated_hd hq hF (fun n ↦ (hmem n q).aestronglyMeasurable)
    zero_le_one (fun n ↦ hFG.mono fun x hx ↦ ?_) (hFG.mono fun x hx ↦ ?_)
  · rw [hx, one_mul]
    by_cases hxS : x ∈ S n
    · simp [Fseq, indicator_of_mem hxS]
    · simp [Fseq, indicator_of_notMem hxS]
  · rw [hx]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (max ‖x‖ ‖G x‖))] with n hn
    have hge : max ‖x‖ ‖G x‖ ≤ (n : ℝ) + 1 :=
      (Nat.le_ceil _).trans ((Nat.cast_le.mpr hn).trans (by linarith))
    have hxS : x ∈ S n := ⟨(le_max_left _ _).trans hge, (le_max_right _ _).trans hge⟩
    simp [Fseq, indicator_of_mem hxS]

end VectorTruncation

/-! ### Section 2: Smooth Compactly Supported Approximation of Divergence-Potential Triples -/

section DivPotentialDensity

private def symBump (φ : ContDiffBump (0 : Euclid3)) (y : Euclid3) : ℝ :=
  (φ.normed volume y + φ.normed volume (reflectHs3 y)) / 2

private lemma symBump_reflect (φ : ContDiffBump (0 : Euclid3)) (y : Euclid3) :
    symBump φ (reflectHs3 y) = symBump φ y := by
  simp only [symBump, reflectHs3_invol, add_comm]

private lemma symBump_contDiff (φ : ContDiffBump (0 : Euclid3)) :
    ContDiff ℝ (⊤ : ℕ∞) (symBump φ) :=
  (φ.contDiff_normed.add
    (φ.contDiff_normed.comp reflectHs3.toContinuousLinearEquiv.contDiff)).div_const 2

private lemma symBump_hasCompactSupport (φ : ContDiffBump (0 : Euclid3)) :
    HasCompactSupport (symBump φ) := by
  have h1 : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  have h2 : HasCompactSupport (fun y ↦ φ.normed volume (reflectHs3 y)) :=
    h1.comp_homeomorph reflectHs3.toHomeomorph
  exact (h1.add h2).comp_left (g := fun t : ℝ ↦ t / 2) (zero_div (2 : ℝ))

private lemma symBump_integrable (φ : ContDiffBump (0 : Euclid3)) :
    Integrable (symBump φ) (volume : Measure Euclid3) :=
  (symBump_contDiff φ).continuous.integrable_of_hasCompactSupport (symBump_hasCompactSupport φ)

private lemma partialDerivReal_symBump_integrable (φ : ContDiffBump (0 : Euclid3)) (k : Fin 3) :
    Integrable (partialDerivReal k (symBump φ)) (volume : Measure Euclid3) := by
  have hcc : IsSmoothCompactSupportedOn Set.univ (symBump φ) :=
    ⟨symBump_hasCompactSupport φ, symBump_contDiff φ, subset_univ _⟩
  exact (hcc.partialDerivReal k).2.1.continuous.integrable_of_hasCompactSupport
    (hcc.partialDerivReal k).1

private lemma symBump_conv_eq_avg (φ : ContDiffBump (0 : Euclid3)) (f : Euclid3 → ℂ) (x : Euclid3)
    (hf : LocallyIntegrable f (volume : Measure Euclid3))
    (hfR : LocallyIntegrable (f ∘ reflectHs3) (volume : Measure Euclid3)) :
    (symBump φ ⋆[lsmul ℝ ℝ, volume] f) x =
      (1 / 2 : ℝ) • ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) x +
        (φ.normed volume ⋆[lsmul ℝ ℝ, volume] (f ∘ reflectHs3)) (reflectHs3 x)) := by
  have hcont : Continuous (φ.normed volume) := (φ.contDiff_normed (n := 0)).continuous
  have hint1 : Integrable (fun y ↦ φ.normed volume y • f (x - y)) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) hcont hf x
  have h2_eq : ∀ y, φ.normed volume (reflectHs3 y) • f (x - y) =
      (fun z ↦ φ.normed volume z • (f ∘ reflectHs3) (reflectHs3 x - z)) (reflectHs3 y) := fun y ↦ by
    simp only [Function.comp_apply, map_sub, reflectHs3_invol]
  have hint2_z : Integrable (fun z ↦ φ.normed volume z • (f ∘ reflectHs3) (reflectHs3 x - z))
      volume :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) hcont hfR (reflectHs3 x)
  have hint2 : Integrable (fun y ↦ φ.normed volume (reflectHs3 y) • f (x - y)) volume := by
    have hcomp := reflectHs3.measurePreserving.integrable_comp_of_integrable hint2_z
    exact hcomp.congr (Eventually.of_forall fun y ↦ (h2_eq y).symm)
  have hconv : (symBump φ ⋆[lsmul ℝ ℝ, volume] f) x =
      ∫ y, (1 / 2 : ℝ) • (φ.normed volume y • f (x - y) +
        φ.normed volume (reflectHs3 y) • f (x - y)) := by
    simp only [convolution_def, lsmul_apply, symBump]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [div_eq_inv_mul, mul_smul, add_smul, one_div]
  rw [hconv, integral_smul, integral_add hint1 hint2]
  congr 1
  simp only [convolution_def, lsmul_apply]
  congr 1
  calc ∫ y, φ.normed volume (reflectHs3 y) • f (x - y)
      = ∫ y, (fun z ↦ φ.normed volume z • (f ∘ reflectHs3) (reflectHs3 x - z)) (reflectHs3 y) :=
        integral_congr_ae (Eventually.of_forall h2_eq)
    _ = ∫ z, φ.normed volume z • (f ∘ reflectHs3) (reflectHs3 x - z) :=
        reflectHs3.measurePreserving.integral_comp'
          (f := reflectHs3.toHomeomorph.toMeasurableEquiv)
          (g := fun z ↦ φ.normed volume z • (f ∘ reflectHs3) (reflectHs3 x - z))

private lemma tendsto_lpNorm_symBump_conv_sub {q : ℝ} (hq : 1 < q)
    {f : Euclid3 → ℂ} (hf : MemLp f (pQ3hd q) (volume : Measure Euclid3)) :
    let φ : ℕ → ContDiffBump (0 : Euclid3) := fun j ↦
      ⟨1 / ((j : ℝ) + 1) / 2, 1 / ((j : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
    Tendsto (fun j ↦ lpNorm (fun x ↦ (symBump (φ j) ⋆[lsmul ℝ ℝ, volume] f) x - f x)
      (pQ3hd q) volume) atTop (𝓝 0) := by
  have : Fact ((1 : ℝ≥0∞) ≤ pQ3hd q) := fact_one_le_hd hq
  intro φ
  have hφ : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hf_loc : LocallyIntegrable f volume := hf.locallyIntegrable (ofReal_q_gt_one_hd hq).le
  have hfR : MemLp (f ∘ reflectHs3) (pQ3hd q) volume :=
    hf.comp_measurePreserving reflectHs3.measurePreserving
  have hfR_loc : LocallyIntegrable (f ∘ reflectHs3) volume :=
    hfR.locallyIntegrable (ofReal_q_gt_one_hd hq).le
  have ht1 : Tendsto (fun j ↦ lpNorm (fun x ↦ ((φ j).normed volume ⋆[lsmul ℝ ℝ, volume] f) x - f x)
      (pQ3hd q) volume) atTop (𝓝 0) := by
    have h := TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofReal_ne_top hφ hf
    have h0 := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp h
    rw [ENNReal.toReal_zero] at h0
    refine h0.congr fun j ↦ ?_
    rfl
  have ht2 : Tendsto (fun j ↦ lpNorm (fun x ↦
      ((φ j).normed volume ⋆[lsmul ℝ ℝ, volume] (f ∘ reflectHs3)) (reflectHs3 x) - f x)
      (pQ3hd q) volume) atTop (𝓝 0) := by
    have h := TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofReal_ne_top hφ hfR
    have h0 := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp h
    rw [ENNReal.toReal_zero] at h0
    have h0' : Tendsto (fun j ↦ lpNorm (fun z ↦
        ((φ j).normed volume ⋆[lsmul ℝ ℝ, volume] (f ∘ reflectHs3)) z - (f ∘ reflectHs3) z)
        (pQ3hd q) volume) atTop (𝓝 0) :=
      h0.congr fun _ ↦ rfl
    refine h0'.congr fun j ↦ ?_
    have heq : (fun x ↦ ((φ j).normed volume ⋆[lsmul ℝ ℝ, volume] (f ∘ reflectHs3)) (reflectHs3 x) -
          f x) =
        (fun z ↦ ((φ j).normed volume ⋆[lsmul ℝ ℝ, volume] (f ∘ reflectHs3)) z -
          (f ∘ reflectHs3) z) ∘ reflectHs3 := by
      ext x; simp [Function.comp_apply, reflectHs3_invol]
    have hmeas_z : AEStronglyMeasurable (fun z ↦
        ((φ j).normed volume ⋆[lsmul ℝ ℝ, volume] (f ∘ reflectHs3)) z - (f ∘ reflectHs3) z)
        volume :=
      (((Lp.memLp (TauCeti.normedBumpLp ENNReal.ofReal_ne_top (φ j) volume
        (hfR.toLp _))).ae_eq
        (TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofReal_ne_top (φ j) hfR)).sub
        hfR).aestronglyMeasurable
    rw [heq, lpNorm, lpNorm, eLpNorm_comp_measurePreserving hmeas_z reflectHs3.measurePreserving]
  have hmem_c1 (j : ℕ) : MemLp (fun x ↦ ((φ j).normed volume ⋆[lsmul ℝ ℝ, volume] f) x - f x)
      (pQ3hd q) volume :=
    ((Lp.memLp (TauCeti.normedBumpLp ENNReal.ofReal_ne_top (φ j) volume (hf.toLp _))).ae_eq
      (TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofReal_ne_top (φ j) hf)).sub hf
  have hmem_c2 (j : ℕ) : MemLp (fun x ↦
      ((φ j).normed volume ⋆[lsmul ℝ ℝ, volume] (f ∘ reflectHs3)) (reflectHs3 x) - f x)
      (pQ3hd q) volume := by
    have hcomp := (((Lp.memLp (TauCeti.normedBumpLp ENNReal.ofReal_ne_top (φ j) volume
      (hfR.toLp _))).ae_eq
      (TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofReal_ne_top (φ j) hfR)).sub
      hfR).comp_measurePreserving reflectHs3.measurePreserving
    exact hcomp.ae_eq (Eventually.of_forall fun x ↦ by simp [Function.comp_apply, reflectHs3_invol])
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun j ↦ ?_) (by simpa using ht1.add ht2)
  have hsplit : (fun x ↦ (symBump (φ j) ⋆[lsmul ℝ ℝ, volume] f) x - f x) =
      fun x ↦ ((1 / 2 : ℝ) : ℂ) * (((φ j).normed volume ⋆[lsmul ℝ ℝ, volume] f) x - f x) +
        ((1 / 2 : ℝ) : ℂ) * (((φ j).normed volume ⋆[lsmul ℝ ℝ, volume] (f ∘ reflectHs3))
          (reflectHs3 x) - f x) := by
    ext x
    rw [symBump_conv_eq_avg (φ j) f x hf_loc hfR_loc, Complex.real_smul]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [hsplit]
  have h1 := memLp_bdd_mul_hd (a := fun _ ↦ (1 / 2 : ℝ)) (hmem_c1 j) aestronglyMeasurable_const
    (M := 1) (by norm_num) (fun _ ↦ by norm_num)
  have h2 := memLp_bdd_mul_hd (a := fun _ ↦ (1 / 2 : ℝ)) (hmem_c2 j) aestronglyMeasurable_const
    (M := 1) (by norm_num) (fun _ ↦ by norm_num)
  calc lpNorm (fun x ↦ ((1 / 2 : ℝ) : ℂ) * (((φ j).normed volume ⋆[lsmul ℝ ℝ, volume] f) x - f x) +
          ((1 / 2 : ℝ) : ℂ) * (((φ j).normed volume ⋆[lsmul ℝ ℝ, volume] (f ∘ reflectHs3))
            (reflectHs3 x) - f x)) (pQ3hd q) volume
      ≤ lpNorm (fun x ↦ ((1 / 2 : ℝ) : ℂ) *
          (((φ j).normed volume ⋆[lsmul ℝ ℝ, volume] f) x - f x)) (pQ3hd q) volume +
        lpNorm (fun x ↦ ((1 / 2 : ℝ) : ℂ) * (((φ j).normed volume ⋆[lsmul ℝ ℝ, volume]
          (f ∘ reflectHs3)) (reflectHs3 x) - f x)) (pQ3hd q) volume :=
        lpNorm_add_le_hd hq h1.1 h2.1
    _ ≤ 1 * lpNorm _ (pQ3hd q) volume + 1 * lpNorm _ (pQ3hd q) volume := add_le_add h1.2 h2.2
    _ = _ := by ring

private lemma memLp_conv_of_integrable {q : ℝ} (hq : 1 < q) {k : Euclid3 → ℝ}
    (hk : Integrable k (volume : Measure Euclid3)) {f : Euclid3 → ℂ}
    (hf : MemLp f (pQ3hd q) (volume : Measure Euclid3)) :
    MemLp (k ⋆[lsmul ℝ ℝ, volume] f) (pQ3hd q) (volume : Measure Euclid3) := by
  have : Fact ((1 : ℝ≥0∞) ≤ pQ3hd q) := fact_one_le_hd hq
  exact (Lp.memLp (TauCeti.convolutionLp ENNReal.ofReal_ne_top k volume (hf.toLp f))).ae_eq
    (TauCeti.convolutionLp_ae_eq_convolution ENNReal.ofReal_ne_top hk hf)

private lemma partialDerivReal_conv_left {k : Euclid3 → ℝ} (hk_cs : HasCompactSupport k)
    (hk_cd : ContDiff ℝ (⊤ : ℕ∞) k) {f : Euclid3 → ℂ}
    (hf : LocallyIntegrable f (volume : Measure Euclid3)) (m : Fin 3) (x : Euclid3) :
    fderiv ℝ (k ⋆[lsmul ℝ ℝ, volume] f) x (EuclideanSpace.single m (1 : ℝ)) =
      (partialDerivReal m k ⋆[lsmul ℝ ℝ, volume] f) x := by
  have hfd := hk_cs.hasFDerivAt_convolution_left (L := lsmul ℝ ℝ) (μ := volume)
    (hk_cd.of_le (by simp)) hf x
  rw [hfd.fderiv]
  have hint := (hk_cs.fderiv ℝ).convolutionExists_left ((lsmul ℝ ℝ).precompL Euclid3)
    (hk_cd.continuous_fderiv (by simp)) hf x
  rw [convolution_def, ContinuousLinearMap.integral_apply hint]
  rfl

private lemma conv_oddExtHs_zero_on_bdry (φ : ContDiffBump (0 : Euclid3))
    {f : Euclid3 → ℂ} (_hf : LocallyIntegrable (oddExtHs f) (volume : Measure Euclid3))
    {x : Euclid3} (hx : x 2 = 0) :
    (symBump φ ⋆[lsmul ℝ ℝ, volume] oddExtHs f) x = 0 := by
  have hRx : reflectHs3 x = x := by
    ext j; fin_cases j <;> simp [reflectHs3_apply, hx]
  have hne0 : ∀ᵐ y : Euclid3 ∂volume, (x - y) 2 ≠ 0 := by
    have hsub : {y : Euclid3 | ¬ (x - y) 2 ≠ 0} = {y : Euclid3 | y 2 = 0} := by
      ext y; simp [hx]
    have hzero : volume {y : Euclid3 | y 2 = 0} = 0 := by
      have hker : {y : Euclid3 | y 2 = 0} =
          (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap : Set Euclid3) := by
        ext y; simp
      rw [hker]
      refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
      have hmem : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈
          LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap := by
        rw [htop]; trivial
      simp at hmem
    rw [ae_iff, hsub]; exact hzero
  have hneg : (symBump φ ⋆[lsmul ℝ ℝ, volume] oddExtHs f) x =
      -(symBump φ ⋆[lsmul ℝ ℝ, volume] oddExtHs f) x := by
    simp only [convolution_def, lsmul_apply]
    calc ∫ y, symBump φ y • oddExtHs f (x - y)
        = ∫ y, symBump φ (reflectHs3 y) • oddExtHs f (x - reflectHs3 y) :=
          (reflectHs3.measurePreserving.integral_comp'
            (f := reflectHs3.toHomeomorph.toMeasurableEquiv)
            (g := fun y ↦ symBump φ y • oddExtHs f (x - y))).symm
      _ = ∫ y, -(symBump φ y • oddExtHs f (x - y)) := by
          refine integral_congr_ae ?_
          filter_upwards [hne0] with y hy
          rw [symBump_reflect, show x - reflectHs3 y = reflectHs3 (x - y) by
            rw [map_sub, hRx]]
          have hodd_nonpos (z : Euclid3) (hz : ¬ 0 < z 2) :
              oddExtHs f z = -f (reflectHs3 z) := by
            change (if 0 < z 2 then f z else -f (reflectHs3 z)) = _
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hz
          have hodd : oddExtHs f (reflectHs3 (x - y)) = -oddExtHs f (x - y) := by
            rcases lt_or_gt_of_ne hy with hlt | hgt
            · have hpos : 0 < (reflectHs3 (x - y)) 2 := by
                rw [reflectHs3_apply]; simp only [↓reduceIte]; linarith
              rw [oddExtHs_of_pos f hpos, hodd_nonpos (x - y) (not_lt.mpr hlt.le), neg_neg]
            · have hneg2 : ¬ 0 < (reflectHs3 (x - y)) 2 := by
                rw [reflectHs3_apply]; simp only [↓reduceIte]; linarith
              rw [hodd_nonpos _ hneg2, reflectHs3_invol, oddExtHs_of_pos f hgt]
          rw [hodd, smul_neg]
      _ = -(∫ y, symBump φ y • oddExtHs f (x - y)) := integral_neg _
  exact CharZero.eq_neg_self_iff.mp hneg

private lemma partialDeriv_symBump_conv_eq_grad
    (φ : ContDiffBump (0 : Euclid3)) {g : Euclid3 → ℂ} {Dg : Euclid3 → Vec3C}
    (hgrad : HasWeakGradScalarOn Set.univ g Dg) (k : Fin 3) (x : Euclid3) :
    (partialDerivReal k (symBump φ) ⋆[lsmul ℝ ℝ, volume] g) x =
      (symBump φ ⋆[lsmul ℝ ℝ, volume] (fun y ↦ Dg y k)) x := by
  let ψ : Euclid3 → ℝ := fun y ↦ symBump φ (x - y)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := (symBump_contDiff φ).comp (contDiff_const.sub contDiff_id)
  have hψ_cs : HasCompactSupport ψ :=
    (symBump_hasCompactSupport φ).comp_homeomorph (Homeomorph.subLeft x)
  have hψ_cc : IsSmoothCompactSupportedOn Set.univ ψ := ⟨hψ_cs, hψ_cd, subset_univ _⟩
  have hψ_dk (y : Euclid3) : partialDerivReal k ψ y = -partialDerivReal k (symBump φ) (x - y) := by
    have hsub : HasFDerivAt (fun z : Euclid3 ↦ x - z) (-ContinuousLinearMap.id ℝ Euclid3) y :=
      (hasFDerivAt_const x y).sub (hasFDerivAt_id y) |>.congr_fderiv (by ext v; simp)
    have hfd : HasFDerivAt ψ
        ((fderiv ℝ (symBump φ) (x - y)).comp (-ContinuousLinearMap.id ℝ Euclid3)) y :=
      ((symBump_contDiff φ).differentiable (by simp) (x - y)).hasFDerivAt.comp y hsub
    rw [partialDerivReal_apply, hfd.fderiv]
    simp [partialDerivReal_apply]
  have hwk := (hgrad k).setIntegral_mul_eq hψ_cc
  have habs : multiIndexAbs (unitMultiIndex k) = 1 := by fin_cases k <;> rfl
  rw [multiIndexPartialDeriv_unitMultiIndex, habs, pow_one, neg_one_mul,
    setIntegral_univ, setIntegral_univ] at hwk
  have hL : (partialDerivReal k (symBump φ) ⋆[lsmul ℝ ℝ, volume] g) x =
      -∫ y, g y * (partialDerivReal k ψ y : ℂ) := by
    rw [convolution_def, ← integral_sub_left_eq_self _ volume x, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [lsmul_apply, sub_sub_cancel, Complex.real_smul, hψ_dk y, Complex.ofReal_neg]
    ring
  have hR : (symBump φ ⋆[lsmul ℝ ℝ, volume] (fun y ↦ Dg y k)) x =
      ∫ y, Dg y k * (ψ y : ℂ) := by
    rw [convolution_def, ← integral_sub_left_eq_self _ volume x]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [lsmul_apply, sub_sub_cancel, Complex.real_smul, ψ]
    ring
  rw [hL, hR, hwk, neg_neg]

private lemma sum_partialDeriv_symBump_conv_eq_div {q : ℝ} (hq : 1 < q)
    (φ : ContDiffBump (0 : Euclid3)) {G : Euclid3 → Vec3C} {g : Euclid3 → ℂ}
    (hG : MemLp G (pQ3hd q) (volume : Measure Euclid3))
    (hdiv : HasDistributionalDiv Set.univ G g) (x : Euclid3) :
    (∑ j : Fin 3, (partialDerivReal j (symBump φ) ⋆[lsmul ℝ ℝ, volume] (fun y ↦ G y j)) x) =
      (symBump φ ⋆[lsmul ℝ ℝ, volume] g) x := by
  let ψ : Euclid3 → ℝ := fun y ↦ symBump φ (x - y)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := (symBump_contDiff φ).comp (contDiff_const.sub contDiff_id)
  have hψ_cs : HasCompactSupport ψ :=
    (symBump_hasCompactSupport φ).comp_homeomorph (Homeomorph.subLeft x)
  have hψ_cc : IsSmoothCompactSupportedOn Set.univ ψ := ⟨hψ_cs, hψ_cd, subset_univ _⟩
  have hψ_dj (j : Fin 3) (y : Euclid3) :
      partialDerivReal j ψ y = -partialDerivReal j (symBump φ) (x - y) := by
    have hsub : HasFDerivAt (fun z : Euclid3 ↦ x - z) (-ContinuousLinearMap.id ℝ Euclid3) y :=
      (hasFDerivAt_const x y).sub (hasFDerivAt_id y) |>.congr_fderiv (by ext v; simp)
    have hfd : HasFDerivAt ψ
        ((fderiv ℝ (symBump φ) (x - y)).comp (-ContinuousLinearMap.id ℝ Euclid3)) y :=
      ((symBump_contDiff φ).differentiable (by simp) (x - y)).hasFDerivAt.comp y hsub
    rw [partialDerivReal_apply, hfd.fderiv]
    simp [partialDerivReal_apply]
  have hdiv_ψ := hdiv ψ hψ_cc
  rw [setIntegral_univ, setIntegral_univ] at hdiv_ψ
  have hint_j (j : Fin 3) : Integrable (fun y ↦ G y j * (partialDerivReal j ψ y : ℂ)) volume := by
    have hcc := hψ_cc.partialDerivReal j
    have hq' : MemLp (fun y ↦ (partialDerivReal j ψ y : ℂ)) (pQ3hd (q / (q - 1))) volume :=
      (Complex.continuous_ofReal.comp hcc.2.1.continuous).memLp_of_hasCompactSupport
        (hcc.1.comp_left Complex.ofReal_zero)
    exact (norm_integral_mul_le_lpNorm_mul hq ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hG)
      hq').1
  have hL (j : Fin 3) : (partialDerivReal j (symBump φ) ⋆[lsmul ℝ ℝ, volume] (fun y ↦ G y j)) x =
      -∫ y, G y j * (partialDerivReal j ψ y : ℂ) := by
    rw [convolution_def, ← integral_sub_left_eq_self _ volume x, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [lsmul_apply, sub_sub_cancel, Complex.real_smul, hψ_dj j y, Complex.ofReal_neg]
    ring
  have hR : (symBump φ ⋆[lsmul ℝ ℝ, volume] g) x = ∫ y, g y * (ψ y : ℂ) := by
    rw [convolution_def, ← integral_sub_left_eq_self _ volume x]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [lsmul_apply, sub_sub_cancel, Complex.real_smul, ψ]
    ring
  simp_rw [hL, Finset.sum_neg_distrib]
  rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_j j, hdiv_ψ, neg_neg, hR]

private def radCut (R : ℝ) (x : Euclid3) : ℝ :=
  Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2)

private lemma radCut_contDiff (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radCut R) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

private lemma radCut_hasCompactSupport {R : ℝ} (hR : 0 < R) : HasCompactSupport (radCut R) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Euclid3) (2 * R)) fun x hx ↦ ?_
  have hgt : 2 * R < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
  exact Real.smoothTransition.zero_of_nonpos
    (by rw [sub_nonpos, le_div_iff₀ (by positivity)]; nlinarith)

private lemma radCut_partialDeriv {R : ℝ} (k : Fin 3) (x : Euclid3) :
    partialDerivReal k (radCut R) x =
      deriv Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2) * (-(2 * x k / R ^ 2)) := by
  have hsq : HasFDerivAt (fun y : Euclid3 ↦ ‖y‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have harg : HasFDerivAt (fun y : Euclid3 ↦ 2 - (R ^ 2)⁻¹ * ‖y‖ ^ 2)
      ((0 : Euclid3 →L[ℝ] ℝ) - (R ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ x)) x :=
    (hasFDerivAt_const (2 : ℝ) x).sub (hsq.const_mul (R ^ 2)⁻¹)
  have hreq : radCut R = fun y : Euclid3 ↦ Real.smoothTransition (2 - (R ^ 2)⁻¹ * ‖y‖ ^ 2) := by
    ext y; simp [radCut, div_eq_inv_mul]
  rw [hreq, partialDerivReal_apply, harg.smoothTransition.fderiv]
  simp only [sub_apply, zero_apply, smul_apply, nsmul_eq_mul, smul_eq_mul,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul,
    Nat.cast_ofNat, div_eq_inv_mul]
  ring

private lemma radCut_second_partialDeriv {R : ℝ} (j k : Fin 3) (x : Euclid3) :
    partialDerivReal k (partialDerivReal j (radCut R)) x =
      deriv (deriv Real.smoothTransition) (2 - ‖x‖ ^ 2 / R ^ 2) *
        (4 * x j * x k / R ^ 4) +
      deriv Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2) *
        (-(2 * (if j = k then (1 : ℝ) else 0) / R ^ 2)) := by
  have hfun : partialDerivReal j (radCut R) = fun y : Euclid3 ↦
      deriv Real.smoothTransition (2 - (R ^ 2)⁻¹ * ‖y‖ ^ 2) * (-(2 * (R ^ 2)⁻¹) * y j) := by
    ext y; rw [radCut_partialDeriv, div_eq_inv_mul, div_eq_inv_mul]; ring
  have hsq : HasFDerivAt (fun y : Euclid3 ↦ ‖y‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have harg : HasFDerivAt (fun y : Euclid3 ↦ 2 - (R ^ 2)⁻¹ * ‖y‖ ^ 2)
      ((0 : Euclid3 →L[ℝ] ℝ) - (R ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ x)) x :=
    (hasFDerivAt_const (2 : ℝ) x).sub (hsq.const_mul (R ^ 2)⁻¹)
  have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).deriv'
  have hd1 : HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) (2 - (R ^ 2)⁻¹ * ‖x‖ ^ 2))
      (2 - (R ^ 2)⁻¹ * ‖x‖ ^ 2) :=
    (hcd1.differentiable (by simp) _).hasDerivAt
  have hf1 : HasFDerivAt (fun y : Euclid3 ↦ deriv Real.smoothTransition (2 - (R ^ 2)⁻¹ * ‖y‖ ^ 2))
      (deriv (deriv Real.smoothTransition) (2 - (R ^ 2)⁻¹ * ‖x‖ ^ 2) •
        ((0 : Euclid3 →L[ℝ] ℝ) - (R ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ x))) x := by
    change HasFDerivAt (deriv Real.smoothTransition ∘ fun y : Euclid3 ↦ 2 - (R ^ 2)⁻¹ * ‖y‖ ^ 2) _ x
    exact hd1.comp_hasFDerivAt x harg
  have hf2 : HasFDerivAt (fun y : Euclid3 ↦ -(2 * (R ^ 2)⁻¹) * y j)
      (-(2 * (R ^ 2)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.const_mul _
  have hmul : HasFDerivAt (fun y : Euclid3 ↦
        deriv Real.smoothTransition (2 - (R ^ 2)⁻¹ * ‖y‖ ^ 2) * (-(2 * (R ^ 2)⁻¹) * y j))
      (deriv Real.smoothTransition (2 - (R ^ 2)⁻¹ * ‖x‖ ^ 2) •
          (-(2 * (R ^ 2)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) j) +
        (-(2 * (R ^ 2)⁻¹) * x j) •
          (deriv (deriv Real.smoothTransition) (2 - (R ^ 2)⁻¹ * ‖x‖ ^ 2) •
            ((0 : Euclid3 →L[ℝ] ℝ) - (R ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ x)))) x :=
    hf1.mul hf2
  rw [hfun, partialDerivReal_apply, hmul.fderiv]
  simp only [add_apply, smul_apply, sub_apply, zero_apply, nsmul_eq_mul, smul_eq_mul,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul,
    Nat.cast_ofNat, div_eq_inv_mul]
  fin_cases j <;> fin_cases k <;> simp <;> ring

private lemma exists_radCut_deriv_bounds :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 0 < R →
      (∀ x, |radCut R x| ≤ 1) ∧
      (∀ k x, |partialDerivReal k (radCut R) x| ≤ K / R) ∧
      (∀ j k x, |partialDerivReal k (partialDerivReal j (radCut R)) x| ≤ K / R ^ 2) := by
  obtain ⟨K1, hK1⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hK1_0 : 0 ≤ K1 := (norm_nonneg _).trans (hK1 0)
  obtain ⟨K2, hK2'⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  have hK2_0 : 0 ≤ K2 := (norm_nonneg _).trans (hK2' 0)
  have hK2 : ∀ t : ℝ, |deriv (deriv Real.smoothTransition) t| ≤ K2 := fun t ↦ by
    simpa [Real.norm_eq_abs] using hK2' t
  refine ⟨4 * K1 + 16 * K2 + 2 * K1, by positivity, fun {R} hR ↦ ⟨fun x ↦ ?_, fun k x ↦ ?_,
    fun j k x ↦ ?_⟩⟩
  · rw [radCut, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · rw [radCut_partialDeriv, abs_mul]
    by_cases hx : 2 * R < ‖x‖
    · have hle : 2 - ‖x‖ ^ 2 / R ^ 2 < 0 := by
        rw [sub_lt_zero, lt_div_iff₀ (by positivity)]; nlinarith
      rw [Real.smoothTransition.deriv_of_neg hle, abs_zero, zero_mul]; positivity
    · push Not at hx
      have hxk : |x k| ≤ 2 * R := (PiLp.norm_apply_le x k).trans hx
      have hd1 : |deriv Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2)| ≤ K1 := by
        simpa [Real.norm_eq_abs] using hK1 _
      have habs : |-(2 * x k / R ^ 2)| ≤ 4 / R := by
        rw [abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by positivity : 0 < R ^ 2), div_le_div_iff₀ (by positivity) hR]
        nlinarith
      calc |deriv Real.smoothTransition _| * |-(2 * x k / R ^ 2)|
          ≤ K1 * (4 / R) := mul_le_mul hd1 habs (abs_nonneg _) hK1_0
        _ ≤ (4 * K1 + 16 * K2 + 2 * K1) / R := by
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) hR.le
  · rw [radCut_second_partialDeriv]
    by_cases hx : 2 * R < ‖x‖
    · have hle : 2 - ‖x‖ ^ 2 / R ^ 2 < 0 := by
        rw [sub_lt_zero, lt_div_iff₀ (by positivity)]; nlinarith
      rw [Real.smoothTransition.deriv_deriv_of_neg hle, Real.smoothTransition.deriv_of_neg hle,
        zero_mul, zero_mul, add_zero, abs_zero]
      positivity
    · push Not at hx
      have hxj : |x j| ≤ 2 * R := (PiLp.norm_apply_le x j).trans hx
      have hxk : |x k| ≤ 2 * R := (PiLp.norm_apply_le x k).trans hx
      have hd1 : |deriv Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2)| ≤ K1 := by
        simpa [Real.norm_eq_abs] using hK1 _
      have hd2 : |deriv (deriv Real.smoothTransition) (2 - ‖x‖ ^ 2 / R ^ 2)| ≤ K2 := hK2 _
      have ht1 : |deriv (deriv Real.smoothTransition) (2 - ‖x‖ ^ 2 / R ^ 2) *
          (4 * x j * x k / R ^ 4)| ≤ 16 * K2 / R ^ 2 := by
        rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (by positivity : 0 < R ^ 4)]
        have hprod : 4 * |x j| * |x k| / R ^ 4 ≤ 16 / R ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : |x j| * |x k| ≤ 4 * R ^ 2 := by
            have := mul_le_mul hxj hxk (abs_nonneg _) (by positivity)
            linarith
          nlinarith [sq_nonneg R]
        calc _ ≤ K2 * (16 / R ^ 2) := mul_le_mul hd2 hprod (by positivity) hK2_0
          _ = 16 * K2 / R ^ 2 := by ring
      have ht2 : |deriv Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2) *
          (-(2 * (if j = k then (1 : ℝ) else 0) / R ^ 2))| ≤ 2 * K1 / R ^ 2 := by
        rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by positivity : 0 < R ^ 2)]
        have hind : |if j = k then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
        have hdiv : 2 * |if j = k then (1 : ℝ) else 0| / R ^ 2 ≤ 2 / R ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        calc _ ≤ K1 * (2 / R ^ 2) := mul_le_mul hd1 hdiv (by positivity) hK1_0
          _ = 2 * K1 / R ^ 2 := by ring
      calc |deriv (deriv Real.smoothTransition) _ * _ + deriv Real.smoothTransition _ * _|
          ≤ _ + _ := abs_add_le _ _
        _ ≤ 16 * K2 / R ^ 2 + 2 * K1 / R ^ 2 := add_le_add ht1 ht2
        _ ≤ (4 * K1 + 16 * K2 + 2 * K1) / R ^ 2 := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma tendsto_lpNorm_radCut_mul_sub {q : ℝ} (hq : 1 < q)
    {f : Euclid3 → ℂ} (hf : MemLp f (pQ3hd q) (volume : Measure Euclid3)) :
    Tendsto (fun m : ℕ ↦ lpNorm (fun x ↦ (radCut ((m : ℝ) + 1) x : ℂ) * f x - f x)
      (pQ3hd q) volume) atTop (𝓝 0) := by
  refine tendsto_lpNorm_sub_of_dominated_hd hq hf
    (fun m ↦
      (Complex.continuous_ofReal.comp (radCut_contDiff _).continuous).aestronglyMeasurable.mul
        hf.aestronglyMeasurable)
    (by norm_num : (0 : ℝ) ≤ 2) (fun m ↦ Eventually.of_forall fun x ↦ ?_)
    (Eventually.of_forall fun x ↦ ?_)
  · have h1 : |radCut ((m : ℝ) + 1) x| ≤ 1 := by
      rw [radCut, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have := norm_sub_le ((radCut ((m : ℝ) + 1) x : ℂ) * f x) (f x)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
    nlinarith [norm_nonneg (f x)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (Nat.ceil ‖x‖)] with m hm
    have hlt : ‖x‖ < (m : ℝ) + 1 :=
      lt_of_le_of_lt (Nat.le_ceil _) (lt_trans (Nat.cast_lt.mpr hm) (by linarith))
    have h1 : 1 ≤ 2 - ‖x‖ ^ 2 / ((m : ℝ) + 1) ^ 2 := by
      have : ‖x‖ ^ 2 / ((m : ℝ) + 1) ^ 2 ≤ 1 :=
        (div_le_one (by positivity)).mpr (by nlinarith [norm_nonneg x])
      linarith
    simp [radCut, Real.smoothTransition.one_of_one_le h1]

private lemma hasWeakDeriv_of_contDiff_complex {u du : Euclid3 → ℂ} {k : Fin 3}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hdu : ∀ x, fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ)) = du x) :
    HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k) u du := by
  have hpart (L : ℂ →L[ℝ] ℝ) :
      HasMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k)
        (fun x ↦ L (u x)) (fun x ↦ L (du x)) := by
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ L (u x)) := L.contDiff.comp hu
    have heq : multiIndexPartialDeriv (unitMultiIndex k) (fun x ↦ L (u x)) = fun x ↦ L (du x) := by
      ext x
      rw [multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_apply]
      have hfd : HasFDerivAt (fun y ↦ L (u y)) (L.comp (fderiv ℝ u x)) x :=
        L.hasFDerivAt.comp x (hu.differentiable (by simp) x).hasFDerivAt
      rw [hfd.fderiv, ContinuousLinearMap.comp_apply, hdu x]
    rw [← heq]
    exact hasMultiIndexWeakDeriv_of_contDiff (Ω := halfSpace3) (unitMultiIndex k) hcd
  exact ⟨hpart Complex.reCLM, hpart Complex.imCLM⟩

private lemma hasDivWithZeroNormal_of_smooth_cc {G : Euclid3 → Vec3C} {g : Euclid3 → ℂ}
    (hG_cd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ G x j))
    (hG_cs : ∀ j, HasCompactSupport (fun x ↦ G x j))
    (hG2_zero : ∀ x : Euclid3, x 2 = 0 → G x 2 = 0)
    (hdiv_pt : ∀ x, ∑ j : Fin 3,
      fderiv ℝ (fun y ↦ G y j) x (EuclideanSpace.single j (1 : ℝ)) = g x) :
    HasDivWithZeroNormalTraceOnHalfSpace G g := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  intro φ hφ
  have hmem_G (j : Fin 3) : MemLp (fun x ↦ G x j) (pQ3hd 2) μHs3hd :=
    ((hG_cd j).continuous.memLp_of_hasCompactSupport (hG_cs j)).restrict halfSpace3
  have hmem_dG (j : Fin 3) : MemLp (fun x ↦
      fderiv ℝ (fun y ↦ G y j) x (EuclideanSpace.single j (1 : ℝ))) (pQ3hd 2) μHs3hd := by
    have hcd : Continuous (fun x ↦ fderiv ℝ (fun y ↦ G y j) x (EuclideanSpace.single j (1 : ℝ))) :=
      ((hG_cd j).continuous_fderiv (by simp)).clm_apply continuous_const
    have hcs : HasCompactSupport (fun x ↦
        fderiv ℝ (fun y ↦ G y j) x (EuclideanSpace.single j (1 : ℝ))) :=
      ((hG_cs j).fderiv ℝ).comp_left
        (map_zero (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j (1 : ℝ))))
    exact (hcd.memLp_of_hasCompactSupport hcs).restrict halfSpace3
  have hwk_G (j : Fin 3) : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex j)
      (fun x ↦ G x j) (fun x ↦ fderiv ℝ (fun y ↦ G y j) x (EuclideanSpace.single j (1 : ℝ))) :=
    hasWeakDeriv_of_contDiff_complex (hG_cd j) fun _ ↦ rfl
  have hibp_j (j : Fin 3) : ∫ x in halfSpace3, G x j * (partialDerivReal j φ x : ℂ) =
      -∫ x in halfSpace3,
        fderiv ℝ (fun y ↦ G y j) x (EuclideanSpace.single j (1 : ℝ)) * (φ x : ℂ) := by
    by_cases hj : j = 2
    · subst hj
      have hpart (L : ℂ →L[ℝ] ℝ) :
          ∫ x in halfSpace3, L (G x 2) * partialDerivReal 2 φ x =
            -∫ x in halfSpace3,
              L (fderiv ℝ (fun y ↦ G y 2) x (EuclideanSpace.single 2 (1 : ℝ))) * φ x := by
        let ψ : Euclid3 → ℝ := fun x ↦ L (G x 2)
        have hψ : IsSmoothCompactSupportedOn Set.univ ψ :=
          ⟨(hG_cs 2).comp_left (map_zero L), L.contDiff.comp (hG_cd 2), subset_univ _⟩
        have hψ0 : ∀ x : Euclid3, x 2 = 0 → ψ x = 0 := fun x hx ↦ by
          simp [ψ, hG2_zero x hx]
        have hψ_d (x : Euclid3) : partialDerivReal 2 ψ x =
            L (fderiv ℝ (fun y ↦ G y 2) x (EuclideanSpace.single 2 (1 : ℝ))) := by
          have hfd : HasFDerivAt ψ (L.comp (fderiv ℝ (fun y ↦ G y 2) x)) x :=
            L.hasFDerivAt.comp x ((hG_cd 2).differentiable (by simp) x).hasFDerivAt
          rw [partialDerivReal_apply, hfd.fderiv, ContinuousLinearMap.comp_apply]
        have hφ_wk : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex 2)
            (fun x ↦ (φ x : ℂ)) (fun x ↦ (partialDerivReal 2 φ x : ℂ)) :=
          hasWeakDeriv_of_contDiff_complex (Complex.ofRealCLM.contDiff.comp hφ.2.1) fun x ↦ by
            have hfd : HasFDerivAt (fun y ↦ (φ y : ℂ))
                (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
              Complex.ofRealCLM.hasFDerivAt.comp x (hφ.2.1.differentiable (by simp) x).hasFDerivAt
            rw [hfd.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
              partialDerivReal_apply]
        have hφ_mem : MemLp (fun x ↦ (φ x : ℂ)) (pQ3hd 2) μHs3hd :=
          ((Complex.continuous_ofReal.comp hφ.2.1.continuous).memLp_of_hasCompactSupport
            (hφ.1.comp_left Complex.ofReal_zero)).restrict halfSpace3
        have hdφ_mem : MemLp (fun x ↦ (partialDerivReal 2 φ x : ℂ)) (pQ3hd 2) μHs3hd :=
          ((Complex.continuous_ofReal.comp
            (hφ.partialDerivReal 2).2.1.continuous).memLp_of_hasCompactSupport
            ((hφ.partialDerivReal 2).1.comp_left Complex.ofReal_zero)).restrict halfSpace3
        have hibp := halfSpace3_ibp_cc h12 hφ_wk hφ_mem hdφ_mem hψ (Or.inr hψ0)
        have hre := congrArg Complex.re hibp
        have hintL := integrableOn_mul_cc_hs_ht h12 hφ_mem (hψ.partialDerivReal 2)
        have hintR := integrableOn_mul_cc_hs_ht h12 hdφ_mem hψ
        rw [Complex.neg_re, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm hintL,
          ← Complex.reCLM.integral_comp_comm hintR] at hre
        have hre_eq1 : (∫ x in halfSpace3,
            Complex.reCLM ((φ x : ℂ) * (partialDerivReal 2 ψ x : ℂ))) =
            ∫ x in halfSpace3, L (fderiv ℝ (fun y ↦ G y 2) x (EuclideanSpace.single 2 (1 : ℝ))) *
              φ x :=
          setIntegral_congr_fun measurableSet_halfSpace3 fun x _ ↦ by
            simp only [Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re, hψ_d x]
            ring
        have hre_eq2 : (∫ x in halfSpace3,
            Complex.reCLM ((partialDerivReal 2 φ x : ℂ) * (ψ x : ℂ))) =
            ∫ x in halfSpace3, L (G x 2) * partialDerivReal 2 φ x :=
          setIntegral_congr_fun measurableSet_halfSpace3 fun x _ ↦ by
            simp only [Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re, ψ]
            ring
        rw [hre_eq1, hre_eq2] at hre
        linarith
      have hi1 := integrableOn_mul_cc_hs_ht h12 (hmem_G 2) (hφ.partialDerivReal 2)
      have hi2 := integrableOn_mul_cc_hs_ht h12 (hmem_dG 2) hφ
      apply Complex.ext
      · rw [Complex.neg_re, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm hi1, ← Complex.reCLM.integral_comp_comm hi2]
        simpa [Complex.reCLM_apply] using hpart Complex.reCLM
      · rw [Complex.neg_im, ← Complex.imCLM_apply, ← Complex.imCLM_apply,
          ← Complex.imCLM.integral_comp_comm hi1, ← Complex.imCLM.integral_comp_comm hi2]
        simpa [Complex.imCLM_apply] using hpart Complex.imCLM
    · exact halfSpace3_ibp_cc h12 (hwk_G j) (hmem_G j) (hmem_dG j) hφ (Or.inl hj)
  have hint1 (j : Fin 3) : Integrable (fun x ↦ G x j * (partialDerivReal j φ x : ℂ)) μHs3hd :=
    integrableOn_mul_cc_hs_ht h12 (hmem_G j) (hφ.partialDerivReal j)
  have hint2 (j : Fin 3) : Integrable (fun x ↦
      fderiv ℝ (fun y ↦ G y j) x (EuclideanSpace.single j (1 : ℝ)) * (φ x : ℂ)) μHs3hd :=
    integrableOn_mul_cc_hs_ht h12 (hmem_dG j) hφ
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint1 j]
  simp_rw [hibp_j, Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ fun j _ ↦ hint2 j]
  congr 1
  refine setIntegral_congr_fun measurableSet_halfSpace3 fun x _ ↦ ?_
  rw [← Finset.sum_mul, hdiv_pt x]

/-- Density of $L^q \cap L^2$ divergence-potential triples on $\mathbb{R}^3_+$: any $(g, Dg, G)$
in $L^q(\mathbb{R}^3_+)$ ($1 < q < \infty$) satisfying `HasWeakGradScalarOn halfSpace3 g Dg` and
`HasDivWithZeroNormalTraceOnHalfSpace G g` is an $L^q$-limit of triples $(g_n, Dg_n, G_n)$ in
$L^q \cap L^2$ satisfying the same two structural identities. -/
theorem exists_seq_divZeroNormal_tendsto_halfSpace3 {q : ℝ} (hq : 1 < q)
    {g : Euclid3 → ℂ} {Dg G : Euclid3 → Vec3C}
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hDg : MemLp Dg (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hG : MemLp G (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hgrad : HasWeakGradScalarOn halfSpace3 g Dg)
    (hdiv : HasDivWithZeroNormalTraceOnHalfSpace G g) :
    ∃ (gseq : ℕ → Euclid3 → ℂ) (Dgseq Gseq : ℕ → Euclid3 → Vec3C),
      (∀ n, MemLp (gseq n) (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
        MemLp (gseq n) (ENNReal.ofReal 2) (volume.restrict halfSpace3)) ∧
      (∀ n, MemLp (Dgseq n) (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
        MemLp (Dgseq n) (ENNReal.ofReal 2) (volume.restrict halfSpace3)) ∧
      (∀ n, MemLp (Gseq n) (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
        MemLp (Gseq n) (ENNReal.ofReal 2) (volume.restrict halfSpace3)) ∧
      (∀ n, HasWeakGradScalarOn halfSpace3 (gseq n) (Dgseq n)) ∧
      (∀ n, HasDivWithZeroNormalTraceOnHalfSpace (Gseq n) (gseq n)) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ gseq n x - g x) (ENNReal.ofReal q)
        (volume.restrict halfSpace3)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ Dgseq n x - Dg x) (ENNReal.ofReal q)
        (volume.restrict halfSpace3)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ Gseq n x - G x) (ENNReal.ofReal q)
        (volume.restrict halfSpace3)) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ3hd q := (ofReal_q_gt_one_hd hq).le
  let ge : Euclid3 → ℂ := evenExtHs g
  let Dge : Euclid3 → Vec3C := reflectVecEvenOdd Dg
  let Ge : Euclid3 → Vec3C := reflectVecEvenOdd G
  have hge_m : MemLp ge (pQ3hd q) volume := (memLp_evenExtHs hq hg).1
  have hDge_m : MemLp Dge (pQ3hd q) volume := (memLp_reflectVecEvenOdd hq hDg).1
  have hGe_m : MemLp Ge (pQ3hd q) volume := (memLp_reflectVecEvenOdd hq hG).1
  have hgrad_e : HasWeakGradScalarOn Set.univ ge Dge :=
    hasWeakGradScalarOn_evenExtHs hq hg hDg hgrad
  have hdiv_e : HasDistributionalDiv Set.univ Ge ge :=
    hasDistributionalDiv_reflectVecEvenOdd hq hG hg hdiv
  obtain ⟨K, hK0, hKbd⟩ := exists_radCut_deriv_bounds
  have hex_eps : ∀ ε > 0, ∃ (g' : Euclid3 → ℂ) (Dg' G' : Euclid3 → Vec3C),
      (MemLp g' (pQ3hd q) μHs3hd ∧ MemLp g' (pQ3hd 2) μHs3hd) ∧
      (MemLp Dg' (pQ3hd q) μHs3hd ∧ MemLp Dg' (pQ3hd 2) μHs3hd) ∧
      (MemLp G' (pQ3hd q) μHs3hd ∧ MemLp G' (pQ3hd 2) μHs3hd) ∧
      HasWeakGradScalarOn halfSpace3 g' Dg' ∧
      HasDivWithZeroNormalTraceOnHalfSpace G' g' ∧
      lpNorm (fun x ↦ g' x - g x) (pQ3hd q) μHs3hd < ε ∧
      lpNorm (fun x ↦ Dg' x - Dg x) (pQ3hd q) μHs3hd < ε ∧
      lpNorm (fun x ↦ G' x - G x) (pQ3hd q) μHs3hd < ε := by
    intro ε hε
    let φ : ℕ → ContDiffBump (0 : Euclid3) := fun j ↦
      ⟨1 / ((j : ℝ) + 1) / 2, 1 / ((j : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
    have ht_g := tendsto_lpNorm_symBump_conv_sub hq hge_m
    have ht_Dg (k : Fin 3) := tendsto_lpNorm_symBump_conv_sub hq
      ((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hDge_m)
    have ht_G (j : Fin 3) := tendsto_lpNorm_symBump_conv_sub hq
      ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hGe_m)
    have hε6 : 0 < ε / 6 := by positivity
    have hev_φ : ∀ᶠ n : ℕ in atTop,
        lpNorm (fun x ↦ (symBump (φ n) ⋆[lsmul ℝ ℝ, volume] ge) x - ge x) (pQ3hd q) volume <
          ε / 2 ∧
        (∀ k : Fin 3, lpNorm (fun x ↦
          (symBump (φ n) ⋆[lsmul ℝ ℝ, volume] (fun y ↦ Dge y k)) x - Dge x k)
            (pQ3hd q) volume < ε / 6) ∧
        (∀ j : Fin 3, lpNorm (fun x ↦
          (symBump (φ n) ⋆[lsmul ℝ ℝ, volume] (fun y ↦ Ge y j)) x - Ge x j)
            (pQ3hd q) volume < ε / 6) := by
      filter_upwards [ht_g.eventually (gt_mem_nhds (half_pos hε)),
        (ht_Dg 0).eventually (gt_mem_nhds hε6), (ht_Dg 1).eventually (gt_mem_nhds hε6),
        (ht_Dg 2).eventually (gt_mem_nhds hε6), (ht_G 0).eventually (gt_mem_nhds hε6),
        (ht_G 1).eventually (gt_mem_nhds hε6), (ht_G 2).eventually (gt_mem_nhds hε6)] with
        n h0 hd0 hd1 hd2 hg0 hg1 hg2
      refine ⟨h0, fun k ↦ ?_, fun j ↦ ?_⟩
      · fin_cases k <;> assumption
      · fin_cases j <;> assumption
    obtain ⟨n₀, hm_g, hm_Dg, hm_G⟩ := hev_φ.exists
    set ρ : Euclid3 → ℝ := symBump (φ n₀)
    have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := symBump_contDiff (φ n₀)
    have hρ_cs : HasCompactSupport ρ := symBump_hasCompactSupport (φ n₀)
    have hρ_int : Integrable ρ volume := symBump_integrable (φ n₀)
    let gm : Euclid3 → ℂ := ρ ⋆[lsmul ℝ ℝ, volume] ge
    let Dgm : Fin 3 → Euclid3 → ℂ := fun k ↦ ρ ⋆[lsmul ℝ ℝ, volume] (fun y ↦ Dge y k)
    let Gm : Fin 3 → Euclid3 → ℂ := fun j ↦ ρ ⋆[lsmul ℝ ℝ, volume] (fun y ↦ Ge y j)
    let dGm : Fin 3 → Fin 3 → Euclid3 → ℂ :=
      fun j k ↦ partialDerivReal k ρ ⋆[lsmul ℝ ℝ, volume] (fun y ↦ Ge y j)
    have hgm_cd : ContDiff ℝ (⊤ : ℕ∞) gm :=
      hρ_cs.contDiff_convolution_left (lsmul ℝ ℝ) hρ_cd (hge_m.locallyIntegrable hp1)
    have hGm_cd (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (Gm j) :=
      hρ_cs.contDiff_convolution_left (lsmul ℝ ℝ) hρ_cd
        (((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hGe_m).locallyIntegrable hp1)
    have hgm_m : MemLp gm (pQ3hd q) volume := memLp_conv_of_integrable hq hρ_int hge_m
    have hDgm_m (k : Fin 3) : MemLp (Dgm k) (pQ3hd q) volume :=
      memLp_conv_of_integrable hq hρ_int ((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hDge_m)
    have hGm_m (j : Fin 3) : MemLp (Gm j) (pQ3hd q) volume :=
      memLp_conv_of_integrable hq hρ_int ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hGe_m)
    have hdGm_m (j k : Fin 3) : MemLp (dGm j k) (pQ3hd q) volume :=
      memLp_conv_of_integrable hq (partialDerivReal_symBump_integrable (φ n₀) k)
        ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hGe_m)
    have hgm_dk (k : Fin 3) (x : Euclid3) :
        fderiv ℝ gm x (EuclideanSpace.single k (1 : ℝ)) = Dgm k x := by
      rw [partialDerivReal_conv_left hρ_cs hρ_cd (hge_m.locallyIntegrable hp1)]
      exact partialDeriv_symBump_conv_eq_grad (φ n₀) hgrad_e k x
    have hGm_dk (j k : Fin 3) (x : Euclid3) :
        fderiv ℝ (Gm j) x (EuclideanSpace.single k (1 : ℝ)) = dGm j k x :=
      partialDerivReal_conv_left hρ_cs hρ_cd
        (((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hGe_m).locallyIntegrable hp1) k x
    have hGm_div (x : Euclid3) : (∑ j : Fin 3, dGm j j x) = gm x :=
      sum_partialDeriv_symBump_conv_eq_div hq (φ n₀) hGe_m hdiv_e x
    have hGm2_zero (x : Euclid3) (hx : x 2 = 0) : Gm 2 x = 0 := by
      have hGe2 : (fun y ↦ Ge y 2) = oddExtHs (fun y ↦ G y 2) := by
        ext y; simp [Ge, reflectVecEvenOdd_apply]
      have hloc : LocallyIntegrable (oddExtHs (fun y ↦ G y 2)) volume := by
        rw [← hGe2]
        exact ((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hGe_m).locallyIntegrable hp1
      dsimp only [Gm]; rw [hGe2]
      exact conv_oddExtHs_zero_on_bdry (φ n₀) hloc hx
    -- Now choose R = m + 1 large enough that radial cutoff error is < ε/2
    let S_tail : ℝ := K * (lpNorm gm (pQ3hd q) volume +
      ∑ j : Fin 3, (lpNorm (Gm j) (pQ3hd q) volume +
        ∑ k : Fin 3, lpNorm (dGm j k) (pQ3hd q) volume))
    have hS_nn : 0 ≤ S_tail := by
      refine mul_nonneg hK0 (add_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun j _ ↦ add_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun k _ ↦ ENNReal.toReal_nonneg)))
    have hR_g := tendsto_lpNorm_radCut_mul_sub hq hgm_m
    have hR_Dg (k : Fin 3) := tendsto_lpNorm_radCut_mul_sub hq (hDgm_m k)
    have hR_G (j : Fin 3) := tendsto_lpNorm_radCut_mul_sub hq (hGm_m j)
    have hR_inv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hR_tail : Tendsto (fun m : ℕ ↦ (3 * S_tail + 1) * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hR_inv.const_mul (3 * S_tail + 1)
    have hε12 : 0 < ε / 12 := by positivity
    have hev_R : ∀ᶠ m : ℕ in atTop,
        lpNorm (fun x ↦ (radCut ((m : ℝ) + 1) x : ℂ) * gm x - gm x) (pQ3hd q) volume < ε / 4 ∧
        (∀ k : Fin 3, lpNorm (fun x ↦ (radCut ((m : ℝ) + 1) x : ℂ) * Dgm k x - Dgm k x)
          (pQ3hd q) volume < ε / 12) ∧
        (∀ j : Fin 3, lpNorm (fun x ↦ (radCut ((m : ℝ) + 1) x : ℂ) * Gm j x - Gm j x)
          (pQ3hd q) volume < ε / 6) ∧
        (3 * S_tail + 1) * (1 / ((m : ℝ) + 1)) < ε / 12 := by
      filter_upwards [hR_g.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)),
        (hR_Dg 0).eventually (gt_mem_nhds hε12), (hR_Dg 1).eventually (gt_mem_nhds hε12),
        (hR_Dg 2).eventually (gt_mem_nhds hε12), (hR_G 0).eventually (gt_mem_nhds hε6),
        (hR_G 1).eventually (gt_mem_nhds hε6), (hR_G 2).eventually (gt_mem_nhds hε6),
        hR_tail.eventually (gt_mem_nhds hε12)] with m hg' hd0 hd1 hd2 hG0 hG1 hG2 ht'
      refine ⟨hg', fun k ↦ ?_, fun j ↦ ?_, ht'⟩
      · fin_cases k <;> assumption
      · fin_cases j <;> assumption
    obtain ⟨m₀, hRg, hRDg, hRG, hRtail⟩ := hev_R.exists
    set R : ℝ := (m₀ : ℝ) + 1
    have hR : 0 < R := by positivity
    have hR1 : 1 ≤ R := by dsimp only [R]; linarith
    have hRinv_sq : 1 / R ^ 2 ≤ 1 / R := by
      rw [div_le_div_iff₀ (by positivity) hR]; nlinarith
    have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) (radCut R) := radCut_contDiff R
    have hχ_cs : HasCompactSupport (radCut R) := radCut_hasCompactSupport hR
    have hχ_cc : IsSmoothCompactSupportedOn Set.univ (radCut R) := ⟨hχ_cs, hχ_cd, subset_univ _⟩
    let G' : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j ↦ (radCut R x : ℂ) * Gm j x
    let g' : Euclid3 → ℂ := fun x ↦ (radCut R x : ℂ) * gm x +
      ∑ j : Fin 3, (partialDerivReal j (radCut R) x : ℂ) * Gm j x
    let Dg' : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k ↦
      (radCut R x : ℂ) * Dgm k x + (partialDerivReal k (radCut R) x : ℂ) * gm x +
      ∑ j : Fin 3, ((partialDerivReal k (partialDerivReal j (radCut R)) x : ℂ) * Gm j x +
        (partialDerivReal j (radCut R) x : ℂ) * dGm j k x)
    have hG'_cd (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ G' x j) :=
      (Complex.ofRealCLM.contDiff.comp hχ_cd).mul (hGm_cd j)
    have hG'_cs (j : Fin 3) : HasCompactSupport (fun x ↦ G' x j) :=
      (hχ_cs.comp_left Complex.ofReal_zero).mul_right
    have hg'_cd : ContDiff ℝ (⊤ : ℕ∞) g' :=
      ((Complex.ofRealCLM.contDiff.comp hχ_cd).mul hgm_cd).add
        (ContDiff.sum fun j _ ↦
          (Complex.ofRealCLM.contDiff.comp (hχ_cc.partialDerivReal j).2.1).mul (hGm_cd j))
    have hg'_cs : HasCompactSupport g' :=
      ((hχ_cs.comp_left Complex.ofReal_zero).mul_right).add
        (hasCompactSupport_finset_sum_fun fun j _ ↦
          ((hχ_cc.partialDerivReal j).1.comp_left Complex.ofReal_zero).mul_right)
    have hρ_cc : IsSmoothCompactSupportedOn Set.univ ρ := ⟨hρ_cs, hρ_cd, subset_univ _⟩
    have hDg'_cd (k : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Dg' x k) := by
      have hdGm_cd (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (dGm j k) :=
        (hρ_cc.partialDerivReal k).1.contDiff_convolution_left (lsmul ℝ ℝ)
          (hρ_cc.partialDerivReal k).2.1
          (((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hGe_m).locallyIntegrable hp1)
      have hDgm_cd : ContDiff ℝ (⊤ : ℕ∞) (Dgm k) :=
        hρ_cs.contDiff_convolution_left (lsmul ℝ ℝ) hρ_cd
          (((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hDge_m).locallyIntegrable hp1)
      refine (((Complex.ofRealCLM.contDiff.comp hχ_cd).mul hDgm_cd).add
        ((Complex.ofRealCLM.contDiff.comp (hχ_cc.partialDerivReal k).2.1).mul hgm_cd)).add
        (ContDiff.sum fun j _ ↦
          ((Complex.ofRealCLM.contDiff.comp
            ((hχ_cc.partialDerivReal j).partialDerivReal k).2.1).mul (hGm_cd j)).add
          ((Complex.ofRealCLM.contDiff.comp (hχ_cc.partialDerivReal j).2.1).mul (hdGm_cd j)))
    have hDg'_cs (k : Fin 3) : HasCompactSupport (fun x ↦ Dg' x k) :=
      (((hχ_cs.comp_left Complex.ofReal_zero).mul_right).add
        (((hχ_cc.partialDerivReal k).1.comp_left Complex.ofReal_zero).mul_right)).add
        (hasCompactSupport_finset_sum_fun fun j _ ↦
          ((((hχ_cc.partialDerivReal j).partialDerivReal k).1.comp_left
            Complex.ofReal_zero).mul_right).add
          (((hχ_cc.partialDerivReal j).1.comp_left Complex.ofReal_zero).mul_right))
    have hmem_vec_cc {F' : Euclid3 → Vec3C} (hcd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ F' x j))
        (hcs : ∀ j, HasCompactSupport (fun x ↦ F' x j)) (r : ℝ) : MemLp F' (pQ3hd r) μHs3hd := by
      have hsum : F' = fun x ↦ ∑ j : Fin 3, F' x j • EuclideanSpace.single j (1 : ℂ) := by
        ext x j; fin_cases j <;> simp [Fin.sum_univ_three]
      rw [hsum]
      exact memLp_finsetSum Finset.univ fun j _ ↦
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single j (1 : ℂ))).comp_memLp'
          (((hcd j).continuous.memLp_of_hasCompactSupport (hcs j)).restrict halfSpace3)
    have hmul_deriv {a : Euclid3 → ℝ} {b : Euclid3 → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
        (hb : ContDiff ℝ (⊤ : ℕ∞) b)
        (k : Fin 3) (x : Euclid3) :
        fderiv ℝ (fun y ↦ (a y : ℂ) * b y) x (EuclideanSpace.single k (1 : ℝ)) =
          (partialDerivReal k a x : ℂ) * b x +
            (a x : ℂ) * fderiv ℝ b x (EuclideanSpace.single k (1 : ℝ)) := by
      have h1 : HasFDerivAt (fun y ↦ (a y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ a x)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x (ha.differentiable (by simp) x).hasFDerivAt
      have h2 : HasFDerivAt b (fderiv ℝ b x) x := (hb.differentiable (by simp) x).hasFDerivAt
      rw [(h1.fun_mul h2).fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        smul_eq_mul, partialDerivReal_apply]
      ring
    have hgrad' : HasWeakGradScalarOn halfSpace3 g' Dg' := fun k ↦ by
      refine hasWeakDeriv_of_contDiff_complex hg'_cd fun x ↦ ?_
      have hfd1 : HasFDerivAt (fun y ↦ (radCut R y : ℂ) * gm y)
          (fderiv ℝ (fun y ↦ (radCut R y : ℂ) * gm y) x) x :=
        (((Complex.ofRealCLM.contDiff.comp hχ_cd).mul hgm_cd).differentiable
          (by simp) x).hasFDerivAt
      have hfd2 (j : Fin 3) : HasFDerivAt (fun y ↦ (partialDerivReal j (radCut R) y : ℂ) * Gm j y)
          (fderiv ℝ (fun y ↦ (partialDerivReal j (radCut R) y : ℂ) * Gm j y) x) x :=
        (((Complex.ofRealCLM.contDiff.comp (hχ_cc.partialDerivReal j).2.1).mul
          (hGm_cd j)).differentiable (by simp) x).hasFDerivAt
      have hfd_sum : HasFDerivAt (fun y ↦ ∑ j : Fin 3,
            (partialDerivReal j (radCut R) y : ℂ) * Gm j y)
          (∑ j : Fin 3, fderiv ℝ (fun y ↦ (partialDerivReal j (radCut R) y : ℂ) * Gm j y) x) x :=
        HasFDerivAt.fun_sum fun j _ ↦ hfd2 j
      rw [show fderiv ℝ g' x = fderiv ℝ (fun y ↦ (radCut R y : ℂ) * gm y) x +
            ∑ j : Fin 3, fderiv ℝ (fun y ↦ (partialDerivReal j (radCut R) y : ℂ) * Gm j y) x from
            (hfd1.fun_add hfd_sum).fderiv,
        add_apply, sum_apply, hmul_deriv hχ_cd hgm_cd k x, hgm_dk k x]
      have hsum_eq : (∑ j : Fin 3,
          fderiv ℝ (fun y ↦ (partialDerivReal j (radCut R) y : ℂ) * Gm j y) x
            (EuclideanSpace.single k (1 : ℝ))) =
          ∑ j : Fin 3, ((partialDerivReal k (partialDerivReal j (radCut R)) x : ℂ) * Gm j x +
            (partialDerivReal j (radCut R) x : ℂ) * dGm j k x) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [hmul_deriv (hχ_cc.partialDerivReal j).2.1 (hGm_cd j) k x, hGm_dk j k x]
      rw [hsum_eq]; dsimp only [Dg', WithLp.ofLp_toLp]; ring
    have hdiv' : HasDivWithZeroNormalTraceOnHalfSpace G' g' := by
      refine hasDivWithZeroNormal_of_smooth_cc hG'_cd hG'_cs (fun x hx ↦ ?_) fun x ↦ ?_
      · simp [G', hGm2_zero x hx]
      · have hterm (j : Fin 3) : fderiv ℝ (fun y ↦ G' y j) x (EuclideanSpace.single j (1 : ℝ)) =
            (partialDerivReal j (radCut R) x : ℂ) * Gm j x + (radCut R x : ℂ) * dGm j j x := by
          change fderiv ℝ (fun y ↦ (radCut R y : ℂ) * Gm j y) x
            (EuclideanSpace.single j (1 : ℝ)) = _
          rw [hmul_deriv hχ_cd (hGm_cd j) j x, hGm_dk j j x]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hGm_div x]
        dsimp only [g']; ring
    -- Lp error estimates on halfSpace3
    obtain ⟨_, hK1, hK2⟩ := hKbd hR
    have htail_g : lpNorm (fun x ↦ ∑ j : Fin 3, (partialDerivReal j (radCut R) x : ℂ) * Gm j x)
        (pQ3hd q) volume ≤ S_tail * (1 / R) := by
      have hmj (j : Fin 3) := memLp_bdd_mul_hd (hGm_m j)
        (hχ_cc.partialDerivReal j).2.1.continuous.aestronglyMeasurable (by positivity) (hK1 j)
      have hsum_le : lpNorm (fun x ↦ ∑ j : Fin 3, (partialDerivReal j (radCut R) x : ℂ) * Gm j x)
          (pQ3hd q) volume ≤ ∑ j : Fin 3, (K / R) * lpNorm (Gm j) (pQ3hd q) volume := by
        have h1 := lpNorm_sum_le (s := Finset.univ)
          (f := fun j x ↦ (partialDerivReal j (radCut R) x : ℂ) * Gm j x)
          (fun j _ ↦ (hmj j).1) hp1
        exact h1.trans (Finset.sum_le_sum fun j _ ↦ (hmj j).2)
      refine hsum_le.trans ?_
      rw [← Finset.mul_sum]
      have hle_S : ∑ j : Fin 3, lpNorm (Gm j) (pQ3hd q) volume ≤
          lpNorm gm (pQ3hd q) volume + ∑ j : Fin 3, (lpNorm (Gm j) (pQ3hd q) volume +
            ∑ k : Fin 3, lpNorm (dGm j k) (pQ3hd q) volume) := by
        have h1 : ∑ j : Fin 3, lpNorm (Gm j) (pQ3hd q) volume ≤
            ∑ j : Fin 3, (lpNorm (Gm j) (pQ3hd q) volume +
              ∑ k : Fin 3, lpNorm (dGm j k) (pQ3hd q) volume) :=
          Finset.sum_le_sum fun j _ ↦ le_add_of_nonneg_right
            (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        linarith [show (0 : ℝ) ≤ lpNorm gm (pQ3hd q) volume from ENNReal.toReal_nonneg]
      calc (K / R) * ∑ j : Fin 3, lpNorm (Gm j) (pQ3hd q) volume
          = (K * ∑ j : Fin 3, lpNorm (Gm j) (pQ3hd q) volume) * (1 / R) := by ring
        _ ≤ S_tail * (1 / R) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_S hK0) (by positivity)
    have herr_g : lpNorm (fun x ↦ g' x - g x) (pQ3hd q) μHs3hd < ε := by
      have hae : (fun x ↦ g' x - g x) =ᵐ[μHs3hd] fun x ↦ g' x - ge x :=
        (ae_restrict_mem measurableSet_halfSpace3).mono fun x hx ↦ by
          simp [ge, evenExtHs_of_pos g ((mem_halfSpace3_iff x).mp hx)]
      rw [lpNorm_congr_ae_hd hae]
      have hsplit : (fun x ↦ g' x - ge x) = fun x ↦
          ((radCut R x : ℂ) * gm x - gm x) +
          (∑ j : Fin 3, (partialDerivReal j (radCut R) x : ℂ) * Gm j x) + (gm x - ge x) := by
        ext x; dsimp only [g']; ring
      have hm1 : MemLp (fun x ↦ (radCut R x : ℂ) * gm x - gm x) (pQ3hd q) volume :=
        ((memLp_bdd_mul_hd hgm_m hχ_cd.continuous.aestronglyMeasurable zero_le_one
          (hKbd hR).1).1).sub hgm_m
      have hm2 : MemLp (fun x ↦ ∑ j : Fin 3, (partialDerivReal j (radCut R) x : ℂ) * Gm j x)
          (pQ3hd q) volume :=
        memLp_finsetSum Finset.univ fun j _ ↦
          (memLp_bdd_mul_hd (hGm_m j) (hχ_cc.partialDerivReal j).2.1.continuous.aestronglyMeasurable
            (by positivity) (hK1 j)).1
      have hm3 : MemLp (fun x ↦ gm x - ge x) (pQ3hd q) volume := hgm_m.sub hge_m
      have htot : MemLp (fun x ↦ g' x - ge x) (pQ3hd q) volume := by
        rw [hsplit]; exact (hm1.add hm2).add hm3
      refine (lpNorm_restrict_le_univ_hd htot).trans_lt ?_
      rw [hsplit]
      have htri := (lpNorm_add_le_hd hq (hm1.add hm2) hm3).trans
        (add_le_add (lpNorm_add_le_hd hq hm1 hm2) le_rfl)
      dsimp only [Pi.add_apply] at htri
      have hS1 : S_tail * (1 / R) ≤ (3 * S_tail + 1) * (1 / R) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have herr_Dg_k (k : Fin 3) : lpNorm (fun x ↦ Dg' x k - Dg x k) (pQ3hd q) μHs3hd < ε / 3 := by
      have hae : (fun x ↦ Dg' x k - Dg x k) =ᵐ[μHs3hd] fun x ↦ Dg' x k - Dge x k :=
        (ae_restrict_mem measurableSet_halfSpace3).mono fun x hx ↦ by
          simp [Dge, reflectVecEvenOdd_of_pos Dg ((mem_halfSpace3_iff x).mp hx)]
      rw [lpNorm_congr_ae_hd hae]
      let rem (x : Euclid3) : ℂ := (partialDerivReal k (radCut R) x : ℂ) * gm x +
        ∑ j : Fin 3, ((partialDerivReal k (partialDerivReal j (radCut R)) x : ℂ) * Gm j x +
          (partialDerivReal j (radCut R) x : ℂ) * dGm j k x)
      have hrem_a := memLp_bdd_mul_hd hgm_m
        (hχ_cc.partialDerivReal k).2.1.continuous.aestronglyMeasurable (by positivity) (hK1 k)
      have hrem_b (j : Fin 3) := memLp_bdd_mul_hd (hGm_m j)
        ((hχ_cc.partialDerivReal j).partialDerivReal k).2.1.continuous.aestronglyMeasurable
        (by positivity) (hK2 j k)
      have hrem_c (j : Fin 3) := memLp_bdd_mul_hd (hdGm_m j k)
        (hχ_cc.partialDerivReal j).2.1.continuous.aestronglyMeasurable (by positivity) (hK1 j)
      have hrem_m : MemLp rem (pQ3hd q) volume :=
        hrem_a.1.add (memLp_finsetSum Finset.univ fun j _ ↦ (hrem_b j).1.add (hrem_c j).1)
      have hrem_bd : lpNorm rem (pQ3hd q) volume ≤ S_tail * (1 / R) := by
        have hsum_le : lpNorm (fun x ↦ ∑ j : Fin 3,
              ((partialDerivReal k (partialDerivReal j (radCut R)) x : ℂ) * Gm j x +
                (partialDerivReal j (radCut R) x : ℂ) * dGm j k x)) (pQ3hd q) volume ≤
            ∑ j : Fin 3, ((K / R ^ 2) * lpNorm (Gm j) (pQ3hd q) volume +
              (K / R) * lpNorm (dGm j k) (pQ3hd q) volume) := by
          have h1 := lpNorm_sum_le (s := Finset.univ)
            (f := fun j x ↦ (partialDerivReal k (partialDerivReal j (radCut R)) x : ℂ) * Gm j x +
              (partialDerivReal j (radCut R) x : ℂ) * dGm j k x)
            (fun j _ ↦ (hrem_b j).1.add (hrem_c j).1) hp1
          refine h1.trans (Finset.sum_le_sum fun j _ ↦
            (lpNorm_add_le_hd hq (hrem_b j).1 (hrem_c j).1).trans
              (add_le_add (hrem_b j).2 (hrem_c j).2))
        have hle_tot := (lpNorm_add_le_hd hq hrem_a.1
          (memLp_finsetSum Finset.univ fun j _ ↦ (hrem_b j).1.add (hrem_c j).1)).trans
          (add_le_add hrem_a.2 hsum_le)
        refine hle_tot.trans ?_
        have hterm (j : Fin 3) : (K / R ^ 2) * lpNorm (Gm j) (pQ3hd q) volume +
            (K / R) * lpNorm (dGm j k) (pQ3hd q) volume ≤
            (K / R) * (lpNorm (Gm j) (pQ3hd q) volume +
              ∑ l : Fin 3, lpNorm (dGm j l) (pQ3hd q) volume) := by
          have h1 : K / R ^ 2 ≤ K / R :=
            calc K / R ^ 2 = K * (1 / R ^ 2) := by ring
              _ ≤ K * (1 / R) := mul_le_mul_of_nonneg_left hRinv_sq hK0
              _ = K / R := by ring
          have h2 : lpNorm (dGm j k) (pQ3hd q) volume ≤
              ∑ l : Fin 3, lpNorm (dGm j l) (pQ3hd q) volume :=
            Finset.single_le_sum (f := fun l ↦ lpNorm (dGm j l) (pQ3hd q) volume)
              (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ k)
          have h3 : (K / R ^ 2) * lpNorm (Gm j) (pQ3hd q) volume ≤
              (K / R) * lpNorm (Gm j) (pQ3hd q) volume :=
            mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg
          have h4 : (K / R) * lpNorm (dGm j k) (pQ3hd q) volume ≤
              (K / R) * ∑ l : Fin 3, lpNorm (dGm j l) (pQ3hd q) volume :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith
        calc (K / R) * lpNorm gm (pQ3hd q) volume +
              ∑ j : Fin 3, ((K / R ^ 2) * lpNorm (Gm j) (pQ3hd q) volume +
                (K / R) * lpNorm (dGm j k) (pQ3hd q) volume)
            ≤ (K / R) * lpNorm gm (pQ3hd q) volume +
              ∑ j : Fin 3, (K / R) * (lpNorm (Gm j) (pQ3hd q) volume +
                ∑ l : Fin 3, lpNorm (dGm j l) (pQ3hd q) volume) :=
              add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ hterm j)
          _ = S_tail * (1 / R) := by rw [← Finset.mul_sum]; dsimp only [S_tail]; ring
      have hsplit : (fun x ↦ Dg' x k - Dge x k) = fun x ↦
          ((radCut R x : ℂ) * Dgm k x - Dgm k x) + rem x + (Dgm k x - Dge x k) := by
        ext x; dsimp only [Dg', WithLp.ofLp_toLp, rem]; ring
      have hm1 : MemLp (fun x ↦ (radCut R x : ℂ) * Dgm k x - Dgm k x) (pQ3hd q) volume :=
        ((memLp_bdd_mul_hd (hDgm_m k) hχ_cd.continuous.aestronglyMeasurable zero_le_one
          (hKbd hR).1).1).sub (hDgm_m k)
      have hm3 : MemLp (fun x ↦ Dgm k x - Dge x k) (pQ3hd q) volume :=
        (hDgm_m k).sub ((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hDge_m)
      have htot : MemLp (fun x ↦ Dg' x k - Dge x k) (pQ3hd q) volume := by
        rw [hsplit]; exact (hm1.add hrem_m).add hm3
      refine (lpNorm_restrict_le_univ_hd htot).trans_lt ?_
      rw [hsplit]
      have htri := (lpNorm_add_le_hd hq (hm1.add hrem_m) hm3).trans
        (add_le_add (lpNorm_add_le_hd hq hm1 hrem_m) le_rfl)
      dsimp only [Pi.add_apply] at htri
      have hS1 : S_tail * (1 / R) ≤ (3 * S_tail + 1) * (1 / R) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h1 := hRDg k
      have h2 := hm_Dg k
      linarith
    have herr_Dg : lpNorm (fun x ↦ Dg' x - Dg x) (pQ3hd q) μHs3hd < ε := by
      have heq : (fun x ↦ Dg' x - Dg x) = fun x ↦ WithLp.toLp 2 fun k ↦ Dg' x k - Dg x k := by
        ext x k; simp
      rw [heq]
      have hle := lpNorm_toLp_le_sum_hd hq (μ := μHs3hd) fun k ↦
        (((hDg'_cd k).continuous.memLp_of_hasCompactSupport (hDg'_cs k)).restrict halfSpace3).sub
          ((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hDg)
      have hsum : ∑ k : Fin 3, lpNorm (fun x ↦ Dg' x k - Dg x k) (pQ3hd q) μHs3hd <
          ∑ _k : Fin 3, ε / 3 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ herr_Dg_k k
      refine hle.trans_lt (hsum.trans_eq (by simp; ring))
    have herr_G_j (j : Fin 3) : lpNorm (fun x ↦ G' x j - G x j) (pQ3hd q) μHs3hd < ε / 3 := by
      have hae : (fun x ↦ G' x j - G x j) =ᵐ[μHs3hd] fun x ↦ G' x j - Ge x j :=
        (ae_restrict_mem measurableSet_halfSpace3).mono fun x hx ↦ by
          simp [Ge, reflectVecEvenOdd_of_pos G ((mem_halfSpace3_iff x).mp hx)]
      rw [lpNorm_congr_ae_hd hae]
      have hsplit : (fun x ↦ G' x j - Ge x j) = fun x ↦
          ((radCut R x : ℂ) * Gm j x - Gm j x) + (Gm j x - Ge x j) := by
        ext x; dsimp only [G', WithLp.ofLp_toLp]; ring
      have hm1 : MemLp (fun x ↦ (radCut R x : ℂ) * Gm j x - Gm j x) (pQ3hd q) volume :=
        ((memLp_bdd_mul_hd (hGm_m j) hχ_cd.continuous.aestronglyMeasurable zero_le_one
          (hKbd hR).1).1).sub (hGm_m j)
      have hm2 : MemLp (fun x ↦ Gm j x - Ge x j) (pQ3hd q) volume :=
        (hGm_m j).sub ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hGe_m)
      have htot : MemLp (fun x ↦ G' x j - Ge x j) (pQ3hd q) volume := by
        rw [hsplit]; exact hm1.add hm2
      refine (lpNorm_restrict_le_univ_hd htot).trans_lt ?_
      rw [hsplit]
      have htri := lpNorm_add_le_hd hq hm1 hm2
      have h1 := hRG j
      have h2 := hm_G j
      linarith
    have herr_G : lpNorm (fun x ↦ G' x - G x) (pQ3hd q) μHs3hd < ε := by
      have heq : (fun x ↦ G' x - G x) = fun x ↦ WithLp.toLp 2 fun j ↦ G' x j - G x j := by
        ext x j; simp
      rw [heq]
      have hle := lpNorm_toLp_le_sum_hd hq (μ := μHs3hd) fun j ↦
        (((hG'_cd j).continuous.memLp_of_hasCompactSupport (hG'_cs j)).restrict halfSpace3).sub
          ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hG)
      have hsum : ∑ j : Fin 3, lpNorm (fun x ↦ G' x j - G x j) (pQ3hd q) μHs3hd <
          ∑ _j : Fin 3, ε / 3 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ herr_G_j j
      refine hle.trans_lt (hsum.trans_eq (by simp; ring))
    exact ⟨g', Dg', G',
      ⟨(hg'_cd.continuous.memLp_of_hasCompactSupport hg'_cs).restrict halfSpace3,
        (hg'_cd.continuous.memLp_of_hasCompactSupport hg'_cs).restrict halfSpace3⟩,
      ⟨hmem_vec_cc hDg'_cd hDg'_cs q, hmem_vec_cc hDg'_cd hDg'_cs 2⟩,
      ⟨hmem_vec_cc hG'_cd hG'_cs q, hmem_vec_cc hG'_cd hG'_cs 2⟩,
      hgrad', hdiv', herr_g, herr_Dg, herr_G⟩
  choose gseq Dgseq Gseq hgm hDgm hGm hgrad_s hdiv_s heg heDg heG using
    fun n : ℕ ↦ hex_eps (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨gseq, Dgseq, Gseq, hgm, hDgm, hGm, hgrad_s, hdiv_s, ?_, ?_, ?_⟩
  · exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ (heg n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ (heDg n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ (heG n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat

end DivPotentialDensity

end

end TauCeti.PDE
