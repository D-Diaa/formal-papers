/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.ParabolicSPDE.LatticeTightness
public import TauCeti.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Path-Space Prokhorov Weak Limit and Sample-Path Properties

This module passes the tight family of piecewise-linear lattice path-slice laws constructed in
`LatticeTightness` to a subsequential weak limit probability measure `P` on the countable product
path space `PathSpace d := ∀ p : TestFnCode d × ℕ, C(Set.Icc (0 : ℝ) ((p.2 : ℝ) + 1), ℝ)` and
establishes all sample-path and moment properties needed for the martingale problem and
Riesz–Markov–Kakutani measure reconstruction:

1. Product path space `PathSpace d`, lattice embedding `chainToPath`, evaluation map `evalTest`,
   and the weak-limit predicate `IsChainWeakLimit`.
2. General weak-limit transfer lemmas: Fatou lower semicontinuity for nonnegative continuous
   functionals (`integral_le_of_weak_tendsto_nonneg`), uniform-`L²` convergence of integrals
   (`tendsto_integral_of_weak_tendsto_of_sq_bound`), and almost-sure vanishing / positivity
   inheritance (`ae_eq_zero_of_tendsto_min_one_abs`).
3. Product tightness (`isTightMeasureSet_chainToPath`) via Tychonoff's theorem and existence of a
   subsequential weak limit probability measure (`exists_pathSpace_weak_limit`) via Prokhorov's
   theorem (`TauCeti.finite_measure_subseq_limit`).
4. Uniform `L⁴` bounds, almost-sure horizon consistency and trajectory continuity on `ℝ≥0`,
   countable almost-sure algebraic/positivity/domination laws, initial-condition identification at
   `t = 0`, and limit compact containment (both in `L¹` and almost surely via Borel–Cantelli).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Topology Filter Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Path Space, Lattice Embedding, and Weak-Limit Predicate -/

section PathSpaceDefs

/-- Countable product of continuous trajectory spaces `C([0, T + 1], ℝ)` indexed by countable test
function codes `c : TestFnCode d` and integer horizons `T : ℕ`. -/
abbrev PathSpace (d : ℕ) : Type :=
  ∀ p : TestFnCode d × ℕ, C(Set.Icc (0 : ℝ) ((p.2 : ℝ) + 1), ℝ)

instance instNontrivialPathSpace (d : ℕ) : Nontrivial (PathSpace d) := by
  refine ⟨⟨fun _ ↦ ContinuousMap.const _ (0 : ℝ), fun _ ↦ ContinuousMap.const _ (1 : ℝ), ?_⟩⟩
  intro h
  have h0 := congrArg (fun ω : PathSpace d ↦ ω (.constOne, 0) ⟨0, le_rfl, by norm_num⟩) h
  norm_num at h0

/-- Embedding of a discrete lattice path `ω : ChainΩ d n` into `PathSpace d` by restricting the
piecewise-linear trajectories `chainInterp` of every test code `c` to every horizon `[0, T + 1]`. -/
noncomputable def chainToPath (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (ω : ChainΩ d n) : PathSpace d :=
  fun p ↦ chainPathSlice d n μ C_g h (testFnEval p.1) p.2 ω

@[simp]
lemma chainToPath_apply (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (ω : ChainΩ d n)
    (p : TestFnCode d × ℕ) :
    chainToPath d n μ C_g h ω p = chainPathSlice d n μ C_g h (testFnEval p.1) p.2 ω := rfl

lemma measurable_chainToPath (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (chainToPath d n μ C_g h) :=
  measurable_pi_iff.mpr fun p ↦ measurable_chainPathSlice d n μ C_g h (testFnEval p.1) p.2

/-- Canonical coordinate evaluation of `ω : PathSpace d` at test function code `c` and time
`t : ℝ≥0`, reading from horizon `Nat.floor (t : ℝ)`. -/
noncomputable def evalTest {d : ℕ} (c : TestFnCode d) (t : ℝ≥0) (ω : PathSpace d) : ℝ :=
  ω (c, Nat.floor (t : ℝ)) ⟨(t : ℝ), t.2, (Nat.lt_floor_add_one (t : ℝ)).le⟩

@[simp]
lemma evalTest_chainToPath {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (c : TestFnCode d) (t : ℝ≥0) (ω : ChainΩ d n) :
    evalTest c t (chainToPath d n μ C_g h ω) =
      chainInterp d n μ C_g h (testFnEval c) (t : ℝ) ω := rfl

lemma continuous_evalTest {d : ℕ} (c : TestFnCode d) (t : ℝ≥0) :
    Continuous (evalTest c t) := by
  let pt : Set.Icc (0 : ℝ) ((Nat.floor (t : ℝ) : ℝ) + 1) :=
    ⟨(t : ℝ), t.2, (Nat.lt_floor_add_one (t : ℝ)).le⟩
  exact (continuous_eval_const pt).comp (continuous_apply (c, Nat.floor (t : ℝ)))

lemma measurable_evalTest {d : ℕ} (c : TestFnCode d) (t : ℝ≥0) :
    Measurable (evalTest c t) :=
  (continuous_evalTest c t).measurable

/-- Weak-limit relation stating that `P` is a probability measure on `PathSpace d` arising as the
weak limit of the pushforwards of `chainP d (φ k)` along `chainToPath` for a strictly increasing
subsequence `φ`. -/
def IsChainWeakLimit {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (PathSpace d)) (φ : ℕ → ℕ) : Prop :=
  IsProbabilityMeasure P ∧ StrictMono φ ∧
    ∀ g : BoundedContinuousFunction (PathSpace d) ℝ,
      Tendsto (fun k ↦ ∫ ω, g (chainToPath d (φ k) μ C_g h ω) ∂chainP d (φ k))
        atTop (𝓝 (∫ ω, g ω ∂P))

end PathSpaceDefs

/-! ### 2. Weak-Limit Integral Transfer and Almost-Sure Inheritance -/

section WeakLimitTransfer

private lemma bcf_integrable_of_prob {d : ℕ} {P : Measure (PathSpace d)}
    [IsProbabilityMeasure P] (g : BoundedContinuousFunction (PathSpace d) ℝ) :
    Integrable g P :=
  Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
    (ae_of_all _ fun ω ↦ g.norm_coe_le_norm ω)

/-- Lower semicontinuity (Fatou property) under `IsChainWeakLimit`: if `F ≥ 0` is continuous on
`PathSpace d` and its integrals along the approximating subsequence are uniformly bounded by `B`,
then `F` is `P`-integrable with `∫ F ∂P ≤ B`. -/
theorem integral_le_of_weak_tendsto_nonneg {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ)
    {F : PathSpace d → ℝ} (hF_cont : Continuous F) (hF_nn : ∀ ω, 0 ≤ F ω) {B : ℝ}
    (hB_int : ∀ k, Integrable (fun ω ↦ F (chainToPath d (φ k) μ C_g h ω)) (chainP d (φ k)))
    (hB_le : ∀ k, ∫ ω, F (chainToPath d (φ k) μ C_g h ω) ∂chainP d (φ k) ≤ B) :
    Integrable F P ∧ ∫ ω, F ω ∂P ≤ B := by
  have hB_nn : 0 ≤ B :=
    (integral_nonneg fun ω ↦ hF_nn (chainToPath d (φ 0) μ C_g h ω)).trans (hB_le 0)
  let g : ℕ → BoundedContinuousFunction (PathSpace d) ℝ := fun m ↦
    BoundedContinuousFunction.ofNormedAddCommGroup (fun ω ↦ min (m : ℝ) (F ω))
      (continuous_const.min hF_cont) (m : ℝ) fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg m) (hF_nn ω))]
        exact min_le_left _ _
  have hg_le : ∀ m : ℕ, ∫ ω, g m ω ∂P ≤ B := fun m ↦ by
    refine le_of_tendsto (hlim.2.2 (g m)) (Eventually.of_forall fun k ↦ ?_)
    have hg_int : Integrable (fun ω ↦ g m (chainToPath d (φ k) μ C_g h ω)) (chainP d (φ k)) :=
      Integrable.of_bound
        ((g m).continuous.measurable.comp
          (measurable_chainToPath d (φ k) μ C_g h)).aestronglyMeasurable
        (m : ℝ) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]
          change |min (m : ℝ) (F (chainToPath d (φ k) μ C_g h ω))| ≤ (m : ℝ)
          rw [abs_of_nonneg (le_min (Nat.cast_nonneg m) (hF_nn _))]
          exact min_le_left _ _)
    refine (integral_mono hg_int (hB_int k) fun ω ↦ ?_).trans (hB_le k)
    exact min_le_right _ _
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (F ω) ∂P ≤ ENNReal.ofReal B := by
    have hsup : (fun ω ↦ ENNReal.ofReal (F ω)) = fun ω ↦ ⨆ m : ℕ, ENNReal.ofReal (g m ω) := by
      ext ω
      refine le_antisymm ?_ (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _))
      obtain ⟨m, hm⟩ := exists_nat_ge (F ω)
      refine le_trans ?_ (le_iSup (fun k : ℕ ↦ ENNReal.ofReal (g k ω)) m)
      change ENNReal.ofReal (F ω) ≤ ENNReal.ofReal (min (m : ℝ) (F ω))
      rw [min_eq_right hm]
    have hmono : Monotone (fun m : ℕ ↦ fun ω ↦ ENNReal.ofReal (g m ω)) := fun m₁ m₂ hm ω ↦
      ENNReal.ofReal_le_ofReal (min_le_min_right (F ω) (Nat.cast_le.mpr hm))
    rw [hsup, lintegral_iSup (fun m ↦ (g m).continuous.measurable.ennreal_ofReal) hmono]
    refine iSup_le fun m ↦ ?_
    have hgnn : ∀ ω, 0 ≤ g m ω := fun ω ↦ le_min (Nat.cast_nonneg m) (hF_nn ω)
    have hg_intP : Integrable (g m) P := @bcf_integrable_of_prob d P hlim.1 (g m)
    have heq : ∫⁻ ω, ENNReal.ofReal (g m ω) ∂P = ENNReal.ofReal (∫ ω, g m ω ∂P) := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hgnn) hg_intP.aestronglyMeasurable,
        ENNReal.ofReal_toReal]
      exact (hg_intP.hasFiniteIntegral.trans_eq' (lintegral_congr fun ω ↦
        Real.eNorm_eq_ofReal (hgnn ω))).ne
    rw [heq]
    exact ENNReal.ofReal_le_ofReal (hg_le m)
  have hfin : HasFiniteIntegral F P := by
    rw [HasFiniteIntegral]
    calc ∫⁻ ω, ‖F ω‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (F ω) ∂P :=
          lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (hF_nn ω)
      _ ≤ ENNReal.ofReal B := hlint_le
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hF_int : Integrable F P := ⟨hF_cont.aestronglyMeasurable, hfin⟩
  refine ⟨hF_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF_nn) hF_cont.aestronglyMeasurable]
  calc (∫⁻ ω, ENNReal.ofReal (F ω) ∂P).toReal
      ≤ (ENNReal.ofReal B).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    _ = B := ENNReal.toReal_ofReal hB_nn

private lemma abs_sub_clamp_le_sq_div {L y : ℝ} (hL : 0 < L) :
    |y - max (-L) (min L y)| ≤ y ^ 2 / L := by
  by_cases h1 : L < y
  · have hcl : max (-L) (min L y) = L := by
      rw [min_eq_left h1.le, max_eq_right (by linarith)]
    rw [hcl, abs_of_pos (by linarith), le_div_iff₀ hL]
    nlinarith
  · by_cases h2 : y < -L
    · have hcl : max (-L) (min L y) = -L := by
        rw [min_eq_right (by linarith), max_eq_left h2.le]
      rw [hcl, abs_of_neg (by linarith), le_div_iff₀ hL]
      nlinarith
    · have hcl : max (-L) (min L y) = y := by
        rw [min_eq_right (not_lt.mp h1), max_eq_right (not_lt.mp h2)]
      rw [hcl, sub_self, abs_zero]
      positivity

private lemma integrable_of_integrable_sq_finite {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {f : α → ℝ}
    (hf_meas : AEStronglyMeasurable f ν) (hf2 : Integrable (fun x ↦ (f x) ^ 2) ν) :
    Integrable f ν := by
  refine ((integrable_const (1 : ℝ)).add hf2).mono' hf_meas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  change |f x| ≤ 1 + (f x) ^ 2
  have h1 : f x ≤ 1 + (f x) ^ 2 := by nlinarith [sq_nonneg (f x - 1 / 2)]
  have h2 : -(f x) ≤ 1 + (f x) ^ 2 := by nlinarith [sq_nonneg (f x + 1 / 2)]
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Uniform-`L²` weak-limit integral convergence: if `F : PathSpace d → ℝ` is continuous and has
uniformly bounded second moment `∫ (F ∘ chainToPath)^2 ≤ B` along the subsequence `φ`, then `F`
and `F^2` are `P`-integrable, `∫ F^2 ∂P ≤ B`, and `∫ F ∘ chainToPath → ∫ F ∂P`. -/
theorem tendsto_integral_of_weak_tendsto_of_sq_bound {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ)
    {F : PathSpace d → ℝ} (hF_cont : Continuous F) {B : ℝ}
    (hB_int : ∀ k, Integrable (fun ω ↦ (F (chainToPath d (φ k) μ C_g h ω)) ^ 2) (chainP d (φ k)))
    (hB_le : ∀ k, ∫ ω, (F (chainToPath d (φ k) μ C_g h ω)) ^ 2 ∂chainP d (φ k) ≤ B) :
    Integrable F P ∧ Integrable (fun ω ↦ (F ω) ^ 2) P ∧
      (∫ ω, (F ω) ^ 2 ∂P ≤ B) ∧
      Tendsto (fun k ↦ ∫ ω, F (chainToPath d (φ k) μ C_g h ω) ∂chainP d (φ k))
        atTop (𝓝 (∫ ω, F ω ∂P)) := by
  have hP_prob : IsProbabilityMeasure P := hlim.1
  have hB_nn : 0 ≤ B := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hB_le 0)
  obtain ⟨hF2_int, hF2_le⟩ := integral_le_of_weak_tendsto_nonneg hlim (hF_cont.pow 2)
    (fun _ ↦ sq_nonneg _) hB_int hB_le
  have hF_int : Integrable F P := integrable_of_integrable_sq_finite hF_cont.aestronglyMeasurable
    hF2_int
  refine ⟨hF_int, hF2_int, hF2_le, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set L : ℝ := max 1 (3 * B / ε + 1)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBL : B / L ≤ ε / 3 := by
    have hL_ge : 3 * B / ε < L := by linarith [le_max_right (1 : ℝ) (3 * B / ε + 1)]
    rw [div_le_iff₀ hL]
    have hmul := (div_lt_iff₀ hε).mp hL_ge
    linarith
  let gL : BoundedContinuousFunction (PathSpace d) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun ω ↦ max (-L) (min L (F ω)))
      (continuous_const.max (continuous_const.min hF_cont)) L fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hP_err : |∫ ω, F ω ∂P - ∫ ω, gL ω ∂P| ≤ ε / 3 := by
    have hgL_int : Integrable gL P := @bcf_integrable_of_prob d P hlim.1 gL
    rw [← integral_sub hF_int hgL_int]
    calc |∫ ω, (F ω - gL ω) ∂P|
        ≤ ∫ ω, |F ω - gL ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (F ω) ^ 2 / L ∂P :=
          integral_mono (hF_int.sub hgL_int).abs (hF2_int.div_const L)
            fun ω ↦ abs_sub_clamp_le_sq_div hL
      _ = (∫ ω, (F ω) ^ 2 ∂P) / L := integral_div L _
      _ ≤ B / L := div_le_div_of_nonneg_right hF2_le hL.le
      _ ≤ ε / 3 := hBL
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hlim.2.2 gL) (ε / 3) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hk_Fint : Integrable (fun ω ↦ F (chainToPath d (φ k) μ C_g h ω)) (chainP d (φ k)) :=
    integrable_of_integrable_sq_finite
      (hF_cont.measurable.comp (measurable_chainToPath d (φ k) μ C_g h)).aestronglyMeasurable
      (hB_int k)
  have hk_gint : Integrable (fun ω ↦ gL (chainToPath d (φ k) μ C_g h ω)) (chainP d (φ k)) :=
    Integrable.of_bound
      (gL.continuous.measurable.comp (measurable_chainToPath d (φ k) μ C_g h)).aestronglyMeasurable
      L (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  have hk_err : |∫ ω, F (chainToPath d (φ k) μ C_g h ω) ∂chainP d (φ k) -
      ∫ ω, gL (chainToPath d (φ k) μ C_g h ω) ∂chainP d (φ k)| ≤ ε / 3 := by
    rw [← integral_sub hk_Fint hk_gint]
    calc |∫ ω, (F (chainToPath d (φ k) μ C_g h ω) -
            gL (chainToPath d (φ k) μ C_g h ω)) ∂chainP d (φ k)|
        ≤ ∫ ω, |F (chainToPath d (φ k) μ C_g h ω) -
            gL (chainToPath d (φ k) μ C_g h ω)| ∂chainP d (φ k) := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (F (chainToPath d (φ k) μ C_g h ω)) ^ 2 / L ∂chainP d (φ k) :=
          integral_mono (hk_Fint.sub hk_gint).abs ((hB_int k).div_const L)
            fun ω ↦ abs_sub_clamp_le_sq_div hL
      _ = (∫ ω, (F (chainToPath d (φ k) μ C_g h ω)) ^ 2 ∂chainP d (φ k)) / L := integral_div L _
      _ ≤ B / L := div_le_div_of_nonneg_right (hB_le k) hL.le
      _ ≤ ε / 3 := hBL
  have hmid : |∫ ω, gL (chainToPath d (φ k) μ C_g h ω) ∂chainP d (φ k) - ∫ ω, gL ω ∂P| <
      ε / 3 := by
    simpa only [Real.dist_eq] using hK k hk
  rw [Real.dist_eq]
  have htri : ∫ ω, F (chainToPath d (φ k) μ C_g h ω) ∂chainP d (φ k) - ∫ ω, F ω ∂P =
      (∫ ω, F (chainToPath d (φ k) μ C_g h ω) ∂chainP d (φ k) -
        ∫ ω, gL (chainToPath d (φ k) μ C_g h ω) ∂chainP d (φ k)) +
      (∫ ω, gL (chainToPath d (φ k) μ C_g h ω) ∂chainP d (φ k) - ∫ ω, gL ω ∂P) -
      (∫ ω, F ω ∂P - ∫ ω, gL ω ∂P) := by ring
  rw [htri]
  have h1 := abs_sub
    ((∫ ω, F (chainToPath d (φ k) μ C_g h ω) ∂chainP d (φ k) -
      ∫ ω, gL (chainToPath d (φ k) μ C_g h ω) ∂chainP d (φ k)) +
     (∫ ω, gL (chainToPath d (φ k) μ C_g h ω) ∂chainP d (φ k) - ∫ ω, gL ω ∂P))
    (∫ ω, F ω ∂P - ∫ ω, gL ω ∂P)
  have h2 := abs_add_le
    (∫ ω, F (chainToPath d (φ k) μ C_g h ω) ∂chainP d (φ k) -
      ∫ ω, gL (chainToPath d (φ k) μ C_g h ω) ∂chainP d (φ k))
    (∫ ω, gL (chainToPath d (φ k) μ C_g h ω) ∂chainP d (φ k) - ∫ ω, gL ω ∂P)
  linarith

/-- If `F : PathSpace d → ℝ` is continuous and `∫ min 1 |F ∘ chainToPath| → 0`, then `F = 0`
almost surely under `P`. -/
theorem ae_eq_zero_of_tendsto_min_one_abs {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ)
    {F : PathSpace d → ℝ} (hF_cont : Continuous F)
    (htend : Tendsto (fun k ↦ ∫ ω, min (1 : ℝ) |F (chainToPath d (φ k) μ C_g h ω)| ∂chainP d (φ k))
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, F ω = 0 := by
  let g : BoundedContinuousFunction (PathSpace d) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun ω ↦ min (1 : ℝ) |F ω|)
      (continuous_const.min hF_cont.abs) 1 fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
        exact min_le_left _ _
  have hint_zero : ∫ ω, g ω ∂P = 0 := tendsto_nhds_unique (hlim.2.2 g) htend
  have hae : (fun ω ↦ g ω) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun ω ↦ le_min zero_le_one (abs_nonneg _))
      (@bcf_integrable_of_prob d P hlim.1 g)).mp hint_zero
  filter_upwards [hae] with ω hω
  change min (1 : ℝ) |F ω| = 0 at hω
  rcases min_cases (1 : ℝ) |F ω| with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · linarith
  · exact abs_eq_zero.mp (hmin.symm.trans hω)

/-- If a continuous functional `F : PathSpace d → ℝ` vanishes identically on every approximating
lattice path, then `F = 0` almost surely under `P`. -/
theorem ae_eq_zero_of_chainToPath {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ)
    {F : PathSpace d → ℝ} (hF_cont : Continuous F)
    (hzero : ∀ k ω, F (chainToPath d (φ k) μ C_g h ω) = 0) :
    ∀ᵐ ω ∂P, F ω = 0 :=
  ae_eq_zero_of_tendsto_min_one_abs hlim hF_cont (by
    simp only [hzero, abs_zero, min_eq_right zero_le_one, integral_zero]
    exact tendsto_const_nhds)

/-- If a continuous functional `F : PathSpace d → ℝ` is nonnegative on every approximating lattice
path, then `0 ≤ F` almost surely under `P`. -/
theorem ae_nonneg_of_chainToPath {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ)
    {F : PathSpace d → ℝ} (hF_cont : Continuous F)
    (hnn : ∀ k ω, 0 ≤ F (chainToPath d (φ k) μ C_g h ω)) :
    ∀ᵐ ω ∂P, 0 ≤ F ω := by
  have hae := ae_eq_zero_of_chainToPath hlim (continuous_const.max hF_cont.neg) fun k ω ↦ by
    exact max_eq_left (neg_nonpos.mpr (hnn k ω))
  filter_upwards [hae] with ω hω
  have hle : -F ω ≤ 0 := (le_max_right (0 : ℝ) (-F ω)).trans_eq hω
  linarith

end WeakLimitTransfer

/-! ### 3. Product Tightness and Prokhorov Subsequential Limit -/

section ProkhorovLimit

/-- Tightness of the sequence of full path-space laws `(chainP d n).map (chainToPath d n μ C_g h)`
on the countable product space `PathSpace d`. -/
theorem isTightMeasureSet_chainToPath {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦ (chainP d n).map (chainToPath d n μ C_g h)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεtop
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  · obtain ⟨δ, hδ_pos, hδ_sum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' (TestFnCode d × ℕ)
    have hcoord : ∀ p : TestFnCode d × ℕ,
        ∃ K : Set C(Set.Icc (0 : ℝ) ((p.2 : ℝ) + 1), ℝ), IsCompact K ∧
          ∀ n : ℕ, ((chainP d n).map (chainPathSlice d n μ C_g h (testFnEval p.1) p.2)) Kᶜ ≤
            δ p := fun p ↦ by
      obtain ⟨K, hKc, hKle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_chainPathSlice μ hsum htrunc p.1 p.2) (δ p) (hδ_pos p)
      exact ⟨K, hKc, fun n ↦ hKle _ ⟨n, rfl⟩⟩
    choose K hKc hKle using hcoord
    refine ⟨Set.univ.pi K, isCompact_univ_pi hKc, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hcompl : (Set.univ.pi K)ᶜ = ⋃ p : TestFnCode d × ℕ, Function.eval p ⁻¹' (K p)ᶜ := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_univ_pi, not_forall, Set.mem_iUnion,
        Set.mem_preimage]
    rw [hcompl]
    refine (measure_iUnion_le _).trans ?_
    refine le_trans ?_ hδ_sum.le
    refine tsum_le_tsum fun p ↦ ?_
    have hmeas_eval : Measurable (Function.eval p : PathSpace d → _) :=
      (continuous_apply p).measurable
    have hmeas_to : Measurable (chainToPath d n μ C_g h) := measurable_chainToPath d n μ C_g h
    have hmeas_c : MeasurableSet (K p)ᶜ := (hKc p).isClosed.measurableSet.compl
    rw [← Measure.map_apply hmeas_eval hmeas_c, Measure.map_map hmeas_eval hmeas_to]
    exact hKle p n

/-- Existence of a subsequential weak limit probability measure `P` on `PathSpace d` for the
approximating lattice branching chains. -/
theorem exists_pathSpace_weak_limit {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g) :
    ∃ (P : Measure (PathSpace d)) (φ : ℕ → ℕ), IsChainWeakLimit μ C_g h P φ := by
  let σ : ℕ → Measure (PathSpace d) := fun n ↦ (chainP d n).map (chainToPath d n μ C_g h)
  have hprob_σ : ∀ n, IsProbabilityMeasure (σ n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff (measurable_chainToPath d n μ C_g h).aemeasurable).mpr
      inferInstance
  have hmass : ∀ n, (σ n) Set.univ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := fun n ↦ by
    have := hprob_σ n; simp
  obtain ⟨P, φ, hP_fin, hφ_mono, _, hweak⟩ :=
    TauCeti.finite_measure_subseq_limit σ 1 hmass (isTightMeasureSet_chainToPath μ hsum htrunc)
  have hweak' : ∀ g : BoundedContinuousFunction (PathSpace d) ℝ,
      Tendsto (fun k ↦ ∫ ω, g (chainToPath d (φ k) μ C_g h ω) ∂chainP d (φ k))
        atTop (𝓝 (∫ ω, g ω ∂P)) := fun g ↦ by
    have hg := hweak g
    refine hg.congr fun k ↦ ?_
    exact integral_map (measurable_chainToPath d (φ k) μ C_g h).aemeasurable
      g.continuous.aestronglyMeasurable
  have hP_prob : IsProbabilityMeasure P := by
    have h1 := hweak' (BoundedContinuousFunction.const (PathSpace d) (1 : ℝ))
    simp only [BoundedContinuousFunction.const_apply] at h1
    have hleft : (fun k ↦ ∫ _ : ChainΩ d (φ k), (1 : ℝ) ∂chainP d (φ k)) = fun _ ↦ (1 : ℝ) := by
      ext k; simp
    have hright : ∫ _ : PathSpace d, (1 : ℝ) ∂P = (P Set.univ).toReal := by
      simp [Measure.real_def]
    rw [hleft, hright] at h1
    have htoReal : (P Set.univ).toReal = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
    refine ⟨?_⟩
    have hne : P Set.univ ≠ ⊤ := hP_fin.measure_univ_lt_top.ne
    rw [← ENNReal.ofReal_toReal hne, htoReal, ENNReal.ofReal_one]
  exact ⟨P, φ, hP_prob, hφ_mono, hweak'⟩

end ProkhorovLimit

/-! ### 4. Moments, Trajectory Continuity, Algebraic Laws, and Compact Containment -/

section LimitProperties

private lemma exists_rat_mem_Icc_close {B t ε : ℝ} (hB : 0 < B) (ht : t ∈ Set.Icc (0 : ℝ) B)
    (hε : 0 < ε) :
    ∃ q : ℚ, (q : ℝ) ∈ Set.Icc (0 : ℝ) B ∧ |(q : ℝ) - t| < ε := by
  have hlt : max 0 (t - ε) < min B (t + ε) := by
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨hB, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  refine ⟨q, ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩, ?_⟩
  rw [abs_lt]
  exact ⟨by linarith [le_max_right (0 : ℝ) (t - ε)], by linarith [min_le_right B (t + ε)]⟩

private lemma eq_on_Icc_of_eq_on_rat {B : ℝ} (hB : 0 < B) {f g : Set.Icc (0 : ℝ) B → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ q : ℚ, (hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) B) → f ⟨q, hq⟩ = g ⟨q, hq⟩) :
    ∀ t : Set.Icc (0 : ℝ) B, f t = g t := by
  let D : Set (Set.Icc (0 : ℝ) B) := {t | ∃ q : ℚ, (q : ℝ) = t.1}
  have hD : Dense D := by
    rw [Metric.dense_iff]
    intro t ε hε
    obtain ⟨q, hq_mem, hq_dist⟩ := exists_rat_mem_Icc_close hB t.2 hε
    refine ⟨⟨q, hq_mem⟩, ?_, ⟨q, rfl⟩⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact hq_dist
  have heq : Set.EqOn f g D := by
    rintro t ⟨q, hq⟩
    have hsub : t = ⟨(q : ℝ), hq.symm ▸ t.2⟩ := Subtype.ext hq.symm
    rw [hsub]
    exact hfg q (hq.symm ▸ t.2)
  exact fun t ↦ congrFun (hf.ext_on hD hg heq) t

/-- Nonnegative rational time grid `ℚ → ℝ≥0` obtained by clamping to `[0, ∞)`. -/
noncomputable def ratToNNReal (q : ℚ) : ℝ≥0 := Real.toNNReal (q : ℝ)

private lemma dense_range_ratToNNReal : Dense (Set.range ratToNNReal) := by
  rw [Metric.dense_iff]
  intro t ε hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + ε by linarith)
  have hq0 : 0 ≤ (q : ℝ) := le_trans t.2 hq1.le
  refine ⟨ratToNNReal q, ?_, ⟨q, rfl⟩⟩
  rw [Metric.mem_ball, NNReal.dist_eq, ratToNNReal, Real.coe_toNNReal _ hq0,
    abs_of_pos (by linarith)]
  linarith

private lemma nonneg_of_continuous_on_rat {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (hrat : ∀ q : ℚ, 0 ≤ f (ratToNNReal q)) : ∀ t : ℝ≥0, 0 ≤ f t := by
  have hclosed : IsClosed (f ⁻¹' Set.Ici (0 : ℝ)) := isClosed_Ici.preimage hf
  have hsub : Set.range ratToNNReal ⊆ f ⁻¹' Set.Ici (0 : ℝ) := by
    rintro _ ⟨q, rfl⟩; exact hrat q
  have huniv : f ⁻¹' Set.Ici (0 : ℝ) = Set.univ :=
    Set.eq_univ_of_subset (hclosed.closure_subset_iff.mpr hsub) dense_range_ratToNNReal.closure_eq
  intro t
  have : t ∈ f ⁻¹' Set.Ici (0 : ℝ) := by rw [huniv]; trivial
  exact this

private lemma eq_of_continuous_on_rat {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hrat : ∀ q : ℚ, f (ratToNNReal q) = g (ratToNNReal q)) : ∀ t : ℝ≥0, f t = g t :=
  fun t ↦ congrFun (hf.ext_on dense_range_ratToNNReal hg (by rintro _ ⟨q, rfl⟩; exact hrat q)) t

/-- Uniform `L⁴` moment bound for `evalTest c t` over `t ∈ [0, T + 1]` under `P`. -/
theorem exists_integral_evalTest_pow_four_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ) (c : TestFnCode d) (T : ℕ) :
    ∃ B ≥ 0, ∀ t : ℝ≥0, (t : ℝ) ≤ (T : ℝ) + 1 →
      Integrable (fun ω ↦ (evalTest c t ω) ^ 4) P ∧ ∫ ω, (evalTest c t ω) ^ 4 ∂P ≤ B := by
  obtain ⟨B, hB, hbound⟩ := exists_uniform_chainInterp_pow_four_bound μ hsum htrunc c T
  refine ⟨B, hB, fun t ht ↦ ?_⟩
  have hcont4 : Continuous (fun ω : PathSpace d ↦ (evalTest c t ω) ^ 4) :=
    (continuous_evalTest c t).pow 4
  refine integral_le_of_weak_tendsto_nonneg hlim hcont4
    (fun _ ↦ by positivity) (fun k ↦ ?_) (fun k ↦ ?_)
  · obtain ⟨Bi, _, hbi⟩ := exists_abs_chainInterp_le (d := d) (n := φ k) μ hsum (testFnEval c) t.1
    exact Integrable.of_bound
      ((measurable_chainInterp d (φ k) μ C_g h (testFnEval c) t.1).pow_const 4).aestronglyMeasurable
      (Bi ^ 4) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, evalTest_chainToPath, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbi ω) 4)
  · simpa only [evalTest_chainToPath] using hbound (φ k) ⟨(t : ℝ), t.2, ht⟩

/-- `L²` and `L¹` integrability of `evalTest c t` under `P`. -/
theorem integrable_evalTest_sq {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ) (c : TestFnCode d) (t : ℝ≥0) :
    Integrable (fun ω ↦ (evalTest c t ω) ^ 2) P := by
  have hP_prob : IsProbabilityMeasure P := hlim.1
  obtain ⟨B, _, hB⟩ := exists_integral_evalTest_pow_four_le hsum htrunc hlim c (Nat.floor (t : ℝ))
  have h4 := (hB t (Nat.lt_floor_add_one (t : ℝ)).le).1
  refine integrable_of_integrable_sq_finite
    ((continuous_evalTest c t).pow 2).aestronglyMeasurable ?_
  simpa only [show ∀ ω, ((evalTest c t ω) ^ 2) ^ 2 = (evalTest c t ω) ^ 4 by intro ω; ring] using h4

/-- `L¹` integrability of `evalTest c t` under `P`. -/
theorem integrable_evalTest {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ) (c : TestFnCode d) (t : ℝ≥0) :
    Integrable (evalTest c t) P := by
  have hP_prob : IsProbabilityMeasure P := hlim.1
  exact integrable_of_integrable_sq_finite (continuous_evalTest c t).aestronglyMeasurable
    (integrable_evalTest_sq hsum htrunc hlim c t)

/-- Almost-sure consistency across horizons: for `P`-a.e. `ω`, all slices `ω (c, T₁)` and
`ω (c, T₂)` agree on their common domain `[0, min T₁ T₂ + 1]`. -/
theorem ae_horizon_consistent {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ) :
    ∀ᵐ ω ∂P, ∀ (c : TestFnCode d) (T₁ T₂ : ℕ) (t : ℝ)
      (h1 : t ∈ Set.Icc (0 : ℝ) ((T₁ : ℝ) + 1)) (h2 : t ∈ Set.Icc (0 : ℝ) ((T₂ : ℝ) + 1)),
      ω (c, T₁) ⟨t, h1⟩ = ω (c, T₂) ⟨t, h2⟩ := by
  have hrat : ∀ᵐ ω ∂P, ∀ (c : TestFnCode d) (T₁ T₂ : ℕ) (q : ℚ)
      (h1 : (q : ℝ) ∈ Set.Icc (0 : ℝ) ((T₁ : ℝ) + 1))
      (h2 : (q : ℝ) ∈ Set.Icc (0 : ℝ) ((T₂ : ℝ) + 1)),
      ω (c, T₁) ⟨q, h1⟩ = ω (c, T₂) ⟨q, h2⟩ := by
    rw [ae_all_iff]; intro c
    rw [ae_all_iff]; intro T₁
    rw [ae_all_iff]; intro T₂
    rw [ae_all_iff]; intro q
    by_cases h1 : (q : ℝ) ∈ Set.Icc (0 : ℝ) ((T₁ : ℝ) + 1)
    · by_cases h2 : (q : ℝ) ∈ Set.Icc (0 : ℝ) ((T₂ : ℝ) + 1)
      · let pt1 : Set.Icc (0 : ℝ) ((T₁ : ℝ) + 1) := ⟨q, h1⟩
        let pt2 : Set.Icc (0 : ℝ) ((T₂ : ℝ) + 1) := ⟨q, h2⟩
        have hcont : Continuous (fun ω : PathSpace d ↦ ω (c, T₁) pt1 - ω (c, T₂) pt2) :=
          ((continuous_eval_const pt1).comp (continuous_apply (c, T₁))).sub
            ((continuous_eval_const pt2).comp (continuous_apply (c, T₂)))
        have hae := ae_eq_zero_of_chainToPath hlim hcont fun k ω ↦ by
          simp [chainToPath_apply, chainPathSlice_apply, pt1, pt2]
        filter_upwards [hae] with ω hω _ _
        linarith
      · exact ae_of_all _ fun _ _ h2' ↦ absurd h2' h2
    · exact ae_of_all _ fun _ h1' _ ↦ absurd h1' h1
  filter_upwards [hrat] with ω hω c T₁ T₂ t h1 h2
  set M : ℕ := min T₁ T₂
  have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hM1 : (M : ℝ) + 1 ≤ (T₁ : ℝ) + 1 := by
    gcongr; exact_mod_cast Nat.min_le_left T₁ T₂
  have hM2 : (M : ℝ) + 1 ≤ (T₂ : ℝ) + 1 := by
    gcongr; exact_mod_cast Nat.min_le_right T₁ T₂
  let f₁ : Set.Icc (0 : ℝ) ((M : ℝ) + 1) → ℝ := fun s ↦ ω (c, T₁) ⟨s.1, s.2.1, s.2.2.trans hM1⟩
  let f₂ : Set.Icc (0 : ℝ) ((M : ℝ) + 1) → ℝ := fun s ↦ ω (c, T₂) ⟨s.1, s.2.1, s.2.2.trans hM2⟩
  have hf₁ : Continuous f₁ :=
    (ω (c, T₁)).continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
  have hf₂ : Continuous f₂ :=
    (ω (c, T₂)).continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
  have htM : t ∈ Set.Icc (0 : ℝ) ((M : ℝ) + 1) := by
    refine ⟨h1.1, ?_⟩
    rcases le_total T₁ T₂ with hle | hle
    · rw [show M = T₁ from Nat.min_eq_left hle]; exact h1.2
    · rw [show M = T₂ from Nat.min_eq_right hle]; exact h2.2
  exact eq_on_Icc_of_eq_on_rat hM_pos hf₁ hf₂
    (fun q hq ↦ hω c T₁ T₂ q ⟨hq.1, hq.2.trans hM1⟩ ⟨hq.1, hq.2.trans hM2⟩) ⟨t, htM⟩

/-- Almost-sure identity `evalTest c t ω = ω (c, T) ⟨t, ...⟩` for all `t ≤ T + 1`. -/
theorem ae_evalTest_eq_slice {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ) :
    ∀ᵐ ω ∂P, ∀ (c : TestFnCode d) (T : ℕ) (t : ℝ≥0) (ht : (t : ℝ) ≤ (T : ℝ) + 1),
      evalTest c t ω = ω (c, T) ⟨(t : ℝ), t.2, ht⟩ := by
  filter_upwards [ae_horizon_consistent hlim] with ω hω c T t ht
  exact hω c (Nat.floor (t : ℝ)) T (t : ℝ) ⟨t.2, (Nat.lt_floor_add_one (t : ℝ)).le⟩ ⟨t.2, ht⟩

/-- Almost-sure sample-path continuity of `t ↦ evalTest c t ω` simultaneously for all
`c : TestFnCode d`. -/
theorem ae_continuous_evalTest {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ) :
    ∀ᵐ ω ∂P, ∀ c : TestFnCode d, Continuous (fun t : ℝ≥0 ↦ evalTest c t ω) := by
  filter_upwards [ae_evalTest_eq_slice hlim] with ω hω c
  rw [continuous_iff_continuousAt]
  intro t₀
  set T : ℕ := Nat.floor (t₀ : ℝ) + 1
  have ht₀_lt : (t₀ : ℝ) < (T : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (t₀ : ℝ)
    push_cast [T]; linarith
  let g : ℝ≥0 → ℝ := fun t ↦
    ω (c, T) ⟨min (t : ℝ) ((T : ℝ) + 1), le_min t.2 (by positivity), min_le_right _ _⟩
  have hg_cont : Continuous g :=
    (ω (c, T)).continuous.comp
      (Continuous.subtype_mk (NNReal.continuous_coe.min continuous_const) _)
  refine hg_cont.continuousAt.congr ?_
  have hmem : {t : ℝ≥0 | (t : ℝ) < (T : ℝ) + 1} ∈ 𝓝 t₀ :=
    (isOpen_lt NNReal.continuous_coe continuous_const).mem_nhds ht₀_lt
  filter_upwards [hmem] with t ht
  have hle : (t : ℝ) ≤ (T : ℝ) + 1 := le_of_lt ht
  rw [hω c T t hle]
  dsimp only [g]
  congr 1
  exact Subtype.ext (min_eq_left hle)

/-- Almost-sure simultaneous nonnegativity of `evalTest c t ω` for all nonnegative test codes `c`
and all `t : ℝ≥0`. -/
theorem ae_evalTest_nonneg {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ) :
    ∀ᵐ ω ∂P, ∀ (c : TestFnCode d), (∀ x, 0 ≤ testFnEval c x) → ∀ t : ℝ≥0, 0 ≤ evalTest c t ω := by
  have hrat : ∀ᵐ ω ∂P, ∀ (c : TestFnCode d), (∀ x, 0 ≤ testFnEval c x) →
      ∀ q : ℚ, 0 ≤ evalTest c (ratToNNReal q) ω := by
    rw [ae_all_iff]; intro c
    by_cases hc : ∀ x, 0 ≤ testFnEval c x
    · refine (ae_all_iff.mpr fun q : ℚ ↦
        ae_nonneg_of_chainToPath hlim (continuous_evalTest c (ratToNNReal q)) fun k ω ↦ by
          rw [evalTest_chainToPath]
          exact chainInterp_nonneg hsum hc _ ω).mono fun ω hω _ q ↦ hω q
    · exact ae_of_all _ fun _ hc' ↦ absurd hc' hc
  filter_upwards [ae_continuous_evalTest hlim, hrat] with ω hcont hω c hc
  exact nonneg_of_continuous_on_rat (hcont c) (hω c hc)

/-- Almost-sure simultaneous monotonicity of `evalTest` in the test code for all `t : ℝ≥0`. -/
theorem ae_evalTest_mono {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ) :
    ∀ᵐ ω ∂P, ∀ (c₁ c₂ : TestFnCode d), (∀ x, testFnEval c₁ x ≤ testFnEval c₂ x) →
      ∀ t : ℝ≥0, evalTest c₁ t ω ≤ evalTest c₂ t ω := by
  have hrat : ∀ᵐ ω ∂P, ∀ (c₁ c₂ : TestFnCode d), (∀ x, testFnEval c₁ x ≤ testFnEval c₂ x) →
      ∀ q : ℚ, 0 ≤ evalTest c₂ (ratToNNReal q) ω - evalTest c₁ (ratToNNReal q) ω := by
    rw [ae_all_iff]; intro c₁
    rw [ae_all_iff]; intro c₂
    by_cases hle : ∀ x, testFnEval c₁ x ≤ testFnEval c₂ x
    · refine (ae_all_iff.mpr fun q : ℚ ↦
        ae_nonneg_of_chainToPath hlim
          ((continuous_evalTest c₂ (ratToNNReal q)).sub (continuous_evalTest c₁ (ratToNNReal q)))
          fun k ω ↦ by
            simp only [Pi.sub_apply, evalTest_chainToPath, sub_nonneg]
            exact chainInterp_mono hsum hle _ ω).mono fun ω hω _ q ↦ hω q
    · exact ae_of_all _ fun _ hle' ↦ absurd hle' hle
  filter_upwards [ae_continuous_evalTest hlim, hrat] with ω hcont hω c₁ c₂ hle t
  have hsub : 0 ≤ evalTest c₂ t ω - evalTest c₁ t ω :=
    nonneg_of_continuous_on_rat ((hcont c₂).sub (hcont c₁)) (hω c₁ c₂ hle) t
  linarith

/-- Almost-sure simultaneous additivity of `evalTest` on concatenated Gaussian combinations. -/
theorem ae_evalTest_gauss_append {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ) :
    ∀ᵐ ω ∂P, ∀ (l₁ l₂ : List (GaussianAtom d)) (t : ℝ≥0),
      evalTest (.gauss (l₁ ++ l₂)) t ω = evalTest (.gauss l₁) t ω + evalTest (.gauss l₂) t ω := by
  have hrat : ∀ᵐ ω ∂P, ∀ (l₁ l₂ : List (GaussianAtom d)) (q : ℚ),
      evalTest (.gauss (l₁ ++ l₂)) (ratToNNReal q) ω =
        evalTest (.gauss l₁) (ratToNNReal q) ω + evalTest (.gauss l₂) (ratToNNReal q) ω := by
    rw [ae_all_iff]; intro l₁
    rw [ae_all_iff]; intro l₂
    rw [ae_all_iff]; intro q
    have hcont : Continuous (fun ω : PathSpace d ↦
        evalTest (.gauss (l₁ ++ l₂)) (ratToNNReal q) ω -
          (evalTest (.gauss l₁) (ratToNNReal q) ω + evalTest (.gauss l₂) (ratToNNReal q) ω)) :=
      (continuous_evalTest _ _).sub ((continuous_evalTest _ _).add (continuous_evalTest _ _))
    have hae := ae_eq_zero_of_chainToPath hlim hcont fun k ω ↦ by
      simp only [evalTest_chainToPath]
      have hfn : testFnEval (.gauss (l₁ ++ l₂)) =
          fun x ↦ testFnEval (.gauss l₁) x + testFnEval (.gauss l₂) x := by
        ext x; simp [testFnEval_gauss, gaussianCombEval_append]
      rw [hfn, chainInterp_add, sub_self]
    filter_upwards [hae] with ω hω; linarith
  filter_upwards [ae_continuous_evalTest hlim, hrat] with ω hcont hω l₁ l₂
  exact eq_of_continuous_on_rat (hcont (.gauss (l₁ ++ l₂)))
    ((hcont (.gauss l₁)).add (hcont (.gauss l₂))) (hω l₁ l₂)

/-- Almost-sure simultaneous rational homogeneity of `evalTest` on scaled Gaussian combinations. -/
theorem ae_evalTest_gauss_scale {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ) :
    ∀ᵐ ω ∂P, ∀ (q : ℚ) (l : List (GaussianAtom d)) (t : ℝ≥0),
      evalTest (.gauss (scaleGaussianComb q l)) t ω = (q : ℝ) * evalTest (.gauss l) t ω := by
  have hrat : ∀ᵐ ω ∂P, ∀ (q : ℚ) (l : List (GaussianAtom d)) (r : ℚ),
      evalTest (.gauss (scaleGaussianComb q l)) (ratToNNReal r) ω =
        (q : ℝ) * evalTest (.gauss l) (ratToNNReal r) ω := by
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro l
    rw [ae_all_iff]; intro r
    have hcont : Continuous (fun ω : PathSpace d ↦
        evalTest (.gauss (scaleGaussianComb q l)) (ratToNNReal r) ω -
          (q : ℝ) * evalTest (.gauss l) (ratToNNReal r) ω) :=
      (continuous_evalTest _ _).sub (continuous_const.mul (continuous_evalTest _ _))
    have hae := ae_eq_zero_of_chainToPath hlim hcont fun k ω ↦ by
      simp only [evalTest_chainToPath]
      have hfn : testFnEval (.gauss (scaleGaussianComb q l)) =
          fun x ↦ (q : ℝ) * testFnEval (.gauss l) x := by
        ext x; simp [testFnEval_gauss, gaussianCombEval_scale]
      rw [hfn, chainInterp_smul, sub_self]
    filter_upwards [hae] with ω hω; linarith
  filter_upwards [ae_continuous_evalTest hlim, hrat] with ω hcont hω q l
  exact eq_of_continuous_on_rat (hcont (.gauss (scaleGaussianComb q l)))
    (continuous_const.mul (hcont (.gauss l))) (hω q l)

/-- Almost-sure simultaneous domination bound: whenever `|testFnEval c₁ x| ≤ q * testFnEval c₂ x`
pointwise with `0 ≤ q : ℚ`, then `|evalTest c₁ t ω| ≤ q * evalTest c₂ t ω` for all `t : ℝ≥0`. -/
theorem ae_evalTest_abs_le_mul {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ) :
    ∀ᵐ ω ∂P, ∀ (c₁ c₂ : TestFnCode d) (q : ℚ),
      (∀ x, |testFnEval c₁ x| ≤ (q : ℝ) * testFnEval c₂ x) →
      ∀ t : ℝ≥0, |evalTest c₁ t ω| ≤ (q : ℝ) * evalTest c₂ t ω := by
  have hrat : ∀ᵐ ω ∂P, ∀ (c₁ c₂ : TestFnCode d) (q : ℚ),
      (∀ x, |testFnEval c₁ x| ≤ (q : ℝ) * testFnEval c₂ x) →
      ∀ r : ℚ, 0 ≤ (q : ℝ) * evalTest c₂ (ratToNNReal r) ω -
        |evalTest c₁ (ratToNNReal r) ω| := by
    rw [ae_all_iff]; intro c₁
    rw [ae_all_iff]; intro c₂
    rw [ae_all_iff]; intro q
    by_cases hdom : ∀ x, |testFnEval c₁ x| ≤ (q : ℝ) * testFnEval c₂ x
    · refine (ae_all_iff.mpr fun r : ℚ ↦ ?_).mono fun ω hω _ r ↦ hω r
      have hcont : Continuous (fun ω : PathSpace d ↦
          (q : ℝ) * evalTest c₂ (ratToNNReal r) ω - |evalTest c₁ (ratToNNReal r) ω|) :=
        (continuous_const.mul (continuous_evalTest _ _)).sub (continuous_evalTest _ _).abs
      exact ae_nonneg_of_chainToPath hlim hcont fun k ω ↦ by
        simp only [evalTest_chainToPath, sub_nonneg]
        have hup : chainInterp d (φ k) μ C_g h (testFnEval c₁) (ratToNNReal r : ℝ) ω ≤
            (q : ℝ) * chainInterp d (φ k) μ C_g h (testFnEval c₂) (ratToNNReal r : ℝ) ω := by
          rw [← chainInterp_smul]
          exact chainInterp_mono hsum (fun x ↦ (le_abs_self _).trans (hdom x)) _ ω
        have hlo : -((q : ℝ) * chainInterp d (φ k) μ C_g h (testFnEval c₂) (ratToNNReal r : ℝ) ω) ≤
            chainInterp d (φ k) μ C_g h (testFnEval c₁) (ratToNNReal r : ℝ) ω := by
          have hrew : -((q : ℝ) * chainInterp d (φ k) μ C_g h (testFnEval c₂)
              (ratToNNReal r : ℝ) ω) =
              (-(q : ℝ)) * chainInterp d (φ k) μ C_g h (testFnEval c₂) (ratToNNReal r : ℝ) ω := by
            ring
          rw [hrew, ← chainInterp_smul]
          exact chainInterp_mono hsum (fun x ↦ by
            have := (abs_le.mp (hdom x)).1; linarith) _ ω
        exact abs_le.mpr ⟨hlo, hup⟩
    · exact ae_of_all _ fun _ hdom' ↦ absurd hdom' hdom
  filter_upwards [ae_continuous_evalTest hlim, hrat] with ω hcont hω c₁ c₂ q hdom t
  have hsub : 0 ≤ (q : ℝ) * evalTest c₂ t ω - |evalTest c₁ t ω| :=
    nonneg_of_continuous_on_rat
      ((continuous_const.mul (hcont c₂)).sub (hcont c₁).abs) (hω c₁ c₂ q hdom) t
  linarith

/-- Almost-sure initial-value identification at `t = 0`: `evalTest c 0 ω = measurePairing ... μ`
for all `c : TestFnCode d`. -/
theorem ae_evalTest_zero {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ) :
    ∀ᵐ ω ∂P, ∀ c : TestFnCode d, evalTest c 0 ω = measurePairing (testFnEval c) μ := by
  rw [ae_all_iff]; intro c
  have hcont : Continuous
      (fun ω : PathSpace d ↦ evalTest c 0 ω - measurePairing (testFnEval c) μ) :=
    (continuous_evalTest c 0).sub continuous_const
  have htend_init : Tendsto (fun k ↦
      ∑ z : Lat d (φ k), initWeights d (φ k) μ z * testFnEval c (gridPt d (φ k) z))
      atTop (𝓝 (measurePairing (testFnEval c) μ)) := by
    have hc2 := isBoundedC2_testFnEval c
    exact (tendsto_sum_initWeights_mul μ hc2.1.continuous hc2.2.1).comp hlim.2.1.tendsto_atTop
  have htend_min : Tendsto (fun k ↦ ∫ ω,
      min (1 : ℝ) |evalTest c 0 (chainToPath d (φ k) μ C_g h ω) -
        measurePairing (testFnEval c) μ| ∂chainP d (φ k)) atTop (𝓝 0) := by
    have hconst : ∀ k, ∫ ω,
        min (1 : ℝ) |evalTest c 0 (chainToPath d (φ k) μ C_g h ω) -
          measurePairing (testFnEval c) μ| ∂chainP d (φ k) =
        min (1 : ℝ) |∑ z : Lat d (φ k),
          initWeights d (φ k) μ z * testFnEval c (gridPt d (φ k) z) -
          measurePairing (testFnEval c) μ| := fun k ↦ by
      have hval : ∀ ω : ChainΩ d (φ k),
          evalTest c 0 (chainToPath d (φ k) μ C_g h ω) =
            ∑ z : Lat d (φ k), initWeights d (φ k) μ z * testFnEval c (gridPt d (φ k) z) :=
        fun ω ↦ by
          rw [evalTest_chainToPath, NNReal.coe_zero, chainInterp_zero, chainPair_zero]
      simp_rw [hval]
      simp
    simp_rw [hconst]
    have hsub : Tendsto (fun k ↦
        |∑ z : Lat d (φ k), initWeights d (φ k) μ z * testFnEval c (gridPt d (φ k) z) -
          measurePairing (testFnEval c) μ|) atTop (𝓝 0) := by
      have h0 := (htend_init.sub (tendsto_const_nhds (x := measurePairing (testFnEval c) μ))).abs
      simpa only [sub_self, abs_zero] using h0
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).min hsub
    simpa only [min_eq_right zero_le_one] using h1
  have hae := ae_eq_zero_of_tendsto_min_one_abs hlim hcont htend_min
  filter_upwards [hae] with ω hω; linarith

private lemma integrable_norm_chainPathSlice_cutoff {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g) (R T : ℕ) :
    Integrable (fun ω : ChainΩ d n ↦ ‖chainPathSlice d n μ C_g h (testFnEval (.cutoff R)) T ω‖)
      (chainP d n) := by
  set N := (T + 1) * stepCount d n C_g + 1
  have hcut_nn : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ testFnEval (.cutoff R) x := fun x ↦ by
    rw [testFnEval_cutoff]; exact covRadialCutoff_nonneg _ x
  have hstep : ∀ m : ℕ, ∃ B ≥ 0, ∀ ω : ChainΩ d n,
      |partialSups (fun j ↦ chainPair d n μ C_g h (testFnEval (.cutoff R)) j ω) m| ≤ B := by
    intro m
    induction m with
    | zero =>
      obtain ⟨B0, hB0, hb0⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum
        (testFnEval (.cutoff R)) 0
      exact ⟨B0, hB0, fun ω ↦ by simpa using hb0 ω⟩
    | succ m ih =>
      obtain ⟨B1, hB1, hb1⟩ := ih
      obtain ⟨B2, hB2, hb2⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum
        (testFnEval (.cutoff R)) (m + 1)
      refine ⟨max B1 B2, le_trans hB1 (le_max_left _ _), fun ω ↦ ?_⟩
      rw [show m + 1 = Order.succ m from rfl, partialSups_succ]
      change |max
        (partialSups (fun j ↦ chainPair d n μ C_g h (testFnEval (.cutoff R)) j ω) m)
        (chainPair d n μ C_g h (testFnEval (.cutoff R)) (m + 1) ω)| ≤ max B1 B2
      rcases le_total
          (partialSups (fun j ↦ chainPair d n μ C_g h (testFnEval (.cutoff R)) j ω) m)
          (chainPair d n μ C_g h (testFnEval (.cutoff R)) (m + 1) ω) with hle | hle
      · rw [max_eq_right hle]; exact (hb2 ω).trans (le_max_right _ _)
      · rw [max_eq_left hle]; exact (hb1 ω).trans (le_max_left _ _)
  obtain ⟨B, _, hB⟩ := hstep N
  exact Integrable.of_bound
    (continuous_norm.measurable.comp
      (measurable_chainPathSlice d n μ C_g h (testFnEval (.cutoff R)) T)).aestronglyMeasurable
    B (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (norm_chainPathSlice_le_partialSups hsum hcut_nn T ω).trans
        ((le_abs_self _).trans (hB ω)))

/-- Limit `L¹` compact containment for the supremum norm of the radial cutoff trajectories
`ω (.cutoff R, T)`. -/
theorem compact_containment_limit {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ)
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀,
      Integrable (fun ω : PathSpace d ↦ ‖ω (.cutoff R, T)‖) P ∧
        ∫ ω, ‖ω (.cutoff R, T)‖ ∂P ≤ ε := by
  obtain ⟨R₀, hR₀⟩ := uniform_compact_containment μ hsum htrunc T hε
  refine ⟨R₀, fun R hR ↦ ?_⟩
  have hcont : Continuous (fun ω : PathSpace d ↦ ‖ω (TestFnCode.cutoff R, T)‖) :=
    continuous_norm.comp (continuous_apply (TestFnCode.cutoff R, T))
  exact integral_le_of_weak_tendsto_nonneg hlim hcont (fun _ ↦ norm_nonneg _)
    (fun k ↦ by
      simpa only [chainToPath_apply] using
        integrable_norm_chainPathSlice_cutoff (n := φ k) (μ := μ) hsum R T)
    (fun k ↦ by simpa only [chainToPath_apply] using hR₀ R hR (φ k))

/-- Almost-sure uniform compact containment on every finite horizon `[0, T + 1]`, obtained from
`compact_containment_limit` via Borel–Cantelli. -/
theorem ae_tendsto_norm_cutoff_zero {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ) :
    ∀ᵐ ω ∂P, ∀ (T : ℕ) {ε : ℝ}, 0 < ε →
      ∃ R : ℕ, ∀ t : ℝ≥0, (t : ℝ) ≤ (T : ℝ) + 1 → evalTest (.cutoff R) t ω ≤ ε := by
  have hP_prob : IsProbabilityMeasure P := hlim.1
  have hT : ∀ T : ℕ, ∀ᵐ ω ∂P, ∀ {ε : ℝ}, 0 < ε →
      ∃ R : ℕ, ‖ω (.cutoff R, T)‖ ≤ ε := fun T ↦ by
    have hex : ∀ m : ℕ, ∃ R : ℕ,
        Integrable (fun ω : PathSpace d ↦ ‖ω (.cutoff R, T)‖) P ∧
          ∫ ω, ‖ω (.cutoff R, T)‖ ∂P ≤ (1 / 4 : ℝ) ^ (m + 1) := fun m ↦ by
      obtain ⟨R₀, hR₀⟩ := compact_containment_limit hsum htrunc hlim T
        (show (0 : ℝ) < (1 / 4 : ℝ) ^ (m + 1) by positivity)
      exact ⟨R₀, hR₀ R₀ le_rfl⟩
    choose Rseq hRint hRle using hex
    let E : ℕ → Set (PathSpace d) := fun m ↦
      {ω : PathSpace d | (1 / 2 : ℝ) ^ (m + 1) ≤ ‖ω (.cutoff (Rseq m), T)‖}
    have hE_le : ∀ m : ℕ, P (E m) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := fun m ↦ by
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all P fun _ ↦ norm_nonneg _) (hRint m) ((1 / 2 : ℝ) ^ (m + 1))
      have hreal : P.real (E m) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
        have h1 : P.real (E m) ≤ ((1 / 4 : ℝ) ^ (m + 1)) / ((1 / 2 : ℝ) ^ (m + 1)) :=
          ((le_div_iff₀' hpos).mpr hmarkov).trans
            (div_le_div_of_nonneg_right (hRle m) hpos.le)
        refine h1.trans_eq ?_
        have hpow : (1 / 4 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1) := by
          rw [← mul_pow]; norm_num
        rw [hpow, mul_div_cancel_right₀ _ hpos.ne']
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (E m))]
      exact ENNReal.ofReal_le_ofReal hreal
    have hsum_ne_top : (∑' m : ℕ, P (E m)) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hE_le) ?_)
      have hgeom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) := by
        have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simpa only [pow_succ] using h.mul_right (1 / 2 : ℝ)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]
      exact ENNReal.ofReal_lt_top
    filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω ε hε
    rw [Filter.eventually_atTop] at hω
    obtain ⟨M₁, hM₁⟩ := hω
    have htend : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa only [pow_succ, zero_mul] using h.mul_const (1 / 2 : ℝ)
    obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    set m := max M₁ M₂
    have hnot : ¬ (1 / 2 : ℝ) ^ (m + 1) ≤ ‖ω (.cutoff (Rseq m), T)‖ := hM₁ m (le_max_left _ _)
    have hlt : (1 / 2 : ℝ) ^ (m + 1) < ε := by
      have hm := hM₂ m (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hm
      exact hm
    exact ⟨Rseq m, le_trans (le_of_not_ge hnot) hlt.le⟩
  have hTall : ∀ᵐ ω ∂P, ∀ T : ℕ, ∀ {ε : ℝ}, 0 < ε → ∃ R : ℕ, ‖ω (.cutoff R, T)‖ ≤ ε :=
    ae_all_iff.mpr hT
  filter_upwards [hTall, ae_evalTest_eq_slice hlim] with ω hω hslice T ε hε
  obtain ⟨R, hR⟩ := hω T hε
  refine ⟨R, fun t ht ↦ ?_⟩
  rw [hslice (.cutoff R) T t ht]
  have hnorm : |ω (.cutoff R, T) ⟨(t : ℝ), t.2, ht⟩| ≤ ‖ω (.cutoff R, T)‖ := by
    simpa only [Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (ω (.cutoff R, T)) ⟨(t : ℝ), t.2, ht⟩
  exact (le_abs_self _).trans (hnorm.trans hR)

end LimitProperties

end ProbabilityTheory
