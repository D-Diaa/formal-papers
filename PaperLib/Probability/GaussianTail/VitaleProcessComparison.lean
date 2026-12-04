module

public import PaperLib.Probability.GaussianTail.VitaleComparison
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

import PaperLib.Probability.GaussianTail.GaussianGuerra
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Vitale's Gaussian Process Comparison, Tail Bounds, and Sharpness

This module extends the finite-dimensional modified Gaussian comparison inequalities of
`PaperLib.Probability.GaussianTail.VitaleComparison` to almost-surely continuous Gaussian
processes on compact second-countable spaces, anchored increment processes, and a sharpness
witness, all proved from standard Lean axioms:

1. **Compact continuous Gaussian processes**:
   Dense-sequence finite exhaustion and dominated convergence yield truncated-supremum, monotone
   convex, positive-part excess, and Bochner/Lebesgue integrated upper-tail comparisons under
   combined increment and marginal variance dominance.
2. **Anchored increment comparison**:
   Centering at any anchor `s₀ : T` transforms increment variance dominance alone into both
   increment and marginal variance dominance for `t ↦ X_t - X_{s₀}`, giving truncated-supremum
   and monotone convex comparisons without assuming marginal variance dominance.
3. **Sharpness of the marginal variance hypothesis**:
   On `Unit`, comparing `N(0, 1)` against `N(0, 0) = δ₀` shows that increment variance dominance
   alone fails for unanchored truncated suprema.

## Main declarations

- `ProbabilityTheory.integral_max_iSup_add_le`: truncated-supremum comparison for compact
  continuous Gaussian processes.
- `ProbabilityTheory.integral_convex_iSup_add_le`: monotone convex comparison for compact
  continuous Gaussian processes.
- `ProbabilityTheory.integral_posPart_iSup_sub_le`: positive-part excess comparison.
- `ProbabilityTheory.integral_measureReal_iSup_gt_le`: Bochner integrated upper-tail comparison.
- `ProbabilityTheory.lintegral_measureReal_iSup_gt_le`: Lebesgue integrated upper-tail comparison.
- `ProbabilityTheory.integral_max_iSup_add_sub_le`: anchored increment comparison for truncated
  suprema under increment dominance alone.
- `ProbabilityTheory.integral_convex_iSup_add_sub_le`: anchored increment comparison for
  monotone convex functions under increment dominance alone.
- `ProbabilityTheory.exists_vitale_variance_condition_necessary`: necessity of marginal variance
  dominance in the unanchored inequality.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace ProbabilityTheory

/-! ### Continuous Gaussian Processes and Integrated Upper-Tail Comparison -/

section CompactProcesses

private lemma ciSup_eq_sup'_univ {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) :
    (⨆ i : ι, u i) = Finset.univ.sup' Finset.univ_nonempty u := by
  refine le_antisymm (ciSup_le fun i ↦ Finset.le_sup' u (Finset.mem_univ i)) ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
  exact hi₀ ▸ le_ciSup (Finite.bddAbove_range u) i₀

private lemma iSup_sub_const_of_bddAbove {T : Type*} [Nonempty T] {f : T → ℝ}
    (hf : BddAbove (Set.range f)) (r : ℝ) : (⨆ t : T, (f t - r)) = (⨆ t : T, f t) - r := by
  have hbr : BddAbove (Set.range fun t : T ↦ f t - r) :=
    let ⟨M, hM⟩ := hf; ⟨M - r, Set.forall_mem_range.mpr fun t ↦ sub_le_sub_right (hM ⟨t, rfl⟩) r⟩
  exact le_antisymm (ciSup_le fun t ↦ sub_le_sub_right (le_ciSup hf t) r)
    (sub_le_iff_le_add.mpr (ciSup_le fun t ↦ by linarith [le_ciSup hbr t]))

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s _ ih =>
    by_cases hse : s.Nonempty
    · simp only [Finset.sup'_insert hse]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hse fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at hse; subst hse
      simpa using hf a (Finset.mem_singleton_self a)

private lemma continuous_iSup_add {ι : Type*} [Finite ι] [Nonempty ι] (b : ι → ℝ) :
    Continuous (fun v : ι → ℝ ↦ ⨆ i : ι, (b i + v i)) := by
  have := Fintype.ofFinite ι; simp_rw [ciSup_eq_sup'_univ]
  exact continuous_finset_sup' Finset.univ_nonempty
    fun _ _ ↦ continuous_const.add (continuous_apply _)

private lemma integrable_posPart_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_int : Integrable Z P) (r : ℝ) :
    Integrable (fun ω ↦ max (Z ω - r) 0) P :=
  (hZ_int.norm.add (integrable_const |r|)).mono'
    ((hZ_int.aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)
    (.of_forall fun ω ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ (0 : ℝ))]
      exact max_le (by linarith [le_abs_self (Z ω), neg_abs_le r]) (by positivity))

private lemma hasGaussianLaw_eval_seq {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) {ι : Type*} [Finite ι] (f : ι → T) :
    HasGaussianLaw (fun ω (i : ι) ↦ X (f i) ω) P := by
  classical
  exact hasGaussianLaw_of_isGaussianProcess_fintype
    (hX.of_isGaussianProcess fun i ↦ ⟨{f i},
      ContinuousLinearMap.proj ⟨f i, Finset.mem_singleton_self _⟩, fun _ ↦ rfl⟩)

private lemma iSup_eq_iSup_denseRange {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [Nonempty T] {s : ℕ → T} (hs : DenseRange s) {f : T → ℝ} (hf : Continuous f) :
    (⨆ t : T, f t) = ⨆ n : ℕ, f (s n) := by
  have hbT := (isCompact_range hf).bddAbove
  have hbN := BddAbove.mono (Set.range_comp_subset_range s f) hbT
  refine le_antisymm (ciSup_le fun t ↦ isClosed_Iic.closure_subset_iff.mpr
    (Set.image_subset_iff.mpr fun x hx ↦ by obtain ⟨n, rfl⟩ := hx; exact le_ciSup hbN n)
    (image_closure_subset_closure_image hf (Set.mem_image_of_mem f (hs t))))
    (ciSup_le fun n ↦ le_ciSup hbT (s n))

private lemma tendsto_iSup_fin_succ {u : ℕ → ℝ} (hu : BddAbove (Set.range u)) :
    Tendsto (fun N : ℕ ↦ ⨆ k : Fin (N + 1), u k) atTop (𝓝 (⨆ n : ℕ, u n)) := by
  have hbN (N : ℕ) := Finite.bddAbove_range (fun k : Fin (N + 1) ↦ u k)
  have hmono : Monotone (fun N : ℕ ↦ ⨆ k : Fin (N + 1), u k) := fun _ _ hmn ↦
    ciSup_le fun k ↦ le_ciSup (hbN _) ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_succ hmn)⟩
  have hbdd : BddAbove (Set.range fun N : ℕ ↦ ⨆ k : Fin (N + 1), u k) :=
    ⟨⨆ n : ℕ, u n, Set.forall_mem_range.mpr fun _ ↦ ciSup_le fun k ↦ le_ciSup hu k⟩
  have hsup : (⨆ N : ℕ, ⨆ k : Fin (N + 1), u k) = ⨆ n : ℕ, u n :=
    le_antisymm (ciSup_le fun _ ↦ ciSup_le fun k ↦ le_ciSup hu k)
      (ciSup_le fun n ↦ (le_ciSup (hbN n) ⟨n, Nat.lt_succ_self n⟩).trans (le_ciSup hbdd n))
  rw [← hsup]; exact tendsto_atTop_ciSup hmono hbdd

private lemma aestronglyMeasurable_iSup_of_ae_continuous {Ω T : Type*} [MeasurableSpace Ω]
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [Nonempty T]
    {P : Measure Ω} {f : T → Ω → ℝ} (hf_meas : ∀ t, AEMeasurable (f t) P)
    (hf_cont : ∀ᵐ ω ∂P, Continuous (f · ω)) :
    AEStronglyMeasurable (fun ω ↦ ⨆ t : T, f t ω) P := by
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq T
  have hmeas_N (N : ℕ) : AEStronglyMeasurable (fun ω ↦ ⨆ k : Fin (N + 1), f (s k) ω) P := by
    have hsup : (fun ω ↦ ⨆ k : Fin (N + 1), f (s k) ω) =
        fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) ↦ f (s k) ω :=
      funext fun ω ↦ ciSup_eq_sup'_univ _
    have hcont : Continuous
        (fun v : Fin (N + 1) → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ v k) :=
      continuous_finset_sup' Finset.univ_nonempty
        fun k _ ↦ continuous_apply (k : Fin (N + 1))
    rw [hsup]
    exact hcont.aestronglyMeasurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun k ↦ hf_meas (s k))
  refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_N ?_
  filter_upwards [hf_cont] with ω hω
  rw [iSup_eq_iSup_denseRange hs hω]
  exact tendsto_iSup_fin_succ
    (BddAbove.mono (Set.range_comp_subset_range s (f · ω)) (isCompact_range hω).bddAbove)

private lemma integrable_iSup_add_of_isGaussianProcess
    {Ω T : Type*} [MeasurableSpace Ω] [TopologicalSpace T]
    [CompactSpace T] [SecondCountableTopology T] [Nonempty T]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hX_int : Integrable (fun ω ↦ ⨆ t : T, |X t ω|) P) {m : T → ℝ} (hm : Continuous m) :
    Integrable (fun ω ↦ ⨆ t : T, (X t ω + m t)) P := by
  refine (hX_int.add (integrable_const (⨆ t : T, |m t|))).mono'
    (aestronglyMeasurable_iSup_of_ae_continuous
      (fun t ↦ (hX.hasGaussianLaw_eval t).aemeasurable.add_const (m t))
      (by filter_upwards [hX_cont] with ω hω using hω.add hm)) ?_
  filter_upwards [hX_cont] with ω hω
  have hbm : BddAbove (Set.range fun t : T ↦ |m t|) := (isCompact_range hm.abs).bddAbove
  have hbx : BddAbove (Set.range fun t : T ↦ |X t ω|) := (isCompact_range hω.abs).bddAbove
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have hloX : -(⨆ t : T, |X t ω|) ≤ X t₀ ω := (abs_le.mp (le_ciSup hbx t₀)).1
  have hloM : -(⨆ t : T, |m t|) ≤ m t₀ := (abs_le.mp (le_ciSup hbm t₀)).1
  have h1 : X t₀ ω + m t₀ ≤ ⨆ t : T, (X t ω + m t) :=
    le_ciSup (isCompact_range (hω.add hm)).bddAbove t₀
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨by simp only [Pi.add_apply]; linarith, ciSup_le fun t ↦ ?_⟩
  exact add_le_add ((le_abs_self (X t ω)).trans (le_ciSup hbx t))
    ((le_abs_self (m t)).trans (le_ciSup hbm t))

private lemma tendsto_integral_max_iSup_trunc
    {Ω T : Type*} [MeasurableSpace Ω] [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hX_int : Integrable (fun ω ↦ ⨆ t : T, |X t ω|) P)
    {m : T → ℝ} (hm : Continuous m) (c : ℝ) {s : ℕ → T} (hs : DenseRange s) :
    Tendsto (fun N : ℕ ↦ ∫ ω, max (⨆ k : Fin (N + 1), (m (s k) + X (s k) ω)) c ∂P)
      atTop (𝓝 (∫ ω, max (⨆ t : T, (X t ω + m t)) c ∂P)) := by
  let M : ℝ := (⨆ t : T, |m t|) + |c|
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ (⨆ t : T, |X t ω|) + M)
    (fun N ↦ ((continuous_iSup_add (fun k : Fin (N + 1) ↦ m (s k))).max
      continuous_const).aestronglyMeasurable.comp_aemeasurable
      (hasGaussianLaw_eval_seq hX (fun k : Fin (N + 1) ↦ s k)).aemeasurable)
    (hX_int.add (integrable_const M)) (fun N ↦ ?_) ?_
  · filter_upwards [hX_cont] with ω hω
    let k0 : Fin (N + 1) := ⟨0, Nat.succ_pos N⟩; rw [Real.norm_eq_abs, abs_le]
    have hbf : BddAbove (Set.range fun t : T ↦ |X t ω|) := (isCompact_range hω.abs).bddAbove
    have hbm : BddAbove (Set.range fun t : T ↦ |m t|) := (isCompact_range hm.abs).bddAbove
    have h0 : m (s k0) + X (s k0) ω ≤ ⨆ k : Fin (N + 1), (m (s k) + X (s k) ω) :=
      le_ciSup (Finite.bddAbove_range fun k : Fin (N + 1) ↦ m (s k) + X (s k) ω) k0
    have hxlo : -(⨆ t : T, |X t ω|) ≤ X (s k0) ω := (abs_le.mp (le_ciSup hbf (s k0))).1
    have hmlo : -(⨆ t : T, |m t|) ≤ m (s k0) := (abs_le.mp (le_ciSup hbm (s k0))).1
    have hlo : -((⨆ t : T, |X t ω|) + ⨆ t : T, |m t|) ≤
        ⨆ k : Fin (N + 1), (m (s k) + X (s k) ω) := by linarith
    have hhi : (⨆ k : Fin (N + 1), (m (s k) + X (s k) ω)) ≤
        (⨆ t : T, |X t ω|) + ⨆ t : T, |m t| :=
      ciSup_le fun k ↦ by
        linarith [(le_abs_self (X (s k) ω)).trans (le_ciSup hbf (s k)),
          (le_abs_self (m (s k))).trans (le_ciSup hbm (s k))]
    have hx0 : 0 ≤ ⨆ t : T, |X t ω| := (abs_nonneg (X (s k0) ω)).trans (le_ciSup hbf _)
    have hm0 : 0 ≤ ⨆ t : T, |m t| := (abs_nonneg (m (s k0))).trans (le_ciSup hbm _)
    exact ⟨by linarith [le_max_left (⨆ k : Fin (N + 1), (m (s k) + X (s k) ω)) c, abs_nonneg c],
      max_le (by linarith [abs_nonneg c]) (by linarith [le_abs_self c])⟩
  · filter_upwards [hX_cont] with ω hω
    have hcont : Continuous (fun t : T ↦ X t ω + m t) := hω.add hm
    have hbN := BddAbove.mono (Set.range_comp_subset_range s (fun t ↦ X t ω + m t))
      (isCompact_range hcont).bddAbove
    rw [iSup_eq_iSup_denseRange hs hcont]
    exact ((tendsto_iSup_fin_succ hbN).max (tendsto_const_nhds (x := c))).congr
      (fun N ↦ by congr 1; exact iSup_congr fun k ↦ add_comm _ _)

private lemma min_affine_le_of_monotone_convexOn {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hg_conv : ConvexOn ℝ Set.univ g) (z : ℝ) :
    min (g 0) (g 0 + (g 1 - g 0) * z) ≤ g z := by
  by_cases hz0 : z ≤ 0
  · rcases eq_or_lt_of_le hz0 with rfl | hlt
    · simp
    · refine min_le_of_right_le ?_
      have hsl := hg_conv.slope_mono_adjacent (Set.mem_univ z) (Set.mem_univ 1) hlt zero_lt_one
      rw [sub_zero, div_one] at hsl
      have hsub : 0 < 0 - z := by linarith
      have hmul := (div_le_iff₀ hsub).mp hsl
      linarith
  · push Not at hz0
    by_cases hz1 : z ≤ 1
    · exact min_le_of_left_le (hg_mono hz0.le)
    · push Not at hz1
      refine min_le_of_right_le ?_
      have hsl := hg_conv.slope_mono_adjacent (Set.mem_univ 0) (Set.mem_univ z) zero_lt_one hz1
      rw [sub_zero, div_one] at hsl
      have hsub : 0 < z - 1 := by linarith
      have hmul := (le_div_iff₀ hsub).mp hsl
      linarith

private lemma integrable_convex_iSup_trunc_and_tendsto
    {Ω T : Type*} [MeasurableSpace Ω] [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hX_int : Integrable (fun ω ↦ ⨆ t : T, |X t ω|) P)
    {m : T → ℝ} (hm : Continuous m) {s : ℕ → T} (hs : DenseRange s)
    {g : ℝ → ℝ} (hg_mono : Monotone g) (hg_conv : ConvexOn ℝ Set.univ g)
    (hint : Integrable (fun ω ↦ g (⨆ t : T, (X t ω + m t))) P) :
    (∀ N : ℕ, Integrable (fun ω ↦ g (⨆ k : Fin (N + 1), (m (s k) + X (s k) ω))) P) ∧
      Tendsto (fun N : ℕ ↦ ∫ ω, g (⨆ k : Fin (N + 1), (m (s k) + X (s k) ω)) ∂P)
        atTop (𝓝 (∫ ω, g (⨆ t : T, (X t ω + m t)) ∂P)) := by
  have hg_cont : Continuous g := continuousOn_univ.mp (hg_conv.continuousOn isOpen_univ)
  let M_m : ℝ := ⨆ t : T, |m t|
  let B (ω : Ω) : ℝ := -((⨆ t : T, |X t ω|) + M_m)
  let L (ω : Ω) : ℝ := min (g 0) (g 0 + (g 1 - g 0) * B ω)
  have hB_int : Integrable B P := (hX_int.add (integrable_const M_m)).neg
  have haff : Integrable (fun ω ↦ g 0 + (g 1 - g 0) * B ω) P :=
    (integrable_const (g 0)).add (hB_int.const_mul (g 1 - g 0))
  have hL_int : Integrable L P := (integrable_const (g 0)).inf haff
  have hmeas (N : ℕ) :
      AEStronglyMeasurable (fun ω ↦ g (⨆ k : Fin (N + 1), (m (s k) + X (s k) ω))) P :=
    (hg_cont.comp (continuous_iSup_add (fun k : Fin (N + 1) ↦ m (s k)))).aestronglyMeasurable
      |>.comp_aemeasurable (hasGaussianLaw_eval_seq hX (fun k : Fin (N + 1) ↦ s k)).aemeasurable
  have hbnd (N : ℕ) : ∀ᵐ ω ∂P,
      ‖g (⨆ k : Fin (N + 1), (m (s k) + X (s k) ω))‖ ≤
        |L ω| + |g (⨆ t : T, (X t ω + m t))| := by
    filter_upwards [hX_cont] with ω hω
    have hbf : BddAbove (Set.range fun t : T ↦ |X t ω|) := (isCompact_range hω.abs).bddAbove
    have hbm : BddAbove (Set.range fun t : T ↦ |m t|) := (isCompact_range hm.abs).bddAbove
    have hlo : L ω ≤ g (B ω) := min_affine_le_of_monotone_convexOn hg_mono hg_conv _
    have hBle : B ω ≤ m (s 0) + X (s 0) ω := by
      have hx := (abs_le.mp (le_ciSup hbf (s 0))).1
      have hm0 := (abs_le.mp (le_ciSup hbm (s 0))).1
      dsimp only [B, M_m]; linarith
    have h0le : m (s 0) + X (s 0) ω ≤ ⨆ k : Fin (N + 1), (m (s k) + X (s k) ω) :=
      le_ciSup (Finite.bddAbove_range (fun k : Fin (N + 1) ↦ m (s k) + X (s k) ω))
        ⟨0, Nat.succ_pos N⟩
    have hleT : (⨆ k : Fin (N + 1), (m (s k) + X (s k) ω)) ≤ ⨆ t : T, (X t ω + m t) :=
      ciSup_le fun k ↦ (add_comm _ _).le.trans
        (le_ciSup (isCompact_range (hω.add hm)).bddAbove (s k))
    have hglo : L ω ≤ g (⨆ k : Fin (N + 1), (m (s k) + X (s k) ω)) :=
      hlo.trans (hg_mono (hBle.trans h0le))
    have hghi : g (⨆ k : Fin (N + 1), (m (s k) + X (s k) ω)) ≤ g (⨆ t : T, (X t ω + m t)) :=
      hg_mono hleT
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (L ω), abs_nonneg (g (⨆ t : T, (X t ω + m t)))],
      by linarith [le_abs_self (g (⨆ t : T, (X t ω + m t))), abs_nonneg (L ω)]⟩
  refine ⟨fun N ↦ (hL_int.norm.add hint.norm).mono' (hmeas N) (hbnd N),
    tendsto_integral_of_dominated_convergence (fun ω ↦ |L ω| + |g (⨆ t : T, (X t ω + m t))|)
      hmeas (hL_int.norm.add hint.norm) hbnd ?_⟩
  filter_upwards [hX_cont] with ω hω
  have hcont : Continuous (fun t : T ↦ X t ω + m t) := hω.add hm
  have hbN := BddAbove.mono (Set.range_comp_subset_range s (fun t ↦ X t ω + m t))
    (isCompact_range hcont).bddAbove
  rw [iSup_eq_iSup_denseRange hs hcont]
  exact ((hg_cont.tendsto _).comp (tendsto_iSup_fin_succ hbN)).congr
    (fun N ↦ congr_arg g (iSup_congr fun k ↦ add_comm _ _))

/-- **Vitale's modified Gaussian comparison inequality for continuous processes**: on a compact
second-countable nonempty index space `T`, if centered almost-surely continuous Gaussian processes
`X` and `Y` satisfy both increment variance dominance
`∫ ω, (X s ω - X t ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P₂` and marginal variance dominance
`∫ ω, X t ω ^ 2 ∂P₁ ≤ ∫ ω, Y t ω ^ 2 ∂P₂`, then for every continuous drift `m : T → ℝ` and
threshold `c : ℝ`,
`∫ ω, max (⨆ t : T, (X t ω + m t)) c ∂P₁ ≤ ∫ ω, max (⨆ t : T, (Y t ω + m t)) c ∂P₂`. -/
theorem integral_max_iSup_add_le
    {Ω₁ Ω₂ T : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [Nonempty T]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {m : T → ℝ} (hm : Continuous m) (c : ℝ)
    {X : T → Ω₁ → ℝ} (hX : IsGaussianProcess X P₁) (hEX : ∀ t, ∫ ω, X t ω ∂P₁ = 0)
    (hX_cont : ∀ᵐ ω ∂P₁, Continuous (X · ω)) (hX_int : Integrable (fun ω ↦ ⨆ t : T, |X t ω|) P₁)
    {Y : T → Ω₂ → ℝ} (hY : IsGaussianProcess Y P₂) (hEY : ∀ t, ∫ ω, Y t ω ∂P₂ = 0)
    (hY_cont : ∀ᵐ ω ∂P₂, Continuous (Y · ω)) (hY_int : Integrable (fun ω ↦ ⨆ t : T, |Y t ω|) P₂)
    (hinc : ∀ s t : T, ∫ ω, (X s ω - X t ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P₂)
    (hvar : ∀ t : T, ∫ ω, X t ω ^ 2 ∂P₁ ≤ ∫ ω, Y t ω ^ 2 ∂P₂) :
    ∫ ω, max (⨆ t : T, (X t ω + m t)) c ∂P₁ ≤ ∫ ω, max (⨆ t : T, (Y t ω + m t)) c ∂P₂ := by
  have := hX.isProbabilityMeasure; have := hY.isProbabilityMeasure
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq T
  refine le_of_tendsto_of_tendsto
    (tendsto_integral_max_iSup_trunc hX hX_cont hX_int hm c hs)
    (tendsto_integral_max_iSup_trunc hY hY_cont hY_int hm c hs)
    (.of_forall fun N ↦ integral_max_iSup_add_le_of_hasGaussianLaw
      (fun k : Fin (N + 1) ↦ m (s k)) c
      (hasGaussianLaw_eval_seq hX (fun k : Fin (N + 1) ↦ s k)) (fun k ↦ hEX (s k))
      (hasGaussianLaw_eval_seq hY (fun k : Fin (N + 1) ↦ s k)) (fun k ↦ hEY (s k))
      (fun i j ↦ hinc (s i) (s j)) (fun i ↦ hvar (s i)))

/-- **Vitale's monotone convex comparison inequality for continuous Gaussian processes**: on a
compact second-countable nonempty index space `T`, if centered almost-surely continuous Gaussian
processes `X` and `Y` satisfy both increment variance dominance and marginal variance dominance,
then for every continuous drift `m : T → ℝ` and monotone nondecreasing convex `g : ℝ → ℝ` with
integrable compositions,
`∫ ω, g (⨆ t : T, (X t ω + m t)) ∂P₁ ≤ ∫ ω, g (⨆ t : T, (Y t ω + m t)) ∂P₂`. -/
theorem integral_convex_iSup_add_le
    {Ω₁ Ω₂ T : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [Nonempty T]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {m : T → ℝ} (hm : Continuous m)
    {X : T → Ω₁ → ℝ} (hX : IsGaussianProcess X P₁) (hEX : ∀ t, ∫ ω, X t ω ∂P₁ = 0)
    (hX_cont : ∀ᵐ ω ∂P₁, Continuous (X · ω)) (hX_int : Integrable (fun ω ↦ ⨆ t : T, |X t ω|) P₁)
    {Y : T → Ω₂ → ℝ} (hY : IsGaussianProcess Y P₂) (hEY : ∀ t, ∫ ω, Y t ω ∂P₂ = 0)
    (hY_cont : ∀ᵐ ω ∂P₂, Continuous (Y · ω)) (hY_int : Integrable (fun ω ↦ ⨆ t : T, |Y t ω|) P₂)
    (hinc : ∀ s t : T, ∫ ω, (X s ω - X t ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P₂)
    (hvar : ∀ t : T, ∫ ω, X t ω ^ 2 ∂P₁ ≤ ∫ ω, Y t ω ^ 2 ∂P₂)
    {g : ℝ → ℝ} (hg_mono : Monotone g) (hg_conv : ConvexOn ℝ Set.univ g)
    (hint₁ : Integrable (fun ω ↦ g (⨆ t : T, (X t ω + m t))) P₁)
    (hint₂ : Integrable (fun ω ↦ g (⨆ t : T, (Y t ω + m t))) P₂) :
    ∫ ω, g (⨆ t : T, (X t ω + m t)) ∂P₁ ≤ ∫ ω, g (⨆ t : T, (Y t ω + m t)) ∂P₂ := by
  have := hX.isProbabilityMeasure; have := hY.isProbabilityMeasure
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq T
  obtain ⟨hX_intN, hX_tend⟩ :=
    integrable_convex_iSup_trunc_and_tendsto hX hX_cont hX_int hm hs hg_mono hg_conv hint₁
  obtain ⟨hY_intN, hY_tend⟩ :=
    integrable_convex_iSup_trunc_and_tendsto hY hY_cont hY_int hm hs hg_mono hg_conv hint₂
  refine le_of_tendsto_of_tendsto hX_tend hY_tend (.of_forall fun N ↦ ?_)
  exact integral_convex_iSup_add_le_of_hasGaussianLaw (fun k : Fin (N + 1) ↦ m (s k))
    (hasGaussianLaw_eval_seq hX (fun k : Fin (N + 1) ↦ s k)) (fun k ↦ hEX (s k))
    (hasGaussianLaw_eval_seq hY (fun k : Fin (N + 1) ↦ s k)) (fun k ↦ hEY (s k))
    (fun i j ↦ hinc (s i) (s j)) (fun i ↦ hvar (s i))
    hg_mono hg_conv (hX_intN N) (hY_intN N)

private lemma integral_max_iSup_add_sub_eq_shift {Ω T : Type*}
    [MeasurableSpace Ω] [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    {P : Measure Ω} {Z : T → Ω → ℝ} (hZc : ∀ᵐ ω ∂P, Continuous (Z · ω))
    {m : T → ℝ} (hm : Continuous m) (r : ℝ) :
    (∫ ω, max ((⨆ t : T, (Z t ω + m t)) - r) 0 ∂P) =
      ∫ ω, max (⨆ t : T, (Z t ω + (m t - r))) 0 ∂P := by
  refine integral_congr_ae ?_; filter_upwards [hZc] with ω hω; congr 1
  simp_rw [← add_sub_assoc]
  exact (iSup_sub_const_of_bddAbove (isCompact_range (hω.add hm)).bddAbove r).symm

/-- **Positive-part excess comparison for continuous Gaussian processes**: under combined
increment and marginal variance dominance, `∫ ω, max ((⨆ t, X t ω) - r) 0 ∂P₁ ≤
∫ ω, max ((⨆ t, Y t ω) - r) 0 ∂P₂` for every threshold `r : ℝ`. -/
theorem integral_posPart_iSup_sub_le
    {Ω₁ Ω₂ T : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [Nonempty T]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} (r : ℝ)
    {X : T → Ω₁ → ℝ} (hX : IsGaussianProcess X P₁) (hEX : ∀ t, ∫ ω, X t ω ∂P₁ = 0)
    (hX_cont : ∀ᵐ ω ∂P₁, Continuous (X · ω)) (hX_int : Integrable (fun ω ↦ ⨆ t : T, |X t ω|) P₁)
    {Y : T → Ω₂ → ℝ} (hY : IsGaussianProcess Y P₂) (hEY : ∀ t, ∫ ω, Y t ω ∂P₂ = 0)
    (hY_cont : ∀ᵐ ω ∂P₂, Continuous (Y · ω)) (hY_int : Integrable (fun ω ↦ ⨆ t : T, |Y t ω|) P₂)
    (hinc : ∀ s t : T, ∫ ω, (X s ω - X t ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P₂)
    (hvar : ∀ t : T, ∫ ω, X t ω ^ 2 ∂P₁ ≤ ∫ ω, Y t ω ^ 2 ∂P₂) :
    ∫ ω, max ((⨆ t : T, X t ω) - r) 0 ∂P₁ ≤ ∫ ω, max ((⨆ t : T, Y t ω) - r) 0 ∂P₂ := by
  have := hX.isProbabilityMeasure; have := hY.isProbabilityMeasure
  have h1 := integral_max_iSup_add_sub_eq_shift hX_cont (continuous_const (y := (0 : ℝ))) r
  have h2 := integral_max_iSup_add_sub_eq_shift hY_cont (continuous_const (y := (0 : ℝ))) r
  simp only [add_zero, zero_sub] at h1 h2; rw [h1, h2]
  exact integral_max_iSup_add_le continuous_const 0
    hX hEX hX_cont hX_int hY hEY hY_cont hY_int hinc hvar

private lemma integral_posPart_iSup_sub_eq_setIntegral_measureReal
    {Ω T : Type*} [MeasurableSpace Ω] [TopologicalSpace T]
    [CompactSpace T] [SecondCountableTopology T] [Nonempty T]
    {P : Measure Ω} [IsProbabilityMeasure P] (r : ℝ)
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (X · ω)) (hX_int : Integrable (fun ω ↦ ⨆ t : T, |X t ω|) P) :
    ∫ ω, max ((⨆ t : T, X t ω) - r) 0 ∂P =
      ∫ u in Set.Ioi r, P.real {ω | u < ⨆ t : T, X t ω} := by
  have hsup : Integrable (fun ω ↦ ⨆ t : T, X t ω) P := by
    simpa only [add_zero] using
      integrable_iSup_add_of_isGaussianProcess hX hX_cont hX_int
        (continuous_const (y := (0 : ℝ)))
  rw [(integrable_posPart_sub_const hsup r).integral_eq_integral_meas_lt
    (.of_forall fun _ ↦ le_max_right _ 0)]
  have heq : ∀ s ∈ Set.Ioi (0 : ℝ),
      P.real {ω | s < max ((⨆ t : T, X t ω) - r) 0} = P.real {ω | r + s < ⨆ t : T, X t ω} := by
    intro s hs; have hs_pos : 0 < s := hs; congr 1; ext ω
    simp only [Set.mem_ofPred_eq, lt_max_iff]
    exact ⟨fun h ↦ by rcases h with h | h <;> linarith, fun h ↦ Or.inl (by linarith)⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi]
  have hind : (fun s : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator
      (fun x ↦ P.real {ω | r + x < ⨆ t : T, X t ω}) s) =
      fun s ↦ (Set.Ioi r).indicator (fun u ↦ P.real {ω | u < ⨆ t : T, X t ω}) (r + s) := by
    ext s; by_cases hs : 0 < s <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hs, lt_add_iff_pos_right]
  rw [hind, integral_add_left_eq_self _ r]

/-- **Vitale's integrated upper-tail comparison (Bochner integral)**: on a compact
second-countable nonempty index space `T`, if centered almost-surely continuous Gaussian processes
`X` and `Y` satisfy both increment variance dominance and marginal variance dominance, then for
every `r : ℝ`,
`∫ u in Set.Ioi r, P₁.real {ω | u < ⨆ t : T, X t ω} ≤
  ∫ u in Set.Ioi r, P₂.real {ω | u < ⨆ t : T, Y t ω}`. -/
theorem integral_measureReal_iSup_gt_le
    {Ω₁ Ω₂ T : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [Nonempty T]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} (r : ℝ)
    {X : T → Ω₁ → ℝ} (hX : IsGaussianProcess X P₁) (hEX : ∀ t, ∫ ω, X t ω ∂P₁ = 0)
    (hX_cont : ∀ᵐ ω ∂P₁, Continuous (X · ω)) (hX_int : Integrable (fun ω ↦ ⨆ t : T, |X t ω|) P₁)
    {Y : T → Ω₂ → ℝ} (hY : IsGaussianProcess Y P₂) (hEY : ∀ t, ∫ ω, Y t ω ∂P₂ = 0)
    (hY_cont : ∀ᵐ ω ∂P₂, Continuous (Y · ω)) (hY_int : Integrable (fun ω ↦ ⨆ t : T, |Y t ω|) P₂)
    (hinc : ∀ s t : T, ∫ ω, (X s ω - X t ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P₂)
    (hvar : ∀ t : T, ∫ ω, X t ω ^ 2 ∂P₁ ≤ ∫ ω, Y t ω ^ 2 ∂P₂) :
    (∫ u in Set.Ioi r, P₁.real {ω | u < ⨆ t : T, X t ω}) ≤
      ∫ u in Set.Ioi r, P₂.real {ω | u < ⨆ t : T, Y t ω} := by
  have := hX.isProbabilityMeasure; have := hY.isProbabilityMeasure
  rw [← integral_posPart_iSup_sub_eq_setIntegral_measureReal r hX hX_cont hX_int,
    ← integral_posPart_iSup_sub_eq_setIntegral_measureReal r hY hY_cont hY_int]
  exact integral_posPart_iSup_sub_le r hX hEX hX_cont hX_int hY hEY hY_cont hY_int hinc hvar

private lemma lintegral_measureReal_iSup_gt_eq_ofReal
    {Ω T : Type*} [MeasurableSpace Ω] [TopologicalSpace T]
    [CompactSpace T] [SecondCountableTopology T] [Nonempty T]
    {P : Measure Ω} [IsProbabilityMeasure P] (r : ℝ)
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (X · ω)) (hX_int : Integrable (fun ω ↦ ⨆ t : T, |X t ω|) P) :
    (∫⁻ u in Set.Ioi r, ENNReal.ofReal (P.real {ω | u < ⨆ t : T, X t ω})) =
      ENNReal.ofReal (∫ ω, max ((⨆ t : T, X t ω) - r) 0 ∂P) := by
  have hsup : Integrable (fun ω ↦ ⨆ t : T, X t ω) P := by
    simpa only [add_zero] using
      integrable_iSup_add_of_isGaussianProcess hX hX_cont hX_int
        (continuous_const (y := (0 : ℝ)))
  have hf := integrable_posPart_sub_const hsup r
  rw [ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun _ ↦ le_max_right _ 0),
    lintegral_eq_lintegral_meas_lt P (.of_forall fun _ ↦ le_max_right _ 0) hf.aemeasurable]
  have heq : ∀ s ∈ Set.Ioi (0 : ℝ),
      P {ω | s < max ((⨆ t : T, X t ω) - r) 0} =
        ENNReal.ofReal (P.real {ω | r + s < ⨆ t : T, X t ω}) := by
    intro s hs; have hs_pos : 0 < s := hs
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]; congr 1; ext ω
    simp only [Set.mem_ofPred_eq, lt_max_iff]
    exact ⟨fun h ↦ by rcases h with h | h <;> linarith, fun h ↦ Or.inl (by linarith)⟩
  rw [setLIntegral_congr_fun measurableSet_Ioi heq, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi]
  have hind : (fun s : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator
      (fun x ↦ ENNReal.ofReal (P.real {ω | r + x < ⨆ t : T, X t ω})) s) =
      fun s ↦ (Set.Ioi r).indicator
        (fun u ↦ ENNReal.ofReal (P.real {ω | u < ⨆ t : T, X t ω})) (r + s) := by
    ext s; by_cases hs : 0 < s <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hs, lt_add_iff_pos_right]
  rw [hind, lintegral_add_left_eq_self _ r]

/-- **Vitale's integrated upper-tail comparison (Lebesgue integral)**: under combined increment
and marginal variance dominance,
`∫⁻ u in Set.Ioi r, ENNReal.ofReal (P₁.real {ω | u < ⨆ t : T, X t ω}) ≤
  ∫⁻ u in Set.Ioi r, ENNReal.ofReal (P₂.real {ω | u < ⨆ t : T, Y t ω})` for every `r : ℝ`. -/
theorem lintegral_measureReal_iSup_gt_le
    {Ω₁ Ω₂ T : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [Nonempty T]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} (r : ℝ)
    {X : T → Ω₁ → ℝ} (hX : IsGaussianProcess X P₁) (hEX : ∀ t, ∫ ω, X t ω ∂P₁ = 0)
    (hX_cont : ∀ᵐ ω ∂P₁, Continuous (X · ω)) (hX_int : Integrable (fun ω ↦ ⨆ t : T, |X t ω|) P₁)
    {Y : T → Ω₂ → ℝ} (hY : IsGaussianProcess Y P₂) (hEY : ∀ t, ∫ ω, Y t ω ∂P₂ = 0)
    (hY_cont : ∀ᵐ ω ∂P₂, Continuous (Y · ω)) (hY_int : Integrable (fun ω ↦ ⨆ t : T, |Y t ω|) P₂)
    (hinc : ∀ s t : T, ∫ ω, (X s ω - X t ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P₂)
    (hvar : ∀ t : T, ∫ ω, X t ω ^ 2 ∂P₁ ≤ ∫ ω, Y t ω ^ 2 ∂P₂) :
    (∫⁻ u in Set.Ioi r, ENNReal.ofReal (P₁.real {ω | u < ⨆ t : T, X t ω})) ≤
      ∫⁻ u in Set.Ioi r, ENNReal.ofReal (P₂.real {ω | u < ⨆ t : T, Y t ω}) := by
  have := hX.isProbabilityMeasure; have := hY.isProbabilityMeasure
  rw [lintegral_measureReal_iSup_gt_eq_ofReal r hX hX_cont hX_int,
    lintegral_measureReal_iSup_gt_eq_ofReal r hY hY_cont hY_int]
  exact ENNReal.ofReal_le_ofReal
    (integral_posPart_iSup_sub_le r hX hEX hX_cont hX_int hY hEY hY_cont hY_int hinc hvar)

end CompactProcesses

/-! ### Anchored Increment Comparison under Increment Variance Dominance Alone -/

section AnchoredIncrements

private lemma isGaussianProcess_sub_anchor {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) (s₀ : T) :
    IsGaussianProcess (fun t ω ↦ X t ω - X s₀ ω) P := by
  classical
  refine hX.of_isGaussianProcess fun t ↦ ⟨{t, s₀},
    ContinuousLinearMap.proj ⟨t, by simp⟩ - ContinuousLinearMap.proj ⟨s₀, by simp⟩,
    fun _ ↦ by simp [Finset.restrict_def]⟩

private lemma integrable_iSup_abs_sub_anchor {Ω T : Type*} [MeasurableSpace Ω]
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [Nonempty T]
    {P : Measure Ω} {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hX_int : Integrable (fun ω ↦ ⨆ t : T, |X t ω|) P) (s₀ : T) :
    Integrable (fun ω ↦ ⨆ t : T, |X t ω - X s₀ ω|) P := by
  have hcont : ∀ᵐ ω ∂P, Continuous (fun t : T ↦ |X t ω - X s₀ ω|) := by
    filter_upwards [hX_cont] with ω hω using (hω.sub continuous_const).abs
  refine (hX_int.add (hX.hasGaussianLaw_eval s₀).integrable.norm).mono'
    (aestronglyMeasurable_iSup_of_ae_continuous (fun t ↦
      continuous_abs.measurable.comp_aemeasurable ((hX.hasGaussianLaw_eval t).aemeasurable.sub
        (hX.hasGaussianLaw_eval s₀).aemeasurable)) hcont) ?_
  filter_upwards [hX_cont, hcont] with ω hω hω'
  have hbx : BddAbove (Set.range fun t : T ↦ |X t ω|) := (isCompact_range hω.abs).bddAbove
  have hnn : 0 ≤ ⨆ t : T, |X t ω - X s₀ ω| :=
    (abs_nonneg _).trans (le_ciSup (isCompact_range hω').bddAbove s₀)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact ciSup_le fun t ↦ by
    change |X t ω - X s₀ ω| ≤ (⨆ t : T, |X t ω|) + |X s₀ ω|
    linarith [abs_sub (X t ω) (X s₀ ω), le_ciSup hbx t]

/-- **Anchored increment comparison for truncated suprema**: under increment variance dominance
`∫ ω, (X s ω - X t ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P₂` alone, centering at any fixed
anchor `s₀ : T` yields
`∫ ω, max (⨆ t : T, (X t ω + m t - X s₀ ω)) c ∂P₁ ≤
  ∫ ω, max (⨆ t : T, (Y t ω + m t - Y s₀ ω)) c ∂P₂`. -/
theorem integral_max_iSup_add_sub_le
    {Ω₁ Ω₂ T : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [Nonempty T]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {m : T → ℝ} (hm : Continuous m) (c : ℝ) (s₀ : T)
    {X : T → Ω₁ → ℝ} (hX : IsGaussianProcess X P₁) (hEX : ∀ t, ∫ ω, X t ω ∂P₁ = 0)
    (hX_cont : ∀ᵐ ω ∂P₁, Continuous (X · ω)) (hX_int : Integrable (fun ω ↦ ⨆ t : T, |X t ω|) P₁)
    {Y : T → Ω₂ → ℝ} (hY : IsGaussianProcess Y P₂) (hEY : ∀ t, ∫ ω, Y t ω ∂P₂ = 0)
    (hY_cont : ∀ᵐ ω ∂P₂, Continuous (Y · ω)) (hY_int : Integrable (fun ω ↦ ⨆ t : T, |Y t ω|) P₂)
    (hinc : ∀ s t : T, ∫ ω, (X s ω - X t ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P₂) :
    ∫ ω, max (⨆ t : T, (X t ω + m t - X s₀ ω)) c ∂P₁ ≤
      ∫ ω, max (⨆ t : T, (Y t ω + m t - Y s₀ ω)) c ∂P₂ := by
  have := hX.isProbabilityMeasure; have := hY.isProbabilityMeasure
  simp_rw [add_sub_right_comm _ _ (X s₀ _), add_sub_right_comm _ _ (Y s₀ _)]
  refine integral_max_iSup_add_le hm c (isGaussianProcess_sub_anchor hX s₀)
    (fun t ↦ by rw [integral_sub (hX.hasGaussianLaw_eval t).integrable
      (hX.hasGaussianLaw_eval s₀).integrable, hEX t, hEX s₀, sub_self])
    (by filter_upwards [hX_cont] with ω hω using hω.sub continuous_const)
    (integrable_iSup_abs_sub_anchor hX hX_cont hX_int s₀)
    (isGaussianProcess_sub_anchor hY s₀)
    (fun t ↦ by rw [integral_sub (hY.hasGaussianLaw_eval t).integrable
      (hY.hasGaussianLaw_eval s₀).integrable, hEY t, hEY s₀, sub_self])
    (by filter_upwards [hY_cont] with ω hω using hω.sub continuous_const)
    (integrable_iSup_abs_sub_anchor hY hY_cont hY_int s₀)
    (fun s t ↦ by simpa only [sub_sub_sub_cancel_right] using hinc s t) (fun t ↦ hinc t s₀)

/-- **Anchored increment comparison for monotone convex functions**: under increment variance
dominance alone, centering at any fixed anchor `s₀ : T` yields
`∫ ω, g (⨆ t : T, (X t ω + m t - X s₀ ω)) ∂P₁ ≤
  ∫ ω, g (⨆ t : T, (Y t ω + m t - Y s₀ ω)) ∂P₂` for every nondecreasing convex `g : ℝ → ℝ`. -/
theorem integral_convex_iSup_add_sub_le
    {Ω₁ Ω₂ T : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [Nonempty T]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {m : T → ℝ} (hm : Continuous m) (s₀ : T)
    {X : T → Ω₁ → ℝ} (hX : IsGaussianProcess X P₁) (hEX : ∀ t, ∫ ω, X t ω ∂P₁ = 0)
    (hX_cont : ∀ᵐ ω ∂P₁, Continuous (X · ω)) (hX_int : Integrable (fun ω ↦ ⨆ t : T, |X t ω|) P₁)
    {Y : T → Ω₂ → ℝ} (hY : IsGaussianProcess Y P₂) (hEY : ∀ t, ∫ ω, Y t ω ∂P₂ = 0)
    (hY_cont : ∀ᵐ ω ∂P₂, Continuous (Y · ω)) (hY_int : Integrable (fun ω ↦ ⨆ t : T, |Y t ω|) P₂)
    (hinc : ∀ s t : T, ∫ ω, (X s ω - X t ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P₂)
    {g : ℝ → ℝ} (hg_mono : Monotone g) (hg_conv : ConvexOn ℝ Set.univ g)
    (hint₁ : Integrable (fun ω ↦ g (⨆ t : T, (X t ω + m t - X s₀ ω))) P₁)
    (hint₂ : Integrable (fun ω ↦ g (⨆ t : T, (Y t ω + m t - Y s₀ ω))) P₂) :
    ∫ ω, g (⨆ t : T, (X t ω + m t - X s₀ ω)) ∂P₁ ≤
      ∫ ω, g (⨆ t : T, (Y t ω + m t - Y s₀ ω)) ∂P₂ := by
  have := hX.isProbabilityMeasure; have := hY.isProbabilityMeasure
  simp_rw [add_sub_right_comm _ _ (X s₀ _), add_sub_right_comm _ _ (Y s₀ _)] at hint₁ hint₂ ⊢
  exact integral_convex_iSup_add_le hm (isGaussianProcess_sub_anchor hX s₀)
    (fun t ↦ by rw [integral_sub (hX.hasGaussianLaw_eval t).integrable
      (hX.hasGaussianLaw_eval s₀).integrable, hEX t, hEX s₀, sub_self])
    (by filter_upwards [hX_cont] with ω hω using hω.sub continuous_const)
    (integrable_iSup_abs_sub_anchor hX hX_cont hX_int s₀)
    (isGaussianProcess_sub_anchor hY s₀)
    (fun t ↦ by rw [integral_sub (hY.hasGaussianLaw_eval t).integrable
      (hY.hasGaussianLaw_eval s₀).integrable, hEY t, hEY s₀, sub_self])
    (by filter_upwards [hY_cont] with ω hω using hω.sub continuous_const)
    (integrable_iSup_abs_sub_anchor hY hY_cont hY_int s₀)
    (fun s t ↦ by simpa only [sub_sub_sub_cancel_right] using hinc s t)
    (fun t ↦ hinc t s₀) hg_mono hg_conv hint₁ hint₂

end AnchoredIncrements

/-! ### Sharpness and Necessity of the Marginal Variance Condition -/

section SharpnessWitness

/-- **Necessity of the marginal variance condition in Vitale's comparison inequality**: on `Unit`,
taking `X () ~ gaussianReal 0 1` and `Y () = 0` (`gaussianReal 0 0`), the increment variances
agree (`0 ≤ 0`) while
`0 = ∫ ω, max (⨆ i : Unit, Y ω i) 0 ∂P₂ < ∫ ω, max (⨆ i : Unit, X ω i) 0 ∂P₁`. -/
theorem exists_vitale_variance_condition_necessary :
    ∃ (P₁ P₂ : Measure ℝ) (_ : IsProbabilityMeasure P₁) (_ : IsProbabilityMeasure P₂)
      (X Y : ℝ → Unit → ℝ),
      HasGaussianLaw X P₁ ∧ (∀ i, ∫ ω, X ω i ∂P₁ = 0) ∧
      HasGaussianLaw Y P₂ ∧ (∀ i, ∫ ω, Y ω i ∂P₂ = 0) ∧
      (∀ i j, ∫ ω, (X ω i - X ω j) ^ 2 ∂P₁ ≤ ∫ ω, (Y ω i - Y ω j) ^ 2 ∂P₂) ∧
      ∫ ω, max (⨆ i : Unit, Y ω i) 0 ∂P₂ < ∫ ω, max (⨆ i : Unit, X ω i) 0 ∂P₁ := by
  let L : ℝ →L[ℝ] (Unit → ℝ) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (fun _ : Unit ↦ (1 : ℝ))
  have hlaw (v : ℝ≥0) : HasGaussianLaw (fun x (_ : Unit) ↦ x) (gaussianReal 0 v) := by
    convert (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 v)).map_fun L using 1
    ext x _; simp [L]
  refine ⟨gaussianReal 0 1, gaussianReal 0 0, inferInstance, inferInstance,
    fun x _ ↦ x, fun x _ ↦ x, hlaw 1, fun _ ↦ integral_id_gaussianReal,
    hlaw 0, fun _ ↦ integral_id_gaussianReal, fun i j ↦ by cases i; cases j; simp, ?_⟩
  rw [show (∫ ω, max (⨆ i : Unit, (fun x _ ↦ x) ω i) 0 ∂gaussianReal 0 0) = 0 by
    simp [gaussianReal_zero_var]]
  simp_rw [show ∀ x : ℝ, (⨆ _ : Unit, x) = x from fun _ ↦ ciSup_const]
  have hint : Integrable (fun x : ℝ ↦ max x 0) (gaussianReal 0 1) :=
    (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).integrable.norm.mono'
      (continuous_id.max continuous_const).aestronglyMeasurable
      (.of_forall fun x ↦ by
        change ‖max x 0‖ ≤ ‖x‖
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right x 0)]
        exact max_le (le_abs_self x) (abs_nonneg x))
  by_contra hle
  have hae_pos : (fun x : ℝ ↦ max x 0) =ᵐ[gaussianReal 0 1] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ le_max_right x 0) hint).mp
      (le_antisymm (not_lt.mp hle) (integral_nonneg fun x ↦ le_max_right x 0))
  have hmp : MeasurePreserving Neg.neg (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have hae_neg : (fun x : ℝ ↦ max (-x) 0) =ᵐ[gaussianReal 0 1] 0 :=
    hmp.quasiMeasurePreserving.ae_eq_comp hae_pos
  have hae_id : (id : ℝ → ℝ) =ᵐ[gaussianReal 0 1] 0 := by
    filter_upwards [hae_pos, hae_neg] with x hx1 hx2
    have h1 := max_eq_right_iff.mp hx1; have h2 := max_eq_right_iff.mp hx2
    change x = 0; linarith
  have hvar0 : Var[id; gaussianReal 0 1] = 0 := by rw [variance_congr hae_id]; simp [variance]
  rw [variance_id_gaussianReal, NNReal.coe_one] at hvar0; exact one_ne_zero hvar0

end SharpnessWitness

end ProbabilityTheory
