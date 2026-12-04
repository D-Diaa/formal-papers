module

public import PaperLib.Probability.MarkovProcess.CompactFellerMarkov
public import PaperLib.Probability.MarkovProcess.FellerTrotterKato
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight

import PaperLib.Probability.MarkovProcess.FellerTightness
import PaperLib.Probability.SkorokhodSpace.ArzelaAscoli
import PaperLib.Probability.SkorokhodSpace.ProkhorovCriterion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.TietzeExtension

/-!
# Tightness and Weak Convergence on Skorokhod Space for Compact Feller Processes

This module proves, unconditionally under standard Lean axioms, that for a sequence of positive
conservative strongly continuous contraction semigroups `Sn n` on compact metric Borel spaces
`Kn n` embedded continuously into a compact metric Borel ambient space `Z`, uniform ambient
resolvent convergence and Hausdorff proximity to a compactly embedded limit Feller semigroup `S`
on `K ↪ Z` imply uniform tightness and convergence in distribution on `SkorokhodSpace Z` of the
canonical càdlàg path laws `compactFellerPathLaw`.

## Main results

- `PaperLib.ProbabilityTheory.isTightMeasureSet_compactFellerPathLaw_of_resolvent`: uniform
  tightness in `SkorokhodSpace Z` of embedded compact Feller path laws from uniform ambient
  resolvent convergence and Hausdorff proximity.
- `PaperLib.ProbabilityTheory.tendstoInDistribution_compactFellerPathLaw_of_resolvent`: weak
  convergence in `SkorokhodSpace Z` of embedded compact Feller path laws from uniform ambient
  resolvent convergence, Hausdorff proximity, and initial-point convergence.
-/

open scoped NNReal ENNReal Topology ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory

public section

namespace PaperLib.ProbabilityTheory

universe u₁ u₂ u₃

/-! ### Section 1: Ambient `iterFeller` and finite-dimensional convergence -/

section FiniteDim

private lemma exists_continuousMap_comp_eq_of_inj {K : Type u₂} [MetricSpace K] [CompactSpace K]
    {Z : Type u₃} [MetricSpace Z] {ι : K → Z} (hι : Continuous ι) (hι_inj : Function.Injective ι)
    (f₀ : C(K, ℝ)) : ∃ f : C(Z, ℝ), f.comp ⟨ι, hι⟩ = f₀ := by
  let e : K ≃ₜ Set.range ι := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofInjective ι hι_inj) (hι.subtype_mk Set.mem_range_self)
  obtain ⟨f, hf⟩ := ContinuousMap.exists_restrict_eq (isCompact_range hι).isClosed
    (f₀.comp ⟨e.symm, e.symm.continuous⟩)
  refine ⟨f, ContinuousMap.ext fun x ↦ ?_⟩
  have hx : e.symm ⟨ι x, Set.mem_range_self x⟩ = x := e.symm_apply_apply x
  simpa [hx] using ContinuousMap.congr_fun hf ⟨ι x, Set.mem_range_self x⟩

private lemma abs_tri3 (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |c - d| := by
  calc |a - d| = |(a - b) + (b - c) + (c - d)| := by ring_nf
    _ ≤ |(a - b) + (b - c)| + |c - d| := abs_add_le _ _
    _ ≤ |a - b| + |b - c| + |c - d| := by gcongr; exact abs_add_le _ _

private lemma eval_meas {K₀ : Type u₁} [MetricSpace K₀] [CompactSpace K₀]
    [MeasurableSpace K₀] [BorelSpace K₀] (t : ℝ≥0) :
    Measurable (fun ω : SkorokhodSpace K₀ ↦ ω t) :=
  (SkorokhodSpace.measurable_iff_forall_eval.mp measurable_id) t

private lemma iterFeller_tendsto_of_semigroup
    {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)] [∀ n, CompactSpace (Kn n)]
    {K : Type u₂} [MetricSpace K] [CompactSpace K]
    {Z : Type u₃} [MetricSpace Z] [CompactSpace Z]
    {ιn : ∀ n, Kn n → Z} (hιn : ∀ n, Continuous (ιn n))
    {ι : K → Z} (hι : Continuous ι) (hι_inj : Function.Injective ι)
    (Sn : ∀ n, TauCeti.Semigroups.ContractionSemigroup C(Kn n, ℝ))
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hprox : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : Kn n, ∃ y : K, dist (ιn n x) (ι y) < ε)
    (hsg : ∀ (g : C(Z, ℝ)) (T : ℝ≥0) (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T, ∀ (x : Kn n) (y : K), dist (ιn n x) (ι y) < δ →
        |Sn n t (g.comp ⟨ιn n, hιn n⟩) x - S t (g.comp ⟨ι, hι⟩) y| < ε) :
    ∀ {m : ℕ} (t : Fin m → ℝ≥0) (f : Fin m → C(Z, ℝ)) (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (x : Kn n) (y : K), dist (ιn n x) (ι y) < δ →
        |iterFeller (Sn n) t (fun i ↦ (f i).comp ⟨ιn n, hιn n⟩) x -
          iterFeller S t (fun i ↦ (f i).comp ⟨ι, hι⟩) y| < ε := by
  intro m; induction m with
  | zero =>
    intro _ _ ε hε
    exact ⟨1, one_pos, 0, fun _ _ _ _ _ ↦ by rw [iterFeller_zero, iterFeller_zero]; simpa using hε⟩
  | succ m ih =>
    intro t f ε hε
    let t' : Fin m → ℝ≥0 := fun i ↦ t i.succ - t 0
    let f' : Fin m → C(Z, ℝ) := fun i ↦ f i.succ
    let hn : ∀ n, C(Kn n, ℝ) := fun n ↦ iterFeller (Sn n) t' (fun i ↦ (f' i).comp ⟨ιn n, hιn n⟩)
    let h : C(K, ℝ) := iterFeller S t' (fun i ↦ (f' i).comp ⟨ι, hι⟩)
    obtain ⟨g, hg⟩ := exists_continuousMap_comp_eq_of_inj hι hι_inj ((f 0).comp ⟨ι, hι⟩ * h)
    obtain ⟨δ₁, hδ₁, N₁, hN₁⟩ := ih t' f' (ε / (6 * (‖f 0‖ + 1))) (by positivity)
    obtain ⟨δ₂, hδ₂, hδ₂_uc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (f 0).continuous)
      (ε / (6 * (‖h‖ + 1))) (by positivity)
    obtain ⟨δ₃, hδ₃, hδ₃_uc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / 6) (by positivity)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (hprox (min δ₁ (min δ₂ δ₃)) (lt_min hδ₁ (lt_min hδ₂ hδ₃)))
    have hclose : ∀ n ≥ max N₁ N₂,
        ‖(f 0).comp ⟨ιn n, hιn n⟩ * hn n - g.comp ⟨ιn n, hιn n⟩‖ ≤ ε / 2 := fun n hn_ge ↦
      (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ by
        obtain ⟨y, hy⟩ := hN₂ n (le_of_max_le_right hn_ge) x
        have h1 := hN₁ n (le_of_max_le_left hn_ge) x y (lt_of_lt_of_le hy (min_le_left _ _))
        have h2 : |f 0 (ιn n x) - f 0 (ι y)| < ε / (6 * (‖h‖ + 1)) := by
          simpa [Real.dist_eq] using
            hδ₂_uc (lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_left _ _)))
        have h3 : |g (ιn n x) - g (ι y)| < ε / 6 := by
          simpa [Real.dist_eq] using
            hδ₃_uc (lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_right _ _)))
        have hgy : g (ι y) = f 0 (ι y) * h y := by simpa using ContinuousMap.congr_fun hg y
        have hf0x : |f 0 (ιn n x)| ≤ ‖f 0‖ := by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f 0) (ιn n x)
        have hhy : |h y| ≤ ‖h‖ := by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm h y
        have ht1 : |f 0 (ιn n x) * (hn n x - h y)| < ε / 6 := by
          rw [abs_mul]
          refine (mul_le_mul hf0x h1.le (abs_nonneg _) (norm_nonneg _)).trans_lt ?_
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [norm_nonneg (f 0)]
        have ht2 : |(f 0 (ιn n x) - f 0 (ι y)) * h y| < ε / 6 := by
          rw [abs_mul]
          refine (mul_le_mul h2.le hhy (abs_nonneg _) (by positivity)).trans_lt ?_
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [norm_nonneg h]
        rw [Real.norm_eq_abs]
        change |f 0 (ιn n x) * hn n x - g (ιn n x)| ≤ ε / 2
        have htri := abs_tri3 (f 0 (ιn n x) * hn n x) (f 0 (ιn n x) * h y)
          (f 0 (ι y) * h y) (g (ιn n x))
        rw [← mul_sub, ← sub_mul, ← hgy, abs_sub_comm (g (ι y))] at htri; linarith
    obtain ⟨δ, hδ, N₃, hN₃⟩ := hsg g (t 0) (ε / 2) (by positivity)
    refine ⟨δ, hδ, max (max N₁ N₂) N₃, fun n hn_ge x y hxy ↦ ?_⟩
    rw [iterFeller_succ, iterFeller_succ]
    change |Sn n (t 0) ((f 0).comp ⟨ιn n, hιn n⟩ * hn n) x - S (t 0) ((f 0).comp ⟨ι, hι⟩ * h) y| < ε
    rw [← hg]
    have h1 : |Sn n (t 0) ((f 0).comp ⟨ιn n, hιn n⟩ * hn n) x -
        Sn n (t 0) (g.comp ⟨ιn n, hιn n⟩) x| ≤ ε / 2 := by
      have hpt : |Sn n (t 0) ((f 0).comp ⟨ιn n, hιn n⟩ * hn n) x -
          Sn n (t 0) (g.comp ⟨ιn n, hιn n⟩) x| ≤
          ‖Sn n (t 0) ((f 0).comp ⟨ιn n, hιn n⟩ * hn n - g.comp ⟨ιn n, hιn n⟩)‖ := by
        simpa [map_sub, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm
          (Sn n (t 0) ((f 0).comp ⟨ιn n, hιn n⟩ * hn n - g.comp ⟨ιn n, hιn n⟩)) x
      have hle := ContinuousLinearMap.le_opNorm (Sn n (t 0))
        ((f 0).comp ⟨ιn n, hιn n⟩ * hn n - g.comp ⟨ιn n, hιn n⟩)
      have hc : ‖Sn n (t 0)‖ ≤ 1 := (Sn n).contracting (t 0)
      have hcl := hclose n (le_of_max_le_left hn_ge)
      have hnn := norm_nonneg ((f 0).comp ⟨ιn n, hιn n⟩ * hn n - g.comp ⟨ιn n, hιn n⟩)
      exact hpt.trans (hle.trans (by nlinarith))
    have h2 := hN₃ n (le_of_max_le_right hn_ge) (t 0) le_rfl x y hxy
    linarith [abs_sub_le (Sn n (t 0) ((f 0).comp ⟨ιn n, hιn n⟩ * hn n) x)
      (Sn n (t 0) (g.comp ⟨ιn n, hιn n⟩) x) (S (t 0) (g.comp ⟨ι, hι⟩) y)]

private def nonnegProdSet (Z : Type u₃) [MetricSpace Z] (m : ℕ) : Set C(Fin m → Z, ℝ) :=
  {F | ∃ f : Fin m → C(Z, ℝ), (∀ i z, 0 ≤ f i z) ∧ ∀ y : Fin m → Z, F y = ∏ i, f i (y i)}

private def nonnegProdSubalgebra (Z : Type u₃) [MetricSpace Z] (m : ℕ) :
    Subalgebra ℝ C(Fin m → Z, ℝ) where
  carrier := (Submodule.span ℝ (nonnegProdSet Z m) : Set C(Fin m → Z, ℝ))
  mul_mem' {a b} ha hb := by
    refine Submodule.span_induction (p := fun x _ ↦
        x * b ∈ Submodule.span ℝ (nonnegProdSet Z m)) ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact Submodule.add_mem _ h1 h2)
      (fun c _ _ h1 ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h1) ha
    rintro x ⟨fx, hfx, hx⟩
    refine Submodule.span_induction (p := fun y _ ↦
        x * y ∈ Submodule.span ℝ (nonnegProdSet Z m)) ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact Submodule.add_mem _ h1 h2)
      (fun c _ _ h1 ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1) hb
    rintro y ⟨fy, hfy, hy⟩
    exact Submodule.subset_span ⟨fun i ↦ fx i * fy i, fun i z ↦ mul_nonneg (hfx i z) (hfy i z),
      fun p ↦ by simp [hx p, hy p, Finset.prod_mul_distrib]⟩
  one_mem' := Submodule.subset_span ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one, fun _ ↦ by simp⟩
  add_mem' ha hb := Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' c := by
    simpa [Algebra.algebraMap_eq_smul_one] using
      Submodule.smul_mem (Submodule.span ℝ (nonnegProdSet Z m)) c
        (Submodule.subset_span (show (1 : C(Fin m → Z, ℝ)) ∈ nonnegProdSet Z m from
          ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one, fun _ ↦ by simp⟩))

private lemma nonnegProdSubalgebra_separatesPoints (Z : Type u₃) [MetricSpace Z] (m : ℕ) :
    (nonnegProdSubalgebra Z m).SeparatesPoints := by
  classical
  intro x y hxy
  have ⟨i₀, hi₀⟩ : ∃ i : Fin m, x i ≠ y i := by by_contra h; push Not at h; exact hxy (funext h)
  let dFun : C(Z, ℝ) := ⟨fun z ↦ dist z (x i₀), continuous_id.dist continuous_const⟩
  let f : Fin m → C(Z, ℝ) := fun i ↦ if i = i₀ then dFun else 1
  let F : C(Fin m → Z, ℝ) := ⟨fun p ↦ ∏ i : Fin m, f i (p i), by fun_prop⟩
  refine ⟨F, ⟨F, Submodule.subset_span ⟨f, fun i z ↦ by
    dsimp only [f]; split_ifs; exacts [dist_nonneg, zero_le_one], fun _ ↦ rfl⟩, rfl⟩, ?_⟩
  have hFx : F x = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [f, dFun])
  have hFy : F y = dist (y i₀) (x i₀) := by
    change ∏ i : Fin m, f i (y i) = dist (y i₀) (x i₀)
    rw [Finset.prod_eq_single i₀ (fun i _ hi ↦ by simp [f, hi])
      (fun h ↦ (h (Finset.mem_univ i₀)).elim)]; simp [f, dFun]
  rw [hFx, hFy]; exact (dist_pos.mpr hi₀.symm).ne

private lemma abs_integral_sub_lt_of_norm {Ω : Type*} [MeasurableSpace Ω] {Z : Type u₃}
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] {m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Fin m → Z} (hX : Measurable X)
    {F G : C(Fin m → Z, ℝ)} {ε : ℝ} (hFG : ‖F - G‖ < ε) :
    |∫ ω, F (X ω) ∂μ - ∫ ω, G (X ω) ∂μ| < ε := by
  have hi : ∀ H : C(Fin m → Z, ℝ), Integrable (fun ω ↦ H (X ω)) μ := fun H ↦
    Integrable.of_bound (H.continuous.measurable.comp hX).aestronglyMeasurable ‖H‖
      (Eventually.of_forall fun ω ↦ ContinuousMap.norm_coe_le_norm H (X ω))
  rw [← integral_sub (hi F) (hi G)]
  have hle := norm_integral_le_of_norm_le_const (C := ‖F - G‖) (f := fun ω ↦ F (X ω) - G (X ω))
    (μ := μ) (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (F - G) (X ω))
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one, Real.norm_eq_abs] at hle
  exact hle.trans_lt hFG

private lemma fidi_tendstoInDistribution
    {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)] [∀ n, CompactSpace (Kn n)]
    [∀ n, MeasurableSpace (Kn n)] [∀ n, BorelSpace (Kn n)]
    {K : Type u₂} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    {Z : Type u₃} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ιn : ∀ n, Kn n → Z} (hιn : ∀ n, Continuous (ιn n))
    {ι : K → Z} (hι : Continuous ι) (hι_inj : Function.Injective ι)
    (Sn : ∀ n, TauCeti.Semigroups.ContractionSemigroup C(Kn n, ℝ))
    (hposn : ∀ n (t : ℝ≥0) (g : C(Kn n, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ Sn n t g x)
    (hconsn : ∀ n (t : ℝ≥0), Sn n t 1 = 1)
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (hcons : ∀ t : ℝ≥0, S t 1 = 1) (ρn : ∀ n, Kn n) (ρ : K)
    (hρ : Tendsto (fun n ↦ ιn n (ρn n)) atTop (𝓝 (ι ρ)))
    (hprox : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : Kn n, ∃ y : K, dist (ιn n x) (ι y) < ε)
    (hsg : ∀ (g : C(Z, ℝ)) (T : ℝ≥0) (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T, ∀ (x : Kn n) (y : K), dist (ιn n x) (ι y) < δ →
        |Sn n t (g.comp ⟨ιn n, hιn n⟩) x - S t (g.comp ⟨ι, hι⟩) y| < ε)
    (m : ℕ) (t : Fin m → ℝ≥0) :
    TendstoInDistribution
      (fun n (ω : SkorokhodSpace (Kn n)) i ↦ SkorokhodSpace.map (ιn n) (hιn n) ω (t i)) atTop
      (fun (ω : SkorokhodSpace K) i ↦ SkorokhodSpace.map ι hι ω (t i))
      (fun n ↦ compactFellerPathLaw (Sn n) (hposn n) (hconsn n) (ρn n))
      (compactFellerPathLaw S hpos hcons ρ) := by
  have hm_n : ∀ (n : ℕ) (u : Fin m → ℝ≥0),
      Measurable (fun (ω : SkorokhodSpace (Kn n)) i ↦ ιn n (ω (u i))) := fun n u ↦
    measurable_pi_iff.mpr fun i ↦ (hιn n).measurable.comp (eval_meas (u i))
  have hm_lim : ∀ u : Fin m → ℝ≥0, Measurable (fun (ω : SkorokhodSpace K) i ↦ ι (ω (u i))) :=
    fun u ↦ measurable_pi_iff.mpr fun i ↦ hι.measurable.comp (eval_meas (u i))
  simp_rw [SkorokhodSpace.map_apply]
  rw [MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (hm_n n t).aemeasurable) (hm_lim t).aemeasurable]
  intro g
  let σ : Equiv.Perm (Fin m) := Tuple.sort t
  let u : Fin m → ℝ≥0 := t ∘ σ
  have hu : Monotone u := Tuple.monotone_sort t
  let G : C(Fin m → Z, ℝ) := ⟨fun y ↦ g (fun i ↦ y (σ.symm i)),
    g.continuous.comp (continuous_pi fun i ↦ continuous_apply (σ.symm i))⟩
  let Pn := fun n ↦ compactFellerPathLaw (Sn n) (hposn n) (hconsn n) (ρn n)
  let P := compactFellerPathLaw S hpos hcons ρ
  have hi_n : ∀ (n : ℕ) (F : C(Fin m → Z, ℝ)),
      Integrable (fun ω ↦ F (fun i ↦ ιn n (ω (u i)))) (Pn n) := fun n F ↦
    Integrable.of_bound (F.continuous.measurable.comp (hm_n n u)).aestronglyMeasurable ‖F‖
      (Eventually.of_forall fun ω ↦ ContinuousMap.norm_coe_le_norm F _)
  have hi_lim : ∀ F : C(Fin m → Z, ℝ), Integrable (fun ω ↦ F (fun i ↦ ι (ω (u i)))) P := fun F ↦
    Integrable.of_bound (F.continuous.measurable.comp (hm_lim u)).aestronglyMeasurable ‖F‖
      (Eventually.of_forall fun ω ↦ ContinuousMap.norm_coe_le_norm F _)
  have hsub : ∀ F ∈ nonnegProdSubalgebra Z m,
      Tendsto (fun n ↦ ∫ ω, F (fun i ↦ ιn n (ω (u i))) ∂(Pn n)) atTop
        (𝓝 (∫ ω, F (fun i ↦ ι (ω (u i))) ∂P)) := fun F hF ↦ by
    refine Submodule.span_induction (p := fun F _ ↦
        Tendsto (fun n ↦ ∫ ω, F (fun i ↦ ιn n (ω (u i))) ∂(Pn n)) atTop
          (𝓝 (∫ ω, F (fun i ↦ ι (ω (u i))) ∂P))) ?_ (by simp) ?_ ?_ hF
    · rintro F ⟨f, hf, hF⟩
      have hEn : ∀ n, ∫ ω, F (fun i ↦ ιn n (ω (u i))) ∂(Pn n) =
          iterFeller (Sn n) u (fun i ↦ (f i).comp ⟨ιn n, hιn n⟩) (ρn n) := fun n ↦ by
        simpa [hF] using integral_prod_compactFellerPathLaw (Sn n) (hposn n) (hconsn n) (ρn n) u hu
          (fun i ↦ (f i).comp ⟨ιn n, hιn n⟩) (fun i x ↦ hf i (ιn n x))
      have hEl : ∫ ω, F (fun i ↦ ι (ω (u i))) ∂P =
          iterFeller S u (fun i ↦ (f i).comp ⟨ι, hι⟩) ρ := by
        simpa [hF] using integral_prod_compactFellerPathLaw S hpos hcons ρ u hu
          (fun i ↦ (f i).comp ⟨ι, hι⟩) (fun i y ↦ hf i (ι y))
      simp_rw [hEn, hEl]; rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨δ, hδ, N₁, hN₁⟩ :=
        iterFeller_tendsto_of_semigroup hιn hι hι_inj Sn S hprox hsg u f ε hε
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hρ) δ hδ)
      exact ⟨max N₁ N₂, fun n hn ↦ by
        rw [Real.dist_eq]
        exact hN₁ n (le_of_max_le_left hn) (ρn n) ρ (hN₂ n (le_of_max_le_right hn))⟩
    · intro F₁ F₂ _ _ h1 h2
      simpa only [ContinuousMap.add_apply, integral_add (hi_n _ F₁) (hi_n _ F₂),
        integral_add (hi_lim F₁) (hi_lim F₂)] using h1.add h2
    · intro c F₁ _ h1
      simpa only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul] using h1.const_mul c
  have hdense : Dense (nonnegProdSubalgebra Z m : Set C(Fin m → Z, ℝ)) := fun F ↦
    ((ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
      (nonnegProdSubalgebra Z m) (nonnegProdSubalgebra_separatesPoints Z m)).ge trivial :
      F ∈ (nonnegProdSubalgebra Z m).topologicalClosure)
  have hlim_G : Tendsto (fun n ↦ ∫ ω, G (fun i ↦ ιn n (ω (u i))) ∂(Pn n)) atTop
      (𝓝 (∫ ω, G (fun i ↦ ι (ω (u i))) ∂P)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨F, hF_close, hF_mem⟩ := Metric.dense_iff.mp hdense G (ε / 3) (by positivity)
    rw [Metric.mem_ball, dist_eq_norm] at hF_close
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hsub F hF_mem) (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq]
    have hd_n := abs_integral_sub_lt_of_norm (hm_n n u) (μ := Pn n) (norm_sub_rev F G ▸ hF_close)
    have hd_l := abs_integral_sub_lt_of_norm (hm_lim u) (μ := P) hF_close
    have hmid : |∫ ω, F (fun i ↦ ιn n (ω (u i))) ∂(Pn n) - ∫ ω, F (fun i ↦ ι (ω (u i))) ∂P| <
        ε / 3 := by simpa [Real.dist_eq] using hN n hn
    linarith [abs_tri3 (∫ ω, G (fun i ↦ ιn n (ω (u i))) ∂(Pn n))
      (∫ ω, F (fun i ↦ ιn n (ω (u i))) ∂(Pn n))
      (∫ ω, F (fun i ↦ ι (ω (u i))) ∂P) (∫ ω, G (fun i ↦ ι (ω (u i))) ∂P)]
  have hEn : ∀ n, ∫ ω, G (fun i ↦ ιn n (ω (u i))) ∂(Pn n) =
      ∫ ω, g (fun i ↦ ιn n (ω (t i))) ∂(Pn n) := fun n ↦
    integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [G, u])
  have hEl : ∫ ω, G (fun i ↦ ι (ω (u i))) ∂P = ∫ ω, g (fun i ↦ ι (ω (t i))) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [G, u])
  simpa only [hEn, hEl] using hlim_G

end FiniteDim

/-! ### Section 2: Uniform small-time displacement bound -/

section SmallTimeBound

private lemma stronglyContinuous_ball_zero {X : Type*} [MetricSpace X] [CompactSpace X]
    (T₀ : TauCeti.Semigroups.ContractionSemigroup C(X, ℝ)) (g : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ≥0, 0 < θ ∧ ∀ h ≤ θ, ‖T₀ h g - g‖ < ε := by
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.mp
    (T₀.toStronglyContinuousSemigroup.continuousAt_zero' g) ε hε
  refine ⟨Real.toNNReal (δ / 2), Real.toNNReal_pos.mpr (by positivity), fun h hh ↦ ?_⟩
  have hhδ : dist h 0 < δ := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg h)]
    have hle : (h : ℝ) ≤ (Real.toNNReal (δ / 2) : ℝ) := NNReal.coe_le_coe.mpr hh
    rw [Real.coe_toNNReal _ (by positivity)] at hle; linarith
  have hb : dist (T₀ h g) (T₀.toFun 0 g) < ε := hδb hhδ
  have h0 : T₀.toFun 0 g = g := by rw [T₀.map_zero']; rfl
  rwa [h0, dist_eq_norm] at hb

private lemma exists_smallTime_displacement_bound
    {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)] [∀ n, CompactSpace (Kn n)]
    [∀ n, Nonempty (Kn n)] [∀ n, MeasurableSpace (Kn n)] [∀ n, BorelSpace (Kn n)]
    {K : Type u₂} [MetricSpace K] [CompactSpace K]
    {Z : Type u₃} [MetricSpace Z] [CompactSpace Z]
    {ιn : ∀ n, Kn n → Z} (hιn : ∀ n, Continuous (ιn n)) {ι : K → Z} (hι : Continuous ι)
    (Sn : ∀ n, TauCeti.Semigroups.ContractionSemigroup C(Kn n, ℝ))
    (hposn : ∀ n (t : ℝ≥0) (g : C(Kn n, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ Sn n t g x)
    (hconsn : ∀ n (t : ℝ≥0), Sn n t 1 = 1)
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hprox : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : Kn n, ∃ y : K, dist (ιn n x) (ι y) < ε)
    (hsg : ∀ (g : C(Z, ℝ)) (T : ℝ≥0) (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T, ∀ (x : Kn n) (y : K), dist (ιn n x) (ι y) < δ →
        |Sn n t (g.comp ⟨ιn n, hιn n⟩) x - S t (g.comp ⟨ι, hι⟩) y| < ε)
    {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ θ : ℝ≥0, 0 < θ ∧ ∀ (n : ℕ) (x : Kn n) (h : ℝ≥0), h ≤ θ →
      compactFellerPathLaw (Sn n) (hposn n) (hconsn n) x
        {ω : SkorokhodSpace (Kn n) | r < dist (ιn n (ω h)) (ιn n x)} ≤ ENNReal.ofReal η := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun z : Z ↦ Metric.ball z (r / 4)) (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by positivity)⟩)
  let φ : Z → C(Z, ℝ) := fun z₀ ↦
    ⟨fun z ↦ max 0 (min 1 (2 - (4 / r) * dist z z₀)), by fun_prop⟩
  have hφ_le_one : ∀ z₀ z, φ z₀ z ≤ 1 := fun _ _ ↦ max_le zero_le_one (min_le_left _ _)
  have hφ_eq_one : ∀ z₀ z, dist z z₀ < r / 4 → φ z₀ z = 1 := fun z₀ z hz ↦ by
    change max 0 (min 1 (2 - (4 / r) * dist z z₀)) = 1
    have : (4 / r) * dist z z₀ < 1 := by rw [div_mul_eq_mul_div, div_lt_one hr]; linarith
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hφ_eq_zero : ∀ z₀ z, r / 2 ≤ dist z z₀ → φ z₀ z = 0 := fun z₀ z hz ↦ by
    change max 0 (min 1 (2 - (4 / r) * dist z z₀)) = 0
    have : 2 ≤ (4 / r) * dist z z₀ := by rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have htail_one : ∀ z₀ : Z, ∃ (N : ℕ) (θ : ℝ≥0), 0 < θ ∧
      ∀ n ≥ N, ∀ (x : Kn n) (h : ℝ≥0), h ≤ θ →
        |Sn n h ((φ z₀).comp ⟨ιn n, hιn n⟩) x - φ z₀ (ιn n x)| < η := fun z₀ ↦ by
    obtain ⟨δ₁, hδ₁, N₁, hN₁⟩ := hsg (φ z₀) 1 (η / 3) (by positivity)
    obtain ⟨δ₂, hδ₂, hδ₂_uc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (φ z₀).continuous) (η / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hprox (min δ₁ δ₂) (lt_min hδ₁ hδ₂))
    obtain ⟨θ₀, hθ₀_pos, hθ₀⟩ :=
      stronglyContinuous_ball_zero S ((φ z₀).comp ⟨ι, hι⟩) (by positivity : 0 < η / 3)
    refine ⟨max N₁ N₂, min 1 θ₀, lt_min one_pos hθ₀_pos, fun n hn x h hh ↦ ?_⟩
    obtain ⟨y, hy⟩ := hN₂ n (le_of_max_le_right hn) x
    have h1 := hN₁ n (le_of_max_le_left hn) h (hh.trans (min_le_left _ _)) x y
      (lt_of_lt_of_le hy (min_le_left _ _))
    have h2 : |S h ((φ z₀).comp ⟨ι, hι⟩) y - φ z₀ (ι y)| < η / 3 := by
      have h2_le : |S h ((φ z₀).comp ⟨ι, hι⟩) y - φ z₀ (ι y)| ≤
          ‖S h ((φ z₀).comp ⟨ι, hι⟩) - (φ z₀).comp ⟨ι, hι⟩‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm
          (S h ((φ z₀).comp ⟨ι, hι⟩) - (φ z₀).comp ⟨ι, hι⟩) y
      exact h2_le.trans_lt (hθ₀ h (hh.trans (min_le_right _ _)))
    have h3 : |φ z₀ (ιn n x) - φ z₀ (ι y)| < η / 3 := by
      simpa [Real.dist_eq] using hδ₂_uc (lt_of_lt_of_le hy (min_le_right _ _))
    have htri := abs_tri3 (Sn n h ((φ z₀).comp ⟨ιn n, hιn n⟩) x)
      (S h ((φ z₀).comp ⟨ι, hι⟩) y) (φ z₀ (ι y)) (φ z₀ (ιn n x))
    rw [abs_sub_comm (φ z₀ (ι y))] at htri; linarith
  choose Ns θs hθs_pos hθs_bd using htail_one
  choose θf hθf_pos hθf_bd using fun (n : ℕ) (z₀ : Z) ↦
    stronglyContinuous_ball_zero (Sn n) ((φ z₀).comp ⟨ιn n, hιn n⟩) hη
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀⟩ := ‹∀ n, Nonempty (Kn n)› 0
    rcases Set.mem_iUnion.mp (hs (Set.mem_univ (ιn 0 x₀))) with ⟨z, hz⟩
    exact ⟨z, (Set.mem_iUnion.mp hz).1⟩
  let N₀ : ℕ := s.sup Ns
  let θ_tail : ℝ≥0 := s.inf' hs_ne θs
  have hθ_tail_pos : 0 < θ_tail := (Finset.lt_inf'_iff hs_ne).mpr fun z _ ↦ hθs_pos z
  let pairs : Finset (ℕ × Z) := (Finset.range N₀) ×ˢ s
  let θ_all : ℝ≥0 :=
    if hp : pairs.Nonempty then min θ_tail (pairs.inf' hp fun p ↦ θf p.1 p.2) else θ_tail
  have hθ_all_pos : 0 < θ_all := by
    dsimp only [θ_all]; split_ifs with hp
    · exact lt_min hθ_tail_pos ((Finset.lt_inf'_iff hp).mpr fun p _ ↦ hθf_pos p.1 p.2)
    · exact hθ_tail_pos
  refine ⟨θ_all, hθ_all_pos, fun n x h hh ↦ ?_⟩
  have hmem : ιn n x ∈ ⋃ z ∈ s, Metric.ball z (r / 4) := hs (Set.mem_univ _)
  simp only [Set.mem_iUnion, Metric.mem_ball] at hmem; rcases hmem with ⟨z₀, hz₀, hxz₀⟩
  have hdiff_lt : |Sn n h ((φ z₀).comp ⟨ιn n, hιn n⟩) x - φ z₀ (ιn n x)| < η := by
    by_cases hn : N₀ ≤ n
    · have hθ_le : θ_all ≤ θ_tail := by
        dsimp only [θ_all]; split_ifs; exacts [min_le_left _ _, le_rfl]
      exact hθs_bd z₀ n ((Finset.le_sup (f := Ns) hz₀).trans hn) x h
        (hh.trans (hθ_le.trans (Finset.inf'_le θs hz₀)))
    · have hp_mem : (n, z₀) ∈ pairs :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (not_le.mp hn), hz₀⟩
      have hθ_le : θ_all ≤ θf n z₀ := by
        dsimp only [θ_all]; rw [dite_eq_left ⟨(n, z₀), hp_mem⟩]
        exact (min_le_right _ _).trans (Finset.inf'_le (fun p : ℕ × Z ↦ θf p.1 p.2) hp_mem)
      have hle : |Sn n h ((φ z₀).comp ⟨ιn n, hιn n⟩) x - φ z₀ (ιn n x)| ≤
          ‖Sn n h ((φ z₀).comp ⟨ιn n, hιn n⟩) - (φ z₀).comp ⟨ιn n, hιn n⟩‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm
          (Sn n h ((φ z₀).comp ⟨ιn n, hιn n⟩) - (φ z₀).comp ⟨ιn n, hιn n⟩) x
      exact hle.trans_lt (hθf_bd n z₀ h (hh.trans hθ_le))
  let P := compactFellerPathLaw (Sn n) (hposn n) (hconsn n) x
  let E : Set (SkorokhodSpace (Kn n)) := {ω | r < dist (ιn n (ω h)) (ιn n x)}
  have hE_meas : MeasurableSet E :=
    (isOpen_lt continuous_const ((hιn n).dist continuous_const)).measurableSet.preimage
      (eval_meas h)
  have hpt_le : ∀ ω, E.indicator (1 : SkorokhodSpace (Kn n) → ℝ) ω ≤ 1 - φ z₀ (ιn n (ω h)) := by
    intro ω; by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      have htri := dist_triangle (ιn n (ω h)) z₀ (ιn n x)
      rw [dist_comm z₀ (ιn n x)] at htri; change r < dist (ιn n (ω h)) (ιn n x) at hω
      rw [hφ_eq_zero z₀ _ (by linarith), sub_zero]
    · rw [Set.indicator_of_notMem hω]; linarith [hφ_le_one z₀ (ιn n (ω h))]
  have hint_φ : Integrable (fun ω : SkorokhodSpace (Kn n) ↦ φ z₀ (ιn n (ω h))) P :=
    Integrable.of_bound (((φ z₀).comp ⟨ιn n, hιn n⟩).continuous.measurable.comp
      (eval_meas h)).aestronglyMeasurable ‖φ z₀‖
      (Eventually.of_forall fun ω ↦ ContinuousMap.norm_coe_le_norm (φ z₀) (ιn n (ω h)))
  have hint_le : P.real E ≤ 1 - Sn n h ((φ z₀).comp ⟨ιn n, hιn n⟩) x := by
    have h1 := integral_mono ((integrable_const (1 : ℝ)).indicator hE_meas)
      ((integrable_const (1 : ℝ)).sub hint_φ) hpt_le
    change ∫ ω, E.indicator (1 : SkorokhodSpace (Kn n) → ℝ) ω ∂P ≤
      ∫ ω, (1 - φ z₀ (ιn n (ω h))) ∂P at h1
    rw [integral_indicator_one hE_meas, integral_sub (integrable_const _) hint_φ,
      integral_const, smul_eq_mul] at h1
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at h1 ⊢
    have hev : ∫ ω, φ z₀ (ιn n (ω h)) ∂P = Sn n h ((φ z₀).comp ⟨ιn n, hιn n⟩) x := by
      simpa using integral_eval_compactFellerPathLaw (Sn n) (hposn n) (hconsn n) h
        ((φ z₀).comp ⟨ιn n, hιn n⟩) x
    rwa [hev] at h1
  have habs : 1 - Sn n h ((φ z₀).comp ⟨ιn n, hιn n⟩) x ≤
      |Sn n h ((φ z₀).comp ⟨ιn n, hιn n⟩) x - φ z₀ (ιn n x)| := by
    rw [hφ_eq_one z₀ (ιn n x) hxz₀, abs_sub_comm]; exact le_abs_self _
  rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
  simp only [Measure.real] at hint_le
  exact ENNReal.ofReal_le_ofReal (by linarith)

end SmallTimeBound

/-! ### Section 3: Tightness, Prokhorov weak convergence, and non-degenerate witness -/

section MainTheorem

private lemma isTightMeasureSet_compactFellerPathLaw_of_semigroup
    {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)] [∀ n, CompactSpace (Kn n)]
    [∀ n, Nonempty (Kn n)] [∀ n, MeasurableSpace (Kn n)] [∀ n, BorelSpace (Kn n)]
    {K : Type u₂} [MetricSpace K] [CompactSpace K]
    {Z : Type u₃} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ιn : ∀ n, Kn n → Z} (hιn : ∀ n, Continuous (ιn n)) {ι : K → Z} (hι : Continuous ι)
    (Sn : ∀ n, TauCeti.Semigroups.ContractionSemigroup C(Kn n, ℝ))
    (hposn : ∀ n (t : ℝ≥0) (g : C(Kn n, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ Sn n t g x)
    (hconsn : ∀ n (t : ℝ≥0), Sn n t 1 = 1)
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ)) (ρn : ∀ n, Kn n)
    (hprox : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : Kn n, ∃ y : K, dist (ιn n x) (ι y) < ε)
    (hsg : ∀ (g : C(Z, ℝ)) (T : ℝ≥0) (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T, ∀ (x : Kn n) (y : K), dist (ιn n x) (ι y) < δ →
        |Sn n t (g.comp ⟨ιn n, hιn n⟩) x - S t (g.comp ⟨ι, hι⟩) y| < ε) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      (compactFellerPathLaw (Sn n) (hposn n) (hconsn n) (ρn n)).map
        (SkorokhodSpace.map (ιn n) (hιn n))) := by
  rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro η hη
  have ⟨η₀, hη₀_pos, hη₀_le⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ ENNReal.ofReal η₀ ≤ η := by
    by_cases htop : η = ⊤
    · exact ⟨1, one_pos, by simp [htop]⟩
    · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
  have hcell : ∀ N k : ℕ, ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ n : ℕ, compactFellerPathLaw (Sn n) (hposn n) (hconsn n) (ρn n)
        {ω : SkorokhodSpace (Kn n) | ¬ ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
          SkorokhodSpace.skorokhodStepModulusAt (SkorokhodSpace.map (ιn n) (hιn n) ω) T (δ : ℝ) ≤
            1 / ((k : ℝ) + 1)} ≤ ENNReal.ofReal (η₀ / (2 : ℝ) ^ (N + k + 2)) := by
    intro N k
    let r : ℝ := 1 / (2 * ((k : ℝ) + 1)); have hr : 0 < r := by positivity
    let η_cell : ℝ := η₀ / (2 : ℝ) ^ (N + k + 2); have hη_cell : 0 < η_cell := by positivity
    obtain ⟨θ₀, hθ₀_pos, hθ₀_bd⟩ := exists_smallTime_displacement_bound hιn hι Sn hposn hconsn S
      hprox hsg (r := r / 3) (η := 1 / 8) (by positivity) (by norm_num)
    let θ : ℝ≥0 := min (θ₀ / 2) (1 / 8)
    have hθ_pos : 0 < θ := lt_min (div_pos hθ₀_pos two_pos) (by norm_num)
    have hθ_small : (θ : ℝ) < 1 / 4 := by
      have : (θ : ℝ) ≤ 1 / 8 := by exact_mod_cast min_le_right (θ₀ / 2) (1 / 8)
      linarith
    have h2θ_le : 2 * θ ≤ θ₀ := NNReal.coe_le_coe.mp (by
      have : (θ : ℝ) ≤ (θ₀ : ℝ) / 2 := by exact_mod_cast min_le_left (θ₀ / 2) (1 / 8)
      rw [NNReal.coe_mul, NNReal.coe_ofNat]; linarith)
    have hlim_pow : Tendsto (fun M : ℕ ↦
        Real.exp (((N : ℝ) + 1 / 2) / (θ : ℝ)) * (3 / 4 : ℝ) ^ M) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (3 / 4 : ℝ) < 1)).const_mul (Real.exp (((N : ℝ) + 1 / 2) / (θ : ℝ)))
    obtain ⟨M₀, hM₀⟩ := (hlim_pow.eventually
      (gt_mem_nhds (by positivity : 0 < η_cell / 2))).exists_forall_of_atTop
    let M : ℕ := max M₀ 1; have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨δ₀, hδ₀_pos, hδ₀_bd⟩ := exists_smallTime_displacement_bound hιn hι Sn hposn hconsn S
      hprox hsg (r := r / 3) (η := η_cell / (4 * (M : ℝ))) (by positivity) (by positivity)
    let δ : ℝ≥0 := min (δ₀ / 2) (1 / 8)
    have hδ_pos : 0 < δ := lt_min (div_pos hδ₀_pos two_pos) (by norm_num)
    have hδ_small : (δ : ℝ) < 1 / 4 := by
      have : (δ : ℝ) ≤ 1 / 8 := by exact_mod_cast min_le_right (δ₀ / 2) (1 / 8)
      linarith
    have h2δ_le : 2 * δ ≤ δ₀ := NNReal.coe_le_coe.mp (by
      have : (δ : ℝ) ≤ (δ₀ : ℝ) / 2 := by exact_mod_cast min_le_left (δ₀ / 2) (1 / 8)
      rw [NNReal.coe_mul, NNReal.coe_ofNat]; linarith)
    refine ⟨δ, hδ_pos, fun n ↦ ?_⟩
    have hαθ : ∀ x : Kn n, compactFellerPathLaw (Sn n) (hposn n) (hconsn n) x
        {ω | ∃ s ≤ 2 * θ, r < dist (ιn n (ω s)) (ιn n (ω 0))} ≤ ENNReal.ofReal (1 / 4) := fun x ↦ by
      have h1 := compactFellerPathLaw_sup_dist_le_of_step (hιn n) (Sn n) (hposn n) (hconsn n) hr
        (by norm_num : (0 : ℝ) ≤ 1 / 8) (2 * θ) (fun y h hh ↦ hθ₀_bd n y h (hh.trans h2θ_le)) x
      rwa [show (2 : ℝ) * (1 / 8) = 1 / 4 by norm_num] at h1
    have hαδ : ∀ x : Kn n, compactFellerPathLaw (Sn n) (hposn n) (hconsn n) x
        {ω | ∃ s ≤ 2 * δ, r < dist (ιn n (ω s)) (ιn n (ω 0))} ≤
          ENNReal.ofReal (η_cell / (2 * (M : ℝ))) := fun x ↦ by
      have h1 := compactFellerPathLaw_sup_dist_le_of_step (hιn n) (Sn n) (hposn n) (hconsn n) hr
        (by positivity) (2 * δ) (fun y h hh ↦ hδ₀_bd n y h (hh.trans h2δ_le)) x
      rwa [show 2 * (η_cell / (4 * (M : ℝ))) = η_cell / (2 * (M : ℝ)) by ring] at h1
    have hstep_bd := compactFellerPathLaw_not_exists_stepModulus_le (hιn n) (Sn n) (hposn n)
      (hconsn n) hr N M hθ_pos hθ_small hαθ hδ_pos hδ_small hαδ (ρn n)
    have h2r : 2 * r = 1 / ((k : ℝ) + 1) := by dsimp only [r]; field_simp
    rw [h2r] at hstep_bd
    have hM_term : ENNReal.ofReal (Real.exp (((N : ℝ) + 1 / 2) / (θ : ℝ))) *
        (ENNReal.ofReal (3 / 4)) ^ M ≤ ENNReal.ofReal (η_cell / 2) := by
      rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hM₀ M (le_max_left _ _)).le
    have hgap_term : (M : ℝ≥0∞) * ENNReal.ofReal (η_cell / (2 * (M : ℝ))) =
        ENNReal.ofReal (η_cell / 2) := by
      rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
      congr 1; have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'; field_simp [hMne]
    calc compactFellerPathLaw (Sn n) (hposn n) (hconsn n) (ρn n)
            {ω | ¬ ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
              SkorokhodSpace.skorokhodStepModulusAt (SkorokhodSpace.map (ιn n) (hιn n) ω) T
                (δ : ℝ) ≤ 1 / ((k : ℝ) + 1)}
        ≤ ENNReal.ofReal (Real.exp (((N : ℝ) + 1 / 2) / (θ : ℝ))) * (ENNReal.ofReal (3 / 4)) ^ M +
            (M : ℝ≥0∞) * ENNReal.ofReal (η_cell / (2 * (M : ℝ))) := hstep_bd
      _ ≤ ENNReal.ofReal (η_cell / 2) + ENNReal.ofReal (η_cell / 2) := by
          rw [hgap_term]; gcongr
      _ = ENNReal.ofReal η_cell := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  choose δ hδ_pos hδ_bd using hcell
  let A : Set (SkorokhodSpace Z) := {x : SkorokhodSpace Z | ∀ N : ℕ,
    (∀ t ≤ (N : ℝ≥0), x t ∈ (Set.univ : Set Z)) ∧
      ∀ k : ℕ, ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
        SkorokhodSpace.skorokhodStepModulusAt x T (δ N k : ℝ) ≤ 1 / ((k : ℝ) + 1)}
  refine ⟨closure A, SkorokhodSpace.isCompact_closure_of_compact_eval_and_exists_stepModulus
    (fun _ ↦ Set.univ) (fun _ ↦ isCompact_univ) (fun N k ↦ (δ N k : ℝ))
    (fun N k ↦ hδ_pos N k), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hmap_m : Measurable (SkorokhodSpace.map (ιn n) (hιn n)) :=
    SkorokhodSpace.measurable_iff_forall_eval.mpr fun t ↦ (hιn n).measurable.comp (eval_meas t)
  rw [Measure.map_apply hmap_m isClosed_closure.measurableSet.compl]
  have hpre_sub : (SkorokhodSpace.map (ιn n) (hιn n)) ⁻¹' (closure A)ᶜ ⊆
      ⋃ N : ℕ, ⋃ k : ℕ, {ω : SkorokhodSpace (Kn n) |
        ¬ ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
          SkorokhodSpace.skorokhodStepModulusAt (SkorokhodSpace.map (ιn n) (hιn n) ω) T
            (δ N k : ℝ) ≤ 1 / ((k : ℝ) + 1)} := fun ω hω ↦ by
    have hnotA : SkorokhodSpace.map (ιn n) (hιn n) ω ∉ A := fun hA ↦ hω (subset_closure hA)
    simp only [A, Set.mem_ofPred_eq, Set.mem_univ, implies_true, true_and, not_forall] at hnotA
    rcases hnotA with ⟨N, k, hk⟩; exact Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨k, hk⟩⟩
  have hsum_Nk : (∑' N : ℕ, ∑' k : ℕ, ENNReal.ofReal (η₀ / (2 : ℝ) ^ (N + k + 2))) =
      ENNReal.ofReal η₀ := by
    have hgeom : Summable (fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ j) := by
      simpa [one_div] using summable_geometric_two
    have hinner : ∀ N : ℕ, (∑' k : ℕ, ENNReal.ofReal (η₀ / (2 : ℝ) ^ (N + k + 2))) =
        ENNReal.ofReal (η₀ / (2 : ℝ) ^ (N + 1)) := fun N ↦ by
      have hterm : ∀ k : ℕ, η₀ / (2 : ℝ) ^ (N + k + 2) =
          (η₀ / (2 : ℝ) ^ (N + 2)) * ((2 : ℝ)⁻¹) ^ k := fun k ↦ by
        rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv, ← pow_add]; congr 2; ring
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (by simp_rw [hterm]; exact hgeom.mul_left _)]
      congr 1; simp_rw [hterm]
      rw [tsum_mul_left, tsum_geometric_inv_two, pow_succ, div_mul_eq_div_div,
        div_mul_cancel₀ _ two_ne_zero]
    simp_rw [hinner]
    have hterm2 : ∀ N : ℕ, η₀ / (2 : ℝ) ^ (N + 1) = (η₀ / 2) * ((2 : ℝ)⁻¹) ^ N := fun N ↦ by
      rw [inv_pow, pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv, mul_comm (2 : ℝ)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (by simp_rw [hterm2]; exact hgeom.mul_left _)]
    congr 1; simp_rw [hterm2]; rw [tsum_mul_left, tsum_geometric_inv_two]; ring
  calc compactFellerPathLaw (Sn n) (hposn n) (hconsn n) (ρn n)
          ((SkorokhodSpace.map (ιn n) (hιn n)) ⁻¹' (closure A)ᶜ)
      ≤ compactFellerPathLaw (Sn n) (hposn n) (hconsn n) (ρn n)
          (⋃ N : ℕ, ⋃ k : ℕ, {ω | ¬ ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
            SkorokhodSpace.skorokhodStepModulusAt (SkorokhodSpace.map (ιn n) (hιn n) ω) T
              (δ N k : ℝ) ≤ 1 / ((k : ℝ) + 1)}) := measure_mono hpre_sub
    _ ≤ ∑' N : ℕ, compactFellerPathLaw (Sn n) (hposn n) (hconsn n) (ρn n)
          (⋃ k : ℕ, {ω | ¬ ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
            SkorokhodSpace.skorokhodStepModulusAt (SkorokhodSpace.map (ιn n) (hιn n) ω) T
              (δ N k : ℝ) ≤ 1 / ((k : ℝ) + 1)}) := measure_iUnion_le _
    _ ≤ ∑' N : ℕ, ∑' k : ℕ, ENNReal.ofReal (η₀ / (2 : ℝ) ^ (N + k + 2)) :=
        tsum_le_tsum fun N ↦ (measure_iUnion_le _).trans (tsum_le_tsum fun k ↦ hδ_bd N k n)
    _ = ENNReal.ofReal η₀ := hsum_Nk
    _ ≤ η := hη₀_le

/-- **Uniform tightness on Skorokhod space for compact Feller processes**: uniform ambient
resolvent convergence and Hausdorff proximity of compactly embedded state spaces `Kn n → Z` to
`K ↪ Z` imply uniform tightness in `SkorokhodSpace Z` of the pushed-forward canonical càdlàg path
laws `compactFellerPathLaw`. -/
theorem isTightMeasureSet_compactFellerPathLaw_of_resolvent
    {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)] [∀ n, CompactSpace (Kn n)]
    [∀ n, Nonempty (Kn n)] [∀ n, MeasurableSpace (Kn n)] [∀ n, BorelSpace (Kn n)]
    {K : Type u₂} [MetricSpace K] [CompactSpace K]
    {Z : Type u₃} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ιn : ∀ n, Kn n → Z} (hιn : ∀ n, Continuous (ιn n))
    {ι : K → Z} (hι : Continuous ι) (hι_inj : Function.Injective ι)
    (Sn : ∀ n, TauCeti.Semigroups.ContractionSemigroup C(Kn n, ℝ))
    (hposn : ∀ n (t : ℝ≥0) (g : C(Kn n, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ Sn n t g x)
    (hconsn : ∀ n (t : ℝ≥0), Sn n t 1 = 1)
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ)) (ρn : ∀ n, Kn n)
    (hprox : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : Kn n, ∃ y : K, dist (ιn n x) (ι y) < ε)
    (hres_conv : ∀ (α : ℝ) (hα : 0 < α) (g : C(Z, ℝ)) (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (x : Kn n) (y : K), dist (ιn n x) (ι y) < δ →
        |(Sn n).resolvent α hα (g.comp ⟨ιn n, hιn n⟩) x -
          S.resolvent α hα (g.comp ⟨ι, hι⟩) y| < ε) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      (compactFellerPathLaw (Sn n) (hposn n) (hconsn n) (ρn n)).map
        (SkorokhodSpace.map (ιn n) (hιn n))) :=
  isTightMeasureSet_compactFellerPathLaw_of_semigroup hιn hι Sn hposn hconsn S ρn hprox
    (feller_semigroup_tendsto_of_resolvent hιn hι hι_inj Sn S hprox hres_conv)

/-- **Weak convergence on Skorokhod space for compact Feller processes**: uniform ambient
resolvent convergence, Hausdorff proximity of compactly embedded state spaces `Kn n → Z` to
`K ↪ Z`, and convergence of starting points `ιn n (ρn n) → ι ρ` imply convergence in distribution
on `SkorokhodSpace Z` of the canonical càdlàg path laws `compactFellerPathLaw`. -/
theorem tendstoInDistribution_compactFellerPathLaw_of_resolvent
    {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)] [∀ n, CompactSpace (Kn n)]
    [∀ n, Nonempty (Kn n)] [∀ n, MeasurableSpace (Kn n)] [∀ n, BorelSpace (Kn n)]
    {K : Type u₂} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    {Z : Type u₃} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ιn : ∀ n, Kn n → Z} (hιn : ∀ n, Continuous (ιn n))
    {ι : K → Z} (hι : Continuous ι) (hι_inj : Function.Injective ι)
    (Sn : ∀ n, TauCeti.Semigroups.ContractionSemigroup C(Kn n, ℝ))
    (hposn : ∀ n (t : ℝ≥0) (g : C(Kn n, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ Sn n t g x)
    (hconsn : ∀ n (t : ℝ≥0), Sn n t 1 = 1)
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (hcons : ∀ t : ℝ≥0, S t 1 = 1) (ρn : ∀ n, Kn n) (ρ : K)
    (hρ : Tendsto (fun n ↦ ιn n (ρn n)) atTop (𝓝 (ι ρ)))
    (hprox : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : Kn n, ∃ y : K, dist (ιn n x) (ι y) < ε)
    (hres_conv : ∀ (α : ℝ) (hα : 0 < α) (g : C(Z, ℝ)) (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (x : Kn n) (y : K), dist (ιn n x) (ι y) < δ →
        |(Sn n).resolvent α hα (g.comp ⟨ιn n, hιn n⟩) x -
          S.resolvent α hα (g.comp ⟨ι, hι⟩) y| < ε) :
    TendstoInDistribution
      (fun n ↦ SkorokhodSpace.map (ιn n) (hιn n)) atTop (SkorokhodSpace.map ι hι)
      (fun n ↦ compactFellerPathLaw (Sn n) (hposn n) (hconsn n) (ρn n))
      (compactFellerPathLaw S hpos hcons ρ) := by
  have hsg := feller_semigroup_tendsto_of_resolvent hιn hι hι_inj Sn S hprox hres_conv
  have hWn : ∀ n, AEMeasurable (SkorokhodSpace.map (ιn n) (hιn n))
      (compactFellerPathLaw (Sn n) (hposn n) (hconsn n) (ρn n)) := fun n ↦
    (SkorokhodSpace.measurable_iff_forall_eval.mpr fun t ↦
      (hιn n).measurable.comp (eval_meas t)).aemeasurable
  have hY : AEMeasurable (SkorokhodSpace.map ι hι) (compactFellerPathLaw S hpos hcons ρ) :=
    (SkorokhodSpace.measurable_iff_forall_eval.mpr fun t ↦
      hι.measurable.comp (eval_meas t)).aemeasurable
  exact SkorokhodSpace.tendstoInDistribution_of_isTightMeasureSet_of_fidi hWn hY
    (isTightMeasureSet_compactFellerPathLaw_of_semigroup hιn hι Sn hposn hconsn S ρn hprox hsg)
    (fidi_tendstoInDistribution hιn hι hι_inj Sn hposn hconsn S hpos hcons ρn ρ hρ hprox hsg)

/-- Non-degenerate witness on `[0, 1]`: canonical Feller path laws for the identity semigroup
started from `1 / (n + 2)` are strictly distinct from the law started from `0` for all `n` and
converge in distribution on `SkorokhodSpace [0, 1]` via
`tendstoInDistribution_compactFellerPathLaw_of_resolvent`. -/
private theorem tendstoInDistribution_compactFellerPathLaw_unitInterval_witness :
    let K := Set.Icc (0 : ℝ) 1
    ∃ (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
      (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
      (hcons : ∀ t : ℝ≥0, S t 1 = 1) (ρn : ℕ → K) (ρ : K),
      (∀ n, compactFellerPathLaw S hpos hcons (ρn n) ≠ compactFellerPathLaw S hpos hcons ρ) ∧
      TendstoInDistribution (fun _ (ω : SkorokhodSpace K) ↦ ω) atTop (fun ω ↦ ω)
        (fun n ↦ compactFellerPathLaw S hpos hcons (ρn n))
        (compactFellerPathLaw S hpos hcons ρ) := by
  intro K
  let S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ) :=
    { toFun := fun _ ↦ ContinuousLinearMap.id ℝ C(K, ℝ)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      continuousAt_zero' := fun _ ↦ continuousAt_const
      contracting := fun _ ↦ ContinuousLinearMap.norm_id_le }
  have hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x := fun _ _ hg x ↦ hg x
  have hcons : ∀ t : ℝ≥0, S t 1 = 1 := fun _ ↦ rfl
  let ρn : ℕ → K := fun n ↦ ⟨1 / ((n : ℝ) + 2), by positivity, by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  let ρ : K := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  refine ⟨S, hpos, hcons, ρn, ρ, fun n hEq ↦ ?_, ?_⟩
  · let g : C(K, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    have h1 := integral_eval_compactFellerPathLaw S hpos hcons 0 g (ρn n)
    have h2 := integral_eval_compactFellerPathLaw S hpos hcons 0 g ρ
    rw [hEq, h2] at h1
    have hpos_val : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    change (0 : ℝ) = 1 / ((n : ℝ) + 2) at h1; linarith
  · have hρ : Tendsto ρn atTop (𝓝 ρ) := by
      rw [tendsto_subtype_rng]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [ρn, Function.comp_apply]; push_cast; ring_nf
    have hres_id : ∀ (α : ℝ) (hα : 0 < α) (g : C(K, ℝ)) (x : K),
        S.resolvent α hα g x = α⁻¹ * g x := fun α hα g x ↦ by
      rw [compactFeller_resolvent_eval_eq S α hα g x]
      have hcongr : ∀ s ∈ Set.Ioi (0 : ℝ),
          Real.exp (-(α * s)) * (S.toStronglyContinuousSemigroup.realOperator s g) x =
            Real.exp (-α * s) * g x := fun s _ ↦ by
        rw [S.toStronglyContinuousSemigroup.realOperator_def, S.toStronglyContinuousSemigroup_apply,
          neg_mul]; rfl
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const,
        integral_exp_mul_Ioi (by linarith : -α < 0) 0]
      simp only [mul_zero, Real.exp_zero]; field_simp [hα.ne']
    have hres : ∀ (α : ℝ) (hα : 0 < α) (g : C(K, ℝ)) (ε : ℝ), 0 < ε →
        ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (x y : K), dist x y < δ →
          |S.resolvent α hα (g.comp ⟨id, continuous_id⟩) x -
            S.resolvent α hα (g.comp ⟨id, continuous_id⟩) y| < ε := fun α hα g ε hε ↦ by
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous g.continuous) (α * ε) (by positivity)
      refine ⟨δ, hδ, 0, fun _ _ x y hxy ↦ ?_⟩
      change |S.resolvent α hα g x - S.resolvent α hα g y| < ε
      rw [hres_id, hres_id, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hα)]
      have hxy' : |g x - g y| < α * ε := by simpa [Real.dist_eq] using hδ_uc hxy
      calc α⁻¹ * |g x - g y| < α⁻¹ * (α * ε) := mul_lt_mul_of_pos_left hxy' (inv_pos.mpr hα)
        _ = ε := by field_simp [hα.ne']
    have hconv := tendstoInDistribution_compactFellerPathLaw_of_resolvent
      (Kn := fun _ ↦ K) (K := K) (Z := K)
      (ιn := fun _ ↦ id) (fun _ ↦ continuous_id) (ι := id) continuous_id Function.injective_id
      (fun _ ↦ S) (fun _ ↦ hpos) (fun _ ↦ hcons) S hpos hcons ρn ρ hρ
      (fun ε hε ↦ Eventually.of_forall fun _ x ↦ ⟨x, by simpa using hε⟩) hres
    simpa [funext SkorokhodSpace.map_id] using hconv

end MainTheorem

end PaperLib.ProbabilityTheory
