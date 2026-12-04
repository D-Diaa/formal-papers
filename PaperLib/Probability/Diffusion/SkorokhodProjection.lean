/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.TubularProjection
public import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Deterministic Multidimensional Skorokhod Reflection Map on $C^{2,\alpha}$ Domains
Global pathwise well-posedness, uniform dyadic step convergence, joint compact-open continuity,
stopping causality, and semiflow cocycle identities for the multidimensional Skorokhod reflection
map on open domains satisfying `TauCeti.PDE.HasCkHolderDefiningBoundary 2 α r₀ M Ω`.

## Main definitions
* `PaperLib.ProbabilityTheory.monotonePathStieltjes`,
  `PaperLib.ProbabilityTheory.IsSkorokhodSolution`.
* `PaperLib.ProbabilityTheory.skorokhodMap`, `PaperLib.ProbabilityTheory.skorokhodLocalTime`.

## Main results
* `PaperLib.ProbabilityTheory.IsSkorokhodSolution.unique`,
  `PaperLib.ProbabilityTheory.existsUnique_isSkorokhodSolution`,
  `PaperLib.ProbabilityTheory.isSkorokhodSolution_skorokhodMap`.
* `PaperLib.ProbabilityTheory.tendsto_skorokhodStep_uniformlyOn`,
  `PaperLib.ProbabilityTheory.continuousOn_skorokhodMap`,
  `PaperLib.ProbabilityTheory.continuousOn_skorokhodLocalTime`.
* `PaperLib.ProbabilityTheory.skorokhodMap_pathStop`,
  `PaperLib.ProbabilityTheory.skorokhodMap_pathShift`,
  `PaperLib.ProbabilityTheory.skorokhodLocalTime_pathStop`,
  `PaperLib.ProbabilityTheory.skorokhodLocalTime_pathShift`.

## References
* [P.-L. Lions and A.-S. Sznitman, *Stochastic differential equations with reflecting boundary
  conditions*][lionssznitman1984] (1984), Comm. Pure Appl. Math. 37 (4), 511–537.
* [Y. Saisho, *Stochastic differential equations for multi-dimensional domain with reflecting
  boundary*][saisho1987] (1987), Probab. Theory Related Fields 74 (3), 455–477.

## Tags
Skorokhod map, reflected trajectory, boundary local time, Stieltjes integral, semiflow cocycle
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set
open _root_.ProbabilityTheory TauCeti.PDE
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal Topology
namespace PaperLib.ProbabilityTheory

/-! ### 1. Bounded McShane Normal Extension and Stieltjes Integral Helpers -/
section StieltjesAndNormalHelpers
variable {d : ℕ}
private lemma abs_apply_le_norm (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
private lemma abs_sub_four_le (a b c e f : ℝ) :
    |a - f| ≤ |a - b| + |b - c| + |c - e| + |e - f| := by
  linarith [abs_sub_le a b f, abs_sub_le b c f, abs_sub_le c e f]
private lemma abs_four_sub_le (a b c e : ℝ) : |a - b - c - e| ≤ |a| + |b| + |c| + |e| := by
  linarith [abs_sub (a - b - c) e, abs_sub (a - b) c, abs_sub a b]
private lemma exists_pos_nat_div_lt {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) : ∃ N : ℕ, 1 ≤ N ∧ t /
    (N : ℝ) < δ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t / δ)
  refine ⟨max N₀ 1, le_max_right _ _, ?_⟩
  rcases eq_or_lt_of_le ht with rfl | _
  · rw [zero_div]; exact hδ
  · have hgt : t / δ < ((max N₀ 1 : ℕ) : ℝ) := hN₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ hδ).mp hgt])
/-- Continuous `StieltjesFunction ℝ` extension `r ↦ L (Real.toNNReal r)` of `L : C(ℝ≥0, ℝ)`. -/
@[expose] def monotonePathStieltjes (L : C(ℝ≥0, ℝ)) (hL : Monotone L) : StieltjesFunction ℝ where
  toFun r := L (Real.toNNReal r)
  mono' _ _ hab := hL (Real.toNNReal_mono hab)
  right_continuous' _ := (L.continuous.comp continuous_real_toNNReal).continuousWithinAt
/-- Pointwise evaluation of `monotonePathStieltjes`. -/
@[simp] theorem monotonePathStieltjes_apply (L : C(ℝ≥0, ℝ)) (hL : Monotone L) (r : ℝ) :
    monotonePathStieltjes L hL r = L (Real.toNNReal r) := rfl
private lemma continuous_monotonePathStieltjes (L : C(ℝ≥0, ℝ)) (hL : Monotone L) :
    Continuous (monotonePathStieltjes L hL) := L.continuous.comp continuous_real_toNNReal
private lemma measureReal_Ioc_monotonePathStieltjes (L : C(ℝ≥0, ℝ)) (hL : Monotone L) {a b : ℝ≥0}
    (hab : a ≤ b) :
    ((monotonePathStieltjes L hL).measure).real (Ioc (a : ℝ) (b : ℝ)) = L b - L a := by
  rw [Measure.real, StieltjesFunction.measure_Ioc, monotonePathStieltjes_apply,
    monotonePathStieltjes_apply, Real.toNNReal_coe, Real.toNNReal_coe,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hL hab))]
private lemma measure_map_add_monotonePathStieltjes (L : C(ℝ≥0, ℝ)) (hL : Monotone L) (s : ℝ≥0) :
    let L' : C(ℝ≥0, ℝ) := ⟨fun u ↦ L (u + s) - L s, by fun_prop⟩
    let hL' : Monotone L' := fun _ _ h ↦ sub_le_sub_right (hL (add_le_add_left h s)) _
    ((monotonePathStieltjes L' hL').measure).map (fun x : ℝ ↦ x + (s : ℝ)) =
      (monotonePathStieltjes L hL).measure.restrict (Ioi (s : ℝ)) := by
  intro L' hL'; symm; apply Measure.ext_of_Icc; intro a b hab
  rw [Measure.map_apply (by fun_prop) measurableSet_Icc, Measure.restrict_apply measurableSet_Icc]
  have hpre : (fun x : ℝ ↦ x + (s : ℝ)) ⁻¹' Icc a b = Icc (a - s) (b - s) := by
    ext x; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hpre, StieltjesFunction.measure_Icc,
    (continuous_monotonePathStieltjes L' hL').continuousAt.continuousWithinAt.leftLim_eq,
    monotonePathStieltjes_apply, monotonePathStieltjes_apply]
  have hsh : ∀ r : ℝ, (r - (s : ℝ)).toNNReal + s = (max (s : ℝ) r).toNNReal := fun r ↦ by
    ext; push_cast; rcases le_total (s : ℝ) r with h | h
    · rw [Real.coe_toNNReal _ (sub_nonneg.mpr h), max_eq_right h,
        Real.coe_toNNReal _ (s.coe_nonneg.trans h), sub_add_cancel]
    · rw [Real.toNNReal_of_nonpos (sub_nonpos.mpr h), NNReal.coe_zero, zero_add, max_eq_left h,
        Real.toNNReal_coe]
  rw [show L' (b - (s : ℝ)).toNNReal - L' (a - (s : ℝ)).toNNReal =
      L (max (s : ℝ) b).toNNReal - L (max (s : ℝ) a).toNNReal by
    simp only [L', ContinuousMap.coe_mk, hsh a, hsh b]; ring]
  rcases le_or_gt b (s : ℝ) with hbs | hsb
  · rw [eq_empty_of_forall_notMem fun y (hy : y ∈ Icc a b ∩ Ioi (s : ℝ)) ↦
      by linarith [hy.1.2, mem_Ioi.mp hy.2], measure_empty, max_eq_left hbs,
      max_eq_left (hab.trans hbs), sub_self, ENNReal.ofReal_zero]
  · rcases le_or_gt a (s : ℝ) with has | hsa
    · have hIoc : Icc a b ∩ Ioi (s : ℝ) = Ioc (s : ℝ) b := Set.ext fun y ↦
        ⟨fun ⟨⟨_, hyb⟩, hsy⟩ ↦ ⟨hsy, hyb⟩, fun ⟨hsy, hyb⟩ ↦ ⟨⟨has.trans hsy.le, hyb⟩, hsy⟩⟩
      rw [hIoc, StieltjesFunction.measure_Ioc, monotonePathStieltjes_apply,
        monotonePathStieltjes_apply, max_eq_right hsb.le, max_eq_left has]
    · rw [inter_eq_left.mpr fun y (hy : y ∈ Icc a b) ↦ hsa.trans_le hy.1,
        StieltjesFunction.measure_Icc,
        (continuous_monotonePathStieltjes L hL).continuousAt.continuousWithinAt.leftLim_eq,
        monotonePathStieltjes_apply, monotonePathStieltjes_apply, max_eq_right hsb.le,
        max_eq_right hsa.le]
private lemma lipschitzOnWith_normalCoord {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (i : Fin d) : LipschitzOnWith
      (Real.toNNReal (8 * M + 4 / r₀)) (fun x ↦ (inwardUnitNormal Ω x) i) (frontier Ω) :=
  LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ by
    simpa only [Real.dist_eq, PiLp.sub_apply] using
      (abs_apply_le_norm (inwardUnitNormal Ω q₁ - inwardUnitNormal Ω q₂) i).trans
        ((lipschitzOnWith_inwardUnitNormal hΩ).dist_le_mul q₁ hq₁ q₂ hq₂)
private def normalCoordExt {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (i : Fin d) : EuclideanSpace ℝ (Fin d) → ℝ := by
  classical
  exact fun x ↦ max (-1) (min (Classical.choose (lipschitzOnWith_normalCoord hΩ i).extend_real x) 1)
private lemma lipschitzWith_normalCoordExt {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (i : Fin d) : LipschitzWith
    (Real.toNNReal (8 * M + 4 / r₀)) (normalCoordExt hΩ i) := by
  classical
  exact ((Classical.choose_spec (lipschitzOnWith_normalCoord hΩ i).extend_real).1.min_const
    1).const_max (-1)
private lemma abs_normalCoordExt_le_one {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    |normalCoordExt hΩ i x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
private lemma normalCoordExt_eq_on_frontier {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (i : Fin d) {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ frontier Ω) : normalCoordExt hΩ i q = (inwardUnitNormal Ω q) i := by
  classical
  have heq := ((Classical.choose_spec (lipschitzOnWith_normalCoord hΩ i).extend_real).2 hq).symm
  obtain ⟨hlo, hhi⟩ := abs_le.mp ((abs_apply_le_norm _ i).trans_eq (hΩ.norm_inwardUnitNormal hq))
  dsimp only [normalCoordExt]; rw [heq, min_eq_left hhi, max_eq_right hlo]
private def normalExt {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ normalCoordExt hΩ i x
private lemma normalExt_eq_on_frontier {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ frontier Ω) : normalExt hΩ q = inwardUnitNormal Ω q := by
  ext i; exact normalCoordExt_eq_on_frontier hΩ i hq
private lemma continuous_normalExt {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) : Continuous (normalExt hΩ) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (lipschitzWith_normalCoordExt hΩ i).continuous)
private lemma measurable_inwardUnitNormal_of_defining {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) : Measurable
    (inwardUnitNormal Ω) := by
  have heq : inwardUnitNormal Ω = (frontier Ω).indicator (normalExt hΩ) := by
    ext x i; by_cases hx : x ∈ frontier Ω
    · rw [Set.indicator_of_mem hx, normalExt_eq_on_frontier hΩ hx]
    · rw [Set.indicator_of_notMem hx, inwardUnitNormal_of_not_mem_frontier hx]
  exact heq ▸ (continuous_normalExt hΩ).measurable.indicator isClosed_frontier.measurableSet
private lemma norm_inwardUnitNormal_le_one {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (x : EuclideanSpace ℝ (Fin d)) :
    ‖inwardUnitNormal Ω x‖ ≤ 1 := by
  by_cases hx : x ∈ frontier Ω
  · rw [hΩ.norm_inwardUnitNormal hx]
  · rw [inwardUnitNormal_of_not_mem_frontier hx, norm_zero]; exact zero_le_one
private def sGrid (N : ℕ) (t : ℝ≥0) (k : ℕ) : ℝ≥0 := (k : ℝ≥0) * t / (N : ℝ≥0)
private lemma sGrid_zero (N : ℕ) (t : ℝ≥0) : sGrid N t 0 = 0 := by simp [sGrid]
private lemma sGrid_self {N : ℕ} (hN : 1 ≤ N) (t : ℝ≥0) : sGrid N t N = t :=
  mul_div_cancel_left₀ t (Nat.cast_ne_zero.mpr (by omega))
private lemma sGrid_mono (N : ℕ) (t : ℝ≥0) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    sGrid N t k₁ ≤ sGrid N t k₂ := by dsimp only [sGrid]; gcongr
private lemma sGrid_succ_sub (N : ℕ) (t : ℝ≥0) (k : ℕ) :
    ((sGrid N t (k + 1) : ℝ) - (sGrid N t k : ℝ)) = (t : ℝ) / (N : ℝ) := by
  dsimp only [sGrid]; push_cast; ring
private lemma setIntegral_Ioc_sGrid_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure ℝ} {f : ℝ → V} (N : ℕ) (t : ℝ≥0) (m : ℕ)
    (hint : IntegrableOn f (Ioc (0 : ℝ) (sGrid N t m : ℝ)) μ) : ∫ s in Ioc (0 : ℝ)
    (sGrid N t m : ℝ) , f s ∂μ = ∑ k ∈ Finset.range m, ∫ s in Ioc (sGrid N t k : ℝ)
    (sGrid N t (k + 1) : ℝ) , f s ∂μ := by
  induction m with
  | zero => simp [sGrid_zero]
  | succ m' ih =>
    have hunion := Ioc_union_Ioc_eq_Ioc (sGrid N t m').coe_nonneg
      (NNReal.coe_le_coe.mpr (sGrid_mono N t (Nat.le_succ m')))
    have hi1 := hint.mono_set (hunion ▸ subset_union_left)
    have hi2 := hint.mono_set (hunion ▸ subset_union_right)
    rw [← hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi1 hi2,
      ih hi1, Finset.sum_range_succ]
private lemma abs_setIntegral_sub_sGrid_sum_le {g : ℝ≥0 → ℝ} (hg : Continuous g)
    (L : C(ℝ≥0, ℝ)) (hL : Monotone L) (t : ℝ≥0) {N : ℕ} (hN : 1 ≤ N) {η : ℝ}
    (hosc : ∀ k < N, ∀ s ∈ Ioc (sGrid N t k : ℝ) (sGrid N t (k + 1) : ℝ),
      |g s.toNNReal - g (sGrid N t (k + 1))| ≤ η) :
    |(∫ s in Ioc (0 : ℝ) (t : ℝ), g s.toNNReal ∂(monotonePathStieltjes L hL).measure) -
        ∑ k ∈ Finset.range N,
          g (sGrid N t (k + 1)) * (L (sGrid N t (k + 1)) - L (sGrid N t k))| ≤
      η * (L t - L 0) := by
  let μ := (monotonePathStieltjes L hL).measure
  have hint_all : IntegrableOn (fun s : ℝ ↦ g s.toNNReal) (Ioc (0 : ℝ) (t : ℝ)) μ :=
    (((hg.comp continuous_real_toNNReal).continuousOn).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hpart := setIntegral_Ioc_sGrid_sum N t N (by rwa [sGrid_self hN t])
  rw [sGrid_self hN t] at hpart
  have hsum_eq : ∑ k ∈ Finset.range N,
      g (sGrid N t (k + 1)) * (L (sGrid N t (k + 1)) - L (sGrid N t k)) = ∑ k ∈ Finset.range N,
        ∫ _ in Ioc (sGrid N t k : ℝ) (sGrid N t (k + 1) : ℝ), g (sGrid N t (k + 1)) ∂μ :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [setIntegral_const, measureReal_Ioc_monotonePathStieltjes L hL
        (sGrid_mono N t (Nat.le_succ k)), smul_eq_mul, mul_comm]
  rw [hpart, hsum_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun k ↦ η * (L (sGrid N t (k + 1)) - L (sGrid N t k))) fun k hk ↦ ?_).trans_eq ?_)
  · have hk_lt : k < N := Finset.mem_range.mp hk
    have hi1 := hint_all.mono_set (Ioc_subset_Ioc (sGrid N t k).coe_nonneg
      (NNReal.coe_le_coe.mpr ((sGrid_mono N t hk_lt).trans_eq (sGrid_self hN t))))
    have hfin : μ (Ioc (sGrid N t k : ℝ) (sGrid N t (k + 1) : ℝ)) < ⊤ := by
      simp [μ, StieltjesFunction.measure_Ioc]
    rw [← integral_sub hi1 (integrableOn_const hfin.ne), ← Real.norm_eq_abs]
    have hle := norm_setIntegral_le_of_norm_le_const (C := η) hfin fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact hosc k hk_lt s hs
    rwa [measureReal_Ioc_monotonePathStieltjes L hL (sGrid_mono N t (Nat.le_succ k))] at hle
  · rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ L (sGrid N t k)),
      sGrid_self hN t, sGrid_zero]
private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) : Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop
    (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s' hj ih =>
    simp only [Finset.sum_insert hj]; exact (hf j (Finset.mem_insert_self j s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma tendsto_setIntegral_monotonePathStieltjes
    {LSeq : ℕ → C(ℝ≥0, ℝ)} (hLSeq : ∀ m, Monotone (LSeq m)) (hLSeq0 : ∀ m, LSeq m 0 = 0)
    {L : C(ℝ≥0, ℝ)} (hL : Monotone L) (hL0 : L 0 = 0)
    (hL_lim : ∀ u : ℝ≥0, Tendsto (fun m ↦ LSeq m u) atTop (𝓝 (L u)))
    {gSeq : ℕ → ℝ≥0 → ℝ} (hgSeq : ∀ m, Continuous (gSeq m))
    {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0)
    (hg_unif : TendstoUniformlyOn gSeq g atTop (Icc (0 : ℝ≥0) t)) :
    Tendsto (fun m ↦ ∫ s in Ioc (0 : ℝ) (t : ℝ),
        gSeq m s.toNNReal ∂(monotonePathStieltjes (LSeq m) (hLSeq m)).measure) atTop
      (𝓝 (∫ s in Ioc (0 : ℝ) (t : ℝ), g s.toNNReal ∂(monotonePathStieltjes L hL).measure)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; have hLt_nn : 0 ≤ L t := hL0 ▸ hL zero_le
  let B : ℝ := L t + 1; have hB_pos : 0 < B := by positivity
  let η : ℝ := ε / (4 * B); have hη_pos : 0 < η := div_pos hε (by positivity)
  have hηB : η * B = ε / 4 := by simp only [η]; field_simp [hB_pos.ne']
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ≥0) t)
      hg.continuousOn) η hη_pos
  obtain ⟨N', hN'_ge, hmesh⟩ := exists_pos_nat_div_lt t.coe_nonneg hδ_pos
  have hosc_g : ∀ k < N', ∀ s ∈ Ioc (sGrid N' t k : ℝ) (sGrid N' t (k + 1) : ℝ),
      |g s.toNNReal - g (sGrid N' t (k + 1))| ≤ η := fun k hk s hs ↦ by
    have hs_nn : 0 ≤ s := (sGrid N' t k).coe_nonneg.trans hs.1.le
    have hhi : (sGrid N' t (k + 1) : ℝ≥0) ≤ t := (sGrid_mono N' t hk).trans_eq (sGrid_self hN'_ge t)
    have hs_mem : s.toNNReal ∈ Icc (0 : ℝ≥0) t :=
      ⟨zero_le, (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hhi⟩
    have hdist : dist s.toNNReal (sGrid N' t (k + 1)) < δ := by
      rw [NNReal.dist_eq, Real.coe_toNNReal s hs_nn, abs_of_nonpos (by linarith [hs.2]), neg_sub]
      exact (by linarith [hs.1] : (sGrid N' t (k + 1) : ℝ) - s ≤
        (sGrid N' t (k + 1) : ℝ) - (sGrid N' t k : ℝ)).trans_lt
        ((sGrid_succ_sub N' t k).trans_lt hmesh)
    rw [← Real.dist_eq]; exact (hδ s.toNNReal hs_mem _ ⟨zero_le, hhi⟩ hdist).le
  have hlim_sum := tendsto_finset_sum_real (Finset.range N') fun k _ ↦
    ((hL_lim (sGrid N' t (k + 1))).sub (hL_lim (sGrid N' t k))).const_mul (g (sGrid N' t (k + 1)))
  have hev_sum : ∀ᶠ m in atTop,
      |(∑ k ∈ Finset.range N',
          g (sGrid N' t (k + 1)) * (LSeq m (sGrid N' t (k + 1)) - LSeq m (sGrid N' t k))) -
        ∑ k ∈ Finset.range N',
          g (sGrid N' t (k + 1)) * (L (sGrid N' t (k + 1)) - L (sGrid N' t k))| < ε / 4 := by
    simpa only [Real.dist_eq] using hlim_sum.eventually (Metric.ball_mem_nhds _ (by positivity))
  have hev_unif : ∀ᶠ m in atTop, ∀ u ∈ Icc (0 : ℝ≥0) t, |gSeq m u - g u| ≤ η := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hg_unif η hη_pos] with m hm u hu
    rw [abs_sub_comm, ← Real.dist_eq]; exact (hm u hu).le
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((((hL_lim t).eventually (gt_mem_nhds (lt_add_one (L t)))).and hev_sum).and hev_unif)
  refine ⟨M₀, fun m hm ↦ ?_⟩
  obtain ⟨⟨hLm_lt, hsum_lt⟩, hunif_m⟩ := hM₀ m hm
  let μm := (monotonePathStieltjes (LSeq m) (hLSeq m)).measure
  let μ := (monotonePathStieltjes L hL).measure
  have hfin_m : μm (Ioc (0 : ℝ) (t : ℝ)) < ⊤ := by simp [μm, StieltjesFunction.measure_Ioc]
  have hi_gm : IntegrableOn (fun s : ℝ ↦ gSeq m s.toNNReal) (Ioc (0 : ℝ) (t : ℝ)) μm :=
    (((hgSeq m).comp continuous_real_toNNReal).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hi_g : IntegrableOn (fun s : ℝ ↦ g s.toNNReal) (Ioc (0 : ℝ) (t : ℝ)) μm :=
    ((hg.comp continuous_real_toNNReal).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hdiff1 : |(∫ s in Ioc (0 : ℝ) (t : ℝ), gSeq m s.toNNReal ∂μm) -
      ∫ s in Ioc (0 : ℝ) (t : ℝ), g s.toNNReal ∂μm| ≤ ε / 4 := by
    rw [← integral_sub hi_gm hi_g, ← Real.norm_eq_abs]
    have hle := norm_setIntegral_le_of_norm_le_const (C := η) hfin_m fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact hunif_m s.toNNReal ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
    rw [← NNReal.coe_zero, measureReal_Ioc_monotonePathStieltjes (LSeq m) (hLSeq m) zero_le,
      hLSeq0 m, sub_zero] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_left hLm_lt.le hη_pos.le).trans_eq hηB)
  have hdiff2 : |(∫ s in Ioc (0 : ℝ) (t : ℝ), g s.toNNReal ∂μm) - ∑ k ∈ Finset.range N',
      g (sGrid N' t (k + 1)) * (LSeq m (sGrid N' t (k + 1)) - LSeq m (sGrid N' t k))| ≤ ε / 4 := by
    have hle := abs_setIntegral_sub_sGrid_sum_le hg (LSeq m) (hLSeq m) t hN'_ge hosc_g
    rw [hLSeq0 m, sub_zero] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_left hLm_lt.le hη_pos.le).trans_eq hηB)
  have hdiff4 : |(∫ s in Ioc (0 : ℝ) (t : ℝ), g s.toNNReal ∂μ) - ∑ k ∈ Finset.range N',
      g (sGrid N' t (k + 1)) * (L (sGrid N' t (k + 1)) - L (sGrid N' t k))| ≤ ε / 4 := by
    have hle := abs_setIntegral_sub_sGrid_sum_le hg L hL t hN'_ge hosc_g; rw [hL0, sub_zero] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      hη_pos.le).trans_eq hηB)
  rw [Real.dist_eq]; rw [abs_sub_comm] at hdiff4
  linarith [abs_sub_four_le (∫ s in Ioc (0 : ℝ) (t : ℝ), gSeq m s.toNNReal ∂μm)
    (∫ s in Ioc (0 : ℝ) (t : ℝ), g s.toNNReal ∂μm)
    (∑ k ∈ Finset.range N',
      g (sGrid N' t (k + 1)) * (LSeq m (sGrid N' t (k + 1)) - LSeq m (sGrid N' t k)))
    (∑ k ∈ Finset.range N', g (sGrid N' t (k + 1)) * (L (sGrid N' t (k + 1)) - L (sGrid N' t k)))
    (∫ s in Ioc (0 : ℝ) (t : ℝ), g s.toNNReal ∂μ)]
private lemma exists_ball_subset_open_on_Icc {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) {Z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))} {a b : ℝ≥0} (hab : a ≤ b)
    (hZ_mem : ∀ u ∈ Icc a b, Z u ∈ Ω) : ∃ δ > 0, ∀ u ∈ Icc a b, ball (Z u) δ ⊆ Ω := by
  rcases eq_empty_or_nonempty Ωᶜ with hc_emp | hc_ne
  · exact ⟨1, zero_lt_one, fun _ _ y _ ↦ by rw [compl_empty_iff.mp hc_emp]; exact mem_univ y⟩
  · obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
      (((Metric.continuous_infDist_pt Ωᶜ).comp Z.continuous).continuousOn)
    refine ⟨Metric.infDist (Z u₀) Ωᶜ,
      (hΩ_open.isClosed_compl.notMem_iff_infDist_pos hc_ne).mp (not_not_intro (hZ_mem u₀ hu₀)),
      fun u hu y hy ↦ ?_⟩
    by_contra hy_not
    have h1 : Metric.infDist (Z u₀) Ωᶜ ≤ Metric.infDist (Z u) Ωᶜ := hmin hu
    have h2 : Metric.infDist (Z u) Ωᶜ ≤ dist (Z u) y :=
      Metric.infDist_le_dist_of_mem (mem_compl hy_not)
    rw [mem_ball, dist_comm] at hy; linarith
private lemma ae_mem_frontier_of_flat_on_open {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) {Z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hZ_cl : ∀ t : ℝ≥0, Z t ∈ closure Ω) {L : C(ℝ≥0, ℝ)} (hL : Monotone L)
    (hflat : ∀ q₀ q₁ q₂ q₃ : ℝ≥0, 0 < q₀ → q₀ < q₁ → q₁ ≤ q₂ → q₂ < q₃ →
      (∀ u ∈ Icc q₀ q₃, Z u ∈ Ω) → L q₂ = L q₁) :
    ∀ᵐ s ∂(monotonePathStieltjes L hL).measure, 0 < s → Z (Real.toNNReal s) ∈ frontier Ω := by
  classical
  rw [ae_iff]; let μ := (monotonePathStieltjes L hL).measure
  let A : (ℚ × ℚ) × (ℚ × ℚ) → Set ℝ := fun p ↦
    let q₀ := Real.toNNReal p.1.1; let q₁ := Real.toNNReal p.1.2
    let q₂ := Real.toNNReal p.2.1; let q₃ := Real.toNNReal p.2.2
    if 0 < q₀ ∧ q₀ < q₁ ∧ q₁ ≤ q₂ ∧ q₂ < q₃ ∧ (∀ u ∈ Icc q₀ q₃, Z u ∈ Ω) then
      Icc (p.1.2 : ℝ) (p.2.1 : ℝ) else ∅
  have hA_null : ∀ p : (ℚ × ℚ) × (ℚ × ℚ), μ (A p) = 0 := fun p ↦ by
    dsimp only [A]; split_ifs with hp
    · obtain ⟨hq₀_pos, h01, h12, h23, hmem⟩ := hp
      rw [StieltjesFunction.measure_Icc,
        (continuous_monotonePathStieltjes L hL).continuousAt.continuousWithinAt.leftLim_eq,
        monotonePathStieltjes_apply, monotonePathStieltjes_apply,
        hflat _ _ _ _ hq₀_pos h01 h12 h23 hmem, sub_self, ENNReal.ofReal_zero]
    · simp
  refine measure_mono_null (fun s hs ↦ ?_) (measure_iUnion_null hA_null)
  push Not at hs; obtain ⟨hs_pos, hs_not_fr⟩ := hs
  have hs_Ω : Z s.toNNReal ∈ Ω := by
    by_contra hnotΩ; exact hs_not_fr ⟨hZ_cl s.toNNReal, by rwa [hΩ_open.interior_eq]⟩
  have hopen_pre : IsOpen {r : ℝ | 0 < r ∧ Z r.toNNReal ∈ Ω} :=
    (isOpen_lt continuous_const continuous_id).inter
      (hΩ_open.preimage (Z.continuous.comp continuous_real_toNNReal))
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (hopen_pre.mem_nhds ⟨hs_pos, hs_Ω⟩)
  let δ : ℝ := min (ε / 2) (s / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos hs_pos)
  obtain ⟨q₀, hq₀_lo, hq₀_hi⟩ := exists_rat_btwn (show s - δ < s - δ / 2 by linarith)
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show (q₀ : ℝ) < s by linarith)
  obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show s < s + δ / 2 by linarith)
  obtain ⟨q₃, hq₃_lo, hq₃_hi⟩ := exists_rat_btwn (show (q₂ : ℝ) < s + δ by linarith)
  have hq₀_pos_r : 0 < (q₀ : ℝ) := by linarith [min_le_right (ε / 2) (s / 2)]
  have hq₃_pos_r : 0 < (q₃ : ℝ) := by linarith
  have hsub_Ω : ∀ u ∈ Icc (Real.toNNReal q₀) (Real.toNNReal q₃), Z u ∈ Ω := fun u hu ↦ by
    have hu_lo : (q₀ : ℝ) ≤ (u : ℝ) := Real.coe_toNNReal _ hq₀_pos_r.le ▸ NNReal.coe_le_coe.mpr hu.1
    have hu_hi : (u : ℝ) ≤ (q₃ : ℝ) := Real.coe_toNNReal _ hq₃_pos_r.le ▸ NNReal.coe_le_coe.mpr hu.2
    have hu_ball : (u : ℝ) ∈ ball s ε := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [min_le_left (ε / 2) (s / 2)], by linarith [min_le_left (ε / 2) (s / 2)]⟩
    have hm := (hball hu_ball).2; rwa [Real.toNNReal_coe] at hm
  have hcond : 0 < Real.toNNReal q₀ ∧ Real.toNNReal q₀ < Real.toNNReal q₁ ∧
      Real.toNNReal q₁ ≤ Real.toNNReal q₂ ∧ Real.toNNReal q₂ < Real.toNNReal q₃ ∧
      (∀ u ∈ Icc (Real.toNNReal q₀) (Real.toNNReal q₃), Z u ∈ Ω) :=
    ⟨Real.toNNReal_pos.mpr hq₀_pos_r, (Real.toNNReal_lt_toNNReal_iff (by linarith)).mpr hq₁_lo,
      Real.toNNReal_mono (hq₁_hi.trans hq₂_lo).le,
      (Real.toNNReal_lt_toNNReal_iff hq₃_pos_r).mpr hq₃_lo, hsub_Ω⟩
  refine mem_iUnion.mpr ⟨((q₀, q₁), (q₂, q₃)), ?_⟩
  dsimp only [A]; rw [ite_eq_left hcond]; exact ⟨hq₁_hi.le, hq₂_lo.le⟩
end StieltjesAndNormalHelpers

/-! ### 2. Skorokhod Solution Predicate, Selectors, and Pathwise Uniqueness -/
section PredicateAndUniqueness
variable {d : ℕ}
/-- Deterministic multidimensional Skorokhod reflection predicate on `Ω` for `(z, w, Z, L)`. -/
def IsSkorokhodSolution (Ω : Set (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d))
    (w Z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (L : C(ℝ≥0, ℝ)) : Prop :=
  (∀ t : ℝ≥0, Z t ∈ closure Ω) ∧ L 0 = 0 ∧ ∃ hL : Monotone L,
      (∀ᵐ s ∂(monotonePathStieltjes L hL).measure, 0 < s → Z (Real.toNNReal s) ∈ frontier Ω) ∧
      ∀ (i : Fin d) (t : ℝ≥0),
        Z t i = z i + (w t i - w 0 i) + ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
          (inwardUnitNormal Ω (Z (Real.toNNReal s))) i ∂(monotonePathStieltjes L hL).measure
/-- Characterization of `IsSkorokhodSolution`. -/
theorem isSkorokhodSolution_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} {z : EuclideanSpace ℝ (Fin d)}
    {w Z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))} {L : C(ℝ≥0, ℝ)} : IsSkorokhodSolution Ω z w Z L ↔
      (∀ t : ℝ≥0, Z t ∈ closure Ω) ∧ L 0 = 0 ∧ ∃ hL : Monotone L,
          (∀ᵐ s ∂(monotonePathStieltjes L hL).measure, 0 < s → Z (Real.toNNReal s) ∈ frontier Ω) ∧
          ∀ (i : Fin d) (t : ℝ≥0),
            Z t i = z i + (w t i - w 0 i) + ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
              (inwardUnitNormal Ω (Z (Real.toNNReal s))) i
                ∂(monotonePathStieltjes L hL).measure := Iff.rfl
/-- Canonical reflected trajectory selector `𝒮_Ω(z, w)` with constant-`z` fallback. -/
def skorokhodMap (Ω : Set (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d))
    (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if h : ∃! p : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) × C(ℝ≥0, ℝ),
      IsSkorokhodSolution Ω z w p.1 p.2 then (Classical.choose h).1 else ContinuousMap.const ℝ≥0 z
/-- Canonical boundary local-time selector `ℒ_Ω(z, w)` with zero fallback. -/
def skorokhodLocalTime (Ω : Set (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d))
    (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : C(ℝ≥0, ℝ) := by
  classical
  exact if h : ∃! p : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) × C(ℝ≥0, ℝ),
      IsSkorokhodSolution Ω z w p.1 p.2 then (Classical.choose h).2 else 0
/-- At time `0`, `skorokhodMap Ω z w 0 = z`. -/
@[simp] theorem skorokhodMap_apply_zero (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    skorokhodMap Ω z w 0 = z := by
  classical
  dsimp only [skorokhodMap]; split_ifs with h
  · obtain ⟨_, _, _, _, heq⟩ := (Classical.choose_spec h).1; ext i; simpa using heq i 0
  · rfl
/-- At time `0`, `skorokhodLocalTime Ω z w 0 = 0`. -/
@[simp] theorem skorokhodLocalTime_apply_zero (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    skorokhodLocalTime Ω z w 0 = 0 := by
  classical
  dsimp only [skorokhodLocalTime]; split_ifs with h
  · exact (Classical.choose_spec h).1.2.1
  · rfl
private lemma integrableOn_inwardUnitNormal_comp {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (Z : C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
    {L : C(ℝ≥0, ℝ)} (hL : Monotone L) (a b : ℝ≥0) : IntegrableOn
    (fun s : ℝ ↦ inwardUnitNormal Ω (Z s.toNNReal)) (Ioc (a : ℝ) (b : ℝ))
    (monotonePathStieltjes L hL).measure := by
  let μ := (monotonePathStieltjes L hL).measure
  have hmeas := (measurable_inwardUnitNormal_of_defining hΩ).comp
    (Z.continuous.comp continuous_real_toNNReal).measurable
  have hfin : μ (Ioc (a : ℝ) (b : ℝ)) < ⊤ := by simp [μ, StieltjesFunction.measure_Ioc]
  exact IntegrableOn.of_bound hfin hmeas.aestronglyMeasurable 1
    (ae_of_all _ fun s ↦ norm_inwardUnitNormal_le_one hΩ (Z s.toNNReal))
private lemma IsSkorokhodSolution.sub_eq_bochner {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω)
    {z : EuclideanSpace ℝ (Fin d)} {w Z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))} {L : C(ℝ≥0, ℝ)}
    (hL : Monotone L) (heq : ∀ (i : Fin d) (t : ℝ≥0), Z t i = z i + (w t i - w 0 i) +
      ∫ s in Ioc (0 : ℝ) (t : ℝ),
        (inwardUnitNormal Ω (Z s.toNNReal)) i ∂(monotonePathStieltjes L hL).measure)
    {a b : ℝ≥0} (hab : a ≤ b) :
    Z b - Z a = (w b - w a) + ∫ s in Ioc (a : ℝ) (b : ℝ),
      inwardUnitNormal Ω (Z s.toNNReal) ∂(monotonePathStieltjes L hL).measure := by
  let μ := (monotonePathStieltjes L hL).measure
  have hvec : ∀ t : ℝ≥0, Z t = z + (w t - w 0) +
      ∫ s in Ioc (0 : ℝ) (t : ℝ), inwardUnitNormal Ω (Z s.toNNReal) ∂μ := fun t ↦ by
    ext i
    have hproj := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
      (integrableOn_inwardUnitNormal_comp hΩ Z hL 0 t)
    simp only [PiLp.add_apply, PiLp.sub_apply, heq i t]
    exact congrArg (fun v ↦ z i + (w t i - w 0 i) + v) hproj
  have hunion := Ioc_union_Ioc_eq_Ioc a.coe_nonneg (NNReal.coe_le_coe.mpr hab)
  have hsplit := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (integrableOn_inwardUnitNormal_comp hΩ Z hL 0 a)
    (integrableOn_inwardUnitNormal_comp hΩ Z hL a b)
  simp only [NNReal.coe_zero] at hsplit; rw [hunion] at hsplit; rw [hvec b, hvec a, hsplit]; abel
private lemma setIntegral_inner_inwardUnitNormal_le {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω)
    {Za Zb : C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hZb_cl : ∀ u, Zb u ∈ closure Ω)
    {La : C(ℝ≥0, ℝ)} (hLa : Monotone La)
    (hae : ∀ᵐ s ∂(monotonePathStieltjes La hLa).measure, 0 < s → Za s.toNNReal ∈ frontier Ω)
    {a b : ℝ≥0} (hab : a ≤ b) {η : ℝ} (hη : 0 ≤ η)
    (hosc : ∀ u ∈ Icc a b, ‖(Za u - Zb u) - (Za a - Zb a)‖ ≤ η) : ∫ s in Ioc (a : ℝ) (b : ℝ),
        ⟪Za a - Zb a, inwardUnitNormal Ω (Za s.toNNReal)⟫_ℝ
          ∂(monotonePathStieltjes La hLa).measure ≤
      (M / 2 + 2 / r₀ + 1) * (∫ s in Ioc (a : ℝ) (b : ℝ),
          ‖Za s.toNNReal - Zb s.toNNReal‖ ^ 2 ∂(monotonePathStieltjes La hLa).measure) +
        η * (La b - La a) := by
  let μ := (monotonePathStieltjes La hLa).measure
  have hf : μ (Ioc (a : ℝ) (b : ℝ)) < ⊤ := by simp [μ, StieltjesFunction.measure_Ioc]
  have hint_sq : IntegrableOn (fun s : ℝ ↦ ‖Za s.toNNReal - Zb s.toNNReal‖ ^ 2)
      (Ioc (a : ℝ) (b : ℝ)) μ :=
    (((((Za - Zb).continuous.comp continuous_real_toNNReal).norm).pow 2).continuousOn
      |>.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hae_le : ∀ᵐ s ∂μ.restrict (Ioc (a : ℝ) (b : ℝ)),
      ⟪Za a - Zb a, inwardUnitNormal Ω (Za s.toNNReal)⟫_ℝ ≤
        (M / 2 + 2 / r₀ + 1) * ‖Za s.toNNReal - Zb s.toNNReal‖ ^ 2 + η := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae] with s hs hs_fr
    have hs_pos : 0 < s := lt_of_le_of_lt a.coe_nonneg hs.1
    have hsph := inner_inwardUnitNormal_ge_neg_mul_norm_sq hΩ (hs_fr hs_pos) (hZb_cl s.toNNReal)
    have hDs : ⟪Za s.toNNReal - Zb s.toNNReal, inwardUnitNormal Ω (Za s.toNNReal)⟫_ℝ ≤
        (M / 2 + 2 / r₀ + 1) * ‖Za s.toNNReal - Zb s.toNNReal‖ ^ 2 := by
      rw [← neg_sub (Zb s.toNNReal), inner_neg_left, norm_neg]; linarith
    have hs_Icc : s.toNNReal ∈ Icc a b :=
      ⟨(Real.le_toNNReal_iff_coe_le hs_pos.le).mpr hs.1.le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
    have hdiff : ⟪(Za a - Zb a) - (Za s.toNNReal - Zb s.toNNReal),
        inwardUnitNormal Ω (Za s.toNNReal)⟫_ℝ ≤ η :=
      ((real_inner_le_norm _ _).trans (mul_le_mul (by rw [norm_sub_rev]; exact hosc _ hs_Icc)
        (norm_inwardUnitNormal_le_one hΩ _) (norm_nonneg _) hη)).trans_eq (mul_one η)
    rw [show Za a - Zb a = ((Za a - Zb a) - (Za s.toNNReal - Zb s.toNNReal)) +
      (Za s.toNNReal - Zb s.toNNReal) by abel, inner_add_left]
    linarith
  have hint_lhs : IntegrableOn (fun s : ℝ ↦ ⟪Za a - Zb a, inwardUnitNormal Ω (Za s.toNNReal)⟫_ℝ)
      (Ioc (a : ℝ) (b : ℝ)) μ :=
    (innerSL ℝ (Za a - Zb a)).integrable_comp (integrableOn_inwardUnitNormal_comp hΩ Za hLa a b)
  have hi_const := integrableOn_const (C := η) hf.ne
  refine (integral_mono_ae hint_lhs ((hint_sq.const_mul _).fun_add hi_const) hae_le).trans_eq ?_
  rw [integral_add (hint_sq.const_mul _) hi_const, integral_const_mul, setIntegral_const,
    measureReal_Ioc_monotonePathStieltjes La hLa hab, smul_eq_mul, mul_comm _ η]
/-- Pathwise uniqueness of deterministic Skorokhod solutions `(Z, L)` on $C^{2,\alpha}$ domains. -/
theorem IsSkorokhodSolution.unique {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {z : EuclideanSpace ℝ (Fin d)}
    {w Z₁ Z₂ : C(ℝ≥0, EuclideanSpace ℝ (Fin d))} {L₁ L₂ : C(ℝ≥0, ℝ)}
    (h₁ : IsSkorokhodSolution Ω z w Z₁ L₁) (h₂ : IsSkorokhodSolution Ω z w Z₂ L₂) : Z₁ = Z₂ ∧ L₁ =
    L₂ := by
  obtain ⟨hZ₁_cl, hL₁_0, hL₁, hae₁, heq₁⟩ := h₁; obtain ⟨hZ₂_cl, hL₂_0, hL₂, hae₂, heq₂⟩ := h₂
  let μ₁ := (monotonePathStieltjes L₁ hL₁).measure; let μ₂ := (monotonePathStieltjes L₂ hL₂).measure
  let C₀ : ℝ := M / 2 + 2 / r₀ + 1
  have hC₀_pos : 0 < C₀ := by have := hΩ.radius_pos; have := hΩ.bound_pos; positivity
  let D : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := Z₁ - Z₂
  have hD0 : D 0 = 0 := by
    ext i; have h1 := heq₁ i 0; have h2 := heq₂ i 0; simp at h1 h2; simp [D, h1, h2]
  have hD_inc : ∀ {a b : ℝ≥0}, a ≤ b → D b - D a =
      (∫ s in Ioc (a : ℝ) (b : ℝ), inwardUnitNormal Ω (Z₁ s.toNNReal) ∂μ₁) -
        ∫ s in Ioc (a : ℝ) (b : ℝ), inwardUnitNormal Ω (Z₂ s.toNNReal) ∂μ₂ := fun {a b} hab ↦ by
    have hs1 := IsSkorokhodSolution.sub_eq_bochner hΩ hL₁ heq₁ hab
    have hs2 := IsSkorokhodSolution.sub_eq_bochner hΩ hL₂ heq₂ hab
    change (Z₁ b - Z₂ b) - (Z₁ a - Z₂ a) = _
    rw [show (Z₁ b - Z₂ b) - (Z₁ a - Z₂ a) = (Z₁ b - Z₁ a) - (Z₂ b - Z₂ a) by abel, hs1, hs2]; abel
  have hD_norm_inc : ∀ {a b : ℝ≥0}, a ≤ b →
      ‖D b - D a‖ ≤ (L₁ b - L₁ a) + (L₂ b - L₂ a) := fun {a b} hab ↦ by
    rw [hD_inc hab]
    have hf1 : μ₁ (Ioc (a : ℝ) (b : ℝ)) < ⊤ := by simp [μ₁, StieltjesFunction.measure_Ioc]
    have hf2 : μ₂ (Ioc (a : ℝ) (b : ℝ)) < ⊤ := by simp [μ₂, StieltjesFunction.measure_Ioc]
    have hb1 := (norm_setIntegral_le_of_norm_le_const (C := 1) hf1 fun s _ ↦
      norm_inwardUnitNormal_le_one hΩ (Z₁ s.toNNReal)).trans_eq
        (by rw [one_mul, measureReal_Ioc_monotonePathStieltjes L₁ hL₁ hab])
    have hb2 := (norm_setIntegral_le_of_norm_le_const (C := 1) hf2 fun s _ ↦
      norm_inwardUnitNormal_le_one hΩ (Z₂ s.toNNReal)).trans_eq
        (by rw [one_mul, measureReal_Ioc_monotonePathStieltjes L₂ hL₂ hab])
    exact (norm_sub_le _ _).trans (add_le_add hb1 hb2)
  have hchain : ∀ t : ℝ≥0, ‖D t‖ ^ 2 ≤ 2 * C₀ *
      ((∫ s in Ioc (0 : ℝ) (t : ℝ), ‖D s.toNNReal‖ ^ 2 ∂μ₁) +
        ∫ s in Ioc (0 : ℝ) (t : ℝ), ‖D s.toNNReal‖ ^ 2 ∂μ₂) := fun t ↦ by
    refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
    have hL1t : 0 ≤ L₁ t := hL₁_0 ▸ hL₁ zero_le; have hL2t : 0 ≤ L₂ t := hL₂_0 ▸ hL₂ zero_le
    let B : ℝ := L₁ t + L₂ t + 1; have hB_pos : 0 < B := by positivity
    let η : ℝ := ε' / (3 * B); have hη_pos : 0 < η := div_pos hε' (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ≥0) t)
        D.continuous.continuousOn) η hη_pos
    obtain ⟨N, hN_ge, hmesh⟩ := exists_pos_nat_div_lt t.coe_nonneg hδ_pos
    have hosc_D : ∀ k < N, ∀ u ∈ Icc (sGrid N t k) (sGrid N t (k + 1)),
        ‖D u - D (sGrid N t k)‖ ≤ η := fun k hk u hu ↦ by
      have hu_Icc : u ∈ Icc (0 : ℝ≥0) t :=
        ⟨zero_le, hu.2.trans ((sGrid_mono N t hk).trans_eq (sGrid_self hN_ge t))⟩
      have hk_Icc : sGrid N t k ∈ Icc (0 : ℝ≥0) t :=
        ⟨zero_le, (sGrid_mono N t hk.le).trans_eq (sGrid_self hN_ge t)⟩
      have hd : dist u (sGrid N t k) < δ := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.1))]
        exact (sub_le_sub_right (NNReal.coe_le_coe.mpr hu.2) _).trans_lt
          ((sGrid_succ_sub N t k).trans_lt hmesh)
      rw [← dist_eq_norm]; exact (hδ u hu_Icc _ hk_Icc hd).le
    have hstep_sq : ∀ k ∈ Finset.range N, ‖D (sGrid N t (k + 1))‖ ^ 2 - ‖D (sGrid N t k)‖ ^ 2 ≤
          2 * C₀ * ((∫ s in Ioc (sGrid N t k : ℝ) (sGrid N t (k + 1) : ℝ),
              ‖D s.toNNReal‖ ^ 2 ∂μ₁) +
            ∫ s in Ioc (sGrid N t k : ℝ) (sGrid N t (k + 1) : ℝ), ‖D s.toNNReal‖ ^ 2 ∂μ₂) +
          3 * η * ((L₁ (sGrid N t (k + 1)) - L₁ (sGrid N t k)) +
            (L₂ (sGrid N t (k + 1)) - L₂ (sGrid N t k))) := fun k hk ↦ by
      have hk_lt : k < N := Finset.mem_range.mp hk
      let a := sGrid N t k; let b := sGrid N t (k + 1)
      have hab : a ≤ b := sGrid_mono N t (Nat.le_succ k)
      have halg : ‖D b‖ ^ 2 - ‖D a‖ ^ 2 = 2 * ⟪D a, D b - D a⟫_ℝ + ‖D b - D a‖ ^ 2 := by
        have h := norm_add_sq_real (D a) (D b - D a); rw [add_sub_cancel] at h; linarith
      have hqv : ‖D b - D a‖ ^ 2 ≤ η * ((L₁ b - L₁ a) + (L₂ b - L₂ a)) := (sq ‖D b - D a‖).trans_le
          (mul_le_mul (hosc_D k hk_lt b ⟨hab, le_rfl⟩) (hD_norm_inc hab) (norm_nonneg _) hη_pos.le)
      have hclm1 := (innerSL ℝ (D a)).integral_comp_comm
        (integrableOn_inwardUnitNormal_comp hΩ Z₁ hL₁ a b)
      have hclm2 := (innerSL ℝ (D a)).integral_comp_comm
        (integrableOn_inwardUnitNormal_comp hΩ Z₂ hL₂ a b)
      simp only [innerSL_apply_apply] at hclm1 hclm2
      have hin_eq : ⟪D a, D b - D a⟫_ℝ =
          (∫ s in Ioc (a : ℝ) (b : ℝ), ⟪D a, inwardUnitNormal Ω (Z₁ s.toNNReal)⟫_ℝ ∂μ₁) +
            ∫ s in Ioc (a : ℝ) (b : ℝ),
              ⟪Z₂ a - Z₁ a, inwardUnitNormal Ω (Z₂ s.toNNReal)⟫_ℝ ∂μ₂ := by
        rw [hD_inc hab, inner_sub_right, ← hclm1, ← hclm2, sub_eq_add_neg, ← integral_neg]
        congr 1; refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        change -⟪Z₁ a - Z₂ a, _⟫_ℝ = _; rw [← inner_neg_left, neg_sub]
      have hb1 := setIntegral_inner_inwardUnitNormal_le hΩ hZ₂_cl hL₁ hae₁ hab hη_pos.le
        (hosc_D k hk_lt)
      have hb2 := setIntegral_inner_inwardUnitNormal_le hΩ hZ₁_cl hL₂ hae₂ hab hη_pos.le
        fun u hu ↦ by
          rw [show (Z₂ u - Z₁ u) - (Z₂ a - Z₁ a) = -((Z₁ u - Z₂ u) - (Z₁ a - Z₂ a)) by abel,
            norm_neg]
          exact hosc_D k hk_lt u hu
      have hnorm_sym : (fun s : ℝ ↦ ‖Z₂ s.toNNReal - Z₁ s.toNNReal‖ ^ 2) =
          fun s : ℝ ↦ ‖D s.toNNReal‖ ^ 2 := funext fun s ↦ by
        change ‖Z₂ s.toNNReal - Z₁ s.toNNReal‖ ^ 2 = ‖Z₁ s.toNNReal - Z₂ s.toNNReal‖ ^ 2
        rw [norm_sub_rev]
      rw [hnorm_sym] at hb2
      change ∫ s in Ioc (a : ℝ) (b : ℝ), ⟪D a, inwardUnitNormal Ω (Z₁ s.toNNReal)⟫_ℝ ∂μ₁ ≤
        C₀ * (∫ s in Ioc (a : ℝ) (b : ℝ), ‖D s.toNNReal‖ ^ 2 ∂μ₁) + η * (L₁ b - L₁ a) at hb1
      dsimp only [a, b, C₀, μ₁, μ₂] at halg hqv hin_eq hb1 hb2 ⊢; linarith
    have hsum := Finset.sum_le_sum hstep_sq
    rw [Finset.sum_range_sub (fun k ↦ ‖D (sGrid N t k)‖ ^ 2), sGrid_self hN_ge t, sGrid_zero,
      hD0, norm_zero, zero_pow two_ne_zero, sub_zero] at hsum
    have hDsq_cont : Continuous (fun s : ℝ ↦ ‖D s.toNNReal‖ ^ 2) :=
      ((D.continuous.comp continuous_real_toNNReal).norm).pow 2
    have hp1 := setIntegral_Ioc_sGrid_sum (μ := μ₁) (f := fun s ↦ ‖D s.toNNReal‖ ^ 2) N t N
      (by rw [sGrid_self hN_ge t]; exact (hDsq_cont.continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self)
    have hp2 := setIntegral_Ioc_sGrid_sum (μ := μ₂) (f := fun s ↦ ‖D s.toNNReal‖ ^ 2) N t N
      (by rw [sGrid_self hN_ge t]; exact (hDsq_cont.continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self)
    rw [sGrid_self hN_ge t] at hp1 hp2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← hp1, ← hp2, Finset.sum_range_sub (fun k ↦ L₁ (sGrid N t k)),
      Finset.sum_range_sub (fun k ↦ L₂ (sGrid N t k)), sGrid_self hN_ge t, sGrid_zero, hL₁_0,
      hL₂_0, sub_zero, sub_zero] at hsum
    have herr : 3 * η * (L₁ t + L₂ t) ≤ ε' :=
      (mul_le_mul_of_nonneg_left (show L₁ t + L₂ t ≤ B from le_add_of_nonneg_right zero_le_one)
        (by positivity)).trans_eq (by dsimp only [η]; field_simp [hB_pos.ne'])
    linarith
  have hZ_eq : Z₁ = Z₂ := by
    suffices hD_zero : ∀ T : ℝ≥0, D T = 0 by
      ext t i; exact sub_eq_zero.mp (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hD_zero t))
    intro T; let F : C(ℝ≥0, ℝ) := L₁ + L₂
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ≥0) T)
        F.continuous.continuousOn) (4 * C₀ + 1)⁻¹ (by positivity)
    obtain ⟨K, hK_ge, hmesh⟩ := exists_pos_nat_div_lt T.coe_nonneg hδ_pos
    have hind : ∀ k ≤ K, ∀ u ≤ sGrid K T k, D u = 0 := by
      intro k hk; induction k with
      | zero => intro u hu; rw [sGrid_zero, nonpos_iff_eq_zero] at hu; rw [hu, hD0]
      | succ k' ih =>
        have hk'_lt : k' < K := Nat.lt_of_succ_le hk; have hprev := ih hk'_lt.le
        let a := sGrid K T k'; obtain ⟨uMax, huMax_mem, huMax_top⟩ := isCompact_Icc.exists_isMaxOn
          (nonempty_Icc.mpr (sGrid_mono K T (Nat.le_succ k')))
          ((D.continuous.norm.pow 2).continuousOn)
        have hF_step : F uMax - F a ≤ (4 * C₀ + 1)⁻¹ := by
          have ha_Icc : a ∈ Icc (0 : ℝ≥0) T :=
            ⟨zero_le, (sGrid_mono K T hk'_lt.le).trans_eq (sGrid_self hK_ge T)⟩
          have hu_Icc : uMax ∈ Icc (0 : ℝ≥0) T :=
            ⟨zero_le, huMax_mem.2.trans ((sGrid_mono K T hk).trans_eq (sGrid_self hK_ge T))⟩
          have hd : dist uMax a < δ := by
            rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huMax_mem.1))]
            exact (sub_le_sub_right (NNReal.coe_le_coe.mpr huMax_mem.2) _).trans_lt
              ((sGrid_succ_sub K T k').trans_lt hmesh)
          exact (le_abs_self _).trans (Real.dist_eq _ _ ▸ hδ uMax hu_Icc a ha_Icc hd).le
        have hint_le : ∀ (L' : C(ℝ≥0, ℝ)) (hL' : Monotone L'),
            ∫ s in Ioc (0 : ℝ) (uMax : ℝ), ‖D s.toNNReal‖ ^ 2
              ∂(monotonePathStieltjes L' hL').measure ≤ ‖D uMax‖ ^ 2 * (L' uMax - L' a) :=
          fun L' hL' ↦ by
            let μ' := (monotonePathStieltjes L' hL').measure
            have hDsq : Continuous (fun s : ℝ ↦ ‖D s.toNNReal‖ ^ 2) :=
              ((D.continuous.comp continuous_real_toNNReal).norm).pow 2
            have hunion := Ioc_union_Ioc_eq_Ioc a.coe_nonneg (NNReal.coe_le_coe.mpr huMax_mem.1)
            have hi1 : IntegrableOn (fun s : ℝ ↦ ‖D s.toNNReal‖ ^ 2) (Ioc (0 : ℝ) (a : ℝ)) μ' :=
              (hDsq.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
            have hi2 : IntegrableOn (fun s : ℝ ↦ ‖D s.toNNReal‖ ^ 2) (Ioc (a : ℝ) (uMax : ℝ)) μ' :=
              (hDsq.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
            rw [← hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              hi1 hi2]
            have hzero1 : ∫ s in Ioc (0 : ℝ) (a : ℝ), ‖D s.toNNReal‖ ^ 2 ∂μ' = 0 :=
              setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
                rw [hprev s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2), norm_zero,
                  zero_pow two_ne_zero]
            have hfin2 : μ' (Ioc (a : ℝ) (uMax : ℝ)) < ⊤ := by
              simp [μ', StieltjesFunction.measure_Ioc]
            rw [hzero1, zero_add]
            refine (setIntegral_mono_on hi2 (integrableOn_const (C := ‖D uMax‖ ^ 2) hfin2.ne)
              measurableSet_Ioc fun s hs ↦ ?_).trans_eq ?_
            · exact huMax_top ⟨(Real.le_toNNReal_iff_coe_le (a.coe_nonneg.trans hs.1.le)).mpr
                hs.1.le, (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans huMax_mem.2⟩
            · rw [setIntegral_const, measureReal_Ioc_monotonePathStieltjes L' hL' huMax_mem.1,
                smul_eq_mul, mul_comm]
        have hsum_le : (∫ s in Ioc (0 : ℝ) (uMax : ℝ), ‖D s.toNNReal‖ ^ 2 ∂μ₁) +
            (∫ s in Ioc (0 : ℝ) (uMax : ℝ), ‖D s.toNNReal‖ ^ 2 ∂μ₂) ≤
            ‖D uMax‖ ^ 2 * (F uMax - F a) := by
          have h1 := hint_le L₁ hL₁; have h2 := hint_le L₂ hL₂
          change _ ≤ ‖D uMax‖ ^ 2 * ((L₁ uMax + L₂ uMax) - (L₁ a + L₂ a)); linarith
        have hhalf : 2 * C₀ * (F uMax - F a) ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left hF_step (by positivity)).trans
            (by rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith)
        have hDu_sq : ‖D uMax‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖D uMax‖ ^ 2 :=
          ((hchain uMax).trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))).trans
            (by rw [show 2 * C₀ * (‖D uMax‖ ^ 2 * (F uMax - F a)) =
              (2 * C₀ * (F uMax - F a)) * ‖D uMax‖ ^ 2 by ring]
                exact mul_le_mul_of_nonneg_right hhalf (sq_nonneg _))
        have hDu_zero : ‖D uMax‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
        intro u hu; rcases le_or_gt u a with hua | hau
        · exact hprev u hua
        · exact norm_eq_zero.mp
            (sq_eq_zero_iff.mp (le_antisymm (hDu_zero ▸ huMax_top ⟨hau.le, hu⟩) (sq_nonneg _)))
    exact hind K le_rfl T (by rw [sGrid_self hK_ge T])
  refine ⟨hZ_eq, ?_⟩; subst hZ_eq; ext t
  refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε' hε' ↦ ?_))
  rw [zero_add]
  have hL1t : 0 ≤ L₁ t := hL₁_0 ▸ hL₁ zero_le; have hL2t : 0 ≤ L₂ t := hL₂_0 ▸ hL₂ zero_le
  let B : ℝ := L₁ t + L₂ t + 1; have hB_pos : 0 < B := by positivity
  let η : ℝ := ε' / B; have hη_pos : 0 < η := div_pos hε' hB_pos
  let nZ : ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun u ↦ normalExt hΩ (Z₁ u)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ≥0) t)
      ((continuous_normalExt hΩ).comp Z₁.continuous).continuousOn) η hη_pos
  obtain ⟨N, hN_ge, hmesh⟩ := exists_pos_nat_div_lt t.coe_nonneg hδ_pos
  have hvec_eq : ∀ k < N, ∫ s in Ioc (sGrid N t k : ℝ) (sGrid N t (k + 1) : ℝ),
        inwardUnitNormal Ω (Z₁ s.toNNReal) ∂μ₁ =
      ∫ s in Ioc (sGrid N t k : ℝ) (sGrid N t (k + 1) : ℝ),
        inwardUnitNormal Ω (Z₁ s.toNNReal) ∂μ₂ := fun k _ ↦ by
    have h := hD_inc (sGrid_mono N t (Nat.le_succ k))
    have h0 : D (sGrid N t (k + 1)) - D (sGrid N t k) = 0 := by simp [D]
    exact sub_eq_zero.mp (h0 ▸ h).symm
  have happrox : ∀ (L' : C(ℝ≥0, ℝ)) (hL' : Monotone L') (hL'0 : L' 0 = 0)
      (hae' : ∀ᵐ s ∂(monotonePathStieltjes L' hL').measure, 0 < s → Z₁ s.toNNReal ∈ frontier Ω),
      |(∑ k ∈ Finset.range N, ⟪nZ (sGrid N t k),
          ∫ s in Ioc (sGrid N t k : ℝ) (sGrid N t (k + 1) : ℝ),
            inwardUnitNormal Ω (Z₁ s.toNNReal) ∂(monotonePathStieltjes L' hL').measure⟫_ℝ) -
        L' t| ≤ η * L' t := fun L' hL' hL'0 hae' ↦ by
    let μ' := (monotonePathStieltjes L' hL').measure
    have hlt_tel : L' t = ∑ k ∈ Finset.range N, (L' (sGrid N t (k + 1)) - L' (sGrid N t k)) := by
      rw [Finset.sum_range_sub (fun k ↦ L' (sGrid N t k)), sGrid_self hN_ge t, sGrid_zero, hL'0,
        sub_zero]
    conv_lhs => rw [hlt_tel, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun k ↦ η * (L' (sGrid N t (k + 1)) - L' (sGrid N t k))) fun k hk ↦ ?_).trans_eq ?_)
    · have hk_lt : k < N := Finset.mem_range.mp hk
      let a := sGrid N t k; let b := sGrid N t (k + 1)
      have hab : a ≤ b := sGrid_mono N t (Nat.le_succ k)
      have hf' : μ' (Ioc (a : ℝ) (b : ℝ)) < ⊤ := by simp [μ', StieltjesFunction.measure_Ioc]
      have hclm := (innerSL ℝ (nZ a)).integral_comp_comm
        (integrableOn_inwardUnitNormal_comp hΩ Z₁ hL' a b)
      simp only [innerSL_apply_apply] at hclm
      have h1_int : L' b - L' a = ∫ _ in Ioc (a : ℝ) (b : ℝ), (1 : ℝ) ∂μ' := by
        rw [setIntegral_const, measureReal_Ioc_monotonePathStieltjes L' hL' hab, smul_eq_mul,
          mul_one]
      have hi1 : IntegrableOn (fun s : ℝ ↦ ⟪nZ a, inwardUnitNormal Ω (Z₁ s.toNNReal)⟫_ℝ)
          (Ioc (a : ℝ) (b : ℝ)) μ' :=
        (innerSL ℝ (nZ a)).integrable_comp (integrableOn_inwardUnitNormal_comp hΩ Z₁ hL' a b)
      change |⟪nZ a, ∫ s in Ioc (a : ℝ) (b : ℝ), inwardUnitNormal Ω (Z₁ s.toNNReal) ∂μ'⟫_ℝ -
        (L' b - L' a)| ≤ η * (L' b - L' a)
      conv_lhs => rw [← hclm, h1_int, ← integral_sub hi1 (integrableOn_const (C := (1 : ℝ)) hf'.ne)]
      have hae_bd : ∀ᵐ s ∂μ'.restrict (Ioc (a : ℝ) (b : ℝ)),
          |⟪nZ a, inwardUnitNormal Ω (Z₁ s.toNNReal)⟫_ℝ - 1| ≤ η := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae'] with s hs hs_fr
        have hs_pos : 0 < s := lt_of_le_of_lt a.coe_nonneg hs.1; have hfr := hs_fr hs_pos
        have hnZ_s : nZ s.toNNReal = inwardUnitNormal Ω (Z₁ s.toNNReal) :=
          normalExt_eq_on_frontier hΩ hfr
        have hs_Icc : s.toNNReal ∈ Icc (0 : ℝ≥0) t :=
          ⟨zero_le, (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans
            ((sGrid_mono N t hk_lt).trans_eq (sGrid_self hN_ge t))⟩
        have ha_Icc : a ∈ Icc (0 : ℝ≥0) t :=
          ⟨zero_le, (sGrid_mono N t hk_lt.le).trans_eq (sGrid_self hN_ge t)⟩
        have hd : dist a s.toNNReal < δ := by
          rw [dist_comm, NNReal.dist_eq, Real.coe_toNNReal s hs_pos.le,
            abs_of_nonneg (by linarith [hs.1])]
          exact (sub_le_sub_right hs.2 _).trans_lt ((sGrid_succ_sub N t k).trans_lt hmesh)
        have hd_le : ‖nZ a - inwardUnitNormal Ω (Z₁ s.toNNReal)‖ ≤ η := by
          rw [← hnZ_s, ← dist_eq_norm]; exact (hδ a ha_Icc s.toNNReal hs_Icc hd).le
        rw [show (1 : ℝ) = ⟪inwardUnitNormal Ω (Z₁ s.toNNReal),
          inwardUnitNormal Ω (Z₁ s.toNNReal)⟫_ℝ by
            rw [real_inner_self_eq_norm_sq, hΩ.norm_inwardUnitNormal hfr, one_pow],
          ← inner_sub_left]
        exact (abs_real_inner_le_norm _ _).trans
          (by rw [hΩ.norm_inwardUnitNormal hfr, mul_one]; exact hd_le)
      exact abs_integral_le_integral_abs.trans
        ((integral_mono_ae (hi1.sub (integrableOn_const (C := (1 : ℝ)) hf'.ne)).abs
          (integrableOn_const (C := η) hf'.ne) hae_bd).trans_eq
          (by rw [setIntegral_const, measureReal_Ioc_monotonePathStieltjes L' hL' hab, smul_eq_mul,
            mul_comm]))
    · rw [← Finset.mul_sum, ← hlt_tel]
  have hap1 := happrox L₁ hL₁ hL₁_0 hae₁; have hap2 := happrox L₂ hL₂ hL₂_0 hae₂
  have hsums_eq : (∑ k ∈ Finset.range N, ⟪nZ (sGrid N t k),
      ∫ s in Ioc (sGrid N t k : ℝ) (sGrid N t (k + 1) : ℝ),
        inwardUnitNormal Ω (Z₁ s.toNNReal) ∂μ₁⟫_ℝ) =
      ∑ k ∈ Finset.range N, ⟪nZ (sGrid N t k),
        ∫ s in Ioc (sGrid N t k : ℝ) (sGrid N t (k + 1) : ℝ),
          inwardUnitNormal Ω (Z₁ s.toNNReal) ∂μ₂⟫_ℝ :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hvec_eq k (Finset.mem_range.mp hk)]
  rw [hsums_eq] at hap1
  let S₂ := ∑ k ∈ Finset.range N, ⟪nZ (sGrid N t k),
    ∫ s in Ioc (sGrid N t k : ℝ) (sGrid N t (k + 1) : ℝ), inwardUnitNormal Ω (Z₁ s.toNNReal) ∂μ₂⟫_ℝ
  have htri : |L₁ t - L₂ t| ≤ η * (L₁ t + L₂ t) := by
    linarith [abs_sub_le (L₁ t) S₂ (L₂ t), abs_sub_comm (L₁ t) S₂]
  have hB_ge : L₁ t + L₂ t ≤ B := le_add_of_nonneg_right zero_le_one
  exact (htri.trans (mul_le_mul_of_nonneg_left hB_ge hη_pos.le)).trans_eq
    (div_mul_cancel₀ ε' hB_pos.ne')
end PredicateAndUniqueness

/-! ### 3. Global Existence and Uniform Convergence of Dyadic Step-Projections -/
section ExistenceAndStepConvergence
variable {d : ℕ}
private lemma subset_Icc_nat_of_isCompact {K : Set ℝ≥0} (hK : IsCompact K) :
    ∃ N : ℕ, K ⊆ Icc (0 : ℝ≥0) N := by
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall 0; obtain ⟨N, hN⟩ := exists_nat_ge B
  refine ⟨N, fun t ht ↦ ⟨zero_le, ?_⟩⟩
  have h1 : (t : ℝ) ≤ B := by simpa [NNReal.dist_eq, abs_of_nonneg t.coe_nonneg] using hB ht
  exact_mod_cast h1.trans hN
private lemma tendstoUniformlyOn_Icc_of_tendsto_compactOpen {Y : Type*} [PseudoMetricSpace Y]
    {F : ℕ → C(ℝ≥0, Y)} {f : C(ℝ≥0, Y)} (hF : Tendsto F atTop (𝓝 f)) (T : ℝ≥0) :
    TendstoUniformlyOn (fun m u ↦ F m u) f atTop (Icc (0 : ℝ≥0) T) :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp
    (ContinuousMap.tendsto_compactOpen_restrict hF (Icc (0 : ℝ≥0) T)) ε hε).mono fun _ hm u hu ↦
      dist_comm (f u) _ ▸ (ContinuousMap.dist_lt_iff hε).mp hm ⟨u, hu⟩
private lemma tendsto_dyadicInterp_of_tendsto_data {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_le : ρ ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹) {zSeq : ℕ → EuclideanSpace ℝ (Fin d)}
    (hzSeq : ∀ m, zSeq m ∈ closure Ω) {z : EuclideanSpace ℝ (Fin d)}
    (hz_lim : Tendsto zSeq atTop (𝓝 z)) {wSeq : ℕ → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    {w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hw_lim : Tendsto wSeq atTop (𝓝 w)) {nSeq : ℕ → ℕ}
    (hnSeq : Tendsto nSeq atTop atTop) : ∃ Z L, IsSkorokhodSolution Ω z w Z L ∧
      Tendsto (fun m ↦ skorokhodDyadicInterp (nSeq m)
          (fun k ↦ skorokhodStepState Ω ρ (zSeq m) (nSeq m) k (wSeq m))) atTop (𝓝 Z) ∧
      Tendsto (fun m ↦ skorokhodDyadicInterp (nSeq m)
          (fun k ↦ skorokhodStepLocalTime Ω ρ (zSeq m) (nSeq m) k (wSeq m))) atTop (𝓝 L) := by
  let Ln : ℝ := 8 * M + 4 / r₀
  have hLn_pos : 0 < Ln := by have := hΩ.radius_pos; have := hΩ.bound_pos; positivity
  let ZSeq : ℕ → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := fun m ↦
    skorokhodDyadicInterp (nSeq m) (fun k ↦ skorokhodStepState Ω ρ (zSeq m) (nSeq m) k (wSeq m))
  let LSeq : ℕ → C(ℝ≥0, ℝ) := fun m ↦
    skorokhodDyadicInterp (nSeq m) (fun k ↦ skorokhodStepLocalTime Ω ρ (zSeq m) (nSeq m) k (wSeq m))
  have hsubseq_limit : ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop →
      ∃ (Z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (L : C(ℝ≥0, ℝ)) (χ : ℕ → ℕ),
        IsSkorokhodSolution Ω z w Z L ∧ Tendsto (fun m ↦ ZSeq (ψ (χ m))) atTop (𝓝 Z) ∧
          Tendsto (fun m ↦ LSeq (ψ (χ m))) atTop (𝓝 L) := fun ψ hψ ↦ by
    obtain ⟨Z, L, χ, hφ_top, hZ_cl, hL0, hL_mono, hZφ, hLφ, hw_step_ev⟩ :=
      exists_subseq_tendsto_skorokhodDyadicInterp hΩ hρ_pos hρ_le hzSeq hz_lim hw_lim hnSeq ψ hψ
    let φ : ℕ → ℕ := fun m ↦ ψ (χ m)
    have hZφ_pt : ∀ t, Tendsto (fun m ↦ ZSeq (φ m) t) atTop (𝓝 (Z t)) :=
      fun t ↦ ((continuous_eval_const t).tendsto Z).comp hZφ
    have hLφ_pt : ∀ t, Tendsto (fun m ↦ LSeq (φ m) t) atTop (𝓝 (L t)) :=
      fun t ↦ ((continuous_eval_const t).tendsto L).comp hLφ
    have hpow_φ_lim : Tendsto (fun m ↦ (1 / 2 : ℝ) ^ nSeq (φ m)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).comp (hnSeq.comp hφ_top)
    have hLSeq_mono : ∀ m, Monotone (LSeq (φ m)) := fun m ↦ monotone_skorokhodDyadicInterp _
      (monotone_nat_of_le_succ fun k ↦ by
        rw [skorokhodStepLocalTime_succ]
        linarith [skorokhodStepPush_nonneg Ω ρ (zSeq (φ m)) (nSeq (φ m)) k (wSeq (φ m))])
    have hLSeq0 : ∀ m, LSeq (φ m) 0 = 0 := fun m ↦ by simp [LSeq]
    have hZφ_unif := tendstoUniformlyOn_Icc_of_tendsto_compactOpen hZφ
    have hae_fr : ∀ᵐ s ∂(monotonePathStieltjes L hL_mono).measure,
        0 < s → Z s.toNNReal ∈ frontier Ω := by
      refine ae_mem_frontier_of_flat_on_open hΩ.isOpen hZ_cl hL_mono
        fun q₀ q₁ q₂ q₃ _ h01 h12 h23 hmem_Ω ↦ ?_
      obtain ⟨δ_Ω, hδ_Ω_pos, hball_Ω⟩ :=
        exists_ball_subset_open_on_Icc hΩ.isOpen (h01.le.trans (h12.trans h23.le)) hmem_Ω
      have hgap : 0 < min ((q₁ : ℝ) - q₀) ((q₃ : ℝ) - q₂) :=
        lt_min (sub_pos.mpr (NNReal.coe_lt_coe.mpr h01)) (sub_pos.mpr (NNReal.coe_lt_coe.mpr h23))
      have hLq_eq : ∀ᶠ m in atTop, LSeq (φ m) q₂ = LSeq (φ m) q₁ := by
        filter_upwards [hpow_φ_lim.eventually (gt_mem_nhds hgap),
          Metric.tendstoUniformlyOn_iff.mp (hZφ_unif q₃) (δ_Ω / 2) (half_pos hδ_Ω_pos),
          hw_step_ev q₃ (half_pos hδ_Ω_pos)] with m hm_pow hm_unif ⟨hpow1, hm_w⟩
        let n := nSeq (φ m); have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        let k₁ := Nat.floor ((2 : ℝ) ^ n * (q₁ : ℝ)); let k₂ := Nat.floor ((2 : ℝ) ^ n * (q₂ : ℝ))
        have hk_le : k₁ ≤ k₂ :=
          Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr h12) hpow_pos.le)
        have hpush_zero : ∀ j, k₁ ≤ j → j ≤ k₂ →
            skorokhodStepPush Ω ρ (zSeq (φ m)) n j (wSeq (φ m)) = 0 := fun j hj1 hj2 ↦ by
          have hstep_lt : 1 / (2 : ℝ) ^ n < min ((q₁ : ℝ) - q₀) ((q₃ : ℝ) - q₂) := by
            simpa only [one_div, inv_pow] using hm_pow
          have ht_j_lo : (q₀ : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ n := by
            have h2 : (q₁ : ℝ) - 1 / (2 : ℝ) ^ n ≤ (k₁ : ℝ) / (2 : ℝ) ^ n := by
              rw [show (q₁ : ℝ) - 1 / (2 : ℝ) ^ n =
                ((2 : ℝ) ^ n * (q₁ : ℝ) - 1) / (2 : ℝ) ^ n by field_simp [hpow_pos.ne']]
              exact div_le_div_of_nonneg_right
                (by linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ n * (q₁ : ℝ))]) hpow_pos.le
            linarith [div_le_div_of_nonneg_right (Nat.cast_le.mpr hj1) hpow_pos.le,
              hstep_lt.trans_le (min_le_left _ _)]
          have ht_j_hi : (j : ℝ) / (2 : ℝ) ^ n ≤ (q₃ : ℝ) := by
            have h2 : (j : ℝ) / (2 : ℝ) ^ n ≤ (q₂ : ℝ) := (div_le_iff₀ hpow_pos).mpr
              (by linarith [show (j : ℝ) ≤ k₂ from Nat.cast_le.mpr hj2,
                Nat.floor_le (show 0 ≤ (2 : ℝ) ^ n * (q₂ : ℝ) by positivity)])
            linarith [NNReal.coe_lt_coe.mpr h23]
          let tj : ℝ≥0 := (j : ℝ≥0) / (2 : ℝ≥0) ^ n; have htj_Icc : tj ∈ Icc q₀ q₃ :=
            ⟨NNReal.coe_le_coe.mp (by dsimp [tj]; push_cast; exact ht_j_lo),
              NNReal.coe_le_coe.mp (by dsimp [tj]; push_cast; exact ht_j_hi)⟩
          have hZj_dist : ‖skorokhodStepState Ω ρ (zSeq (φ m)) n j (wSeq (φ m)) - Z tj‖ <
              δ_Ω / 2 := by
            rw [← skorokhodDyadicInterp_grid n
              (fun k ↦ skorokhodStepState Ω ρ (zSeq (φ m)) n k (wSeq (φ m))) j,
              norm_sub_rev, ← dist_eq_norm]
            exact hm_unif tj ⟨zero_le, htj_Icc.2⟩
          have hs1 : (1 : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
            dsimp only [n, φ]; simpa only [one_div, inv_pow] using hpow1.le
          have htj1_mem : ((j + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) ∈ Icc (0 : ℝ≥0) (q₃ + 2) :=
            ⟨zero_le, NNReal.coe_le_coe.mp (by push_cast; rw [add_div]; linarith :
              (((j + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) ≤ ((q₃ + 2 : ℝ≥0) : ℝ))⟩
          have hΔ_lt := hm_w _ htj1_mem tj ⟨zero_le, htj_Icc.2.trans le_self_add⟩ (by
            dsimp only [tj, n, φ]; push_cast
            rw [add_div, add_sub_cancel_left, abs_of_nonneg (by positivity), one_div_pow])
          let yj := skorokhodStepState Ω ρ (zSeq (φ m)) n j (wSeq (φ m)) + clampIncrement ρ
            (wSeq (φ m) ((j + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - wSeq (φ m) tj)
          have hyj_ball : yj ∈ ball (Z tj) δ_Ω := by
            rw [mem_ball, dist_eq_norm, show yj - Z tj =
              (skorokhodStepState Ω ρ (zSeq (φ m)) n j (wSeq (φ m)) - Z tj) + clampIncrement ρ
                (wSeq (φ m) ((j + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - wSeq (φ m) tj) by dsimp [yj]; abel]
            dsimp only [φ] at hΔ_lt ⊢
            linarith [norm_add_le (skorokhodStepState Ω ρ (zSeq (φ m)) n j (wSeq (φ m)) - Z tj)
                (clampIncrement ρ (wSeq (φ m) ((j + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - wSeq (φ m) tj)),
              (norm_clampIncrement_le_norm hρ_pos.le _).trans_lt hΔ_lt]
          change ‖tubularProjection Ω yj - yj‖ = 0
          rw [tubularProjection_eq_self (subset_closure (hball_Ω tj htj_Icc hyj_ball)),
            sub_self, norm_zero]
        have hxL_eq : ∀ j, k₁ ≤ j → j ≤ k₂ + 1 →
            skorokhodStepLocalTime Ω ρ (zSeq (φ m)) n j (wSeq (φ m)) =
              skorokhodStepLocalTime Ω ρ (zSeq (φ m)) n k₁ (wSeq (φ m)) := by
          intro j hj1 hj2; induction j, hj1 using Nat.le_induction with
          | base => rfl
          | succ j' hj' ih =>
            rw [skorokhodStepLocalTime_succ, ih (by omega), hpush_zero j' hj' (by omega), add_zero]
        have hq₁_val : LSeq (φ m) q₁ =
            skorokhodStepLocalTime Ω ρ (zSeq (φ m)) n k₁ (wSeq (φ m)) := by
          dsimp only [LSeq]; rw [skorokhodDyadicInterp_apply]
          change skorokhodStepLocalTime _ _ _ n k₁ _ + _ • (skorokhodStepLocalTime _ _ _ n (k₁ + 1)
            _ - skorokhodStepLocalTime _ _ _ n k₁ _) = _
          rw [hxL_eq (k₁ + 1) (Nat.le_succ k₁) (by omega), sub_self, smul_zero, add_zero]
        have hq₂_val : LSeq (φ m) q₂ =
            skorokhodStepLocalTime Ω ρ (zSeq (φ m)) n k₁ (wSeq (φ m)) := by
          dsimp only [LSeq]; rw [skorokhodDyadicInterp_apply]
          change skorokhodStepLocalTime _ _ _ n k₂ _ + _ • (skorokhodStepLocalTime _ _ _ n (k₂ + 1)
            _ - skorokhodStepLocalTime _ _ _ n k₂ _) = _
          rw [hxL_eq k₂ hk_le (Nat.le_succ k₂), hxL_eq (k₂ + 1) (by omega) le_rfl,
            sub_self, smul_zero, add_zero]
        rw [hq₁_val, hq₂_val]
      exact tendsto_nhds_unique (hLφ_pt q₂) ((hLφ_pt q₁).congr' (hLq_eq.mono fun _ h ↦ h.symm))
    refine ⟨Z, L, χ, ⟨hZ_cl, hL0, hL_mono, hae_fr, fun i t ↦ ?_⟩, hZφ, hLφ⟩
    let gSeq : ℕ → ℝ≥0 → ℝ := fun m u ↦ normalCoordExt hΩ i (ZSeq (φ m) u)
    let gLim : ℝ≥0 → ℝ := fun u ↦ normalCoordExt hΩ i (Z u)
    have hgSeq_cont : ∀ m, Continuous (gSeq m) := fun m ↦
      (lipschitzWith_normalCoordExt hΩ i).continuous.comp (ZSeq (φ m)).continuous
    have hgLim_cont : Continuous gLim :=
      (lipschitzWith_normalCoordExt hΩ i).continuous.comp Z.continuous
    have hg_unif : TendstoUniformlyOn gSeq gLim atTop (Icc (0 : ℝ≥0) t) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; have hpos : 0 < Ln + 1 := by positivity
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hZφ_unif t) (ε / (Ln + 1))
        (div_pos hε hpos)] with m hm u hu
      have hlip := (lipschitzWith_normalCoordExt hΩ i).dist_le_mul (Z u) (ZSeq (φ m) u)
      rw [Real.coe_toNNReal _ hLn_pos.le] at hlip
      exact hlip.trans_lt ((mul_le_mul_of_nonneg_left (hm u hu).le hLn_pos.le).trans_lt
        ((mul_lt_mul_of_pos_right (by linarith : Ln < Ln + 1) (div_pos hε hpos)).trans_eq
          (mul_div_cancel₀ ε hpos.ne')))
    have hHB := tendsto_setIntegral_monotonePathStieltjes hLSeq_mono hLSeq0 hL_mono hL0
      hLφ_pt hgSeq_cont hgLim_cont t hg_unif
    have hdisc_diff : Tendsto
        (fun m ↦ ZSeq (φ m) t i - (zSeq (φ m) i + (wSeq (φ m) t i - wSeq (φ m) 0 i) +
          ∫ s in Ioc (0 : ℝ) (t : ℝ), gSeq m s.toNNReal
            ∂(monotonePathStieltjes (LSeq (φ m)) (hLSeq_mono m)).measure)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε; let BL : ℝ := L (t + 1) + 1
      have hBL_pos : 0 < BL := by have : 0 ≤ L (t + 1) := hL0 ▸ hL_mono zero_le; positivity
      let ηw : ℝ := min ρ (min (ε / 16) (ε / (16 * (Ln + 1) * BL)))
      have hηw_pos : 0 < ηw := lt_min hρ_pos (lt_min (by positivity) (div_pos hε (by positivity)))
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
        (((hLφ_pt (t + 1)).eventually (gt_mem_nhds (lt_add_one (L (t + 1))))).and
          (hw_step_ev t hηw_pos))
      refine ⟨M₀, fun m hm ↦ ?_⟩
      obtain ⟨hLm_bd, hpow1, hw_m⟩ := hM₀ m hm
      let n := nSeq (φ m); let k := Nat.floor ((2 : ℝ) ^ n * (t : ℝ))
      let tk : ℝ≥0 := (k : ℝ≥0) / (2 : ℝ≥0) ^ n
      let Zmk := fun l ↦ skorokhodStepState Ω ρ (zSeq (φ m)) n l (wSeq (φ m))
      let dmk := fun l ↦ skorokhodStepPush Ω ρ (zSeq (φ m)) n l (wSeq (φ m))
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hstep_le1 : (1 : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
        dsimp only [n, φ]; simpa only [one_div, inv_pow] using hpow1.le
      have htk_le_t : tk ≤ t := NNReal.coe_le_coe.mp <| by
        dsimp [tk]; push_cast; exact (div_le_iff₀ hpow_pos).mpr
          (by linarith [Nat.floor_le (show 0 ≤ (2 : ℝ) ^ n * (t : ℝ) by positivity)])
      have hw_grid : ∀ j ≤ k, ‖wSeq (φ m) ((j + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) -
          wSeq (φ m) ((j : ℝ≥0) / (2 : ℝ≥0) ^ n)‖ < ηw := fun j hj ↦ by
        have hj_le_t : ((j : ℝ≥0) / (2 : ℝ≥0) ^ n) ≤ t :=
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)).trans htk_le_t
        have hj_r : (j : ℝ) / (2 : ℝ) ^ n ≤ (t : ℝ) := by exact_mod_cast hj_le_t
        have hj1_mem : ((j + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) ∈ Icc (0 : ℝ≥0) (t + 2) :=
          ⟨zero_le, NNReal.coe_le_coe.mp (by push_cast; rw [add_div]; linarith :
            (((j + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) ≤ ((t + 2 : ℝ≥0) : ℝ))⟩
        exact hw_m _ hj1_mem _ ⟨zero_le, hj_le_t.trans le_self_add⟩ (by
          dsimp only [n, φ]; push_cast
          rw [add_div, add_sub_cancel_left, abs_of_nonneg (by positivity), one_div_pow])
      have hstep_2lip : ∀ j, ‖Zmk (j + 1) - Zmk j‖ ≤
          2 * ‖wSeq (φ m) ((j + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) -
            wSeq (φ m) ((j : ℝ≥0) / (2 : ℝ≥0) ^ n)‖ := fun j ↦
        norm_skorokhodStepState_succ_sub_le hΩ hρ_pos.le hρ_le (hzSeq (φ m)) n j (wSeq (φ m))
      have htel : Zmk k i = zSeq (φ m) i + (wSeq (φ m) tk i - wSeq (φ m) 0 i) +
          ∑ j ∈ Finset.range k, normalCoordExt hΩ i (Zmk (j + 1)) * dmk j := by
        have hrec : ∀ j ≤ k, Zmk j i = zSeq (φ m) i +
            (wSeq (φ m) ((j : ℝ≥0) / (2 : ℝ≥0) ^ n) i - wSeq (φ m) 0 i) +
            ∑ l ∈ Finset.range j, normalCoordExt hΩ i (Zmk (l + 1)) * dmk l := by
          intro j hj; induction j with
          | zero => simp [Zmk]
          | succ j' ih =>
            have hj'_lt : j' < k := Nat.lt_of_succ_le hj; have hcl_eq := clampIncrement_eq_self
              ((hw_grid j' hj'_lt.le).le.trans (min_le_left _ _))
            have hstep := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
              (skorokhodStepState_succ_sub hΩ ρ (hzSeq (φ m)) n j' (wSeq (φ m)))
            rw [hcl_eq] at hstep
            simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hstep
            have hn_term : dmk j' * (inwardUnitNormal Ω (Zmk (j' + 1))) i =
                normalCoordExt hΩ i (Zmk (j' + 1)) * dmk j' := by
              rcases eq_or_lt_of_le (skorokhodStepPush_nonneg Ω ρ (zSeq (φ m)) n j' (wSeq (φ m)))
                with hd0 | hdpos
              · dsimp only [dmk]; rw [← hd0]; ring
              · rw [normalCoordExt_eq_on_frontier hΩ i
                  (skorokhodStepState_succ_mem_frontier_of_push_pos hΩ (hzSeq (φ m)) hdpos),
                  mul_comm]
            rw [Finset.sum_range_succ,
              show (((j' + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) = ((j' + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) by
                push_cast; rfl]
            dsimp only [Zmk, dmk] at ih hn_term ⊢; linarith [ih hj'_lt.le, hn_term]
        exact hrec k le_rfl
      have herr_Z : |ZSeq (φ m) t i - Zmk k i| ≤ 2 * ηw :=
        (abs_apply_le_norm _ i).trans (((norm_skorokhodDyadicInterp_sub_floor_le n Zmk t).1.trans
          (hstep_2lip k)).trans (by linarith [(hw_grid k le_rfl).le]))
      have herr_w : |wSeq (φ m) t i - wSeq (φ m) tk i| ≤ ηw := by
        have ht_tk : |(t : ℝ) - (tk : ℝ)| ≤ (1 / 2 : ℝ) ^ n := by
          rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr htk_le_t)),
            show (t : ℝ) - (tk : ℝ) = ((2 : ℝ) ^ n * (t : ℝ) - (k : ℝ)) / (2 : ℝ) ^ n by
              dsimp only [tk]; push_cast; field_simp [hpow_pos.ne'], one_div_pow]
          exact div_le_div_of_nonneg_right
            (by linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ n * (t : ℝ))]) hpow_pos.le
        exact (abs_apply_le_norm (wSeq (φ m) t - wSeq (φ m) tk) i).trans
          (hw_m t ⟨zero_le, le_self_add⟩ tk ⟨zero_le, htk_le_t.trans le_self_add⟩ ht_tk).le
      let μm := (monotonePathStieltjes (LSeq (φ m)) (hLSeq_mono m)).measure
      have hi_all : IntegrableOn (fun s : ℝ ↦ gSeq m s.toNNReal) (Ioc (0 : ℝ) (t : ℝ)) μm :=
        (((hgSeq_cont m).comp continuous_real_toNNReal).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hunion_tk := Ioc_union_Ioc_eq_Ioc tk.coe_nonneg (NNReal.coe_le_coe.mpr htk_le_t)
      have hsplit_tk := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hi_all.mono_set (hunion_tk ▸ subset_union_left))
        (hi_all.mono_set (hunion_tk ▸ subset_union_right))
      rw [hunion_tk] at hsplit_tk
      have herr_tail : |∫ s in Ioc (tk : ℝ) (t : ℝ), gSeq m s.toNNReal ∂μm| ≤ ηw := by
        have hfin : μm (Ioc (tk : ℝ) (t : ℝ)) < ⊤ := by simp [μm, StieltjesFunction.measure_Ioc]
        rw [← Real.norm_eq_abs]
        have hle := norm_setIntegral_le_of_norm_le_const (C := 1) hfin fun s _ ↦ by
          rw [Real.norm_eq_abs]; exact abs_normalCoordExt_le_one hΩ i (ZSeq (φ m) s.toNNReal)
        rw [one_mul, measureReal_Ioc_monotonePathStieltjes (LSeq (φ m)) (hLSeq_mono m) htk_le_t]
          at hle
        have ht_le_k1 : t ≤ ((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := NNReal.coe_le_coe.mp <| by
          push_cast; have h1 : (2 : ℝ) ^ n * (t : ℝ) ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one _).le
          exact (le_div_iff₀ hpow_pos).mpr (by rw [mul_comm]; exact h1)
        have hinc_le : LSeq (φ m) t - LSeq (φ m) tk ≤ dmk k :=
          (sub_le_sub_right (hLSeq_mono m ht_le_k1) _).trans_eq (by
            dsimp only [LSeq, tk, dmk]
            rw [skorokhodDyadicInterp_grid, skorokhodDyadicInterp_grid,
              skorokhodStepLocalTime_succ, add_sub_cancel_left])
        exact (hle.trans hinc_le).trans
          (((skorokhodStepPush_le (ρ := ρ) (hzSeq (φ m)) hρ_pos.le n k (wSeq (φ m))).trans
            (min_le_right _ _)).trans (hw_grid k le_rfl).le)
      have herr_head : |(∫ s in Ioc (0 : ℝ) (tk : ℝ), gSeq m s.toNNReal ∂μm) -
          ∑ j ∈ Finset.range k, normalCoordExt hΩ i (Zmk (j + 1)) * dmk j| ≤
          2 * Ln * ηw * BL := by
        rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
        · suffices 0 ≤ 2 * Ln * ηw * BL by dsimp only [tk]; rw [hk0]; simpa
          positivity
        · have hsGrid_eq : ∀ j : ℕ, sGrid k tk j = (j : ℝ≥0) / (2 : ℝ≥0) ^ n := fun j ↦ by
            ext; dsimp only [sGrid, tk]; push_cast
            field_simp [show (k : ℝ) ≠ 0 by positivity, hpow_pos.ne']
          have hosc_m : ∀ j < k, ∀ s ∈ Ioc (sGrid k tk j : ℝ) (sGrid k tk (j + 1) : ℝ),
              |gSeq m s.toNNReal - gSeq m (sGrid k tk (j + 1))| ≤ 2 * Ln * ηw :=
            fun j hj_lt s hs ↦ by
              rw [hsGrid_eq j, hsGrid_eq (j + 1)] at hs; rw [hsGrid_eq (j + 1)]
              have hs_nn : 0 ≤ s := (((j : ℝ≥0) / (2 : ℝ≥0) ^ n).coe_nonneg).trans hs.1.le
              have hgrid_j1 : ZSeq (φ m) (((j + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) = Zmk (j + 1) :=
                skorokhodDyadicInterp_grid n Zmk (j + 1)
              have hZ_dist : dist (ZSeq (φ m) s.toNNReal) (Zmk (j + 1)) ≤ 2 * ηw := by
                rcases lt_or_eq_of_le hs.2 with hlt_b | rfl
                · have hfl_eq : Nat.floor ((2 : ℝ) ^ n * (s.toNNReal : ℝ)) = j := by
                    rw [Real.coe_toNNReal s hs_nn]
                    refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
                    · have h1 : (j : ℝ) / (2 : ℝ) ^ n < s := by
                        simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
                          NNReal.coe_ofNat] using hs.1
                      linarith [(div_lt_iff₀ hpow_pos).mp h1]
                    · have h1 : s < ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
                        simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
                          NNReal.coe_ofNat] using hlt_b
                      have h2 := (lt_div_iff₀ hpow_pos).mp h1
                      rw [mul_comm] at h2; exact_mod_cast h2
                  rw [dist_eq_norm]
                  have hbd := (norm_skorokhodDyadicInterp_sub_floor_le n Zmk s.toNNReal).2
                  rw [hfl_eq] at hbd
                  exact (hbd.trans (hstep_2lip j)).trans (by linarith [(hw_grid j hj_lt.le).le])
                · rw [Real.toNNReal_coe, hgrid_j1, dist_self]; positivity
              dsimp only [gSeq]; rw [hgrid_j1]
              have hlip := (lipschitzWith_normalCoordExt hΩ i).dist_le_mul
                (ZSeq (φ m) s.toNNReal) (Zmk (j + 1))
              rw [Real.coe_toNNReal _ hLn_pos.le, Real.dist_eq] at hlip
              exact hlip.trans (by nlinarith)
          have hle := abs_setIntegral_sub_sGrid_sum_le (hgSeq_cont m) (LSeq (φ m))
            (hLSeq_mono m) tk hk_pos hosc_m
          have hsum_congr : (∑ j ∈ Finset.range k, gSeq m (sGrid k tk (j + 1)) *
              (LSeq (φ m) (sGrid k tk (j + 1)) - LSeq (φ m) (sGrid k tk j))) =
              ∑ j ∈ Finset.range k, normalCoordExt hΩ i (Zmk (j + 1)) * dmk j :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [hsGrid_eq j, hsGrid_eq (j + 1)]; dsimp only [gSeq, ZSeq, LSeq, Zmk, dmk]
              rw [skorokhodDyadicInterp_grid, skorokhodDyadicInterp_grid,
                skorokhodDyadicInterp_grid, skorokhodStepLocalTime_succ, add_sub_cancel_left]
          rw [hsum_congr, hLSeq0 m, sub_zero] at hle
          have hLtk_le : LSeq (φ m) tk ≤ BL :=
            (hLSeq_mono m (htk_le_t.trans (le_self_add : t ≤ t + 1))).trans hLm_bd.le
          exact hle.trans (mul_le_mul_of_nonneg_left hLtk_le (by positivity))
      rw [Real.dist_eq, sub_zero, hsplit_tk]
      have hη_eps1 : ηw ≤ ε / 16 := (min_le_right _ _).trans (min_le_left _ _)
      have hη_eps2 : 2 * Ln * ηw * BL ≤ ε / 8 := by
        have h1 : ηw ≤ ε / (16 * (Ln + 1) * BL) := (min_le_right _ _).trans (min_le_right _ _)
        calc 2 * Ln * ηw * BL ≤ 2 * (Ln + 1) * (ε / (16 * (Ln + 1) * BL)) * BL :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (by linarith) h1 hηw_pos.le (by positivity)) hBL_pos.le
          _ = ε / 8 := by field_simp [(by positivity : 0 < Ln + 1).ne', hBL_pos.ne']; ring
      let Sk := ∑ j ∈ Finset.range k, normalCoordExt hΩ i (Zmk (j + 1)) * dmk j
      rw [show ZSeq (φ m) t i - (zSeq (φ m) i + (wSeq (φ m) t i - wSeq (φ m) 0 i) +
            ((∫ s in Ioc (0 : ℝ) (tk : ℝ), gSeq m s.toNNReal ∂μm) +
              ∫ s in Ioc (tk : ℝ) (t : ℝ), gSeq m s.toNNReal ∂μm)) =
          (ZSeq (φ m) t i - Zmk k i) - (wSeq (φ m) t i - wSeq (φ m) tk i) -
            ((∫ s in Ioc (0 : ℝ) (tk : ℝ), gSeq m s.toNNReal ∂μm) - Sk) -
            ∫ s in Ioc (tk : ℝ) (t : ℝ), gSeq m s.toNNReal ∂μm by dsimp only [Sk]; rw [htel]; ring]
      linarith [abs_four_sub_le (ZSeq (φ m) t i - Zmk k i) (wSeq (φ m) t i - wSeq (φ m) tk i)
        ((∫ s in Ioc (0 : ℝ) (tk : ℝ), gSeq m s.toNNReal ∂μm) - Sk)
        (∫ s in Ioc (tk : ℝ) (t : ℝ), gSeq m s.toNNReal ∂μm)]
    have hzk_i := ((EuclideanSpace.proj i).continuous.tendsto z).comp (hz_lim.comp hφ_top)
    have hwk_ti := ((EuclideanSpace.proj i).continuous.tendsto (w t)).comp
      (((continuous_eval_const t).tendsto w).comp (hw_lim.comp hφ_top))
    have hwk_0i := ((EuclideanSpace.proj i).continuous.tendsto (w 0)).comp
      (((continuous_eval_const 0).tendsto w).comp (hw_lim.comp hφ_top))
    have hlim_Zti := ((EuclideanSpace.proj i).continuous.tendsto (Z t)).comp (hZφ_pt t)
    have hZti_eq : Z t i = z i + (w t i - w 0 i) +
        ∫ s in Ioc (0 : ℝ) (t : ℝ), gLim s.toNNReal
          ∂(monotonePathStieltjes L hL_mono).measure :=
      sub_eq_zero.mp (tendsto_nhds_unique (hlim_Zti.sub ((hzk_i.add (hwk_ti.sub hwk_0i)).add hHB))
        hdisc_diff)
    rw [hZti_eq]; congr 1; refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hae_fr] with s hs_fr hs_mem
    exact normalCoordExt_eq_on_frontier hΩ i (hs_fr hs_mem.1)
  obtain ⟨Z₀, L₀, _, hsol₀, _, _⟩ := hsubseq_limit id tendsto_id
  refine ⟨Z₀, L₀, hsol₀, Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_,
    Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩
  · obtain ⟨Z', L', χ, hsol', hZ', _⟩ := hsubseq_limit ns hns
    rw [(IsSkorokhodSolution.unique hΩ hsol' hsol₀).1] at hZ'; exact ⟨χ, hZ'⟩
  · obtain ⟨Z', L', χ, hsol', _, hL'⟩ := hsubseq_limit ns hns
    rw [(IsSkorokhodSolution.unique hΩ hsol' hsol₀).2] at hL'; exact ⟨χ, hL'⟩
/-- Global existence and uniqueness of `IsSkorokhodSolution Ω z w` for `z ∈ closure Ω`. -/
theorem existsUnique_isSkorokhodSolution {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ closure Ω) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    ∃! p : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) × C(ℝ≥0, ℝ), IsSkorokhodSolution Ω z w p.1 p.2 := by
  have hρ₀_pos : 0 < (4 * (M / 2 + 2 / r₀ + 1))⁻¹ := by
    have := hΩ.radius_pos; have := hΩ.bound_pos; positivity
  obtain ⟨Z, L, hsol, _, _⟩ := tendsto_dyadicInterp_of_tendsto_data hΩ hρ₀_pos le_rfl
    (fun _ ↦ hz) tendsto_const_nhds tendsto_const_nhds tendsto_id (w := w)
  exact ⟨(Z, L), hsol, fun p hp ↦
    let ⟨h1, h2⟩ := IsSkorokhodSolution.unique hΩ hp hsol; Prod.ext h1 h2⟩
/-- For `z ∈ closure Ω`, `(skorokhodMap Ω z w, skorokhodLocalTime Ω z w)` solves Skorokhod. -/
theorem isSkorokhodSolution_skorokhodMap {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ closure Ω) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    IsSkorokhodSolution Ω z w (skorokhodMap Ω z w) (skorokhodLocalTime Ω z w) := by
  classical
  have hex := existsUnique_isSkorokhodSolution hΩ hz w
  dsimp only [skorokhodMap, skorokhodLocalTime]; rw [dite_eq_left hex, dite_eq_left hex]
  exact (Classical.choose_spec hex).1
private lemma tendsto_dyadicInterp_skorokhodMap {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_le : ρ ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω)
    (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun n ↦ skorokhodDyadicInterp n (fun k ↦ skorokhodStepState Ω ρ z n k w))
        atTop (𝓝 (skorokhodMap Ω z w)) ∧
      Tendsto (fun n ↦ skorokhodDyadicInterp n (fun k ↦ skorokhodStepLocalTime Ω ρ z n k w))
        atTop (𝓝 (skorokhodLocalTime Ω z w)) := by
  obtain ⟨Z, L, hsol, hZ, hL⟩ := tendsto_dyadicInterp_of_tendsto_data hΩ hρ_pos hρ_le
    (fun _ ↦ hz) tendsto_const_nhds tendsto_const_nhds tendsto_id (w := w)
  obtain ⟨rfl, rfl⟩ := IsSkorokhodSolution.unique hΩ hsol (isSkorokhodSolution_skorokhodMap hΩ hz w)
  exact ⟨hZ, hL⟩
/-- Uniform convergence of dyadic step states and local times on compact horizons `[0, T]`. -/
theorem tendsto_skorokhodStep_uniformlyOn {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_le : ρ ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω)
    (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, (k : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ T →
      ‖skorokhodStepState Ω ρ z n k w - skorokhodMap Ω z w ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)‖ < ε ∧
        |skorokhodStepLocalTime Ω ρ z n k w -
          skorokhodLocalTime Ω z w ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)| < ε := by
  obtain ⟨hZ, hL⟩ := tendsto_dyadicInterp_skorokhodMap hΩ hρ_pos hρ_le hz w
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
        (tendstoUniformlyOn_Icc_of_tendsto_compactOpen hZ T) ε hε).and
      (Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_Icc_of_tendsto_compactOpen hL T) ε hε))
  refine ⟨N, fun n hn k hk ↦ ?_⟩; obtain ⟨hmZ, hmL⟩ := hN n hn
  have h1 := hmZ _ ⟨zero_le, hk⟩; have h2 := hmL _ ⟨zero_le, hk⟩
  rw [skorokhodDyadicInterp_grid, dist_comm, dist_eq_norm] at h1
  rw [skorokhodDyadicInterp_grid, dist_comm, Real.dist_eq] at h2; exact ⟨h1, h2⟩
end ExistenceAndStepConvergence

/-! ### 4. Joint Continuity, Stopping Causality, and Semiflow Cocycle -/
section ContinuityCausalityAndCocycle
variable {d : ℕ}
private lemma tendsto_compactOpen_of_dist_lt_inv_succ {Y : Type*} [MetricSpace Y]
    {F G : ℕ → C(ℝ≥0, Y)} {g : C(ℝ≥0, Y)} (hG : Tendsto G atTop (𝓝 g))
    (hd : ∀ m : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) m, dist (F m t) (G m t) < 1 / ((m : ℝ) + 1)) :
    Tendsto F atTop (𝓝 g) := by
  have hIcc : ∀ N : ℕ, Tendsto (fun m ↦ (F m).restrict (Icc (0 : ℝ≥0) N)) atTop
      (𝓝 (g.restrict (Icc (0 : ℝ≥0) N))) := fun N ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp ((ContinuousMap.tendsto_compactOpen_restrict hG
      (Icc (0 : ℝ≥0) N)).eventually (Metric.ball_mem_nhds _ (half_pos hε)))
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (2 / ε); refine ⟨max N (max M₁ M₂), fun m hm ↦ ?_⟩
    have hmN : N ≤ m := (le_max_left _ _).trans hm
    have hm1 : M₁ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
    have hm2 : M₂ ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
    have hFG : dist ((F m).restrict (Icc (0 : ℝ≥0) N))
        ((G m).restrict (Icc (0 : ℝ≥0) N)) < ε / 2 :=
      (ContinuousMap.dist_lt_iff (half_pos hε)).mpr fun ⟨t, ht⟩ ↦
        (hd m t ⟨ht.1, ht.2.trans (Nat.cast_le.mpr hmN)⟩).trans <| (div_lt_iff₀
          (by positivity)).mpr (by
            nlinarith [(div_lt_iff₀ hε).mp (hM₂.trans_le (Nat.cast_le.mpr hm2))])
    exact (dist_triangle _ ((G m).restrict (Icc (0 : ℝ≥0) N)) _).trans_lt
      (by linarith [mem_ball.mp (hM₁ m hm1)])
  obtain ⟨f, hf⟩ := (ContinuousMap.exists_tendsto_compactOpen_iff_forall F).mpr fun K hK ↦
    let ⟨N, hsub⟩ := subset_Icc_nat_of_isCompact hK
    let incl : C(K, Icc (0 : ℝ≥0) N) := ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
    ⟨(g.restrict (Icc (0 : ℝ≥0) N)).comp incl,
      ((ContinuousMap.continuous_precomp incl).tendsto _).comp (hIcc N)⟩
  have hfg : f = g := by
    ext t; obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
    have ht : t ∈ Icc (0 : ℝ≥0) N := ⟨zero_le, by exact_mod_cast hN⟩
    exact tendsto_nhds_unique (((continuous_eval_const t).tendsto f).comp hf)
      (((continuous_eval_const (⟨t, ht⟩ : Icc (0 : ℝ≥0) N)).tendsto _).comp (hIcc N))
  rwa [← hfg]
private lemma tendsto_skorokhodMap_of_tendsto_seq {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {zSeq : ℕ → EuclideanSpace ℝ (Fin d)}
    (hzSeq : ∀ m, zSeq m ∈ closure Ω) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω)
    (hz_lim : Tendsto zSeq atTop (𝓝 z)) {wSeq : ℕ → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    {w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hw_lim : Tendsto wSeq atTop (𝓝 w)) :
    Tendsto (fun m ↦ skorokhodMap Ω (zSeq m) (wSeq m)) atTop (𝓝 (skorokhodMap Ω z w)) ∧
      Tendsto (fun m ↦ skorokhodLocalTime Ω (zSeq m) (wSeq m))
        atTop (𝓝 (skorokhodLocalTime Ω z w)) := by
  let ρ₀ : ℝ := (4 * (M / 2 + 2 / r₀ + 1))⁻¹
  have hρ₀_pos : 0 < ρ₀ := by have := hΩ.radius_pos; have := hΩ.bound_pos; positivity
  have hex_n : ∀ m : ℕ, ∃ n ≥ m, ∀ t ∈ Icc (0 : ℝ≥0) m, dist (skorokhodMap Ω (zSeq m) (wSeq m) t)
          (skorokhodDyadicInterp n (fun k ↦ skorokhodStepState Ω ρ₀ (zSeq m) n k (wSeq m)) t) <
        1 / ((m : ℝ) + 1) ∧
      dist (skorokhodLocalTime Ω (zSeq m) (wSeq m) t)
          (skorokhodDyadicInterp n (fun k ↦ skorokhodStepLocalTime Ω ρ₀ (zSeq m) n k (wSeq m)) t) <
        1 / ((m : ℝ) + 1) := fun m ↦ by
    obtain ⟨hZ, hL⟩ := tendsto_dyadicInterp_skorokhodMap hΩ hρ₀_pos le_rfl (hzSeq m) (wSeq m)
    have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_Icc_of_tendsto_compactOpen hZ m)
          _ hpos).and (Metric.tendstoUniformlyOn_iff.mp
        (tendstoUniformlyOn_Icc_of_tendsto_compactOpen hL m) _ hpos))
    exact ⟨max m N, le_max_left _ _, fun t ht ↦
      ⟨(hN _ (le_max_right _ _)).1 t ht, (hN _ (le_max_right _ _)).2 t ht⟩⟩
  classical
  let nSeq : ℕ → ℕ := fun m ↦ Classical.choose (hex_n m)
  obtain ⟨Z, L, hsol, hZDiag, hLDiag⟩ := tendsto_dyadicInterp_of_tendsto_data hΩ hρ₀_pos le_rfl
    hzSeq hz_lim hw_lim (tendsto_atTop_mono (fun m ↦ (Classical.choose_spec (hex_n m)).1)
      tendsto_id)
  obtain ⟨rfl, rfl⟩ := IsSkorokhodSolution.unique hΩ hsol (isSkorokhodSolution_skorokhodMap hΩ hz w)
  exact ⟨tendsto_compactOpen_of_dist_lt_inv_succ hZDiag
      fun m t ht ↦ ((Classical.choose_spec (hex_n m)).2 t ht).1,
    tendsto_compactOpen_of_dist_lt_inv_succ hLDiag
      fun m t ht ↦ ((Classical.choose_spec (hex_n m)).2 t ht).2⟩
/-- **Joint compact-open continuity of `skorokhodMap`** on `closure Ω ×ˢ Set.univ`. -/
theorem continuousOn_skorokhodMap {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) : ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ skorokhodMap Ω p.1 p.2)
    (closure Ω ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]; intro uSeq uLim hu
  have hval := (continuous_subtype_val.tendsto uLim).comp hu
  exact (tendsto_skorokhodMap_of_tendsto_seq hΩ (fun m ↦ (uSeq m).2.1) uLim.2.1
    ((continuous_fst.tendsto uLim.1).comp hval) ((continuous_snd.tendsto uLim.1).comp hval)).1
/-- **Joint compact-open continuity of `skorokhodLocalTime`** on `closure Ω ×ˢ Set.univ`. -/
theorem continuousOn_skorokhodLocalTime {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
      skorokhodLocalTime Ω p.1 p.2) (closure Ω ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]; intro uSeq uLim hu
  have hval := (continuous_subtype_val.tendsto uLim).comp hu
  exact (tendsto_skorokhodMap_of_tendsto_seq hΩ (fun m ↦ (uSeq m).2.1) uLim.2.1
    ((continuous_fst.tendsto uLim.1).comp hval) ((continuous_snd.tendsto uLim.1).comp hval)).2
private lemma skorokhodMap_and_localTime_pathStop_of_le {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
    {s t : ℝ≥0} (hts : t ≤ s) : skorokhodMap Ω z (pathStop s w) t = skorokhodMap Ω z w t ∧
    skorokhodLocalTime Ω z (pathStop s w) t = skorokhodLocalTime Ω z w t := by
  have hlt_case : ∀ {u : ℝ≥0}, u < s → skorokhodMap Ω z (pathStop s w) u = skorokhodMap Ω z w u ∧
        skorokhodLocalTime Ω z (pathStop s w) u = skorokhodLocalTime Ω z w u := fun {u} hus ↦ by
    let ρ₀ : ℝ := (4 * (M / 2 + 2 / r₀ + 1))⁻¹
    have hρ₀_pos : 0 < ρ₀ := by have := hΩ.radius_pos; have := hΩ.bound_pos; positivity
    obtain ⟨hZ1, hL1⟩ := tendsto_dyadicInterp_skorokhodMap hΩ hρ₀_pos le_rfl hz (pathStop s w)
    obtain ⟨hZ2, hL2⟩ := tendsto_dyadicInterp_skorokhodMap hΩ hρ₀_pos le_rfl hz w
    have hgap : 0 < (s : ℝ) - (u : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hus)
    have hev : ∀ᶠ n : ℕ in atTop,
        skorokhodDyadicInterp n (fun k ↦ skorokhodStepState Ω ρ₀ z n k (pathStop s w)) u =
          skorokhodDyadicInterp n (fun k ↦ skorokhodStepState Ω ρ₀ z n k w) u ∧
        skorokhodDyadicInterp n (fun k ↦ skorokhodStepLocalTime Ω ρ₀ z n k (pathStop s w)) u =
          skorokhodDyadicInterp n (fun k ↦ skorokhodStepLocalTime Ω ρ₀ z n k w) u := by
      filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).eventually (gt_mem_nhds hgap)] with n hn
      have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      let k := Nat.floor ((2 : ℝ) ^ n * (u : ℝ))
      have hk1_le : (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) ≤ s := NNReal.coe_le_coe.mp <| by
        have hfl : (k : ℝ) ≤ (2 : ℝ) ^ n * (u : ℝ) := Nat.floor_le (by positivity)
        have hku : (k : ℝ) / (2 : ℝ) ^ n ≤ (u : ℝ) := (div_le_iff₀ hp).mpr (by linarith)
        have hm : 1 / (2 : ℝ) ^ n < (s : ℝ) - (u : ℝ) := by simpa only [one_div, inv_pow] using hn
        push_cast; rw [add_div]; linarith
      have hk_le : ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) ≤ s :=
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) (by positivity)).trans hk1_le
      rw [skorokhodDyadicInterp_apply, skorokhodDyadicInterp_apply,
        skorokhodDyadicInterp_apply, skorokhodDyadicInterp_apply]; dsimp only
      rw [skorokhodStepState_pathStop_of_le Ω ρ₀ z n k hk_le w,
        skorokhodStepState_pathStop_of_le Ω ρ₀ z n (k + 1) hk1_le w,
        skorokhodStepLocalTime_pathStop_of_le Ω ρ₀ z n k hk_le w,
        skorokhodStepLocalTime_pathStop_of_le Ω ρ₀ z n (k + 1) hk1_le w]
      exact ⟨rfl, rfl⟩
    exact ⟨tendsto_nhds_unique (((continuous_eval_const u).tendsto _).comp hZ1)
        ((((continuous_eval_const u).tendsto _).comp hZ2).congr' (hev.mono fun _ h ↦ h.1.symm)),
      tendsto_nhds_unique (((continuous_eval_const u).tendsto _).comp hL1)
        ((((continuous_eval_const u).tendsto _).comp hL2).congr' (hev.mono fun _ h ↦ h.2.symm))⟩
  rcases lt_or_eq_of_le hts with hlt | rfl
  · exact hlt_case hlt
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
    · simp
    · let uSeq : ℕ → ℝ≥0 := fun m ↦ t * (m : ℝ≥0) / ((m : ℝ≥0) + 1)
      have hu_lt : ∀ m, uSeq m < t := fun m ↦ (div_lt_iff₀ (by positivity)).mpr
        (mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self m) ht_pos)
      have hu_lim : Tendsto uSeq atTop (𝓝 t) := by
        rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((t : ℝ) / ε)
        refine ⟨M₀, fun m hm ↦ ?_⟩
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [dist_comm, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
          (hu_lt m).le)), show (t : ℝ) - (uSeq m : ℝ) = (t : ℝ) / ((m : ℝ) + 1) by
            dsimp only [uSeq]; push_cast; field_simp [hm_pos.ne']; ring]
        have hgt : (t : ℝ) / ε < (m : ℝ) + 1 := by linarith [hM₀.trans_le (Nat.cast_le.mpr hm)]
        exact (div_lt_iff₀ hm_pos).mpr (by nlinarith [(div_lt_iff₀ hε).mp hgt])
      exact ⟨tendsto_nhds_unique
          (((skorokhodMap Ω z (pathStop t w)).continuous.tendsto t).comp hu_lim)
          ((((skorokhodMap Ω z w).continuous.tendsto t).comp hu_lim).congr
            fun m ↦ (hlt_case (hu_lt m)).1.symm),
        tendsto_nhds_unique
          (((skorokhodLocalTime Ω z (pathStop t w)).continuous.tendsto t).comp hu_lim)
          ((((skorokhodLocalTime Ω z w).continuous.tendsto t).comp hu_lim).congr
            fun m ↦ (hlt_case (hu_lt m)).2.symm)⟩
/-- Pointwise stopping causality of `skorokhodMap` for `t ≤ s`. -/
theorem skorokhodMap_pathStop_apply_of_le {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ closure Ω) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) {s t : ℝ≥0} (hts : t ≤ s) :
    skorokhodMap Ω z (pathStop s w) t = skorokhodMap Ω z w t :=
  (skorokhodMap_and_localTime_pathStop_of_le hΩ hz w hts).1
/-- Pointwise stopping causality of `skorokhodLocalTime` for `t ≤ s`. -/
theorem skorokhodLocalTime_pathStop_apply_of_le {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ closure Ω) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) {s t : ℝ≥0} (hts : t ≤ s) :
    skorokhodLocalTime Ω z (pathStop s w) t = skorokhodLocalTime Ω z w t :=
  (skorokhodMap_and_localTime_pathStop_of_le hΩ hz w hts).2
/-- Pathwise stopping causality `pathStop s (skorokhodMap Ω z (pathStop s w)) = ...`. -/
theorem skorokhodMap_pathStop {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ closure Ω) (s : ℝ≥0) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    pathStop s (skorokhodMap Ω z (pathStop s w)) = pathStop s (skorokhodMap Ω z w) := by
  ext u : 1; simp only [pathStop_apply]
  exact skorokhodMap_pathStop_apply_of_le hΩ hz w (min_le_right u s)
/-- Pathwise stopping causality `pathStop s (skorokhodLocalTime Ω z (pathStop s w)) = ...`. -/
theorem skorokhodLocalTime_pathStop {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ closure Ω) (s : ℝ≥0) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    pathStop s (skorokhodLocalTime Ω z (pathStop s w)) = pathStop s (skorokhodLocalTime Ω z w) := by
  ext u; simp only [pathStop_apply]
  exact skorokhodLocalTime_pathStop_apply_of_le hΩ hz w (min_le_right u s)
private lemma isSkorokhodSolution_pathShift {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ closure Ω) (s : ℝ≥0) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : IsSkorokhodSolution Ω
    (skorokhodMap Ω z w s) (pathShift s w) (pathShift s (skorokhodMap Ω z w)) ⟨fun u ↦
    skorokhodLocalTime Ω z w (u + s) - skorokhodLocalTime Ω z w s, by fun_prop⟩ := by
  let Z := skorokhodMap Ω z w; let L := skorokhodLocalTime Ω z w
  obtain ⟨hZ_cl, _, hL, hae, heq⟩ := isSkorokhodSolution_skorokhodMap hΩ hz w
  let L' : C(ℝ≥0, ℝ) := ⟨fun u ↦ L (u + s) - L s, by fun_prop⟩
  have hL' : Monotone L' := fun _ _ h ↦ sub_le_sub_right (hL (add_le_add_left h s)) _
  let μ := (monotonePathStieltjes L hL).measure; let μ' := (monotonePathStieltjes L' hL').measure
  have hmap : μ'.map (fun x : ℝ ↦ x + (s : ℝ)) = μ.restrict (Ioi (s : ℝ)) :=
    measure_map_add_monotonePathStieltjes L hL s
  have hmeas_add : Measurable (fun x : ℝ ↦ x + (s : ℝ)) := measurable_id.add_const _
  have htoNN_add : ∀ {x : ℝ}, 0 ≤ x → (x + (s : ℝ)).toNNReal = x.toNNReal + s := fun {x} hx ↦ by
    ext; push_cast; rw [Real.coe_toNNReal _ (add_nonneg hx s.coe_nonneg), Real.coe_toNNReal _ hx]
  refine ⟨fun u ↦ hZ_cl (u + s), by simp, hL', ?_, fun i u ↦ ?_⟩
  · have hp_meas : MeasurableSet {y : ℝ | Z y.toNNReal ∈ frontier Ω} :=
      isClosed_frontier.measurableSet.preimage
        (Z.continuous.comp continuous_real_toNNReal).measurable
    have hae_rest : ∀ᵐ y ∂μ.restrict (Ioi (s : ℝ)), Z y.toNNReal ∈ frontier Ω := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hae] with y hy hfr
      exact hfr (lt_of_le_of_lt s.coe_nonneg hy)
    rw [← hmap, ae_map_iff hmeas_add.aemeasurable hp_meas] at hae_rest
    filter_upwards [hae_rest] with x hx hx_pos
    simpa only [pathShift_apply, htoNN_add hx_pos.le] using hx
  · have hinc := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
      (IsSkorokhodSolution.sub_eq_bochner hΩ hL heq (le_add_left le_rfl : s ≤ u + s))
    have hproj := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
      (integrableOn_inwardUnitNormal_comp hΩ Z hL s (u + s))
    simp only [PiLp.sub_apply, PiLp.add_apply] at hinc
    change ∫ y in Ioc (s : ℝ) ((u + s : ℝ≥0) : ℝ), (inwardUnitNormal Ω (Z y.toNNReal)) i ∂μ =
      (∫ y in Ioc (s : ℝ) ((u + s : ℝ≥0) : ℝ), inwardUnitNormal Ω (Z y.toNNReal) ∂μ) i at hproj
    rw [← hproj] at hinc; let f : ℝ → ℝ := fun y ↦ (inwardUnitNormal Ω (Z y.toNNReal)) i
    have hf_meas : Measurable f := ((EuclideanSpace.proj i).continuous.measurable.comp
      (measurable_inwardUnitNormal_of_defining hΩ)).comp
      (Z.continuous.comp continuous_real_toNNReal).measurable
    have hrest_eq : μ.restrict (Ioc (s : ℝ) ((u + s : ℝ≥0) : ℝ)) =
        (μ.restrict (Ioi (s : ℝ))).restrict (Ioc (s : ℝ) ((u + s : ℝ≥0) : ℝ)) :=
      (Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self).symm
    have hint_eq : ∫ y in Ioc (s : ℝ) ((u + s : ℝ≥0) : ℝ), f y ∂μ =
        ∫ x in Ioc (0 : ℝ) (u : ℝ), (inwardUnitNormal Ω (pathShift s Z x.toNNReal)) i ∂μ' := by
      rw [hrest_eq, ← integral_indicator measurableSet_Ioc, ← hmap, integral_map
        hmeas_add.aemeasurable (hf_meas.indicator measurableSet_Ioc).aestronglyMeasurable,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
      by_cases hx : x ∈ Ioc (0 : ℝ) (u : ℝ)
      · have hxs : x + (s : ℝ) ∈ Ioc (s : ℝ) ((u + s : ℝ≥0) : ℝ) :=
          ⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩
        rw [indicator_of_mem hxs, indicator_of_mem hx]
        dsimp only [f, pathShift_apply]; rw [htoNN_add hx.1.le]
      · have hxs : x + (s : ℝ) ∉ Ioc (s : ℝ) ((u + s : ℝ≥0) : ℝ) := fun hm ↦
          hx ⟨by simp at hm; linarith [hm.1], by simp at hm; linarith [hm.2]⟩
        rw [indicator_of_notMem hxs, indicator_of_notMem hx]
    rw [hint_eq] at hinc; simp only [pathShift_apply, zero_add] at hinc ⊢
    dsimp only [Z, μ', L', L] at hinc; linarith
/-- Semiflow cocycle identity for `skorokhodMap` under `pathShift s`. -/
theorem skorokhodMap_pathShift {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ closure Ω) (s : ℝ≥0) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    pathShift s (skorokhodMap Ω z w) = skorokhodMap Ω (skorokhodMap Ω z w s) (pathShift s w) :=
  (IsSkorokhodSolution.unique hΩ (isSkorokhodSolution_pathShift hΩ hz s w)
    (isSkorokhodSolution_skorokhodMap hΩ ((isSkorokhodSolution_skorokhodMap hΩ hz w).1 s)
      (pathShift s w))).1
/-- **Additive cocycle of `skorokhodLocalTime`** under `pathShift`. -/
theorem skorokhodLocalTime_pathShift {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ closure Ω) (s u : ℝ≥0) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    skorokhodLocalTime Ω z w (u + s) - skorokhodLocalTime Ω z w s =
      skorokhodLocalTime Ω (skorokhodMap Ω z w s) (pathShift s w) u :=
  congrArg (fun f : C(ℝ≥0, ℝ) ↦ f u)
    (IsSkorokhodSolution.unique hΩ (isSkorokhodSolution_pathShift hΩ hz s w)
      (isSkorokhodSolution_skorokhodMap hΩ ((isSkorokhodSolution_skorokhodMap hΩ hz w).1 s)
        (pathShift s w))).2
end ContinuityCausalityAndCocycle
end PaperLib.ProbabilityTheory
