module

public import PaperLib.Dynamics.Ergodic.TopologicalModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselPeriodicModel
import PaperLib.MeasureTheory.Constructions.StandardBorelProbability

/-!
# Metric One-Point Compactification Gluing and Aperiodic Reduction

This module provides the metric one-point compactification gluing theorem and the reduction of
Hansel's strictly uniform model theorem (Hansel 1974, Theorem 1) to the purely aperiodic case:

1. **Countable One-Point Compactification Gluing**
   (`exists_strictlyUniformModel_of_countable_partition`): a countable pairwise-disjoint invariant
   partition whose positive-measure components each admit a compact metric Borel strictly uniform
   homeomorphic model glues via metric one-point compactification into a single compact metric Borel
   strictly uniform homeomorphic model.
2. **Reduction to the Aperiodic Case** (`exists_strictlyUniformModel_of_aperiodic_model`):
   decomposing any standard Borel probability-preserving automorphism into its aperiodic part and
   exact-period parts reduces Hansel's theorem unconditionally to the purely aperiodic case.

## References

* G. Hansel, *Strict uniformity in ergodic theory*, Mathematische Zeitschrift 135 (1974),
  221–248. DOI: `10.1007/BF01215027`.
* B. Weiss, *Strictly ergodic models for dynamical systems*, Bulletin of the American Mathematical
  Society (N.S.) 13 (1985), no. 2, 143–146. DOI: `10.1090/S0273-0979-1985-15395-9`.
-/

public section

namespace PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselCountableCompactification

open Filter Function MeasureTheory Set
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselPeriodicModel
open scoped Topology ENNReal

private lemma measurable_iterate_eqv {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) :
    ∀ k : ℕ, Measurable (e^[k])
  | 0 => measurable_id
  | k + 1 => by rw [Function.iterate_succ]; exact (measurable_iterate_eqv e k).comp e.measurable

/-! ### 1. Metric One-Point Compactification of a Countable Family of Strictly Uniform Models -/

section CountableUnionModel

private inductive OnePtUnion (I : Set ℕ) (Y : I → Type) : Type
  | ptInf : OnePtUnion I Y
  | ptIn (i : I) (y : Y i) : OnePtUnion I Y

private noncomputable def onePtDist {I : Set ℕ} {Y : I → Type} [∀ i, MetricSpace (Y i)]
    (x y : OnePtUnion I Y) : ℝ :=
  match x, y with
  | .ptInf, .ptInf => 0
  | .ptInf, .ptIn j _ => (1 / 2 : ℝ) ^ j.1
  | .ptIn i _, .ptInf => (1 / 2 : ℝ) ^ i.1
  | .ptIn i a, .ptIn j b =>
      if h : i = j then min 1 (dist a (h.symm ▸ b)) * (1 / 2 : ℝ) ^ (i.1 + 1)
      else (1 / 2 : ℝ) ^ i.1 + (1 / 2 : ℝ) ^ j.1

private lemma onePtDist_nonneg {I : Set ℕ} {Y : I → Type} [∀ i, MetricSpace (Y i)]
    (x y : OnePtUnion I Y) : 0 ≤ onePtDist x y := by
  cases x with
  | ptInf => cases y with
    | ptInf => exact le_rfl
    | ptIn j b => dsimp only [onePtDist]; positivity
  | ptIn i a => cases y with
    | ptInf => dsimp only [onePtDist]; positivity
    | ptIn j b =>
      dsimp only [onePtDist]
      split_ifs with h
      · exact mul_nonneg (le_min zero_le_one dist_nonneg) (by positivity)
      · positivity

private lemma onePtDist_self {I : Set ℕ} {Y : I → Type} [∀ i, MetricSpace (Y i)]
    (x : OnePtUnion I Y) : onePtDist x x = 0 := by
  cases x with
  | ptInf => rfl
  | ptIn i a => simp [onePtDist]

private lemma onePtDist_comm {I : Set ℕ} {Y : I → Type} [∀ i, MetricSpace (Y i)]
    (x y : OnePtUnion I Y) : onePtDist x y = onePtDist y x := by
  cases x with
  | ptInf => cases y with
    | ptInf => rfl
    | ptIn j b => rfl
  | ptIn i a => cases y with
    | ptInf => rfl
    | ptIn j b =>
      dsimp only [onePtDist]
      by_cases h : i = j
      · subst h; simp [dist_comm]
      · have h' : j ≠ i := Ne.symm h
        simp only [h, h', ↓reduceDIte]
        ring

private lemma onePtDist_eq_zero {I : Set ℕ} {Y : I → Type} [∀ i, MetricSpace (Y i)]
    {x y : OnePtUnion I Y} (h : onePtDist x y = 0) : x = y := by
  cases x with
  | ptInf => cases y with
    | ptInf => rfl
    | ptIn j b =>
      dsimp only [onePtDist] at h
      exact absurd h (by positivity)
  | ptIn i a => cases y with
    | ptInf =>
      dsimp only [onePtDist] at h
      exact absurd h (by positivity)
    | ptIn j b =>
      dsimp only [onePtDist] at h
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceDIte, mul_eq_zero] at h
        rcases h with hmin | hpow
        · have hd0 : dist a b = 0 := by
            rcases min_cases (1 : ℝ) (dist a b) with ⟨h1, _⟩ | ⟨h2, _⟩
            · linarith
            · linarith
          rw [eq_of_dist_eq_zero hd0]
        · exact absurd hpow (by positivity)
      · simp only [hij, ↓reduceDIte] at h
        exact absurd h (by positivity)

private lemma min_one_dist_triangle {α : Type*} [MetricSpace α] (a b c : α) :
    min 1 (dist a c) ≤ min 1 (dist a b) + min 1 (dist b c) := by
  by_cases h1 : 1 ≤ dist a b
  · rw [min_eq_left h1]
    have : 0 ≤ min 1 (dist b c) := le_min zero_le_one dist_nonneg
    linarith [min_le_left 1 (dist a c)]
  · by_cases h2 : 1 ≤ dist b c
    · rw [min_eq_left h2]
      have : 0 ≤ min 1 (dist a b) := le_min zero_le_one dist_nonneg
      linarith [min_le_left 1 (dist a c)]
    · push Not at h1 h2
      rw [min_eq_right h1.le, min_eq_right h2.le]
      exact le_trans (min_le_right 1 (dist a c)) (dist_triangle a b c)

private lemma onePtDist_triangle {I : Set ℕ} {Y : I → Type} [∀ i, MetricSpace (Y i)]
    (x y z : OnePtUnion I Y) : onePtDist x z ≤ onePtDist x y + onePtDist y z := by
  have hhalf : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := fun n => by
    rw [pow_succ]
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith
  have hsame_le : ∀ (i : I) (a b : Y i),
      onePtDist (I := I) (Y := Y) (.ptIn i a) (.ptIn i b) ≤ (1 / 2 : ℝ) ^ (i.1 + 1) := by
    intro i a b
    simp only [onePtDist, ↓reduceDIte]
    calc min 1 (dist a b) * (1 / 2 : ℝ) ^ (i.1 + 1)
        ≤ 1 * (1 / 2 : ℝ) ^ (i.1 + 1) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = (1 / 2 : ℝ) ^ (i.1 + 1) := one_mul _
  cases x with
  | ptInf => cases z with
    | ptInf =>
      rw [onePtDist_self]
      exact add_nonneg (onePtDist_nonneg _ _) (onePtDist_nonneg _ _)
    | ptIn k c =>
      cases y with
      | ptInf => rw [onePtDist_self, zero_add]
      | ptIn j b =>
        dsimp only [onePtDist]
        by_cases hjk : j = k
        · subst hjk
          have : 0 ≤ min 1 (dist b c) * (1 / 2 : ℝ) ^ (j.1 + 1) :=
            mul_nonneg (le_min zero_le_one dist_nonneg) (by positivity)
          simp only [↓reduceDIte]; linarith
        · simp only [hjk, ↓reduceDIte]
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j.1 := by positivity
          linarith
  | ptIn i a =>
    cases z with
    | ptInf =>
      rw [onePtDist_comm (.ptIn i a) .ptInf, onePtDist_comm (.ptIn i a) y,
        onePtDist_comm y .ptInf, add_comm]
      cases y with
      | ptInf => rw [onePtDist_self, zero_add]
      | ptIn j b =>
        dsimp only [onePtDist]
        by_cases hji : j = i
        · subst hji
          have : 0 ≤ min 1 (dist b a) * (1 / 2 : ℝ) ^ (j.1 + 1) :=
            mul_nonneg (le_min zero_le_one dist_nonneg) (by positivity)
          simp only [↓reduceDIte]; linarith
        · simp only [hji, ↓reduceDIte]
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j.1 := by positivity
          linarith
    | ptIn k c =>
      by_cases hik : i = k
      · subst hik
        have hxz : onePtDist (I := I) (Y := Y) (.ptIn i a) (.ptIn i c) ≤
            (1 / 2 : ℝ) ^ (i.1 + 1) := hsame_le i a c
        cases y with
        | ptInf =>
          have hi : (1 / 2 : ℝ) ^ (i.1 + 1) ≤ (1 / 2 : ℝ) ^ i.1 := hhalf i.1
          have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i.1 := by positivity
          dsimp only [onePtDist] at hxz ⊢
          simp only [↓reduceDIte] at hxz ⊢
          linarith
        | ptIn j b =>
          by_cases hij : i = j
          · subst hij
            dsimp only [onePtDist]
            simp only [↓reduceDIte, ← add_mul]
            exact mul_le_mul_of_nonneg_right (min_one_dist_triangle a b c) (by positivity)
          · have hji : j ≠ i := Ne.symm hij
            have hi : (1 / 2 : ℝ) ^ (i.1 + 1) ≤ (1 / 2 : ℝ) ^ i.1 := hhalf i.1
            have hpos_i : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i.1 := by positivity
            have hpos_j : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j.1 := by positivity
            dsimp only [onePtDist] at hxz ⊢
            simp only [↓reduceDIte, hij, hji] at hxz ⊢
            linarith
      · cases y with
        | ptInf =>
          dsimp only [onePtDist]
          simp only [hik, ↓reduceDIte, le_rfl]
        | ptIn j b =>
          by_cases hij : i = j
          · subst hij
            have hnn : 0 ≤ onePtDist (I := I) (Y := Y) (.ptIn i a) (.ptIn i b) :=
              onePtDist_nonneg _ _
            dsimp only [onePtDist] at hnn ⊢
            simp only [hik, ↓reduceDIte] at hnn ⊢
            linarith
          · by_cases hjk : j = k
            · subst hjk
              have hnn : 0 ≤ onePtDist (I := I) (Y := Y) (.ptIn j b) (.ptIn j c) :=
                onePtDist_nonneg _ _
              dsimp only [onePtDist] at hnn ⊢
              simp only [hik, ↓reduceDIte] at hnn ⊢
              linarith
            · dsimp only [onePtDist]
              simp only [hik, hij, hjk, ↓reduceDIte]
              have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j.1 := by positivity
              linarith

private noncomputable instance instMetricSpaceOnePtUnion (I : Set ℕ) (Y : I → Type)
    [∀ i, MetricSpace (Y i)] : MetricSpace (OnePtUnion I Y) where
  dist := onePtDist
  dist_self := onePtDist_self
  dist_comm := onePtDist_comm
  dist_triangle := onePtDist_triangle
  eq_of_dist_eq_zero := onePtDist_eq_zero

private lemma continuous_onePtIn {I : Set ℕ} {Y : I → Type} [∀ i, MetricSpace (Y i)] (i : I) :
    Continuous (fun y : Y i => (OnePtUnion.ptIn i y : OnePtUnion I Y)) := by
  rw [Metric.continuous_iff]
  intro y ε hε
  refine ⟨ε, hε, fun y' hy' => ?_⟩
  change onePtDist (.ptIn i y') (.ptIn i y) < ε
  simp only [onePtDist, ↓reduceDIte]
  have h1 : min 1 (dist y' y) ≤ dist y' y := min_le_right _ _
  have h2 : (1 / 2 : ℝ) ^ (i.1 + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc min 1 (dist y' y) * (1 / 2 : ℝ) ^ (i.1 + 1)
      ≤ dist y' y * 1 := mul_le_mul h1 h2 (by positivity) dist_nonneg
    _ = dist y' y := mul_one _
    _ < ε := hy'

private instance instCompactSpaceOnePtUnion (I : Set ℕ) (Y : I → Type)
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)] : CompactSpace (OnePtUnion I Y) := by
  classical
  refine CompactSpace.mk (isCompact_iff_isSeqCompact.mpr fun u _ => ?_)
  by_cases hnone : ∀ N : ℕ, ∃ n ≥ N, u n = .ptInf
  · let φ : ℕ → ℕ := Nat.rec (hnone 0).choose fun _ prev => (hnone (prev + 1)).choose
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
      have hspec := (hnone (φ k + 1)).choose_spec.1
      change φ k < (hnone (φ k + 1)).choose
      omega
    have hφ_eq : ∀ k : ℕ, u (φ k) = .ptInf := fun k => by
      cases k with
      | zero => exact (hnone 0).choose_spec.2
      | succ k => exact (hnone (φ k + 1)).choose_spec.2
    refine ⟨.ptInf, mem_univ _, φ, hφ_mono, ?_⟩
    have hconst : u ∘ φ = fun _ => .ptInf := funext hφ_eq
    rw [hconst]
    exact tendsto_const_nhds
  · by_cases hfib : ∃ i : I, ∀ N : ℕ, ∃ n ≥ N, ∃ y : Y i, u n = .ptIn i y
    · rcases hfib with ⟨i, hi⟩
      let φ : ℕ → ℕ := Nat.rec (hi 0).choose fun _ prev => (hi (prev + 1)).choose
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
        have hspec := (hi (φ k + 1)).choose_spec.1
        change φ k < (hi (φ k + 1)).choose
        omega
      have hφ_fib : ∀ k : ℕ, ∃ y : Y i, u (φ k) = .ptIn i y := fun k => by
        cases k with
        | zero => exact (hi 0).choose_spec.2
        | succ k => exact (hi (φ k + 1)).choose_spec.2
      choose yseq hyseq using hφ_fib
      obtain ⟨y₀, _, ψ, hψ_mono, hψ_tend⟩ :=
        isCompact_univ.tendsto_subseq (fun k => mem_univ (yseq k))
      refine ⟨.ptIn i y₀, mem_univ _, φ ∘ ψ, hφ_mono.comp hψ_mono, ?_⟩
      have hcomp : u ∘ (φ ∘ ψ) =
          (fun y : Y i => (OnePtUnion.ptIn i y : OnePtUnion I Y)) ∘ (yseq ∘ ψ) :=
        funext fun k => hyseq (ψ k)
      rw [hcomp]
      exact (continuous_onePtIn i).continuousAt.tendsto.comp hψ_tend
    · push Not at hnone hfib
      rcases hnone with ⟨N₀, hN₀⟩
      choose Ni hNi using hfib
      refine ⟨.ptInf, mem_univ _, id, strictMono_id, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
      let finI : Finset I := (Finset.range K).attach.filterMap
        (fun m => if h : m.1 ∈ I then some ⟨m.1, h⟩ else none)
        (fun a b c ha hb => by
          split_ifs at ha hb with h1 h2
          · exact Subtype.ext ((congrArg Subtype.val (Option.some.inj ha)).trans
              (congrArg Subtype.val (Option.some.inj hb)).symm)
          · cases hb
          · cases ha
          · cases ha)
      let Ntot : ℕ := max N₀ (finI.sup Ni)
      refine ⟨Ntot, fun n hn => ?_⟩
      have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
      have hne_none : u n ≠ .ptInf := hN₀ n hn0
      change onePtDist (u n) .ptInf < ε
      cases hun : u n with
      | ptInf => exact absurd hun hne_none
      | ptIn i y =>
        have hi_ge : K ≤ i.1 := by
          by_contra hlt
          push Not at hlt
          have hi_mem : i ∈ finI := by
            simp only [finI, Finset.mem_filterMap, Finset.mem_attach, true_and]
            refine ⟨⟨i.1, Finset.mem_range.mpr hlt⟩, ?_⟩
            simp [i.2]
          have hni : Ni i ≤ n :=
            le_trans (le_trans (Finset.le_sup (f := Ni) hi_mem) (le_max_right _ _)) hn
          exact hNi i n hni y hun
        dsimp only [onePtDist]
        have hpow_le : (1 / 2 : ℝ) ^ i.1 ≤ (1 / 2 : ℝ) ^ K :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hi_ge
        exact lt_of_le_of_lt hpow_le hK

private lemma continuous_onePtMap {I : Set ℕ} {Y : I → Type} [∀ i, MetricSpace (Y i)]
    (F : ∀ i : I, Y i ≃ₜ Y i) :
    Continuous (fun z : OnePtUnion I Y =>
      match z with
      | .ptInf => OnePtUnion.ptInf
      | .ptIn i y => OnePtUnion.ptIn i (F i y)) := by
  rw [Metric.continuous_iff]
  intro z ε hε
  cases z with
  | ptInf =>
    refine ⟨ε, hε, fun z' hz' => ?_⟩
    cases z' with
    | ptInf => simpa [dist, instMetricSpaceOnePtUnion, onePtDist] using hε
    | ptIn i y => simpa [dist, instMetricSpaceOnePtUnion, onePtDist] using hz'
  | ptIn i y =>
    obtain ⟨δ, hδ, hF⟩ := Metric.continuous_iff.mp (F i).continuous y ε hε
    let r : ℝ :=
      min ((1 / 2 : ℝ) ^ (i.1 + 1)) (min (1 / 2 : ℝ) δ * (1 / 2 : ℝ) ^ (i.1 + 1))
    have hr : 0 < r :=
      lt_min (by positivity) (mul_pos (lt_min (by norm_num) hδ) (by positivity))
    refine ⟨r, hr, fun z' hz' => ?_⟩
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (i.1 + 1) := by positivity
    have hpow_lt : (1 / 2 : ℝ) ^ (i.1 + 1) < (1 / 2 : ℝ) ^ i.1 := by
      rw [pow_succ]
      have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ i.1 := by positivity
      linarith
    cases z' with
    | ptInf =>
      have hlt : (1 / 2 : ℝ) ^ i.1 < r := hz'
      have hrle : r ≤ (1 / 2 : ℝ) ^ (i.1 + 1) := min_le_left _ _
      linarith
    | ptIn j y' =>
      by_cases hij : j = i
      · subst hij
        have hdist : min 1 (dist y' y) * (1 / 2 : ℝ) ^ (j.1 + 1) < r := by
          simpa [dist, instMetricSpaceOnePtUnion, onePtDist] using hz'
        have hr2 : r ≤ min (1 / 2 : ℝ) δ * (1 / 2 : ℝ) ^ (j.1 + 1) := min_le_right _ _
        have hmin_lt : min 1 (dist y' y) < min (1 / 2 : ℝ) δ :=
          lt_of_mul_lt_mul_right (lt_of_lt_of_le hdist hr2) hpow_pos.le
        have hlt_half : min 1 (dist y' y) < 1 / 2 := lt_of_lt_of_le hmin_lt (min_le_left _ _)
        have hlt1 : dist y' y < 1 := by
          by_contra hge; push Not at hge
          rw [min_eq_left hge] at hlt_half; linarith
        rw [min_eq_right hlt1.le] at hmin_lt
        have hdy : dist y' y < δ := lt_of_lt_of_le hmin_lt (min_le_right _ _)
        have hFy : dist (F j y') (F j y) < ε := hF y' hdy
        change onePtDist (.ptIn j (F j y')) (.ptIn j (F j y)) < ε
        simp only [onePtDist, ↓reduceDIte]
        calc min 1 (dist (F j y') (F j y)) * (1 / 2 : ℝ) ^ (j.1 + 1)
            ≤ dist (F j y') (F j y) * 1 :=
              mul_le_mul (min_le_right _ _) (pow_le_one₀ (by norm_num) (by norm_num))
                (by positivity) dist_nonneg
          _ = dist (F j y') (F j y) := mul_one _
          _ < ε := hFy
      · have hlt : (1 / 2 : ℝ) ^ j.1 + (1 / 2 : ℝ) ^ i.1 < r := by
          simpa [dist, instMetricSpaceOnePtUnion, onePtDist, hij] using hz'
        have hrle : r ≤ (1 / 2 : ℝ) ^ (i.1 + 1) := min_le_left _ _
        have hjnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j.1 := by positivity
        linarith

private def onePtHomeomorph {I : Set ℕ} {Y : I → Type} [∀ i, MetricSpace (Y i)]
    (S : ∀ i : I, Y i ≃ₜ Y i) : OnePtUnion I Y ≃ₜ OnePtUnion I Y where
  toFun z := match z with
    | .ptInf => .ptInf
    | .ptIn i y => .ptIn i (S i y)
  invFun z := match z with
    | .ptInf => .ptInf
    | .ptIn i y => .ptIn i ((S i).symm y)
  left_inv z := by cases z with
    | ptInf => rfl
    | ptIn i y => simp
  right_inv z := by cases z with
    | ptInf => rfl
    | ptIn i y => simp
  continuous_toFun := continuous_onePtMap S
  continuous_invFun := continuous_onePtMap (fun i => (S i).symm)

/-- **Countable Gluing of Strictly Uniform Models**: if a standard Borel probability-preserving
system `(X, μ, e)` decomposes into a countable pairwise-disjoint family `P : ℕ → Set X` of
two-sided `e`-invariant measurable sets covering `X` mod `μ`, and every component `P n` with
`0 < μ (P n)` admits a compact metric Borel strictly uniform homeomorphic model for its normalized
restricted dynamics, then `(X, μ, e)` itself admits a compact metric Borel strictly uniform
homeomorphic model (constructed via metric one-point compactification). -/
theorem exists_strictlyUniformModel_of_countable_partition {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (_hmp : MeasurePreserving e μ μ)
    (P : ℕ → Set X) (hP_meas : ∀ n, MeasurableSet (P n))
    (hP_disj : Pairwise fun n m => Disjoint (P n) (P m))
    (hP_fwd : ∀ n, MapsTo e (P n) (P n))
    (hP_bwd : ∀ n, MapsTo e.symm (P n) (P n))
    (hP_cov : μ (⋃ n : ℕ, P n)ᶜ = 0)
    (hcomp : ∀ (n : ℕ) (_hpos : 0 < μ (P n)),
      let en : P n ≃ᵐ P n :=
        { toFun := (hP_fwd n).restrict e (P n) (P n)
          invFun := (hP_bwd n).restrict e.symm (P n) (P n)
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
          measurable_toFun := (e.measurable.comp measurable_subtype_coe).subtype_mk
          measurable_invFun := (e.symm.measurable.comp measurable_subtype_coe).subtype_mk }
      let μn : Measure (P n) := (μ (P n))⁻¹ • (μ.comap Subtype.val)
      ∃ (Yn : Type) (_ : MetricSpace Yn) (_ : CompactSpace Yn) (_ : MeasurableSpace Yn)
        (_ : BorelSpace Yn) (Sn : Yn ≃ₜ Yn),
        IsStrictlyUniformModel (en : P n → P n) μn (Sn : Yn → Yn)) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (S : Y ≃ₜ Y),
      IsStrictlyUniformModel (e : X → X) μ (S : Y → Y) := by
  classical
  let I : Set ℕ := {n : ℕ | 0 < μ (P n)}
  choose Yf mYf cYf msYf bYf Sf hModel using fun (i : I) => hcomp i.1 i.2
  let _ : ∀ i : I, MetricSpace (Yf i) := mYf
  let _ : ∀ i : I, CompactSpace (Yf i) := cYf
  let _ : ∀ i : I, MeasurableSpace (Yf i) := msYf
  let _ : ∀ i : I, BorelSpace (Yf i) := bYf
  let Z : Type := OnePtUnion I Yf
  let _ : MetricSpace Z := instMetricSpaceOnePtUnion I Yf
  let _ : CompactSpace Z := instCompactSpaceOnePtUnion I Yf
  let _ : MeasurableSpace Z := borel Z
  let _ : BorelSpace Z := ⟨rfl⟩
  let ST : Z ≃ₜ Z := onePtHomeomorph Sf
  have hST_iter : ∀ (i : I) (k : ℕ) (y : Yf i),
      (ST : Z → Z)^[k] (.ptIn i y) = .ptIn i ((Sf i : Yf i → Yf i)^[k] y) := fun i k y => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' (ST : Z → Z), ih, Function.iterate_succ_apply']
      rfl
  have hST_none : ∀ k : ℕ, (ST : Z → Z)^[k] (.ptInf : Z) = .ptInf := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply' (ST : Z → Z), ih]; rfl
  -- Strictly uniform proof on (Z, ST)
  have hST_unif : IsUniform (ST : Z → Z) := by
    intro f
    have hfib_unif : ∀ i : I, ∃ gi : Yf i → ℝ,
        TendstoUniformly (fun W y => birkhoffAverage ℝ (Sf i : Yf i → Yf i)
          (fun u => f (.ptIn i u)) W y) gi atTop := fun i => by
      let fi : C(Yf i, ℝ) :=
        ⟨fun u => f (.ptIn i u), f.continuous.comp (continuous_onePtIn i)⟩
      exact (hModel i).2.1 fi
    choose gf hgf using hfib_unif
    let g : Z → ℝ := fun z => match z with
      | .ptInf => f .ptInf
      | .ptIn i y => gf i y
    refine ⟨g, Metric.tendstoUniformly_iff.mpr fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hfδ⟩ :=
      Metric.continuous_iff.mp f.continuous .ptInf (ε / 3) (by positivity)
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
    let finI : Finset I := (Finset.range K).attach.filterMap
      (fun m => if h : m.1 ∈ I then some ⟨m.1, h⟩ else none)
      (fun a b c ha hb => by
        split_ifs at ha hb with h1 h2
        · exact Subtype.ext ((congrArg Subtype.val (Option.some.inj ha)).trans
            (congrArg Subtype.val (Option.some.inj hb)).symm)
        · cases hb
        · cases ha
        · cases ha)
    have hW_fin : ∀ i : I, ∃ Wi : ℕ, ∀ W ≥ Wi, ∀ y : Yf i,
        |birkhoffAverage ℝ (Sf i : Yf i → Yf i) (fun u => f (.ptIn i u)) W y - gf i y| <
          ε := by
      intro i
      obtain ⟨Wi, hWi⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp (hgf i) ε hε)
      exact ⟨Wi, fun W hW y => by simpa [Real.dist_eq, abs_sub_comm] using hWi W hW y⟩
    choose Wi hWi using hW_fin
    let W₀ : ℕ := max 1 (finI.sup Wi)
    refine eventually_atTop.mpr ⟨W₀, fun W hW z => ?_⟩
    have hW1 : 1 ≤ W := le_trans (le_max_left _ _) hW
    have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.dist_eq, abs_sub_comm]
    cases z with
    | ptInf =>
      have hba : birkhoffAverage ℝ (ST : Z → Z) f W .ptInf = f .ptInf := by
        simp only [birkhoffAverage, birkhoffSum, hST_none, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hWpos.ne']
      simp [g, hba, hε]
    | ptIn i y =>
      have hba_eq : birkhoffAverage ℝ (ST : Z → Z) f W (.ptIn i y) =
          birkhoffAverage ℝ (Sf i : Yf i → Yf i) (fun u => f (.ptIn i u)) W y := by
        simp only [birkhoffAverage, birkhoffSum]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by rw [hST_iter]
      rw [hba_eq]
      by_cases hi : i.1 < K
      · have hi_mem : i ∈ finI := by
          simp only [finI, Finset.mem_filterMap, Finset.mem_attach, true_and]
          exact ⟨⟨i.1, Finset.mem_range.mpr hi⟩, by simp [i.2]⟩
        have hW_ge : Wi i ≤ W :=
          le_trans (le_trans (Finset.le_sup (f := Wi) hi_mem) (le_max_right _ _)) hW
        exact hWi i W hW_ge y
      · push Not at hi
        have hclose_all : ∀ u : Yf i, |f (.ptIn i u) - f .ptInf| < ε / 3 := fun u => by
          have hdu : dist (.ptIn i u : Z) .ptInf < δ := by
            change (1 / 2 : ℝ) ^ i.1 < δ
            exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi) hK
          simpa [Real.dist_eq] using hfδ (.ptIn i u) hdu
        have hba_close : ∀ n : ℕ, 1 ≤ n →
            |birkhoffAverage ℝ (Sf i : Yf i → Yf i)
              (fun u => f (.ptIn i u)) n y - f .ptInf| ≤ ε / 3 := fun n hn => by
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hrew :
              birkhoffAverage ℝ (Sf i : Yf i → Yf i) (fun u => f (.ptIn i u)) n y -
                  f .ptInf =
                (∑ k ∈ Finset.range n,
                  (f (.ptIn i ((Sf i : Yf i → Yf i)^[k] y)) - f .ptInf)) / (n : ℝ) := by
            simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div,
              Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hn_pos.ne']
          rw [hrew, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
          calc |∑ k ∈ Finset.range n, (f (.ptIn i ((Sf i : Yf i → Yf i)^[k] y)) - f .ptInf)|
              ≤ ∑ k ∈ Finset.range n,
                  |f (.ptIn i ((Sf i : Yf i → Yf i)^[k] y)) - f .ptInf| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.range n, (ε / 3) :=
                Finset.sum_le_sum fun k _ => (hclose_all _).le
            _ = ε / 3 * (n : ℝ) := by simp [mul_comm]
        have hg_close : |gf i y - f .ptInf| ≤ ε / 3 := by
          have ht := ((hgf i).tendsto_at y).sub (tendsto_const_nhds (x := f .ptInf))
          exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp ht)
            (eventually_atTop.mpr ⟨1, fun n hn => hba_close n hn⟩)
        have hbaW := hba_close W hW1
        have htri := abs_sub_le
          (birkhoffAverage ℝ (Sf i : Yf i → Yf i) (fun u => f (.ptIn i u)) W y)
          (f .ptInf) (gf i y)
        rw [abs_sub_comm (f .ptInf) (gf i y)] at htri
        linarith
  have hST_semi : Dynamics.IsSemiSimple (ST : Z → Z) := by
    intro z
    cases z with
    | ptInf =>
      refine ⟨{(OnePtUnion.ptInf : Z)}, ?_, mem_singleton _⟩
      rw [Dynamics.isMinimalSubset_iff]
      refine ⟨singleton_nonempty (OnePtUnion.ptInf : Z), isClosed_singleton, fun x hx => by
        rw [mem_singleton_iff.mp hx]; exact mem_singleton (OnePtUnion.ptInf : Z),
        fun L hL hLne _ _ => ?_⟩
      rcases hLne with ⟨w, hw⟩
      have hwn : w = .ptInf := mem_singleton_iff.mp (hL hw)
      exact Subset.antisymm hL (singleton_subset_iff.mpr (hwn ▸ hw))
    | ptIn i y =>
      obtain ⟨Mi, hMi_min, hyMi⟩ := (hModel i).2.2 y
      rw [Dynamics.isMinimalSubset_iff] at hMi_min
      rcases hMi_min with ⟨_, hMi_cl, hMi_fwd, hMi_least⟩
      let inj_i : Yf i → Z := fun u => .ptIn i u
      have hinj_cont : Continuous inj_i := continuous_onePtIn i
      have hinj_inj : Function.Injective inj_i := fun u₁ u₂ h => by cases h; rfl
      let M : Set Z := inj_i '' Mi
      refine ⟨M, ?_, ⟨y, hyMi, rfl⟩⟩
      rw [Dynamics.isMinimalSubset_iff]
      refine ⟨⟨.ptIn i y, ⟨y, hyMi, rfl⟩⟩,
        (hMi_cl.isCompact.image hinj_cont).isClosed, ?_, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩; exact ⟨Sf i u, hMi_fwd hu, rfl⟩
      · intro L hL hLne hLcl hLfwd
        let Li : Set (Yf i) := inj_i ⁻¹' L
        have hLi_sub : Li ⊆ Mi := fun u hu => by
          rcases hL hu with ⟨v, hv, hvu⟩
          exact hinj_inj hvu ▸ hv
        have hLi_ne : Li.Nonempty := by
          rcases hLne with ⟨w, hw⟩
          rcases hL hw with ⟨u, _, rfl⟩
          exact ⟨u, hw⟩
        have hLi_cl : IsClosed Li := hLcl.preimage hinj_cont
        have hLi_fwd : MapsTo (Sf i : Yf i → Yf i) Li Li := fun u hu => hLfwd hu
        have hLi_eq : Li = Mi := hMi_least Li hLi_sub hLi_ne hLi_cl hLi_fwd
        refine Subset.antisymm hL ?_
        rintro _ ⟨u, hu, rfl⟩
        rw [← hLi_eq] at hu
        exact hu
  -- Glue invariant probability measures and full-measure isomorphisms
  choose νf hνf_mp hνf_prob hIso_f using fun i : I => (hModel i).1
  let inj : ∀ i : I, Yf i → Z := fun i u => .ptIn i u
  have hinj_meas : ∀ i : I, Measurable (inj i) := fun i => (continuous_onePtIn i).measurable
  have hinj_emb : ∀ i : I, MeasurableEmbedding (inj i) := fun i => by
    have hinj_inj : Function.Injective (inj i) := fun u₁ u₂ h => by cases h; rfl
    have hcomp_closed : ∀ s : Set (Yf i), IsClosed s → IsClosed (inj i '' s) := fun s hs =>
      (hs.isCompact.image (continuous_onePtIn i)).isClosed
    have hisClosedEmb : Topology.IsClosedEmbedding (inj i) :=
      Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        (continuous_onePtIn i) hinj_inj hcomp_closed
    exact hisClosedEmb.measurableEmbedding
  let νtot : Measure Z := Measure.sum fun i : I => μ (P i.1) • ((νf i).map (inj i))
  have hsum_P : ∑' i : I, μ (P i.1) = 1 := by
    have hsub : (∑' n : ℕ, μ (P n)) = 1 := by
      rw [← measure_iUnion hP_disj hP_meas]
      have h1 := measure_add_measure_compl (MeasurableSet.iUnion hP_meas) (μ := μ)
      rw [hP_cov, add_zero, measure_univ] at h1
      exact h1
    rw [← hsub, tsum_subtype I (fun n => μ (P n))]
    refine tsum_congr fun n => ?_
    by_cases hn : n ∈ I
    · simp [Set.indicator_of_mem hn]
    · have h0 : μ (P n) = 0 := by
        simp only [I, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hn; exact hn
      simp [Set.indicator_of_notMem hn, h0]
  have hνtot_prob : IsProbabilityMeasure νtot := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : ∀ i : I,
        (μ (P i.1) • (νf i).map (inj i)) Set.univ = μ (P i.1) := fun i => by
      have _ := hνf_prob i
      rw [smul_apply, Measure.map_apply (hinj_meas i) MeasurableSet.univ, preimage_univ,
        measure_univ, smul_eq_mul, mul_one]
    simp_rw [hterm]
    exact hsum_P⟩
  have hST_mp : MeasurePreserving (ST : Z → Z) νtot νtot := ⟨ST.continuous.measurable, by
    ext s hs
    rw [Measure.map_apply ST.continuous.measurable hs,
      Measure.sum_apply _ (ST.continuous.measurable hs), Measure.sum_apply _ hs]
    refine tsum_congr fun i => ?_
    simp only [smul_apply, smul_eq_mul]
    congr 1
    rw [Measure.map_apply (hinj_meas i) (ST.continuous.measurable hs),
      Measure.map_apply (hinj_meas i) hs,
      show inj i ⁻¹' (ST ⁻¹' s) = Sf i ⁻¹' (inj i ⁻¹' s) from rfl,
      (hνf_mp i).measure_preimage ((hinj_meas i hs).nullMeasurableSet)]⟩
  -- Unpack componentwise full-measure isomorphisms
  choose Af Bf hAf_m hBf_m hAf_null hBf_null hAf_fwd hBf_fwd ef hef_mp hef_conj using hIso_f
  let X₀ : Set X := ⋃ i : I, (Subtype.val : P i.1 → X) '' Af i
  let Y₀ : Set Z := ⋃ i : I, inj i '' Bf i
  have hX₀_m : MeasurableSet X₀ := MeasurableSet.iUnion fun i =>
    (MeasurableEmbedding.subtype_coe (hP_meas i.1)).measurableSet_image.mpr (hAf_m i)
  have hY₀_m : MeasurableSet Y₀ := MeasurableSet.iUnion fun i =>
    (hinj_emb i).measurableSet_image.mpr (hBf_m i)
  have hX₀_null : μ X₀ᶜ = 0 := by
    have hcompl_sub : X₀ᶜ ⊆ (⋃ n : ℕ, P n)ᶜ ∪ (⋃ n ∈ Iᶜ, P n) ∪
        (⋃ i : I, (Subtype.val : P i.1 → X) '' (Af i)ᶜ) := by
      intro x hx
      by_cases hcov : x ∈ ⋃ n : ℕ, P n
      · rcases mem_iUnion.mp hcov with ⟨n, hxn⟩
        by_cases hn : n ∈ I
        · right
          refine mem_iUnion.mpr ⟨⟨n, hn⟩, ⟨⟨x, hxn⟩, ?_, rfl⟩⟩
          intro hA
          exact hx (mem_iUnion.mpr ⟨⟨n, hn⟩, ⟨⟨x, hxn⟩, hA, rfl⟩⟩)
        · left; right; exact mem_iUnion₂.mpr ⟨n, hn, hxn⟩
      · left; left; exact hcov
    refine measure_mono_null hcompl_sub (measure_union_null (measure_union_null hP_cov ?_) ?_)
    · refine (measure_biUnion_null_iff (to_countable _)).mpr fun n hn => ?_
      simp only [I, mem_compl_iff, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hn
      exact hn
    · refine measure_iUnion_null fun i => ?_
      have h0 := hAf_null i
      rw [smul_apply, smul_eq_mul, mul_eq_zero] at h0
      have hne : (μ (P i.1))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top μ _)
      have hcomap0 : (μ.comap (Subtype.val : P i.1 → X)) (Af i)ᶜ = 0 := h0.resolve_left hne
      rwa [comap_subtype_coe_apply (hP_meas i.1)] at hcomap0
  have hY₀_null : νtot Y₀ᶜ = 0 := by
    rw [Measure.sum_apply _ hY₀_m.compl]
    refine tsum_eq_zero_iff.mpr fun i => ?_
    rw [smul_apply, smul_eq_mul, Measure.map_apply (hinj_meas i) hY₀_m.compl]
    have hsub : inj i ⁻¹' Y₀ᶜ ⊆ (Bf i)ᶜ := fun u hu hB =>
      hu (mem_iUnion.mpr ⟨i, ⟨u, hB, rfl⟩⟩)
    rw [measure_mono_null hsub (hBf_null i), mul_zero]
  have hX₀_fwd : MapsTo (e : X → X) X₀ X₀ := by
    rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, hxA, rfl⟩⟩
    exact mem_iUnion.mpr ⟨i, ⟨⟨e x.1, hP_fwd i.1 x.2⟩, hAf_fwd i hxA, rfl⟩⟩
  have hY₀_fwd : MapsTo (ST : Z → Z) Y₀ Y₀ := by
    rintro _ ⟨_, ⟨i, rfl⟩, ⟨y, hyB, rfl⟩⟩
    exact mem_iUnion.mpr ⟨i, ⟨Sf i y, hBf_fwd i hyB, rfl⟩⟩
  -- Piecewise measurable equivalence eTot : X₀ ≃ᵐ Y₀
  have hx_idx : ∀ x : X₀,
      ∃ i : I, ∃ hxP : x.1 ∈ P i.1, (⟨x.1, hxP⟩ : P i.1) ∈ Af i := fun x => by
    rcases mem_iUnion.mp x.2 with ⟨i, ⟨u, huA, hux⟩⟩
    exact ⟨i, hux ▸ u.2, by cases u; cases hux; exact huA⟩
  have hy_idx : ∀ y : Y₀, ∃ i : I, ∃ u : Yf i, u ∈ Bf i ∧ inj i u = y.1 := fun y => by
    rcases mem_iUnion.mp y.2 with ⟨i, ⟨u, huB, huy⟩⟩
    exact ⟨i, u, huB, huy⟩
  let inclX : ∀ i : I, Af i → X₀ :=
    fun i a => ⟨a.1.1, mem_iUnion.mpr ⟨i, ⟨a.1, a.2, rfl⟩⟩⟩
  let inclY : ∀ i : I, Bf i → Y₀ :=
    fun i b => ⟨inj i b.1, mem_iUnion.mpr ⟨i, ⟨b.1, b.2, rfl⟩⟩⟩
  let toF : X₀ → Y₀ := fun x =>
    let i := (hx_idx x).choose
    let hxP := (hx_idx x).choose_spec.choose
    let hxA := (hx_idx x).choose_spec.choose_spec
    inclY i (ef i ⟨⟨x.1, hxP⟩, hxA⟩)
  let invF : Y₀ → X₀ := fun y =>
    let i := (hy_idx y).choose
    let u := (hy_idx y).choose_spec.choose
    let huB := (hy_idx y).choose_spec.choose_spec.1
    inclX i ((ef i).symm ⟨u, huB⟩)
  have htoF_on : ∀ (i : I) (a : Af i), toF (inclX i a) = inclY i (ef i a) := fun i a => by
    have haux : ∀ (j : I) (hxP : a.1.1 ∈ P j.1) (hxA : (⟨a.1.1, hxP⟩ : P j.1) ∈ Af j),
        inclY j (ef j ⟨⟨a.1.1, hxP⟩, hxA⟩) = inclY i (ef i a) := by
      intro j hxP hxA
      have hji : j = i := Subtype.ext (by
        by_contra hne
        exact Set.disjoint_left.mp (hP_disj hne) hxP a.1.2)
      subst hji
      rfl
    exact haux _ _ _
  have hinvF_on : ∀ (i : I) (b : Bf i),
      invF (inclY i b) = inclX i ((ef i).symm b) := fun i b => by
    have haux : ∀ (j : I) (u : Yf j) (huB : u ∈ Bf j), inj j u = inj i b.1 →
        inclX j ((ef j).symm ⟨u, huB⟩) = inclX i ((ef i).symm b) := by
      intro j u huB heq
      cases heq
      rfl
    exact haux _ _ _ (hy_idx (inclY i b)).choose_spec.choose_spec.2
  have hinclX_meas : ∀ i : I, Measurable (inclX i) := fun i =>
    (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  have hinclY_meas : ∀ i : I, Measurable (inclY i) := fun i =>
    ((hinj_meas i).comp measurable_subtype_coe).subtype_mk
  have hinclX_emb : ∀ i : I, MeasurableEmbedding (inclX i) := fun i => by
    have h1 : MeasurableEmbedding (Subtype.val : X₀ → X) :=
      MeasurableEmbedding.subtype_coe hX₀_m
    have h2 : MeasurableEmbedding
        ((Subtype.val : P i.1 → X) ∘ (Subtype.val : Af i → P i.1)) :=
      (MeasurableEmbedding.subtype_coe (hP_meas i.1)).comp
        (MeasurableEmbedding.subtype_coe (hAf_m i))
    refine ⟨fun a₁ a₂ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : X₀ → X) h)),
      hinclX_meas i, fun s hs => ?_⟩
    rw [← h1.measurableSet_image, ← Set.image_comp]
    exact h2.measurableSet_image.mpr hs
  have hinclY_emb : ∀ i : I, MeasurableEmbedding (inclY i) := fun i => by
    have h1 : MeasurableEmbedding (Subtype.val : Y₀ → Z) :=
      MeasurableEmbedding.subtype_coe hY₀_m
    have h2 : MeasurableEmbedding (inj i ∘ (Subtype.val : Bf i → Yf i)) :=
      (hinj_emb i).comp (MeasurableEmbedding.subtype_coe (hBf_m i))
    refine ⟨fun b₁ b₂ h => Subtype.ext (by
        rcases b₁ with ⟨v₁, _⟩; rcases b₂ with ⟨v₂, _⟩
        have hv : inj i v₁ = inj i v₂ := congrArg (Subtype.val : Y₀ → Z) h
        cases hv; rfl),
      hinclY_meas i, fun s hs => ?_⟩
    rw [← h1.measurableSet_image, ← Set.image_comp]
    exact h2.measurableSet_image.mpr hs
  have htoF_meas : Measurable toF := by
    intro s hs
    have hpre : toF ⁻¹' s = ⋃ i : I, inclX i '' (ef i ⁻¹' (inclY i ⁻¹' s)) := by
      ext x
      rcases hx_idx x with ⟨i, hxP, hxA⟩
      have hx_eq : x = inclX i ⟨⟨x.1, hxP⟩, hxA⟩ := Subtype.ext rfl
      simp only [mem_preimage, mem_iUnion, mem_image]
      constructor
      · intro hx
        refine ⟨i, ⟨⟨x.1, hxP⟩, hxA⟩, ?_, hx_eq.symm⟩
        rw [hx_eq, htoF_on] at hx
        exact hx
      · rintro ⟨j, a, ha, rfl⟩
        rw [htoF_on]; exact ha
    rw [hpre]
    exact MeasurableSet.iUnion fun i =>
      (hinclX_emb i).measurableSet_image.mpr ((ef i).measurable (hinclY_meas i hs))
  have hinvF_meas : Measurable invF := by
    intro s hs
    have hpre : invF ⁻¹' s = ⋃ i : I, inclY i '' ((ef i).symm ⁻¹' (inclX i ⁻¹' s)) := by
      ext y
      rcases hy_idx y with ⟨i, u, huB, huy⟩
      have hy_eq : y = inclY i ⟨u, huB⟩ := Subtype.ext huy.symm
      simp only [mem_preimage, mem_iUnion, mem_image]
      constructor
      · intro hy
        refine ⟨i, ⟨u, huB⟩, ?_, hy_eq.symm⟩
        rw [hy_eq, hinvF_on] at hy
        exact hy
      · rintro ⟨j, b, hb, rfl⟩
        rw [hinvF_on]; exact hb
    rw [hpre]
    exact MeasurableSet.iUnion fun i =>
      (hinclY_emb i).measurableSet_image.mpr ((ef i).symm.measurable (hinclX_meas i hs))
  let eTot : X₀ ≃ᵐ Y₀ :=
    { toFun := toF
      invFun := invF
      left_inv := fun x => by
        rcases hx_idx x with ⟨i, hxP, hxA⟩
        have hx_eq : x = inclX i ⟨⟨x.1, hxP⟩, hxA⟩ := Subtype.ext rfl
        conv_lhs => rw [hx_eq]
        rw [htoF_on, hinvF_on, (ef i).symm_apply_apply]
      right_inv := fun y => by
        rcases hy_idx y with ⟨i, u, huB, huy⟩
        have hy_eq : y = inclY i ⟨u, huB⟩ := Subtype.ext huy.symm
        conv_lhs => rw [hy_eq]
        rw [hinvF_on, htoF_on, (ef i).apply_symm_apply]
        exact hy_eq.symm
      measurable_toFun := htoF_meas
      measurable_invFun := hinvF_meas }
  have heTot_mp : MeasurePreserving eTot (μ.comap Subtype.val) (νtot.comap Subtype.val) :=
    ⟨eTot.measurable, by
      ext s hs
      rw [Measure.map_apply eTot.measurable hs,
        comap_subtype_coe_apply hX₀_m, comap_subtype_coe_apply hY₀_m,
        Measure.sum_apply _ ((MeasurableEmbedding.subtype_coe hY₀_m).measurableSet_image.mpr hs)]
      have hX_split : (Subtype.val : X₀ → X) '' (eTot ⁻¹' s) =
          ⋃ i : I, (Subtype.val : P i.1 → X) ''
            ((Subtype.val : Af i → P i.1) '' (ef i ⁻¹' (inclY i ⁻¹' s))) := by
        ext x
        simp only [mem_image, mem_preimage, mem_iUnion]
        constructor
        · rintro ⟨x₀, hx₀, rfl⟩
          rcases hx_idx x₀ with ⟨i, hxP, hxA⟩
          have hx₀_eq : x₀ = inclX i ⟨⟨x₀.1, hxP⟩, hxA⟩ := Subtype.ext rfl
          refine ⟨i, ⟨x₀.1, hxP⟩, ⟨⟨⟨x₀.1, hxP⟩, hxA⟩, ?_, rfl⟩, rfl⟩
          rw [hx₀_eq] at hx₀
          simpa [eTot, htoF_on] using hx₀
        · rintro ⟨i, u, ⟨a, ha, rfl⟩, rfl⟩
          refine ⟨inclX i a, ?_, rfl⟩
          simpa [eTot, htoF_on] using ha
      rw [hX_split]
      have hdisj_X : Pairwise fun i j : I => Disjoint
          ((Subtype.val : P i.1 → X) ''
            ((Subtype.val : Af i → P i.1) '' (ef i ⁻¹' (inclY i ⁻¹' s))))
          ((Subtype.val : P j.1 → X) ''
            ((Subtype.val : Af j → P j.1) '' (ef j ⁻¹' (inclY j ⁻¹' s)))) := by
        intro i j hij
        refine (hP_disj (Subtype.coe_ne_coe.mpr hij)).mono ?_ ?_
        · rintro _ ⟨u, _, rfl⟩; exact u.2
        · rintro _ ⟨u, _, rfl⟩; exact u.2
      have hmeas_X : ∀ i : I, MeasurableSet
          ((Subtype.val : P i.1 → X) ''
            ((Subtype.val : Af i → P i.1) '' (ef i ⁻¹' (inclY i ⁻¹' s)))) := fun i => by
        refine (MeasurableEmbedding.subtype_coe (hP_meas i.1)).measurableSet_image.mpr ?_
        refine (MeasurableEmbedding.subtype_coe (hAf_m i)).measurableSet_image.mpr ?_
        exact (ef i).measurable (hinclY_meas i hs)
      rw [measure_iUnion hdisj_X hmeas_X]
      refine tsum_congr fun i => ?_
      let si : Set (Bf i) := inclY i ⁻¹' s
      have hsi_m : MeasurableSet si := hinclY_meas i hs
      have hmp_i := (hef_mp i).measure_preimage hsi_m.nullMeasurableSet
      rw [comap_subtype_coe_apply (hAf_m i), smul_apply, smul_eq_mul,
        comap_subtype_coe_apply (hP_meas i.1), comap_subtype_coe_apply (hBf_m i)] at hmp_i
      have hmul := congrArg (fun r => μ (P i.1) * r) hmp_i
      rw [← mul_assoc, ENNReal.mul_inv_cancel (i.2.ne') (measure_ne_top μ _), one_mul] at hmul
      rw [hmul, smul_apply, smul_eq_mul,
        Measure.map_apply (hinj_meas i)
          ((MeasurableEmbedding.subtype_coe hY₀_m).measurableSet_image.mpr hs)]
      congr 2
      ext u
      simp only [mem_image, mem_preimage, si]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨inclY i b, hb, rfl⟩
      · rintro ⟨y, hy, huy⟩
        have hmem_B : u ∈ Bf i := by
          rcases hy_idx y with ⟨j, v, hvB, hvj⟩
          have heq : inj j v = inj i u := hvj.trans huy
          cases heq
          exact hvB
        refine ⟨⟨u, hmem_B⟩, ?_, rfl⟩
        have hy_eq : inclY i ⟨u, hmem_B⟩ = y := Subtype.ext huy.symm
        rwa [hy_eq]⟩
  have heTot_conj : ∀ x : X₀,
      eTot (hX₀_fwd.restrict (e : X → X) X₀ X₀ x) =
      hY₀_fwd.restrict (ST : Z → Z) Y₀ Y₀ (eTot x) := fun x => by
    rcases hx_idx x with ⟨i, hxP, hxA⟩
    let a : Af i := ⟨⟨x.1, hxP⟩, hxA⟩
    have hx_eq : x = inclX i a := Subtype.ext rfl
    have hstep_eq : hX₀_fwd.restrict (e : X → X) X₀ X₀ x =
        inclX i ((hAf_fwd i).restrict _ (Af i) (Af i) a) := Subtype.ext rfl
    rw [hstep_eq]
    change toF _ = hY₀_fwd.restrict (ST : Z → Z) Y₀ Y₀ (toF x)
    rw [htoF_on, hx_eq, htoF_on, hef_conj i a]
    rfl
  exact ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, ST,
    ⟨νtot, hST_mp, hνtot_prob,
      ⟨X₀, Y₀, hX₀_m, hY₀_m, hX₀_null, hY₀_null, hX₀_fwd, hY₀_fwd,
        eTot, heTot_mp, heTot_conj⟩⟩,
    hST_unif, hST_semi⟩

end CountableUnionModel

/-! ### 2. Reduction of Hansel's Theorem to the Purely Aperiodic Case -/

section AperiodicReduction

/-- **Aperiodic Reduction for Hansel's Theorem**: if every purely aperiodic invertible
measure-preserving transformation on a standard Borel probability space in universe `u` admits a
compact metric Borel strictly uniform homeomorphic model, then EVERY invertible measure-preserving
transformation on a standard Borel probability space in universe `u` admits one. -/
theorem exists_strictlyUniformModel_of_aperiodic_model.{u}
    (haper : ∀ {Z : Type u} [MeasurableSpace Z] [StandardBorelSpace Z]
      (T : Z ≃ᵐ Z) (ν : Measure Z) [IsProbabilityMeasure ν],
      MeasurePreserving T ν ν →
      (∀ z : Z, ∀ k : ℕ, 1 ≤ k → T^[k] z ≠ z) →
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
        (_ : BorelSpace Y) (S : Y ≃ₜ Y),
        IsStrictlyUniformModel (T : Z → Z) ν (S : Y → Y))
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (S : Y ≃ₜ Y),
      IsStrictlyUniformModel (e : X → X) μ (S : Y → Y) := by
  classical
  let P : ℕ → Set X := fun n =>
    if n = 0 then {x : X | ∀ k : ℕ, 1 ≤ k → e^[k] x ≠ x}
    else {x : X | e^[n] x = x ∧ ∀ k : ℕ, 1 ≤ k → k < n → e^[k] x ≠ x}
  have hP_meas : ∀ n : ℕ, MeasurableSet (P n) := fun n => by
    by_cases hn : n = 0
    · simp only [P, hn, ↓reduceIte]
      have heq : {x : X | ∀ k : ℕ, 1 ≤ k → e^[k] x ≠ x} =
          ⋂ k : ℕ, ⋂ (_ : 1 ≤ k), {x : X | e^[k] x = x}ᶜ := by
        ext x; simp
      rw [heq]
      exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (measurable_iterate_eqv e k) measurable_id).compl
    · simp only [P, hn, ↓reduceIte]
      have heq : {x : X | e^[n] x = x ∧ ∀ k : ℕ, 1 ≤ k → k < n → e^[k] x ≠ x} =
          {x : X | e^[n] x = x} ∩
            ⋂ k : ℕ, ⋂ (_ : 1 ≤ k), ⋂ (_ : k < n), {x : X | e^[k] x = x}ᶜ := by
        ext x; simp
      rw [heq]
      exact (measurableSet_eq_fun (measurable_iterate_eqv e n) measurable_id).inter
        (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
          (measurableSet_eq_fun (measurable_iterate_eqv e k) measurable_id).compl)
  have hP_disj : Pairwise fun n m : ℕ => Disjoint (P n) (P m) := by
    intro n m hnm
    rw [Set.disjoint_left]
    intro x hxn hxm
    by_cases hn0 : n = 0
    · subst hn0
      have hm0 : m ≠ 0 := Ne.symm hnm
      simp only [P, ↓reduceIte, hm0, mem_ofPred_eq] at hxn hxm
      exact hxn m (by omega) hxm.1
    · by_cases hm0 : m = 0
      · subst hm0
        simp only [P, ↓reduceIte, hn0, mem_ofPred_eq] at hxn hxm
        exact hxm n (by omega) hxn.1
      · simp only [P, hn0, hm0, ↓reduceIte, mem_ofPred_eq] at hxn hxm
        rcases lt_or_gt_of_ne hnm with hlt | hgt
        · exact hxm.2 n (by omega) hlt hxn.1
        · exact hxn.2 m (by omega) hgt hxm.1
  have hiter_conj : ∀ (k : ℕ) (x : X), e^[k] (e x) = e (e^[k] x) := fun k x => by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  have hiter_symm_conj : ∀ (k : ℕ) (x : X), e^[k] (e.symm x) = e.symm (e^[k] x) := fun k x => by
    apply e.injective
    rw [← hiter_conj, e.apply_symm_apply, e.apply_symm_apply]
  have hP_fwd : ∀ n : ℕ, MapsTo e (P n) (P n) := fun n x hx => by
    by_cases hn : n = 0
    · simp only [P, hn, ↓reduceIte, mem_ofPred_eq] at hx ⊢
      intro k hk hEq
      rw [hiter_conj] at hEq
      exact hx k hk (e.injective hEq)
    · simp only [P, hn, ↓reduceIte, mem_ofPred_eq] at hx ⊢
      exact ⟨by rw [hiter_conj, hx.1], fun k hk1 hk2 hEq => by
        rw [hiter_conj] at hEq; exact hx.2 k hk1 hk2 (e.injective hEq)⟩
  have hP_bwd : ∀ n : ℕ, MapsTo e.symm (P n) (P n) := fun n x hx => by
    by_cases hn : n = 0
    · simp only [P, hn, ↓reduceIte, mem_ofPred_eq] at hx ⊢
      intro k hk hEq
      rw [hiter_symm_conj] at hEq
      exact hx k hk (e.symm.injective hEq)
    · simp only [P, hn, ↓reduceIte, mem_ofPred_eq] at hx ⊢
      exact ⟨by rw [hiter_symm_conj, hx.1], fun k hk1 hk2 hEq => by
        rw [hiter_symm_conj] at hEq; exact hx.2 k hk1 hk2 (e.symm.injective hEq)⟩
  have hP_cov : μ (⋃ n : ℕ, P n)ᶜ = 0 := by
    have huniv : (⋃ n : ℕ, P n) = Set.univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ e^[k] x = x
      · let p := Nat.find hex
        have hp_spec := Nat.find_spec hex
        have hp0 : p ≠ 0 := by omega
        refine ⟨p, ?_⟩
        simp only [P, hp0, ↓reduceIte, mem_ofPred_eq]
        exact ⟨hp_spec.2, fun k hk1 hk2 hEq => Nat.find_min hex hk2 ⟨hk1, hEq⟩⟩
      · push Not at hex
        refine ⟨0, ?_⟩
        simp only [P, ↓reduceIte, mem_ofPred_eq]
        exact hex
    rw [huniv, compl_univ, measure_empty]
  refine exists_strictlyUniformModel_of_countable_partition e μ hmp P hP_meas hP_disj
    hP_fwd hP_bwd hP_cov fun n hpos => ?_
  let en : P n ≃ᵐ P n :=
    { toFun := (hP_fwd n).restrict e (P n) (P n)
      invFun := (hP_bwd n).restrict e.symm (P n) (P n)
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
      measurable_toFun := (e.measurable.comp measurable_subtype_coe).subtype_mk
      measurable_invFun := (e.symm.measurable.comp measurable_subtype_coe).subtype_mk }
  let μn : Measure (P n) := (μ (P n))⁻¹ • (μ.comap Subtype.val)
  have _ : StandardBorelSpace (P n) :=
    (MeasurableEmbedding.subtype_coe (hP_meas n)).standardBorel
  have _ : IsProbabilityMeasure μn := ⟨by
    rw [smul_apply, smul_eq_mul, comap_subtype_coe_apply (hP_meas n),
      image_univ, Subtype.range_coe, ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top μ _)]⟩
  have hen_mp : MeasurePreserving en μn μn := ⟨en.measurable, by
    ext s hs
    rw [Measure.map_apply en.measurable hs, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, comap_subtype_coe_apply (hP_meas n),
      comap_subtype_coe_apply (hP_meas n)]
    congr 1
    have himg : (Subtype.val : P n → X) '' (en ⁻¹' s) =
        e ⁻¹' ((Subtype.val : P n → X) '' s) := by
      ext x
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨e u.1, hP_fwd n u.2⟩, hu, rfl⟩
      · rintro ⟨v, hv, hvx⟩
        have hxP : x ∈ P n := by
          have := hP_bwd n v.2
          rwa [hvx, e.symm_apply_apply] at this
        refine ⟨⟨x, hxP⟩, ?_, rfl⟩
        have heq : en ⟨x, hxP⟩ = v := Subtype.ext hvx.symm
        rwa [heq]
    have hs_img : MeasurableSet ((Subtype.val : P n → X) '' s) :=
      (MeasurableEmbedding.subtype_coe (hP_meas n)).measurableSet_image.mpr hs
    rw [himg, hmp.measure_preimage hs_img.nullMeasurableSet]⟩
  have hen_iter : ∀ (k : ℕ) (x : P n), ((en : P n → P n)^[k] x).1 = e^[k] x.1 := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg e ih
  by_cases hn : n = 0
  · subst hn
    refine haper en μn hen_mp fun z k hk hEq => ?_
    have hz := z.2
    simp only [P, ↓reduceIte, mem_ofPred_eq] at hz
    exact hz k hk (by rw [← hen_iter k z]; exact congrArg Subtype.val hEq)
  · refine exists_strictlyUniformModel_of_exactPeriod en μn hen_mp n (by omega) fun z => ?_
    have hz := z.2
    simp only [P, hn, ↓reduceIte, mem_ofPred_eq] at hz
    refine ⟨Subtype.ext (by rw [hen_iter n z]; exact hz.1), fun k hk1 hk2 hEq => ?_⟩
    exact hz.2 k hk1 hk2 (by rw [← hen_iter k z]; exact congrArg Subtype.val hEq)

end AperiodicReduction

end PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselCountableCompactification
