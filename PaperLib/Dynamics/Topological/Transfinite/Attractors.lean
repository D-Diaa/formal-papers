module

public import PaperLib.Dynamics.Topological.Transfinite.System
public import Mathlib.SetTheory.Ordinal.Principal

import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Transfinite Limit Sets, Attractors, Equicontinuity, and Sensitivity

This module develops proper and extended transfinite limit sets (`properLimit`, `extendedLimit`),
inward and uniformly inward sets (`IsLambdaInward`, `IsUniformlyLambdaInward`), proper and
extended transfinite attractors and their basins, `μ`-attracting sets, and `μ`-equicontinuity and
`μ`-sensitivity (`IsSensitiveStar`, `IsLambdaSensitive`).

## Main declarations

- `Dynamics.properLimit`, `Dynamics.extendedLimit`: proper and extended transfinite limit sets.
- `Dynamics.IsLambdaInward`, `Dynamics.IsUniformlyLambdaInward`, `Dynamics.IsProperLambdaAttractor`,
  `Dynamics.IsExtendedLambdaAttractor`, `Dynamics.IsUniformProperLambdaAttractor`,
  `Dynamics.IsUniformExtendedLambdaAttractor`, `Dynamics.attractorBasin`, `Dynamics.extendedBasin`,
  `Dynamics.IsLambdaAttracting`: inward sets, transfinite attractors, and basins.
- `Dynamics.IsLambdaEquicontinuousAt`, `Dynamics.transfiniteEquicontinuousSet`,
  `Dynamics.IsSensitiveStar`, `Dynamics.IsLambdaSensitive`: equicontinuity and sensitivity.
-/

public section

open Filter Function Order Set Topology
open scoped ENNReal Ordinal

namespace Dynamics

section Helpers

variable {X : Type*}

private lemma ordinal_add_left_cancel {a b c : Ordinal.{0}} (h : a + b = a + c) : b = c := by
  rcases lt_trichotomy b c with hlt | rfl | hgt
  · exact absurd h (add_lt_add_right hlt a).ne
  · rfl
  · exact absurd h.symm (add_lt_add_right hgt a).ne

private lemma hasTransfiniteIterate_split {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {x z : X} {γ : Ordinal.{0}}
    (h : HasTransfiniteIterate seq f x γ z) : ∀ β η : Ordinal.{0}, γ = β + η →
      ∃ y : X, HasTransfiniteIterate seq f x β y ∧ HasTransfiniteIterate seq f y η z := by
  induction h with
  | zero x =>
    intro β η h0
    have hβ : β = 0 := le_antisymm (le_self_add.trans h0.symm.le) bot_le
    have hη : η = 0 := le_antisymm (le_add_self.trans h0.symm.le) bot_le
    subst hβ hη; exact ⟨x, .zero x, .zero x⟩
  | @basic u w α hb =>
    intro β η hα
    rcases eq_zero_or_pos β with rfl | hβ
    · rw [zero_add] at hα; subst hα; exact ⟨u, .zero u, .basic hb⟩
    rcases eq_zero_or_pos η with rfl | hη
    · rw [add_zero] at hα; subst hα; exact ⟨w, .basic hb, .zero w⟩
    obtain ⟨y, hy1, hy2⟩ := basicIterate_split hf (Order.one_le_iff_pos.mpr hβ)
      (Order.one_le_iff_pos.mpr hη) (hα ▸ hb)
    exact ⟨y, .basic hy1, .basic hy2⟩
  | @comp u v w α₁ α₂ h₁ h₂ ih₁ ih₂ =>
    intro β η heq
    rcases lt_trichotomy α₁ β with hlt | rfl | hgt
    · have hadd : α₁ + (β - α₁) = β := Ordinal.add_sub_cancel_of_le hlt.le
      have hα₂ : α₂ = (β - α₁) + η :=
        ordinal_add_left_cancel (a := α₁) (by rw [← add_assoc, hadd]; exact heq)
      obtain ⟨y, hy1, hy2⟩ := ih₂ (β - α₁) η hα₂
      exact ⟨y, hadd ▸ .comp h₁ hy1, hy2⟩
    · exact ⟨v, h₁, (ordinal_add_left_cancel heq) ▸ h₂⟩
    · have hadd : β + (α₁ - β) = α₁ := Ordinal.add_sub_cancel_of_le hgt.le
      obtain ⟨y, hy1, hy2⟩ := ih₁ β (α₁ - β) hadd.symm
      have hη : (α₁ - β) + α₂ = η :=
        ordinal_add_left_cancel (a := β) (by rw [← add_assoc, hadd]; exact heq)
      exact ⟨y, hy1, hη ▸ .comp hy2 h₂⟩

private lemma transfiniteImage_add {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) (β η : Ordinal.{0}) (A : Set X) :
    transfiniteImage seq f (β + η) A = transfiniteImage seq f η (transfiniteImage seq f β A) := by
  refine Subset.antisymm ?_ (transfiniteImage_add_subset hf β η A)
  intro z hxz
  rw [mem_transfiniteImage_iff] at hxz
  rcases hxz with ⟨x, hx, hxz⟩
  obtain ⟨y, hy1, hy2⟩ := hasTransfiniteIterate_split hf
    ((transfiniteIterate_eq_some_iff hf).mp hxz) β η rfl
  exact mem_transfiniteImage_iff.mpr
    ⟨y, mem_transfiniteImage_iff.mpr ⟨x, hx, (transfiniteIterate_eq_some_iff hf).mpr hy1⟩,
      (transfiniteIterate_eq_some_iff hf).mpr hy2⟩

private lemma transfiniteDomain_succ_of_iterate {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {β : Ordinal.{0}} {x y : X}
    (hy : transfiniteIterate seq f β x = some y) : x ∈ transfiniteDomain seq f (β + 1) := by
  rw [mem_transfiniteDomain_succ_iff hf]
  exact (lt_pointDegree_iff hf).mpr (Option.isSome_iff_exists.mpr ⟨y, hy⟩)

private lemma nonempty_tails_ordinal_min (γ : ℕ → Ordinal.{0}) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Monotone (γ ∘ φ) := by
  have hT : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ m : ℕ, n < m → γ n ≤ γ m := fun N ↦ by
    obtain ⟨n, hnN, hn⟩ := csInf_mem (Set.nonempty_Ici.image γ)
    exact ⟨n, Set.mem_Ici.mp hnN, fun m hnm ↦
      hn.symm ▸ csInf_le (OrderBot.bddBelow _)
        ⟨m, Set.mem_Ici.mpr ((Set.mem_Ici.mp hnN).trans hnm.le), rfl⟩⟩
  let φ : ℕ → ℕ := Nat.rec (hT 0).choose fun _ k ↦ (hT (k + 1)).choose
  have hlt : ∀ k : ℕ, φ k < φ (k + 1) :=
    fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hT (φ k + 1)).choose_spec.1
  refine ⟨φ, strictMono_nat_of_lt_succ hlt, monotone_nat_of_le_succ fun k ↦ ?_⟩
  rcases k with _ | k
  · exact (hT 0).choose_spec.2 _ (hlt 0)
  · exact (hT (φ k + 1)).choose_spec.2 _ (hlt (k + 1))

private lemma isClosed_le_infEDist [PseudoEMetricSpace X] (S : Set X) (r : ℝ≥0∞) :
    IsClosed {z : X | r ≤ Metric.infEDist z S} := by
  rw [← isOpen_compl_iff]
  have hcomp : {z : X | r ≤ Metric.infEDist z S}ᶜ = ⋃ p ∈ S, Metric.eball p r := by
    ext z; simp [Metric.infEDist_lt_iff, Metric.mem_eball]
  rw [hcomp]
  exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_eball

end Helpers

section TransfiniteLimitSets

variable {X : Type*}

/-- The proper `μ`-limit set `pμ(Y) = ⋂_{η < μ} closure (⋃_{η < β < μ} {f}^β(Y))`. -/
def properLimit [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (Y : Set X) : Set X :=
  ⋂ (η : Ordinal.{0}) (_ : η < μ),
    closure (⋃ (β : Ordinal.{0}) (_ : η < β ∧ β < μ), transfiniteImage seq f β Y)

lemma properLimit_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (Y : Set X) : properLimit seq f μ Y = ⋂ (η : Ordinal.{0}) (_ : η < μ),
      closure (⋃ (β : Ordinal.{0}) (_ : η < β ∧ β < μ), transfiniteImage seq f β Y) := by rfl

@[simp] lemma mem_properLimit_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {Y : Set X} {y : X} : y ∈ properLimit seq f μ Y ↔
      ∀ η : Ordinal.{0}, η < μ →
        y ∈ closure (⋃ (β : Ordinal.{0}) (_ : η < β ∧ β < μ), transfiniteImage seq f β Y) := by
  simp [properLimit]

/-- Neighborhood characterization of membership in `Dynamics.properLimit`. -/
theorem mem_properLimit_iff_nhds [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {Y : Set X} {y : X} : y ∈ properLimit seq f μ Y ↔
      ∀ U : Set X, IsOpen U → y ∈ U → ∀ η : Ordinal.{0}, η < μ →
        ∃ β : Ordinal.{0}, η < β ∧ β < μ ∧ ∃ z ∈ transfiniteImage seq f β Y, z ∈ U := by
  simp only [mem_properLimit_iff, mem_closure_iff]
  exact ⟨fun h U hU hyU η hη ↦ by
      obtain ⟨z, hzU, hz⟩ := h η hη U hU hyU
      rw [mem_iUnion₂] at hz
      obtain ⟨β, hβ, hz⟩ := hz
      exact ⟨β, hβ.1, hβ.2, z, hz, hzU⟩,
    fun h η hη U hU hyU ↦ by
      obtain ⟨β, h1, h2, z, hz, hzU⟩ := h U hU hyU η hη
      exact ⟨z, hzU, mem_iUnion₂.mpr ⟨β, ⟨h1, h2⟩, hz⟩⟩⟩

/-- Every `Dynamics.properLimit` set is closed. -/
theorem isClosed_properLimit [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (Y : Set X) : IsClosed (properLimit seq f μ Y) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure

/-- Monotonicity of `Dynamics.properLimit` in the seed set. -/
lemma properLimit_mono [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X) (μ : Ordinal.{0})
    {Y₁ Y₂ : Set X} (hY : Y₁ ⊆ Y₂) : properLimit seq f μ Y₁ ⊆ properLimit seq f μ Y₂ :=
  fun _ hy ↦ mem_properLimit_iff.mpr fun η hη ↦ closure_mono
    (iUnion₂_mono fun β _ ↦ transfiniteImage_mono β hY) ((mem_properLimit_iff.mp hy) η hη)

/-- For `0 < μ`, the proper `μ`-limit of the empty set is empty. -/
lemma properLimit_empty [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    {μ : Ordinal.{0}} (hμ : 0 < μ) : properLimit seq f μ ∅ = ∅ := by
  ext y; simp only [mem_properLimit_iff, transfiniteImage_empty, iUnion_empty, closure_empty,
    mem_empty_iff_false, iff_false, not_forall]
  exact ⟨0, hμ, id⟩

/-- Under continuity and finite convergence at a limit ordinal `μ`, `properLimit seq f μ Y` is
forward-invariant under `f`. -/
theorem image_properLimit_subset [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    (hf_cont : Continuous f) (hf_conv : IsFinitelyConvergent seq f)
    {μ : Ordinal.{0}} (hμ : Order.IsSuccLimit μ) (Y : Set X) :
    f '' properLimit seq f μ Y ⊆ properLimit seq f μ Y := by
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_properLimit_iff_nhds] at hy ⊢
  intro U hU hfyU η hη
  obtain ⟨β, hηβ, hβμ, z, hz, hfzU⟩ := hy (f ⁻¹' U) (hU.preimage hf_cont) hfyU η hη
  obtain ⟨x, hxY, hxz⟩ := mem_transfiniteImage_iff.mp hz
  refine ⟨β + 1, hηβ.trans (lt_add_one β), ?_, f z, ?_, hfzU⟩
  · simpa only [Order.succ_eq_add_one] using hμ.succ_lt hβμ
  · exact mem_transfiniteImage_iff.mpr ⟨x, hxY, transfiniteIterate_succ hf_conv hxz⟩

/-- The extended `μ`-limit set `eμ(Y) = ⋃_{β ≤ μ, IsSuccLimit β} properLimit seq f β Y`.
Requiring `Order.IsSuccLimit β` excludes `β = 0` so only limit ordinals `≥ ω` contribute. -/
def extendedLimit [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (Y : Set X) : Set X :=
  ⋃ (β : Ordinal.{0}) (_ : Order.IsSuccLimit β ∧ β ≤ μ), properLimit seq f β Y

lemma extendedLimit_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (Y : Set X) : extendedLimit seq f μ Y =
      ⋃ (β : Ordinal.{0}) (_ : Order.IsSuccLimit β ∧ β ≤ μ), properLimit seq f β Y := by rfl

@[simp] lemma mem_extendedLimit_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {Y : Set X} {y : X} : y ∈ extendedLimit seq f μ Y ↔
      ∃ β : Ordinal.{0}, Order.IsSuccLimit β ∧ β ≤ μ ∧ y ∈ properLimit seq f β Y := by
  simp only [extendedLimit, mem_iUnion, exists_prop, and_assoc]

/-- When `μ` is a limit ordinal, `properLimit seq f μ Y ⊆ extendedLimit seq f μ Y`. -/
lemma properLimit_subset_extendedLimit [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    {μ : Ordinal.{0}} (hμ : Order.IsSuccLimit μ) (Y : Set X) :
    properLimit seq f μ Y ⊆ extendedLimit seq f μ Y :=
  fun _ hy ↦ mem_extendedLimit_iff.mpr ⟨μ, hμ, le_rfl, hy⟩

/-- Monotonicity of `Dynamics.extendedLimit` in the seed set. -/
lemma extendedLimit_mono [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X) (μ : Ordinal.{0})
    {Y₁ Y₂ : Set X} (hY : Y₁ ⊆ Y₂) : extendedLimit seq f μ Y₁ ⊆ extendedLimit seq f μ Y₂ := by
  rintro y hy; obtain ⟨β, hβ, hle, hyβ⟩ := mem_extendedLimit_iff.mp hy
  exact mem_extendedLimit_iff.mpr ⟨β, hβ, hle, properLimit_mono seq f β hY hyβ⟩

/-- Monotonicity of `Dynamics.extendedLimit` in the ordinal bound. -/
lemma extendedLimit_mono_ord [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    {μ₁ μ₂ : Ordinal.{0}} (hle : μ₁ ≤ μ₂) (Y : Set X) :
    extendedLimit seq f μ₁ Y ⊆ extendedLimit seq f μ₂ Y := by
  rintro y hy; obtain ⟨β, hβ, hβμ, hyβ⟩ := mem_extendedLimit_iff.mp hy
  exact mem_extendedLimit_iff.mpr ⟨β, hβ, hβμ.trans hle, hyβ⟩

/-- At ordinal `ω`, `Dynamics.extendedLimit` coincides with `Dynamics.properLimit`. -/
theorem extendedLimit_omega0 [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X) (Y : Set X) :
    extendedLimit seq f ω Y = properLimit seq f ω Y := by
  refine Subset.antisymm ?_ (properLimit_subset_extendedLimit seq f Ordinal.isSuccLimit_omega0 Y)
  rintro y hy; obtain ⟨β, hβ, hβω, hyβ⟩ := mem_extendedLimit_iff.mp hy
  rwa [le_antisymm hβω (Ordinal.omega0_le_of_isSuccLimit hβ)] at hyβ

/-- In any first-countable space, every `Dynamics.extendedLimit` set is closed. -/
theorem isClosed_extendedLimit [TopologicalSpace X] [FirstCountableTopology X]
    (seq : ℕ → X → X) (f : X → X) (μ : Ordinal.{0}) (Y : Set X) :
    IsClosed (extendedLimit seq f μ Y) := by
  rw [← closure_subset_iff_isClosed]; intro z hz
  have : (nhdsWithin z (extendedLimit seq f μ Y)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hz
  obtain ⟨u₀, hu₀⟩ := exists_seq_tendsto (nhdsWithin z (extendedLimit seq f μ Y))
  rw [tendsto_nhdsWithin_iff, eventually_atTop] at hu₀
  obtain ⟨htu₀, N, hN⟩ := hu₀
  let u : ℕ → X := fun n ↦ u₀ (n + N)
  have hu : ∀ n : ℕ, u n ∈ extendedLimit seq f μ Y := fun n ↦ hN (n + N) (Nat.le_add_left N n)
  have htu : Tendsto u atTop (𝓝 z) := htu₀.comp (tendsto_add_atTop_nat N)
  choose β hβ_lim hβ_le hu_mem using fun n ↦ mem_extendedLimit_iff.mp (hu n)
  obtain ⟨φ, hφ_strict, hφ_mono⟩ := nonempty_tails_ordinal_min β
  by_cases hconst : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → β (φ k) = β (φ k₀)
  · obtain ⟨k₀, hk₀⟩ := hconst
    exact mem_extendedLimit_iff.mpr ⟨β (φ k₀), hβ_lim _, hβ_le _,
      (isClosed_properLimit seq f _ Y).mem_of_tendsto (htu.comp hφ_strict.tendsto_atTop)
        (eventually_atTop.mpr ⟨k₀, fun k hk ↦ (hk₀ k hk) ▸ hu_mem (φ k)⟩)⟩
  · push Not at hconst
    have hnext : ∀ k : ℕ, ∃ k' : ℕ, k < k' ∧ β (φ k) < β (φ k') := fun k ↦ by
      obtain ⟨k', hk', hne⟩ := hconst k
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd hlt (hφ_mono hk').not_gt
      · exact ⟨k', lt_of_le_of_ne hk' (fun h ↦ hne (congrArg (fun j ↦ β (φ j)) h.symm)), hgt⟩
    let ψ : ℕ → ℕ := Nat.rec 0 fun _ k ↦ (hnext k).choose
    have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ (hnext (ψ k)).choose_spec.1
    have hγ_strict : StrictMono (fun k ↦ β (φ (ψ k))) :=
      strictMono_nat_of_lt_succ fun k ↦ (hnext (ψ k)).choose_spec.2
    let γ : ℕ → Ordinal.{0} := fun k ↦ β (φ (ψ k))
    have hbdd : BddAbove (Set.range γ) := ⟨μ, by rintro _ ⟨k, rfl⟩; exact hβ_le _⟩
    let γSup := sSup (Set.range γ)
    have hγSup_le : γSup ≤ μ :=
      csSup_le (Set.range_nonempty γ) (by rintro _ ⟨k, rfl⟩; exact hβ_le _)
    have hγSup_lim : Order.IsSuccLimit γSup := by
      rw [Order.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
      refine ⟨not_isMin_iff.mpr ⟨0, (Ordinal.omega0_pos.trans_le
        (Ordinal.omega0_le_of_isSuccLimit (hβ_lim _))).trans_le (le_csSup hbdd ⟨0, rfl⟩)⟩,
        fun a ha ↦ ?_⟩
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (lt_csSup_iff hbdd (Set.range_nonempty γ)).mp ha
      exact (Order.succ_le_of_lt hk).trans_lt
        ((hγ_strict (Nat.lt_succ_self k)).trans_le (le_csSup hbdd ⟨k + 1, rfl⟩))
    refine mem_extendedLimit_iff.mpr ⟨γSup, hγSup_lim, hγSup_le, mem_properLimit_iff_nhds.mpr ?_⟩
    intro U hU hzU η hη
    obtain ⟨_, ⟨k₀, rfl⟩, hk₀⟩ := (lt_csSup_iff hbdd (Set.range_nonempty γ)).mp hη
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp
      (((htu.comp hφ_strict.tendsto_atTop).comp hψ_strict.tendsto_atTop).eventually
        (hU.mem_nhds hzU))
    let k := max k₀ k₁
    obtain ⟨δ, hηδ, hδγ, w, hw, hwU⟩ := (mem_properLimit_iff_nhds.mp (hu_mem (φ (ψ k)))) U hU
      (hk₁ k (le_max_right k₀ k₁)) η (hk₀.trans_le (hγ_strict.monotone (le_max_left k₀ k₁)))
    exact ⟨δ, hηδ, hδγ.trans_le (le_csSup hbdd ⟨k, rfl⟩), w, hw, hwU⟩

/-- Under continuity and finite convergence, `extendedLimit seq f μ Y` is forward-invariant under
`f`. -/
theorem image_extendedLimit_subset [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    (hf_cont : Continuous f) (hf_conv : IsFinitelyConvergent seq f)
    (μ : Ordinal.{0}) (Y : Set X) : f '' extendedLimit seq f μ Y ⊆ extendedLimit seq f μ Y := by
  rintro _ ⟨y, hy, rfl⟩; obtain ⟨β, hβ, hβμ, hyβ⟩ := mem_extendedLimit_iff.mp hy
  exact mem_extendedLimit_iff.mpr
    ⟨β, hβ, hβμ, image_properLimit_subset hf_cont hf_conv hβ Y ⟨y, hyβ, rfl⟩⟩

end TransfiniteLimitSets

section InwardSetsAndAttractors

variable {X : Type*}

/-- A subset `V : Set X` is *`μ`-inward* if `{f}^β(closure V) ⊆ interior V` for every
`1 ≤ β < μ`. -/
def IsLambdaInward [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (V : Set X) : Prop :=
  ∀ β : Ordinal.{0}, 1 ≤ β → β < μ → transfiniteImage seq f β (closure V) ⊆ interior V

lemma isLambdaInward_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (V : Set X) : IsLambdaInward seq f μ V =
      (∀ β : Ordinal.{0}, 1 ≤ β → β < μ → transfiniteImage seq f β (closure V) ⊆ interior V) := by
  rfl

@[simp] lemma isLambdaInward_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {V : Set X} : IsLambdaInward seq f μ V ↔
      ∀ β : Ordinal.{0}, 1 ≤ β → β < μ → transfiniteImage seq f β (closure V) ⊆ interior V := by rfl

/-- Antitonicity of `Dynamics.IsLambdaInward` in the ordinal cutoff. -/
lemma IsLambdaInward.mono [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ₁ μ₂ : Ordinal.{0}} {V : Set X} (hle : μ₁ ≤ μ₂) (h : IsLambdaInward seq f μ₂ V) :
    IsLambdaInward seq f μ₁ V := fun β h1 hβ ↦ h β h1 (hβ.trans_le hle)

/-- The whole space `Set.univ` is always `μ`-inward. -/
lemma isLambdaInward_univ [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X) (μ : Ordinal.{0}) :
    IsLambdaInward seq f μ Set.univ := fun _ _ _ ↦ by rw [interior_univ]; exact subset_univ _

/-- A subset `V : Set X` is *uniformly `μ`-inward* if it is `μ`-inward and there exists `δ > 0`
such that `ENNReal.ofReal δ < setInfEDist (transfiniteImage seq f β (closure V)) (frontier V)`
for all `1 ≤ β < μ`. Using `setInfEDist` handles `frontier V = ∅` faithfully as `⊤`. -/
def IsUniformlyLambdaInward [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (V : Set X) : Prop :=
  IsLambdaInward seq f μ V ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ β : Ordinal.{0}, 1 ≤ β → β < μ →
    ENNReal.ofReal δ < setInfEDist (transfiniteImage seq f β (closure V)) (frontier V)

lemma isUniformlyLambdaInward_def [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (V : Set X) : IsUniformlyLambdaInward seq f μ V =
      (IsLambdaInward seq f μ V ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ β : Ordinal.{0}, 1 ≤ β → β < μ →
        ENNReal.ofReal δ < setInfEDist (transfiniteImage seq f β (closure V)) (frontier V)) := by
  rfl

@[simp] lemma isUniformlyLambdaInward_iff [PseudoEMetricSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {V : Set X} : IsUniformlyLambdaInward seq f μ V ↔
      IsLambdaInward seq f μ V ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ β : Ordinal.{0}, 1 ≤ β → β < μ →
        ENNReal.ofReal δ < setInfEDist (transfiniteImage seq f β (closure V)) (frontier V) := by rfl

/-- Every uniformly `μ`-inward set is `μ`-inward. -/
lemma IsUniformlyLambdaInward.isLambdaInward [PseudoEMetricSpace X] {seq : ℕ → X → X}
    {f : X → X} {μ : Ordinal.{0}} {V : Set X} (h : IsUniformlyLambdaInward seq f μ V) :
    IsLambdaInward seq f μ V := h.1

/-- The whole space `Set.univ` is uniformly `μ`-inward. -/
lemma isUniformlyLambdaInward_univ [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) : IsUniformlyLambdaInward seq f μ Set.univ := by
  refine ⟨isLambdaInward_univ seq f μ, 1, zero_lt_one, fun β _ _ ↦ ?_⟩
  rw [frontier_univ, setInfEDist_empty_right]; exact ENNReal.ofReal_lt_top

/-- For a uniformly `μ`-inward set `V` at a limit ordinal `μ`, `pμ(V) ⊆ interior V`. -/
theorem IsUniformlyLambdaInward.properLimit_subset_interior [PseudoEMetricSpace X]
    {seq : ℕ → X → X} {f : X → X} {μ : Ordinal.{0}} {V : Set X}
    (hV : IsUniformlyLambdaInward seq f μ V) (hμ : Order.IsSuccLimit μ) :
    properLimit seq f μ V ⊆ interior V := by
  obtain ⟨hinw, δ, hδ, hdist⟩ := hV; intro y hy
  have h0μ : (0 : Ordinal.{0}) < μ :=
    Ordinal.omega0_pos.trans_le (Ordinal.omega0_le_of_isSuccLimit hμ)
  have hy_cl : y ∈ closure V := isClosed_closure.closure_subset_iff.mpr
    (iUnion₂_subset fun β ⟨h0β, hβμ⟩ ↦ (transfiniteImage_mono β subset_closure).trans
      ((hinw β (Order.one_le_iff_pos.mpr h0β) hβμ).trans (interior_subset.trans subset_closure)))
    ((mem_properLimit_iff.mp hy) 0 h0μ)
  by_contra hnot
  obtain ⟨β, h0β, hβμ, w, hw, hw_ball⟩ := (mem_properLimit_iff_nhds.mp hy)
    (Metric.eball y (ENNReal.ofReal δ)) Metric.isOpen_eball
    (Metric.mem_eball_self (ENNReal.ofReal_pos.mpr hδ)) 0 h0μ
  have hlt := (hdist β (Order.one_le_iff_pos.mpr h0β) hβμ).trans_le
    (setInfEDist_le_edist (transfiniteImage_mono β subset_closure hw) ⟨hy_cl, hnot⟩)
  exact (Metric.mem_eball.mp hw_ball).not_ge hlt.le

/-- For a uniformly `μ`-inward set `V`, `extendedLimit seq f μ V ⊆ interior V`. -/
theorem IsUniformlyLambdaInward.extendedLimit_subset_interior [PseudoEMetricSpace X]
    {seq : ℕ → X → X} {f : X → X} {μ : Ordinal.{0}} {V : Set X}
    (hV : IsUniformlyLambdaInward seq f μ V) : extendedLimit seq f μ V ⊆ interior V := by
  intro y hy; obtain ⟨β, hβ_lim, hβμ, hyβ⟩ := mem_extendedLimit_iff.mp hy
  exact IsUniformlyLambdaInward.properLimit_subset_interior
    ⟨hV.1.mono hβμ, let ⟨δ, hδ, hd⟩ := hV.2; ⟨δ, hδ, fun γ h1 hγ ↦ hd γ h1 (hγ.trans_le hβμ)⟩⟩
    hβ_lim hyβ

/-- A set `A : Set X` is a *proper `μ`-attractor* if `μ` is a limit ordinal and `A = pμ(V)` for
some `μ`-inward set `V` such that `A ≠ pβ(V)` for every limit ordinal `β < μ`. -/
def IsProperLambdaAttractor [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (A : Set X) : Prop :=
  Order.IsSuccLimit μ ∧ ∃ V : Set X, IsLambdaInward seq f μ V ∧ A = properLimit seq f μ V ∧
    ∀ β : Ordinal.{0}, Order.IsSuccLimit β → β < μ → A ≠ properLimit seq f β V

lemma isProperLambdaAttractor_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (A : Set X) : IsProperLambdaAttractor seq f μ A = (Order.IsSuccLimit μ ∧
      ∃ V : Set X, IsLambdaInward seq f μ V ∧ A = properLimit seq f μ V ∧
        ∀ β : Ordinal.{0}, Order.IsSuccLimit β → β < μ → A ≠ properLimit seq f β V) := by rfl

@[simp] lemma isProperLambdaAttractor_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {A : Set X} : IsProperLambdaAttractor seq f μ A ↔ Order.IsSuccLimit μ ∧
      ∃ V : Set X, IsLambdaInward seq f μ V ∧ A = properLimit seq f μ V ∧
        ∀ β : Ordinal.{0}, Order.IsSuccLimit β → β < μ → A ≠ properLimit seq f β V := by rfl

/-- Every proper `μ`-attractor has limit ordinal index `μ`. -/
lemma IsProperLambdaAttractor.isSuccLimit [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {A : Set X} (h : IsProperLambdaAttractor seq f μ A) :
    Order.IsSuccLimit μ := h.1

/-- Every proper `μ`-attractor is closed. -/
lemma IsProperLambdaAttractor.isClosed [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {A : Set X} (h : IsProperLambdaAttractor seq f μ A) : IsClosed A := by
  obtain ⟨_, _, _, rfl, _⟩ := h; exact isClosed_properLimit seq f μ _

/-- A set `A : Set X` is an *extended `μ`-attractor* if `μ` is a limit ordinal and `A = eμ(V)` for
some `μ`-inward set `V`. -/
def IsExtendedLambdaAttractor [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (A : Set X) : Prop :=
  Order.IsSuccLimit μ ∧ ∃ V : Set X, IsLambdaInward seq f μ V ∧ A = extendedLimit seq f μ V

lemma isExtendedLambdaAttractor_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (A : Set X) : IsExtendedLambdaAttractor seq f μ A =
      (Order.IsSuccLimit μ ∧ ∃ V : Set X, IsLambdaInward seq f μ V ∧
        A = extendedLimit seq f μ V) := by rfl

@[simp] lemma isExtendedLambdaAttractor_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {A : Set X} : IsExtendedLambdaAttractor seq f μ A ↔
      Order.IsSuccLimit μ ∧ ∃ V : Set X, IsLambdaInward seq f μ V ∧
        A = extendedLimit seq f μ V := by rfl

/-- Every extended `μ`-attractor has limit ordinal index `μ`. -/
lemma IsExtendedLambdaAttractor.isSuccLimit [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {A : Set X} (h : IsExtendedLambdaAttractor seq f μ A) :
    Order.IsSuccLimit μ := h.1

/-- Every point of `extendedLimit seq f μ V` for a `μ`-inward set `V` lies in some proper
`β`-attractor `properLimit seq f β V` with `β ≤ μ`. -/
theorem mem_extendedLimit_iff_exists_isProperLambdaAttractor [TopologicalSpace X]
    {seq : ℕ → X → X} {f : X → X} {μ : Ordinal.{0}} {V : Set X}
    (hV : IsLambdaInward seq f μ V) {y : X} : y ∈ extendedLimit seq f μ V ↔
      ∃ β : Ordinal.{0}, β ≤ μ ∧ IsProperLambdaAttractor seq f β (properLimit seq f β V) ∧
        y ∈ properLimit seq f β V := by
  classical
  constructor
  · intro hy
    obtain ⟨β₀, hβ₀_lim, hβ₀_le, hyβ₀⟩ := mem_extendedLimit_iff.mp hy
    let S : Set Ordinal.{0} :=
      {β : Ordinal.{0} | Order.IsSuccLimit β ∧ β ≤ μ ∧ y ∈ properLimit seq f β V}
    have hγ : sInf S ∈ S := csInf_mem ⟨β₀, hβ₀_lim, hβ₀_le, hyβ₀⟩
    refine ⟨sInf S, hγ.2.1, ⟨hγ.1, V, hV.mono hγ.2.1, rfl, fun η hη_lim hη_lt heq ↦ ?_⟩, hγ.2.2⟩
    exact hη_lt.not_ge
      (csInf_le (OrderBot.bddBelow S) ⟨hη_lim, hη_lt.le.trans hγ.2.1, heq ▸ hγ.2.2⟩)
  · rintro ⟨β, hβμ, hprop, hyβ⟩
    exact mem_extendedLimit_iff.mpr ⟨β, hprop.isSuccLimit, hβμ, hyβ⟩

/-- A *uniform proper `μ`-attractor* is a proper `μ`-attractor witnessed by a uniformly `μ`-inward
set. -/
def IsUniformProperLambdaAttractor [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (A : Set X) : Prop :=
  Order.IsSuccLimit μ ∧ ∃ V : Set X, IsUniformlyLambdaInward seq f μ V ∧
    A = properLimit seq f μ V ∧
    ∀ β : Ordinal.{0}, Order.IsSuccLimit β → β < μ → A ≠ properLimit seq f β V

lemma isUniformProperLambdaAttractor_def [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (A : Set X) : IsUniformProperLambdaAttractor seq f μ A =
      (Order.IsSuccLimit μ ∧ ∃ V : Set X, IsUniformlyLambdaInward seq f μ V ∧
        A = properLimit seq f μ V ∧
        ∀ β : Ordinal.{0}, Order.IsSuccLimit β → β < μ → A ≠ properLimit seq f β V) := by rfl

@[simp] lemma isUniformProperLambdaAttractor_iff [PseudoEMetricSpace X] {seq : ℕ → X → X}
    {f : X → X} {μ : Ordinal.{0}} {A : Set X} : IsUniformProperLambdaAttractor seq f μ A ↔
      Order.IsSuccLimit μ ∧ ∃ V : Set X, IsUniformlyLambdaInward seq f μ V ∧
        A = properLimit seq f μ V ∧
        ∀ β : Ordinal.{0}, Order.IsSuccLimit β → β < μ → A ≠ properLimit seq f β V := by rfl

/-- Every uniform proper `μ`-attractor is a proper `μ`-attractor. -/
lemma IsUniformProperLambdaAttractor.isProperLambdaAttractor [PseudoEMetricSpace X]
    {seq : ℕ → X → X} {f : X → X} {μ : Ordinal.{0}} {A : Set X}
    (h : IsUniformProperLambdaAttractor seq f μ A) : IsProperLambdaAttractor seq f μ A :=
  let ⟨hlim, V, hV, hA, hmin⟩ := h; ⟨hlim, V, hV.isLambdaInward, hA, hmin⟩

/-- A *uniform extended `μ`-attractor* is an extended `μ`-attractor witnessed by a uniformly
`μ`-inward set. -/
def IsUniformExtendedLambdaAttractor [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (A : Set X) : Prop :=
  Order.IsSuccLimit μ ∧ ∃ V : Set X, IsUniformlyLambdaInward seq f μ V ∧
    A = extendedLimit seq f μ V

lemma isUniformExtendedLambdaAttractor_def [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (A : Set X) : IsUniformExtendedLambdaAttractor seq f μ A =
      (Order.IsSuccLimit μ ∧ ∃ V : Set X, IsUniformlyLambdaInward seq f μ V ∧
        A = extendedLimit seq f μ V) := by rfl

@[simp] lemma isUniformExtendedLambdaAttractor_iff [PseudoEMetricSpace X] {seq : ℕ → X → X}
    {f : X → X} {μ : Ordinal.{0}} {A : Set X} : IsUniformExtendedLambdaAttractor seq f μ A ↔
      Order.IsSuccLimit μ ∧ ∃ V : Set X, IsUniformlyLambdaInward seq f μ V ∧
        A = extendedLimit seq f μ V := by rfl

/-- Every uniform extended `μ`-attractor is an extended `μ`-attractor. -/
lemma IsUniformExtendedLambdaAttractor.isExtendedLambdaAttractor [PseudoEMetricSpace X]
    {seq : ℕ → X → X} {f : X → X} {μ : Ordinal.{0}} {A : Set X}
    (h : IsUniformExtendedLambdaAttractor seq f μ A) : IsExtendedLambdaAttractor seq f μ A :=
  let ⟨hlim, V, hV, hA⟩ := h; ⟨hlim, V, hV.isLambdaInward, hA⟩

/-- The `μ`-basin of attraction `B(Y)` consisting of points whose `{f}^β`-trajectories converge to
`Y` as `β → μ`. -/
def attractorBasin [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (Y : Set X) : Set X :=
  {x : X | ∀ ε : ℝ, 0 < ε → ∃ η : Ordinal.{0}, η < μ ∧
    ∀ β : Ordinal.{0}, η < β → β < μ →
      ∃ y : X, transfiniteIterate seq f β x = some y ∧ Metric.infEDist y Y < ENNReal.ofReal ε}

lemma attractorBasin_def [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (Y : Set X) : attractorBasin seq f μ Y =
      {x : X | ∀ ε : ℝ, 0 < ε → ∃ η : Ordinal.{0}, η < μ ∧
        ∀ β : Ordinal.{0}, η < β → β < μ → ∃ y : X, transfiniteIterate seq f β x = some y ∧
          Metric.infEDist y Y < ENNReal.ofReal ε} := by rfl

@[simp] lemma mem_attractorBasin_iff [PseudoEMetricSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {Y : Set X} {x : X} : x ∈ attractorBasin seq f μ Y ↔
      ∀ ε : ℝ, 0 < ε → ∃ η : Ordinal.{0}, η < μ ∧ ∀ β : Ordinal.{0}, η < β → β < μ →
        ∃ y : X, transfiniteIterate seq f β x = some y ∧
          Metric.infEDist y Y < ENNReal.ofReal ε := by rfl

/-- At a limit ordinal `μ`, the `μ`-basin of the empty set is empty. -/
lemma attractorBasin_empty [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    {μ : Ordinal.{0}} (hμ : Order.IsSuccLimit μ) : attractorBasin seq f μ ∅ = ∅ := by
  ext x
  simp only [mem_attractorBasin_iff, Metric.infEDist_empty, not_top_lt, and_false,
    exists_false, imp_false, mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨η, hη, hβ⟩ := h 1 zero_lt_one
  exact hβ (η + 1) (lt_add_one η) (by simpa only [Order.succ_eq_add_one] using hμ.succ_lt hη)

/-- The extended `μ`-basin associated with a set `V`. -/
def extendedBasin [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (V : Set X) : Set X :=
  ⋃ (β : Ordinal.{0}) (_ : Order.IsSuccLimit β ∧ β ≤ μ),
    attractorBasin seq f β (properLimit seq f β V)

lemma extendedBasin_def [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (V : Set X) : extendedBasin seq f μ V =
      ⋃ (β : Ordinal.{0}) (_ : Order.IsSuccLimit β ∧ β ≤ μ),
        attractorBasin seq f β (properLimit seq f β V) := by rfl

@[simp] lemma mem_extendedBasin_iff [PseudoEMetricSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {V : Set X} {x : X} : x ∈ extendedBasin seq f μ V ↔
      ∃ β : Ordinal.{0}, Order.IsSuccLimit β ∧ β ≤ μ ∧
        x ∈ attractorBasin seq f β (properLimit seq f β V) := by
  simp only [extendedBasin, mem_iUnion, exists_prop, and_assoc]

/-- At a limit ordinal `μ`, the proper `μ`-basin of `properLimit seq f μ V` lies in the extended
`μ`-basin of `V`. -/
lemma attractorBasin_properLimit_subset_extendedBasin [PseudoEMetricSpace X]
    (seq : ℕ → X → X) (f : X → X) {μ : Ordinal.{0}} (hμ : Order.IsSuccLimit μ) (V : Set X) :
    attractorBasin seq f μ (properLimit seq f μ V) ⊆ extendedBasin seq f μ V :=
  fun _ hx ↦ mem_extendedBasin_iff.mpr ⟨μ, hμ, le_rfl, hx⟩

/-- A subset `S : Set X` is *`μ`-attracting* if there exists `δ > 0` such that every
`x ∈ transfiniteDomain seq f μ` with `Metric.infEDist x S < ENNReal.ofReal δ` belongs to
`attractorBasin seq f μ S`. -/
def IsLambdaAttracting [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (S : Set X) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, Metric.infEDist x S < ENNReal.ofReal δ →
    x ∈ transfiniteDomain seq f μ → x ∈ attractorBasin seq f μ S

lemma isLambdaAttracting_def [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (S : Set X) : IsLambdaAttracting seq f μ S =
      (∃ δ : ℝ, 0 < δ ∧ ∀ x : X, Metric.infEDist x S < ENNReal.ofReal δ →
        x ∈ transfiniteDomain seq f μ → x ∈ attractorBasin seq f μ S) := by rfl

@[simp] lemma isLambdaAttracting_iff [PseudoEMetricSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {S : Set X} : IsLambdaAttracting seq f μ S ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, Metric.infEDist x S < ENNReal.ofReal δ →
        x ∈ transfiniteDomain seq f μ → x ∈ attractorBasin seq f μ S := by rfl

/-- On a compact pseudo-emetric space, every uniform proper `μ`-attractor is `μ`-attracting. -/
theorem IsUniformProperLambdaAttractor.isLambdaAttracting [PseudoEMetricSpace X]
    [CompactSpace X] {seq : ℕ → X → X} {f : X → X} {μ : Ordinal.{0}} {P : Set X}
    (hP : IsUniformProperLambdaAttractor seq f μ P) : IsLambdaAttracting seq f μ P := by
  rcases hP with ⟨hlim, V, hV, rfl, _⟩
  let P := properLimit seq f μ V
  obtain ⟨δ, hδ, hthick⟩ := (isClosed_properLimit seq f μ V).isCompact.exists_thickening_subset_open
    isOpen_interior (hV.properLimit_subset_interior hlim)
  refine ⟨δ, hδ, fun x hx hdom ↦ mem_attractorBasin_iff.mpr fun ε hε ↦ ?_⟩
  have hxV : x ∈ V := interior_subset (hthick (Metric.mem_thickening_iff_infEDist_lt.mpr hx))
  by_contra! hnot
  let K : Set X := {z : X | ENNReal.ofReal ε ≤ Metric.infEDist z P}
  let G : {η : Ordinal.{0} // η < μ} → Set X := fun η ↦
    closure (⋃ (β : Ordinal.{0}) (_ : η.1 < β ∧ β < μ),
      {z : X | transfiniteIterate seq f β x = some z ∧ z ∈ K})
  have hG_ne : ∀ η : {η : Ordinal.{0} // η < μ}, (G η).Nonempty := by
    rintro ⟨η, hη⟩
    obtain ⟨β, hηβ, hβμ, hbad⟩ := hnot η hη
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((mem_transfiniteDomain_iff.mp hdom) β hβμ)
    exact ⟨y, subset_closure (mem_iUnion₂.mpr ⟨β, ⟨hηβ, hβμ⟩, hy, hbad y hy⟩)⟩
  have hG_dir : Directed (· ⊇ ·) G := by
    rintro ⟨η₁, hη₁⟩ ⟨η₂, hη₂⟩
    refine ⟨⟨max η₁ η₂, max_lt hη₁ hη₂⟩, ?_, ?_⟩
    · exact closure_mono (iUnion₂_subset fun β ⟨hβ, hβμ⟩ ↦
        subset_iUnion₂_of_subset β ⟨(le_max_left η₁ η₂).trans_lt hβ, hβμ⟩ Subset.rfl)
    · exact closure_mono (iUnion₂_subset fun β ⟨hβ, hβμ⟩ ↦
        subset_iUnion₂_of_subset β ⟨(le_max_right η₁ η₂).trans_lt hβ, hβμ⟩ Subset.rfl)
  have : Nonempty {η : Ordinal.{0} // η < μ} :=
    ⟨⟨0, Ordinal.omega0_pos.trans_le (Ordinal.omega0_le_of_isSuccLimit hlim)⟩⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed G hG_dir hG_ne
    (fun _ ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
  have hz_K : z ∈ K := (isClosed_le_infEDist P (ENNReal.ofReal ε)).closure_subset_iff.mpr
    (iUnion₂_subset fun _ _ _ h ↦ by rw [Set.mem_ofPred_eq] at h; exact h.2)
    (mem_iInter.mp hz ⟨0, Ordinal.omega0_pos.trans_le (Ordinal.omega0_le_of_isSuccLimit hlim)⟩)
  have hz_P : z ∈ P := mem_properLimit_iff.mpr fun η hη ↦ closure_mono
    (iUnion₂_subset fun β ⟨hηβ, hβμ⟩ w hw ↦ by
      rw [Set.mem_ofPred_eq] at hw
      exact mem_iUnion₂.mpr ⟨β, ⟨hηβ, hβμ⟩, mem_transfiniteImage_iff.mpr ⟨x, hxV, hw.1⟩⟩)
    (mem_iInter.mp hz ⟨η, hη⟩)
  exact (ENNReal.ofReal_pos.mpr hε).not_ge ((Metric.infEDist_zero_of_mem hz_P) ▸ hz_K)

end InwardSetsAndAttractors

section EquicontinuityAndSensitivity

variable {X : Type*}

/-- A transfinite system `(seq, f)` is *`μ`-equicontinuous at `x`* if for every `ε > 0` there
exists `δ > 0` such that `edist x y < ENNReal.ofReal δ` implies
`edist ({f}^β x) ({f}^β y) < ENNReal.ofReal ε` whenever `1 ≤ β < μ` and both iterates exist. -/
def IsLambdaEquicontinuousAt [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (x : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ y : X, edist x y < ENNReal.ofReal δ → ∀ β : Ordinal.{0}, 1 ≤ β → β < μ →
      ∀ fx fy : X, transfiniteIterate seq f β x = some fx →
        transfiniteIterate seq f β y = some fy → edist fx fy < ENNReal.ofReal ε

lemma isLambdaEquicontinuousAt_def [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (x : X) : IsLambdaEquicontinuousAt seq f μ x =
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y : X, edist x y < ENNReal.ofReal δ →
        ∀ β : Ordinal.{0}, 1 ≤ β → β < μ → ∀ fx fy : X, transfiniteIterate seq f β x = some fx →
          transfiniteIterate seq f β y = some fy → edist fx fy < ENNReal.ofReal ε) := by rfl

@[simp] lemma isLambdaEquicontinuousAt_iff [PseudoEMetricSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {x : X} : IsLambdaEquicontinuousAt seq f μ x ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y : X, edist x y < ENNReal.ofReal δ →
        ∀ β : Ordinal.{0}, 1 ≤ β → β < μ → ∀ fx fy : X, transfiniteIterate seq f β x = some fx →
          transfiniteIterate seq f β y = some fy → edist fx fy < ENNReal.ofReal ε := by rfl

/-- The set `E_μ` of `μ`-equicontinuous points of `(seq, f)`. -/
def transfiniteEquicontinuousSet [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) : Set X := {x : X | IsLambdaEquicontinuousAt seq f μ x}

lemma transfiniteEquicontinuousSet_def [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) :
    transfiniteEquicontinuousSet seq f μ = {x : X | IsLambdaEquicontinuousAt seq f μ x} := by rfl

@[simp] lemma mem_transfiniteEquicontinuousSet_iff [PseudoEMetricSpace X] {seq : ℕ → X → X}
    {f : X → X} {μ : Ordinal.{0}} {x : X} :
    x ∈ transfiniteEquicontinuousSet seq f μ ↔ IsLambdaEquicontinuousAt seq f μ x := by rfl

/-- Pairwise sensitivity (`sensitive*`) for a discrete-time dynamical system `f : X → X`. -/
def IsSensitiveStar [PseudoMetricSpace X] (f : X → X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
    ∃ y₁ y₂ : X, dist x y₁ < δ ∧ dist x y₂ < δ ∧ ∃ n : ℕ, ε ≤ dist (f^[n] y₁) (f^[n] y₂)

lemma isSensitiveStar_def [PseudoMetricSpace X] (f : X → X) : IsSensitiveStar f =
    (∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
      ∃ y₁ y₂ : X, dist x y₁ < δ ∧ dist x y₂ < δ ∧ ∃ n : ℕ, ε ≤ dist (f^[n] y₁) (f^[n] y₂)) := by
  rfl

@[simp] lemma isSensitiveStar_iff [PseudoMetricSpace X] {f : X → X} : IsSensitiveStar f ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
      ∃ y₁ y₂ : X, dist x y₁ < δ ∧ dist x y₂ < δ ∧ ∃ n : ℕ, ε ≤ dist (f^[n] y₁) (f^[n] y₂) := by rfl

/-- Equivalence between `Dynamics.IsSensitiveStar` and single-point separation sensitivity
from the center point `x`. -/
theorem isSensitiveStar_iff_exists_dist_ge [PseudoMetricSpace X] {f : X → X} :
    IsSensitiveStar f ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
      ∃ y : X, dist x y < δ ∧ ∃ n : ℕ, ε ≤ dist (f^[n] x) (f^[n] y) := by
  constructor
  · rintro ⟨ε, hε, h⟩; refine ⟨ε / 2, half_pos hε, fun x δ hδ ↦ ?_⟩
    obtain ⟨y₁, y₂, h1, h2, n, hsep⟩ := h x δ hδ
    by_cases hle : ε / 2 ≤ dist (f^[n] x) (f^[n] y₁)
    · exact ⟨y₁, h1, n, hle⟩
    · refine ⟨y₂, h2, n, ?_⟩
      have htri := dist_triangle (f^[n] y₁) (f^[n] x) (f^[n] y₂)
      rw [dist_comm (f^[n] y₁) (f^[n] x)] at htri
      linarith [not_le.mp hle]
  · rintro ⟨ε, hε, h⟩; refine ⟨ε, hε, fun x δ hδ ↦ ?_⟩
    obtain ⟨y, hy, n, hsep⟩ := h x δ hδ; exact ⟨x, y, by simpa using hδ, hy, n, hsep⟩

/-- A transfinite system `(seq, f)` is *`μ`-sensitive* if `μ ≤ systemDegree seq f` and there
exists `ε > 0` such that every ball `B_δ(x)` contains a pair `y₁, y₂` whose `β`-iterates
(`1 ≤ β < μ`) are defined and separated by at least `ENNReal.ofReal ε`. -/
def IsLambdaSensitive [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) : Prop :=
  μ ≤ systemDegree seq f ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
    ∃ β : Ordinal.{0}, 1 ≤ β ∧ β < μ ∧ ∃ y₁ y₂ : X,
      edist x y₁ < ENNReal.ofReal δ ∧ edist x y₂ < ENNReal.ofReal δ ∧
      ∃ fy₁ fy₂ : X, transfiniteIterate seq f β y₁ = some fy₁ ∧
        transfiniteIterate seq f β y₂ = some fy₂ ∧ ENNReal.ofReal ε ≤ edist fy₁ fy₂

lemma isLambdaSensitive_def [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) : IsLambdaSensitive seq f μ =
      (μ ≤ systemDegree seq f ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
        ∃ β : Ordinal.{0}, 1 ≤ β ∧ β < μ ∧ ∃ y₁ y₂ : X,
          edist x y₁ < ENNReal.ofReal δ ∧ edist x y₂ < ENNReal.ofReal δ ∧
          ∃ fy₁ fy₂ : X, transfiniteIterate seq f β y₁ = some fy₁ ∧
            transfiniteIterate seq f β y₂ = some fy₂ ∧ ENNReal.ofReal ε ≤ edist fy₁ fy₂) := by rfl

@[simp] lemma isLambdaSensitive_iff [PseudoEMetricSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} : IsLambdaSensitive seq f μ ↔
      μ ≤ systemDegree seq f ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
        ∃ β : Ordinal.{0}, 1 ≤ β ∧ β < μ ∧ ∃ y₁ y₂ : X,
          edist x y₁ < ENNReal.ofReal δ ∧ edist x y₂ < ENNReal.ofReal δ ∧
          ∃ fy₁ fy₂ : X, transfiniteIterate seq f β y₁ = some fy₁ ∧
            transfiniteIterate seq f β y₂ = some fy₂ ∧ ENNReal.ofReal ε ≤ edist fy₁ fy₂ := by rfl

/-- On any nonempty pseudo-metric space under finite convergence, `ω`-sensitivity coincides with
`Dynamics.IsSensitiveStar`. -/
theorem isLambdaSensitive_omega0_iff_isSensitiveStar [PseudoMetricSpace X] [Nonempty X]
    {seq : ℕ → X → X} {f : X → X} (hf : IsFinitelyConvergent seq f) :
    IsLambdaSensitive seq f ω ↔ IsSensitiveStar f := by
  constructor
  · rintro ⟨_, ε, hε, h⟩; refine ⟨ε, hε, fun x δ hδ ↦ ?_⟩
    obtain ⟨β, _, hβω, y₁, y₂, h1, h2, fy₁, fy₂, hy₁, hy₂, hsep⟩ := h x δ hδ
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβω
    rw [transfiniteIterate_natCast hf n] at hy₁ hy₂
    obtain rfl := Option.some.inj hy₁.symm; obtain rfl := Option.some.inj hy₂.symm
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ] at h1 h2
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hsep
    exact ⟨y₁, y₂, h1, h2, n, hsep⟩
  · rintro ⟨ε, hε, h⟩; refine ⟨omega0_le_systemDegree hf, ε, hε, fun x δ hδ ↦ ?_⟩
    obtain ⟨y₁, y₂, h1, h2, n, hsep⟩ := h x (min δ (ε / 3)) (lt_min hδ (by linarith))
    have hn : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp only [Function.iterate_zero, id_eq] at hsep
        have h1' : dist x y₁ < ε / 3 := h1.trans_le (min_le_right _ _)
        have h2' : dist x y₂ < ε / 3 := h2.trans_le (min_le_right _ _)
        have htri := dist_triangle y₁ x y₂
        rw [dist_comm y₁ x] at htri
        exact absurd hsep (not_le_of_gt (by linarith))
      · exact hpos
    refine ⟨n, by exact_mod_cast hn, Ordinal.natCast_lt_omega0 n, y₁, y₂, ?_, ?_,
      f^[n] y₁, f^[n] y₂, transfiniteIterate_natCast hf n y₁,
      transfiniteIterate_natCast hf n y₂, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hsep⟩
    · rw [edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (h1.trans_le (min_le_left _ _))
    · rw [edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (h2.trans_le (min_le_left _ _))

/-- A system cannot be `μ`-sensitive if some point in `transfiniteDomain seq f μ` is
`μ`-equicontinuous. -/
theorem not_isLambdaSensitive_of_isLambdaEquicontinuousAt [PseudoEMetricSpace X]
    {seq : ℕ → X → X} {f : X → X} {μ : Ordinal.{0}} {x : X}
    (hx : x ∈ transfiniteDomain seq f μ) (heq : IsLambdaEquicontinuousAt seq f μ x) :
    ¬ IsLambdaSensitive seq f μ := by
  rintro ⟨_, ε, hε, hsens⟩
  obtain ⟨δ, hδ, hclose⟩ := heq (ε / 3) (by positivity)
  obtain ⟨β, h1β, hβμ, y₁, y₂, h1, h2, fy₁, fy₂, hy₁, hy₂, hsep⟩ := hsens x δ hδ
  obtain ⟨fx, hfx⟩ := Option.isSome_iff_exists.mp ((mem_transfiniteDomain_iff.mp hx) β hβμ)
  have htri : edist fy₁ fy₂ ≤ edist fx fy₁ + edist fx fy₂ := by
    rw [edist_comm fx fy₁]; exact edist_triangle fy₁ fx fy₂
  have hlt : edist fy₁ fy₂ < ENNReal.ofReal ε := by
    refine htri.trans_lt ((ENNReal.add_lt_add (hclose y₁ h1 β h1β hβμ fx fy₁ hfx hy₁)
      (hclose y₂ h2 β h1β hβμ fx fy₂ hfx hy₂)).trans_le ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact hlt.not_ge hsep

end EquicontinuityAndSensitivity

end Dynamics
