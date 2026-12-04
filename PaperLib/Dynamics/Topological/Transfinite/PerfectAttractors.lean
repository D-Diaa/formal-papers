module

public import PaperLib.Dynamics.Topological.Transfinite.Attractors
public import Mathlib.SetTheory.Ordinal.Principal

import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Sequences

/-!
# Minimal, Partial, Complete, and Perfect Transfinite Attractors

This module develops minimal proper $\mu$-attractors (`Dynamics.IsMinimalProperAttractor`),
partial attractors (`Dynamics.partialAttractor`), completely $\mu$-inward sets and complete
$\mu$-attractors (`Dynamics.IsCompletelyLambdaInward`, `Dynamics.IsCompleteLambdaAttractor`),
algebraically closed ordinals and attractors (`Dynamics.IsAlgebraicallyClosedOrdinal`,
`Dynamics.IsAlgebraicallyClosedAttractor`), almost perfect and perfect attractors
(`Dynamics.IsAlmostPerfectAttractor`, `Dynamics.IsPerfectAttractor`), $\mu$-reachability
(`Dynamics.IsLambdaReachable`), $\mu$-stability (`Dynamics.IsLambdaStable`), and concrete
witnesses on $[0, 1]$.

## Main declarations

- `Dynamics.IsMinimalProperAttractor`, `Dynamics.partialAttractor`: minimal proper attractors and
  partial attractors.
- `Dynamics.IsCompletelyLambdaInward`, `Dynamics.IsCompleteLambdaAttractor`: completely inward sets
  and complete transfinite attractors.
- `Dynamics.IsAlgebraicallyClosedOrdinal`, `Dynamics.IsAlgebraicallyClosedAttractor`,
  `Dynamics.IsAlmostPerfectAttractor`, `Dynamics.IsPerfectAttractor`: algebraically closed, almost
  perfect, and perfect transfinite attractors.
- `Dynamics.IsLambdaReachable`, `Dynamics.IsLambdaStable`: reachability criterion for
  perfectness and $\omega$-stability of uniform extended and complete $\omega$-attractors.
- `Dynamics.exists_complete_perfect_omega0_attractor_Icc`,
  `Dynamics.exists_uniformProper_omega0_attractor_nontrivial_Icc`,
  `Dynamics.exists_isSensitiveStar_and_isLambdaSensitive_Icc`: concrete interval witnesses.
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
  obtain ⟨x, hx, hxz⟩ := mem_transfiniteImage_iff.mp hxz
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

private lemma isClosed_le_infEDist [PseudoEMetricSpace X] (S : Set X) (r : ℝ≥0∞) :
    IsClosed {z : X | r ≤ Metric.infEDist z S} := by
  rw [← isOpen_compl_iff]
  have hcomp : {z : X | r ≤ Metric.infEDist z S}ᶜ = ⋃ p ∈ S, Metric.eball p r := by
    ext z; simp [Metric.infEDist_lt_iff, Metric.mem_eball]
  rw [hcomp]
  exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_eball

end Helpers

section MinimalPartialCompleteAndPerfectAttractors

variable {X : Type*}

/-- A nonempty proper `μ`-attractor `P` is *minimal* if none of its nonempty proper subsets is a
proper `μ`-attractor. -/
def IsMinimalProperAttractor [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (P : Set X) : Prop :=
  IsProperLambdaAttractor seq f μ P ∧ P.Nonempty ∧
    ∀ Y : Set X, Y.Nonempty → Y ⊂ P → ¬ IsProperLambdaAttractor seq f μ Y

lemma isMinimalProperAttractor_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (P : Set X) : IsMinimalProperAttractor seq f μ P =
      (IsProperLambdaAttractor seq f μ P ∧ P.Nonempty ∧
        ∀ Y : Set X, Y.Nonempty → Y ⊂ P → ¬ IsProperLambdaAttractor seq f μ Y) := by rfl

@[simp] lemma isMinimalProperAttractor_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {P : Set X} : IsMinimalProperAttractor seq f μ P ↔
      IsProperLambdaAttractor seq f μ P ∧ P.Nonempty ∧
        ∀ Y : Set X, Y.Nonempty → Y ⊂ P → ¬ IsProperLambdaAttractor seq f μ Y := by rfl

/-- Every minimal proper `μ`-attractor is a proper `μ`-attractor. -/
lemma IsMinimalProperAttractor.isProperLambdaAttractor [TopologicalSpace X] {seq : ℕ → X → X}
    {f : X → X} {μ : Ordinal.{0}} {P : Set X} (h : IsMinimalProperAttractor seq f μ P) :
    IsProperLambdaAttractor seq f μ P := h.1

/-- Characterization of minimality via equality for nonempty proper `μ`-attractor subsets. -/
theorem isMinimalProperAttractor_iff_forall_eq [TopologicalSpace X] {seq : ℕ → X → X}
    {f : X → X} {μ : Ordinal.{0}} {P : Set X} : IsMinimalProperAttractor seq f μ P ↔
      IsProperLambdaAttractor seq f μ P ∧ P.Nonempty ∧
        ∀ Y : Set X, Y.Nonempty → Y ⊆ P → IsProperLambdaAttractor seq f μ Y → Y = P := by
  simp only [isMinimalProperAttractor_iff, ssubset_iff_subset_ne, and_imp]
  exact ⟨fun ⟨hp, hne, h⟩ ↦
      ⟨hp, hne, fun Y hY hsub hYa ↦ by_contra fun hne' ↦ h Y hY hsub hne' hYa⟩,
    fun ⟨hp, hne, h⟩ ↦ ⟨hp, hne, fun Y hY hsub hne' hYa ↦ hne' (h Y hY hsub hYa)⟩⟩

/-- The *partial attractor* of `V` generated by `β`:
`⋂_{n : ℕ} closure (⋃_{k > n} {f}^{β * k}(V))`. -/
def partialAttractor [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (β : Ordinal.{0}) (V : Set X) : Set X :=
  ⋂ n : ℕ, closure (⋃ (k : ℕ) (_ : n < k), transfiniteImage seq f (β * k) V)

lemma partialAttractor_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (β : Ordinal.{0}) (V : Set X) : partialAttractor seq f β V =
      ⋂ n : ℕ, closure (⋃ (k : ℕ) (_ : n < k), transfiniteImage seq f (β * k) V) := by rfl

@[simp] lemma mem_partialAttractor_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {β : Ordinal.{0}} {V : Set X} {y : X} : y ∈ partialAttractor seq f β V ↔
      ∀ n : ℕ, y ∈ closure (⋃ (k : ℕ) (_ : n < k), transfiniteImage seq f (β * k) V) := by
  simp [partialAttractor]

/-- Every `Dynamics.partialAttractor` is closed. -/
theorem isClosed_partialAttractor [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (β : Ordinal.{0}) (V : Set X) : IsClosed (partialAttractor seq f β V) :=
  isClosed_iInter fun _ ↦ isClosed_closure

/-- For `1 ≤ β`, the partial attractor of `V` is contained in `properLimit seq f (β * ω) V`. -/
theorem partialAttractor_subset_properLimit [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    {β : Ordinal.{0}} (hβ : 1 ≤ β) (V : Set X) :
    partialAttractor seq f β V ⊆ properLimit seq f (β * ω) V := by
  intro y hy; rw [mem_properLimit_iff]; intro η hη
  obtain ⟨α, hαω, hηα⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0).mp hη
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hαω
  refine closure_mono (iUnion₂_subset fun k hnk ↦ ?_) ((mem_partialAttractor_iff.mp hy) n)
  have hn := (Ordinal.isNormal_mul_right (zero_lt_one.trans_le hβ)).strictMono
  exact subset_iUnion₂_of_subset (β * (k : Ordinal.{0}))
    ⟨hηα.trans (hn (Nat.cast_lt.mpr hnk)), hn (Ordinal.natCast_lt_omega0 k)⟩ Subset.rfl

/-- When `V` is closed, `(β * ω)`-closed, and `(β * ω)`-inward with `1 ≤ β`, the partial attractor
equals the countable intersection `⋂_{1 ≤ k} {f}^{β * k}(V)`. -/
theorem partialAttractor_eq_iInter [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) {β : Ordinal.{0}} (hβ : 1 ≤ β) {V : Set X}
    (hV_cl : IsClosed V) (hV_tcl : IsTransfiniteClosedSet seq f (β * ω) V)
    (hV_inw : IsLambdaInward seq f (β * ω) V) :
    partialAttractor seq f β V = ⋂ (k : ℕ) (_ : 1 ≤ k), transfiniteImage seq f (β * k) V := by
  have hnest : ∀ h k : ℕ, 1 ≤ h → h ≤ k →
      transfiniteImage seq f (β * k) V ⊆ transfiniteImage seq f (β * h) V := by
    intro h k _ hhk; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hhk
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [zero_add]
    · rw [Nat.cast_add, mul_add, transfiniteImage_add hf]
      have h1 : 1 ≤ β * (j : Ordinal.{0}) :=
        hβ.trans (le_mul_of_one_le_right' (by exact_mod_cast hj))
      have hlt : β * (j : Ordinal.{0}) < β * ω :=
        (Ordinal.isNormal_mul_right (zero_lt_one.trans_le hβ)).strictMono
          (Ordinal.natCast_lt_omega0 j)
      exact transfiniteImage_mono (β * h) ((transfiniteImage_mono _ subset_closure).trans
        ((isLambdaInward_iff.mp hV_inw _ h1 hlt).trans interior_subset))
  have himg_cl : ∀ k : ℕ, 1 ≤ k → IsClosed (transfiniteImage seq f (β * k) V) := fun k _ ↦ by
    have hlt : β * (k : Ordinal.{0}) < β * ω :=
      (Ordinal.isNormal_mul_right (zero_lt_one.trans_le hβ)).strictMono
        (Ordinal.natCast_lt_omega0 k)
    have h := (isTransfiniteClosedSet_iff.mp hV_tcl) (β * k) hlt
    rwa [hV_cl.closure_eq] at h
  ext y; simp only [mem_partialAttractor_iff, mem_iInter]; constructor
  · intro hy k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
    exact (himg_cl (m + 1) (Nat.succ_pos m)).closure_subset_iff.mpr
      (iUnion₂_subset fun j hmj ↦ hnest (m + 1) j (Nat.succ_pos m) hmj) (hy m)
  · intro hy n
    exact subset_closure (mem_iUnion₂.mpr ⟨n + 1, Nat.lt_succ_self n, hy (n + 1) (Nat.succ_pos n)⟩)

/-- A subset `V : Set X` is *completely `μ`-inward* if `{f}^1(closure V) ⊆ interior V` and
`{f}^β(closure V) ⊆ {f}^η(closure V)` whenever `1 ≤ η < β < μ`. -/
def IsCompletelyLambdaInward [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (V : Set X) : Prop :=
  transfiniteImage seq f 1 (closure V) ⊆ interior V ∧
    ∀ β : Ordinal.{0}, 1 ≤ β → β < μ → ∀ η : Ordinal.{0}, 1 ≤ η → η < β →
      transfiniteImage seq f β (closure V) ⊆ transfiniteImage seq f η (closure V)

lemma isCompletelyLambdaInward_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (V : Set X) : IsCompletelyLambdaInward seq f μ V =
      (transfiniteImage seq f 1 (closure V) ⊆ interior V ∧
        ∀ β : Ordinal.{0}, 1 ≤ β → β < μ → ∀ η : Ordinal.{0}, 1 ≤ η → η < β →
          transfiniteImage seq f β (closure V) ⊆ transfiniteImage seq f η (closure V)) := by rfl

@[simp] lemma isCompletelyLambdaInward_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {V : Set X} : IsCompletelyLambdaInward seq f μ V ↔
      transfiniteImage seq f 1 (closure V) ⊆ interior V ∧
        ∀ β : Ordinal.{0}, 1 ≤ β → β < μ → ∀ η : Ordinal.{0}, 1 ≤ η → η < β →
          transfiniteImage seq f β (closure V) ⊆ transfiniteImage seq f η (closure V) := by rfl

/-- Every completely `μ`-inward set is `μ`-inward. -/
lemma IsCompletelyLambdaInward.isLambdaInward [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {V : Set X} (h : IsCompletelyLambdaInward seq f μ V) :
    IsLambdaInward seq f μ V := by
  rw [isLambdaInward_iff]
  intro β h1 hβ
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · exact h.1
  · exact (h.2 β h1 hβ 1 le_rfl hlt).trans h.1

/-- Non-strict nesting `{f}^β(closure V) ⊆ {f}^η(closure V)` for `1 ≤ η ≤ β < μ`. -/
lemma IsCompletelyLambdaInward.subset_of_le [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {V : Set X} (h : IsCompletelyLambdaInward seq f μ V)
    {η β : Ordinal.{0}} (h1 : 1 ≤ η) (hηβ : η ≤ β) (hβμ : β < μ) :
    transfiniteImage seq f β (closure V) ⊆ transfiniteImage seq f η (closure V) := by
  rcases eq_or_lt_of_le hηβ with rfl | hlt
  · exact Subset.rfl
  · exact h.2 β (h1.trans hηβ) hβμ η h1 hlt

/-- At level `ω`, every `ω`-inward set under finite convergence is completely `ω`-inward. -/
theorem isCompletelyLambdaInward_omega0_of_isLambdaInward [TopologicalSpace X] {seq : ℕ → X → X}
    {f : X → X} (hf : IsFinitelyConvergent seq f) {V : Set X}
    (hV : IsLambdaInward seq f ω V) : IsCompletelyLambdaInward seq f ω V := by
  rw [isLambdaInward_iff] at hV
  refine ⟨hV 1 le_rfl Ordinal.one_lt_omega0, fun β h1 hβ η h1η hηβ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp (hηβ.trans hβ)
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
  have hmn : m < n := Nat.cast_lt.mp hηβ
  have hadd : (n : Ordinal.{0}) = ((n - m : ℕ) : Ordinal.{0}) + m := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hmn.le]
  rw [hadd, transfiniteImage_add hf]
  exact transfiniteImage_mono m ((hV ((n - m : ℕ) : Ordinal.{0})
    (by exact_mod_cast Nat.sub_pos_of_lt hmn) (Ordinal.natCast_lt_omega0 (n - m))).trans
      (interior_subset.trans subset_closure))

/-- On a compact pseudo-emetric space, a `μ`-closed completely `μ`-inward set (`1 < μ`) is
uniformly `μ`-inward. -/
theorem IsCompletelyLambdaInward.isUniformlyLambdaInward [PseudoEMetricSpace X] [CompactSpace X]
    {seq : ℕ → X → X} {f : X → X} {μ : Ordinal.{0}} {V : Set X} (hμ : 1 < μ)
    (hcl : IsTransfiniteClosedSet seq f μ V) (hcomp : IsCompletelyLambdaInward seq f μ V) :
    IsUniformlyLambdaInward seq f μ V := by
  rw [isUniformlyLambdaInward_iff]
  refine ⟨hcomp.isLambdaInward, ?_⟩
  let K := transfiniteImage seq f 1 (closure V)
  obtain ⟨δ, hδ, hthick⟩ := ((isTransfiniteClosedSet_iff.mp hcl) 1 hμ).isCompact
    |>.exists_thickening_subset_open isClosed_frontier.isOpen_compl
    (fun _ hx hfr ↦ disjoint_interior_frontier.le_bot ⟨hcomp.1 hx, hfr⟩)
  refine ⟨δ / 2, half_pos hδ, fun β h1 hβ ↦ ?_⟩
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (half_lt_self hδ)) ?_
  refine (le_setInfEDist_iff.mpr fun x hx y hy ↦ ?_).trans
    (setInfEDist_mono_left (hcomp.subset_of_le le_rfl h1 hβ))
  by_contra! hlt
  have hinf : Metric.infEDist y K < ENNReal.ofReal δ :=
    (Metric.infEDist_le_edist_of_mem hx).trans_lt (by rwa [edist_comm])
  exact hthick (Metric.mem_thickening_iff_infEDist_lt.mpr hinf) hy

/-- A set `A : Set X` is a *complete `μ`-attractor* if `μ` is a limit ordinal and `A = pμ(V)` for
some closed, `μ`-closed, completely `μ`-inward set `V` with `A ≠ pβ(V)` for all limit `β < μ`. -/
def IsCompleteLambdaAttractor [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (A : Set X) : Prop :=
  Order.IsSuccLimit μ ∧ ∃ V : Set X, IsClosed V ∧ IsTransfiniteClosedSet seq f μ V ∧
    IsCompletelyLambdaInward seq f μ V ∧ A = properLimit seq f μ V ∧
    ∀ β : Ordinal.{0}, Order.IsSuccLimit β → β < μ → A ≠ properLimit seq f β V

lemma isCompleteLambdaAttractor_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (A : Set X) : IsCompleteLambdaAttractor seq f μ A =
      (Order.IsSuccLimit μ ∧ ∃ V : Set X, IsClosed V ∧ IsTransfiniteClosedSet seq f μ V ∧
        IsCompletelyLambdaInward seq f μ V ∧ A = properLimit seq f μ V ∧
        ∀ β : Ordinal.{0}, Order.IsSuccLimit β → β < μ → A ≠ properLimit seq f β V) := by rfl

@[simp] lemma isCompleteLambdaAttractor_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {A : Set X} : IsCompleteLambdaAttractor seq f μ A ↔
      Order.IsSuccLimit μ ∧ ∃ V : Set X, IsClosed V ∧ IsTransfiniteClosedSet seq f μ V ∧
        IsCompletelyLambdaInward seq f μ V ∧ A = properLimit seq f μ V ∧
        ∀ β : Ordinal.{0}, Order.IsSuccLimit β → β < μ → A ≠ properLimit seq f β V := by rfl

/-- Every complete `μ`-attractor is a proper `μ`-attractor. -/
lemma IsCompleteLambdaAttractor.isProperLambdaAttractor [TopologicalSpace X] {seq : ℕ → X → X}
    {f : X → X} {μ : Ordinal.{0}} {A : Set X} (h : IsCompleteLambdaAttractor seq f μ A) :
    IsProperLambdaAttractor seq f μ A :=
  let ⟨hlim, V, _, _, hV, hA, hmin⟩ := h
  isProperLambdaAttractor_iff.mpr ⟨hlim, V, hV.isLambdaInward, hA, hmin⟩

/-- Intersection characterization: `properLimit seq f μ V = ⋂_{1 ≤ η < μ} {f}^η(V)`. -/
theorem IsCompleteLambdaAttractor.eq_iInter [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} (hμ : Order.IsSuccLimit μ) {V : Set X} (hV_cl : IsClosed V)
    (hV_tcl : IsTransfiniteClosedSet seq f μ V) (hV : IsCompletelyLambdaInward seq f μ V) :
    properLimit seq f μ V = ⋂ (η : Ordinal.{0}) (_ : 1 ≤ η ∧ η < μ),
      transfiniteImage seq f η V := by
  ext y; simp only [mem_properLimit_iff, mem_iInter, and_imp]; constructor
  · intro hy η h1η hημ
    have himg_cl : IsClosed (transfiniteImage seq f η V) := by
      have h := (isTransfiniteClosedSet_iff.mp hV_tcl) η hημ; rwa [hV_cl.closure_eq] at h
    have hsub : (⋃ (β : Ordinal.{0}) (_ : η < β ∧ β < μ), transfiniteImage seq f β V) ⊆
        transfiniteImage seq f η V := iUnion₂_subset fun β ⟨hηβ, hβμ⟩ ↦ by
      have h := hV.subset_of_le h1η hηβ.le hβμ; rwa [hV_cl.closure_eq] at h
    exact himg_cl.closure_subset_iff.mpr hsub (hy η hημ)
  · intro hy η hημ
    let δ := max (1 : Ordinal.{0}) (η + 1)
    have hδμ : δ < μ := max_lt
      (Ordinal.one_lt_omega0.trans_le (Ordinal.omega0_le_of_isSuccLimit hμ))
      (by simpa only [Order.succ_eq_add_one] using hμ.succ_lt hημ)
    exact subset_closure (mem_iUnion₂.mpr ⟨δ, ⟨(lt_add_one η).trans_le (le_max_right _ _), hδμ⟩,
      hy δ (le_max_left _ _) hδμ⟩)

/-- On a compact pseudo-emetric space, every complete `μ`-attractor is uniform proper. -/
theorem IsCompleteLambdaAttractor.isUniformProperLambdaAttractor [PseudoEMetricSpace X]
    [CompactSpace X] {seq : ℕ → X → X} {f : X → X} {μ : Ordinal.{0}} {A : Set X}
    (h : IsCompleteLambdaAttractor seq f μ A) : IsUniformProperLambdaAttractor seq f μ A := by
  obtain ⟨hlim, V, _, htcl, hcomp, hA, hmin⟩ := h
  exact isUniformProperLambdaAttractor_iff.mpr ⟨hlim, V, hcomp.isUniformlyLambdaInward
    (Ordinal.one_lt_omega0.trans_le (Ordinal.omega0_le_of_isSuccLimit hlim)) htcl, hA, hmin⟩

/-- If `A` is a complete `μ`-attractor and `∀ η < μ, ∀ β < γ, η + β < μ`, then `A` is
`γ`-invariant (`∀ β < γ, {f}^β(A) ⊆ A`). -/
theorem IsCompleteLambdaAttractor.isLambdaInvariant_of_add_lt [TopologicalSpace X] {seq : ℕ → X → X}
    {f : X → X} (hf : IsFinitelyConvergent seq f) {μ γ : Ordinal.{0}} {A : Set X}
    (hA : IsCompleteLambdaAttractor seq f μ A)
    (hadd : ∀ η : Ordinal.{0}, η < μ → ∀ β : Ordinal.{0}, β < γ → η + β < μ) :
    ∀ β : Ordinal.{0}, β < γ → transfiniteImage seq f β A ⊆ A := by
  obtain ⟨hlim, V, hV_cl, htcl, hcomp, rfl, _⟩ := hA
  have heq := IsCompleteLambdaAttractor.eq_iInter hlim hV_cl htcl hcomp
  intro β hβ y hy; obtain ⟨x, hx, hxy⟩ := mem_transfiniteImage_iff.mp hy
  rw [heq] at hx ⊢; simp only [mem_iInter, and_imp] at hx ⊢
  intro η h1η hημ
  obtain ⟨u, huV, hux⟩ := mem_transfiniteImage_iff.mp (hx η h1η hημ)
  have hsub := hcomp.subset_of_le h1η le_self_add (hadd η hημ β hβ)
  rw [hV_cl.closure_eq] at hsub
  exact hsub (mem_transfiniteImage_iff.mpr ⟨u, huV, transfiniteIterate_add hf hux hxy⟩)

/-- An ordinal `μ` is *algebraically closed* if `μ = ω ^ γ` for some ordinal `γ`. -/
def IsAlgebraicallyClosedOrdinal (μ : Ordinal.{0}) : Prop :=
  ∃ γ : Ordinal.{0}, μ = (ω : Ordinal.{0}) ^ γ

lemma isAlgebraicallyClosedOrdinal_def (μ : Ordinal.{0}) :
    IsAlgebraicallyClosedOrdinal μ = (∃ γ : Ordinal.{0}, μ = (ω : Ordinal.{0}) ^ γ) := by rfl

@[simp] lemma isAlgebraicallyClosedOrdinal_iff {μ : Ordinal.{0}} :
    IsAlgebraicallyClosedOrdinal μ ↔ ∃ γ : Ordinal.{0}, μ = (ω : Ordinal.{0}) ^ γ := by rfl

/-- Every algebraically closed ordinal is additively principal. -/
theorem IsAlgebraicallyClosedOrdinal.isPrincipalAdd {μ : Ordinal.{0}}
    (h : IsAlgebraicallyClosedOrdinal μ) : Ordinal.IsPrincipal (· + ·) μ := by
  obtain ⟨γ, rfl⟩ := h; exact Ordinal.isPrincipal_add_omega0_opow γ

/-- Principal additivity of algebraically closed ordinals: `η < μ → β < μ → η + β < μ`. -/
theorem IsAlgebraicallyClosedOrdinal.add_lt {μ : Ordinal.{0}}
    (h : IsAlgebraicallyClosedOrdinal μ) {η β : Ordinal.{0}} (hη : η < μ) (hβ : β < μ) :
    η + β < μ := h.isPrincipalAdd hη hβ

/-- An ordinal `μ` satisfies the *algebraically closed attractor* condition if `μ` is a limit
ordinal of the form `ω ^ γ`. -/
def IsAlgebraicallyClosedAttractor (μ : Ordinal.{0}) : Prop :=
  Order.IsSuccLimit μ ∧ ∃ γ : Ordinal.{0}, μ = (ω : Ordinal.{0}) ^ γ

lemma isAlgebraicallyClosedAttractor_def (μ : Ordinal.{0}) : IsAlgebraicallyClosedAttractor μ =
    (Order.IsSuccLimit μ ∧ ∃ γ : Ordinal.{0}, μ = (ω : Ordinal.{0}) ^ γ) := by rfl

@[simp] lemma isAlgebraicallyClosedAttractor_iff {μ : Ordinal.{0}} :
    IsAlgebraicallyClosedAttractor μ ↔
      Order.IsSuccLimit μ ∧ ∃ γ : Ordinal.{0}, μ = (ω : Ordinal.{0}) ^ γ := by rfl

/-- Limit-ordinal projection for `Dynamics.IsAlgebraicallyClosedAttractor`. -/
lemma IsAlgebraicallyClosedAttractor.isSuccLimit {μ : Ordinal.{0}}
    (h : IsAlgebraicallyClosedAttractor μ) : Order.IsSuccLimit μ := h.1

/-- Algebraically closed ordinal projection for `Dynamics.IsAlgebraicallyClosedAttractor`. -/
lemma IsAlgebraicallyClosedAttractor.isAlgebraicallyClosedOrdinal {μ : Ordinal.{0}}
    (h : IsAlgebraicallyClosedAttractor μ) : IsAlgebraicallyClosedOrdinal μ := h.2

/-- Whenever `ω ^ γ` is a limit ordinal, `0 < γ`. -/
theorem pos_exponent_of_isSuccLimit_omega0_opow {γ : Ordinal.{0}}
    (h : Order.IsSuccLimit ((ω : Ordinal.{0}) ^ γ)) : 0 < γ := by
  by_contra! hle
  have hγ0 : γ = 0 := le_bot_iff.mp hle
  subst hγ0; rw [Ordinal.opow_zero] at h
  exact (Ordinal.omega0_le_of_isSuccLimit h).not_gt Ordinal.one_lt_omega0

/-- Characterization of `Dynamics.IsAlgebraicallyClosedAttractor` as `∃ γ > 0, μ = ω ^ γ`. -/
theorem isAlgebraicallyClosedAttractor_iff_pos {μ : Ordinal.{0}} :
    IsAlgebraicallyClosedAttractor μ ↔ ∃ γ : Ordinal.{0}, 0 < γ ∧ μ = (ω : Ordinal.{0}) ^ γ :=
  ⟨fun ⟨hlim, γ, hμ⟩ ↦ ⟨γ, pos_exponent_of_isSuccLimit_omega0_opow (hμ ▸ hlim), hμ⟩,
   fun ⟨γ, hγ, hμ⟩ ↦
     ⟨hμ ▸ Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hγ.ne', γ, hμ⟩⟩

/-- An *almost perfect `μ`-attractor* is a complete `μ`-attractor at an algebraically closed
attractor ordinal `μ`. -/
def IsAlmostPerfectAttractor [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (A : Set X) : Prop :=
  IsCompleteLambdaAttractor seq f μ A ∧ IsAlgebraicallyClosedAttractor μ

lemma isAlmostPerfectAttractor_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (A : Set X) : IsAlmostPerfectAttractor seq f μ A =
      (IsCompleteLambdaAttractor seq f μ A ∧ IsAlgebraicallyClosedAttractor μ) := by rfl

@[simp] lemma isAlmostPerfectAttractor_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {A : Set X} : IsAlmostPerfectAttractor seq f μ A ↔
      IsCompleteLambdaAttractor seq f μ A ∧ IsAlgebraicallyClosedAttractor μ := by rfl

/-- Completeness projection for `Dynamics.IsAlmostPerfectAttractor`. -/
lemma IsAlmostPerfectAttractor.isCompleteLambdaAttractor [TopologicalSpace X] {seq : ℕ → X → X}
    {f : X → X} {μ : Ordinal.{0}} {A : Set X} (h : IsAlmostPerfectAttractor seq f μ A) :
    IsCompleteLambdaAttractor seq f μ A := h.1

/-- Algebraically closed ordinal projection for `Dynamics.IsAlmostPerfectAttractor`. -/
lemma IsAlmostPerfectAttractor.isAlgebraicallyClosedAttractor [TopologicalSpace X]
    {seq : ℕ → X → X} {f : X → X} {μ : Ordinal.{0}} {A : Set X}
    (h : IsAlmostPerfectAttractor seq f μ A) : IsAlgebraicallyClosedAttractor μ := h.2

/-- Every almost perfect `μ`-attractor under finite convergence is `μ`-invariant. -/
theorem IsAlmostPerfectAttractor.isLambdaInvariant [TopologicalSpace X] {seq : ℕ → X → X}
    {f : X → X} (hf : IsFinitelyConvergent seq f) {μ : Ordinal.{0}} {A : Set X}
    (hA : IsAlmostPerfectAttractor seq f μ A) :
    ∀ β : Ordinal.{0}, β < μ → transfiniteImage seq f β A ⊆ A :=
  hA.1.isLambdaInvariant_of_add_lt hf fun _ hη _ hβ ↦
    hA.2.isAlgebraicallyClosedOrdinal.add_lt hη hβ

/-- A *perfect `μ`-attractor* is an almost perfect `μ`-attractor satisfying `{f}^β(A) = A` for all
`β < μ`. -/
def IsPerfectAttractor [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (A : Set X) : Prop :=
  IsAlmostPerfectAttractor seq f μ A ∧ ∀ β : Ordinal.{0}, β < μ → transfiniteImage seq f β A = A

lemma isPerfectAttractor_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (A : Set X) : IsPerfectAttractor seq f μ A =
      (IsAlmostPerfectAttractor seq f μ A ∧
        ∀ β : Ordinal.{0}, β < μ → transfiniteImage seq f β A = A) := by rfl

@[simp] lemma isPerfectAttractor_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {A : Set X} : IsPerfectAttractor seq f μ A ↔
      IsAlmostPerfectAttractor seq f μ A ∧
        ∀ β : Ordinal.{0}, β < μ → transfiniteImage seq f β A = A := by rfl

/-- Almost perfect projection for `Dynamics.IsPerfectAttractor`. -/
lemma IsPerfectAttractor.isAlmostPerfectAttractor [TopologicalSpace X] {seq : ℕ → X → X}
    {f : X → X} {μ : Ordinal.{0}} {A : Set X} (h : IsPerfectAttractor seq f μ A) :
    IsAlmostPerfectAttractor seq f μ A := h.1

/-- A subset `S : Set X` is *`μ`-reachable* if `S ∩ closure (transfiniteDomain seq f (β + 1)) ⊆
transfiniteDomain seq f (β + 1)` for every `β < μ`. -/
def IsLambdaReachable [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (S : Set X) : Prop :=
  ∀ β : Ordinal.{0}, β < μ →
    S ∩ closure (transfiniteDomain seq f (β + 1)) ⊆ transfiniteDomain seq f (β + 1)

lemma isLambdaReachable_def [TopologicalSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (S : Set X) : IsLambdaReachable seq f μ S = (∀ β : Ordinal.{0}, β < μ →
      S ∩ closure (transfiniteDomain seq f (β + 1)) ⊆ transfiniteDomain seq f (β + 1)) := by rfl

@[simp] lemma isLambdaReachable_iff [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {S : Set X} : IsLambdaReachable seq f μ S ↔ ∀ β : Ordinal.{0}, β < μ →
      S ∩ closure (transfiniteDomain seq f (β + 1)) ⊆ transfiniteDomain seq f (β + 1) := by rfl

/-- Under finite convergence, every subset `S : Set X` is `ω`-reachable. -/
lemma isLambdaReachable_omega0 [TopologicalSpace X] {seq : ℕ → X → X} {f : X → X}
    (hf : IsFinitelyConvergent seq f) (S : Set X) : IsLambdaReachable seq f ω S := by
  intro β hβ; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
  have hle : (n : Ordinal.{0}) + 1 ≤ ω := by
    rw [← Nat.cast_one, ← Nat.cast_add]; exact (Ordinal.natCast_lt_omega0 (n + 1)).le
  have hdom : transfiniteDomain seq f ((n : Ordinal.{0}) + 1) = Set.univ :=
    eq_univ_of_univ_subset
      ((transfiniteDomain_omega0 hf).symm.subset.trans (transfiniteDomain_antitone hle))
  rw [hdom]; exact subset_univ _

/-- In a compact Hausdorff space, any `μ`-regular, `μ`-reachable, almost perfect `μ`-attractor is
perfect. -/
theorem IsAlmostPerfectAttractor.isPerfectAttractor_of_isLambdaReachable [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {seq : ℕ → X → X} {f : X → X} (hf : IsFinitelyConvergent seq f)
    {μ : Ordinal.{0}} {A : Set X} (hreg : IsTransfiniteRegular seq f μ)
    (hA : IsAlmostPerfectAttractor seq f μ A) (hreach : IsLambdaReachable seq f μ A) :
    IsPerfectAttractor seq f μ A := by
  refine ⟨hA, fun β hβ ↦ Subset.antisymm (hA.isLambdaInvariant hf β hβ) fun y hy ↦ ?_⟩
  obtain ⟨⟨hlim, V, hV_cl, htcl, hcomp, hAeq, _⟩, halg⟩ := hA
  have heq : A = ⋂ (η : Ordinal.{0}) (_ : 1 ≤ η ∧ η < μ), transfiniteImage seq f η V :=
    hAeq ▸ IsCompleteLambdaAttractor.eq_iInter hlim hV_cl htcl hcomp
  by_contra hnot
  by_cases hmem : ∀ η : Ordinal.{0}, 1 ≤ η → η < μ →
      y ∈ transfiniteImage seq f β (transfiniteImage seq f η V)
  · let C : {η : Ordinal.{0} // 1 ≤ η ∧ η < μ} → Set X := fun η ↦
      closure {z : X | z ∈ transfiniteImage seq f η.1 V ∧ transfiniteIterate seq f β z = some y}
    have hC_ne : ∀ η : {η : Ordinal.{0} // 1 ≤ η ∧ η < μ}, (C η).Nonempty :=
      fun ⟨η, h1η, hημ⟩ ↦
        let ⟨z, hz, hzy⟩ := mem_transfiniteImage_iff.mp (hmem η h1η hημ)
        ⟨z, subset_closure ⟨hz, hzy⟩⟩
    have hC_dir : Directed (· ⊇ ·) C := by
      rintro ⟨η₁, h1, h1μ⟩ ⟨η₂, h2, h2μ⟩
      refine ⟨⟨max η₁ η₂, h1.trans (le_max_left _ _), max_lt h1μ h2μ⟩, ?_, ?_⟩
      · refine closure_mono fun z hz ↦ ⟨?_, hz.2⟩
        have hsub := hcomp.subset_of_le h1 (le_max_left _ _) (max_lt h1μ h2μ)
        rw [hV_cl.closure_eq] at hsub; exact hsub hz.1
      · refine closure_mono fun z hz ↦ ⟨?_, hz.2⟩
        have hsub := hcomp.subset_of_le h2 (le_max_right _ _) (max_lt h1μ h2μ)
        rw [hV_cl.closure_eq] at hsub; exact hsub hz.1
    have h1μ : 1 < μ := Ordinal.one_lt_omega0.trans_le (Ordinal.omega0_le_of_isSuccLimit hlim)
    have : Nonempty {η : Ordinal.{0} // 1 ≤ η ∧ η < μ} := ⟨⟨1, le_rfl, h1μ⟩⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hC_dir
      hC_ne (fun _ ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
    have hxA : x ∈ A := by
      rw [heq]; simp only [mem_iInter, and_imp]; intro η h1η hημ
      have himg_cl : IsClosed (transfiniteImage seq f η V) := by
        have h := (isTransfiniteClosedSet_iff.mp htcl) η hημ; rwa [hV_cl.closure_eq] at h
      exact himg_cl.closure_subset_iff.mpr
        (fun _ h ↦ by rw [Set.mem_ofPred_eq] at h; exact h.1) (mem_iInter.mp hx ⟨η, h1η, hημ⟩)
    have hx_cl : x ∈ closure (transfiniteDomain seq f (β + 1)) :=
      closure_mono
        (fun z hz ↦ by
          rw [Set.mem_ofPred_eq] at hz
          exact transfiniteDomain_succ_of_iterate hf hz.2)
        (mem_iInter.mp hx ⟨1, le_rfl, h1μ⟩)
    have hx_dom : x ∈ transfiniteDomain seq f (β + 1) := hreach β hβ ⟨hxA, hx_cl⟩
    let D : Set (transfiniteDomain seq f (β + 1)) := Subtype.val ⁻¹'
      {z : X | z ∈ transfiniteImage seq f 1 V ∧ transfiniteIterate seq f β z = some y}
    have hsub_mem : (⟨x, hx_dom⟩ : transfiniteDomain seq f (β + 1)) ∈ closure D := by
      rw [mem_closure_iff]; intro U' hU' hxU'
      obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hU'
      obtain ⟨z, hzU, hz1, hzy⟩ := (mem_closure_iff.mp (mem_iInter.mp hx ⟨1, le_rfl, h1μ⟩))
        U hU hxU'
      exact ⟨⟨z, transfiniteDomain_succ_of_iterate hf hzy⟩, hzU, hz1, hzy⟩
    have hconst : closure D ⊆ transfiniteRestriction seq f β ⁻¹' {y} :=
      (isClosed_singleton.preimage
        ((isTransfiniteRegular_iff.mp hreg).2 β hβ)).closure_subset_iff.mpr
        fun z hz ↦ by
          rw [Set.mem_preimage, Set.mem_ofPred_eq] at hz
          exact transfiniteRestriction_eq_of_iterate hz.2
    have heq_y : transfiniteIterate seq f β x = some y := by
      rw [← hconst hsub_mem]; exact transfiniteIterate_transfiniteRestriction seq f β ⟨x, hx_dom⟩
    exact hnot (mem_transfiniteImage_iff.mpr ⟨x, hxA, heq_y⟩)
  · push Not at hmem; obtain ⟨η, h1η, hημ, hnot_η⟩ := hmem
    rw [heq] at hy; simp only [mem_iInter, and_imp] at hy
    have hyA := hy (η + β) (h1η.trans le_self_add)
      (halg.isAlgebraicallyClosedOrdinal.add_lt hημ hβ)
    rw [transfiniteImage_add hf] at hyA; exact hnot_η hyA

/-- A set `S : Set X` is *`μ`-stable* if for every `ε > 0` there exists `δ > 0` such that
`Metric.infEDist x S < ENNReal.ofReal δ` implies `Metric.infEDist y S < ENNReal.ofReal ε`
whenever `transfiniteIterate seq f β x = some y` and `1 ≤ β < μ`. -/
def IsLambdaStable [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (S : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : X, Metric.infEDist x S < ENNReal.ofReal δ → ∀ β : Ordinal.{0}, 1 ≤ β → β < μ →
      ∀ y : X, transfiniteIterate seq f β x = some y → Metric.infEDist y S < ENNReal.ofReal ε

lemma isLambdaStable_def [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X)
    (μ : Ordinal.{0}) (S : Set X) : IsLambdaStable seq f μ S =
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, Metric.infEDist x S < ENNReal.ofReal δ →
        ∀ β : Ordinal.{0}, 1 ≤ β → β < μ →
          ∀ y : X, transfiniteIterate seq f β x = some y →
            Metric.infEDist y S < ENNReal.ofReal ε) := by rfl

@[simp] lemma isLambdaStable_iff [PseudoEMetricSpace X] {seq : ℕ → X → X} {f : X → X}
    {μ : Ordinal.{0}} {S : Set X} : IsLambdaStable seq f μ S ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, Metric.infEDist x S < ENNReal.ofReal δ →
        ∀ β : Ordinal.{0}, 1 ≤ β → β < μ →
          ∀ y : X, transfiniteIterate seq f β x = some y →
            Metric.infEDist y S < ENNReal.ofReal ε := by rfl

/-- On a compact pseudo-emetric space under continuity and finite convergence, every uniform
extended `μ`-attractor is `ω`-stable. -/
theorem IsUniformExtendedLambdaAttractor.isLambdaStable_omega0 [PseudoEMetricSpace X]
    [CompactSpace X] {seq : ℕ → X → X} {f : X → X} (hf_cont : Continuous f)
    (hf_conv : IsFinitelyConvergent seq f) {μ : Ordinal.{0}} {E : Set X}
    (hE : IsUniformExtendedLambdaAttractor seq f μ E) : IsLambdaStable seq f ω E := by
  obtain ⟨hlim, V, hV, rfl⟩ := isUniformExtendedLambdaAttractor_iff.mp hE
  let E := extendedLimit seq f μ V
  have hE_cl : IsClosed E := isClosed_extendedLimit seq f μ V
  have hE_inv : f '' E ⊆ E := image_extendedLimit_subset hf_cont hf_conv μ V
  obtain ⟨δ₀, hδ₀, hthick⟩ := hE_cl.isCompact.exists_thickening_subset_open isOpen_interior
    hV.extendedLimit_subset_interior
  intro ε hε; by_contra! hnot
  have hpick : ∀ k : ℕ, ∃ x : X, ∃ n : ℕ, ∃ y : X,
      Metric.infEDist x E < ENNReal.ofReal (min δ₀ (1 / ((k : ℝ) + 1))) ∧ 1 ≤ n ∧
      transfiniteIterate seq f n x = some y ∧ ENNReal.ofReal ε ≤ Metric.infEDist y E := by
    intro k; obtain ⟨x, hx, β, h1β, hβω, y, hy, hye⟩ :=
      hnot (min δ₀ (1 / ((k : ℝ) + 1))) (lt_min hδ₀ (by positivity))
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβω
    exact ⟨x, n, y, hx, by exact_mod_cast h1β, hy, hye⟩
  choose x n y hx hn hy hye using hpick
  by_cases hbdd : ∃ N : ℕ, ∀ k : ℕ, n k ≤ N
  · obtain ⟨N, hN⟩ := hbdd
    have hinf : ∃ m : ℕ, ∀ M : ℕ, ∃ k : ℕ, M < k ∧ n k = m := by
      by_contra! hno; choose M hM using hno
      let B := (Finset.Iic N).sup fun m ↦ M m
      exact hM (n (B + 1)) (B + 1)
        ((Finset.le_sup (f := M) (Finset.mem_Iic.mpr (hN (B + 1)))).trans_lt (Nat.lt_succ_self B))
        rfl
    obtain ⟨m, hm⟩ := hinf
    let φ : ℕ → ℕ := Nat.rec (hm 0).choose fun _ k ↦ (hm k).choose
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ (hm (φ k)).choose_spec.1
    have hφ_eq : ∀ j : ℕ, n (φ j) = m := fun j ↦ by
      rcases j with _ | j
      · exact (hm 0).choose_spec.2
      · exact (hm (φ j)).choose_spec.2
    obtain ⟨x₀, _, ψ, hψ_strict, hx_tend⟩ := IsCompact.tendsto_subseq isCompact_univ
      (fun j ↦ mem_univ (x (φ j)))
    have hx₀_cl : x₀ ∈ closure E := by
      rw [Metric.mem_closure_iff_infEDist_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun r hr ↦ ?_) bot_le
      rcases eq_top_or_lt_top r with rfl | hr_top
      · simp
      · have hrR : (0 : ℝ) < r.toReal := ENNReal.toReal_pos hr.ne' hr_top.ne
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hrR)
        obtain ⟨j', hj'⟩ := eventually_atTop.mp (hx_tend.eventually
          (Metric.eball_mem_nhds x₀ (ENNReal.ofReal_pos.mpr (half_pos hrR))))
        let J := max j j'
        have hdist1 : Metric.infEDist (x (φ (ψ J))) E < ENNReal.ofReal (r.toReal / 2) := by
          refine (hx (φ (ψ J))).trans_le
            (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans ?_))
          refine le_trans ?_ hj.le
          gcongr
          exact (le_max_left j j').trans ((hψ_strict.id_le J).trans (hφ_strict.id_le (ψ J)))
        have h2 : edist x₀ (x (φ (ψ J))) < ENNReal.ofReal (r.toReal / 2) := by
          rw [edist_comm]; exact Metric.mem_eball.mp (hj' J (le_max_right j j'))
        have hsum : Metric.infEDist x₀ E < r := by
          refine Metric.infEDist_le_edist_add_infEDist.trans_lt
            ((ENNReal.add_lt_add h2 hdist1).trans_le ?_)
          rw [← ENNReal.ofReal_add (half_pos hrR).le (half_pos hrR).le, add_halves,
            ENNReal.ofReal_toReal hr_top.ne]
        exact hsum.le.trans le_add_self
    have hx₀E : x₀ ∈ E := hE_cl.closure_subset hx₀_cl
    have hfm : ∀ k : ℕ, f^[k] x₀ ∈ E := fun k ↦ by
      induction k with
      | zero => exact hx₀E
      | succ k ih => rw [Function.iterate_succ_apply']; exact hE_inv ⟨_, ih, rfl⟩
    have hyt : Tendsto (fun j ↦ y (φ (ψ j))) atTop (𝓝 (f^[m] x₀)) := by
      have hfun : (fun j ↦ y (φ (ψ j))) = fun j ↦ f^[m] (x (φ (ψ j))) := by
        ext1 j; exact Option.some.inj ((hy (φ (ψ j))).symm.trans
          (by rw [hφ_eq (ψ j)]; exact transfiniteIterate_natCast hf_conv m _))
      rw [hfun]; exact (hf_cont.iterate m).continuousAt.tendsto.comp hx_tend
    have hmemK := (isClosed_le_infEDist E (ENNReal.ofReal ε)).mem_of_tendsto hyt
      (Eventually.of_forall fun _ ↦ hye _)
    exact (ENNReal.ofReal_pos.mpr hε).not_ge ((Metric.infEDist_zero_of_mem (hfm m)) ▸ hmemK)
  · push Not at hbdd
    choose φ hφ using hbdd
    obtain ⟨z, _, ψ, hψ_strict, hz_tend⟩ := IsCompact.tendsto_subseq isCompact_univ
      (fun k ↦ mem_univ (y (φ k)))
    have hz_p : z ∈ properLimit seq f ω V := by
      rw [mem_properLimit_iff_nhds]; intro U hU hzU η hη
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hη
      obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hz_tend.eventually (hU.mem_nhds hzU))
      let j := max j₀ m
      have hmJ : m < n (φ (ψ j)) := (le_max_right j₀ m).trans_lt
        ((hψ_strict.id_le j).trans_lt (hφ (ψ j)))
      have hxV : x (φ (ψ j)) ∈ V := interior_subset (hthick
        (Metric.mem_thickening_iff_infEDist_lt.mpr
          ((hx _).trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))))
      exact ⟨n (φ (ψ j)), by exact_mod_cast hmJ, Ordinal.natCast_lt_omega0 _, y (φ (ψ j)),
        mem_transfiniteImage_iff.mpr ⟨x (φ (ψ j)), hxV, hy _⟩, hj₀ j (le_max_left j₀ m)⟩
    have hzE : z ∈ E := mem_extendedLimit_iff.mpr
      ⟨ω, Ordinal.isSuccLimit_omega0, Ordinal.omega0_le_of_isSuccLimit hlim, hz_p⟩
    have hzK := (isClosed_le_infEDist E (ENNReal.ofReal ε)).mem_of_tendsto hz_tend
      (Eventually.of_forall fun _ ↦ hye _)
    exact (ENNReal.ofReal_pos.mpr hε).not_ge ((Metric.infEDist_zero_of_mem hzE) ▸ hzK)

/-- On a compact pseudo-emetric space under continuity and finite convergence, every complete
`ω`-attractor is `ω`-stable. -/
theorem IsCompleteLambdaAttractor.isLambdaStable_omega0 [PseudoEMetricSpace X] [CompactSpace X]
    {seq : ℕ → X → X} {f : X → X} (hf_cont : Continuous f) (hf_conv : IsFinitelyConvergent seq f)
    {A : Set X} (hA : IsCompleteLambdaAttractor seq f ω A) : IsLambdaStable seq f ω A := by
  obtain ⟨hlim, V, hV, hA_eq, _⟩ :=
    isUniformProperLambdaAttractor_iff.mp hA.isUniformProperLambdaAttractor
  exact IsUniformExtendedLambdaAttractor.isLambdaStable_omega0 hf_cont hf_conv
    (isUniformExtendedLambdaAttractor_iff.mpr
      ⟨hlim, V, hV, hA_eq.trans (extendedLimit_omega0 seq f V).symm⟩)

end MinimalPartialCompleteAndPerfectAttractors

section Witnesses

private lemma Icc_const_properLimit_omega0 (c : Set.Icc (0 : ℝ) 1) :
    properLimit (fun (_ : ℕ) (_ : Set.Icc (0 : ℝ) 1) ↦ c) (fun _ ↦ c) ω Set.univ = {c} := by
  let seq : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun _ _ ↦ c
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun _ ↦ c
  have hf : IsFinitelyConvergent seq f := isFinitelyConvergent_iff.mpr fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩
  have himg : ∀ k : ℕ, 1 ≤ k → transfiniteImage seq f k Set.univ = {c} := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
    ext y; simp only [mem_transfiniteImage_iff, mem_univ, true_and,
      transfiniteIterate_natCast hf (m + 1), Function.iterate_succ_apply', Option.some.injEq,
      mem_singleton_iff, exists_const, f, eq_comm]
  ext y; rw [mem_properLimit_iff]; constructor
  · intro hy
    have hsub : (⋃ (β : Ordinal.{0}) (_ : (0 : Ordinal.{0}) < β ∧ β < ω),
        transfiniteImage seq f β Set.univ) ⊆ {c} := iUnion₂_subset fun β ⟨h0β, hβω⟩ ↦ by
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hβω; rw [himg k (by exact_mod_cast h0β)]
    exact isClosed_singleton.closure_subset_iff.mpr hsub (hy 0 Ordinal.omega0_pos)
  · rintro rfl η hη; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hη
    exact subset_closure (mem_iUnion₂.mpr ⟨((n + 1 : ℕ) : Ordinal.{0}),
      ⟨by exact_mod_cast Nat.lt_succ_self n, Ordinal.natCast_lt_omega0 (n + 1)⟩,
      by rw [himg (n + 1) (Nat.succ_pos n)]; rfl⟩)

/-- Concrete positive witness on `[0, 1]`: for any constant map `c`, `{c}` is a minimal proper,
extended, uniform proper, complete, almost perfect, perfect, `ω`-reachable, `ω`-stable, and
`ω`-attracting `ω`-attractor with full basin, full equicontinuous set, and non-sensitivity. -/
theorem exists_complete_perfect_omega0_attractor_Icc (c : Set.Icc (0 : ℝ) 1) :
    ∃ (seq : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
      (f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1),
      IsTransfiniteSystem seq f ∧ IsProperLambdaAttractor seq f ω {c} ∧
      IsExtendedLambdaAttractor seq f ω {c} ∧ IsUniformProperLambdaAttractor seq f ω {c} ∧
      IsMinimalProperAttractor seq f ω {c} ∧ IsCompleteLambdaAttractor seq f ω {c} ∧
      IsAlmostPerfectAttractor seq f ω {c} ∧ IsPerfectAttractor seq f ω {c} ∧
      IsLambdaReachable seq f ω {c} ∧ IsLambdaStable seq f ω {c} ∧
      IsLambdaAttracting seq f ω {c} ∧ attractorBasin seq f ω {c} = Set.univ ∧
      transfiniteEquicontinuousSet seq f ω = Set.univ ∧
      ¬ IsSensitiveStar f ∧ ¬ IsLambdaSensitive seq f ω := by
  let seq : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun _ _ ↦ c
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun _ ↦ c
  have hsys : IsTransfiniteSystem seq f := isTransfiniteSystem_const c
  have hf := hsys.isFinitelyConvergent
  have hp : properLimit seq f ω Set.univ = {c} := Icc_const_properLimit_omega0 c
  have himg : ∀ k : ℕ, 1 ≤ k → transfiniteImage seq f k Set.univ = {c} := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
    ext y; simp only [mem_transfiniteImage_iff, mem_univ, true_and,
      transfiniteIterate_natCast hf (m + 1), Function.iterate_succ_apply', Option.some.injEq,
      mem_singleton_iff, exists_const, f, eq_comm]
  have htcl : IsTransfiniteClosedSet seq f ω Set.univ :=
    isTransfiniteClosedSet_iff.mpr fun β hβ ↦ by
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hβ; rw [closure_univ]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have : transfiniteImage seq f 0 Set.univ = Set.univ := by
          ext x; simp [mem_transfiniteImage_iff, transfiniteIterate_zero]
        rw [Nat.cast_zero, this]; exact isClosed_univ
      · rw [himg k hk]; exact isClosed_singleton
  have hinw : IsLambdaInward seq f ω Set.univ := isLambdaInward_univ seq f ω
  have hcomp : IsCompleteLambdaAttractor seq f ω {c} :=
    ⟨Ordinal.isSuccLimit_omega0, Set.univ, isClosed_univ, htcl,
      isCompletelyLambdaInward_omega0_of_isLambdaInward hf hinw, hp.symm,
      fun β hβ hβω ↦ absurd hβω (Ordinal.omega0_le_of_isSuccLimit hβ).not_gt⟩
  have hprop := hcomp.isProperLambdaAttractor
  have hunif := hcomp.isUniformProperLambdaAttractor
  have halm : IsAlmostPerfectAttractor seq f ω {c} :=
    ⟨hcomp, Ordinal.isSuccLimit_omega0, 1, by rw [Ordinal.opow_one]⟩
  have hreach := isLambdaReachable_omega0 hf ({c} : Set (Set.Icc (0 : ℝ) 1))
  have hperf := halm.isPerfectAttractor_of_isLambdaReachable hf
    (isTransfiniteRegular_omega0 hf hsys.continuous) hreach
  have heq : transfiniteEquicontinuousSet seq f ω = Set.univ := by
    refine eq_univ_of_forall fun x ↦ mem_transfiniteEquicontinuousSet_iff.mpr
      (isLambdaEquicontinuousAt_iff.mpr fun ε hε ↦
        ⟨1, zero_lt_one, fun y _ β h1β hβω fx fy hfx hfy ↦ ?_⟩)
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hβω
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.pos_iff_ne_zero.mp (by exact_mod_cast h1β))
    rw [transfiniteIterate_natCast hf (m + 1), Function.iterate_succ_apply'] at hfx hfy
    obtain rfl := Option.some.inj hfx.symm; obtain rfl := Option.some.inj hfy.symm
    simpa using hε
  have hnsens : ¬ IsLambdaSensitive seq f ω := not_isLambdaSensitive_of_isLambdaEquicontinuousAt
    (x := c) (by rw [transfiniteDomain_omega0 hf]; trivial)
    (mem_transfiniteEquicontinuousSet_iff.mp (by rw [heq]; trivial))
  refine ⟨seq, f, hsys, hprop,
    isExtendedLambdaAttractor_iff.mpr ⟨Ordinal.isSuccLimit_omega0, Set.univ, hinw,
      ((extendedLimit_omega0 seq f Set.univ).trans hp).symm⟩,
    hunif, ⟨hprop, ⟨c, rfl⟩, fun Y ⟨y, hy⟩ hsub ↦ absurd (hsub.1 hy) fun h ↦ by
      obtain rfl := h; exact hsub.2 (singleton_subset_iff.mpr hy)⟩,
    hcomp, halm, hperf, hreach, hcomp.isLambdaStable_omega0 hsys.continuous hf,
    hunif.isLambdaAttracting,
    eq_univ_of_forall fun x ↦ mem_attractorBasin_iff.mpr fun ε hε ↦
      ⟨0, Ordinal.omega0_pos, fun β h0β hβω ↦ ?_⟩,
    heq, fun hs ↦ hnsens ((isLambdaSensitive_omega0_iff_isSensitiveStar hf).mpr hs), hnsens⟩
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hβω
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.pos_iff_ne_zero.mp (by exact_mod_cast h0β))
  refine ⟨c, by rw [transfiniteIterate_natCast hf (m + 1), Function.iterate_succ_apply'], ?_⟩
  simp [ENNReal.ofReal_pos.mpr hε]

/-- Concrete uniform proper `ω`-attractor witness on `[0, 1]` with nonempty boundary and
`V ≠ univ`. -/
theorem exists_uniformProper_omega0_attractor_nontrivial_Icc :
    ∃ (seq : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
      (f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (V : Set (Set.Icc (0 : ℝ) 1)),
      IsTransfiniteSystem seq f ∧ V ≠ Set.univ ∧ (frontier V).Nonempty ∧
      IsUniformlyLambdaInward seq f ω V ∧ IsUniformProperLambdaAttractor seq f ω {0} ∧
      properLimit seq f ω V = {0} := by
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨x.1 / 2, by linarith [x.2.1], by linarith [x.2.2]⟩
  let seq : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun _ ↦ f
  let V : Set (Set.Icc (0 : ℝ) 1) := {x | x.1 ≤ 1 / 2}
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (continuous_subtype_val.div_const 2) _
  have hf : IsFinitelyConvergent seq f := isFinitelyConvergent_iff.mpr fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩
  have hV_cl : IsClosed V := isClosed_le continuous_subtype_val continuous_const
  have hU_open : IsOpen {x : Set.Icc (0 : ℝ) 1 | x.1 < 1 / 2} :=
    isOpen_lt continuous_subtype_val continuous_const
  have hU_sub : {x : Set.Icc (0 : ℝ) 1 | x.1 < 1 / 2} ⊆ interior V :=
    interior_maximal
      (fun _ hx ↦ by rw [Set.mem_ofPred_eq] at hx ⊢; exact hx.le) hU_open
  have hiter : ∀ (k : ℕ) (x : Set.Icc (0 : ℝ) 1), (f^[k] x).1 = x.1 / 2 ^ k := fun k x ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', show (f (f^[k] x)).1 = (f^[k] x).1 / 2 from rfl,
        ih, pow_succ, div_div]
  have hfr_eq : ∀ y ∈ frontier V, y.1 = 1 / 2 := fun y ⟨hy_cl, hy_int⟩ ↦
    le_antisymm (by rwa [hV_cl.closure_eq, Set.mem_ofPred_eq] at hy_cl)
      (not_lt.mp fun hlt ↦ hy_int (hU_sub (Set.mem_ofPred_eq.mpr hlt)))
  have hfr_ne : (frontier V).Nonempty := by
    let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    refine ⟨p, by rw [hV_cl.closure_eq, Set.mem_ofPred_eq], fun hp ↦ ?_⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    let q : Set.Icc (0 : ℝ) 1 :=
      ⟨min 1 (1 / 2 + δ / 2), by positivity, min_le_left _ _⟩
    have hq_dist : dist q p < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      dsimp [q, p]
      constructor <;> linarith [le_min (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (by linarith : 1 / 2 ≤ 1 / 2 + δ / 2), min_le_right (1 : ℝ) (1 / 2 + δ / 2)]
    have hqV : q ∈ V := interior_subset (hsub hq_dist)
    rw [Set.mem_ofPred_eq] at hqV
    exact (lt_min (by norm_num : (1 / 2 : ℝ) < 1) (by linarith)).not_ge hqV
  have hinw : IsUniformlyLambdaInward seq f ω V := by
    rw [isUniformlyLambdaInward_iff, isLambdaInward_iff]
    refine ⟨fun β h1β hβω _ hxy ↦ ?_, 1 / 8, by norm_num, fun β h1β hβω ↦ ?_⟩
    · obtain ⟨x, hx, hxy⟩ := mem_transfiniteImage_iff.mp hxy
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hβω
      have hk : 1 ≤ k := by exact_mod_cast h1β
      rw [transfiniteIterate_natCast hf] at hxy
      obtain rfl := Option.some.inj hxy
      rw [hV_cl.closure_eq, Set.mem_ofPred_eq] at hx
      have hpow : (2 : ℝ) ^ 1 ≤ 2 ^ k := by exact_mod_cast Nat.pow_le_pow_right (by decide) hk
      exact hU_sub (Set.mem_ofPred_eq.mpr
        (by rw [hiter]; linarith [div_le_div_of_nonneg_left x.2.1 (by positivity) hpow]))
    · refine lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by norm_num :
        (1 / 8 : ℝ) < 1 / 4)) (le_setInfEDist_iff.mpr fun z hxz y hy ↦ ?_)
      obtain ⟨x, hx, hxz⟩ := mem_transfiniteImage_iff.mp hxz
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hβω
      have hk : 1 ≤ k := by exact_mod_cast h1β
      rw [transfiniteIterate_natCast hf] at hxz; obtain rfl := Option.some.inj hxz
      rw [hV_cl.closure_eq, Set.mem_ofPred_eq] at hx
      have hpow : (2 : ℝ) ^ 1 ≤ 2 ^ k := by exact_mod_cast Nat.pow_le_pow_right (by decide) hk
      have hz_le : (f^[k] x).1 ≤ 1 / 4 := by
        rw [hiter]; linarith [div_le_div_of_nonneg_left x.2.1 (by positivity) hpow]
      rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
      rw [Subtype.dist_eq, Real.dist_eq, hfr_eq y hy]
      exact (neg_le_abs _).trans' (by linarith)
  have hp : properLimit seq f ω V = {0} := by
    ext z; rw [mem_properLimit_iff, mem_singleton_iff]; constructor
    · intro hz
      have hle_pow : ∀ m : ℕ, z.1 ≤ 1 / 2 ^ m := fun m ↦ by
        have hsub : (⋃ (β : Ordinal.{0}) (_ : (m : Ordinal.{0}) < β ∧ β < ω),
            transfiniteImage seq f β V) ⊆ {w : Set.Icc (0 : ℝ) 1 | w.1 ≤ 1 / 2 ^ m} := by
          refine iUnion₂_subset fun β ⟨hmβ, hβω⟩ w hxw ↦ ?_
          obtain ⟨x, hxV, hxw⟩ := mem_transfiniteImage_iff.mp hxw
          obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hβω
          rw [transfiniteIterate_natCast hf] at hxw; obtain rfl := Option.some.inj hxw
          have hpow : (2 : ℝ) ^ m ≤ 2 ^ k := by
            exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.cast_lt.mp hmβ).le
          rw [Set.mem_ofPred_eq, hiter]
          exact (div_le_div_of_nonneg_left x.2.1 (by positivity) hpow).trans
            (div_le_div_of_nonneg_right x.2.2 (by positivity))
        have hcl : IsClosed {w : Set.Icc (0 : ℝ) 1 | w.1 ≤ 1 / 2 ^ m} :=
          isClosed_le continuous_subtype_val continuous_const
        exact Set.mem_ofPred_eq.mp
          (hcl.closure_subset_iff.mpr hsub (hz m (Ordinal.natCast_lt_omega0 m)))
      have hz0 : z.1 ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
        obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
        exact (hle_pow m).trans (by simpa [one_div, inv_pow] using hm.le)
      exact Subtype.ext (le_antisymm hz0 z.2.1)
    · rintro rfl η hη; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hη
      refine subset_closure (mem_iUnion₂.mpr ⟨((n + 1 : ℕ) : Ordinal.{0}),
        ⟨by exact_mod_cast Nat.lt_succ_self n, Ordinal.natCast_lt_omega0 (n + 1)⟩,
        mem_transfiniteImage_iff.mpr ⟨0, Set.mem_ofPred_eq.mpr (by norm_num), ?_⟩⟩)
      rw [transfiniteIterate_natCast hf]
      exact congrArg some (Subtype.ext (by rw [hiter]; simp))
  refine ⟨seq, f, V, isTransfiniteSystem_iff.mpr ⟨hf_cont, hf⟩, fun hV_univ ↦ ?_, hfr_ne, hinw,
    isUniformProperLambdaAttractor_iff.mpr ⟨Ordinal.isSuccLimit_omega0, V, hinw, hp.symm,
      fun β hβ hβω ↦ absurd hβω (Ordinal.omega0_le_of_isSuccLimit hβ).not_gt⟩, hp⟩
  have h1 : (1 : Set.Icc (0 : ℝ) 1) ∈ V := hV_univ ▸ mem_univ _
  rw [Set.mem_ofPred_eq] at h1
  norm_num at h1

/-- Concrete chaotic witness on `[0, 1]`: the tent map is `IsSensitiveStar`, `ω`-sensitive, and
has empty `ω`-equicontinuous set. -/
theorem exists_isSensitiveStar_and_isLambdaSensitive_Icc :
    ∃ (seq : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
      (f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1),
      IsTransfiniteSystem seq f ∧ IsSensitiveStar f ∧ IsLambdaSensitive seq f ω ∧
      transfiniteEquicontinuousSet seq f ω = ∅ := by
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨min (2 * x.1) (2 * (1 - x.1)), le_min (by linarith [x.2.1]) (by linarith [x.2.2]), by
      by_cases hx : x.1 ≤ 1 / 2
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)⟩
  let seq : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun _ ↦ f
  have hf_cont : Continuous f := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).min
      (continuous_const.mul (continuous_const.sub continuous_subtype_val))) _
  have hf : IsFinitelyConvergent seq f := isFinitelyConvergent_iff.mpr fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩
  have htent : ∀ m : ℕ, ∀ k : ℕ, (hk : k ≤ 2 ^ (m + 1)) →
      (f^[m + 1] ⟨(k : ℝ) / 2 ^ (m + 1), by positivity,
        div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)⟩).1 =
        if Even k then 0 else 1 := by
    intro m; induction m with
    | zero =>
      intro k hk
      rcases k with _ | _ | _ | k
      · simp [f]
      · simp [f]; norm_num
      · simp [f]
      · omega
    | succ m ih =>
      intro k hk
      rw [Function.iterate_succ_apply]
      have h2m : (2 : ℝ) ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
      by_cases hle : k ≤ 2 ^ (m + 1)
      · have hval : (f ⟨(k : ℝ) / 2 ^ (m + 1 + 1), by positivity,
            div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)⟩).1 =
            (k : ℝ) / 2 ^ (m + 1) := by
          have hleR : (k : ℝ) ≤ 2 ^ (m + 1) := by exact_mod_cast hle
          have hhalf : (k : ℝ) / (2 * 2 ^ (m + 1)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          simp only [f]
          rw [min_eq_left (by rw [h2m]; linarith)]
          rw [h2m]; field_simp
        have harg : f ⟨(k : ℝ) / 2 ^ (m + 1 + 1), by positivity,
            div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)⟩ =
            ⟨(k : ℝ) / 2 ^ (m + 1), by positivity,
              div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity)⟩ := Subtype.ext hval
        rw [harg]; exact ih k hle
      · have hlt : 2 ^ (m + 1) < k := Nat.lt_of_not_ge hle
        have hsub_le : 2 ^ (m + 1 + 1) - k ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
        have hval : (f ⟨(k : ℝ) / 2 ^ (m + 1 + 1), by positivity,
            div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)⟩).1 =
            ((2 ^ (m + 1 + 1) - k : ℕ) : ℝ) / 2 ^ (m + 1) := by
          have hltR : (2 : ℝ) ^ (m + 1) ≤ k := by exact_mod_cast hlt.le
          have hhalf : 1 / 2 ≤ (k : ℝ) / (2 * 2 ^ (m + 1)) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
          simp only [f]
          rw [min_eq_right (by rw [h2m]; linarith)]
          rw [Nat.cast_sub hk, Nat.cast_pow, Nat.cast_ofNat, h2m]; field_simp
        have harg : f ⟨(k : ℝ) / 2 ^ (m + 1 + 1), by positivity,
            div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)⟩ =
            ⟨((2 ^ (m + 1 + 1) - k : ℕ) : ℝ) / 2 ^ (m + 1), by positivity,
              div_le_one_of_le₀ (by exact_mod_cast hsub_le) (by positivity)⟩ := Subtype.ext hval
        rw [harg, ih (2 ^ (m + 1 + 1) - k) hsub_le]
        have hev : Even (2 ^ (m + 1 + 1) - k) ↔ Even k := by
          have hp2 : Even (2 ^ (m + 1 + 1)) := even_two.pow_of_ne_zero (Nat.succ_ne_zero _)
          exact Nat.even_sub hk |>.trans (by simp [hp2])
        simp [hev]
  have hsens : IsSensitiveStar f := by
    rw [isSensitiveStar_iff]
    refine ⟨1, zero_lt_one, fun x δ hδ ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    let N := 2 ^ (m + 1)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    have hinv : (1 : ℝ) / (2 : ℝ) ^ (m + 1) < δ := by
      have hm' : (1 : ℝ) / (2 : ℝ) ^ m < δ := by simpa [one_div, inv_pow] using hm
      exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.le_succ m))) hm'
    let k := min (N - 1) ⌊x.1 * (2 : ℝ) ^ (m + 1)⌋₊
    have hk1 : k + 1 ≤ N := by
      have hN : 1 ≤ N := Nat.one_le_pow _ _ (by decide)
      have hle := min_le_left (N - 1) ⌊x.1 * (2 : ℝ) ^ (m + 1)⌋₊
      omega
    have hk0 : k ≤ N := Nat.le_of_succ_le hk1
    let y₁ : Set.Icc (0 : ℝ) 1 := ⟨(k : ℝ) / 2 ^ (m + 1), by positivity,
      div_le_one_of_le₀ (by exact_mod_cast hk0) (by positivity)⟩
    let y₂ : Set.Icc (0 : ℝ) 1 := ⟨((k + 1 : ℕ) : ℝ) / 2 ^ (m + 1), by positivity,
      div_le_one_of_le₀ (by exact_mod_cast hk1) (by positivity)⟩
    have hy1_le : y₁.1 ≤ x.1 := by
      change (k : ℝ) / 2 ^ (m + 1) ≤ x.1
      rw [div_le_iff₀ hpow_pos]
      dsimp [k]
      by_cases hfl : ⌊x.1 * (2 : ℝ) ^ (m + 1)⌋₊ ≤ N - 1
      · rw [min_eq_right hfl]; exact Nat.floor_le (mul_nonneg x.2.1 hpow_pos.le)
      · rw [min_eq_left (Nat.le_of_not_ge hfl)]
        have hN_le : (N : ℝ) ≤ x.1 * (2 : ℝ) ^ (m + 1) := by
          have : N ≤ ⌊x.1 * (2 : ℝ) ^ (m + 1)⌋₊ := by omega
          exact (Nat.cast_le.mpr this).trans (Nat.floor_le (mul_nonneg x.2.1 hpow_pos.le))
        exact (Nat.cast_le.mpr (Nat.sub_le N 1)).trans hN_le
    have hy2_ge : x.1 ≤ y₂.1 := by
      change x.1 ≤ ((k + 1 : ℕ) : ℝ) / 2 ^ (m + 1)
      rw [le_div_iff₀ hpow_pos]
      dsimp [k]
      by_cases hfl : ⌊x.1 * (2 : ℝ) ^ (m + 1)⌋₊ ≤ N - 1
      · rw [min_eq_right hfl, Nat.cast_add, Nat.cast_one]
        exact (Nat.lt_floor_add_one _).le
      · rw [min_eq_left (Nat.le_of_not_ge hfl), show N - 1 + 1 = N from
          Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
        simpa [N] using mul_le_of_le_one_left hpow_pos.le x.2.2
    have hwidth : y₂.1 - y₁.1 = 1 / (2 : ℝ) ^ (m + 1) := by
      change ((k + 1 : ℕ) : ℝ) / 2 ^ (m + 1) - (k : ℝ) / 2 ^ (m + 1) = 1 / 2 ^ (m + 1)
      rw [Nat.cast_add, Nat.cast_one]; ring
    have hd1 : dist x y₁ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy1_le)]
      linarith
    have hd2 : dist x y₂ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy2_ge)]
      linarith
    refine ⟨y₁, y₂, hd1, hd2, m + 1, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, htent m k hk0, htent m (k + 1) hk1]
    by_cases hev : Even k
    · have hodd : ¬ Even (k + 1) := (Nat.even_add_one.mp · |> absurd hev)
      simp [hev, hodd]
    · have hev1 : Even (k + 1) := Nat.even_add_one.mpr hev
      simp [hev, hev1]
  have hls : IsLambdaSensitive seq f ω :=
    (isLambdaSensitive_omega0_iff_isSensitiveStar hf).mpr hsens
  refine ⟨seq, f, isTransfiniteSystem_iff.mpr ⟨hf_cont, hf⟩, hsens, hls,
    eq_empty_of_forall_notMem fun x hx ↦ ?_⟩
  exact not_isLambdaSensitive_of_isLambdaEquicontinuousAt
    (by rw [transfiniteDomain_omega0 hf]; trivial)
    (mem_transfiniteEquicontinuousSet_iff.mp hx) hls

end Witnesses

end Dynamics
