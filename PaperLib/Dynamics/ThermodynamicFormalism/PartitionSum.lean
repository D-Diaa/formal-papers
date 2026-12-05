module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Dynamics.TopologicalEntropy.NetEntropy

import PaperLib.Dynamics.BirkhoffSum.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Dynamics.TopologicalEntropy.Subset

/-!
# Dynamical Spanning Subsets, Partition Sums, and Net–Spanning Submultiplicativity

This module introduces `(U, n)`-dynamical spanning subsets (`Dynamics.IsDynSpanningOf`),
separated-net and spanning partition sums (`Dynamics.netPartitionSum`, `Dynamics.spanPartitionSum`),
and entourage/uniform-space Bowen–Walters topological pressures (`Dynamics.topologicalPressure`,
`Dynamics.topologicalPressureInf`, `Dynamics.spanTopologicalPressure`,
`Dynamics.spanTopologicalPressureInf`), establishing exact entropy recovery at zero potential,
net–spanning equivalence, spanning submultiplicativity.

## Main declarations

- `Dynamics.IsDynSpanningOf`, `Dynamics.netPartitionSum`, `Dynamics.spanPartitionSum`:
  `(U, n)`-spanning subsets and potential-weighted separated and spanning partition sums in `ℝ≥0∞`.
- `Dynamics.netPressureEntourage`, `Dynamics.netPressureInfEntourage`,
  `Dynamics.spanPressureEntourage`, `Dynamics.spanPressureInfEntourage`,
  `Dynamics.topologicalPressure`, `Dynamics.topologicalPressureInf`,
  `Dynamics.spanTopologicalPressure`, `Dynamics.spanTopologicalPressureInf`: pressures in `EReal`.
- `Dynamics.netPartitionSum_zero`, `Dynamics.topologicalPressure_zero`,
  `Dynamics.topologicalPressureInf_zero`: exact entropy recovery at zero potential.
- `Dynamics.spanPartitionSum_comp_le_netPartitionSum`,
  `Dynamics.netPartitionSum_le_exp_mul_spanPartitionSum`,
  `Dynamics.topologicalPressure_eq_spanTopologicalPressure`,
  `Dynamics.topologicalPressureInf_eq_spanTopologicalPressureInf`: net–spanning equivalence.
- `Dynamics.spanPartitionSum_mul_le_exp_mul_pow`: submultiplicativity of spanning partition sums.
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Finset Function Set UniformSpace
open scoped Topology Uniformity SetRel NNReal

namespace Dynamics

section Helpers

/-- If `a ≤ b + ε` in `EReal` for every real `ε > 0`, then `a ≤ b`. -/
theorem ereal_le_of_forall_pos_le_add {a b : EReal}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + (ε : EReal)) : a ≤ b := by
  induction b with
  | top => exact le_top
  | bot => simpa using h 1 one_pos
  | coe r =>
    induction a with
    | bot => exact bot_le
    | top =>
      have h1 := h 1 one_pos
      rw [← EReal.coe_add] at h1
      exact absurd h1 (not_le_of_gt (EReal.coe_lt_top _))
    | coe s =>
      rw [EReal.coe_le_coe_iff]
      exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (by simpa using h ε hε)

private lemma birkhoffSum_mul_eq_sum_fin {X : Type*} (T : X → X) (φ : X → ℝ) (m k : ℕ) (x : X) :
    birkhoffSum T φ (m * k) x = ∑ j : Fin k, birkhoffSum T φ m (T^[m * (j : ℕ)] x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, birkhoffSum_add_right_apply, ih, Fin.sum_univ_castSucc]
    simp

/-- A real-valued function uniformly continuous on `F` has oscillation at most `ε` on `F` along
some entourage `W ∈ 𝓤 X` for every `ε > 0`. -/
theorem exists_mem_uniformity_osc_on {X : Type*} [UniformSpace X] {φ : X → ℝ} {F : Set X}
    (hφ : UniformContinuousOn φ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓤 X, ∀ ⦃x y⦄, x ∈ F → y ∈ F → (x, y) ∈ W → |φ x - φ y| ≤ ε := by
  have hE : {p : ℝ × ℝ | dist p.1 p.2 < ε} ∈ 𝓤 ℝ := Metric.dist_mem_uniformity hε
  have hmem := Filter.tendsto_def.mp hφ _ hE
  rw [Filter.mem_inf_principal] at hmem
  refine ⟨_, hmem, fun x y hx hy hxy ↦ ?_⟩
  have hd : dist (φ x) (φ y) < ε := hxy ⟨hx, hy⟩
  rw [Real.dist_eq] at hd
  exact hd.le

private lemma exists_mem_uniformity_osc {X : Type*} [UniformSpace X] {φ : X → ℝ}
    (hφ : UniformContinuous φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓤 X, ∀ ⦃x y⦄, (x, y) ∈ W → |φ x - φ y| ≤ ε := by
  obtain ⟨W, hW, hosc⟩ := exists_mem_uniformity_osc_on (F := univ) hφ.uniformContinuousOn hε
  exact ⟨W, hW, fun x y hxy ↦ hosc (Set.mem_univ x) (Set.mem_univ y) hxy⟩

private lemma finset_sum_image_le_ennreal {α β : Type*} [DecidableEq β] (s : Finset α)
    (g : α → β) (f : β → ℝ≥0∞) : ∑ y ∈ s.image g, f y ≤ ∑ x ∈ s, f (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      exact ih.trans (self_le_add_left _ _)
    · rw [Finset.sum_insert hmem]
      exact add_le_add_right ih _

end Helpers

/-! ### Dynamical spanning subsets, partition sums, and pressures -/

section Definitions

variable {X : Type*}

/-- A subset `s ⊆ X` is a `(U, n)`-dynamical spanning subset of `F` if `s ⊆ F` and `s` is a
`(U, n)`-dynamical cover of `F`. -/
def IsDynSpanningOf (T : X → X) (F : Set X) (U : SetRel X X) (n : ℕ) (s : Set X) : Prop :=
  s ⊆ F ∧ IsDynCoverOf T F U n s

/-- Definitional unfolding of `IsDynSpanningOf`. -/
theorem isDynSpanningOf_def (T : X → X) (F : Set X) (U : SetRel X X) (n : ℕ) (s : Set X) :
    IsDynSpanningOf T F U n s = (s ⊆ F ∧ IsDynCoverOf T F U n s) := rfl

/-- Characterization of `(U, n)`-dynamical spanning subsets of `F`. -/
@[simp, grind =] theorem isDynSpanningOf_iff {T : X → X} {F : Set X} {U : SetRel X X} {n : ℕ}
    {s : Set X} : IsDynSpanningOf T F U n s ↔ s ⊆ F ∧ IsDynCoverOf T F U n s := Iff.rfl

/-- The empty set is a `(U, n)`-dynamical spanning subset of the empty set. -/
theorem isDynSpanningOf_empty (T : X → X) (U : SetRel X X) (n : ℕ) :
    IsDynSpanningOf T ∅ U n ∅ := ⟨Subset.rfl, isDynCoverOf_empty⟩

/-- Any singleton `{x}` with `x ∈ F` is a `(U, 0)`-dynamical spanning subset of `F`. -/
theorem isDynSpanningOf_singleton_zero (T : X → X) {F : Set X} (U : SetRel X X) {x : X}
    (hx : x ∈ F) : IsDynSpanningOf T F U 0 {x} :=
  ⟨singleton_subset_iff.mpr hx, isDynCoverOf_zero T F U (singleton_nonempty x)⟩

/-- Enlarging the entourage `U` preserves `(U, n)`-spanning subsets of `F`. -/
theorem IsDynSpanningOf.of_entourage_subset {T : X → X} {F s : Set X} {U V : SetRel X X} {n : ℕ}
    (hUV : U ⊆ V) (hs : IsDynSpanningOf T F U n s) : IsDynSpanningOf T F V n s :=
  ⟨hs.1, hs.2.of_entourage_subset hUV⟩

/-- Reducing the horizon `m ≤ n` preserves `(U, n)`-spanning subsets of `F`. -/
theorem IsDynSpanningOf.of_le {T : X → X} {F s : Set X} {U : SetRel X X} {m n : ℕ} (hmn : m ≤ n)
    (hs : IsDynSpanningOf T F U n s) : IsDynSpanningOf T F U m s :=
  ⟨hs.1, hs.2.of_le hmn⟩

/-- If `F` is nonempty, every `(U, n)`-dynamical spanning subset of `F` is nonempty. -/
theorem IsDynSpanningOf.nonempty {T : X → X} {F s : Set X} {U : SetRel X X} {n : ℕ}
    (hF : F.Nonempty) (hs : IsDynSpanningOf T F U n s) : s.Nonempty :=
  hs.2.nonempty hF

/-- On any nontrivial carrier `X`, there exist `F`, `U`, a nonempty `(U, 1)`-spanning subset `s`,
and a nonempty subset `t ⊆ F` that fails to be `(U, 1)`-spanning. -/
theorem exists_isDynSpanningOf_and_not_isDynSpanningOf [Nontrivial X] (T : X → X) :
    ∃ (F : Set X) (U : SetRel X X) (s t : Set X),
      s.Nonempty ∧ t.Nonempty ∧ t ⊆ F ∧ IsDynSpanningOf T F U 1 s ∧
        ¬ IsDynSpanningOf T F U 1 t := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  refine ⟨univ, SetRel.id, univ, {x}, ⟨x, Set.mem_univ x⟩, singleton_nonempty x, subset_univ _,
    ⟨Subset.rfl, fun z _ ↦ ⟨z, Set.mem_univ z, by simp [dynEntourage_one]⟩⟩, ?_⟩
  rintro ⟨_, hcov⟩
  obtain ⟨z, hz, hyz⟩ := hcov (Set.mem_univ y)
  rw [mem_singleton_iff] at hz; subst hz
  rw [dynEntourage_one, SetRel.mem_id] at hyz
  exact hxy hyz.symm

/-- The `(U, n)`-separated net partition sum `Z_n^net(T, φ, F, U)` in `ℝ≥0∞`. -/
noncomputable def netPartitionSum (T : X → X) (φ : X → ℝ) (F : Set X) (U : SetRel X X)
    (n : ℕ) : ℝ≥0∞ :=
  ⨆ (s : Finset X) (_ : IsDynNetIn T F U n (s : Set X)),
    ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x))

/-- The `(U, n)`-spanning partition sum `Z_n^span(T, φ, F, U)` in `ℝ≥0∞`. -/
noncomputable def spanPartitionSum (T : X → X) (φ : X → ℝ) (F : Set X) (U : SetRel X X)
    (n : ℕ) : ℝ≥0∞ :=
  ⨅ (s : Finset X) (_ : IsDynSpanningOf T F U n (s : Set X)),
    ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x))

/-- Definitional unfolding of `netPartitionSum`. -/
theorem netPartitionSum_def (T : X → X) (φ : X → ℝ) (F : Set X) (U : SetRel X X) (n : ℕ) :
    netPartitionSum T φ F U n = ⨆ (s : Finset X) (_ : IsDynNetIn T F U n (s : Set X)),
      ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) := rfl

/-- Definitional unfolding of `spanPartitionSum`. -/
theorem spanPartitionSum_def (T : X → X) (φ : X → ℝ) (F : Set X) (U : SetRel X X) (n : ℕ) :
    spanPartitionSum T φ F U n = ⨅ (s : Finset X) (_ : IsDynSpanningOf T F U n (s : Set X)),
      ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) := rfl

/-- Every finite `(U, n)`-dynamical net in `F` bounds `netPartitionSum T φ F U n` from below. -/
theorem le_netPartitionSum_of_isDynNetIn {T : X → X} {φ : X → ℝ} {F : Set X} {U : SetRel X X}
    {n : ℕ} {s : Finset X} (hs : IsDynNetIn T F U n (s : Set X)) :
    ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) ≤ netPartitionSum T φ F U n :=
  le_iSup₂ (f := fun (s : Finset X) (_ : IsDynNetIn T F U n (s : Set X)) ↦
    ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x))) s hs

/-- Every finite `(U, n)`-dynamical spanning subset of `F` bounds `spanPartitionSum T φ F U n`
from above. -/
theorem spanPartitionSum_le_of_isDynSpanningOf {T : X → X} {φ : X → ℝ} {F : Set X}
    {U : SetRel X X} {n : ℕ} {s : Finset X} (hs : IsDynSpanningOf T F U n (s : Set X)) :
    spanPartitionSum T φ F U n ≤ ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) :=
  iInf₂_le (f := fun (s : Finset X) (_ : IsDynSpanningOf T F U n (s : Set X)) ↦
    ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x))) s hs

/-- The net partition sum of the empty set is `0`. -/
@[simp] theorem netPartitionSum_empty (T : X → X) (φ : X → ℝ) (U : SetRel X X) (n : ℕ) :
    netPartitionSum T φ ∅ U n = 0 := by
  rw [netPartitionSum, ← bot_eq_zero, iSup₂_eq_bot]
  exact fun s hs ↦ by simp [Finset.coe_eq_empty.mp (subset_empty_iff.mp hs.1)]

/-- The spanning partition sum of the empty set is `0`. -/
@[simp] theorem spanPartitionSum_empty (T : X → X) (φ : X → ℝ) (U : SetRel X X) (n : ℕ) :
    spanPartitionSum T φ ∅ U n = 0 := by
  rw [← nonpos_iff_eq_zero]
  simpa using spanPartitionSum_le_of_isDynSpanningOf (φ := φ) (s := ∅) (by simp)

/-- Singleton lower bound on `netPartitionSum` for `x ∈ F`. -/
theorem exp_birkhoffSum_le_netPartitionSum {T : X → X} (φ : X → ℝ) {F : Set X} (U : SetRel X X)
    (n : ℕ) {x : X} (hx : x ∈ F) :
    ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) ≤ netPartitionSum T φ F U n := by
  simpa using le_netPartitionSum_of_isDynNetIn (s := {x})
    (by simpa using isDynNetIn_singleton T U n hx)

/-- If `F` is nonempty, `netPartitionSum T φ F U n` is strictly positive for all `U` and `n`. -/
theorem netPartitionSum_pos {T : X → X} (φ : X → ℝ) {F : Set X} (U : SetRel X X) (n : ℕ)
    (hF : F.Nonempty) : 0 < netPartitionSum T φ F U n := by
  obtain ⟨x, hx⟩ := hF
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le
    (exp_birkhoffSum_le_netPartitionSum φ U n hx)

/-- Subset monotonicity of `netPartitionSum`. -/
theorem netPartitionSum_mono_subset {T : X → X} {φ : X → ℝ} {F₁ F₂ : Set X} {U : SetRel X X}
    {n : ℕ} (hF : F₁ ⊆ F₂) : netPartitionSum T φ F₁ U n ≤ netPartitionSum T φ F₂ U n :=
  biSup_mono fun _ hs ↦ hs.monotone_subset hF

/-- Upper entourage separated-net pressure `P̄^net(T, φ, F, U)` in `EReal`. -/
noncomputable def netPressureEntourage (T : X → X) (φ : X → ℝ) (F : Set X)
    (U : SetRel X X) : EReal := ExpGrowth.expGrowthSup (netPartitionSum T φ F U)

/-- Lower entourage separated-net pressure `P̲^net(T, φ, F, U)` in `EReal`. -/
noncomputable def netPressureInfEntourage (T : X → X) (φ : X → ℝ) (F : Set X)
    (U : SetRel X X) : EReal := ExpGrowth.expGrowthInf (netPartitionSum T φ F U)

/-- Upper entourage spanning pressure `P̄^span(T, φ, F, U)` in `EReal`. -/
noncomputable def spanPressureEntourage (T : X → X) (φ : X → ℝ) (F : Set X)
    (U : SetRel X X) : EReal := ExpGrowth.expGrowthSup (spanPartitionSum T φ F U)

/-- Lower entourage spanning pressure `P̲^span(T, φ, F, U)` in `EReal`. -/
noncomputable def spanPressureInfEntourage (T : X → X) (φ : X → ℝ) (F : Set X)
    (U : SetRel X X) : EReal := ExpGrowth.expGrowthInf (spanPartitionSum T φ F U)

/-- Definitional unfolding of `netPressureEntourage`. -/
theorem netPressureEntourage_def (T : X → X) (φ : X → ℝ) (F : Set X) (U : SetRel X X) :
    netPressureEntourage T φ F U = ExpGrowth.expGrowthSup (netPartitionSum T φ F U) := rfl

/-- Definitional unfolding of `netPressureInfEntourage`. -/
theorem netPressureInfEntourage_def (T : X → X) (φ : X → ℝ) (F : Set X) (U : SetRel X X) :
    netPressureInfEntourage T φ F U = ExpGrowth.expGrowthInf (netPartitionSum T φ F U) := rfl

/-- Definitional unfolding of `spanPressureEntourage`. -/
theorem spanPressureEntourage_def (T : X → X) (φ : X → ℝ) (F : Set X) (U : SetRel X X) :
    spanPressureEntourage T φ F U = ExpGrowth.expGrowthSup (spanPartitionSum T φ F U) := rfl

/-- Definitional unfolding of `spanPressureInfEntourage`. -/
theorem spanPressureInfEntourage_def (T : X → X) (φ : X → ℝ) (F : Set X) (U : SetRel X X) :
    spanPressureInfEntourage T φ F U = ExpGrowth.expGrowthInf (spanPartitionSum T φ F U) := rfl

/-- Lower entourage net pressure is bounded above by upper entourage net pressure. -/
theorem netPressureInfEntourage_le_netPressureEntourage (T : X → X) (φ : X → ℝ) (F : Set X)
    (U : SetRel X X) : netPressureInfEntourage T φ F U ≤ netPressureEntourage T φ F U :=
  expGrowthInf_le_expGrowthSup

/-- Lower entourage spanning pressure is bounded above by upper entourage spanning pressure. -/
theorem spanPressureInfEntourage_le_spanPressureEntourage (T : X → X) (φ : X → ℝ) (F : Set X)
    (U : SetRel X X) : spanPressureInfEntourage T φ F U ≤ spanPressureEntourage T φ F U :=
  expGrowthInf_le_expGrowthSup

/-- Upper entourage net pressure of the empty set is `⊥`. -/
@[simp] theorem netPressureEntourage_empty (T : X → X) (φ : X → ℝ) (U : SetRel X X) :
    netPressureEntourage T φ ∅ U = ⊥ :=
  expGrowthSup_zero ▸ congrArg expGrowthSup (funext (netPartitionSum_empty T φ U))

/-- Lower entourage net pressure of the empty set is `⊥`. -/
@[simp] theorem netPressureInfEntourage_empty (T : X → X) (φ : X → ℝ) (U : SetRel X X) :
    netPressureInfEntourage T φ ∅ U = ⊥ :=
  eq_bot_mono (netPressureInfEntourage_le_netPressureEntourage T φ ∅ U)
    (netPressureEntourage_empty T φ U)

/-- Upper entourage spanning pressure of the empty set is `⊥`. -/
@[simp] theorem spanPressureEntourage_empty (T : X → X) (φ : X → ℝ) (U : SetRel X X) :
    spanPressureEntourage T φ ∅ U = ⊥ :=
  expGrowthSup_zero ▸ congrArg expGrowthSup (funext (spanPartitionSum_empty T φ U))

/-- Lower entourage spanning pressure of the empty set is `⊥`. -/
@[simp] theorem spanPressureInfEntourage_empty (T : X → X) (φ : X → ℝ) (U : SetRel X X) :
    spanPressureInfEntourage T φ ∅ U = ⊥ :=
  eq_bot_mono (spanPressureInfEntourage_le_spanPressureEntourage T φ ∅ U)
    (spanPressureEntourage_empty T φ U)

/-- Upper Bowen–Walters topological pressure `P(T, φ, F)` via separated dynamical nets. -/
noncomputable def topologicalPressure [UniformSpace X] (T : X → X) (φ : X → ℝ)
    (F : Set X) : EReal := ⨆ U ∈ 𝓤 X, netPressureEntourage T φ F U

/-- Lower Bowen–Walters topological pressure `P̲(T, φ, F)` via separated dynamical nets. -/
noncomputable def topologicalPressureInf [UniformSpace X] (T : X → X) (φ : X → ℝ)
    (F : Set X) : EReal := ⨆ U ∈ 𝓤 X, netPressureInfEntourage T φ F U

/-- Upper spanning topological pressure `P^span(T, φ, F)`. -/
noncomputable def spanTopologicalPressure [UniformSpace X] (T : X → X) (φ : X → ℝ)
    (F : Set X) : EReal := ⨆ U ∈ 𝓤 X, spanPressureEntourage T φ F U

/-- Lower spanning topological pressure `P̲^span(T, φ, F)`. -/
noncomputable def spanTopologicalPressureInf [UniformSpace X] (T : X → X) (φ : X → ℝ)
    (F : Set X) : EReal := ⨆ U ∈ 𝓤 X, spanPressureInfEntourage T φ F U

/-- Definitional unfolding of `topologicalPressure`. -/
theorem topologicalPressure_def [UniformSpace X] (T : X → X) (φ : X → ℝ) (F : Set X) :
    topologicalPressure T φ F = ⨆ U ∈ 𝓤 X, netPressureEntourage T φ F U := rfl

/-- Definitional unfolding of `topologicalPressureInf`. -/
theorem topologicalPressureInf_def [UniformSpace X] (T : X → X) (φ : X → ℝ) (F : Set X) :
    topologicalPressureInf T φ F = ⨆ U ∈ 𝓤 X, netPressureInfEntourage T φ F U := rfl

/-- Definitional unfolding of `spanTopologicalPressure`. -/
theorem spanTopologicalPressure_def [UniformSpace X] (T : X → X) (φ : X → ℝ) (F : Set X) :
    spanTopologicalPressure T φ F = ⨆ U ∈ 𝓤 X, spanPressureEntourage T φ F U := rfl

/-- Definitional unfolding of `spanTopologicalPressureInf`. -/
theorem spanTopologicalPressureInf_def [UniformSpace X] (T : X → X) (φ : X → ℝ) (F : Set X) :
    spanTopologicalPressureInf T φ F = ⨆ U ∈ 𝓤 X, spanPressureInfEntourage T φ F U := rfl

/-- Upper topological pressure of the empty set is `⊥`. -/
@[simp] theorem topologicalPressure_empty [UniformSpace X] (T : X → X) (φ : X → ℝ) :
    topologicalPressure T φ ∅ = ⊥ := by simp [topologicalPressure]

/-- Lower topological pressure of the empty set is `⊥`. -/
@[simp] theorem topologicalPressureInf_empty [UniformSpace X] (T : X → X) (φ : X → ℝ) :
    topologicalPressureInf T φ ∅ = ⊥ := by simp [topologicalPressureInf]

/-- Upper spanning topological pressure of the empty set is `⊥`. -/
@[simp] theorem spanTopologicalPressure_empty [UniformSpace X] (T : X → X) (φ : X → ℝ) :
    spanTopologicalPressure T φ ∅ = ⊥ := by simp [spanTopologicalPressure]

/-- Lower spanning topological pressure of the empty set is `⊥`. -/
@[simp] theorem spanTopologicalPressureInf_empty [UniformSpace X] (T : X → X) (φ : X → ℝ) :
    spanTopologicalPressureInf T φ ∅ = ⊥ := by simp [spanTopologicalPressureInf]

/-- Any entourage `U ∈ 𝓤 X` bounds `topologicalPressure` below by `netPressureEntourage`. -/
theorem netPressureEntourage_le_topologicalPressure [UniformSpace X] (T : X → X) (φ : X → ℝ)
    (F : Set X) {U : SetRel X X} (hU : U ∈ 𝓤 X) :
    netPressureEntourage T φ F U ≤ topologicalPressure T φ F :=
  le_iSup₂ (f := fun (U : SetRel X X) (_ : U ∈ 𝓤 X) ↦ netPressureEntourage T φ F U) U hU

/-- Any entourage `U ∈ 𝓤 X` bounds `topologicalPressureInf` below by `netPressureInfEntourage`. -/
theorem netPressureInfEntourage_le_topologicalPressureInf [UniformSpace X] (T : X → X) (φ : X → ℝ)
    (F : Set X) {U : SetRel X X} (hU : U ∈ 𝓤 X) :
    netPressureInfEntourage T φ F U ≤ topologicalPressureInf T φ F :=
  le_iSup₂ (f := fun (U : SetRel X X) (_ : U ∈ 𝓤 X) ↦ netPressureInfEntourage T φ F U) U hU

/-- Any entourage `U ∈ 𝓤 X` bounds `spanTopologicalPressure` below by `spanPressureEntourage`. -/
theorem spanPressureEntourage_le_spanTopologicalPressure [UniformSpace X] (T : X → X) (φ : X → ℝ)
    (F : Set X) {U : SetRel X X} (hU : U ∈ 𝓤 X) :
    spanPressureEntourage T φ F U ≤ spanTopologicalPressure T φ F :=
  le_iSup₂ (f := fun (U : SetRel X X) (_ : U ∈ 𝓤 X) ↦ spanPressureEntourage T φ F U) U hU

/-- Any entourage `U ∈ 𝓤 X` bounds `spanTopologicalPressureInf` below by
`spanPressureInfEntourage`. -/
theorem spanPressureInfEntourage_le_spanTopologicalPressureInf [UniformSpace X] (T : X → X)
    (φ : X → ℝ) (F : Set X) {U : SetRel X X} (hU : U ∈ 𝓤 X) :
    spanPressureInfEntourage T φ F U ≤ spanTopologicalPressureInf T φ F :=
  le_iSup₂ (f := fun (U : SetRel X X) (_ : U ∈ 𝓤 X) ↦ spanPressureInfEntourage T φ F U) U hU

/-- Lower topological pressure is bounded above by upper topological pressure. -/
theorem topologicalPressureInf_le_topologicalPressure [UniformSpace X] (T : X → X) (φ : X → ℝ)
    (F : Set X) : topologicalPressureInf T φ F ≤ topologicalPressure T φ F :=
  iSup₂_mono fun U _ ↦ netPressureInfEntourage_le_netPressureEntourage T φ F U

/-- Lower spanning topological pressure is bounded above by upper spanning topological pressure. -/
theorem spanTopologicalPressureInf_le_spanTopologicalPressure [UniformSpace X] (T : X → X)
    (φ : X → ℝ) (F : Set X) : spanTopologicalPressureInf T φ F ≤ spanTopologicalPressure T φ F :=
  iSup₂_mono fun U _ ↦ spanPressureInfEntourage_le_spanPressureEntourage T φ F U

/-- Singleton orbit lower bound on `netPressureInfEntourage`. -/
theorem coe_le_netPressureInfEntourage_of_orbit_le {T : X → X} {φ : X → ℝ} {F : Set X}
    (U : SetRel X X) {m : ℝ} {x₀ : X} (hx₀ : x₀ ∈ F)
    (horb : ∀ n : ℕ, (n : ℝ) * m ≤ birkhoffSum T φ n x₀) :
    (m : EReal) ≤ netPressureInfEntourage T φ F U := by
  refine Eventually.le_expGrowthInf (Eventually.of_forall fun n ↦ ?_)
  have h1 : EReal.exp ((m : EReal) * (n : EReal)) = ENNReal.ofReal (Real.exp ((n : ℝ) * m)) := by
    rw [← EReal.coe_natCast, ← EReal.coe_mul, mul_comm m (n : ℝ), EReal.exp_coe]
  rw [h1]
  exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (horb n))).trans
    (exp_birkhoffSum_le_netPartitionSum φ U n hx₀)

/-- On a nonempty `T`-invariant subset `F` where `m ≤ φ x` for all `x ∈ F`, the lower topological
pressure is at least `m`. -/
theorem coe_le_topologicalPressureInf_of_mapsTo [UniformSpace X] {T : X → X} {φ : X → ℝ}
    {F : Set X} {m : ℝ} (hF : F.Nonempty) (hT : MapsTo T F F) (hm : ∀ x ∈ F, m ≤ φ x) :
    (m : EReal) ≤ topologicalPressureInf T φ F := by
  obtain ⟨x₀, hx₀⟩ := hF
  refine (coe_le_netPressureInfEntourage_of_orbit_le univ hx₀ fun n ↦ ?_).trans
    (netPressureInfEntourage_le_topologicalPressureInf T φ F univ_mem)
  simpa [_root_.nsmul_eq_mul] using
    nsmul_le_birkhoffSum_of_forall_le (n := n) (b := m) fun k _ ↦ hm _ (hT.iterate k hx₀)

/-- On a nonempty subset `F` with a global lower bound `∀ x, m ≤ φ x`, the lower topological
pressure is at least `m`. -/
theorem coe_le_topologicalPressureInf_of_forall_le [UniformSpace X] {T : X → X} {φ : X → ℝ}
    {F : Set X} {m : ℝ} (hF : F.Nonempty) (hm : ∀ x, m ≤ φ x) :
    (m : EReal) ≤ topologicalPressureInf T φ F := by
  obtain ⟨x₀, hx₀⟩ := hF
  refine (coe_le_netPressureInfEntourage_of_orbit_le univ hx₀ fun n ↦ ?_).trans
    (netPressureInfEntourage_le_topologicalPressureInf T φ F univ_mem)
  simpa [_root_.nsmul_eq_mul] using
    nsmul_le_birkhoffSum_of_forall_le (n := n) (b := m) fun k _ ↦ hm (T^[k] x₀)

end Definitions

/-! ### Entropy specialization and net–spanning equivalence -/

section NetSpanEquivalence

variable {X : Type*}

/-- At zero potential `φ = 0`, `netPartitionSum` equals `(netMaxcard T F U n).toENNReal`. -/
@[simp]
theorem netPartitionSum_zero (T : X → X) (F : Set X) (U : SetRel X X) (n : ℕ) :
    netPartitionSum T 0 F U n = (netMaxcard T F U n).toENNReal := by
  have hb : ∀ x, birkhoffSum T (0 : X → ℝ) n x = 0 := fun x ↦ by simp [birkhoffSum]
  simp [netPartitionSum, netMaxcard, hb, ENat.toENNReal_iSup]

/-- At zero potential `φ = 0`, upper entourage net pressure recovers `netEntropyEntourage`. -/
@[simp]
theorem netPressureEntourage_zero (T : X → X) (F : Set X) (U : SetRel X X) :
    netPressureEntourage T 0 F U = netEntropyEntourage T F U := by
  simp_rw [netPressureEntourage, netEntropyEntourage, ← netPartitionSum_zero]

/-- At zero potential `φ = 0`, lower entourage net pressure recovers `netEntropyInfEntourage`. -/
@[simp]
theorem netPressureInfEntourage_zero (T : X → X) (F : Set X) (U : SetRel X X) :
    netPressureInfEntourage T 0 F U = netEntropyInfEntourage T F U := by
  simp_rw [netPressureInfEntourage, netEntropyInfEntourage, ← netPartitionSum_zero]

/-- At zero potential `φ = 0`, upper topological pressure recovers `coverEntropy T F`. -/
@[simp]
theorem topologicalPressure_zero [UniformSpace X] (T : X → X) (F : Set X) :
    topologicalPressure T 0 F = coverEntropy T F := by
  rw [topologicalPressure, coverEntropy_eq_iSup_netEntropyEntourage]; simp

/-- At zero potential `φ = 0`, lower topological pressure recovers `coverEntropyInf T F`. -/
@[simp]
theorem topologicalPressureInf_zero [UniformSpace X] (T : X → X) (F : Set X) :
    topologicalPressureInf T 0 F = coverEntropyInf T F := by
  rw [topologicalPressureInf, coverEntropyInf_eq_iSup_netEntropyInfEntourage]; simp

/-- Tightening the entourage `U` increases `netPartitionSum T φ F U n`. -/
theorem netPartitionSum_antitone (T : X → X) (φ : X → ℝ) (F : Set X) (n : ℕ) :
    Antitone fun U : SetRel X X ↦ netPartitionSum T φ F U n :=
  fun _ _ hUV ↦ biSup_mono fun _ hs ↦ hs.of_entourage_subset hUV

/-- Tightening the entourage `U` increases `spanPartitionSum T φ F U n`. -/
theorem spanPartitionSum_antitone (T : X → X) (φ : X → ℝ) (F : Set X) (n : ℕ) :
    Antitone fun U : SetRel X X ↦ spanPartitionSum T φ F U n :=
  fun _ _ hUV ↦ biInf_mono fun _ hs ↦ hs.of_entourage_subset hUV

/-- Tightening the entourage `U` increases `netPressureEntourage T φ F U`. -/
theorem netPressureEntourage_antitone (T : X → X) (φ : X → ℝ) (F : Set X) :
    Antitone fun U : SetRel X X ↦ netPressureEntourage T φ F U :=
  fun _ _ hUV ↦ expGrowthSup_monotone fun n ↦ netPartitionSum_antitone T φ F n hUV

/-- Tightening the entourage `U` increases `netPressureInfEntourage T φ F U`. -/
theorem netPressureInfEntourage_antitone (T : X → X) (φ : X → ℝ) (F : Set X) :
    Antitone fun U : SetRel X X ↦ netPressureInfEntourage T φ F U :=
  fun _ _ hUV ↦ expGrowthInf_monotone fun n ↦ netPartitionSum_antitone T φ F n hUV

/-- Tightening the entourage `U` increases `spanPressureEntourage T φ F U`. -/
theorem spanPressureEntourage_antitone (T : X → X) (φ : X → ℝ) (F : Set X) :
    Antitone fun U : SetRel X X ↦ spanPressureEntourage T φ F U :=
  fun _ _ hUV ↦ expGrowthSup_monotone fun n ↦ spanPartitionSum_antitone T φ F n hUV

/-- Tightening the entourage `U` increases `spanPressureInfEntourage T φ F U`. -/
theorem spanPressureInfEntourage_antitone (T : X → X) (φ : X → ℝ) (F : Set X) :
    Antitone fun U : SetRel X X ↦ spanPressureInfEntourage T φ F U :=
  fun _ _ hUV ↦ expGrowthInf_monotone fun n ↦ spanPartitionSum_antitone T φ F n hUV

private lemma isDynSpanningOf_comp_of_card_eq_netMaxcard {T : X → X} {F : Set X}
    {U : SetRel X X} [U.IsRefl] [U.IsSymm] {n : ℕ} {s : Finset X}
    (hs : IsDynNetIn T F U n (s : Set X)) (hcard : (s.card : ℕ∞) = netMaxcard T F U n) :
    IsDynSpanningOf T F (U ○ U) n (s : Set X) := by
  classical
  refine ⟨hs.1, ?_⟩
  rw [IsDynCoverOf, SetRel.isCover_iff_subset_iUnion_ball]
  by_contra hnot
  obtain ⟨x, hxF, hx_uncov⟩ := not_subset.mp hnot
  simp only [Finset.mem_coe, mem_iUnion, exists_prop, not_exists, not_and] at hx_uncov
  have hlarger : IsDynNetIn T F U n (insert x (s : Set X)) := by
    refine ⟨insert_subset hxF hs.1, pairwiseDisjoint_insert.mpr ⟨hs.2, ?_⟩⟩
    refine fun y hys _ ↦ Set.disjoint_left.mpr fun z hzx hzy ↦ hx_uncov y hys ?_
    exact mem_ball_dynEntourage_comp T n x y ⟨z, hzx, hzy⟩
  rw [← s.coe_insert x] at hlarger
  apply hlarger.card_le_netMaxcard.not_gt
  rw [← hcard, Nat.cast_lt]
  refine (lt_add_one s.card).trans_eq (s.card_insert_of_notMem fun hxs ↦ ?_).symm
  exact hx_uncov x hxs (SetRel.ball_mono (dynEntourage_monotone T n SetRel.left_subset_comp) x
    (SetRel.rfl (dynEntourage T U n)))

/-- If `U` is reflexive and symmetric and `netMaxcard T F U n < ⊤`, then the `(U ○ U, n)`-spanning
partition sum is bounded above by the `(U, n)`-net partition sum for every potential `φ`. -/
theorem spanPartitionSum_comp_le_netPartitionSum_of_lt_top {T : X → X} (φ : X → ℝ) {F : Set X}
    {U : SetRel X X} [U.IsRefl] [U.IsSymm] {n : ℕ} (h : netMaxcard T F U n < ⊤) :
    spanPartitionSum T φ F (U ○ U) n ≤ netPartitionSum T φ F U n := by
  obtain ⟨s, hs, hcard⟩ := (netMaxcard_finite_iff T F U n).mp h
  exact (spanPartitionSum_le_of_isDynSpanningOf
    (isDynSpanningOf_comp_of_card_eq_netMaxcard hs hcard)).trans
    (le_netPartitionSum_of_isDynNetIn hs)

private lemma spanPartitionSum_comp_le_netPartitionSum_of_birkhoff_lb {T : X → X} {φ : X → ℝ}
    {F : Set X} {U : SetRel X X} [U.IsRefl] [U.IsSymm] {n : ℕ} {b : ℝ}
    (hb : ∀ x ∈ F, b ≤ birkhoffSum T φ n x) :
    spanPartitionSum T φ F (U ○ U) n ≤ netPartitionSum T φ F U n := by
  rcases lt_or_eq_of_le (le_top : netMaxcard T F U n ≤ ⊤) with hlt | htop
  · exact spanPartitionSum_comp_le_netPartitionSum_of_lt_top φ hlt
  · suffices netPartitionSum T φ F U n = ⊤ by simp [this]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ((r : ℝ) / Real.exp b)
    obtain ⟨s, hs, hsk⟩ := (netMaxcard_infinite_iff T F U n).mp htop k
    have h1 : (r : ℝ) ≤ (s.card : ℝ) * Real.exp b :=
      (((div_lt_iff₀ (Real.exp_pos b)).mp hk).le).trans (by gcongr)
    calc ((r : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal ((s.card : ℝ) * Real.exp b) := ENNReal.ofReal_le_ofReal h1
      _ = ∑ _x ∈ s, ENNReal.ofReal (Real.exp b) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]; simp
      _ ≤ ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) :=
        Finset.sum_le_sum fun x hxs ↦
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hb x (hs.1 hxs)))
      _ ≤ netPartitionSum T φ F U n := le_netPartitionSum_of_isDynNetIn hs

/-- Spanning-to-net partition sum inequality for reflexive symmetric `U` under either finiteness of
`netMaxcard T F U n` or a global lower bound on `φ`. -/
theorem spanPartitionSum_comp_le_netPartitionSum {T : X → X} {φ : X → ℝ} {F : Set X}
    {U : SetRel X X} [U.IsRefl] [U.IsSymm] {n : ℕ}
    (h : netMaxcard T F U n < ⊤ ∨ ∃ m : ℝ, ∀ x, m ≤ φ x) :
    spanPartitionSum T φ F (U ○ U) n ≤ netPartitionSum T φ F U n := by
  rcases h with hlt | ⟨m, hm⟩
  · exact spanPartitionSum_comp_le_netPartitionSum_of_lt_top φ hlt
  · refine spanPartitionSum_comp_le_netPartitionSum_of_birkhoff_lb (b := n * m) fun x _ ↦ ?_
    simpa [_root_.nsmul_eq_mul] using
      nsmul_le_birkhoffSum_of_forall_le (n := n) (b := m) fun k _ ↦ hm (T^[k] x)

/-- Spanning-to-net partition sum inequality on a `T`-invariant subset `F` when `U` is reflexive
and symmetric and `φ` is bounded below on `F`. -/
theorem spanPartitionSum_comp_le_netPartitionSum_of_mapsTo {T : X → X} {φ : X → ℝ} {F : Set X}
    {U : SetRel X X} [U.IsRefl] [U.IsSymm] (hT : MapsTo T F F) (hm : ∃ m : ℝ, ∀ x ∈ F, m ≤ φ x)
    (n : ℕ) : spanPartitionSum T φ F (U ○ U) n ≤ netPartitionSum T φ F U n := by
  obtain ⟨m, hm⟩ := hm
  refine spanPartitionSum_comp_le_netPartitionSum_of_birkhoff_lb (b := n * m) fun x hx ↦ ?_
  simpa [_root_.nsmul_eq_mul] using
    nsmul_le_birkhoffSum_of_forall_le (n := n) (b := m) fun k _ ↦ hm _ (hT.iterate k hx)

private lemma netPartitionSum_le_exp_mul_spanPartitionSum_aux {T : X → X} {φ : X → ℝ} {F : Set X}
    {U : SetRel X X} {n : ℕ} {ε : ℝ}
    (hb : ∀ ⦃x z⦄, x ∈ F → z ∈ F → (x, z) ∈ dynEntourage T U n →
      birkhoffSum T φ n x ≤ birkhoffSum T φ n z + (n : ℝ) * ε) :
    netPartitionSum T φ F U n ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * spanPartitionSum T φ F U n := by
  classical
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((n : ℝ) * ε))
  let d : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((n : ℝ) * ε)))
  have hcd : c * d = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  have hdc : d * c = 1 := by rw [mul_comm, hcd]
  suffices hd : d * netPartitionSum T φ F U n ≤ spanPartitionSum T φ F U n by
    calc netPartitionSum T φ F U n = c * (d * netPartitionSum T φ F U n) := by
          rw [← mul_assoc, hcd, one_mul]
      _ ≤ c * spanPartitionSum T φ F U n := by gcongr
  refine le_iInf₂ fun t ht ↦ ?_
  suffices hst : netPartitionSum T φ F U n ≤
      c * ∑ z ∈ t, ENNReal.ofReal (Real.exp (birkhoffSum T φ n z)) by
    calc d * netPartitionSum T φ F U n
        ≤ d * (c * ∑ z ∈ t, ENNReal.ofReal (Real.exp (birkhoffSum T φ n z))) := by gcongr
      _ = ∑ z ∈ t, ENNReal.ofReal (Real.exp (birkhoffSum T φ n z)) := by
          rw [← mul_assoc, hdc, one_mul]
  refine iSup₂_le fun s hs ↦ ?_
  choose! g hg_mem hg_rel using fun x (hxs : x ∈ s) ↦
    show ∃ z ∈ t, (x, z) ∈ dynEntourage T U n by
      obtain ⟨z, hzt, hxz⟩ := ht.2 (hs.1 hxs)
      exact ⟨z, Finset.mem_coe.mp hzt, hxz⟩
  have hinj : Set.InjOn g s := fun x hxs y hys hgxy ↦ by
    have hgx : g x ∈ (dynEntourage T U n).inv.ball x := hg_rel x hxs
    have hgy : g x ∈ (dynEntourage T U n).inv.ball y := by
      change (y, g x) ∈ dynEntourage T U n; rw [hgxy]; exact hg_rel y hys
    exact PairwiseDisjoint.elim_set hs.2 hxs hys (g x) hgx hgy
  have hsub : s.image g ⊆ t := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨x, hxs, rfl⟩; exact hg_mem x hxs
  calc ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x))
      ≤ ∑ x ∈ s, c * ENNReal.ofReal (Real.exp (birkhoffSum T φ n (g x))) := by
        refine Finset.sum_le_sum fun x hxs ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        linarith [hb (hs.1 hxs) (ht.1 (hg_mem x hxs)) (hg_rel x hxs)]
    _ = c * ∑ z ∈ s.image g, ENNReal.ofReal (Real.exp (birkhoffSum T φ n z)) := by
        rw [← Finset.mul_sum, Finset.sum_image fun x hxs y hys hxy ↦ hinj hxs hys hxy]
    _ ≤ c * ∑ z ∈ t, ENNReal.ofReal (Real.exp (birkhoffSum T φ n z)) :=
        mul_le_mul_right (Finset.sum_le_sum_of_subset hsub) c

/-- Oscillation-controlled net-to-spanning partition sum bound on a `T`-invariant subset `F`
under Mathlib's inbound `SetRel.ball` convention (`(x, y) ∈ U → φ x - φ y ≤ ε`). -/
theorem netPartitionSum_le_exp_mul_spanPartitionSum_of_mapsTo {T : X → X} {φ : X → ℝ} {F : Set X}
    {U : SetRel X X} {ε : ℝ} (hT : MapsTo T F F)
    (hosc : ∀ ⦃x y⦄, x ∈ F → y ∈ F → (x, y) ∈ U → φ x - φ y ≤ ε) (n : ℕ) :
    netPartitionSum T φ F U n ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * spanPartitionSum T φ F U n := by
  refine netPartitionSum_le_exp_mul_spanPartitionSum_aux fun x z hx hz hxz ↦ ?_
  rw [mem_dynEntourage] at hxz
  calc birkhoffSum T φ n x = ∑ k ∈ Finset.range n, φ (T^[k] x) := rfl
    _ ≤ ∑ k ∈ Finset.range n, (φ (T^[k] z) + ε) := Finset.sum_le_sum fun k hk ↦ by
        linarith [hosc (hT.iterate k hx) (hT.iterate k hz) (hxz k (Finset.mem_range.mp hk))]
    _ = birkhoffSum T φ n z + (n : ℝ) * ε := by simp [birkhoffSum, Finset.sum_add_distrib]

/-- Global oscillation-controlled net-to-spanning partition sum bound for arbitrary `F ⊆ X`
under Mathlib's inbound `SetRel.ball` convention (`(x, y) ∈ U → φ x - φ y ≤ ε`). -/
theorem netPartitionSum_le_exp_mul_spanPartitionSum {T : X → X} {φ : X → ℝ} (F : Set X)
    {U : SetRel X X} {ε : ℝ} (hosc : ∀ ⦃x y⦄, (x, y) ∈ U → φ x - φ y ≤ ε) (n : ℕ) :
    netPartitionSum T φ F U n ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * spanPartitionSum T φ F U n := by
  refine netPartitionSum_le_exp_mul_spanPartitionSum_aux fun x z _ _ hxz ↦ ?_
  rw [mem_dynEntourage] at hxz
  calc birkhoffSum T φ n x = ∑ k ∈ Finset.range n, φ (T^[k] x) := rfl
    _ ≤ ∑ k ∈ Finset.range n, (φ (T^[k] z) + ε) := Finset.sum_le_sum fun k hk ↦ by
        linarith [hosc (hxz k (Finset.mem_range.mp hk))]
    _ = birkhoffSum T φ n z + (n : ℝ) * ε := by simp [birkhoffSum, Finset.sum_add_distrib]

/-- Oscillation-controlled net-to-spanning bound for symmetric entourages `[U.IsSymm]` on a
`T`-invariant subset `F` under `(x, y) ∈ U → φ y - φ x ≤ ε`. -/
theorem netPartitionSum_le_exp_mul_spanPartitionSum_of_mapsTo_symm {T : X → X} {φ : X → ℝ}
    {F : Set X} {U : SetRel X X} [U.IsSymm] {ε : ℝ} (hT : MapsTo T F F)
    (hosc : ∀ ⦃x y⦄, x ∈ F → y ∈ F → (x, y) ∈ U → φ y - φ x ≤ ε) (n : ℕ) :
    netPartitionSum T φ F U n ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * spanPartitionSum T φ F U n :=
  netPartitionSum_le_exp_mul_spanPartitionSum_of_mapsTo hT
    (fun _ _ hx hy hxy ↦ hosc hy hx (U.symm hxy)) n

/-- Global oscillation-controlled net-to-spanning bound for symmetric entourages `[U.IsSymm]`
under `(x, y) ∈ U → φ y - φ x ≤ ε`. -/
theorem netPartitionSum_le_exp_mul_spanPartitionSum_symm {T : X → X} {φ : X → ℝ} (F : Set X)
    {U : SetRel X X} [U.IsSymm] {ε : ℝ} (hosc : ∀ ⦃x y⦄, (x, y) ∈ U → φ y - φ x ≤ ε) (n : ℕ) :
    netPartitionSum T φ F U n ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * spanPartitionSum T φ F U n :=
  netPartitionSum_le_exp_mul_spanPartitionSum F (fun _ _ hxy ↦ hosc (U.symm hxy)) n

/-- Explicit counterexample on `Bool` showing that for asymmetric `U` under Mathlib's inbound
`SetRel.ball` convention (`U.ball z = {x | (x, z) ∈ U}`), the opposite one-sided hypothesis
`(x, y) ∈ U → φ y - φ x ≤ ε` does not bound `netPartitionSum` by `exp (n ε) * spanPartitionSum`. -/
theorem exists_not_netPartitionSum_le_of_asymmetric_osc :
    ∃ (T : Bool → Bool) (φ : Bool → ℝ) (F : Set Bool) (U : SetRel Bool Bool) (ε : ℝ),
      U.IsRefl ∧ MapsTo T F F ∧ (∀ ⦃x y⦄, (x, y) ∈ U → φ y - φ x ≤ ε) ∧
        ¬ (netPartitionSum T φ F U 1 ≤
          ENNReal.ofReal (Real.exp ((1 : ℝ) * ε)) * spanPartitionSum T φ F U 1) := by
  let U : SetRel Bool Bool := SetRel.id ∪ {(false, true)}
  let φ : Bool → ℝ := fun b ↦ if b then 0 else 1
  refine ⟨id, φ, univ, U, 0, ⟨fun b ↦ .inl rfl⟩, mapsTo_univ _ _, ?_, ?_⟩
  · rintro x y (hxy | hxy)
    · rw [SetRel.mem_id] at hxy; subst hxy; simp
    · rw [mem_singleton_iff, Prod.mk.injEq] at hxy; rcases hxy with ⟨rfl, rfl⟩; simp [φ]
  · have hspan : spanPartitionSum id φ univ U 1 ≤ 1 := by
      have hcov : IsDynSpanningOf id univ U 1 (({true} : Finset Bool) : Set Bool) := by
        refine ⟨subset_univ _, fun b _ ↦ ⟨true, by simp, ?_⟩⟩
        rw [dynEntourage_one]
        cases b <;> [exact .inr (mem_singleton _); exact .inl rfl]
      simpa [φ] using spanPartitionSum_le_of_isDynSpanningOf (φ := φ) hcov
    have hnet : ENNReal.ofReal (Real.exp 1) ≤ netPartitionSum id φ univ U 1 := by
      simpa [φ] using exp_birkhoffSum_le_netPartitionSum (T := id) φ U 1 (Set.mem_univ false)
    intro hle
    have h1 : ENNReal.ofReal (Real.exp 1) ≤ 1 := by
      calc ENNReal.ofReal (Real.exp 1)
          ≤ ENNReal.ofReal (Real.exp ((1 : ℝ) * 0)) * spanPartitionSum id φ univ U 1 :=
            hnet.trans hle
        _ = spanPartitionSum id φ univ U 1 := by
            rw [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
        _ ≤ 1 := hspan
    have hlt : (1 : ℝ≥0∞) < ENNReal.ofReal (Real.exp 1) := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos 1)).mpr
        (Real.one_lt_exp_iff.mpr zero_lt_one)
    exact not_lt_of_ge h1 hlt

private lemma netPressure_le_add_spanPressure_of_part_bound {T : X → X} {φ : X → ℝ} {F : Set X}
    {V : SetRel X X} {ε : ℝ}
    (hpart : ∀ n : ℕ, netPartitionSum T φ F V n ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * spanPartitionSum T φ F V n) :
    netPressureEntourage T φ F V ≤ spanPressureEntourage T φ F V + (ε : EReal) ∧
      netPressureInfEntourage T φ F V ≤ spanPressureInfEntourage T φ F V + (ε : EReal) := by
  let w : ℕ → ℝ≥0∞ := fun n ↦ EReal.exp ((ε : EReal) * (n : EReal))
  have hw_sup : expGrowthSup w = (ε : EReal) := expGrowthSup_exp
  have hseq : netPartitionSum T φ F V ≤ w * spanPartitionSum T φ F V := fun n ↦ by
    have hexp : ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) = w n := by
      dsimp [w]; rw [← EReal.coe_natCast, ← EReal.coe_mul, mul_comm ε (n : ℝ), EReal.exp_coe]
    simpa [Pi.mul_apply, hexp] using hpart n
  exact ⟨(expGrowthSup_monotone hseq).trans <|
      (expGrowthSup_mul_le (.inl (hw_sup ▸ EReal.coe_ne_bot ε))
        (.inl (hw_sup ▸ EReal.coe_ne_top ε))).trans_eq
        (by rw [hw_sup, add_comm, spanPressureEntourage_def]),
    (expGrowthInf_monotone hseq).trans <|
      (expGrowthInf_mul_le (.inl (hw_sup ▸ EReal.coe_ne_bot ε))
        (.inl (hw_sup ▸ EReal.coe_ne_top ε))).trans_eq
        (by rw [hw_sup, add_comm, spanPressureInfEntourage_def])⟩

private lemma net_eq_span_pressure_of_osc_and_lb [UniformSpace X] {T : X → X} {φ : X → ℝ}
    {F : Set X}
    (hosc : ∀ ε : ℝ, 0 < ε → ∃ W ∈ 𝓤 X, ∀ n : ℕ, ∀ U ∈ 𝓤 X,
      netPartitionSum T φ F (U ∩ W) n ≤
        ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * spanPartitionSum T φ F (U ∩ W) n)
    (hlb : ∀ V : SetRel X X, V.IsRefl → V.IsSymm → ∀ n : ℕ,
      spanPartitionSum T φ F (V ○ V) n ≤ netPartitionSum T φ F V n) :
    topologicalPressure T φ F = spanTopologicalPressure T φ F ∧
      topologicalPressureInf T φ F = spanTopologicalPressureInf T φ F := by
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine ereal_le_of_forall_pos_le_add fun ε hε ↦ iSup₂_le fun U hU ↦ ?_
    obtain ⟨W, hW, hpart⟩ := hosc ε hε
    exact (netPressureEntourage_antitone T φ F inter_subset_left).trans <|
      (netPressure_le_add_spanPressure_of_part_bound fun n ↦ hpart n U hU).1.trans
        (add_le_add_left
          (spanPressureEntourage_le_spanTopologicalPressure T φ F (inter_mem hU hW)) _)
  · refine iSup₂_le fun U hU ↦ ?_
    obtain ⟨V : SetRel X X, hV, hVs, hVV_U⟩ := comp_symm_mem_uniformity_sets hU
    exact (spanPressureEntourage_antitone T φ F hVV_U).trans <|
      (expGrowthSup_monotone (hlb V (isRefl_of_mem_uniformity hV) hVs)).trans
        (netPressureEntourage_le_topologicalPressure T φ F hV)
  · refine ereal_le_of_forall_pos_le_add fun ε hε ↦ iSup₂_le fun U hU ↦ ?_
    obtain ⟨W, hW, hpart⟩ := hosc ε hε
    exact (netPressureInfEntourage_antitone T φ F inter_subset_left).trans <|
      (netPressure_le_add_spanPressure_of_part_bound fun n ↦ hpart n U hU).2.trans
        (add_le_add_left
          (spanPressureInfEntourage_le_spanTopologicalPressureInf T φ F (inter_mem hU hW)) _)
  · refine iSup₂_le fun U hU ↦ ?_
    obtain ⟨V : SetRel X X, hV, hVs, hVV_U⟩ := comp_symm_mem_uniformity_sets hU
    exact (spanPressureInfEntourage_antitone T φ F hVV_U).trans <|
      (expGrowthInf_monotone (hlb V (isRefl_of_mem_uniformity hV) hVs)).trans
        (netPressureInfEntourage_le_topologicalPressureInf T φ F hV)

/-- Bowen–Walters equivalence of upper separated-net pressure and upper spanning pressure on a
`T`-invariant subset `F` when `φ` is uniformly continuous and bounded below on `F`. -/
theorem topologicalPressure_eq_spanTopologicalPressure_of_mapsTo [UniformSpace X] {T : X → X}
    {φ : X → ℝ} {F : Set X} (hT : MapsTo T F F) (hφ : UniformContinuousOn φ F)
    (hm : ∃ m : ℝ, ∀ x ∈ F, m ≤ φ x) :
    topologicalPressure T φ F = spanTopologicalPressure T φ F :=
  (net_eq_span_pressure_of_osc_and_lb
    (fun _ hε ↦ let ⟨W, hW, hosc⟩ := exists_mem_uniformity_osc_on hφ hε
      ⟨W, hW, fun n (U : SetRel X X) _ ↦ netPartitionSum_le_exp_mul_spanPartitionSum_of_mapsTo hT
        (U := U ∩ W) (fun _ _ hx hy hxy ↦ (le_abs_self _).trans (hosc hx hy hxy.2)) n⟩)
    (fun _ _ _ n ↦ spanPartitionSum_comp_le_netPartitionSum_of_mapsTo hT hm n)).1

/-- Bowen–Walters equivalence of lower separated-net pressure and lower spanning pressure on a
`T`-invariant subset `F` when `φ` is uniformly continuous and bounded below on `F`. -/
theorem topologicalPressureInf_eq_spanTopologicalPressureInf_of_mapsTo [UniformSpace X]
    {T : X → X} {φ : X → ℝ} {F : Set X} (hT : MapsTo T F F) (hφ : UniformContinuousOn φ F)
    (hm : ∃ m : ℝ, ∀ x ∈ F, m ≤ φ x) :
    topologicalPressureInf T φ F = spanTopologicalPressureInf T φ F :=
  (net_eq_span_pressure_of_osc_and_lb
    (fun _ hε ↦ let ⟨W, hW, hosc⟩ := exists_mem_uniformity_osc_on hφ hε
      ⟨W, hW, fun n (U : SetRel X X) _ ↦ netPartitionSum_le_exp_mul_spanPartitionSum_of_mapsTo hT
        (U := U ∩ W) (fun _ _ hx hy hxy ↦ (le_abs_self _).trans (hosc hx hy hxy.2)) n⟩)
    (fun _ _ _ n ↦ spanPartitionSum_comp_le_netPartitionSum_of_mapsTo hT hm n)).2

/-- Bowen–Walters equivalence of upper separated-net pressure and upper spanning pressure for an
arbitrary subset `F ⊆ X` when `φ : X → ℝ` is uniformly continuous and globally bounded below. -/
theorem topologicalPressure_eq_spanTopologicalPressure [UniformSpace X] {T : X → X} {φ : X → ℝ}
    (F : Set X) (hφ : UniformContinuous φ) (hm : ∃ m : ℝ, ∀ x, m ≤ φ x) :
    topologicalPressure T φ F = spanTopologicalPressure T φ F :=
  (net_eq_span_pressure_of_osc_and_lb
    (fun _ hε ↦ let ⟨W, hW, hosc⟩ := exists_mem_uniformity_osc hφ hε
      ⟨W, hW, fun n (U : SetRel X X) _ ↦ netPartitionSum_le_exp_mul_spanPartitionSum (T := T) F
        (U := U ∩ W) (fun _ _ hxy ↦ (le_abs_self _).trans (hosc hxy.2)) n⟩)
    (fun _ _ _ _ ↦ spanPartitionSum_comp_le_netPartitionSum (.inr hm))).1

/-- Bowen–Walters equivalence of lower separated-net pressure and lower spanning pressure for an
arbitrary subset `F ⊆ X` when `φ : X → ℝ` is uniformly continuous and globally bounded below. -/
theorem topologicalPressureInf_eq_spanTopologicalPressureInf [UniformSpace X] {T : X → X}
    {φ : X → ℝ} (F : Set X) (hφ : UniformContinuous φ) (hm : ∃ m : ℝ, ∀ x, m ≤ φ x) :
    topologicalPressureInf T φ F = spanTopologicalPressureInf T φ F :=
  (net_eq_span_pressure_of_osc_and_lb
    (fun _ hε ↦ let ⟨W, hW, hosc⟩ := exists_mem_uniformity_osc hφ hε
      ⟨W, hW, fun n (U : SetRel X X) _ ↦ netPartitionSum_le_exp_mul_spanPartitionSum (T := T) F
        (U := U ∩ W) (fun _ _ hxy ↦ (le_abs_self _).trans (hosc hxy.2)) n⟩)
    (fun _ _ _ _ ↦ spanPartitionSum_comp_le_netPartitionSum (.inr hm))).2

end NetSpanEquivalence

/-! ### Submultiplicativity of spanning partition sums -/

section Submultiplicativity

variable {X : Type*}

private lemma spanPartitionSum_mul_le_of_isDynSpanningOf {T : X → X} {φ : X → ℝ} {F : Set X}
    {U : SetRel X X} [U.IsRefl] [U.IsSymm] {m : ℕ} {ε : ℝ} (hT : MapsTo T F F) (hm : 1 ≤ m)
    (hosc : ∀ ⦃x y⦄, x ∈ F → y ∈ F → (x, y) ∈ U ○ U → φ y - φ x ≤ ε) (k : ℕ)
    {s : Finset X} (hs : IsDynSpanningOf T F U m (s : Set X)) :
    spanPartitionSum T φ F (U ○ U) (m * k) ≤
      ENNReal.ofReal (Real.exp ((m * k : ℕ) * ε)) *
        (∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ m x))) ^ k := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have : Nonempty X := ⟨x₀⟩
  obtain rfl | hk := eq_or_ne k 0
  · have hsing : IsDynSpanningOf T F (U ○ U) 0 (({x₀} : Finset X) : Set X) := by
      simpa using isDynSpanningOf_singleton_zero T (U ○ U) hx₀
    simpa using spanPartitionSum_le_of_isDynSpanningOf (φ := φ) hsing
  let W_all : Finset (Fin k → X) := Fintype.piFinset fun _ : Fin k ↦ s
  let cyl (w : Fin k → X) : Set X :=
    {y ∈ F | ∀ j : Fin k, (T^[m * (j : ℕ)] y, w j) ∈ dynEntourage T U m}
  let W : Finset (Fin k → X) := W_all.filter fun w ↦ (cyl w).Nonempty
  choose! y hy using fun w (hw : w ∈ W) ↦ (Finset.mem_filter.mp hw).2
  let t : Finset X := W.image y
  have ht_span : IsDynSpanningOf T F (U ○ U) (m * k) (t : Set X) := by
    refine ⟨fun z hz ↦ ?_, fun z hzF ↦ ?_⟩
    · rcases mem_image.mp (by simpa [t] using hz) with ⟨w, hwW, rfl⟩
      exact (hy w hwW).1
    · choose w hw_mem hw_rel using fun j : Fin k ↦
        show ∃ x ∈ s, (T^[m * (j : ℕ)] z, x) ∈ dynEntourage T U m by
          obtain ⟨x, hxs, hzx⟩ := hs.2 (hT.iterate (m * (j : ℕ)) hzF)
          exact ⟨x, Finset.mem_coe.mp hxs, hzx⟩
      have hw_W : w ∈ W := Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr hw_mem, ⟨z, hzF, hw_rel⟩⟩
      refine ⟨y w, Finset.mem_coe.mpr (Finset.mem_image_of_mem y hw_W), ?_⟩
      rw [mem_dynEntourage]
      intro i hi
      let j : Fin k := ⟨i / m, Nat.div_lt_of_lt_mul hi⟩
      have hy_rel := mem_dynEntourage.mp ((hy w hw_W).2 j) (i % m) (Nat.mod_lt i hm)
      have hz_rel := mem_dynEntourage.mp (hw_rel j) (i % m) (Nat.mod_lt i hm)
      have hi_eq : i % m + m * (j : ℕ) = i := Nat.mod_add_div i m
      rw [← Function.iterate_add_apply, hi_eq] at hy_rel hz_rel
      exact SetRel.prodMk_mem_comp hz_rel (U.symm hy_rel)
  have hb_w : ∀ w ∈ W,
      ENNReal.ofReal (Real.exp (birkhoffSum T φ (m * k) (y w))) ≤
        ENNReal.ofReal (Real.exp ((m * k : ℕ) * ε)) *
          ∏ j : Fin k, ENNReal.ofReal (Real.exp (birkhoffSum T φ m (w j))) := by
    intro w hwW
    have hw_all : ∀ j : Fin k, w j ∈ s := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hwW).1
    have hyF : y w ∈ F := (hy w hwW).1
    have hstep : ∀ j : Fin k,
        birkhoffSum T φ m (T^[m * (j : ℕ)] (y w)) ≤ birkhoffSum T φ m (w j) + (m : ℝ) * ε := by
      intro j
      have hrel := mem_dynEntourage.mp ((hy w hwW).2 j)
      calc birkhoffSum T φ m (T^[m * (j : ℕ)] (y w))
          = ∑ r ∈ Finset.range m, φ (T^[r] (T^[m * (j : ℕ)] (y w))) := rfl
        _ ≤ ∑ r ∈ Finset.range m, (φ (T^[r] (w j)) + ε) := Finset.sum_le_sum fun r hr ↦ by
              have hUU : (T^[r] (w j), T^[r] (T^[m * (j : ℕ)] (y w))) ∈ U ○ U :=
                SetRel.left_subset_comp (U.symm (hrel r (Finset.mem_range.mp hr)))
              have hyrF : T^[r] (T^[m * (j : ℕ)] (y w)) ∈ F := by
                rw [← Function.iterate_add_apply]; exact hT.iterate _ hyF
              linarith [hosc (hT.iterate r (hs.1 (hw_all j))) hyrF hUU]
        _ = birkhoffSum T φ m (w j) + (m : ℝ) * ε := by simp [birkhoffSum, Finset.sum_add_distrib]
    have htotal : birkhoffSum T φ (m * k) (y w) ≤
        ((m * k : ℕ) : ℝ) * ε + ∑ j : Fin k, birkhoffSum T φ m (w j) := by
      rw [birkhoffSum_mul_eq_sum_fin]
      calc ∑ j : Fin k, birkhoffSum T φ m (T^[m * (j : ℕ)] (y w))
          ≤ ∑ j : Fin k, (birkhoffSum T φ m (w j) + (m : ℝ) * ε) :=
            Finset.sum_le_sum fun j _ ↦ hstep j
        _ = ((m * k : ℕ) : ℝ) * ε + ∑ j : Fin k, birkhoffSum T φ m (w j) := by
            simp [Finset.sum_add_distrib]; ring
    have hprod : ∏ j : Fin k, ENNReal.ofReal (Real.exp (birkhoffSum T φ m (w j))) =
        ENNReal.ofReal (Real.exp (∑ j : Fin k, birkhoffSum T φ m (w j))) := by
      rw [Real.exp_sum]
      exact (ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _).symm
    rw [hprod, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr htotal)
  calc spanPartitionSum T φ F (U ○ U) (m * k)
      ≤ ∑ z ∈ t, ENNReal.ofReal (Real.exp (birkhoffSum T φ (m * k) z)) :=
        spanPartitionSum_le_of_isDynSpanningOf ht_span
    _ ≤ ∑ w ∈ W, ENNReal.ofReal (Real.exp (birkhoffSum T φ (m * k) (y w))) :=
        finset_sum_image_le_ennreal W y _
    _ ≤ ∑ w ∈ W_all, ENNReal.ofReal (Real.exp ((m * k : ℕ) * ε)) *
          ∏ j : Fin k, ENNReal.ofReal (Real.exp (birkhoffSum T φ m (w j))) :=
        (Finset.sum_le_sum hb_w).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    _ = ENNReal.ofReal (Real.exp ((m * k : ℕ) * ε)) *
          (∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ m x))) ^ k := by
        rw [← Finset.mul_sum, Finset.sum_pow']

/-- Submultiplicativity of spanning partition sums on a `T`-invariant subset `F` for reflexive
symmetric entourages `U` and `1 ≤ m`. -/
theorem spanPartitionSum_mul_le_exp_mul_pow {T : X → X} {φ : X → ℝ} {F : Set X} {U : SetRel X X}
    [U.IsRefl] [U.IsSymm] {m : ℕ} {ε : ℝ} (hT : MapsTo T F F) (hm : 1 ≤ m)
    (hosc : ∀ ⦃x y⦄, x ∈ F → y ∈ F → (x, y) ∈ U ○ U → φ y - φ x ≤ ε) (k : ℕ) :
    spanPartitionSum T φ F (U ○ U) (m * k) ≤
      ENNReal.ofReal (Real.exp ((m * k : ℕ) * ε)) * spanPartitionSum T φ F U m ^ k := by
  obtain rfl | hk := eq_or_ne k 0
  · rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · have hsing : IsDynSpanningOf T F (U ○ U) 0 (({x₀} : Finset X) : Set X) := by
        simpa using isDynSpanningOf_singleton_zero T (U ○ U) hx₀
      simpa using spanPartitionSum_le_of_isDynSpanningOf (φ := φ) hsing
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((m * k : ℕ) * ε))
  let d : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(((m * k : ℕ) : ℝ) * ε)))
  have hcd : c * d = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  have hdc : d * c = 1 := by rw [mul_comm, hcd]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hroot : (d * spanPartitionSum T φ F (U ○ U) (m * k)) ^ (k : ℝ)⁻¹ ≤
      spanPartitionSum T φ F U m := le_iInf₂ fun s hs ↦ by
    have h2 : d * spanPartitionSum T φ F (U ○ U) (m * k) ≤
        (∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ m x))) ^ k := by
      calc d * spanPartitionSum T φ F (U ○ U) (m * k)
          ≤ d * (c * (∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ m x))) ^ k) :=
            mul_le_mul_right (spanPartitionSum_mul_le_of_isDynSpanningOf hT hm hosc k hs) d
        _ = (∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ m x))) ^ k := by
            rw [← mul_assoc, hdc, one_mul]
    calc (d * spanPartitionSum T φ F (U ○ U) (m * k)) ^ (k : ℝ)⁻¹
        ≤ ((∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ m x))) ^ k) ^ (k : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow h2 (inv_pos.mpr hk_pos).le
      _ = ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ m x)) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_inv_cancel₀ hk_pos.ne', rpow_one]
  have hpow : d * spanPartitionSum T φ F (U ○ U) (m * k) ≤ spanPartitionSum T φ F U m ^ k := by
    calc d * spanPartitionSum T φ F (U ○ U) (m * k)
        = ((d * spanPartitionSum T φ F (U ○ U) (m * k)) ^ (k : ℝ)⁻¹) ^ (k : ℝ) := by
          rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hk_pos.ne', rpow_one]
      _ ≤ spanPartitionSum T φ F U m ^ k := by
          rw [← ENNReal.rpow_natCast]; exact ENNReal.rpow_le_rpow hroot hk_pos.le
  calc spanPartitionSum T φ F (U ○ U) (m * k)
      = c * (d * spanPartitionSum T φ F (U ○ U) (m * k)) := by rw [← mul_assoc, hcd, one_mul]
    _ ≤ c * spanPartitionSum T φ F U m ^ k := by gcongr


/-- Horizon-extension bound on `spanPartitionSum` when `-C ≤ φ` on `T`-invariant `F`. -/
theorem spanPartitionSum_le_exp_mul_of_le {T : X → X} {φ : X → ℝ} {F : Set X}
    (U : SetRel X X) {C : ℝ} (hT : MapsTo T F F)
    (hm : ∀ x ∈ F, -C ≤ φ x) {n N : ℕ} (hnN : n ≤ N) :
    spanPartitionSum T φ F U n ≤
      ENNReal.ofReal (Real.exp (((N - n : ℕ) : ℝ) * C)) * spanPartitionSum T φ F U N := by
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (((N - n : ℕ) : ℝ) * C))
  let d : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(((N - n : ℕ) : ℝ) * C)))
  have hcd : c * d = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  suffices hd : d * spanPartitionSum T φ F U n ≤ spanPartitionSum T φ F U N by
    calc spanPartitionSum T φ F U n = c * (d * spanPartitionSum T φ F U n) := by
          rw [← mul_assoc, hcd, one_mul]
      _ ≤ c * spanPartitionSum T φ F U N := by gcongr
  refine le_iInf₂ fun s hs ↦ ?_
  calc d * spanPartitionSum T φ F U n
      ≤ ∑ y ∈ s, d * ENNReal.ofReal (Real.exp (birkhoffSum T φ n y)) := by
        rw [← Finset.mul_sum]; gcongr; exact spanPartitionSum_le_of_isDynSpanningOf (hs.of_le hnN)
    _ ≤ ∑ y ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ N y)) := by
        refine Finset.sum_le_sum fun y hys ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hrem : -(((N - n : ℕ) : ℝ) * C) ≤ birkhoffSum T φ (N - n) (T^[n] y) := by
          simpa [_root_.nsmul_eq_mul] using
            nsmul_le_birkhoffSum_of_forall_le (T := T) (φ := φ) (b := -C) (n := N - n)
              (x := T^[n] y) fun j _ ↦ by
                rw [← Function.iterate_add_apply]; exact hm _ (hT.iterate _ (hs.1 hys))
        have hbN : birkhoffSum T φ N y =
            birkhoffSum T φ n y + birkhoffSum T φ (N - n) (T^[n] y) := by
          conv_lhs => rw [← Nat.add_sub_of_le hnN]
          exact birkhoffSum_add_right_apply T φ n (N - n) y
        linarith

end Submultiplicativity

end Dynamics
