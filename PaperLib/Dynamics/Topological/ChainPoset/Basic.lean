module

public import PaperLib.Dynamics.Topological.ChainRecurrence
public import Mathlib.Order.Hom.Basic
public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

import Mathlib.Order.Zorn
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.PartitionOfUnity

/-!
# Chain Reachability Preorders, Chain-Component Posets, and Compact Completeness

This module develops metric, topological, and positive-continuous-function chain reachability
preorders together with their associated chain-component partial orders (`ChainComponent`,
`ChainComponentOn`, `PosFuncChainComponent`), conjugacy invariance, and completeness theorems
for arbitrary possibly discontinuous self-maps on compact spaces:

1. **Metric chain reachability (`PaperLib.Dynamics.ChainLe`)**: finite $\varepsilon$-chains,
   transitivity, forward-step reachability `x ≼ f x`, equivalence
   `ChainLe f x x ↔ IsChainRecurrentPt f x`, and closedness of forward reachability sets
   `{y | ChainLe f x y}` for arbitrary discontinuous maps `f`.
2. **Topological open-cover chain reachability (`PaperLib.Dynamics.TopChainLe`)**: open-cover
   chains on arbitrary topological spaces, semiconjugacy and homeomorphism invariance, and
   coincidence with `ChainLe` on compact pseudometric spaces via the Lebesgue number lemma.
3. **Chain-component posets (`PaperLib.Dynamics.chainSetoid`, `PaperLib.Dynamics.ChainComponent`,
   `PaperLib.Dynamics.chainSetoidOn`, `PaperLib.Dynamics.ChainComponentOn`)**: quotient partial
   orders equipped with the Conley / Lyapunov-decreasing orientation
   `[x] ≤ [y] ↔ ChainLe f y.1 x.1`, subset quotient embeddings, and conjugacy order isomorphisms
   on compact spaces.
4. **Positive-function chain reachability and non-compact conjugacy
   (`PaperLib.Dynamics.PosFuncChainLe`, `PaperLib.Dynamics.posFuncChainRecurrentSet`,
   `PaperLib.Dynamics.PosFuncChainComponent`,
   `PaperLib.Dynamics.exists_continuous_pos_delta_of_continuous`)**: Kumar--Lalwani
   continuous-modulus bridge via partitions of unity subordinate to open covers
   (`PartitionOfUnity.exists_isSubordinate`), yielding topological conjugacy invariance of
   `PosFuncChainLe` and `PosFuncChainComponent` without compactness.
5. **Compact completeness for arbitrary discontinuous maps**: Della Corte--Farotti existence
   (`PaperLib.Dynamics.exists_chainLe_chainRecurrentPt_of_isCompact`,
   `PaperLib.Dynamics.exists_chainRecurrentPt_of_isCompact`) and descending-sequence lower-bound
   theorems (`PaperLib.Dynamics.exists_forall_chainLe_of_chainLe_seq`,
   `PaperLib.Dynamics.exists_lt_forall_lt_of_strictAnti_chainComponent`) via closed
   chain-invariant Zorn minimality.
6. **Concrete benchmarks**: strict chain-component comparability on `Icc (0 : ℝ) 1` under
   `x ↦ x ^ 2` and a discontinuous compact step-map witness.

## Main declarations

- `PaperLib.Dynamics.ChainLe`, `PaperLib.Dynamics.ChainLe.trans`,
  `PaperLib.Dynamics.chainLe_self_map`,
  `PaperLib.Dynamics.chainLe_self_iff_isChainRecurrentPt`,
  `PaperLib.Dynamics.ChainLe.isClosed_setOf`.
- `PaperLib.Dynamics.TopChainLe`, `PaperLib.Dynamics.TopChainLe.exists_chain`,
  `PaperLib.Dynamics.topChainLe_iff_chainLe_of_compactSpace`.
- `PaperLib.Dynamics.chainSetoid`, `PaperLib.Dynamics.ChainComponent`,
  `PaperLib.Dynamics.ChainComponent.mk_le_mk_iff`,
  `PaperLib.Dynamics.ChainComponent.mk_lt_mk_iff`, `PaperLib.Dynamics.chainSetoidOn`,
  `PaperLib.Dynamics.ChainComponentOn`, `PaperLib.Dynamics.ChainComponentOn.toChainComponent`,
  `PaperLib.Dynamics.chainComponentOrderIsoOfConj`.
- `PaperLib.Dynamics.PosFuncChainLe`, `PaperLib.Dynamics.PosFuncChainLe.chainLe`,
  `PaperLib.Dynamics.PosFuncChainLe.trans`, `PaperLib.Dynamics.posFuncChainRecurrentSet`,
  `PaperLib.Dynamics.posFuncChainSetoid`, `PaperLib.Dynamics.PosFuncChainComponent`,
  `PaperLib.Dynamics.exists_continuous_pos_delta_of_continuous`,
  `PaperLib.Dynamics.PosFuncChainLe.map_of_conj`,
  `PaperLib.Dynamics.posFuncChainComponentOrderIsoOfConj`.
- `PaperLib.Dynamics.exists_chainLe_chainRecurrentPt_of_isCompact`,
  `PaperLib.Dynamics.exists_chainRecurrentPt_of_isCompact`,
  `PaperLib.Dynamics.exists_forall_chainLe_of_chainLe_seq`,
  `PaperLib.Dynamics.exists_lt_forall_lt_of_strictAnti_chainComponent`.
- `PaperLib.Dynamics.chainComponent_unitInterval_sq_lt`,
  `PaperLib.Dynamics.exists_nontrivial_strictLt_chainComponent`,
  `PaperLib.Dynamics.exists_nontrivial_discontinuous_chainRecurrentSet`.
-/

public section

open Set Function Filter
open scoped Topology
open Dynamics

namespace PaperLib.Dynamics

section StepChainHelpers

private def StepChain {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
    s 0 = x ∧ s (Fin.last n) = y ∧ ∀ i : Fin n, R (s i.castSucc) (s i.succ)

private lemma stepChain_single {X : Type*} (R : X → X → Prop) {x y : X} (h : R x y) :
    StepChain R x y := by
  refine ⟨1, le_rfl, fun j ↦ if j.1 = 0 then x else y, rfl, rfl, fun i ↦ ?_⟩
  have hi0 : i.1 = 0 := by omega
  have hcast : (if i.castSucc.1 = 0 then x else y) = x := by
    simp only [Fin.val_castSucc, hi0, ↓reduceIte]
  have hsucc : (if i.succ.1 = 0 then x else y) = y := by
    simp only [Fin.val_succ, hi0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  dsimp only
  rwa [hcast, hsucc]

private lemma stepChain_trans {X : Type*} (R : X → X → Prop) {x y z : X}
    (hxy : StepChain R x y) (hyz : StepChain R y z) : StepChain R x z := by
  rcases hxy with ⟨n₁, hn₁, s₁, h10, h1last, h1step⟩
  rcases hyz with ⟨n₂, hn₂, s₂, h20, h2last, h2step⟩
  let s : Fin (n₁ + n₂ + 1) → X := fun j ↦
    if h : j.1 ≤ n₁ then s₁ ⟨j.1, by omega⟩ else s₂ ⟨j.1 - n₁, by omega⟩
  refine ⟨n₁ + n₂, by omega, s, ?_, ?_, fun i ↦ ?_⟩
  · simp only [s, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact h10
  · have hnot : ¬ (n₁ + n₂ ≤ n₁) := by omega
    simp only [s, Fin.val_last, hnot, ↓reduceDIte]
    have hidx : (⟨n₁ + n₂ - n₁, by omega⟩ : Fin (n₂ + 1)) = Fin.last n₂ :=
      Fin.ext (by simp)
    rw [hidx, h2last]
  · by_cases hi_lt : i.1 < n₁
    · have hc : i.castSucc.1 ≤ n₁ := by simp only [Fin.val_castSucc]; omega
      have hs : i.succ.1 ≤ n₁ := by simp only [Fin.val_succ]; omega
      simp only [s, hc, hs, ↓reduceDIte]
      exact h1step ⟨i.1, hi_lt⟩
    · by_cases hi_eq : i.1 = n₁
      · have hc : i.castSucc.1 ≤ n₁ := by simp only [Fin.val_castSucc, hi_eq, le_refl]
        have hs : ¬ i.succ.1 ≤ n₁ := by simp only [Fin.val_succ, hi_eq]; omega
        simp only [s, hc, hs, ↓reduceDIte]
        have hidx₁ : (⟨i.castSucc.1, by omega⟩ : Fin (n₁ + 1)) = Fin.last n₁ :=
          Fin.ext (by simp [hi_eq])
        have hidx₂ : (⟨i.succ.1 - n₁, by omega⟩ : Fin (n₂ + 1)) = (⟨0, hn₂⟩ : Fin n₂).succ :=
          Fin.ext (by simp [hi_eq])
        rw [hidx₁, h1last, ← h20, hidx₂]
        exact h2step ⟨0, hn₂⟩
      · have hc : ¬ i.castSucc.1 ≤ n₁ := by simp only [Fin.val_castSucc]; omega
        have hs : ¬ i.succ.1 ≤ n₁ := by simp only [Fin.val_succ]; omega
        simp only [s, hc, hs, ↓reduceDIte]
        let k : Fin n₂ := ⟨i.1 - n₁, by omega⟩
        have hidx₁ : (⟨i.castSucc.1 - n₁, by omega⟩ : Fin (n₂ + 1)) = k.castSucc :=
          Fin.ext (by simp [k])
        have hidx₂ : (⟨i.succ.1 - n₁, by omega⟩ : Fin (n₂ + 1)) = k.succ :=
          Fin.ext (by simp only [Fin.val_succ, k]; omega)
        rw [hidx₁, hidx₂]
        exact h2step k

private lemma stepChain_mono {X : Type*} (R₁ R₂ : X → X → Prop)
    (hR : ∀ a b, R₁ a b → R₂ a b) {x y : X} (h : StepChain R₁ x y) : StepChain R₂ x y := by
  rcases h with ⟨n, hn, s, hs0, hsn, hsstep⟩
  exact ⟨n, hn, s, hs0, hsn, fun i ↦ hR _ _ (hsstep i)⟩

private lemma stepChain_map {X Y : Type*} (R₁ : X → X → Prop) (R₂ : Y → Y → Prop)
    (φ : X → Y) (hφ : ∀ a b, R₁ a b → R₂ (φ a) (φ b)) {x y : X} (h : StepChain R₁ x y) :
    StepChain R₂ (φ x) (φ y) := by
  rcases h with ⟨n, hn, s, hs0, hsn, hsstep⟩
  refine ⟨n, hn, φ ∘ s, ?_, ?_, fun i ↦ hφ _ _ (hsstep i)⟩
  · simp [hs0]
  · simp [hsn]

end StepChainHelpers

/-! ### Metric chain reachability (`ChainLe`) -/

section ChainLe

variable {X : Type*} [PseudoMetricSpace X]

/-- Metric chain reachability `ChainLe f x y`: for every `ε > 0`, there exist `n ≥ 1` and a
finite `ε`-chain `s : Fin (n + 1) → X` from `x` to `y` with `dist (f (s i)) (s (i + 1)) < ε`
for all `i : Fin n`. -/
@[expose]
def ChainLe (f : X → X) (x y : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
    s 0 = x ∧ s (Fin.last n) = y ∧ ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε

/-- Definitional expansion of `PaperLib.Dynamics.ChainLe`. -/
lemma chainLe_def (f : X → X) (x y : X) :
    ChainLe f x y = (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
      s 0 = x ∧ s (Fin.last n) = y ∧ ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε) :=
  rfl

/-- Logical characterization of `PaperLib.Dynamics.ChainLe`. -/
@[grind =]
lemma chainLe_iff {f : X → X} {x y : X} :
    ChainLe f x y ↔ ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
      s 0 = x ∧ s (Fin.last n) = y ∧ ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε :=
  Iff.rfl

/-- Transitivity of metric chain reachability `ChainLe`. -/
theorem ChainLe.trans {f : X → X} {x y z : X} (hxy : ChainLe f x y) (hyz : ChainLe f y z) :
    ChainLe f x z := fun ε hε ↦
  stepChain_trans (fun a b ↦ dist (f a) b < ε) (hxy ε hε) (hyz ε hε)

/-- Every point `x` chain-reaches its immediate image `f x`. -/
theorem chainLe_self_map (f : X → X) (x : X) : ChainLe f x (f x) := fun ε hε ↦
  stepChain_single (fun a b ↦ dist (f a) b < ε) (by simpa only [dist_self] using hε)

/-- Every point `x` chain-reaches `f^[n] x` for every `n ≥ 1`. -/
theorem chainLe_iterate_of_pos (f : X → X) (x : X) {n : ℕ} (hn : 1 ≤ n) :
    ChainLe f x (f^[n] x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simpa only [zero_add, Function.iterate_one] using chainLe_self_map f x
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, Function.iterate_succ_apply']
    exact (ih (Nat.succ_le_succ (Nat.zero_le k))).trans (chainLe_self_map f _)

/-- If `ChainLe f x y`, then `ChainLe f x (f y)`. -/
theorem ChainLe.map_right {f : X → X} {x y : X} (h : ChainLe f x y) : ChainLe f x (f y) :=
  h.trans (chainLe_self_map f y)

/-- If `ChainLe f (f x) y`, then `ChainLe f x y`. -/
theorem ChainLe.map_left {f : X → X} {x y : X} (h : ChainLe f (f x) y) : ChainLe f x y :=
  (chainLe_self_map f x).trans h

/-- Self-reachability `ChainLe f x x` is equivalent to `Dynamics.IsChainRecurrentPt f x`. -/
theorem chainLe_self_iff_isChainRecurrentPt (f : X → X) (x : X) :
    ChainLe f x x ↔ IsChainRecurrentPt f x := by
  rw [isChainRecurrentPt_iff]
  refine ⟨fun h E hE ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hE
    exact stepChain_mono (fun a b ↦ dist (f a) b < ε) (fun a b ↦ (f a, b) ∈ E)
      (fun a b hab ↦ hsub hab) (h ε hε)
  · exact h {p : X × X | dist p.1 p.2 < ε}
      (Metric.mem_uniformity_dist.mpr ⟨ε, hε, fun {_ _} hlt ↦ hlt⟩)

/-- Membership in `Dynamics.chainRecurrentSet f` is equivalent to `ChainLe f x x`. -/
theorem mem_chainRecurrentSet_iff_chainLe (f : X → X) (x : X) :
    x ∈ chainRecurrentSet f ↔ ChainLe f x x := by
  rw [mem_chainRecurrentSet_iff, chainLe_self_iff_isChainRecurrentPt]

/-- For an arbitrary (possibly discontinuous) map `f : X → X`, the forward chain-reachable set
`{y : X | ChainLe f x y}` is closed in `X`. -/
theorem ChainLe.isClosed_setOf (f : X → X) (x : X) : IsClosed {y : X | ChainLe f x y} := by
  rw [← closure_subset_iff_isClosed]
  intro y hy ε hε
  obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
  obtain ⟨n, hn, t, ht0, htn, htstep⟩ := hz (ε / 2) (half_pos hε)
  let s : Fin (n + 1) → X := fun j ↦ if j = Fin.last n then y else t j
  refine ⟨n, hn, s, ?_, by simp [s], fun i ↦ ?_⟩
  · have h0ne : (0 : Fin (n + 1)) ≠ Fin.last n := by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at this; omega
    simp only [s, h0ne, ↓reduceIte, ht0]
  · have hcast : i.castSucc ≠ Fin.last n := by
      intro h; have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at this; omega
    rw [show s i.castSucc = t i.castSucc by simp only [s, hcast, ↓reduceIte]]
    by_cases hlast : i.succ = Fin.last n
    · rw [show s i.succ = y by simp only [s, hlast, ↓reduceIte]]
      have hti : dist (f (t i.castSucc)) z < ε / 2 := by
        rw [← htn, ← hlast]
        exact htstep i
      calc
        dist (f (t i.castSucc)) y ≤ dist (f (t i.castSucc)) z + dist z y := dist_triangle _ _ _
        _ = dist (f (t i.castSucc)) z + dist y z := by rw [dist_comm z y]
        _ < ε / 2 + ε / 2 := add_lt_add hti hyz
        _ = ε := add_halves ε
    · rw [show s i.succ = t i.succ by simp only [s, hlast, ↓reduceIte]]
      exact (htstep i).trans (half_lt_self hε)

end ChainLe

/-! ### Topological open-cover chain reachability (`TopChainLe`) -/

section TopChainLe

universe u v

/-- Topological open-cover chain reachability `TopChainLe f x y`: for every open cover
`U : ι → Set X`, there exist `n ≥ 1` and a finite chain `s : Fin (n + 1) → X` from `x` to `y`
such that each pair `(f (s k), s (k + 1))` lies inside a common cover member `U i`. -/
@[expose]
def TopChainLe {X : Type u} [TopologicalSpace X] (f : X → X) (x y : X) : Prop :=
  ∀ {ι : Type u} (U : ι → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i = Set.univ) →
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
      s 0 = x ∧ s (Fin.last n) = y ∧ ∀ k : Fin n, ∃ i, f (s k.castSucc) ∈ U i ∧ s k.succ ∈ U i

/-- Definitional expansion of `PaperLib.Dynamics.TopChainLe`. -/
lemma topChainLe_def {X : Type u} [TopologicalSpace X] (f : X → X) (x y : X) :
    TopChainLe f x y =
      (∀ {ι : Type u} (U : ι → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i = Set.univ) →
        ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
          s 0 = x ∧ s (Fin.last n) = y ∧
            ∀ k : Fin n, ∃ i, f (s k.castSucc) ∈ U i ∧ s k.succ ∈ U i) :=
  rfl

/-- Logical characterization of `PaperLib.Dynamics.TopChainLe`. -/
@[grind =]
lemma topChainLe_iff {X : Type u} [TopologicalSpace X] {f : X → X} {x y : X} :
    TopChainLe f x y ↔
      ∀ {ι : Type u} (U : ι → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i = Set.univ) →
        ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
          s 0 = x ∧ s (Fin.last n) = y ∧
            ∀ k : Fin n, ∃ i, f (s k.castSucc) ∈ U i ∧ s k.succ ∈ U i :=
  Iff.rfl

/-- Universe-polymorphic elimination for `PaperLib.Dynamics.TopChainLe` over any indexed open cover
`U : ι → Set X`. -/
theorem TopChainLe.exists_chain {X : Type u} [TopologicalSpace X] {f : X → X} {x y : X}
    (h : TopChainLe f x y) {ι : Sort v} (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = Set.univ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
      s 0 = x ∧ s (Fin.last n) = y ∧ ∀ k : Fin n, ∃ i, f (s k.castSucc) ∈ U i ∧ s k.succ ∈ U i := by
  let V : Set.range U → Set X := Subtype.val
  have hV_open : ∀ W : Set.range U, IsOpen (V W) := by
    rintro ⟨W, i, rfl⟩
    exact hU i
  have hV_cov : ⋃ W : Set.range U, V W = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, V]
    have hz : z ∈ ⋃ i, U i := hcov.symm ▸ Set.mem_univ z
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact ⟨⟨U i, ⟨i, rfl⟩⟩, hi⟩
  obtain ⟨n, hn, s, hs0, hsn, hsstep⟩ := h V hV_open hV_cov
  refine ⟨n, hn, s, hs0, hsn, fun k ↦ ?_⟩
  obtain ⟨⟨W, i, rfl⟩, hfk, hsk⟩ := hsstep k
  exact ⟨i, hfk, hsk⟩

/-- Set-of-sets open-cover characterization of `PaperLib.Dynamics.TopChainLe`. -/
theorem topChainLe_iff_forall_set_cover {X : Type u} [TopologicalSpace X] {f : X → X} {x y : X} :
    TopChainLe f x y ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
        ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
          s 0 = x ∧ s (Fin.last n) = y ∧
            ∀ k : Fin n, ∃ U ∈ 𝒰, f (s k.castSucc) ∈ U ∧ s k.succ ∈ U := by
  rw [topChainLe_iff]
  refine ⟨fun h 𝒰 h𝒰 hcov ↦ ?_, fun h {ι} U hU hcov ↦ ?_⟩
  · obtain ⟨n, hn, s, hs0, hsn, hsstep⟩ :=
      h (fun U : 𝒰 ↦ U.1) (fun U ↦ h𝒰 U.1 U.2) (by rwa [← Set.sUnion_eq_iUnion])
    exact ⟨n, hn, s, hs0, hsn, fun k ↦ by
      obtain ⟨U, h1, h2⟩ := hsstep k
      exact ⟨U.1, U.2, h1, h2⟩⟩
  · obtain ⟨n, hn, s, hs0, hsn, hsstep⟩ := h (Set.range U)
      (by rintro _ ⟨i, rfl⟩; exact hU i) (by rwa [Set.sUnion_range])
    refine ⟨n, hn, s, hs0, hsn, fun k ↦ ?_⟩
    obtain ⟨_, ⟨i, rfl⟩, h1, h2⟩ := hsstep k
    exact ⟨i, h1, h2⟩

/-- Transitivity of topological open-cover chain reachability `TopChainLe`. -/
theorem TopChainLe.trans {X : Type u} [TopologicalSpace X] {f : X → X} {x y z : X}
    (hxy : TopChainLe f x y) (hyz : TopChainLe f y z) : TopChainLe f x z := fun U hU hcov ↦
  stepChain_trans (fun a b ↦ ∃ i, f a ∈ U i ∧ b ∈ U i) (hxy U hU hcov) (hyz U hU hcov)

/-- Every point `x` topologically chain-reaches `f x`. -/
theorem topChainLe_self_map {X : Type u} [TopologicalSpace X] (f : X → X) (x : X) :
    TopChainLe f x (f x) := fun U _ hcov ↦ by
  have hfx : f x ∈ ⋃ i, U i := hcov.symm ▸ Set.mem_univ (f x)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hfx
  exact stepChain_single (fun a b ↦ ∃ i, f a ∈ U i ∧ b ∈ U i) ⟨i, hi, hi⟩

/-- Pushforward of `TopChainLe` along any continuous semiconjugacy `h : X → Y`. -/
theorem TopChainLe.map_of_semiconj {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → X} {g : Y → Y}
    {h : X → Y} (hh : Continuous h) (hconj : Function.Semiconj h f g)
    {x y : X} (hxy : TopChainLe f x y) :
    TopChainLe g (h x) (h y) := by
  intro ι V hV hcov
  let U : ι → Set X := fun i ↦ h ⁻¹' V i
  have hU : ∀ i, IsOpen (U i) := fun i ↦ (hV i).preimage hh
  have hUcov : ⋃ i, U i = Set.univ := by
    rw [← Set.preimage_iUnion, hcov, Set.preimage_univ]
  refine stepChain_map (fun a b ↦ ∃ i, f a ∈ U i ∧ b ∈ U i)
    (fun a b ↦ ∃ i, g a ∈ V i ∧ b ∈ V i) h (fun a b ⟨i, ha, hb⟩ ↦ ⟨i, ?_, hb⟩)
    (hxy.exists_chain U hU hUcov)
  rw [← hconj a]
  exact ha

/-- Pushforward of `TopChainLe` along a topological conjugacy `h : X ≃ₜ Y`. -/
theorem TopChainLe.map_of_conj {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → X} {g : Y → Y}
    (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g) {x y : X} (hxy : TopChainLe f x y) :
    TopChainLe g (h x) (h y) :=
  hxy.map_of_semiconj h.continuous hconj

private lemma semiconj_homeomorph_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {h : X ≃ₜ Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj h f g) :
    Function.Semiconj h.symm g f := fun y ↦
  h.injective (by rw [h.apply_symm_apply, hconj, h.apply_symm_apply])

/-- Topological conjugacy invariance of `TopChainLe`. -/
theorem topChainLe_iff_of_conj {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → X} {g : Y → Y}
    (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g) (x y : X) :
    TopChainLe f x y ↔ TopChainLe g (h x) (h y) :=
  ⟨fun hxy ↦ hxy.map_of_conj h hconj, fun hxy ↦ by
    have h' : TopChainLe f (h.symm (h x)) (h.symm (h y)) :=
      hxy.map_of_conj h.symm (semiconj_homeomorph_symm hconj)
    rwa [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at h'⟩

/-- On any pseudometric space, open-cover chain reachability implies metric chain reachability. -/
theorem TopChainLe.chainLe {X : Type u} [PseudoMetricSpace X] {f : X → X} {x y : X}
    (h : TopChainLe f x y) : ChainLe f x y := by
  intro ε hε
  let U : X → Set X := fun z ↦ Metric.ball z (ε / 2)
  have hU : ∀ z, IsOpen (U z) := fun _ ↦ Metric.isOpen_ball
  have hcov : ⋃ z, U z = Set.univ := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, U]
    exact ⟨w, Metric.mem_ball_self (half_pos hε)⟩
  refine stepChain_mono (fun a b ↦ ∃ z, f a ∈ U z ∧ b ∈ U z)
    (fun a b ↦ dist (f a) b < ε) (fun a b ⟨z, ha, hb⟩ ↦ ?_) (h U hU hcov)
  rw [Metric.mem_ball] at ha hb
  calc
    dist (f a) b ≤ dist (f a) z + dist z b := dist_triangle _ _ _
    _ = dist (f a) z + dist b z := by rw [dist_comm z b]
    _ < ε / 2 + ε / 2 := add_lt_add ha hb
    _ = ε := add_halves ε

/-- On a compact pseudometric space, metric chain reachability implies open-cover chain
reachability via the Lebesgue number lemma. -/
theorem ChainLe.topChainLe_of_compactSpace {X : Type u} [PseudoMetricSpace X] [CompactSpace X]
    {f : X → X} {x y : X} (h : ChainLe f x y) : TopChainLe f x y := by
  intro ι U hU hcov
  obtain ⟨δ, hδ, hδ'⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU (by simp [hcov])
  refine stepChain_mono (fun a b ↦ dist (f a) b < δ)
    (fun a b ↦ ∃ i, f a ∈ U i ∧ b ∈ U i) (fun a b hab ↦ ?_) (h δ hδ)
  obtain ⟨i, hi⟩ := hδ' (f a) (Set.mem_univ _)
  refine ⟨i, hi (Metric.mem_ball_self hδ), hi ?_⟩
  rw [Metric.mem_ball, dist_comm]
  exact hab

/-- On a compact pseudometric space, open-cover chain reachability coincides with metric chain
reachability. -/
theorem topChainLe_iff_chainLe_of_compactSpace {X : Type u} [PseudoMetricSpace X] [CompactSpace X]
    (f : X → X) (x y : X) : TopChainLe f x y ↔ ChainLe f x y :=
  ⟨TopChainLe.chainLe, ChainLe.topChainLe_of_compactSpace⟩

/-- Conjugacy invariance of `ChainLe` between compact pseudometric spaces. -/
theorem chainLe_iff_of_conj_of_compactSpace {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] {f : X → X} {g : Y → Y}
    (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g) (x y : X) :
    ChainLe f x y ↔ ChainLe g (h x) (h y) := by
  have hY : CompactSpace Y := h.symm.isClosedEmbedding.compactSpace
  rw [← topChainLe_iff_chainLe_of_compactSpace, ← topChainLe_iff_chainLe_of_compactSpace]
  exact topChainLe_iff_of_conj h hconj x y

/-- Conjugacy invariance of `chainRecurrentSet` between compact pseudometric spaces. -/
theorem mem_chainRecurrentSet_iff_of_conj_of_compactSpace {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] {f : X → X} {g : Y → Y}
    (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g) (x : X) :
    x ∈ chainRecurrentSet f ↔ h x ∈ chainRecurrentSet g := by
  rw [mem_chainRecurrentSet_iff_chainLe, mem_chainRecurrentSet_iff_chainLe]
  exact chainLe_iff_of_conj_of_compactSpace h hconj x x

end TopChainLe

/-! ### Chain-component posets (`ChainComponent`, `ChainComponentOn`) -/

section ChainComponent

variable {X : Type*} [PseudoMetricSpace X]

/-- Equivalence relation on `chainRecurrentSet f` identifying mutually chain-reachable points:
`x ≈ y ↔ ChainLe f x.1 y.1 ∧ ChainLe f y.1 x.1`. -/
@[expose]
def chainSetoid (f : X → X) : Setoid (chainRecurrentSet f) where
  r x y := ChainLe f x.1 y.1 ∧ ChainLe f y.1 x.1
  iseqv :=
    { refl := fun x ↦
        ⟨(mem_chainRecurrentSet_iff_chainLe f x.1).mp x.2,
          (mem_chainRecurrentSet_iff_chainLe f x.1).mp x.2⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩ }

/-- Characterization of the relation in `PaperLib.Dynamics.chainSetoid`. -/
@[simp, grind =]
lemma chainSetoid_r (f : X → X) (x y : chainRecurrentSet f) :
    (chainSetoid f).r x y ↔ ChainLe f x.1 y.1 ∧ ChainLe f y.1 x.1 :=
  Iff.rfl

/-- The poset of chain components of `f : X → X`, defined as the quotient of
`chainRecurrentSet f` by mutual chain reachability, ordered in the Lyapunov-decreasing direction
`[x] ≤ [y] ↔ ChainLe f y.1 x.1`. -/
abbrev ChainComponent (f : X → X) : Type _ :=
  Quotient (chainSetoid f)

instance instPartialOrderChainComponent (f : X → X) : PartialOrder (ChainComponent f) where
  le := Quotient.lift₂ (fun x y ↦ ChainLe f y.1 x.1) fun _ _ _ _ hx hy ↦
    propext ⟨fun h ↦ hy.2.trans (h.trans hx.1), fun h ↦ hy.1.trans (h.trans hx.2)⟩
  le_refl := fun a ↦ Quotient.inductionOn a fun x ↦
    (mem_chainRecurrentSet_iff_chainLe f x.1).mp x.2
  le_trans := fun a b c ↦ Quotient.inductionOn₃ a b c fun _ _ _ hab hbc ↦ hbc.trans hab
  le_antisymm := fun a b ↦ Quotient.inductionOn₂ a b fun _ _ hab hba ↦
    Quotient.sound ⟨hba, hab⟩

namespace ChainComponent

/-- Order characterization on `ChainComponent f`: `[x] ≤ [y] ↔ ChainLe f y.1 x.1`. -/
@[simp, grind =]
theorem mk_le_mk_iff {f : X → X} {x y : chainRecurrentSet f} :
    Quotient.mk (chainSetoid f) x ≤ Quotient.mk (chainSetoid f) y ↔ ChainLe f y.1 x.1 :=
  Iff.rfl

/-- Strict order characterization on `ChainComponent f`. -/
@[simp, grind =]
theorem mk_lt_mk_iff {f : X → X} {x y : chainRecurrentSet f} :
    Quotient.mk (chainSetoid f) x < Quotient.mk (chainSetoid f) y ↔
      ChainLe f y.1 x.1 ∧ ¬ ChainLe f x.1 y.1 :=
  lt_iff_le_not_ge

/-- Equality characterization on `ChainComponent f`. -/
@[simp, grind =]
theorem mk_eq_mk_iff {f : X → X} {x y : chainRecurrentSet f} :
    Quotient.mk (chainSetoid f) x = Quotient.mk (chainSetoid f) y ↔
      ChainLe f x.1 y.1 ∧ ChainLe f y.1 x.1 :=
  Quotient.eq

end ChainComponent

/-- Subset equivalence relation on `J ⊆ chainRecurrentSet f` identifying mutually chain-reachable
points. -/
@[expose]
def chainSetoidOn (f : X → X) (J : Set X) (hJ : J ⊆ chainRecurrentSet f) : Setoid J where
  r x y := ChainLe f x.1 y.1 ∧ ChainLe f y.1 x.1
  iseqv :=
    { refl := fun x ↦
        ⟨(mem_chainRecurrentSet_iff_chainLe f x.1).mp (hJ x.2),
          (mem_chainRecurrentSet_iff_chainLe f x.1).mp (hJ x.2)⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩ }

/-- Characterization of the relation in `PaperLib.Dynamics.chainSetoidOn`. -/
lemma chainSetoidOn_r (f : X → X) (J : Set X) (hJ : J ⊆ chainRecurrentSet f) (x y : J) :
    (chainSetoidOn f J hJ).r x y ↔ ChainLe f x.1 y.1 ∧ ChainLe f y.1 x.1 :=
  Iff.rfl

/-- Chain-component poset restricted to a subset `J ⊆ chainRecurrentSet f`. -/
abbrev ChainComponentOn (f : X → X) (J : Set X) (hJ : J ⊆ chainRecurrentSet f) : Type _ :=
  Quotient (chainSetoidOn f J hJ)

instance instPartialOrderChainComponentOn (f : X → X) (J : Set X)
    (hJ : J ⊆ chainRecurrentSet f) : PartialOrder (ChainComponentOn f J hJ) where
  le := Quotient.lift₂ (fun x y ↦ ChainLe f y.1 x.1) fun _ _ _ _ hx hy ↦
    propext ⟨fun h ↦ hy.2.trans (h.trans hx.1), fun h ↦ hy.1.trans (h.trans hx.2)⟩
  le_refl := fun a ↦ Quotient.inductionOn a fun x ↦
    (mem_chainRecurrentSet_iff_chainLe f x.1).mp (hJ x.2)
  le_trans := fun a b c ↦ Quotient.inductionOn₃ a b c fun _ _ _ hab hbc ↦ hbc.trans hab
  le_antisymm := fun a b ↦ Quotient.inductionOn₂ a b fun _ _ hab hba ↦
    Quotient.sound ⟨hba, hab⟩

namespace ChainComponentOn

/-- Order characterization on `ChainComponentOn f J hJ`: `[x] ≤ [y] ↔ ChainLe f y.1 x.1`. -/
theorem mk_le_mk_iff {f : X → X} {J : Set X} {hJ : J ⊆ chainRecurrentSet f} {x y : J} :
    Quotient.mk (chainSetoidOn f J hJ) x ≤ Quotient.mk (chainSetoidOn f J hJ) y ↔
      ChainLe f y.1 x.1 :=
  Iff.rfl

/-- Strict order characterization on `ChainComponentOn f J hJ`. -/
theorem mk_lt_mk_iff {f : X → X} {J : Set X} {hJ : J ⊆ chainRecurrentSet f} {x y : J} :
    Quotient.mk (chainSetoidOn f J hJ) x < Quotient.mk (chainSetoidOn f J hJ) y ↔
      ChainLe f y.1 x.1 ∧ ¬ ChainLe f x.1 y.1 :=
  lt_iff_le_not_ge

/-- Equality characterization on `ChainComponentOn f J hJ`. -/
theorem mk_eq_mk_iff {f : X → X} {J : Set X} {hJ : J ⊆ chainRecurrentSet f} {x y : J} :
    Quotient.mk (chainSetoidOn f J hJ) x = Quotient.mk (chainSetoidOn f J hJ) y ↔
      ChainLe f x.1 y.1 ∧ ChainLe f y.1 x.1 :=
  Quotient.eq

/-- Canonical order embedding from `ChainComponentOn f J hJ` into `ChainComponent f`. -/
@[expose]
def toChainComponent (f : X → X) {J : Set X} (hJ : J ⊆ chainRecurrentSet f) :
    ChainComponentOn f J hJ ↪o ChainComponent f where
  toFun := Quotient.map (fun x ↦ ⟨x.1, hJ x.2⟩) fun _ _ hxy ↦ hxy
  inj' := fun a b ↦ Quotient.inductionOn₂ a b fun _ _ hxy ↦
    Quotient.sound ((ChainComponent.mk_eq_mk_iff).mp hxy)
  map_rel_iff' := fun {a b} ↦ Quotient.inductionOn₂ a b fun _ _ ↦ Iff.rfl

/-- Application of `ChainComponentOn.toChainComponent` on a quotient class. -/
@[simp]
theorem toChainComponent_mk (f : X → X) {J : Set X} (hJ : J ⊆ chainRecurrentSet f) (x : J) :
    toChainComponent f hJ (Quotient.mk (chainSetoidOn f J hJ) x) =
      Quotient.mk (chainSetoid f) ⟨x.1, hJ x.2⟩ :=
  rfl

end ChainComponentOn

end ChainComponent

section ChainComponentConjugacy

/-- Order isomorphism `ChainComponent f ≃o ChainComponent g` induced by a topological conjugacy
`h : X ≃ₜ Y` between compact pseudometric spaces. -/
@[expose]
def chainComponentOrderIsoOfConj {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] {f : X → X} {g : Y → Y} (h : X ≃ₜ Y)
    (hconj : Function.Semiconj h f g) : ChainComponent f ≃o ChainComponent g where
  toFun := Quotient.map
    (fun x ↦ ⟨h x.1, (mem_chainRecurrentSet_iff_of_conj_of_compactSpace h hconj x.1).mp x.2⟩)
    fun x y hxy ↦
      ⟨(chainLe_iff_of_conj_of_compactSpace h hconj x.1 y.1).mp hxy.1,
        (chainLe_iff_of_conj_of_compactSpace h hconj y.1 x.1).mp hxy.2⟩
  invFun := Quotient.map
    (fun y ↦ ⟨h.symm y.1,
      (mem_chainRecurrentSet_iff_of_conj_of_compactSpace h hconj (h.symm y.1)).mpr
        (by simpa only [Homeomorph.apply_symm_apply] using y.2)⟩)
    fun x y hxy ↦
      ⟨(chainLe_iff_of_conj_of_compactSpace h hconj (h.symm x.1) (h.symm y.1)).mpr
          (by simpa only [Homeomorph.apply_symm_apply] using hxy.1),
        (chainLe_iff_of_conj_of_compactSpace h hconj (h.symm y.1) (h.symm x.1)).mpr
          (by simpa only [Homeomorph.apply_symm_apply] using hxy.2)⟩
  left_inv := fun a ↦ Quotient.inductionOn a fun x ↦ by
    change Quotient.mk (chainSetoid f) ⟨h.symm (h x.1), _⟩ = Quotient.mk (chainSetoid f) x
    congr 1
    exact Subtype.ext (h.symm_apply_apply x.1)
  right_inv := fun b ↦ Quotient.inductionOn b fun y ↦ by
    change Quotient.mk (chainSetoid g) ⟨h (h.symm y.1), _⟩ = Quotient.mk (chainSetoid g) y
    congr 1
    exact Subtype.ext (h.apply_symm_apply y.1)
  map_rel_iff' := fun {a b} ↦ Quotient.inductionOn₂ a b fun x y ↦ by
    change ChainLe g (h y.1) (h x.1) ↔ ChainLe f y.1 x.1
    exact (chainLe_iff_of_conj_of_compactSpace h hconj y.1 x.1).symm

/-- Action of `chainComponentOrderIsoOfConj` on quotient classes. -/
@[simp]
theorem chainComponentOrderIsoOfConj_mk {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] {f : X → X} {g : Y → Y} (h : X ≃ₜ Y)
    (hconj : Function.Semiconj h f g) (x : chainRecurrentSet f) :
    chainComponentOrderIsoOfConj h hconj (Quotient.mk (chainSetoid f) x) =
      Quotient.mk (chainSetoid g)
        ⟨h x.1, (mem_chainRecurrentSet_iff_of_conj_of_compactSpace h hconj x.1).mp x.2⟩ :=
  rfl

/-- Action of `(chainComponentOrderIsoOfConj h hconj).symm` on quotient classes. -/
@[simp]
theorem chainComponentOrderIsoOfConj_symm_mk {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] {f : X → X} {g : Y → Y} (h : X ≃ₜ Y)
    (hconj : Function.Semiconj h f g) (y : chainRecurrentSet g) :
    (chainComponentOrderIsoOfConj h hconj).symm (Quotient.mk (chainSetoid g) y) =
      Quotient.mk (chainSetoid f)
        ⟨h.symm y.1, (mem_chainRecurrentSet_iff_of_conj_of_compactSpace h hconj (h.symm y.1)).mpr
          (by simpa only [Homeomorph.apply_symm_apply] using y.2)⟩ :=
  rfl

end ChainComponentConjugacy

/-! ### Positive continuous function chains (`PosFuncChainLe`, `PosFuncChainComponent`) -/

section PosFuncChain

variable {X : Type*} [PseudoMetricSpace X]

/-- Positive-continuous-function chain reachability `PosFuncChainLe f x y`: for every positive
continuous function `ε : C(X, ℝ)`, there exist `n ≥ 1` and a chain `s : Fin (n + 1) → X` from
`x` to `y` satisfying `dist (f (s i.castSucc)) (s i.succ) < ε (f (s i.castSucc))` for every
`i : Fin n`. -/
@[expose]
def PosFuncChainLe (f : X → X) (x y : X) : Prop :=
  ∀ ε : C(X, ℝ), (∀ z : X, 0 < ε z) →
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
      s 0 = x ∧ s (Fin.last n) = y ∧
        ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε (f (s i.castSucc))

/-- Definitional expansion of `PaperLib.Dynamics.PosFuncChainLe`. -/
lemma posFuncChainLe_def (f : X → X) (x y : X) :
    PosFuncChainLe f x y =
      (∀ ε : C(X, ℝ), (∀ z : X, 0 < ε z) →
        ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
          s 0 = x ∧ s (Fin.last n) = y ∧
            ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε (f (s i.castSucc))) :=
  rfl

/-- Logical characterization of `PaperLib.Dynamics.PosFuncChainLe`. -/
@[grind =]
lemma posFuncChainLe_iff {f : X → X} {x y : X} :
    PosFuncChainLe f x y ↔
      ∀ ε : C(X, ℝ), (∀ z : X, 0 < ε z) →
        ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
          s 0 = x ∧ s (Fin.last n) = y ∧
            ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε (f (s i.castSucc)) :=
  Iff.rfl

/-- Positive-function chain reachability implies constant-modulus chain reachability `ChainLe`. -/
theorem PosFuncChainLe.chainLe {f : X → X} {x y : X} (h : PosFuncChainLe f x y) :
    ChainLe f x y := by
  intro c hc
  exact h (ContinuousMap.const X c) (fun _ ↦ hc)

/-- Transitivity of `PosFuncChainLe`. -/
theorem PosFuncChainLe.trans {f : X → X} {x y z : X} (hxy : PosFuncChainLe f x y)
    (hyz : PosFuncChainLe f y z) : PosFuncChainLe f x z := fun ε hε ↦
  stepChain_trans (fun a b ↦ dist (f a) b < ε (f a)) (hxy ε hε) (hyz ε hε)

/-- Every point `x` reaches `f x` in the `PosFuncChainLe` relation. -/
theorem posFuncChainLe_self_map (f : X → X) (x : X) : PosFuncChainLe f x (f x) := fun ε hε ↦
  stepChain_single (fun a b ↦ dist (f a) b < ε (f a)) (by simpa only [dist_self] using hε (f x))

/-- On a compact pseudometric space, `PosFuncChainLe` coincides with `ChainLe`. -/
theorem posFuncChainLe_iff_chainLe_of_compactSpace [CompactSpace X] (f : X → X) (x y : X) :
    PosFuncChainLe f x y ↔ ChainLe f x y := by
  refine ⟨PosFuncChainLe.chainLe, fun h ε hε ↦ ?_⟩
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn ⟨x, Set.mem_univ x⟩
    ε.continuous.continuousOn
  exact stepChain_mono (fun a b ↦ dist (f a) b < ε z₀) (fun a b ↦ dist (f a) b < ε (f a))
    (fun a _ ha ↦ lt_of_lt_of_le ha (hz₀ (Set.mem_univ (f a)))) (h (ε z₀) (hε z₀))

/-- Positive-function chain-recurrent set `{x : X | PosFuncChainLe f x x}`. -/
@[expose]
def posFuncChainRecurrentSet (f : X → X) : Set X :=
  {x : X | PosFuncChainLe f x x}

/-- Definitional expansion of `PaperLib.Dynamics.posFuncChainRecurrentSet`. -/
lemma posFuncChainRecurrentSet_def (f : X → X) :
    posFuncChainRecurrentSet f = {x : X | PosFuncChainLe f x x} :=
  rfl

/-- Membership characterization of `PaperLib.Dynamics.posFuncChainRecurrentSet`. -/
@[simp, grind =]
lemma mem_posFuncChainRecurrentSet_iff {f : X → X} {x : X} :
    x ∈ posFuncChainRecurrentSet f ↔ PosFuncChainLe f x x :=
  Iff.rfl

/-- Every positive-function chain-recurrent point is chain recurrent. -/
theorem posFuncChainRecurrentSet_subset_chainRecurrentSet (f : X → X) :
    posFuncChainRecurrentSet f ⊆ chainRecurrentSet f := fun x hx ↦
  (mem_chainRecurrentSet_iff_chainLe f x).mpr (PosFuncChainLe.chainLe hx)

/-- On a compact pseudometric space, `posFuncChainRecurrentSet f` equals `chainRecurrentSet f`. -/
theorem posFuncChainRecurrentSet_eq_chainRecurrentSet_of_compactSpace [CompactSpace X]
    (f : X → X) : posFuncChainRecurrentSet f = chainRecurrentSet f := by
  ext x
  rw [mem_posFuncChainRecurrentSet_iff, mem_chainRecurrentSet_iff_chainLe,
    posFuncChainLe_iff_chainLe_of_compactSpace]

/-- Equivalence relation on `posFuncChainRecurrentSet f` identifying mutually
`PosFuncChainLe`-reachable points. -/
@[expose]
def posFuncChainSetoid (f : X → X) : Setoid (posFuncChainRecurrentSet f) where
  r x y := PosFuncChainLe f x.1 y.1 ∧ PosFuncChainLe f y.1 x.1
  iseqv :=
    { refl := fun x ↦ ⟨x.2, x.2⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩ }

/-- Characterization of the relation in `PaperLib.Dynamics.posFuncChainSetoid`. -/
@[simp, grind =]
lemma posFuncChainSetoid_r (f : X → X) (x y : posFuncChainRecurrentSet f) :
    (posFuncChainSetoid f).r x y ↔ PosFuncChainLe f x.1 y.1 ∧ PosFuncChainLe f y.1 x.1 :=
  Iff.rfl

/-- Poset of positive-function chain components of `f : X → X`, ordered in the
Lyapunov-decreasing direction `[x] ≤ [y] ↔ PosFuncChainLe f y.1 x.1`. -/
abbrev PosFuncChainComponent (f : X → X) : Type _ :=
  Quotient (posFuncChainSetoid f)

instance instPartialOrderPosFuncChainComponent (f : X → X) :
    PartialOrder (PosFuncChainComponent f) where
  le := Quotient.lift₂ (fun x y ↦ PosFuncChainLe f y.1 x.1) fun _ _ _ _ hx hy ↦
    propext ⟨fun h ↦ hy.2.trans (h.trans hx.1), fun h ↦ hy.1.trans (h.trans hx.2)⟩
  le_refl := fun a ↦ Quotient.inductionOn a fun x ↦ x.2
  le_trans := fun a b c ↦ Quotient.inductionOn₃ a b c fun _ _ _ hab hbc ↦ hbc.trans hab
  le_antisymm := fun a b ↦ Quotient.inductionOn₂ a b fun _ _ hab hba ↦
    Quotient.sound ⟨hba, hab⟩

namespace PosFuncChainComponent

/-- Order characterization on `PosFuncChainComponent f`. -/
@[simp, grind =]
theorem mk_le_mk_iff {f : X → X} {x y : posFuncChainRecurrentSet f} :
    Quotient.mk (posFuncChainSetoid f) x ≤ Quotient.mk (posFuncChainSetoid f) y ↔
      PosFuncChainLe f y.1 x.1 :=
  Iff.rfl

/-- Strict order characterization on `PosFuncChainComponent f`. -/
@[simp, grind =]
theorem mk_lt_mk_iff {f : X → X} {x y : posFuncChainRecurrentSet f} :
    Quotient.mk (posFuncChainSetoid f) x < Quotient.mk (posFuncChainSetoid f) y ↔
      PosFuncChainLe f y.1 x.1 ∧ ¬ PosFuncChainLe f x.1 y.1 :=
  lt_iff_le_not_ge

/-- Equality characterization on `PosFuncChainComponent f`. -/
@[simp, grind =]
theorem mk_eq_mk_iff {f : X → X} {x y : posFuncChainRecurrentSet f} :
    Quotient.mk (posFuncChainSetoid f) x = Quotient.mk (posFuncChainSetoid f) y ↔
      PosFuncChainLe f x.1 y.1 ∧ PosFuncChainLe f y.1 x.1 :=
  Quotient.eq

end PosFuncChainComponent

end PosFuncChain

/-! ### Continuous positive modulus lemma and non-compact conjugacy invariance -/

section ContinuousModulusAndConjugacy

/-- **Kumar--Lalwani continuous modulus lemma**: for any continuous map `h : X → Y` between
pseudometric spaces and any positive continuous function `ε : C(X, ℝ)`, there exists a positive
continuous function `δ : C(X, ℝ)` such that `dist x x' < δ x` implies
`dist (h x) (h x') < ε x`. Constructed via a continuous partition of unity subordinate to an
open ball cover. -/
theorem exists_continuous_pos_delta_of_continuous {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {h : X → Y} (hh : Continuous h)
    (ε : C(X, ℝ)) (hε : ∀ x : X, 0 < ε x) :
    ∃ δ : C(X, ℝ), (∀ x : X, 0 < δ x) ∧
      ∀ x x' : X, dist x x' < δ x → dist (h x) (h x') < ε x := by
  classical
  have hr_ex : ∀ z : X, ∃ r : ℝ, 0 < r ∧
      ∀ w ∈ Metric.ball z (2 * r), dist (h w) (h z) < ε z / 4 ∧ ε z / 2 < ε w := by
    intro z
    have hε4 : 0 < ε z / 4 := by linarith [hε z]
    have hε2 : ε z / 2 < ε z := by linarith [hε z]
    have hmem : h ⁻¹' Metric.ball (h z) (ε z / 4) ∩ ε ⁻¹' Set.Ioi (ε z / 2) ∈ 𝓝 z := by
      refine Filter.inter_mem ?_ ?_
      · exact hh.continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε4))
      · exact ε.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hε2)
    obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨R / 2, half_pos hR, fun w hw ↦ ?_⟩
    rw [show 2 * (R / 2) = R by ring] at hw
    exact hRsub hw
  choose r hr_pos hr_prop using hr_ex
  obtain ⟨φ, hφ_sub⟩ := PartitionOfUnity.exists_isSubordinate (s := (Set.univ : Set X))
    isClosed_univ (fun z ↦ Metric.ball z (r z)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr_pos x)⟩)
  have hcont : Continuous fun x : X ↦ ∑ᶠ z : X, φ z x • r z :=
    φ.continuous_finsum_smul fun _ _ _ ↦ continuousAt_const
  let δ : C(X, ℝ) := ⟨fun x ↦ ∑ᶠ z : X, φ z x • r z, hcont⟩
  refine ⟨δ, fun x ↦ ?_, fun x x' hxx' ↦ ?_⟩
  · obtain ⟨z₀, hz₀⟩ := φ.exists_pos (Set.mem_univ x)
    have hterm_pos : 0 < φ z₀ x • r z₀ := smul_pos hz₀ (hr_pos z₀)
    have hle : φ z₀ x • r z₀ ≤ ∑ᶠ z : X, φ z x • r z := by
      refine single_le_finsum z₀ ?_ fun z ↦ smul_nonneg (φ.nonneg z x) (le_of_lt (hr_pos z))
      refine (φ.locallyFinite.point_finite x).subset fun z hz hzero ↦ ?_
      exact hz (by simp [hzero])
    exact lt_of_lt_of_le hterm_pos hle
  · have hsum_one : ∑ z ∈ φ.finsupport x, φ z x = 1 := φ.sum_finsupport (Set.mem_univ x)
    have hδ_eq : δ x = ∑ z ∈ φ.finsupport x, φ z x * r z := by
      change ∑ᶠ z : X, φ z x • r z = _
      rw [← φ.sum_finsupport_smul_eq_finsum (fun z _ ↦ r z)]
      rfl
    have hex_z : ∃ z ∈ φ.finsupport x, δ x ≤ r z := by
      by_contra! hlt
      have hstrict : ∑ z ∈ φ.finsupport x, φ z x * r z <
          ∑ z ∈ φ.finsupport x, φ z x * δ x := by
        refine Finset.sum_lt_sum (fun z hz ↦ ?_) ?_
        · exact mul_le_mul_of_nonneg_left (le_of_lt (hlt z hz)) (φ.nonneg z x)
        · obtain ⟨z₀, hz₀⟩ := φ.exists_pos (Set.mem_univ x)
          have hz₀_mem : z₀ ∈ φ.finsupport x := (φ.mem_finsupport x).mpr (ne_of_gt hz₀)
          exact ⟨z₀, hz₀_mem, mul_lt_mul_of_pos_left (hlt z₀ hz₀_mem) hz₀⟩
      rw [← Finset.sum_mul, hsum_one, one_mul, ← hδ_eq] at hstrict
      exact lt_irrefl (δ x) hstrict
    obtain ⟨z, hz_mem, hz_le⟩ := hex_z
    have hxz_ball : x ∈ Metric.ball z (r z) :=
      hφ_sub z (subset_closure ((φ.mem_finsupport x).mp hz_mem))
    have hx_mem : x ∈ Metric.ball z (2 * r z) := by
      rw [Metric.mem_ball] at hxz_ball ⊢
      linarith [hr_pos z]
    have hx'_mem : x' ∈ Metric.ball z (2 * r z) := by
      rw [Metric.mem_ball] at hxz_ball ⊢
      calc
        dist x' z ≤ dist x' x + dist x z := dist_triangle _ _ _
        _ = dist x x' + dist x z := by rw [dist_comm x' x]
        _ < δ x + r z := add_lt_add hxx' hxz_ball
        _ ≤ r z + r z := by gcongr
        _ = 2 * r z := by ring
    obtain ⟨hx_dist, hx_eps⟩ := hr_prop z x hx_mem
    obtain ⟨hx'_dist, _⟩ := hr_prop z x' hx'_mem
    calc
      dist (h x) (h x') ≤ dist (h x) (h z) + dist (h z) (h x') := dist_triangle _ _ _
      _ = dist (h x) (h z) + dist (h x') (h z) := by rw [dist_comm (h z) (h x')]
      _ < ε z / 4 + ε z / 4 := add_lt_add hx_dist hx'_dist
      _ = ε z / 2 := by ring
      _ < ε x := hx_eps

/-- Variant of `exists_continuous_pos_delta_of_continuous` with target modulus `ε : C(Y, ℝ)`. -/
theorem exists_continuous_pos_delta_comp_of_continuous {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {h : X → Y} (hh : Continuous h)
    (ε : C(Y, ℝ)) (hε : ∀ y : Y, 0 < ε y) :
    ∃ δ : C(X, ℝ), (∀ x : X, 0 < δ x) ∧
      ∀ x x' : X, dist x x' < δ x → dist (h x) (h x') < ε (h x) :=
  exists_continuous_pos_delta_of_continuous hh (ε.comp ⟨h, hh⟩) (fun x ↦ hε (h x))

/-- Pushforward of `PosFuncChainLe` along any continuous semiconjugacy `h : X → Y` between
(not necessarily compact) pseudometric spaces. -/
theorem PosFuncChainLe.map_of_semiconj {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → X} {g : Y → Y}
    {h : X → Y} (hh : Continuous h) (hconj : Function.Semiconj h f g)
    {x y : X} (hxy : PosFuncChainLe f x y) : PosFuncChainLe g (h x) (h y) := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_mod⟩ := exists_continuous_pos_delta_comp_of_continuous hh ε hε
  refine stepChain_map (fun a b ↦ dist (f a) b < δ (f a))
    (fun a b ↦ dist (g a) b < ε (g a)) h (fun a b hab ↦ ?_) (hxy δ hδ_pos)
  rw [← hconj a]
  exact hδ_mod (f a) b hab

/-- Pushforward of `PosFuncChainLe` along a topological conjugacy `h : X ≃ₜ Y` between
(not necessarily compact) pseudometric spaces. -/
theorem PosFuncChainLe.map_of_conj {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → X} {g : Y → Y}
    (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g) {x y : X} (hxy : PosFuncChainLe f x y) :
    PosFuncChainLe g (h x) (h y) :=
  hxy.map_of_semiconj h.continuous hconj

/-- Topological conjugacy invariance of `PosFuncChainLe` on arbitrary pseudometric spaces. -/
theorem posFuncChainLe_iff_of_conj {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → X} {g : Y → Y}
    (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g) (x y : X) :
    PosFuncChainLe f x y ↔ PosFuncChainLe g (h x) (h y) :=
  ⟨fun hxy ↦ hxy.map_of_conj h hconj, fun hxy ↦ by
    simpa only [Homeomorph.symm_apply_apply] using
      hxy.map_of_conj h.symm (semiconj_homeomorph_symm hconj)⟩

/-- Conjugacy invariance of `posFuncChainRecurrentSet` on arbitrary pseudometric spaces. -/
theorem mem_posFuncChainRecurrentSet_iff_of_conj {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → X} {g : Y → Y}
    (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g) (x : X) :
    x ∈ posFuncChainRecurrentSet f ↔ h x ∈ posFuncChainRecurrentSet g := by
  rw [mem_posFuncChainRecurrentSet_iff, mem_posFuncChainRecurrentSet_iff]
  exact posFuncChainLe_iff_of_conj h hconj x x

/-- Order isomorphism `PosFuncChainComponent f ≃o PosFuncChainComponent g` induced by a
topological conjugacy `h : X ≃ₜ Y` between arbitrary (possibly non-compact) pseudometric spaces.
-/
@[expose]
def posFuncChainComponentOrderIsoOfConj {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → X} {g : Y → Y}
    (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g) :
    PosFuncChainComponent f ≃o PosFuncChainComponent g where
  toFun := Quotient.map
    (fun x ↦ ⟨h x.1, (mem_posFuncChainRecurrentSet_iff_of_conj h hconj x.1).mp x.2⟩)
    fun x y hxy ↦ ⟨hxy.1.map_of_conj h hconj, hxy.2.map_of_conj h hconj⟩
  invFun := Quotient.map
    (fun y ↦ ⟨h.symm y.1,
      (mem_posFuncChainRecurrentSet_iff_of_conj h hconj (h.symm y.1)).mpr
        (by simpa only [Homeomorph.apply_symm_apply] using y.2)⟩)
    fun x y hxy ↦
      ⟨(posFuncChainLe_iff_of_conj h hconj (h.symm x.1) (h.symm y.1)).mpr
          (by simpa only [Homeomorph.apply_symm_apply] using hxy.1),
        (posFuncChainLe_iff_of_conj h hconj (h.symm y.1) (h.symm x.1)).mpr
          (by simpa only [Homeomorph.apply_symm_apply] using hxy.2)⟩
  left_inv := fun a ↦ Quotient.inductionOn a fun x ↦ by
    change Quotient.mk (posFuncChainSetoid f) ⟨h.symm (h x.1), _⟩ =
      Quotient.mk (posFuncChainSetoid f) x
    congr 1
    exact Subtype.ext (h.symm_apply_apply x.1)
  right_inv := fun b ↦ Quotient.inductionOn b fun y ↦ by
    change Quotient.mk (posFuncChainSetoid g) ⟨h (h.symm y.1), _⟩ =
      Quotient.mk (posFuncChainSetoid g) y
    congr 1
    exact Subtype.ext (h.apply_symm_apply y.1)
  map_rel_iff' := fun {a b} ↦ Quotient.inductionOn₂ a b fun x y ↦ by
    change PosFuncChainLe g (h y.1) (h x.1) ↔ PosFuncChainLe f y.1 x.1
    exact (posFuncChainLe_iff_of_conj h hconj y.1 x.1).symm

/-- Action of `posFuncChainComponentOrderIsoOfConj` on quotient classes. -/
@[simp]
theorem posFuncChainComponentOrderIsoOfConj_mk {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → X} {g : Y → Y}
    (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g) (x : posFuncChainRecurrentSet f) :
    posFuncChainComponentOrderIsoOfConj h hconj (Quotient.mk (posFuncChainSetoid f) x) =
      Quotient.mk (posFuncChainSetoid g)
        ⟨h x.1, (mem_posFuncChainRecurrentSet_iff_of_conj h hconj x.1).mp x.2⟩ :=
  rfl

/-- Action of `(posFuncChainComponentOrderIsoOfConj h hconj).symm` on quotient classes. -/
@[simp]
theorem posFuncChainComponentOrderIsoOfConj_symm_mk {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → X} {g : Y → Y}
    (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g) (y : posFuncChainRecurrentSet g) :
    (posFuncChainComponentOrderIsoOfConj h hconj).symm
        (Quotient.mk (posFuncChainSetoid g) y) =
      Quotient.mk (posFuncChainSetoid f)
        ⟨h.symm y.1, (mem_posFuncChainRecurrentSet_iff_of_conj h hconj (h.symm y.1)).mpr
          (by simpa only [Homeomorph.apply_symm_apply] using y.2)⟩ :=
  rfl

end ContinuousModulusAndConjugacy

/-! ### Discontinuous compact-space completeness theorems (Della Corte--Farotti) -/

section CompactCompleteness

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

private lemma exists_mem_chainRecurrentSet_of_isClosed {f : X → X} {A : Set X}
    (hA_closed : IsClosed A) (hA_ne : A.Nonempty)
    (hA_chain : ∀ z ∈ A, ∀ w, ChainLe f z w → w ∈ A) :
    ∃ y ∈ A, y ∈ chainRecurrentSet f := by
  let S : Set (Set X) :=
    {K : Set X | K ⊆ A ∧ IsClosed K ∧ K.Nonempty ∧ ∀ z ∈ K, ∀ w, ChainLe f z w → w ∈ K}
  have hA_mem : A ∈ S := ⟨Subset.rfl, hA_closed, hA_ne, hA_chain⟩
  obtain ⟨M, hMA, hM_min⟩ := zorn_superset_nonempty S (fun c hcS hc_chain hc_ne ↦ by
    obtain ⟨K₀, hK₀⟩ := hc_ne
    refine ⟨⋂₀ c, ⟨(Set.sInter_subset_of_mem hK₀).trans (hcS hK₀).1,
      isClosed_sInter fun K hK ↦ (hcS hK).2.1, ?_, fun z hz w hzw ↦ ?_⟩,
      fun K hK ↦ Set.sInter_subset_of_mem hK⟩
    · have : Nonempty c := ⟨⟨K₀, hK₀⟩⟩
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (IsChain.directedOn hc_chain.symm)
        (fun K hK ↦ (hcS hK).2.2.1)
        (fun K hK ↦ (hcS hK).2.1.isCompact)
        (fun K hK ↦ (hcS hK).2.1)
    · exact Set.mem_sInter.mpr fun K hK ↦ (hcS hK).2.2.2 z (Set.mem_sInter.mp hz K hK) w hzw)
    A hA_mem
  obtain ⟨y, hyM⟩ := hM_min.prop.2.2.1
  let Ω : Set X := {w : X | ChainLe f y w}
  have hΩ_sub : Ω ⊆ M := fun w hw ↦ hM_min.prop.2.2.2 y hyM w hw
  have hΩ_mem : Ω ∈ S :=
    ⟨hΩ_sub.trans hMA, ChainLe.isClosed_setOf f y, ⟨f y, chainLe_self_map f y⟩,
      fun _ hz _ hzw ↦ hz.trans hzw⟩
  have hM_eq : M = Ω := (hM_min.eq_of_le hΩ_mem hΩ_sub).symm
  have hyy : ChainLe f y y := by
    rw [hM_eq] at hyM
    exact hyM
  exact ⟨y, hMA hyM, (mem_chainRecurrentSet_iff_chainLe f y).mpr hyy⟩

/-- For an arbitrary (possibly discontinuous) self-map `f : X → X` on a compact pseudometric
space, every point `x : X` chain-reaches at least one chain-recurrent point
`y ∈ chainRecurrentSet f`. -/
theorem exists_chainLe_chainRecurrentPt_of_isCompact (f : X → X) (x : X) :
    ∃ y ∈ chainRecurrentSet f, ChainLe f x y := by
  obtain ⟨y, hy_reach, hy_cr⟩ := exists_mem_chainRecurrentSet_of_isClosed
    (ChainLe.isClosed_setOf f x) ⟨f x, chainLe_self_map f x⟩
    (fun _ hz _ hzw ↦ hz.trans hzw)
  exact ⟨y, hy_cr, hy_reach⟩

/-- For an arbitrary (possibly discontinuous) self-map `f : X → X` on a nonempty compact
pseudometric space, `chainRecurrentSet f` is nonempty. -/
theorem exists_chainRecurrentPt_of_isCompact [Nonempty X] (f : X → X) :
    (chainRecurrentSet f).Nonempty := by
  obtain ⟨y, hy_cr, _⟩ := exists_chainLe_chainRecurrentPt_of_isCompact f (Classical.arbitrary X)
  exact ⟨y, hy_cr⟩

/-- For an arbitrary (possibly discontinuous) self-map `f : X → X` on a compact pseudometric
space, every `ChainLe`-increasing sequence in `chainRecurrentSet f` admits a common
chain-recurrent upper bound `y ∈ chainRecurrentSet f` with `∀ k, ChainLe f (x k) y`. -/
theorem exists_forall_chainLe_of_chainLe_seq {f : X → X} {x : ℕ → X}
    (hx_mem : ∀ k, x k ∈ chainRecurrentSet f) (hx_le : ∀ k, ChainLe f (x k) (x (k + 1))) :
    ∃ y ∈ chainRecurrentSet f, ∀ k, ChainLe f (x k) y := by
  let A : ℕ → Set X := fun k ↦ {y : X | ChainLe f (x k) y}
  have hA_closed : ∀ k, IsClosed (A k) := fun k ↦ ChainLe.isClosed_setOf f (x k)
  have hA_anti : ∀ k, A (k + 1) ⊆ A k := fun k _ hy ↦ (hx_le k).trans hy
  have hA_ne : ∀ k, (A k).Nonempty := fun k ↦
    ⟨x k, (mem_chainRecurrentSet_iff_chainLe f (x k)).mp (hx_mem k)⟩
  have hInter_ne : (⋂ k, A k).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A hA_anti hA_ne
      (hA_closed 0).isCompact hA_closed
  obtain ⟨y, hy_inter, hy_cr⟩ := exists_mem_chainRecurrentSet_of_isClosed
    (isClosed_iInter hA_closed) hInter_ne
    (fun z hz w hzw ↦ Set.mem_iInter.mpr fun k ↦ (Set.mem_iInter.mp hz k).trans hzw)
  exact ⟨y, hy_cr, Set.mem_iInter.mp hy_inter⟩

/-- For an arbitrary (possibly discontinuous) self-map `f : X → X` on a compact pseudometric
space, every strictly decreasing sequence `C (k + 1) < C k` in `ChainComponent f` admits a
strict lower bound `C₀` with `∀ k, C₀ < C k`. -/
theorem exists_lt_forall_lt_of_strictAnti_chainComponent {f : X → X}
    {C : ℕ → ChainComponent f} (hC : ∀ k, C (k + 1) < C k) :
    ∃ C₀ : ChainComponent f, ∀ k, C₀ < C k := by
  let p : ℕ → chainRecurrentSet f := fun k ↦ Quotient.out (C k)
  have hp_eq : ∀ k, Quotient.mk (chainSetoid f) (p k) = C k := fun k ↦ Quotient.out_eq (C k)
  have hx_mem : ∀ k, (p k).1 ∈ chainRecurrentSet f := fun k ↦ (p k).2
  have hx_le : ∀ k, ChainLe f (p k).1 (p (k + 1)).1 := fun k ↦ by
    have hle : Quotient.mk (chainSetoid f) (p (k + 1)) ≤ Quotient.mk (chainSetoid f) (p k) := by
      rw [hp_eq (k + 1), hp_eq k]
      exact le_of_lt (hC k)
    exact (ChainComponent.mk_le_mk_iff).mp hle
  obtain ⟨y, hy_cr, hy_le⟩ := exists_forall_chainLe_of_chainLe_seq hx_mem hx_le
  refine ⟨Quotient.mk (chainSetoid f) ⟨y, hy_cr⟩, fun k ↦ ?_⟩
  rw [← hp_eq k, ChainComponent.mk_lt_mk_iff]
  refine ⟨hy_le k, fun hyk ↦ ?_⟩
  have hbad : ChainLe f (p (k + 1)).1 (p k).1 := (hy_le (k + 1)).trans hyk
  have hge : C k ≤ C (k + 1) := by
    rw [← hp_eq k, ← hp_eq (k + 1), ChainComponent.mk_le_mk_iff]
    exact hbad
  exact not_le_of_gt (hC k) hge

end CompactCompleteness

/-! ### Concrete benchmarks on `Icc (0 : ℝ) 1` -/

section Benchmarks

private lemma fixed_mem_chainRecurrentSet {X : Type*} [PseudoMetricSpace X] {f : X → X}
    {x : X} (hx : f x = x) : x ∈ chainRecurrentSet f := by
  rw [mem_chainRecurrentSet_iff_chainLe]
  simpa only [hx] using chainLe_self_map f x

private lemma not_chainLe_of_invariant {f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    {P : Set.Icc (0 : ℝ) 1 → Prop} (ε : ℝ) (hε : 0 < ε)
    {x₀ x₁ : Set.Icc (0 : ℝ) 1} (hx₀ : P x₀) (hx₁ : ¬ P x₁)
    (hstep : ∀ a b, P a → dist (f a) b < ε → P b) : ¬ ChainLe f x₀ x₁ := by
  intro h
  obtain ⟨n, _, s, hs0, hsn, hsstep⟩ := h ε hε
  have hP : ∀ j : Fin (n + 1), P (s j) := by
    intro j
    rcases j with ⟨k, hk⟩
    induction k with
    | zero =>
      rw [show (⟨0, hk⟩ : Fin (n + 1)) = 0 from rfl, hs0]
      exact hx₀
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt_succ hk
      exact hstep _ _ (ih (Nat.lt_trans hk' (Nat.lt_succ_self n))) (hsstep ⟨k, hk'⟩)
  have hlast := hP (Fin.last n)
  rw [hsn] at hlast
  exact hx₁ hlast

/-- Under `x ↦ x ^ 2` on `Icc (0 : ℝ) 1`, the chain component `[0]` is strictly below `[1]` in the
Lyapunov-decreasing partial order on `ChainComponent`. -/
theorem chainComponent_unitInterval_sq_lt :
    let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
      fun x ↦ ⟨x.1 ^ 2, sq_nonneg x.1, by nlinarith [x.2.1, x.2.2]⟩
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    ∃ (hx₀ : x₀ ∈ chainRecurrentSet f) (hx₁ : x₁ ∈ chainRecurrentSet f),
      Quotient.mk (chainSetoid f) ⟨x₀, hx₀⟩ <
        Quotient.mk (chainSetoid f) ⟨x₁, hx₁⟩ := by
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨x.1 ^ 2, sq_nonneg x.1, by nlinarith [x.2.1, x.2.2]⟩
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hx₀ : x₀ ∈ chainRecurrentSet f :=
    fixed_mem_chainRecurrentSet (Subtype.ext (by norm_num [f, x₀]))
  have hx₁ : x₁ ∈ chainRecurrentSet f :=
    fixed_mem_chainRecurrentSet (Subtype.ext (by norm_num [f, x₁]))
  refine ⟨hx₀, hx₁, ?_⟩
  rw [ChainComponent.mk_lt_mk_iff]
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hn_pos : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have h0 : (0 : ℝ) < 1 / δ := one_div_pos.mpr hδ_pos
        simp only [Nat.cast_zero] at hn
        linarith
      · exact hpos
    let val : ℕ → ℝ := Nat.rec 1 (fun _ prev ↦ max (prev ^ 2 - δ) 0)
    have hval_mem : ∀ k : ℕ, val k ∈ Set.Icc (0 : ℝ) 1 := by
      intro k
      induction k with
      | zero => exact ⟨zero_le_one, le_rfl⟩
      | succ k ih =>
        refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
        nlinarith [ih.1, ih.2, hδ_pos]
    have hval_le_sub : ∀ k : ℕ, val k ≤ max (1 - (k : ℝ) * δ) 0 := by
      intro k
      induction k with
      | zero => simp [val]
      | succ k ih =>
        change max (val k ^ 2 - δ) 0 ≤ max (1 - ((k + 1 : ℕ) : ℝ) * δ) 0
        refine max_le ?_ (le_max_right _ _)
        rcases le_total (1 - (k : ℝ) * δ) 0 with hnonpos | hpos
        · have hk0 : val k = 0 := le_antisymm (ih.trans (max_le hnonpos le_rfl)) (hval_mem k).1
          rw [hk0]
          linarith [le_max_right (1 - ((k + 1 : ℕ) : ℝ) * δ) 0]
        · have hk_le : val k ≤ 1 - (k : ℝ) * δ := ih.trans (max_eq_left hpos).le
          have hsq : val k ^ 2 ≤ val k := by
            nlinarith [(hval_mem k).1, (hval_mem k).2]
          push_cast
          exact le_trans (by linarith) (le_max_left _ _)
    have hval_n : val n = 0 := by
      have hnd : 1 - (n : ℝ) * δ ≤ 0 := by
        have hlt : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn
        linarith
      exact le_antisymm ((hval_le_sub n).trans (max_le hnd le_rfl)) (hval_mem n).1
    let s : Fin (n + 1) → Set.Icc (0 : ℝ) 1 := fun j ↦ ⟨val j.1, hval_mem j.1⟩
    refine ⟨n, hn_pos, s, Subtype.ext rfl, Subtype.ext hval_n, fun i ↦ ?_⟩
    change |(f (s i.castSucc)).1 - (s i.succ).1| < ε
    simp only [s, f, Fin.val_castSucc, Fin.val_succ]
    change |val i.1 ^ 2 - max (val i.1 ^ 2 - δ) 0| < ε
    have hnonneg : 0 ≤ val i.1 ^ 2 := sq_nonneg _
    have hdiff : |val i.1 ^ 2 - max (val i.1 ^ 2 - δ) 0| ≤ δ := by
      rcases le_total (val i.1 ^ 2 - δ) 0 with hle | hge
      · rw [max_eq_right hle, sub_zero, abs_of_nonneg hnonneg]
        linarith
      · rw [max_eq_left hge]
        have heq : val i.1 ^ 2 - (val i.1 ^ 2 - δ) = δ := by ring
        rw [heq, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt hdiff (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
  · refine not_chainLe_of_invariant (f := f) (P := fun x ↦ x.1 < 1 / 2)
      (1 / 4) (by norm_num) (by norm_num [x₀]) (by norm_num [x₁]) fun a b ha hstep ↦ ?_
    change |a.1 ^ 2 - b.1| < 1 / 4 at hstep
    have ha0 : 0 ≤ a.1 := a.2.1
    have hsq : a.1 ^ 2 < 1 / 4 := by nlinarith
    linarith [(abs_lt.mp hstep).1]

/-- Non-vacuity witness: there exists a nontrivial compact metric space and a continuous self-map
whose `ChainComponent` poset admits strictly comparable elements `a < b`. -/
theorem exists_nontrivial_strictLt_chainComponent :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nontrivial X)
      (f : X → X) (a b : ChainComponent f), Continuous f ∧ a < b := by
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨x.1 ^ 2, sq_nonneg x.1, by nlinarith [x.2.1, x.2.2]⟩
  obtain ⟨hx₀, hx₁, hlt⟩ := chainComponent_unitInterval_sq_lt
  have hcont : Continuous f :=
    Continuous.subtype_mk (continuous_subtype_val.pow 2) _
  have hnt : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, by simp⟩
  exact ⟨Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, hnt,
    f, Quotient.mk (chainSetoid f) ⟨_, hx₀⟩,
    Quotient.mk (chainSetoid f) ⟨_, hx₁⟩, hcont, hlt⟩

private noncomputable def unitStep (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 := by
  classical
  exact if x.1 < 1 / 2 then ⟨0, le_rfl, zero_le_one⟩ else ⟨1, zero_le_one, le_rfl⟩

private lemma unitStep_lt_half {x : Set.Icc (0 : ℝ) 1} (hx : x.1 < 1 / 2) :
    (unitStep x).1 = 0 := by
  classical
  unfold unitStep
  split_ifs with h
  · rfl
  · exact False.elim (h hx)

private lemma unitStep_ge_half {x : Set.Icc (0 : ℝ) 1} (hx : 1 / 2 ≤ x.1) :
    (unitStep x).1 = 1 := by
  classical
  unfold unitStep
  split_ifs with h
  · linarith
  · rfl

/-- Non-vacuity witness of a discontinuous map on a compact metric space possessing two
incomparable chain components. -/
theorem exists_nontrivial_discontinuous_chainRecurrentSet :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nontrivial X)
      (f : X → X) (a b : ChainComponent f),
      ¬ Continuous f ∧ ¬ a ≤ b ∧ ¬ b ≤ a := by
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hfx₀ : unitStep x₀ = x₀ := Subtype.ext (unitStep_lt_half (by norm_num [x₀]))
  have hfx₁ : unitStep x₁ = x₁ := Subtype.ext (unitStep_ge_half (by norm_num [x₁]))
  have hx₀ : x₀ ∈ chainRecurrentSet unitStep := fixed_mem_chainRecurrentSet hfx₀
  have hx₁ : x₁ ∈ chainRecurrentSet unitStep := fixed_mem_chainRecurrentSet hfx₁
  have hdisc : ¬ Continuous unitStep := by
    intro hcont
    let xm : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    obtain ⟨δ, hδ, hmod⟩ := Metric.continuous_iff.mp hcont xm (1 / 2) (by norm_num)
    let d : ℝ := min (δ / 2) (1 / 4)
    have hd_pos : 0 < d := lt_min (half_pos hδ) (by norm_num)
    have hd_le : d ≤ 1 / 4 := min_le_right _ _
    let y : Set.Icc (0 : ℝ) 1 := ⟨1 / 2 - d, by linarith, by linarith⟩
    have hy_dist : dist y xm < δ := by
      change |(1 / 2 - d) - 1 / 2| < δ
      rw [show (1 / 2 - d) - 1 / 2 = -d by ring, abs_neg, abs_of_pos hd_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have himg := hmod y hy_dist
    change |(unitStep y).1 - (unitStep xm).1| < 1 / 2 at himg
    rw [unitStep_lt_half (by simp [y]; linarith), unitStep_ge_half (by norm_num [xm])] at himg
    norm_num at himg
  have hnot01 : ¬ ChainLe unitStep x₀ x₁ := by
    refine not_chainLe_of_invariant (f := unitStep) (P := fun x ↦ x.1 < 1 / 2)
      (1 / 4) (by norm_num) (by norm_num [x₀]) (by norm_num [x₁]) fun a b ha hstep ↦ ?_
    change |(unitStep a).1 - b.1| < 1 / 4 at hstep
    rw [unitStep_lt_half ha, zero_sub, abs_neg] at hstep
    linarith [(abs_lt.mp hstep).2]
  have hnot10 : ¬ ChainLe unitStep x₁ x₀ := by
    refine not_chainLe_of_invariant (f := unitStep) (P := fun x ↦ 1 / 2 ≤ x.1)
      (1 / 4) (by norm_num) (by norm_num [x₁]) (by norm_num [x₀]) fun a b ha hstep ↦ ?_
    change |(unitStep a).1 - b.1| < 1 / 4 at hstep
    rw [unitStep_ge_half ha] at hstep
    linarith [(abs_lt.mp hstep).2]
  have hnt : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, by simp⟩
  refine ⟨Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, hnt,
    unitStep, Quotient.mk (chainSetoid unitStep) ⟨x₀, hx₀⟩,
    Quotient.mk (chainSetoid unitStep) ⟨x₁, hx₁⟩, hdisc, ?_, ?_⟩
  · simpa only [ChainComponent.mk_le_mk_iff] using hnot10
  · simpa only [ChainComponent.mk_le_mk_iff] using hnot01

end Benchmarks

end PaperLib.Dynamics
