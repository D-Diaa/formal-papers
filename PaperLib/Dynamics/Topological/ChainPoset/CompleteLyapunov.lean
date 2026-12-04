module

public import PaperLib.Dynamics.Topological.ChainPoset.Basic
public import Mathlib.Topology.Instances.CantorSet

import PaperLib.Dynamics.Topological.ChainPoset.CantorObstruction
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Lattice

/-!
# Complete Lyapunov Functions and the Conley--Norton Existence Theorem

This module formalizes complete Lyapunov functions, trapping regions, attractors, and dual
repellers for continuous dynamical systems on compact metric spaces, proving the discrete-time
Conley--Norton existence theorem under standard Lean axioms and deriving the compact-space
obstruction to nontrivial densely ordered chain-component posets:

1. **Complete Lyapunov functions (`PaperLib.Dynamics.IsCompleteLyapunov`)**: continuous real-valued
   functions strictly decreasing off `chainRecurrentSet f`, constant on each chain component,
   order-reversing (`[y] < [x] → L y < L x`), and separating distinct chain components, together
   with their quotient descent `IsCompleteLyapunov.descend : ChainComponent f → ℝ` and
   nowhere-denseness of `cantorSet` in `ℝ` (`PaperLib.Dynamics.isNowhereDense_cantorSet`).
2. **Trapping regions, attractors, and dual repellers (`PaperLib.Dynamics.IsTrappingRegion`)**:
   `f '' closure U ⊆ U`, the attractor $A = \bigcap_{n \ge 0} f^{[n]}(\overline{U})$, the dual
   repeller $A^* = \bigcap_{n \ge 0} (f^{[n]})^{-1}(U^c)$, the chain-recurrence dichotomy
   `chainRecurrentSet f ⊆ A ∪ A*`, and the single attractor--repeller Lyapunov function $\ell_U$.
3. **Conley--Norton existence theorem (`PaperLib.Dynamics.exists_completeLyapunov_cantorSet`)**:
   enumerating a countable family of basic-open finite-union trapping regions covering all
   attractor--repeller pairs and assembling
   $L(x) = \sum_{k=0}^\infty 2\,\ell_{V_k}(x)/3^{k+1} \in [0, 1]$ gives a complete Lyapunov
   function sending `chainRecurrentSet f` into `cantorSet`.
4. **Compact-space dense-order obstruction
   (`PaperLib.Dynamics.not_denselyOrdered_chainComponentOn_of_isClosed`,
   `PaperLib.Dynamics.not_denselyOrdered_chainComponent_of_compactSpace`)**: combining
   Conley--Norton with `CantorObstruction` proves that no closed subset
   $J \subseteq \mathcal{CR}(f)$ on a compact metric space induces a nontrivial, linearly and
   densely ordered quotient `ChainComponentOn`.

## Main declarations

- `PaperLib.Dynamics.IsCompleteLyapunov`, `PaperLib.Dynamics.isCompleteLyapunov_iff`,
  `PaperLib.Dynamics.IsCompleteLyapunov.map_eq_iff`,
  `PaperLib.Dynamics.IsCompleteLyapunov.descend`,
  `PaperLib.Dynamics.IsCompleteLyapunov.continuous_descend`,
  `PaperLib.Dynamics.IsCompleteLyapunov.injective_descend`,
  `PaperLib.Dynamics.IsCompleteLyapunov.strictMono_descend`,
  `PaperLib.Dynamics.IsCompleteLyapunov.isCompact_image`,
  `PaperLib.Dynamics.isNowhereDense_cantorSet`.
- `PaperLib.Dynamics.IsTrappingRegion`, `PaperLib.Dynamics.attractor`,
  `PaperLib.Dynamics.repeller`, `PaperLib.Dynamics.exists_completeLyapunov_cantorSet`,
  `PaperLib.Dynamics.exists_completeLyapunov`.
- `PaperLib.Dynamics.not_denselyOrdered_chainComponentOn_of_isClosed`,
  `PaperLib.Dynamics.not_denselyOrdered_chainComponent_of_compactSpace`,
  `PaperLib.Dynamics.exists_completeLyapunov_unitInterval_sq`.
-/

public section

open Filter Set TopologicalSpace Topology
open scoped BigOperators
open Dynamics

namespace PaperLib.Dynamics

section CompleteLyapunovDef

variable {X : Type*} [PseudoMetricSpace X]

/-- A continuous real-valued function `L : X → ℝ` is a *complete Lyapunov function* for
`f : X → X` if it decreases along orbits (`L (f x) ≤ L x`, strictly off `chainRecurrentSet f`),
is constant on each chain component, reverses strict chain reachability (`[y] < [x] → L y < L x`),
and separates distinct chain components. -/
structure IsCompleteLyapunov (f : X → X) (L : X → ℝ) : Prop where
  /-- Continuity of `L`. -/
  continuous : Continuous L
  /-- Monotonicity along orbits: `L (f x) ≤ L x`. -/
  map_le : ∀ x : X, L (f x) ≤ L x
  /-- Strict decrease outside `chainRecurrentSet f`. -/
  map_lt_of_not_mem : ∀ ⦃x : X⦄, x ∉ chainRecurrentSet f → L (f x) < L x
  /-- `L` is constant on each chain component. -/
  eq_of_chainLe : ∀ ⦃x y : X⦄, x ∈ chainRecurrentSet f → y ∈ chainRecurrentSet f →
    ChainLe f x y → ChainLe f y x → L x = L y
  /-- `L` reverses strict chain order between chain components. -/
  lt_of_chainLe : ∀ ⦃x y : X⦄, x ∈ chainRecurrentSet f → y ∈ chainRecurrentSet f →
    ChainLe f x y → ¬ ChainLe f y x → L y < L x
  /-- `L` separates distinct chain components even when incomparable. -/
  ne_of_not_eqv : ∀ ⦃x y : X⦄, x ∈ chainRecurrentSet f → y ∈ chainRecurrentSet f →
    ¬ (ChainLe f x y ∧ ChainLe f y x) → L x ≠ L y

/-- Definitional characterization of `PaperLib.Dynamics.IsCompleteLyapunov`. -/
theorem isCompleteLyapunov_iff {f : X → X} {L : X → ℝ} :
    IsCompleteLyapunov f L ↔
      Continuous L ∧
      (∀ x : X, L (f x) ≤ L x) ∧
      (∀ ⦃x : X⦄, x ∉ chainRecurrentSet f → L (f x) < L x) ∧
      (∀ ⦃x y : X⦄, x ∈ chainRecurrentSet f → y ∈ chainRecurrentSet f →
        ChainLe f x y → ChainLe f y x → L x = L y) ∧
      (∀ ⦃x y : X⦄, x ∈ chainRecurrentSet f → y ∈ chainRecurrentSet f →
        ChainLe f x y → ¬ ChainLe f y x → L y < L x) ∧
      (∀ ⦃x y : X⦄, x ∈ chainRecurrentSet f → y ∈ chainRecurrentSet f →
        ¬ (ChainLe f x y ∧ ChainLe f y x) → L x ≠ L y) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- For a continuous map `f : X → X`, if `x ∈ chainRecurrentSet f`, then `f x` chain-reaches `x`
and `f x ∈ chainRecurrentSet f`. -/
theorem ChainLe.map_self_of_continuous {f : X → X} (hf : Continuous f) {x : X}
    (hx : x ∈ chainRecurrentSet f) :
    ChainLe f (f x) x ∧ f x ∈ chainRecurrentSet f := by
  have hxx : ChainLe f x x := (mem_chainRecurrentSet_iff_chainLe f x).mp hx
  have hfx_x : ChainLe f (f x) x := by
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁_mod⟩ :=
      Metric.continuousAt_iff.mp (hf.continuousAt (x := f x)) (ε / 2) (half_pos hε)
    let δ : ℝ := min δ₁ (ε / 2)
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos hε)
    obtain ⟨n, hn, s, hs0, hsn, hsstep⟩ := hxx δ hδ_pos
    rcases eq_or_lt_of_le hn with rfl | hn_gt
    · refine ⟨1, le_rfl, fun j ↦ if j.1 = 0 then f x else x, rfl, rfl, fun i ↦ ?_⟩
      have hcast : (if i.castSucc.1 = 0 then f x else x) = f x := by simp
      have hsucc : (if i.succ.1 = 0 then f x else x) = x := by simp [Fin.val_succ]
      dsimp only
      rw [hcast, hsucc]
      have hs01 : dist (f x) x < δ := by
        have h0 := hsstep ⟨0, Nat.zero_lt_one⟩
        have hcs : (⟨0, Nat.zero_lt_one⟩ : Fin 1).castSucc = 0 := rfl
        have hsc : (⟨0, Nat.zero_lt_one⟩ : Fin 1).succ = Fin.last 1 := rfl
        rwa [hcs, hsc, hs0, hsn] at h0
      have hdist_ff : dist (f (f x)) (f x) < ε / 2 := by
        rw [dist_comm]
        exact hδ₁_mod (by rw [dist_comm]; exact lt_of_lt_of_le hs01 (min_le_left _ _))
      have hdist_fx : dist (f x) x < ε / 2 := lt_of_lt_of_le hs01 (min_le_right _ _)
      calc
        dist (f (f x)) x ≤ dist (f (f x)) (f x) + dist (f x) x := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hdist_ff hdist_fx
        _ = ε := add_halves ε
    · let t : Fin ((n - 1) + 1) → X := fun j ↦
        if j.1 = 0 then f x else s ⟨j.1 + 1, by omega⟩
      refine ⟨n - 1, by omega, t, by simp [t], ?_, fun i ↦ ?_⟩
      · have hne : n - 1 ≠ 0 := by omega
        simp only [t, Fin.val_last, hne, ↓reduceIte]
        have hlast_eq : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = Fin.last n :=
          Fin.ext (by simp; omega)
        rw [hlast_eq, hsn]
      · by_cases hi0 : i.1 = 0
        · have hcast : t i.castSucc = f x := by
            simp only [t, Fin.val_castSucc, hi0, ↓reduceIte]
          have hsucc : t i.succ = s ⟨2, by omega⟩ := by
            have hne : i.succ.1 ≠ 0 := by simp [Fin.val_succ]
            simp only [t, hne, ↓reduceIte]
            congr 1; ext; simp [Fin.val_succ, hi0]
          rw [hcast, hsucc]
          have hs1_dist : dist (f x) (s ⟨1, by omega⟩) < δ := by
            have h0 := hsstep ⟨0, by omega⟩
            have hcs : (⟨0, by omega⟩ : Fin n).castSucc = 0 := rfl
            have hsc : (⟨0, by omega⟩ : Fin n).succ = ⟨1, by omega⟩ := rfl
            rwa [hcs, hsc, hs0] at h0
          have hff : dist (f (f x)) (f (s ⟨1, by omega⟩)) < ε / 2 := by
            rw [dist_comm]
            exact hδ₁_mod (by rw [dist_comm]; exact lt_of_lt_of_le hs1_dist (min_le_left _ _))
          have hs12 : dist (f (s ⟨1, by omega⟩)) (s ⟨2, by omega⟩) < ε / 2 :=
            lt_of_lt_of_le (hsstep ⟨1, hn_gt⟩) (min_le_right _ _)
          calc
            dist (f (f x)) (s ⟨2, by omega⟩)
                ≤ dist (f (f x)) (f (s ⟨1, by omega⟩)) +
                  dist (f (s ⟨1, by omega⟩)) (s ⟨2, by omega⟩) := dist_triangle _ _ _
            _ < ε / 2 + ε / 2 := add_lt_add hff hs12
            _ = ε := add_halves ε
        · have hc_ne : i.castSucc.1 ≠ 0 := by simp [Fin.val_castSucc, hi0]
          have hs_ne : i.succ.1 ≠ 0 := by simp [Fin.val_succ]
          simp only [t, hc_ne, hs_ne, ↓reduceIte]
          let j : Fin n := ⟨i.1 + 1, by omega⟩
          have h1 : (⟨i.castSucc.1 + 1, by omega⟩ : Fin (n + 1)) = j.castSucc :=
            Fin.ext (by simp [j, Fin.val_castSucc])
          have h2 : (⟨i.succ.1 + 1, by omega⟩ : Fin (n + 1)) = j.succ :=
            Fin.ext (by simp [j, Fin.val_succ])
          rw [h1, h2]
          exact lt_of_lt_of_le (hsstep j) ((min_le_right _ _).trans (half_le_self hε.le))
  refine ⟨hfx_x, (mem_chainRecurrentSet_iff_chainLe f (f x)).mpr ?_⟩
  exact hfx_x.trans (chainLe_self_map f x)

/-- For a continuous map `f` and a complete Lyapunov function `L`, `L (f x) = L x` holds if and
only if `x ∈ chainRecurrentSet f`. -/
theorem IsCompleteLyapunov.map_eq_iff {f : X → X} (hf : Continuous f) {L : X → ℝ}
    (hL : IsCompleteLyapunov f L) (x : X) :
    L (f x) = L x ↔ x ∈ chainRecurrentSet f := by
  refine ⟨fun heq ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hx_nmem
    exact (hL.map_lt_of_not_mem hx_nmem).ne heq
  · obtain ⟨hfx_x, hfx_cr⟩ := ChainLe.map_self_of_continuous hf hx
    exact hL.eq_of_chainLe hfx_cr hx hfx_x (chainLe_self_map f x)

/-- Descent of a complete Lyapunov function `L` to the chain-component poset `ChainComponent f`.
-/
@[expose]
def IsCompleteLyapunov.descend {f : X → X} {L : X → ℝ} (hL : IsCompleteLyapunov f L) :
    ChainComponent f → ℝ :=
  Quotient.lift (fun x : chainRecurrentSet f ↦ L x.1) fun x y hxy ↦
    hL.eq_of_chainLe x.2 y.2 hxy.1 hxy.2

/-- Evaluation of `IsCompleteLyapunov.descend` on a quotient class. -/
@[simp]
theorem IsCompleteLyapunov.descend_mk {f : X → X} {L : X → ℝ} (hL : IsCompleteLyapunov f L)
    (x : chainRecurrentSet f) :
    hL.descend (Quotient.mk (chainSetoid f) x) = L x.1 :=
  rfl

/-- Continuity of `IsCompleteLyapunov.descend` with respect to the quotient topology on
`ChainComponent f`. -/
theorem IsCompleteLyapunov.continuous_descend {f : X → X} {L : X → ℝ}
    (hL : IsCompleteLyapunov f L) : Continuous hL.descend :=
  (hL.continuous.comp continuous_subtype_val).quotient_lift _

/-- Injectivity of `IsCompleteLyapunov.descend` on `ChainComponent f`. -/
theorem IsCompleteLyapunov.injective_descend {f : X → X} {L : X → ℝ}
    (hL : IsCompleteLyapunov f L) : Function.Injective hL.descend := by
  intro a b hab
  refine Quotient.inductionOn₂ a b (fun x y hxy ↦ ?_) hab
  by_contra hne
  have hnot : ¬ (ChainLe f x.1 y.1 ∧ ChainLe f y.1 x.1) :=
    fun h ↦ hne (Quotient.sound h)
  exact hL.ne_of_not_eqv x.2 y.2 hnot hxy

/-- `IsCompleteLyapunov.descend` is strictly monotone (with respect to the Lyapunov-decreasing
order `[y] < [x]` meaning `ChainLe f x.1 y.1 ∧ ¬ ChainLe f y.1 x.1`). -/
theorem IsCompleteLyapunov.strictMono_descend {f : X → X} {L : X → ℝ}
    (hL : IsCompleteLyapunov f L) : StrictMono hL.descend := by
  intro a b hab
  refine Quotient.inductionOn₂ a b (fun x y hlt ↦ ?_) hab
  rw [ChainComponent.mk_lt_mk_iff] at hlt
  exact hL.lt_of_chainLe y.2 x.2 hlt.1 hlt.2

/-- On a compact space, `L '' chainRecurrentSet f` is compact for any continuous map `f` and
complete Lyapunov function `L`. -/
theorem IsCompleteLyapunov.isCompact_image [CompactSpace X] {f : X → X} (hf : Continuous f)
    {L : X → ℝ} (hL : IsCompleteLyapunov f L) :
    IsCompact (L '' chainRecurrentSet f) :=
  (isClosed_chainRecurrentSet hf).isCompact.image hL.continuous

/-- The ternary Cantor set `cantorSet` is nowhere dense in `ℝ`. -/
theorem isNowhereDense_cantorSet : IsNowhereDense cantorSet := by
  rw [IsNowhereDense, isClosed_cantorSet.closure_eq]
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hIcc_sub : Set.Icc x (x + r / 2) ⊆ cantorSet := fun y hy ↦ by
    apply interior_subset; apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  exact not_Icc_subset_cantorSet (by linarith : x < x + r / 2) hIcc_sub

end CompleteLyapunovDef

section TrappingRegions

variable {X : Type*} [PseudoMetricSpace X]

/-- An open set `U ⊆ X` is a *trapping region* for `f : X → X` if `f '' closure U ⊆ U`. -/
@[expose]
def IsTrappingRegion (f : X → X) (U : Set X) : Prop :=
  IsOpen U ∧ f '' closure U ⊆ U

/-- The attractor associated with a trapping region `U`: `⋂ n : ℕ, f^[n] '' closure U`. -/
@[expose]
def attractor (f : X → X) (U : Set X) : Set X :=
  ⋂ n : ℕ, f^[n] '' closure U

/-- The dual repeller associated with a trapping region `U`: `⋂ n : ℕ, f^[n] ⁻¹' Uᶜ`. -/
@[expose]
def repeller (f : X → X) (U : Set X) : Set X :=
  ⋂ n : ℕ, f^[n] ⁻¹' Uᶜ

private lemma iterate_image_closure_antitone {f : X → X} {U : Set X}
    (hU : IsTrappingRegion f U) : Antitone (fun n : ℕ ↦ f^[n] '' closure U) := by
  have hstep : ∀ n : ℕ, f^[n + 1] '' closure U ⊆ f^[n] '' closure U := fun n ↦ by
    have h1 : f '' closure U ⊆ closure U := hU.2.trans subset_closure
    rw [show f^[n + 1] '' closure U = f^[n] '' (f '' closure U) by
      rw [← Set.image_comp, Function.iterate_succ]]
    exact Set.image_mono h1
  intro m n hmn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih => exact (hstep (m + k)).trans (ih (Nat.le_add_right m k))

private lemma iterate_image_closure_subset_open {f : X → X} {U : Set X}
    (hU : IsTrappingRegion f U) {n : ℕ} (hn : 1 ≤ n) :
    f^[n] '' closure U ⊆ U :=
  (iterate_image_closure_antitone hU hn).trans (by simpa only [Function.iterate_one] using hU.2)

private lemma isClosed_iterate_image_closure [CompactSpace X] [T2Space X] {f : X → X}
    (hf : Continuous f) (U : Set X) (n : ℕ) : IsClosed (f^[n] '' closure U) :=
  (isClosed_closure.isCompact.image (hf.iterate n)).isClosed

private lemma isClosed_attractor [CompactSpace X] [T2Space X] {f : X → X} (hf : Continuous f)
    (U : Set X) : IsClosed (attractor f U) :=
  isClosed_iInter (isClosed_iterate_image_closure hf U)

private lemma isClosed_repeller {f : X → X} (hf : Continuous f) {U : Set X}
    (hU : IsTrappingRegion f U) : IsClosed (repeller f U) :=
  isClosed_iInter fun n ↦ hU.1.isClosed_compl.preimage (hf.iterate n)

private lemma attractor_subset_open {f : X → X} {U : Set X} (hU : IsTrappingRegion f U) :
    attractor f U ⊆ U :=
  (Set.iInter_subset (fun n : ℕ ↦ f^[n] '' closure U) 1).trans
    (iterate_image_closure_subset_open hU le_rfl)

private lemma attractor_mapsTo {f : X → X} {U : Set X} (hU : IsTrappingRegion f U) :
    Set.MapsTo f (attractor f U) (attractor f U) := fun _ hx ↦ by
  rw [attractor, Set.mem_iInter] at hx ⊢
  intro n
  obtain ⟨y, hy, rfl⟩ := hx n
  exact ⟨f y, subset_closure (hU.2 ⟨y, hy, rfl⟩),
    (Function.iterate_succ_apply f n y).symm.trans (Function.iterate_succ_apply' f n y)⟩

private lemma image_attractor_eq [CompactSpace X] [T2Space X] {f : X → X} (hf : Continuous f)
    {U : Set X} (hU : IsTrappingRegion f U) : f '' attractor f U = attractor f U := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr (attractor_mapsTo hU)) fun a ha ↦ ?_
  let F : ℕ → Set X := fun n ↦ (f^[n] '' closure U) ∩ f ⁻¹' {a}
  have hF_closed : ∀ n, IsClosed (F n) := fun n ↦
    (isClosed_iterate_image_closure hf U n).inter (isClosed_singleton.preimage hf)
  have hF_anti : ∀ n, F (n + 1) ⊆ F n := fun n ↦
    Set.inter_subset_inter_left (f ⁻¹' {a}) (iterate_image_closure_antitone hU (Nat.le_succ n))
  have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ by
    obtain ⟨x, hx, hfx⟩ := Set.mem_iInter.mp ha (n + 1)
    refine ⟨f^[n] x, ⟨x, hx, rfl⟩, ?_⟩
    simpa [Set.mem_preimage, Set.mem_singleton_iff, ← Function.iterate_succ_apply' f n x] using hfx
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F hF_anti hF_ne (hF_closed 0).isCompact hF_closed
  exact ⟨y, Set.mem_iInter.mpr fun n ↦ (Set.mem_iInter.mp hy n).1,
    (Set.mem_iInter.mp hy 0).2⟩

omit [PseudoMetricSpace X] in
private lemma repeller_subset_compl {f : X → X} {U : Set X} :
    repeller f U ⊆ Uᶜ := fun x hx ↦ by
  simpa using Set.mem_iInter.mp hx 0

omit [PseudoMetricSpace X] in
private lemma repeller_mapsTo {f : X → X} {U : Set X} :
    Set.MapsTo f (repeller f U) (repeller f U) := fun x hx ↦ by
  rw [repeller, Set.mem_iInter] at hx ⊢
  intro n
  simpa [Function.iterate_succ_apply] using hx (n + 1)

private lemma disjoint_attractor_repeller {f : X → X} {U : Set X}
    (hU : IsTrappingRegion f U) : Disjoint (attractor f U) (repeller f U) :=
  Set.disjoint_left.mpr fun _ hxA hxR ↦ repeller_subset_compl hxR (attractor_subset_open hU hxA)

private lemma attractor_nonempty_of_nonempty [CompactSpace X] [T2Space X] {f : X → X}
    (hf : Continuous f) {U : Set X} (hU : IsTrappingRegion f U) (hUne : U.Nonempty) :
    (attractor f U).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ f^[n] '' closure U)
    (fun n ↦ iterate_image_closure_antitone hU (Nat.le_succ n))
    (fun n ↦ (hUne.mono subset_closure).image (f^[n]))
    (isClosed_iterate_image_closure hf U 0).isCompact
    (isClosed_iterate_image_closure hf U)

private lemma exists_iterate_image_closure_subset [CompactSpace X] [T2Space X] {f : X → X}
    (hf : Continuous f) {U : Set X} (hU : IsTrappingRegion f U) {W : Set X} (hWo : IsOpen W)
    (hAW : attractor f U ⊆ W) :
    ∃ N : ℕ, ∀ n ≥ N, f^[n] '' closure U ⊆ W := by
  let F : ℕ → Set X := fun n ↦ (f^[n] '' closure U) ∩ Wᶜ
  have hF_closed : ∀ n, IsClosed (F n) := fun n ↦
    (isClosed_iterate_image_closure hf U n).inter hWo.isClosed_compl
  have hF_anti : ∀ n, F (n + 1) ⊆ F n := fun n ↦
    Set.inter_subset_inter_left Wᶜ (iterate_image_closure_antitone hU (Nat.le_succ n))
  have hInter_empty : (⋂ n, F n) = ∅ := by
    ext x
    simp only [F, Set.mem_iInter, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_empty_iff_false, iff_false, not_forall, not_and, not_not]
    by_contra! hx
    exact (hx 0).2 (hAW (Set.mem_iInter.mpr fun n ↦ (hx n).1))
  by_contra! hno
  have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ by
    obtain ⟨m, hm, hm_sub⟩ := hno n
    obtain ⟨x, hx1, hx2⟩ := Set.not_subset.mp hm_sub
    exact ⟨x, iterate_image_closure_antitone hU hm hx1, hx2⟩
  have hne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F hF_anti hF_ne (hF_closed 0).isCompact hF_closed
  rw [hInter_empty] at hne
  exact Set.not_nonempty_empty hne

private lemma exists_sep_of_isTrappingRegion [CompactSpace X] {f : X → X} (hf : Continuous f)
    {U : Set X} (hU : IsTrappingRegion f U) (hUne : U.Nonempty) :
    ∃ ε > 0, ∀ a ∈ U, ∀ b ∈ Uᶜ, ε ≤ dist (f a) b := by
  by_cases hUc : Uᶜ.Nonempty
  · have hfcl_ne : (f '' closure U).Nonempty := (hUne.mono subset_closure).image f
    have hfcl_cp : IsCompact (f '' closure U) := isClosed_closure.isCompact.image hf
    have hpos : ∀ a ∈ f '' closure U, 0 < Metric.infDist a Uᶜ := fun a ha ↦
      (Metric.infDist_pos_iff_notMem_closure hUc (x := a)).mp
        (by rw [hU.1.isClosed_compl.closure_eq]; exact fun h ↦ h (hU.2 ha))
    obtain ⟨a₀, ha₀, ha₀_min⟩ := hfcl_cp.exists_isMinOn hfcl_ne
      (Metric.continuous_infDist_pt Uᶜ).continuousOn
    refine ⟨Metric.infDist a₀ Uᶜ, hpos a₀ ha₀, fun a ha b hb ↦ ?_⟩
    exact (ha₀_min ⟨a, subset_closure ha, rfl⟩).trans (Metric.infDist_le_dist_of_mem hb)
  · rw [Set.not_nonempty_iff_eq_empty] at hUc
    exact ⟨1, one_pos, fun _ _ b hb ↦ by simp [hUc] at hb⟩

private lemma mem_open_of_chainLe [CompactSpace X] {f : X → X} (hf : Continuous f)
    {U : Set X} (hU : IsTrappingRegion f U) {u v : X} (hu : u ∈ U) (huv : ChainLe f u v) :
    v ∈ U := by
  obtain ⟨ε, hε_pos, hε⟩ := exists_sep_of_isTrappingRegion hf hU ⟨u, hu⟩
  obtain ⟨n, _, s, hs0, hsn, hsstep⟩ := huv ε hε_pos
  have hstay : ∀ k : ℕ, ∀ hk : k ≤ n, s ⟨k, Nat.lt_succ_of_le hk⟩ ∈ U := by
    intro k
    induction k with
    | zero => intro _; simpa [hs0] using hu
    | succ k ih =>
      intro hk
      have hk_prev : s ⟨k, Nat.lt_succ_of_le (by omega)⟩ ∈ U := ih (by omega)
      have hlt := hsstep ⟨k, by omega⟩
      by_contra hv
      exact absurd (hε _ hk_prev _ hv) (not_le_of_gt hlt)
  have hlast : (⟨n, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 1)) = Fin.last n := rfl
  have hnU := hstay n le_rfl
  rwa [hlast, hsn] at hnU

private lemma exists_delta_chain_iterate_mem {f : X → X} (hf : Continuous f) (z : X) :
    ∀ (m : ℕ) (U : Set X), IsOpen U → f^[m] z ∈ U →
      ∃ δ > 0, ∀ (n : ℕ) (hm : m ≤ n) (s : Fin (n + 1) → X), s 0 = z →
        (∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < δ) →
        s ⟨m, Nat.lt_succ_of_le hm⟩ ∈ U := by
  intro m
  induction m with
  | zero =>
    intro U _ hz
    refine ⟨1, one_pos, fun n _ s hs0 _ ↦ ?_⟩
    simpa [hs0] using hz
  | succ m ih =>
    intro U hUo hfm1
    have hfm : f (f^[m] z) ∈ U := by simpa [Function.iterate_succ_apply'] using hfm1
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUo (f (f^[m] z)) hfm
    obtain ⟨η, hη_pos, hη_sub⟩ :=
      Metric.continuousAt_iff.mp (hf.continuousAt (x := f^[m] z)) (r / 2) (half_pos hr_pos)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ih (Metric.ball (f^[m] z) η) Metric.isOpen_ball
      (Metric.mem_ball_self hη_pos)
    refine ⟨min δ₁ (r / 2), lt_min hδ₁_pos (half_pos hr_pos), fun n hn s hs0 hsstep ↦ ?_⟩
    have hmn : m ≤ n := (Nat.le_succ m).trans hn
    have hsm : s ⟨m, by omega⟩ ∈ Metric.ball (f^[m] z) η :=
      hδ₁ n hmn s hs0 fun i ↦ lt_of_lt_of_le (hsstep i) (min_le_left _ _)
    have hfsm : dist (f (s ⟨m, by omega⟩)) (f (f^[m] z)) < r / 2 :=
      hη_sub (Metric.mem_ball.mp hsm)
    have hstep_m : dist (f (s ⟨m, by omega⟩)) (s ⟨m + 1, by omega⟩) < r / 2 := by
      have hm_lt : m < n := by omega
      have := lt_of_lt_of_le (hsstep ⟨m, hm_lt⟩) (min_le_right _ _)
      simpa [Fin.castSucc_mk, Fin.succ_mk] using this
    apply hr_sub
    rw [Metric.mem_ball, dist_comm]
    have htri : dist (f (f^[m] z)) (s ⟨m + 1, by omega⟩) ≤
        dist (f (f^[m] z)) (f (s ⟨m, by omega⟩)) +
          dist (f (s ⟨m, by omega⟩)) (s ⟨m + 1, by omega⟩) := dist_triangle _ _ _
    rw [dist_comm (f (f^[m] z)) (f (s ⟨m, by omega⟩))] at htri
    linarith

private lemma repeat_chain {f : X → X} {z : X} {ε : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (s : Fin (n + 1) → X) (hs0 : s 0 = z) (hsn : s (Fin.last n) = z)
    (hsstep : ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε) :
    ∀ k : ℕ, 1 ≤ k → ∃ s' : Fin (k * n + 1) → X,
      s' 0 = z ∧ s' (Fin.last (k * n)) = z ∧
      ∀ i : Fin (k * n), dist (f (s' i.castSucc)) (s' i.succ) < ε := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk with hk1 | hk_gt
    · have hk0 : k = 0 := by omega
      rw [hk0, zero_add, one_mul]
      exact ⟨s, hs0, hsn, hsstep⟩
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨s', hs'0, hs'n, hs'step⟩ := ih hk1
      have hmul : (k + 1) * n = k * n + n := by ring
      let t : Fin ((k + 1) * n + 1) → X := fun j ↦
        if h : j.1 ≤ k * n then s' ⟨j.1, by omega⟩ else s ⟨j.1 - k * n, by omega⟩
      refine ⟨t, ?_, ?_, fun i ↦ ?_⟩
      · simp [t, hs'0]
      · have hnot : ¬ ((k + 1) * n ≤ k * n) := by nlinarith
        simp only [t, Fin.val_last, hnot, ↓reduceDIte]
        have hidx : (⟨(k + 1) * n - k * n, by omega⟩ : Fin (n + 1)) = Fin.last n :=
          Fin.ext (by simp [hmul])
        rw [hidx, hsn]
      · by_cases hi_lt : i.1 < k * n
        · have hc : i.castSucc.1 ≤ k * n := by simp [Fin.val_castSucc]; omega
          have hs : i.succ.1 ≤ k * n := by simp [Fin.val_succ]; omega
          simp only [t, hc, hs, ↓reduceDIte]
          exact hs'step ⟨i.1, hi_lt⟩
        · by_cases hi_eq : i.1 = k * n
          · have hc : i.castSucc.1 ≤ k * n := by simp [Fin.val_castSucc, hi_eq]
            have hs : ¬ i.succ.1 ≤ k * n := by simp [Fin.val_succ, hi_eq]
            simp only [t, hc, hs, ↓reduceDIte]
            have hidx₁ : (⟨i.castSucc.1, by omega⟩ : Fin (k * n + 1)) = Fin.last (k * n) :=
              Fin.ext (by simp [hi_eq])
            have hidx₂ : (⟨i.succ.1 - k * n, by omega⟩ : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).succ :=
              Fin.ext (by simp [hi_eq])
            rw [hidx₁, hs'n, ← hs0, hidx₂]
            exact hsstep ⟨0, hn⟩
          · have hc : ¬ i.castSucc.1 ≤ k * n := by simp [Fin.val_castSucc]; omega
            have hs : ¬ i.succ.1 ≤ k * n := by simp [Fin.val_succ]; omega
            simp only [t, hc, hs, ↓reduceDIte]
            have hi_sub : i.1 - k * n < n := by have := i.2; omega
            let j : Fin n := ⟨i.1 - k * n, hi_sub⟩
            have hidx₁ : (⟨i.castSucc.1 - k * n, by omega⟩ : Fin (n + 1)) = j.castSucc :=
              Fin.ext (by simp [j])
            have hidx₂ : (⟨i.succ.1 - k * n, by omega⟩ : Fin (n + 1)) = j.succ :=
              Fin.ext (by simp [j, Fin.val_succ]; omega)
            rw [hidx₁, hidx₂]
            exact hsstep j

private lemma chain_tail_tendsto {f : X → X} (hf : Continuous f)
    {r : ℕ → ℕ} {s : ∀ k, Fin (r k + 1) → X} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hsstep : ∀ k (i : Fin (r k)), dist (f (s k i.castSucc)) (s k i.succ) < ε k)
    {N : ℕ} (hr : ∀ k, N ≤ r k) {w : X}
    (hw : Tendsto (fun k ↦ s k ⟨r k - N, by have := hr k; omega⟩) atTop (𝓝 w)) :
    ∀ t (ht : t ≤ N), Tendsto (fun k ↦ s k ⟨r k - N + t, by have := hr k; omega⟩)
      atTop (𝓝 (f^[t] w)) := by
  intro t
  induction t with
  | zero => intro _; simpa using hw
  | succ t ih =>
    intro ht
    have hft : Tendsto (fun k ↦ f (s k ⟨r k - N + t, by have := hr k; omega⟩))
        atTop (𝓝 (f^[t + 1] w)) := by
      rw [Function.iterate_succ_apply']
      exact hf.continuousAt.tendsto.comp (ih ((Nat.le_succ t).trans ht))
    refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
    obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_nhds.mp hft (η / 2) (half_pos hη)).exists_forall_of_atTop
    obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_nhds.mp hε (η / 2) (half_pos hη)).exists_forall_of_atTop
    refine Filter.eventually_atTop.mpr ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have hk₁ := hK₁ k (le_of_max_le_left hk)
    have hk₂ := hK₂ k (le_of_max_le_right hk)
    have hrk := hr k
    have hstep := hsstep k ⟨r k - N + t, by omega⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_of_le_of_lt dist_nonneg hstep)] at hk₂
    have hc : (⟨r k - N + t, by omega⟩ : Fin (r k)).castSucc =
        ⟨r k - N + t, by omega⟩ := rfl
    have hs : (⟨r k - N + t, by omega⟩ : Fin (r k)).succ =
        ⟨r k - N + (t + 1), by omega⟩ := Fin.ext (by simp; omega)
    rw [hc, hs] at hstep
    rw [dist_comm] at hk₁ ⊢
    calc
      dist (f^[t + 1] w) (s k ⟨r k - N + (t + 1), by omega⟩)
          ≤ dist (f^[t + 1] w) (f (s k ⟨r k - N + t, by omega⟩)) +
            dist (f (s k ⟨r k - N + t, by omega⟩)) (s k ⟨r k - N + (t + 1), by omega⟩) :=
        dist_triangle _ _ _
      _ < η / 2 + ε k := add_lt_add hk₁ hstep
      _ < η / 2 + η / 2 := by linarith
      _ = η := add_halves η

end TrappingRegions

section ChainRecurrenceDichotomy

variable {X : Type*} [MetricSpace X] [CompactSpace X]

private lemma chainRecurrentSet_subset_attractor_union_repeller
    {f : X → X} (hf : Continuous f) {U : Set X} (hU : IsTrappingRegion f U) :
    chainRecurrentSet f ⊆ attractor f U ∪ repeller f U := by
  intro z hz
  by_cases hzR : z ∈ repeller f U
  · exact Or.inr hzR
  · left
    rw [repeller, Set.mem_iInter] at hzR
    push Not at hzR
    obtain ⟨m, hmU⟩ := hzR
    simp only [Set.mem_preimage, Set.mem_compl_iff, not_not] at hmU
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_delta_chain_iterate_mem hf z m U hU.1 hmU
    obtain ⟨ε₀, hε₀_pos, hε₀⟩ := exists_sep_of_isTrappingRegion hf hU ⟨f^[m] z, hmU⟩
    rw [attractor, Set.mem_iInter]
    intro N
    have hcr := (mem_chainRecurrentSet_iff_chainLe f z).mp hz
    have hchain_ex : ∀ k : ℕ, ∃ r : ℕ, N + m ≤ r ∧ ∃ s : Fin (r + 1) → X,
        s 0 = z ∧ s (Fin.last r) = z ∧
        (∀ i : Fin r, dist (f (s i.castSucc)) (s i.succ) <
          min δ₀ (min ε₀ (1 / ((k : ℝ) + 1)))) ∧
        s ⟨r - N, by omega⟩ ∈ closure U := by
      intro k
      let η : ℝ := min δ₀ (min ε₀ (1 / ((k : ℝ) + 1)))
      have hη_pos : 0 < η := lt_min hδ₀_pos (lt_min hε₀_pos (by positivity))
      obtain ⟨n, hn, s, hs0, hsn, hsstep⟩ := hcr η hη_pos
      let q : ℕ := max 1 (N + m)
      have hq_pos : 1 ≤ q := le_max_left 1 (N + m)
      obtain ⟨s', hs'0, hs'last, hs'step⟩ := repeat_chain hn s hs0 hsn hsstep q hq_pos
      have hqn : N + m ≤ q * n :=
        (le_max_right 1 (N + m)).trans ((mul_one q).symm.le.trans (Nat.mul_le_mul_left q hn))
      have hsm : s' ⟨m, by omega⟩ ∈ U :=
        hδ₀ (q * n) (by omega) s' hs'0 fun i ↦ lt_of_lt_of_le (hs'step i) (min_le_left _ _)
      have hU_stay : ∀ j : ℕ, m ≤ j → ∀ hjn : j ≤ q * n, s' ⟨j, Nat.lt_succ_of_le hjn⟩ ∈ U := by
        intro j hmj
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmj
        clear hmj
        induction d with
        | zero => intro _; simpa using hsm
        | succ d ih =>
          intro hdn
          have hd_prev : s' ⟨m + d, Nat.lt_succ_of_le (by omega)⟩ ∈ U := ih (by omega)
          have hlt_dist : dist (f (s' ⟨m + d, by omega⟩)) (s' ⟨m + d + 1, by omega⟩) < ε₀ := by
            have := lt_of_lt_of_le (hs'step ⟨m + d, by omega⟩)
              ((min_le_right _ _).trans (min_le_left _ _))
            simpa [Fin.castSucc_mk, Fin.succ_mk] using this
          by_contra hnot
          exact absurd (hε₀ _ hd_prev _ hnot) (not_le_of_gt hlt_dist)
      refine ⟨q * n, hqn, s', hs'0, hs'last, hs'step, ?_⟩
      exact subset_closure (hU_stay (q * n - N) (by omega) (Nat.sub_le _ _))
    choose r hr_ge s _ hsn hsstep hw_cl using hchain_ex
    obtain ⟨w, hw_mem, φ, hφ_mono, hφ_tend⟩ :=
      isClosed_closure.isCompact.isSeqCompact hw_cl
    have hε_tend : Tendsto (fun j ↦ min δ₀ (min ε₀ (1 / ((φ j : ℝ) + 1)))) atTop (𝓝 0) := by
      have hbase : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      have hmin := (tendsto_const_nhds (x := δ₀)).min ((tendsto_const_nhds (x := ε₀)).min hbase)
      rwa [min_eq_right (le_of_lt hε₀_pos), min_eq_right (le_of_lt hδ₀_pos)] at hmin
    have htail := chain_tail_tendsto hf hε_tend (fun j i ↦ hsstep (φ j) i)
      (fun j ↦ Nat.le_trans (Nat.le_add_right N m) (hr_ge (φ j))) hφ_tend N le_rfl
    have hconst : (fun j ↦ s (φ j) ⟨r (φ j) - N + N, by
        have := hr_ge (φ j); omega⟩) = fun _ ↦ z := by
      ext j
      have hrj := hr_ge (φ j)
      have hidx : (⟨r (φ j) - N + N, by omega⟩ : Fin (r (φ j) + 1)) = Fin.last (r (φ j)) :=
        Fin.ext (by simp; omega)
      rw [hidx, hsn (φ j)]
    rw [hconst] at htail
    exact ⟨w, hw_mem, (tendsto_nhds_unique tendsto_const_nhds htail).symm⟩

end ChainRecurrenceDichotomy

section SingleAttractorLyapunov

variable {X : Type*} [MetricSpace X] [CompactSpace X]

private noncomputable def trapTheta (f : X → X) (U : Set X) (x : X) : ℝ := by
  classical
  exact if (repeller f U).Nonempty then
    Metric.infDist x (attractor f U) /
      (Metric.infDist x (attractor f U) + Metric.infDist x (repeller f U))
  else
    min 1 (Metric.infDist x (attractor f U))

omit [CompactSpace X] in
private lemma trapTheta_nonneg (f : X → X) (U : Set X) (x : X) : 0 ≤ trapTheta f U x := by
  classical
  unfold trapTheta
  split_ifs
  · exact div_nonneg Metric.infDist_nonneg
      (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)
  · exact le_min zero_le_one Metric.infDist_nonneg

omit [CompactSpace X] in
private lemma trapTheta_le_one (f : X → X) (U : Set X) (x : X) : trapTheta f U x ≤ 1 := by
  classical
  unfold trapTheta
  split_ifs
  · exact div_le_one_of_le₀ (le_add_of_nonneg_right Metric.infDist_nonneg)
      (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)
  · exact min_le_left _ _

private lemma trapTheta_denom_pos {f : X → X} (hf : Continuous f) {U : Set X}
    (hU : IsTrappingRegion f U) (hAne : (attractor f U).Nonempty) (hRne : (repeller f U).Nonempty)
    (x : X) :
    0 < Metric.infDist x (attractor f U) + Metric.infDist x (repeller f U) := by
  have h1 : 0 ≤ Metric.infDist x (attractor f U) := Metric.infDist_nonneg
  have h2 : 0 ≤ Metric.infDist x (repeller f U) := Metric.infDist_nonneg
  by_contra! hle
  have hxA : x ∈ attractor f U := by
    rw [← (isClosed_attractor hf U).closure_eq]
    exact (Metric.mem_closure_iff_infDist_zero hAne).mpr (by linarith)
  have hxR : x ∈ repeller f U := by
    rw [← (isClosed_repeller hf hU).closure_eq]
    exact (Metric.mem_closure_iff_infDist_zero hRne).mpr (by linarith)
  exact (disjoint_attractor_repeller hU).le_bot ⟨hxA, hxR⟩

private lemma continuous_trapTheta {f : X → X} (hf : Continuous f) {U : Set X}
    (hU : IsTrappingRegion f U) (hAne : (attractor f U).Nonempty) :
    Continuous (trapTheta f U) := by
  classical
  unfold trapTheta
  split_ifs with hRne
  · exact (Metric.continuous_infDist_pt _).div
      ((Metric.continuous_infDist_pt _).add (Metric.continuous_infDist_pt _))
      fun x ↦ (trapTheta_denom_pos hf hU hAne hRne x).ne'
  · exact continuous_const.min (Metric.continuous_infDist_pt _)

private lemma trapTheta_eq_zero_iff {f : X → X} (hf : Continuous f) {U : Set X}
    (hU : IsTrappingRegion f U) (hAne : (attractor f U).Nonempty) (x : X) :
    trapTheta f U x = 0 ↔ x ∈ attractor f U := by
  classical
  unfold trapTheta
  split_ifs with hRne
  · rw [div_eq_zero_iff]
    refine ⟨?_, fun hx ↦ Or.inl (Metric.infDist_zero_of_mem hx)⟩
    rintro (h | h)
    · rw [← (isClosed_attractor hf U).closure_eq]
      exact (Metric.mem_closure_iff_infDist_zero hAne).mpr h
    · exact absurd h (trapTheta_denom_pos hf hU hAne hRne x).ne'
  · refine ⟨fun h ↦ ?_, fun hx ↦ by rw [Metric.infDist_zero_of_mem hx]; simp⟩
    rcases min_eq_iff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩
    · linarith
    · rw [← (isClosed_attractor hf U).closure_eq]
      exact (Metric.mem_closure_iff_infDist_zero hAne).mpr h2

private lemma trapTheta_eq_one_of_mem_repeller {f : X → X} (hf : Continuous f) {U : Set X}
    (hU : IsTrappingRegion f U) (hAne : (attractor f U).Nonempty) {x : X}
    (hxR : x ∈ repeller f U) :
    trapTheta f U x = 1 := by
  classical
  have hRne : (repeller f U).Nonempty := ⟨x, hxR⟩
  unfold trapTheta
  simp only [hRne, ↓reduceIte, Metric.infDist_zero_of_mem hxR, add_zero]
  have hpos : 0 < Metric.infDist x (attractor f U) :=
    (Metric.infDist_pos_iff_notMem_closure hAne).mp fun hx ↦
      (disjoint_attractor_repeller hU).le_bot
        ⟨by rwa [← (isClosed_attractor hf U).closure_eq], hxR⟩
  exact div_self hpos.ne'

private noncomputable def trapSigma (f : X → X) (U : Set X) (x : X) : ℝ :=
  ⨆ n : ℕ, trapTheta f U (f^[n] x)

omit [CompactSpace X] in
private lemma trapSigma_bddAbove (f : X → X) (U : Set X) (x : X) :
    BddAbove (Set.range fun n : ℕ ↦ trapTheta f U (f^[n] x)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact trapTheta_le_one f U _⟩

omit [CompactSpace X] in
private lemma trapTheta_le_trapSigma (f : X → X) (U : Set X) (x : X) :
    trapTheta f U x ≤ trapSigma f U x :=
  le_ciSup (trapSigma_bddAbove f U x) 0

omit [CompactSpace X] in
private lemma trapSigma_nonneg (f : X → X) (U : Set X) (x : X) : 0 ≤ trapSigma f U x :=
  (trapTheta_nonneg f U x).trans (trapTheta_le_trapSigma f U x)

omit [CompactSpace X] in
private lemma trapSigma_le_one (f : X → X) (U : Set X) (x : X) : trapSigma f U x ≤ 1 :=
  ciSup_le fun _ ↦ trapTheta_le_one f U _

omit [CompactSpace X] in
private lemma trapSigma_map_le (f : X → X) (U : Set X) (x : X) :
    trapSigma f U (f x) ≤ trapSigma f U x := by
  refine ciSup_le fun n ↦ ?_
  have h := le_ciSup (trapSigma_bddAbove f U x) (n + 1)
  rwa [Function.iterate_succ_apply] at h

private lemma trapSigma_eq_zero_of_mem_attractor {f : X → X} (hf : Continuous f) {U : Set X}
    (hU : IsTrappingRegion f U) (hAne : (attractor f U).Nonempty) {x : X}
    (hxA : x ∈ attractor f U) :
    trapSigma f U x = 0 :=
  le_antisymm (ciSup_le fun n ↦
    ((trapTheta_eq_zero_iff hf hU hAne _).mpr ((attractor_mapsTo hU).iterate n hxA)).le)
    (trapSigma_nonneg f U x)

private lemma trapSigma_eq_one_of_mem_repeller {f : X → X} (hf : Continuous f) {U : Set X}
    (hU : IsTrappingRegion f U) (hAne : (attractor f U).Nonempty) {x : X}
    (hxR : x ∈ repeller f U) :
    trapSigma f U x = 1 :=
  le_antisymm (trapSigma_le_one f U x)
    ((trapTheta_eq_one_of_mem_repeller hf hU hAne hxR).ge.trans (trapTheta_le_trapSigma f U x))

private lemma continuous_trapSigma {f : X → X} (hf : Continuous f) {U : Set X}
    (hU : IsTrappingRegion f U) (hAne : (attractor f U).Nonempty) :
    Continuous (trapSigma f U) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hθ := continuous_trapTheta hf hU hAne
  by_cases hx₀R : x₀ ∈ repeller f U
  · rw [ContinuousAt, trapSigma_eq_one_of_mem_repeller hf hU hAne hx₀R]
    have hθ_tend : Tendsto (trapTheta f U) (𝓝 x₀) (𝓝 1) := by
      simpa only [trapTheta_eq_one_of_mem_repeller hf hU hAne hx₀R] using
        (hθ.continuousAt (x := x₀)).tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hθ_tend tendsto_const_nhds
      (trapTheta_le_trapSigma f U) (trapSigma_le_one f U)
  · by_cases hx₀A : x₀ ∈ attractor f U
    · rw [ContinuousAt, trapSigma_eq_zero_of_mem_attractor hf hU hAne hx₀A, Metric.tendsto_nhds]
      intro η hη
      let W : Set X := trapTheta f U ⁻¹' Set.Iio (η / 2) ∩ U
      have hWo : IsOpen W := (isOpen_Iio.preimage hθ).inter hU.1
      have hAW : attractor f U ⊆ W := fun a ha ↦
        ⟨by simp [Set.mem_preimage, Set.mem_Iio, (trapTheta_eq_zero_iff hf hU hAne a).mpr ha,
          half_pos hη], attractor_subset_open hU ha⟩
      obtain ⟨N, hN⟩ := exists_iterate_image_closure_subset hf hU hWo hAW
      let V : Set X :=
        U ∩ ⋂ k ∈ Finset.range N, (fun x ↦ trapTheta f U (f^[k] x)) ⁻¹' Set.Iio (η / 2)
      have hVo : IsOpen V := hU.1.inter (isOpen_biInter_finset fun k _ ↦
        isOpen_Iio.preimage (hθ.comp (hf.iterate k)))
      have hx₀V : x₀ ∈ V := by
        refine ⟨attractor_subset_open hU hx₀A, Set.mem_iInter₂.mpr fun k _ ↦ ?_⟩
        simp [(trapTheta_eq_zero_iff hf hU hAne _).mpr ((attractor_mapsTo hU).iterate k hx₀A),
          half_pos hη]
      refine Filter.eventually_of_mem (hVo.mem_nhds hx₀V) fun x hx ↦ ?_
      have hσ_le : trapSigma f U x ≤ η / 2 := ciSup_le fun k ↦ by
        by_cases hkN : k < N
        · exact (Set.mem_iInter₂.mp hx.2 k (Finset.mem_range.mpr hkN)).le
        · exact (hN k (Nat.le_of_not_lt hkN) ⟨x, subset_closure hx.1, rfl⟩).1.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (trapSigma_nonneg f U x)]
      linarith
    · have hθ_pos : 0 < trapTheta f U x₀ := lt_of_le_of_ne (trapTheta_nonneg f U x₀) <|
        Ne.symm ((trapTheta_eq_zero_iff hf hU hAne x₀).not.mpr hx₀A)
      rw [repeller, Set.mem_iInter] at hx₀R
      push Not at hx₀R
      obtain ⟨m, hmU⟩ := hx₀R
      simp only [Set.mem_preimage, Set.mem_compl_iff, not_not] at hmU
      let W : Set X := trapTheta f U ⁻¹' Set.Iio (trapTheta f U x₀ / 2) ∩ U
      have hWo : IsOpen W := (isOpen_Iio.preimage hθ).inter hU.1
      have hAW : attractor f U ⊆ W := fun a ha ↦
        ⟨by simp [Set.mem_preimage, Set.mem_Iio, (trapTheta_eq_zero_iff hf hU hAne a).mpr ha,
          half_pos hθ_pos], attractor_subset_open hU ha⟩
      obtain ⟨N, hN⟩ := exists_iterate_image_closure_subset hf hU hWo hAW
      let V : Set X := (f^[m]) ⁻¹' U ∩ trapTheta f U ⁻¹' Set.Ioi (trapTheta f U x₀ / 2)
      have hVo : IsOpen V := (hU.1.preimage (hf.iterate m)).inter (isOpen_Ioi.preimage hθ)
      have hx₀V : x₀ ∈ V := ⟨hmU, by simp [Set.mem_preimage, Set.mem_Ioi]; linarith⟩
      let S : Finset ℕ := Finset.range (m + N + 1)
      have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      let g : X → ℝ := fun x ↦ S.sup' hSne fun k ↦ trapTheta f U (f^[k] x)
      have hg_cont : ContinuousAt g x₀ :=
        ContinuousAt.finset_sup'_apply hSne
          (fun k _ ↦ (hθ.comp (hf.iterate k)).continuousAt)
      refine hg_cont.congr ?_
      refine Filter.eventually_of_mem (hVo.mem_nhds hx₀V) fun x hx ↦ ?_
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun k _ ↦ le_ciSup (trapSigma_bddAbove f U x) k
      · refine ciSup_le fun k ↦ ?_
        by_cases hk : k < m + N + 1
        · exact Finset.le_sup' (fun j ↦ trapTheta f U (f^[j] x)) (Finset.mem_range.mpr hk)
        · have hfk_mem : f^[k] x ∈ f^[k - m] '' closure U := by
            refine ⟨f^[m] x, subset_closure hx.1, ?_⟩
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
          have hθ_lt : trapTheta f U (f^[k] x) < trapTheta f U x₀ / 2 :=
            (hN (k - m) (by omega) hfk_mem).1
          have hθ_gt : trapTheta f U x₀ / 2 < trapTheta f U (f^[0] x) := hx.2
          exact (hθ_lt.trans hθ_gt).le.trans
            (Finset.le_sup' (fun j ↦ trapTheta f U (f^[j] x)) (Finset.mem_range.mpr (by omega)))

private noncomputable def trapEll (f : X → X) (U : Set X) (x : X) : ℝ := by
  classical
  exact if (attractor f U).Nonempty then
    ∑' n : ℕ, trapSigma f U (f^[n] x) / (2 : ℝ) ^ (n + 1)
  else
    1

omit [CompactSpace X] in
private lemma trapEll_nonneg (f : X → X) (U : Set X) (x : X) : 0 ≤ trapEll f U x := by
  classical
  unfold trapEll
  split_ifs
  · exact tsum_nonneg fun n ↦ div_nonneg (trapSigma_nonneg f U _) (by positivity)
  · exact zero_le_one

private lemma summable_half_pow_shift : Summable (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (n + 1)) := by
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
  refine hgeom.congr fun n ↦ ?_
  rw [div_pow, one_pow, pow_succ']; ring

omit [CompactSpace X] in
private lemma summable_trapEll_term (f : X → X) (U : Set X) (x : X) :
    Summable fun n : ℕ ↦ trapSigma f U (f^[n] x) / (2 : ℝ) ^ (n + 1) :=
  Summable.of_nonneg_of_le
    (fun n ↦ div_nonneg (trapSigma_nonneg f U _) (by positivity))
    (fun n ↦ div_le_div_of_nonneg_right (trapSigma_le_one f U _) (by positivity))
    summable_half_pow_shift

private lemma tsum_half_pow : (∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ (n + 1)) = 1 := by
  have hgeom : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc
    (∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ (n + 1))
        = ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n :=
          tsum_congr fun n ↦ by rw [div_pow, one_pow, pow_succ']; ring
    _ = (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
    _ = 1 := by rw [hgeom]; norm_num

omit [CompactSpace X] in
private lemma trapEll_le_one (f : X → X) (U : Set X) (x : X) : trapEll f U x ≤ 1 := by
  classical
  unfold trapEll
  split_ifs
  · exact (Summable.tsum_mono (summable_trapEll_term f U x) summable_half_pow_shift fun n ↦
      div_le_div_of_nonneg_right (trapSigma_le_one f U _) (by positivity)).trans_eq tsum_half_pow
  · exact le_rfl

private lemma continuous_trapEll {f : X → X} (hf : Continuous f) {U : Set X}
    (hU : IsTrappingRegion f U) :
    Continuous (trapEll f U) := by
  classical
  unfold trapEll
  split_ifs with hAne
  · refine continuous_tsum (u := fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (n + 1))
      (fun n ↦ ((continuous_trapSigma hf hU hAne).comp (hf.iterate n)).div_const _)
      summable_half_pow_shift fun n x ↦ ?_
    rw [Real.norm_of_nonneg (div_nonneg (trapSigma_nonneg f U _) (by positivity))]
    exact div_le_div_of_nonneg_right (trapSigma_le_one f U _) (by positivity)
  · exact continuous_const

omit [CompactSpace X] in
private lemma trapEll_map_le (f : X → X) (U : Set X) (x : X) :
    trapEll f U (f x) ≤ trapEll f U x := by
  classical
  unfold trapEll
  split_ifs
  · refine Summable.tsum_mono (summable_trapEll_term f U (f x)) (summable_trapEll_term f U x)
      fun n ↦ div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Function.iterate_succ_apply f n x, Function.iterate_succ_apply' f n x]
    exact trapSigma_map_le f U (f^[n] x)
  · exact le_rfl

private lemma trapEll_eq_zero_of_mem_attractor {f : X → X} (hf : Continuous f) {U : Set X}
    (hU : IsTrappingRegion f U) {x : X} (hxA : x ∈ attractor f U) :
    trapEll f U x = 0 := by
  classical
  have hAne : (attractor f U).Nonempty := ⟨x, hxA⟩
  unfold trapEll
  simp only [hAne, ↓reduceIte]
  have hzero : (fun n : ℕ ↦ trapSigma f U (f^[n] x) / (2 : ℝ) ^ (n + 1)) = fun _ ↦ 0 := by
    ext n
    rw [trapSigma_eq_zero_of_mem_attractor hf hU hAne ((attractor_mapsTo hU).iterate n hxA),
      zero_div]
  rw [hzero, tsum_zero]

private lemma trapEll_eq_one_of_mem_repeller {f : X → X} (hf : Continuous f) {U : Set X}
    (hU : IsTrappingRegion f U) {x : X} (hxR : x ∈ repeller f U) :
    trapEll f U x = 1 := by
  classical
  unfold trapEll
  split_ifs with hAne
  · have hone : (fun n : ℕ ↦ trapSigma f U (f^[n] x) / (2 : ℝ) ^ (n + 1)) =
        fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (n + 1) := by
      ext n
      rw [trapSigma_eq_one_of_mem_repeller hf hU hAne (repeller_mapsTo.iterate n hxR)]
    rw [hone, tsum_half_pow]
  · rfl

private lemma trapEll_map_lt_of_not_mem {f : X → X} (hf : Continuous f) {U : Set X}
    (hU : IsTrappingRegion f U) {x : X} (hxA : x ∉ attractor f U) (hxR : x ∉ repeller f U) :
    trapEll f U (f x) < trapEll f U x := by
  classical
  have hxR' := hxR
  rw [repeller, Set.mem_iInter] at hxR'
  push Not at hxR'
  obtain ⟨m, hmU⟩ := hxR'
  simp only [Set.mem_preimage, Set.mem_compl_iff, not_not] at hmU
  have hAne : (attractor f U).Nonempty := attractor_nonempty_of_nonempty hf hU ⟨f^[m] x, hmU⟩
  refine lt_of_le_of_ne (trapEll_map_le f U x) fun heq ↦ ?_
  unfold trapEll at heq
  simp only [hAne, ↓reduceIte] at heq
  have hsub_summable : Summable fun n : ℕ ↦
      trapSigma f U (f^[n] x) / (2 : ℝ) ^ (n + 1) -
        trapSigma f U (f^[n] (f x)) / (2 : ℝ) ^ (n + 1) :=
    (summable_trapEll_term f U x).sub (summable_trapEll_term f U (f x))
  have hterm_nn : ∀ n : ℕ, 0 ≤ trapSigma f U (f^[n] x) / (2 : ℝ) ^ (n + 1) -
      trapSigma f U (f^[n] (f x)) / (2 : ℝ) ^ (n + 1) := fun n ↦ by
    refine sub_nonneg.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [← Function.iterate_succ_apply f n x, Function.iterate_succ_apply' f n x]
    exact trapSigma_map_le f U (f^[n] x)
  have htsum_zero : (∑' n : ℕ, (trapSigma f U (f^[n] x) / (2 : ℝ) ^ (n + 1) -
      trapSigma f U (f^[n] (f x)) / (2 : ℝ) ^ (n + 1))) = 0 := by
    rw [(summable_trapEll_term f U x).tsum_sub (summable_trapEll_term f U (f x)), heq, sub_self]
  have hterm_zero : ∀ n : ℕ, trapSigma f U (f^[n] x) / (2 : ℝ) ^ (n + 1) =
      trapSigma f U (f^[n] (f x)) / (2 : ℝ) ^ (n + 1) := fun n ↦ by
    have hle := hsub_summable.le_tsum n fun k _ ↦ hterm_nn k
    have hge := hterm_nn n
    linarith [htsum_zero]
  have hσ_const : ∀ n : ℕ, trapSigma f U (f^[n] x) = trapSigma f U x := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hpow_ne : ((2 : ℝ) ^ (n + 1))⁻¹ ≠ 0 := by positivity
      have heq_n : trapSigma f U (f^[n] x) = trapSigma f U (f^[n] (f x)) := by
        simpa [div_eq_mul_inv, hpow_ne] using hterm_zero n
      rw [← Function.iterate_succ_apply f n x, Function.iterate_succ_apply' f n x] at heq_n
      rw [Function.iterate_succ_apply' f n x, ← heq_n, ih]
  have hθ_pos : 0 < trapTheta f U x := lt_of_le_of_ne (trapTheta_nonneg f U x) <|
    Ne.symm ((trapTheta_eq_zero_iff hf hU hAne x).not.mpr hxA)
  let W : Set X := trapTheta f U ⁻¹' Set.Iio (trapTheta f U x / 2) ∩ U
  have hWo : IsOpen W := (isOpen_Iio.preimage (continuous_trapTheta hf hU hAne)).inter hU.1
  have hAW : attractor f U ⊆ W := fun a ha ↦
    ⟨by simp [Set.mem_preimage, Set.mem_Iio, (trapTheta_eq_zero_iff hf hU hAne a).mpr ha,
      half_pos hθ_pos], attractor_subset_open hU ha⟩
  obtain ⟨N, hN⟩ := exists_iterate_image_closure_subset hf hU hWo hAW
  have hσ_small : trapSigma f U (f^[m + N] x) ≤ trapTheta f U x / 2 := ciSup_le fun k ↦ by
    have hmem : f^[k] (f^[m + N] x) ∈ f^[N + k] '' closure U := by
      refine ⟨f^[m] x, subset_closure hmU, ?_⟩
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
      congr 1; omega
    exact (hN (N + k) (Nat.le_add_right N k) hmem).1.le
  linarith [trapTheta_le_trapSigma f U x, hσ_const (m + N)]

end SingleAttractorLyapunov

section ChainReachabilityTraps

variable {X : Type*} [MetricSpace X]

private def reachTrap (f : X → X) (x : X) (ε : ℝ) : Set X :=
  {y : X | ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
    s 0 = x ∧ s (Fin.last n) = y ∧ ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε}

private lemma mem_reachTrap_self_map (f : X → X) (x : X) {ε : ℝ} (hε : 0 < ε) :
    f x ∈ reachTrap f x ε := by
  refine ⟨1, le_rfl, fun j ↦ if j.1 = 0 then x else f x, rfl, rfl, fun i ↦ ?_⟩
  have hc : (if i.castSucc.1 = 0 then x else f x) = x := by simp
  have hs : (if i.succ.1 = 0 then x else f x) = f x := by simp
  dsimp only
  rw [hc, hs, dist_self]
  exact hε

private lemma isTrappingRegion_reachTrap {f : X → X} (hf : Continuous f) (x : X)
    {ε : ℝ} (hε : 0 < ε) :
    IsTrappingRegion f (reachTrap f x ε) := by
  refine ⟨?_, ?_⟩
  · rw [Metric.isOpen_iff]
    intro y ⟨n, hn, s, hs0, hsn, hsstep⟩
    let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
    have hlast_succ : lastIdx.succ = Fin.last n :=
      Fin.ext (by simp [lastIdx]; omega)
    let r : ℝ := ε - dist (f (s lastIdx.castSucc)) y
    have hr : 0 < r := by
      have hlt := hsstep lastIdx
      rw [hlast_succ, hsn] at hlt
      linarith
    refine ⟨r, hr, fun y' hy' ↦ ?_⟩
    let s' : Fin (n + 1) → X := fun j ↦ if j = Fin.last n then y' else s j
    refine ⟨n, hn, s', ?_, by simp [s'], fun i ↦ ?_⟩
    · have h0ne : (0 : Fin (n + 1)) ≠ Fin.last n := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [s', h0ne, hs0]
    · have hcast : i.castSucc ≠ Fin.last n := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [show s' i.castSucc = s i.castSucc by simp [s', hcast]]
      by_cases hsucc : i.succ = Fin.last n
      · rw [show s' i.succ = y' by simp [s', hsucc]]
        have hi_eq : i = lastIdx := Fin.ext (by
          have := congrArg Fin.val hsucc
          simp only [Fin.val_succ, Fin.val_last] at this
          simp [lastIdx]; omega)
        subst hi_eq
        rw [Metric.mem_ball, dist_comm] at hy'
        have htri : dist (f (s lastIdx.castSucc)) y' ≤
            dist (f (s lastIdx.castSucc)) y + dist y y' := dist_triangle _ _ _
        linarith
      · rw [show s' i.succ = s i.succ by simp [s', hsucc]]
        exact hsstep i
  · rintro _ ⟨z, hz_cl, rfl⟩
    obtain ⟨δ, hδ_pos, hδ_mod⟩ :=
      Metric.continuousAt_iff.mp (hf.continuousAt (x := z)) ε hε
    obtain ⟨w, hw, hwz⟩ := Metric.mem_closure_iff.mp hz_cl δ hδ_pos
    have hf_dist : dist (f w) (f z) < ε :=
      hδ_mod (by simpa [dist_comm] using hwz)
    obtain ⟨n, hn, s, hs0, hsn, hsstep⟩ := hw
    let t : Fin (n + 2) → X := fun j ↦
      if h : j.1 ≤ n then s ⟨j.1, Nat.lt_succ_of_le h⟩ else f z
    refine ⟨n + 1, by omega, t, ?_, ?_, fun i ↦ ?_⟩
    · simp [t, hs0]
    · have hnot : ¬ (n + 1 ≤ n) := by omega
      simp [t, hnot]
    · by_cases hi_lt : i.1 < n
      · have hc : i.castSucc.1 ≤ n := by simp [Fin.val_castSucc]; omega
        have hs : i.succ.1 ≤ n := by simp [Fin.val_succ]; omega
        simp only [t, hc, hs, ↓reduceDIte]
        exact hsstep ⟨i.1, hi_lt⟩
      · have hi_eq : i.1 = n := by omega
        have hc : i.castSucc.1 ≤ n := by simp [Fin.val_castSucc, hi_eq]
        have hs : ¬ i.succ.1 ≤ n := by simp [Fin.val_succ, hi_eq]
        simp only [t, hc, hs, ↓reduceDIte]
        have hidx : (⟨i.castSucc.1, Nat.lt_succ_of_le hc⟩ : Fin (n + 1)) = Fin.last n :=
          Fin.ext (by simp [hi_eq])
        rw [hidx, hsn]
        exact hf_dist

end ChainReachabilityTraps

section ConleyNorton

variable {X : Type*} [MetricSpace X] [CompactSpace X]

private lemma exists_countable_trapping_basis_match {f : X → X} (hf : Continuous f) :
    ∃ V : ℕ → Set X, (∀ k : ℕ, IsTrappingRegion f (V k)) ∧
      ∀ U : Set X, IsTrappingRegion f U → (attractor f U).Nonempty →
        ∃ k : ℕ, attractor f (V k) = attractor f U ∧ repeller f (V k) = repeller f U := by
  obtain ⟨ℬ, hℬ_count, _, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis X
  have : Countable ℬ := hℬ_count.to_subtype
  let TrapSub : Type _ := { S : Finset ℬ // IsTrappingRegion f (⋃ B ∈ S, B.1) }
  have : Countable TrapSub := inferInstance
  have hUniv_ne : Nonempty TrapSub := by
    have hcov : (Set.univ : Set X) ⊆ ⋃ B : ℬ, B.1 := fun x _ ↦ by
      obtain ⟨B, hB, hxB, _⟩ := hℬ_basis.mem_nhds_iff.mp (Filter.univ_mem : Set.univ ∈ 𝓝 x)
      exact Set.mem_iUnion.mpr ⟨⟨B, hB⟩, hxB⟩
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun B : ℬ ↦ B.1)
      (fun B ↦ hℬ_basis.isOpen B.2) hcov
    have hU_eq : (⋃ B ∈ S, B.1) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ hS (Set.mem_univ x)
    exact ⟨S, hU_eq ▸ isOpen_univ, hU_eq ▸ Set.subset_univ _⟩
  obtain ⟨φ, hφ_surj⟩ := exists_surjective_nat TrapSub
  let V : ℕ → Set X := fun k ↦ ⋃ B ∈ (φ k).1, B.1
  refine ⟨V, fun k ↦ (φ k).2, fun U hU _hAne ↦ ?_⟩
  let W : Set X := trapEll f U ⁻¹' Set.Iio (1 / 2)
  have hWo : IsOpen W := isOpen_Iio.preimage (continuous_trapEll hf hU)
  have hAW : attractor f U ⊆ W := fun a ha ↦ by
    simp [W, trapEll_eq_zero_of_mem_attractor hf hU ha]
  have hWcl_le : ∀ w ∈ closure W, trapEll f U w ≤ 1 / 2 := fun w hw ↦
    (isClosed_Iic.preimage (continuous_trapEll hf hU)).closure_subset_iff.mpr
      (fun _ hz ↦ le_of_lt hz) hw
  have hWcl_R : closure W ⊆ (repeller f U)ᶜ := fun w hw hR ↦ by
    have hle := hWcl_le w hw
    rw [trapEll_eq_one_of_mem_repeller hf hU hR] at hle
    norm_num at hle
  have hfW : f '' closure W ⊆ W := by
    rintro _ ⟨w, hw, rfl⟩
    by_cases hwA : w ∈ attractor f U
    · exact hAW (attractor_mapsTo hU hwA)
    · exact (trapEll_map_lt_of_not_mem hf hU hwA (fun h ↦ hWcl_R hw h)).trans_le (hWcl_le w hw)
  have hcover_ex : ∀ y ∈ f '' closure W, ∃ B : ℬ, y ∈ B.1 ∧ closure B.1 ⊆ W := by
    intro y hy
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hWo y (hfW hy)
    obtain ⟨B, hB, hyB, hB_sub⟩ := hℬ_basis.mem_nhds_iff.mp
      (Metric.ball_mem_nhds y (half_pos hr_pos))
    refine ⟨⟨B, hB⟩, hyB, (closure_mono hB_sub).trans ?_⟩
    exact Metric.closure_ball_subset_closedBall.trans fun z hz ↦ hr_sub <| by
      rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      linarith
  choose B hB_mem hB_cl using fun y : f '' closure W ↦ hcover_ex y.1 y.2
  have hfW_cp : IsCompact (f '' closure W) := isClosed_closure.isCompact.image hf
  obtain ⟨t, ht⟩ := hfW_cp.elim_finite_subcover (fun y : f '' closure W ↦ (B y).1)
    (fun y ↦ hℬ_basis.isOpen (B y).2) (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hB_mem ⟨y, hy⟩⟩)
  let S : Finset ℬ := t.image B
  let V_set : Set X := ⋃ B' ∈ S, B'.1
  have hV_open : IsOpen V_set := isOpen_biUnion fun B' _ ↦ hℬ_basis.isOpen B'.2
  have hfW_sub_V : f '' closure W ⊆ V_set := fun z hz ↦ by
    obtain ⟨y, hy_t, hzy⟩ := Set.mem_iUnion₂.mp (ht hz)
    exact Set.mem_iUnion₂.mpr ⟨B y, Finset.mem_image_of_mem B hy_t, hzy⟩
  have hV_cl_sub_W : closure V_set ⊆ W := by
    rw [S.closure_biUnion fun B' ↦ B'.1]
    refine Set.iUnion₂_subset fun B' hB' ↦ ?_
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hB'
    exact hB_cl y
  have hV_trap : IsTrappingRegion f V_set :=
    ⟨hV_open, (Set.image_mono (hV_cl_sub_W.trans subset_closure)).trans hfW_sub_V⟩
  obtain ⟨k, hk⟩ := hφ_surj ⟨S, hV_trap⟩
  have hVk_eq : V k = V_set := congrArg (fun (s : TrapSub) ↦ (⋃ B' ∈ s.1, B'.1)) hk
  have hA_sub_V : attractor f U ⊆ V_set := fun a ha ↦ by
    have ha_im : a ∈ f '' attractor f U := (image_attractor_eq hf hU).symm ▸ ha
    exact hfW_sub_V ((Set.image_mono (hAW.trans subset_closure)) ha_im)
  have hU_stay : ∀ ⦃m n : ℕ⦄ ⦃x : X⦄, m ≤ n → f^[m] x ∈ U → f^[n] x ∈ U := fun m n x hmn hx ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction d with
    | zero => simpa using hx
    | succ d ih =>
      rw [show m + (d + 1) = (m + d) + 1 by omega, Function.iterate_succ_apply']
      exact hU.2 ⟨_, subset_closure (ih (Nat.le_add_right m d)), rfl⟩
  have hVcl_sub_U_iter : ∃ M : ℕ, f^[M] '' closure V_set ⊆ U := by
    have hcov_V : closure V_set ⊆ ⋃ m : ℕ, f^[m] ⁻¹' U := fun x hx ↦ by
      have hxR : x ∉ repeller f U := fun h ↦ hWcl_R (subset_closure (hV_cl_sub_W hx)) h
      rw [repeller, Set.mem_iInter] at hxR
      push Not at hxR
      obtain ⟨m, hmU⟩ := hxR
      simp only [Set.mem_preimage, Set.mem_compl_iff, not_not] at hmU
      exact Set.mem_iUnion.mpr ⟨m, hmU⟩
    obtain ⟨F, hF⟩ := isClosed_closure.isCompact.elim_finite_subcover
      (fun m : ℕ ↦ f^[m] ⁻¹' U) (fun m ↦ hU.1.preimage (hf.iterate m)) hcov_V
    refine ⟨F.sup id, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hmF, hxm⟩ := Set.mem_iUnion₂.mp (hF hx)
    exact hU_stay (Finset.le_sup (f := id) hmF) hxm
  obtain ⟨M, hM⟩ := hVcl_sub_U_iter
  refine ⟨k, ?_, ?_⟩
  · rw [hVk_eq]
    refine Set.Subset.antisymm ?_ ?_
    · intro a ha
      rw [attractor, Set.mem_iInter]
      intro n
      obtain ⟨x, hx, rfl⟩ := Set.mem_iInter.mp ha (n + M)
      exact ⟨f^[M] x, subset_closure (hM ⟨x, hx, rfl⟩), (Function.iterate_add_apply f n M x).symm⟩
    · intro a ha
      rw [attractor, Set.mem_iInter]
      intro n
      have hAn_eq : f^[n] '' attractor f U = attractor f U := by
        induction n with
        | zero => simp
        | succ n ih => rw [Function.iterate_succ', Set.image_comp, ih, image_attractor_eq hf hU]
      exact Set.image_mono (hA_sub_V.trans subset_closure) (hAn_eq.symm ▸ ha)
  · rw [hVk_eq]
    refine Set.Subset.antisymm ?_ ?_
    · intro z hzR
      by_contra hzRU
      rw [repeller, Set.mem_iInter] at hzRU
      push Not at hzRU
      obtain ⟨m, hmU⟩ := hzRU
      simp only [Set.mem_preimage, Set.mem_compl_iff, not_not] at hmU
      obtain ⟨N, hN⟩ := exists_iterate_image_closure_subset hf hU hV_open hA_sub_V
      have hfmN : f^[m + N] z ∈ V_set := by
        have hmem : f^[N] (f^[m] z) ∈ f^[N] '' closure U := ⟨f^[m] z, subset_closure hmU, rfl⟩
        rw [← Function.iterate_add_apply, add_comm] at hmem
        exact hN N le_rfl hmem
      exact Set.mem_iInter.mp hzR (m + N) hfmN
    · intro z hzR
      rw [repeller, Set.mem_iInter]
      intro n hnV
      have hfnM : f^[n + M] z ∈ U := by
        rw [add_comm, Function.iterate_add_apply]
        exact hM ⟨f^[n] z, subset_closure hnV, rfl⟩
      exact Set.mem_iInter.mp hzR (n + M) hfnM

/-- **Conley--Norton Existence Theorem**: for every continuous self-map `f : X → X` on a
compact metric space, there exists a complete Lyapunov function `L : X → ℝ` with values in
`[0, 1]` mapping `chainRecurrentSet f` into the ternary Cantor set `cantorSet`. -/
theorem exists_completeLyapunov_cantorSet {f : X → X} (hf : Continuous f) :
    ∃ L : X → ℝ, IsCompleteLyapunov f L ∧ (∀ x : X, L x ∈ Set.Icc (0 : ℝ) 1) ∧
      L '' chainRecurrentSet f ⊆ cantorSet := by
  obtain ⟨V, hV_trap, hV_match⟩ := exists_countable_trapping_basis_match hf
  let L : X → ℝ := fun x ↦ ∑' k : ℕ, 2 * trapEll f (V k) x / (3 : ℝ) ^ (k + 1)
  have hterm_nn : ∀ (x : X) (k : ℕ), 0 ≤ 2 * trapEll f (V k) x / (3 : ℝ) ^ (k + 1) := fun x k ↦
    div_nonneg (mul_nonneg (by norm_num) (trapEll_nonneg f (V k) x)) (by positivity)
  have hterm_le : ∀ (x : X) (k : ℕ),
      2 * trapEll f (V k) x / (3 : ℝ) ^ (k + 1) ≤ (2 : ℝ) / (3 : ℝ) ^ (k + 1) := fun x k ↦
    div_le_div_of_nonneg_right (by linarith [trapEll_le_one f (V k) x]) (by positivity)
  have hgeom_sum : Summable fun k : ℕ ↦ (2 : ℝ) / (3 : ℝ) ^ (k + 1) := by
    have h : Summable fun k : ℕ ↦ (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 / 3 : ℝ)
    refine h.congr fun k ↦ ?_
    rw [div_pow, one_pow, pow_succ']
    ring
  have hgeom_tsum : (∑' k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (k + 1)) = 1 := by
    have h1 : (∑' k : ℕ, (1 / 3 : ℝ) ^ k) = 3 / 2 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    calc
      (∑' k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (k + 1))
          = ∑' k : ℕ, (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k :=
            tsum_congr fun k ↦ by rw [div_pow, one_pow, pow_succ']; ring
      _ = (2 / 3 : ℝ) * ∑' k : ℕ, (1 / 3 : ℝ) ^ k := tsum_mul_left
      _ = 1 := by rw [h1]; norm_num
  have hL_sum : ∀ x : X, Summable fun k : ℕ ↦ 2 * trapEll f (V k) x / (3 : ℝ) ^ (k + 1) :=
    fun x ↦ Summable.of_nonneg_of_le (hterm_nn x) (hterm_le x) hgeom_sum
  have hL_cont : Continuous L := by
    refine continuous_tsum (u := fun k : ℕ ↦ (2 : ℝ) / (3 : ℝ) ^ (k + 1))
      (fun k ↦ (continuous_const.mul (continuous_trapEll hf (hV_trap k))).div_const _)
      hgeom_sum fun k x ↦ ?_
    rw [Real.norm_of_nonneg (hterm_nn x k)]
    exact hterm_le x k
  have hL_le : ∀ x : X, L (f x) ≤ L x := fun x ↦
    Summable.tsum_mono (hL_sum (f x)) (hL_sum x) fun k ↦
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (trapEll_map_le f (V k) x) (by norm_num)) (by positivity)
  have hL_lt : ∀ ⦃x : X⦄, x ∉ chainRecurrentSet f → L (f x) < L x := by
    intro x hx
    rw [mem_chainRecurrentSet_iff_chainLe, chainLe_iff] at hx
    push Not at hx
    obtain ⟨ε, hε_pos, hx_no⟩ := hx
    let U : Set X := reachTrap f x ε
    have hU_trap : IsTrappingRegion f U := isTrappingRegion_reachTrap hf x hε_pos
    have hfxU : f x ∈ U := mem_reachTrap_self_map f x hε_pos
    have hxU : x ∉ U := fun ⟨n, hn, s, hs0, hsn, hsstep⟩ ↦
      let ⟨i, hi⟩ := hx_no n hn s hs0 hsn
      not_lt_of_ge hi (hsstep i)
    have hAne : (attractor f U).Nonempty := attractor_nonempty_of_nonempty hf hU_trap ⟨f x, hfxU⟩
    obtain ⟨k, hkA, hkR⟩ := hV_match U hU_trap hAne
    have hxAk : x ∉ attractor f (V k) := hkA ▸ fun hxA ↦ hxU (attractor_subset_open hU_trap hxA)
    have hxRk : x ∉ repeller f (V k) := by
      rw [hkR, repeller, Set.mem_iInter]
      push Not
      exact ⟨1, by simpa using hfxU⟩
    have h_strict : 2 * trapEll f (V k) (f x) / (3 : ℝ) ^ (k + 1) <
        2 * trapEll f (V k) x / (3 : ℝ) ^ (k + 1) :=
      div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left (trapEll_map_lt_of_not_mem hf (hV_trap k) hxAk hxRk) (by norm_num))
        (by positivity)
    exact (hL_sum (f x)).tsum_lt_tsum (fun j ↦ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (trapEll_map_le f (V j) x) (by norm_num)) (by positivity))
      h_strict (hL_sum x)
  have hCR_dich : ∀ ⦃x : X⦄, x ∈ chainRecurrentSet f → ∀ k : ℕ,
      trapEll f (V k) x = 0 ∨ trapEll f (V k) x = 1 := fun x hx k ↦ by
    rcases chainRecurrentSet_subset_attractor_union_repeller hf (hV_trap k) hx with hxA | hxR
    · exact Or.inl (trapEll_eq_zero_of_mem_attractor hf (hV_trap k) hxA)
    · exact Or.inr (trapEll_eq_one_of_mem_repeller hf (hV_trap k) hxR)
  have hL_chain : ∀ ⦃x y : X⦄, x ∈ chainRecurrentSet f → y ∈ chainRecurrentSet f →
      ChainLe f x y → L y ≤ L x := fun x y hx hy hxy ↦
    Summable.tsum_mono (hL_sum y) (hL_sum x) fun k ↦ by
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
      rcases chainRecurrentSet_subset_attractor_union_repeller hf (hV_trap k) hx with hxA | hxR
      · have hyV : y ∈ V k :=
          mem_open_of_chainLe hf (hV_trap k) (attractor_subset_open (hV_trap k) hxA) hxy
        have hyR : y ∉ repeller f (V k) := fun h ↦ repeller_subset_compl h hyV
        rcases chainRecurrentSet_subset_attractor_union_repeller hf (hV_trap k) hy with hyA | hyR'
        · rw [trapEll_eq_zero_of_mem_attractor hf (hV_trap k) hyA,
            trapEll_eq_zero_of_mem_attractor hf (hV_trap k) hxA]
        · exact absurd hyR' hyR
      · rw [trapEll_eq_one_of_mem_repeller hf (hV_trap k) hxR]
        exact trapEll_le_one f (V k) y
  have hL_ofDigits : ∀ ⦃x : X⦄, x ∈ chainRecurrentSet f →
      ∃ d : ℕ → Fin 3, (∀ k, d k ≠ 1) ∧
        (∀ k, (d k = 0 ↔ trapEll f (V k) x = 0) ∧ (d k = 2 ↔ trapEll f (V k) x = 1)) ∧
        L x = Real.ofDigits d := fun x hx ↦ by
    classical
    let d : ℕ → Fin 3 := fun k ↦ if trapEll f (V k) x = 0 then 0 else 2
    refine ⟨d, fun k ↦ by dsimp [d]; split_ifs <;> decide, fun k ↦ ?_, ?_⟩
    · dsimp [d]; rcases hCR_dich hx k with h | h <;> simp [h]
    · simp only [L, Real.ofDigits, Real.ofDigitsTerm]
      refine tsum_congr fun k ↦ ?_
      dsimp [d]
      rcases hCR_dich hx k with h0 | h1
      · simp [h0]
      · simp [h1, div_eq_mul_inv]
  have hL_ne : ∀ ⦃x y : X⦄, x ∈ chainRecurrentSet f → y ∈ chainRecurrentSet f →
      ¬ ChainLe f x y → L x ≠ L y := by
    intro x y hx hy hnot heq
    rw [chainLe_iff] at hnot
    push Not at hnot
    obtain ⟨ε, hε_pos, hno⟩ := hnot
    let U : Set X := reachTrap f x ε
    have hU_trap : IsTrappingRegion f U := isTrappingRegion_reachTrap hf x hε_pos
    have hxU : x ∈ U := (mem_chainRecurrentSet_iff_chainLe f x).mp hx ε hε_pos
    have hyU : y ∉ U := fun ⟨n, hn, s, hs0, hsn, hsstep⟩ ↦
      let ⟨i, hi⟩ := hno n hn s hs0 hsn
      not_lt_of_ge hi (hsstep i)
    have hAne : (attractor f U).Nonempty := attractor_nonempty_of_nonempty hf hU_trap ⟨x, hxU⟩
    obtain ⟨k, hkA, hkR⟩ := hV_match U hU_trap hAne
    have hxR : x ∉ repeller f (V k) := hkR ▸ fun h ↦ repeller_subset_compl h hxU
    have hxA : x ∈ attractor f (V k) :=
      (chainRecurrentSet_subset_attractor_union_repeller hf (hV_trap k) hx).resolve_right hxR
    have hyA : y ∉ attractor f (V k) := hkA ▸ fun h ↦ hyU (attractor_subset_open hU_trap h)
    have hyR : y ∈ repeller f (V k) :=
      (chainRecurrentSet_subset_attractor_union_repeller hf (hV_trap k) hy).resolve_left hyA
    obtain ⟨dx, hdx_ne1, hdx_prop, hx_dig⟩ := hL_ofDigits hx
    obtain ⟨dy, hdy_ne1, hdy_prop, hy_dig⟩ := hL_ofDigits hy
    have hdig_eq : dx = dy :=
      ofDigits_zero_two_sequence_unique hdx_ne1 hdy_ne1 (hx_dig.symm.trans (heq.trans hy_dig))
    have h0 : dx k = 0 := (hdx_prop k).1.mpr (trapEll_eq_zero_of_mem_attractor hf (hV_trap k) hxA)
    have h2 : dy k = 2 := (hdy_prop k).2.mpr (trapEll_eq_one_of_mem_repeller hf (hV_trap k) hyR)
    rw [hdig_eq] at h0
    rw [h0] at h2
    exact absurd h2 (by decide)
  refine ⟨L, ⟨hL_cont, hL_le, hL_lt, ?_, ?_, ?_⟩, fun x ↦ ⟨?_, ?_⟩, ?_⟩
  · exact fun x y hx hy hxy hyx ↦ le_antisymm (hL_chain hy hx hyx) (hL_chain hx hy hxy)
  · exact fun x y hx hy hxy hyx ↦ lt_of_le_of_ne (hL_chain hx hy hxy) (hL_ne hy hx hyx)
  · intro x y hx hy hnot
    by_cases hxy : ChainLe f x y
    · exact (hL_ne hy hx fun hyx ↦ hnot ⟨hxy, hyx⟩).symm
    · exact hL_ne hx hy hxy
  · exact tsum_nonneg (hterm_nn x)
  · exact (Summable.tsum_mono (hL_sum x) hgeom_sum (hterm_le x)).trans_eq hgeom_tsum
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨d, hd_ne1, _, hd_eq⟩ := hL_ofDigits hx
    rw [hd_eq]
    exact ofDigits_zero_two_sequence_mem_cantorSet hd_ne1

/-- Existence of a complete Lyapunov function for any continuous self-map on a compact metric space.
-/
theorem exists_completeLyapunov {f : X → X} (hf : Continuous f) :
    ∃ L : X → ℝ, IsCompleteLyapunov f L :=
  let ⟨L, hL, _⟩ := exists_completeLyapunov_cantorSet hf
  ⟨L, hL⟩

/-- **Compact-Space Dense-Order Obstruction (Closed Subset Form)**: on a compact metric space
`(X, d)`, no closed subset `J ⊆ chainRecurrentSet f` of a continuous map `f : X → X` can induce
a nontrivial, linearly and densely ordered quotient `ChainComponentOn f J hJ`. -/
theorem not_denselyOrdered_chainComponentOn_of_isClosed {f : X → X} (hf : Continuous f)
    {J : Set X} (hJ_closed : IsClosed J) (hJ_sub : J ⊆ chainRecurrentSet f)
    (h_total : ∀ a b : ChainComponentOn f J hJ_sub, a ≤ b ∨ b ≤ a)
    (h_dense : ∀ a b : ChainComponentOn f J hJ_sub, a < b → ∃ c, a < c ∧ c < b)
    (h_nt : Nontrivial (ChainComponentOn f J hJ_sub)) : False := by
  classical
  obtain ⟨L, hL, _, hL_cantor⟩ := exists_completeLyapunov_cantorSet hf
  let instPO := instPartialOrderChainComponentOn f J hJ_sub
  let instLin : LinearOrder (ChainComponentOn f J hJ_sub) :=
    { le := instPO.le
      lt := instPO.lt
      le_refl := instPO.le_refl
      le_trans := instPO.le_trans
      le_antisymm := instPO.le_antisymm
      lt_iff_le_not_ge := instPO.lt_iff_le_not_ge
      le_total := h_total
      toDecidableLE := Classical.decRel _ }
  have instDense : DenselyOrdered (ChainComponentOn f J hJ_sub) := ⟨h_dense⟩
  let φ : ChainComponentOn f J hJ_sub → ℝ :=
    fun c ↦ hL.descend (ChainComponentOn.toChainComponent f hJ_sub c)
  have hφ_strictMono : StrictMono φ :=
    hL.strictMono_descend.comp (ChainComponentOn.toChainComponent f hJ_sub).strictMono
  let π : X → ChainComponentOn f J hJ_sub := fun x ↦
    if hx : x ∈ J then Quotient.mk (chainSetoidOn f J hJ_sub) ⟨x, hx⟩
    else Classical.arbitrary (ChainComponentOn f J hJ_sub)
  have hπ_surj : Set.SurjOn π J Set.univ := fun c _ ↦
    Quotient.inductionOn c fun x ↦ ⟨x.1, x.2, by simp [π, x.2]⟩
  have hfac : ∀ x ∈ J, φ (π x) = L x := fun x hx ↦ by simp [φ, π, hx]
  exact not_strictMono_quotient_compact_to_cantorSet hJ_closed.isCompact
    hL.continuous.continuousOn π hπ_surj φ hφ_strictMono hfac
    ((Set.image_mono hJ_sub).trans hL_cantor)

/-- **Compact-Space Dense-Order Obstruction (Full Poset Form)**: on a compact metric space
`(X, d)`, the chain-components poset `ChainComponent f` of a continuous map `f : X → X` cannot
be a nontrivial, densely ordered linear order. -/
theorem not_denselyOrdered_chainComponent_of_compactSpace {f : X → X} (hf : Continuous f)
    (h_total : ∀ a b : ChainComponent f, a ≤ b ∨ b ≤ a)
    (h_dense : ∀ a b : ChainComponent f, a < b → ∃ c, a < c ∧ c < b)
    (h_nt : Nontrivial (ChainComponent f)) : False := by
  let J : Set X := chainRecurrentSet f
  have hJ_closed : IsClosed J := isClosed_chainRecurrentSet hf
  have hJ_sub : J ⊆ chainRecurrentSet f := Subset.rfl
  let e : ChainComponentOn f J hJ_sub ≃o ChainComponent f :=
    { toFun := ChainComponentOn.toChainComponent f hJ_sub
      invFun := Quotient.map (fun x ↦ ⟨x.1, x.2⟩) fun _ _ hxy ↦ hxy
      left_inv := fun a ↦ Quotient.inductionOn a fun _ ↦ rfl
      right_inv := fun b ↦ Quotient.inductionOn b fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ Quotient.inductionOn₂ a b fun _ _ ↦ Iff.rfl }
  have h_total' : ∀ a b : ChainComponentOn f J hJ_sub, a ≤ b ∨ b ≤ a := fun a b ↦ by
    simpa only [← e.le_iff_le] using h_total (e a) (e b)
  have h_dense' : ∀ a b : ChainComponentOn f J hJ_sub, a < b → ∃ c, a < c ∧ c < b :=
    fun a b hab ↦ by
      obtain ⟨c, hac, hcb⟩ := h_dense (e a) (e b) (e.lt_iff_lt.mpr hab)
      exact ⟨e.symm c, (e.lt_iff_lt.mp (by simpa using hac)),
        (e.lt_iff_lt.mp (by simpa using hcb))⟩
  obtain ⟨a, b, hab⟩ := h_nt
  exact not_denselyOrdered_chainComponentOn_of_isClosed hf hJ_closed hJ_sub h_total' h_dense'
    ⟨⟨e.symm a, e.symm b, fun h ↦ hab (e.symm.injective h)⟩⟩

end ConleyNorton

section Benchmark

/-- Concrete non-vacuity benchmark: `x ↦ x ^ 2` on `Icc (0 : ℝ) 1` admits a complete Lyapunov
function mapping `chainRecurrentSet` into `cantorSet`. -/
theorem exists_completeLyapunov_unitInterval_sq :
    let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
      fun x ↦ ⟨x.1 ^ 2, sq_nonneg x.1, by nlinarith [x.2.1, x.2.2]⟩
    ∃ L : Set.Icc (0 : ℝ) 1 → ℝ, IsCompleteLyapunov f L ∧
      (∀ x, L x ∈ Set.Icc (0 : ℝ) 1) ∧ L '' chainRecurrentSet f ⊆ cantorSet :=
  exists_completeLyapunov_cantorSet (Continuous.subtype_mk (continuous_subtype_val.pow 2) _)

end Benchmark

end PaperLib.Dynamics
