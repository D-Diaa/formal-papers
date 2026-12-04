module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic
import CslibFrontier.Probability.Minimax
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Order.Compact

/-!
# Ky Fan's Convexlike-Concavelike Minimax Theorem

This module proves Ky Fan's minimax theorem under standard Lean axioms for a real-valued payoff
`F : α → β → ℝ` defined on an arbitrary strategy set `S : Set α` (requiring no linear or
topological structure on `α`) and a nonempty compact subset `U : Set β` of a topological space
`β`. Assuming `F` is convexlike in its first argument on `S`, concavelike in its second argument
on `U`, continuous on `U` for each `a ∈ S`, and uniformly bounded below on `S × U`, we establish
strong minimax duality `⨅ a : S, ⨆ b : U, F a b = ⨆ b : U, ⨅ a : S, F a b` together with
attainment of the inner and outer maxima over `U`.

The proof combines von Neumann's finite zero-sum minimax theorem on finite subgames with finite
open covers and the finite intersection property on the compact domain `U`.

## Main definitions

* `PaperLib.Optimization.IsConvexlikeOn`: convexlikeness of `F` in its first variable over `S`
  uniformly on `U`, expressed via finite convex weights.
* `PaperLib.Optimization.IsConcavelikeOn`: concavelikeness of `F` in its second variable over `U`
  uniformly on `S`, expressed via finite convex weights.

## Main results

* `PaperLib.Optimization.IsConvexlikeOn.of_pair`: pairwise convexlikeness implies finite-mixture
  convexlikeness.
* `PaperLib.Optimization.IsConcavelikeOn.of_pair`: pairwise concavelikeness implies finite-mixture
  concavelikeness.
* `PaperLib.Optimization.IsConcavelikeOn.of_barycenter`: any payoff satisfying Jensen's inequality
  against convex combinations in a convex set `U` is concavelike.
* `PaperLib.Optimization.finite_minimax_le`: mixed-strategy minimax upper bound for finite subsets
  `H ⊆ S` and `G ⊆ U`.
* `PaperLib.Optimization.exists_forall_le_of_finset_minimax`: existence of a single pure strategy
  `a₀ ∈ S` uniformly achieving any upper bound on `max_{b ∈ U} min_{a ∈ H} F a b`.
* `PaperLib.Optimization.exists_isMaxOn_iInf`: attainment of `max_{b ∈ U} inf_{a ∈ S} F a b`.
* `PaperLib.Optimization.kyFan_minimax`: Ky Fan's minimax equality
  `⨅ a : S, ⨆ b : U, F a b = ⨆ b : U, ⨅ a : S, F a b`.

## References

* K. Fan, *Minimax theorems*, Proceedings of the National Academy of Sciences of the United States
  of America **39** (1953), 42–47, doi:10.1073/pnas.39.1.42.
* J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Mathematische Annalen **100** (1928),
  295–320, doi:10.1007/BF01448847.

## Tags

minimax, Ky Fan, von Neumann, zero-sum game, convexlike, concavelike
-/

public section

namespace PaperLib.Optimization

open Finset Filter Set Topology

section Definitions

variable {α β : Type*}

/-- A payoff `F : α → β → ℝ` is *convexlike* in its first argument on `S` (relative to `U`) if
every finite probability distribution on `S` is uniformly dominated on `U` by some element of
`S`. -/
def IsConvexlikeOn (F : α → β → ℝ) (S : Set α) (U : Set β) : Prop :=
  ∀ (H : Finset α), H.Nonempty → (H : Set α) ⊆ S →
    ∀ w : α → ℝ, (∀ a ∈ H, 0 ≤ w a) → ∑ a ∈ H, w a = 1 →
      ∃ a₀ ∈ S, ∀ b ∈ U, F a₀ b ≤ ∑ a ∈ H, w a * F a b

/-- A payoff `F : α → β → ℝ` is *concavelike* in its second argument on `U` (relative to `S`) if
every finite probability distribution on `U` is uniformly dominated from above on `S` by some
element of `U`. -/
def IsConcavelikeOn (F : α → β → ℝ) (S : Set α) (U : Set β) : Prop :=
  ∀ (G : Finset β), G.Nonempty → (G : Set β) ⊆ U →
    ∀ v : β → ℝ, (∀ b ∈ G, 0 ≤ v b) → ∑ b ∈ G, v b = 1 →
      ∃ b₀ ∈ U, ∀ a ∈ S, ∑ b ∈ G, v b * F a b ≤ F a b₀

/-- Characterization of `IsConvexlikeOn` in terms of finite convex weights. -/
theorem isConvexlikeOn_iff {F : α → β → ℝ} {S : Set α} {U : Set β} :
    IsConvexlikeOn F S U ↔
      ∀ (H : Finset α), H.Nonempty → (H : Set α) ⊆ S →
        ∀ w : α → ℝ, (∀ a ∈ H, 0 ≤ w a) → ∑ a ∈ H, w a = 1 →
          ∃ a₀ ∈ S, ∀ b ∈ U, F a₀ b ≤ ∑ a ∈ H, w a * F a b :=
  Iff.rfl

/-- Characterization of `IsConcavelikeOn` in terms of finite convex weights. -/
theorem isConcavelikeOn_iff {F : α → β → ℝ} {S : Set α} {U : Set β} :
    IsConcavelikeOn F S U ↔
      ∀ (G : Finset β), G.Nonempty → (G : Set β) ⊆ U →
        ∀ v : β → ℝ, (∀ b ∈ G, 0 ≤ v b) → ∑ b ∈ G, v b = 1 →
          ∃ b₀ ∈ U, ∀ a ∈ S, ∑ b ∈ G, v b * F a b ≤ F a b₀ :=
  Iff.rfl

/-- Pairwise convexlikeness in the sense of Ky Fan (1953) implies finite-mixture
convexlikeness. -/
theorem IsConvexlikeOn.of_pair {F : α → β → ℝ} {S : Set α} {U : Set β}
    (hpair : ∀ a₁ ∈ S, ∀ a₂ ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ a₀ ∈ S, ∀ b ∈ U, F a₀ b ≤ t * F a₁ b + (1 - t) * F a₂ b) :
    IsConvexlikeOn F S U := by
  classical
  intro H hHne hHS w hw0 hw1
  induction H using Finset.induction_on generalizing w with
  | empty => exact absurd hHne Finset.not_nonempty_empty
  | @insert a H ha ih =>
    have haS : a ∈ S := hHS (mem_insert_self a H)
    have hHS' : (H : Set α) ⊆ S := Subset.trans (coe_subset.mpr (subset_insert a H)) hHS
    rcases H.eq_empty_or_nonempty with rfl | hH
    · simp only [sum_insert ha, sum_empty, add_zero] at hw1
      exact ⟨a, haS, fun b _ ↦ by simp [hw1]⟩
    · rw [sum_insert ha] at hw1
      have hwa0 : 0 ≤ w a := hw0 a (mem_insert_self a H)
      have hs0 : 0 ≤ ∑ x ∈ H, w x := sum_nonneg fun x hx ↦ hw0 x (mem_insert_of_mem hx)
      have hwa1 : w a ≤ 1 := by linarith
      by_cases hs : ∑ x ∈ H, w x = 0
      · have hwa_eq : w a = 1 := by linarith
        have hzero : ∀ x ∈ H, w x = 0 :=
          (sum_eq_zero_iff_of_nonneg fun x hx ↦ hw0 x (mem_insert_of_mem hx)).mp hs
        refine ⟨a, haS, fun b _ ↦ ?_⟩
        rw [sum_insert ha, hwa_eq, one_mul, sum_eq_zero fun x hx ↦ by simp [hzero x hx], add_zero]
      · have hspos : 0 < ∑ x ∈ H, w x := lt_of_le_of_ne hs0 (Ne.symm hs)
        let s := ∑ x ∈ H, w x
        let w' : α → ℝ := fun x ↦ w x / s
        have hw'0 : ∀ x ∈ H, 0 ≤ w' x :=
          fun x hx ↦ div_nonneg (hw0 x (mem_insert_of_mem hx)) hspos.le
        have hw'1 : ∑ x ∈ H, w' x = 1 := by
          simp only [w', ← sum_div]
          exact div_self hs
        obtain ⟨a₂, ha₂S, ha₂⟩ := ih hH hHS' w' hw'0 hw'1
        obtain ⟨a₀, ha₀S, ha₀⟩ := hpair a haS a₂ ha₂S (w a) hwa0 hwa1
        refine ⟨a₀, ha₀S, fun b hb ↦ ?_⟩
        have hs_eq : 1 - w a = s := by linarith
        calc F a₀ b
            ≤ w a * F a b + (1 - w a) * F a₂ b := ha₀ b hb
          _ = w a * F a b + s * F a₂ b := by rw [hs_eq]
          _ ≤ w a * F a b + s * ∑ x ∈ H, w' x * F x b := by
              gcongr
              exact ha₂ b hb
          _ = ∑ x ∈ insert a H, w x * F x b := by
              rw [sum_insert ha, mul_sum]
              congr 1
              refine sum_congr rfl fun x _ ↦ ?_
              simp only [w']
              rw [← mul_assoc, mul_div_cancel₀ _ hs]

/-- Pairwise concavelikeness yields `IsConcavelikeOn` via negation duality. -/
theorem IsConcavelikeOn.of_pair {F : α → β → ℝ} {S : Set α} {U : Set β}
    (hpair : ∀ b₁ ∈ U, ∀ b₂ ∈ U, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ b₀ ∈ U, ∀ a ∈ S, t * F a b₁ + (1 - t) * F a b₂ ≤ F a b₀) :
    IsConcavelikeOn F S U := by
  have hconv : IsConvexlikeOn (fun b a ↦ -F a b) U S :=
    IsConvexlikeOn.of_pair fun b₁ hb₁ b₂ hb₂ t ht0 ht1 ↦ by
      obtain ⟨b₀, hb₀, h⟩ := hpair b₁ hb₁ b₂ hb₂ t ht0 ht1
      exact ⟨b₀, hb₀, fun a ha ↦ by linarith [h a ha]⟩
  intro G hGne hGU v hv0 hv1
  obtain ⟨b₀, hb₀, h⟩ := hconv G hGne hGU v hv0 hv1
  refine ⟨b₀, hb₀, fun a ha ↦ ?_⟩
  have h' := h a ha
  simp only [mul_neg, sum_neg_distrib, neg_le_neg_iff] at h'
  exact h'

/-- If `U` is a convex subset of a real module and `F a` satisfies finite Jensen concavity on `U`
for every `a ∈ S`, then `F` is concavelike on `U`. -/
theorem IsConcavelikeOn.of_barycenter {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : α → E → ℝ} {S : Set α} {U : Set E} (hU : Convex ℝ U)
    (hjensen : ∀ (G : Finset E), G.Nonempty → (G : Set E) ⊆ U →
      ∀ v : E → ℝ, (∀ b ∈ G, 0 ≤ v b) → ∑ b ∈ G, v b = 1 →
        ∀ a ∈ S, ∑ b ∈ G, v b * F a b ≤ F a (∑ b ∈ G, v b • b)) :
    IsConcavelikeOn F S U := by
  intro G hGne hGU v hv0 hv1
  refine ⟨∑ b ∈ G, v b • b, hU.sum_mem hv0 hv1 fun b hb ↦ hGU hb, ?_⟩
  exact hjensen G hGne hGU v hv0 hv1

/-- Concavity of `b ↦ F a b` on a convex set `U` implies `IsConcavelikeOn F S U`. -/
theorem IsConcavelikeOn.of_concaveOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : α → E → ℝ} {S : Set α} {U : Set E} (hU : Convex ℝ U)
    (hconc : ∀ a ∈ S, ConcaveOn ℝ U (F a)) :
    IsConcavelikeOn F S U :=
  IsConcavelikeOn.of_barycenter hU fun G _ hGU v hv0 hv1 a ha ↦ by
    simpa only [smul_eq_mul] using (hconc a ha).le_map_sum hv0 hv1 fun b hb ↦ hGU hb

end Definitions

section Minimax

variable {α β : Type*}

/-- Finite subgame minimax upper bound: for nonempty finite subsets `H ⊆ S` and `G ⊆ U` of a
concavelike payoff `F`, if `min_{a ∈ H} F a b ≤ c` holds for every `b ∈ U`, then there exists a
finite probability distribution `w` on `H` whose bilinear expectation against every finite
probability distribution `v` on `G` is at most `c`. -/
theorem finite_minimax_le {F : α → β → ℝ} {S : Set α} {U : Set β}
    (hconc : IsConcavelikeOn F S U)
    {H : Finset α} (hHne : H.Nonempty) (hHS : (H : Set α) ⊆ S)
    {G : Finset β} (hGne : G.Nonempty) (hGU : (G : Set β) ⊆ U)
    {c : ℝ} (hc : ∀ b ∈ U, ∃ a ∈ H, F a b ≤ c) :
    ∃ w : α → ℝ, (∀ a ∈ H, 0 ≤ w a) ∧ ∑ a ∈ H, w a = 1 ∧
      ∀ v : β → ℝ, (∀ b ∈ G, 0 ≤ v b) → ∑ b ∈ G, v b = 1 →
        ∑ a ∈ H, ∑ b ∈ G, w a * v b * F a b ≤ c := by
  classical
  have : Nonempty H := hHne.to_subtype
  obtain ⟨p, hp⟩ :=
    Convexity.StdSimplex.exists_forall_sum_le_of_forall_exists_sum_le
      (fun (a : H) (b : G) ↦ F a.1 b.1) (c := c) fun q ↦ by
        let v : β → ℝ := fun b ↦ if hb : b ∈ G then q.weights ⟨b, hb⟩ else 0
        have hv0 : ∀ b ∈ G, 0 ≤ v b := fun b hb ↦ by
          simpa only [v, hb, ↓reduceDIte] using q.weights_nonneg ⟨b, hb⟩
        have hv1 : ∑ b ∈ G, v b = 1 := by
          rw [← Finset.sum_coe_sort G]
          refine (sum_congr rfl fun b _ ↦ ?_).trans q.total_of_fintype
          simp only [v, b.2, ↓reduceDIte]
        obtain ⟨b₀, hb₀U, hb₀⟩ := hconc G hGne hGU v hv0 hv1
        obtain ⟨a₀, ha₀H, ha₀c⟩ := hc b₀ hb₀U
        refine ⟨⟨a₀, ha₀H⟩, ?_⟩
        have hsum : ∑ b : G, q.weights b * F a₀ b.1 = ∑ b ∈ G, v b * F a₀ b := by
          rw [← Finset.sum_coe_sort G]
          exact sum_congr rfl fun b _ ↦ by simp only [v, b.2, ↓reduceDIte]
        rw [hsum]
        exact (hb₀ a₀ (hHS ha₀H)).trans ha₀c
  let w : α → ℝ := fun a ↦ if ha : a ∈ H then p.weights ⟨a, ha⟩ else 0
  have hw0 : ∀ a ∈ H, 0 ≤ w a := fun a ha ↦ by
    simpa only [w, ha, ↓reduceDIte] using p.weights_nonneg ⟨a, ha⟩
  have hw1 : ∑ a ∈ H, w a = 1 := by
    rw [← Finset.sum_coe_sort H]
    refine (sum_congr rfl fun a _ ↦ ?_).trans p.total_of_fintype
    simp only [w, a.2, ↓reduceDIte]
  have hw_col : ∀ b ∈ G, ∑ a ∈ H, w a * F a b ≤ c := fun b hb ↦ by
    rw [← Finset.sum_coe_sort H]
    refine (le_of_eq (sum_congr rfl fun a _ ↦ ?_)).trans (hp ⟨b, hb⟩)
    simp only [w, a.2, ↓reduceDIte]
  refine ⟨w, hw0, hw1, fun v hv0 hv1 ↦ ?_⟩
  calc ∑ a ∈ H, ∑ b ∈ G, w a * v b * F a b
      = ∑ b ∈ G, v b * ∑ a ∈ H, w a * F a b := by
        rw [sum_comm]
        refine sum_congr rfl fun b _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun a _ ↦ by ring
    _ ≤ ∑ b ∈ G, v b * c :=
        sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left (hw_col b hb) (hv0 b hb)
    _ = c := by rw [← sum_mul, hv1, one_mul]

/-- Semi-infinite minimax lemma: given a nonempty finite strategy subset `H ⊆ S` and a nonempty
compact set `U ⊆ β`, if `F` is convexlike on `S`, concavelike on `U`, and continuous on `U` for
every `a ∈ H`, then any uniform upper bound `c` on `min_{a ∈ H} F a b` across `b ∈ U` is achieved
uniformly on `U` by a single element `a₀ ∈ S`. -/
theorem exists_forall_le_of_finset_minimax [TopologicalSpace β]
    {F : α → β → ℝ} {S : Set α} {U : Set β}
    (hUcomp : IsCompact U) (hUne : U.Nonempty)
    (hconv : IsConvexlikeOn F S U) (hconc : IsConcavelikeOn F S U)
    {H : Finset α} (hHne : H.Nonempty) (hHS : (H : Set α) ⊆ S)
    (hcont : ∀ a ∈ H, ContinuousOn (F a) U)
    {c : ℝ} (hc : ∀ b ∈ U, ∃ a ∈ H, F a b ≤ c) :
    ∃ a₀ ∈ S, ∀ b ∈ U, F a₀ b ≤ c := by
  classical
  let Δ : Set (H → ℝ) := {x | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1}
  -- Step 1: For every `ε > 0`, find a probability vector `x ∈ Δ` beating `c + ε` on `U`.
  have hex_eps : ∀ ε : ℝ, 0 < ε →
      ∃ x ∈ Δ, ∀ b ∈ U, ∑ a : H, x a * F a.1 b ≤ c + ε := by
    intro ε hε
    have hnhds : ∀ b₀ : β, ∃ W : Set β, IsOpen W ∧ (b₀ ∈ U → b₀ ∈ W ∧
        ∀ b ∈ U ∩ W, ∀ a : H, F a.1 b < F a.1 b₀ + ε) := by
      intro b₀
      by_cases hb₀ : b₀ ∈ U
      · have hmem : {b : β | ∀ a : H, F a.1 b < F a.1 b₀ + ε} ∈ 𝓝[U] b₀ := by
          have hI : (⋂ a : H, {b : β | F a.1 b < F a.1 b₀ + ε}) ∈ 𝓝[U] b₀ := by
            rw [Filter.iInter_mem]
            intro a
            exact (hcont a.1 a.2 b₀ hb₀).eventually (gt_mem_nhds (by linarith))
          exact Filter.mem_of_superset hI fun b hb a ↦ Set.mem_iInter.mp hb a
        rw [mem_nhdsWithin] at hmem
        obtain ⟨W, hWopen, hb₀W, hWsub⟩ := hmem
        exact ⟨W, hWopen, fun _ ↦ ⟨hb₀W, fun b hb ↦ hWsub ⟨hb.2, hb.1⟩⟩⟩
      · exact ⟨univ, isOpen_univ, fun h ↦ absurd h hb₀⟩
    choose W hWopen hWprop using hnhds
    obtain ⟨Gset, hGsetU, hGfin, hGsetCover⟩ :=
      hUcomp.elim_finite_subcover_image (fun b _ ↦ hWopen b) fun b hb ↦
        mem_iUnion₂.mpr ⟨b, hb, (hWprop b hb).1⟩
    let G : Finset β := hGfin.toFinset
    have hGU : (G : Set β) ⊆ U := by simpa only [G, Set.Finite.coe_toFinset] using hGsetU
    have hGcover : ∀ b ∈ U, ∃ b₀ ∈ G, b ∈ W b₀ := fun b hb ↦ by
      obtain ⟨b₀, hb₀, hbW₀⟩ := mem_iUnion₂.mp (hGsetCover hb)
      exact ⟨b₀, hGfin.mem_toFinset.mpr hb₀, hbW₀⟩
    have hGne : G.Nonempty := by
      obtain ⟨b, hb⟩ := hUne
      obtain ⟨b₀, hb₀G, _⟩ := hGcover b hb
      exact ⟨b₀, hb₀G⟩
    obtain ⟨w, hw0, hw1, hw⟩ := finite_minimax_le hconc hHne hHS hGne hGU hc
    refine ⟨fun a : H ↦ w a.1, ⟨fun a ↦ hw0 a.1 a.2, ?_⟩, fun b hb ↦ ?_⟩
    · simpa only [Finset.sum_coe_sort H] using hw1
    · obtain ⟨b₀, hb₀G, hbW₀⟩ := hGcover b hb
      have hcol : ∑ a ∈ H, w a * F a b₀ ≤ c := by
        let v : β → ℝ := fun y ↦ if y = b₀ then 1 else 0
        have hv := hw v (fun y _ ↦ by simp only [v]; split_ifs <;> norm_num)
          (by simp [v, hb₀G])
        refine le_trans (le_of_eq ?_) hv
        refine sum_congr rfl fun a _ ↦ ?_
        simp [v, hb₀G]
      calc ∑ a : H, w a.1 * F a.1 b
          ≤ ∑ a : H, w a.1 * (F a.1 b₀ + ε) :=
            sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left ((hWprop b₀ (hGU hb₀G)).2 b ⟨hb, hbW₀⟩ a).le
                (hw0 a.1 a.2)
        _ = (∑ a ∈ H, w a * F a b₀) + (∑ a ∈ H, w a) * ε := by
            simp only [mul_add, sum_add_distrib, ← sum_mul]
            rw [Finset.sum_coe_sort H (fun a ↦ w a * F a b₀), Finset.sum_coe_sort H w]
        _ ≤ c + ε := by rw [hw1, one_mul]; linarith
  -- Step 2: Use compactness of the finite simplex `Δ` to pass from `c + 1/(n+1)` to `c`.
  have hcont_lin : ∀ g : H → ℝ, Continuous (fun x : H → ℝ ↦ ∑ a : H, x a * g a) := fun g ↦ by
    have : ∀ s : Finset H, Continuous (fun x : H → ℝ ↦ ∑ a ∈ s, x a * g a) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous fun _ : H → ℝ ↦ (0 : ℝ))
      | @insert a s ha ih =>
        have hstep : Continuous (fun x : H → ℝ ↦ x a * g a + ∑ b ∈ s, x b * g b) :=
          Continuous.add (Continuous.mul (continuous_apply a) continuous_const) ih
        simpa only [sum_insert ha] using hstep
    exact this Finset.univ
  have hΔ_closed : IsClosed Δ := by
    have hΔ_eq : Δ = (⋂ a : H, {x : H → ℝ | 0 ≤ x a}) ∩ {x : H → ℝ | ∑ a : H, x a = 1} := by
      ext x
      simp [Δ]
    rw [hΔ_eq]
    exact (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter <|
      isClosed_eq (by simpa only [mul_one] using hcont_lin (fun _ ↦ 1)) continuous_const
  have hΔ_comp : IsCompact Δ := by
    refine (isCompact_univ_pi fun _ : H ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      hΔ_closed fun x hx a _ ↦ ⟨hx.1 a, ?_⟩
    rw [← hx.2]
    exact single_le_sum (fun i _ ↦ hx.1 i) (mem_univ a)
  let C : ℕ → Set (H → ℝ) := fun n ↦
    Δ ∩ ⋂ b ∈ U, {x : H → ℝ | ∑ a : H, x a * F a.1 b ≤ c + 1 / (n + 1 : ℝ)}
  have hC_ne : ∀ n, (C n).Nonempty := fun n ↦ by
    obtain ⟨x, hxS, hxb⟩ := hex_eps (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨x, hxS, mem_iInter₂.mpr hxb⟩
  have hC_closed : ∀ n, IsClosed (C n) := fun n ↦
    hΔ_closed.inter <|
      isClosed_biInter fun b _ ↦ isClosed_le (hcont_lin fun a ↦ F a.1 b) continuous_const
  have hC_comp : ∀ n, IsCompact (C n) := fun n ↦
    hΔ_comp.of_isClosed_subset (hC_closed n) inter_subset_left
  have hC_step : ∀ n : ℕ, C (n + 1) ⊆ C n := fun n x hx ↦ by
    refine ⟨hx.1, mem_iInter₂.mpr fun b hb ↦ ?_⟩
    change ∑ a : H, x a * F a.1 b ≤ c + 1 / (n + 1 : ℝ)
    have hprev : ∑ a : H, x a * F a.1 b ≤ c + 1 / ((n + 1 : ℕ) + 1 : ℝ) :=
      mem_iInter₂.mp hx.2 b hb
    refine hprev.trans ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    gcongr
  obtain ⟨x₀, hx₀⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hC_step hC_ne (hC_comp 0)
      hC_closed
  have hx₀S : x₀ ∈ Δ := (mem_iInter.mp hx₀ 0).1
  have hx₀_le : ∀ b ∈ U, ∑ a : H, x₀ a * F a.1 b ≤ c := fun b hb ↦ by
    have hseq : ∀ n : ℕ, ∑ a : H, x₀ a * F a.1 b ≤ c + 1 / (n + 1 : ℝ) :=
      fun n ↦ mem_iInter₂.mp (mem_iInter.mp hx₀ n).2 b hb
    have htend : Tendsto (fun n : ℕ ↦ c + 1 / (n + 1 : ℝ)) atTop (𝓝 (c + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at htend
    exact ge_of_tendsto htend (Eventually.of_forall hseq)
  -- Step 3: Apply convexlikeness to obtain a single strategy `a₀ ∈ S`.
  let w₀ : α → ℝ := fun a ↦ if ha : a ∈ H then x₀ ⟨a, ha⟩ else 0
  have hw₀0 : ∀ a ∈ H, 0 ≤ w₀ a := fun a ha ↦ by
    simpa only [w₀, ha, ↓reduceDIte] using hx₀S.1 ⟨a, ha⟩
  have hw₀1 : ∑ a ∈ H, w₀ a = 1 := by
    rw [← Finset.sum_coe_sort H]
    refine (sum_congr rfl fun a _ ↦ ?_).trans hx₀S.2
    simp only [w₀, a.2, ↓reduceDIte]
  obtain ⟨a₀, ha₀S, ha₀⟩ := hconv H hHne hHS w₀ hw₀0 hw₀1
  refine ⟨a₀, ha₀S, fun b hb ↦ (ha₀ b hb).trans ?_⟩
  rw [← Finset.sum_coe_sort H]
  refine (le_of_eq (sum_congr rfl fun a _ ↦ ?_)).trans (hx₀_le b hb)
  simp only [w₀, a.2, ↓reduceDIte]

/-- For any nonempty `S` and nonempty compact `U`, if each `F a` (`a ∈ S`) is continuous on `U`
and `F` is uniformly bounded below on `S × U`, then `b ↦ ⨅ a : S, F a b` attains its maximum on
`U`. -/
theorem exists_isMaxOn_iInf [TopologicalSpace β]
    {F : α → β → ℝ} {S : Set α} {U : Set β}
    (hSne : S.Nonempty) (hUcomp : IsCompact U) (hUne : U.Nonempty)
    (hcont : ∀ a ∈ S, ContinuousOn (F a) U)
    (hbdd : ∃ B : ℝ, ∀ a ∈ S, ∀ b ∈ U, B ≤ F a b) :
    ∃ b₀ ∈ U, IsMaxOn (fun b ↦ ⨅ a : S, F a.1 b) U b₀ := by
  have : Nonempty S := hSne.to_subtype
  have : Nonempty U := hUne.to_subtype
  have : CompactSpace U := isCompact_iff_compactSpace.mp hUcomp
  obtain ⟨B, hB⟩ := hbdd
  have hbddBelow : ∀ b : U, BddBelow (range fun a : S ↦ F a.1 b.1) :=
    fun b ↦ ⟨B, by rintro _ ⟨a, rfl⟩; exact hB a.1 a.2 b.1 b.2⟩
  have hbddAbove : BddAbove (range fun b : U ↦ ⨅ a : S, F a.1 b.1) := by
    obtain ⟨a₀⟩ := ‹Nonempty S›
    obtain ⟨b₁, _, hb₁⟩ := hUcomp.exists_isMaxOn hUne (hcont a₀.1 a₀.2)
    refine ⟨F a₀.1 b₁, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact (ciInf_le (hbddBelow b) a₀).trans (isMaxOn_iff.mp hb₁ b.1 b.2)
  set M := ⨆ b : U, ⨅ a : S, F a.1 b.1
  let K : ℕ → Set U := fun n ↦ ⋂ a : S, {b : U | M - 1 / (n + 1 : ℝ) ≤ F a.1 b.1}
  have hK_closed : ∀ n, IsClosed (K n) := fun n ↦
    isClosed_iInter fun a ↦
      isClosed_le continuous_const (continuousOn_iff_continuous_domRestrict.mp (hcont a.1 a.2))
  have hK_ne : ∀ n, (K n).Nonempty := fun n ↦ by
    have hlt : M - 1 / (n + 1 : ℝ) < M := by
      have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
    obtain ⟨b, hb⟩ := exists_lt_of_lt_ciSup hlt
    exact ⟨b, mem_iInter.mpr fun a ↦ hb.le.trans (ciInf_le (hbddBelow b) a)⟩
  have hK_step : ∀ n : ℕ, K (n + 1) ⊆ K n := fun n b hb ↦
    mem_iInter.mpr fun a ↦ by
      change M - 1 / (n + 1 : ℝ) ≤ F a.1 b.1
      refine le_trans ?_ (mem_iInter.mp hb a)
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdiv : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
        gcongr
        linarith
      linarith
  obtain ⟨b₀, hb₀⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hK_step hK_ne
      (hK_closed 0).isCompact hK_closed
  refine ⟨b₀.1, b₀.2, isMaxOn_iff.mpr fun b hb ↦ ?_⟩
  refine (le_ciSup hbddAbove ⟨b, hb⟩).trans (le_ciInf fun a ↦ ?_)
  have hseq : ∀ n : ℕ, M - 1 / (n + 1 : ℝ) ≤ F a.1 b₀.1 :=
    fun n ↦ mem_iInter.mp (mem_iInter.mp hb₀ n) a
  have htend : Tendsto (fun n : ℕ ↦ M - 1 / (n + 1 : ℝ)) atTop (𝓝 (M - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at htend
  exact le_of_tendsto htend (Eventually.of_forall hseq)

/-- **Ky Fan's Minimax Theorem** (1953): Let `S : Set α` be nonempty, `U : Set β` be nonempty and
compact, and `F : α → β → ℝ` be convexlike on `S`, concavelike on `U`, continuous on `U` for each
`a ∈ S`, and uniformly bounded below on `S × U`. Then
`⨅ a : S, ⨆ b : U, F a b = ⨆ b : U, ⨅ a : S, F a b`. -/
theorem kyFan_minimax [TopologicalSpace β]
    {F : α → β → ℝ} {S : Set α} {U : Set β}
    (hSne : S.Nonempty) (hUcomp : IsCompact U) (hUne : U.Nonempty)
    (hconv : IsConvexlikeOn F S U) (hconc : IsConcavelikeOn F S U)
    (hcont : ∀ a ∈ S, ContinuousOn (F a) U)
    (hbdd : ∃ B : ℝ, ∀ a ∈ S, ∀ b ∈ U, B ≤ F a b) :
    (⨅ a : S, ⨆ b : U, F a.1 b.1) = ⨆ b : U, ⨅ a : S, F a.1 b.1 := by
  classical
  have : Nonempty S := hSne.to_subtype
  have : Nonempty U := hUne.to_subtype
  obtain ⟨B, hB⟩ := hbdd
  have hbddBelow_inf : ∀ b : U, BddBelow (range fun a : S ↦ F a.1 b.1) :=
    fun b ↦ ⟨B, by rintro _ ⟨a, rfl⟩; exact hB a.1 a.2 b.1 b.2⟩
  have hbddAbove_sup : ∀ a : S, BddAbove (range fun b : U ↦ F a.1 b.1) := fun a ↦ by
    obtain ⟨b₀, _, hb₀⟩ := hUcomp.exists_isMaxOn hUne (hcont a.1 a.2)
    exact ⟨F a.1 b₀, by rintro _ ⟨b, rfl⟩; exact isMaxOn_iff.mp hb₀ b.1 b.2⟩
  have hbddBelow_sup : BddBelow (range fun a : S ↦ ⨆ b : U, F a.1 b.1) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨a, rfl⟩
    obtain ⟨b₀⟩ := ‹Nonempty U›
    exact (hB a.1 a.2 b₀.1 b₀.2).trans (le_ciSup (hbddAbove_sup a) b₀)
  have hbddAbove_inf : BddAbove (range fun b : U ↦ ⨅ a : S, F a.1 b.1) := by
    obtain ⟨a₀⟩ := ‹Nonempty S›
    obtain ⟨M, hM⟩ := hbddAbove_sup a₀
    refine ⟨M, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact (ciInf_le (hbddBelow_inf b) a₀).trans (hM ⟨b, rfl⟩)
  refine le_antisymm ?_ ?_
  · -- Hard direction: `inf_a sup_b F a b ≤ sup_b inf_a F a b` via finite intersection on `U`.
    set v := ⨆ b : U, ⨅ a : S, F a.1 b.1
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    -- Work directly on the compact subtype `U` so no `T2Space β` assumption is required.
    let A' : S → Set U := fun a ↦ {b : U | c ≤ F a.1 b.1}
    have hA'closed : ∀ a : S, IsClosed (A' a) := fun a ↦
      isClosed_le continuous_const (continuousOn_iff_continuous_domRestrict.mp (hcont a.1 a.2))
    have hA'empty : ⋂ a : S, A' a = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro b hb
      have hle : c ≤ ⨅ a : S, F a.1 b.1 := le_ciInf fun a ↦ mem_iInter.mp hb a
      have hvle : ⨅ a : S, F a.1 b.1 ≤ v := le_ciSup hbddAbove_inf b
      linarith
    have hUuniv : IsCompact (Set.univ : Set U) :=
      (isCompact_iff_compactSpace.mp hUcomp).isCompact_univ
    obtain ⟨t, ht⟩ := hUuniv.elim_finite_subfamily_closed A' hA'closed (by simp [hA'empty])
    obtain ⟨a_def⟩ := ‹Nonempty S›
    let t' : Finset S := insert a_def t
    let H : Finset α := t'.image Subtype.val
    have hHne : H.Nonempty := ⟨a_def.1, mem_image_of_mem _ (mem_insert_self a_def t)⟩
    have hHS : (H : Set α) ⊆ S := by
      intro a ha
      obtain ⟨s, _, rfl⟩ := mem_image.mp (mem_coe.mp ha)
      exact s.2
    have hmin : ∀ b ∈ U, ∃ a ∈ H, F a b ≤ c := by
      intro b hb
      by_contra! hgt
      have hmem : (⟨b, hb⟩ : U) ∈ ⋂ a ∈ t, A' a :=
        mem_iInter₂.mpr fun a ha ↦
          (hgt a.1 (mem_image_of_mem _ (mem_insert_of_mem ha))).le
      exact Set.disjoint_left.mp ht (Set.mem_univ _) hmem
    obtain ⟨a₀, ha₀S, ha₀⟩ :=
      exists_forall_le_of_finset_minimax hUcomp hUne hconv hconc hHne hHS
        (fun a ha ↦ hcont a (hHS ha)) hmin
    have hsup_le : (⨆ b : U, F a₀ b.1) ≤ c := ciSup_le fun b ↦ ha₀ b.1 b.2
    exact (ciInf_le hbddBelow_sup ⟨a₀, ha₀S⟩).trans hsup_le
  · -- Easy direction (weak minimax duality): `sup_b inf_a F a b ≤ inf_a sup_b F a b`.
    refine ciSup_le fun b ↦ le_ciInf fun a ↦ ?_
    exact (ciInf_le (hbddBelow_inf b) a).trans (le_ciSup (hbddAbove_sup a) b)

end Minimax

-- Non-vacuity check on matching pennies over `[0, 1] × [0, 1]` (zero saddle value at `(1/2, 1/2)`).
example :
    (⨅ a : Set.Icc (0 : ℝ) 1, ⨆ b : Set.Icc (0 : ℝ) 1, (2 * a.1 - 1) * (2 * b.1 - 1)) =
      ⨆ b : Set.Icc (0 : ℝ) 1, ⨅ a : Set.Icc (0 : ℝ) 1, (2 * a.1 - 1) * (2 * b.1 - 1) := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr zero_le_one
  refine kyFan_minimax (F := fun a b : ℝ ↦ (2 * a - 1) * (2 * b - 1))
    hne isCompact_Icc hne ?_ ?_ ?_ ⟨-1, ?_⟩
  · refine IsConvexlikeOn.of_pair fun a₁ ha₁ a₂ ha₂ t ht0 ht1 ↦ ?_
    refine ⟨t * a₁ + (1 - t) * a₂, (convex_Icc 0 1) ha₁ ha₂ ht0 (by linarith) (by ring),
      fun b _ ↦ le_of_eq (by ring)⟩
  · refine IsConcavelikeOn.of_pair fun b₁ hb₁ b₂ hb₂ t ht0 ht1 ↦ ?_
    refine ⟨t * b₁ + (1 - t) * b₂, (convex_Icc 0 1) hb₁ hb₂ ht0 (by linarith) (by ring),
      fun a _ ↦ le_of_eq (by ring)⟩
  · intro a _
    fun_prop
  · intro a ha b hb
    nlinarith [ha.1, ha.2, hb.1, hb.2]

end PaperLib.Optimization
