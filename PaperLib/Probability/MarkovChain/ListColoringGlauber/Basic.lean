module

public import PaperLib.Combinatorics.SimpleGraph.DegenerateMixing
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.RelaxationTime

import PaperLib.Probability.MarkovChain.DisjointDecomposition
import Mathlib.Data.Fintype.Pi

/-!
# Proper List Colorings, Heat-Bath Glauber Operators, and Positive Semidefiniteness

Proper vertex list colorings (`PaperLib.SimpleGraph.IsProperListColoring`,
`PaperLib.SimpleGraph.ListColoring`), available colors (`PaperLib.SimpleGraph.availColors`),
single-vertex list recoloring (`PaperLib.SimpleGraph.ListColoring.recolor`), greedy
$(\deg + 1)$-existence and $(\deg + 2)$-nontriviality, the uniform equilibrium distribution
(`PaperLib.ProbabilityTheory.uniformListColoringDist`), single-site and global heat-bath Glauber
operators (`PaperLib.ProbabilityTheory.glauberSiteProj`,
`PaperLib.ProbabilityTheory.glauberSiteLaplacian`, `PaperLib.ProbabilityTheory.glauberSumProj`,
`PaperLib.ProbabilityTheory.glauberSumLaplacian`, `PaperLib.ProbabilityTheory.glauberMatrix`,
`PaperLib.ProbabilityTheory.glauberNormalizedLaplacian`), non-adjacent site commutation, and global
positive semidefiniteness and spectral nonnegativity
(`PaperLib.ProbabilityTheory.secondEigenvalueAbs_glauberMatrix`).

## Main definitions

* `PaperLib.SimpleGraph.IsProperListColoring`, `PaperLib.SimpleGraph.ListColoring`,
  `PaperLib.SimpleGraph.ListColoring.toColoring`, `PaperLib.SimpleGraph.availColors`,
  `PaperLib.SimpleGraph.ListColoring.recolor`: proper list colorings, available color sets, and
  single-vertex recoloring updates.
* `PaperLib.ProbabilityTheory.uniformListColoringDist`,
  `PaperLib.ProbabilityTheory.glauberSiteProj`, `PaperLib.ProbabilityTheory.glauberSiteFiberEquiv`,
  `PaperLib.ProbabilityTheory.glauberSiteLaplacian`, `PaperLib.ProbabilityTheory.glauberSumProj`,
  `PaperLib.ProbabilityTheory.glauberSumLaplacian`, `PaperLib.ProbabilityTheory.glauberMatrix`,
  `PaperLib.ProbabilityTheory.glauberNormalizedLaplacian`: uniform distribution and heat-bath
  Glauber projection and Laplacian matrices.

## Main results

* `PaperLib.SimpleGraph.card_listColoring_le_prod`,
  `PaperLib.SimpleGraph.nonempty_listColoring_of_degree_lt`,
  `PaperLib.SimpleGraph.nontrivial_listColoring_of_degree_add_two_le`: product cardinality bound,
  greedy $(\deg + 1)$-existence, and $(\deg + 2)$-nontriviality.
* `PaperLib.ProbabilityTheory.glauberSiteProj_comm_of_not_adj`,
  `PaperLib.ProbabilityTheory.glauberSiteLaplacian_comm_of_not_adj`,
  `PaperLib.ProbabilityTheory.l2Inner_glauberSiteLaplacian_nonneg_of_not_adj`: commutation and
  nonnegativity of non-adjacent single-site operators.
* `PaperLib.ProbabilityTheory.glauberNormalizedLaplacian_eq_smul_sum`,
  `PaperLib.ProbabilityTheory.isSymm_glauberMatrix`,
  `PaperLib.ProbabilityTheory.isStochasticMatrix_glauberMatrix`,
  `PaperLib.ProbabilityTheory.isReversibleMeasure_glauberMatrix`,
  `PaperLib.ProbabilityTheory.glauberMatrix_diag_pos`,
  `PaperLib.ProbabilityTheory.l2Inner_glauberMatrix_self_nonneg`,
  `PaperLib.ProbabilityTheory.nonneg_of_mem_spectrum_glauberMatrix`,
  `PaperLib.ProbabilityTheory.secondEigenvalueAbs_glauberMatrix`: symmetry, stochasticity,
  reversibility, diagonal positivity, positive semidefiniteness, and spectral nonnegativity of the
  global heat-bath Glauber chain.

## References

* M. Jerrum, *A very simple algorithm for estimating the number of $k$-colorings of a low-degree
  graph*, Random Structures & Algorithms 7 (1995), 157–165, doi:10.1002/rsa.3240070205.
* E. Vigoda, *Improved bounds for sampling colorings*, J. Math. Phys. 41 (2000), 1555–1569,
  doi:10.1063/1.533196.
* M. Dyer and A. Frieze, *Randomly coloring graphs with lower bounds on girth and maximum degree*,
  Random Structures & Algorithms 23 (2003), 167–178, doi:10.1002/rsa.10087.
* D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times*, AMS, 2008,
  doi:10.1090/mbk/058.
* N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley, 2000, doi:10.1002/0471722154.

## Tags

Markov chain, Glauber dynamics, list coloring, heat-bath dynamics, positive semidefinite
-/

public section

open scoped BigOperators Matrix Finset
open Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Proper list colorings, available colors, and greedy existence -/

section ListColoringBase
variable {V C : Type*}

/-- Unbundled proper list coloring predicate: `∀ v, x v ∈ L v` and `G.IsProperColoring x`. -/
@[expose] def IsProperListColoring (G : SimpleGraph V) (L : V → Finset C) (x : V → C) : Prop :=
  (∀ v, x v ∈ L v) ∧ G.IsProperColoring x

lemma isProperListColoring_def (G : SimpleGraph V) (L : V → Finset C) (x : V → C) :
    IsProperListColoring G L x = ((∀ v, x v ∈ L v) ∧ G.IsProperColoring x) := by rfl

@[grind =] lemma isProperListColoring_iff {G : SimpleGraph V} {L : V → Finset C}
    {x : V → C} : IsProperListColoring G L x ↔ (∀ v, x v ∈ L v) ∧ G.IsProperColoring x := by rfl

/-- Every map satisfying `∀ v, x v ∈ L v` is a proper list coloring of `⊥`. -/
lemma isProperListColoring_bot {L : V → Finset C} {x : V → C} (hL : ∀ v, x v ∈ L v) :
    IsProperListColoring (⊥ : SimpleGraph V) L x := ⟨hL, isProperColoring_bot x⟩

/-- Passing to a spanning subgraph preserves `PaperLib.SimpleGraph.IsProperListColoring`. -/
lemma IsProperListColoring.mono_graph {G H : SimpleGraph V} {L : V → Finset C} {x : V → C}
    (hx : IsProperListColoring G L x) (hHG : H ≤ G) : IsProperListColoring H L x :=
  ⟨hx.1, hx.2.mono_graph hHG⟩

/-- Enlarging vertex palettes preserves `PaperLib.SimpleGraph.IsProperListColoring`. -/
lemma IsProperListColoring.mono_list {G : SimpleGraph V} {L₁ L₂ : V → Finset C} {x : V → C}
    (hx : IsProperListColoring G L₁ x) (hL : ∀ v, L₁ v ⊆ L₂ v) : IsProperListColoring G L₂ x :=
  ⟨fun v ↦ hL v (hx.1 v), hx.2⟩

/-- Single-vertex update lemma for `PaperLib.SimpleGraph.IsProperListColoring`. -/
lemma isProperListColoring_update [DecidableEq V] {G : SimpleGraph V} {L : V → Finset C}
    {x : V → C} (hx : IsProperListColoring G L x) (v : V) {a : C} (haL : a ∈ L v)
    (hadj : ∀ u, G.Adj v u → x u ≠ a) : IsProperListColoring G L (Function.update x v a) :=
  ⟨fun w ↦ by by_cases hw : w = v <;> simp [hw, haL, hx.1],
    isProperColoring_update_of_forall_adj_ne hx.2 v hadj⟩

/-- Bundled proper `L`-list coloring of a simple graph `G`. -/
@[ext] structure ListColoring (G : SimpleGraph V) (L : V → Finset C) : Type _ where
  /-- Underlying vertex coloring map `V → C`. -/
  val : V → C
  /-- Every vertex receives a color from its assigned palette `L v`. -/
  mem_list : ∀ v, val v ∈ L v
  /-- Adjacent vertices receive distinct colors. -/
  proper : G.IsProperColoring val

/-- Function coercion on `ListColoring G L`. -/
instance instCoeFunListColoring (G : SimpleGraph V) (L : V → Finset C) :
    CoeFun (ListColoring G L) (fun _ ↦ V → C) := ⟨ListColoring.val⟩

@[simp] lemma ListColoring.coe_mk {G : SimpleGraph V} {L : V → Finset C} (val : V → C)
    (hmem : ∀ v, val v ∈ L v) (hprop : G.IsProperColoring val) :
    ⇑(ListColoring.mk val hmem hprop) = val := rfl

@[simp] lemma ListColoring.mem_list_apply {G : SimpleGraph V} {L : V → Finset C}
    (x : ListColoring G L) (v : V) : x v ∈ L v := x.mem_list v

lemma ListColoring.adj_ne {G : SimpleGraph V} {L : V → Finset C} (x : ListColoring G L)
    {u v : V} (h : G.Adj u v) : x u ≠ x v := x.proper h

lemma ListColoring.isProperListColoring {G : SimpleGraph V} {L : V → Finset C}
    (x : ListColoring G L) : IsProperListColoring G L x := ⟨x.mem_list, x.proper⟩

/-- Forget palette constraints to obtain a bundled `G.Coloring C`. -/
def ListColoring.toColoring {G : SimpleGraph V} {L : V → Finset C}
    (x : ListColoring G L) : G.Coloring C := x.proper.toColoring

lemma ListColoring.toColoring_def {G : SimpleGraph V} {L : V → Finset C}
    (x : ListColoring G L) : x.toColoring = x.proper.toColoring := by rfl

@[simp, grind =] lemma ListColoring.coe_toColoring {G : SimpleGraph V} {L : V → Finset C}
    (x : ListColoring G L) : ⇑x.toColoring = ⇑x := by rfl

/-- Decidable equality on `ListColoring G L`. -/
instance instDecidableEqListColoring [Fintype V] [DecidableEq C]
    (G : SimpleGraph V) (L : V → Finset C) : DecidableEq (ListColoring G L) :=
  Function.Injective.decidableEq fun _ _ ↦ ListColoring.ext

/-- Finite-type instance on `ListColoring G L` via filtering `Fintype.piFinset L`. -/
instance instFintypeListColoring [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) : Fintype (ListColoring G L) :=
  let _ : DecidablePred (G.IsProperColoring (α := C)) :=
    fun c ↦ decidable_of_iff (∀ u v : V, G.Adj u v → c u ≠ c v) Iff.rfl
  Fintype.ofEquiv {x : V → C // x ∈ (Fintype.piFinset L).filter (fun y ↦ G.IsProperColoring y)}
    { toFun := fun x ↦ ⟨x.1, fun v ↦ Fintype.mem_piFinset.mp (mem_filter.mp x.2).1 v,
        (mem_filter.mp x.2).2⟩
      invFun := fun x ↦ ⟨x, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr x.mem_list, x.proper⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Product upper bound on the number of proper list colorings: `|\Omega(G, L)| ≤ ∏ v, |L v|`. -/
theorem card_listColoring_le_prod [Fintype V] (G : SimpleGraph V) (L : V → Finset C)
    [Fintype (ListColoring G L)] : Fintype.card (ListColoring G L) ≤ ∏ v : V, (L v).card := by
  classical
  let e : ListColoring G L ↪ {x : V → C // x ∈ Fintype.piFinset L} :=
    ⟨fun x ↦ ⟨x, Fintype.mem_piFinset.mpr x.mem_list⟩,
      fun _ _ h ↦ ListColoring.ext (congrArg Subtype.val h)⟩
  exact (Fintype.card_le_of_embedding e).trans_eq
    ((Fintype.card_coe _).trans (Fintype.card_piFinset L))

private def finsetSubEmb {S' S : Finset V} (hsub : S' ⊆ S) : S' ↪ S where
  toFun w := ⟨w.1, hsub w.2⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : S ↦ z.1) h)

private lemma degree_comap_finsetSubEmb_le {S : Finset V} {H : SimpleGraph S} [DecidableRel H.Adj]
    {S' : Finset V} (hsub : S' ⊆ S) (v : S') :
    (H.comap (finsetSubEmb hsub)).degree v ≤ H.degree (finsetSubEmb hsub v) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine (Finset.card_map (finsetSubEmb hsub)).symm.trans_le (card_le_card fun w hw ↦ ?_)
  rcases mem_map.mp hw with ⟨z, hz, rfl⟩
  exact (H.mem_neighborFinset _ _).mpr
    (((H.comap (finsetSubEmb hsub)).mem_neighborFinset _ _).mp hz)

end ListColoringBase

section AvailColorsAndRecolor
variable {V C : Type*} [Fintype V]

section AvailColors
variable [DecidableEq C]

/-- Available colors at vertex `v` under `x`: `L v \ (G.neighborFinset v).image x`. -/
def availColors (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (x : V → C) (v : V) : Finset C := L v \ (G.neighborFinset v).image x

lemma availColors_def (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (x : V → C) (v : V) : availColors G L x v = L v \ (G.neighborFinset v).image x := by rfl

@[grind =] lemma mem_availColors_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} {x : V → C} {v : V} {a : C} :
    a ∈ availColors G L x v ↔ a ∈ L v ∧ ∀ u, G.Adj v u → x u ≠ a := by simp [availColors_def]

lemma availColors_congr_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {x y : V → C} {v : V} (h : ∀ u, G.Adj v u → x u = y u) :
    availColors G L x v = availColors G L y v := by
  ext a; simp only [mem_availColors_iff]
  exact and_congr_right' (forall_congr' fun u ↦ imp_congr_right fun hadj ↦ by rw [h u hadj])

@[simp, grind =] lemma availColors_update_same [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : V → Finset C) (x : V → C) (v : V) (a : C) :
    availColors G L (Function.update x v a) v = availColors G L x v :=
  availColors_congr_of_adj fun _ hadj ↦ Function.update_of_ne hadj.ne.symm a x

lemma ListColoring.self_mem_availColors {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} (x : ListColoring G L) (v : V) : x v ∈ availColors G L x v :=
  mem_availColors_iff.mpr ⟨x.mem_list v, fun _ hadj ↦ (x.adj_ne hadj).symm⟩

lemma ListColoring.availColors_nonempty {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} (x : ListColoring G L) (v : V) : (availColors G L x v).Nonempty :=
  ⟨x v, x.self_mem_availColors v⟩

lemma ListColoring.one_le_card_availColors {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} (x : ListColoring G L) (v : V) : 1 ≤ (availColors G L x v).card :=
  Finset.one_le_card.mpr (x.availColors_nonempty v)

lemma ListColoring.card_availColors_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} (x : ListColoring G L) (v : V) : 0 < (availColors G L x v).card :=
  x.one_le_card_availColors v

/-- Degree lower bound `(L v).card - G.degree v ≤ (availColors G L x v).card`. -/
theorem sub_degree_le_card_availColors (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset C) (x : V → C) (v : V) :
    (L v).card - G.degree v ≤ (availColors G L x v).card := by
  have himg := card_image_le (f := x).trans_eq (G.card_neighborFinset_eq_degree v)
  have hsdiff := le_card_sdiff ((G.neighborFinset v).image x) (L v); rw [availColors_def]; omega

/-- Subtraction-free `ℕ` slack bound on `(availColors G L x v).card`. -/
theorem le_card_availColors_of_add_degree_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} (x : V → C) {v : V} {s : ℕ} (hs : s + G.degree v ≤ (L v).card) :
    s ≤ (availColors G L x v).card := by have := sub_degree_le_card_availColors G L x v; omega

/-- Real slack bound on `((availColors G L x v).card : ℝ)`. -/
theorem le_card_availColors_real_of_add_degree_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} (x : V → C) {v : V} {s : ℝ}
    (hs : s + (G.degree v : ℝ) ≤ ((L v).card : ℝ)) : s ≤ ((availColors G L x v).card : ℝ) := by
  have himg : (((G.neighborFinset v).image x).card : ℝ) ≤ (G.degree v : ℝ) := by
    exact_mod_cast (card_image_le.trans_eq (G.card_neighborFinset_eq_degree v))
  have hsdiff : ((L v).card : ℝ) - (((G.neighborFinset v).image x).card : ℝ) ≤
      ((availColors G L x v).card : ℝ) := by
    have hnat := availColors_def G L x v ▸ le_card_sdiff ((G.neighborFinset v).image x) (L v)
    by_cases hle : ((G.neighborFinset v).image x).card ≤ (L v).card
    · exact_mod_cast hnat
    · push Not at hle
      linarith [show (0 : ℝ) ≤ ((availColors G L x v).card : ℝ) by positivity,
        show ((L v).card : ℝ) < (((G.neighborFinset v).image x).card : ℝ) by exact_mod_cast hle]
  linarith

/-- Single-vertex list recoloring of `x : ListColoring G L` at `v` to `a ∈ availColors G L x v`. -/
def ListColoring.recolor [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} (x : ListColoring G L) (v : V) (a : C) (ha : a ∈ availColors G L x v) :
    ListColoring G L :=
  ⟨Function.update x v a,
    (isProperListColoring_update x.isProperListColoring v (mem_availColors_iff.mp ha).1
      (mem_availColors_iff.mp ha).2).1,
    (isProperListColoring_update x.isProperListColoring v (mem_availColors_iff.mp ha).1
      (mem_availColors_iff.mp ha).2).2⟩

lemma ListColoring.recolor_def [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} (x : ListColoring G L) (v : V) (a : C) (ha : a ∈ availColors G L x v) :
    x.recolor v a ha = ⟨Function.update x v a,
      (isProperListColoring_update x.isProperListColoring v (mem_availColors_iff.mp ha).1
        (mem_availColors_iff.mp ha).2).1,
      (isProperListColoring_update x.isProperListColoring v (mem_availColors_iff.mp ha).1
        (mem_availColors_iff.mp ha).2).2⟩ := by rfl

@[simp, grind =] lemma ListColoring.coe_recolor [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset C} (x : ListColoring G L) (v : V) (a : C)
    (ha : a ∈ availColors G L x v) : ⇑(x.recolor v a ha) = Function.update (⇑x) v a := by rfl

@[simp, grind =] lemma ListColoring.recolor_same [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset C} (x : ListColoring G L) (v : V) (a : C)
    (ha : a ∈ availColors G L x v) : x.recolor v a ha v = a := by simp

lemma ListColoring.recolor_of_ne [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} (x : ListColoring G L) (v : V) (a : C) (ha : a ∈ availColors G L x v)
    {w : V} (hw : w ≠ v) : x.recolor v a ha w = x w := by simp [hw]

@[simp, grind =] lemma ListColoring.recolor_self_color [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset C} (x : ListColoring G L) (v : V)
    (ha : x v ∈ availColors G L x v) : x.recolor v (x v) ha = x := by ext w; simp

@[grind =] lemma ListColoring.availColors_recolor_same [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset C} (x : ListColoring G L) (v : V) (a : C)
    (ha : a ∈ availColors G L x v) :
    availColors G L (x.recolor v a ha) v = availColors G L x v := by simp

@[simp, grind =] lemma ListColoring.recolor_recolor_same [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset C} (x : ListColoring G L) (v : V) (a : C)
    (ha : a ∈ availColors G L x v) (b : C) (hb : b ∈ availColors G L (x.recolor v a ha) v) :
    (x.recolor v a ha).recolor v b hb = x.recolor v b (by simpa using hb) := by ext w; simp

end AvailColors

private lemma degree_comap_univ {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : (Finset.univ : Finset V)) :
    (G.comap (Function.Embedding.subtype _)).degree v = G.degree v.1 := by
  let H₀ := G.comap (Function.Embedding.subtype (· ∈ (Finset.univ : Finset V)))
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_bij (fun w _ ↦ w.1)
    (fun w hw ↦ (G.mem_neighborFinset _ _).mpr ((H₀.mem_neighborFinset _ _).mp hw))
    (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦
      ⟨⟨w, mem_univ w⟩, (H₀.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hw), rfl⟩

/-- Greedy existence on finite graphs: if `∀ v, G.degree v + 1 ≤ (L v).card`, then
`ListColoring G L` is nonempty. -/
theorem nonempty_listColoring_of_degree_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} (hL : ∀ v, G.degree v + 1 ≤ (L v).card) : Nonempty (ListColoring G L) := by
  classical
  have haux : ∀ n : ℕ, ∀ (S : Finset V) (H : SimpleGraph S) [DecidableRel H.Adj]
      (M : S → Finset C), S.card = n →
      (∀ v : S, H.degree v + 1 ≤ (M v).card) → Nonempty (ListColoring H M) := by
    intro n; induction n with
    | zero =>
      intro S H _ M hcard _
      have hE : IsEmpty S := Fintype.card_eq_zero_iff.mp ((Fintype.card_coe S).trans hcard)
      exact ⟨⟨isEmptyElim, fun v ↦ (hE.false v).elim, fun u ↦ (hE.false u).elim⟩⟩
    | succ m ih =>
      intro S H _ M hcard hM
      obtain ⟨u₀, hu₀⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
      let u : S := ⟨u₀, hu₀⟩
      have hsub : S.erase u₀ ⊆ S := erase_subset u₀ S
      let emb := finsetSubEmb hsub
      obtain ⟨x'⟩ := ih (S.erase u₀) (H.comap emb) (fun v ↦ M (emb v))
        (by rw [card_erase_of_mem hu₀]; omega) fun v ↦
          (Nat.add_le_add_right (degree_comap_finsetSubEmb_le hsub v) 1).trans (hM (emb v))
      obtain ⟨c₀, _⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) (hM u))
      let x₀ : S → C := fun w ↦ if hw : w.1 = u₀ then c₀ else x' ⟨w.1, mem_erase.mpr ⟨hw, w.2⟩⟩
      obtain ⟨a, ha⟩ : (availColors H M x₀ u).Nonempty := Finset.card_pos.mp
        (lt_of_lt_of_le Nat.one_pos
          (le_card_availColors_of_add_degree_le x₀ (by have := hM u; omega)))
      refine ⟨⟨Function.update x₀ u a, fun w ↦ ?_, fun {w₁ w₂} hadj ↦ ?_⟩⟩
      · by_cases hw : w = u
        · subst hw; simp [(mem_availColors_iff.mp ha).1]
        · have hw1 : w.1 ≠ u₀ := fun h ↦ hw (Subtype.ext h)
          simp only [Function.update_of_ne hw, x₀, hw1, ↓reduceDIte]
          have hm := x'.mem_list ⟨w.1, mem_erase.mpr ⟨hw1, w.2⟩⟩
          rwa [show emb ⟨w.1, mem_erase.mpr ⟨hw1, w.2⟩⟩ = w from Subtype.ext rfl] at hm
      · by_cases h₁ : w₁ = u <;> by_cases h₂ : w₂ = u
        · exact (H.irrefl (h₁ ▸ h₂ ▸ hadj)).elim
        · subst h₁; simp [h₂, ((mem_availColors_iff.mp ha).2 w₂ hadj).symm]
        · subst h₂; simp [h₁, (mem_availColors_iff.mp ha).2 w₁ hadj.symm]
        · have hw₁ : w₁.1 ≠ u₀ := fun h ↦ h₁ (Subtype.ext h)
          have hw₂ : w₂.1 ≠ u₀ := fun h ↦ h₂ (Subtype.ext h)
          simp only [Function.update_of_ne h₁, Function.update_of_ne h₂, x₀, hw₁, hw₂, ↓reduceDIte]
          exact x'.adj_ne (u := ⟨w₁.1, mem_erase.mpr ⟨hw₁, w₁.2⟩⟩)
            (v := ⟨w₂.1, mem_erase.mpr ⟨hw₂, w₂.2⟩⟩) hadj
  obtain ⟨y⟩ := haux (Finset.univ : Finset V).card Finset.univ
    (G.comap (Function.Embedding.subtype _)) (fun v ↦ L v.1) rfl
    fun v ↦ by rw [degree_comap_univ]; exact hL v.1
  exact ⟨⟨fun v ↦ y ⟨v, mem_univ v⟩, fun v ↦ y.mem_list ⟨v, mem_univ v⟩,
    fun {u v} hadj ↦ y.adj_ne (u := ⟨u, mem_univ u⟩) (v := ⟨v, mem_univ v⟩) hadj⟩⟩

/-- On a nonempty finite graph, `∀ v, G.degree v + 2 ≤ (L v).card` implies `Nontrivial`. -/
theorem nontrivial_listColoring_of_degree_add_two_le [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset C} (hL : ∀ v, G.degree v + 2 ≤ (L v).card) :
    Nontrivial (ListColoring G L) := by
  classical
  obtain ⟨x⟩ := nonempty_listColoring_of_degree_lt (G := G) (L := L) fun v ↦ by have := hL v; omega
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hcard : 2 ≤ (availColors G L x v₀).card :=
    le_card_availColors_of_add_degree_le x (by have := hL v₀; omega)
  obtain ⟨a, ha, hne⟩ := Finset.exists_mem_ne (lt_of_lt_of_le Nat.one_lt_two hcard) (x v₀)
  exact ⟨x, x.recolor v₀ a ha, fun heq ↦ hne (by simpa using (congrArg (fun y ↦ y v₀) heq).symm)⟩

end AvailColorsAndRecolor

end PaperLib.SimpleGraph

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory _root_.SimpleGraph PaperLib.SimpleGraph Matrix

/-! ### 2. Uniform list-coloring law and single-site heat-bath Glauber operators -/

section UniformAndSiteOperators
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)

/-- Uniform equilibrium distribution `μ(x) = 1 / |\Omega(G, L)|` on `ListColoring G L`. -/
noncomputable def uniformListColoringDist : ListColoring G L → ℝ :=
  fun _ ↦ 1 / (Fintype.card (ListColoring G L) : ℝ)

lemma uniformListColoringDist_def :
    uniformListColoringDist G L = fun _ ↦ 1 / (Fintype.card (ListColoring G L) : ℝ) := by rfl

@[grind =] lemma uniformListColoringDist_apply (x : ListColoring G L) :
    uniformListColoringDist G L x = 1 / (Fintype.card (ListColoring G L) : ℝ) := by rfl

lemma uniformListColoringDist_pos [Nonempty (ListColoring G L)] (x : ListColoring G L) :
    0 < uniformListColoringDist G L x := one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- `uniformListColoringDist G L` is a probability distribution when `ListColoring G L` is
nonempty. -/
theorem isProbDist_uniformListColoringDist [Nonempty (ListColoring G L)] :
    IsProbDist (uniformListColoringDist G L) :=
  ⟨fun x ↦ (uniformListColoringDist_pos G L x).le, by
    simp only [uniformListColoringDist_apply, sum_const, card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)⟩

@[simp, grind =] lemma inf'_uniformListColoringDist_eq [Nonempty (ListColoring G L)] :
    univ.inf' univ_nonempty (uniformListColoringDist G L) =
      1 / (Fintype.card (ListColoring G L) : ℝ) := inf'_const univ_nonempty _

lemma l2Inner_uniformListColoringDist_eq (f g : ListColoring G L → ℝ) :
    l2Inner (uniformListColoringDist G L) f g =
      (1 / (Fintype.card (ListColoring G L) : ℝ)) * ∑ x : ListColoring G L, f x * g x := by
  simp only [l2Inner_def, uniformListColoringDist_apply, ← mul_sum]

/-- Single-site heat-bath projection matrix `P_i` at vertex `i : V`. -/
noncomputable def glauberSiteProj (i : V) : Matrix (ListColoring G L) (ListColoring G L) ℝ :=
  Matrix.of fun (x y : ListColoring G L) ↦
    if ∀ j, j ≠ i → y j = x j then 1 / ((availColors G L x i).card : ℝ) else 0

lemma glauberSiteProj_def (i : V) :
    glauberSiteProj G L i = Matrix.of fun (x y : ListColoring G L) ↦
      if ∀ j, j ≠ i → y j = x j then 1 / ((availColors G L x i).card : ℝ) else 0 := by rfl

@[grind =] lemma glauberSiteProj_apply (i : V) (x y : ListColoring G L) :
    glauberSiteProj G L i x y =
      if ∀ j, j ≠ i → y j = x j then 1 / ((availColors G L x i).card : ℝ) else 0 := by rfl

/-- Bijection between `availColors G L x i` and `{y : ListColoring G L // ∀ j, j ≠ i → y j = x j}`.
-/
def glauberSiteFiberEquiv (x : ListColoring G L) (i : V) :
    availColors G L x i ≃ {y : ListColoring G L // ∀ j, j ≠ i → y j = x j} where
  toFun a := ⟨x.recolor i a.1 a.2, fun _ hj ↦ x.recolor_of_ne i a.1 a.2 hj⟩
  invFun y := ⟨y.1 i, by
    rw [← availColors_congr_of_adj (G := G) (L := L) (v := i) (fun u hadj ↦ y.2 u hadj.ne.symm)]
    exact y.1.self_mem_availColors i⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv y := Subtype.ext <| ListColoring.ext <| funext fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · rw [ListColoring.recolor_of_ne _ _ _ _ hji, (y.2 j hji).symm]

@[simp, grind =] lemma glauberSiteFiberEquiv_apply_coe (x : ListColoring G L) (i : V)
    (a : availColors G L x i) : (glauberSiteFiberEquiv G L x i a).1 = x.recolor i a.1 a.2 := by rfl

@[simp, grind =] lemma glauberSiteFiberEquiv_symm_apply_coe (x : ListColoring G L) (i : V)
    (y : {y : ListColoring G L // ∀ j, j ≠ i → y j = x j}) :
    ((glauberSiteFiberEquiv G L x i).symm y).1 = y.1 i := by rfl

/-- Pointwise conditional-averaging action of `glauberSiteProj G L i` on observables. -/
theorem glauberSiteProj_mulVec (i : V) (f : ListColoring G L → ℝ) (x : ListColoring G L) :
    (glauberSiteProj G L i *ᵥ f) x =
      (1 / ((availColors G L x i).card : ℝ)) *
        ∑ a : availColors G L x i, f (x.recolor i a.1 a.2) := by
  simp only [mulVec, dotProduct, glauberSiteProj_apply, ite_mul, zero_mul]
  rw [← sum_filter, ← sum_coe_sort (univ.filter fun y : ListColoring G L ↦ ∀ j, j ≠ i → y j = x j)]
  let e : availColors G L x i ≃
      {y : ListColoring G L // y ∈ univ.filter fun y ↦ ∀ j, j ≠ i → y j = x j} :=
    (glauberSiteFiberEquiv G L x i).trans
      (Equiv.subtypeEquivRight fun y ↦ by simp only [mem_filter, mem_univ, true_and])
  rw [← Equiv.sum_comp e, mul_sum]; exact sum_congr rfl fun _ _ ↦ rfl

/-- Every single-site projection `glauberSiteProj G L i` is symmetric. -/
theorem isSymm_glauberSiteProj (i : V) : (glauberSiteProj G L i).IsSymm := by
  ext x y; simp only [transpose_apply, glauberSiteProj_apply]
  split_ifs with hxy hyx hyx
  · rw [availColors_congr_of_adj (G := G) (L := L) (v := i) (fun u hadj ↦ hxy u hadj.ne.symm)]
  · exact (hyx fun j hj ↦ (hxy j hj).symm).elim
  · exact (hxy fun j hj ↦ (hyx j hj).symm).elim
  · rfl

/-- Every single-site projection `glauberSiteProj G L i` is row-stochastic. -/
theorem isStochasticMatrix_glauberSiteProj (i : V) :
    IsStochasticMatrix (glauberSiteProj G L i) := by
  refine ⟨fun x y ↦ by simp only [glauberSiteProj_apply]; split_ifs <;> positivity, fun x ↦ ?_⟩
  have h1 := glauberSiteProj_mulVec G L i (fun _ ↦ (1 : ℝ)) x
  simp only [mulVec, dotProduct, mul_one, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    at h1
  rw [h1, one_div_mul_cancel (Nat.cast_ne_zero.mpr (x.card_availColors_pos i).ne')]

/-- Every single-site projection satisfies detailed balance wrt `uniformListColoringDist G L`. -/
theorem isReversibleMeasure_glauberSiteProj (i : V) :
    IsReversibleMeasure (glauberSiteProj G L i) (uniformListColoringDist G L) := fun x y ↦ by
  simp only [uniformListColoringDist_apply, (isSymm_glauberSiteProj G L i).apply x y]

/-- Idempotence `P_i * P_i = P_i` of the single-site heat-bath projection. -/
@[simp, grind =] theorem glauberSiteProj_mul_self (i : V) :
    glauberSiteProj G L i * glauberSiteProj G L i = glauberSiteProj G L i := by
  ext x z
  have hact := glauberSiteProj_mulVec G L i (fun y ↦ glauberSiteProj G L i y z) x
  simp only [mulVec, dotProduct] at hact
  rw [Matrix.mul_apply, hact]
  have hconst (a : availColors G L x i) :
      glauberSiteProj G L i (x.recolor i a.1 a.2) z = glauberSiteProj G L i x z := by
    simp only [glauberSiteProj_apply, ListColoring.availColors_recolor_same]
    refine if_congr (forall_congr' fun j ↦ imp_congr_right fun hji ↦ ?_) rfl rfl
    rw [ListColoring.recolor_of_ne _ _ _ _ hji]
  have hne : ((availColors G L x i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (x.card_availColors_pos i).ne'
  simp_rw [hconst]
  rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hne,
    one_mul]

/-- Self-adjointness of `glauberSiteProj G L i` wrt `l2Inner (uniformListColoringDist G L)`. -/
theorem l2Inner_glauberSiteProj_left (i : V) (f g : ListColoring G L → ℝ) :
    l2Inner (uniformListColoringDist G L) (glauberSiteProj G L i *ᵥ f) g =
      l2Inner (uniformListColoringDist G L) f (glauberSiteProj G L i *ᵥ g) :=
  l2Inner_mulVec_eq (isReversibleMeasure_glauberSiteProj G L i) f g

/-- Projection norm identity `⟨P_i f, f⟩_μ = ⟨P_i f, P_i f⟩_μ`. -/
theorem l2Inner_glauberSiteProj_self_eq_sq (i : V) (f : ListColoring G L → ℝ) :
    l2Inner (uniformListColoringDist G L) (glauberSiteProj G L i *ᵥ f) f =
      l2Inner (uniformListColoringDist G L)
        (glauberSiteProj G L i *ᵥ f) (glauberSiteProj G L i *ᵥ f) := by
  rw [← l2Inner_glauberSiteProj_left G L i (glauberSiteProj G L i *ᵥ f) f, mulVec_mulVec,
    glauberSiteProj_mul_self]

/-- Single-site Glauber Laplacian `D_i = I - P_i`. -/
noncomputable def glauberSiteLaplacian (i : V) :
    Matrix (ListColoring G L) (ListColoring G L) ℝ := 1 - glauberSiteProj G L i

lemma glauberSiteLaplacian_def (i : V) :
    glauberSiteLaplacian G L i = 1 - glauberSiteProj G L i := by rfl

@[simp, grind =] lemma glauberSiteLaplacian_apply (i : V) (x y : ListColoring G L) :
    glauberSiteLaplacian G L i x y = (if x = y then 1 else 0) - glauberSiteProj G L i x y := by
  simp [glauberSiteLaplacian_def, Matrix.one_apply]

theorem glauberSiteLaplacian_mulVec (i : V) (f : ListColoring G L → ℝ) (x : ListColoring G L) :
    (glauberSiteLaplacian G L i *ᵥ f) x = f x - (glauberSiteProj G L i *ᵥ f) x := by
  simp [glauberSiteLaplacian_def, sub_mulVec]

theorem isSymm_glauberSiteLaplacian (i : V) : (glauberSiteLaplacian G L i).IsSymm :=
  isSymm_one.sub (isSymm_glauberSiteProj G L i)

@[simp, grind =] theorem glauberSiteLaplacian_mul_self (i : V) :
    glauberSiteLaplacian G L i * glauberSiteLaplacian G L i = glauberSiteLaplacian G L i := by
  rw [glauberSiteLaplacian_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one, glauberSiteProj_mul_self, sub_self, sub_zero]

@[simp, grind =] theorem glauberSiteProj_mul_glauberSiteLaplacian (i : V) :
    glauberSiteProj G L i * glauberSiteLaplacian G L i = 0 := by
  rw [glauberSiteLaplacian_def, Matrix.mul_sub, Matrix.mul_one, glauberSiteProj_mul_self, sub_self]

@[simp, grind =] theorem glauberSiteLaplacian_mul_glauberSiteProj (i : V) :
    glauberSiteLaplacian G L i * glauberSiteProj G L i = 0 := by
  rw [glauberSiteLaplacian_def, Matrix.sub_mul, Matrix.one_mul, glauberSiteProj_mul_self, sub_self]

/-- Self-adjointness of `glauberSiteLaplacian G L i` wrt `l2Inner (uniformListColoringDist G L)`. -/
theorem l2Inner_glauberSiteLaplacian_left (i : V) (f g : ListColoring G L → ℝ) :
    l2Inner (uniformListColoringDist G L) (glauberSiteLaplacian G L i *ᵥ f) g =
      l2Inner (uniformListColoringDist G L) f (glauberSiteLaplacian G L i *ᵥ g) := by
  simp only [glauberSiteLaplacian_def, sub_mulVec, one_mulVec]
  have hsub (a b c : ListColoring G L → ℝ) :
      l2Inner (uniformListColoringDist G L) (a - b) c =
        l2Inner (uniformListColoringDist G L) a c -
          l2Inner (uniformListColoringDist G L) b c := by
    simp only [l2Inner_def, Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib]
  rw [hsub, l2Inner_comm _ f (g - _), hsub, l2Inner_comm _ g f,
    l2Inner_glauberSiteProj_left, l2Inner_comm _ (glauberSiteProj G L i *ᵥ g) f]

/-- Laplacian projection norm identity `⟨D_i f, f⟩_μ = ⟨D_i f, D_i f⟩_μ`. -/
theorem l2Inner_glauberSiteLaplacian_self_eq_sq (i : V) (f : ListColoring G L → ℝ) :
    l2Inner (uniformListColoringDist G L) (glauberSiteLaplacian G L i *ᵥ f) f =
      l2Inner (uniformListColoringDist G L)
        (glauberSiteLaplacian G L i *ᵥ f) (glauberSiteLaplacian G L i *ᵥ f) := by
  rw [← l2Inner_glauberSiteLaplacian_left G L i (glauberSiteLaplacian G L i *ᵥ f) f,
    mulVec_mulVec, glauberSiteLaplacian_mul_self]

/-- Pythagorean decomposition `⟨f, f⟩_μ = ⟨P_i f, P_i f⟩_μ + ⟨D_i f, D_i f⟩_μ`. -/
theorem l2Inner_self_eq_add_glauberSiteProj_glauberSiteLaplacian (i : V)
    (f : ListColoring G L → ℝ) :
    l2Inner (uniformListColoringDist G L) f f =
      l2Inner (uniformListColoringDist G L)
          (glauberSiteProj G L i *ᵥ f) (glauberSiteProj G L i *ᵥ f) +
        l2Inner (uniformListColoringDist G L)
          (glauberSiteLaplacian G L i *ᵥ f) (glauberSiteLaplacian G L i *ᵥ f) := by
  rw [← l2Inner_glauberSiteProj_self_eq_sq, ← l2Inner_glauberSiteLaplacian_self_eq_sq,
    ← l2Inner_add_left]
  congr 1; ext x; simp [glauberSiteLaplacian_mulVec]

private lemma glauberSiteProj_mul_apply_of_not_adj {i j : V} (hij : i ≠ j) (hnadj : ¬ G.Adj i j)
    (x z : ListColoring G L) :
    (glauberSiteProj G L i * glauberSiteProj G L j) x z =
      if ∀ k, k ≠ i → k ≠ j → z k = x k then
        1 / (((availColors G L x i).card : ℝ) * ((availColors G L x j).card : ℝ))
      else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hxz
  · have hav_i : availColors G L z i = availColors G L x i :=
      availColors_congr_of_adj (G := G) (L := L) (v := i)
        fun u hadj ↦ hxz u hadj.ne.symm (fun huj ↦ hnadj (huj ▸ hadj))
    have hzi : z i ∈ availColors G L x i := hav_i ▸ z.self_mem_availColors i
    let y₀ : ListColoring G L := x.recolor i (z i) hzi
    have hy₀_av_j : availColors G L y₀ j = availColors G L x j :=
      availColors_congr_of_adj (G := G) (L := L) (v := j) fun u hadj ↦
        x.recolor_of_ne i (z i) hzi (fun hui ↦ hnadj (hui ▸ hadj.symm))
    rw [sum_eq_single y₀ (fun y _ hy ↦ ?_) (fun h ↦ (h (mem_univ y₀)).elim)]
    · have h1 : ∀ k, k ≠ i → y₀ k = x k := fun k hk ↦ x.recolor_of_ne i (z i) hzi hk
      have h2 : ∀ k, k ≠ j → z k = y₀ k := fun k hk ↦ by
        by_cases hki : k = i
        · subst hki; simp [y₀]
        · rw [ListColoring.recolor_of_ne _ _ _ _ hki, hxz k hki hk]
      rw [glauberSiteProj_apply, glauberSiteProj_apply]
      split_ifs; rw [hy₀_av_j, one_div_mul_one_div]
    · rw [glauberSiteProj_apply, glauberSiteProj_apply]
      split_ifs with h1 h2
      · exfalso; apply hy; ext k
        by_cases hki : k = i
        · subst hki; simpa [y₀] using (h2 k hij).symm
        · rw [h1 k hki, ListColoring.recolor_of_ne _ _ _ _ hki]
      all_goals ring
  · refine sum_eq_zero fun y _ ↦ ?_
    rw [glauberSiteProj_apply, glauberSiteProj_apply]
    split_ifs with h1 h2
    · exfalso; exact hxz fun k hki hkj ↦ (h2 k hkj).trans (h1 k hki)
    all_goals ring

/-- Non-adjacent distinct site projections commute: `P_i * P_j = P_j * P_i`. -/
theorem glauberSiteProj_comm_of_not_adj {i j : V} (hij : i ≠ j) (hnadj : ¬ G.Adj i j) :
    glauberSiteProj G L i * glauberSiteProj G L j =
      glauberSiteProj G L j * glauberSiteProj G L i := by
  ext x z
  rw [glauberSiteProj_mul_apply_of_not_adj G L hij hnadj,
    glauberSiteProj_mul_apply_of_not_adj G L hij.symm (fun h ↦ hnadj h.symm)]
  exact if_congr (forall_congr' fun _ ↦ ⟨fun h hkj hki ↦ h hki hkj, fun h hki hkj ↦ h hkj hki⟩)
    (by rw [mul_comm]) rfl

/-- Non-adjacent distinct site Laplacians commute: `D_i * D_j = D_j * D_i`. -/
theorem glauberSiteLaplacian_comm_of_not_adj {i j : V} (hij : i ≠ j) (hnadj : ¬ G.Adj i j) :
    glauberSiteLaplacian G L i * glauberSiteLaplacian G L j =
      glauberSiteLaplacian G L j * glauberSiteLaplacian G L i := by
  simp only [glauberSiteLaplacian_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, glauberSiteProj_comm_of_not_adj G L hij hnadj]
  ext x z; simp only [Matrix.sub_apply]; ring

/-- Nonnegative inner product `0 ≤ ⟨D_i f, D_j f⟩_μ` for non-adjacent distinct sites `i, j`. -/
theorem l2Inner_glauberSiteLaplacian_nonneg_of_not_adj {i j : V} (hij : i ≠ j)
    (hnadj : ¬ G.Adj i j) (f : ListColoring G L → ℝ) :
    0 ≤ l2Inner (uniformListColoringDist G L)
      (glauberSiteLaplacian G L i *ᵥ f) (glauberSiteLaplacian G L j *ᵥ f) := by
  have hi2 : glauberSiteLaplacian G L i *ᵥ (glauberSiteLaplacian G L i *ᵥ f) =
      glauberSiteLaplacian G L i *ᵥ f := by rw [mulVec_mulVec, glauberSiteLaplacian_mul_self]
  have hj2 : glauberSiteLaplacian G L j *ᵥ (glauberSiteLaplacian G L j *ᵥ f) =
      glauberSiteLaplacian G L j *ᵥ f := by rw [mulVec_mulVec, glauberSiteLaplacian_mul_self]
  have hv (g : ListColoring G L → ℝ) :
      glauberSiteLaplacian G L j *ᵥ (glauberSiteLaplacian G L i *ᵥ g) =
        glauberSiteLaplacian G L i *ᵥ (glauberSiteLaplacian G L j *ᵥ g) := by
    rw [mulVec_mulVec, mulVec_mulVec, glauberSiteLaplacian_comm_of_not_adj G L hij.symm
      (fun h ↦ hnadj h.symm)]
  have heq : l2Inner (uniformListColoringDist G L)
      (glauberSiteLaplacian G L i *ᵥ f) (glauberSiteLaplacian G L j *ᵥ f) =
    l2Inner (uniformListColoringDist G L)
      (glauberSiteLaplacian G L j *ᵥ (glauberSiteLaplacian G L i *ᵥ f))
      (glauberSiteLaplacian G L j *ᵥ (glauberSiteLaplacian G L i *ᵥ f)) := calc
    _ = l2Inner (uniformListColoringDist G L)
          (glauberSiteLaplacian G L i *ᵥ (glauberSiteLaplacian G L i *ᵥ f))
          (glauberSiteLaplacian G L j *ᵥ (glauberSiteLaplacian G L j *ᵥ f)) := by rw [hi2, hj2]
    _ = l2Inner (uniformListColoringDist G L) (glauberSiteLaplacian G L i *ᵥ f)
          (glauberSiteLaplacian G L i *ᵥ
            (glauberSiteLaplacian G L j *ᵥ (glauberSiteLaplacian G L j *ᵥ f))) :=
        l2Inner_glauberSiteLaplacian_left G L i _ _
    _ = l2Inner (uniformListColoringDist G L) (glauberSiteLaplacian G L i *ᵥ f)
          (glauberSiteLaplacian G L j *ᵥ
            (glauberSiteLaplacian G L j *ᵥ (glauberSiteLaplacian G L i *ᵥ f))) := by
        rw [← hv, ← hv f]
    _ = _ := by
        rw [l2Inner_comm, l2Inner_glauberSiteLaplacian_left G L j, l2Inner_comm]
  rw [heq]
  exact l2Inner_self_nonneg (fun _ ↦ by rw [uniformListColoringDist_apply]; positivity) _

/-! ### 3. Global Glauber sums, normalized Glauber chain, and positive semidefiniteness -/

/-- Unnormalized sum of site projections `P = ∑ i : V, P_i`. -/
noncomputable def glauberSumProj : Matrix (ListColoring G L) (ListColoring G L) ℝ :=
  ∑ i : V, glauberSiteProj G L i

lemma glauberSumProj_def : glauberSumProj G L = ∑ i : V, glauberSiteProj G L i := by rfl

@[simp, grind =] lemma glauberSumProj_apply (x y : ListColoring G L) :
    glauberSumProj G L x y = ∑ i : V, glauberSiteProj G L i x y :=
  Matrix.sum_apply x y univ (glauberSiteProj G L)

/-- Unnormalized sum of site Laplacians `D = ∑ i : V, D_i`. -/
noncomputable def glauberSumLaplacian : Matrix (ListColoring G L) (ListColoring G L) ℝ :=
  ∑ i : V, glauberSiteLaplacian G L i

lemma glauberSumLaplacian_def :
    glauberSumLaplacian G L = ∑ i : V, glauberSiteLaplacian G L i := by rfl

@[simp, grind =] lemma glauberSumLaplacian_apply (x y : ListColoring G L) :
    glauberSumLaplacian G L x y = ∑ i : V, glauberSiteLaplacian G L i x y :=
  Matrix.sum_apply x y univ (glauberSiteLaplacian G L)

/-- Normalized heat-bath Glauber transition matrix `P_{G, L} = (1 / |V|) • ∑ i, P_i`. -/
noncomputable def glauberMatrix : Matrix (ListColoring G L) (ListColoring G L) ℝ :=
  (1 / (Fintype.card V : ℝ)) • glauberSumProj G L

lemma glauberMatrix_def :
    glauberMatrix G L = (1 / (Fintype.card V : ℝ)) • glauberSumProj G L := by rfl

@[simp, grind =] lemma glauberMatrix_apply (x y : ListColoring G L) :
    glauberMatrix G L x y = (1 / (Fintype.card V : ℝ)) * ∑ i : V, glauberSiteProj G L i x y := by
  simp [glauberMatrix_def, glauberSumProj_apply]

/-- Normalized Glauber Laplacian `I - glauberMatrix G L`. -/
noncomputable def glauberNormalizedLaplacian : Matrix (ListColoring G L) (ListColoring G L) ℝ :=
  1 - glauberMatrix G L

lemma glauberNormalizedLaplacian_def :
    glauberNormalizedLaplacian G L = 1 - glauberMatrix G L := by rfl

@[simp, grind =] lemma glauberNormalizedLaplacian_apply (x y : ListColoring G L) :
    glauberNormalizedLaplacian G L x y = (if x = y then 1 else 0) - glauberMatrix G L x y := by
  simp [glauberNormalizedLaplacian_def, Matrix.one_apply]

/-- On nonempty `V`, `glauberNormalizedLaplacian = (1 / |V|) • glauberSumLaplacian`. -/
theorem glauberNormalizedLaplacian_eq_smul_sum [Nonempty V] :
    glauberNormalizedLaplacian G L = (1 / (Fintype.card V : ℝ)) • glauberSumLaplacian G L := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext x y; simp only [glauberNormalizedLaplacian_apply, Matrix.smul_apply,
    glauberSumLaplacian_apply, glauberSiteLaplacian_apply, glauberMatrix_apply, smul_eq_mul,
    sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sub]
  rw [← mul_assoc, one_div_mul_cancel hne, one_mul]

theorem isSymm_glauberMatrix : (glauberMatrix G L).IsSymm := by
  ext x y; simp only [transpose_apply, glauberMatrix_apply]
  exact congrArg _ (sum_congr rfl fun i _ ↦ (isSymm_glauberSiteProj G L i).apply x y)

/-- Row-stochasticity of `glauberMatrix G L` when `V` is nonempty. -/
theorem isStochasticMatrix_glauberMatrix [Nonempty V] : IsStochasticMatrix (glauberMatrix G L) :=
  ⟨fun x y ↦ by
    rw [glauberMatrix_apply]; exact mul_nonneg (by positivity)
      (sum_nonneg fun i _ ↦ (isStochasticMatrix_glauberSiteProj G L i).nonneg x y), fun x ↦ by
    simp only [glauberMatrix_apply, ← mul_sum]; rw [sum_comm]
    simp_rw [(isStochasticMatrix_glauberSiteProj G L _).row_sum x]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]⟩

theorem isReversibleMeasure_glauberMatrix :
    IsReversibleMeasure (glauberMatrix G L) (uniformListColoringDist G L) := fun x y ↦ by
  simp only [uniformListColoringDist_apply, (isSymm_glauberMatrix G L).apply x y]

/-- Every diagonal entry `glauberMatrix G L x x` is strictly positive when `V` is nonempty. -/
theorem glauberMatrix_diag_pos [Nonempty V] (x : ListColoring G L) :
    0 < glauberMatrix G L x x := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  rw [glauberMatrix_apply]
  refine mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (sum_pos' (fun i _ ↦ (isStochasticMatrix_glauberSiteProj G L i).nonneg x x)
      ⟨i₀, mem_univ i₀, ?_⟩)
  simp only [glauberSiteProj_apply, implies_true, ↓reduceIte]
  exact one_div_pos.mpr (Nat.cast_pos.mpr (x.card_availColors_pos i₀))

/-- Positive semidefiniteness `0 ≤ ⟨glauberMatrix G L *ᵥ f, f⟩_μ` in `ℓ²(μ)`. -/
theorem l2Inner_glauberMatrix_self_nonneg (f : ListColoring G L → ℝ) :
    0 ≤ l2Inner (uniformListColoringDist G L) (glauberMatrix G L *ᵥ f) f := by
  have hexp : glauberMatrix G L *ᵥ f =
      (1 / (Fintype.card V : ℝ)) • ∑ i : V, glauberSiteProj G L i *ᵥ f := by
    ext x; simp only [glauberMatrix_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, mul_sum, sum_mul]
    rw [sum_comm]; exact sum_congr rfl fun i _ ↦ sum_congr rfl fun y _ ↦ by ring
  rw [hexp, l2Inner_smul_left]; refine mul_nonneg (by positivity) ?_
  have hsum : l2Inner (uniformListColoringDist G L) (∑ i : V, glauberSiteProj G L i *ᵥ f) f =
      ∑ i : V, l2Inner (uniformListColoringDist G L) (glauberSiteProj G L i *ᵥ f) f := by
    simp only [l2Inner_def, Finset.sum_apply, sum_mul, mul_sum]; rw [sum_comm]
  rw [hsum]
  exact sum_nonneg fun i _ ↦ (l2Inner_glauberSiteProj_self_eq_sq G L i f).trans_ge
    (l2Inner_self_nonneg (fun _ ↦ by rw [uniformListColoringDist_apply]; positivity) _)

/-- Every real eigenvalue in `spectrum ℝ (glauberMatrix G L)` is nonnegative. -/
theorem nonneg_of_mem_spectrum_glauberMatrix [Nonempty (ListColoring G L)]
    {r : ℝ} (hr : r ∈ spectrum ℝ (glauberMatrix G L)) : 0 ≤ r :=
  nonneg_of_mem_spectrum_of_l2Inner_nonneg (uniformListColoringDist_pos G L)
    (fun f ↦ l2Inner_comm (uniformListColoringDist G L) f _ ▸
      l2Inner_glauberMatrix_self_nonneg G L f) hr

/-- For nonempty `V` and nonempty `ListColoring G L`, `secondEigenvalueAbs = secondEigenvalue`. -/
theorem secondEigenvalueAbs_glauberMatrix [Nonempty V] [Nonempty (ListColoring G L)] :
    (glauberMatrix G L).secondEigenvalueAbs = (glauberMatrix G L).secondEigenvalue := by
  have hP := isStochasticMatrix_glauberMatrix G L
  have hrev := isReversibleMeasure_glauberMatrix G L
  have hprob := isProbDist_uniformListColoringDist G L
  have hpos := uniformListColoringDist_pos G L
  by_cases hsub : Subsingleton (ListColoring G L)
  · have hgap := absSpectralGap_eq_spectralGap_of_l2Inner_nonneg hP hrev hprob hpos
      fun f ↦ l2Inner_comm (uniformListColoringDist G L) f _ ▸
        l2Inner_glauberMatrix_self_nonneg G L f
    rw [absSpectralGap_def, spectralGap_def] at hgap; linarith
  · have : Nontrivial (ListColoring G L) := not_subsingleton_iff_nontrivial.mp hsub
    exact secondEigenvalueAbs_eq_secondEigenvalue_of_spectrum_nonneg hP hrev hprob hpos
      fun _ hr ↦ nonneg_of_mem_spectrum_glauberMatrix G L hr

end UniformAndSiteOperators

end PaperLib.ProbabilityTheory
