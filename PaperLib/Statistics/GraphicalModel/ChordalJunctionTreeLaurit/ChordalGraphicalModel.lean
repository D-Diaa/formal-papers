module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.RunningIntersection
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.GraphicalModel.Gaussian
public import PaperLib.Probability.GraphicalModel.JunctionFactorization
public import PaperLib.Statistics.GraphicalModel.Core.HammersleyCliffordGibbs

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.TFAE
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chordal Graphs, Decomposable Graphical Models, Möbius-Quotient MLE, and Gaussian Precision

Unified combinatorial, information-theoretic, and statistical theory of chordal graphical models
under standard Lean axioms: chordal/PEO/simplicial/junction-tree/running-intersection equivalence
(`isChordal_perfectElimination_junctionTree_iff`), decomposable factorization, additive Shannon
entropy, and unique KL/MLE optimality (`decomposableGraphical_cliqueOverSeparator_mle`),
Dempster's precision-zero rule and Gaussian Markov equivalence
(`gaussianGraphical_precisionZero_iff_condIndep`), and concrete non-vacuity and sharpness witnesses.
-/

open MeasureTheory ProbabilityTheory InformationTheory Real TauCeti.Probability
open scoped BigOperators Matrix RealInnerProductSpace

public section

namespace PaperLib.Statistics.LauritzenHSICTukey

/-! ### 1. Chordal Equivalence, Perfect Elimination, and Running Intersection -/

section ChordalEquivalence

private lemma exists_sorted_equiv_vertexLength {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (o : V) :
    ∃ ord : Fin (Fintype.card V) ≃ V,
      ∀ ⦃i j : Fin (Fintype.card V)⦄, i ≤ j →
        T.vertexLength o (ord i) ≤ T.vertexLength o (ord j) := by
  classical
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  let e₀ := Fintype.equivFin V
  let score : V → ℕ := fun a ↦ Fintype.card V * T.vertexLength o a + (e₀ a).val
  have hinj : Function.Injective score := fun a b hab ↦ by
    have hmod : score a % Fintype.card V = score b % Fintype.card V := congrArg (· % _) hab
    simp only [score, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (e₀ a).isLt,
      Nat.mod_eq_of_lt (e₀ b).isLt] at hmod
    exact e₀.injective (Fin.ext hmod)
  let S := Finset.univ.image score
  let iso := S.orderIsoOfFin (by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ])
  let f : V → S := fun a ↦ ⟨score a, Finset.mem_image_of_mem score (Finset.mem_univ a)⟩
  let fEquiv : V ≃ S := Equiv.ofBijective f ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
    fun ⟨_, hm⟩ ↦ let ⟨a, _, ha⟩ := Finset.mem_image.mp hm; ⟨a, Subtype.ext ha⟩⟩
  refine ⟨iso.toEquiv.trans fEquiv.symm, fun i j hij ↦ ?_⟩
  have hdiv : score (fEquiv.symm (iso i)) / Fintype.card V ≤
      score (fEquiv.symm (iso j)) / Fintype.card V :=
    Nat.div_le_div_right (Subtype.coe_le_coe.mpr (by
      have h := iso.monotone hij
      rwa [← fEquiv.apply_symm_apply (iso i), ← fEquiv.apply_symm_apply (iso j)] at h))
  simpa only [Equiv.trans_apply, OrderIso.coe_toEquiv, score, Nat.mul_add_div hn,
    Nat.div_eq_of_lt (e₀ _).isLt, add_zero] using hdiv

/-- **Rooted tree ordering yields running intersection**: sorting nodes of any finite tree
decomposition `(T, bag)` by distance from a root yields `SimpleGraph.HasRunningIntersection`. -/
theorem exists_runningIntersection_of_isTreeDecomposition
    {V I : Type*} [Fintype I] {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}
    (hTD : G.IsTreeDecomposition T bag) :
    ∃ ord : Fin (Fintype.card I) ≃ I, SimpleGraph.HasRunningIntersection (bag ∘ ord) := by
  classical
  obtain ⟨o⟩ := hTD.isTree.connected.nonempty
  let _ : NeZero (Fintype.card I) := ⟨(Fintype.card_pos_iff.mpr ⟨o⟩).ne'⟩
  obtain ⟨ord, hmono⟩ := exists_sorted_equiv_vertexLength hTD.isTree o
  have hord0 : ord 0 = o := by
    have hle := hmono (Fin.zero_le (ord.symm o))
    rw [ord.apply_symm_apply, SimpleGraph.vertexLength_self] at hle
    exact hTD.isTree.vertexLength_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)
  refine ⟨ord, SimpleGraph.hasRunningIntersection_iff_forall_inter.mpr fun j hj ↦ ?_⟩
  have hne_o : ord j ≠ o := fun heq ↦ by
    have : j.val = 0 := by simpa using congrArg Fin.val (ord.injective (heq.trans hord0.symm))
    omega
  let p := hTD.isTree.treeParent o (ord j)
  have hlen_p : T.vertexLength o p < T.vertexLength o (ord j) := by
    have hp_eq := hTD.isTree.vertexLength_treeParent_add_one hne_o
    change T.vertexLength o p + 1 = T.vertexLength o (ord j) at hp_eq; omega
  have hs_lt : ord.symm p < j := by
    by_contra hnot; have hle := hmono (not_lt.mp hnot); rw [ord.apply_symm_apply] at hle
    exact absurd hle (not_le_of_gt hlen_p)
  refine ⟨ord.symm p, hs_lt, fun i hij v hv ↦ ?_⟩
  have hnot_anc : ¬ hTD.isTree.IsAncestor o (ord j) (ord i) := fun hanc ↦ by
    have hlt := hTD.isTree.vertexLength_lt_of_isAncestor_ne hanc (ord.injective.ne hij.ne).symm
    have hle := hmono hij.le; omega
  obtain ⟨w, hw_supp, hw_eq⟩ := (hTD.isTree.separates_sector_compl o (ord j))
    (hTD.isTree.self_mem_sector o (ord j))
    (by simpa [SimpleGraph.IsTree.mem_sector_iff] using hnot_anc)
    (hTD.isTree.uniquePath (ord j) (ord i))
  rw [Set.mem_singleton_iff.mp hw_eq] at hw_supp
  simpa [p] using hTD.inter_subset_of_mem_path
    (hTD.isTree.uniquePath_isPath (ord j) (ord i)) hw_supp hv

/-- **Unified chordal graph equivalence**: five-way equivalence between chordality, perfect
elimination orderings, hereditary simplicial vertices, maximal-clique junction trees, and
junction trees with the running intersection property. -/
theorem isChordal_perfectElimination_junctionTree_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    List.TFAE [
      G.IsChordal,
      ∃ σ : Fin (Fintype.card V) ≃ V, G.IsPerfectElimination σ,
      ∀ S : Set V, S.Nonempty → ∃ s : S, (G.induce S).IsSimplicial s,
      ∃ T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset},
        G.IsJunctionTree T (fun C ↦ (C.1 : Set V)),
      ∃ (T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset})
        (ord : Fin G.maximalCliquesFinset.card ≃
          {C : Finset V // C ∈ G.maximalCliquesFinset}),
        G.IsJunctionTree T (fun C ↦ (C.1 : Set V)) ∧
          SimpleGraph.HasRunningIntersection (fun i ↦ ((ord i).1 : Set V))] := by
  have hbase := SimpleGraph.tfae_isChordal (G := G)
  tfae_have 1 ↔ 2 := hbase.out 1 4; tfae_have 1 ↔ 3 := hbase.out 1 3
  tfae_have 1 ↔ 4 := G.isChordal_iff_exists_isJunctionTree_on_maximalCliques
  tfae_have 4 → 5 := by
    rintro ⟨T, hJT⟩
    obtain ⟨ord₀, hrip⟩ := exists_runningIntersection_of_isTreeDecomposition hJT.isTreeDecomposition
    let eCard := finCongr (Fintype.card_coe G.maximalCliquesFinset).symm
    refine ⟨T, eCard.trans ord₀, hJT, ?_⟩
    rw [SimpleGraph.hasRunningIntersection_iff_forall_inter] at hrip ⊢; intro j hj
    obtain ⟨s₀, hs₀j, hsub⟩ := hrip (eCard j) hj
    refine ⟨eCard.symm s₀, Fin.lt_def.mpr (Fin.lt_def.mp hs₀j), fun i hij ↦ ?_⟩
    have h := hsub (eCard i) (Fin.lt_def.mpr (Fin.lt_def.mp hij))
    dsimp only [Equiv.trans_apply] at *; rwa [eCard.apply_symm_apply]
  tfae_have 5 → 4 := fun ⟨T, _, hJT, _⟩ ↦ ⟨T, hJT⟩; tfae_finish

/-- Equivalence between chordality and a maximal-clique junction tree with running intersection. -/
theorem isChordal_iff_exists_isJunctionTree_runningIntersection
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsChordal ↔
      ∃ (T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset})
        (ord : Fin G.maximalCliquesFinset.card ≃
          {C : Finset V // C ∈ G.maximalCliquesFinset}),
        G.IsJunctionTree T (fun C ↦ (C.1 : Set V)) ∧
          SimpleGraph.HasRunningIntersection (fun i ↦ ((ord i).1 : Set V)) :=
  (isChordal_perfectElimination_junctionTree_iff G).out 1 5

end ChordalEquivalence

/-! ### 2. Separators, Marginals, Clique-over-Separator Factorizations, and MLE -/

section SeparatorsAndMarginals

variable {V : Type*}

/-- Finset-valued edge-bag separator assigning `bag i ∩ bag j` to `s(i, j)`. -/
@[expose] def edgeBagSepFinset {I : Type*} [DecidableEq V] (bag : I → Finset V)
    (e : Sym2 I) : Finset V :=
  Sym2.lift ⟨fun i j ↦ bag i ∩ bag j, fun _ _ ↦ Finset.inter_comm _ _⟩ e

/-- Definitional expansion of `edgeBagSepFinset`. -/
lemma edgeBagSepFinset_def {I : Type*} [DecidableEq V] (bag : I → Finset V) (e : Sym2 I) :
    edgeBagSepFinset bag e =
      Sym2.lift ⟨fun i j ↦ bag i ∩ bag j, fun _ _ ↦ Finset.inter_comm _ _⟩ e := rfl

/-- Evaluation of `edgeBagSepFinset` on an unordered pair `s(i, j)`. -/
@[simp, grind =]
theorem edgeBagSepFinset_mk {I : Type*} [DecidableEq V] (bag : I → Finset V) (i j : I) :
    edgeBagSepFinset bag s(i, j) = bag i ∩ bag j := rfl

/-- Coercion of `edgeBagSepFinset` to `Set V` coincides with `SimpleGraph.edgeBagSep`. -/
@[simp, grind =]
theorem coe_edgeBagSepFinset {I : Type*} [DecidableEq V] (bag : I → Finset V) (e : Sym2 I) :
    (edgeBagSepFinset bag e : Set V) = SimpleGraph.edgeBagSep (fun i ↦ (bag i : Set V)) e := by
  induction e using Sym2.ind with | _ i j => simp

/-- Any vertex in `edgeBagSepFinset bag e` lies in `bag i` for every endpoint `i ∈ e`. -/
theorem edgeBagSepFinset_subset_of_mem {I : Type*} [DecidableEq V] (bag : I → Finset V)
    {e : Sym2 I} {i : I} (hi : i ∈ e) : edgeBagSepFinset bag e ⊆ bag i := by
  rw [← Finset.coe_subset, coe_edgeBagSepFinset]; exact SimpleGraph.edgeBagSep_subset_of_mem hi

/-- Finset of distinct edge separators occurring in a junction tree `T`. -/
noncomputable def separatorFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}) : Finset (Finset V) := by
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  exact T.edgeFinset.image (edgeBagSepFinset Subtype.val)

/-- Definitional characterization of `separatorFinset T`. -/
lemma separatorFinset_def [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}) [Fintype T.edgeSet] :
    separatorFinset T = T.edgeFinset.image (edgeBagSepFinset Subtype.val) := by
  dsimp only [separatorFinset]; congr 1
  exact congrArg (@SimpleGraph.edgeFinset _ T) (Subsingleton.elim _ _)

/-- Membership in `separatorFinset T`. -/
@[grind =]
theorem mem_separatorFinset_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}} {S : Finset V} :
    S ∈ separatorFinset T ↔
      ∃ C₁ C₂ : {C : Finset V // C ∈ G.maximalCliquesFinset}, T.Adj C₁ C₂ ∧ C₁.1 ∩ C₂.1 = S := by
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  rw [separatorFinset_def, Finset.mem_image]
  refine ⟨?_, fun ⟨C₁, C₂, hadj, hS⟩ ↦
    ⟨s(C₁, C₂), T.mem_edgeFinset.mpr hadj, (edgeBagSepFinset_mk _ _ _).trans hS⟩⟩
  rintro ⟨e, he, rfl⟩
  induction e using Sym2.ind with
  | _ C₁ C₂ => exact ⟨C₁, C₂, T.mem_edgeFinset.mp he, (edgeBagSepFinset_mk _ _ _).symm⟩

/-- Every separator in `separatorFinset T` lies in some maximal clique and is a clique of `G`. -/
theorem isClique_of_mem_separatorFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}} {S : Finset V}
    (hS : S ∈ separatorFinset T) :
    ∃ C ∈ G.maximalCliquesFinset, S ⊆ C ∧ G.IsClique (S : Set V) := by
  obtain ⟨C₁, _, _, rfl⟩ := mem_separatorFinset_iff.mp hS
  exact ⟨C₁.1, C₁.2, Finset.inter_subset_left,
    (G.isClique_of_mem_maximalCliquesFinset C₁.2).subset (by simp)⟩

/-- Multiplicity `ν(S)` of a separator `S` as the number of edges of `T` realizing `S`. -/
noncomputable def separatorMultiplicity [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}) (S : Finset V) : ℕ := by
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  exact (T.edgeFinset.filter fun e ↦ edgeBagSepFinset Subtype.val e = S).card

/-- Definitional characterization of `separatorMultiplicity T S`. -/
lemma separatorMultiplicity_def [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}) [Fintype T.edgeSet]
    (S : Finset V) :
    separatorMultiplicity T S =
      (T.edgeFinset.filter fun e ↦ edgeBagSepFinset Subtype.val e = S).card := by
  dsimp only [separatorMultiplicity]; congr 2
  exact congrArg (@SimpleGraph.edgeFinset _ T) (Subsingleton.elim _ _)

/-- A separator `S` has positive multiplicity in `T` iff `S ∈ separatorFinset T`. -/
@[simp, grind =]
theorem separatorMultiplicity_pos_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}} {S : Finset V} :
    0 < separatorMultiplicity T S ↔ S ∈ separatorFinset T := by
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  rw [separatorMultiplicity_def, separatorFinset_def, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_image, eq_comm]

/-- Grouping an edge product over `T.edgeFinset` by distinct separators in `separatorFinset T`. -/
theorem prod_edgeFinset_eq_prod_separatorFinset {M : Type*} [CommMonoid M]
    [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}) [Fintype T.edgeSet]
    (f : Finset V → M) :
    (∏ e ∈ T.edgeFinset, f (edgeBagSepFinset Subtype.val e)) =
      ∏ S ∈ separatorFinset T, f S ^ separatorMultiplicity T S := by
  classical
  rw [separatorFinset_def, ← Finset.prod_fiberwise_of_maps_to (s := T.edgeFinset)
    (t := T.edgeFinset.image (edgeBagSepFinset Subtype.val)) (g := edgeBagSepFinset Subtype.val)
    (fun _ he ↦ Finset.mem_image_of_mem _ he) (fun e ↦ f (edgeBagSepFinset Subtype.val e))]
  refine Finset.prod_congr rfl fun S _ ↦ ?_
  rw [separatorMultiplicity_def,
    Finset.prod_congr rfl (fun _ he ↦ congrArg f (Finset.mem_filter.mp he).2), Finset.prod_const]

/-- Grouping an edge sum over `T.edgeFinset` by distinct separators in `separatorFinset T`. -/
theorem sum_edgeFinset_eq_sum_separatorFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}) [Fintype T.edgeSet]
    (g : Finset V → ℝ) :
    (∑ e ∈ T.edgeFinset, g (edgeBagSepFinset Subtype.val e)) =
      ∑ S ∈ separatorFinset T, (separatorMultiplicity T S : ℝ) * g S := by
  classical
  rw [separatorFinset_def, ← Finset.sum_fiberwise_of_maps_to (s := T.edgeFinset)
    (t := T.edgeFinset.image (edgeBagSepFinset Subtype.val)) (g := edgeBagSepFinset Subtype.val)
    (fun _ he ↦ Finset.mem_image_of_mem _ he) (fun e ↦ g (edgeBagSepFinset Subtype.val e))]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [separatorMultiplicity_def,
    Finset.sum_congr rfl (fun _ he ↦ congrArg g (Finset.mem_filter.mp he).2),
    Finset.sum_const, nsmul_eq_mul]

section MarginalAPI

variable [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]

/-- Marginal probability function of `p` on block `S : Finset V` at `y : ∀ v : S, α v.1`. -/
@[expose] noncomputable def restrictMarginal (p : (∀ v, α v) → ℝ) (S : Finset V)
    (y : ∀ v : S, α v.1) : ℝ := by
  classical exact ∑ x : ∀ v, α v, if (fun v : S ↦ x v.1) = y then p x else 0

/-- Definitional expansion of `restrictMarginal`. -/
lemma restrictMarginal_def (p : (∀ v, α v) → ℝ) (S : Finset V) (y : ∀ v : S, α v.1) :
    restrictMarginal p S y =
      (by classical exact ∑ x : ∀ v, α v, if (fun v : S ↦ x v.1) = y then p x else 0) := rfl

/-- Evaluating `restrictMarginal p S` on `x` restricted to `S` recovers `cylinderMarginal p S x`. -/
@[simp]
theorem restrictMarginal_restrict (p : (∀ v, α v) → ℝ) (S : Finset V) (x : ∀ v, α v) :
    restrictMarginal p S (fun v : S ↦ x v.1) = cylinderMarginal p (S : Set V) x := by
  classical
  rw [restrictMarginal_def, cylinderMarginal_eq_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have heq : (fun v : S ↦ z v.1) = (fun v : S ↦ x v.1) ↔ ∀ v ∈ (S : Set V), z v = x v := by
    simp only [funext_iff, Subtype.forall, Finset.mem_coe]
  split_ifs with h1 h2 h2
  exacts [rfl, absurd (heq.mp h1) h2, absurd (heq.mpr h2) h1, rfl]

/-- Nonnegativity of `restrictMarginal` for nonnegative `p`. -/
lemma restrictMarginal_nonneg {p : (∀ v, α v) → ℝ} (hp : ∀ x, 0 ≤ p x) (S : Finset V)
    (y : ∀ v : S, α v.1) : 0 ≤ restrictMarginal p S y := by
  classical
  rw [restrictMarginal_def]
  exact Finset.sum_nonneg fun x _ ↦ by split_ifs; exacts [hp x, le_rfl]

/-- Total sum of `restrictMarginal p S` over `∀ v : S, α v.1` equals `∑ x, p x`. -/
theorem sum_restrictMarginal_eq [DecidableEq V] (p : (∀ v, α v) → ℝ) (S : Finset V) :
    (∑ y : ∀ v : S, α v.1, restrictMarginal p S y) = ∑ x : ∀ v, α v, p x := by
  classical
  simp_rw [restrictMarginal_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun x _ ↦ ?_
  rw [Finset.sum_eq_single (fun v : S ↦ x v.1)]
  · simp
  · exact fun y _ hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hy
  · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim

/-- Every block restriction marginal of a discrete probability distribution is a probability
distribution. -/
theorem isProbDist_restrictMarginal [DecidableEq V] {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (S : Finset V) : IsProbDist (restrictMarginal p S) :=
  isProbDist_iff.mpr
    ⟨restrictMarginal_nonneg hp.nonneg S, (sum_restrictMarginal_eq p S).trans hp.sum_eq_one⟩

/-- Marginal Shannon entropy `H(X_S) = -∑_{x_S} p_S(x_S) log p_S(x_S)` on block `S : Finset V`. -/
@[expose] noncomputable def marginalEntropy [DecidableEq V] (p : (∀ v, α v) → ℝ)
    (S : Finset V) : ℝ :=
  ∑ y : ∀ v : S, α v.1, Real.negMulLog (restrictMarginal p S y)

/-- Definitional expansion of `marginalEntropy`. -/
lemma marginalEntropy_def [DecidableEq V] (p : (∀ v, α v) → ℝ) (S : Finset V) :
    marginalEntropy p S = ∑ y : ∀ v : S, α v.1, Real.negMulLog (restrictMarginal p S y) := rfl

/-- Explicit negated-log-sum formula for `marginalEntropy`. -/
theorem marginalEntropy_eq_neg_sum [DecidableEq V] (p : (∀ v, α v) → ℝ) (S : Finset V) :
    marginalEntropy p S =
      - ∑ y : ∀ v : S, α v.1, restrictMarginal p S y * Real.log (restrictMarginal p S y) := by
  rw [marginalEntropy_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by simp only [Real.negMulLog_def, neg_mul]

/-- Configuration-space expectation identity for `marginalEntropy`. -/
theorem marginalEntropy_eq_neg_sum_config [DecidableEq V] (p : (∀ v, α v) → ℝ) (S : Finset V) :
    marginalEntropy p S = - ∑ x : ∀ v, α v, p x * Real.log (cylinderMarginal p (S : Set V) x) := by
  classical
  rw [marginalEntropy_eq_neg_sum]; congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (∀ v, α v)))
    (t := (Finset.univ : Finset (∀ v : S, α v.1))) (g := fun x (v : S) ↦ x v.1)
    (fun _ _ ↦ Finset.mem_univ _) (fun x ↦ p x * Real.log (cylinderMarginal p (S : Set V) x))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [show (∑ x ∈ (Finset.univ : Finset (∀ v, α v)) with (fun v : S ↦ x v.1) = y,
        p x * Real.log (cylinderMarginal p (S : Set V) x)) =
      ∑ x ∈ (Finset.univ : Finset (∀ v, α v)) with (fun v : S ↦ x v.1) = y,
        p x * Real.log (restrictMarginal p S y) by
    exact Finset.sum_congr rfl fun x hx ↦ by rw [← (Finset.mem_filter.mp hx).2,
      restrictMarginal_restrict],
    ← Finset.sum_mul, Finset.sum_filter, restrictMarginal_def]
  congr 1; exact Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun x _ ↦ by
    split_ifs <;> rfl

/-- Connection between `marginalEntropy` and `InformationTheory.pmfShannonEntropyReal`. -/
theorem marginalEntropy_eq_pmfShannonEntropyReal [DecidableEq V] {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (S : Finset V) :
    marginalEntropy p S = pmfShannonEntropyReal (isProbDist_restrictMarginal hp S).toPMF := by
  rw [marginalEntropy_def, pmfShannonEntropyReal_def]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [(isProbDist_restrictMarginal hp S).toReal_toPMF_apply]

/-- Connection between `marginalEntropy` and `InformationTheory.shannonEntropyReal`. -/
theorem marginalEntropy_eq_shannonEntropyReal [DecidableEq V] {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (S : Finset V) :
    marginalEntropy p S =
      @shannonEntropyReal (∀ v : S, α v.1) _ ⊤
        (@PMF.toMeasure (∀ v : S, α v.1) ⊤ (isProbDist_restrictMarginal hp S).toPMF) := by
  let _ : MeasurableSpace (∀ v : S, α v.1) := ⊤
  rw [shannonEntropyReal_toMeasure, marginalEntropy_eq_pmfShannonEntropyReal hp S]

/-- Nonnegativity of `marginalEntropy` for any discrete probability distribution. -/
theorem marginalEntropy_nonneg [DecidableEq V] {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (S : Finset V) : 0 ≤ marginalEntropy p S := by
  rw [marginalEntropy_eq_pmfShannonEntropyReal hp S]; exact pmfShannonEntropyReal_nonneg _

omit [Fintype V] [∀ v, Fintype (α v)] in
/-- Exact relation between `shannonEntropyReal` of `configMeasure hp` and `-∑ x, p x log p x`. -/
theorem shannonEntropyReal_configMeasure_eq [Fintype (∀ v, α v)] {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) :
    @shannonEntropyReal (∀ v, α v) _ ⊤ (configMeasure hp) =
      - ∑ x : ∀ v, α v, p x * Real.log (p x) := by
  let _ : MeasurableSpace (∀ v, α v) := ⊤
  rw [configMeasure_def, shannonEntropyReal_toMeasure, pmfShannonEntropyReal_def,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by
    simp only [hp.toReal_toPMF_apply, Real.negMulLog_def, neg_mul]

/-- The closed-form clique-over-separator distribution over a junction tree `T` of `G`. -/
@[expose] noncomputable def cliqueOverSeparatorDist [DecidableEq V] (G : SimpleGraph V)
    (T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset})
    (p : (∀ v, α v) → ℝ) (x : ∀ v, α v) : ℝ :=
  (∏ C ∈ G.maximalCliquesFinset, cylinderMarginal p (C : Set V) x) /
    ∏ S ∈ separatorFinset T, (cylinderMarginal p (S : Set V) x) ^ separatorMultiplicity T S

/-- Evaluation formula for `cliqueOverSeparatorDist`. -/
@[simp, grind =]
theorem cliqueOverSeparatorDist_apply [DecidableEq V] (G : SimpleGraph V)
    (T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset})
    (p : (∀ v, α v) → ℝ) (x : ∀ v, α v) :
    cliqueOverSeparatorDist G T p x =
      (∏ C ∈ G.maximalCliquesFinset, cylinderMarginal p (C : Set V) x) /
        ∏ S ∈ separatorFinset T,
          (cylinderMarginal p (S : Set V) x) ^ separatorMultiplicity T S := rfl

/-- Unapplied definitional equality for `cliqueOverSeparatorDist`. -/
lemma cliqueOverSeparatorDist_def [DecidableEq V] (G : SimpleGraph V)
    (T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}) (p : (∀ v, α v) → ℝ) :
    cliqueOverSeparatorDist G T p = fun x ↦
      (∏ C ∈ G.maximalCliquesFinset, cylinderMarginal p (C : Set V) x) /
        ∏ S ∈ separatorFinset T,
          (cylinderMarginal p (S : Set V) x) ^ separatorMultiplicity T S := rfl

/-- Rewriting `cliqueOverSeparatorDist` with edge-indexed products over `T.edgeFinset`. -/
theorem cliqueOverSeparatorDist_eq_div_prod_edgeBagSep [DecidableEq V] (G : SimpleGraph V)
    (T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}) [Fintype T.edgeSet]
    (p : (∀ v, α v) → ℝ) (x : ∀ v, α v) :
    cliqueOverSeparatorDist G T p x =
      (∏ C ∈ G.maximalCliquesFinset, cylinderMarginal p (C : Set V) x) /
        ∏ e ∈ T.edgeFinset,
          cylinderMarginal p (SimpleGraph.edgeBagSep (fun C ↦ (C.1 : Set V)) e) x := by
  rw [cliqueOverSeparatorDist_apply]; congr 1
  rw [← prod_edgeFinset_eq_prod_separatorFinset T (fun S ↦ cylinderMarginal p (S : Set V) x)]
  exact Finset.prod_congr rfl fun e _ ↦ by rw [coe_edgeBagSepFinset]

/-- Strict positivity of `p` implies strict positivity of `cliqueOverSeparatorDist G T p`. -/
theorem cliqueOverSeparatorDist_pos [DecidableEq V] (G : SimpleGraph V)
    (T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset})
    {p : (∀ v, α v) → ℝ} (hpos : ∀ y, 0 < p y) (x : ∀ v, α v) :
    0 < cliqueOverSeparatorDist G T p x :=
  div_pos (Finset.prod_pos fun _ _ ↦ cylinderMarginal_pos_of_pos hpos _ x)
    (Finset.prod_pos fun _ _ ↦ pow_pos (cylinderMarginal_pos_of_pos hpos _ x) _)

end MarginalAPI

section FactorizationAndEntropy

variable {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)]

private lemma log_cliqueOverSeparatorDist (G : SimpleGraph V)
    (T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset})
    {p : (∀ v, α v) → ℝ} (hpos : ∀ y, 0 < p y) (x : ∀ v, α v) :
    Real.log (cliqueOverSeparatorDist G T p x) =
      (∑ C ∈ G.maximalCliquesFinset, Real.log (cylinderMarginal p (C : Set V) x)) -
        ∑ S ∈ separatorFinset T,
          (separatorMultiplicity T S : ℝ) * Real.log (cylinderMarginal p (S : Set V) x) := by
  have hnum : (∏ C ∈ G.maximalCliquesFinset, cylinderMarginal p (C : Set V) x) ≠ 0 :=
    (Finset.prod_pos fun _ _ ↦ cylinderMarginal_pos_of_pos hpos _ x).ne'
  have hden : (∏ S ∈ separatorFinset T,
      (cylinderMarginal p (S : Set V) x) ^ separatorMultiplicity T S) ≠ 0 :=
    (Finset.prod_pos fun _ _ ↦ pow_pos (cylinderMarginal_pos_of_pos hpos _ x) _).ne'
  rw [cliqueOverSeparatorDist_apply, Real.log_div hnum hden,
    Real.log_prod (f := fun C : Finset V ↦ cylinderMarginal p (C : Set V) x)
      fun C _ ↦ (cylinderMarginal_pos_of_pos hpos (C : Set V) x).ne',
    Real.log_prod (f := fun S : Finset V ↦
        (cylinderMarginal p (S : Set V) x) ^ separatorMultiplicity T S)
      fun S _ ↦ (pow_pos (cylinderMarginal_pos_of_pos hpos (S : Set V) x) _).ne']
  simp_rw [Real.log_pow]

/-- **Exact clique-over-separator factorization for global Markov distributions**. -/
theorem eq_cliqueOverSeparatorDist_of_isGlobalMarkov
    {G : SimpleGraph V} {T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}}
    (hJT : G.IsJunctionTree T (fun C ↦ (C.1 : Set V)))
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (hpos : ∀ y, 0 < p y)
    (hGM : IsGlobalMarkov G (configCondIndep hp)) (x : ∀ v, α v) :
    p x = cliqueOverSeparatorDist G T p x := by
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  rw [cliqueOverSeparatorDist_eq_div_prod_edgeBagSep]
  have hfac := hGM.eq_prod_bag_div_prod_edgeBagSep_of_isTreeDecomposition_of_pos
    hJT.isTreeDecomposition hp hpos x
  rwa [Finset.prod_coe_sort G.maximalCliquesFinset (fun C ↦ cylinderMarginal p (C : Set V) x)]
    at hfac

/-- **Additive Shannon entropy identity for decomposable graphical models**. -/
theorem shannonEntropyReal_decomposable_eq
    {G : SimpleGraph V} {T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}}
    (hJT : G.IsJunctionTree T (fun C ↦ (C.1 : Set V)))
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (hpos : ∀ x, 0 < p x)
    (hGM : IsGlobalMarkov G (configCondIndep hp)) :
    - ∑ x : ∀ v, α v, p x * Real.log (p x) =
      (∑ C ∈ G.maximalCliquesFinset, marginalEntropy p C) -
        ∑ S ∈ separatorFinset T, (separatorMultiplicity T S : ℝ) * marginalEntropy p S := by
  have hlog : ∀ x : ∀ v, α v, Real.log (p x) = Real.log (cliqueOverSeparatorDist G T p x) :=
    fun x ↦ congrArg Real.log (eq_cliqueOverSeparatorDist_of_isGlobalMarkov hJT hp hpos hGM x)
  have hsum : (∑ x : ∀ v, α v, p x * Real.log (p x)) =
      (∑ C ∈ G.maximalCliquesFinset,
        ∑ x : ∀ v, α v, p x * Real.log (cylinderMarginal p (C : Set V) x)) -
      ∑ S ∈ separatorFinset T, (separatorMultiplicity T S : ℝ) *
        ∑ x : ∀ v, α v, p x * Real.log (cylinderMarginal p (S : Set V) x) := by
    simp_rw [hlog, log_cliqueOverSeparatorDist G T hpos, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    · exact Finset.sum_comm
    · simp_rw [mul_left_comm (p _)]; exact Finset.sum_comm
  rw [hsum, neg_sub']
  simp only [marginalEntropy_eq_neg_sum_config, mul_neg, Finset.sum_neg_distrib]

/-- `InformationTheory.shannonEntropyReal` form of the decomposable entropy decomposition. -/
theorem shannonEntropyReal_configMeasure_decomposable_eq
    {G : SimpleGraph V} {T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}}
    (hJT : G.IsJunctionTree T (fun C ↦ (C.1 : Set V)))
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (hpos : ∀ x, 0 < p x)
    (hGM : IsGlobalMarkov G (configCondIndep hp)) :
    @shannonEntropyReal (∀ v, α v) _ ⊤ (configMeasure hp) =
      (∑ C ∈ G.maximalCliquesFinset, marginalEntropy p C) -
        ∑ S ∈ separatorFinset T, (separatorMultiplicity T S : ℝ) * marginalEntropy p S :=
  (shannonEntropyReal_configMeasure_eq hp).trans
    (shannonEntropyReal_decomposable_eq hJT hp hpos hGM)

end FactorizationAndEntropy

end SeparatorsAndMarginals

/-! ### 3. Junction-Tree Leaf Peeling, Marginal Matching, and Constrained KL / MLE -/

section LeafPeelingAndMLE

variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]

private noncomputable def restrictedBoxSum (f : (∀ v, α v) → ℝ) (W B : Set V)
    (x₀ x : ∀ v, α v) : ℝ := by
  classical exact ∑ y : ∀ v, α v,
    (if (∀ v ∈ B, y v = x v) ∧ (∀ v ∉ W, y v = x₀ v) then 1 else 0) * f y

private lemma restrictedBoxSum_univ (f : (∀ v, α v) → ℝ) (B : Set V) (x₀ x : ∀ v, α v) :
    restrictedBoxSum f Set.univ B x₀ x = cylinderMarginal f B x := by
  classical
  simp only [restrictedBoxSum, cylinderMarginal_def]
  exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp_all

private lemma restrictedBoxSum_self_of_dependsOn {f : (∀ v, α v) → ℝ} {B : Set V}
    (hf : DependsOn f B) (x₀ x : ∀ v, α v) : restrictedBoxSum f B B x₀ x = f x := by
  classical
  rw [restrictedBoxSum, Finset.sum_eq_single (patchConfig B x x₀)]
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd
        ⟨fun _ hv ↦ patchConfig_of_mem x x₀ hv, fun _ hv ↦ patchConfig_of_notMem x x₀ hv⟩ hn,
      one_mul]
    exact hf fun _ hv ↦ patchConfig_of_mem x x₀ hv
  · intro y _ hne; rw [ite_eq_right_iff.mpr fun ⟨hB, hBc⟩ ↦ absurd (funext fun v ↦ by
      by_cases hv : v ∈ B <;> [rw [hB v hv, patchConfig_of_mem x x₀ hv];
        rw [hBc v hv, patchConfig_of_notMem x x₀ hv]]) hne, zero_mul]
  · exact fun hm ↦ (hm (Finset.mem_univ _)).elim

private lemma restrictedBoxSum_tower (f : (∀ v, α v) → ℝ) {W₁ W₂ B₀ : Set V}
    (hBW₁ : B₀ ⊆ W₁) (x₀ x : ∀ v, α v) :
    restrictedBoxSum f W₂ B₀ x₀ x =
      restrictedBoxSum (fun z ↦ restrictedBoxSum f W₂ W₁ x₀ z) W₁ B₀ x₀ x := by
  classical
  simp only [restrictedBoxSum, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : (∀ v ∈ B₀, y v = x v) ∧ (∀ v ∉ W₂, y v = x₀ v)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hy hn), one_mul,
      Finset.sum_eq_single (patchConfig W₁ y x₀)]
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd
          ⟨fun v hv ↦ by rw [patchConfig_of_mem y x₀ (hBW₁ hv), hy.1 v hv],
            fun _ hv ↦ patchConfig_of_notMem y x₀ hv⟩ hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd
          ⟨fun _ hv ↦ (patchConfig_of_mem y x₀ hv).symm, hy.2⟩ hn), one_mul, one_mul]
    · intro z _ hne; split_ifs with h1 h2
      · exact absurd (funext fun v ↦ by
          by_cases hv : v ∈ W₁ <;> [rw [(h2.1 v hv).symm, patchConfig_of_mem y x₀ hv];
            rw [h1.2 v hv, patchConfig_of_notMem y x₀ hv]]) hne
      all_goals simp
    · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy), zero_mul]
    refine (Finset.sum_eq_zero fun z _ ↦ ?_).symm; split_ifs with h1 h2
    · exact absurd ⟨fun v hv ↦ (h2.1 v (hBW₁ hv)).trans (h1.1 v hv), h2.2⟩ hy
    all_goals simp

private lemma restrictedBoxSum_cylinderMarginal_eq
    (q : (∀ v, α v) → ℝ) {A B S : Set V} (hSA : S ⊆ A) (hSB : S ⊆ B) (hAB : A ∩ B ⊆ S)
    (x₀ z : ∀ v, α v) :
    restrictedBoxSum (cylinderMarginal q A) (A ∪ B) B x₀ z = cylinderMarginal q S z := by
  classical
  simp only [restrictedBoxSum, cylinderMarginal_def, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases huS : ∀ v ∈ S, u v = z v
  · let y₀ : ∀ v, α v := fun v ↦ if v ∈ B then z v else if v ∈ A then u v else x₀ v
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd huS hn), one_mul, Finset.sum_eq_single y₀]
    · split_ifs with h1 h2
      · simp
      · exact absurd (fun v hvA ↦ by
          by_cases hvB : v ∈ B <;> simp [y₀, hvB, hvA, fun h ↦ huS v (hAB ⟨hvA, h⟩)]) h2
      all_goals exact absurd ⟨fun _ hv ↦ by simp [y₀, hv], fun _ hv ↦ by
        simp only [Set.mem_union, not_or] at hv; simp [y₀, hv.1, hv.2]⟩ h1
    · intro y _ hne; split_ifs with h1 h2
      · exact absurd (funext fun v ↦ by
          by_cases hvB : v ∈ B <;> [simp [y₀, hvB, h1.1 v hvB];
            by_cases hvA : v ∈ A <;> [simp [y₀, hvB, hvA, (h2 v hvA).symm];
              simp [y₀, hvB, hvA, h1.2 v (by simp [hvA, hvB])]]]) hne
      all_goals simp
    · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huS), zero_mul]
    refine Finset.sum_eq_zero fun y _ ↦ ?_; split_ifs with h1 h2
    · exact absurd (fun v hvS ↦ (h2 v (hSA hvS)).trans (h1.1 v (hSB hvS))) huS
    all_goals simp

private lemma restrictedBoxSum_peel_step
    {g : (∀ v, α v) → ℝ} (q : (∀ v, α v) → ℝ) (hqpos : ∀ y, 0 < q y)
    {A B S : Set V} (hg : DependsOn g B) (hSA : S ⊆ A) (hSB : S ⊆ B) (hAB : A ∩ B ⊆ S)
    (x₀ z : ∀ v, α v) :
    restrictedBoxSum (fun y ↦ g y * (cylinderMarginal q A y / cylinderMarginal q S y))
      (A ∪ B) B x₀ z = g z := by
  classical
  rw [show restrictedBoxSum (fun y ↦ g y * (cylinderMarginal q A y / cylinderMarginal q S y))
      (A ∪ B) B x₀ z = (g z / cylinderMarginal q S z) *
        restrictedBoxSum (cylinderMarginal q A) (A ∪ B) B x₀ z by
      simp only [restrictedBoxSum, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with hy
      · rw [hg fun _ hvB ↦ hy.1 _ hvB,
          dependsOn_cylinderMarginal q S fun _ hvS ↦ hy.1 _ (hSB hvS)]; ring
      · ring,
    restrictedBoxSum_cylinderMarginal_eq q hSA hSB hAB x₀ z]
  exact div_mul_cancel₀ _ (cylinderMarginal_pos_of_pos hqpos S z).ne'

private lemma cylinderMarginal_subset_eq {r₁ r₂ : (∀ v, α v) → ℝ} {S C : Set V} (hSC : S ⊆ C)
    (heq : ∀ z, cylinderMarginal r₁ C z = cylinderMarginal r₂ C z) (x₀ x : ∀ v, α v) :
    cylinderMarginal r₁ S x = cylinderMarginal r₂ S x := by
  rw [← restrictedBoxSum_univ r₁ S x₀ x, ← restrictedBoxSum_univ r₂ S x₀ x,
    restrictedBoxSum_tower r₁ hSC x₀ x, restrictedBoxSum_tower r₂ hSC x₀ x]
  simp_rw [restrictedBoxSum_univ, heq]

private noncomputable def partialTreeDist {I : Type*} [DecidableEq I]
    {T : SimpleGraph I} (hT : T.IsTree) (bag : I → Set V) (q : (∀ v, α v) → ℝ)
    (o : I) (K : Finset I) (x : ∀ v, α v) : ℝ :=
  cylinderMarginal q (bag o) x *
    ∏ k ∈ K.erase o,
      cylinderMarginal q (bag k) x / cylinderMarginal q (bag (hT.treeParent o k) ∩ bag k) x

private lemma dependsOn_partialTreeDist {I : Type*} [DecidableEq I]
    {T : SimpleGraph I} (hT : T.IsTree) (bag : I → Set V) (q : (∀ v, α v) → ℝ)
    (o : I) (K : Finset I) (ho : o ∈ K)
    (hclosed : ∀ ⦃a u : I⦄, a ∈ K → hT.IsAncestor o u a → u ∈ K) :
    DependsOn (partialTreeDist hT bag q o K) (⋃ k ∈ K, bag k) := by
  intro x y hxy; dsimp only [partialTreeDist]
  rw [dependsOn_cylinderMarginal q (bag o) fun _ hv ↦ hxy _ (Set.mem_biUnion ho hv)]
  congr 1; refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hkK := Finset.erase_subset o K hk
  have hparK := hclosed hkK (hT.treeParent_isAncestor (Finset.mem_erase.mp hk).1)
  rw [dependsOn_cylinderMarginal q (bag k) fun _ hv ↦ hxy _ (Set.mem_biUnion hkK hv),
    dependsOn_cylinderMarginal q (bag (hT.treeParent o k) ∩ bag k)
      fun _ hv ↦ hxy _ (Set.mem_biUnion hparK hv.1)]

private lemma restrictedBoxSum_partialTreeDist_eq
    {I : Type*} [DecidableEq I] {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}
    (hTD : G.IsTreeDecomposition T bag) (q : (∀ v, α v) → ℝ) (hqpos : ∀ y, 0 < q y) (o : I) :
    ∀ (n : ℕ) (K : Finset I), K.card = n → o ∈ K →
      (∀ ⦃a u : I⦄, a ∈ K → hTD.isTree.IsAncestor o u a → u ∈ K) → ∀ x₀ x : ∀ v, α v,
      restrictedBoxSum (partialTreeDist hTD.isTree bag q o K) (⋃ k ∈ K, bag k) (bag o) x₀ x =
        cylinderMarginal q (bag o) x := by
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
    intro K hnK hoK hclosed x₀ x
    by_cases hsingle : ∀ k ∈ K, k = o
    · have hK_eq := Finset.eq_singleton_iff_unique_mem.mpr ⟨hoK, hsingle⟩; subst hK_eq
      have hF : partialTreeDist hTD.isTree bag q o {o} = cylinderMarginal q (bag o) := by
        funext y; simp [partialTreeDist]
      rw [show (⋃ k ∈ ({o} : Finset I), bag k) = bag o by simp, hF]
      exact restrictedBoxSum_self_of_dependsOn (dependsOn_cylinderMarginal q (bag o)) x₀ x
    · obtain ⟨l, hlK, hlmax⟩ := K.exists_max_image (fun k ↦ T.vertexLength o k) ⟨o, hoK⟩
      have hl_ne : l ≠ o := by
        rintro rfl; push Not at hsingle; obtain ⟨k, hkK, hk_ne⟩ := hsingle
        have := hTD.isTree.vertexLength_pos_of_ne hk_ne; have := hlmax k hkK
        rw [SimpleGraph.vertexLength_self] at this; omega
      let K' := K.erase l; have hoK' : o ∈ K' := Finset.mem_erase.mpr ⟨hl_ne.symm, hoK⟩
      have hclosed' : ∀ ⦃a u : I⦄, a ∈ K' → hTD.isTree.IsAncestor o u a → u ∈ K' := fun a u ha hua ↦
        Finset.mem_erase.mpr ⟨fun hu ↦ by
          have := hTD.isTree.vertexLength_lt_of_isAncestor_ne (hu ▸ hua)
            (Finset.ne_of_mem_erase ha).symm
          have := hlmax a (Finset.erase_subset l K ha); omega,
            hclosed (Finset.erase_subset l K ha) hua⟩
      have hparK' : hTD.isTree.treeParent o l ∈ K' := Finset.mem_erase.mpr
        ⟨(hTD.isTree.isChild_treeParent hl_ne).ne,
          hclosed hlK (hTD.isTree.treeParent_isAncestor hl_ne)⟩
      have hU_eq : (⋃ k ∈ K, bag k) = bag l ∪ ⋃ x ∈ K', bag x := by
        conv_lhs => rw [(Finset.insert_erase hlK).symm]; exact Finset.set_biUnion_insert l K' bag
      have hAB_sub : bag l ∩ (⋃ x ∈ K', bag x) ⊆ bag (hTD.isTree.treeParent o l) ∩ bag l := by
        rintro z ⟨hzA, hzB⟩; rcases Set.mem_iUnion₂.mp hzB with ⟨k, hkK', hzk⟩
        have hk_not : k ∉ hTD.isTree.sector o l := fun hkS ↦ by
          have := hTD.isTree.vertexLength_lt_of_isAncestor_ne hkS (Finset.ne_of_mem_erase hkK').symm
          have := hlmax k (Finset.erase_subset l K hkK'); omega
        exact (hTD.biUnion_sector_inter_compl hl_ne).subset
          ⟨Set.mem_biUnion (hTD.isTree.self_mem_sector o l) hzA, Set.mem_biUnion hk_not hzk⟩
      have hstep_fn : partialTreeDist hTD.isTree bag q o K = fun y ↦
          partialTreeDist hTD.isTree bag q o K' y * (cylinderMarginal q (bag l) y /
            cylinderMarginal q (bag (hTD.isTree.treeParent o l) ∩ bag l) y) := by
        funext y; dsimp only [partialTreeDist]
        have her : (K.erase o).erase l = K'.erase o := by
          ext u; simp only [Finset.mem_erase, K']; tauto
        rw [← Finset.mul_prod_erase (K.erase o) _ (Finset.mem_erase.mpr ⟨hl_ne, hlK⟩), her]; ring
      have hsub : (fun z ↦ restrictedBoxSum (partialTreeDist hTD.isTree bag q o K)
          (bag l ∪ ⋃ x ∈ K', bag x) (⋃ x ∈ K', bag x) x₀ z) =
          partialTreeDist hTD.isTree bag q o K' := funext fun z ↦ by
        rw [hstep_fn]; exact restrictedBoxSum_peel_step q hqpos
          (dependsOn_partialTreeDist hTD.isTree bag q o K' hoK' hclosed') Set.inter_subset_right
          (Set.inter_subset_left.trans (Set.subset_biUnion_of_mem hparK')) hAB_sub x₀ z
      rw [hU_eq, restrictedBoxSum_tower _
          (show bag o ⊆ ⋃ x ∈ K', bag x from fun _ hv ↦ Set.mem_biUnion hoK' hv) x₀ x, hsub]
      exact ih K'.card (hnK ▸ Finset.card_erase_lt_of_mem hlK) K' rfl hoK' hclosed' x₀ x

/-- **Maximal-clique marginal matching by junction-tree leaf peeling**. -/
theorem cylinderMarginal_cliqueOverSeparatorDist_eq_of_mem_maximalCliques
    [DecidableEq V] {G : SimpleGraph V}
    {T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}}
    (hJT : G.IsJunctionTree T (fun C ↦ (C.1 : Set V)))
    {q : (∀ v, α v) → ℝ} (hq : IsProbDist q) (hqpos : ∀ y, 0 < q y)
    {C : Finset V} (hC : C ∈ G.maximalCliquesFinset) (x : ∀ v, α v) :
    cylinderMarginal (cliqueOverSeparatorDist G T q) (C : Set V) x =
      cylinderMarginal q (C : Set V) x := by
  let o : {D : Finset V // D ∈ G.maximalCliquesFinset} := ⟨C, hC⟩
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  have hcov : (⋃ k ∈ (Finset.univ : Finset {D : Finset V // D ∈ G.maximalCliquesFinset}),
      (k.1 : Set V)) = Set.univ := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using hJT.isTreeDecomposition.iUnion_eq_univ
  have hp_eq : cliqueOverSeparatorDist G T q =
      partialTreeDist hJT.isTree (fun D ↦ (D.1 : Set V)) q o Finset.univ := by
    funext y
    rw [cliqueOverSeparatorDist_eq_div_prod_edgeBagSep, partialTreeDist,
      hJT.isTree.prod_edgeFinset_eq_prod_erase_treeParent o
        (fun e ↦ cylinderMarginal q (SimpleGraph.edgeBagSep (fun D ↦ (D.1 : Set V)) e) y)]
    simp only [SimpleGraph.edgeBagSep_mk]
    have hden : (∏ k ∈ Finset.univ.erase o,
        cylinderMarginal q ((hJT.isTree.treeParent o k).1 ∩ k.1 : Set V) y) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (cylinderMarginal_pos_of_pos hqpos _ y).ne'
    rw [show (∏ D ∈ G.maximalCliquesFinset, cylinderMarginal q (D : Set V) y) =
        cylinderMarginal q (o.1 : Set V) y *
          ∏ k ∈ Finset.univ.erase o, cylinderMarginal q (k.1 : Set V) y by
      rw [← Finset.prod_coe_sort G.maximalCliquesFinset (fun D ↦ cylinderMarginal q (D : Set V) y)]
      exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ o)).symm,
      div_eq_iff hden, Finset.prod_div_distrib, mul_assoc, div_mul_cancel₀ _ hden]
  have hpeel := restrictedBoxSum_partialTreeDist_eq hJT.isTreeDecomposition q hqpos o
    Finset.univ.card Finset.univ rfl (Finset.mem_univ o) (fun _ _ _ _ ↦ Finset.mem_univ _)
    hq.nonempty.some x
  rwa [hcov, restrictedBoxSum_univ, ← hp_eq] at hpeel

/-- **Separator marginal matching**: `cliqueOverSeparatorDist G T q` matches `q` on every
junction-tree separator `S ∈ separatorFinset T`. -/
theorem cylinderMarginal_cliqueOverSeparatorDist_eq_of_mem_separator
    [DecidableEq V] {G : SimpleGraph V}
    {T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}}
    (hJT : G.IsJunctionTree T (fun C ↦ (C.1 : Set V)))
    {q : (∀ v, α v) → ℝ} (hq : IsProbDist q) (hqpos : ∀ y, 0 < q y)
    {S : Finset V} (hS : S ∈ separatorFinset T) (x : ∀ v, α v) :
    cylinderMarginal (cliqueOverSeparatorDist G T q) (S : Set V) x =
      cylinderMarginal q (S : Set V) x := by
  obtain ⟨C, hC, hSC, -⟩ := isClique_of_mem_separatorFinset hS
  exact cylinderMarginal_subset_eq (Finset.coe_subset.mpr hSC)
    (fun z ↦ cylinderMarginal_cliqueOverSeparatorDist_eq_of_mem_maximalCliques hJT hq hqpos hC z)
    hq.nonempty.some x

/-- **Probability-simplex normalization** of `cliqueOverSeparatorDist G T q`. -/
theorem isProbDist_cliqueOverSeparatorDist
    [DecidableEq V] {G : SimpleGraph V}
    {T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}}
    (hJT : G.IsJunctionTree T (fun C ↦ (C.1 : Set V)))
    {q : (∀ v, α v) → ℝ} (hq : IsProbDist q) (hqpos : ∀ y, 0 < q y) :
    IsProbDist (cliqueOverSeparatorDist G T q) := by
  rw [isProbDist_iff]; refine ⟨fun x ↦ (cliqueOverSeparatorDist_pos G T hqpos x).le, ?_⟩
  obtain ⟨o⟩ := hJT.isTree.connected.nonempty
  have hsum_eq : (∑ x : ∀ v, α v, cliqueOverSeparatorDist G T q x) = ∑ x : ∀ v, α v, q x := by
    rw [← cylinderMarginal_empty (cliqueOverSeparatorDist G T q) hq.nonempty.some,
      ← cylinderMarginal_empty q hq.nonempty.some]
    exact cylinderMarginal_subset_eq (Set.empty_subset _)
      (fun z ↦ cylinderMarginal_cliqueOverSeparatorDist_eq_of_mem_maximalCliques hJT hq hqpos o.2 z)
      hq.nonempty.some hq.nonempty.some
  exact hsum_eq.trans hq.sum_eq_one

/-- `cliqueOverSeparatorDist G T q` admits a positive clique factorization over `G`. -/
theorem hasPosCliqueFactorization_cliqueOverSeparatorDist
    [DecidableEq V] {G : SimpleGraph V}
    (T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset})
    {q : (∀ v, α v) → ℝ} (hqpos : ∀ y, 0 < q y) :
    HasPosCliqueFactorization G (cliqueOverSeparatorDist G T q) := by
  classical
  let ι := {C : Finset V // C ∈ G.maximalCliquesFinset} ⊕ {S : Finset V // S ∈ separatorFinset T}
  let cl : ι → Finset V := Sum.elim Subtype.val Subtype.val
  let f : ι → (∀ v, α v) → ℝ := Sum.elim (fun C x ↦ cylinderMarginal q (C.1 : Set V) x)
    (fun S x ↦ ((cylinderMarginal q (S.1 : Set V) x) ^ separatorMultiplicity T S.1)⁻¹)
  refine HasPosCliqueFactorization.of_prod_cliques cl f ?_ ?_ ?_ ?_
  · rintro (C | S) x
    exacts [cylinderMarginal_pos_of_pos hqpos (C.1 : Set V) x,
      inv_pos.mpr (pow_pos (cylinderMarginal_pos_of_pos hqpos (S.1 : Set V) x) _)]
  · rintro (C | S)
    · exact dependsOn_cylinderMarginal q (C.1 : Set V)
    · exact fun x y hxy ↦ by
        simp only [f, Sum.elim_inr]
        simp only [cl, Sum.elim_inr] at hxy; rw [dependsOn_cylinderMarginal q _ hxy]
  · rintro (C | S)
    exacts [G.isClique_of_mem_maximalCliquesFinset C.2,
      (isClique_of_mem_separatorFinset S.2).choose_spec.2.2]
  · intro x; rw [cliqueOverSeparatorDist_apply, div_eq_mul_inv, Fintype.prod_sum_type]; congr 1
    · exact (Finset.prod_coe_sort G.maximalCliquesFinset _).symm
    · rw [← Finset.prod_inv_distrib]; exact (Finset.prod_coe_sort (separatorFinset T) _).symm

/-- `cliqueOverSeparatorDist G T q` satisfies `IsGlobalMarkov G`. -/
theorem isGlobalMarkov_cliqueOverSeparatorDist
    [DecidableEq V] {G : SimpleGraph V}
    {T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}}
    (hJT : G.IsJunctionTree T (fun C ↦ (C.1 : Set V)))
    {q : (∀ v, α v) → ℝ} (hq : IsProbDist q) (hqpos : ∀ y, 0 < q y) :
    IsGlobalMarkov G (configCondIndep (isProbDist_cliqueOverSeparatorDist hJT hq hqpos)) :=
  (hasPosCliqueFactorization_cliqueOverSeparatorDist T hqpos).isGlobalMarkov
    (isProbDist_cliqueOverSeparatorDist hJT hq hqpos)

private lemma sum_mul_eq_of_cylinderMarginal_eq [DecidableEq V]
    {q r : (∀ v, α v) → ℝ} {S : Finset V} (x₀ : ∀ v, α v)
    (hmarg : ∀ x, cylinderMarginal q (S : Set V) x = cylinderMarginal r (S : Set V) x)
    {g : (∀ v, α v) → ℝ} (hg : DependsOn g (S : Set V)) :
    (∑ x : ∀ v, α v, q x * g x) = ∑ x : ∀ v, α v, r x * g x := by
  classical
  let lift : (∀ v : S, α v.1) → ∀ v, α v := fun y v ↦ if hv : v ∈ S then y ⟨v, hv⟩ else x₀ v
  have step (p : (∀ v, α v) → ℝ) : (∑ x : ∀ v, α v, p x * g x) =
      ∑ y : ∀ v : S, α v.1, cylinderMarginal p (S : Set V) (lift y) * g (lift y) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (∀ v, α v)))
      (t := (Finset.univ : Finset (∀ v : S, α v.1))) (g := fun x (v : S) ↦ x v.1)
      (fun _ _ ↦ Finset.mem_univ _) (fun x ↦ p x * g x)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [show (∑ x ∈ (Finset.univ : Finset (∀ v, α v)) with (fun v : S ↦ x v.1) = y, p x * g x) =
        ∑ x ∈ (Finset.univ : Finset (∀ v, α v)) with (fun v : S ↦ x v.1) = y, p x * g (lift y) by
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [hg (y := lift y) fun v hv ↦ by
          rw [congrFun (Finset.mem_filter.mp hx).2 ⟨v, hv⟩]; simp [lift, Finset.mem_coe.mp hv]],
      ← Finset.sum_mul, Finset.sum_filter, cylinderMarginal_eq_sum]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have heq : (fun v : S ↦ a v.1) = y ↔ ∀ v ∈ (S : Set V), a v = lift y v := by
      simp only [funext_iff, Subtype.forall, Finset.mem_coe]
      exact ⟨fun h v hv ↦ by simp [lift, hv, h v hv], fun h v hv ↦ by simpa [lift, hv] using h v hv⟩
    split_ifs with h1 h2 h2
    exacts [rfl, absurd (heq.mp h1) h2, absurd (heq.mpr h2) h1, rfl]
  rw [step q, step r]; exact Finset.sum_congr rfl fun y _ ↦ by rw [hmarg (lift y)]

omit [Fintype V] [∀ v, Fintype (α v)] in
private lemma discreteKLDiv_eq_zero_iff_of_pos {Ω : Type*} [Fintype Ω]
    {r s : Ω → ℝ} (hr : IsProbDist r) (hs : IsProbDist s)
    (hrpos : ∀ x, 0 < r x) (hspos : ∀ x, 0 < s x) : discreteKLDiv r s = 0 ↔ s = r := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact discreteKLDiv_self _⟩
  have hsum : ∑ x : Ω, (r x * Real.log (r x / s x) - (r x - s x)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum, h0,
      hr.sum_eq_one, hs.sum_eq_one, sub_self, sub_zero]
  have hdiff (x : Ω) : r x * (s x / r x - 1) = s x - r x := by field_simp [(hrpos x).ne']
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ by
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hspos x) (hrpos x))) (hrpos x).le
    rw [Real.log_div (hspos x).ne' (hrpos x).ne', mul_sub] at h
    rw [Real.log_div (hrpos x).ne' (hspos x).ne', mul_sub]; linarith [hdiff x]).mp hsum
  funext x; by_contra hne
  have h := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos (hspos x) (hrpos x))
    (fun heq ↦ hne ((div_eq_one_iff_eq (hrpos x).ne').mp heq))) (hrpos x)
  rw [Real.log_div (hspos x).ne' (hrpos x).ne', mul_sub] at h
  have hx := hall x (Finset.mem_univ x)
  rw [Real.log_div (hrpos x).ne' (hspos x).ne', mul_sub] at hx; linarith [hdiff x]

/-- **Constrained KL-divergence optimality and maximum likelihood estimation (MLE) for
decomposable graphical models**: `pHat := cliqueOverSeparatorDist G T q` is a strictly positive
`G`-Markov distribution matching all maximal-clique and separator marginals of `q`, satisfies the
Pythagorean KL identity `D(q ‖ p) = D(q ‖ pHat) + D(pHat ‖ p)` for every positive `G`-Markov
distribution `p`, and uniquely minimizes `D(q ‖ p)` (maximizes `∑ x, q x * log (p x)`). -/
theorem decomposableGraphical_cliqueOverSeparator_mle
    [DecidableEq V] {G : SimpleGraph V}
    {T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}}
    (hJT : G.IsJunctionTree T (fun C ↦ (C.1 : Set V)))
    {q : (∀ v, α v) → ℝ} (hq : IsProbDist q) (hqpos : ∀ x, 0 < q x) :
    let pHat := cliqueOverSeparatorDist G T q
    ∃ hpHat : IsProbDist pHat,
      (∀ x, 0 < pHat x) ∧
      IsGlobalMarkov G (configCondIndep hpHat) ∧
      (∀ C ∈ G.maximalCliquesFinset,
        ∀ x, cylinderMarginal pHat (C : Set V) x = cylinderMarginal q (C : Set V) x) ∧
      (∀ S ∈ separatorFinset T,
        ∀ x, cylinderMarginal pHat (S : Set V) x = cylinderMarginal q (S : Set V) x) ∧
      (∀ {p : (∀ v, α v) → ℝ} (hp : IsProbDist p),
        (∀ x, 0 < p x) → IsGlobalMarkov G (configCondIndep hp) →
          discreteKLDiv q p = discreteKLDiv q pHat + discreteKLDiv pHat p ∧
          discreteKLDiv q pHat ≤ discreteKLDiv q p ∧
          (discreteKLDiv q pHat = discreteKLDiv q p ↔ p = pHat) ∧
          (∑ x, q x * Real.log (p x)) ≤ (∑ x, q x * Real.log (pHat x)) ∧
          ((∑ x, q x * Real.log (p x)) = (∑ x, q x * Real.log (pHat x)) ↔ p = pHat)) := by
  intro pHat
  have hpHat := isProbDist_cliqueOverSeparatorDist hJT hq hqpos
  have hpHat_pos : ∀ x, 0 < pHat x := cliqueOverSeparatorDist_pos G T hqpos
  have hmarg_C := fun C hC x ↦
    cylinderMarginal_cliqueOverSeparatorDist_eq_of_mem_maximalCliques hJT hq hqpos (C := C) hC x
  have hmarg_S := fun S hS x ↦
    cylinderMarginal_cliqueOverSeparatorDist_eq_of_mem_separator hJT hq hqpos (S := S) hS x
  refine ⟨hpHat, hpHat_pos, isGlobalMarkov_cliqueOverSeparatorDist hJT hq hqpos,
    hmarg_C, hmarg_S, fun {p} hp hp_pos hGM ↦ ?_⟩
  have hlog_ratio : ∀ x : ∀ v, α v, Real.log (pHat x / p x) =
      (∑ C ∈ G.maximalCliquesFinset,
        Real.log (cylinderMarginal q (C : Set V) x / cylinderMarginal p (C : Set V) x)) -
      ∑ S ∈ separatorFinset T, (separatorMultiplicity T S : ℝ) *
        Real.log (cylinderMarginal q (S : Set V) x / cylinderMarginal p (S : Set V) x) := fun x ↦ by
    rw [Real.log_div (hpHat_pos x).ne' (hp_pos x).ne',
      eq_cliqueOverSeparatorDist_of_isGlobalMarkov hJT hp hp_pos hGM x,
      show pHat x = cliqueOverSeparatorDist G T q x from rfl,
      log_cliqueOverSeparatorDist G T hqpos x, log_cliqueOverSeparatorDist G T hp_pos x,
      sub_sub_sub_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ (Real.log_div (cylinderMarginal_pos_of_pos hqpos _ x).ne'
        (cylinderMarginal_pos_of_pos hp_pos _ x).ne').symm
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_sub, Real.log_div
        (cylinderMarginal_pos_of_pos hqpos _ x).ne' (cylinderMarginal_pos_of_pos hp_pos _ x).ne']
  have hcross : (∑ x : ∀ v, α v, q x * Real.log (pHat x / p x)) =
      ∑ x : ∀ v, α v, pHat x * Real.log (pHat x / p x) := by
    have hsplit (r : (∀ v, α v) → ℝ) : (∑ x : ∀ v, α v, r x * Real.log (pHat x / p x)) =
        (∑ C ∈ G.maximalCliquesFinset, ∑ x : ∀ v, α v, r x *
          Real.log (cylinderMarginal q (C : Set V) x / cylinderMarginal p (C : Set V) x)) -
        ∑ S ∈ separatorFinset T, (separatorMultiplicity T S : ℝ) * ∑ x : ∀ v, α v, r x *
          Real.log (cylinderMarginal q (S : Set V) x / cylinderMarginal p (S : Set V) x) := by
      simp_rw [hlog_ratio, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1
      · exact Finset.sum_comm
      · simp_rw [mul_left_comm (r _)]; exact Finset.sum_comm
    rw [hsplit q, hsplit pHat]; congr 1
    · exact Finset.sum_congr rfl fun C hC ↦ sum_mul_eq_of_cylinderMarginal_eq hq.nonempty.some
        (fun x ↦ (hmarg_C C hC x).symm) fun x y hxy ↦ by
          rw [dependsOn_cylinderMarginal q _ hxy, dependsOn_cylinderMarginal p _ hxy]
    · exact Finset.sum_congr rfl fun S hS ↦ congrArg _ <| sum_mul_eq_of_cylinderMarginal_eq
        hq.nonempty.some (fun x ↦ (hmarg_S S hS x).symm) fun x y hxy ↦ by
          rw [dependsOn_cylinderMarginal q _ hxy, dependsOn_cylinderMarginal p _ hxy]
  have hpyth : discreteKLDiv q p = discreteKLDiv q pHat + discreteKLDiv pHat p := by
    rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, ← hcross,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.log_div (hqpos x).ne' (hp_pos x).ne', Real.log_div (hqpos x).ne' (hpHat_pos x).ne',
      Real.log_div (hpHat_pos x).ne' (hp_pos x).ne']; ring
  have hkl_nn := discreteKLDiv_nonneg (fun x ↦ (hpHat_pos x).le) (fun x ↦ (hp_pos x).le)
    hpHat.sum_eq_one hp.sum_eq_one fun x hpx ↦ absurd hpx (hp_pos x).ne'
  have hkl_zero := discreteKLDiv_eq_zero_iff_of_pos hpHat hp hpHat_pos hp_pos
  have hll (r : (∀ v, α v) → ℝ) (hr : ∀ x, 0 < r x) :
      discreteKLDiv q r = (∑ x, q x * Real.log (q x)) - ∑ x, q x * Real.log (r x) := by
    rw [discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.log_div (hqpos x).ne' (hr x).ne', mul_sub]
  have hll_p := hll p hp_pos; have hll_pHat := hll pHat hpHat_pos
  exact ⟨hpyth, by linarith, ⟨fun heq ↦ hkl_zero.mp (by linarith), fun heq ↦ by subst heq; simp⟩,
    by linarith, ⟨fun heq ↦ hkl_zero.mp (by linarith), fun heq ↦ by subst heq; simp⟩⟩

/-- **Normalized Gibbs / pairwise-Markov corollary of chordal MLE optimality**. -/
theorem decomposableGraphical_cliqueOverSeparator_mle_of_positiveGibbs
    [DecidableEq V] {G : SimpleGraph V}
    {T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}}
    (hJT : G.IsJunctionTree T (fun C ↦ (C.1 : Set V)))
    {q p : (∀ v, α v) → ℝ} (hq : IsProbDist q) (hqpos : ∀ x, 0 < q x)
    (hp : IsProbDist p)
    (hGibbs : PaperLib.Statistics.GraphicalModel.Core.HasPositiveGibbsFactorization G p) :
    let pHat := cliqueOverSeparatorDist G T q
    discreteKLDiv q p = discreteKLDiv q pHat + discreteKLDiv pHat p ∧
      discreteKLDiv q pHat ≤ discreteKLDiv q p ∧
      (discreteKLDiv q pHat = discreteKLDiv q p ↔ p = pHat) := by
  have hGM :=
    (PaperLib.Statistics.GraphicalModel.Core.hasPositiveGibbsFactorization_iff_isGlobalMarkov
      G hp hGibbs.pos).mp hGibbs
  obtain ⟨_, _, _, _, _, hmle⟩ := decomposableGraphical_cliqueOverSeparator_mle hJT hq hqpos
  obtain ⟨h1, h2, h3, -, -⟩ := hmle hp hGibbs.pos hGM; exact ⟨h1, h2, h3⟩

end LeafPeelingAndMLE

/-! ### 4. Gaussian Graphical Models and Dempster's Precision-Zero Rule -/

section GaussianGraphical

private lemma blockSigma_eq_comap_restrictCoords {V : Type*} (S : Set V) :
    blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) S =
      MeasurableSpace.comap (fun x : EuclideanSpace ℝ V ↦ WithLp.toLp 2 fun v : S ↦ x v.1)
        inferInstance := by
  refine le_antisymm (blockSigma_le_iff.mpr fun v hv ↦
    (by fun_prop : Measurable fun y : EuclideanSpace ℝ S ↦ y ⟨v, hv⟩).comp
      (comap_measurable _)) (Measurable.comap_le ((MeasurableEquiv.toLp 2 _).measurable.comp ?_))
  let _ : MeasurableSpace (EuclideanSpace ℝ V) :=
    blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) S
  exact Measurable.of_eval fun v ↦
    measurable_blockSigma_of_mem (Z := fun w (x : EuclideanSpace ℝ V) ↦ x w) v.2

private lemma exists_reach_partition_of_separates_gaussian {V : Type*} {G : SimpleGraph V}
    {A B C : Set V} (hAC : Disjoint A C) (hBC : Disjoint B C) (hsep : G.SetSeparates A B C) :
    ∃ U_A U_B : Set V, A ⊆ U_A ∧ B ⊆ U_B ∧ Disjoint U_A U_B ∧ Disjoint U_A C ∧ Disjoint U_B C ∧
      U_A ∪ U_B ∪ C = Set.univ ∧ ∀ ⦃u v : V⦄, u ∈ U_A → v ∈ U_B → ¬ G.Adj u v := by
  let U_A : Set V := {w : V | w ∉ C ∧ ∃ a ∈ A, ∃ γ : G.Walk a w, ∀ z ∈ γ.support, z ∉ C}
  let U_B : Set V := (Set.univ \ C) \ U_A
  refine ⟨U_A, U_B, ?_, ?_, Set.disjoint_sdiff_right,
    Set.disjoint_left.mpr fun _ hw ↦ hw.1, Set.disjoint_left.mpr fun _ hw ↦ hw.1.2, ?_, ?_⟩
  · intro a ha; refine ⟨Set.disjoint_left.mp hAC ha, a, ha, .nil, fun z hz ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ Set.disjoint_left.mp hAC ha
  · exact fun b hb ↦ ⟨⟨trivial, Set.disjoint_left.mp hBC hb⟩, fun ⟨_, _, ha, γ, hγ⟩ ↦
      let ⟨z, hz, hzC⟩ := SimpleGraph.setSeparates_iff.mp hsep ha hb γ; hγ z hz hzC⟩
  · ext w; simp only [Set.mem_union, Set.mem_univ, iff_true, Set.mem_sdiff, U_B]; tauto
  · rintro u v ⟨-, a, ha, γ, hγ⟩ ⟨⟨-, hvC⟩, hvA⟩ hadj
    refine hvA ⟨hvC, a, ha, γ.append hadj.toWalk, fun z hz ↦ ?_⟩
    simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Adj.support_toWalk,
      List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hzγ | hzu | hzv
    exacts [hγ z hzγ, hγ z (hzu ▸ γ.end_mem_support), hzv ▸ hvC]

private lemma inv_gaussianCondCov_eq_inv_submatrix_block {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef) :
    (S.gaussianCondCov)⁻¹ = (S⁻¹).submatrix Sum.inl Sum.inl := by
  let S₁₁ := S.submatrix Sum.inl Sum.inl; let S₁₂ := S.submatrix Sum.inl Sum.inr
  let S₂₁ := S.submatrix Sum.inr Sum.inl; let S₂₂ := S.submatrix Sum.inr Sum.inr
  have hS₂₂ := hS.submatrix Sum.inr_injective
  have hblocks : Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ = S := by ext (a | a) (b | b) <;> rfl
  have hC : S.gaussianCondCov = S₁₁ - S₁₂ * S₂₂⁻¹ * S₂₁ := Matrix.gaussianCondCov_of_posDef hS₂₂
  let _ : Invertible S₂₂ := hS₂₂.isUnit.invertible; let _ : Invertible S := hS.isUnit.invertible
  let _ : Invertible (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂) := Invertible.copy ‹Invertible S› _ hblocks
  let _ : Invertible (S₁₁ - S₁₂ * ⅟S₂₂ * S₂₁) :=
    Invertible.copy hS.gaussianCondCov.isUnit.invertible _ (by rw [hC, Matrix.invOf_eq_nonsing_inv])
  have hinv := Matrix.invOf_fromBlocks₂₂_eq S₁₁ S₁₂ S₂₁ S₂₂
  simp only [Matrix.invOf_eq_nonsing_inv, hblocks] at hinv
  rw [hC, show (S⁻¹).submatrix Sum.inl Sum.inl = (S₁₁ - S₁₂ * S₂₂⁻¹ * S₂₁)⁻¹ by
    ext a b; simpa [Matrix.fromBlocks] using congrFun (congrFun hinv (Sum.inl a)) (Sum.inl b)]

private lemma projFun_toEuclideanLin {α β : Type*} [Finite α] [Fintype β] [DecidableEq β]
    (r : α → β) (y : EuclideanSpace ℝ β) :
    (Matrix.of fun (i : α) (j : β) ↦ if j = r i then (1 : ℝ) else 0).toEuclideanLin y =
      WithLp.toLp 2 (fun i ↦ y (r i)) := by
  let _ := Fintype.ofFinite α
  let P : Matrix α β ℝ := Matrix.of fun i j ↦ if j = r i then 1 else 0
  ext i; change (P.toEuclideanLin y).ofLp i = y.ofLp (r i)
  rw [show (P.toEuclideanLin y).ofLp = P.mulVec y.ofLp by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) P y,
    Matrix.mulVec, dotProduct]; simp [P]

private lemma measurable_withLp_eval {ι κ : Type*} (r : κ → ι) :
    Measurable fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 fun j ↦ x (r j) :=
  (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun _ ↦ by fun_prop)

private lemma condDistrib_comp_block {α ι κ γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    [StandardBorelSpace γ] [Nonempty γ] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {m' : EuclideanSpace ℝ (ι ⊕ κ)} {S' : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    {μ : Measure α} [IsFiniteMeasure μ] {k : α → EuclideanSpace ℝ κ}
    {Φ : α → EuclideanSpace ℝ (ι ⊕ κ)} (hk : Measurable k) (hΦ : Measurable Φ)
    (hcd_block : condDistrib (fun x ↦ (EuclideanSpace.sumEquivProd (Φ x)).1) k μ =ᵐ[μ.map k]
      m'.gaussianCondKernel S')
    {φ : EuclideanSpace ℝ ι → γ} (hφ : Measurable φ) {h : α → γ}
    (heq : φ ∘ (fun x ↦ (EuclideanSpace.sumEquivProd (Φ x)).1) = h) :
    condDistrib h k μ =ᵐ[μ.map k] (m'.gaussianCondKernel S').map φ := by
  have h1 : AEMeasurable (fun x ↦ (EuclideanSpace.sumEquivProd (Φ x)).1) μ :=
    ((continuous_fst.comp (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).continuous).measurable.comp
      hΦ).aemeasurable
  have hcomp := condDistrib_comp (μ := μ) hk.aemeasurable h1 hφ
  rw [heq] at hcomp; filter_upwards [hcomp, hcd_block] with z hz1 hz2
  rw [hz1, Kernel.map_apply _ hφ, Kernel.map_apply _ hφ, hz2]

/-- **Global Markov property for Gaussian graphical models**: if `S.PosDef` and
`S⁻¹ ∈ graphPosDefCone G`, then `multivariateGaussian m S` satisfies `IsGlobalMarkov G`. -/
theorem gaussian_isGlobalMarkov_of_inv_mem_graphPosDefCone
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m : EuclideanSpace ℝ V)
    {S : Matrix V V ℝ} (hS : S.PosDef) (hmem : S⁻¹ ∈ graphPosDefCone G) :
    IsGlobalMarkov G
      (blockCondIndep (fun v (x : EuclideanSpace ℝ V) ↦ x v) (multivariateGaussian m S)) := by
  classical
  have hcoord : ∀ v : V, Measurable (fun x : EuclideanSpace ℝ V ↦ x v) := fun _ ↦ by fun_prop
  have hsemi := isSemiGraphoid_blockCondIndep (μ := multivariateGaussian m S) hcoord
  intro A B C _ hAC hBC hsep
  obtain ⟨U_A, U_B, hA_sub, hB_sub, hUAB, hUAC, hUBC, hcov, hno_edge⟩ :=
    exists_reach_partition_of_separates_gaussian hAC hBC hsep
  refine hsemi.mono hA_sub hB_sub ?_
  let e : (↥U_A ⊕ ↥U_B) ⊕ ↥C ≃ V :=
    { toFun := Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
      invFun := fun v ↦ if hvA : v ∈ U_A then Sum.inl (Sum.inl ⟨v, hvA⟩)
        else if hvB : v ∈ U_B then Sum.inl (Sum.inr ⟨v, hvB⟩)
        else Sum.inr ⟨v, (hcov.symm ▸ Set.mem_univ v : v ∈ U_A ∪ U_B ∪ C).elim
          (fun h ↦ h.elim (absurd · hvA) (absurd · hvB)) id⟩
      left_inv := by rintro ((⟨a, ha⟩ | ⟨b, hb⟩) | ⟨c, hc⟩) <;> first
        | simp [ha] | simp [Set.disjoint_right.mp hUAB hb, hb]
        | simp [Set.disjoint_right.mp hUAC hc, Set.disjoint_right.mp hUBC hc]
      right_inv := fun v ↦ by
        by_cases hvA : v ∈ U_A <;> [simp [hvA]; by_cases hvB : v ∈ U_B <;> simp [hvA, hvB]] }
  let μ := multivariateGaussian m S
  let m' : EuclideanSpace ℝ ((↥U_A ⊕ ↥U_B) ⊕ ↥C) := WithLp.toLp 2 fun u ↦ m (e u)
  let S' := S.submatrix e e; have hS' : S'.PosDef := hS.submatrix e.injective
  let Φ : EuclideanSpace ℝ V → EuclideanSpace ℝ ((↥U_A ⊕ ↥U_B) ⊕ ↥C) :=
    fun x ↦ WithLp.toLp 2 fun u ↦ x (e u)
  have hΦ_meas : Measurable Φ := measurable_withLp_eval e
  have hΦ_law : HasLaw Φ (multivariateGaussian m' S') μ :=
    ⟨hΦ_meas.aemeasurable, map_comp_multivariateGaussian m hS.posSemidef e⟩
  let f : EuclideanSpace ℝ V → EuclideanSpace ℝ ↥U_A := fun x ↦ WithLp.toLp 2 fun a ↦ x a.1
  let g : EuclideanSpace ℝ V → EuclideanSpace ℝ ↥U_B := fun x ↦ WithLp.toLp 2 fun b ↦ x b.1
  let k : EuclideanSpace ℝ V → EuclideanSpace ℝ ↥C := fun x ↦ WithLp.toLp 2 fun c ↦ x c.1
  have hf : Measurable f := measurable_withLp_eval (Subtype.val : ↥U_A → V)
  have hg : Measurable g := measurable_withLp_eval (Subtype.val : ↥U_B → V)
  have hk : Measurable k := measurable_withLp_eval (Subtype.val : ↥C → V)
  have hΦ_snd : (fun x ↦ (EuclideanSpace.sumEquivProd (Φ x)).2) = k := by funext x; ext c; rfl
  have hcd_block : condDistrib (fun x ↦ (EuclideanSpace.sumEquivProd (Φ x)).1) k μ =ᵐ[μ.map k]
      m'.gaussianCondKernel S' := by
    simpa only [hΦ_snd] using condDistrib_multivariateGaussian Φ m' hΦ_law hS'.posSemidef
  let projA : EuclideanSpace ℝ (↥U_A ⊕ ↥U_B) → EuclideanSpace ℝ ↥U_A :=
    fun y ↦ WithLp.toLp 2 fun a ↦ y (Sum.inl a)
  let projB : EuclideanSpace ℝ (↥U_A ⊕ ↥U_B) → EuclideanSpace ℝ ↥U_B :=
    fun y ↦ WithLp.toLp 2 fun b ↦ y (Sum.inr b)
  have hprojA : Measurable projA := measurable_withLp_eval (Sum.inl : ↥U_A → ↥U_A ⊕ ↥U_B)
  have hprojB : Measurable projB := measurable_withLp_eval (Sum.inr : ↥U_B → ↥U_A ⊕ ↥U_B)
  have hcd_pair := condDistrib_comp_block hk hΦ_meas hcd_block (hprojA.prodMk hprojB)
    (h := fun x ↦ (f x, g x)) (by funext x; rfl)
  have hcd_f := condDistrib_comp_block hk hΦ_meas hcd_block hprojA (h := f) (by funext x; rfl)
  have hcd_g := condDistrib_comp_block hk hΦ_meas hcd_block hprojB (h := g) (by funext x; rfl)
  have hCpd := hS'.gaussianCondCov
  have hC_zero : S'.gaussianCondCov.submatrix Sum.inl Sum.inr = 0 := by
    let K := (S'.gaussianCondCov)⁻¹; have hKpd := hCpd.inv
    have hKinv := inv_gaussianCondCov_eq_inv_submatrix_block hS'
    have hK01 : K.submatrix Sum.inl Sum.inr = 0 := by
      ext a b; dsimp only [K]; rw [hKinv, Matrix.submatrix_apply]; dsimp only [S']
      rw [Matrix.inv_submatrix_equiv S e e, Matrix.submatrix_apply]; change S⁻¹ a.1 b.1 = 0
      exact hmem.2 (fun h ↦ Set.disjoint_left.mp hUAB a.2 (h ▸ b.2)) (hno_edge a.2 b.2)
    have hK10 : K.submatrix Sum.inr Sum.inl = 0 := by
      ext b a; dsimp only [K]; rw [hKinv, Matrix.submatrix_apply]; dsimp only [S']
      rw [Matrix.inv_submatrix_equiv S e e, Matrix.submatrix_apply]; change S⁻¹ b.1 a.1 = 0
      exact hmem.2 (fun h ↦ Set.disjoint_right.mp hUAB b.2 (h ▸ a.2))
        fun hadj ↦ hno_edge a.2 b.2 hadj.symm
    let K₁₁ := K.submatrix Sum.inl Sum.inl; let K₂₂ := K.submatrix Sum.inr Sum.inr
    have hu₁ := (Matrix.isUnit_iff_isUnit_det K₁₁).mp (hKpd.submatrix Sum.inl_injective).isUnit
    have hu₂ := (Matrix.isUnit_iff_isUnit_det K₂₂).mp (hKpd.submatrix Sum.inr_injective).isUnit
    have hmul : K * Matrix.fromBlocks K₁₁⁻¹ 0 0 K₂₂⁻¹ = 1 := by
      rw [show K = Matrix.fromBlocks K₁₁ 0 0 K₂₂ by ext (a | b) (c | d) <;> first
        | rfl | exact congrFun (congrFun hK01 _) _ | exact congrFun (congrFun hK10 _) _,
        Matrix.fromBlocks_multiply]
      simp [Matrix.mul_nonsing_inv K₁₁ hu₁, Matrix.mul_nonsing_inv K₂₂ hu₂]
    rw [← Matrix.nonsing_inv_nonsing_inv S'.gaussianCondCov
        ((Matrix.isUnit_iff_isUnit_det _).mp hCpd.isUnit),
      show K⁻¹ = Matrix.fromBlocks K₁₁⁻¹ 0 0 K₂₂⁻¹ by rw [← Matrix.mul_one K⁻¹, ← hmul,
        ← Matrix.mul_assoc, Matrix.nonsing_inv_mul K ((Matrix.isUnit_iff_isUnit_det _).mp
          hKpd.isUnit), Matrix.one_mul]]; ext _ _; simp
  have hgauss_ind : ∀ z : EuclideanSpace ℝ ↥C,
      (m'.gaussianCondKernel S' z).map (fun y ↦ (projA y, projB y)) =
        ((m'.gaussianCondKernel S' z).map projA).prod
          ((m'.gaussianCondKernel S' z).map projB) := fun z ↦ by
    rw [EuclideanSpace.gaussianCondKernel_apply]
    let PA : Matrix ↥U_A (↥U_A ⊕ ↥U_B) ℝ := Matrix.of fun i j ↦ if j = Sum.inl i then 1 else 0
    let PB : Matrix ↥U_B (↥U_A ⊕ ↥U_B) ℝ := Matrix.of fun i j ↦ if j = Sum.inr i then 1 else 0
    have hind := (indepFun_matrix_multivariateGaussian_iff (m'.gaussianCondMean S' z)
      hCpd.posSemidef PA PB).mpr (by
        ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, PA, PB, Matrix.of_apply,
          Fintype.sum_sum_type, Matrix.zero_apply]; simpa using congrFun (congrFun hC_zero a) b)
    rw [show (fun y ↦ PA.toEuclideanLin y) = projA from funext (projFun_toEuclideanLin Sum.inl),
      show (fun y ↦ PB.toEuclideanLin y) = projB from funext (projFun_toEuclideanLin Sum.inr)]
      at hind
    exact (indepFun_iff_map_prod_eq_prod_map_map hprojA.aemeasurable hprojB.aemeasurable).mp hind
  have hci : CondIndepFun (MeasurableSpace.comap k inferInstance) hk.comap_le f g μ := by
    have hiff := condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib (μ := μ) hf hg hk
    rw [← Measure.compProd_eq_comp_prod,
      ← compProd_map_condDistrib hk.aemeasurable (hf.prodMk hg).aemeasurable,
      Kernel.compProd_eq_iff] at hiff
    rw [hiff]
    filter_upwards [hcd_pair, hcd_f, hcd_g] with z hzp hzf hzg
    rw [hzp, Kernel.prod_apply, hzf, hzg, Kernel.map_apply _ (hprojA.prodMk hprojB),
      Kernel.map_apply _ hprojA, Kernel.map_apply _ hprojB]; exact hgauss_ind z
  rw [condIndepFun_iff_condIndep] at hci
  rw [blockCondIndep_iff_condIndep hcoord, blockSigma_eq_comap_restrictCoords U_A,
    blockSigma_eq_comap_restrictCoords U_B]
  convert hci; exact blockSigma_eq_comap_restrictCoords C

/-- **Gaussian clique-density factorization equivalence**: `S⁻¹ ∈ graphPosDefCone G` iff
`multivariateGaussianPDFReal m S` factorizes as `c * ∏ C ∈ G.maximalCliquesFinset, φ C x`. -/
theorem gaussian_density_cliqueFactorization_iff_inv_mem_graphPosDefCone
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m : EuclideanSpace ℝ V)
    {S : Matrix V V ℝ} (hS : S.PosDef) :
    S⁻¹ ∈ graphPosDefCone G ↔
      ∃ (c : ℝ) (φ : Finset V → EuclideanSpace ℝ V → ℝ),
        0 < c ∧ (∀ C x, 0 < φ C x) ∧
        (∀ C, ∀ x y : EuclideanSpace ℝ V, (∀ v ∈ C, x v = y v) → φ C x = φ C y) ∧
        ∀ x : EuclideanSpace ℝ V,
          multivariateGaussianPDFReal m S x = c * ∏ C ∈ G.maximalCliquesFinset, φ C x := by
  classical
  constructor
  · intro hmem
    let Ω := S⁻¹; let c : ℝ := (2 * π) ^ (-(Fintype.card V : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
    have hc_pos : 0 < c := by have hdet := hS.det_pos; positivity
    have hV_cl : ∀ v : V, ∃ C ∈ G.maximalCliquesFinset, v ∈ C := fun v ↦ by
      simpa using G.exists_mem_maximalCliquesFinset_of_isClique (S := {v}) (by simp)
    let cV : V → Finset V := fun v ↦ (hV_cl v).choose; let E := {p : V × V // G.Adj p.1 p.2}
    have hE_cl : ∀ p : E, ∃ C ∈ G.maximalCliquesFinset, {p.1.1, p.1.2} ⊆ C := fun p ↦
      G.exists_mem_maximalCliquesFinset_of_isClique (S := {p.1.1, p.1.2}) (by
        rw [Finset.coe_pair, SimpleGraph.isClique_iff, Set.pairwise_pair]; exact fun _ ↦
          ⟨p.2, p.2.symm⟩)
    let cE : E → Finset V := fun p ↦ (hE_cl p).choose
    let fV : V → EuclideanSpace ℝ V → ℝ :=
      fun v x ↦ Real.exp (-(Ω v v * (x v - m v) * (x v - m v)) / 2)
    let fE : E → EuclideanSpace ℝ V → ℝ :=
      fun p x ↦ Real.exp (-(Ω p.1.1 p.1.2 * (x p.1.1 - m p.1.1) * (x p.1.2 - m p.1.2)) / 2)
    let φ : Finset V → EuclideanSpace ℝ V → ℝ := fun C x ↦
      (∏ v with cV v = C, fV v x) * ∏ p : E with cE p = C, fE p x
    refine ⟨c, φ, hc_pos, fun _ _ ↦ mul_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
      (Finset.prod_pos fun _ _ ↦ Real.exp_pos _), fun C x y hxy ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [φ]; congr 1
      · exact Finset.prod_congr rfl fun v hv ↦ by
          simp [fV, hxy v ((Finset.mem_filter.mp hv).2 ▸ (hV_cl v).choose_spec.2)]
      · exact Finset.prod_congr rfl fun p hp ↦ by
          have h12 : {p.1.1, p.1.2} ⊆ C := by
            rw [← (Finset.mem_filter.mp hp).2]; exact (hE_cl p).choose_spec.2
          simp [fE, hxy p.1.1 (h12 (by simp)), hxy p.1.2 (h12 (by simp))]
    · have hprod_C : (∏ C ∈ G.maximalCliquesFinset, φ C x) =
          (∏ v : V, fV v x) * ∏ p : E, fE p x := by
        simp only [φ, Finset.prod_mul_distrib]; congr 1
        · exact Finset.prod_fiberwise_of_maps_to (fun v _ ↦ (hV_cl v).choose_spec.1) _
        · exact Finset.prod_fiberwise_of_maps_to (fun p _ ↦ (hE_cl p).choose_spec.1) _
      have hquad : ⟪x - m, Ω.toEuclideanLin (x - m)⟫ =
          (∑ v : V, Ω v v * (x v - m v) * (x v - m v)) +
            ∑ p : E, Ω p.1.1 p.1.2 * (x p.1.1 - m p.1.1) * (x p.1.2 - m p.1.2) := by
        have hinner : ⟪x - m, Ω.toEuclideanLin (x - m)⟫ =
            ∑ u : V, ∑ v : V, Ω u v * (x u - m u) * (x v - m v) := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          change (Ω.toEuclideanLin (x - m)).ofLp u * (x.ofLp u - m.ofLp u) = _
          rw [show (Ω.toEuclideanLin (x - m)).ofLp = Ω.mulVec (x - m).ofLp by
            simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) Ω (x - m),
            Matrix.mulVec, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp only [PiLp.sub_apply]; ring
        have hdiag : (∑ u : V, ∑ v : V, Ω u v * (x u - m u) * (x v - m v)) =
            (∑ v : V, Ω v v * (x v - m v) * (x v - m v)) +
              ∑ u : V, ∑ v : V, if G.Adj u v then Ω u v * (x u - m u) * (x v - m v) else 0 := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]; congr 1
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
          simp only [G.loopless.irrefl, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          by_cases hadj : G.Adj u v
          · simp [hadj]
          · rw [show Ω u v = 0 from hmem.2 (Ne.symm (Finset.mem_erase.mp hv).1) hadj]; simp [hadj]
        rw [hinner, hdiag]; congr 1; rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
        exact Finset.sum_subtype (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2)
          (p := fun p : V × V ↦ G.Adj p.1 p.2) (fun _ ↦ by simp) _
      rw [multivariateGaussianPDFReal_def, hprod_C]
      simp only [fV, fE, ← Real.exp_sum, ← Real.exp_add]
      change c * Real.exp (-⟪x - m, Ω.toEuclideanLin (x - m)⟫ / 2) = _
      rw [hquad, neg_add, add_div]; simp only [Finset.sum_div, Finset.sum_neg_distrib, neg_div]
  · rintro ⟨c, φ, _, _, hdep, hprod⟩; refine ⟨hS.inv, fun i j hij hnadj ↦ ?_⟩
    rw [← condIndepFun_eval_multivariateGaussian_iff_prec_eq_zero m hS hij,
      condIndepFun_multivariateGaussian_iff_density_factorizes m hS hij]
    refine ⟨fun x ↦ c * ∏ C ∈ G.maximalCliquesFinset with i ∉ C, φ C x,
      fun x ↦ ∏ C ∈ G.maximalCliquesFinset with i ∈ C, φ C x,
      fun x y hxy ↦ congrArg (c * ·) (Finset.prod_congr rfl fun C hC ↦
        hdep C x y fun v hv ↦ hxy v fun hvi ↦ (Finset.mem_filter.mp hC).2 (hvi ▸ hv)),
      fun x y hxy ↦ Finset.prod_congr rfl fun C hC ↦ hdep C x y fun v hv ↦
        hxy v fun hvj ↦ hnadj <| G.isClique_of_mem_maximalCliquesFinset
          (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hC).2 (hvj ▸ hv) hij,
      fun x ↦ by dsimp only; rw [hprod x, ← Finset.prod_filter_mul_prod_filter_not
        G.maximalCliquesFinset (i ∈ ·) (fun C ↦ φ C x)]; ring⟩

/-- **Dempster's Gaussian precision-zero theorem and graphical Markov equivalence**. -/
theorem gaussianGraphical_precisionZero_iff_condIndep
    {Ω V : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Fintype V] [DecidableEq V] {P : Measure Ω} [IsFiniteMeasure P]
    (G : SimpleGraph V) (m : EuclideanSpace ℝ V) {S : Matrix V V ℝ} (hS : S.PosDef)
    {X : Ω → EuclideanSpace ℝ V} (hX_meas : Measurable X)
    (hX : HasLaw X (multivariateGaussian m S) P) :
    (∀ ⦃i j : V⦄, i ≠ j →
      (S⁻¹ i j = 0 ↔
        CondIndepFun (MeasurableSpace.comap (fun ω ↦ restCoords i j (X ω)) inferInstance)
          ((measurable_restCoords i j).comp hX_meas).comap_le
          (fun ω ↦ X ω i) (fun ω ↦ X ω j) P)) ∧
    (S⁻¹ ∈ graphPosDefCone G ↔
      ∀ ⦃i j : V⦄, i ≠ j → ¬ G.Adj i j →
        CondIndepFun (MeasurableSpace.comap (fun ω ↦ restCoords i j (X ω)) inferInstance)
          ((measurable_restCoords i j).comp hX_meas).comap_le
          (fun ω ↦ X ω i) (fun ω ↦ X ω j) P) ∧
    (S⁻¹ ∈ graphPosDefCone G ↔
      IsPairwiseMarkov G
        (blockCondIndep (fun v (x : EuclideanSpace ℝ V) ↦ x v) (multivariateGaussian m S))) ∧
    (S⁻¹ ∈ graphPosDefCone G ↔
      IsLocalMarkov G
        (blockCondIndep (fun v (x : EuclideanSpace ℝ V) ↦ x v) (multivariateGaussian m S))) ∧
    (S⁻¹ ∈ graphPosDefCone G ↔
      IsGlobalMarkov G
        (blockCondIndep (fun v (x : EuclideanSpace ℝ V) ↦ x v) (multivariateGaussian m S))) ∧
    (S⁻¹ ∈ graphPosDefCone G ↔
      ∃ (c : ℝ) (φ : Finset V → EuclideanSpace ℝ V → ℝ),
        0 < c ∧ (∀ C x, 0 < φ C x) ∧
        (∀ C, ∀ x y : EuclideanSpace ℝ V, (∀ v ∈ C, x v = y v) → φ C x = φ C y) ∧
        ∀ x, multivariateGaussianPDFReal m S x =
          c * ∏ C ∈ G.maximalCliquesFinset, φ C x) := by
  have hsemi := isSemiGraphoid_blockCondIndep (μ := multivariateGaussian m S)
    (fun _ ↦ by fun_prop : ∀ v : V, Measurable fun x : EuclideanSpace ℝ V ↦ x v)
  have hpair_X := fun ⦃i j : V⦄ (hij : i ≠ j) ↦
    (condIndepFun_eval_of_hasLaw_multivariateGaussian_iff hS hX_meas hX hij).symm
  have hPM := (isPairwiseMarkov_multivariateGaussian_iff_inv_mem_graphPosDefCone G m hS).symm
  have hGM : S⁻¹ ∈ graphPosDefCone G ↔ IsGlobalMarkov G
      (blockCondIndep (fun v (x : EuclideanSpace ℝ V) ↦ x v) (multivariateGaussian m S)) :=
    ⟨gaussian_isGlobalMarkov_of_inv_mem_graphPosDefCone G m hS,
      fun hg ↦ hPM.mpr (hg.isPairwiseMarkov hsemi)⟩
  refine ⟨hpair_X, ?_, hPM,
    ⟨fun hm ↦ (hGM.mp hm).isLocalMarkov, fun hl ↦ hPM.mpr (hl.isPairwiseMarkov hsemi)⟩, hGM,
    gaussian_density_cliqueFactorization_iff_inv_mem_graphPosDefCone G m hS⟩
  rw [mem_graphPosDefCone]
  exact ⟨fun ⟨_, hz⟩ _ _ hne hnadj ↦ (hpair_X hne).mp (hz hne hnadj),
    fun h ↦ ⟨hS.inv, fun _ _ hne hnadj ↦ (hpair_X hne).mpr (h hne hnadj)⟩⟩

end GaussianGraphical

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

/-- **Positive chordal MLE witness on `SimpleGraph.diamondGraph` (`Fin 4`)**. -/
private theorem witness_chordal_mle_diamondGraph :
    ∃ (T : SimpleGraph {C : Finset (Fin 4) // C ∈ SimpleGraph.diamondGraph.maximalCliquesFinset})
      (ord : Fin SimpleGraph.diamondGraph.maximalCliquesFinset.card ≃
        {C : Finset (Fin 4) // C ∈ SimpleGraph.diamondGraph.maximalCliquesFinset}),
      SimpleGraph.diamondGraph.IsJunctionTree T (fun C ↦ (C.1 : Set (Fin 4))) ∧
      SimpleGraph.HasRunningIntersection (fun i ↦ ((ord i).1 : Set (Fin 4))) ∧
      let pHat := cliqueOverSeparatorDist SimpleGraph.diamondGraph T diamondMarkovDist
      (∀ x, 0 < pHat x) ∧ pHat = diamondMarkovDist ∧ discreteKLDiv diamondMarkovDist pHat = 0 ∧
      @shannonEntropyReal (Fin 4 → Bool) _ ⊤ (configMeasure isProbDist_diamondMarkovDist) =
        (∑ C ∈ SimpleGraph.diamondGraph.maximalCliquesFinset, marginalEntropy diamondMarkovDist C) -
          ∑ S ∈ separatorFinset T,
            (separatorMultiplicity T S : ℝ) * marginalEntropy diamondMarkovDist S := by
  obtain ⟨T, ord, hJT, hrip⟩ := (isChordal_iff_exists_isJunctionTree_runningIntersection
    SimpleGraph.diamondGraph).mp SimpleGraph.isChordal_diamondGraph
  have hpos := hasPosCliqueFactorization_diamondMarkovDist.pos
  have hp_eq := funext fun x ↦ eq_cliqueOverSeparatorDist_of_isGlobalMarkov hJT
    isProbDist_diamondMarkovDist hpos isGlobalMarkov_diamondMarkovDist x
  refine ⟨T, ord, hJT, hrip, cliqueOverSeparatorDist_pos _ _ hpos, hp_eq.symm,
    by rw [← hp_eq, discreteKLDiv_self], shannonEntropyReal_configMeasure_decomposable_eq
      hJT isProbDist_diamondMarkovDist hpos isGlobalMarkov_diamondMarkovDist⟩

/-- **Positive chordal MLE witness on `SimpleGraph.pathGraph 3` (`Fin 3`)**. -/
private theorem witness_chordal_mle_pathGraph_three :
    ∃ (T : SimpleGraph {C : Finset (Fin 3) // C ∈ (SimpleGraph.pathGraph 3).maximalCliquesFinset}),
      (SimpleGraph.pathGraph 3).IsJunctionTree T (fun C ↦ (C.1 : Set (Fin 3))) ∧
      cliqueOverSeparatorDist (SimpleGraph.pathGraph 3) T pathThreeChainDist =
        pathThreeChainDist ∧
      IsGlobalMarkov (SimpleGraph.pathGraph 3) (configCondIndep isProbDist_pathThreeChainDist) := by
  obtain ⟨T, hJT⟩ := ((isChordal_perfectElimination_junctionTree_iff
    (SimpleGraph.pathGraph 3)).out 1 4).mp (SimpleGraph.isAcyclic_pathGraph 3).isChordal
  have hpos : ∀ x, 0 < pathThreeChainDist x := hasPosCliqueFactorization_pathThreeChainDist.pos
  refine ⟨T, hJT, funext fun x ↦ (eq_cliqueOverSeparatorDist_of_isGlobalMarkov hJT
    isProbDist_pathThreeChainDist hpos isGlobalMarkov_pathThreeChainDist x).symm,
    isGlobalMarkov_pathThreeChainDist⟩

/-- **Negative non-chordal sharpness witness on `SimpleGraph.cycleGraph 4`**. -/
private theorem witness_nonchordal_cycleGraph_four :
    ¬ (SimpleGraph.cycleGraph 4).IsChordal ∧
      (¬ ∃ σ : Fin 4 ≃ Fin 4, (SimpleGraph.cycleGraph 4).IsPerfectElimination σ) ∧
      (¬ ∃ T : SimpleGraph
          {C : Finset (Fin 4) // C ∈ (SimpleGraph.cycleGraph 4).maximalCliquesFinset},
        (SimpleGraph.cycleGraph 4).IsJunctionTree T (fun C ↦ (C.1 : Set (Fin 4)))) ∧
      IsGlobalMarkov (SimpleGraph.cycleGraph 4) (configCondIndep isProbDist_c4RingDist) ∧
      ¬ ∃ (r : ℕ) (S : Fin r → Finset (Fin 4)), (∀ i, (S i).card ≤ 1) ∧
        (∏ i, cylinderMarginal c4RingDist (S i : Set (Fin 4)) (fun _ ↦ false)) *
            c4RingDist (fun _ ↦ false) =
          ∏ C ∈ (SimpleGraph.cycleGraph 4).maximalCliquesFinset,
            cylinderMarginal c4RingDist (C : Set (Fin 4)) (fun _ ↦ false) :=
  ⟨SimpleGraph.not_isChordal_cycleGraph_four,
    fun h ↦ SimpleGraph.not_isChordal_cycleGraph_four
      (((isChordal_perfectElimination_junctionTree_iff _).out 1 2).mpr h),
    fun h ↦ SimpleGraph.not_isChordal_cycleGraph_four
      (((isChordal_perfectElimination_junctionTree_iff _).out 1 4).mpr h),
    isGlobalMarkov_c4RingDist, not_exists_tree_singleton_factorization_c4RingDist⟩

/-- **Precision-zero Gaussian graphical model witness on `Fin 3` (`pathThreePrecision`)**. -/
private theorem witness_gaussian_precisionZero_pathThree :
    let S : Matrix (Fin 3) (Fin 3) ℝ := pathThreePrecision⁻¹
    S.PosDef ∧ S⁻¹ ∈ graphPosDefCone pathThreeGraph ∧ S ∉ graphPosDefCone pathThreeGraph ∧
      CondIndepFun (MeasurableSpace.comap (restCoords (0 : Fin 3) 2) inferInstance)
        (measurable_restCoords (0 : Fin 3) 2).comap_le
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0)
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2)
        (multivariateGaussian 0 S) ∧
      IsGlobalMarkov pathThreeGraph
        (blockCondIndep (fun v (x : EuclideanSpace ℝ (Fin 3)) ↦ x v)
          (multivariateGaussian 0 S)) ∧
      ∃ (c : ℝ) (φ : Finset (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ),
        0 < c ∧ (∀ C x, 0 < φ C x) ∧
        (∀ C, ∀ x y : EuclideanSpace ℝ (Fin 3), (∀ v ∈ C, x v = y v) → φ C x = φ C y) ∧
        ∀ x, multivariateGaussianPDFReal 0 S x =
          c * ∏ C ∈ pathThreeGraph.maximalCliquesFinset, φ C x := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := pathThreePrecision⁻¹
  have hS : S.PosDef := posDef_pathThreePrecision.inv
  have hmain := gaussianGraphical_precisionZero_iff_condIndep pathThreeGraph 0 hS measurable_id
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hmem : S⁻¹ ∈ graphPosDefCone pathThreeGraph := by
    rw [Matrix.nonsing_inv_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp posDef_pathThreePrecision.isUnit)]
    exact pathThreePrecision_mem_graphPosDefCone
  exact ⟨hS, hmem, not_mem_graphPosDefCone_pathThreeCov,
    hmain.2.1.mp hmem (i := (0 : Fin 3)) (j := 2) (by decide) (by simp),
    hmain.2.2.2.2.1.mp hmem, hmain.2.2.2.2.2.mp hmem⟩

end ConcreteWitnesses

end PaperLib.Statistics.LauritzenHSICTukey
