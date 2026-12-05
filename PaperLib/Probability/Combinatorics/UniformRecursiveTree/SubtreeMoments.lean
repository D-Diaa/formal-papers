module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Probability.Combinatorics.UniformRecursiveTree.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.SimpleGraph
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Descendant Subtree Decompositions and Pólya-Urn Moments in Recursive Trees

This module builds on `PaperLib.Probability.Combinatorics.UniformRecursiveTree.Basic` to develop
the theory of descendant subtree sizes in uniform random recursive trees on `Fin n`:

1. **Descendant subtree finsets (`SimpleGraph.IsIncreasingReachable`,
   `SimpleGraph.increasingSubtreeFinset`)**: reachability via strictly label-increasing walks and
   equivalence with rooted tree sectors `(hG.isTree hn).sector ⟨0, hn⟩ v`.
2. **Vertex-deletion component decompositions
   (`SimpleGraph.IsIncreasingTree.sdiff_increasingSubtreeFinset_subset_supp`,
   `SimpleGraph.IsIncreasingTree.image_supp_one_eq_increasingSubtreeFinset`,
   `SimpleGraph.IsIncreasingTree.image_supp_subset_sdiff_of_ne_one`)**: deleting a positive vertex
   `v > 0` leaves the complement outside `T_v` connected to the root `0`, while deleting the root
   `0` isolates `T_1` as the exact connected component of vertex `1`.
3. **Uniform size law and Pólya-urn moments
   (`SimpleGraph.uniformRecursiveTreeMeasure_real_card_increasingSubtree_one`,
   `SimpleGraph.integral_card_increasingSubtreeFinset`,
   `SimpleGraph.integral_card_increasingSubtreeFinset_mul_add_one`)**: `(G.increasingSubtreeFinset
   1).card` is uniformly distributed on `Finset.Icc 1 (n - 1)` for `2 ≤ n`, and the subtree sizes
   satisfy `𝔼[|T_v|] = n / (v + 1)` and `𝔼[|T_v|(|T_v| + 1)] = 2 n (n + 1) / ((v + 1)(v + 2))`.

## Main declarations

- `SimpleGraph.IsIncreasingReachable`, `SimpleGraph.increasingSubtreeFinset`,
  `SimpleGraph.IsIncreasingTree.coe_increasingSubtreeFinset_eq_sector`,
  `SimpleGraph.IsIncreasingTree.sdiff_increasingSubtreeFinset_subset_supp`,
  `SimpleGraph.IsIncreasingTree.image_supp_one_eq_increasingSubtreeFinset`,
  `SimpleGraph.IsIncreasingTree.image_supp_subset_sdiff_of_ne_one`,
  `SimpleGraph.uniformRecursiveTreeMeasure_real_card_increasingSubtree_one`,
  `SimpleGraph.integral_card_increasingSubtreeFinset`,
  `SimpleGraph.integral_card_increasingSubtreeFinset_mul_add_one`
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset

private abbrev RawAtt (n : ℕ) : Type := ∀ i : {i : Fin n // 0 < (i : ℕ)}, Fin (i : ℕ)

private abbrev rawTree (n : ℕ) : RawAtt n → SimpleGraph (Fin n) :=
  PaperLib.SimpleGraph.recursiveTreeOfParent

private lemma measurable_rawTree (n : ℕ) : Measurable (rawTree n) :=
  measurable_iff_adj.mpr fun _ _ ↦ measurable_of_countable _

private noncomputable abbrev attMeasure (n : ℕ) : Measure (RawAtt n) :=
  Measure.pi fun i : {i : Fin n // 0 < (i : ℕ)} ↦
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i : ℕ)))

private lemma isProbabilityMeasure_attFactor (n : ℕ) (i : {i : Fin n // 0 < (i : ℕ)}) :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i : ℕ)))) :=
  let _ : Nonempty (Fin (i : ℕ)) := ⟨⟨0, i.2⟩⟩; inferInstance

private instance instIsProbabilityMeasureAttMeasure (n : ℕ) : IsProbabilityMeasure (attMeasure n) :=
  by have := isProbabilityMeasure_attFactor n; exact Measure.pi.instIsProbabilityMeasure _

private lemma attMeasure_eq_uniformRecursiveTreeMeasure (n : ℕ) :
    (attMeasure n).map (rawTree n) = PaperLib.SimpleGraph.uniformRecursiveTreeMeasure n := by
  rw [PaperLib.SimpleGraph.uniformRecursiveTreeMeasure_def]

private lemma attMeasure_singleton {n : ℕ} (π : RawAtt n) :
    attMeasure n {π} = 1 / ((n - 1).factorial : ℝ≥0∞) := by
  have := isProbabilityMeasure_attFactor n
  have hmap : attMeasure n {π} =
      PaperLib.SimpleGraph.uniformRecursiveTreeMeasure n {rawTree n π} := by
    rw [← attMeasure_eq_uniformRecursiveTreeMeasure,
      Measure.map_apply (measurable_rawTree n) (measurableSet_singleton _)]
    have hpre : rawTree n ⁻¹' {rawTree n π} = {π} := by
      ext σ; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ congrArg (rawTree n) h⟩
      refine (PaperLib.SimpleGraph.attachmentSeqEquivIncreasingTree n).injective ?_
      rw [PaperLib.SimpleGraph.attachmentSeqEquivIncreasingTree_apply,
        PaperLib.SimpleGraph.attachmentSeqEquivIncreasingTree_apply]
      exact Subtype.ext h
    rw [hpre]
  rw [hmap, PaperLib.SimpleGraph.uniformRecursiveTreeMeasure_singleton_of_isIncreasingTree
    (PaperLib.SimpleGraph.isIncreasingTree_recursiveTreeOfParent π)]

/-! ### 1. Descendant subtree sizes, vertex cuts, and Pólya-urn moments -/

section DescendantSubtrees

/-- Vertex `w` is reachable from `v` in `G` via a strictly label-increasing walk
`v = x₀ < x₁ < ⋯ < xᵣ = w`. -/
def IsIncreasingReachable {n : ℕ} (G : SimpleGraph (Fin n)) (v w : Fin n) : Prop :=
  ∃ p : G.Walk v w, p.support.IsChain (· < ·)

/-- Definitional unfolding of `SimpleGraph.IsIncreasingReachable`. -/
theorem isIncreasingReachable_def {n : ℕ} (G : SimpleGraph (Fin n)) (v w : Fin n) :
    G.IsIncreasingReachable v w = ∃ p : G.Walk v w, p.support.IsChain (· < ·) := rfl

/-- The finite set of vertices in `G` reachable from `v` along a strictly label-increasing path. -/
noncomputable def increasingSubtreeFinset {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Finset (Fin n) :=
  let _ := Classical.decPred (G.IsIncreasingReachable v)
  Finset.univ.filter (G.IsIncreasingReachable v)

/-- Definitional unfolding of `SimpleGraph.increasingSubtreeFinset`. -/
theorem increasingSubtreeFinset_def {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    [DecidablePred (G.IsIncreasingReachable v)] :
    G.increasingSubtreeFinset v = Finset.univ.filter (G.IsIncreasingReachable v) := by
  ext w; simp [increasingSubtreeFinset]

@[simp, grind =]
theorem mem_increasingSubtreeFinset_iff {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n} :
    w ∈ G.increasingSubtreeFinset v ↔ G.IsIncreasingReachable v w := by
  simp [increasingSubtreeFinset]

private lemma isPath_of_support_isChain_lt {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {p : G.Walk u v} (hp : p.support.IsChain (· < ·)) : p.IsPath :=
  Walk.IsPath.mk' ((List.isChain_iff_pairwise.mp hp).imp ne_of_lt)

private lemma head?_support_eq {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.head? = some u := by cases p <;> rfl

private lemma support_append_isChain_lt {n : ℕ} {G : SimpleGraph (Fin n)} {u v w : Fin n} :
    ∀ {p : G.Walk u v} {q : G.Walk v w},
      p.support.IsChain (· < ·) → q.support.IsChain (· < ·) → (p.append q).support.IsChain (· < ·)
  | .nil, q, _, hq => by simpa using hq
  | .cons (v := x) _ p, q, hp, hq => by
    have hp' := List.isChain_cons.mp hp
    have htail := support_append_isChain_lt hp'.2 hq
    rw [Walk.cons_append, Walk.support_cons, List.isChain_cons]
    refine ⟨fun y hy ↦ ?_, htail⟩
    have hyx : y = x := Option.some.inj (hy.symm.trans (head?_support_eq (p.append q)))
    subst hyx; exact hp'.1 _ (head?_support_eq p)

private lemma support_right_isChain_lt_of_append {n : ℕ} {G : SimpleGraph (Fin n)} {u v w : Fin n} :
    ∀ {p : G.Walk u v} {q : G.Walk v w},
      (p.append q).support.IsChain (· < ·) → q.support.IsChain (· < ·)
  | .nil, q, h => by simpa using h
  | .cons _ p, q, h => support_right_isChain_lt_of_append (p := p) (List.isChain_cons.mp h).2

private lemma le_of_isIncreasingReachable {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n}
    (h : G.IsIncreasingReachable v w) : v ≤ w := by
  obtain ⟨p, hp⟩ := h
  rcases eq_or_ne v w with rfl | _
  · exact le_rfl
  · have hpair := List.isChain_iff_pairwise.mp hp
    cases hp_sup : p.support with
    | nil => exact (Walk.support_ne_nil p hp_sup).elim
    | cons z zs =>
      have hz : z = v :=
        Option.some.inj ((congrArg List.head? hp_sup).symm.trans (head?_support_eq p))
      subst hz
      rcases List.mem_cons.mp (hp_sup ▸ Walk.end_mem_support p) with rfl | hxs
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp (hp_sup ▸ hpair)).1 w hxs)

/-- In any increasing tree `G` on `Fin n` (`0 < n`), `G.increasingSubtreeFinset v` coincides with
the rooted tree sector `(hG.isTree hn).sector ⟨0, hn⟩ v`. -/
theorem IsIncreasingTree.coe_increasingSubtreeFinset_eq_sector {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : PaperLib.SimpleGraph.IsIncreasingTree G) (hn : 0 < n) (v : Fin n) :
    (G.increasingSubtreeFinset v : Set (Fin n)) = (hG.isTree hn).sector ⟨0, hn⟩ v := by
  ext w; let hT := hG.isTree hn; let o : Fin n := ⟨0, hn⟩
  simp only [Finset.mem_coe, mem_increasingSubtreeFinset_iff, IsTree.mem_sector_iff,
    IsTree.isAncestor_def]
  constructor
  · rintro ⟨q, hq⟩
    have happ := support_append_isChain_lt
      (hG.support_isChain_lt_of_isPath hn (hT.uniquePath_isPath o v)) hq
    rw [← hT.uniquePath_eq_of_isPath (isPath_of_support_isChain_lt happ)]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (Walk.end_mem_support _))
  · intro hv
    have happ := hT.uniquePath_append_of_mem_support hv
    have hchain := hG.support_isChain_lt_of_isPath hn (hT.uniquePath_isPath o w)
    rw [← happ] at hchain
    exact ⟨hT.uniquePath v w, support_right_isChain_lt_of_append hchain⟩

private def liftWalkInduceCompl {V : Type*} {G : SimpleGraph V} (c : V) :
    ∀ {u w : V} (p : G.Walk u w), (∀ z ∈ p.support, z ≠ c) →
      ∀ (hu : u ≠ c) (hw : w ≠ c), (G.induce ({c}ᶜ : Set V)).Walk ⟨u, hu⟩ ⟨w, hw⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons hadj p, hsupp, hu, hw =>
    have hx : _ ≠ c := hsupp _ (List.mem_cons_of_mem _ (Walk.start_mem_support p))
    .cons (by simpa using hadj)
      (liftWalkInduceCompl c p (fun z hz ↦ hsupp z (List.mem_cons_of_mem _ hz)) hx hw)

/-- In an increasing tree `G` on `Fin n` (`0 < n`), deleting any positive vertex `v > 0` keeps
`Finset.univ \ G.increasingSubtreeFinset v` inside the connected component of `⟨0, hn⟩` in
`G.induce {v}ᶜ`. -/
theorem IsIncreasingTree.sdiff_increasingSubtreeFinset_subset_supp {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : PaperLib.SimpleGraph.IsIncreasingTree G) (hn : 0 < n)
    {v : Fin n} (hv : 0 < (v : ℕ)) :
    ((Finset.univ \ G.increasingSubtreeFinset v : Finset (Fin n)) : Set (Fin n)) ⊆
      Subtype.val '' ((G.induce ({v}ᶜ : Set (Fin n))).connectedComponentMk
        ⟨⟨0, hn⟩, fun h ↦ by
          have hv0 : (0 : ℕ) = (v : ℕ) := congrArg Fin.val h; omega⟩).supp := by
  intro w hw; have hw_not : w ∉ G.increasingSubtreeFinset v := (Finset.mem_sdiff.mp hw).2
  have hT := hG.isTree hn; let o : Fin n := ⟨0, hn⟩
  have hov : o ≠ v := fun h ↦ by have hv0 : (0 : ℕ) = (v : ℕ) := congrArg Fin.val h; omega
  have hv_not_supp : v ∉ (hT.uniquePath o w).support := fun hmem ↦
    hw_not (Finset.mem_coe.mp <|
      (IsIncreasingTree.coe_increasingSubtreeFinset_eq_sector hG hn v).symm ▸ hmem)
  have hsupp : ∀ z ∈ (hT.uniquePath o w).support, z ≠ v := fun _ hz hzv ↦ hv_not_supp (hzv ▸ hz)
  have hwv : w ≠ v := hsupp w (Walk.end_mem_support _)
  refine ⟨⟨w, hwv⟩, ?_, rfl⟩
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  exact (liftWalkInduceCompl v (hT.uniquePath o w) hsupp hov hwv).reachable.symm

/-- For `2 ≤ n` and any increasing tree `G` on `Fin n`, `G.increasingSubtreeFinset ⟨1, _⟩` is the
exact vertex set of the connected component of `⟨1, _⟩` in `G.induce {⟨0, _⟩}ᶜ`. -/
theorem IsIncreasingTree.image_supp_one_eq_increasingSubtreeFinset {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : PaperLib.SimpleGraph.IsIncreasingTree G) (hn : 2 ≤ n) :
    Subtype.val '' ((G.induce ({(⟨0, by omega⟩ : Fin n)}ᶜ : Set (Fin n))).connectedComponentMk
      ⟨⟨1, by omega⟩, by intro h; have : (1 : ℕ) = 0 := congrArg Fin.val h; omega⟩).supp =
      (G.increasingSubtreeFinset ⟨1, by omega⟩ : Set (Fin n)) := by
  classical
  let o : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩
  have hv₁o : v₁ ≠ o := by intro h; have : (1 : ℕ) = 0 := congrArg Fin.val h; omega
  have hT := hG.isTree (by omega : 0 < n)
  obtain ⟨u₀, ⟨hu₀, hadj₀⟩, _⟩ :=
    PaperLib.SimpleGraph.isIncreasingTree_iff.mp hG v₁ (by simp [v₁])
  have hu₀_eq : u₀ = o := Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp hu₀))
  subst hu₀_eq
  ext w
  constructor
  · rintro ⟨⟨w, _⟩, hwC, rfl⟩
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hwC
    obtain ⟨qH, hqH⟩ := hwC.symm.exists_isPath
    let emb := Embedding.induce ({o}ᶜ : Set (Fin n)) (G := G)
    let qG : G.Walk v₁ w := qH.map emb.toHom
    have hqG_path : qG.IsPath := hqH.map emb.injective
    have ho_not : o ∉ qG.support := by
      intro ho; change o ∈ (qH.map emb.toHom).support at ho; rw [Walk.support_map] at ho
      obtain ⟨z, _, hz⟩ := List.mem_map.mp ho; exact z.2 (by simpa [emb] using hz)
    have heq := hT.uniquePath_eq_of_isPath (hqG_path.cons ho_not (h := hadj₀))
    rw [IsIncreasingTree.coe_increasingSubtreeFinset_eq_sector hG (by omega) v₁,
      IsTree.mem_sector_iff, IsTree.isAncestor_def, ← heq]
    simp [Walk.support_cons]
  · intro hw
    obtain ⟨q, hq⟩ := mem_increasingSubtreeFinset_iff.mp hw
    have hsupp : ∀ z ∈ q.support, z ≠ o := fun z hz ↦ by
      cases hq_sup : q.support with
      | nil => exact (Walk.support_ne_nil q hq_sup).elim
      | cons z₀ zs =>
        have hz₀ : z₀ = v₁ :=
          Option.some.inj ((congrArg List.head? hq_sup).symm.trans (head?_support_eq q))
        subst hz₀
        rcases List.mem_cons.mp (hq_sup ▸ hz) with rfl | hxs
        · exact hv₁o
        · have hlt := (List.pairwise_cons.mp (hq_sup ▸ List.isChain_iff_pairwise.mp hq)).1 z hxs
          intro hzo; subst hzo; simp [o, v₁] at hlt
    have hwo : w ≠ o := hsupp w (Walk.end_mem_support _)
    refine ⟨⟨w, hwo⟩, ?_, rfl⟩
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact (liftWalkInduceCompl o q hsupp hv₁o hwo).reachable.symm

/-- Every connected component of `G.induce {⟨0, _⟩}ᶜ` distinct from that of `⟨1, _⟩` is contained
in `Finset.univ \ insert ⟨0, _⟩ (G.increasingSubtreeFinset ⟨1, _⟩)`. -/
theorem IsIncreasingTree.image_supp_subset_sdiff_of_ne_one {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : PaperLib.SimpleGraph.IsIncreasingTree G) (hn : 2 ≤ n)
    (C : (G.induce ({(⟨0, by omega⟩ : Fin n)}ᶜ : Set (Fin n))).ConnectedComponent)
    (hC : C ≠ (G.induce ({(⟨0, by omega⟩ : Fin n)}ᶜ : Set (Fin n))).connectedComponentMk
      ⟨⟨1, by omega⟩, by intro h; have : (1 : ℕ) = 0 := congrArg Fin.val h; omega⟩) :
    Subtype.val '' C.supp ⊆
      ((Finset.univ \ insert ⟨0, by omega⟩ (G.increasingSubtreeFinset ⟨1, by omega⟩) :
        Finset (Fin n)) : Set (Fin n)) := by
  rintro w ⟨⟨w, hwo⟩, hwC, rfl⟩
  rw [Finset.coe_sdiff, Finset.coe_univ, Finset.coe_insert]; refine ⟨Set.mem_univ w, ?_⟩
  rintro (rfl | hwT)
  · exact hwo rfl
  · rw [← IsIncreasingTree.image_supp_one_eq_increasingSubtreeFinset hG hn] at hwT
    obtain ⟨⟨z, _⟩, hzC₁, hzw⟩ := hwT; dsimp at hzw; subst hzw
    rw [ConnectedComponent.mem_supp_iff] at hwC hzC₁; exact hC (hwC.symm.trans hzC₁)

private def rawSuccEquiv {n : ℕ} (hn : 0 < n) :
    RawAtt (n + 1) ≃ RawAtt n × Fin n where
  toFun π := (fun i ↦ π ⟨Fin.castLE (Nat.le_succ n) i.1, i.2⟩, π ⟨Fin.last n, hn⟩)
  invFun p i :=
    if h : (i.1 : ℕ) < n then p.1 ⟨⟨(i.1 : ℕ), h⟩, i.2⟩
    else Fin.cast (by have := i.1.isLt; omega) p.2
  left_inv π := by
    funext i; dsimp
    split_ifs with h
    · exact Fin.ext rfl
    · have hi : i = ⟨Fin.last n, hn⟩ := by apply Subtype.ext; ext; have := i.1.isLt; simp; omega
      subst hi; rfl
  right_inv p := by
    rcases p with ⟨π, q⟩; ext i
    · dsimp; split_ifs with hlt
      · rfl
      · exfalso; exact hlt i.1.isLt
    · dsimp; simp

private lemma map_rawSuccEquiv_attMeasure {n : ℕ} (hn : 0 < n) :
    (attMeasure (n + 1)).map (rawSuccEquiv hn) =
      (attMeasure n).prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))) := by
  have := isProbabilityMeasure_attFactor n; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  ext A
  rw [← (Set.toFinite A).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun ⟨π, p⟩ _ ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hpre : rawSuccEquiv hn ⁻¹' {(π, p)} = {(rawSuccEquiv hn).symm (π, p)} := by
    ext y; simp [Equiv.eq_symm_apply]
  rw [hpre, attMeasure_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    attMeasure_singleton, ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel, one_div]
  rw [show n.factorial = n * (n - 1).factorial from by
    rcases n with _ | m; · omega
    · simp [Nat.factorial_succ],
    Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)))
      (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]

private lemma integral_uniformRecursiveTreeMeasure_succ {n : ℕ} (hn : 0 < n)
    (φ : SimpleGraph (Fin (n + 1)) → ℝ) :
    ∫ G, φ G ∂(PaperLib.SimpleGraph.uniformRecursiveTreeMeasure (n + 1)) =
      ∫ π, ((n : ℝ)⁻¹ * ∑ p : Fin n,
        φ (rawTree (n + 1) ((rawSuccEquiv hn).symm (π, p))))
        ∂(attMeasure n) := by
  have := isProbabilityMeasure_attFactor n; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← attMeasure_eq_uniformRecursiveTreeMeasure,
    integral_map (measurable_rawTree (n + 1)).aemeasurable .of_discrete]
  have hpush : ∫ y, φ (rawTree (n + 1) y) ∂(attMeasure (n + 1)) =
      ∫ x : RawAtt n × Fin n,
        φ (rawTree (n + 1) ((rawSuccEquiv hn).symm x))
        ∂((attMeasure (n + 1)).map (rawSuccEquiv hn)) := by
    rw [integral_map (measurable_of_countable _).aemeasurable .of_discrete]; simp
  rw [hpush, map_rawSuccEquiv_attMeasure hn, integral_prod _ Integrable.of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun π ↦ ?_)
  change (∫ y : Fin n, φ (rawTree (n + 1) ((rawSuccEquiv hn).symm (π, y)))
      ∂(ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)))) = _
  rw [TauCeti.Probability.integral_uniformOn_univ]; simp [Fintype.card_fin, smul_eq_mul]

private lemma card_increasingSubtreeFinset_succ {n : ℕ} (hn : 0 < n) (π : RawAtt n)
    (p : Fin n) (u : Fin n) :
    ((rawTree (n + 1) ((rawSuccEquiv hn).symm (π, p))).increasingSubtreeFinset
        (Fin.castSucc u)).card =
      if p ∈ (rawTree n π).increasingSubtreeFinset u then
        ((rawTree n π).increasingSubtreeFinset u).card + 1
      else ((rawTree n π).increasingSubtreeFinset u).card := by
  let π_next := (rawSuccEquiv hn).symm (π, p)
  let G := rawTree n π; let G_next := rawTree (n + 1) π_next
  have hG : PaperLib.SimpleGraph.IsIncreasingTree G :=
    PaperLib.SimpleGraph.isIncreasingTree_recursiveTreeOfParent π
  have hG_next : PaperLib.SimpleGraph.IsIncreasingTree G_next :=
    PaperLib.SimpleGraph.isIncreasingTree_recursiveTreeOfParent π_next
  have hT := hG.isTree hn; have hT_next := hG_next.isTree (Nat.succ_pos n)
  let o : Fin n := ⟨0, hn⟩; let o_next : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  have hcomap : G_next.comap Fin.castSucc = G := by
    have h1 := PaperLib.SimpleGraph.comap_castLE_recursiveTreeOfParent (Nat.le_succ n)
      (π_next : PaperLib.SimpleGraph.AttachmentSeq (n + 1))
    have h2 : PaperLib.SimpleGraph.attachmentSeqRestrict (Nat.le_succ n)
          (π_next : PaperLib.SimpleGraph.AttachmentSeq (n + 1)) =
        (π : PaperLib.SimpleGraph.AttachmentSeq n) := by
      funext i
      exact (PaperLib.SimpleGraph.attachmentSeqRestrict_apply (Nat.le_succ n)
        (π_next : PaperLib.SimpleGraph.AttachmentSeq (n + 1)) i).trans
        (congrArg (fun f : RawAtt n ↦ f i)
          (congrArg Prod.fst ((rawSuccEquiv hn).apply_symm_apply (π, p))))
    change G_next.comap (Fin.castLE (Nat.le_succ n)) =
      PaperLib.SimpleGraph.recursiveTreeOfParent (π : PaperLib.SimpleGraph.AttachmentSeq n)
    rw [← h2]; exact h1
  let f : G →g G_next := ⟨Fin.castSucc, fun {_ _} h ↦ by rw [← hcomap] at h; exact h⟩
  have hf_inj : Function.Injective f := Fin.castSucc_injective n
  have hpath_cast : ∀ w : Fin n,
      ((hT.uniquePath o w).map f) = hT_next.uniquePath o_next (Fin.castSucc w) := fun w ↦
    hT_next.uniquePath_eq_of_isPath ((hT.uniquePath_isPath o w).map hf_inj)
  have hmem_cast : ∀ w : Fin n,
      Fin.castSucc w ∈ G_next.increasingSubtreeFinset (Fin.castSucc u) ↔
        w ∈ G.increasingSubtreeFinset u := fun w ↦ by
    rw [← Finset.mem_coe, ← Finset.mem_coe,
      IsIncreasingTree.coe_increasingSubtreeFinset_eq_sector hG_next (Nat.succ_pos n),
      IsIncreasingTree.coe_increasingSubtreeFinset_eq_sector hG hn,
      IsTree.mem_sector_iff, IsTree.mem_sector_iff, IsTree.isAncestor_def, IsTree.isAncestor_def,
      ← hpath_cast w, Walk.support_map]
    refine ⟨fun h ↦ ?_, fun h ↦ List.mem_map_of_mem h⟩
    obtain ⟨z, hz, heq⟩ := List.mem_map.mp h; exact (hf_inj heq) ▸ hz
  have hadj_p : G_next.Adj (Fin.castSucc p) (Fin.last n) := by
    rw [PaperLib.SimpleGraph.recursiveTreeOfParent_adj_of_lt π_next (Fin.castSucc_lt_last p)]
    have hπ : π_next ⟨Fin.last n, hn⟩ = p :=
      congrArg Prod.snd ((rawSuccEquiv hn).apply_symm_apply (π, p))
    rw [hπ]; rfl
  have hmem_last : Fin.last n ∈ G_next.increasingSubtreeFinset (Fin.castSucc u) ↔
      p ∈ G.increasingSubtreeFinset u := by
    have hlast_not : Fin.last n ∉ ((hT.uniquePath o p).map f).support := by
      rw [Walk.support_map]
      intro hmem; obtain ⟨z, _, hz⟩ := List.mem_map.mp hmem; exact (Fin.castSucc_lt_last z).ne hz
    have hconcat_path : (((hT.uniquePath o p).map f).concat hadj_p).IsPath :=
      ((hT.uniquePath_isPath o p).map hf_inj).concat hlast_not hadj_p
    have heq_last : ((hT.uniquePath o p).map f).concat hadj_p =
        hT_next.uniquePath o_next (Fin.last n) :=
      hT_next.uniquePath_eq_of_isPath hconcat_path
    rw [← Finset.mem_coe, ← Finset.mem_coe,
      IsIncreasingTree.coe_increasingSubtreeFinset_eq_sector hG_next (Nat.succ_pos n),
      IsIncreasingTree.coe_increasingSubtreeFinset_eq_sector hG hn,
      IsTree.mem_sector_iff, IsTree.mem_sector_iff, IsTree.isAncestor_def, IsTree.isAncestor_def,
      ← heq_last, Walk.support_concat, List.mem_append, List.mem_singleton,
      or_iff_left (Fin.castSucc_lt_last u).ne, Walk.support_map]
    refine ⟨fun h ↦ ?_, fun h ↦ List.mem_map_of_mem h⟩
    obtain ⟨z, hz, heq⟩ := List.mem_map.mp h; exact (hf_inj heq) ▸ hz
  let mapped : Finset (Fin (n + 1)) := (G.increasingSubtreeFinset u).map Fin.castSuccEmb
  have hlast_not_mapped : Fin.last n ∉ mapped := by
    simp only [mapped, Finset.mem_map, Fin.castSuccEmb_apply]
    rintro ⟨z, _, hz⟩; exact (Fin.castSucc_lt_last z).ne hz
  split_ifs with hp
  · have hset : G_next.increasingSubtreeFinset (Fin.castSucc u) = insert (Fin.last n) mapped := by
      ext w; rcases Fin.eq_castSucc_or_eq_last w with ⟨w', rfl⟩ | rfl
      · simp [mapped, hmem_cast w', (Fin.castSucc_lt_last w').ne]
      · simp [hmem_last.mpr hp]
    rw [hset, Finset.card_insert_of_notMem hlast_not_mapped, Finset.card_map]
  · have hset : G_next.increasingSubtreeFinset (Fin.castSucc u) = mapped := by
      ext w; rcases Fin.eq_castSucc_or_eq_last w with ⟨w', rfl⟩ | rfl
      · simp [mapped, hmem_cast w']
      · simp [hlast_not_mapped, mt hmem_last.mp hp]
    rw [hset, Finset.card_map]

private lemma sum_ite_mem_finset_fin {m : ℕ} (T : Finset (Fin m)) (a b : ℝ) :
    (∑ p : Fin m, if p ∈ T then a else b) = (T.card : ℝ) * a + ((m : ℝ) - T.card) * b := by
  classical
  have hT_le : T.card ≤ m := T.card_le_univ.trans_eq (Fintype.card_fin m)
  have hnot : (Finset.univ.filter (· ∉ T)).card = m - T.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (· ∈ T) (s := Finset.univ)
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hsplit
    omega
  rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, hnot, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hT_le]

@[simp]
private lemma increasingSubtreeFinset_last {n : ℕ} (G : SimpleGraph (Fin (n + 1))) :
    G.increasingSubtreeFinset (Fin.last n) = {Fin.last n} := by
  ext w; simp only [mem_increasingSubtreeFinset_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ le_antisymm (Fin.le_last w) (le_of_isIncreasingReachable h),
    fun h ↦ h ▸ ⟨.nil, List.IsChain.singleton _⟩⟩

/-- **Uniform law of the descendant subtree size of vertex `1`**: for `2 ≤ n` and every
`s ∈ Finset.Icc 1 (n - 1)`, the subtree size `(G.increasingSubtreeFinset ⟨1, _⟩).card` takes value
`s` with probability `1 / (n - 1)`. -/
theorem uniformRecursiveTreeMeasure_real_card_increasingSubtree_one {n s : ℕ} (hn : 2 ≤ n)
    (hs : s ∈ Finset.Icc 1 (n - 1)) :
    (PaperLib.SimpleGraph.uniformRecursiveTreeMeasure n).real
        {G | (G.increasingSubtreeFinset ⟨1, by omega⟩).card = s} =
      1 / ((n - 1 : ℕ) : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d generalizing s with
  | zero =>
    have hs1 : s = 1 := by have hm := Finset.mem_Icc.mp hs; omega
    subst hs1
    have hset : {G : SimpleGraph (Fin 2) | (G.increasingSubtreeFinset ⟨1, by omega⟩).card = 1} =
        Set.univ := by
      ext G
      have hlast : (⟨1, by omega⟩ : Fin 2) = Fin.last 1 := rfl
      rw [hlast]; simp only [increasingSubtreeFinset_last, Finset.card_singleton, Set.mem_ofPred_eq,
        Set.mem_univ]
    rw [hset, probReal_univ]; norm_num
  | succ d ih =>
    let m := 2 + d; have hm_pos : 0 < m := by omega
    change (PaperLib.SimpleGraph.uniformRecursiveTreeMeasure (m + 1)).real
        {G | (G.increasingSubtreeFinset (Fin.castSucc (⟨1, by omega⟩ : Fin m))).card = s} =
      1 / ((m + 1 - 1 : ℕ) : ℝ)
    let u₁ : Fin m := ⟨1, by omega⟩
    let E : Set (SimpleGraph (Fin (m + 1))) :=
      {G | (G.increasingSubtreeFinset (Fin.castSucc u₁)).card = s}
    rw [← integral_indicator_one (s := E) (Set.toFinite E).measurableSet,
      integral_uniformRecursiveTreeMeasure_succ hm_pos]
    have hinner : ∀ π : RawAtt m,
        (m : ℝ)⁻¹ * (∑ p : Fin m, E.indicator (1 : SimpleGraph (Fin (m + 1)) → ℝ)
          (rawTree (m + 1) ((rawSuccEquiv hm_pos).symm (π, p)))) =
        (if ((rawTree m π).increasingSubtreeFinset u₁).card + 1 = s then
          (((rawTree m π).increasingSubtreeFinset u₁).card : ℝ) / m else 0) +
        (if ((rawTree m π).increasingSubtreeFinset u₁).card = s then
          ((m : ℝ) - ((rawTree m π).increasingSubtreeFinset u₁).card) / m else 0) := by
      intro π; let T := (rawTree m π).increasingSubtreeFinset u₁
      have hterm : ∀ p : Fin m,
          E.indicator (1 : SimpleGraph (Fin (m + 1)) → ℝ)
            (rawTree (m + 1) ((rawSuccEquiv hm_pos).symm (π, p))) =
          if p ∈ T then (if T.card + 1 = s then 1 else 0)
          else (if T.card = s then 1 else 0) := fun p ↦ by
        simp only [Set.indicator_apply, Pi.one_apply, E, Set.mem_ofPred_eq,
          card_increasingSubtreeFinset_succ hm_pos π p u₁, T]; split_ifs <;> rfl
      simp_rw [hterm, sum_ite_mem_finset_fin]
      split_ifs <;> field_simp [show (m : ℝ) ≠ 0 by positivity] <;> ring
    simp_rw [hinner]
    let f₁ : SimpleGraph (Fin m) → ℝ := fun G ↦
      if (G.increasingSubtreeFinset u₁).card + 1 = s then
        ((G.increasingSubtreeFinset u₁).card : ℝ) / m else 0
    let f₂ : SimpleGraph (Fin m) → ℝ := fun G ↦
      if (G.increasingSubtreeFinset u₁).card = s then
        ((m : ℝ) - (G.increasingSubtreeFinset u₁).card) / m else 0
    have hint : ∫ π, (f₁ (rawTree m π) + f₂ (rawTree m π)) ∂(attMeasure m) =
        ∫ G, f₁ G ∂(PaperLib.SimpleGraph.uniformRecursiveTreeMeasure m) +
          ∫ G, f₂ G ∂(PaperLib.SimpleGraph.uniformRecursiveTreeMeasure m) := by
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        ← attMeasure_eq_uniformRecursiveTreeMeasure m,
        integral_map (measurable_rawTree m).aemeasurable .of_discrete,
        integral_map (measurable_rawTree m).aemeasurable .of_discrete]
    change ∫ π, (f₁ (rawTree m π) + f₂ (rawTree m π)) ∂(attMeasure m) = _
    rw [hint]
    have hbounds : ∀ᵐ G ∂(PaperLib.SimpleGraph.uniformRecursiveTreeMeasure m),
        1 ≤ (G.increasingSubtreeFinset u₁).card ∧ (G.increasingSubtreeFinset u₁).card ≤ m - 1 := by
      filter_upwards
        [PaperLib.SimpleGraph.ae_isIncreasingTree_uniformRecursiveTreeMeasure m] with G _
      have hmem1 : u₁ ∈ G.increasingSubtreeFinset u₁ :=
        mem_increasingSubtreeFinset_iff.mpr ⟨.nil, List.IsChain.singleton _⟩
      have hnot0 : (⟨0, hm_pos⟩ : Fin m) ∉ G.increasingSubtreeFinset u₁ := fun h0 ↦ by
        have hle := le_of_isIncreasingReachable (mem_increasingSubtreeFinset_iff.mp h0)
        simp [u₁] at hle
      have hsub : G.increasingSubtreeFinset u₁ ⊆ Finset.univ.erase ⟨0, hm_pos⟩ :=
        fun x hx ↦ Finset.mem_erase.mpr ⟨fun hx0 ↦ hnot0 (hx0 ▸ hx), Finset.mem_univ x⟩
      exact ⟨Finset.card_pos.mpr ⟨u₁, hmem1⟩,
        (Finset.card_le_card hsub).trans_eq (by simp [Fintype.card_fin])⟩
    obtain ⟨hs1, hsm⟩ := Finset.mem_Icc.mp hs
    simp only [Nat.add_sub_cancel] at hsm ⊢
    have hf₁_eval : ∫ G, f₁ G ∂(PaperLib.SimpleGraph.uniformRecursiveTreeMeasure m) =
        if 2 ≤ s then (((s - 1 : ℕ) : ℝ) / m) * (1 / ((m - 1 : ℕ) : ℝ)) else 0 := by
      split_ifs with hs2
      · have hcongr : f₁ =ᵐ[PaperLib.SimpleGraph.uniformRecursiveTreeMeasure m]
            {G : SimpleGraph (Fin m) | (G.increasingSubtreeFinset u₁).card = s - 1}.indicator
              (fun _ ↦ (((s - 1 : ℕ) : ℝ) / m)) :=
          Filter.Eventually.of_forall fun G ↦ by
            simp only [f₁, Set.indicator_apply, Set.mem_ofPred_eq]
            split_ifs with h1 h2; · rw [← h2]
            · omega
            · omega
            · rfl
        rw [integral_congr_ae hcongr, integral_indicator_const _ (Set.toFinite _).measurableSet,
          smul_eq_mul, mul_comm,
          ih (s := s - 1) (by omega : 2 ≤ m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      · have hs_eq1 : s = 1 := by omega
        have hzero : f₁ =ᵐ[PaperLib.SimpleGraph.uniformRecursiveTreeMeasure m] 0 := by
          filter_upwards [hbounds] with G ⟨hG1, _⟩
          simp only [f₁, Pi.zero_apply, hs_eq1]
          split_ifs with hbad
          · exfalso; exact (Nat.not_lt_of_ge hG1) (by omega)
          · rfl
        rw [integral_congr_ae hzero]; simp
    have hf₂_eval : ∫ G, f₂ G ∂(PaperLib.SimpleGraph.uniformRecursiveTreeMeasure m) =
        if s ≤ m - 1 then (((m : ℝ) - s) / m) * (1 / ((m - 1 : ℕ) : ℝ)) else 0 := by
      split_ifs with hsm1
      · have hcongr : f₂ =ᵐ[PaperLib.SimpleGraph.uniformRecursiveTreeMeasure m]
            {G : SimpleGraph (Fin m) | (G.increasingSubtreeFinset u₁).card = s}.indicator
              (fun _ ↦ (((m : ℝ) - s) / m)) :=
          Filter.Eventually.of_forall fun G ↦ by
            simp only [f₂, Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs with h1 <;> simp_all
        rw [integral_congr_ae hcongr, integral_indicator_const _ (Set.toFinite _).measurableSet,
          smul_eq_mul, mul_comm, ih (s := s) (by omega : 2 ≤ m) (Finset.mem_Icc.mpr ⟨hs1, hsm1⟩)]
      · have hs_eqm : s = m := by omega
        have hzero : f₂ =ᵐ[PaperLib.SimpleGraph.uniformRecursiveTreeMeasure m] 0 := by
          filter_upwards [hbounds] with G ⟨_, hGm⟩
          simp only [f₂, Pi.zero_apply, hs_eqm]; split_ifs with hbad
          · exfalso; exact (Nat.not_lt_of_ge hGm) (by omega)
          · rfl
        rw [integral_congr_ae hzero]; simp
    rw [hf₁_eval, hf₂_eval]
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    by_cases hs2 : 2 ≤ s
    · by_cases hsm1 : s ≤ m - 1
      · simp only [hs2, hsm1, ↓reduceIte, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one, hm_sub]
        field_simp [hm_ne, show (m : ℝ) - 1 ≠ 0 from hm_sub ▸ hm1_pos.ne']; ring
      · have hs_eqm : s = m := by omega
        subst hs_eqm
        simp only [show 2 ≤ m by omega, show ¬ (m ≤ m - 1) by omega, ↓reduceIte, add_zero, hm_sub]
        field_simp [hm_ne, show (m : ℝ) - 1 ≠ 0 from hm_sub ▸ hm1_pos.ne']
    · have hs_eq1 : s = 1 := by omega
      subst hs_eq1
      simp only [show ¬ (2 ≤ 1) by omega, show 1 ≤ m - 1 by omega, ↓reduceIte, zero_add,
        Nat.cast_one, hm_sub]
      field_simp [hm_ne, show (m : ℝ) - 1 ≠ 0 from hm_sub ▸ hm1_pos.ne']

/-- **Exact Pólya-urn first moment of descendant subtree sizes**: for `0 < n` and every `v : Fin n`,
`𝔼[|T_v|] = n / (v + 1)`. -/
theorem integral_card_increasingSubtreeFinset {n : ℕ} (hn : 0 < n) (v : Fin n) :
    ∫ G, ((G.increasingSubtreeFinset v).card : ℝ)
        ∂(PaperLib.SimpleGraph.uniformRecursiveTreeMeasure n) =
      (n : ℝ) / ((v : ℕ) + 1 : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hn)
  induction k with
  | zero =>
    have hv0 : v = Fin.last 0 := Fin.ext (by have := v.isLt; omega)
    subst hv0
    simp only [increasingSubtreeFinset_last, Finset.card_singleton, Nat.cast_one,
      integral_const, probReal_univ, one_smul, Fin.val_last]; norm_num
  | succ k ih =>
    let m := 1 + k; have hm_pos : 0 < m := by omega
    change ∫ G, ((G.increasingSubtreeFinset v).card : ℝ)
      ∂(PaperLib.SimpleGraph.uniformRecursiveTreeMeasure (m + 1)) =
      ((m + 1 : ℕ) : ℝ) / ((v : ℕ) + 1 : ℝ)
    rcases Fin.eq_castSucc_or_eq_last v with ⟨u, rfl⟩ | rfl
    · rw [integral_uniformRecursiveTreeMeasure_succ hm_pos]
      have hinner : ∀ π : RawAtt m,
          (m : ℝ)⁻¹ * (∑ p : Fin m, (((rawTree (m + 1)
            ((rawSuccEquiv hm_pos).symm (π, p))).increasingSubtreeFinset
              (Fin.castSucc u)).card : ℝ)) =
          (((m : ℝ) + 1) / m) * (((rawTree m π).increasingSubtreeFinset u).card : ℝ) := by
        intro π; let T := (rawTree m π).increasingSubtreeFinset u
        have hterm : ∀ p : Fin m,
            (((rawTree (m + 1) ((rawSuccEquiv hm_pos).symm (π, p))).increasingSubtreeFinset
              (Fin.castSucc u)).card : ℝ) =
            if p ∈ T then (T.card : ℝ) + 1 else (T.card : ℝ) := fun p ↦ by
          rw [card_increasingSubtreeFinset_succ hm_pos π p u]; split_ifs <;> simp [T]
        simp_rw [hterm, sum_ite_mem_finset_fin]; field_simp [show (m : ℝ) ≠ 0 by positivity]; ring
      simp_rw [hinner]; rw [integral_const_mul]
      have hmap : ∫ π, (((rawTree m π).increasingSubtreeFinset u).card : ℝ) ∂(attMeasure m) =
          ∫ G, ((G.increasingSubtreeFinset u).card : ℝ)
            ∂(PaperLib.SimpleGraph.uniformRecursiveTreeMeasure m) := by
        rw [← attMeasure_eq_uniformRecursiveTreeMeasure m,
          integral_map (measurable_rawTree m).aemeasurable .of_discrete]
      rw [hmap, ih hm_pos u]
      have hmk : (m : ℝ) = ((1 + k : ℕ) : ℝ) := rfl
      simp only [Fin.val_castSucc]; rw [← hmk]
      push_cast
      field_simp [show (m : ℝ) ≠ 0 by positivity, show ((u : ℕ) : ℝ) + 1 ≠ 0 by positivity]
    · simp only [Fin.val_last, Nat.cast_add]
      rw [show (fun G : SimpleGraph (Fin (m + 1)) ↦
          ((G.increasingSubtreeFinset (Fin.last (Nat.add 1 k))).card : ℝ)) = fun _ ↦ 1 from
        funext fun G ↦ by
          change ((G.increasingSubtreeFinset (Fin.last m)).card : ℝ) = 1
          rw [increasingSubtreeFinset_last, Finset.card_singleton, Nat.cast_one]]
      rw [integral_const, probReal_univ, one_smul]
      have hmk : (m : ℝ) = ((Nat.succ 0).add k : ℕ) := rfl
      rw [← hmk]
      field_simp [show (m : ℝ) + (1 : ℕ) ≠ 0 by positivity]; simp

/-- **Exact Pólya-urn second rising-factorial moment of descendant subtree sizes**: for `0 < n` and
every `v : Fin n`, `𝔼[|T_v|(|T_v| + 1)] = 2 n (n + 1) / ((v + 1)(v + 2))`. -/
theorem integral_card_increasingSubtreeFinset_mul_add_one {n : ℕ} (hn : 0 < n) (v : Fin n) :
    ∫ G, ((G.increasingSubtreeFinset v).card : ℝ) *
        (((G.increasingSubtreeFinset v).card : ℝ) + 1)
        ∂(PaperLib.SimpleGraph.uniformRecursiveTreeMeasure n) =
      2 * (n : ℝ) * ((n : ℝ) + 1) / ((((v : ℕ) : ℝ) + 1) * (((v : ℕ) : ℝ) + 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hn)
  induction k with
  | zero =>
    have hv0 : v = Fin.last 0 := Fin.ext (by have := v.isLt; omega)
    subst hv0
    simp only [increasingSubtreeFinset_last, Finset.card_singleton, Nat.cast_one,
      integral_const, probReal_univ, one_smul, Fin.val_last]; norm_num
  | succ k ih =>
    let m := 1 + k; have hm_pos : 0 < m := by omega
    change ∫ G, ((G.increasingSubtreeFinset v).card : ℝ) *
        (((G.increasingSubtreeFinset v).card : ℝ) + 1)
      ∂(PaperLib.SimpleGraph.uniformRecursiveTreeMeasure (m + 1)) =
      2 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) /
        ((((v : ℕ) : ℝ) + 1) * (((v : ℕ) : ℝ) + 2))
    rcases Fin.eq_castSucc_or_eq_last v with ⟨u, rfl⟩ | rfl
    · rw [integral_uniformRecursiveTreeMeasure_succ hm_pos]
      have hinner : ∀ π : RawAtt m,
          (m : ℝ)⁻¹ * (∑ p : Fin m,
            (((rawTree (m + 1) ((rawSuccEquiv hm_pos).symm (π, p))).increasingSubtreeFinset
              (Fin.castSucc u)).card : ℝ) *
            ((((rawTree (m + 1) ((rawSuccEquiv hm_pos).symm (π, p))).increasingSubtreeFinset
              (Fin.castSucc u)).card : ℝ) + 1)) =
          (((m : ℝ) + 2) / m) *
            ((((rawTree m π).increasingSubtreeFinset u).card : ℝ) *
              ((((rawTree m π).increasingSubtreeFinset u).card : ℝ) + 1)) := by
        intro π; let T := (rawTree m π).increasingSubtreeFinset u
        have hterm : ∀ p : Fin m,
            (((rawTree (m + 1) ((rawSuccEquiv hm_pos).symm (π, p))).increasingSubtreeFinset
              (Fin.castSucc u)).card : ℝ) *
            ((((rawTree (m + 1) ((rawSuccEquiv hm_pos).symm (π, p))).increasingSubtreeFinset
              (Fin.castSucc u)).card : ℝ) + 1) =
            if p ∈ T then ((T.card : ℝ) + 1) * ((T.card : ℝ) + 2)
            else (T.card : ℝ) * ((T.card : ℝ) + 1) := fun p ↦ by
          rw [card_increasingSubtreeFinset_succ hm_pos π p u]; split_ifs <;> push_cast <;> ring
        simp_rw [hterm, sum_ite_mem_finset_fin]; field_simp [show (m : ℝ) ≠ 0 by positivity]; ring
      simp_rw [hinner]; rw [integral_const_mul]
      have hmap : ∫ π, (((rawTree m π).increasingSubtreeFinset u).card : ℝ) *
            ((((rawTree m π).increasingSubtreeFinset u).card : ℝ) + 1) ∂(attMeasure m) =
          ∫ G, ((G.increasingSubtreeFinset u).card : ℝ) *
            (((G.increasingSubtreeFinset u).card : ℝ) + 1)
            ∂(PaperLib.SimpleGraph.uniformRecursiveTreeMeasure m) := by
        rw [← attMeasure_eq_uniformRecursiveTreeMeasure m,
          integral_map (measurable_rawTree m).aemeasurable .of_discrete]
      rw [hmap, ih hm_pos u]
      have hmk : (m : ℝ) = ((1 + k : ℕ) : ℝ) := rfl
      simp only [Fin.val_castSucc]; rw [← hmk]; push_cast
      field_simp [show (m : ℝ) ≠ 0 by positivity,
        show ((u : ℕ) : ℝ) + 1 ≠ 0 by positivity, show ((u : ℕ) : ℝ) + 2 ≠ 0 by positivity]; ring
    · simp only [Fin.val_last, Nat.cast_add]
      rw [show (fun G : SimpleGraph (Fin (m + 1)) ↦
          ((G.increasingSubtreeFinset (Fin.last (Nat.add 1 k))).card : ℝ) *
            (((G.increasingSubtreeFinset (Fin.last (Nat.add 1 k))).card : ℝ) + 1)) =
          fun _ ↦ 2 from
        funext fun G ↦ by
          change ((G.increasingSubtreeFinset (Fin.last m)).card : ℝ) *
            (((G.increasingSubtreeFinset (Fin.last m)).card : ℝ) + 1) = 2
          rw [increasingSubtreeFinset_last, Finset.card_singleton, Nat.cast_one]; norm_num]
      rw [integral_const, probReal_univ, one_smul]
      have hmk : (m : ℝ) = ((Nat.succ 0).add k : ℕ) := rfl
      rw [← hmk]
      simp only [Nat.cast_one]
      rw [show (2 : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 1 + 1) /
          (((m : ℝ) + 1) * ((m : ℝ) + 2)) = 2 from by
        field_simp [show (m : ℝ) + 1 ≠ 0 by positivity,
          show (m : ℝ) + 2 ≠ 0 by positivity]; ring]

end DescendantSubtrees

end SimpleGraph
