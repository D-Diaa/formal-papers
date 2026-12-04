/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import PaperLib.Combinatorics.GraphMinor.GroupLabeledImmersion.Basic

import Mathlib.Data.Fintype.Pigeonhole
import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Balanced

/-!
# Flowers, Rich Flowers, and Generating Flowers for Group-Labeled Immersions

Canonical star-shaped flower Serre graphs, rich flowers, generating flowers, universality of rich
flowers, Ramsey extraction of identity-labeled flowers, universality of generating flowers, and
subgroup-avoiding circuit-packing extraction. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SerreGraph.starFlowerGraph`, `PaperLib.SerreGraph.starFlowerGraphEdgeEquiv`,
  `PaperLib.SerreGraph.flowerGraph`, `PaperLib.SerreGraph.richFlowerGraph`,
  `PaperLib.SerreGraph.richFlowerGain`, `PaperLib.SerreGraph.genFlowerGraph`,
  `PaperLib.SerreGraph.genFlowerGain`.
* `PaperLib.SerreGraph.GainImmersion.ofStarFlower`.

## Main results

* `PaperLib.SerreGraph.starFlowerGraph_toGraph_inc_none`,
  `PaperLib.SerreGraph.isNearFullAt_starFlowerGraph`,
  `PaperLib.SerreGraph.starFlowerGraph_degree_none`,
  `PaperLib.SerreGraph.starFlowerGraph_degree_some`,
  `PaperLib.SerreGraph.isEven_toGraph_starFlowerGraph`,
  `PaperLib.SerreGraph.card_edge_starFlowerGraph`.
* `PaperLib.SerreGraph.isGainAssignment_richFlowerGain`,
  `PaperLib.SerreGraph.isGainAssignment_genFlowerGain`,
  `PaperLib.SerreGraph.isEven_toGraph_richFlowerGraph`,
  `PaperLib.SerreGraph.isEven_toGraph_genFlowerGraph`.
* `PaperLib.SerreGraph.card_darts_eq_two_mul_card_edge`,
  `PaperLib.SerreGraph.exists_gainImmersion_richFlowerGraph`,
  `PaperLib.SerreGraph.exists_nearFullImmersionAt_richFlowerGraph`.
* `PaperLib.SerreGraph.exists_nearFullImmersionAt_zeroFlower`,
  `PaperLib.SerreGraph.exists_nearFullImmersionAt_zeroFlower_of_richFlower`.
* `PaperLib.SerreGraph.exists_short_word_of_mem_closure`,
  `PaperLib.SerreGraph.exists_nearFullImmersionAt_richFlower_of_genFlower`.
* `PaperLib.SerreGraph.exists_circuits_outside_subgroup_of_richFlower`,
  `PaperLib.SerreGraph.exists_nearFullImmersionAt_genFlower_mono`,
  `PaperLib.SerreGraph.exists_nearFullImmersionAt_richFlower_mono`.

## References

* P. Wollan, *The structure of graphs not admitting a fixed immersion*, Journal of Combinatorial
  Theory, Series B **110** (2015), 47–66, `doi:10.1016/j.jctb.2014.07.003`.
* M. DeVos, Z. Dvořák, J. Fox, J. McDonald, B. Mohar, and D. Scheide, *A minimum degree
  condition forcing complete graph immersion*, Combinatorica **34** (2014), 279–298,
  `doi:10.1007/s00493-014-2806-z`.
* N. Robertson and P. Seymour, *Graph minors XXIII. Nash-Williams' immersion conjecture*,
  Journal of Combinatorial Theory, Series B **100** (2010), 181–205,
  `doi:10.1016/j.jctb.2009.07.003`.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, vol. 173, Springer, Berlin,
  2017, `doi:10.1007/978-3-662-53622-3`, ISBN 978-3-662-53621-6.
* J.-P. Serre, *Trees*, Springer-Verlag, Berlin, 1980, `doi:10.1007/978-3-642-61856-7`.

## Tags

Serre graph, gain graph, group-labeled immersion, flower, rich flower, generating flower,
near-full immersion
-/

public section

universe u v u' v' w

namespace PaperLib.SerreGraph

open Set
open TauCeti (SerreGraph)
open TauCeti.SerreGraph
open scoped Graph

/-! ### Star-shaped flower Serre graphs -/

section StarFlower

/-- The star-shaped flower Serre graph with center `none`, peripheral vertices `some p`
(`p : P`), and parallel edges indexed by `I` in each petal `p`. A dart `(false, p, i)` runs from
`none` to `some p`, and `(true, p, i)` is its reversal from `some p` to `none`. -/
@[expose] def starFlowerGraph (P : Type u) (I : Type v) : SerreGraph.{u, max u v} where
  V := Option P
  E := Bool × P × I
  src e := if e.1 then some e.2.1 else none
  rev e := (!e.1, e.2.1, e.2.2)
  rev_rev e := by cases e with | mk b pi => cases pi; simp
  rev_ne e := by cases e with | mk b pi => cases b <;> simp

/-- Construct a dart of `starFlowerGraph P I` with explicit type `(starFlowerGraph P I).E`. -/
private def starFlowerDart (P : Type u) (I : Type v) (b : Bool) (p : P) (i : I) :
    (starFlowerGraph P I).E := (b, p, i)

/-- Construct a vertex of `starFlowerGraph P I` with explicit type `(starFlowerGraph P I).V`. -/
private def starFlowerVert (P : Type u) (I : Type v) (v : Option P) :
    (starFlowerGraph P I).V := v

/-- Forward quiver arrow in `starFlowerGraph P I` from `none` to `some p`. -/
private def starFlowerFwd (P : Type u) (I : Type v) (p : P) (i : I) :
    @Quiver.Hom (starFlowerGraph P I).V _ (starFlowerVert P I none)
      (starFlowerVert P I (some p)) :=
  ⟨starFlowerDart P I false p i, rfl, rfl⟩

/-- Backward quiver arrow in `starFlowerGraph P I` from `some p` to `none`. -/
private def starFlowerBwd (P : Type u) (I : Type v) (p : P) (i : I) :
    @Quiver.Hom (starFlowerGraph P I).V _ (starFlowerVert P I (some p))
      (starFlowerVert P I none) :=
  ⟨starFlowerDart P I true p i, rfl, rfl⟩

@[simp] theorem starFlowerGraph_src (P : Type u) (I : Type v) (b : Bool) (p : P) (i : I) :
    (starFlowerGraph P I).src (b, p, i) = if b then some p else none := rfl

@[simp] theorem starFlowerGraph_rev (P : Type u) (I : Type v) (b : Bool) (p : P) (i : I) :
    (starFlowerGraph P I).rev (b, p, i) = (!b, p, i) := rfl

@[simp] theorem starFlowerGraph_tgt (P : Type u) (I : Type v) (b : Bool) (p : P) (i : I) :
    (starFlowerGraph P I).tgt (b, p, i) = if b then none else some p := by
  change (starFlowerGraph P I).src (!b, p, i) = _
  cases b <;> rfl

@[grind =] theorem starFlowerGraph_edge_eq_iff (P : Type u) (I : Type v)
    (b₁ b₂ : Bool) (p₁ p₂ : P) (i₁ i₂ : I) :
    (starFlowerGraph P I).edge (b₁, p₁, i₁) = (starFlowerGraph P I).edge (b₂, p₂, i₂) ↔
      p₁ = p₂ ∧ i₁ = i₂ := by
  refine ((starFlowerGraph P I).edge_eq_iff (b₁, p₁, i₁) (b₂, p₂, i₂)).trans ?_
  change ((b₁, p₁, i₁) = (b₂, p₂, i₂) ∨ (b₁, p₁, i₁) = (!b₂, p₂, i₂)) ↔ p₁ = p₂ ∧ i₁ = i₂
  cases b₁ <;> cases b₂ <;> simp

/-- Canonical bijection between undirected edges of `starFlowerGraph P I` and `P × I`. -/
noncomputable def starFlowerGraphEdgeEquiv (P : Type u) (I : Type v) :
    (starFlowerGraph P I).Edge ≃ P × I :=
  (Equiv.ofBijective (fun pi : P × I ↦ (starFlowerGraph P I).edge (false, pi.1, pi.2))
    ⟨fun ⟨p₁, i₁⟩ ⟨p₂, i₂⟩ h ↦ by
      have h' := (starFlowerGraph_edge_eq_iff P I false false p₁ p₂ i₁ i₂).mp h
      exact Prod.ext h'.1 h'.2,
     fun e ↦ by
      obtain ⟨d, rfl⟩ := (starFlowerGraph P I).edge_surjective e
      rcases d with ⟨b, p, i⟩
      exact ⟨(p, i), (starFlowerGraph_edge_eq_iff P I false b p p i i).mpr ⟨rfl, rfl⟩⟩⟩).symm

@[simp] theorem starFlowerGraphEdgeEquiv_symm_apply (P : Type u) (I : Type v) (p : P) (i : I) :
    (starFlowerGraphEdgeEquiv P I).symm (p, i) = (starFlowerGraph P I).edge (false, p, i) := by
  unfold starFlowerGraphEdgeEquiv; rfl

@[simp] theorem starFlowerGraphEdgeEquiv_edge (P : Type u) (I : Type v) (b : Bool) (p : P)
    (i : I) :
    starFlowerGraphEdgeEquiv P I ((starFlowerGraph P I).edge (b, p, i)) = (p, i) := by
  rw [← (starFlowerGraphEdgeEquiv P I).eq_symm_apply, starFlowerGraphEdgeEquiv_symm_apply]
  exact (starFlowerGraph_edge_eq_iff P I b false p p i i).mpr ⟨rfl, rfl⟩

/-- `Fintype` instance on the vertex type of `starFlowerGraph P I`. -/
instance instFintypeStarFlowerGraphV (P : Type u) (I : Type v) [Fintype P] :
    Fintype (starFlowerGraph P I).V :=
  inferInstanceAs (Fintype (Option P))

/-- `Fintype` instance on the dart type of `starFlowerGraph P I`. -/
instance instFintypeStarFlowerGraphE (P : Type u) (I : Type v) [Fintype P] [Fintype I] :
    Fintype (starFlowerGraph P I).E :=
  inferInstanceAs (Fintype (Bool × P × I))

/-- `Fintype` instance on the undirected edge type of `starFlowerGraph P I`. -/
noncomputable instance instFintypeStarFlowerGraphEdge (P : Type u) (I : Type v)
    [Fintype P] [Fintype I] : Fintype (starFlowerGraph P I).Edge :=
  Fintype.ofEquiv (P × I) (starFlowerGraphEdgeEquiv P I).symm

/-- Every undirected edge of `starFlowerGraph P I` is incident to the center vertex `none`. -/
theorem starFlowerGraph_toGraph_inc_none (P : Type u) (I : Type v)
    (e : (starFlowerGraph P I).Edge) :
    (starFlowerGraph P I).toGraph.Inc e none := by
  obtain ⟨d, rfl⟩ := (starFlowerGraph P I).edge_surjective e
  refine (toGraph_inc_iff_exists_src (starFlowerGraph P I) _ _).mpr ?_
  rcases d with ⟨b, p, i⟩
  exact ⟨(false, p, i), (starFlowerGraph_edge_eq_iff P I false b p p i i).mpr ⟨rfl, rfl⟩, rfl⟩

/-- Any group-labeled immersion into `starFlowerGraph P I` mapping `x₀` to the center `none` is
automatically `x₀`-near-full, because every edge of `starFlowerGraph P I` is incident to `none`. -/
theorem isNearFullAt_starFlowerGraph {H : SerreGraph.{u, v}} {P : Type u'} {I : Type v'}
    {Γ : Type w} [Group Γ] {γH : H.E → Γ} {γF : (starFlowerGraph P I).E → Γ}
    (ι : GainImmersion H (starFlowerGraph P I) γH γF) {x₀ : H.V}
    (hx₀ : ι.mapV x₀ = none) : ι.IsNearFullAt x₀ :=
  ι.isNearFullAt_of_unused_inc fun e _ ↦ hx₀ ▸ starFlowerGraph_toGraph_inc_none P I e

/-- The number of undirected edges of `starFlowerGraph P I` is `|P| * |I|`. -/
theorem card_edge_starFlowerGraph (P : Type u) (I : Type v) [Fintype P] [Fintype I] :
    Fintype.card (starFlowerGraph P I).Edge = Fintype.card P * Fintype.card I := by
  rw [Fintype.card_congr (starFlowerGraphEdgeEquiv P I), Fintype.card_prod]

/-- The degree of the center vertex `none` in `starFlowerGraph P I` is `|P| * |I|`. -/
theorem starFlowerGraph_degree_none (P : Type u) (I : Type v) [Fintype P] [Fintype I] :
    (starFlowerGraph P I).toGraph.degree none = Fintype.card P * Fintype.card I := by
  classical
  let F := starFlowerGraph P I
  have hdeg : F.toGraph.degree (none : F.V) = {d : F.E | F.src d = none}.ncard :=
    (ncard_darts_src_eq_degree F none).symm
  rw [hdeg]
  let f : P × I → F.E := fun pi ↦ (false, pi.1, pi.2)
  have hf_inj : Function.Injective f := fun ⟨p₁, i₁⟩ ⟨p₂, i₂⟩ h ↦ by
    have h1 : p₁ = p₂ := congrArg (fun d : Bool × P × I ↦ d.2.1) h
    have h2 : i₁ = i₂ := congrArg (fun d : Bool × P × I ↦ d.2.2) h
    exact Prod.ext h1 h2
  have hset : {d : F.E | F.src d = none} = Set.range f := by
    ext d
    rcases d with ⟨b, p, i⟩
    cases b
    · exact ⟨fun _ ↦ ⟨(p, i), rfl⟩, fun _ ↦ rfl⟩
    · refine ⟨fun h ↦ (nomatch h), fun ⟨⟨p', i'⟩, h⟩ ↦ ?_⟩
      exact Bool.noConfusion (congrArg Prod.fst h)
  rw [hset, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_prod]

/-- The degree of any peripheral vertex `some p` in `starFlowerGraph P I` is `|I|`. -/
theorem starFlowerGraph_degree_some (P : Type u) (I : Type v) [Finite P] [Fintype I] (p : P) :
    (starFlowerGraph P I).toGraph.degree (some p) = Fintype.card I := by
  classical
  have _ : Fintype P := Fintype.ofFinite P
  let F := starFlowerGraph P I
  have hdeg : F.toGraph.degree (some p : F.V) = {d : F.E | F.src d = some p}.ncard :=
    (ncard_darts_src_eq_degree F (some p)).symm
  rw [hdeg]
  let f : I → F.E := fun i ↦ (true, p, i)
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
    congrArg (fun d : Bool × P × I ↦ d.2.2) h
  have hset : {d : F.E | F.src d = some p} = Set.range f := by
    ext d
    rcases d with ⟨b, q, i⟩
    cases b
    · refine ⟨fun h ↦ (nomatch h), fun ⟨i', h⟩ ↦ ?_⟩
      exact Bool.noConfusion (congrArg Prod.fst h)
    · refine ⟨fun h ↦ ?_, fun ⟨i', h⟩ ↦ ?_⟩
      · have hqp : q = p := Option.some.inj h
        exact ⟨i, by subst hqp; rfl⟩
      · have hqp : p = q := congrArg (fun d : Bool × P × I ↦ d.2.1) h
        exact congrArg some hqp.symm
  rw [hset, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card]

/-- If `|I|` is even, then `starFlowerGraph P I` has an even underlying graph. -/
theorem isEven_toGraph_starFlowerGraph (P : Type u) (I : Type v) [Finite P] [Fintype I]
    (hI : Even (Fintype.card I)) : (starFlowerGraph P I).toGraph.IsEven := by
  have _ : Fintype P := Fintype.ofFinite P
  rw [isEven_toGraph_iff_even_ncard_src (starFlowerGraph P I)]
  intro v
  rw [ncard_darts_src_eq_degree (starFlowerGraph P I) v]
  cases v with
  | none =>
    rw [starFlowerGraph_degree_none]
    exact hI.mul_left _
  | some p =>
    rw [starFlowerGraph_degree_some]
    exact hI

end StarFlower

/-! ### Canonical `(k, n)`-flowers, rich flowers, and generating flowers -/

section CanonicalFlowers

/-- The canonical `(k, n)`-flower Serre graph with center `none`, `n` peripheral vertices
`some i`, and `k` parallel edges in each petal. -/
abbrev flowerGraph (k n : ℕ) : SerreGraph.{0, 0} := starFlowerGraph (Fin n) (Fin k)

/-- The canonical `(Γ, k, n)`-rich flower Serre graph with `k` parallel edges per element of `Γ`
in each of the `n` petals. -/
abbrev richFlowerGraph (Γ : Type w) (k n : ℕ) : SerreGraph.{0, w} :=
  starFlowerGraph (Fin n) (Γ × Fin k)

/-- The canonical gain assignment on `richFlowerGraph Γ k n`: every forward dart
`(false, p, (a, j))` from `none` to `some p` has gain `a`, and its reversal `(true, p, (a, j))`
has gain `a⁻¹`. -/
@[expose] def richFlowerGain (Γ : Type w) [Group Γ] (k n : ℕ) : (richFlowerGraph Γ k n).E → Γ
  | (false, _, (a, _)) => a
  | (true, _, (a, _)) => a⁻¹

@[simp, grind =] theorem richFlowerGain_false (Γ : Type w) [Group Γ] (k n : ℕ)
    (p : Fin n) (a : Γ) (j : Fin k) :
    richFlowerGain Γ k n (false, p, (a, j)) = a := rfl

@[simp, grind =] theorem richFlowerGain_true (Γ : Type w) [Group Γ] (k n : ℕ)
    (p : Fin n) (a : Γ) (j : Fin k) :
    richFlowerGain Γ k n (true, p, (a, j)) = a⁻¹ := rfl

/-- `richFlowerGain` is a valid gain assignment on `richFlowerGraph Γ k n`. -/
theorem isGainAssignment_richFlowerGain (Γ : Type w) [Group Γ] (k n : ℕ) :
    (richFlowerGraph Γ k n).IsGainAssignment (richFlowerGain Γ k n) := by
  rintro ⟨b, p, a, j⟩
  cases b <;> simp

/-- When `k` is even, the finite `(Γ, k, n)`-rich flower has an even underlying graph. -/
theorem isEven_toGraph_richFlowerGraph (Γ : Type w) [Finite Γ] {k : ℕ} (n : ℕ)
    (hk : Even k) : (richFlowerGraph Γ k n).toGraph.IsEven := by
  have _ : Fintype Γ := Fintype.ofFinite Γ
  exact isEven_toGraph_starFlowerGraph (Fin n) (Γ × Fin k) (by
    rw [Fintype.card_prod, Fintype.card_fin]; exact hk.mul_left _)

/-- The canonical generating flower Serre graph with generator finset `S`, `k` parallel edges per
generator in each of the `n` petals. -/
abbrev genFlowerGraph {Γ : Type w} (S : Finset Γ) (k n : ℕ) : SerreGraph.{0, w} :=
  starFlowerGraph (Fin n) (S × Fin k)

/-- The canonical gain assignment on `genFlowerGraph S k n`: every forward dart
`(false, p, (s, j))` from `none` to `some p` has gain `s.1`, and its reversal
`(true, p, (s, j))` has gain `s.1⁻¹`. -/
@[expose] def genFlowerGain {Γ : Type w} [Group Γ] (S : Finset Γ) (k n : ℕ) :
    (genFlowerGraph S k n).E → Γ
  | (false, _, (s, _)) => s.1
  | (true, _, (s, _)) => s.1⁻¹

@[simp, grind =] theorem genFlowerGain_false {Γ : Type w} [Group Γ] (S : Finset Γ) (k n : ℕ)
    (p : Fin n) (s : S) (j : Fin k) :
    genFlowerGain S k n (false, p, (s, j)) = s.1 := rfl

@[simp, grind =] theorem genFlowerGain_true {Γ : Type w} [Group Γ] (S : Finset Γ) (k n : ℕ)
    (p : Fin n) (s : S) (j : Fin k) :
    genFlowerGain S k n (true, p, (s, j)) = s.1⁻¹ := rfl

/-- `genFlowerGain` is a valid gain assignment on `genFlowerGraph S k n`. -/
theorem isGainAssignment_genFlowerGain {Γ : Type w} [Group Γ] (S : Finset Γ) (k n : ℕ) :
    (genFlowerGraph S k n).IsGainAssignment (genFlowerGain S k n) := by
  rintro ⟨b, p, s, j⟩
  cases b <;> simp

/-- When `k` is even, `genFlowerGraph S k n` has an even underlying graph. -/
theorem isEven_toGraph_genFlowerGraph {Γ : Type w} (S : Finset Γ) {k : ℕ} (n : ℕ)
    (hk : Even k) : (genFlowerGraph S k n).toGraph.IsEven :=
  isEven_toGraph_starFlowerGraph (Fin n) (S × Fin k) (by
    rw [Fintype.card_prod, Fintype.card_fin]; exact hk.mul_left _)

end CanonicalFlowers

/-! ### Immersion builders from star flowers and arbitrary Serre graphs -/

section Builders

/-- Build a `GainImmersion` out of `starFlowerGraph P I` by specifying the branch trail only on
forward darts `(false, p, i)` from `none` to `some p`; backward darts are automatically assigned
the reversed trails. -/
@[expose] def GainImmersion.ofStarFlower {P : Type u} {I : Type v} {G : SerreGraph.{u', v'}}
    {Γ : Type w} [Group Γ] {γF : (starFlowerGraph P I).E → Γ} {γG : G.E → Γ}
    (hγF : (starFlowerGraph P I).IsGainAssignment γF) (hγG : G.IsGainAssignment γG)
    (mapV : Option P → G.V) (mapV_inj : Function.Injective mapV)
    (trail : ∀ (p : P), I → G.Path (mapV none) (mapV (some p)))
    (trail_nonempty : ∀ p i, 1 ≤ (trail p i).length)
    (trail_isTrail : ∀ p i, Path.IsTrail G (trail p i))
    (trail_disjoint : ∀ p₁ i₁ p₂ i₂, (p₁, i₁) ≠ (p₂, i₂) →
      List.Disjoint (Path.edges G (trail p₁ i₁)) (Path.edges G (trail p₂ i₂)))
    (potential : G.V → Γ)
    (trail_gain : ∀ p i, G.pathGain (G.switchGain γG potential) (trail p i) = γF (false, p, i)) :
    GainImmersion (starFlowerGraph P I) G γF γG where
  mapV := mapV
  mapV_inj := mapV_inj
  mapE
    | (false, p, i) => trail p i
    | (true, p, i) => (trail p i).reverse
  mapE_nonempty e := by
    rcases e with ⟨b, p, i⟩
    cases b
    · exact trail_nonempty p i
    · change 1 ≤ (trail p i).reverse.length
      rw [← Path.length_edges G, Path.edges_reverse, List.length_reverse, Path.length_edges G]
      exact trail_nonempty p i
  mapE_rev e := by
    rcases e with ⟨b, p, i⟩
    cases b
    · rfl
    · exact ((trail p i).reverse_reverse).symm
  mapE_isTrail e := by
    rcases e with ⟨b, p, i⟩
    cases b
    · exact trail_isTrail p i
    · exact (Path.isTrail_reverse_iff G (trail p i)).mpr (trail_isTrail p i)
  edge_disjoint e₁ e₂ hne := by
    rcases e₁ with ⟨b₁, p₁, i₁⟩
    rcases e₂ with ⟨b₂, p₂, i₂⟩
    have hpi : (p₁, i₁) ≠ (p₂, i₂) := fun h ↦ hne <|
      (starFlowerGraph_edge_eq_iff P I b₁ b₂ p₁ p₂ i₁ i₂).mpr
        ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have hdisj := trail_disjoint p₁ i₁ p₂ i₂ hpi
    cases b₁ <;> cases b₂
    · exact hdisj
    · intro g hg₁ hg₂
      change g ∈ Path.edges G (trail p₁ i₁) at hg₁
      change g ∈ Path.edges G (trail p₂ i₂).reverse at hg₂
      rw [Path.edges_reverse, List.mem_reverse] at hg₂
      exact hdisj hg₁ hg₂
    · intro g hg₁ hg₂
      change g ∈ Path.edges G (trail p₁ i₁).reverse at hg₁
      change g ∈ Path.edges G (trail p₂ i₂) at hg₂
      rw [Path.edges_reverse, List.mem_reverse] at hg₁
      exact hdisj hg₁ hg₂
    · intro g hg₁ hg₂
      change g ∈ Path.edges G (trail p₁ i₁).reverse at hg₁
      change g ∈ Path.edges G (trail p₂ i₂).reverse at hg₂
      rw [Path.edges_reverse, List.mem_reverse] at hg₁ hg₂
      exact hdisj hg₁ hg₂
  potential := potential
  mapE_gain e := by
    rcases e with ⟨b, p, i⟩
    cases b
    · exact trail_gain p i
    · change G.pathGain (G.switchGain γG potential) (trail p i).reverse = γF (true, p, i)
      rw [(hγG.switchGain potential).pathGain_reverse, trail_gain p i]
      exact (hγF (false, p, i)).symm

private theorem cast_reverse_cast {G : SerreGraph.{u, v}} {a b a' b' : G.V}
    (ha : a = a') (hb : b = b') (p : G.Path a b) :
    (p.cast ha hb).reverse = p.reverse.cast hb ha := by
  subst ha hb; rfl

/-- Auxiliary helper building a `GainImmersion` from an arbitrary Serre graph `H` by specifying
branch trails for all darts, using a chosen representative dart `rep e` per undirected edge and
orienting the reversed dart by path reversal. -/
private noncomputable def mkImmersionFromRep {H : SerreGraph.{u, v}} {G : SerreGraph.{u', v'}}
    {Γ : Type w} [Group Γ] {γH : H.E → Γ} {γG : G.E → Γ}
    (hγH : H.IsGainAssignment γH) (hγG : G.IsGainAssignment γG)
    (mapV : H.V → G.V) (mapV_inj : Function.Injective mapV)
    (fwd : ∀ d : H.E, G.Path (mapV (H.src d)) (mapV (H.tgt d)))
    (hfwd_ne : ∀ d : H.E, 1 ≤ (fwd d).length)
    (hfwd_trail : ∀ d : H.E, Path.IsTrail G (fwd d))
    (hfwd_disj : ∀ d₁ d₂ : H.E, H.edge d₁ ≠ H.edge d₂ →
      List.Disjoint (Path.edges G (fwd d₁)) (Path.edges G (fwd d₂)))
    (hfwd_gain : ∀ d : H.E, G.pathGain γG (fwd d) = γH d) :
    GainImmersion H G γH γG := by
  classical
  let rep : H.Edge → H.E := fun e ↦ (H.edge_surjective e).choose
  have hrep : ∀ e : H.Edge, H.edge (rep e) = e := fun e ↦ (H.edge_surjective e).choose_spec
  have hrep_or : ∀ d : H.E, d = rep (H.edge d) ∨ H.rev d = rep (H.edge d) := fun d ↦ by
    rcases (H.edge_eq_iff (rep (H.edge d)) d).mp (hrep (H.edge d)) with h | h
    · exact .inl h.symm
    · exact .inr h.symm
  let mapE : ∀ d : H.E, G.Path (mapV (H.src d)) (mapV (H.tgt d)) := fun d ↦
    if d = rep (H.edge d) then fwd d
    else (fwd (H.rev d)).reverse.cast (congrArg mapV (H.tgt_rev d)) (congrArg mapV (H.src_rev d))
  have hmapE_edges : ∀ d : H.E, ∀ g ∈ Path.edges G (mapE d),
      g ∈ Path.edges G (fwd (rep (H.edge d))) := fun d g hg ↦ by
    dsimp only [mapE] at hg
    split_ifs at hg with hd
    · rwa [← hd]
    · have hrev_eq : H.rev d = rep (H.edge d) := (hrep_or d).resolve_left hd
      rw [Path.edges_cast, Path.edges_reverse, List.mem_reverse, hrev_eq] at hg
      exact hg
  exact {
    mapV := mapV
    mapV_inj := mapV_inj
    mapE := mapE
    mapE_nonempty := fun d ↦ by
      dsimp only [mapE]
      split_ifs
      · exact hfwd_ne d
      · rw [← Path.length_edges G, Path.edges_cast, Path.edges_reverse, List.length_reverse,
          Path.length_edges G]
        exact hfwd_ne (H.rev d)
    mapE_rev := fun d ↦ by
      dsimp only [mapE]
      split_ifs with h1 h2 h2
      · exfalso
        rw [H.edge_rev] at h1
        exact (H.rev_ne d) (h1.trans h2.symm)
      · rw [cast_reverse_cast, Quiver.Path.reverse_reverse]
      · have hcast : ∀ {a b : H.E} {u v : G.V} (_ : a = b)
            (h1' : mapV (H.tgt a) = u) (h2' : mapV (H.src a) = v)
            (h3' : u = mapV (H.tgt b)) (h4' : v = mapV (H.src b)),
            ((fwd a).reverse.cast h1' h2').cast h3' h4' = (fwd b).reverse := by
          rintro _ _ _ _ rfl rfl rfl _ _; rfl
        exact hcast (H.rev_rev d) _ _ _ _
      · exfalso
        rw [H.edge_rev] at h1
        exact h1 ((hrep_or d).resolve_left h2)
    mapE_isTrail := fun d ↦ by
      dsimp only [mapE]
      split_ifs
      · exact hfwd_trail d
      · exact (Path.isTrail_cast_iff G ..).mpr
          ((Path.isTrail_reverse_iff G _).mpr (hfwd_trail (H.rev d)))
    edge_disjoint := fun d₁ d₂ hne g hg₁ hg₂ ↦
      hfwd_disj (rep (H.edge d₁)) (rep (H.edge d₂)) (by rwa [hrep, hrep])
        (hmapE_edges d₁ g hg₁) (hmapE_edges d₂ g hg₂)
    potential := 1
    mapE_gain := fun d ↦ by
      rw [G.switchGain_one]
      dsimp only [mapE]
      split_ifs
      · exact hfwd_gain d
      · rw [G.pathGain_cast, hγG.pathGain_reverse, hfwd_gain (H.rev d), hγH d, inv_inv]
  }

end Builders

/-! ### Universality of rich flowers -/

section RichFlowerUniversality

/-- The number of darts of a finite Serre graph is twice the number of undirected edges. -/
theorem card_darts_eq_two_mul_card_edge (H : SerreGraph.{u, v}) [Finite H.E] :
    Nat.card H.E = 2 * Nat.card H.Edge := by
  classical
  have _ : Fintype H.E := Fintype.ofFinite H.E
  have _ : Finite H.Edge := Finite.of_surjective H.edge H.edge_surjective
  have _ : Fintype H.Edge := Fintype.ofFinite H.Edge
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset H.E)) (t := (Finset.univ : Finset H.Edge)) (f := H.edge)
    (fun _ _ ↦ Finset.mem_univ _)
  have hfib : ∀ e ∈ (Finset.univ : Finset H.Edge),
      ((Finset.univ : Finset H.E).filter fun d ↦ H.edge d = e).card = 2 := fun e _ ↦ by
    obtain ⟨d₀, rfl⟩ := H.edge_surjective e
    have hset : ((Finset.univ : Finset H.E).filter fun d ↦ H.edge d = H.edge d₀) =
        {d₀, H.rev d₀} := by
      ext d
      simp [H.edge_eq_iff]
    rw [hset, Finset.card_pair (H.rev_ne d₀).symm]
  rw [Finset.card_univ, Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm] at hsum
  exact hsum

/-- Universality of rich flowers (peripheral embedding): any finite `Γ`-labeled graph `(H, γH)`
on `n = Fintype.card H.V` vertices of maximum degree at most `k` immerses into
`(richFlowerGraph Γ k n, richFlowerGain Γ k n)` mapping `H.V` bijectively onto the peripheral
vertices, with accommodating labeling `richFlowerGain Γ k n` (`potential = 1`). -/
theorem exists_gainImmersion_richFlowerGraph (H : SerreGraph.{u, v}) {Γ : Type w} [Group Γ]
    [Fintype H.V] [Finite H.E] {γH : H.E → Γ} (hγH : H.IsGainAssignment γH) {k : ℕ}
    (hdeg : ∀ v : H.V, H.toGraph.degree v ≤ k) :
    ∃ ι : GainImmersion H (richFlowerGraph Γ k (Fintype.card H.V)) γH
        (richFlowerGain Γ k (Fintype.card H.V)),
      Set.range ι.mapV = Set.range some ∧ ι.potential = 1 := by
  classical
  have _ : Fintype H.E := Fintype.ofFinite H.E
  let n := Fintype.card H.V
  let F := richFlowerGraph Γ k n
  let eV : H.V ≃ Fin n := Fintype.equivFin H.V
  have hslot_ex : ∀ v : H.V, Nonempty ({d : H.E // H.src d = v} ↪ Fin k) := fun v ↦ by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, Fintype.card_subtype]
    have hcard : (Finset.univ.filter fun d : H.E ↦ H.src d = v).card =
        {d : H.E | H.src d = v}.ncard := by
      rw [← Set.ncard_coe_finset]
      exact congrArg Set.ncard (Set.ext fun d ↦ by simp)
    rw [hcard, ncard_darts_src_eq_degree H v]
    exact hdeg v
  let idx : ∀ v : H.V, {d : H.E // H.src d = v} ↪ Fin k := fun v ↦ (hslot_ex v).some
  let slot : H.E → Fin k := fun d ↦ idx (H.src d) ⟨d, rfl⟩
  have hslot_inj : ∀ {d₁ d₂ : H.E}, H.src d₁ = H.src d₂ → slot d₁ = slot d₂ → d₁ = d₂ := by
    intro d₁ d₂ hsrc hslot
    have hidx : idx (H.src d₁) ⟨d₁, rfl⟩ = idx (H.src d₁) ⟨d₂, hsrc.symm⟩ := by
      have haux : ∀ (v : H.V) (hv : H.src d₂ = v),
          idx (H.src d₂) ⟨d₂, rfl⟩ = idx v ⟨d₂, hv⟩ := by
        rintro _ rfl; rfl
      exact hslot.trans (haux (H.src d₁) hsrc.symm)
    exact congrArg Subtype.val ((idx (H.src d₁)).injective hidx)
  let mapV : H.V → F.V := fun v ↦ starFlowerVert (Fin n) (Γ × Fin k) (some (eV v))
  have mapV_inj : Function.Injective mapV := fun v₁ v₂ h ↦ eV.injective (Option.some.inj h)
  let fwd : ∀ d : H.E, F.Path (mapV (H.src d)) (mapV (H.tgt d)) := fun d ↦
    (starFlowerBwd (Fin n) (Γ × Fin k) (eV (H.src d)) (1, slot d)).toPath.comp
      (starFlowerFwd (Fin n) (Γ × Fin k) (eV (H.tgt d)) (γH d, slot (H.rev d))).toPath
  have hfwd_ne : ∀ d : H.E, 1 ≤ (fwd d).length := fun d ↦ by
    dsimp only [fwd]
    rw [Quiver.Path.length_comp, Quiver.Path.length_toPath]
    omega
  have hfwd_trail : ∀ d : H.E, Path.IsTrail F (fwd d) := fun d ↦ by
    rw [Path.isTrail_def]
    dsimp only [fwd]
    rw [Path.edges_comp, Path.edges_toPath, Path.edges_toPath]
    simp only [starFlowerBwd, starFlowerFwd, starFlowerDart, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
      and_self, and_true]
    intro heq
    have hpi := (starFlowerGraph_edge_eq_iff (Fin n) (Γ × Fin k) true false
      (eV (H.src d)) (eV (H.tgt d)) (1, slot d) (γH d, slot (H.rev d))).mp heq
    have hsrc : H.src d = H.src (H.rev d) := (eV.injective hpi.1).trans (H.src_rev d).symm
    have hslot : slot d = slot (H.rev d) := congrArg Prod.snd hpi.2
    exact H.rev_ne d (hslot_inj hsrc hslot).symm
  have hfwd_disj : ∀ d₁ d₂ : H.E, H.edge d₁ ≠ H.edge d₂ →
      List.Disjoint (Path.edges F (fwd d₁)) (Path.edges F (fwd d₂)) := by
    intro d₁ d₂ hne g hg₁ hg₂
    have hmem : ∀ d : H.E, g ∈ Path.edges F (fwd d) →
        ∃ f : H.E, H.edge f = H.edge d ∧
          (starFlowerGraphEdgeEquiv (Fin n) (Γ × Fin k) g).1 = eV (H.src f) ∧
          (starFlowerGraphEdgeEquiv (Fin n) (Γ × Fin k) g).2.2 = slot f := by
      intro d hg
      dsimp only [fwd] at hg
      rw [Path.edges_comp, Path.edges_toPath, Path.edges_toPath] at hg
      simp only [starFlowerBwd, starFlowerFwd, starFlowerDart, List.mem_append,
        List.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact ⟨d, rfl, by simp [F], by simp [F]⟩
      · exact ⟨H.rev d, H.edge_rev d, by simp [F], by simp [F]⟩
    obtain ⟨f₁, hf₁, hv₁, hs₁⟩ := hmem d₁ hg₁
    obtain ⟨f₂, hf₂, hv₂, hs₂⟩ := hmem d₂ hg₂
    have hsrc : H.src f₁ = H.src f₂ := eV.injective (hv₁.symm.trans hv₂)
    have hf_eq : f₁ = f₂ := hslot_inj hsrc (hs₁.symm.trans hs₂)
    exact hne (hf₁.symm.trans (hf_eq ▸ hf₂))
  have hfwd_gain : ∀ d : H.E, F.pathGain (richFlowerGain Γ k n) (fwd d) = γH d := fun d ↦ by
    dsimp only [fwd]
    rw [F.pathGain_comp, F.pathGain_toPath, F.pathGain_toPath]
    simp [starFlowerBwd, starFlowerFwd, starFlowerDart, richFlowerGain]
  refine ⟨mkImmersionFromRep hγH (isGainAssignment_richFlowerGain Γ k n)
    mapV mapV_inj fwd hfwd_ne hfwd_trail hfwd_disj hfwd_gain, ?_, rfl⟩
  ext x
  simp only [Set.mem_range, mkImmersionFromRep]
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨eV v, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨eV.symm i, by change some (eV (eV.symm i)) = some i; simp⟩

private def mkRichFlowerNearFullVert {H : SerreGraph.{u, v}} [DecidableEq H.V] (Γ : Type w)
    (x₀ : H.V) {k n : ℕ} (eV : H.V ↪ Fin n) (v : H.V) : (richFlowerGraph Γ k n).V :=
  starFlowerVert (Fin n) (Γ × Fin k) (if v = x₀ then none else some (eV v))

private noncomputable def mkRichFlowerNearFullBranch {H : SerreGraph.{u, v}} [DecidableEq H.V]
    {Γ : Type w} [Group Γ] (γH : H.E → Γ) (x₀ : H.V) {k n : ℕ} (eV : H.V ↪ Fin n)
    (slot : H.E ↪ Fin k) (d : H.E) :
    (richFlowerGraph Γ k n).Path (mkRichFlowerNearFullVert Γ x₀ eV (H.src d))
      (mkRichFlowerNearFullVert Γ x₀ eV (H.tgt d)) :=
  if hs : H.src d = x₀ then
    if ht : H.tgt d = x₀ then
      ((starFlowerFwd (Fin n) (Γ × Fin k) (eV x₀) (γH d, slot d)).toPath.comp
        (starFlowerBwd (Fin n) (Γ × Fin k) (eV x₀) (1, slot (H.rev d))).toPath).cast
          (by simp [mkRichFlowerNearFullVert, hs]) (by simp [mkRichFlowerNearFullVert, ht])
    else
      (starFlowerFwd (Fin n) (Γ × Fin k) (eV (H.tgt d)) (γH d, slot d)).toPath.cast
        (by simp [mkRichFlowerNearFullVert, hs]) (by simp [mkRichFlowerNearFullVert, ht])
  else
    if ht : H.tgt d = x₀ then
      (starFlowerBwd (Fin n) (Γ × Fin k) (eV (H.src d)) ((γH d)⁻¹, slot d)).toPath.cast
        (by simp [mkRichFlowerNearFullVert, hs]) (by simp [mkRichFlowerNearFullVert, ht])
    else
      ((starFlowerBwd (Fin n) (Γ × Fin k) (eV (H.src d)) (1, slot d)).toPath.comp
        (starFlowerFwd (Fin n) (Γ × Fin k) (eV (H.tgt d))
          (γH d, slot (H.rev d))).toPath).cast
          (by simp [mkRichFlowerNearFullVert, hs]) (by simp [mkRichFlowerNearFullVert, ht])

private theorem mkRichFlowerNearFullBranch_slot {H : SerreGraph.{u, v}} [DecidableEq H.V]
    {Γ : Type w} [Group Γ] (γH : H.E → Γ) (x₀ : H.V) {k n : ℕ} (eV : H.V ↪ Fin n)
    (slot : H.E ↪ Fin k) (d : H.E) (g : (richFlowerGraph Γ k n).Edge)
    (hg : g ∈ Path.edges (richFlowerGraph Γ k n) (mkRichFlowerNearFullBranch γH x₀ eV slot d)) :
    (starFlowerGraphEdgeEquiv (Fin n) (Γ × Fin k) g).2.2 = slot d ∨
      (starFlowerGraphEdgeEquiv (Fin n) (Γ × Fin k) g).2.2 = slot (H.rev d) := by
  let F := richFlowerGraph Γ k n
  change g ∈ Path.edges F (mkRichFlowerNearFullBranch γH x₀ eV slot d) at hg
  dsimp only [mkRichFlowerNearFullBranch] at hg
  by_cases hs : H.src d = x₀
  · by_cases ht : H.tgt d = x₀
    · simp only [hs, ht, ↓reduceDIte] at hg
      rw [Path.edges_cast, Path.edges_comp, Path.edges_toPath, Path.edges_toPath] at hg
      simp only [starFlowerFwd, starFlowerBwd, starFlowerDart, List.mem_append,
        List.mem_singleton] at hg
      rcases hg with rfl | rfl <;> simp [F]
    · simp only [hs, ht, ↓reduceDIte] at hg
      rw [Path.edges_cast, Path.edges_toPath] at hg
      simp only [starFlowerFwd, starFlowerDart, List.mem_singleton] at hg
      subst hg; exact .inl (by simp [F])
  · by_cases ht : H.tgt d = x₀
    · simp only [hs, ht, ↓reduceDIte] at hg
      rw [Path.edges_cast, Path.edges_toPath] at hg
      simp only [starFlowerBwd, starFlowerDart, List.mem_singleton] at hg
      subst hg; exact .inl (by simp [F])
    · simp only [hs, ht, ↓reduceDIte] at hg
      rw [Path.edges_cast, Path.edges_comp, Path.edges_toPath, Path.edges_toPath] at hg
      simp only [starFlowerFwd, starFlowerBwd, starFlowerDart, List.mem_append,
        List.mem_singleton] at hg
      rcases hg with rfl | rfl <;> simp [F]

/-- Universality of rich flowers (centered near-full embedding): for any finite `Γ`-labeled graph
`(H, γH)`, distinguished vertex `x₀ : H.V`, and parameters `2 * Nat.card H.Edge ≤ k` and
`Fintype.card H.V ≤ n` (for instance `k = 2 * Nat.card H.Edge + 2` and `n = Fintype.card H.V`),
`(richFlowerGraph Γ k n, richFlowerGain Γ k n)` admits an `x₀`-near-full immersion of `(H, γH)`
mapping `x₀` to the center `none` with accommodating labeling `richFlowerGain Γ k n`. -/
theorem exists_nearFullImmersionAt_richFlowerGraph (H : SerreGraph.{u, v}) {Γ : Type w} [Group Γ]
    [Fintype H.V] [Finite H.E] {γH : H.E → Γ} (hγH : H.IsGainAssignment γH) (x₀ : H.V)
    {k n : ℕ} (hk : 2 * Nat.card H.Edge ≤ k) (hn : Fintype.card H.V ≤ n) :
    ∃ ι : GainImmersion H (richFlowerGraph Γ k n) γH (richFlowerGain Γ k n),
      ι.IsNearFullAt x₀ ∧ ι.mapV x₀ = none ∧ ι.potential = 1 := by
  classical
  have _ : Fintype H.E := Fintype.ofFinite H.E
  let F := richFlowerGraph Γ k n
  let eV : H.V ↪ Fin n :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hn)).some
  let slot : H.E ↪ Fin k :=
    (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, card_darts_eq_two_mul_card_edge H]
      exact hk)).some
  let mapV : H.V → F.V := mkRichFlowerNearFullVert Γ x₀ eV
  have mapV_inj : Function.Injective mapV := by
    intro v₁ v₂ h
    change (if v₁ = x₀ then none else some (eV v₁)) =
      (if v₂ = x₀ then none else some (eV v₂)) at h
    by_cases h1 : v₁ = x₀ <;> by_cases h2 : v₂ = x₀
    · exact h1.trans h2.symm
    · simp only [h1, h2, ↓reduceIte] at h; exact nomatch h
    · simp only [h1, h2, ↓reduceIte] at h; exact nomatch h
    · simp only [h1, h2, ↓reduceIte] at h; exact eV.injective (Option.some.inj h)
  let fwd := mkRichFlowerNearFullBranch γH x₀ eV slot
  have hfwd_ne : ∀ d : H.E, 1 ≤ (fwd d).length := fun d ↦ by
    dsimp only [fwd, mkRichFlowerNearFullBranch]
    by_cases hs : H.src d = x₀ <;> by_cases ht : H.tgt d = x₀ <;>
      · simp only [hs, ht, ↓reduceDIte]
        rw [← Path.length_edges F, Path.edges_cast, Path.length_edges F]
        simp
  have hfwd_trail : ∀ d : H.E, Path.IsTrail F (fwd d) := fun d ↦ by
    dsimp only [fwd, mkRichFlowerNearFullBranch]
    by_cases hs : H.src d = x₀
    · by_cases ht : H.tgt d = x₀
      · simp only [hs, ht, ↓reduceDIte]
        rw [Path.isTrail_cast_iff, Path.isTrail_def, Path.edges_comp, Path.edges_toPath,
          Path.edges_toPath]
        simp only [starFlowerFwd, starFlowerBwd, starFlowerDart, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
          and_self, and_true]
        intro heq
        have hpi := (starFlowerGraph_edge_eq_iff (Fin n) (Γ × Fin k) false true
          (eV x₀) (eV x₀) (γH d, slot d) (1, slot (H.rev d))).mp heq
        exact H.rev_ne d (slot.injective (congrArg Prod.snd hpi.2)).symm
      · simp only [hs, ht, ↓reduceDIte]
        exact (Path.isTrail_cast_iff F ..).mpr (Path.isTrail_toPath F _)
    · by_cases ht : H.tgt d = x₀
      · simp only [hs, ht, ↓reduceDIte]
        exact (Path.isTrail_cast_iff F ..).mpr (Path.isTrail_toPath F _)
      · simp only [hs, ht, ↓reduceDIte]
        rw [Path.isTrail_cast_iff, Path.isTrail_def, Path.edges_comp, Path.edges_toPath,
          Path.edges_toPath]
        simp only [starFlowerFwd, starFlowerBwd, starFlowerDart, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
          and_self, and_true]
        intro heq
        have hpi := (starFlowerGraph_edge_eq_iff (Fin n) (Γ × Fin k) true false
          (eV (H.src d)) (eV (H.tgt d)) (1, slot d) (γH d, slot (H.rev d))).mp heq
        exact H.rev_ne d (slot.injective (congrArg Prod.snd hpi.2)).symm
  have hfwd_disj : ∀ d₁ d₂ : H.E, H.edge d₁ ≠ H.edge d₂ →
      List.Disjoint (Path.edges F (fwd d₁)) (Path.edges F (fwd d₂)) := by
    intro d₁ d₂ hne g hg₁ hg₂
    rcases mkRichFlowerNearFullBranch_slot γH x₀ eV slot d₁ g hg₁ with h1 | h1 <;>
      rcases mkRichFlowerNearFullBranch_slot γH x₀ eV slot d₂ g hg₂ with h2 | h2
    · exact hne (congrArg H.edge (slot.injective (h1.symm.trans h2)))
    · have h := slot.injective (h1.symm.trans h2)
      exact hne (by rw [h, H.edge_rev])
    · have h := slot.injective (h1.symm.trans h2)
      exact hne (by rw [← H.edge_rev d₁, h])
    · have h := slot.injective (h1.symm.trans h2)
      exact hne (by rw [← H.edge_rev d₁, h, H.edge_rev])
  have hfwd_gain : ∀ d : H.E, F.pathGain (richFlowerGain Γ k n) (fwd d) = γH d := fun d ↦ by
    dsimp only [fwd, mkRichFlowerNearFullBranch]
    by_cases hs : H.src d = x₀
    · by_cases ht : H.tgt d = x₀
      · simp only [hs, ht, ↓reduceDIte]
        rw [F.pathGain_cast, F.pathGain_comp, F.pathGain_toPath, F.pathGain_toPath]
        simp [starFlowerFwd, starFlowerBwd, starFlowerDart, richFlowerGain]
      · simp only [hs, ht, ↓reduceDIte]
        rw [F.pathGain_cast, F.pathGain_toPath]
        simp [starFlowerFwd, starFlowerDart, richFlowerGain]
    · by_cases ht : H.tgt d = x₀
      · simp only [hs, ht, ↓reduceDIte]
        rw [F.pathGain_cast, F.pathGain_toPath]
        simp [starFlowerBwd, starFlowerDart, richFlowerGain]
      · simp only [hs, ht, ↓reduceDIte]
        rw [F.pathGain_cast, F.pathGain_comp, F.pathGain_toPath, F.pathGain_toPath]
        simp [starFlowerFwd, starFlowerBwd, starFlowerDart, richFlowerGain]
  let ι := mkImmersionFromRep hγH (isGainAssignment_richFlowerGain Γ k n)
    mapV mapV_inj fwd hfwd_ne hfwd_trail hfwd_disj hfwd_gain
  have hmapx : ι.mapV x₀ = none := by
    change (if x₀ = x₀ then none else some (eV x₀)) = none
    simp
  exact ⟨ι, isNearFullAt_starFlowerGraph ι hmapx, hmapx, rfl⟩

end RichFlowerUniversality

/-! ### Ramsey extraction of an identity-labeled flower -/

section ZeroFlower

/-- Ramsey extraction of an identity-labeled flower: any `Γ`-labeled `(k * |Γ|, n)`-flower admits
a `none`-near-full immersion of the `({1}, k, n)`-rich flower `(genFlowerGraph {1} k n,
genFlowerGain {1} k n)` fixing the center `none` and every peripheral vertex `some i`. -/
theorem exists_nearFullImmersionAt_zeroFlower {Γ : Type w} [Group Γ] [Fintype Γ] (k n : ℕ)
    {γ : (flowerGraph (k * Fintype.card Γ) n).E → Γ}
    (hγ : (flowerGraph (k * Fintype.card Γ) n).IsGainAssignment γ) :
    ∃ ι : GainImmersion (genFlowerGraph ({1} : Finset Γ) k n)
        (flowerGraph (k * Fintype.card Γ) n) (genFlowerGain ({1} : Finset Γ) k n) γ,
      ι.IsNearFullAt none ∧ ι.mapV none = none ∧ ∀ i : Fin n, ι.mapV (some i) = some i := by
  classical
  let G := flowerGraph (k * Fintype.card Γ) n
  let mkV := starFlowerVert (Fin n) (Fin (k * Fintype.card Γ))
  let fwdG := fun (p : Fin n) (j : Fin (k * Fintype.card Γ)) ↦
    starFlowerFwd (Fin n) (Fin (k * Fintype.card Γ)) p j
  let dartG := fun (p : Fin n) (j : Fin (k * Fintype.card Γ)) ↦
    starFlowerDart (Fin n) (Fin (k * Fintype.card Γ)) false p j
  have hfib_ex : ∀ p : Fin n,
      ∃ α : Γ, k ≤ (Finset.univ.filter fun j : Fin (k * Fintype.card Γ) ↦
        γ (dartG p j) = α).card := fun p ↦ by
    by_contra h
    push Not at h
    have hsum := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin (k * Fintype.card Γ))))
      (t := (Finset.univ : Finset Γ))
      (f := fun j : Fin (k * Fintype.card Γ) ↦ γ (dartG p j))
      (fun _ _ ↦ Finset.mem_univ _)
    have hlt : ∑ α ∈ (Finset.univ : Finset Γ),
        (Finset.univ.filter fun j : Fin (k * Fintype.card Γ) ↦ γ (dartG p j) = α).card <
        ∑ _α ∈ (Finset.univ : Finset Γ), k :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun α _ ↦ h α)
    rw [← hsum, Finset.card_univ, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm] at hlt
    exact lt_irrefl _ hlt
  let α : Fin n → Γ := fun p ↦ (hfib_ex p).choose
  have hα : ∀ p : Fin n,
      k ≤ (Finset.univ.filter fun j : Fin (k * Fintype.card Γ) ↦ γ (dartG p j) = α p).card :=
    fun p ↦ (hfib_ex p).choose_spec
  have hemb_ex : ∀ p : Fin n,
      Nonempty (Fin k ↪ {j : Fin (k * Fintype.card Γ) // γ (dartG p j) = α p}) := fun p ↦
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_subtype]
      exact hα p)
  let choice : ∀ p : Fin n, Fin k ↪ {j : Fin (k * Fintype.card Γ) // γ (dartG p j) = α p} :=
    fun p ↦ (hemb_ex p).some
  let η : G.V → Γ
    | none => 1
    | some p => (α p)⁻¹
  let ι : GainImmersion (genFlowerGraph ({1} : Finset Γ) k n) G
      (genFlowerGain ({1} : Finset Γ) k n) γ :=
    GainImmersion.ofStarFlower
      (isGainAssignment_genFlowerGain ({1} : Finset Γ) k n) hγ
      mkV (fun _ _ h ↦ h)
      (fun p sj ↦ (fwdG p (choice p sj.2).1).toPath)
      (fun _ _ ↦ by rw [Quiver.Path.length_toPath])
      (fun _ _ ↦ Path.isTrail_toPath G _)
      (fun p₁ sj₁ p₂ sj₂ hne g hg₁ hg₂ ↦ by
        rw [Path.edges_toPath, List.mem_singleton] at hg₁ hg₂
        have heq := hg₁.symm.trans hg₂
        have hpi := (starFlowerGraph_edge_eq_iff (Fin n) (Fin (k * Fintype.card Γ)) false false
          p₁ p₂ (choice p₁ sj₁.2).1 (choice p₂ sj₂.2).1).mp heq
        rcases sj₁ with ⟨⟨s₁, hs₁⟩, j₁⟩
        rcases sj₂ with ⟨⟨s₂, hs₂⟩, j₂⟩
        have hs12 : s₁ = s₂ := by
          rw [Finset.mem_singleton.mp hs₁, Finset.mem_singleton.mp hs₂]
        rcases hpi with ⟨rfl, hj⟩
        have hj12 : j₁ = j₂ := (choice p₁).injective (Subtype.ext hj)
        exact hne (by subst hs12 hj12; rfl))
      η
      (fun p sj ↦ by
        rw [G.pathGain_toPath, G.switchGain_apply]
        change (η none)⁻¹ * γ (dartG p (choice p sj.2).1) * η (some p) = sj.1.1
        rw [(choice p sj.2).2, Finset.mem_singleton.mp sj.1.2]
        simp [η])
  exact ⟨ι, isNearFullAt_starFlowerGraph ι rfl, rfl, fun _ ↦ rfl⟩

/-- Extracting the identity-labeled `({1}, k, n)`-rich flower directly from a `(Γ, k, n)`-rich
flower via a `none`-near-full immersion preserving center and peripheral vertices. -/
theorem exists_nearFullImmersionAt_zeroFlower_of_richFlower (Γ : Type w) [Group Γ] (k n : ℕ) :
    ∃ ι : GainImmersion (genFlowerGraph ({1} : Finset Γ) k n) (richFlowerGraph Γ k n)
        (genFlowerGain ({1} : Finset Γ) k n) (richFlowerGain Γ k n),
      ι.IsNearFullAt none ∧ ι.mapV none = none ∧ ∀ i : Fin n, ι.mapV (some i) = some i := by
  let F := richFlowerGraph Γ k n
  let mkV := starFlowerVert (Fin n) (Γ × Fin k)
  let ι : GainImmersion (genFlowerGraph ({1} : Finset Γ) k n) F
      (genFlowerGain ({1} : Finset Γ) k n) (richFlowerGain Γ k n) :=
    GainImmersion.ofStarFlower
      (isGainAssignment_genFlowerGain ({1} : Finset Γ) k n)
      (isGainAssignment_richFlowerGain Γ k n)
      mkV (fun _ _ h ↦ h)
      (fun p sj ↦ (starFlowerFwd (Fin n) (Γ × Fin k) p (1, sj.2)).toPath)
      (fun _ _ ↦ by rw [Quiver.Path.length_toPath])
      (fun _ _ ↦ Path.isTrail_toPath F _)
      (fun p₁ sj₁ p₂ sj₂ hne g hg₁ hg₂ ↦ by
        rw [Path.edges_toPath, List.mem_singleton] at hg₁ hg₂
        have hpi := (starFlowerGraph_edge_eq_iff (Fin n) (Γ × Fin k) false false
          p₁ p₂ (1, sj₁.2) (1, sj₂.2)).mp (hg₁.symm.trans hg₂)
        rcases sj₁ with ⟨⟨s₁, hs₁⟩, j₁⟩
        rcases sj₂ with ⟨⟨s₂, hs₂⟩, j₂⟩
        have hs12 : s₁ = s₂ := by
          rw [Finset.mem_singleton.mp hs₁, Finset.mem_singleton.mp hs₂]
        rcases hpi with ⟨rfl, hj⟩
        have hj12 : j₁ = j₂ := congrArg Prod.snd hj
        exact hne (by subst hs12 hj12; rfl))
      1
      (fun p sj ↦ by
        rw [F.switchGain_one, F.pathGain_toPath]
        change 1 = sj.1.1
        exact (Finset.mem_singleton.mp sj.1.2).symm)
  exact ⟨ι, isNearFullAt_starFlowerGraph ι rfl, rfl, fun _ ↦ rfl⟩

end ZeroFlower

/-! ### Universality of generating flowers -/

section GenFlowerUniversal

/-- In a finite group `Γ`, every element of `Subgroup.closure S` (for `S : Finset Γ` containing
`1`) can be written as the product of a nonempty list `w` of elements of `S` of length at most
`|Γ|`; if `α ≠ 1`, then `w` contains no `1` and has length strictly less than `|Γ|`. -/
theorem exists_short_word_of_mem_closure {Γ : Type w} [Group Γ] [Fintype Γ]
    {S : Finset Γ} (h1 : (1 : Γ) ∈ S) {α : Γ} (hα : α ∈ Subgroup.closure (S : Set Γ)) :
    ∃ w : List Γ, (∀ s ∈ w, s ∈ S) ∧ w.prod = α ∧ 1 ≤ w.length ∧ w.length ≤ Fintype.card Γ ∧
      (α ≠ 1 → (1 : Γ) ∉ w ∧ w.length < Fintype.card Γ) := by
  classical
  by_cases hα1 : α = 1
  · subst hα1
    refine ⟨[1], fun s hs ↦ by rw [List.mem_singleton.mp hs]; exact h1, by simp, le_rfl,
      Fintype.card_pos, fun h ↦ absurd rfl h⟩
  · have hsubmon : α ∈ Submonoid.closure (S : Set Γ) := by
      refine Subgroup.closure_induction
        (p := fun x _ ↦ x ∈ Submonoid.closure (S : Set Γ))
        (fun x hx ↦ Submonoid.subset_closure hx)
        (Submonoid.one_mem _)
        (fun _ _ _ _ hx hy ↦ Submonoid.mul_mem _ hx hy)
        (fun x _ hx ↦ ?_) hα
      have hord : 1 ≤ orderOf x := orderOf_pos x
      have hinv : x⁻¹ = x ^ (orderOf x - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
      rw [hinv]
      exact Submonoid.pow_mem _ hx _
    have hex_list : ∃ m : ℕ, ∃ w : List Γ, w.length = m ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = α := by
      have hex : ∀ x ∈ Submonoid.closure (S : Set Γ),
          ∃ w : List Γ, (∀ s ∈ w, s ∈ S) ∧ w.prod = x := fun x hx ↦
        Submonoid.closure_induction
          (motive := fun y _ ↦ ∃ w : List Γ, (∀ s ∈ w, s ∈ S) ∧ w.prod = y)
          (fun y hy ↦ ⟨[y], fun s hs ↦ by rw [List.mem_singleton.mp hs]; exact hy, by simp⟩)
          ⟨[], by simp, by simp⟩
          (fun _ _ _ _ ⟨w₁, hw₁, hp₁⟩ ⟨w₂, hw₂, hp₂⟩ ↦
            ⟨w₁ ++ w₂, fun s hs ↦ (List.mem_append.mp hs).elim (hw₁ s) (hw₂ s),
              by rw [List.prod_append, hp₁, hp₂]⟩)
          hx
      obtain ⟨w, hwS, hwp⟩ := hex α hsubmon
      exact ⟨w.length, w, rfl, hwS, hwp⟩
    obtain ⟨w, hlen, hwS, hwp⟩ := Nat.find_spec hex_list
    have hmin : ∀ w' : List Γ, (∀ s ∈ w', s ∈ S) → w'.prod = α → w.length ≤ w'.length := by
      intro w' hw'S hw'p
      rw [hlen]
      exact Nat.find_min' hex_list ⟨w', rfl, hw'S, hw'p⟩
    have hpos : 1 ≤ w.length := by
      cases w with
      | nil => simp at hwp; exact absurd hwp.symm hα1
      | cons _ _ => simp
    have hno1 : (1 : Γ) ∉ w := by
      intro hmem
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
      have hw'S : ∀ s ∈ l₁ ++ l₂, s ∈ S := fun s hs ↦
        hwS s (by simp only [List.mem_append, List.mem_cons] at hs ⊢; tauto)
      have hw'p : (l₁ ++ l₂).prod = α := by
        simpa [List.prod_append] using hwp
      have hle := hmin (l₁ ++ l₂) hw'S hw'p
      simp only [List.length_append, List.length_cons] at hle
      omega
    have hlt : w.length < Fintype.card Γ := by
      by_contra hge
      push Not at hge
      have hcard_lt : Fintype.card Γ < Fintype.card (Fin (w.length + 1)) := by
        rw [Fintype.card_fin]; omega
      obtain ⟨r₁, r₂, hne, hpeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun r : Fin (w.length + 1) ↦ (w.take r.1).prod) hcard_lt
      have hshort : ∀ (a b : Fin (w.length + 1)), a.1 < b.1 →
          (w.take a.1).prod = (w.take b.1).prod → False := by
        intro a b hab heq
        let w' := w.take a.1 ++ w.drop b.1
        have hw'S : ∀ s ∈ w', s ∈ S := fun s hs ↦ by
          rcases List.mem_append.mp hs with h | h
          · exact hwS s (List.mem_of_mem_take h)
          · exact hwS s (List.mem_of_mem_drop h)
        have hw'p : w'.prod = α := by
          rw [List.prod_append, heq, ← List.prod_append, List.take_append_drop, hwp]
        have hle := hmin w' hw'S hw'p
        have hlen' : w'.length = a.1 + (w.length - b.1) := by
          simp only [w', List.length_append, List.length_take, List.length_drop,
            Nat.min_eq_left (Nat.le_of_lt_succ a.2)]
        omega
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
      · exact hshort r₁ r₂ hlt' hpeq
      · exact hshort r₂ r₁ hgt' hpeq.symm
    exact ⟨w, hwS, hwp, hpos, le_of_lt hlt, fun _ ↦ ⟨hno1, hlt⟩⟩

/-- Explicit base-`N` encoding of `Fin k × Fin N × Fin N` into `Fin (k * N ^ 2)`. -/
private def flowerSlot (k N : ℕ) (j : Fin k) (r t : Fin N) : Fin (k * N ^ 2) :=
  ⟨(j.1 * N + r.1) * N + t.1, by
    have hj : j.1 + 1 ≤ k := j.2
    have hr : r.1 + 1 ≤ N := r.2
    have ht : t.1 < N := t.2
    have h1 : (j.1 * N + r.1) * N + t.1 < (j.1 * N + r.1 + 1) * N := by
      have hexp : (j.1 * N + r.1 + 1) * N = (j.1 * N + r.1) * N + N := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have h2 : (j.1 * N + r.1 + 1) * N ≤ ((j.1 + 1) * N) * N := by
      apply Nat.mul_le_mul_right
      have hexp : (j.1 + 1) * N = j.1 * N + N := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have h3 : ((j.1 + 1) * N) * N ≤ k * N ^ 2 := by
      rw [sq, ← mul_assoc]
      exact Nat.mul_le_mul_right N (Nat.mul_le_mul_right N hj)
    omega⟩

private theorem flowerSlot_injective {k N : ℕ} {j₁ j₂ : Fin k} {r₁ r₂ t₁ t₂ : Fin N}
    (h : flowerSlot k N j₁ r₁ t₁ = flowerSlot k N j₂ r₂ t₂) :
    j₁ = j₂ ∧ r₁ = r₂ ∧ t₁ = t₂ := by
  have hval : (j₁.1 * N + r₁.1) * N + t₁.1 = (j₂.1 * N + r₂.1) * N + t₂.1 :=
    congrArg Fin.val h
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) t₁.2
  have ht_val : t₁.1 = t₂.1 := by
    have h1 := congrArg (· % N) hval
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt t₁.2, Nat.mod_eq_of_lt t₂.2] at h1
    exact h1
  have hq : j₁.1 * N + r₁.1 = j₂.1 * N + r₂.1 := by
    have h1 : (j₁.1 * N + r₁.1) * N = (j₂.1 * N + r₂.1) * N := by omega
    exact Nat.eq_of_mul_eq_mul_right hN h1
  have hr_val : r₁.1 = r₂.1 := by
    have h1 := congrArg (· % N) hq
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at h1
    exact h1
  have hj_val : j₁.1 = j₂.1 := by
    have h1 : j₁.1 * N = j₂.1 * N := by omega
    exact Nat.eq_of_mul_eq_mul_right hN h1
  exact ⟨Fin.ext hj_val, Fin.ext hr_val, Fin.ext ht_val⟩

/-- Alternating trail in `genFlowerGraph S (k * N ^ 2) n` realizing a nonempty word `l` over `S`
on petal `p`, using slots `flowerSlot k N j r t` for `start ≤ t < start + l.length`. -/
private def altTrail {Γ : Type w} [Group Γ] (S : Finset Γ) (h1 : (1 : Γ) ∈ S)
    (k N n : ℕ) (p : Fin n) (j : Fin k) (r : Fin N) :
    (start : ℕ) → (l : List S) → l ≠ [] → start + l.length ≤ N →
      (genFlowerGraph S (k * N ^ 2) n).Path
        (starFlowerVert (Fin n) (S × Fin (k * N ^ 2)) none)
        (starFlowerVert (Fin n) (S × Fin (k * N ^ 2)) (some p))
  | start, [s], _, hb =>
      (starFlowerFwd (Fin n) (S × Fin (k * N ^ 2)) p
        (s, flowerSlot k N j r ⟨start, by simp at hb; omega⟩)).toPath
  | start, s :: s' :: rest, _, hb =>
      let idx := flowerSlot k N j r ⟨start, by simp at hb; omega⟩
      let fwd := (starFlowerFwd (Fin n) (S × Fin (k * N ^ 2)) p (s, idx)).toPath
      let ret := (starFlowerBwd (Fin n) (S × Fin (k * N ^ 2)) p (⟨1, h1⟩, idx)).toPath
      (fwd.comp ret).comp (altTrail S h1 k N n p j r (start + 1) (s' :: rest)
        (List.cons_ne_nil _ _) (by simp at hb ⊢; omega))

private theorem altTrail_length_pos {Γ : Type w} [Group Γ] (S : Finset Γ) (h1 : (1 : Γ) ∈ S)
    (k N n : ℕ) (p : Fin n) (j : Fin k) (r : Fin N)
    (start : ℕ) (l : List S) (hl : l ≠ []) (hb : start + l.length ≤ N) :
    1 ≤ (altTrail S h1 k N n p j r start l hl hb).length := by
  match l with
  | [] => exact absurd rfl hl
  | [_] =>
    dsimp only [altTrail]
    rw [Quiver.Path.length_toPath]
  | _ :: _ :: _ =>
    dsimp only [altTrail]
    rw [Quiver.Path.length_comp, Quiver.Path.length_comp, Quiver.Path.length_toPath,
      Quiver.Path.length_toPath]
    omega

private theorem altTrail_pathGain {Γ : Type w} [Group Γ] (S : Finset Γ) (h1 : (1 : Γ) ∈ S)
    (k N n : ℕ) (p : Fin n) (j : Fin k) (r : Fin N)
    (start : ℕ) (l : List S) (hl : l ≠ []) (hb : start + l.length ≤ N) :
    (genFlowerGraph S (k * N ^ 2) n).pathGain (genFlowerGain S (k * N ^ 2) n)
        (altTrail S h1 k N n p j r start l hl hb) = (l.map Subtype.val).prod := by
  match l with
  | [] => exact absurd rfl hl
  | [s] =>
    dsimp only [altTrail]
    rw [pathGain_toPath]
    simp [starFlowerFwd, starFlowerDart, genFlowerGain]
  | s :: s' :: rest =>
    have ih := altTrail_pathGain S h1 k N n p j r (start + 1) (s' :: rest)
      (List.cons_ne_nil _ _) (by simp at hb ⊢; omega)
    dsimp only [altTrail]
    rw [pathGain_comp, pathGain_comp, pathGain_toPath, pathGain_toPath, ih]
    simp [starFlowerFwd, starFlowerBwd, starFlowerDart, genFlowerGain]

private theorem altTrail_mem_edges {Γ : Type w} [Group Γ] (S : Finset Γ) (h1 : (1 : Γ) ∈ S)
    (k N n : ℕ) (p : Fin n) (j : Fin k) (r : Fin N)
    (start : ℕ) (l : List S) (hl : l ≠ []) (hb : start + l.length ≤ N)
    {g : (genFlowerGraph S (k * N ^ 2) n).Edge}
    (hg : g ∈ Path.edges (genFlowerGraph S (k * N ^ 2) n)
      (altTrail S h1 k N n p j r start l hl hb)) :
    ∃ (s : S) (t : Fin N), start ≤ t.1 ∧ t.1 < start + l.length ∧
      g = (genFlowerGraph S (k * N ^ 2) n).edge (false, p, (s, flowerSlot k N j r t)) := by
  match l with
  | [] => exact absurd rfl hl
  | [s] =>
    dsimp only [altTrail] at hg
    rw [Path.edges_toPath, List.mem_singleton] at hg
    exact ⟨s, ⟨start, by simp at hb; omega⟩, le_rfl, by simp, hg⟩
  | s :: s' :: rest =>
    dsimp only [altTrail] at hg
    simp only [Path.edges_comp, Path.edges_toPath, List.mem_append, List.mem_singleton] at hg
    rcases hg with (rfl | rfl) | htail
    · exact ⟨s, ⟨start, by simp at hb; omega⟩, le_rfl, by simp, rfl⟩
    · refine ⟨⟨1, h1⟩, ⟨start, by simp at hb; omega⟩, le_rfl, by simp, ?_⟩
      exact (starFlowerGraph_edge_eq_iff (Fin n) (S × Fin (k * N ^ 2)) true false p p _ _).mpr
        ⟨rfl, rfl⟩
    · obtain ⟨s₀, t, hge, hlt, heq⟩ := altTrail_mem_edges S h1 k N n p j r (start + 1)
        (s' :: rest) (List.cons_ne_nil _ _) (by simp at hb ⊢; omega) htail
      exact ⟨s₀, t, by omega, by simp at hlt ⊢; omega, heq⟩

private theorem altTrail_isTrail {Γ : Type w} [Group Γ] (S : Finset Γ) (h1 : (1 : Γ) ∈ S)
    (k N n : ℕ) (p : Fin n) (j : Fin k) (r : Fin N)
    (start : ℕ) (l : List S) (hl : l ≠ []) (hb : start + l.length ≤ N)
    (hno1 : l.length = 1 ∨ ∀ s ∈ l, s.1 ≠ 1) :
    Path.IsTrail (genFlowerGraph S (k * N ^ 2) n)
      (altTrail S h1 k N n p j r start l hl hb) := by
  match l with
  | [] => exact absurd rfl hl
  | [_] => exact Path.isTrail_toPath _ _
  | s :: s' :: rest =>
    have hall : ∀ x ∈ s :: s' :: rest, x.1 ≠ 1 :=
      hno1.resolve_left (by simp)
    have hs_ne : s.1 ≠ 1 := hall s (by simp)
    have htail_trail := altTrail_isTrail S h1 k N n p j r (start + 1) (s' :: rest)
      (List.cons_ne_nil _ _) (by simp at hb ⊢; omega)
      (.inr fun x hx ↦ hall x (List.mem_cons_of_mem _ hx))
    dsimp only [altTrail]
    rw [Path.isTrail_comp_iff]
    refine ⟨(Path.isTrail_comp_iff _ _ _).mpr
        ⟨Path.isTrail_toPath _ _, Path.isTrail_toPath _ _, ?_⟩,
      htail_trail, ?_⟩
    · intro g hg₁ hg₂
      rw [Path.edges_toPath, List.mem_singleton] at hg₁ hg₂
      have hpi := (starFlowerGraph_edge_eq_iff (Fin n) (S × Fin (k * N ^ 2)) false true p p
        (s, flowerSlot k N j r ⟨start, by simp at hb; omega⟩)
        (⟨1, h1⟩, flowerSlot k N j r ⟨start, by simp at hb; omega⟩)).mp (hg₁.symm.trans hg₂)
      exact hs_ne (congrArg Subtype.val (congrArg Prod.fst hpi.2))
    · intro g hg₁ hg₂
      obtain ⟨s₀, t, hge, _, heq⟩ := altTrail_mem_edges S h1 k N n p j r (start + 1)
        (s' :: rest) (List.cons_ne_nil _ _) (by simp at hb ⊢; omega) hg₂
      simp only [Path.edges_comp, Path.edges_toPath, List.mem_append, List.mem_singleton] at hg₁
      rcases hg₁ with rfl | rfl
      · have hpi := (starFlowerGraph_edge_eq_iff (Fin n) (S × Fin (k * N ^ 2)) false false p p
          (s, flowerSlot k N j r ⟨start, by simp at hb; omega⟩)
          (s₀, flowerSlot k N j r t)).mp heq
        have ht_eq := (flowerSlot_injective (congrArg Prod.snd hpi.2)).2.2
        have : start = t.1 := congrArg Fin.val ht_eq
        omega
      · have hpi := (starFlowerGraph_edge_eq_iff (Fin n) (S × Fin (k * N ^ 2)) true false p p
          (⟨1, h1⟩, flowerSlot k N j r ⟨start, by simp at hb; omega⟩)
          (s₀, flowerSlot k N j r t)).mp heq
        have ht_eq := (flowerSlot_injective (congrArg Prod.snd hpi.2)).2.2
        have : start = t.1 := congrArg Fin.val ht_eq
        omega

/-- Universality of generating flowers: for any finite group `Γ`, generating set `S : Finset Γ`
with `1 ∈ S` and `Subgroup.closure (S : Set Γ) = ⊤`, and `k, n : ℕ`, the generating flower
`(genFlowerGraph S (k * |Γ| ^ 2) n, genFlowerGain S (k * |Γ| ^ 2) n)` admits a `none`-near-full
immersion of `(richFlowerGraph Γ k n, richFlowerGain Γ k n)` fixing the center `none` and every
peripheral vertex `some i` (with accommodating labeling `genFlowerGain` itself). -/
theorem exists_nearFullImmersionAt_richFlower_of_genFlower {Γ : Type w} [Group Γ] [Fintype Γ]
    {S : Finset Γ} (h1 : (1 : Γ) ∈ S) (hgen : Subgroup.closure (S : Set Γ) = ⊤) (k n : ℕ) :
    ∃ ι : GainImmersion (richFlowerGraph Γ k n)
        (genFlowerGraph S (k * Fintype.card Γ ^ 2) n)
        (richFlowerGain Γ k n) (genFlowerGain S (k * Fintype.card Γ ^ 2) n),
      ι.IsNearFullAt none ∧ ι.mapV none = none ∧ (∀ i : Fin n, ι.mapV (some i) = some i) ∧
        ι.potential = 1 := by
  classical
  let N := Fintype.card Γ
  let eΓ : Γ ≃ Fin N := Fintype.equivFin Γ
  let G := genFlowerGraph S (k * N ^ 2) n
  let mkV := starFlowerVert (Fin n) (S × Fin (k * N ^ 2))
  have hw_ex : ∀ α : Γ, ∃ l : List S, (l.map Subtype.val).prod = α ∧ l ≠ [] ∧
      l.length ≤ N ∧ (l.length = 1 ∨ ∀ s ∈ l, s.1 ≠ 1) := fun α ↦ by
    by_cases hα1 : α = 1
    · subst hα1
      exact ⟨[⟨1, h1⟩], by simp, List.cons_ne_nil _ _, Fintype.card_pos, .inl rfl⟩
    · have hmem : α ∈ Subgroup.closure (S : Set Γ) := hgen.symm ▸ Subgroup.mem_top α
      obtain ⟨w, hwS, hwp, hpos, hle, hne1⟩ := exists_short_word_of_mem_closure h1 hmem
      let l : List S := w.attach.map fun ⟨s, hs⟩ ↦ ⟨s, hwS s hs⟩
      have hmap : l.map Subtype.val = w := by
        simp [l, List.map_map, Function.comp_def]
      refine ⟨l, by rw [hmap, hwp], ?_, by simpa [l] using hle, .inr fun s hs h1eq ↦ ?_⟩
      · intro hemp
        have := congrArg List.length hemp
        simp only [l, List.length_map, List.length_attach, List.length_nil] at this
        omega
      · exact (hne1 hα1).1 (h1eq ▸ (hmap ▸ List.mem_map_of_mem hs))
  let word : Γ → List S := fun α ↦ (hw_ex α).choose
  have hword_prod : ∀ α, ((word α).map Subtype.val).prod = α := fun α ↦ (hw_ex α).choose_spec.1
  have hword_ne : ∀ α, word α ≠ [] := fun α ↦ (hw_ex α).choose_spec.2.1
  have hword_le : ∀ α, (word α).length ≤ N := fun α ↦ (hw_ex α).choose_spec.2.2.1
  have hword_no1 : ∀ α, (word α).length = 1 ∨ ∀ s ∈ word α, s.1 ≠ 1 :=
    fun α ↦ (hw_ex α).choose_spec.2.2.2
  let trail : ∀ (p : Fin n), Γ × Fin k → G.Path (mkV none) (mkV (some p)) := fun p aj ↦
    altTrail S h1 k N n p aj.2 (eΓ aj.1) 0 (word aj.1) (hword_ne aj.1)
      (by simpa using hword_le aj.1)
  let ι : GainImmersion (richFlowerGraph Γ k n) G (richFlowerGain Γ k n)
      (genFlowerGain S (k * N ^ 2) n) :=
    GainImmersion.ofStarFlower
      (isGainAssignment_richFlowerGain Γ k n)
      (isGainAssignment_genFlowerGain S (k * N ^ 2) n)
      mkV (fun _ _ h ↦ h)
      trail
      (fun p aj ↦ altTrail_length_pos S h1 k N n p aj.2 (eΓ aj.1) 0 (word aj.1)
        (hword_ne aj.1) (by simpa using hword_le aj.1))
      (fun p aj ↦ altTrail_isTrail S h1 k N n p aj.2 (eΓ aj.1) 0 (word aj.1)
        (hword_ne aj.1) (by simpa using hword_le aj.1) (hword_no1 aj.1))
      (fun p₁ aj₁ p₂ aj₂ hne g hg₁ hg₂ ↦ by
        obtain ⟨s₁, t₁, _, _, heq₁⟩ := altTrail_mem_edges S h1 k N n p₁ aj₁.2 (eΓ aj₁.1) 0
          (word aj₁.1) (hword_ne aj₁.1) (by simpa using hword_le aj₁.1) hg₁
        obtain ⟨s₂, t₂, _, _, heq₂⟩ := altTrail_mem_edges S h1 k N n p₂ aj₂.2 (eΓ aj₂.1) 0
          (word aj₂.1) (hword_ne aj₂.1) (by simpa using hword_le aj₂.1) hg₂
        have hpi := (starFlowerGraph_edge_eq_iff (Fin n) (S × Fin (k * N ^ 2)) false false
          p₁ p₂ (s₁, flowerSlot k N aj₁.2 (eΓ aj₁.1) t₁)
          (s₂, flowerSlot k N aj₂.2 (eΓ aj₂.1) t₂)).mp (heq₁.symm.trans heq₂)
        have hslot := flowerSlot_injective (congrArg Prod.snd hpi.2)
        have ha : aj₁.1 = aj₂.1 := eΓ.injective hslot.2.1
        have hj : aj₁.2 = aj₂.2 := hslot.1
        exact hne (Prod.ext hpi.1 (Prod.ext ha hj)))
      1
      (fun p aj ↦ by
        rw [G.switchGain_one]
        exact (altTrail_pathGain S h1 k N n p aj.2 (eΓ aj.1) 0 (word aj.1)
          (hword_ne aj.1) (by simpa using hword_le aj.1)).trans (hword_prod aj.1))
  exact ⟨ι, isNearFullAt_starFlowerGraph ι rfl, rfl, fun _ ↦ rfl, rfl⟩

end GenFlowerUniversal

/-! ### Subgroup-packing extraction and flower monotonicity -/

section PackingAndMono

/-- Given an immersion `φ` of `(richFlowerGraph Γ k n, richFlowerGain Γ k n)` into `(G, γG)`,
any switching-equivalent labeling `γG'` of `γG`, and any proper subgroup `Γ' < ⊤`, `(G, γG')`
admits a family of `k * n` pairwise edge-disjoint circuits based at `φ.mapV none` whose
`γG'`-gains all lie outside `Γ'`. -/
theorem exists_circuits_outside_subgroup_of_richFlower {G : SerreGraph.{u, v}} {Γ : Type w}
    [Group Γ] {γG γG' : G.E → Γ} {k n : ℕ}
    (φ : GainImmersion (richFlowerGraph Γ k n) G (richFlowerGain Γ k n) γG)
    (hsw : G.IsSwitchingEquiv γG γG') {Γ' : Subgroup Γ} (hproper : Γ' < ⊤) :
    ∃ C : Fin (k * n) → G.Path (φ.mapV none) (φ.mapV none),
      (∀ idx, Path.IsCircuit G (C idx)) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → List.Disjoint (Path.edges G (C i₁)) (Path.edges G (C i₂))) ∧
      (∀ idx, G.pathGain γG' (C idx) ∉ Γ') := by
  have hsw_acc : G.IsSwitchingEquiv φ.accommodatingLabeling γG' :=
    φ.isSwitchingEquiv_accommodatingLabeling.symm.trans hsw
  obtain ⟨η, rfl⟩ := hsw_acc
  have hnot_top : ∃ β : Γ, β ∉ Γ' := by
    by_contra hall
    push Not at hall
    exact (ne_of_lt hproper) (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨β, hβ⟩ := hnot_top
  let c₀ : Γ := η (φ.mapV none)
  let α : Γ := c₀ * β * c₀⁻¹
  have hconj : c₀⁻¹ * α * c₀ = β := by
    simp only [α, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]
  have hα_ne_one : α ≠ 1 := by
    intro h1
    have hβ1 : β = 1 := by rw [← hconj, h1, mul_one, inv_mul_cancel]
    exact hβ (hβ1 ▸ Γ'.one_mem)
  let petalCircuit : Fin n × Fin k → (richFlowerGraph Γ k n).Path
      (starFlowerVert (Fin n) (Γ × Fin k) none)
      (starFlowerVert (Fin n) (Γ × Fin k) none) := fun ⟨p, j⟩ ↦
    (starFlowerFwd (Fin n) (Γ × Fin k) p (α, j)).toPath.comp
      (starFlowerBwd (Fin n) (Γ × Fin k) p (1, j)).toPath
  have hpc_circuit : ∀ pj, Path.IsCircuit (richFlowerGraph Γ k n) (petalCircuit pj) := by
    rintro ⟨p, j⟩
    refine (Path.isCircuit_def (richFlowerGraph Γ k n) _).mpr ⟨?_, ?_⟩
    · rw [Path.isTrail_def]
      dsimp only [petalCircuit]
      rw [Path.edges_comp, Path.edges_toPath, Path.edges_toPath]
      simp only [starFlowerFwd, starFlowerBwd, starFlowerDart, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
        and_self, and_true]
      intro heq
      have hpi := (starFlowerGraph_edge_eq_iff (Fin n) (Γ × Fin k) false true p p
        (α, j) (1, j)).mp heq
      exact hα_ne_one (congrArg Prod.fst hpi.2)
    · dsimp only [petalCircuit]
      rw [Quiver.Path.length_comp, Quiver.Path.length_toPath]
      omega
  have hpc_disj : ∀ pj₁ pj₂, pj₁ ≠ pj₂ →
      List.Disjoint (Path.edges (richFlowerGraph Γ k n) (petalCircuit pj₁))
        (Path.edges (richFlowerGraph Γ k n) (petalCircuit pj₂)) := by
    rintro ⟨p₁, j₁⟩ ⟨p₂, j₂⟩ hne g hg₁ hg₂
    dsimp only [petalCircuit] at hg₁ hg₂
    rw [Path.edges_comp, Path.edges_toPath, Path.edges_toPath] at hg₁ hg₂
    simp only [starFlowerFwd, starFlowerBwd, starFlowerDart, List.mem_append,
      List.mem_singleton] at hg₁ hg₂
    rcases hg₁ with rfl | rfl <;> rcases hg₂ with h | h
    · have hpi := (starFlowerGraph_edge_eq_iff (Fin n) (Γ × Fin k) false false p₁ p₂
        (α, j₁) (α, j₂)).mp h
      exact hne (Prod.ext hpi.1 (congrArg (Prod.snd : Γ × Fin k → Fin k) hpi.2))
    · have hpi := (starFlowerGraph_edge_eq_iff (Fin n) (Γ × Fin k) false true p₁ p₂
        (α, j₁) (1, j₂)).mp h
      exact hne (Prod.ext hpi.1 (congrArg (Prod.snd : Γ × Fin k → Fin k) hpi.2))
    · have hpi := (starFlowerGraph_edge_eq_iff (Fin n) (Γ × Fin k) true false p₁ p₂
        (1, j₁) (α, j₂)).mp h
      exact hne (Prod.ext hpi.1 (congrArg (Prod.snd : Γ × Fin k → Fin k) hpi.2))
    · have hpi := (starFlowerGraph_edge_eq_iff (Fin n) (Γ × Fin k) true true p₁ p₂
        (1, j₁) (1, j₂)).mp h
      exact hne (Prod.ext hpi.1 (congrArg (Prod.snd : Γ × Fin k → Fin k) hpi.2))
  have hpc_gain : ∀ pj, (richFlowerGraph Γ k n).pathGain (richFlowerGain Γ k n) (petalCircuit pj) =
      α := by
    rintro ⟨p, j⟩
    dsimp only [petalCircuit]
    rw [pathGain_comp, pathGain_toPath, pathGain_toPath]
    simp [starFlowerFwd, starFlowerBwd, starFlowerDart, richFlowerGain]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.mul_zero]
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    let decode : Fin (k * n) → Fin n × Fin k := fun idx ↦
      (⟨idx.1 % n, Nat.mod_lt _ hn_pos⟩,
        ⟨idx.1 / n, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ idx.2)⟩)
    have hdecode_inj : Function.Injective decode := fun i₁ i₂ h ↦ by
      have hmod : i₁.1 % n = i₂.1 % n := congrArg (fun x : Fin n × Fin k ↦ x.1.1) h
      have hdiv : i₁.1 / n = i₂.1 / n := congrArg (fun x : Fin n × Fin k ↦ x.2.1) h
      exact Fin.ext (by rw [← Nat.div_add_mod i₁.1 n, ← Nat.div_add_mod i₂.1 n, hdiv, hmod])
    refine ⟨fun idx ↦ φ.mapPath (petalCircuit (decode idx)), ?_, ?_, ?_⟩
    · intro idx
      refine (Path.isCircuit_def G _).mpr
        ⟨φ.isTrail_mapPath (hpc_circuit (decode idx)).isTrail, ?_⟩
      exact (hpc_circuit (decode idx)).length_pos.trans_le (φ.length_mapPath_ge _)
    · intro i₁ i₂ hne
      exact φ.edge_disjoint_mapPath (hpc_disj (decode i₁) (decode i₂)
        (fun h ↦ hne (hdecode_inj h)))
    · intro idx
      dsimp only
      have hgain : G.pathGain φ.accommodatingLabeling (φ.mapPath (petalCircuit (decode idx))) =
          α :=
        (φ.pathGain_mapPath (petalCircuit (decode idx))).trans (hpc_gain (decode idx))
      have hsw_gain :
          G.pathGain (G.switchGain φ.accommodatingLabeling η)
            (φ.mapPath (petalCircuit (decode idx))) = β := by
        rw [G.pathGain_switchGain_closed, hgain]
        exact hconj
      exact hsw_gain.symm ▸ hβ

/-- Monotonicity of generating flowers: if `S₁ ⊆ S₂`, `k₁ ≤ k₂`, and `n₁ ≤ n₂`, then
`(genFlowerGraph S₂ k₂ n₂, genFlowerGain S₂ k₂ n₂)` admits a `none`-near-full immersion of
`(genFlowerGraph S₁ k₁ n₁, genFlowerGain S₁ k₁ n₁)` fixing `none` and mapping `some i` to
`some (Fin.castLE hn i)`. -/
theorem exists_nearFullImmersionAt_genFlower_mono {Γ : Type w} [Group Γ] {S₁ S₂ : Finset Γ}
    (hS : S₁ ⊆ S₂) {k₁ k₂ n₁ n₂ : ℕ} (hk : k₁ ≤ k₂) (hn : n₁ ≤ n₂) :
    ∃ ι : GainImmersion (genFlowerGraph S₁ k₁ n₁) (genFlowerGraph S₂ k₂ n₂)
        (genFlowerGain S₁ k₁ n₁) (genFlowerGain S₂ k₂ n₂),
      ι.IsNearFullAt none ∧ ι.mapV none = none ∧
        (∀ i : Fin n₁, ι.mapV (some i) = some (Fin.castLE hn i)) ∧ ι.potential = 1 := by
  let F₂ := genFlowerGraph S₂ k₂ n₂
  let mkV := starFlowerVert (Fin n₂) (S₂ × Fin k₂)
  let mapV : Option (Fin n₁) → F₂.V := fun v ↦ mkV (Option.map (Fin.castLE hn) v)
  have mapV_inj : Function.Injective mapV :=
    Option.map_injective (Fin.castLE_injective hn)
  let ι : GainImmersion (genFlowerGraph S₁ k₁ n₁) F₂
      (genFlowerGain S₁ k₁ n₁) (genFlowerGain S₂ k₂ n₂) :=
    GainImmersion.ofStarFlower
      (isGainAssignment_genFlowerGain S₁ k₁ n₁)
      (isGainAssignment_genFlowerGain S₂ k₂ n₂)
      mapV mapV_inj
      (fun p sj ↦ (starFlowerFwd (Fin n₂) (S₂ × Fin k₂) (Fin.castLE hn p)
        (⟨sj.1.1, hS sj.1.2⟩, Fin.castLE hk sj.2)).toPath)
      (fun _ _ ↦ by rw [Quiver.Path.length_toPath])
      (fun _ _ ↦ Path.isTrail_toPath F₂ _)
      (fun p₁ sj₁ p₂ sj₂ hne g hg₁ hg₂ ↦ by
        rw [Path.edges_toPath, List.mem_singleton] at hg₁ hg₂
        have hpi := (starFlowerGraph_edge_eq_iff (Fin n₂) (S₂ × Fin k₂) false false
          (Fin.castLE hn p₁) (Fin.castLE hn p₂)
          (⟨sj₁.1.1, hS sj₁.1.2⟩, Fin.castLE hk sj₁.2)
          (⟨sj₂.1.1, hS sj₂.1.2⟩, Fin.castLE hk sj₂.2)).mp (hg₁.symm.trans hg₂)
        have hp : p₁ = p₂ := Fin.castLE_injective hn hpi.1
        have hs : sj₁.1 = sj₂.1 :=
          Subtype.ext (congrArg (fun x : S₂ × Fin k₂ ↦ x.1.1) hpi.2)
        have hj : sj₁.2 = sj₂.2 :=
          Fin.castLE_injective hk (congrArg (Prod.snd : S₂ × Fin k₂ → Fin k₂) hpi.2)
        exact hne (Prod.ext hp (Prod.ext hs hj)))
      1
      (fun _ _ ↦ by
        rw [F₂.switchGain_one, F₂.pathGain_toPath]; rfl)
  exact ⟨ι, isNearFullAt_starFlowerGraph ι rfl, rfl, fun _ ↦ rfl, rfl⟩

/-- Monotonicity of rich flowers: if `k₁ ≤ k₂` and `n₁ ≤ n₂`, then `(richFlowerGraph Γ k₂ n₂,
richFlowerGain Γ k₂ n₂)` admits a `none`-near-full immersion of `(richFlowerGraph Γ k₁ n₁,
richFlowerGain Γ k₁ n₁)` fixing `none` and mapping `some i` to `some (Fin.castLE hn i)`. -/
theorem exists_nearFullImmersionAt_richFlower_mono (Γ : Type w) [Group Γ]
    {k₁ k₂ n₁ n₂ : ℕ} (hk : k₁ ≤ k₂) (hn : n₁ ≤ n₂) :
    ∃ ι : GainImmersion (richFlowerGraph Γ k₁ n₁) (richFlowerGraph Γ k₂ n₂)
        (richFlowerGain Γ k₁ n₁) (richFlowerGain Γ k₂ n₂),
      ι.IsNearFullAt none ∧ ι.mapV none = none ∧
        (∀ i : Fin n₁, ι.mapV (some i) = some (Fin.castLE hn i)) ∧ ι.potential = 1 := by
  let F₂ := richFlowerGraph Γ k₂ n₂
  let mkV := starFlowerVert (Fin n₂) (Γ × Fin k₂)
  let mapV : Option (Fin n₁) → F₂.V := fun v ↦ mkV (Option.map (Fin.castLE hn) v)
  have mapV_inj : Function.Injective mapV :=
    Option.map_injective (Fin.castLE_injective hn)
  let ι : GainImmersion (richFlowerGraph Γ k₁ n₁) F₂
      (richFlowerGain Γ k₁ n₁) (richFlowerGain Γ k₂ n₂) :=
    GainImmersion.ofStarFlower
      (isGainAssignment_richFlowerGain Γ k₁ n₁)
      (isGainAssignment_richFlowerGain Γ k₂ n₂)
      mapV mapV_inj
      (fun p aj ↦ (starFlowerFwd (Fin n₂) (Γ × Fin k₂) (Fin.castLE hn p)
        (aj.1, Fin.castLE hk aj.2)).toPath)
      (fun _ _ ↦ by rw [Quiver.Path.length_toPath])
      (fun _ _ ↦ Path.isTrail_toPath F₂ _)
      (fun p₁ aj₁ p₂ aj₂ hne g hg₁ hg₂ ↦ by
        rw [Path.edges_toPath, List.mem_singleton] at hg₁ hg₂
        have hpi := (starFlowerGraph_edge_eq_iff (Fin n₂) (Γ × Fin k₂) false false
          (Fin.castLE hn p₁) (Fin.castLE hn p₂)
          (aj₁.1, Fin.castLE hk aj₁.2) (aj₂.1, Fin.castLE hk aj₂.2)).mp (hg₁.symm.trans hg₂)
        have hp : p₁ = p₂ := Fin.castLE_injective hn hpi.1
        have ha : aj₁.1 = aj₂.1 := congrArg (Prod.fst : Γ × Fin k₂ → Γ) hpi.2
        have hj : aj₁.2 = aj₂.2 :=
          Fin.castLE_injective hk (congrArg (Prod.snd : Γ × Fin k₂ → Fin k₂) hpi.2)
        exact hne (Prod.ext hp (Prod.ext ha hj)))
      1
      (fun _ _ ↦ by
        rw [F₂.switchGain_one, F₂.pathGain_toPath]; rfl)
  exact ⟨ι, isNearFullAt_starFlowerGraph ι rfl, rfl, fun _ ↦ rfl, rfl⟩

end PackingAndMono

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: over `Multiplicative (ZMod 2)`, the `(Γ, 1, 2)`-rich flower
admits a `none`-near-full immersion into the `(Γ, 4, 2)`-generating flower generated by all of
`Γ`. -/
theorem hasNearFullImmersionAt_richFlower_genFlower_zmod2 :
    HasNearFullImmersionAt
      (richFlowerGraph (Multiplicative (ZMod 2)) 1 2)
      (genFlowerGraph (Finset.univ : Finset (Multiplicative (ZMod 2)))
        (1 * Fintype.card (Multiplicative (ZMod 2)) ^ 2) 2)
      (richFlowerGain (Multiplicative (ZMod 2)) 1 2)
      (genFlowerGain (Finset.univ : Finset (Multiplicative (ZMod 2)))
        (1 * Fintype.card (Multiplicative (ZMod 2)) ^ 2) 2)
      none := by
  obtain ⟨ι, hnf, _, _, _⟩ := exists_nearFullImmersionAt_richFlower_of_genFlower
    (Γ := Multiplicative (ZMod 2)) (S := Finset.univ) (Finset.mem_univ 1)
    (by simp) 1 2
  exact (hasNearFullImmersionAt_iff ..).mpr ⟨ι, hnf⟩

/-- Negative witness: a flower with strictly more petals cannot immerse into a flower with fewer
petals, regardless of multiplicities or group labelings. -/
theorem not_hasGainImmersion_flower_of_card_lt {Γ : Type w} [Group Γ] {k₁ k₂ n₁ n₂ : ℕ}
    (hlt : n₂ < n₁) (γ₁ : (flowerGraph k₁ n₁).E → Γ) (γ₂ : (flowerGraph k₂ n₂).E → Γ) :
    ¬ HasGainImmersion (flowerGraph k₁ n₁) (flowerGraph k₂ n₂) γ₁ γ₂ := by
  rw [hasGainImmersion_iff]
  rintro ⟨ι⟩
  have hle := Fintype.card_le_of_injective ι.mapV ι.mapV_inj
  have h1 : Fintype.card (flowerGraph k₁ n₁).V = n₁ + 1 := by
    change Fintype.card (Option (Fin n₁)) = n₁ + 1; simp
  have h2 : Fintype.card (flowerGraph k₂ n₂).V = n₂ + 1 := by
    change Fintype.card (Option (Fin n₂)) = n₂ + 1; simp
  rw [h1, h2] at hle
  omega

/-- Concrete `[Nontrivial]` negative witness over `Multiplicative (ZMod 2)`: the `(2, 2)`-flower
on `3` vertices does not immerse into the `(2, 1)`-flower on `2` vertices. -/
theorem not_hasGainImmersion_flower_zmod2 :
    ¬ HasGainImmersion (flowerGraph 2 2) (flowerGraph 2 1)
        (1 : (flowerGraph 2 2).E → Multiplicative (ZMod 2))
        (1 : (flowerGraph 2 1).E → Multiplicative (ZMod 2)) :=
  not_hasGainImmersion_flower_of_card_lt (by omega) _ _

end Witnesses

end PaperLib.SerreGraph
