/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.NotAllEqualSAT.Defs
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Dynamics.Flow.Kuramoto.Defs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Complexity-Theoretic Carriers and Decision Languages for Kuramoto Stability

This module defines the positively integer-weighted finite graph carrier
`PaperLib.SimpleGraph.WeightedFinGraph`, its prefix-free unary encoding
`PaperLib.SimpleGraph.encodeUnaryWeightedFinGraph`, polynomial-time
(`Computability.ComputableInPolyTime`) combinatorial extractors and conversions with
`SimpleGraph.FinGraph`, the unweighted and unary-weighted non-consensus linear stability decision
languages `PaperLib.SimpleGraph.unweightedKuramotoStableLang` and
`PaperLib.SimpleGraph.unaryWeightedKuramotoStableLang`, the polynomial-time many-one unit-weight
embedding `PaperLib.SimpleGraph.polyTimeManyOneReducible_unweighted_to_unaryWeighted`, and
explicit non-vacuity witnesses (`PaperLib.SimpleGraph.fiveCycle_mem_unweightedKuramotoStableLang`
and `PaperLib.SimpleGraph.threeComplete_not_mem_unweightedKuramotoStableLang`).

## Main definitions

- `PaperLib.SimpleGraph.WeightedFinGraph`: positively integer-weighted finite simple graphs.
- `PaperLib.SimpleGraph.WeightedFinGraph.toFinGraph`,
  `PaperLib.SimpleGraph.WeightedFinGraph.ofFinGraph`,
  `PaperLib.SimpleGraph.WeightedFinGraph.totalWeight`: forgetful projection, unit-weight
  embedding, and total edge weight.
- `PaperLib.SimpleGraph.encodeUnaryWeightedFinGraph`: prefix-free unary row-major encoding.
- `PaperLib.SimpleGraph.unweightedKuramotoStableLang`,
  `PaperLib.SimpleGraph.unaryWeightedKuramotoStableLang`: unweighted and unary-weighted
  non-consensus linearly stable Kuramoto decision languages.

## Main results

- `PaperLib.SimpleGraph.WeightedFinGraph.two_mul_totalWeight_eq`,
  `PaperLib.SimpleGraph.WeightedFinGraph.weight_le_totalWeight`: total-weight parity and entry
  bound.
- `PaperLib.SimpleGraph.length_encodeUnaryWeightedFinGraph`,
  `PaperLib.SimpleGraph.encodeUnaryWeightedFinGraph_injective`: exact unary encoding length and
  injectivity.
- `PaperLib.SimpleGraph.computableInPolyTime_numVertices_weightedFinGraph`,
  `PaperLib.SimpleGraph.computableInPolyTime_totalWeight_weightedFinGraph`,
  `PaperLib.SimpleGraph.computableInPolyTime_weight_weightedFinGraph`,
  `PaperLib.SimpleGraph.encodeUnaryWeightedFinGraph_ofFinGraph`,
  `PaperLib.SimpleGraph.computableInPolyTime_ofFinGraph`,
  `PaperLib.SimpleGraph.computableInPolyTime_toFinGraph`: polynomial-time extractors and
  conversions.
- `PaperLib.SimpleGraph.ofFinGraph_mem_unaryWeightedKuramotoStableLang_iff`,
  `PaperLib.SimpleGraph.polyTimeManyOneReducible_unweighted_to_unaryWeighted`: unit-weight
  embedding and polynomial-time many-one reduction.
- `PaperLib.SimpleGraph.kuramotoAlgebraicConnectivity_pos_of_cos_pos`,
  `PaperLib.SimpleGraph.fiveCycle_mem_unweightedKuramotoStableLang`,
  `PaperLib.SimpleGraph.threeComplete_not_mem_unweightedKuramotoStableLang`,
  `PaperLib.SimpleGraph.ofFinGraph_fiveCycle_mem_unaryWeightedKuramotoStableLang`,
  `PaperLib.SimpleGraph.ofFinGraph_threeComplete_not_mem_unaryWeightedKuramotoStableLang`:
  positive-cosine stability criterion and non-vacuity witnesses.

## References

- Y. Kuramoto, *Chemical Oscillations, Waves, and Turbulence*, Springer, 1984.
  doi:10.1007/978-3-642-69689-3
- S. H. Strogatz, *Nonlinear Dynamics and Chaos*, CRC Press, 2018.
  doi:10.1201/9780429492563
- R. Taylor, *There is no non-zero stable fixed point for dense networks in the homogeneous
  Kuramoto model*, Journal of Physics A: Mathematical and Theoretical, 2012.
  doi:10.1088/1751-8113/45/5/055102
- R. Taylor, *Finding non-zero stable fixed points of the weighted Kuramoto model is NP-hard*,
  2015. arXiv:1502.06688
- S. Ling, R. Xu, and A. S. Bandeira, *On the Landscape of Synchronization Networks: A Perspective
  from Nonconvex Optimization*, SIAM Journal on Optimization, 2019.
  doi:10.1137/18m1217644
-/

public section

open Finset
open scoped Matrix

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph (FinGraph encodeFinGraph encodeFinGraph_def cycleGraph cycleGraph_adj
  connected_cycleGraph_add_one top_adj)

/-! ### 1. Positively Integer-Weighted Finite Graphs -/

section WeightedFinGraphSection

/-- Canonical carrier of finite simple graphs on `Fin numVertices` equipped with symmetric positive
natural-number edge weights (`0 < weight u v ↔ graph.Adj u v`). -/
@[ext]
structure WeightedFinGraph where
  /-- Number of vertices in the finite graph. -/
  numVertices : ℕ
  /-- Underlying simple graph on `Fin numVertices`. -/
  graph : SimpleGraph (Fin numVertices)
  /-- Symmetric nonnegative integer weight matrix supported precisely on the edges of `graph`. -/
  weight : Fin numVertices → Fin numVertices → ℕ
  /-- Symmetry of the edge weight matrix. -/
  weight_symm : ∀ u v, weight u v = weight v u
  /-- Positivity of weights characterizes graph adjacency. -/
  weight_pos_iff : ∀ u v, 0 < weight u v ↔ graph.Adj u v

/-- Self-weights vanish identically on any `WeightedFinGraph` because `graph` is loopless. -/
@[simp, grind =]
theorem WeightedFinGraph.weight_self (I : WeightedFinGraph) (u : Fin I.numVertices) :
    I.weight u u = 0 := by
  by_contra hne
  exact I.graph.loopless.irrefl u ((I.weight_pos_iff u u).mp (Nat.pos_of_ne_zero hne))

/-- Forget the edge weights of a `WeightedFinGraph` to obtain a `SimpleGraph.FinGraph`. -/
def WeightedFinGraph.toFinGraph (I : WeightedFinGraph) : FinGraph :=
  ⟨I.numVertices, I.graph⟩

/-- Definitional unfolding of `WeightedFinGraph.toFinGraph`. -/
lemma WeightedFinGraph.toFinGraph_def (I : WeightedFinGraph) :
    I.toFinGraph = ⟨I.numVertices, I.graph⟩ := by
  rfl

/-- First projection of `WeightedFinGraph.toFinGraph`. -/
@[simp, grind =]
theorem WeightedFinGraph.toFinGraph_fst (I : WeightedFinGraph) :
    I.toFinGraph.1 = I.numVertices := by
  rfl

/-- Second projection of `WeightedFinGraph.toFinGraph`. -/
theorem WeightedFinGraph.toFinGraph_snd (I : WeightedFinGraph) :
    HEq I.toFinGraph.2 I.graph := by
  rfl

/-- Unit-weight embedding of a `SimpleGraph.FinGraph` into `WeightedFinGraph`, assigning weight `1`
to every edge and `0` to every non-edge. -/
@[expose]
noncomputable def WeightedFinGraph.ofFinGraph (I : FinGraph) : WeightedFinGraph where
  numVertices := I.1
  graph := I.2
  weight u v := let _ := Classical.decRel I.2.Adj; if I.2.Adj u v then 1 else 0
  weight_symm u v := by
    let _ := Classical.decRel I.2.Adj
    simp only [I.2.adj_comm u v]
  weight_pos_iff u v := by
    let _ := Classical.decRel I.2.Adj
    split_ifs with h <;> simp [h]

/-- Vertex count of `WeightedFinGraph.ofFinGraph I`. -/
@[simp, grind =]
theorem WeightedFinGraph.numVertices_ofFinGraph (I : FinGraph) :
    (WeightedFinGraph.ofFinGraph I).numVertices = I.1 := by
  rfl

/-- Forgetting unit weights recovers the original `FinGraph`:
`(WeightedFinGraph.ofFinGraph I).toFinGraph = I`. -/
@[simp, grind =]
theorem WeightedFinGraph.toFinGraph_ofFinGraph (I : FinGraph) :
    (WeightedFinGraph.ofFinGraph I).toFinGraph = I := by
  rcases I with ⟨n, G⟩
  rfl

/-- Weight evaluation of `WeightedFinGraph.ofFinGraph I` at casted vertex indices. -/
theorem WeightedFinGraph.weight_ofFinGraph (I : FinGraph) [DecidableRel I.2.Adj]
    (u v : Fin I.1) :
    (WeightedFinGraph.ofFinGraph I).weight
        (Fin.cast (WeightedFinGraph.numVertices_ofFinGraph I).symm u)
        (Fin.cast (WeightedFinGraph.numVertices_ofFinGraph I).symm v) =
      if I.2.Adj u v then 1 else 0 := by
  by_cases h : I.2.Adj u v <;> simp [WeightedFinGraph.ofFinGraph, h]

/-- Total edge weight of a `WeightedFinGraph` (sum of weights over undirected edges). -/
def WeightedFinGraph.totalWeight (I : WeightedFinGraph) : ℕ :=
  (∑ u : Fin I.numVertices, ∑ v : Fin I.numVertices, I.weight u v) / 2

/-- Definitional unfolding of `WeightedFinGraph.totalWeight`. -/
lemma WeightedFinGraph.totalWeight_def (I : WeightedFinGraph) :
    I.totalWeight = (∑ u : Fin I.numVertices, ∑ v : Fin I.numVertices, I.weight u v) / 2 := by
  rfl

/-- Twice `I.totalWeight` equals the full double sum of `I.weight`. -/
theorem WeightedFinGraph.two_mul_totalWeight_eq (I : WeightedFinGraph) :
    2 * I.totalWeight = ∑ u : Fin I.numVertices, ∑ v : Fin I.numVertices, I.weight u v := by
  set n := I.numVertices
  set half : ℕ := ∑ u : Fin n, ∑ v : Fin n, if u.1 < v.1 then I.weight u v else 0
  have hhalf_swap :
      (∑ u : Fin n, ∑ v : Fin n, if v.1 < u.1 then I.weight u v else 0) = half := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [I.weight_symm u v]
  have hsplit :
      (∑ u : Fin n, ∑ v : Fin n, I.weight u v) = 2 * half := by
    have hpt : ∀ u v : Fin n,
        I.weight u v =
          (if u.1 < v.1 then I.weight u v else 0) +
          (if v.1 < u.1 then I.weight u v else 0) := fun u v ↦ by
      rcases Nat.lt_trichotomy u.1 v.1 with hlt | heq | hgt
      · simp [hlt, Nat.not_lt.mpr hlt.le]
      · obtain rfl : u = v := Fin.ext heq
        simp
      · simp [hgt, Nat.not_lt.mpr hgt.le]
    calc
      (∑ u : Fin n, ∑ v : Fin n, I.weight u v)
          = ∑ u : Fin n, ∑ v : Fin n,
              ((if u.1 < v.1 then I.weight u v else 0) +
               (if v.1 < u.1 then I.weight u v else 0)) :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hpt u v
      _ = half + ∑ u : Fin n, ∑ v : Fin n, if v.1 < u.1 then I.weight u v else 0 := by
            simp only [Finset.sum_add_distrib, half]
      _ = 2 * half := by rw [hhalf_swap, two_mul]
  rw [WeightedFinGraph.totalWeight_def, hsplit]
  omega

/-- Every single entry `I.weight u v` is bounded above by `I.totalWeight`. -/
theorem WeightedFinGraph.weight_le_totalWeight (I : WeightedFinGraph)
    (u v : Fin I.numVertices) :
    I.weight u v ≤ I.totalWeight := by
  by_cases huv : u = v
  · subst huv; simp
  · have h2 : 2 * I.weight u v ≤ 2 * I.totalWeight := by
      rw [I.two_mul_totalWeight_eq]
      let f : Fin I.numVertices × Fin I.numVertices → ℕ := fun p ↦ I.weight p.1 p.2
      have hsum : (∑ u : Fin I.numVertices, ∑ v : Fin I.numVertices, I.weight u v) =
          ∑ p : Fin I.numVertices × Fin I.numVertices, f p :=
        (Fintype.sum_prod_type f).symm
      rw [hsum]
      have hne : (u, v) ≠ (v, u) := fun h ↦ huv (Prod.ext_iff.mp h).1
      have hsub : ({(u, v), (v, u)} : Finset (Fin I.numVertices × Fin I.numVertices)) ⊆
          Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := f) hsub
      rw [Finset.sum_pair hne] at hle
      simpa [f, I.weight_symm v u, two_mul] using hle
    omega

end WeightedFinGraphSection

/-! ### 2. Unary Encoding, Injectivity, and Polynomial-Time Extractors -/

section EncodingAndPolyTime

/-- Prefix-free unary row-major encoding of a `WeightedFinGraph` `I` into `List Bool`, encoding
each entry `I.weight u v` as `encodeUnaryNat (I.weight u v) = 1^(I.weight u v) 0`. -/
def encodeUnaryWeightedFinGraph (I : WeightedFinGraph) : List Bool :=
  (List.finRange I.numVertices).flatMap fun u ↦
    (List.finRange I.numVertices).flatMap fun v ↦
      Computability.encodeUnaryNat (I.weight u v)

/-- Definitional unfolding of `PaperLib.SimpleGraph.encodeUnaryWeightedFinGraph`. -/
lemma encodeUnaryWeightedFinGraph_def (I : WeightedFinGraph) :
    encodeUnaryWeightedFinGraph I =
      (List.finRange I.numVertices).flatMap fun u ↦
        (List.finRange I.numVertices).flatMap fun v ↦
          Computability.encodeUnaryNat (I.weight u v) := by
  rfl

private def weightsList (I : WeightedFinGraph) : List ℕ :=
  (List.finRange I.numVertices).flatMap fun u ↦
    (List.finRange I.numVertices).map fun v ↦ I.weight u v

private lemma length_weightsList (I : WeightedFinGraph) :
    (weightsList I).length = I.numVertices * I.numVertices := by
  simp [weightsList, List.length_flatMap, List.sum_replicate]

private lemma sum_weightsList (I : WeightedFinGraph) :
    (weightsList I).sum = 2 * I.totalWeight := by
  rw [I.two_mul_totalWeight_eq, weightsList]
  have hflat : ∀ (L : List (Fin I.numVertices)) (f : Fin I.numVertices → List ℕ),
      (L.flatMap f).sum = (L.map (fun x ↦ (f x).sum)).sum := by
    intro L f
    induction L with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]
  rw [hflat]
  have hrow : ∀ u : Fin I.numVertices,
      ((List.finRange I.numVertices).map fun v ↦ I.weight u v).sum =
        ∑ v : Fin I.numVertices, I.weight u v := fun u ↦ (Fin.sum_univ_def _).symm
  have hmap : ((List.finRange I.numVertices).map
      (fun u ↦ ((List.finRange I.numVertices).map fun v ↦ I.weight u v).sum)) =
      (List.finRange I.numVertices).map (fun u ↦ ∑ v : Fin I.numVertices, I.weight u v) :=
    List.map_congr_left fun u _ ↦ hrow u
  rw [hmap, ← Fin.sum_univ_def]

private lemma encodeUnaryWeightedFinGraph_eq_flatMap (I : WeightedFinGraph) :
    encodeUnaryWeightedFinGraph I = (weightsList I).flatMap Computability.encodeUnaryNat := by
  rw [encodeUnaryWeightedFinGraph_def, weightsList, List.flatMap_assoc]
  refine List.flatMap_congr fun u _ ↦ ?_
  rw [List.flatMap_map]

private lemma length_flatMap_encodeUnaryNat (ts : List ℕ) :
    (ts.flatMap Computability.encodeUnaryNat).length = ts.length + ts.sum := by
  induction ts with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append, Computability.length_encodeUnaryNat,
      List.length_cons, List.sum_cons, ih]
    omega

/-- Exact bit-length formula for `encodeUnaryWeightedFinGraph`:
`(encodeUnaryWeightedFinGraph I).length = I.numVertices * I.numVertices + 2 * I.totalWeight`. -/
theorem length_encodeUnaryWeightedFinGraph (I : WeightedFinGraph) :
    (encodeUnaryWeightedFinGraph I).length = I.numVertices * I.numVertices + 2 * I.totalWeight := by
  rw [encodeUnaryWeightedFinGraph_eq_flatMap, length_flatMap_encodeUnaryNat, length_weightsList,
    sum_weightsList]

private lemma flatMap_encodeUnaryNat_injective :
    Function.Injective (fun ts : List ℕ ↦ ts.flatMap Computability.encodeUnaryNat) := by
  intro ts₁
  induction ts₁ with
  | nil =>
    intro ts₂ h
    cases ts₂ with
    | nil => rfl
    | cons k ks =>
      simp only [List.flatMap_nil, List.flatMap_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h.symm).1 (Computability.encodeUnaryNat_ne_nil k)
  | cons a as ih =>
    intro ts₂ h
    cases ts₂ with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil] at h
      exact absurd (List.append_eq_nil_iff.mp h).1 (Computability.encodeUnaryNat_ne_nil a)
    | cons b bs =>
      simp only [List.flatMap_cons] at h
      have hdec := congrArg Computability.decodeUnaryNat h
      rw [Computability.decodeUnaryNat_encodeUnaryNat_append,
        Computability.decodeUnaryNat_encodeUnaryNat_append] at hdec
      simp only [Option.some.injEq, Prod.mk.injEq] at hdec
      rcases hdec with ⟨hab, hrest⟩
      subst hab
      exact congrArg (a :: ·) (ih hrest)

private lemma weightsList_getD (I : WeightedFinGraph) {u v : ℕ}
    (hu : u < I.numVertices) (hv : v < I.numVertices) :
    (weightsList I).getD (u * I.numVertices + v) 0 = I.weight ⟨u, hu⟩ ⟨v, hv⟩ := by
  let f : Fin I.numVertices → List ℕ := fun a ↦ (List.finRange I.numVertices).map (I.weight a)
  have hlen : ∀ a, (f a).length = I.numVertices := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.numVertices)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * I.numVertices + v]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]
          nlinarith) =
        (f (L[k]'hk))[v]'(by rw [hlen]; exact hv) := by
    intro L
    induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact hv)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        have hsub : (k + 1) * I.numVertices + v - (f a).length = k * I.numVertices + v := by
          rw [hlen, Nat.add_one_mul]; omega
        simp only [hsub]
        exact ih k (Nat.lt_of_succ_lt_succ hk)
  have hidx : u * I.numVertices + v < (weightsList I).length := by
    rw [length_weightsList]; nlinarith
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
  have hres := haux (List.finRange I.numVertices) u (by simp [hu])
  simpa [weightsList, f] using hres

/-- The unary encoding `encodeUnaryWeightedFinGraph` is injective on `WeightedFinGraph`. -/
theorem encodeUnaryWeightedFinGraph_injective :
    Function.Injective encodeUnaryWeightedFinGraph := by
  intro I₁ I₂ h
  rw [encodeUnaryWeightedFinGraph_eq_flatMap, encodeUnaryWeightedFinGraph_eq_flatMap] at h
  have hw := flatMap_encodeUnaryNat_injective h
  have hlen : I₁.numVertices * I₁.numVertices = I₂.numVertices * I₂.numVertices := by
    simpa [length_weightsList] using congrArg List.length hw
  have hn : I₁.numVertices = I₂.numVertices := by nlinarith
  rcases I₁ with ⟨n₁, G₁, w₁, hs₁, hp₁⟩
  rcases I₂ with ⟨n₂, G₂, w₂, hs₂, hp₂⟩
  dsimp at hn
  subst hn
  have hw_eq : w₁ = w₂ := by
    funext u v
    have hg := congrArg (fun L : List ℕ ↦ L.getD (u.1 * n₁ + v.1) 0) hw
    rw [weightsList_getD ⟨n₁, G₁, w₁, hs₁, hp₁⟩ u.2 v.2,
      weightsList_getD ⟨n₁, G₂, w₂, hs₂, hp₂⟩ u.2 v.2] at hg
    exact hg
  have hG_eq : G₁ = G₂ := by
    ext u v
    rw [← hp₁ u v, ← hp₂ u v, hw_eq]
  subst hw_eq
  subst hG_eq
  rfl

namespace PolyTimeHelpers

open Computability

private theorem of_encode_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma filterMap_false_encodeUnaryNat (k : ℕ) :
    (encodeUnaryNat k).filterMap (fun b ↦ if b then none else some ()) = [()] := by
  rw [encodeUnaryNat_def, List.filterMap_append]
  have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  simp [hrep]

private lemma filterMap_false_flatMap_encodeUnaryNat (ts : List ℕ) :
    (ts.flatMap encodeUnaryNat).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit ts.length := by
  induction ts with
  | nil => simp [unaryUnit_zero]
  | cons k ts ih =>
    rw [List.flatMap_cons, List.filterMap_append, filterMap_false_encodeUnaryNat, ih,
      List.length_cons, unaryUnit_succ, List.singleton_append]

private def falseBefore (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter (fun q ↦ !(L.getD q false))).length

private def nthUnaryToken (L : List Bool) (r : ℕ) : ℕ :=
  ((List.range L.length).filter (fun p ↦ L.getD p false && decide (falseBefore L p = r))).length

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma getD_encodeUnaryNat_append_lt (k : ℕ) (rest : List Bool) {q : ℕ} (hq : q < k) :
    (encodeUnaryNat k ++ rest).getD q false = true := by
  rw [encodeUnaryNat_def, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [hq]), List.getElem?_replicate]
  simp [hq]

private lemma getD_encodeUnaryNat_append_eq (k : ℕ) (rest : List Bool) :
    (encodeUnaryNat k ++ rest).getD k false = false := by
  rw [encodeUnaryNat_def, List.append_assoc, List.singleton_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

private lemma getD_encodeUnaryNat_append_add (k : ℕ) (rest : List Bool) (q : ℕ) :
    (encodeUnaryNat k ++ rest).getD (k + 1 + q) false = rest.getD q false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp [show k + 1 + q - (k + 1) = q by omega]

private lemma falseBefore_encodeUnaryNat_append_le (k : ℕ) (rest : List Bool) {p : ℕ}
    (hp : p ≤ k) : falseBefore (encodeUnaryNat k ++ rest) p = 0 := by
  rw [falseBefore, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  have hqk : q < k := (List.mem_range.mp hq).trans_le hp
  rw [getD_encodeUnaryNat_append_lt k rest hqk]
  simp

private lemma falseBefore_encodeUnaryNat_append_add (k : ℕ) (rest : List Bool) (q : ℕ) :
    falseBefore (encodeUnaryNat k ++ rest) (k + 1 + q) = falseBefore rest q + 1 := by
  rw [falseBefore, list_range_add (k + 1) q, List.range_succ, List.filter_append,
    List.filter_append, List.length_append, List.length_append]
  have h1 : ((List.range k).filter fun i ↦ !((encodeUnaryNat k ++ rest).getD i false)).length =
      0 := falseBefore_encodeUnaryNat_append_le k rest le_rfl
  have h2 : ([k].filter fun i ↦ !((encodeUnaryNat k ++ rest).getD i false)).length = 1 := by
    rw [List.filter_cons, getD_encodeUnaryNat_append_eq]
    simp
  have h3 : (((List.range q).map (k + 1 + ·)).filter
      fun i ↦ !((encodeUnaryNat k ++ rest).getD i false)).length = falseBefore rest q := by
    rw [List.filter_map, List.length_map, falseBefore]
    congr 1
    refine List.filter_congr fun i _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [getD_encodeUnaryNat_append_add]
  omega

private lemma nthUnaryToken_encodeUnaryNat_append (k : ℕ) (rest : List Bool) (r : ℕ) :
    nthUnaryToken (encodeUnaryNat k ++ rest) r =
      match r with | 0 => k | r' + 1 => nthUnaryToken rest r' := by
  rw [nthUnaryToken, List.length_append, length_encodeUnaryNat, list_range_add (k + 1),
    List.range_succ, List.filter_append, List.filter_append, List.length_append,
    List.length_append]
  have hmid : ([k].filter fun p ↦ (encodeUnaryNat k ++ rest).getD p false &&
      decide (falseBefore (encodeUnaryNat k ++ rest) p = r)).length = 0 := by
    rw [List.filter_cons, getD_encodeUnaryNat_append_eq]
    simp
  cases r with
  | zero =>
    have hpre : ((List.range k).filter fun p ↦ (encodeUnaryNat k ++ rest).getD p false &&
        decide (falseBefore (encodeUnaryNat k ++ rest) p = 0)).length = k := by
      rw [List.filter_eq_self.mpr fun p hp ↦ ?_, List.length_range]
      have hpk : p < k := List.mem_range.mp hp
      rw [getD_encodeUnaryNat_append_lt k rest hpk,
        falseBefore_encodeUnaryNat_append_le k rest hpk.le]
      rfl
    have hpost : (((List.range rest.length).map (k + 1 + ·)).filter fun p ↦
        (encodeUnaryNat k ++ rest).getD p false &&
          decide (falseBefore (encodeUnaryNat k ++ rest) p = 0)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
      simp [falseBefore_encodeUnaryNat_append_add]
    dsimp only; omega
  | succ r' =>
    have hpre : ((List.range k).filter fun p ↦ (encodeUnaryNat k ++ rest).getD p false &&
        decide (falseBefore (encodeUnaryNat k ++ rest) p = r' + 1)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      have hpk : p < k := List.mem_range.mp hp
      simp [falseBefore_encodeUnaryNat_append_le k rest hpk.le]
    have hpost : (((List.range rest.length).map (k + 1 + ·)).filter fun p ↦
        (encodeUnaryNat k ++ rest).getD p false &&
          decide (falseBefore (encodeUnaryNat k ++ rest) p = r' + 1)).length =
        nthUnaryToken rest r' := by
      rw [List.filter_map, List.length_map, nthUnaryToken]
      congr 1
      refine List.filter_congr fun q _ ↦ ?_
      dsimp only [Function.comp_def]
      rw [getD_encodeUnaryNat_append_add, falseBefore_encodeUnaryNat_append_add]
      simp
    dsimp only; omega

private lemma nthUnaryToken_flatMap_encodeUnaryNat (ts : List ℕ) (r : ℕ) :
    nthUnaryToken (ts.flatMap encodeUnaryNat) r = ts.getD r 0 := by
  induction ts generalizing r with
  | nil => simp [nthUnaryToken]
  | cons k ts ih =>
    rw [List.flatMap_cons, nthUnaryToken_encodeUnaryNat_append]
    cases r with
    | zero => rfl
    | succ r' => exact ih r'

private lemma computableInPolyTime_falseBefore :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ falseBefore p.1 p.2) :=
  psnd.count_lt (pgetD (pfst.comp pfst) psnd).not

private lemma computableInPolyTime_nthUnaryToken :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ nthUnaryToken p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hbound : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hL : ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hr : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hfb : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ falseBefore q.1.1 q.2) :=
    (hL.prodMk psnd).comp computableInPolyTime_falseBefore
  exact hbound.count_lt ((pgetD hL psnd).and (peq hfb hr))

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]
  exact List.map_congr_left fun i _ ↦ h i

end PolyTimeHelpers

/-- Computing the vertex count `WeightedFinGraph.numVertices` from `encodeUnaryWeightedFinGraph`
is computable in polynomial time. -/
theorem computableInPolyTime_numVertices_weightedFinGraph :
    Computability.ComputableInPolyTime encodeUnaryWeightedFinGraph Computability.unaryUnit
      WeightedFinGraph.numVertices := by
  have hsq : Computability.ComputableInPolyTime encodeUnaryWeightedFinGraph Computability.unaryUnit
      (fun I ↦ I.numVertices * I.numVertices) :=
    (Computability.computableInPolyTime_filterMap
        (fun b : Bool ↦ if b then none else some ())).reencode fun I ↦ by
      rw [encodeUnaryWeightedFinGraph_eq_flatMap,
        PolyTimeHelpers.filterMap_false_flatMap_encodeUnaryNat, length_weightsList]
  exact (hsq.comp Computability.computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    exact Nat.sqrt_eq I.numVertices

/-- Computing `WeightedFinGraph.totalWeight` from `encodeUnaryWeightedFinGraph` is computable in
polynomial time. -/
theorem computableInPolyTime_totalWeight_weightedFinGraph :
    Computability.ComputableInPolyTime encodeUnaryWeightedFinGraph Computability.unaryUnit
      WeightedFinGraph.totalWeight := by
  have hlen := Computability.computableInPolyTime_length encodeUnaryWeightedFinGraph
  have hnn := PolyTimeHelpers.pmul computableInPolyTime_numVertices_weightedFinGraph
    computableInPolyTime_numVertices_weightedFinGraph
  exact (PolyTimeHelpers.pdiv (PolyTimeHelpers.psub hlen hnn)
    (PolyTimeHelpers.pconst 2)).of_eq fun I ↦ by
      rw [length_encodeUnaryWeightedFinGraph]
      omega

/-- Indexed edge-weight lookup `(I, (u, v)) ↦ I.weight u v` (returning `0` when `u` or `v` is out
of bounds) is computable in polynomial time under `encodeUnaryWeightedFinGraph`. -/
theorem computableInPolyTime_weight_weightedFinGraph :
    Computability.ComputableInPolyTime
      (Computability.encodeProdList encodeUnaryWeightedFinGraph
        (Computability.encodeProdList Computability.unaryUnit Computability.unaryUnit))
      Computability.unaryUnit
      (fun q ↦ if hu : q.2.1 < q.1.numVertices then
        if hv : q.2.2 < q.1.numVertices then q.1.weight ⟨q.2.1, hu⟩ ⟨q.2.2, hv⟩ else 0 else 0) := by
  let enc := Computability.encodeProdList encodeUnaryWeightedFinGraph
    (Computability.encodeProdList Computability.unaryUnit Computability.unaryUnit)
  have hI : Computability.ComputableInPolyTime enc encodeUnaryWeightedFinGraph
      (fun q : WeightedFinGraph × ℕ × ℕ ↦ q.1) :=
    PolyTimeHelpers.pfst
  have hu : Computability.ComputableInPolyTime enc Computability.unaryUnit
      (fun q : WeightedFinGraph × ℕ × ℕ ↦ q.2.1) :=
    PolyTimeHelpers.psnd.comp PolyTimeHelpers.pfst
  have hv : Computability.ComputableInPolyTime enc Computability.unaryUnit
      (fun q : WeightedFinGraph × ℕ × ℕ ↦ q.2.2) :=
    PolyTimeHelpers.psnd.comp PolyTimeHelpers.psnd
  have hn : Computability.ComputableInPolyTime enc Computability.unaryUnit
      (fun q : WeightedFinGraph × ℕ × ℕ ↦ q.1.numVertices) :=
    hI.comp computableInPolyTime_numVertices_weightedFinGraph
  have hcond := (PolyTimeHelpers.plt hu hn).and (PolyTimeHelpers.plt hv hn)
  have hidx := PolyTimeHelpers.padd (PolyTimeHelpers.pmul hu hn) hv
  have encId : Computability.ComputableInPolyTime encodeUnaryWeightedFinGraph
      (id : List Bool → List Bool) encodeUnaryWeightedFinGraph :=
    (Computability.computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have htok := ((hI.comp encId).prodMk hidx).comp
    PolyTimeHelpers.computableInPolyTime_nthUnaryToken
  refine (Computability.ComputableInPolyTime.ite hcond htok
    (PolyTimeHelpers.pconst 0)).of_eq fun ⟨I, u, v⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  by_cases huc : u < I.numVertices
  · by_cases hvc : v < I.numVertices
    · simp only [huc, hvc, decide_true, Bool.and_self, ↓reduceIte, ↓reduceDIte]
      rw [encodeUnaryWeightedFinGraph_eq_flatMap,
        PolyTimeHelpers.nthUnaryToken_flatMap_encodeUnaryNat, weightsList_getD I huc hvc]
    · simp [huc, hvc]
  · simp [huc]

/-- The unary encoding of `WeightedFinGraph.ofFinGraph I` translates each adjacency bit of
`encodeFinGraph I` to `[true, false]` (`1` in unary) or `[false]` (`0` in unary). -/
theorem encodeUnaryWeightedFinGraph_ofFinGraph (I : FinGraph) :
    encodeUnaryWeightedFinGraph (WeightedFinGraph.ofFinGraph I) =
      (encodeFinGraph I).flatMap fun b ↦ if b then [true, false] else [false] := by
  classical
  rw [encodeUnaryWeightedFinGraph_def, encodeFinGraph_def, List.flatMap_assoc]
  refine List.flatMap_congr fun u _ ↦ ?_
  rw [List.flatMap_map]
  refine List.flatMap_congr fun v _ ↦ ?_
  change Computability.encodeUnaryNat ((WeightedFinGraph.ofFinGraph I).weight u v) =
    if decide (I.2.Adj u v) then [true, false] else [false]
  dsimp [WeightedFinGraph.ofFinGraph]
  by_cases hadj : I.2.Adj u v <;> simp [hadj, Computability.encodeUnaryNat_def]

/-- The unit-weight embedding `WeightedFinGraph.ofFinGraph` is computable in polynomial time. -/
theorem computableInPolyTime_ofFinGraph :
    Computability.ComputableInPolyTime encodeFinGraph encodeUnaryWeightedFinGraph
      WeightedFinGraph.ofFinGraph := by
  have hbits : Computability.ComputableInPolyTime encodeFinGraph
      (id : List Bool → List Bool) encodeFinGraph :=
    (Computability.computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hlen := Computability.computableInPolyTime_length encodeFinGraph
  have hchunk := Computability.ComputableInPolyTime.ite
    (PolyTimeHelpers.pgetD (PolyTimeHelpers.pfst.comp hbits) PolyTimeHelpers.psnd)
    (PolyTimeHelpers.pconst (eb := (id : List Bool → List Bool)) [true, false])
    (PolyTimeHelpers.pconst (eb := (id : List Bool → List Bool)) [false])
  refine PolyTimeHelpers.of_encode_eq (hlen.build_flatMap_bool hchunk) fun I ↦ ?_
  rw [encodeUnaryWeightedFinGraph_ofFinGraph]
  have hL : encodeFinGraph I =
      (List.range (encodeFinGraph I).length).map fun k ↦ (encodeFinGraph I).getD k false :=
    List.ext_getElem (by simp) fun k hk _ ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  conv_lhs => rw [hL]
  rw [List.flatMap_map]
  rfl

/-- Forgetting weights via `WeightedFinGraph.toFinGraph` is computable in polynomial time. -/
theorem computableInPolyTime_toFinGraph :
    Computability.ComputableInPolyTime encodeUnaryWeightedFinGraph encodeFinGraph
      WeightedFinGraph.toFinGraph := by
  let enc1 := Computability.encodeProdList encodeUnaryWeightedFinGraph Computability.unaryUnit
  let enc2 := Computability.encodeProdList enc1 Computability.unaryUnit
  have hI2 : Computability.ComputableInPolyTime enc2 encodeUnaryWeightedFinGraph
      (fun q : (WeightedFinGraph × ℕ) × ℕ ↦ q.1.1) :=
    PolyTimeHelpers.pfst.comp PolyTimeHelpers.pfst
  have hu2 : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun q : (WeightedFinGraph × ℕ) × ℕ ↦ q.1.2) :=
    PolyTimeHelpers.pfst.comp PolyTimeHelpers.psnd
  have hv2 : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun q : (WeightedFinGraph × ℕ) × ℕ ↦ q.2) :=
    PolyTimeHelpers.psnd
  have hw := (hI2.prodMk (hu2.prodMk hv2)).comp computableInPolyTime_weight_weightedFinGraph
  have hentry := PolyTimeHelpers.plt (PolyTimeHelpers.pconst 0) hw
  have hrow := (PolyTimeHelpers.pfst.comp
    computableInPolyTime_numVertices_weightedFinGraph).build_bool_list hentry
  have hmat := computableInPolyTime_numVertices_weightedFinGraph.build_flatMap_bool hrow
  refine PolyTimeHelpers.of_encode_eq hmat fun I ↦ ?_
  rw [encodeFinGraph_def]
  let _ := Classical.decRel I.toFinGraph.2.Adj
  refine PolyTimeHelpers.flatMap_finRange_eq_range I.numVertices _ _ fun u ↦ ?_
  refine PolyTimeHelpers.map_finRange_eq_range I.numVertices _ _ fun v ↦ ?_
  dsimp only [Function.comp_apply]
  simp only [u.2, v.2, ↓reduceDIte, decide_eq_decide]
  exact (I.weight_pos_iff u v).symm

end EncodingAndPolyTime

/-! ### 3. Kuramoto Stability Decision Languages -/

section DecisionLanguages

/-- Decision language of finite simple graphs `I : SimpleGraph.FinGraph` admitting at least one
non-consensus linearly stable unweighted homogeneous Kuramoto equilibrium. -/
def unweightedKuramotoStableLang : Set FinGraph :=
  { I | ∃ θ : Fin I.1 → ℝ, IsLinearlyStableKuramoto I.2 θ ∧ ¬ IsKuramotoConsensus θ }

/-- Definitional unfolding of `PaperLib.SimpleGraph.unweightedKuramotoStableLang`. -/
lemma unweightedKuramotoStableLang_def :
    unweightedKuramotoStableLang =
      { I : FinGraph | ∃ θ : Fin I.1 → ℝ,
        IsLinearlyStableKuramoto I.2 θ ∧ ¬ IsKuramotoConsensus θ } := by
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.unweightedKuramotoStableLang`. -/
@[grind =]
theorem mem_unweightedKuramotoStableLang_iff {I : FinGraph} :
    I ∈ unweightedKuramotoStableLang ↔
      ∃ θ : Fin I.1 → ℝ, IsLinearlyStableKuramoto I.2 θ ∧ ¬ IsKuramotoConsensus θ := by
  rfl

/-- Decision language of positively integer-weighted finite graphs `I : WeightedFinGraph`
(encoded in unary) admitting at least one non-consensus linearly stable weighted homogeneous
Kuramoto equilibrium. -/
def unaryWeightedKuramotoStableLang : Set WeightedFinGraph :=
  { I | ∃ θ : Fin I.numVertices → ℝ,
    IsLinearlyStableWeightedKuramoto I.graph (fun u v ↦ (I.weight u v : ℝ)) θ ∧
      ¬ IsKuramotoConsensus θ }

/-- Definitional unfolding of `PaperLib.SimpleGraph.unaryWeightedKuramotoStableLang`. -/
lemma unaryWeightedKuramotoStableLang_def :
    unaryWeightedKuramotoStableLang =
      { I : WeightedFinGraph | ∃ θ : Fin I.numVertices → ℝ,
        IsLinearlyStableWeightedKuramoto I.graph (fun u v ↦ (I.weight u v : ℝ)) θ ∧
          ¬ IsKuramotoConsensus θ } := by
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.unaryWeightedKuramotoStableLang`. -/
@[grind =]
theorem mem_unaryWeightedKuramotoStableLang_iff {I : WeightedFinGraph} :
    I ∈ unaryWeightedKuramotoStableLang ↔
      ∃ θ : Fin I.numVertices → ℝ,
        IsLinearlyStableWeightedKuramoto I.graph (fun u v ↦ (I.weight u v : ℝ)) θ ∧
          ¬ IsKuramotoConsensus θ := by
  rfl

end DecisionLanguages

/-! ### 4. Unit-Weight Reduction and Non-Vacuity Witnesses -/

section ReductionAndWitnesses

/-- The unit-weight embedding `WeightedFinGraph.ofFinGraph` preserves and reflects membership in the
non-consensus linearly stable Kuramoto decision languages. -/
theorem ofFinGraph_mem_unaryWeightedKuramotoStableLang_iff (I : FinGraph) :
    WeightedFinGraph.ofFinGraph I ∈ unaryWeightedKuramotoStableLang ↔
      I ∈ unweightedKuramotoStableLang := by
  classical
  let J := WeightedFinGraph.ofFinGraph I
  let w : Fin I.1 → Fin I.1 → ℝ := fun u v ↦ (J.weight u v : ℝ)
  have hw_adj : ∀ u v : Fin I.1, I.2.Adj u v → w u v = 1 := fun u v hadj ↦ by
    have hw1 : J.weight u v = 1 := by
      dsimp [J, WeightedFinGraph.ofFinGraph]
      simp [hadj]
    simp [w, hw1]
  have hfield : ∀ θ : Fin I.1 → ℝ,
      weightedKuramotoField I.2 w θ = kuramotoField I.2 θ :=
    fun θ ↦ by
      ext v
      simp only [weightedKuramotoField_apply, kuramotoField_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs with hadj
      · rw [hw_adj v u hadj, one_mul]
      · rfl
  have hhess : ∀ θ : Fin I.1 → ℝ,
      weightedKuramotoHessian I.2 w θ = kuramotoHessian I.2 θ :=
    fun θ ↦ by
      ext u v
      by_cases huv : u = v
      · subst huv
        simp only [weightedKuramotoHessian_diag, kuramotoHessian_diag]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        split_ifs with hadj
        · rw [hw_adj u z hadj, one_mul]
        · rfl
      · by_cases hadj : I.2.Adj u v
        · rw [weightedKuramotoHessian_offDiag_of_adj (G := I.2) w θ hadj,
            kuramotoHessian_offDiag_of_adj (G := I.2) θ hadj, hw_adj u v hadj, neg_mul, one_mul]
        · rw [weightedKuramotoHessian_offDiag_of_not_adj (G := I.2) w θ huv hadj,
            kuramotoHessian_offDiag_of_not_adj (G := I.2) θ huv hadj]
  have hstab : ∀ θ : Fin I.1 → ℝ,
      IsLinearlyStableWeightedKuramoto J.graph w θ ↔ IsLinearlyStableKuramoto I.2 θ := by
    intro θ
    change IsLinearlyStableWeightedKuramoto I.2 w θ ↔ IsLinearlyStableKuramoto I.2 θ
    simp only [isLinearlyStableWeightedKuramoto_iff, isLinearlyStableKuramoto_iff,
      isWeightedKuramotoEquilibrium_iff, isKuramotoEquilibrium_iff,
      weightedKuramotoAlgebraicConnectivity_def, kuramotoAlgebraicConnectivity_def,
      hfield θ, hhess θ]
  exact exists_congr fun θ ↦ and_congr (hstab θ) Iff.rfl

/-- Polynomial-time many-one (Karp) reduction from the unweighted Kuramoto stability decision
language to the unary-weighted Kuramoto stability decision language via
`WeightedFinGraph.ofFinGraph`. -/
theorem polyTimeManyOneReducible_unweighted_to_unaryWeighted :
    Computability.PolyTimeManyOneReducible encodeFinGraph encodeUnaryWeightedFinGraph
      unweightedKuramotoStableLang unaryWeightedKuramotoStableLang :=
  Computability.polyTimeManyOneReducible_iff.mpr
    ⟨WeightedFinGraph.ofFinGraph, computableInPolyTime_ofFinGraph,
      fun I ↦ (ofFinGraph_mem_unaryWeightedKuramotoStableLang_iff I).symm⟩

/-- For any connected finite simple graph $G$ on a nontrivial vertex set, if
$\cos(\theta_u - \theta_v) > 0$ along every edge $\{u, v\} \in E(G)$, then
`PaperLib.SimpleGraph.kuramotoAlgebraicConnectivity G θ` is strictly positive. -/
theorem kuramotoAlgebraicConnectivity_pos_of_cos_pos {V : Type*} [Fintype V] [Nontrivial V]
    {G : _root_.SimpleGraph V} (hConn : G.Connected) {θ : V → ℝ}
    (hcos : ∀ u v : V, G.Adj u v → 0 < Real.cos (θ u - θ v)) :
    0 < kuramotoAlgebraicConnectivity G θ := by
  classical
  rw [kuramotoAlgebraicConnectivity_def,
    PaperLib.Matrix.zeroSumRayleighInf_pos_iff (isSymm_kuramotoHessian G θ)
      (kuramotoHessian_mulVec_one G θ)]
  intro x hx_ne hx_sum
  rw [dotProduct_kuramotoHessian_mulVec G θ x]
  have ha : 0 < G.algebraicConnectivity := G.algebraicConnectivity_pos_iff_connected.mpr hConn
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx_ne
  have hsq_pos : 0 < ∑ v : V, x v ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨v₀, Finset.mem_univ v₀, sq_pos_of_ne_zero hv₀⟩
  have hlap_pos : 0 < ∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0 := by
    have hle := G.algebraicConnectivity_mul_sum_sq_le hx_sum
    linarith [mul_pos ha hsq_pos]
  have hex : ∃ u₀ v₀ : V, G.Adj u₀ v₀ ∧ 0 < (x u₀ - x v₀) ^ 2 := by
    by_contra hno
    push Not at hno
    have hle0 : ∑ u : V, ∑ v : V, (if G.Adj u v then (x u - x v) ^ 2 else 0) ≤ 0 :=
      Finset.sum_nonpos fun u _ ↦ Finset.sum_nonpos fun v _ ↦ by
        split_ifs with hadj
        · have := hno u v hadj
          linarith [sq_nonneg (x u - x v)]
        · exact le_rfl
    linarith
  obtain ⟨u₀, v₀, hadj₀, hdiff₀⟩ := hex
  have hterm_nonneg : ∀ u v : V,
      0 ≤ if G.Adj u v then Real.cos (θ u - θ v) * (x u - x v) ^ 2 else 0 := fun u v ↦ by
    split_ifs with hadj
    · exact mul_nonneg (hcos u v hadj).le (sq_nonneg _)
    · exact le_rfl
  have hsum_pos :
      0 < ∑ u : V, ∑ v : V, if G.Adj u v then Real.cos (θ u - θ v) * (x u - x v) ^ 2 else 0 :=
    Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hterm_nonneg u v)
      ⟨u₀, Finset.mem_univ u₀, Finset.sum_pos' (fun v _ ↦ hterm_nonneg u₀ v)
        ⟨v₀, Finset.mem_univ v₀, by
          simp only [hadj₀, ↓reduceIte]
          exact mul_pos (hcos u₀ v₀ hadj₀) hdiff₀⟩⟩
  linarith

/-- Non-vacuity positive witness: the $5$-cycle `SimpleGraph.cycleGraph 5` belongs to
`unweightedKuramotoStableLang`, witnessed by the uniform $1$-twist phase configuration
$\theta_j = 2\pi j / 5$. -/
theorem fiveCycle_mem_unweightedKuramotoStableLang :
    (⟨5, cycleGraph 5⟩ : FinGraph) ∈ unweightedKuramotoStableLang := by
  classical
  let G : _root_.SimpleGraph (Fin 5) := cycleGraph 5
  let θ : Fin 5 → ℝ := fun j ↦ 2 * Real.pi * (j.val : ℝ) / 5
  have hadj_iff : ∀ u v : Fin 5, G.Adj u v ↔ u - v = 1 ∨ v - u = 1 := fun u v ↦ by
    simpa [G] using cycleGraph_adj (n := 3) (u := u) (v := v)
  have hadj_cases : ∀ v u : Fin 5, G.Adj v u ↔ u = v + 1 ∨ u = v - 1 := by
    intro v u
    rw [hadj_iff]
    fin_cases v <;> fin_cases u <;> decide
  have hstep : ∀ w : Fin 5,
      ∃ k : ℤ, θ (w + 1) - θ w = 2 * Real.pi / 5 + (k : ℝ) * (2 * Real.pi) := by
    intro w
    fin_cases w
    · exact ⟨0, by simp [θ]⟩
    · exact ⟨0, by simp [θ]; ring⟩
    · exact ⟨0, by simp [θ]; ring⟩
    · exact ⟨0, by simp [θ]; ring⟩
    · exact ⟨-1, by simp [θ]; ring⟩
  have hsin_step : ∀ w : Fin 5, Real.sin (θ (w + 1) - θ w) = Real.sin (2 * Real.pi / 5) := by
    intro w
    obtain ⟨k, hk⟩ := hstep w
    rw [hk, Real.sin_add_int_mul_two_pi]
  have hcos_step : ∀ w : Fin 5, Real.cos (θ (w + 1) - θ w) = Real.cos (2 * Real.pi / 5) := by
    intro w
    obtain ⟨k, hk⟩ := hstep w
    rw [hk, Real.cos_add_int_mul_two_pi]
  have hsum_nb : ∀ (v : Fin 5) (f : Fin 5 → ℝ),
      (∑ u : Fin 5, if G.Adj v u then f u else 0) = f (v + 1) + f (v - 1) := by
    intro v f
    have hne : v + 1 ≠ v - 1 := by fin_cases v <;> decide
    have hcongr : (∑ u : Fin 5, if G.Adj v u then f u else 0) =
        ∑ u : Fin 5, if u = v + 1 ∨ u = v - 1 then f u else 0 :=
      Finset.sum_congr rfl fun u _ ↦ by simp [hadj_cases v u]
    rw [hcongr, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun u : Fin 5 ↦ u = v + 1 ∨ u = v - 1) = {v + 1, v - 1} := by
      ext u; simp
    rw [hfilt, Finset.sum_pair hne]
  refine ⟨θ, ?_, ?_⟩
  · rw [isLinearlyStableKuramoto_iff, isKuramotoEquilibrium_iff]
    refine ⟨inferInstance, ?_, ?_⟩
    · intro v
      rw [kuramotoField_apply G, hsum_nb v (fun u ↦ Real.sin (θ u - θ v))]
      have hback : θ (v - 1) - θ v = -(θ ((v - 1) + 1) - θ (v - 1)) := by
        rw [sub_add_cancel]; ring
      rw [hback, Real.sin_neg, hsin_step v, hsin_step (v - 1), add_neg_cancel]
    · refine kuramotoAlgebraicConnectivity_pos_of_cos_pos (G := G)
        (connected_cycleGraph_add_one (n := 4)) fun u v hadj ↦ ?_
      have hcos25 : 0 < Real.cos (2 * Real.pi / 5) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hcos_eq : Real.cos (θ u - θ v) = Real.cos (2 * Real.pi / 5) := by
        rcases (hadj_cases v u).mp hadj.symm with rfl | rfl
        · exact hcos_step v
        · have hback : θ (v - 1) - θ v = -(θ ((v - 1) + 1) - θ (v - 1)) := by
            rw [sub_add_cancel]; ring
          rw [hback, Real.cos_neg, hcos_step (v - 1)]
      linarith
  · intro hcons
    have hcos1 := hcons.cos_sub_eq_one 1 0
    have hdiff : θ 1 - θ 0 = 2 * Real.pi / 5 := by simp [θ]
    rw [hdiff] at hcos1
    have hpos : 0 < 2 * Real.pi / 5 := by positivity
    have hlt : 2 * Real.pi / 5 < Real.pi / 2 := by linarith [Real.pi_pos]
    have hcos_lt : Real.cos (2 * Real.pi / 5) < 1 := by
      have h0 : Real.cos (2 * Real.pi / 5) < Real.cos 0 :=
        Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_nonneg)
          ⟨hpos.le, hlt.le.trans (by linarith [Real.pi_pos])⟩ hpos
      simpa using h0
    linarith

private lemma isKuramotoConsensus_of_isLinearlyStableKuramoto_top
    {V : Type*} [Fintype V] {θ : V → ℝ}
    (h : IsLinearlyStableKuramoto (⊤ : _root_.SimpleGraph V) θ) :
    IsKuramotoConsensus θ := by
  classical
  rw [isLinearlyStableKuramoto_iff, isKuramotoEquilibrium_iff] at h
  obtain ⟨hnt, heq, hpos⟩ := h
  by_contra hnot
  let z : V → ℂ := fun u ↦ Complex.exp ((θ u : ℂ) * Complex.I)
  let Z : ℂ := ∑ u : V, z u
  let c : V → ℝ := fun u ↦ (Z * star (z u)).re
  have hz_mul_star : ∀ u v : V,
      z u * star (z v) = Complex.exp (((θ u - θ v : ℝ) : ℂ) * Complex.I) := fun u v ↦ by
    have hstar : star (z v) = Complex.exp ((-(θ v : ℝ) : ℂ) * Complex.I) := by
      simp [z, ← Complex.exp_conj, Complex.conj_ofReal]
    rw [hstar, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hz_re : ∀ u v : V, (z u * star (z v)).re = Real.cos (θ u - θ v) := fun u v ↦ by
    rw [hz_mul_star u v, Complex.exp_ofReal_mul_I_re]
  have hz_im : ∀ u v : V, (z u * star (z v)).im = Real.sin (θ u - θ v) := fun u v ↦ by
    rw [hz_mul_star u v, Complex.exp_ofReal_mul_I_im]
  have hz_self : ∀ u : V, z u * star (z u) = 1 := fun u ↦ by
    rw [hz_mul_star u u]; simp
  have hZ_im : ∀ v : V, (Z * star (z v)).im = 0 := fun v ↦ by
    simp only [Z, Finset.sum_mul, Complex.im_sum]
    have hsin : (∑ u : V, (z u * star (z v)).im) = ∑ u : V, Real.sin (θ u - θ v) :=
      Finset.sum_congr rfl fun u _ ↦ hz_im u v
    rw [hsin]
    have hfield := heq v
    rw [kuramotoField_apply] at hfield
    have hsum : (∑ u : V, Real.sin (θ u - θ v)) =
        ∑ u : V, if (⊤ : _root_.SimpleGraph V).Adj v u then Real.sin (θ u - θ v) else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases huv : v = u
      · subst huv; simp [Real.sin_zero]
      · simp [top_adj, huv]
    rw [hsum, hfield]
  have hZ_eq : ∀ v : V, Z * star (z v) = (c v : ℂ) := fun v ↦ by
    apply Complex.ext
    · rfl
    · simpa using hZ_im v
  have hc_sum_cos : ∀ u : V, c u = ∑ v : V, Real.cos (θ u - θ v) := fun u ↦ by
    simp only [c, Z, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hz_re v u, show θ v - θ u = -(θ u - θ v) by ring, Real.cos_neg]
  have hquad : ∀ x : V → ℝ,
      x ⬝ᵥ (kuramotoHessian (⊤ : _root_.SimpleGraph V) θ *ᵥ x) =
        (∑ u : V, c u * x u ^ 2) - Complex.normSq (∑ u : V, (x u : ℂ) * z u) := fun x ↦ by
    rw [dotProduct_kuramotoHessian_mulVec]
    have hdrop : (∑ u : V, ∑ v : V,
        if (⊤ : _root_.SimpleGraph V).Adj u v then Real.cos (θ u - θ v) * (x u - x v) ^ 2 else 0) =
        ∑ u : V, ∑ v : V, Real.cos (θ u - θ v) * (x u - x v) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases huv : u = v
      · subst huv; simp
      · simp [top_adj, huv]
    rw [hdrop]
    have hdiag1 : (∑ u : V, ∑ v : V, Real.cos (θ u - θ v) * x u ^ 2) =
        ∑ u : V, c u * x u ^ 2 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_mul, hc_sum_cos u]
    have hdiag2 : (∑ u : V, ∑ v : V, Real.cos (θ u - θ v) * x v ^ 2) =
        ∑ v : V, c v * x v ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_mul, hc_sum_cos v]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [show θ u - θ v = -(θ v - θ u) by ring, Real.cos_neg]
    have hcross : (∑ u : V, ∑ v : V, Real.cos (θ u - θ v) * (x u * x v)) =
        Complex.normSq (∑ u : V, (x u : ℂ) * z u) := by
      let W : ℂ := ∑ u : V, (x u : ℂ) * z u
      have hre : Complex.normSq W = (W * star W).re := by
        rw [Complex.star_def, Complex.mul_conj W, Complex.ofReal_re]
      have hW : W * star W =
          ∑ u : V, ∑ v : V, ((x u : ℂ) * z u) * ((x v : ℂ) * star (z v)) := by
        dsimp [W]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [map_mul, Complex.conj_ofReal, ← Complex.star_def]
      rw [hre, hW, Complex.re_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hterm : ((x u : ℂ) * z u) * ((x v : ℂ) * star (z v)) =
          ((x u * x v : ℝ) : ℂ) * (z u * star (z v)) := by push_cast; ring
      rw [hterm, Complex.re_ofReal_mul, hz_re u v]
      ring
    have hexp : (∑ u : V, ∑ v : V, Real.cos (θ u - θ v) * (x u - x v) ^ 2) =
        (∑ u : V, ∑ v : V, Real.cos (θ u - θ v) * x u ^ 2) +
        (∑ u : V, ∑ v : V, Real.cos (θ u - θ v) * x v ^ 2) -
        2 * (∑ u : V, ∑ v : V, Real.cos (θ u - θ v) * (x u * x v)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    rw [hexp, hdiag1, hdiag2, hcross]
    ring
  have hpos_iff := PaperLib.Matrix.zeroSumRayleighInf_pos_iff
    (isSymm_kuramotoHessian (⊤ : _root_.SimpleGraph V) θ)
    (kuramotoHessian_mulVec_one (⊤ : _root_.SimpleGraph V) θ)
  rw [← kuramotoAlgebraicConnectivity_def] at hpos_iff
  have hall_pos := hpos_iff.mp hpos
  by_cases hZ0 : Z = 0
  · obtain ⟨u₀, v₀, huv⟩ := exists_pair_ne V
    let x : V → ℝ := fun u ↦ (if u = u₀ then 1 else 0) - (if u = v₀ then 1 else 0)
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      have hx0 := congr_fun h0 u₀
      simp [x, huv] at hx0
    have hx_sum : ∑ u : V, x u = 0 := by simp [x, Finset.sum_sub_distrib]
    have hlt := hall_pos x hx_ne hx_sum
    have hle : x ⬝ᵥ (kuramotoHessian (⊤ : _root_.SimpleGraph V) θ *ᵥ x) ≤ 0 := by
      rw [hquad x]
      have hc0 : ∀ u : V, c u = 0 := fun u ↦ by simp [c, hZ0]
      simp only [hc0, zero_mul, Finset.sum_const_zero, zero_sub, neg_nonpos]
      exact Complex.normSq_nonneg _
    linarith
  · have hc_sq : ∀ u : V, c u ^ 2 = Complex.normSq Z := fun u ↦ by
      have h1 : Complex.normSq (Z * star (z u)) = Complex.normSq (c u : ℂ) :=
        congrArg Complex.normSq (hZ_eq u)
      have hz1 : Complex.normSq (star (z u)) = 1 := by
        have hnz : Complex.normSq (z u) = 1 := by
          have hmul : (Complex.normSq (z u) : ℂ) = 1 := by
            rw [Complex.mul_conj (z u) |>.symm, ← Complex.star_def, hz_self u]
          exact_mod_cast hmul
        simpa [Complex.normSq_conj] using hnz
      rw [Complex.normSq_mul, hz1, mul_one, Complex.normSq_ofReal] at h1
      linarith
    have hc_cases : ∀ u : V, c u = ‖Z‖ ∨ c u = -‖Z‖ := fun u ↦ by
      have hsq : c u ^ 2 = ‖Z‖ ^ 2 := by rw [hc_sq u, Complex.normSq_eq_norm_sq]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    have hcz : ∀ u : V, (c u : ℂ) * z u = Z := fun u ↦ by
      rw [← hZ_eq u, mul_assoc, show star (z u) * z u = 1 by rw [mul_comm]; exact hz_self u,
        mul_one]
    have hex_neg : ∃ v₀ : V, c v₀ = -‖Z‖ := by
      by_contra hno
      push Not at hno
      have hall_norm : ∀ u : V, c u = ‖Z‖ := fun u ↦ (hc_cases u).resolve_right (hno u)
      have hnorm_pos : (0 : ℝ) < ‖Z‖ := norm_pos_iff.mpr hZ0
      have hzeq : ∀ u v : V, z u = z v := fun u v ↦ by
        have hu := hcz u
        have hv := hcz v
        rw [hall_norm u] at hu
        rw [hall_norm v] at hv
        have hnz : ((‖Z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
        exact mul_left_cancel₀ hnz (hu.trans hv.symm)
      apply hnot
      rw [isKuramotoConsensus_iff_cos_eq_one]
      intro u v
      rw [← hz_re u v, hzeq u v, hz_self v, Complex.one_re]
    obtain ⟨v₀, hv₀⟩ := hex_neg
    have hsum_c : ∑ u : V, c u = Complex.normSq Z := by
      have hZZ : ∑ u : V, Z * star (z u) = Z * star Z := by
        rw [← Finset.mul_sum]
        congr 1
        simp [Z, star_sum]
      have hre := congrArg Complex.re hZZ
      rw [Complex.re_sum, Complex.star_def, Complex.mul_conj Z, Complex.ofReal_re] at hre
      exact hre
    have hex_pos : ∃ u₀ : V, c u₀ = ‖Z‖ := by
      by_contra hno
      push Not at hno
      have hall_neg : ∀ u : V, c u = -‖Z‖ := fun u ↦ (hc_cases u).resolve_left (hno u)
      have hsum_le : ∑ u : V, c u ≤ 0 :=
        Finset.sum_nonpos fun u _ ↦ by rw [hall_neg u]; linarith [norm_nonneg Z]
      have hZ_pos : 0 < Complex.normSq Z := Complex.normSq_pos.mpr hZ0
      linarith
    obtain ⟨u₀, hu₀⟩ := hex_pos
    have huv : u₀ ≠ v₀ := fun h ↦ by
      subst h
      have h0 : ‖Z‖ = 0 := by linarith
      exact hZ0 (norm_eq_zero.mp h0)
    let x : V → ℝ := fun u ↦ (if u = u₀ then 1 else 0) - (if u = v₀ then 1 else 0)
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      have hx0 := congr_fun h0 u₀
      simp [x, huv] at hx0
    have hx_sum : ∑ u : V, x u = 0 := by simp [x, Finset.sum_sub_distrib]
    have hlt := hall_pos x hx_ne hx_sum
    have hdiag_zero : ∑ u : V, c u * x u ^ 2 = 0 := by
      have hpt : ∀ u : V, c u * x u ^ 2 =
          (if u = u₀ then c u₀ else 0) + (if u = v₀ then c v₀ else 0) := fun u ↦ by
        by_cases hu : u = u₀
        · subst hu; simp [x, huv]
        · by_cases hv : u = v₀
          · subst hv; simp [x, hu]
          · simp [x, hu, hv]
      simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hu₀, hv₀, add_neg_cancel]
    have hle : x ⬝ᵥ (kuramotoHessian (⊤ : _root_.SimpleGraph V) θ *ᵥ x) ≤ 0 := by
      rw [hquad x, hdiag_zero, zero_sub, neg_nonpos]
      exact Complex.normSq_nonneg _
    linarith

/-- Non-vacuity negative witness: the complete graph $K_3$ does not belong to
`unweightedKuramotoStableLang`. -/
theorem threeComplete_not_mem_unweightedKuramotoStableLang :
    (⟨3, ⊤⟩ : FinGraph) ∉ unweightedKuramotoStableLang := by
  rintro ⟨θ, hstab, hnot⟩
  exact hnot (isKuramotoConsensus_of_isLinearlyStableKuramoto_top hstab)

/-- Corollary of `fiveCycle_mem_unweightedKuramotoStableLang` in
`unaryWeightedKuramotoStableLang` via `WeightedFinGraph.ofFinGraph`. -/
theorem ofFinGraph_fiveCycle_mem_unaryWeightedKuramotoStableLang :
    WeightedFinGraph.ofFinGraph ⟨5, cycleGraph 5⟩ ∈ unaryWeightedKuramotoStableLang :=
  (ofFinGraph_mem_unaryWeightedKuramotoStableLang_iff _).mpr
    fiveCycle_mem_unweightedKuramotoStableLang

/-- Corollary of `threeComplete_not_mem_unweightedKuramotoStableLang` in
`unaryWeightedKuramotoStableLang` via `WeightedFinGraph.ofFinGraph`. -/
theorem ofFinGraph_threeComplete_not_mem_unaryWeightedKuramotoStableLang :
    WeightedFinGraph.ofFinGraph ⟨3, ⊤⟩ ∉ unaryWeightedKuramotoStableLang := by
  rw [ofFinGraph_mem_unaryWeightedKuramotoStableLang_iff]
  exact threeComplete_not_mem_unweightedKuramotoStableLang

end ReductionAndWitnesses

end PaperLib.SimpleGraph
