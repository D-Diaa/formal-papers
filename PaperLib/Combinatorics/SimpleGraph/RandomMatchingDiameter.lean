module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal

/-!
# Logarithmic Diameter of Random Partial Matchings and Linear Image-Pairs Graphs

This module develops reusable graph-theoretic and probabilistic bounds for partial matchings,
image-pairs collision graphs, and the diameter of unions of independent random partial matchings,
proved under standard Lean axioms.

Given a finite vertex set `V` of cardinality `k ≥ 2` and `m` independent random partial matchings
`G₁, …, Gₘ` in which every distinct pair `{u, v}` appears as an edge with probability at least
`c / k` (`0 < c ≤ 1`), Paley–Zygmund concentration at each exploration step combined with an
inductive exponential moment bound shows that `O_c(log(k / δ))` matchings suffice for the union
graph `⨆ i, Gᵢ` to be connected with diameter `O_c(log k)` with probability at least `1 - δ`.
As a concrete instantiation, uniformly random `𝔽₂`-linear maps into `𝔽₂^ℓ` (`ℓ = ⌈log₂(2k)⌉`)
induce image-pairs partial matchings with pairwise edge probability strictly exceeding `1 / (8k)`.

## Main definitions

* `PaperLib.SimpleGraph.IsPartialMatching`: a simple graph in which every vertex has degree at
  most `1` (`∀ ⦃u v w⦄, G.Adj u v → G.Adj u w → v = w`).
* `PaperLib.SimpleGraph.imagePairsGraph`: the graph on a subset `S : Set α` in which distinct
  elements `u, v ∈ S` are adjacent iff some `f ∈ F` maps `u` and `v` to the same image with
  no third preimage in `S`.
* `PaperLib.SimpleGraph.finsetImagePairsGraph`: finite-set version of `imagePairsGraph` on
  `S : Finset α` and `F : Finset (α → β)`.
* `PaperLib.SimpleGraph.singleFuncImagePairsGraph`: image-pairs graph on `S : Finset α` induced
  by a single hash function `f : α → β`.

## Main results

* `PaperLib.SimpleGraph.isPartialMatching_singleFuncImagePairsGraph`: every single-function
  image-pairs graph is a partial matching.
* `PaperLib.SimpleGraph.paley_zygmund_fintype`: finite-support Paley–Zygmund lower tail bound.
* `PaperLib.SimpleGraph.prob_connected_diam_iSup_partialMatching_ge`: logarithmic diameter bound
  for the union of `O_c(log(k / δ))` independent random partial matchings.
* `PaperLib.SimpleGraph.prob_adj_linearImagePairsGraph_gt`: pairwise edge probability `> 1 / (8k)`
  for the image-pairs graph of a uniformly random `𝔽₂`-linear map into `(Fin ℓ → ZMod 2)` when
  `ℓ = Nat.clog 2 (2 * S.card)`.

## References

* B. Bollobás, *The diameter of random graphs*, Trans. Amer. Math. Soc. **267** (1981), 41–52.
* A. Frieze and M. Karoński, *Introduction to Random Graphs*, Cambridge University Press, 2015.
* R. E. A. C. Paley and A. Zygmund, *A note on analytic functions in the unit circle*, Proc.
  Cambridge Philos. Soc. **28** (1932), 266–272.
-/

public section

namespace PaperLib.SimpleGraph

open Finset
open scoped BigOperators ENNReal

section PartialMatching

variable {V : Type*}

/-- A simple graph `G` is a **partial matching** if every vertex has at most one neighbor. -/
def IsPartialMatching (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj u w → v = w

/-- Characterization of `IsPartialMatching` by neighbor uniqueness. -/
theorem isPartialMatching_iff (G : SimpleGraph V) :
    IsPartialMatching G ↔ ∀ u v w : V, G.Adj u v → G.Adj u w → v = w :=
  Iff.rfl

/-- The empty graph is a partial matching. -/
@[simp]
theorem isPartialMatching_bot : IsPartialMatching (⊥ : SimpleGraph V) :=
  fun _ _ _ h _ ↦ False.elim h

/-- Any subgraph of a partial matching is a partial matching. -/
theorem IsPartialMatching.mono {G H : SimpleGraph V} (hH : IsPartialMatching H) (hle : G ≤ H) :
    IsPartialMatching G :=
  fun _ _ _ huv huw ↦ hH (hle huv) (hle huw)

/-- In a partial matching on a `Fintype`, the set of vertices outside `B` having a neighbor in `B`
has cardinality equal to the number of ordered cut edges `(u, v) ∈ B ×ˢ Bᶜ` with `G.Adj u v`,
and has cardinality at most `B.card`. -/
theorem IsPartialMatching.card_cut_neighbors_eq_and_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsPartialMatching G) (B : Finset V) :
    ((univ \ B).filter (fun w ↦ ∃ u ∈ B, G.Adj u w)).card =
      ((B ×ˢ (univ \ B)).filter (fun p ↦ G.Adj p.1 p.2)).card ∧
    ((univ \ B).filter (fun w ↦ ∃ u ∈ B, G.Adj u w)).card ≤ B.card := by
  let N := (univ \ B).filter (fun w ↦ ∃ u ∈ B, G.Adj u w)
  let E := (B ×ˢ (univ \ B)).filter (fun p ↦ G.Adj p.1 p.2)
  have hbij : N.card = E.card := by
    symm
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_prod, hadj⟩
      rcases Finset.mem_product.mp hp_prod with ⟨hp1, hp2⟩
      exact Finset.mem_filter.mpr ⟨hp2, ⟨p.1, hp1, hadj⟩⟩
    · intro p₁ hp₁ p₂ hp₂ hsnd
      rcases Finset.mem_filter.mp hp₁ with ⟨_, hadj₁⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨_, hadj₂⟩
      rw [hsnd] at hadj₁
      exact Prod.ext (hG hadj₁.symm hadj₂.symm) hsnd
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hw_compl, ⟨u, huB, hadj⟩⟩
      exact ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huB, hw_compl⟩, hadj⟩, rfl⟩
  have hle : E.card ≤ B.card := by
    have hinj : ∀ p₁ ∈ E, ∀ p₂ ∈ E, p₁.1 = p₂.1 → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ hfst
      rcases Finset.mem_filter.mp hp₁ with ⟨_, hadj₁⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨_, hadj₂⟩
      rw [hfst] at hadj₁
      exact Prod.ext hfst (hG hadj₁ hadj₂)
    calc
      E.card = (E.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ B.card := Finset.card_le_card fun u hu ↦ by
        rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  exact ⟨hbij, hbij.trans_le hle⟩

end PartialMatching

section ImagePairsGraph

variable {α β : Type*}

/-- The **image-pairs graph** on `S : Set α` induced by a family `F : Set (α → β)` of functions:
two distinct elements `u, v ∈ S` are adjacent iff some `f ∈ F` collides on `u` and `v` and has
no third preimage in `S`. -/
def imagePairsGraph (S : Set α) (F : Set (α → β)) : SimpleGraph S where
  Adj u v := u ≠ v ∧ ∃ f ∈ F, f u.1 = f v.1 ∧ ∀ w : S, f w.1 = f u.1 → w = u ∨ w = v
  symm := ⟨fun u v ↦ by
    rintro ⟨hne, f, hfF, heq, huniq⟩
    refine ⟨hne.symm, f, hfF, heq.symm, fun w hw ↦ ?_⟩
    rcases huniq w (hw.trans heq.symm) with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

/-- Finite-set **image-pairs graph** on `S : Finset α` induced by `F : Finset (α → β)`:
distinct `u, v ∈ S` are adjacent iff there exists `f ∈ F` with `f u = f v` and exact fiber
cardinality `#(S.filter (fun s ↦ f s = f u)) = 2`. -/
@[expose] def finsetImagePairsGraph [DecidableEq β] (S : Finset α)
    (F : Finset (α → β)) : SimpleGraph S where
  Adj u v := u ≠ v ∧ ∃ f ∈ F, f u.1 = f v.1 ∧ (S.filter (fun s ↦ f s = f u.1)).card = 2
  symm := ⟨fun u v ↦ by
    rintro ⟨hne, f, hfF, heq, hcard⟩
    refine ⟨hne.symm, f, hfF, heq.symm, ?_⟩
    simpa only [heq] using hcard⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

/-- Single-function **image-pairs graph** on `S : Finset α` for `f : α → β`. -/
@[expose] def singleFuncImagePairsGraph [DecidableEq β] (S : Finset α)
    (f : α → β) : SimpleGraph S where
  Adj u v := u ≠ v ∧ f u.1 = f v.1 ∧ (S.filter (fun s ↦ f s = f u.1)).card = 2
  symm := ⟨fun u v ↦ by
    rintro ⟨hne, heq, hcard⟩
    refine ⟨hne.symm, heq.symm, ?_⟩
    simpa only [heq] using hcard⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

/-- Adjacency characterization for `singleFuncImagePairsGraph` via exact fiber cardinality `2`. -/
theorem singleFuncImagePairsGraph_adj [DecidableEq β] {S : Finset α} {f : α → β} {u v : S} :
    (singleFuncImagePairsGraph S f).Adj u v ↔
      u ≠ v ∧ f u.1 = f v.1 ∧ (S.filter (fun s ↦ f s = f u.1)).card = 2 :=
  Iff.rfl

/-- Adjacency characterization for `singleFuncImagePairsGraph` via absence of third collisions. -/
theorem singleFuncImagePairsGraph_adj_iff_forall_ne [DecidableEq β]
    {S : Finset α} {f : α → β} {u v : S} :
    (singleFuncImagePairsGraph S f).Adj u v ↔
      u ≠ v ∧ f u.1 = f v.1 ∧ ∀ s ∈ S, s ≠ u.1 → s ≠ v.1 → f s ≠ f u.1 := by
  classical
  have hval_ne : u ≠ v ↔ u.1 ≠ v.1 := Subtype.coe_ne_coe.symm
  constructor
  · rintro ⟨hne, heq, hcard⟩
    refine ⟨hne, heq, fun s hs hsu hsv hfs ↦ ?_⟩
    have hsub : ({u.1, v.1, s} : Finset α) ⊆ S.filter (fun z ↦ f z = f u.1) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨u.2, rfl⟩
      · exact Finset.mem_filter.mpr ⟨v.2, heq.symm⟩
      · exact Finset.mem_filter.mpr ⟨hs, hfs⟩
    have h3 : ({u.1, v.1, s} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hsv.symm]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hval_ne.mp hne, Ne.symm hsu⟩
    have hle := Finset.card_le_card hsub
    omega
  · rintro ⟨hne, heq, hno⟩
    refine ⟨hne, heq, ?_⟩
    have hfilt : S.filter (fun z ↦ f z = f u.1) = {u.1, v.1} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzS, hfz⟩
        by_contra hnot
        push Not at hnot
        exact hno z hzS hnot.1 hnot.2 hfz
      · rintro (rfl | rfl)
        · exact ⟨u.2, rfl⟩
        · exact ⟨v.2, heq.symm⟩
    rw [hfilt, Finset.card_pair (hval_ne.mp hne)]

/-- Every single-function image-pairs graph is a partial matching. -/
theorem isPartialMatching_singleFuncImagePairsGraph [DecidableEq β]
    (S : Finset α) (f : α → β) :
    IsPartialMatching (singleFuncImagePairsGraph S f) := by
  intro u v w huv huw
  rw [singleFuncImagePairsGraph_adj_iff_forall_ne] at huv huw
  by_contra hvw
  have hvw_val : w.1 ≠ v.1 := fun h ↦ hvw (Subtype.ext h.symm)
  have hwu_val : w.1 ≠ u.1 := fun h ↦ huw.1 (Subtype.ext h.symm)
  exact huv.2.2 w.1 w.2 hwu_val hvw_val huw.2.1.symm

/-- For an indexed family of functions `f : ι → α → β`, `finsetImagePairsGraph S (univ.image f)`
equals the supremum `⨆ i, singleFuncImagePairsGraph S (f i)`. -/
theorem finsetImagePairsGraph_image_eq_iSup {ι : Type*} [Fintype ι]
    [DecidableEq β] [DecidableEq (α → β)]
    (S : Finset α) (f : ι → α → β) :
    finsetImagePairsGraph S (Finset.univ.image f) =
      ⨆ i : ι, singleFuncImagePairsGraph S (f i) := by
  ext u v
  simp only [finsetImagePairsGraph, SimpleGraph.iSup_adj, singleFuncImagePairsGraph,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, _, ⟨i, rfl⟩, heq, hcard⟩
    exact ⟨i, hne, heq, hcard⟩
  · rintro ⟨i, hne, heq, hcard⟩
    exact ⟨hne, f i, ⟨i, rfl⟩, heq, hcard⟩

end ImagePairsGraph

section PaleyZygmund

/-- **Paley–Zygmund inequality** for a nonnegative random variable `X` on a finite `PMF`:
for `0 ≤ θ ≤ 1` and `0 < ∑ ω, (μ ω).toReal * X ω ^ 2`,
`((μ.toOuterMeasure {ω | θ * E[X] ≤ X ω}).toReal) ≥ (1 - θ)² * E[X]² / E[X²]`. -/
theorem paley_zygmund_fintype {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (X : Ω → ℝ)
    (hX : ∀ ω, 0 ≤ X ω) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpos : 0 < ∑ ω, (μ ω).toReal * X ω ^ 2) :
    (1 - θ) ^ 2 * (∑ ω, (μ ω).toReal * X ω) ^ 2 / (∑ ω, (μ ω).toReal * X ω ^ 2) ≤
      (μ.toOuterMeasure {ω | θ * (∑ ω', (μ ω').toReal * X ω') ≤ X ω}).toReal := by
  classical
  set m1 := ∑ ω, (μ ω).toReal * X ω
  set m2 := ∑ ω, (μ ω).toReal * X ω ^ 2
  let A : Finset Ω := Finset.univ.filter (fun ω ↦ θ * m1 ≤ X ω)
  have hp_nonneg (ω : Ω) : 0 ≤ (μ ω).toReal := ENNReal.toReal_nonneg
  have hprob : (μ.toOuterMeasure {ω | θ * m1 ≤ X ω}).toReal = ∑ ω ∈ A, (μ ω).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp only [A, Finset.sum_filter, Set.mem_ofPred]
  rw [hprob]
  have hsplit : m1 = (∑ ω ∈ A, (μ ω).toReal * X ω) + ∑ ω ∈ Aᶜ, (μ ω).toReal * X ω :=
    (Finset.sum_add_sum_compl A (fun ω ↦ (μ ω).toReal * X ω)).symm
  have hm1_nn : 0 ≤ m1 := Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hp_nonneg ω) (hX ω)
  have hcompl_le : ∑ ω ∈ Aᶜ, (μ ω).toReal * X ω ≤ θ * m1 := by
    have hle1 : ∑ ω ∈ Aᶜ, (μ ω).toReal * X ω ≤ ∑ ω ∈ Aᶜ, (μ ω).toReal * (θ * m1) := by
      refine Finset.sum_le_sum fun ω hω ↦ ?_
      have hnotA : ω ∉ A := Finset.mem_compl.mp hω
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotA
      exact mul_le_mul_of_nonneg_left hnotA.le (hp_nonneg ω)
    have hsum_le_one : ∑ ω ∈ Aᶜ, (μ ω).toReal ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg hp_nonneg).trans_eq (Cslib.Probability.PMF.sum_toReal μ)
    calc
      ∑ ω ∈ Aᶜ, (μ ω).toReal * X ω ≤ (∑ ω ∈ Aᶜ, (μ ω).toReal) * (θ * m1) := by
        rwa [← Finset.sum_mul] at hle1
      _ ≤ 1 * (θ * m1) := mul_le_mul_of_nonneg_right hsum_le_one (mul_nonneg hθ0 hm1_nn)
      _ = θ * m1 := one_mul _
  have hA_lower : (1 - θ) * m1 ≤ ∑ ω ∈ A, (μ ω).toReal * X ω := by linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A
    (fun ω ↦ Real.sqrt (μ ω).toReal) (fun ω ↦ Real.sqrt (μ ω).toReal * X ω)
  have hcs_lhs : (∑ ω ∈ A, Real.sqrt (μ ω).toReal * (Real.sqrt (μ ω).toReal * X ω)) =
      ∑ ω ∈ A, (μ ω).toReal * X ω := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hp_nonneg ω)]
  have hcs_rhs1 : (∑ ω ∈ A, Real.sqrt (μ ω).toReal ^ 2) = ∑ ω ∈ A, (μ ω).toReal :=
    Finset.sum_congr rfl fun ω _ ↦ Real.sq_sqrt (hp_nonneg ω)
  have hcs_rhs2 : (∑ ω ∈ A, (Real.sqrt (μ ω).toReal * X ω) ^ 2) ≤ m2 := by
    calc
      (∑ ω ∈ A, (Real.sqrt (μ ω).toReal * X ω) ^ 2)
          = ∑ ω ∈ A, (μ ω).toReal * X ω ^ 2 := by
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            rw [mul_pow, Real.sq_sqrt (hp_nonneg ω)]
      _ ≤ ∑ ω : Ω, (μ ω).toReal * X ω ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun ω ↦ mul_nonneg (hp_nonneg ω) (sq_nonneg _)
  rw [hcs_lhs, hcs_rhs1] at hcs
  have hsq_le : ((1 - θ) * m1) ^ 2 ≤ (∑ ω ∈ A, (μ ω).toReal) * m2 := by
    have h1 : ((1 - θ) * m1) ^ 2 ≤ (∑ ω ∈ A, (μ ω).toReal * X ω) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hθ1) hm1_nn) hA_lower 2
    exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_left hcs_rhs2
      (Finset.sum_nonneg fun ω _ ↦ hp_nonneg ω)))
  rw [div_le_iff₀ hpos]
  linarith [show (1 - θ) ^ 2 * m1 ^ 2 = ((1 - θ) * m1) ^ 2 by ring]

/-- Consequence of Paley–Zygmund for a bounded nonnegative random variable `0 ≤ X ≤ B` (`0 < B`):
`Pr[X ≥ E[X] / 2] ≥ E[X] / (4 * B)`. -/
theorem prob_ge_half_expect_of_le {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (X : Ω → ℝ)
    (hX : ∀ ω, 0 ≤ X ω) {B : ℝ} (hB : 0 < B) (hXB : ∀ ω, X ω ≤ B) :
    (∑ ω, (μ ω).toReal * X ω) / (4 * B) ≤
      (μ.toOuterMeasure {ω | (1 / 2 : ℝ) * (∑ ω', (μ ω').toReal * X ω') ≤ X ω}).toReal := by
  set m1 := ∑ ω, (μ ω).toReal * X ω
  set m2 := ∑ ω, (μ ω).toReal * X ω ^ 2
  by_cases hm2 : m2 ≤ 0
  · have hm2_nn : 0 ≤ m2 := Finset.sum_nonneg fun ω _ ↦
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hm2_zero : m2 = 0 := le_antisymm hm2 hm2_nn
    have hterm_zero : ∀ ω, (μ ω).toReal * X ω = 0 := by
      intro ω
      have hsq0 : (μ ω).toReal * X ω ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun ω' _ ↦
          mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))).mp hm2_zero ω (Finset.mem_univ ω)
      rcases mul_eq_zero.mp hsq0 with hp0 | hx0
      · simp [hp0]
      · simp [sq_eq_zero_iff.mp hx0]
    have hm1_zero : m1 = 0 := Finset.sum_eq_zero fun ω _ ↦ hterm_zero ω
    rw [hm1_zero, zero_div]
    exact ENNReal.toReal_nonneg
  · push Not at hm2
    have hm2_le : m2 ≤ B * m1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      calc
        (μ ω).toReal * X ω ^ 2 = (μ ω).toReal * X ω * X ω := by ring
        _ ≤ (μ ω).toReal * X ω * B :=
            mul_le_mul_of_nonneg_left (hXB ω) (mul_nonneg ENNReal.toReal_nonneg (hX ω))
        _ = B * ((μ ω).toReal * X ω) := by ring
    have hm1_pos : 0 < m1 := by
      by_contra hm1_np
      push Not at hm1_np
      have : m2 ≤ 0 := hm2_le.trans (mul_nonpos_of_nonneg_of_nonpos hB.le hm1_np)
      linarith
    have hpz := paley_zygmund_fintype μ X hX (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hm2
    refine le_trans ?_ hpz
    rw [show (1 - (1 / 2 : ℝ)) ^ 2 = 1 / 4 by norm_num, div_le_div_iff₀ (by positivity) hm2]
    calc
      m1 * m2 ≤ m1 * (B * m1) := mul_le_mul_of_nonneg_left hm2_le hm1_pos.le
      _ = 1 / 4 * m1 ^ 2 * (4 * B) := by ring

end PaleyZygmund

section RandomPartialMatchings

open Cslib.Probability.PMF

private lemma pmf_toOuterMeasure_toReal_eq_sum {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    (P : Ω → Prop) [DecidablePred P] :
    (μ.toOuterMeasure {ω | P ω}).toReal =
      ∑ ω ∈ Finset.univ.filter P, (μ ω).toReal := by
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
  simp only [Set.mem_ofPred]

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion : (∑ x ∈ t a ∪ s.biUnion t, f x) ≤
          (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
        rw [← Finset.sum_union_inter]
        linarith [Finset.sum_nonneg fun x (_ : x ∈ t a ∩ s.biUnion t) ↦ hf x]
      linarith

/-- Single-step expansion probability for a random partial matching:
if `μ` is supported on partial matchings on `V` (`|V| = k ≥ 2`) with pairwise edge probability at
least `c / k` (`0 < c`), then for every nonempty subset `B ⊆ V` with `2 * B.card ≤ k`, the number
of vertices in `V \ B` adjacent to `B` is at least `(c / 4) * B.card` with probability at least
`c / 8`. -/
theorem prob_partialMatching_cut_expansion_ge {V : Type*} [Fintype V] [DecidableEq V]
    (μ : PMF (SimpleGraph V))
    (hmatch : ∀ G ∈ μ.support, IsPartialMatching G)
    {c : ℝ} (hc : 0 < c)
    (hedge : ∀ u v : V, u ≠ v →
      c / (Fintype.card V : ℝ) ≤ (μ.toOuterMeasure {G | G.Adj u v}).toReal)
    (B : Finset V) (hB_ne : B.Nonempty) (hB_half : 2 * B.card ≤ Fintype.card V) :
    c / 8 ≤ (μ.toOuterMeasure {G |
      let := Classical.decRel G.Adj
      c / 4 * (B.card : ℝ) ≤
        (((Finset.univ \ B).filter (fun w ↦ ∃ u ∈ B, G.Adj u w)).card : ℝ)}).toReal := by
  classical
  let k := Fintype.card V
  have hk_pos : (0 : ℝ) < k := by
    have : 0 < B.card := hB_ne.card_pos
    have : 0 < k := by omega
    exact Nat.cast_pos.mpr this
  let rawN (G : SimpleGraph V) : ℝ :=
    (((Finset.univ \ B).filter (fun w ↦ ∃ u ∈ B, G.Adj u w)).card : ℝ)
  let X (G : SimpleGraph V) : ℝ := min (rawN G) (B.card : ℝ)
  have hX_nn (G : SimpleGraph V) : 0 ≤ X G := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hX_le (G : SimpleGraph V) : X G ≤ (B.card : ℝ) := min_le_right _ _
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
  have hX_eq_on_supp {G : SimpleGraph V} (hG : G ∈ μ.support) : X G = rawN G := by
    refine min_eq_left ?_
    dsimp only [rawN]
    exact_mod_cast (hmatch G hG).card_cut_neighbors_eq_and_le B |>.2
  have hexp_ge : c / 2 * (B.card : ℝ) ≤ ∑ G, (μ G).toReal * X G := by
    have h1 : ∑ G, (μ G).toReal * X G =
        ∑ G, (μ G).toReal *
          (((B ×ˢ (Finset.univ \ B)).filter (fun p ↦ G.Adj p.1 p.2)).card : ℝ) := by
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      by_cases hG : G ∈ μ.support
      · rw [hX_eq_on_supp hG]
        congr 1
        dsimp only [rawN]
        exact_mod_cast (hmatch G hG).card_cut_neighbors_eq_and_le B |>.1
      · have h0 : μ G = 0 := (PMF.apply_eq_zero_iff μ G).mpr hG
        simp [h0]
    rw [h1]
    have hswap : (∑ G, (μ G).toReal *
        (((B ×ˢ (Finset.univ \ B)).filter (fun p ↦ G.Adj p.1 p.2)).card : ℝ)) =
        ∑ p ∈ B ×ˢ (Finset.univ \ B), (μ.toOuterMeasure {G | G.Adj p.1 p.2}).toReal := by
      calc
        _ = ∑ G, ∑ p ∈ B ×ˢ (Finset.univ \ B),
              (if G.Adj p.1 p.2 then (μ G).toReal else 0) := by
            refine Finset.sum_congr rfl fun G _ ↦ ?_
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            split_ifs <;> ring
        _ = ∑ p ∈ B ×ˢ (Finset.univ \ B), ∑ G,
              (if G.Adj p.1 p.2 then (μ G).toReal else 0) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [pmf_toOuterMeasure_toReal_eq_sum, Finset.sum_filter]
    rw [hswap]
    have hpair_ge : (B ×ˢ (Finset.univ \ B)).card • (c / (k : ℝ)) ≤
        ∑ p ∈ B ×ˢ (Finset.univ \ B), (μ.toOuterMeasure {G | G.Adj p.1 p.2}).toReal := by
      refine Finset.card_nsmul_le_sum _ _ _ fun p hp ↦ ?_
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have hne : p.1 ≠ p.2 := fun heq ↦ (Finset.mem_sdiff.mp hp2).2 (heq ▸ hp1)
      exact hedge p.1 p.2 hne
    rw [Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_mul] at hpair_ge
    have hcompl_card : (k : ℝ) / 2 ≤ ((k - B.card : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : B.card ≤ k)]
      have : 2 * (B.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hB_half
      linarith
    have hprod_ge : c / 2 * (B.card : ℝ) ≤ (B.card : ℝ) * ((k - B.card : ℕ) : ℝ) * (c / k) := by
      calc
        c / 2 * (B.card : ℝ) = (B.card : ℝ) * ((k : ℝ) / 2) * (c / (k : ℝ)) := by
          field_simp [hk_pos.ne']
        _ ≤ (B.card : ℝ) * ((k - B.card : ℕ) : ℝ) * (c / (k : ℝ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcompl_card hB_pos.le) (by positivity)
    exact hprod_ge.trans hpair_ge
  have hpz := prob_ge_half_expect_of_le μ X hX_nn hB_pos hX_le
  have hlower : c / 8 ≤ (∑ G, (μ G).toReal * X G) / (4 * (B.card : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine (hlower.trans hpz).trans ?_
  apply ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
  refine μ.toOuterMeasure.mono fun G hG ↦ ?_
  have hG' : (1 / 2 : ℝ) * (∑ G', (μ G').toReal * X G') ≤ X G := hG
  have h1 : c / 4 * (B.card : ℝ) ≤ (1 / 2 : ℝ) * (∑ G', (μ G').toReal * X G') := by linarith
  exact (h1.trans hG').trans (min_le_left _ _)

private noncomputable def selectiveExpansionBall {V : Type*} [Fintype V] [DecidableEq V]
    (c : ℝ) (u : V) : ∀ {m : ℕ}, (Fin m → SimpleGraph V) → Finset V × ℕ
  | 0, _ => ({u}, 0)
  | m + 1, Gs =>
      let prev := selectiveExpansionBall c u (Fin.init Gs)
      let B := prev.1
      let steps := prev.2
      let G := Gs (Fin.last m)
      let := Classical.decRel G.Adj
      let N := (Finset.univ \ B).filter (fun w ↦ ∃ v ∈ B, G.Adj v w)
      if 2 * B.card ≤ Fintype.card V ∧ c / 4 * (B.card : ℝ) ≤ (N.card : ℝ) then
        (B ∪ N, steps + 1)
      else
        (B, steps)

private lemma selectiveExpansionBall_invariant {V : Type*} [Fintype V] [DecidableEq V]
    {c : ℝ} (hc : 0 < c) (u : V) :
    ∀ {m : ℕ} (Gs : Fin m → SimpleGraph V),
      let res := selectiveExpansionBall c u Gs
      u ∈ res.1 ∧
      (1 + c / 4) ^ res.2 ≤ (res.1.card : ℝ) ∧
      res.2 ≤ Nat.floor (Real.log (Fintype.card V) / Real.log (1 + c / 4)) + 1 ∧
      (2 * res.1.card ≤ Fintype.card V →
        (res.2 : ℝ) ≤ Real.log (Fintype.card V) / Real.log (1 + c / 4)) ∧
      ∀ v ∈ res.1, ∃ p : (⨆ i : Fin m, Gs i).Walk u v, p.length ≤ res.2
  | 0, Gs => by
      dsimp only [selectiveExpansionBall]
      refine ⟨Finset.mem_singleton_self u, by simp, Nat.zero_le _, ?_, ?_⟩
      · intro _
        rw [Nat.cast_zero]
        have hk : (1 : ℝ) ≤ Fintype.card V := by
          have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
          exact_mod_cast this
        exact div_nonneg (Real.log_nonneg hk) (Real.log_nonneg (by linarith))
      · intro v hv
        rw [Finset.mem_singleton.mp hv]
        exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | m + 1, Gs => by
      classical
      obtain ⟨hu_prev, hpow_prev, hmax_prev, hstep_bound_prev, hwalk_prev⟩ :=
        selectiveExpansionBall_invariant hc u (Fin.init Gs)
      set prev := selectiveExpansionBall c u (Fin.init Gs)
      set B := prev.1
      set steps := prev.2
      set G := Gs (Fin.last m)
      set N :=
        let := Classical.decRel G.Adj
        (Finset.univ \ B).filter (fun w ↦ ∃ v ∈ B, G.Adj v w)
      have hmono_init (i : Fin m) : Fin.init Gs i ≤ ⨆ j : Fin (m + 1), Gs j :=
        le_iSup (fun j : Fin (m + 1) ↦ Gs j) (Fin.castSucc i)
      have hmono_last : G ≤ ⨆ j : Fin (m + 1), Gs j :=
        le_iSup (fun j : Fin (m + 1) ↦ Gs j) (Fin.last m)
      have hlift_walk {v : V} (hv : v ∈ B) :
          ∃ p : (⨆ j : Fin (m + 1), Gs j).Walk u v, p.length ≤ steps := by
        obtain ⟨p, hp⟩ := hwalk_prev v hv
        have hhom : (⨆ i : Fin m, Fin.init Gs i) ≤ ⨆ j : Fin (m + 1), Gs j :=
          iSup_le hmono_init
        exact ⟨p.map (SimpleGraph.Hom.ofLE hhom), by simpa using hp⟩
      dsimp only [selectiveExpansionBall]
      change let res := if 2 * B.card ≤ Fintype.card V ∧ c / 4 * (B.card : ℝ) ≤ (N.card : ℝ)
        then (B ∪ N, steps + 1) else (B, steps); _
      split_ifs with hcond
      · have hdisj : Disjoint B N :=
          Finset.disjoint_left.mpr fun x hxB hxN ↦
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxN).1).2 hxB
        have hpow_new : (1 + c / 4) ^ (steps + 1) ≤ ((B ∪ N).card : ℝ) := by
          rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add, pow_succ]
          calc
            (1 + c / 4) ^ steps * (1 + c / 4)
                ≤ (B.card : ℝ) * (1 + c / 4) :=
                  mul_le_mul_of_nonneg_right hpow_prev (by linarith)
            _ = (B.card : ℝ) + c / 4 * (B.card : ℝ) := by ring
            _ ≤ (B.card : ℝ) + (N.card : ℝ) := by linarith [hcond.2]
        have hsteps_floor : steps ≤
            Nat.floor (Real.log (Fintype.card V) / Real.log (1 + c / 4)) :=
          Nat.le_floor (hstep_bound_prev hcond.1)
        refine ⟨Finset.mem_union_left _ hu_prev, hpow_new, Nat.succ_le_succ hsteps_floor, ?_, ?_⟩
        · intro _
          have hcard_le : (1 + c / 4) ^ (steps + 1) ≤ (Fintype.card V : ℝ) :=
            hpow_new.trans (by exact_mod_cast Finset.card_le_univ (B ∪ N))
          have hlog := Real.log_le_log (by positivity) hcard_le
          rw [Real.log_pow] at hlog
          exact (le_div_iff₀ (Real.log_pos (by linarith))).mpr hlog
        · intro v hv
          rcases Finset.mem_union.mp hv with hvB | hvN
          · obtain ⟨p, hp⟩ := hlift_walk hvB
            exact ⟨p, hp.trans (Nat.le_succ _)⟩
          · obtain ⟨w, hwB, hadj⟩ := (Finset.mem_filter.mp hvN).2
            obtain ⟨p, hp⟩ := hlift_walk hwB
            exact ⟨p.concat (hmono_last hadj), by simpa using Nat.succ_le_succ hp⟩
      · exact ⟨hu_prev, hpow_prev, hmax_prev, hstep_bound_prev, fun v hv ↦ hlift_walk hv⟩

private noncomputable def goodRoundCount {V : Type*} [Fintype V] [DecidableEq V]
    (c : ℝ) (u : V) : ∀ {m : ℕ}, (Fin m → SimpleGraph V) → ℕ
  | 0, _ => 0
  | m + 1, Gs =>
      let prevCount := goodRoundCount c u (Fin.init Gs)
      let B := (selectiveExpansionBall c u (Fin.init Gs)).1
      let G := Gs (Fin.last m)
      let := Classical.decRel G.Adj
      let N := (Finset.univ \ B).filter (fun w ↦ ∃ v ∈ B, G.Adj v w)
      if 2 * B.card > Fintype.card V ∨ c / 4 * (B.card : ℝ) ≤ (N.card : ℝ) then
        prevCount + 1
      else
        prevCount

private lemma goodRoundCount_le_steps_of_small {V : Type*} [Fintype V] [DecidableEq V]
    (c : ℝ) (u : V) :
    ∀ {m : ℕ} (Gs : Fin m → SimpleGraph V),
      2 * (selectiveExpansionBall c u Gs).1.card ≤ Fintype.card V →
      goodRoundCount c u Gs ≤ (selectiveExpansionBall c u Gs).2
  | 0, _, _ => le_rfl
  | m + 1, Gs, hsmall => by
      classical
      set prev := selectiveExpansionBall c u (Fin.init Gs)
      set B := prev.1
      set G := Gs (Fin.last m)
      set N :=
        let := Classical.decRel G.Adj
        (Finset.univ \ B).filter (fun w ↦ ∃ v ∈ B, G.Adj v w)
      have hB_sub : B ⊆ (selectiveExpansionBall c u Gs).1 := by
        dsimp only [selectiveExpansionBall]
        split_ifs
        · exact Finset.subset_union_left
        · exact Subset.rfl
      have hB_small : 2 * B.card ≤ Fintype.card V :=
        le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hB_sub)) hsmall
      have ih := goodRoundCount_le_steps_of_small c u (Fin.init Gs) hB_small
      dsimp only [goodRoundCount, selectiveExpansionBall] at hsmall ⊢
      change (if 2 * B.card > Fintype.card V ∨ c / 4 * (B.card : ℝ) ≤ (N.card : ℝ) then
          goodRoundCount c u (Fin.init Gs) + 1 else goodRoundCount c u (Fin.init Gs)) ≤
        (if 2 * B.card ≤ Fintype.card V ∧ c / 4 * (B.card : ℝ) ≤ (N.card : ℝ) then
          (B ∪ N, prev.2 + 1) else (B, prev.2)).2
      by_cases hexp : c / 4 * (B.card : ℝ) ≤ (N.card : ℝ)
      · have h1 : 2 * B.card ≤ Fintype.card V ∧ c / 4 * (B.card : ℝ) ≤ (N.card : ℝ) :=
          ⟨hB_small, hexp⟩
        have h2 : 2 * B.card > Fintype.card V ∨ c / 4 * (B.card : ℝ) ≤ (N.card : ℝ) :=
          Or.inr hexp
        rw [ite_eq_left h2, ite_eq_left h1]
        exact Nat.succ_le_succ ih
      · have h1 : ¬(2 * B.card ≤ Fintype.card V ∧ c / 4 * (B.card : ℝ) ≤ (N.card : ℝ)) :=
          fun h ↦ hexp h.2
        have h2 : ¬(2 * B.card > Fintype.card V ∨ c / 4 * (B.card : ℝ) ≤ (N.card : ℝ)) := by
          push Not
          exact ⟨hB_small, not_le.mp hexp⟩
        rw [ite_eq_right h2, ite_eq_right h1]
        exact ih

private lemma pi_snoc_sum {α : Type*} [Fintype α] :
    ∀ {m : ℕ} (μ : Fin (m + 1) → PMF α) (f : (Fin (m + 1) → α) → ℝ),
      (∑ Gs : Fin (m + 1) → α, (Cslib.Probability.PMF.pi μ Gs).toReal * f Gs) =
      ∑ initGs : Fin m → α, (Cslib.Probability.PMF.pi (Fin.init μ) initGs).toReal *
        ∑ lastG : α, (μ (Fin.last m) lastG).toReal * f (Fin.snoc initGs lastG) := by
  intro m μ f
  let e : (Fin m → α) × α ≃ (Fin (m + 1) → α) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (m + 1) ↦ α)
  rw [← e.sum_comp (fun Gs ↦ (Cslib.Probability.PMF.pi μ Gs).toReal * f Gs),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun initGs _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun lastG _ ↦ ?_
  have he_apply : e (initGs, lastG) = Fin.snoc initGs lastG := rfl
  rw [he_apply]
  have hpi : Cslib.Probability.PMF.pi μ (Fin.snoc initGs lastG) =
      Cslib.Probability.PMF.pi (Fin.init μ) initGs * μ (Fin.last m) lastG := by
    rw [Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply,
      Fin.prod_univ_castSucc]
    simp [Fin.init, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hpi, ENNReal.toReal_mul, mul_assoc]

private lemma exp_neg_goodRoundCount_le {V : Type*} [Fintype V] [DecidableEq V]
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (u : V) :
    ∀ {m : ℕ} (μ : Fin m → PMF (SimpleGraph V)),
      (∀ i, ∀ G ∈ (μ i).support, IsPartialMatching G) →
      (∀ i, ∀ x y : V, x ≠ y →
        c / (Fintype.card V : ℝ) ≤ ((μ i).toOuterMeasure {G | G.Adj x y}).toReal) →
      (∑ Gs : Fin m → SimpleGraph V,
        (Cslib.Probability.PMF.pi μ Gs).toReal * Real.exp (-(goodRoundCount c u Gs : ℝ))) ≤
        Real.exp (-(c / 16) * (m : ℝ))
  | 0, μ, _, _ => by
      simp [goodRoundCount]
  | m + 1, μ, hmatch, hedge => by
      classical
      rw [pi_snoc_sum]
      have ih := exp_neg_goodRoundCount_le hc hc1 u (Fin.init μ)
        (fun i ↦ hmatch (Fin.castSucc i)) (fun i ↦ hedge (Fin.castSucc i))
      have hinner_le (initGs : Fin m → SimpleGraph V) :
          (∑ lastG : SimpleGraph V, (μ (Fin.last m) lastG).toReal *
            Real.exp (-(goodRoundCount c u (Fin.snoc initGs lastG) : ℝ))) ≤
            Real.exp (-(goodRoundCount c u initGs : ℝ)) * Real.exp (-(c / 16)) := by
        set B := (selectiveExpansionBall c u initGs).1
        have huB : u ∈ B := (selectiveExpansionBall_invariant hc u initGs).1
        let goodPred (G : SimpleGraph V) : Prop :=
          let := Classical.decRel G.Adj
          2 * B.card > Fintype.card V ∨
            c / 4 * (B.card : ℝ) ≤
              (((Finset.univ \ B).filter (fun w ↦ ∃ v ∈ B, G.Adj v w)).card : ℝ)
        have hsnoc_count (G : SimpleGraph V) :
            goodRoundCount c u (Fin.snoc initGs G) =
              goodRoundCount c u initGs + if goodPred G then 1 else 0 := by
          dsimp only [goodRoundCount]
          simp only [Fin.init_snoc, Fin.snoc_last]
          change (if goodPred G then goodRoundCount c u initGs + 1
            else goodRoundCount c u initGs) = _
          split_ifs <;> omega
        have hrew : (∑ G : SimpleGraph V, (μ (Fin.last m) G).toReal *
            Real.exp (-(goodRoundCount c u (Fin.snoc initGs G) : ℝ))) =
            Real.exp (-(goodRoundCount c u initGs : ℝ)) *
              (1 - (1 - Real.exp (-1)) *
                ((μ (Fin.last m)).toOuterMeasure {G | goodPred G}).toReal) := by
          have hexp_split (G : SimpleGraph V) :
              Real.exp (-(goodRoundCount c u (Fin.snoc initGs G) : ℝ)) =
                Real.exp (-(goodRoundCount c u initGs : ℝ)) *
                  (1 - (1 - Real.exp (-1)) * if goodPred G then 1 else 0) := by
            rw [hsnoc_count G]
            by_cases hgp : goodPred G
            · simp [hgp, Nat.cast_add, Real.exp_add]
              ring
            · simp [hgp]
          have hterm (G : SimpleGraph V) :
              (μ (Fin.last m) G).toReal *
                Real.exp (-(goodRoundCount c u (Fin.snoc initGs G) : ℝ)) =
              Real.exp (-(goodRoundCount c u initGs : ℝ)) *
                ((μ (Fin.last m) G).toReal *
                  (1 - (1 - Real.exp (-1)) * if goodPred G then 1 else 0)) := by
            rw [hexp_split G]
            ring
          simp_rw [hterm]
          rw [← Finset.mul_sum]
          congr 1
          have hsum1 : ∑ G : SimpleGraph V, (μ (Fin.last m) G).toReal = 1 :=
            Cslib.Probability.PMF.sum_toReal (μ (Fin.last m))
          have hsum_ind : (∑ G : SimpleGraph V, (μ (Fin.last m) G).toReal *
              if goodPred G then (1 : ℝ) else 0) =
              ((μ (Fin.last m)).toOuterMeasure {G | goodPred G}).toReal := by
            rw [pmf_toOuterMeasure_toReal_eq_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun G _ ↦ ?_
            split_ifs <;> ring
          calc
            (∑ G : SimpleGraph V, (μ (Fin.last m) G).toReal *
                (1 - (1 - Real.exp (-1)) * if goodPred G then 1 else 0))
                = (∑ G, (μ (Fin.last m) G).toReal) -
                    (1 - Real.exp (-1)) * ∑ G, (μ (Fin.last m) G).toReal *
                      if goodPred G then 1 else 0 := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun G _ ↦ by ring
            _ = _ := by rw [hsum1, hsum_ind]
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        have hprob_good : c / 8 ≤ ((μ (Fin.last m)).toOuterMeasure {G | goodPred G}).toReal := by
          by_cases hbig : 2 * B.card > Fintype.card V
          · have huniv : {G : SimpleGraph V | goodPred G} = Set.univ := by
              ext G; simp [goodPred, hbig]
            have hprob_univ : ((μ (Fin.last m)).toOuterMeasure Set.univ).toReal = 1 := by
              rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
              simp [Cslib.Probability.PMF.sum_toReal]
            rw [huniv, hprob_univ]
            linarith
          · push Not at hbig
            refine (prob_partialMatching_cut_expansion_ge (μ (Fin.last m))
              (hmatch (Fin.last m)) hc (hedge (Fin.last m)) B ⟨u, huB⟩ hbig).trans ?_
            apply ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            exact (μ (Fin.last m)).toOuterMeasure.mono fun G hG ↦ Or.inr hG
        have hexp_m1 : Real.exp (-1) ≤ 1 / 2 := by
          have := Real.exp_neg_le_one_sub_add_sq_div_two (zero_le_one' ℝ)
          linarith
        have h1 : 1 - (1 - Real.exp (-1)) *
            ((μ (Fin.last m)).toOuterMeasure {G | goodPred G}).toReal ≤ 1 - c / 16 := by
          have hnn : 0 ≤ ((μ (Fin.last m)).toOuterMeasure {G | goodPred G}).toReal :=
            ENNReal.toReal_nonneg
          nlinarith
        exact h1.trans (by linarith [Real.add_one_le_exp (-(c / 16))])
      calc
        (∑ initGs : Fin m → SimpleGraph V,
            (Cslib.Probability.PMF.pi (Fin.init μ) initGs).toReal *
              ∑ lastG, (μ (Fin.last m) lastG).toReal *
                Real.exp (-(goodRoundCount c u (Fin.snoc initGs lastG) : ℝ)))
            ≤ ∑ initGs : Fin m → SimpleGraph V,
                (Cslib.Probability.PMF.pi (Fin.init μ) initGs).toReal *
                  (Real.exp (-(goodRoundCount c u initGs : ℝ)) * Real.exp (-(c / 16))) := by
              refine Finset.sum_le_sum fun initGs _ ↦
                mul_le_mul_of_nonneg_left (hinner_le initGs) ENNReal.toReal_nonneg
        _ = (∑ initGs, (Cslib.Probability.PMF.pi (Fin.init μ) initGs).toReal *
              Real.exp (-(goodRoundCount c u initGs : ℝ))) * Real.exp (-(c / 16)) := by
              simp_rw [← mul_assoc]
              rw [← Finset.sum_mul]
        _ ≤ Real.exp (-(c / 16) * (m : ℝ)) * Real.exp (-(c / 16)) :=
              mul_le_mul_of_nonneg_right ih (Real.exp_nonneg _)
        _ = Real.exp (-(c / 16) * ((m + 1 : ℕ) : ℝ)) := by
              rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
              ring_nf

private lemma connected_and_diam_le_of_forall_goodRoundCount {V : Type*} [Fintype V]
    [DecidableEq V] {c : ℝ} (hc : 0 < c) (hk2 : 2 ≤ Fintype.card V)
    {m : ℕ} (Gs : Fin m → SimpleGraph V)
    (hgood : ∀ u : V,
      Nat.floor (Real.log (Fintype.card V) / Real.log (1 + c / 4)) + 1 ≤
        goodRoundCount c u Gs) :
    (⨆ i : Fin m, Gs i).Connected ∧
      (⨆ i : Fin m, Gs i).diam ≤
        2 * (Nat.floor (Real.log (Fintype.card V) / Real.log (1 + c / 4)) + 1) := by
  classical
  set D := Nat.floor (Real.log (Fintype.card V) / Real.log (1 + c / 4)) + 1
  set G := ⨆ i : Fin m, Gs i
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hlarge (u : V) : 2 * (selectiveExpansionBall c u Gs).1.card > Fintype.card V := by
    by_contra hle
    push Not at hle
    have hcount_le := goodRoundCount_le_steps_of_small c u Gs hle
    have hstep_real := (selectiveExpansionBall_invariant hc u Gs).2.2.2.1 hle
    have hstep_floor : (selectiveExpansionBall c u Gs).2 ≤
        Nat.floor (Real.log (Fintype.card V) / Real.log (1 + c / 4)) :=
      Nat.le_floor hstep_real
    have hgu := hgood u
    omega
  have hpair_walk (u v : V) : ∃ p : G.Walk u v, p.length ≤ 2 * D := by
    let Bu := (selectiveExpansionBall c u Gs).1
    let Bv := (selectiveExpansionBall c v Gs).1
    have hinter : (Bu ∩ Bv).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hdisj : Disjoint Bu Bv := Finset.disjoint_iff_inter_eq_empty.mpr hemp
      have hunion : (Bu ∪ Bv).card ≤ Fintype.card V := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj] at hunion
      have hu2 : 2 * Bu.card > Fintype.card V := hlarge u
      have hv2 : 2 * Bv.card > Fintype.card V := hlarge v
      omega
    obtain ⟨w, hw⟩ := hinter
    rcases Finset.mem_inter.mp hw with ⟨hwu, hwv⟩
    obtain ⟨pu, hpu⟩ := (selectiveExpansionBall_invariant hc u Gs).2.2.2.2 w hwu
    obtain ⟨pv, hpv⟩ := (selectiveExpansionBall_invariant hc v Gs).2.2.2.2 w hwv
    have hdu : (selectiveExpansionBall c u Gs).2 ≤ D :=
      (selectiveExpansionBall_invariant hc u Gs).2.2.1
    have hdv : (selectiveExpansionBall c v Gs).2 ≤ D :=
      (selectiveExpansionBall_invariant hc v Gs).2.2.1
    refine ⟨pu.append pv.reverse, ?_⟩
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  have hconn : G.Connected := ⟨fun u v ↦ let ⟨p, _⟩ := hpair_walk u v; ⟨p⟩⟩
  have hediam : G.ediam ≤ (2 * D : ℕ) := by
    rw [SimpleGraph.ediam_eq_iSup_iSup_edist]
    refine iSup_le fun u ↦ iSup_le fun v ↦ ?_
    obtain ⟨p, hp⟩ := hpair_walk u v
    exact (SimpleGraph.edist_le p).trans (by exact_mod_cast hp)
  have hdiam : G.diam ≤ 2 * D := by
    rw [SimpleGraph.diam]
    exact (ENat.toNat_le_toNat hediam (ENat.natCast_ne_top (2 * D))).trans_eq
      (ENat.toNat_natCast (2 * D))
  exact ⟨hconn, hdiam⟩

/-- **Logarithmic diameter bound from independent random partial matchings**:
for any constant `c ∈ (0, 1]`, there exist explicit positive constants `C_m` and `C_D` depending
only on `c` such that for every finite vertex type `V` with `|V| = k ≥ 2`, failure parameter
`δ ∈ (0, 1]`, and `m ≥ C_m * log(k / δ)` independent distributions
`μ : Fin m → PMF (SimpleGraph V)` supported on partial matchings with pairwise edge probability at
least `c / k`, the union graph `⨆ i, Gs i` is connected and has diameter at most `C_D * log k` with
probability at least `1 - δ`. -/
theorem prob_connected_diam_iSup_partialMatching_ge {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ C_m > 0, ∃ C_D > 0,
      ∀ {V : Type*} [Fintype V] [DecidableEq V], 2 ≤ Fintype.card V →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ {m : ℕ}, C_m * Real.log ((Fintype.card V : ℝ) / δ) ≤ (m : ℝ) →
      ∀ (μ : Fin m → PMF (SimpleGraph V)),
        (∀ i, ∀ G ∈ (μ i).support, IsPartialMatching G) →
        (∀ i, ∀ u v : V, u ≠ v →
          c / (Fintype.card V : ℝ) ≤ ((μ i).toOuterMeasure {G | G.Adj u v}).toReal) →
        1 - δ ≤ ((Cslib.Probability.PMF.pi μ).toOuterMeasure
          {Gs | (⨆ i : Fin m, Gs i).Connected ∧
            ((⨆ i : Fin m, Gs i).diam : ℝ) ≤ C_D * Real.log (Fintype.card V : ℝ)}).toReal := by
  have hlogc : 0 < Real.log (1 + c / 4) := Real.log_pos (by linarith)
  refine ⟨16 / c * (1 / Real.log (1 + c / 4) + 1), by positivity,
    2 * (1 / Real.log (1 + c / 4) + 2 / Real.log 2), by positivity, ?_⟩
  intro V _ _ hk2 δ hδ0 hδ1 m hm μ hmatch hedge
  classical
  set k := Fintype.card V
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_real
  have hlogk_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlogk_ge
  set D_half := Nat.floor (Real.log (k : ℝ) / Real.log (1 + c / 4)) + 1
  have hdiam_real : ((2 * D_half : ℕ) : ℝ) ≤
      2 * (1 / Real.log (1 + c / 4) + 2 / Real.log 2) * Real.log (k : ℝ) := by
    have hfloor_le : (Nat.floor (Real.log (k : ℝ) / Real.log (1 + c / 4)) : ℝ) ≤
        Real.log (k : ℝ) / Real.log (1 + c / 4) :=
      Nat.floor_le (div_nonneg hlogk_pos.le hlogc.le)
    have hone_le : (1 : ℝ) ≤ 2 / Real.log 2 * Real.log (k : ℝ) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      calc
        (1 : ℝ) ≤ 2 := by norm_num
        _ = 2 / Real.log 2 * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ 2 / Real.log 2 * Real.log (k : ℝ) :=
            mul_le_mul_of_nonneg_left hlogk_ge (by positivity)
    push_cast [D_half]
    calc
      2 * ((Nat.floor (Real.log (k : ℝ) / Real.log (1 + c / 4)) : ℝ) + 1)
          ≤ 2 * (Real.log (k : ℝ) / Real.log (1 + c / 4) +
              2 / Real.log 2 * Real.log (k : ℝ)) := by linarith
      _ = 2 * (1 / Real.log (1 + c / 4) + 2 / Real.log 2) * Real.log (k : ℝ) := by ring
  let goodAll (Gs : Fin m → SimpleGraph V) : Prop :=
    ∀ u : V, D_half ≤ goodRoundCount c u Gs
  have hbad_vertex (u : V) :
      (∑ Gs ∈ Finset.univ.filter (fun Gs ↦ goodRoundCount c u Gs < D_half),
        (Cslib.Probability.PMF.pi μ Gs).toReal) ≤ δ / (k : ℝ) := by
    have hmarkov : (∑ Gs ∈ Finset.univ.filter (fun Gs ↦ goodRoundCount c u Gs < D_half),
        (Cslib.Probability.PMF.pi μ Gs).toReal) *
        Real.exp (-((Nat.floor (Real.log (k : ℝ) / Real.log (1 + c / 4)) : ℕ) : ℝ)) ≤
        ∑ Gs : Fin m → SimpleGraph V,
          (Cslib.Probability.PMF.pi μ Gs).toReal * Real.exp (-(goodRoundCount c u Gs : ℝ)) := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun Gs hGs ↦ ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun Gs ↦
          mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _))
      have hlt : goodRoundCount c u Gs < D_half := (Finset.mem_filter.mp hGs).2
      have hle_nat : goodRoundCount c u Gs ≤
          Nat.floor (Real.log (k : ℝ) / Real.log (1 + c / 4)) := by omega
      have hle_real : (goodRoundCount c u Gs : ℝ) ≤
          (Nat.floor (Real.log (k : ℝ) / Real.log (1 + c / 4)) : ℝ) := by exact_mod_cast hle_nat
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hle_real))
        ENNReal.toReal_nonneg
    have hmgf := exp_neg_goodRoundCount_le hc hc1 u μ hmatch hedge
    have hprod_le := hmarkov.trans hmgf
    have hdiv_le : (∑ Gs ∈ Finset.univ.filter (fun Gs ↦ goodRoundCount c u Gs < D_half),
        (Cslib.Probability.PMF.pi μ Gs).toReal) ≤
        Real.exp ((Nat.floor (Real.log (k : ℝ) / Real.log (1 + c / 4)) : ℝ) -
          c / 16 * (m : ℝ)) := by
      have hexp_pos : 0 <
          Real.exp (-((Nat.floor (Real.log (k : ℝ) / Real.log (1 + c / 4)) : ℕ) : ℝ)) :=
        Real.exp_pos _
      rw [← le_div_iff₀ hexp_pos] at hprod_le
      refine hprod_le.trans_eq ?_
      rw [← Real.exp_sub]
      ring_nf
    refine hdiv_le.trans ?_
    rw [← Real.exp_log (div_pos hδ0 hk_pos)]
    apply Real.exp_le_exp.mpr
    have hfloor_le : (Nat.floor (Real.log (k : ℝ) / Real.log (1 + c / 4)) : ℝ) ≤
        Real.log (k : ℝ) / Real.log (1 + c / 4) :=
      Nat.floor_le (div_nonneg hlogk_pos.le hlogc.le)
    have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) / δ) := by
      refine Real.log_le_log hk_pos ?_
      rw [le_div_iff₀ hδ0]
      exact mul_le_of_le_one_right hk_pos.le hδ1
    have hcm : Real.log (k : ℝ) / Real.log (1 + c / 4) + Real.log ((k : ℝ) / δ) ≤
        c / 16 * (m : ℝ) := by
      have hm' : c / 16 * (16 / c * (1 / Real.log (1 + c / 4) + 1) *
          Real.log ((k : ℝ) / δ)) ≤ c / 16 * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      have hsimp : c / 16 * (16 / c * (1 / Real.log (1 + c / 4) + 1) *
          Real.log ((k : ℝ) / δ)) =
          Real.log ((k : ℝ) / δ) / Real.log (1 + c / 4) + Real.log ((k : ℝ) / δ) := by
        field_simp [hc.ne', hlogc.ne']
      rw [hsimp] at hm'
      have hdiv_mono : Real.log (k : ℝ) / Real.log (1 + c / 4) ≤
          Real.log ((k : ℝ) / δ) / Real.log (1 + c / 4) :=
        div_le_div_of_nonneg_right hlog_le hlogc.le
      linarith
    have hlog_div : Real.log (δ / (k : ℝ)) = -Real.log ((k : ℝ) / δ) := by
      rw [← Real.log_inv, inv_div]
    linarith
  have hbad_total :
      (∑ Gs ∈ Finset.univ.filter (fun Gs ↦ ¬goodAll Gs),
        (Cslib.Probability.PMF.pi μ Gs).toReal) ≤ δ := by
    have hsub : Finset.univ.filter (fun Gs ↦ ¬goodAll Gs) ⊆
        Finset.univ.biUnion (fun u : V ↦
          Finset.univ.filter (fun Gs ↦ goodRoundCount c u Gs < D_half)) := by
      intro Gs hGs
      have hnot : ¬∀ u : V, D_half ≤ goodRoundCount c u Gs := (Finset.mem_filter.mp hGs).2
      push Not at hnot
      obtain ⟨u, hu⟩ := hnot
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    calc
      (∑ Gs ∈ Finset.univ.filter (fun Gs ↦ ¬goodAll Gs),
          (Cslib.Probability.PMF.pi μ Gs).toReal)
          ≤ ∑ Gs ∈ Finset.univ.biUnion (fun u : V ↦
              Finset.univ.filter (fun Gs ↦ goodRoundCount c u Gs < D_half)),
              (Cslib.Probability.PMF.pi μ Gs).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
      _ ≤ ∑ u : V, ∑ Gs ∈ Finset.univ.filter (fun Gs ↦ goodRoundCount c u Gs < D_half),
            (Cslib.Probability.PMF.pi μ Gs).toReal :=
            sum_biUnion_le_of_nonneg _ _ fun _ ↦ ENNReal.toReal_nonneg
      _ ≤ ∑ _u : V, δ / (k : ℝ) := Finset.sum_le_sum fun u _ ↦ hbad_vertex u
      _ = (k : ℝ) * (δ / (k : ℝ)) := by simp [k]
      _ = δ := mul_div_cancel₀ δ hk_pos.ne'
  have hgood_prob : 1 - δ ≤
      (∑ Gs ∈ Finset.univ.filter goodAll, (Cslib.Probability.PMF.pi μ Gs).toReal) := by
    have hpart : (∑ Gs ∈ Finset.univ.filter goodAll, (Cslib.Probability.PMF.pi μ Gs).toReal) +
        (∑ Gs ∈ Finset.univ.filter (fun Gs ↦ ¬goodAll Gs),
          (Cslib.Probability.PMF.pi μ Gs).toReal) = 1 := by
      have hcompl : (Finset.univ.filter goodAll)ᶜ = Finset.univ.filter (fun Gs ↦ ¬goodAll Gs) := by
        ext Gs; simp
      rw [← hcompl, Finset.sum_add_sum_compl, Cslib.Probability.PMF.sum_toReal]
    linarith
  refine hgood_prob.trans ?_
  rw [← pmf_toOuterMeasure_toReal_eq_sum]
  apply ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
  refine (Cslib.Probability.PMF.pi μ).toOuterMeasure.mono fun Gs hGs ↦ ?_
  obtain ⟨hconn, hdiam⟩ := connected_and_diam_le_of_forall_goodRoundCount hc hk2 Gs hGs
  refine ⟨hconn, ?_⟩
  exact (Nat.cast_le.mpr hdiam).trans hdiam_real

end RandomPartialMatchings

section LinearImagePairs

private lemma zmod2_ne_zero_iff : ∀ x : ZMod 2, x ≠ 0 ↔ x = 1 := by
  decide

private lemma zmod2_add_self : ∀ x : ZMod 2, x + x = 0 := by
  decide

private lemma zmod2_neg_eq_self : ∀ x : ZMod 2, -x = x := by
  decide

private lemma card_row_ker_single {n : ℕ} {d : Fin n → ZMod 2} (hd : d ≠ 0) :
    (Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ dotProduct r d = 0)).card * 2 =
      Fintype.card (Fin n → ZMod 2) := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hd
  have hdi₀ : d i₀ = 1 := (zmod2_ne_zero_iff _).mp hi₀
  let v₀ : Fin n → ZMod 2 := Pi.single i₀ 1
  have hv₀d : dotProduct v₀ d = 1 := by simp [v₀, hdi₀]
  let K0 := Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ dotProduct r d = 0)
  let K1 := Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ dotProduct r d = 1)
  have hbij : K0.card = K1.card := by
    refine Finset.card_bij (fun r _ ↦ r + v₀) ?_ ?_ ?_
    · intro r hr
      have hr0 : dotProduct r d = 0 := (Finset.mem_filter.mp hr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [add_dotProduct, hr0, hv₀d, zero_add]
    · intro r₁ _ r₂ _ heq
      exact add_right_cancel heq
    · intro r hr
      have hr1 : dotProduct r d = 1 := (Finset.mem_filter.mp hr).2
      refine ⟨r + v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [add_dotProduct, hr1, hv₀d]
        decide
      · ext j
        rw [Pi.add_apply, Pi.add_apply, add_assoc, zmod2_add_self (v₀ j), add_zero]
  have hcompl : K1 = K0ᶜ := by
    ext r
    simp only [K0, K1, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (zmod2_ne_zero_iff _).symm
  have hpart := Finset.card_add_card_compl K0
  rw [← hcompl, ← hbij] at hpart
  dsimp only [K0] at hpart
  omega

private lemma card_row_ker_pair {n : ℕ} {d e : Fin n → ZMod 2}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : e ≠ d) :
    (Finset.univ.filter (fun r : Fin n → ZMod 2 ↦
      dotProduct r d = 0 ∧ dotProduct r e = 0)).card * 4 =
      Fintype.card (Fin n → ZMod 2) := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hd
  have hdi₀ : d i₀ = 1 := (zmod2_ne_zero_iff _).mp hi₀
  let e' : Fin n → ZMod 2 := e - e i₀ • d
  have he'0 : e' ≠ 0 := by
    intro h0
    have he_eq : e = e i₀ • d := sub_eq_zero.mp h0
    by_cases h01 : e i₀ = 0
    · rw [h01, zero_smul] at he_eq
      exact he he_eq
    · rw [(zmod2_ne_zero_iff _).mp h01, one_smul] at he_eq
      exact hde he_eq
  have he'i₀ : e' i₀ = 0 := by simp [e', hdi₀]
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp he'0
  have he'i₁ : e' i₁ = 1 := (zmod2_ne_zero_iff _).mp hi₁
  let v₀ : Fin n → ZMod 2 := Pi.single i₀ 1
  let v₁ : Fin n → ZMod 2 := Pi.single i₁ 1 - d i₁ • Pi.single i₀ 1
  have hv₀_d : dotProduct v₀ d = 1 := by simp [v₀, hdi₀]
  have hv₀_e' : dotProduct v₀ e' = 0 := by simp [v₀, he'i₀]
  have hv₁_d : dotProduct v₁ d = 0 := by
    simp [v₁, sub_dotProduct, smul_dotProduct, hdi₀]
  have hv₁_e' : dotProduct v₁ e' = 1 := by
    simp [v₁, sub_dotProduct, smul_dotProduct, he'i₀, he'i₁]
  have hker_eq (r : Fin n → ZMod 2) :
      (dotProduct r d = 0 ∧ dotProduct r e = 0) ↔
        (dotProduct r d = 0 ∧ dotProduct r e' = 0) := by
    have hrel : dotProduct r e' = dotProduct r e - e i₀ * dotProduct r d := by
      simp [e', dotProduct_sub, dotProduct_smul, smul_eq_mul]
    constructor
    · rintro ⟨hrd, hre⟩
      exact ⟨hrd, by rw [hrel, hrd, hre]; ring⟩
    · rintro ⟨hrd, hre'⟩
      exact ⟨hrd, by rw [hrel, hrd] at hre'; simpa using hre'⟩
  let K (ab : ZMod 2 × ZMod 2) := Finset.univ.filter (fun r : Fin n → ZMod 2 ↦
    dotProduct r d = ab.1 ∧ dotProduct r e' = ab.2)
  have hcard_eq (ab : ZMod 2 × ZMod 2) : (K (0, 0)).card = (K ab).card := by
    let shift : Fin n → ZMod 2 := ab.1 • v₀ + ab.2 • v₁
    refine Finset.card_bij (fun r _ ↦ r + shift) ?_ ?_ ?_
    · intro r hr
      rcases (Finset.mem_filter.mp hr).2 with ⟨hrd, hre'⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp [shift, add_dotProduct, smul_dotProduct, hrd, hv₀_d, hv₁_d]
      · simp [shift, add_dotProduct, smul_dotProduct, hre', hv₀_e', hv₁_e']
    · intro r₁ _ r₂ _ heq
      exact add_right_cancel heq
    · intro r hr
      rcases (Finset.mem_filter.mp hr).2 with ⟨hrd, hre'⟩
      refine ⟨r - shift, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, sub_add_cancel r shift⟩
      · simp [shift, sub_dotProduct, add_dotProduct, smul_dotProduct, hrd, hv₀_d, hv₁_d]
      · simp [shift, sub_dotProduct, add_dotProduct, smul_dotProduct, hre', hv₀_e', hv₁_e']
  have hpart : ∑ ab : ZMod 2 × ZMod 2, (K ab).card = Fintype.card (Fin n → ZMod 2) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext r
      simp [K]
    · intro ab₁ _ ab₂ _ hne
      refine Finset.disjoint_left.mpr fun r hr1 hr2 ↦ hne ?_
      rcases (Finset.mem_filter.mp hr1).2 with ⟨h1a, h1b⟩
      rcases (Finset.mem_filter.mp hr2).2 with ⟨h2a, h2b⟩
      exact Prod.ext (h1a.symm.trans h2a) (h1b.symm.trans h2b)
  have hsum4 : ∑ ab : ZMod 2 × ZMod 2, (K ab).card = 4 * (K (0, 0)).card := by
    simp_rw [← hcard_eq]
    rw [Finset.sum_const, Finset.card_univ]
    have hcard_prod : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
    rw [hcard_prod, smul_eq_mul]
  have hrew : (Finset.univ.filter (fun r : Fin n → ZMod 2 ↦
      dotProduct r d = 0 ∧ dotProduct r e = 0)) = K (0, 0) := by
    ext r
    simp [K, hker_eq]
  rw [hrew]
  omega

private lemma card_matrix_ker_single {n ℓ : ℕ} {d : Fin n → ZMod 2} (hd : d ≠ 0) :
    (Finset.univ.filter (fun A : Matrix (Fin ℓ) (Fin n) (ZMod 2) ↦ A.mulVec d = 0)).card *
      2 ^ ℓ = Fintype.card (Matrix (Fin ℓ) (Fin n) (ZMod 2)) := by
  classical
  let Krow := Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ dotProduct r d = 0)
  let S_pi := Fintype.piFinset (fun _ : Fin ℓ ↦ Krow)
  have hbij : (Finset.univ.filter (fun A : Matrix (Fin ℓ) (Fin n) (ZMod 2) ↦
      A.mulVec d = 0)).card = S_pi.card := by
    refine Finset.card_bij (fun A _ i j ↦ A i j) ?_ ?_ ?_
    · intro A hA
      have hAd : A.mulVec d = 0 := (Finset.mem_filter.mp hA).2
      refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact congrFun hAd i
    · intro A₁ _ A₂ _ heq
      ext i j
      exact congrFun (congrFun heq i) j
    · intro f hf
      refine ⟨Matrix.of f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      ext i
      exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)).2
  rw [hbij, Fintype.card_piFinset_const, ← mul_pow, card_row_ker_single hd]
  calc
    Fintype.card (Fin n → ZMod 2) ^ ℓ
        = Fintype.card (Fin n → ZMod 2) ^ Fintype.card (Fin ℓ) := by rw [Fintype.card_fin]
    _ = Fintype.card (Fin ℓ → Fin n → ZMod 2) := Fintype.card_fun.symm
    _ = Fintype.card (Matrix (Fin ℓ) (Fin n) (ZMod 2)) := Fintype.card_congr Matrix.of

private lemma card_matrix_ker_pair {n ℓ : ℕ} {d e : Fin n → ZMod 2}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : e ≠ d) :
    (Finset.univ.filter (fun A : Matrix (Fin ℓ) (Fin n) (ZMod 2) ↦
      A.mulVec d = 0 ∧ A.mulVec e = 0)).card * (2 ^ ℓ) ^ 2 =
      Fintype.card (Matrix (Fin ℓ) (Fin n) (ZMod 2)) := by
  classical
  let Krow := Finset.univ.filter (fun r : Fin n → ZMod 2 ↦
    dotProduct r d = 0 ∧ dotProduct r e = 0)
  let S_pi := Fintype.piFinset (fun _ : Fin ℓ ↦ Krow)
  have hbij : (Finset.univ.filter (fun A : Matrix (Fin ℓ) (Fin n) (ZMod 2) ↦
      A.mulVec d = 0 ∧ A.mulVec e = 0)).card = S_pi.card := by
    refine Finset.card_bij (fun A _ i j ↦ A i j) ?_ ?_ ?_
    · intro A hA
      rcases (Finset.mem_filter.mp hA).2 with ⟨hAd, hAe⟩
      refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact ⟨congrFun hAd i, congrFun hAe i⟩
    · intro A₁ _ A₂ _ heq
      ext i j
      exact congrFun (congrFun heq i) j
    · intro f hf
      refine ⟨Matrix.of f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
      · ext i
        exact ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)).2).1
      · ext i
        exact ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)).2).2
  have h4 : (2 ^ ℓ) ^ 2 = 4 ^ ℓ := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hbij, Fintype.card_piFinset_const, h4, ← mul_pow, card_row_ker_pair hd he hde]
  calc
    Fintype.card (Fin n → ZMod 2) ^ ℓ
        = Fintype.card (Fin n → ZMod 2) ^ Fintype.card (Fin ℓ) := by rw [Fintype.card_fin]
    _ = Fintype.card (Fin ℓ → Fin n → ZMod 2) := Fintype.card_fun.symm
    _ = Fintype.card (Matrix (Fin ℓ) (Fin n) (ZMod 2)) := Fintype.card_congr Matrix.of

/-- **Pairwise edge probability of a random `𝔽₂`-linear image-pairs graph**:
let `S : Finset (Fin n → ZMod 2)` satisfy `2 ≤ S.card` and set `ℓ = Nat.clog 2 (2 * S.card)`.
Under a uniformly random matrix `A : Matrix (Fin ℓ) (Fin n) (ZMod 2)`, every pair of distinct
vertices `u, v ∈ S` is adjacent in `singleFuncImagePairsGraph S (fun x ↦ A.mulVec x)` with
probability strictly greater than `1 / (8 * S.card)`. -/
theorem prob_adj_linearImagePairsGraph_gt {n : ℕ} (S : Finset (Fin n → ZMod 2))
    (hS : 2 ≤ S.card) (u v : S) (huv : u ≠ v) :
    let ℓ := Nat.clog 2 (2 * S.card)
    let μ := Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin n) (ZMod 2))
    1 / (8 * (S.card : ℝ)) <
      (μ.toOuterMeasure {A |
        (singleFuncImagePairsGraph S (fun x ↦ A.mulVec x)).Adj u v}).toReal := by
  classical
  intro ℓ μ
  set k := S.card
  set R := 2 ^ ℓ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h2k_le_R : 2 * k ≤ R := Nat.le_pow_clog (by norm_num) (2 * k)
  have hR_lt_4k : R < 4 * k := by
    have hk2 : 1 < 2 * k := by omega
    have hlt : 2 ^ (Nat.clog 2 (2 * k) - 1) < 2 * k :=
      Nat.pow_pred_clog_lt_self 2 hk2
    have hpos_clog : 1 ≤ Nat.clog 2 (2 * k) := by
      by_contra h0
      have hclog0 : Nat.clog 2 (2 * k) = 0 := by omega
      dsimp only [R, ℓ, k] at h2k_le_R
      rw [hclog0] at h2k_le_R
      omega
    have hpow_eq : R = 2 * 2 ^ (Nat.clog 2 (2 * k) - 1) := by
      dsimp only [R, ℓ]
      conv_lhs => rw [← Nat.sub_add_cancel hpos_clog, pow_succ']
    omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  set Nmat := Fintype.card (Matrix (Fin ℓ) (Fin n) (ZMod 2))
  have hNmat_pos : (0 : ℝ) < (Nmat : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let goodMat := Finset.univ.filter (fun A : Matrix (Fin ℓ) (Fin n) (ZMod 2) ↦
    (singleFuncImagePairsGraph S (fun x ↦ A.mulVec x)).Adj u v)
  have hprob_eq : (μ.toOuterMeasure {A |
      (singleFuncImagePairsGraph S (fun x ↦ A.mulVec x)).Adj u v}).toReal =
      (goodMat.card : ℝ) / (Nmat : ℝ) := by
    rw [pmf_toOuterMeasure_toReal_eq_sum]
    have hunif (A : Matrix (Fin ℓ) (Fin n) (ZMod 2)) :
        (μ A).toReal = 1 / (Nmat : ℝ) := by
      simp [μ, Cslib.Probability.PMF.uniformOfFintype_apply, Nmat, ENNReal.toReal_inv]
    simp_rw [hunif]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hprob_eq]
  let d : Fin n → ZMod 2 := u.1 - v.1
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr huv)
  let E_uv := Finset.univ.filter (fun A : Matrix (Fin ℓ) (Fin n) (ZMod 2) ↦ A.mulVec d = 0)
  let T := (S.erase u.1).erase v.1
  have hT_card : T.card = k - 2 := by
    have hv_mem : v.1 ∈ S.erase u.1 :=
      Finset.mem_erase.mpr ⟨(Subtype.coe_ne_coe.mpr huv).symm, v.2⟩
    rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem u.2]
    dsimp only [k]
    omega
  let E_triple (s : Fin n → ZMod 2) :=
    Finset.univ.filter (fun A : Matrix (Fin ℓ) (Fin n) (ZMod 2) ↦
      A.mulVec d = 0 ∧ A.mulVec (s - u.1) = 0)
  have hsub_compl : E_uv \ (T.biUnion E_triple) ⊆ goodMat := by
    intro A hA
    rcases Finset.mem_sdiff.mp hA with ⟨hA_uv, hA_not⟩
    have hAd : A.mulVec d = 0 := (Finset.mem_filter.mp hA_uv).2
    have hAeq : A.mulVec u.1 = A.mulVec v.1 := by
      have : A.mulVec u.1 - A.mulVec v.1 = 0 := by
        rw [← Matrix.mulVec_sub]
        exact hAd
      exact sub_eq_zero.mp this
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      singleFuncImagePairsGraph_adj_iff_forall_ne.mpr ⟨huv, hAeq, fun s hs hsu hsv hfs ↦ ?_⟩⟩
    have hsT : s ∈ T := Finset.mem_erase.mpr ⟨hsv, Finset.mem_erase.mpr ⟨hsu, hs⟩⟩
    have hAs : A.mulVec (s - u.1) = 0 := by rw [Matrix.mulVec_sub, hfs, sub_self]
    exact hA_not (Finset.mem_biUnion.mpr ⟨s, hsT,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAd, hAs⟩⟩)
  have hcard_uv : (E_uv.card : ℝ) = (Nmat : ℝ) / (R : ℝ) := by
    have h := card_matrix_ker_single (ℓ := ℓ) hd_ne
    have hreal : (E_uv.card : ℝ) * (R : ℝ) = (Nmat : ℝ) := by exact_mod_cast h
    exact eq_div_of_mul_eq hR_pos.ne' hreal
  have hcard_triple : ∀ s ∈ T, ((E_triple s).card : ℝ) = (Nmat : ℝ) / (R : ℝ) ^ 2 := by
    intro s hs
    have hsv : s ≠ v.1 := (Finset.mem_erase.mp hs).1
    have hsu : s ≠ u.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
    have he_ne : s - u.1 ≠ 0 := sub_ne_zero.mpr hsu
    have hde_ne : s - u.1 ≠ d := by
      intro heq
      have hchar : ∀ z : Fin n → ZMod 2, -z = z := fun z ↦ by
        ext i
        exact zmod2_neg_eq_self (z i)
      have : s = v.1 := by
        have h1 : s - u.1 = u.1 - v.1 := heq
        rw [sub_eq_add_neg, sub_eq_add_neg, hchar u.1, hchar v.1, add_comm u.1 v.1] at h1
        exact add_right_cancel h1
      exact hsv this
    have h := card_matrix_ker_pair (ℓ := ℓ) hd_ne he_ne hde_ne
    have hR2_pos : (0 : ℝ) < (R : ℝ) ^ 2 := by positivity
    have hreal : ((E_triple s).card : ℝ) * (R : ℝ) ^ 2 = (Nmat : ℝ) := by exact_mod_cast h
    exact eq_div_of_mul_eq hR2_pos.ne' hreal
  have hgood_ge : (E_uv.card : ℝ) - ∑ s ∈ T, ((E_triple s).card : ℝ) ≤ (goodMat.card : ℝ) := by
    have h1 : E_uv.card - (T.biUnion E_triple).card ≤ (E_uv \ T.biUnion E_triple).card :=
      Finset.le_card_sdiff _ _
    have h2 : (T.biUnion E_triple).card ≤ ∑ s ∈ T, (E_triple s).card :=
      Finset.card_biUnion_le
    have h3 : (E_uv \ T.biUnion E_triple).card ≤ goodMat.card :=
      Finset.card_le_card hsub_compl
    have hsub_real : (E_uv.card : ℝ) - ((T.biUnion E_triple).card : ℝ) ≤
        ((E_uv.card - (T.biUnion E_triple).card : ℕ) : ℝ) := by
      by_cases hle : (T.biUnion E_triple).card ≤ E_uv.card
      · rw [Nat.cast_sub hle]
      · push Not at hle
        have : E_uv.card - (T.biUnion E_triple).card = 0 := Nat.sub_eq_zero_of_le hle.le
        rw [this, Nat.cast_zero]
        have : (E_uv.card : ℝ) < ((T.biUnion E_triple).card : ℝ) := by exact_mod_cast hle
        linarith
    have h2_real : ((T.biUnion E_triple).card : ℝ) ≤ ∑ s ∈ T, ((E_triple s).card : ℝ) := by
      exact_mod_cast h2
    have h1_real : ((E_uv.card - (T.biUnion E_triple).card : ℕ) : ℝ) ≤
        (((E_uv \ T.biUnion E_triple).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h3_real : (((E_uv \ T.biUnion E_triple).card : ℕ) : ℝ) ≤ (goodMat.card : ℝ) := by
      exact_mod_cast h3
    linarith
  have hsum_triples : (∑ s ∈ T, ((E_triple s).card : ℝ)) =
      ((k - 2 : ℕ) : ℝ) * ((Nmat : ℝ) / (R : ℝ) ^ 2) := by
    rw [Finset.sum_congr rfl hcard_triple, Finset.sum_const, hT_card, nsmul_eq_mul]
  have hratio_ge : (1 / (R : ℝ)) * (1 - ((k - 2 : ℕ) : ℝ) / (R : ℝ)) ≤
      (goodMat.card : ℝ) / (Nmat : ℝ) := by
    rw [le_div_iff₀ hNmat_pos]
    calc
      1 / (R : ℝ) * (1 - ((k - 2 : ℕ) : ℝ) / (R : ℝ)) * (Nmat : ℝ)
          = (Nmat : ℝ) / (R : ℝ) - ((k - 2 : ℕ) : ℝ) * ((Nmat : ℝ) / (R : ℝ) ^ 2) := by
            field_simp [hR_pos.ne']
      _ = (E_uv.card : ℝ) - ∑ s ∈ T, ((E_triple s).card : ℝ) := by
            rw [hcard_uv, hsum_triples]
      _ ≤ (goodMat.card : ℝ) := hgood_ge
  have hhalf : (1 / 2 : ℝ) ≤ 1 - ((k - 2 : ℕ) : ℝ) / (R : ℝ) := by
    have hk2_real : ((k - 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 2
    have h2k_real : 2 * (k : ℝ) ≤ (R : ℝ) := by exact_mod_cast h2k_le_R
    have hdiv : ((k - 2 : ℕ) : ℝ) / (R : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hR_pos]
      linarith
    linarith
  have hR_lt_real : (R : ℝ) < 4 * (k : ℝ) := by exact_mod_cast hR_lt_4k
  have hinv_gt : 1 / (4 * (k : ℝ)) < 1 / (R : ℝ) :=
    one_div_lt_one_div_of_lt hR_pos hR_lt_real
  calc
    1 / (8 * (k : ℝ)) = (1 / (4 * (k : ℝ))) * (1 / 2) := by ring
    _ < (1 / (R : ℝ)) * (1 / 2) := mul_lt_mul_of_pos_right hinv_gt (by norm_num)
    _ ≤ (1 / (R : ℝ)) * (1 - ((k - 2 : ℕ) : ℝ) / (R : ℝ)) :=
        mul_le_mul_of_nonneg_left hhalf (by positivity)
    _ ≤ (goodMat.card : ℝ) / (Nmat : ℝ) := hratio_ge

/-- **Logarithmic diameter bound from independent random `𝔽₂`-linear functions**:
there exist universal constants `C_m > 0` and `C_D > 0` such that for every
`S : Finset (Fin n → ZMod 2)` with `2 ≤ S.card`, failure probability `δ ∈ (0, 1]`, and
`m ≥ C_m * log(S.card / δ)` independent uniformly random matrices
`A₁, …, Aₘ : Matrix (Fin ℓ) (Fin n) (ZMod 2)` (`ℓ = Nat.clog 2 (2 * S.card)`), the image-pairs
graph `⨆ i, singleFuncImagePairsGraph S (fun x ↦ (As i).mulVec x)` is connected and has diameter
at most `C_D * log S.card` with probability at least `1 - δ`. -/
theorem prob_connected_diam_linearImagePairsGraph_ge :
    ∃ C_m > 0, ∃ C_D > 0,
      ∀ {n : ℕ} (S : Finset (Fin n → ZMod 2)), 2 ≤ S.card →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ {m : ℕ}, C_m * Real.log ((S.card : ℝ) / δ) ≤ (m : ℝ) →
        let ℓ := Nat.clog 2 (2 * S.card)
        let μMat := Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin n) (ZMod 2))
        1 - δ ≤ ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ μMat)).toOuterMeasure
          {As | (⨆ i : Fin m, singleFuncImagePairsGraph S (fun x ↦ (As i).mulVec x)).Connected ∧
            ((⨆ i : Fin m, singleFuncImagePairsGraph S (fun x ↦ (As i).mulVec x)).diam : ℝ) ≤
              C_D * Real.log (S.card : ℝ)}).toReal := by
  obtain ⟨C_m, hCm, C_D, hCD, hmain⟩ :=
    prob_connected_diam_iSup_partialMatching_ge (c := 1 / 8) (by norm_num) (by norm_num)
  refine ⟨C_m, hCm, C_D, hCD, ?_⟩
  intro n S hS δ hδ0 hδ1 m hm ℓ μMat
  classical
  let mapGraph (A : Matrix (Fin ℓ) (Fin n) (ZMod 2)) : SimpleGraph S :=
    singleFuncImagePairsGraph S (fun x ↦ A.mulVec x)
  let μGraph : PMF (SimpleGraph S) := μMat.map mapGraph
  have hcardS : Fintype.card S = S.card := Fintype.card_coe S
  have hm' : C_m * Real.log ((Fintype.card S : ℝ) / δ) ≤ (m : ℝ) := by
    simpa only [hcardS] using hm
  have hmatch : ∀ i : Fin m, ∀ G ∈ (μGraph).support, IsPartialMatching G := by
    intro _ G hG
    rcases (PMF.mem_support_map_iff _ _ _).mp hG with ⟨A, _, rfl⟩
    exact isPartialMatching_singleFuncImagePairsGraph S _
  have hedge : ∀ i : Fin m, ∀ u v : S, u ≠ v →
      (1 / 8 : ℝ) / (Fintype.card S : ℝ) ≤
        (μGraph.toOuterMeasure {G | G.Adj u v}).toReal := by
    intro _ u v huv
    rw [PMF.toOuterMeasure_map_apply]
    have hgt := prob_adj_linearImagePairsGraph_gt S hS u v huv
    rw [hcardS]
    have hrew : (1 / 8 : ℝ) / (S.card : ℝ) = 1 / (8 * (S.card : ℝ)) := by ring
    exact hrew ▸ hgt.le
  have hbound := hmain (V := S) (by omega) hδ0 hδ1 hm' (fun _ ↦ μGraph) hmatch hedge
  rw [hcardS] at hbound
  have hpi_map : Cslib.Probability.PMF.pi (fun _ : Fin m ↦ μGraph) =
      (Cslib.Probability.PMF.pi (fun _ : Fin m ↦ μMat)).map (fun As i ↦ mapGraph (As i)) := by
    simpa [μGraph] using
      (Cslib.Probability.PMF.pi_map (fun _ : Fin m ↦ μMat) (fun _ ↦ mapGraph))
  rw [hpi_map, PMF.toOuterMeasure_map_apply] at hbound
  exact hbound

-- Non-vacuity check on a non-degenerate 4-element subset of 𝔽₂³
example :
    let S : Finset (Fin 3 → ZMod 2) :=
      {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}
    2 ≤ S.card := by
  decide

end LinearImagePairs

end PaperLib.SimpleGraph
