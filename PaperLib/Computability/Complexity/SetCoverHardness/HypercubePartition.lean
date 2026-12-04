module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

public section

namespace PaperLib.Computability.Complexity.SetCoverHardness.HypercubePartition

open scoped BigOperators

/-!
# Hypercube Partition Systems and the Multi-Prover Set-Cover Gadget

This module formalizes `(B, L, k)`-partition systems as families of `L` colorings
`Fin L → U → Fin k`, their explicit algebraic constructions (the hypercube and Reed-Solomon
low-degree polynomial systems), soundness bounds for small-intersection and collision-free
sub-covers, and the completeness and soundness of the multi-prover Set-Cover gadget.
-/

/-! ## Section 1: `(B, L, k)`-Partition Systems and Sub-Covers -/

/-- A `(B, L, k)`-partition system over a universe `U` (of size `B = Fintype.card U` when `U` is
finite), represented as `L` partitions of `U` into `k` parts each. -/
abbrev PartitionSystem (U : Type*) (L k : ℕ) : Type _ :=
  Fin L → U → Fin k

namespace PartitionSystem

variable {U : Type*} {L k : ℕ}

/-- The `j`-th part of the `i`-th partition in `P`. -/
def part [Fintype U] (P : PartitionSystem U L k) (i : Fin L) (j : Fin k) : Finset U :=
  Finset.univ.filter fun u => P i u = j

@[simp]
lemma mem_part_iff [Fintype U] (P : PartitionSystem U L k) (i : Fin L) (j : Fin k) (u : U) :
    u ∈ P.part i j ↔ P i u = j := by
  simp [part]

/-- Distinct parts within the same partition are disjoint. -/
lemma part_disjoint [Fintype U] (P : PartitionSystem U L k) (i : Fin L) (j₁ j₂ : Fin k)
    (h : j₁ ≠ j₂) :
    Disjoint (P.part i j₁) (P.part i j₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  simp only [mem_part_iff] at hu₁ hu₂
  exact h (hu₁.symm.trans hu₂)

/-- A sub-family `C` of `(partition, part)` pairs covers the universe `U`. -/
def IsCover (P : PartitionSystem U L k) (C : Finset (Fin L × Fin k)) : Prop :=
  ∀ u : U, ∃ p ∈ C, P p.1 u = p.2

lemma isCover_iff (P : PartitionSystem U L k) (C : Finset (Fin L × Fin k)) :
    P.IsCover C ↔ ∀ u : U, ∃ p ∈ C, P p.1 u = p.2 :=
  Iff.rfl

lemma isCover_iff_mem_part [Fintype U] (P : PartitionSystem U L k)
    (C : Finset (Fin L × Fin k)) :
    P.IsCover C ↔ ∀ u : U, ∃ p ∈ C, u ∈ P.part p.1 p.2 := by
  simp [IsCover]

/-- A sub-family `C` contains all `k` parts of at least one partition `i`. -/
def HasFullPartition (C : Finset (Fin L × Fin k)) : Prop :=
  ∃ i : Fin L, ∀ j : Fin k, (i, j) ∈ C

lemma hasFullPartition_iff (C : Finset (Fin L × Fin k)) :
    HasFullPartition C ↔ ∃ i : Fin L, ∀ j : Fin k, (i, j) ∈ C :=
  Iff.rfl

/-- A sub-family `C` is collision-free if it selects at most one part from each partition. -/
def CollisionFree (C : Finset (Fin L × Fin k)) : Prop :=
  ∀ i : Fin L, (C.filter fun p => p.1 = i).card ≤ 1

lemma collisionFree_iff (C : Finset (Fin L × Fin k)) :
    CollisionFree C ↔ ∀ i : Fin L, (C.filter fun p => p.1 = i).card ≤ 1 :=
  Iff.rfl

/-- The canonical single-partition cover consisting of all `k` parts of partition `i`. -/
def singlePartitionCover (i : Fin L) : Finset (Fin L × Fin k) :=
  Finset.univ.image fun j : Fin k => (i, j)

@[simp]
lemma mem_singlePartitionCover_iff (i : Fin L) (p : Fin L × Fin k) :
    p ∈ singlePartitionCover (L := L) (k := k) i ↔ p.1 = i := by
  simp only [singlePartitionCover, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; rfl
  · intro h; exact ⟨p.2, Prod.ext h.symm rfl⟩

/-- Every single-partition cover is a valid cover of `U`. -/
lemma singlePartitionCover_isCover (P : PartitionSystem U L k) (i : Fin L) :
    P.IsCover (singlePartitionCover i) := by
  intro u
  exact ⟨(i, P i u), by simp, rfl⟩

/-- A single-partition cover has cardinality `k`. -/
@[simp]
lemma card_singlePartitionCover (i : Fin L) :
    (singlePartitionCover (L := L) (k := k) i).card = k := by
  unfold singlePartitionCover
  rw [Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    exact congrArg Prod.snd h

/-- Every collision-free sub-family omits at least one part from every partition when `k ≥ 2`. -/
lemma not_hasFullPartition_of_collisionFree
    (C : Finset (Fin L × Fin k)) (hk : 2 ≤ k) (hcf : CollisionFree C) :
    ¬ HasFullPartition C := by
  rintro ⟨i, hi⟩
  have hsub : singlePartitionCover (L := L) (k := k) i ⊆ C.filter (fun p => p.1 = i) := by
    rintro ⟨i', j⟩ hp
    rw [mem_singlePartitionCover_iff] at hp
    dsimp only at hp
    subst hp
    exact Finset.mem_filter.mpr ⟨hi j, rfl⟩
  have hcard : k ≤ (C.filter (fun p => p.1 = i)).card := by
    simpa [card_singlePartitionCover] using Finset.card_le_card hsub
  have hle := hcf i
  omega

/-- `P` is `d`-wise surjective if every assignment of parts to at most `d` partitions
is realized by at least one universe element. -/
def IsDWiseSurjective (P : PartitionSystem U L k) (d : ℕ) : Prop :=
  ∀ (S : Finset (Fin L)), S.card ≤ d → ∀ (f : Fin L → Fin k),
    ∃ u : U, ∀ i ∈ S, P i u = f i

/-- `P` is `d`-wise balanced if every assignment of parts to `s ≤ d` partitions is realized
by an exact `1 / k^s` fraction of universe elements. -/
def IsDWiseBalanced [Fintype U] (P : PartitionSystem U L k) (d : ℕ) : Prop :=
  ∀ (S : Finset (Fin L)), S.card ≤ d → ∀ (f : Fin L → Fin k),
    (Finset.univ.filter fun u => ∀ i ∈ S, P i u = f i).card * k ^ S.card =
      Fintype.card U

/-- A `d`-wise balanced partition system on a nonempty universe is `d`-wise surjective. -/
lemma isDWiseSurjective_of_isDWiseBalanced [Fintype U] (P : PartitionSystem U L k) (d : ℕ)
    (hU : 0 < Fintype.card U) (hbal : P.IsDWiseBalanced d) :
    P.IsDWiseSurjective d := by
  intro S hS f
  have hcard := hbal S hS f
  have hne : (Finset.univ.filter fun u => ∀ i ∈ S, P i u = f i).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, zero_mul] at hcard
    omega
  obtain ⟨u, hu⟩ := hne
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩

/-! ## Section 2: Soundness Bounds for Sub-Covers -/

/-- Strength-`d` soundness: any cover without a full partition must touch at least `d + 1`
distinct partitions, and hence has size at least `d + 1`. -/
theorem soundness_of_dWiseSurjective (P : PartitionSystem U L k) (d : ℕ)
    (C : Finset (Fin L × Fin k)) (hsurj : P.IsDWiseSurjective d)
    (hcov : P.IsCover C) (hnf : ¬ HasFullPartition C) :
    d + 1 ≤ (C.image Prod.fst).card ∧ d + 1 ≤ C.card := by
  classical
  have h1 : d + 1 ≤ (C.image Prod.fst).card := by
    by_contra hlt
    have hle : (C.image Prod.fst).card ≤ d := by omega
    have hex : ∀ i : Fin L, ∃ j : Fin k, (i, j) ∉ C := by
      intro i
      by_contra hall
      push Not at hall
      exact hnf ⟨i, hall⟩
    let f : Fin L → Fin k := fun i => (hex i).choose
    have hf : ∀ i : Fin L, (i, f i) ∉ C := fun i => (hex i).choose_spec
    obtain ⟨u, hu⟩ := hsurj (C.image Prod.fst) hle f
    obtain ⟨p, hpC, hup⟩ := hcov u
    have hp1 : p.1 ∈ C.image Prod.fst := Finset.mem_image.mpr ⟨p, hpC, rfl⟩
    have hcol : P p.1 u = f p.1 := hu p.1 hp1
    have hp2 : p.2 = f p.1 := hup.symm.trans hcol
    have hmem : (p.1, f p.1) ∈ C := by
      rw [← hp2]
      exact hpC
    exact hf p.1 hmem
  exact ⟨h1, h1.trans Finset.card_image_le⟩

/-- Any collision-free cover of a `d`-wise surjective partition system (with `k ≥ 2`)
has size at least `d + 1`. -/
theorem soundness_collisionFree_of_dWiseSurjective (P : PartitionSystem U L k) (d : ℕ)
    (C : Finset (Fin L × Fin k)) (hk : 2 ≤ k) (hsurj : P.IsDWiseSurjective d)
    (hcov : P.IsCover C) (hcf : CollisionFree C) :
    d + 1 ≤ C.card := by
  exact (soundness_of_dWiseSurjective P d C hsurj hcov
    (not_hasFullPartition_of_collisionFree C hk hcf)).2

/-- Exact uncovered-set cardinality for `s ≤ d` parts from distinct partitions in a
`d`-wise balanced partition system. -/
theorem uncovered_card_of_dWiseBalanced [Fintype U] (P : PartitionSystem U L k) (d : ℕ)
    (hbal : P.IsDWiseBalanced d) (S : Finset (Fin L)) (hS : S.card ≤ d)
    (f : Fin L → Fin k) :
    (Finset.univ.filter fun u => ∀ i ∈ S, P i u ≠ f i).card * k ^ S.card =
      (k - 1) ^ S.card * Fintype.card U := by
  classical
  let A : Finset U := Finset.univ.filter fun u => ∀ i ∈ S, P i u ≠ f i
  let T : Finset (∀ i : S, Fin k) :=
    Fintype.piFinset fun i : S => (Finset.univ : Finset (Fin k)).erase (f i.1)
  let φ : U → (∀ i : S, Fin k) := fun u i => P i.1 u
  have hmaps : ∀ u ∈ A, φ u ∈ T := by
    intro u hu
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [T, Fintype.mem_piFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    intro i
    exact hu i.1 i.2
  have hcardA : A.card = ∑ g ∈ T, (A.filter fun u => φ u = g).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ g ∈ T, (A.filter fun u => φ u = g).card * k ^ S.card = Fintype.card U := by
    intro g hg
    simp only [T, Fintype.mem_piFinset, Finset.mem_erase, Finset.mem_univ, and_true] at hg
    let g' : Fin L → Fin k := fun i => if hi : i ∈ S then g ⟨i, hi⟩ else f i
    have hfilt : A.filter (fun u => φ u = g) =
        Finset.univ.filter (fun u => ∀ i ∈ S, P i u = g' i) := by
      ext u
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, rfl⟩ i hi
        simp only [φ, g', dite_eq_left hi]
      · intro h
        refine ⟨?_, ?_⟩
        · intro i hi
          rw [h i hi]
          simp only [g', dite_eq_left hi]
          exact hg ⟨i, hi⟩
        · funext ⟨i, hi⟩
          simpa only [φ, g', dite_eq_left hi] using h i hi
    rw [hfilt]
    exact hbal S hS g'
  have hcardT : T.card = (k - 1) ^ S.card := by
    simp only [T, Fintype.card_piFinset, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.prod_const, Fintype.card_coe]
  calc
    A.card * k ^ S.card
        = (∑ g ∈ T, (A.filter fun u => φ u = g).card) * k ^ S.card := by rw [hcardA]
    _ = ∑ g ∈ T, (A.filter fun u => φ u = g).card * k ^ S.card := by rw [Finset.sum_mul]
    _ = ∑ _g ∈ T, Fintype.card U := Finset.sum_congr rfl hfiber
    _ = T.card * Fintype.card U := by simp
    _ = (k - 1) ^ S.card * Fintype.card U := by rw [hcardT]

/-! ## Section 3: The Hypercube Partition System -/

/-- The hypercube partition system over `U = (Fin L → Fin k)`, where the `i`-th partition
classifies points by their `i`-th coordinate. -/
def hypercubePartition (L k : ℕ) : PartitionSystem (Fin L → Fin k) L k :=
  fun i x => x i

@[simp]
lemma hypercubePartition_apply (L k : ℕ) (i : Fin L) (x : Fin L → Fin k) :
    hypercubePartition L k i x = x i := by
  unfold hypercubePartition
  rfl

/-- The hypercube partition system is `L`-wise balanced. -/
theorem hypercubePartition_dWiseBalanced (L k : ℕ) :
    (hypercubePartition L k).IsDWiseBalanced L := by
  intro S _ f
  let e : {u : Fin L → Fin k // ∀ i ∈ S, u i = f i} ≃ ({i : Fin L // i ∈ Sᶜ} → Fin k) :=
    { toFun := fun u i => u.1 i.1
      invFun := fun g =>
        ⟨fun i => if h : i ∈ S then f i else g ⟨i, Finset.mem_compl.mpr h⟩,
          fun i hi => dite_eq_left hi⟩
      left_inv := fun u => by
        ext i
        by_cases h : i ∈ S
        · simp [h, u.2 i h]
        · simp [h]
      right_inv := fun g => by
        ext ⟨i, hi⟩
        have h : i ∉ S := Finset.mem_compl.mp hi
        simp [h] }
  have h1 : (Finset.univ.filter fun u : Fin L → Fin k => ∀ i ∈ S, u i = f i).card =
      k ^ Sᶜ.card := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe]
  change (Finset.univ.filter fun u : Fin L → Fin k => ∀ i ∈ S, u i = f i).card * k ^ S.card =
    Fintype.card (Fin L → Fin k)
  rw [h1, ← pow_add, Finset.card_compl_add_card, Fintype.card_fun]
  simp only [Fintype.card_fin]

/-- Every cover of the hypercube partition system contains a full partition. -/
theorem hypercubePartition_soundness (L k : ℕ) (C : Finset (Fin L × Fin k))
    (hcov : (hypercubePartition L k).IsCover C) :
    HasFullPartition C := by
  by_contra hnf
  simp only [HasFullPartition, not_exists, not_forall] at hnf
  choose x hx using hnf
  rcases hcov x with ⟨⟨i, j⟩, hijC, hijx⟩
  rw [hypercubePartition_apply] at hijx
  dsimp only at hijx
  rw [← hijx] at hijC
  exact hx i hijC

/-! ## Section 4: Explicit Reed-Solomon Partition Systems -/

section ReedSolomon

open Polynomial

variable {F : Type*}

/-- Evaluate the degree-`< d` polynomial represented by coefficient vector `p : Fin d → F`
at a field element `x : F`. -/
def evalCoeffs [Field F] {d : ℕ} (p : Fin d → F) (x : F) : F :=
  ∑ r : Fin d, p r * x ^ (r : ℕ)

/-- The Reed-Solomon partition system over degree-`< d` polynomials `Fin d → F`, using
distinct evaluation points `pts : Fin L ↪ F` and a bucket projection `bucket : F → Fin k`. -/
def reedSolomonPartition [Field F] {L k : ℕ} (pts : Fin L ↪ F) (bucket : F → Fin k) (d : ℕ) :
    PartitionSystem (Fin d → F) L k :=
  fun i p => bucket (evalCoeffs p (pts i))

@[simp]
lemma reedSolomonPartition_apply [Field F] {L k : ℕ} (pts : Fin L ↪ F) (bucket : F → Fin k)
    (d : ℕ) (i : Fin L) (p : Fin d → F) :
    reedSolomonPartition pts bucket d i p = bucket (evalCoeffs p (pts i)) := by
  unfold reedSolomonPartition
  rfl

/-- Lagrange interpolation for coefficient vectors `Fin d → F`: any target values on
at most `d` field points are realized by some polynomial of degree `< d`. -/
lemma exists_evalCoeffs_eq [Field F] (d : ℕ) (S : Finset F) (hS : S.card ≤ d)
    (y : F → F) :
    ∃ p : Fin d → F, ∀ x ∈ S, evalCoeffs p x = y x := by
  classical
  let q : F[X] := Lagrange.interpolate S id y
  refine ⟨fun r => q.coeff r, fun x hx => ?_⟩
  have hd : 0 < d := lt_of_lt_of_le (Finset.card_pos.mpr ⟨x, hx⟩) hS
  have hinj : Set.InjOn id (S : Set F) := fun _ _ _ _ h => h
  have hdeg : q.degree < S.card := Lagrange.degree_interpolate_lt y hinj
  have hnat : q.natDegree < d := by
    by_cases hq : q = 0
    · simpa [hq] using hd
    · exact (Polynomial.natDegree_lt_iff_degree_lt hq).mpr
        (lt_of_lt_of_le hdeg (Nat.cast_le.mpr hS))
  have heval : q.eval x = y x :=
    Lagrange.eval_interpolate_at_node y hinj hx
  rw [← heval, Polynomial.eval_eq_sum_range' hnat x, evalCoeffs]
  exact Fin.sum_univ_eq_sum_range (fun i => q.coeff i * x ^ i) d

/-- Exact fiber cardinality of evaluation of degree-`< d` polynomials on `S.card ≤ d` points. -/
lemma card_evalCoeffs_fiber [Field F] [Fintype F] [DecidableEq F] (d : ℕ) (S : Finset F)
    (hS : S.card ≤ d) (y : F → F) :
    (Finset.univ.filter fun p : Fin d → F => ∀ x ∈ S, evalCoeffs p x = y x).card *
        (Fintype.card F) ^ S.card =
      (Fintype.card F) ^ d := by
  let f : (Fin d → F) → (S → F) := fun p x => evalCoeffs p x.1
  have hadd : ∀ p q : Fin d → F, ∀ x : F,
      evalCoeffs (p + q) x = evalCoeffs p x + evalCoeffs q x := by
    intro p q x
    simp only [evalCoeffs, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hfiber_eq : ∀ g : S → F,
      (Finset.univ.filter fun p : Fin d → F => f p = g).card =
        (Finset.univ.filter fun p : Fin d → F => f p = 0).card := by
    intro g
    obtain ⟨p₀, hp₀⟩ := exists_evalCoeffs_eq d S hS
      (fun x => if hx : x ∈ S then g ⟨x, hx⟩ else 0)
    have hfp₀ : f p₀ = g := by
      funext x
      simpa [f, x.2] using hp₀ x.1 x.2
    refine (Finset.card_bij (fun p _ => p + p₀) ?_ ?_ ?_).symm
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      funext x
      have h1 : evalCoeffs p x.1 = 0 := congrFun hp x
      have h2 : evalCoeffs p₀ x.1 = g x := congrFun hfp₀ x
      simp only [f, hadd, h1, h2, zero_add]
    · intro p₁ _ p₂ _ h
      exact add_right_cancel h
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨q - p₀, ?_, sub_add_cancel q p₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      funext x
      have h1 : evalCoeffs (q - p₀) x.1 + evalCoeffs p₀ x.1 = evalCoeffs q x.1 := by
        rw [← hadd, sub_add_cancel]
      have h2 : evalCoeffs p₀ x.1 = g x := congrFun hfp₀ x
      have h3 : evalCoeffs q x.1 = g x := congrFun hq x
      simp only [f, Pi.zero_apply]
      rw [h2, h3] at h1
      exact add_right_cancel (h1.trans (zero_add (g x)).symm)
  have hsum : (Finset.univ : Finset (Fin d → F)).card =
      ∑ g : S → F, (Finset.univ.filter fun p : Fin d → F => f p = g).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hker : (Finset.univ.filter fun p : Fin d → F => f p = 0).card *
      (Fintype.card F) ^ S.card = (Fintype.card F) ^ d := by
    have h1 : ∑ g : S → F, (Finset.univ.filter fun p : Fin d → F => f p = g).card =
        Fintype.card (S → F) * (Finset.univ.filter fun p : Fin d → F => f p = 0).card := by
      simp [hfiber_eq]
    rw [h1, Fintype.card_fun, Fintype.card_coe] at hsum
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsum
    rw [mul_comm]
    exact hsum.symm
  have hfilter : (Finset.univ.filter fun p : Fin d → F => ∀ x ∈ S, evalCoeffs p x = y x) =
      (Finset.univ.filter fun p : Fin d → F => f p = fun x => y x.1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, f, Subtype.forall]
  rw [hfilter, hfiber_eq, hker]

/-- When `bucket` is surjective, the Reed-Solomon partition system is `d`-wise surjective. -/
theorem reedSolomonPartition_dWiseSurjective [Field F] {L k : ℕ}
    (pts : Fin L ↪ F) (bucket : F → Fin k) (d : ℕ) (hbucket : Function.Surjective bucket) :
    (reedSolomonPartition pts bucket d).IsDWiseSurjective d := by
  classical
  intro S hS f
  let y : F → F := fun x =>
    if h : ∃ j : Fin L, pts j = x then Classical.choose (hbucket (f h.choose)) else 0
  obtain ⟨p, hp⟩ := exists_evalCoeffs_eq d (S.image pts) (Finset.card_image_le.trans hS) y
  refine ⟨p, fun i hi => ?_⟩
  rw [reedSolomonPartition_apply, hp (pts i) (Finset.mem_image_of_mem pts hi)]
  have hex : ∃ j : Fin L, pts j = pts i := ⟨i, rfl⟩
  simp only [y, dite_eq_left hex]
  rw [pts.injective hex.choose_spec]
  exact Classical.choose_spec (hbucket (f i))

/-- When `bucket` has uniform fiber sizes (`|bucket⁻¹(j)| * k = |F|`), the Reed-Solomon
partition system is `d`-wise balanced. -/
theorem reedSolomonPartition_dWiseBalanced [Field F] [Fintype F] {L k : ℕ}
    (pts : Fin L ↪ F) (bucket : F → Fin k) (d : ℕ)
    (hbal : ∀ j : Fin k, (Finset.univ.filter fun y : F => bucket y = j).card * k =
      Fintype.card F) :
    (reedSolomonPartition pts bucket d).IsDWiseBalanced d := by
  classical
  intro S hS f
  simp only [reedSolomonPartition_apply, Fintype.card_fun, Fintype.card_fin]
  let Y : Finset (S → F) :=
    Fintype.piFinset fun i : S => Finset.univ.filter fun y : F => bucket y = f i.1
  let φ : (Fin d → F) → (S → F) := fun p i => evalCoeffs p (pts i.1)
  let A : Finset (Fin d → F) :=
    Finset.univ.filter fun p : Fin d → F => ∀ i ∈ S, bucket (evalCoeffs p (pts i)) = f i
  have hY : Y.card * k ^ S.card = (Fintype.card F) ^ S.card := by
    calc Y.card * k ^ S.card
        = (∏ i : S, (Finset.univ.filter fun y : F => bucket y = f i.1).card) *
            ∏ _i : S, k := by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      _ = ∏ i : S, ((Finset.univ.filter fun y : F => bucket y = f i.1).card * k) := by
          rw [← Finset.prod_mul_distrib]
      _ = ∏ _i : S, Fintype.card F := by
          exact Finset.prod_congr rfl fun i _ => hbal (f i.1)
      _ = (Fintype.card F) ^ S.card := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hA : A.card = ∑ g ∈ Y, (Finset.univ.filter fun p : Fin d → F => φ p = g).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := Y)]
    · refine Finset.sum_congr rfl fun g hg => ?_
      congr 1
      ext p
      simp only [A, Y, φ, Finset.mem_filter, Finset.mem_univ, true_and,
          Fintype.mem_piFinset] at hg ⊢
      refine ⟨fun h => h.2, fun h => ⟨fun i hi => ?_, h⟩⟩
      have := hg ⟨i, hi⟩
      rwa [← congrFun h ⟨i, hi⟩] at this
    · intro p hp
      simp only [A, Y, φ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset] at hp ⊢
      exact fun i => hp i.1 i.2
  have hfiber : ∀ g : S → F,
      (Finset.univ.filter fun p : Fin d → F => φ p = g).card * (Fintype.card F) ^ S.card =
        (Fintype.card F) ^ d := by
    intro g
    classical
    let T : Finset F := S.image pts
    have hTcard : T.card = S.card := Finset.card_image_of_injective S pts.injective
    have hT : T.card ≤ d := hTcard ▸ hS
    let y : F → F := fun x => if h : ∃ i : S, pts i.1 = x then g h.choose else 0
    have hy : ∀ i : S, y (pts i.1) = g i := by
      intro i
      have hex : ∃ j : S, pts j.1 = pts i.1 := ⟨i, rfl⟩
      simp only [y, dite_eq_left hex]
      congr 1
      exact Subtype.ext (pts.injective hex.choose_spec)
    have hfilt : (Finset.univ.filter fun p : Fin d → F => φ p = g) =
        Finset.univ.filter fun p : Fin d → F => ∀ x ∈ T, evalCoeffs p x = y x := by
      ext p
      simp only [φ, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      constructor
      · intro h i hi
        rw [hy ⟨i, hi⟩]
        exact congrFun h ⟨i, hi⟩
      · intro h
        funext i
        rw [← hy i]
        exact h i.1 i.2
    rw [hfilt, ← hTcard]
    exact card_evalCoeffs_fiber d T hT y
  have hq : (Fintype.card F) ^ S.card ≠ 0 := pow_ne_zero _ Fintype.card_ne_zero
  apply mul_right_cancel₀ hq
  calc A.card * k ^ S.card * (Fintype.card F) ^ S.card
      = (A.card * (Fintype.card F) ^ S.card) * k ^ S.card := by ring
    _ = (∑ g ∈ Y, (Finset.univ.filter fun p : Fin d → F => φ p = g).card *
          (Fintype.card F) ^ S.card) * k ^ S.card := by
        rw [hA, Finset.sum_mul]
    _ = (∑ _g ∈ Y, (Fintype.card F) ^ d) * k ^ S.card := by
        congr 1
        exact Finset.sum_congr rfl fun g _ => hfiber g
    _ = (Y.card * k ^ S.card) * (Fintype.card F) ^ d := by
        rw [Finset.sum_const, smul_eq_mul]
        ring
    _ = (Fintype.card F) ^ d * (Fintype.card F) ^ S.card := by
        rw [hY]
        ring

/-- Low-collision (Reed-Solomon distance) bound: two distinct degree-`< d` polynomials
agree on at most `d - 1` evaluation points. -/
theorem reedSolomonPartition_low_agreement [Field F] [DecidableEq F] {L : ℕ}
    (d : ℕ) (pts : Fin L ↪ F) (p q : Fin d → F) (hne : p ≠ q) :
    (Finset.univ.filter fun i : Fin L =>
      evalCoeffs p (pts i) = evalCoeffs q (pts i)).card ≤ d - 1 := by
  let P : Polynomial F :=
    (∑ r : Fin d, C (p r) * X ^ (r : ℕ)) - (∑ r : Fin d, C (q r) * X ^ (r : ℕ))
  have hcoeff : ∀ n : ℕ, P.coeff n =
      (∑ r : Fin d, if n = (r : ℕ) then p r else 0) -
      (∑ r : Fin d, if n = (r : ℕ) then q r else 0) := by
    intro n
    simp [P]
  have hsum_eq : ∀ (f : Fin d → F) (r : Fin d),
      (∑ r' : Fin d, if (r : ℕ) = (r' : ℕ) then f r' else 0) = f r := by
    intro f r
    rw [Finset.sum_eq_single r]
    · simp
    · intro r' _ hr'
      simp [Fin.val_ne_of_ne hr'.symm]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hne
    funext r
    have h1 := hcoeff r
    rw [h0, Polynomial.coeff_zero, hsum_eq p r, hsum_eq q r] at h1
    exact sub_eq_zero.mp h1.symm
  have hP_deg : P.natDegree ≤ d - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hcoeff n]
    have hzero : ∀ (f : Fin d → F), (∑ r : Fin d, if n = (r : ℕ) then f r else 0) = 0 := by
      intro f
      apply Finset.sum_eq_zero
      intro r _
      have hne_nr : n ≠ (r : ℕ) := by omega
      simp [hne_nr]
    rw [hzero p, hzero q, sub_self]
  have heval_sum : ∀ (f : Fin d → F) (x : F),
      Polynomial.eval x (∑ r : Fin d, C (f r) * X ^ (r : ℕ)) = evalCoeffs f x := by
    intro f x
    unfold evalCoeffs
    suffices ∀ s : Finset (Fin d),
        Polynomial.eval x (∑ r ∈ s, C (f r) * X ^ (r : ℕ)) = ∑ r ∈ s, f r * x ^ (r : ℕ) from
      this Finset.univ
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Polynomial.eval_add, ih]
      simp
  let S := Finset.univ.filter fun i : Fin L =>
    evalCoeffs p (pts i) = evalCoeffs q (pts i)
  have hsub : S.image pts ⊆ P.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, heval_sum]
    exact sub_eq_zero.mpr hi
  calc S.card
      = (S.image pts).card := (Finset.card_image_of_injective S pts.injective).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ d - 1 := hP_deg

/-- Explicit polynomial-size construction over a prime field `ZMod p`: for any `L`, `k ≥ 2`,
and `d`, there exists a prime `p ≥ max (max L k) d` and a `d`-wise surjective
`(p^d, L, k)`-partition system over `Fin d → ZMod p`. -/
theorem exists_explicit_partitionSystem (L k d : ℕ) (hk : 2 ≤ k) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      max (max L k) d ≤ p ∧
      ∃ P : PartitionSystem (Fin d → ZMod p) L k, P.IsDWiseSurjective d := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max (max L k) d)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hLp : L ≤ p := le_trans (le_trans (le_max_left L k) (le_max_left _ d)) hp_ge
  have hkp : k ≤ p := le_trans (le_trans (le_max_right L k) (le_max_left _ d)) hp_ge
  let pts : Fin L ↪ ZMod p :=
    ⟨fun i => (i.val : ZMod p), fun i j hij => by
      apply Fin.ext
      have hi : i.val < p := lt_of_lt_of_le i.isLt hLp
      have hj : j.val < p := lt_of_lt_of_le j.isLt hLp
      have hval := congrArg ZMod.val hij
      rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval⟩
  let bucket : ZMod p → Fin k := fun x => ⟨x.val % k, Nat.mod_lt _ (by omega)⟩
  have hbucket : Function.Surjective bucket := fun j => by
    refine ⟨(j.val : ZMod p), Fin.ext ?_⟩
    change ((j.val : ZMod p).val % k) = j.val
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hkp), Nat.mod_eq_of_lt j.isLt]
  exact ⟨p, ⟨hp_prime⟩, hp_ge, reedSolomonPartition pts bucket d,
    reedSolomonPartition_dWiseSurjective pts bucket d hbucket⟩

end ReedSolomon

end PartitionSystem

/-! ## Section 5: Multi-Prover Set-Cover Gadget -/

section SetCoverGadget

variable {Q₁ Q₂ A₁ U : Type*} {L k : ℕ}

/-- The Set-Cover gadget set associated with Prover-1 question-answer pair `(q₁, a₁)`:
it covers `(q₂, qs, u)` whenever `qs j = q₁` and `u` lies in part `j` of partition
`π q₁ q₂ a₁`. -/
def gadgetSet [Fintype Q₁] [Fintype Q₂] [Fintype U] [DecidableEq Q₁]
    (π : Q₁ → Q₂ → A₁ → Fin L) (PS : PartitionSystem U L k)
    (q₁ : Q₁) (a₁ : A₁) : Finset (Q₂ × (Fin k → Q₁) × U) :=
  Finset.univ.filter fun x =>
    ∃ j : Fin k, x.2.1 j = q₁ ∧ PS (π q₁ x.1 a₁) x.2.2 = j

lemma mem_gadgetSet_iff [Fintype Q₁] [Fintype Q₂] [Fintype U] [DecidableEq Q₁]
    (π : Q₁ → Q₂ → A₁ → Fin L) (PS : PartitionSystem U L k)
    (q₁ : Q₁) (a₁ : A₁) (x : Q₂ × (Fin k → Q₁) × U) :
    x ∈ gadgetSet π PS q₁ a₁ ↔
      ∃ j : Fin k, x.2.1 j = q₁ ∧ x.2.2 ∈ PS.part (π q₁ x.1 a₁) j := by
  simp [gadgetSet]

/-- A sub-family `C ⊆ Q₁ × A₁` is a valid Set Cover of the multi-prover gadget universe. -/
def IsGadgetCover [Fintype Q₁] [Fintype Q₂] [Fintype U] [DecidableEq Q₁]
    (π : Q₁ → Q₂ → A₁ → Fin L) (PS : PartitionSystem U L k)
    (C : Finset (Q₁ × A₁)) : Prop :=
  ∀ x : Q₂ × (Fin k → Q₁) × U, ∃ p ∈ C, x ∈ gadgetSet π PS p.1 p.2

/-- Uniform projection-game agreement probability for deterministic strategies `f₁, f₂`. -/
noncomputable def projAgreement [Fintype Q₁] [Fintype Q₂]
    (π : Q₁ → Q₂ → A₁ → Fin L) (f₁ : Q₁ → A₁) (f₂ : Q₂ → Fin L) : ℝ :=
  ((Finset.univ.filter fun q : Q₁ × Q₂ => π q.1 q.2 (f₁ q.1) = f₂ q.2).card : ℝ) /
    ((Fintype.card Q₁ * Fintype.card Q₂ : ℕ) : ℝ)

/-- Completeness of the Set-Cover gadget: a perfectly consistent strategy pair yields
a cover of size `|Q₁|`. -/
theorem setCoverGadget_completeness [Fintype Q₁] [Fintype Q₂] [Fintype U]
    [DecidableEq Q₁] [Nonempty Q₁] [Nonempty Q₂]
    (π : Q₁ → Q₂ → A₁ → Fin L) (PS : PartitionSystem U L k)
    (f₁ : Q₁ → A₁) (f₂ : Q₂ → Fin L) (hperf : projAgreement π f₁ f₂ = 1) :
    ∃ C : Finset (Q₁ × A₁), IsGadgetCover π PS C ∧ C.card = Fintype.card Q₁ := by
  classical
  unfold projAgreement at hperf
  have hpos : (0 : ℝ) < ((Fintype.card Q₁ * Fintype.card Q₂ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  have hcard_real :
      ((Finset.univ.filter fun q : Q₁ × Q₂ => π q.1 q.2 (f₁ q.1) = f₂ q.2).card : ℝ) =
        ((Fintype.card Q₁ * Fintype.card Q₂ : ℕ) : ℝ) :=
    (div_eq_one_iff_eq hpos.ne').mp hperf
  have hcard :
      (Finset.univ.filter fun q : Q₁ × Q₂ => π q.1 q.2 (f₁ q.1) = f₂ q.2).card =
        (Finset.univ : Finset (Q₁ × Q₂)).card := by
    rw [Finset.card_univ, Fintype.card_prod]
    exact Nat.cast_injective hcard_real
  have hfilt :
      (Finset.univ.filter fun q : Q₁ × Q₂ => π q.1 q.2 (f₁ q.1) = f₂ q.2) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
  have hall : ∀ q₁ q₂, π q₁ q₂ (f₁ q₁) = f₂ q₂ := by
    intro q₁ q₂
    have hmem :
        (q₁, q₂) ∈ Finset.univ.filter (fun q : Q₁ × Q₂ => π q.1 q.2 (f₁ q.1) = f₂ q.2) :=
      hfilt.symm ▸ Finset.mem_univ (q₁, q₂)
    exact (Finset.mem_filter.mp hmem).2
  refine ⟨Finset.univ.image (fun q₁ : Q₁ => (q₁, f₁ q₁)), ?_, ?_⟩
  · rintro ⟨q₂, qs, u⟩
    refine ⟨(qs (PS (f₂ q₂) u), f₁ (qs (PS (f₂ q₂) u))), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨qs (PS (f₂ q₂) u), Finset.mem_univ _, rfl⟩
    · simp only [mem_gadgetSet_iff, PartitionSystem.mem_part_iff]
      refine ⟨PS (f₂ q₂) u, rfl, ?_⟩
      rw [hall]
  · rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_univ]

/-- Markov bound on the fraction of `k`-tuples `qs : Fin k → Q₁` whose total cover weight
is at most `d`. -/
lemma good_tuples_card_bound [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁]
    [Nonempty Q₁] [Nonempty Q₂]
    (C : Finset (Q₁ × A₁)) (c : ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hC : (C.card : ℝ) ≤ c * Fintype.card Q₁) :
    (1 - c * (k : ℝ) / (d : ℝ)) * ((Fintype.card Q₂ * (Fintype.card Q₁) ^ k : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun x : Q₂ × (Fin k → Q₁) =>
        ∑ j : Fin k, (C.filter fun p => p.1 = x.2 j).card ≤ d).card : ℝ) := by
  classical
  let w : Q₂ × (Fin k → Q₁) → ℕ := fun x =>
    ∑ j : Fin k, (C.filter fun p => p.1 = x.2 j).card
  let good : Finset (Q₂ × (Fin k → Q₁)) := Finset.univ.filter fun x => w x ≤ d
  let bad : Finset (Q₂ × (Fin k → Q₁)) := Finset.univ.filter fun x => ¬ w x ≤ d
  have hfiber : ∀ (j : Fin k) (q₁ : Q₁),
      (Finset.univ.filter fun qs : Fin k → Q₁ => qs j = q₁).card * Fintype.card Q₁ =
        (Fintype.card Q₁) ^ k := by
    intro j q₁
    have e : {qs : Fin k → Q₁ // qs j = q₁} × Q₁ ≃ (Fin k → Q₁) :=
      { toFun := fun ⟨⟨qs, _⟩, q⟩ => Function.update qs j q
        invFun := fun qs => (⟨Function.update qs j q₁, Function.update_self j q₁ qs⟩, qs j)
        left_inv := by
          rintro ⟨⟨qs, hqs⟩, q⟩
          ext i
          · by_cases hi : i = j
            · subst hi; simp [hqs]
            · simp [Function.update_of_ne hi]
          · simp
        right_inv := by
          intro qs
          ext i
          by_cases hi : i = j
          · subst hi; simp
          · simp [Function.update_of_ne hi] }
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin] at hcard
    exact hcard
  have hsum : (∑ x : Q₂ × (Fin k → Q₁), w x) * Fintype.card Q₁ =
      Fintype.card Q₂ * k * C.card * (Fintype.card Q₁) ^ k := by
    have h1 : ∑ x : Q₂ × (Fin k → Q₁), w x =
        Fintype.card Q₂ * ∑ j : Fin k, ∑ p ∈ C,
          (Finset.univ.filter fun qs : Fin k → Q₁ => qs j = p.1).card := by
      simp only [w, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [eq_comm]
    rw [h1, mul_assoc, Finset.sum_mul]
    have h2 : ∑ j : Fin k,
        (∑ p ∈ C, (Finset.univ.filter fun qs : Fin k → Q₁ => qs j = p.1).card) *
          Fintype.card Q₁ = k * C.card * (Fintype.card Q₁) ^ k := by
      simp_rw [Finset.sum_mul, hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      ring
    rw [h2]
    ring
  have hpart : good.card + bad.card = Fintype.card Q₂ * (Fintype.card Q₁) ^ k := by
    rw [← Finset.card_union_of_disjoint]
    · have hunion : good ∪ bad = Finset.univ := by
        ext x
        simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact Classical.em _
      rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [good, bad, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hx2 hx1
  have hmarkov : bad.card * d ≤ ∑ x : Q₂ × (Fin k → Q₁), w x := by
    calc bad.card * d
        = ∑ _x ∈ bad, d := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ bad, w x := Finset.sum_le_sum fun x hx => by
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
          exact le_of_lt hx
      _ ≤ ∑ x : Q₂ × (Fin k → Q₁), w x :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hbad_nat : bad.card * d * Fintype.card Q₁ ≤
      Fintype.card Q₂ * k * C.card * (Fintype.card Q₁) ^ k := by
    calc bad.card * d * Fintype.card Q₁
        ≤ (∑ x : Q₂ × (Fin k → Q₁), w x) * Fintype.card Q₁ :=
          Nat.mul_le_mul_right _ hmarkov
      _ = Fintype.card Q₂ * k * C.card * (Fintype.card Q₁) ^ k := hsum
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hQ1 : (0 : ℝ) < (Fintype.card Q₁ : ℝ) := by exact_mod_cast Fintype.card_pos (α := Q₁)
  have hbad_real : (bad.card : ℝ) * (d : ℝ) * (Fintype.card Q₁ : ℝ) ≤
      (Fintype.card Q₂ : ℝ) * (k : ℝ) * (C.card : ℝ) * (Fintype.card Q₁ : ℝ) ^ k := by
    exact_mod_cast hbad_nat
  have hbad_c : (bad.card : ℝ) * (d : ℝ) * (Fintype.card Q₁ : ℝ) ≤
      c * (k : ℝ) * ((Fintype.card Q₂ : ℝ) * (Fintype.card Q₁ : ℝ) ^ k) *
        (Fintype.card Q₁ : ℝ) := by
    calc (bad.card : ℝ) * (d : ℝ) * (Fintype.card Q₁ : ℝ)
        ≤ (Fintype.card Q₂ : ℝ) * (k : ℝ) * (C.card : ℝ) * (Fintype.card Q₁ : ℝ) ^ k :=
          hbad_real
      _ ≤ (Fintype.card Q₂ : ℝ) * (k : ℝ) * (c * (Fintype.card Q₁ : ℝ)) *
            (Fintype.card Q₁ : ℝ) ^ k := by
          gcongr
      _ = c * (k : ℝ) * ((Fintype.card Q₂ : ℝ) * (Fintype.card Q₁ : ℝ) ^ k) *
            (Fintype.card Q₁ : ℝ) := by
          ring
  have hbad_d : (bad.card : ℝ) * (d : ℝ) ≤
      c * (k : ℝ) * ((Fintype.card Q₂ : ℝ) * (Fintype.card Q₁ : ℝ) ^ k) :=
    le_of_mul_le_mul_right hbad_c hQ1
  have hbad_le : (bad.card : ℝ) ≤
      c * (k : ℝ) / (d : ℝ) * ((Fintype.card Q₂ : ℝ) * (Fintype.card Q₁ : ℝ) ^ k) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd']
    exact hbad_d
  have hpart_real : (good.card : ℝ) + (bad.card : ℝ) =
      (Fintype.card Q₂ : ℝ) * (Fintype.card Q₁ : ℝ) ^ k := by
    exact_mod_cast hpart
  change (1 - c * (k : ℝ) / (d : ℝ)) * ((Fintype.card Q₂ * (Fintype.card Q₁) ^ k : ℕ) : ℝ) ≤
    (good.card : ℝ)
  push_cast
  linarith

/-- On every low-weight tuple `(q₂, qs)`, a cover of a `d`-wise surjective partition system
induces a full partition `i : Fin L` consistent across all `k` coordinates. -/
lemma inducedSubCover_hasFullPartition [Fintype Q₁] [Fintype Q₂] [Fintype U] [DecidableEq Q₁]
    (π : Q₁ → Q₂ → A₁ → Fin L)
    (PS : PartitionSystem U L k) (C : Finset (Q₁ × A₁)) (d : ℕ)
    (hsurj : PS.IsDWiseSurjective d) (hcov : IsGadgetCover π PS C)
    (q₂ : Q₂) (qs : Fin k → Q₁)
    (hwt : ∑ j : Fin k, (C.filter fun p => p.1 = qs j).card ≤ d) :
    ∃ i : Fin L, ∀ j : Fin k, ∃ a₁ : A₁, (qs j, a₁) ∈ C ∧ π (qs j) q₂ a₁ = i := by
  classical
  let C_loc : Finset (Fin L × Fin k) :=
    Finset.univ.biUnion fun j : Fin k =>
      (C.filter fun p => p.1 = qs j).image fun p => (π (qs j) q₂ p.2, j)
  have hcard : C_loc.card ≤ d := by
    calc C_loc.card
        ≤ ∑ j : Fin k,
            ((C.filter fun p => p.1 = qs j).image fun p => (π (qs j) q₂ p.2, j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j : Fin k, (C.filter fun p => p.1 = qs j).card :=
          Finset.sum_le_sum fun j _ => Finset.card_image_le
      _ ≤ d := hwt
  have hloc_cov : PS.IsCover C_loc := by
    intro u
    obtain ⟨p, hpC, hmem⟩ := hcov (q₂, qs, u)
    simp only [mem_gadgetSet_iff, PartitionSystem.mem_part_iff] at hmem
    obtain ⟨j, hjq, hu⟩ := hmem
    refine ⟨(π (qs j) q₂ p.2, j), ?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
      refine Finset.mem_image.mpr ⟨p, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨hpC, hjq.symm⟩
    · rwa [hjq]
  have hfull : PartitionSystem.HasFullPartition C_loc := by
    by_contra hnf
    have hle := (PS.soundness_of_dWiseSurjective d C_loc hsurj hloc_cov hnf).2
    omega
  obtain ⟨i, hi⟩ := hfull
  refine ⟨i, fun j => ?_⟩
  obtain ⟨j', _, hmem⟩ := Finset.mem_biUnion.mp (hi j)
  obtain ⟨⟨q₁, a₁⟩, hp, hpeq⟩ := Finset.mem_image.mp hmem
  obtain ⟨hpC, hp1⟩ := Finset.mem_filter.mp hp
  have hjj : j' = j := congrArg Prod.snd hpeq
  subst hjj
  subst hp1
  exact ⟨a₁, hpC, congrArg Prod.fst hpeq⟩

/-- Pairwise collision probability of `f₁` under uniform `(q₂, q₁, q₁')` is bounded above
by the projection-game agreement of `f₁` with a best-response strategy `f₂`. -/
lemma collision_le_best_agreement [Fintype Q₁] [Fintype Q₂]
    [Nonempty Q₁] [Nonempty Q₂] [Nonempty (Fin L)]
    (π : Q₁ → Q₂ → A₁ → Fin L) (f₁ : Q₁ → A₁) :
    ∃ f₂ : Q₂ → Fin L,
      ((Finset.univ.filter fun x : Q₂ × Q₁ × Q₁ =>
          π x.2.1 x.1 (f₁ x.2.1) = π x.2.2 x.1 (f₁ x.2.2)).card : ℝ) /
        ((Fintype.card Q₂ * Fintype.card Q₁ * Fintype.card Q₁ : ℕ) : ℝ) ≤
      projAgreement π f₁ f₂ := by
  let c : Q₂ → Fin L → ℕ := fun q₂ b =>
    (Finset.univ.filter fun q₁ : Q₁ => π q₁ q₂ (f₁ q₁) = b).card
  have hex : ∀ q₂ : Q₂, ∃ b : Fin L, ∀ b' : Fin L, c q₂ b' ≤ c q₂ b := by
    intro q₂
    obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ (c q₂) Finset.univ_nonempty
    exact ⟨b, fun b' => hb b' (Finset.mem_univ _)⟩
  choose f₂ hf₂ using hex
  refine ⟨f₂, ?_⟩
  have h1 :
      (Finset.univ.filter fun x : Q₂ × Q₁ × Q₁ =>
        π x.2.1 x.1 (f₁ x.2.1) = π x.2.2 x.1 (f₁ x.2.2)).card =
      ∑ q₂ : Q₂, ∑ q₁ : Q₁, c q₂ (π q₁ q₂ (f₁ q₁)) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    simp only [c, Finset.card_filter, eq_comm]
  have h2 :
      (Finset.univ.filter fun q : Q₁ × Q₂ => π q.1 q.2 (f₁ q.1) = f₂ q.2).card =
      ∑ q₂ : Q₂, c q₂ (f₂ q₂) := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    simp only [c, Finset.card_filter]
  have hnat :
      (Finset.univ.filter fun x : Q₂ × Q₁ × Q₁ =>
        π x.2.1 x.1 (f₁ x.2.1) = π x.2.2 x.1 (f₁ x.2.2)).card ≤
      Fintype.card Q₁ *
        (Finset.univ.filter fun q : Q₁ × Q₂ => π q.1 q.2 (f₁ q.1) = f₂ q.2).card := by
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun q₂ _ => ?_
    calc
      ∑ q₁ : Q₁, c q₂ (π q₁ q₂ (f₁ q₁))
          ≤ ∑ _q₁ : Q₁, c q₂ (f₂ q₂) := Finset.sum_le_sum fun q₁ _ => hf₂ q₂ _
      _ = Fintype.card Q₁ * c q₂ (f₂ q₂) := by simp
  have hreal :
      ((Finset.univ.filter fun x : Q₂ × Q₁ × Q₁ =>
        π x.2.1 x.1 (f₁ x.2.1) = π x.2.2 x.1 (f₁ x.2.2)).card : ℝ) ≤
      (Fintype.card Q₁ : ℝ) *
        ((Finset.univ.filter fun q : Q₁ × Q₂ => π q.1 q.2 (f₁ q.1) = f₂ q.2).card : ℝ) := by
    exact_mod_cast hnat
  have hQ₁ : (0 : ℝ) < Fintype.card Q₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hQ₂ : (0 : ℝ) < Fintype.card Q₂ := Nat.cast_pos.mpr Fintype.card_pos
  rw [projAgreement]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    ((Finset.univ.filter fun x : Q₂ × Q₁ × Q₁ =>
        π x.2.1 x.1 (f₁ x.2.1) = π x.2.2 x.1 (f₁ x.2.2)).card : ℝ) *
        ((Fintype.card Q₁ : ℝ) * (Fintype.card Q₂ : ℝ))
      ≤ ((Fintype.card Q₁ : ℝ) *
          ((Finset.univ.filter fun q : Q₁ × Q₂ => π q.1 q.2 (f₁ q.1) = f₂ q.2).card : ℝ)) *
          ((Fintype.card Q₁ : ℝ) * (Fintype.card Q₂ : ℝ)) := by
        gcongr
    _ = ((Finset.univ.filter fun q : Q₁ × Q₂ => π q.1 q.2 (f₁ q.1) = f₂ q.2).card : ℝ) *
          ((Fintype.card Q₂ : ℝ) * (Fintype.card Q₁ : ℝ) * (Fintype.card Q₁ : ℝ)) := by
        ring

/-- Helper counting lemma for independent coordinate sampling over a finite dependent product. -/
lemma card_pi_agree_ge [Fintype Q₁] [DecidableEq Q₁]
    (A : Q₁ → Finset A₁)
    (π : Q₁ → Q₂ → A₁ → Fin L) (q₂ : Q₂) (q₁ q₁' : Q₁)
    (a₀ a₁ : A₁) (d : ℕ) (hd : 1 ≤ d)
    (ha₀ : a₀ ∈ A q₁) (ha₁ : a₁ ∈ A q₁')
    (hcard₀ : (A q₁).card ≤ d) (hcard₁ : (A q₁').card ≤ d)
    (heq : π q₁ q₂ a₀ = π q₁' q₂ a₁) :
    ((Fintype.card (∀ q : Q₁, {a : A₁ // a ∈ A q}) : ℝ)) / ((d : ℝ) ^ 2) ≤
      ((Finset.univ.filter fun f : ∀ q : Q₁, {a : A₁ // a ∈ A q} =>
        π q₁ q₂ (f q₁).1 = π q₁' q₂ (f q₁').1).card : ℝ) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  rw [div_le_iff₀ hd_pos]
  norm_cast
  by_cases hq : q₁ = q₁'
  · subst hq
    have hfilt : (Finset.univ.filter fun f : ∀ q : Q₁, {a : A₁ // a ∈ A q} =>
        π q₁ q₂ (f q₁).1 = π q₁ q₂ (f q₁).1) = Finset.univ := by
      ext f
      simp
    rw [hfilt, Finset.card_univ]
    have hd1 : 1 ≤ d ^ 2 := by nlinarith
    exact Nat.le_mul_of_pos_right _ (by omega)
  · let F := ∀ q : Q₁, {a : A₁ // a ∈ A q}
    let S : Finset F := Finset.univ.filter fun f : F =>
      f q₁ = ⟨a₀, ha₀⟩ ∧ f q₁' = ⟨a₁, ha₁⟩
    have hsub : S ⊆ Finset.univ.filter fun f : F =>
        π q₁ q₂ (f q₁).1 = π q₁' q₂ (f q₁').1 := by
      intro f hf
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      rw [hf.1, hf.2]
      exact heq
    let φ : S × {a : A₁ // a ∈ A q₁} × {a : A₁ // a ∈ A q₁'} → F :=
      fun ⟨f, x, y⟩ q =>
        if h1 : q = q₁ then h1 ▸ x
        else if h2 : q = q₁' then h2 ▸ y
        else f.1 q
    have hsurj : Function.Surjective φ := by
      intro g
      let f : F := fun q =>
        if h1 : q = q₁ then h1 ▸ ⟨a₀, ha₀⟩
        else if h2 : q = q₁' then h2 ▸ ⟨a₁, ha₁⟩
        else g q
      have hf : f ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, f]
        refine ⟨by simp, ?_⟩
        simp [Ne.symm hq]
      refine ⟨⟨⟨f, hf⟩, g q₁, g q₁'⟩, ?_⟩
      funext q
      dsimp only [φ]
      split_ifs with h1 h2
      · subst h1; rfl
      · subst h2; rfl
      · simp [f, h1, h2]
    have hcard : Fintype.card F ≤ S.card * ((A q₁).card * (A q₁').card) := by
      have hle := Fintype.card_le_of_surjective φ hsurj
      simpa only [Fintype.card_prod, Fintype.card_coe] using hle
    calc Fintype.card F
        ≤ S.card * ((A q₁).card * (A q₁').card) := hcard
      _ ≤ (Finset.univ.filter fun f : F =>
            π q₁ q₂ (f q₁).1 = π q₁' q₂ (f q₁').1).card * (d * d) :=
          Nat.mul_le_mul (Finset.card_le_card hsub) (Nat.mul_le_mul hcard₀ hcard₁)
      _ = (Finset.univ.filter fun f : F =>
            π q₁ q₂ (f q₁).1 = π q₁' q₂ (f q₁').1).card * d ^ 2 := by
          rw [sq]

/-- Soundness of the multi-prover Set-Cover gadget: any Set Cover `C` of size at most
`c * |Q₁|` yields a projection-game strategy pair achieving agreement at least
`(1 - c * k / d) / d²`. -/
theorem setCoverGadget_soundness [Fintype Q₁] [Fintype Q₂] [Fintype U] [DecidableEq Q₁]
    [Nonempty Q₁] [Nonempty Q₂] [Nonempty A₁]
    (π : Q₁ → Q₂ → A₁ → Fin L) (PS : PartitionSystem U L k)
    (C : Finset (Q₁ × A₁)) (c : ℝ) (d : ℕ)
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hsurj : PS.IsDWiseSurjective d) (hcov : IsGadgetCover π PS C)
    (hC : (C.card : ℝ) ≤ c * Fintype.card Q₁) :
    ∃ (f₁ : Q₁ → A₁) (f₂ : Q₂ → Fin L),
      (1 - c * (k : ℝ) / (d : ℝ)) / ((d : ℝ) ^ 2) ≤ projAgreement π f₁ f₂ := by
  classical
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  let j₀ : Fin k := ⟨0, by omega⟩
  let j₁ : Fin k := ⟨1, by omega⟩
  -- Define nonempty candidate answer sets A q for each q : Q₁
  let Cq : Q₁ → Finset A₁ := fun q => (C.filter fun p => p.1 = q).image Prod.snd
  let A : Q₁ → Finset A₁ := fun q =>
    if (Cq q).Nonempty then Cq q else {Classical.arbitrary A₁}
  have hA : ∀ q, (A q).Nonempty := by
    intro q
    dsimp only [A]
    split_ifs with h
    · exact h
    · exact Finset.singleton_nonempty _
  let Strat := ∀ q : Q₁, {a : A₁ // a ∈ A q}
  have : Nonempty Strat := ⟨fun q => ⟨(hA q).choose, (hA q).choose_spec⟩⟩
  -- Good tuples (q₂, qs) of total cover weight at most d
  let Good : Finset (Q₂ × (Fin k → Q₁)) :=
    Finset.univ.filter fun x => ∑ j : Fin k, (C.filter fun p => p.1 = x.2 j).card ≤ d
  -- On every good tuple, at least |Strat| / d^2 strategies agree on coordinates j₀, j₁
  have hgood_agree : ∀ x ∈ Good,
      ((Fintype.card Strat : ℝ)) / ((d : ℝ) ^ 2) ≤
        ((Finset.univ.filter fun f : Strat =>
          π (x.2 j₀) x.1 (f (x.2 j₀)).1 = π (x.2 j₁) x.1 (f (x.2 j₁)).1).card : ℝ) := by
    intro x hx
    have hwt : ∑ j : Fin k, (C.filter fun p => p.1 = x.2 j).card ≤ d :=
      (Finset.mem_filter.mp hx).2
    obtain ⟨i, hi⟩ := inducedSubCover_hasFullPartition π PS C d hsurj hcov x.1 x.2 hwt
    obtain ⟨a₀, ha₀C, ha₀π⟩ := hi j₀
    obtain ⟨a₁, ha₁C, ha₁π⟩ := hi j₁
    have ha₀Cq : a₀ ∈ Cq (x.2 j₀) :=
      Finset.mem_image.mpr ⟨(x.2 j₀, a₀), Finset.mem_filter.mpr ⟨ha₀C, rfl⟩, rfl⟩
    have ha₁Cq : a₁ ∈ Cq (x.2 j₁) :=
      Finset.mem_image.mpr ⟨(x.2 j₁, a₁), Finset.mem_filter.mpr ⟨ha₁C, rfl⟩, rfl⟩
    have hA₀_eq : A (x.2 j₀) = Cq (x.2 j₀) := ite_eq_left ⟨a₀, ha₀Cq⟩
    have hA₁_eq : A (x.2 j₁) = Cq (x.2 j₁) := ite_eq_left ⟨a₁, ha₁Cq⟩
    have hcard₀ : (A (x.2 j₀)).card ≤ d := by
      rw [hA₀_eq]
      calc (Cq (x.2 j₀)).card
          ≤ (C.filter fun p => p.1 = x.2 j₀).card := Finset.card_image_le
        _ ≤ ∑ j : Fin k, (C.filter fun p => p.1 = x.2 j).card :=
            Finset.single_le_sum (f := fun j : Fin k => (C.filter fun p => p.1 = x.2 j).card)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
        _ ≤ d := hwt
    have hcard₁ : (A (x.2 j₁)).card ≤ d := by
      rw [hA₁_eq]
      calc (Cq (x.2 j₁)).card
          ≤ (C.filter fun p => p.1 = x.2 j₁).card := Finset.card_image_le
        _ ≤ ∑ j : Fin k, (C.filter fun p => p.1 = x.2 j).card :=
            Finset.single_le_sum (f := fun j : Fin k => (C.filter fun p => p.1 = x.2 j).card)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₁)
        _ ≤ d := hwt
    exact card_pi_agree_ge A π x.1 (x.2 j₀) (x.2 j₁) a₀ a₁ d hd
      (hA₀_eq ▸ ha₀Cq) (hA₁_eq ▸ ha₁Cq) hcard₀ hcard₁ (ha₀π.trans ha₁π.symm)
  -- Sum over Good, extend to all tuples, and swap sums
  have hsum_bound :
      (Good.card : ℝ) * ((Fintype.card Strat : ℝ) / ((d : ℝ) ^ 2)) ≤
        ∑ f : Strat, ((Finset.univ.filter fun x : Q₂ × (Fin k → Q₁) =>
          π (x.2 j₀) x.1 (f (x.2 j₀)).1 = π (x.2 j₁) x.1 (f (x.2 j₁)).1).card : ℝ) := by
    calc (Good.card : ℝ) * ((Fintype.card Strat : ℝ) / ((d : ℝ) ^ 2))
        = ∑ _x ∈ Good, ((Fintype.card Strat : ℝ) / ((d : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Good, ((Finset.univ.filter fun f : Strat =>
            π (x.2 j₀) x.1 (f (x.2 j₀)).1 = π (x.2 j₁) x.1 (f (x.2 j₁)).1).card : ℝ) :=
            Finset.sum_le_sum hgood_agree
      _ ≤ ∑ x : Q₂ × (Fin k → Q₁), ((Finset.univ.filter fun f : Strat =>
            π (x.2 j₀) x.1 (f (x.2 j₀)).1 = π (x.2 j₁) x.1 (f (x.2 j₁)).1).card : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
      _ = ∑ f : Strat, ((Finset.univ.filter fun x : Q₂ × (Fin k → Q₁) =>
            π (x.2 j₀) x.1 (f (x.2 j₀)).1 = π (x.2 j₁) x.1 (f (x.2 j₁)).1).card : ℝ) := by
            simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
            exact Finset.sum_comm
  -- Extract a deterministic strategy f : Strat achieving at least the average
  have hex_f : ∃ f : Strat,
      (Good.card : ℝ) / ((d : ℝ) ^ 2) ≤
        ((Finset.univ.filter fun x : Q₂ × (Fin k → Q₁) =>
          π (x.2 j₀) x.1 (f (x.2 j₀)).1 = π (x.2 j₁) x.1 (f (x.2 j₁)).1).card : ℝ) := by
    by_contra h
    push Not at h
    have hlt : ∑ f : Strat, ((Finset.univ.filter fun x : Q₂ × (Fin k → Q₁) =>
        π (x.2 j₀) x.1 (f (x.2 j₀)).1 = π (x.2 j₁) x.1 (f (x.2 j₁)).1).card : ℝ) <
        ∑ _f : Strat, ((Good.card : ℝ) / ((d : ℝ) ^ 2)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => h f)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
    have hmul : (Good.card : ℝ) * ((Fintype.card Strat : ℝ) / ((d : ℝ) ^ 2)) =
        (Fintype.card Strat : ℝ) * ((Good.card : ℝ) / ((d : ℝ) ^ 2)) := by ring
    linarith [hsum_bound, hmul, hlt]
  obtain ⟨f, hf⟩ := hex_f
  let f₁ : Q₁ → A₁ := fun q => (f q).1
  -- Rewrite the (j₀, j₁) marginal count to uniform Q₂ × Q₁ × Q₁
  let e : (Q₂ × (Fin k → Q₁)) ≃ (Q₂ × Q₁ × Q₁) × (Fin (k - 2) → Q₁) :=
    { toFun := fun x => ((x.1, x.2 j₀, x.2 j₁), fun i => x.2 ⟨i.1 + 2, by omega⟩)
      invFun := fun y =>
        (y.1.1, fun j =>
          if h0 : j.1 = 0 then y.1.2.1
          else if h1 : j.1 = 1 then y.1.2.2
          else y.2 ⟨j.1 - 2, by omega⟩)
      left_inv := fun x => by
        refine Prod.ext rfl (funext fun j => ?_)
        dsimp only
        split_ifs with h0 h1
        · exact congrArg x.2 (Fin.ext h0.symm)
        · exact congrArg x.2 (Fin.ext h1.symm)
        · exact congrArg x.2 (Fin.ext (by dsimp; omega))
      right_inv := fun y => by
        refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) (funext fun i => ?_)
        · simp [j₀]
        · simp [j₁]
        · dsimp only
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          exact congrArg y.2 (Fin.ext (by dsimp; omega)) }
  have hmarg :
      (Finset.univ.filter fun x : Q₂ × (Fin k → Q₁) =>
        π (x.2 j₀) x.1 (f₁ (x.2 j₀)) = π (x.2 j₁) x.1 (f₁ (x.2 j₁))).card =
      (Finset.univ.filter fun y : Q₂ × Q₁ × Q₁ =>
        π y.2.1 y.1 (f₁ y.2.1) = π y.2.2 y.1 (f₁ y.2.2)).card * (Fintype.card Q₁) ^ (k - 2) := by
    have h1 : (Finset.univ.filter fun x : Q₂ × (Fin k → Q₁) =>
        π (x.2 j₀) x.1 (f₁ (x.2 j₀)) = π (x.2 j₁) x.1 (f₁ (x.2 j₁))).card =
      (Finset.univ.filter fun y : (Q₂ × Q₁ × Q₁) × (Fin (k - 2) → Q₁) =>
        π y.1.2.1 y.1.1 (f₁ y.1.2.1) = π y.1.2.2 y.1.1 (f₁ y.1.2.2)).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro x₁ _ x₂ _ heq
        exact e.injective heq
      · intro y hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hsy := e.apply_symm_apply y
        have h1 : (e.symm y).1 = y.1.1 := congrArg (fun z => z.1.1) hsy
        have h2 : (e.symm y).2 j₀ = y.1.2.1 := congrArg (fun z => z.1.2.1) hsy
        have h3 : (e.symm y).2 j₁ = y.1.2.2 := congrArg (fun z => z.1.2.2) hsy
        rw [h1, h2, h3]
        exact hy
    rw [h1]
    have h2 : (Finset.univ.filter fun y : (Q₂ × Q₁ × Q₁) × (Fin (k - 2) → Q₁) =>
        π y.1.2.1 y.1.1 (f₁ y.1.2.1) = π y.1.2.2 y.1.1 (f₁ y.1.2.2)) =
      (Finset.univ.filter fun y : Q₂ × Q₁ × Q₁ =>
        π y.2.1 y.1 (f₁ y.2.1) = π y.2.2 y.1 (f₁ y.2.2)) ×ˢ
      (Finset.univ : Finset (Fin (k - 2) → Q₁)) := by
      ext ⟨y₁, y₂⟩
      simp
    rw [h2, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  -- Combine with good_tuples_card_bound and collision_le_best_agreement
  have hgood_lb := good_tuples_card_bound (Q₂ := Q₂) (k := k) C c d hd hC
  obtain ⟨f₂, hf₂⟩ := collision_le_best_agreement π f₁
  refine ⟨f₁, f₂, ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have hQ₁_pos : (0 : ℝ) < (Fintype.card Q₁ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hQ₂_pos : (0 : ℝ) < (Fintype.card Q₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpow : (Fintype.card Q₁) ^ k
      = Fintype.card Q₁ * Fintype.card Q₁ * (Fintype.card Q₁) ^ (k - 2) := by
    have hk2 : k = 2 + (k - 2) := by omega
    conv_lhs => rw [hk2, pow_add, pow_two]
  have hstep : (1 - c * (k : ℝ) / (d : ℝ)) / ((d : ℝ) ^ 2) ≤
      ((Finset.univ.filter fun x : Q₂ × Q₁ × Q₁ =>
        π x.2.1 x.1 (f₁ x.2.1) = π x.2.2 x.1 (f₁ x.2.2)).card : ℝ) /
      ((Fintype.card Q₂ * Fintype.card Q₁ * Fintype.card Q₁ : ℕ) : ℝ) := by
    have h1 : (1 - c * (k : ℝ) / (d : ℝ)) / ((d : ℝ) ^ 2) *
        ((Fintype.card Q₂ * (Fintype.card Q₁) ^ k : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun x : Q₂ × Q₁ × Q₁ =>
          π x.2.1 x.1 (f₁ x.2.1) = π x.2.2 x.1 (f₁ x.2.2)).card : ℝ) *
        ((Fintype.card Q₁) ^ (k - 2) : ℝ) := by
      calc (1 - c * (k : ℝ) / (d : ℝ)) / ((d : ℝ) ^ 2) *
            ((Fintype.card Q₂ * (Fintype.card Q₁) ^ k : ℕ) : ℝ)
          = (1 - c * (k : ℝ) / (d : ℝ)) *
            ((Fintype.card Q₂ * (Fintype.card Q₁) ^ k : ℕ) : ℝ) / ((d : ℝ) ^ 2) := by ring
        _ ≤ (Good.card : ℝ) / ((d : ℝ) ^ 2) := div_le_div_of_nonneg_right hgood_lb hd_pos.le
        _ ≤ ((Finset.univ.filter fun x : Q₂ × (Fin k → Q₁) =>
              π (x.2 j₀) x.1 (f₁ (x.2 j₀)) = π (x.2 j₁) x.1 (f₁ (x.2 j₁))).card : ℝ) := hf
        _ = ((Finset.univ.filter fun x : Q₂ × Q₁ × Q₁ =>
              π x.2.1 x.1 (f₁ x.2.1) = π x.2.2 x.1 (f₁ x.2.2)).card : ℝ) *
            ((Fintype.card Q₁) ^ (k - 2) : ℝ) := by
              rw [hmarg, Nat.cast_mul, Nat.cast_pow]
    have hden_pos : (0 : ℝ) < ((Fintype.card Q₂ * Fintype.card Q₁ * Fintype.card Q₁ : ℕ) : ℝ) := by
      push_cast; positivity
    have hpow_pos : (0 : ℝ) < ((Fintype.card Q₁ : ℝ) ^ (k - 2)) := by positivity
    rw [le_div_iff₀ hden_pos]
    have h2 : ((Fintype.card Q₂ * (Fintype.card Q₁) ^ k : ℕ) : ℝ) =
        ((Fintype.card Q₂ * Fintype.card Q₁ * Fintype.card Q₁ : ℕ) : ℝ) *
        ((Fintype.card Q₁ : ℝ) ^ (k - 2)) := by
      rw [hpow]
      push_cast
      ring
    rw [h2, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 hpow_pos
  exact hstep.trans hf₂

end SetCoverGadget

end PaperLib.Computability.Complexity.SetCoverHardness.HypercubePartition
