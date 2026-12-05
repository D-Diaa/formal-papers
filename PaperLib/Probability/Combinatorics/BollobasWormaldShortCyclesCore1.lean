module

public import Mathlib.Tactic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace PaperLib.Probability.Combinatorics.BollobasWormaldShortCycles

open scoped Nat BigOperators

/-!
# Short Cycles in the Configuration Model: Core Combinatorics

This module sets up the configuration model on `d * n` half-edges partitioned into `n` cells
of size `d`, potential `k`-cycles (`k = 1` loops, `k = 2` parallel double edges, `k ≥ 3`
simple `k`-cycles), their cycle counts `C_k`, and the Poisson parameters `λ_k = (d - 1)^k / (2k)`.
It also establishes exact matching counts, simplicity characterization, and the expansion of
joint factorial moments over valid cycle tuples.

## Main definitions

* `PerfectMatching`, `IsPartialMatching`, `Configuration`: perfect and partial matchings on
  `d * n` half-edges.
* `configProb`, `configExpect`, `configCondProb`, `evenProdFilter`: uniform probability,
  expectation, conditional probability, and the even-product filter `Even (d * n)`.
* `CycleSpec`, `PotentialCycle`, `cycleCount`, `poissonParam`: oriented and unoriented
  potential `k`-cycles, cycle counts `C_k`, and `λ_k`.
* `isSimple`: simple configurations (no loops and no parallel edges).
* `CycleTuple`, `validTuples`, `disjointTuples`, `overlapTuples`: tuples of potential cycles
  used to expand joint factorial moments.

## Main results

* `card_perfectMatching_even`, `card_perfectMatching_extending`: exact counts `(N - 1)‼` and
  `(N - 2 * S.card - 1)‼` of perfect matchings and extensions of a partial matching.
* `configProb_containsSet`, `doubleFactorial_ratio_eq_inv_prod`, `doubleFactorial_ratio_le_pow`:
  inclusion probabilities for partial matchings and odd double-factorial ratio estimates.
* `CycleSpec.card_fibers_edges`: each potential `k`-cycle has `2 * k` oriented representations.
* `isSimple_iff_cycleCount_zero`: a configuration is simple iff `C_1 = 0` and `C_2 = 0`.
* `prod_descFactorial_cycleCount_eq_card`, `expect_prod_descFactorial_eq_sum`,
  `disjointTuple_edges_card_and_matching`: combinatorial expansion of joint factorial moments
  and edge counts for vertex-disjoint cycle tuples.
-/

/-! ### Section 1: Perfect Matchings and the Configuration Model -/

/-- A perfect matching on a type `α`, represented as a fixed-point-free involution. -/
structure PerfectMatching (α : Type*) where
  /-- The involution pairing each element with its partner. -/
  toFun : α → α
  /-- Pairing is involutive. -/
  involution : ∀ x, toFun (toFun x) = x
  /-- No element is paired with itself. -/
  no_fixed : ∀ x, toFun x ≠ x

instance {α : Type*} : CoeFun (PerfectMatching α) (fun _ => α → α) :=
  ⟨PerfectMatching.toFun⟩

@[ext]
lemma PerfectMatching.ext {α : Type*} {M₁ M₂ : PerfectMatching α}
    (h : ∀ x, M₁ x = M₂ x) : M₁ = M₂ := by
  cases M₁; cases M₂; simp only [mk.injEq]; exact funext h

/-- Equivalence between `PerfectMatching α` and the subtype of fixed-point-free involutions. -/
def PerfectMatching.equivSubtype (α : Type*) :
    PerfectMatching α ≃ {f : α → α // (∀ x, f (f x) = x) ∧ ∀ x, f x ≠ x} where
  toFun M := ⟨M.toFun, M.involution, M.no_fixed⟩
  invFun f := ⟨f.1, f.2.1, f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {α : Type*} [Fintype α] [DecidableEq α] : DecidableEq (PerfectMatching α) :=
  fun M₁ M₂ => decidable_of_iff (M₁.toFun = M₂.toFun)
    ⟨fun h => PerfectMatching.ext (congrFun h), fun h => congrArg PerfectMatching.toFun h⟩

instance {α : Type*} [Fintype α] [DecidableEq α] : Fintype (PerfectMatching α) :=
  Fintype.ofEquiv _ (PerfectMatching.equivSubtype α).symm

/-- Predicate stating that an unordered pair `p : Sym2 α` is an edge of `M`. -/
def PerfectMatching.hasEdge {α : Type*} (M : PerfectMatching α) (p : Sym2 α) : Prop :=
  Sym2.lift ⟨fun x y => M x = y, fun x y => propext
    ⟨fun h => by dsimp only at h ⊢; rw [← h, M.involution],
     fun h => by dsimp only at h ⊢; rw [← h, M.involution]⟩⟩ p

@[simp]
lemma PerfectMatching.hasEdge_mk {α : Type*} (M : PerfectMatching α) (x y : α) :
    M.hasEdge s(x, y) ↔ M x = y := Iff.rfl

instance {α : Type*} [DecidableEq α] (M : PerfectMatching α) (p : Sym2 α) :
    Decidable (M.hasEdge p) :=
  decidable_of_iff
    (Sym2.lift ⟨fun x y => decide (M x = y), fun x y => by
      dsimp only
      simp only [decide_eq_decide]
      exact ⟨fun h => by rw [← h, M.involution], fun h => by rw [← h, M.involution]⟩⟩ p = true)
    (by
      refine Sym2.ind (fun x y => ?_) p
      simp [PerfectMatching.hasEdge_mk])

/-- Predicate stating that every pair in `S` is matched by `M`. -/
def PerfectMatching.containsSet {α : Type*} (M : PerfectMatching α)
    (S : Finset (Sym2 α)) : Prop :=
  ∀ p ∈ S, M.hasEdge p

instance {α : Type*} [DecidableEq α] (M : PerfectMatching α) (S : Finset (Sym2 α)) :
    Decidable (M.containsSet S) :=
  inferInstanceAs (Decidable (∀ p ∈ S, M.hasEdge p))

/-- A finite set of unordered pairs is a partial matching if no pair is diagonal and
distinct pairs are disjoint. -/
def IsPartialMatching {α : Type*} (S : Finset (Sym2 α)) : Prop :=
  (∀ p ∈ S, ¬ p.IsDiag) ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ x, ¬ (x ∈ p ∧ x ∈ q)

/-- The set of points covered by a finite set of unordered pairs. -/
def usedPoints {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (Sym2 α)) : Finset α :=
  Finset.univ.filter (fun x => ∃ p ∈ S, x ∈ p)

/-- Every set of pairs contained in a perfect matching is a partial matching. -/
lemma isPartialMatching_of_containsSet {α : Type*} {M : PerfectMatching α}
    {S : Finset (Sym2 α)} (h : M.containsSet S) : IsPartialMatching S := by
  refine ⟨?_, ?_⟩
  · intro p hp
    induction p using Sym2.ind with
    | _ x y =>
      rw [Sym2.mk_isDiag_iff]
      rintro rfl
      exact M.no_fixed x (h _ hp)
  · intro p hp q hq hpq x ⟨hxp, hxq⟩
    have eq_mk : ∀ {r : Sym2 α}, M.hasEdge r → x ∈ r → r = s(x, M x) := by
      intro r hrM hxr
      induction r using Sym2.ind with
      | _ a b =>
        rw [PerfectMatching.hasEdge_mk] at hrM
        rw [Sym2.mem_iff] at hxr
        rcases hxr with rfl | rfl
        · rw [hrM]
        · rw [← hrM, M.involution, Sym2.eq_swap]
    exact hpq ((eq_mk (h p hp) hxp).trans (eq_mk (h q hq) hxq).symm)

/-- A partial matching of `m` pairs covers exactly `2 * m` points. -/
lemma card_usedPoints_of_isPartialMatching {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset (Sym2 α)} (h : IsPartialMatching S) :
    (usedPoints S).card = 2 * S.card := by
  have hEq : usedPoints S = S.biUnion (fun p => Finset.univ.filter (fun x => x ∈ p)) := by
    ext x
    simp [usedPoints]
  rw [hEq, Finset.card_biUnion]
  · have hcard : ∀ p ∈ S, (Finset.univ.filter (fun x => x ∈ p)).card = 2 := by
      intro p hp
      have hnd := h.1 p hp
      induction p using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by
          intro h'
          subst h'
          simp at hnd
        have hset : Finset.univ.filter (fun x => x ∈ s(a, b)) = {a, b} := by
          ext x
          simp
        rw [hset, Finset.card_pair hab]
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxp hxq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxp hxq
    exact h.2 p hp q hq hpq x ⟨hxp, hxq⟩

/-- The number of perfect matchings on a finite type of even cardinality `N` is `(N - 1)‼`. -/
lemma card_perfectMatching_even {α : Type*} [Fintype α] [DecidableEq α]
    (heven : Even (Fintype.card α)) :
    Fintype.card (PerfectMatching α) = (Fintype.card α - 1)‼ := by
  obtain ⟨k, hk⟩ := heven
  have hcard : Fintype.card α = 2 * k := by omega
  clear hk
  induction k generalizing α with
  | zero =>
    have h0 : Fintype.card α = 0 := by omega
    rw [h0]
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
    have : Unique (PerfectMatching α) :=
      { default := ⟨isEmptyElim, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
        uniq := fun _ => PerfectMatching.ext (fun x => isEmptyElim x) }
    simp
  | succ k ih =>
    have hpos : 0 < Fintype.card α := by omega
    obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp hpos
    have hfiber : Fintype.card (PerfectMatching α) =
        ∑ b : {x : α // x ≠ a₀},
          Fintype.card {M : PerfectMatching α // M a₀ = b.1} := by
      rw [← Fintype.card_sigma]
      refine Fintype.card_congr
        { toFun := fun M => ⟨⟨M a₀, M.no_fixed a₀⟩, ⟨M, rfl⟩⟩
          invFun := fun x => x.2.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨b, ⟨M, hM⟩⟩ => by
            cases b with
            | mk b hb =>
              dsimp only at hM
              subst hM
              rfl }
    have eb : ∀ b : {x : α // x ≠ a₀},
        {M : PerfectMatching α // M a₀ = b.1} ≃
          PerfectMatching {x : α // x ≠ a₀ ∧ x ≠ b.1} := fun b =>
      { toFun := fun ⟨M, hM⟩ =>
          { toFun := fun x => ⟨M x.1,
              fun h => x.2.2 ((M.involution x.1).symm.trans (by rw [h, hM])),
              fun h => x.2.1 ((M.involution x.1).symm.trans (by rw [h, ← hM, M.involution]))⟩
            involution := fun x => Subtype.ext (M.involution x.1)
            no_fixed := fun x h => M.no_fixed x.1 (congrArg Subtype.val h) }
        invFun := fun N =>
          ⟨{ toFun := fun x =>
              if hx0 : x = a₀ then b.1
              else if hxb : x = b.1 then a₀
              else (N ⟨x, hx0, hxb⟩).1
             involution := fun x => by
              by_cases hx0 : x = a₀
              · subst hx0; simp [b.2]
              · by_cases hxb : x = b.1
                · subst hxb; simp [hx0]
                · simp only [hx0, hxb, ↓reduceDIte]
                  have h1 := (N ⟨x, hx0, hxb⟩).2.1
                  have h2 := (N ⟨x, hx0, hxb⟩).2.2
                  simp only [h1, h2, ↓reduceDIte]
                  exact congrArg Subtype.val (N.involution ⟨x, hx0, hxb⟩)
             no_fixed := fun x => by
              by_cases hx0 : x = a₀
              · subst hx0; simp [b.2]
              · by_cases hxb : x = b.1
                · subst hxb; simp [hx0, b.2.symm]
                · simp only [hx0, hxb, ↓reduceDIte]
                  intro h
                  exact N.no_fixed ⟨x, hx0, hxb⟩ (Subtype.ext h) },
            by simp⟩
        left_inv := fun ⟨M, hM⟩ => by
          apply Subtype.ext
          apply PerfectMatching.ext
          intro x
          by_cases hx0 : x = a₀
          · subst hx0; simp [hM]
          · by_cases hxb : x = b.1
            · subst hxb; simp [← hM, M.involution]
            · simp [hx0, hxb]
        right_inv := fun N => by
          apply PerfectMatching.ext
          intro x
          apply Subtype.ext
          simp [x.2.1, x.2.2] }
    have hcard_b : ∀ b : {x : α // x ≠ a₀},
        Fintype.card {x : α // x ≠ a₀ ∧ x ≠ b.1} = 2 * k := by
      intro b
      rw [Fintype.card_subtype]
      have hfilt : Finset.univ.filter (fun x : α => x ≠ a₀ ∧ x ≠ b.1) =
          (Finset.univ.erase a₀).erase b.1 := by
        ext x
        simp [and_comm]
      rw [hfilt, Finset.card_erase_of_mem (by simp [b.2]),
        Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ]
      omega
    have hcard_a : Fintype.card {x : α // x ≠ a₀} = 2 * k + 1 := by
      rw [Fintype.card_subtype]
      have hfilt : Finset.univ.filter (fun x : α => x ≠ a₀) = Finset.univ.erase a₀ := by
        ext x
        simp
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ]
      omega
    rw [hfiber]
    have hsum : ∑ b : {x : α // x ≠ a₀},
          Fintype.card {M : PerfectMatching α // M a₀ = b.1} =
        ∑ _b : {x : α // x ≠ a₀}, (2 * k - 1)‼ := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.card_congr (eb b), ih (hcard_b b), hcard_b b]
    rw [hsum, Finset.sum_const, Finset.card_univ, hcard_a, smul_eq_mul, hcard]
    cases k with
    | zero => simp
    | succ m =>
      have h1 : 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 := by omega
      have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h3 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [h1, h2, h3, Nat.doubleFactorial_add_two]

/-- The number of perfect matchings extending a partial matching `S` on a finite type of
even cardinality `N` is `(N - 2 * S.card - 1)‼`. -/
lemma card_perfectMatching_extending {α : Type*} [Fintype α] [DecidableEq α]
    (heven : Even (Fintype.card α)) {S : Finset (Sym2 α)} (hS : IsPartialMatching S) :
    ((Finset.univ : Finset (PerfectMatching α)).filter (fun M => M.containsSet S)).card =
      (Fintype.card α - 2 * S.card - 1)‼ := by
  have hmem : ∀ x ∈ usedPoints S, ∃ y, s(x, y) ∈ S := by
    intro x hx
    simp only [usedPoints, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨p, hpS, hxp⟩
    induction p using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hxp
      rcases hxp with rfl | rfl
      · exact ⟨b, hpS⟩
      · exact ⟨a, by rwa [Sym2.eq_swap]⟩
  have huniq : ∀ x y₁ y₂, s(x, y₁) ∈ S → s(x, y₂) ∈ S → y₁ = y₂ := by
    intro x y₁ y₂ h₁ h₂
    by_contra hne
    have hpeq : s(x, y₁) = s(x, y₂) := by
      by_contra hpne
      exact hS.2 _ h₁ _ h₂ hpne x ⟨by simp, by simp⟩
    rw [Sym2.eq_iff] at hpeq
    rcases hpeq with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact hne h
    · exact hS.1 _ h₁ (by simp)
  have hne_self : ∀ x y, s(x, y) ∈ S → y ≠ x := by
    intro x y hxy h
    subst h
    exact hS.1 _ hxy (by simp)
  have hmem_other : ∀ x y, s(x, y) ∈ S → y ∈ usedPoints S := by
    intro x y hxy
    simp only [usedPoints, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s(x, y), hxy, by simp⟩
  let e : {M : PerfectMatching α // M.containsSet S} ≃
      PerfectMatching {x : α // x ∉ usedPoints S} :=
    { toFun := fun ⟨M, hM⟩ =>
        { toFun := fun ⟨x, hx⟩ => ⟨M x, by
            intro hMx
            rcases hmem (M x) hMx with ⟨y, hy⟩
            have hMy : M (M x) = y := hM _ hy
            rw [M.involution] at hMy
            subst hMy
            exact hx (hmem_other _ _ hy)⟩
          involution := fun ⟨x, hx⟩ => Subtype.ext (M.involution x)
          no_fixed := fun ⟨x, hx⟩ h => M.no_fixed x (congrArg Subtype.val h) }
      invFun := fun N =>
        let f : α → α := fun x =>
          if hx : x ∈ usedPoints S then
            Classical.choose (hmem x hx)
          else
            (N ⟨x, hx⟩).1
        have hf_inv : ∀ x, f (f x) = x := by
          intro x
          by_cases hx : x ∈ usedPoints S
          · have hxy : s(x, f x) ∈ S := by
              simpa only [f, dite_eq_left hx] using Classical.choose_spec (hmem x hx)
            have hfx : f x ∈ usedPoints S := hmem_other x (f x) hxy
            have hff : s(f x, f (f x)) ∈ S := by
              simpa only [f, dite_eq_left hfx] using Classical.choose_spec (hmem (f x) hfx)
            exact huniq (f x) (f (f x)) x hff (by rwa [Sym2.eq_swap])
          · have hfx : f x = (N ⟨x, hx⟩).1 := dite_eq_right hx
            have hfx_not : f x ∉ usedPoints S := by
              rw [hfx]
              exact (N ⟨x, hx⟩).2
            rw [show f (f x) = (N ⟨f x, hfx_not⟩).1 from dite_eq_right hfx_not]
            have hsub : (⟨f x, hfx_not⟩ : {y : α // y ∉ usedPoints S}) = N ⟨x, hx⟩ :=
              Subtype.ext hfx
            rw [hsub, N.involution]
        have hf_ne : ∀ x, f x ≠ x := by
          intro x
          by_cases hx : x ∈ usedPoints S
          · have hxy : s(x, f x) ∈ S := by
              simpa only [f, dite_eq_left hx] using Classical.choose_spec (hmem x hx)
            exact hne_self x (f x) hxy
          · intro h
            apply N.no_fixed ⟨x, hx⟩
            apply Subtype.ext
            simpa only [f, dite_eq_right hx] using h
        ⟨⟨f, hf_inv, hf_ne⟩, fun p hp => by
          induction p using Sym2.ind with
          | _ x y =>
            have hx : x ∈ usedPoints S := by
              simp only [usedPoints, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨s(x, y), hp, by simp⟩
            have hxf : s(x, f x) ∈ S := by
              simpa only [f, dite_eq_left hx] using Classical.choose_spec (hmem x hx)
            exact huniq x (f x) y hxf hp⟩
      left_inv := fun ⟨M, hM⟩ => by
        apply Subtype.ext
        ext x
        by_cases hx : x ∈ usedPoints S
        · dsimp only
          rw [dite_eq_left hx]
          have hxy : s(x, Classical.choose (hmem x hx)) ∈ S :=
            Classical.choose_spec (hmem x hx)
          exact (hM _ hxy).symm
        · dsimp only
          rw [dite_eq_right hx]
      right_inv := fun N => by
        ext ⟨x, hx⟩
        dsimp only
        rw [dite_eq_right hx] }
  have hcard_sub : Fintype.card {x : α // x ∉ usedPoints S} = Fintype.card α - 2 * S.card := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun x : α => x ∉ usedPoints S) = (usedPoints S)ᶜ := by
      ext x
      simp
    rw [hfilt, Finset.card_compl, card_usedPoints_of_isPartialMatching hS]
  have hle : 2 * S.card ≤ Fintype.card α := by
    rw [← card_usedPoints_of_isPartialMatching hS]
    exact Finset.card_le_univ _
  have heven_sub : Even (Fintype.card {x : α // x ∉ usedPoints S}) := by
    rw [hcard_sub]
    rcases heven with ⟨k, hk⟩
    exact ⟨k - S.card, by omega⟩
  rw [← Fintype.card_subtype, Fintype.card_congr e, card_perfectMatching_even heven_sub, hcard_sub]

/-- A half-edge in the `d`-regular configuration model on `n` vertices. -/
abbrev HalfEdge (d n : ℕ) := Fin n × Fin d

/-- A configuration is a perfect matching on the `d * n` half-edges. -/
abbrev Configuration (d n : ℕ) := PerfectMatching (HalfEdge d n)

/-- Uniform probability of an event on a finite sample space. -/
noncomputable def finiteProb (Ω : Type*) [Fintype Ω] (P : Ω → Prop) [DecidablePred P] : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Uniform expectation of a real-valued function on a finite sample space. -/
noncomputable def finiteExpect (Ω : Type*) [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)

/-- Uniform probability of an event in the configuration model. -/
noncomputable abbrev configProb (d n : ℕ) (P : Configuration d n → Prop) [DecidablePred P] : ℝ :=
  finiteProb (Configuration d n) P

/-- Uniform expectation of a real-valued random variable in the configuration model. -/
noncomputable abbrev configExpect (d n : ℕ) (f : Configuration d n → ℝ) : ℝ :=
  finiteExpect (Configuration d n) f

/-- Conditional probability `P(A | B) = P(A ∧ B) / P(B)` in the configuration model. -/
noncomputable def configCondProb (d n : ℕ) (P Q : Configuration d n → Prop)
    [DecidablePred P] [DecidablePred Q] : ℝ :=
  configProb d n (fun M => P M ∧ Q M) / configProb d n Q

/-- The filter of natural numbers `n → ∞` restricted to those with `Even (d * n)`. -/
def evenProdFilter (d : ℕ) : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {n : ℕ | Even (d * n)}

lemma evenProdFilter_neBot (d : ℕ) : (evenProdFilter d).NeBot := by
  rw [evenProdFilter, Filter.inf_principal_neBot_iff]
  intro s hs
  rw [Filter.mem_atTop_sets] at hs
  rcases hs with ⟨N, hN⟩
  refine ⟨2 * N, hN (2 * N) (by omega), ?_⟩
  exact ⟨d * N, by ring⟩

/-- Exact probability that a random configuration contains a partial matching `S`. -/
lemma configProb_containsSet {d n : ℕ} (heven : Even (d * n))
    {S : Finset (Sym2 (HalfEdge d n))} (hS : IsPartialMatching S) :
    configProb d n (fun M => M.containsSet S) =
      (((d * n - 2 * S.card - 1)‼ : ℕ) : ℝ) / (((d * n - 1)‼ : ℕ) : ℝ) := by
  have hcard : Fintype.card (HalfEdge d n) = d * n := by
    simp only [HalfEdge, Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hev' : Even (Fintype.card (HalfEdge d n)) := hcard ▸ heven
  simp only [configProb, finiteProb, card_perfectMatching_extending hev' hS,
    card_perfectMatching_even hev', hcard]

/-- Ratio of odd double factorials expressed as an inverse falling odd product. -/
lemma doubleFactorial_ratio_eq_inv_prod {N e : ℕ} (_heven : Even N) (hle : 2 * e ≤ N) :
    (((N - 2 * e - 1)‼ : ℕ) : ℝ) / (((N - 1)‼ : ℕ) : ℝ) =
      (∏ j ∈ Finset.range e, ((N - 2 * j - 1 : ℕ) : ℝ))⁻¹ := by
  have hpos : ∀ m : ℕ, 0 < m‼ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      match m with
      | 0 => decide
      | 1 => decide
      | m + 2 =>
        rw [Nat.doubleFactorial_add_two]
        exact Nat.mul_pos (by omega) (ih m (by omega))
  induction e with
  | zero =>
    simp only [mul_zero, Nat.sub_zero, Finset.range_zero, Finset.prod_empty, inv_one]
    exact div_self (Nat.cast_ne_zero.mpr (hpos _).ne')
  | succ e ih =>
    have hle' : 2 * e ≤ N := by omega
    have hstep : (N - 2 * e - 1)‼ = (N - 2 * e - 1) * (N - 2 * (e + 1) - 1)‼ := by
      by_cases h : 2 * (e + 1) = N
      · have h1 : N - 2 * e - 1 = 1 := by omega
        have h2 : N - 2 * (e + 1) - 1 = 0 := by omega
        rw [h1, h2]
        rfl
      · have h1 : N - 2 * e - 1 = (N - 2 * (e + 1) - 1) + 2 := by omega
        rw [h1, Nat.doubleFactorial_add_two]
    have hstepR : (((N - 2 * e - 1)‼ : ℕ) : ℝ) =
        ((N - 2 * e - 1 : ℕ) : ℝ) * (((N - 2 * (e + 1) - 1)‼ : ℕ) : ℝ) := by
      exact_mod_cast hstep
    have hne : ((N - 2 * e - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.prod_range_succ, mul_inv, ← ih hle', hstepR, mul_div_assoc,
      mul_comm (((N - 2 * e - 1 : ℕ) : ℝ) * _), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Upper bound on the double-factorial ratio when `4 * L ≤ N` and `e ≤ L`. -/
lemma doubleFactorial_ratio_le_pow {N L e : ℕ} (heven : Even N) (hN : 2 ≤ N)
    (hL : 4 * L ≤ N) (he : e ≤ L) :
    (((N - 2 * e - 1)‼ : ℕ) : ℝ) / (((N - 1)‼ : ℕ) : ℝ) ≤ (2 / (N : ℝ)) ^ e := by
  rw [doubleFactorial_ratio_eq_inv_prod heven (by omega)]
  have hpow : (2 / (N : ℝ)) ^ e = (∏ _j ∈ Finset.range e, ((N : ℝ) / 2))⁻¹ := by
    rw [Finset.prod_const, Finset.card_range, ← inv_pow, inv_div]
  rw [hpow]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine inv_anti₀ (Finset.prod_pos fun _ _ => by positivity) ?_
  have hprod : ∀ m ≤ e,
      ∏ _j ∈ Finset.range m, ((N : ℝ) / 2) ≤ ∏ j ∈ Finset.range m, ((N - 2 * j - 1 : ℕ) : ℝ) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hnat : N ≤ 2 * (N - 2 * m - 1) := by omega
      have hreal : (N : ℝ) ≤ 2 * ((N - 2 * m - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hstep : (N : ℝ) / 2 ≤ ((N - 2 * m - 1 : ℕ) : ℝ) := by linarith
      exact mul_le_mul (ih (by omega)) hstep (by positivity)
        (Finset.prod_nonneg fun _ _ => by positivity)
  exact hprod e le_rfl

/-! ### Section 2: Potential `k`-Cycles and Cycle Counts `C_k` -/

/-- Cyclic successor on `Fin k` for `0 < k`. -/
def cycNext {k : ℕ} (hk : 0 < k) (t : Fin k) : Fin k :=
  ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩

/-- Cyclic predecessor on `Fin k` for `0 < k`. -/
def cycPrev {k : ℕ} (hk : 0 < k) (t : Fin k) : Fin k :=
  ⟨(t.1 + k - 1) % k, Nat.mod_lt _ hk⟩

lemma cycNext_cycPrev {k : ℕ} (hk : 0 < k) (t : Fin k) :
    cycNext hk (cycPrev hk t) = t := by
  ext
  simp only [cycNext, cycPrev]
  have ht := t.2
  have h1 : (t.1 + k - 1) % k + 1 = if t.1 = 0 then k else t.1 := by
    split_ifs with h0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]; omega
    · have : t.1 + k - 1 = k + (t.1 - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  rw [h1]
  split_ifs with h0
  · rw [h0]; exact Nat.mod_self k
  · exact Nat.mod_eq_of_lt ht

lemma cycPrev_cycNext {k : ℕ} (hk : 0 < k) (t : Fin k) :
    cycPrev hk (cycNext hk t) = t := by
  ext
  simp only [cycNext, cycPrev]
  have ht := t.2
  by_cases h : t.1 + 1 < k
  · rw [Nat.mod_eq_of_lt h]
    have : t.1 + 1 + k - 1 = k + t.1 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt ht]
  · have heq : t.1 + 1 = k := by omega
    rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
    omega

/-- An oriented specification of a `k`-cycle in the configuration model:
`k` distinct vertices together with distinct incoming and outgoing half-edge ports at each. -/
structure CycleSpec (d n k : ℕ) where
  /-- The `k` distinct vertices along the cycle. -/
  verts : Fin k → Fin n
  /-- The vertices are pairwise distinct. -/
  verts_inj : Function.Injective verts
  /-- The incoming port at each vertex along the cycle. -/
  inPort : Fin k → Fin d
  /-- The outgoing port at each vertex along the cycle. -/
  outPort : Fin k → Fin d
  /-- Incoming and outgoing ports at each vertex are distinct. -/
  port_ne : ∀ t, inPort t ≠ outPort t

@[ext]
lemma CycleSpec.ext {d n k : ℕ} {c₁ c₂ : CycleSpec d n k}
    (hv : c₁.verts = c₂.verts) (hi : c₁.inPort = c₂.inPort)
    (ho : c₁.outPort = c₂.outPort) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [mk.injEq]; exact ⟨hv, hi, ho⟩

/-- Equivalence between `CycleSpec d n k` and its underlying subtype of triples. -/
def CycleSpec.equivSubtype (d n k : ℕ) :
    CycleSpec d n k ≃
      {p : (Fin k → Fin n) × (Fin k → Fin d) × (Fin k → Fin d) //
        Function.Injective p.1 ∧ ∀ t, p.2.1 t ≠ p.2.2 t} where
  toFun c := ⟨(c.verts, c.inPort, c.outPort), c.verts_inj, c.port_ne⟩
  invFun p := ⟨p.1.1, p.2.1, p.1.2.1, p.1.2.2, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {d n k : ℕ} : DecidableEq (CycleSpec d n k) :=
  fun c₁ c₂ =>
    decidable_of_iff (c₁.verts = c₂.verts ∧ c₁.inPort = c₂.inPort ∧ c₁.outPort = c₂.outPort)
      ⟨fun ⟨hv, hi, ho⟩ => CycleSpec.ext hv hi ho,
       fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

instance {d n k : ℕ} : Fintype (CycleSpec d n k) :=
  Fintype.ofEquiv _ (CycleSpec.equivSubtype d n k).symm

/-- The `t`-th half-edge pair of an oriented `k`-cycle. -/
def CycleSpec.edge {d n k : ℕ} (hk : 0 < k) (c : CycleSpec d n k) (t : Fin k) :
    Sym2 (HalfEdge d n) :=
  s((c.verts t, c.outPort t), (c.verts (cycNext hk t), c.inPort (cycNext hk t)))

/-- The edge set of an oriented `k`-cycle as a finite set of half-edge pairs. -/
def CycleSpec.edges {d n k : ℕ} (hk : 0 < k) (c : CycleSpec d n k) :
    Finset (Sym2 (HalfEdge d n)) :=
  Finset.univ.image (c.edge hk)

/-- The set of vertices visited by an oriented `k`-cycle. -/
def CycleSpec.vertexSet {d n k : ℕ} (c : CycleSpec d n k) : Finset (Fin n) :=
  Finset.univ.image c.verts

/-- The set of vertices touched by a finite set of half-edge pairs. -/
def edgeVertices {d n : ℕ} (S : Finset (Sym2 (HalfEdge d n))) : Finset (Fin n) :=
  (usedPoints S).image Prod.fst

/-- The finite set of all unoriented potential `k`-cycles (as edge sets of size `k`). -/
def PotentialCycle (d n k : ℕ) (hk : 0 < k) : Finset (Finset (Sym2 (HalfEdge d n))) :=
  Finset.univ.image (CycleSpec.edges hk)

/-- The count `C_k(M)` of `k`-cycles present in a configuration `M`. -/
def cycleCount (d n k : ℕ) (hk : 0 < k) (M : Configuration d n) : ℕ :=
  ((PotentialCycle d n k hk).filter (fun C => M.containsSet C)).card

/-- The asymptotic Poisson parameter `λ_k = (d - 1)^k / (2k)` for `k`-cycles. -/
noncomputable def poissonParam (d k : ℕ) : ℝ :=
  ((d : ℝ) - 1) ^ k / (2 * (k : ℝ))

/-- The `k` edges of an oriented `k`-cycle are pairwise distinct. -/
lemma CycleSpec.edge_injective {d n k : ℕ} (hk : 0 < k) (c : CycleSpec d n k) :
    Function.Injective (c.edge hk) := by
  intro t₁ t₂ h
  simp only [CycleSpec.edge, Sym2.eq_iff, Prod.mk.injEq] at h
  rcases h with ⟨⟨hv, _⟩, _⟩ | ⟨⟨hv, hp⟩, _⟩
  · exact c.verts_inj hv
  · have ht : t₁ = cycNext hk t₂ := c.verts_inj hv
    rw [ht] at hp
    exact absurd hp.symm (c.port_ne (cycNext hk t₂))

lemma CycleSpec.card_edges {d n k : ℕ} (hk : 0 < k) (c : CycleSpec d n k) :
    (c.edges hk).card = k := by
  rw [CycleSpec.edges, Finset.card_image_of_injective _ (c.edge_injective hk),
    Finset.card_univ, Fintype.card_fin]

/-- The edge set of any oriented `k`-cycle is a partial matching. -/
lemma CycleSpec.isPartialMatching_edges {d n k : ℕ} (hk : 0 < k) (c : CycleSpec d n k) :
    IsPartialMatching (c.edges hk) := by
  refine ⟨?_, ?_⟩
  · intro p hp hdiag
    simp only [CycleSpec.edges, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨t, rfl⟩
    simp only [CycleSpec.edge, Sym2.mk_isDiag_iff, Prod.mk.injEq] at hdiag
    have ht : t = cycNext hk t := c.verts_inj hdiag.1
    have h2 := hdiag.2
    rw [← ht] at h2
    exact c.port_ne t h2.symm
  · intro p hp q hq hpq x ⟨hxp, hxq⟩
    simp only [CycleSpec.edges, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
    rcases hp with ⟨t₁, rfl⟩
    rcases hq with ⟨t₂, rfl⟩
    have hne : t₁ ≠ t₂ := fun h => hpq (h ▸ rfl)
    simp only [CycleSpec.edge, Sym2.mem_iff] at hxp hxq
    rcases hxp with rfl | rfl <;> rcases hxq with h | h <;> simp only [Prod.mk.injEq] at h
    · exact hne (c.verts_inj h.1)
    · have ht : t₁ = cycNext hk t₂ := c.verts_inj h.1
      have h2 := h.2
      rw [← ht] at h2
      exact c.port_ne t₁ h2.symm
    · have ht : cycNext hk t₁ = t₂ := c.verts_inj h.1
      have h2 := h.2
      rw [ht] at h2
      exact c.port_ne t₂ h2
    · have ht : cycNext hk t₁ = cycNext hk t₂ := c.verts_inj h.1
      have h12 : t₁ = t₂ := by
        simpa only [cycPrev_cycNext] using congrArg (cycPrev hk) ht
      exact hne h12

/-- Every potential `k`-cycle has exactly `2 * k` oriented representations (dihedral symmetry). -/
lemma CycleSpec.card_fibers_edges {d n k : ℕ} (hk : 0 < k)
    {C : Finset (Sym2 (HalfEdge d n))} (hC : C ∈ PotentialCycle d n k hk) :
    ((Finset.univ : Finset (CycleSpec d n k)).filter (fun c => c.edges hk = C)).card = 2 * k := by
  rcases Finset.mem_image.mp hC with ⟨c₀, -, rfl⟩
  have hmod : ∀ a, a < 2 * k → a % k = if a < k then a else a - k := by
    intro a ha
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have h1 : a = k + (a - k) := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  let idx : Bool → Fin k → Fin k → Fin k := fun b s t =>
    if b then ⟨(s.1 + k - t.1) % k, Nat.mod_lt _ hk⟩
    else ⟨(s.1 + t.1) % k, Nat.mod_lt _ hk⟩
  have hidx_zero : ∀ b s, idx b s ⟨0, hk⟩ = s := by
    intro b s
    cases b <;> ext <;> simp only [idx, Bool.false_eq_true, ↓reduceIte]
    · exact Nat.mod_eq_of_lt s.2
    · have : s.1 + k - 0 = k + s.1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt s.2]
  have hidx_inj : ∀ b s, Function.Injective (idx b s) := by
    intro b s t₁ t₂ h
    have hval := congrArg Fin.val h
    cases b <;> simp only [idx, Bool.false_eq_true, ↓reduceIte] at hval
    · rw [hmod _ (by omega), hmod _ (by omega)] at hval
      ext; split_ifs at hval <;> omega
    · rw [hmod _ (by omega), hmod _ (by omega)] at hval
      ext; split_ifs at hval <;> omega
  have hidx_false_next : ∀ s t, idx false s (cycNext hk t) = cycNext hk (idx false s t) := by
    intro s t
    ext
    simp only [idx, cycNext, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]
  have hidx_true_next : ∀ s t, cycNext hk (idx true s (cycNext hk t)) = idx true s t := by
    intro s t
    ext
    simp only [idx, cycNext, ↓reduceIte]
    rw [Nat.mod_add_mod]
    by_cases ht : t.1 + 1 < k
    · rw [Nat.mod_eq_of_lt ht]
      congr 1; omega
    · have ht' : t.1 + 1 = k := by omega
      rw [ht', Nat.mod_self]
      have h1 : s.1 + k - 0 + 1 = k + (s.1 + 1) := by omega
      have h2 : s.1 + k - t.1 = s.1 + 1 := by omega
      rw [h1, h2, Nat.add_mod_left]
  let f : Bool × Fin k → CycleSpec d n k := fun ⟨b, s⟩ =>
    { verts := fun t => c₀.verts (idx b s t)
      verts_inj := c₀.verts_inj.comp (hidx_inj b s)
      inPort := fun t => if b then c₀.outPort (idx b s t) else c₀.inPort (idx b s t)
      outPort := fun t => if b then c₀.inPort (idx b s t) else c₀.outPort (idx b s t)
      port_ne := fun t => by
        cases b
        · exact c₀.port_ne (idx false s t)
        · exact (c₀.port_ne (idx true s t)).symm }
  have hf_edges : ∀ p : Bool × Fin k, (f p).edges hk = c₀.edges hk := by
    rintro ⟨b, s⟩
    ext e
    simp only [CycleSpec.edges, Finset.mem_image, Finset.mem_univ, true_and]
    cases b
    · have hsurj : Function.Surjective (idx false s) :=
        Finite.injective_iff_surjective.mp (hidx_inj false s)
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨idx false s t, ?_⟩
        simp only [CycleSpec.edge, f, Bool.false_eq_true, ↓reduceIte, hidx_false_next]
      · rintro ⟨u, rfl⟩
        rcases hsurj u with ⟨t, rfl⟩
        refine ⟨t, ?_⟩
        simp only [CycleSpec.edge, f, Bool.false_eq_true, ↓reduceIte, hidx_false_next]
    · have hcyc_inj : Function.Injective (cycNext hk) :=
        Function.LeftInverse.injective (cycPrev_cycNext hk)
      have hsurj : Function.Surjective (fun t => idx true s (cycNext hk t)) :=
        Finite.injective_iff_surjective.mp ((hidx_inj true s).comp hcyc_inj)
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨idx true s (cycNext hk t), ?_⟩
        simp only [CycleSpec.edge, f, ↓reduceIte, hidx_true_next]
        exact Sym2.eq_swap
      · rintro ⟨u, rfl⟩
        rcases hsurj u with ⟨t, rfl⟩
        refine ⟨t, ?_⟩
        simp only [CycleSpec.edge, f, ↓reduceIte, hidx_true_next]
        exact Sym2.eq_swap
  have hf_inj : Function.Injective f := by
    rintro ⟨b₁, s₁⟩ ⟨b₂, s₂⟩ h
    have hv : (f (b₁, s₁)).verts ⟨0, hk⟩ = (f (b₂, s₂)).verts ⟨0, hk⟩ :=
      congrArg (fun c => c.verts ⟨0, hk⟩) h
    simp only [f, hidx_zero] at hv
    have hs : s₁ = s₂ := c₀.verts_inj hv
    subst hs
    have hi : (f (b₁, s₁)).inPort ⟨0, hk⟩ = (f (b₂, s₁)).inPort ⟨0, hk⟩ :=
      congrArg (fun c => c.inPort ⟨0, hk⟩) h
    cases b₁ <;> cases b₂
    · rfl
    · simp only [f, hidx_zero, Bool.false_eq_true, ↓reduceIte] at hi
      exact absurd hi (c₀.port_ne s₁)
    · simp only [f, hidx_zero, Bool.false_eq_true, ↓reduceIte] at hi
      exact absurd hi.symm (c₀.port_ne s₁)
    · rfl
  have huniq : ∀ (c₁ c₂ : CycleSpec d n k),
      c₁.edges hk = c₂.edges hk →
      c₁.verts ⟨0, hk⟩ = c₂.verts ⟨0, hk⟩ →
      c₁.outPort ⟨0, hk⟩ = c₂.outPort ⟨0, hk⟩ →
      c₁ = c₂ := by
    intro c₁ c₂ hedges hv0 ho0
    have hmem : ∀ t, ∃ v, c₁.edge hk t = c₂.edge hk v := by
      intro t
      have ht : c₁.edge hk t ∈ c₂.edges hk := by
        rw [← hedges]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
      rcases Finset.mem_image.mp ht with ⟨v, -, hv⟩
      exact ⟨v, hv.symm⟩
    have hstep : ∀ t : Fin k,
        c₁.verts t = c₂.verts t ∧ c₁.outPort t = c₂.outPort t →
        c₁.verts (cycNext hk t) = c₂.verts (cycNext hk t) ∧
        c₁.outPort (cycNext hk t) = c₂.outPort (cycNext hk t) := by
      intro t ⟨hvt, hot⟩
      rcases hmem t with ⟨v, hv⟩
      simp only [CycleSpec.edge, Sym2.eq_iff, Prod.mk.injEq] at hv
      have ⟨hvn, hinn⟩ :
          c₁.verts (cycNext hk t) = c₂.verts (cycNext hk t) ∧
          c₁.inPort (cycNext hk t) = c₂.inPort (cycNext hk t) := by
        rcases hv with ⟨⟨hv1, _⟩, ⟨hv2, hi2⟩⟩ | ⟨⟨hv1, ho1⟩, _⟩
        · have hvt' : v = t := c₂.verts_inj (hv1.symm.trans hvt)
          subst hvt'
          exact ⟨hv2, hi2⟩
        · have hvt' : cycNext hk v = t := c₂.verts_inj (hv1.symm.trans hvt)
          rw [hvt'] at ho1
          exact absurd (ho1.symm.trans hot) (c₂.port_ne t)
      rcases hmem (cycNext hk t) with ⟨w, hw⟩
      simp only [CycleSpec.edge, Sym2.eq_iff, Prod.mk.injEq] at hw
      refine ⟨hvn, ?_⟩
      rcases hw with ⟨⟨hw1, ho1⟩, _⟩ | ⟨⟨hw1, ho1⟩, _⟩
      · have hwt : w = cycNext hk t := c₂.verts_inj (hw1.symm.trans hvn)
        subst hwt
        exact ho1
      · have hwt : cycNext hk w = cycNext hk t := c₂.verts_inj (hw1.symm.trans hvn)
        rw [hwt] at ho1
        exact absurd (hinn.trans ho1.symm) (c₁.port_ne (cycNext hk t))
    have hvo : ∀ (m : ℕ) (hm : m < k),
        c₁.verts ⟨m, hm⟩ = c₂.verts ⟨m, hm⟩ ∧ c₁.outPort ⟨m, hm⟩ = c₂.outPort ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero => intro _; exact ⟨hv0, ho0⟩
      | succ m ih =>
        intro hm
        have hprev := hstep ⟨m, by omega⟩ (ih (by omega))
        have hnext : cycNext hk ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := by
          ext; simp only [cycNext]; exact Nat.mod_eq_of_lt hm
        rwa [hnext] at hprev
    have hvo_all : ∀ t : Fin k, c₁.verts t = c₂.verts t ∧ c₁.outPort t = c₂.outPort t :=
      fun ⟨m, hm⟩ => hvo m hm
    have hin_all : ∀ t : Fin k, c₁.inPort t = c₂.inPort t := by
      intro t
      rcases hvo_all t with ⟨hvt, hot⟩
      rcases hmem (cycPrev hk t) with ⟨v, hv⟩
      simp only [CycleSpec.edge, cycNext_cycPrev, Sym2.eq_iff, Prod.mk.injEq] at hv
      rcases hv with ⟨_, ⟨hv2, hi2⟩⟩ | ⟨_, ⟨hv2, hi2⟩⟩
      · have hvt' : cycNext hk v = t := c₂.verts_inj (hv2.symm.trans hvt)
        rwa [hvt'] at hi2
      · have hvt' : v = t := c₂.verts_inj (hv2.symm.trans hvt)
        rw [hvt'] at hi2
        exact absurd (hi2.trans hot.symm) (c₁.port_ne t)
    exact CycleSpec.ext (funext fun t => (hvo_all t).1) (funext hin_all)
      (funext fun t => (hvo_all t).2)
  have hf_surj : ∀ c : CycleSpec d n k, c.edges hk = c₀.edges hk → ∃ p, f p = c := by
    intro c hc
    have h0 : c.edge hk ⟨0, hk⟩ ∈ c₀.edges hk := by
      rw [← hc]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rcases Finset.mem_image.mp h0 with ⟨u₀, -, hu₀⟩
    simp only [CycleSpec.edge, Sym2.eq_iff, Prod.mk.injEq] at hu₀
    rcases hu₀ with ⟨⟨hv0, ho0⟩, _⟩ | ⟨_, ⟨hv0, ho0⟩⟩
    · refine ⟨(false, u₀), huniq (f (false, u₀)) c (hf_edges (false, u₀) |>.trans hc.symm) ?_ ?_⟩
      · simp only [f, hidx_zero]; exact hv0
      · simp only [f, hidx_zero, Bool.false_eq_true, ↓reduceIte]; exact ho0
    · refine ⟨(true, cycNext hk u₀),
        huniq (f (true, cycNext hk u₀)) c (hf_edges (true, cycNext hk u₀) |>.trans hc.symm) ?_ ?_⟩
      · simp only [f, hidx_zero]; exact hv0
      · simp only [f, hidx_zero, ↓reduceIte]; exact ho0
  have hfilt :
      (Finset.univ : Finset (CycleSpec d n k)).filter (fun c => c.edges hk = c₀.edges hk) =
        Finset.univ.image f := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hc => hf_surj c hc, fun ⟨p, hp⟩ => hp ▸ hf_edges p⟩
  rw [hfilt, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

/-- The half-edges used by an oriented `k`-cycle are precisely `(v_t, inPort t)` and
`(v_t, outPort t)` for `t ∈ Fin k`. -/
lemma CycleSpec.usedPoints_edges {d n k : ℕ} (hk : 0 < k) (c : CycleSpec d n k) :
    usedPoints (c.edges hk) =
      Finset.univ.biUnion
        (fun t : Fin k => {(c.verts t, c.inPort t), (c.verts t, c.outPort t)}) := by
  ext x
  simp only [usedPoints, CycleSpec.edges, CycleSpec.edge, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_image, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, ⟨t, rfl⟩, hx⟩
    rw [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨t, Or.inr rfl⟩
    · exact ⟨cycNext hk t, Or.inl rfl⟩
  · rintro ⟨t, rfl | rfl⟩
    · refine ⟨_, ⟨cycPrev hk t, rfl⟩, ?_⟩
      rw [Sym2.mem_iff, cycNext_cycPrev]
      exact Or.inr rfl
    · refine ⟨_, ⟨t, rfl⟩, ?_⟩
      rw [Sym2.mem_iff]
      exact Or.inl rfl

/-- The vertex set of an oriented `k`-cycle coincides with `edgeVertices (c.edges hk)`. -/
lemma CycleSpec.vertexSet_eq_edgeVertices {d n k : ℕ} (hk : 0 < k) (c : CycleSpec d n k) :
    c.vertexSet = edgeVertices (c.edges hk) := by
  ext v
  simp only [CycleSpec.vertexSet, edgeVertices, c.usedPoints_edges hk, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(c.verts t, c.inPort t), ⟨t, Or.inl rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, rfl | rfl⟩, rfl⟩ <;> exact ⟨t, rfl⟩

/-- Upper bound on the number of oriented `k`-cycles supported on a given vertex subset `V`. -/
lemma card_cycleSpec_in_subset {d n k : ℕ} (V : Finset (Fin n)) :
    ((Finset.univ : Finset (CycleSpec d n k)).filter (fun c => c.vertexSet ⊆ V)).card ≤
      (V.card * d * d) ^ k := by
  rw [← Fintype.card_subtype]
  let f : {c : CycleSpec d n k // c.vertexSet ⊆ V} →
      (Fin k → V) × (Fin k → Fin d) × (Fin k → Fin d) :=
    fun c =>
      (fun t => ⟨c.1.verts t, c.2 (Finset.mem_image_of_mem _ (Finset.mem_univ t))⟩,
       c.1.inPort, c.1.outPort)
  have hf : Function.Injective f := by
    intro c₁ c₂ h
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨hv, hi, ho⟩
    refine Subtype.ext (CycleSpec.ext ?_ hi ho)
    funext t
    exact congrArg Subtype.val (congrFun hv t)
  calc
    Fintype.card {c : CycleSpec d n k // c.vertexSet ⊆ V}
        ≤ Fintype.card ((Fin k → V) × (Fin k → Fin d) × (Fin k → Fin d)) :=
          Fintype.card_le_of_injective f hf
    _ = (V.card * d * d) ^ k := by
          simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
          ring

/-! ### Section 3: Simple Configurations -/

/-- A configuration is simple if it has no loops (same-cell matchings) and no parallel edges
(two distinct half-edges in a cell matched into the same cell). -/
def isSimple {d n : ℕ} (M : Configuration d n) : Prop :=
  (∀ v i, (M (v, i)).1 ≠ v) ∧ (∀ u i₁ i₂, (M (u, i₁)).1 = (M (u, i₂)).1 → i₁ = i₂)

instance {d n : ℕ} (M : Configuration d n) : Decidable (isSimple M) :=
  inferInstanceAs (Decidable
    ((∀ v i, (M (v, i)).1 ≠ v) ∧ (∀ u i₁ i₂, (M (u, i₁)).1 = (M (u, i₂)).1 → i₁ = i₂)))

/-- A configuration is simple if and only if it contains no `1`-cycles and no `2`-cycles. -/
lemma isSimple_iff_cycleCount_zero {d n : ℕ} (M : Configuration d n) :
    isSimple M ↔
      cycleCount d n 1 (by omega) M = 0 ∧ cycleCount d n 2 (by omega) M = 0 := by
  have hzero : ∀ {k : ℕ} (hk : 0 < k),
      cycleCount d n k hk M = 0 ↔
        ∀ c : CycleSpec d n k,
          ¬ ∀ t : Fin k,
            M (c.verts t, c.outPort t) = (c.verts (cycNext hk t), c.inPort (cycNext hk t)) := by
    intro k hk
    rw [cycleCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp only [PotentialCycle, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff,
      PerfectMatching.containsSet, CycleSpec.edges, CycleSpec.edge, PerfectMatching.hasEdge_mk]
  rw [hzero, hzero]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro c hc
      have h0 := hc ⟨0, by omega⟩
      have hn0 : cycNext (by omega : 0 < 1) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        ext; simp [cycNext]
      rw [hn0] at h0
      exact h1 (c.verts ⟨0, by omega⟩) (c.outPort ⟨0, by omega⟩) (congrArg Prod.fst h0)
    · intro c hc
      have h0 := hc ⟨0, by omega⟩
      have h1' := hc ⟨1, by omega⟩
      have hn0 : cycNext (by omega : 0 < 2) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
        ext; simp [cycNext]
      have hn1 : cycNext (by omega : 0 < 2) ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
        ext; simp [cycNext]
      rw [hn0] at h0
      rw [hn1] at h1'
      have h1'' : M (c.verts ⟨0, by omega⟩, c.inPort ⟨0, by omega⟩) =
          (c.verts ⟨1, by omega⟩, c.outPort ⟨1, by omega⟩) := by
        rw [← h1', M.involution]
      have heq : (M (c.verts ⟨0, by omega⟩, c.inPort ⟨0, by omega⟩)).1 =
          (M (c.verts ⟨0, by omega⟩, c.outPort ⟨0, by omega⟩)).1 := by
        rw [h0, h1'']
      exact c.port_ne ⟨0, by omega⟩ (h2 _ _ _ heq)
  · rintro ⟨hc1, hc2⟩
    have h1 : ∀ v i, (M (v, i)).1 ≠ v := by
      intro v i hv
      have hj : (M (v, i)).2 ≠ i := by
        intro hji
        exact M.no_fixed (v, i) (Prod.ext hv hji)
      refine hc1 ⟨fun _ => v, fun a b _ => Subsingleton.elim a b, fun _ => (M (v, i)).2,
        fun _ => i, fun _ => hj⟩ ?_
      intro t
      exact Prod.ext hv rfl
    refine ⟨h1, ?_⟩
    intro u i₁ i₂ huv
    by_contra hne
    set v := (M (u, i₁)).1
    set j₁ := (M (u, i₁)).2
    set j₂ := (M (u, i₂)).2
    have hvu : v ≠ u := h1 u i₁
    have hm1 : M (u, i₁) = (v, j₁) := rfl
    have hm2 : M (u, i₂) = (v, j₂) := Prod.ext huv.symm rfl
    have hjne : j₁ ≠ j₂ := by
      intro hj
      have hm : M (u, i₁) = M (u, i₂) := by rw [hm1, hm2, hj]
      have hpair : (u, i₁) = (u, i₂) := by
        have := congrArg M hm
        simpa only [M.involution] using this
      exact hne (congrArg Prod.snd hpair)
    have hm2' : M (v, j₂) = (u, i₂) := by rw [← hm2, M.involution]
    let c : CycleSpec d n 2 :=
      { verts := fun t => if t.1 = 0 then u else v
        verts_inj := by
          intro a b hab
          ext
          rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
          simp only at hab ⊢
          split_ifs at hab <;> omega
        inPort := fun t => if t.1 = 0 then i₂ else j₁
        outPort := fun t => if t.1 = 0 then i₁ else j₂
        port_ne := by
          intro t
          split_ifs
          · exact Ne.symm hne
          · exact hjne }
    refine hc2 c ?_
    intro t
    rcases t with ⟨t, ht⟩
    have ht01 : t = 0 ∨ t = 1 := by omega
    rcases ht01 with rfl | rfl
    · simp [c, cycNext, hm1]
    · simp [c, cycNext, hm2']

/-! ### Section 4: Joint Factorial Moments via Disjoint and Overlapping Tuples -/

/-- Total number of edges in a tuple of `r_i` cycles of length `i + 1`. -/
def totalEdges {g : ℕ} (r : Fin g → ℕ) : ℕ :=
  ∑ i : Fin g, (i.1 + 1) * r i

/-- A tuple assigning, for each `i : Fin g`, a family of `r i` edge sets. -/
abbrev CycleTuple (d n g : ℕ) (r : Fin g → ℕ) :=
  ∀ i : Fin g, Fin (r i) → Finset (Sym2 (HalfEdge d n))

/-- A cycle tuple is valid if for each `i`, its `r i` entries are distinct potential
`(i + 1)`-cycles. -/
def IsValidTuple {d n g : ℕ} {r : Fin g → ℕ} (T : CycleTuple d n g r) : Prop :=
  ∀ i : Fin g,
    (∀ a : Fin (r i), T i a ∈ PotentialCycle d n (i.1 + 1) (Nat.succ_pos i.1)) ∧
    Function.Injective (T i)

instance {d n g : ℕ} {r : Fin g → ℕ} (T : CycleTuple d n g r) : Decidable (IsValidTuple T) :=
  inferInstanceAs (Decidable (∀ i : Fin g,
    (∀ a : Fin (r i), T i a ∈ PotentialCycle d n (i.1 + 1) (Nat.succ_pos i.1)) ∧
    Function.Injective (T i)))

/-- The union of all edge sets in a cycle tuple. -/
def tupleEdges {d n g : ℕ} {r : Fin g → ℕ} (T : CycleTuple d n g r) :
    Finset (Sym2 (HalfEdge d n)) :=
  Finset.univ.biUnion (fun i => Finset.univ.biUnion (fun a => T i a))

/-- The set of vertices appearing in a cycle tuple. -/
def tupleVertices {d n g : ℕ} {r : Fin g → ℕ} (T : CycleTuple d n g r) : Finset (Fin n) :=
  edgeVertices (tupleEdges T)

/-- A cycle tuple is vertex-disjoint if distinct entries have disjoint vertex sets. -/
def IsVertexDisjoint {d n g : ℕ} {r : Fin g → ℕ} (T : CycleTuple d n g r) : Prop :=
  ∀ i₁ (a₁ : Fin (r i₁)) i₂ (a₂ : Fin (r i₂)),
    (i₁, a₁.1) ≠ (i₂, a₂.1) → Disjoint (edgeVertices (T i₁ a₁)) (edgeVertices (T i₂ a₂))

instance {d n g : ℕ} {r : Fin g → ℕ} (T : CycleTuple d n g r) :
    Decidable (IsVertexDisjoint T) :=
  inferInstanceAs (Decidable (∀ i₁ (a₁ : Fin (r i₁)) i₂ (a₂ : Fin (r i₂)),
    (i₁, a₁.1) ≠ (i₂, a₂.1) → Disjoint (edgeVertices (T i₁ a₁)) (edgeVertices (T i₂ a₂))))

/-- The finite set of all valid cycle tuples for `r`. -/
def validTuples (d n g : ℕ) (r : Fin g → ℕ) : Finset (CycleTuple d n g r) :=
  Finset.univ.filter IsValidTuple

/-- The finite set of vertex-disjoint valid cycle tuples for `r`. -/
def disjointTuples (d n g : ℕ) (r : Fin g → ℕ) : Finset (CycleTuple d n g r) :=
  (validTuples d n g r).filter IsVertexDisjoint

/-- The finite set of overlapping (non-vertex-disjoint) valid cycle tuples for `r`. -/
def overlapTuples (d n g : ℕ) (r : Fin g → ℕ) : Finset (CycleTuple d n g r) :=
  (validTuples d n g r).filter (fun T => ¬ IsVertexDisjoint T)

/-- The product of falling factorials of cycle counts equals the number of valid cycle tuples
contained in `M`. -/
lemma prod_descFactorial_cycleCount_eq_card (d n g : ℕ) (r : Fin g → ℕ)
    (M : Configuration d n) :
    ∏ i : Fin g, (cycleCount d n (i.1 + 1) (Nat.succ_pos i.1) M).descFactorial (r i) =
      ((validTuples d n g r).filter (fun T => M.containsSet (tupleEdges T))).card := by
  let S : ∀ i : Fin g, Finset (Finset (Sym2 (HalfEdge d n))) := fun i =>
    (PotentialCycle d n (i.1 + 1) (Nat.succ_pos i.1)).filter (fun C => M.containsSet C)
  let t : ∀ i : Fin g, Finset (Fin (r i) → Finset (Sym2 (HalfEdge d n))) := fun i =>
    Finset.univ.filter (fun f => (∀ a, f a ∈ S i) ∧ Function.Injective f)
  have hEq : (validTuples d n g r).filter (fun T => M.containsSet (tupleEdges T)) =
      Fintype.piFinset t := by
    ext T
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [validTuples, Finset.mem_filter, Finset.mem_univ, true_and,
      IsValidTuple, PerfectMatching.containsSet, tupleEdges, Finset.mem_biUnion]
    constructor
    · rintro ⟨hval, hM⟩ i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun a => Finset.mem_filter.mpr ⟨(hval i).1 a, fun p hp => hM p ⟨i, a, hp⟩⟩,
        (hval i).2⟩
    · intro h
      refine ⟨fun i => ?_, fun p ⟨i, a, hp⟩ => ?_⟩
      · have hi := (Finset.mem_filter.mp (h i)).2
        exact ⟨fun a => (Finset.mem_filter.mp (hi.1 a)).1, hi.2⟩
      · exact (Finset.mem_filter.mp ((Finset.mem_filter.mp (h i)).2.1 a)).2 p hp
  rw [hEq, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hcard : (t i).card = Fintype.card (Fin (r i) ↪ S i) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun f =>
          ⟨fun a => ⟨f.1 a, (Finset.mem_filter.mp f.2).2.1 a⟩,
           fun a b h => (Finset.mem_filter.mp f.2).2.2 (congrArg Subtype.val h)⟩
        invFun := fun e =>
          ⟨fun a => (e a).1,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => (e a).2,
             fun a b h => e.injective (Subtype.ext h)⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
  rfl

/-- Linearity of expectation expresses the joint factorial moment as a sum of inclusion
probabilities over valid cycle tuples. -/
lemma expect_prod_descFactorial_eq_sum (d n g : ℕ) (r : Fin g → ℕ) :
    configExpect d n (fun M =>
      ∏ i : Fin g,
        ((cycleCount d n (i.1 + 1) (Nat.succ_pos i.1) M).descFactorial (r i) : ℝ)) =
      ∑ T ∈ validTuples d n g r, configProb d n (fun M => M.containsSet (tupleEdges T)) := by
  simp only [configExpect, finiteExpect, configProb, finiteProb, ← Finset.sum_div]
  congr 1
  simp only [← Nat.cast_prod, prod_descFactorial_cycleCount_eq_card, ← Nat.cast_sum]
  congr 1
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

/-- Every vertex-disjoint valid cycle tuple yields a partial matching of size `totalEdges r`. -/
lemma disjointTuple_edges_card_and_matching {d n g : ℕ} {r : Fin g → ℕ}
    {T : CycleTuple d n g r} (hT : T ∈ disjointTuples d n g r) :
    IsPartialMatching (tupleEdges T) ∧ (tupleEdges T).card = totalEdges r := by
  simp only [disjointTuples, validTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  rcases hT with ⟨hvalid, hdisj⟩
  have hspec : ∀ i (a : Fin (r i)), ∃ c : CycleSpec d n (i.1 + 1), c.edges (Nat.succ_pos i.1)
      = T i a := by
    intro i a
    have hmem := (hvalid i).1 a
    simp only [PotentialCycle, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    exact hmem
  have hpm : ∀ i (a : Fin (r i)), IsPartialMatching (T i a) := by
    intro i a
    rcases hspec i a with ⟨c, hc⟩
    rw [← hc]
    exact c.isPartialMatching_edges (Nat.succ_pos i.1)
  have hcard : ∀ i (a : Fin (r i)), (T i a).card = i.1 + 1 := by
    intro i a
    rcases hspec i a with ⟨c, hc⟩
    rw [← hc]
    exact c.card_edges (Nat.succ_pos i.1)
  have hmem_vert : ∀ i (a : Fin (r i)) {p} (_ : p ∈ T i a) {x} (_ : x ∈ p),
      x.1 ∈ edgeVertices (T i a) := by
    intro i a p hp x hx
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, hp, hx⟩⟩, rfl⟩
  have hdisj_edges : ∀ i₁ (a₁ : Fin (r i₁)) i₂ (a₂ : Fin (r i₂)),
      (i₁, a₁.1) ≠ (i₂, a₂.1) → Disjoint (T i₁ a₁) (T i₂ a₂) := by
    intro i₁ a₁ i₂ a₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    induction p using Sym2.ind with
    | _ x y =>
      exact Finset.disjoint_left.mp (hdisj i₁ a₁ i₂ a₂ hne)
        (hmem_vert i₁ a₁ hp₁ (Sym2.mem_iff.mpr (Or.inl rfl)))
        (hmem_vert i₂ a₂ hp₂ (Sym2.mem_iff.mpr (Or.inl rfl)))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    simp only [tupleEdges, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨i, a, hpa⟩
    exact (hpm i a).1 p hpa
  · intro p hp q hq hpq x ⟨hxp, hxq⟩
    simp only [tupleEdges, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp hq
    rcases hp with ⟨i₁, a₁, hp₁⟩
    rcases hq with ⟨i₂, a₂, hq₂⟩
    by_cases hne : (i₁, a₁.1) = (i₂, a₂.1)
    · rcases Prod.mk.inj hne with ⟨rfl, ha⟩
      have ha' : a₁ = a₂ := Fin.ext ha
      subst ha'
      exact (hpm i₁ a₁).2 p hp₁ q hq₂ hpq x ⟨hxp, hxq⟩
    · exact Finset.disjoint_left.mp (hdisj i₁ a₁ i₂ a₂ hne)
        (hmem_vert i₁ a₁ hp₁ hxp) (hmem_vert i₂ a₂ hq₂ hxq)
  · rw [tupleEdges, Finset.card_biUnion]
    · simp only [totalEdges]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_biUnion]
      · simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_comm]
      · intro a₁ _ a₂ _ hne
        exact hdisj_edges i a₁ i a₂ (fun h => hne (Fin.ext (Prod.mk.inj h).2))
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_biUnion_left]
      intro a₁ _
      rw [Finset.disjoint_biUnion_right]
      intro a₂ _
      exact hdisj_edges i₁ a₁ i₂ a₂ (fun h => hne (Prod.mk.inj h).1)

end PaperLib.Probability.Combinatorics.BollobasWormaldShortCycles
