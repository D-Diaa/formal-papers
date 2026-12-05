module

public import PaperLib.Computability.Complexity.RatPoly.IntArith
public import PaperLib.Computability.Complexity.RatPoly.Polynomial

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Quartic Sum-of-Squares-of-Quadratics Builder

This module constructs polynomial-time dense `Computability.encodeRatPoly 4` encoders for weighted
sums of squares of integer-coefficient quadratic polynomials
`∑ r ∈ Finset.range (K a), MvPolynomial.C (w (a, r) : ℚ) * q a r ^ 2` (and their `1 / 2` multiples)
by enumerating canonical duplicate-free antidiagonal splits of sorted monomial variable lists of
length at most `4`.

## Main declarations

- `Computability.canonicalSplits`, `Computability.canonicalSplits_monomialVarList_spec`,
  `Computability.coeff_sq_eq_sum_canonicalSplits`: canonical duplicate-free bijection between splits
  of `monomialVarList s` and `Finset.antidiagonal s`.
- `Computability.varListToMonomial_singleton`, `Computability.varListToMonomial_pair`:
  characterization of degree-`≤ 2` multi-indices from their variable lists.
- `Computability.computableInPolyTime_encodeUnaryPow2List_cons`,
  `Computability.computableInPolyTime_encodeRatPoly_sum_sq_quad`,
  `Computability.computableInPolyTime_encodeRatPoly_half_sum_sq_quad`.
-/

public section

namespace Computability

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

/-! ### Section 1: Degree-`≤ 2` Monomial Helpers and Canonical Antidiagonal Splits -/

/-- A single-element variable list `[i.1]` maps to `Finsupp.single i 1`. -/
@[simp, grind =] theorem varListToMonomial_singleton {n : ℕ} (i : Fin n) :
    varListToMonomial n [i.1] = Finsupp.single i 1 := by
  ext j
  rw [varListToMonomial_apply, Finsupp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, show i.1 ≠ j.1 from fun heq ↦ h (Fin.ext heq)]

/-- A two-element variable list `[i.1, j.1]` maps to `Finsupp.single i 1 + Finsupp.single j 1`. -/
@[simp, grind =] theorem varListToMonomial_pair {n : ℕ} (i j : Fin n) :
    varListToMonomial n [i.1, j.1] = Finsupp.single i 1 + Finsupp.single j 1 := by
  change varListToMonomial n ([i.1] ++ [j.1]) = _
  rw [varListToMonomial_append, varListToMonomial_singleton, varListToMonomial_singleton]

private lemma pairwise_lt_finRange : ∀ n : ℕ, (List.finRange n).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [List.finRange_succ, List.pairwise_cons]
    refine ⟨fun a ha ↦ ?_,
      List.pairwise_map.mpr ((pairwise_lt_finRange n).imp Fin.succ_lt_succ_iff.mpr)⟩
    rcases List.mem_map.mp ha with ⟨j, _, rfl⟩
    exact Fin.succ_pos j

private lemma pairwise_le_monomialVarList {n : ℕ} (s : Fin n →₀ ℕ) :
    (monomialVarList s).Pairwise (· ≤ ·) := by
  rw [monomialVarList_def]
  suffices ∀ l : List (Fin n), l.Pairwise (· < ·) →
      (l.flatMap fun i ↦ List.replicate (s i) i.1).Pairwise (· ≤ ·) from
    this (List.finRange n) (pairwise_lt_finRange n)
  intro l hl
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih hl.2, fun u hu v hv ↦ ?_⟩
    rcases List.mem_replicate.mp hu with ⟨_, rfl⟩
    rcases List.mem_flatMap.mp hv with ⟨b, hb, hvb⟩
    rcases List.mem_replicate.mp hvb with ⟨_, rfl⟩
    exact Fin.val_le_of_le (hl.1 b hb).le

/-- Three-case classification of every multi-index `s ∈ monomialsOfDegreeLE n 2`: `s = 0` with
`monomialVarList s = []`, `s = Finsupp.single u 1` with `monomialVarList s = [u.1]`, or
`s = Finsupp.single u 1 + Finsupp.single v 1` with `u.1 ≤ v.1` and
`monomialVarList s = [u.1, v.1]`. -/
theorem mem_monomialsOfDegreeLE_two_cases {n : ℕ} {s : Fin n →₀ ℕ}
    (hs : s ∈ monomialsOfDegreeLE n 2) :
    (monomialVarList s = [] ∧ s = 0) ∨
      (∃ u : Fin n, monomialVarList s = [u.1] ∧ s = Finsupp.single u 1) ∨
      (∃ u v : Fin n, u.1 ≤ v.1 ∧ monomialVarList s = [u.1, v.1] ∧
        s = Finsupp.single u 1 + Finsupp.single v 1) := by
  have hlen : (monomialVarList s).length ≤ 2 := by
    rw [length_monomialVarList]; exact (mem_monomialsOfDegreeLE_iff s).mp hs
  have hlt : ∀ u ∈ monomialVarList s, u < n := fun _ ↦ lt_of_mem_monomialVarList
  have hsorted : (monomialVarList s).Pairwise (· ≤ ·) := pairwise_le_monomialVarList s
  have hs_eq : s = varListToMonomial n (monomialVarList s) :=
    (varListToMonomial_monomialVarList s).symm
  match hvs : monomialVarList s with
  | [] =>
    rw [hvs, varListToMonomial_nil] at hs_eq
    exact Or.inl ⟨rfl, hs_eq⟩
  | [u] =>
    have hu : u < n := hlt u (by simp [hvs])
    rw [hvs] at hs_eq
    exact Or.inr (Or.inl ⟨⟨u, hu⟩, rfl, hs_eq.trans (varListToMonomial_singleton ⟨u, hu⟩)⟩)
  | [u, v] =>
    have hu : u < n := hlt u (by simp [hvs])
    have hv : v < n := hlt v (by simp [hvs])
    have huv : u ≤ v := by simpa [hvs] using hsorted
    rw [hvs] at hs_eq
    exact Or.inr (Or.inr ⟨⟨u, hu⟩, ⟨v, hv⟩, huv, rfl,
      hs_eq.trans (varListToMonomial_pair ⟨u, hu⟩ ⟨v, hv⟩)⟩)
  | _ :: _ :: _ :: _ =>
    rw [hvs] at hlen; simp at hlen

private lemma finsupp_single_add_single_eq_iff {σ : Type*} {i j u v : σ} :
    Finsupp.single i (1 : ℕ) + Finsupp.single j 1 =
      Finsupp.single u 1 + Finsupp.single v 1 ↔ (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hi : ((Finsupp.single u (1 : ℕ) + Finsupp.single v 1 : σ →₀ ℕ) i) ≠ 0 := by
      rw [← h, Finsupp.add_apply]; simp
    rw [Finsupp.add_apply] at hi
    have hiu_or : i = u ∨ i = v := by
      by_contra hc; push Not at hc
      rw [Finsupp.single_eq_of_ne hc.1, Finsupp.single_eq_of_ne hc.2] at hi
      exact hi rfl
    rcases hiu_or with rfl | rfl
    · exact Or.inl ⟨rfl, (Finsupp.single_left_inj (by decide)).mp (add_left_cancel h)⟩
    · rw [add_comm (Finsupp.single u 1)] at h
      exact Or.inr ⟨rfl, (Finsupp.single_left_inj (by decide)).mp (add_left_cancel h)⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, add_comm _ _]

/-- Constant coefficient of `MvPolynomial.X i`. -/
theorem coeff_X_zero {σ R : Type*} [CommSemiring R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).coeff 0 = 0 := by
  classical simp [MvPolynomial.coeff_X]

/-- Degree-`1` coefficient of `MvPolynomial.X i` at `Finsupp.single u 1`. -/
theorem coeff_X_single_one {σ R : Type*} [DecidableEq σ] [CommSemiring R] (i u : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).coeff (Finsupp.single u 1) =
      if i = u then 1 else 0 := by
  rw [MvPolynomial.coeff_X]
  simp [Finsupp.single_left_inj]

/-- Degree-`2` coefficient of `MvPolynomial.X i` at `Finsupp.single u 1 + Finsupp.single v 1`. -/
theorem coeff_X_pair_one {σ R : Type*} [CommSemiring R] (i u v : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).coeff (Finsupp.single u 1 + Finsupp.single v 1) = 0 := by
  classical
  rw [MvPolynomial.coeff_X, ite_eq_right_iff]
  intro h
  have hsum : (Finsupp.single i (1 : ℕ)).sum (fun _ e ↦ e) =
      (Finsupp.single u (1 : ℕ) + Finsupp.single v 1).sum (fun _ e ↦ e) :=
    congrArg (fun f ↦ f.sum fun _ e ↦ e) h
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hsum
  simp at hsum

private lemma X_mul_X_eq_monomial {σ R : Type*} [CommSemiring R] (i j : σ) :
    (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X j =
      MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]

/-- Constant coefficient of `MvPolynomial.X i * MvPolynomial.X j`. -/
theorem coeff_X_mul_X_zero {σ R : Type*} [CommSemiring R] (i j : σ) :
    ((MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X j).coeff 0 = 0 := by
  classical
  rw [X_mul_X_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff]
  intro h
  have hi := congrArg (fun f : σ →₀ ℕ ↦ f i) h
  simp at hi

/-- Degree-`1` coefficient of `MvPolynomial.X i * MvPolynomial.X j` at `Finsupp.single u 1`. -/
theorem coeff_X_mul_X_single_one {σ R : Type*} [CommSemiring R] (i j u : σ) :
    ((MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X j).coeff (Finsupp.single u 1) = 0 := by
  classical
  rw [X_mul_X_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff]
  intro h
  have hsum : (Finsupp.single i (1 : ℕ) + Finsupp.single j 1).sum (fun _ e ↦ e) =
      (Finsupp.single u (1 : ℕ)).sum (fun _ e ↦ e) :=
    congrArg (fun f ↦ f.sum fun _ e ↦ e) h
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hsum
  simp at hsum

/-- Degree-`2` coefficient of `MvPolynomial.X i * MvPolynomial.X j` at
`Finsupp.single u 1 + Finsupp.single v 1`. -/
theorem coeff_X_mul_X_pair_one {σ R : Type*} [DecidableEq σ] [CommSemiring R] (i j u v : σ) :
    ((MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X j).coeff
      (Finsupp.single u 1 + Finsupp.single v 1) =
      if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then 1 else 0 := by
  rw [X_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
  simp only [finsupp_single_add_single_eq_iff]

/-- Degree-`2` coefficient of `MvPolynomial.X i ^ 2` at
`Finsupp.single u 1 + Finsupp.single v 1`. -/
theorem coeff_X_sq_pair_one {σ R : Type*} [DecidableEq σ] [CommSemiring R] (i u v : σ) :
    ((MvPolynomial.X i : MvPolynomial σ R) ^ 2).coeff
      (Finsupp.single u 1 + Finsupp.single v 1) =
      if i = u ∧ i = v then 1 else 0 := by
  rw [sq, coeff_X_mul_X_pair_one]
  split_ifs <;> tauto

/-- Canonical duplicate-free enumeration of multiset splits `(u₁, u₂)` of a sorted variable list
`vs : List ℕ`, breaking symmetry between identical variables by placing `v` only on the left
whenever `u₁` already begins with `v`. -/
def canonicalSplits : List ℕ → List (List ℕ × List ℕ)
  | [] => [([], [])]
  | v :: vs =>
    (canonicalSplits vs).flatMap fun p ↦
      if p.1.head? = some v then [(v :: p.1, p.2)]
      else [(v :: p.1, p.2), (p.1, v :: p.2)]

/-- Definitional equality for `canonicalSplits []`. -/
@[simp, grind =] lemma canonicalSplits_nil : canonicalSplits [] = [([], [])] := by rfl

/-- Definitional equality for `canonicalSplits (v :: vs)`. -/
lemma canonicalSplits_cons (v : ℕ) (vs : List ℕ) :
    canonicalSplits (v :: vs) =
      (canonicalSplits vs).flatMap fun p ↦
        if p.1.head? = some v then [(v :: p.1, p.2)]
        else [(v :: p.1, p.2), (p.1, v :: p.2)] := by rfl

private lemma canonicalSplits_map_succ (vs : List ℕ) :
    canonicalSplits (vs.map (· + 1)) =
      (canonicalSplits vs).map fun p ↦ (p.1.map (· + 1), p.2.map (· + 1)) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons, canonicalSplits_cons, ih, List.flatMap_map, canonicalSplits_cons,
      List.map_flatMap]
    refine List.flatMap_congr fun ⟨u₁, u₂⟩ _ ↦ ?_
    cases u₁ with
    | nil => simp
    | cons w ws =>
      by_cases hw : w = v <;> simp [hw]

private lemma zero_not_mem_left_of_map_succ {vs : List ℕ} {p : List ℕ × List ℕ}
    (hp : p ∈ canonicalSplits (vs.map (· + 1))) : 0 ∉ p.1 := by
  rw [canonicalSplits_map_succ, List.mem_map] at hp
  rcases hp with ⟨⟨u₁, _⟩, _, rfl⟩
  simp

private lemma canonicalSplits_replicate_zero_append (e₀ : ℕ) (l : List ℕ)
    (hl : ∀ p ∈ canonicalSplits l, 0 ∉ p.1) :
    canonicalSplits (List.replicate e₀ 0 ++ l) =
      (canonicalSplits l).flatMap fun p ↦
        (List.range (e₀ + 1)).map fun k ↦
          (List.replicate (e₀ - k) 0 ++ p.1, List.replicate k 0 ++ p.2) := by
  induction e₀ with
  | zero => simp
  | succ e₀ ih =>
    rw [List.replicate_succ, List.cons_append, canonicalSplits_cons, ih, List.flatMap_assoc]
    refine List.flatMap_congr fun ⟨u₁, u₂⟩ hp ↦ ?_
    have hu₁ : u₁.head? ≠ some 0 := by
      intro h0
      exact hl (u₁, u₂) hp (List.mem_of_head? h0)
    have hflat_single : ∀ {α β : Type} (f : α → β) (xs : List α),
        xs.flatMap (fun k ↦ [f k]) = xs.map f := fun f xs ↦ by
      induction xs with
      | nil => rfl
      | cons _ _ ihx => simp [ihx]
    have hinit : ((List.range (e₀ + 1)).map fun k ↦
          (List.replicate (e₀ - k) 0 ++ u₁, List.replicate k 0 ++ u₂)).flatMap
          (fun q : List ℕ × List ℕ ↦
            if q.1.head? = some 0 then [(0 :: q.1, q.2)] else [(0 :: q.1, q.2), (q.1, 0 :: q.2)]) =
        ((List.range e₀).map fun k ↦
          (List.replicate (e₀ + 1 - k) 0 ++ u₁, List.replicate k 0 ++ u₂)) ++
          [(0 :: u₁, List.replicate e₀ 0 ++ u₂), (u₁, List.replicate (e₀ + 1) 0 ++ u₂)] := by
      rw [List.range_succ, List.map_append, List.flatMap_append]
      congr 1
      · rw [List.flatMap_map]
        have hsingle : ∀ k ∈ List.range e₀,
            (if (List.replicate (e₀ - k) 0 ++ u₁).head? = some 0 then
              [(0 :: (List.replicate (e₀ - k) 0 ++ u₁), List.replicate k 0 ++ u₂)]
            else
              [(0 :: (List.replicate (e₀ - k) 0 ++ u₁), List.replicate k 0 ++ u₂),
               (List.replicate (e₀ - k) 0 ++ u₁, 0 :: (List.replicate k 0 ++ u₂))]) =
            [(List.replicate (e₀ + 1 - k) 0 ++ u₁, List.replicate k 0 ++ u₂)] := by
          intro k hk
          rw [List.mem_range] at hk
          obtain ⟨m, hm⟩ : ∃ m, e₀ - k = m + 1 := ⟨e₀ - k - 1, by omega⟩
          have hm1 : e₀ + 1 - k = m + 2 := by omega
          rw [hm, hm1, List.replicate_succ, List.cons_append]
          simp [List.replicate_succ]
        exact (List.flatMap_congr hsingle).trans (hflat_single _ _)
      · simp [hu₁, List.replicate_succ]
    rw [hinit, List.range_succ (n := e₀ + 1), List.range_succ (n := e₀),
      List.map_append, List.map_append]
    simp [List.append_assoc, List.replicate_succ]

private lemma monomialVarList_cons_eq {n : ℕ} (e₀ : ℕ) (t : Fin n →₀ ℕ) :
    monomialVarList (Finsupp.cons e₀ t) =
      List.replicate e₀ 0 ++ (monomialVarList t).map (· + 1) := by
  simp only [monomialVarList_def, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
    Finsupp.cons_zero, Fin.val_zero, Finsupp.cons_succ, Fin.val_succ]
  congr 1
  have hstep : ∀ l : List (Fin n),
      (l.flatMap fun i ↦ List.replicate (t i) (i.1 + 1)) =
        (l.flatMap fun i ↦ List.replicate (t i) i.1).map (· + 1) := fun l ↦ by
    induction l with
    | nil => rfl
    | cons _ _ ihl => simp [List.map_append, List.map_replicate, ihl]
  exact hstep (List.finRange n)

private lemma varListToMonomial_cons_eq {n : ℕ} (k : ℕ) (u : List ℕ) :
    varListToMonomial (n + 1) (List.replicate k 0 ++ u.map (· + 1)) =
      Finsupp.cons k (varListToMonomial n u) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [varListToMonomial_apply, Fin.val_zero, Finsupp.cons_zero, List.count_append,
      List.count_replicate_self]
    have h0 : (u.map (· + 1)).count 0 = 0 :=
      List.count_eq_zero.mpr (by simp)
    omega
  · simp only [varListToMonomial_apply, Fin.val_succ, Finsupp.cons_succ, List.count_append]
    have hrep : (List.replicate k 0).count (j.1 + 1) = 0 :=
      List.count_eq_zero.mpr (by simp)
    have hmap : (u.map (· + 1)).count (j.1 + 1) = u.count j.1 :=
      List.count_map_of_injective u (· + 1) (fun _ _ h ↦ Nat.succ.inj h) j.1
    omega

/-- Combined structural theorem for `canonicalSplits (monomialVarList s)`:
1. Every `(u₁, u₂) ∈ canonicalSplits (monomialVarList s)` consists of canonical variable lists
   `u₁ = monomialVarList (varListToMonomial n u₁)` and
   `u₂ = monomialVarList (varListToMonomial n u₂)`.
2. Mapping `(varListToMonomial n p.1, varListToMonomial n p.2)` over
   `canonicalSplits (monomialVarList s)` is duplicate-free (`Nodup`).
3. Its image is the exact `Finset.antidiagonal s` (`t₁ + t₂ = s`). -/
theorem canonicalSplits_monomialVarList_spec {n : ℕ} (s : Fin n →₀ ℕ) :
    (∀ p ∈ canonicalSplits (monomialVarList s),
      p.1 = monomialVarList (varListToMonomial n p.1) ∧
        p.2 = monomialVarList (varListToMonomial n p.2)) ∧
    (((canonicalSplits (monomialVarList s)).map fun p ↦
      (varListToMonomial n p.1, varListToMonomial n p.2)).Nodup) ∧
    (∀ q : (Fin n →₀ ℕ) × (Fin n →₀ ℕ),
      q ∈ ((canonicalSplits (monomialVarList s)).map fun p ↦
        (varListToMonomial n p.1, varListToMonomial n p.2)) ↔ q.1 + q.2 = s) := by
  induction n with
  | zero =>
    have hs : s = 0 := Subsingleton.elim s 0
    subst hs
    refine ⟨by simp, by simp, fun ⟨q₁, q₂⟩ ↦ ?_⟩
    have hq₁ : q₁ = 0 := Subsingleton.elim q₁ 0
    have hq₂ : q₂ = 0 := Subsingleton.elim q₂ 0
    subst hq₁; subst hq₂; simp
  | succ n ih =>
    have hs_eq : s = Finsupp.cons (s 0) (Finsupp.tail s) := (Finsupp.cons_tail s).symm
    rw [hs_eq]
    set e₀ := s 0
    set t := Finsupp.tail s
    obtain ⟨hnorm, hnodup, hmem⟩ := ih t
    have hcs : canonicalSplits (monomialVarList (Finsupp.cons e₀ t)) =
        (canonicalSplits (monomialVarList t)).flatMap fun p ↦
          (List.range (e₀ + 1)).map fun k ↦
            (List.replicate (e₀ - k) 0 ++ p.1.map (· + 1),
             List.replicate k 0 ++ p.2.map (· + 1)) := by
      rw [monomialVarList_cons_eq,
        canonicalSplits_replicate_zero_append e₀ _ (fun _ hp ↦ zero_not_mem_left_of_map_succ hp),
        canonicalSplits_map_succ, List.flatMap_map]
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rw [hcs, List.mem_flatMap] at hq
      rcases hq with ⟨⟨u₁, u₂⟩, hp, hk⟩
      rcases List.mem_map.mp hk with ⟨k, _, rfl⟩
      obtain ⟨hu₁, hu₂⟩ := hnorm (u₁, u₂) hp
      dsimp only at hu₁ hu₂ ⊢
      rw [varListToMonomial_cons_eq, varListToMonomial_cons_eq, monomialVarList_cons_eq,
        monomialVarList_cons_eq, ← hu₁, ← hu₂]
      exact ⟨rfl, rfl⟩
    · rw [hcs, List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun ⟨u₁, u₂⟩ _ ↦ ?_, ?_⟩
      · rw [List.map_map]
        refine List.nodup_range.map fun k₁ k₂ heq ↦ ?_
        dsimp only [Function.comp_apply] at heq
        rw [varListToMonomial_cons_eq, varListToMonomial_cons_eq, varListToMonomial_cons_eq,
          varListToMonomial_cons_eq, Prod.mk.injEq] at heq
        simpa using congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f 0) heq.2
      · rw [List.Nodup, List.pairwise_map] at hnodup
        refine hnodup.imp fun {p₁ p₂} hne ↦ List.disjoint_left.mpr fun q hq₁ hq₂ ↦ hne ?_
        dsimp only at hq₁ hq₂
        rw [List.map_map, List.mem_map] at hq₁ hq₂
        rcases hq₁ with ⟨k₁, _, hq₁⟩
        rcases hq₂ with ⟨k₂, _, hq₂⟩
        dsimp only [Function.comp_apply] at hq₁ hq₂
        rw [varListToMonomial_cons_eq, varListToMonomial_cons_eq] at hq₁ hq₂
        have heq := hq₁.trans hq₂.symm
        rw [Prod.mk.injEq] at heq
        exact Prod.ext
          (by simpa [Finsupp.tail_cons] using congrArg Finsupp.tail heq.1)
          (by simpa [Finsupp.tail_cons] using congrArg Finsupp.tail heq.2)
    · rintro ⟨q₁, q₂⟩
      rw [hcs, List.map_flatMap, List.mem_flatMap]
      constructor
      · rintro ⟨⟨u₁, u₂⟩, hp, hk⟩
        rw [List.map_map, List.mem_map] at hk
        rcases hk with ⟨k, hk_mem, heq⟩
        rw [List.mem_range] at hk_mem
        dsimp only [Function.comp_apply] at heq
        rw [varListToMonomial_cons_eq, varListToMonomial_cons_eq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have ht_sum : varListToMonomial n u₁ + varListToMonomial n u₂ = t :=
          (hmem _).mp (List.mem_map.mpr ⟨(u₁, u₂), hp, rfl⟩)
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp; omega
        · simpa using congrArg (fun f : Fin n →₀ ℕ ↦ f j) ht_sum
      · intro hsum
        have ht_sum : Finsupp.tail q₁ + Finsupp.tail q₂ = t := by
          ext j
          simpa [Finsupp.tail_apply] using congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f j.succ) hsum
        have h0_sum : q₁ 0 + q₂ 0 = e₀ := by
          simpa using congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f 0) hsum
        obtain ⟨⟨u₁, u₂⟩, hp, htu⟩ :=
          List.mem_map.mp ((hmem (Finsupp.tail q₁, Finsupp.tail q₂)).mpr ht_sum)
        rw [Prod.mk.injEq] at htu
        refine ⟨(u₁, u₂), hp, ?_⟩
        rw [List.map_map, List.mem_map]
        refine ⟨q₂ 0, List.mem_range.mpr (by omega), ?_⟩
        dsimp only [Function.comp_apply]
        rw [varListToMonomial_cons_eq, varListToMonomial_cons_eq, htu.1, htu.2,
          show e₀ - q₂ 0 = q₁ 0 by omega, Finsupp.cons_tail, Finsupp.cons_tail]

/-- The coefficient of `s` in `q ^ 2` equals the sum over `canonicalSplits (monomialVarList s)` of
`q.coeff (varListToMonomial n p.1) * q.coeff (varListToMonomial n p.2)`. -/
theorem coeff_sq_eq_sum_canonicalSplits {n : ℕ} (q : MvPolynomial (Fin n) ℚ)
    (s : Fin n →₀ ℕ) :
    (q ^ 2).coeff s =
      ((canonicalSplits (monomialVarList s)).map fun p ↦
        q.coeff (varListToMonomial n p.1) * q.coeff (varListToMonomial n p.2)).sum := by
  obtain ⟨_, hnodup, hmem⟩ := canonicalSplits_monomialVarList_spec s
  let L := (canonicalSplits (monomialVarList s)).map fun p ↦
    (varListToMonomial n p.1, varListToMonomial n p.2)
  have hfinset : L.toFinset = Finset.antidiagonal s := by
    ext x; simp [L, hmem]
  rw [sq, MvPolynomial.coeff_mul, ← hfinset, List.sum_toFinset _ hnodup, List.map_map]
  rfl

/-! ### Section 2: Right-to-Left Bounded Evaluation of `canonicalSplits` -/

private def revSplits : List ℕ → List ℕ → List ℕ → List (List ℕ × List ℕ)
  | [], u₁, u₂ => [(u₁, u₂)]
  | v :: rbs, u₁, u₂ =>
    if u₁.head? = some v then
      revSplits rbs (v :: u₁) u₂
    else
      revSplits rbs (v :: u₁) u₂ ++ revSplits rbs u₁ (v :: u₂)

private lemma revSplits_append_singleton (rbs : List ℕ) (v : ℕ) (u₁ u₂ : List ℕ) :
    revSplits (rbs ++ [v]) u₁ u₂ =
      (revSplits rbs u₁ u₂).flatMap fun p ↦
        if p.1.head? = some v then [(v :: p.1, p.2)]
        else [(v :: p.1, p.2), (p.1, v :: p.2)] := by
  induction rbs generalizing u₁ u₂ with
  | nil => simp [revSplits]
  | cons w rbs ih =>
    simp only [List.cons_append, revSplits]
    split_ifs <;> simp [ih, List.flatMap_append]

private lemma revSplits_reverse_eq_canonicalSplits (vs : List ℕ) :
    revSplits vs.reverse [] [] = canonicalSplits vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.reverse_cons, revSplits_append_singleton, ih, canonicalSplits_cons]

/-- Bounded-depth right-to-left evaluation of
`∑ (u₁, u₂) ∈ canonicalSplits (vs.take idx), q u₁ * q u₂`. -/
def splitSuffixSum (q : List ℕ → ℤ) (vs : List ℕ) : ℕ → ℕ → List ℕ → List ℕ → ℤ
  | 0, _, u₁, u₂ => q u₁ * q u₂
  | rem + 1, idx, u₁, u₂ =>
    if idx = 0 then q u₁ * q u₂
    else
      let v := vs.getD (idx - 1) 0
      if u₁.head? = some v then
        splitSuffixSum q vs rem (idx - 1) (v :: u₁) u₂
      else
        splitSuffixSum q vs rem (idx - 1) (v :: u₁) u₂ +
          splitSuffixSum q vs rem (idx - 1) u₁ (v :: u₂)

private lemma splitSuffixSum_eq_revSplits (q : List ℕ → ℤ) (vs : List ℕ) :
    ∀ (idx rem : ℕ), idx ≤ rem → idx ≤ vs.length → ∀ (u₁ u₂ : List ℕ),
      splitSuffixSum q vs rem idx u₁ u₂ =
        ((revSplits (vs.take idx).reverse u₁ u₂).map fun p ↦ q p.1 * q p.2).sum := by
  intro idx
  induction idx with
  | zero =>
    intro rem _ _ u₁ u₂
    cases rem <;> simp [splitSuffixSum, revSplits]
  | succ k ih =>
    intro rem hrem hidx u₁ u₂
    rcases rem with _ | rem
    · omega
    · have htake : (vs.take (k + 1)).reverse = vs.getD k 0 :: (vs.take k).reverse := by
        rw [List.take_succ_eq_append_getElem (by omega), List.reverse_append,
          List.reverse_singleton, List.singleton_append, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]
        rfl
      simp only [splitSuffixSum, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, htake, revSplits]
      split_ifs
      · exact ih rem (by omega) (by omega) _ _
      · rw [ih rem (by omega) (by omega), ih rem (by omega) (by omega), List.map_append,
          List.sum_append]

private lemma splitSuffixSum_eq_canonicalSplits (q : List ℕ → ℤ) (vs : List ℕ) {rem : ℕ}
    (hvs : vs.length ≤ rem) :
    splitSuffixSum q vs rem vs.length [] [] =
      ((canonicalSplits vs).map fun p ↦ q p.1 * q p.2).sum := by
  rw [splitSuffixSum_eq_revSplits q vs vs.length rem hvs le_rfl [] [], List.take_length,
    revSplits_reverse_eq_canonicalSplits]

/-! ### Section 3: Polynomial-Time `encodeUnaryPow2List` Cons & Sum-of-Squares-of-Quadratics -/

/-- Prepending a unary natural `v` to `vs : List ℕ` in `encodeUnaryPow2List` is computable in
polynomial time. -/
theorem computableInPolyTime_encodeUnaryPow2List_cons :
    ComputableInPolyTime (encodeProdList unaryUnit encodeUnaryPow2List) encodeUnaryPow2List
      (fun p : ℕ × List ℕ ↦ p.1 :: p.2) := by
  let enc0 := (id : List Bool → List Bool)
  let enc := encodeProdList unaryUnit encodeUnaryPow2List
  have hhead := (((pfst (ea := unaryUnit) (eb := encodeUnaryPow2List)).prodMk
    (pconst (ea := enc) 1)).comp computableInPolyTime_encodeBinaryPowTwoMul).comp
      computableInPolyTime_wrapBinaryNatBits
  have htail := (psnd (ea := unaryUnit) (eb := encodeUnaryPow2List)).comp
    ((computableInPolyTime_id enc0).reencode
      (ea := encodeUnaryPow2List) (eb := enc0) (f := encodeUnaryPow2List) fun _ ↦ rfl)
  refine ((hhead.prodMk htail).comp computableInPolyTime_list_append).of_encode_eq fun ⟨v, vs⟩ ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [encodeUnaryPow2List_cons, Nat.mul_one, wrapBinaryNatBits_encodeBinaryNat]

private lemma computableInPolyTime_splitSuffixSum {β βΓ : Type} {eb : β → List βΓ}
    (q : β × List ℕ → ℤ)
    (hq : ComputableInPolyTime (encodeProdList eb encodeUnaryPow2List) encodeBinaryRat
      (fun p ↦ (q p : ℚ))) :
    ∀ rem : ℕ,
      ComputableInPolyTime
        (encodeProdList eb
          (encodeProdList encodeUnaryPow2List
            (encodeProdList unaryUnit
              (encodeProdList encodeUnaryPow2List encodeUnaryPow2List))))
        encodeBinaryRat
        (fun s : β × (List ℕ × (ℕ × (List ℕ × List ℕ))) ↦
          (splitSuffixSum (fun u ↦ q (s.1, u)) s.2.1 rem s.2.2.1 s.2.2.2.1 s.2.2.2.2 : ℚ)) := by
  rcases computableInPolyTime_iff.mp hq with ⟨Mq⟩
  let _ := Mq.tm.Γk₀Fin
  have : Finite (βΓ ⊕ Bool) := Finite.of_equiv _ Mq.inputAlphabet
  have : Finite βΓ := Finite.of_injective (Sum.inl : βΓ → βΓ ⊕ Bool) Sum.inl_injective
  let stateEnc := encodeProdList eb
    (encodeProdList encodeUnaryPow2List
      (encodeProdList unaryUnit
        (encodeProdList encodeUnaryPow2List encodeUnaryPow2List)))
  have hb : ComputableInPolyTime stateEnc eb Prod.fst := pfst
  have hvs : ComputableInPolyTime stateEnc encodeUnaryPow2List (fun s ↦ s.2.1) := psnd.comp pfst
  have hidx : ComputableInPolyTime stateEnc unaryUnit (fun s ↦ s.2.2.1) :=
    (psnd.comp psnd).comp pfst
  have hu₁ : ComputableInPolyTime stateEnc encodeUnaryPow2List (fun s ↦ s.2.2.2.1) :=
    ((psnd.comp psnd).comp psnd).comp pfst
  have hu₂ : ComputableInPolyTime stateEnc encodeUnaryPow2List (fun s ↦ s.2.2.2.2) :=
    ((psnd.comp psnd).comp psnd).comp psnd
  have hbase : ComputableInPolyTime stateEnc encodeBinaryRat
      (fun s ↦ ((q (s.1, s.2.2.2.1) * q (s.1, s.2.2.2.2) : ℤ) : ℚ)) :=
    computableInPolyTime_intCast_mul ((hb.prodMk hu₁).comp hq) ((hb.prodMk hu₂).comp hq)
  intro rem
  induction rem with
  | zero => exact hbase
  | succ rem ih =>
    have hidx0 := (hidx.prodMk (pconst (ea := stateEnc) 0)).comp computableInPolyTime_eq_unary
    have hidx' := (hidx.prodMk (pconst (ea := stateEnc) 1)).comp computableInPolyTime_sub_unary
    have hv := (hvs.prodMk hidx').comp computableInPolyTime_unaryPow2List_getD
    have hu₁_ne := (((hu₁.comp computableInPolyTime_unaryPow2List_length).prodMk
      (pconst (ea := stateEnc) 0)).comp computableInPolyTime_eq_unary).not
    have hu₁_hd := (((hu₁.prodMk (pconst (ea := stateEnc) 0)).comp
      computableInPolyTime_unaryPow2List_getD).prodMk hv).comp computableInPolyTime_eq_unary
    have hcond := hu₁_ne.and hu₁_hd
    have hvu₁ := (hv.prodMk hu₁).comp computableInPolyTime_encodeUnaryPow2List_cons
    have hvu₂ := (hv.prodMk hu₂).comp computableInPolyTime_encodeUnaryPow2List_cons
    have hleft := (hb.prodMk (hvs.prodMk (hidx'.prodMk (hvu₁.prodMk hu₂)))).comp ih
    have hright := (hb.prodMk (hvs.prodMk (hidx'.prodMk (hu₁.prodMk hvu₂)))).comp ih
    have hboth := computableInPolyTime_intCast_add hleft hright
    refine (ComputableInPolyTime.ite hidx0 hbase
      (ComputableInPolyTime.ite hcond hleft hboth)).of_eq
      fun ⟨b, vs, idx, u₁, u₂⟩ ↦ ?_
    dsimp only [Function.comp_apply, splitSuffixSum]
    by_cases h0 : idx = 0
    · simp [h0]
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hhead_iff :
          (!(decide (u₁.length = 0)) && decide (u₁.getD 0 0 = vs.getD (idx - 1) 0)) =
            decide (u₁.head? = some (vs.getD (idx - 1) 0)) := by
        cases u₁ with
        | nil => simp
        | cons x xs => simp
      simp only [hhead_iff]
      by_cases hh : u₁.head? = some (vs.getD (idx - 1) 0) <;> simp [hh]

private lemma computableInPolyTime_sum_sq_quad_intCoeff {α αΓ : Type} {ea : α → List αΓ}
    (n K : α → ℕ) (w : α × ℕ → ℤ)
    (q : ∀ a, Fin (K a) → MvPolynomial (Fin (n a)) ℚ)
    (qCoeff : (α × ℕ) × List ℕ → ℤ)
    (hdim : ComputableInPolyTime ea unaryUnit n)
    (hK : ComputableInPolyTime ea unaryUnit K)
    (hw : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryRat
      (fun p ↦ (w p : ℚ)))
    (hqCoeff : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) encodeUnaryPow2List) encodeBinaryRat
      (fun p ↦ (qCoeff p : ℚ)))
    (hq_deg : ∀ a (r : Fin (K a)), (q a r).totalDegree ≤ 2)
    (hq_spec : ∀ a (r : Fin (K a)), ∀ s ∈ monomialsOfDegreeLE (n a) 2,
      (qCoeff ((a, r.1), monomialVarList s) : ℚ) = (q a r).coeff s) :
    ∃ c : α × List ℕ → ℤ,
      ComputableInPolyTime (encodeProdList ea encodeUnaryPow2List) encodeBinaryRat
        (fun p ↦ (c p : ℚ)) ∧
      ∀ a, ∀ s ∈ monomialsOfDegreeLE (n a) 4,
        (c (a, monomialVarList s) : ℚ) =
          (∑ r : Fin (K a), MvPolynomial.C (w (a, r.1) : ℚ) * q a r ^ 2).coeff s := by
  rcases computableInPolyTime_iff.mp hdim with ⟨Md⟩
  let _ := Md.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Md.inputAlphabet
  let qGuard : (α × ℕ) × List ℕ → ℤ := fun p ↦ if p.2.length ≤ 2 then qCoeff p else 0
  have hlen_le2 : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) encodeUnaryPow2List) encodeBool
      (fun p ↦ decide (p.2.length ≤ 2)) :=
    (((psnd (ea := encodeProdList ea unaryUnit)).comp
      computableInPolyTime_unaryPow2List_length).prodMk
      (pconst 2)).comp computableInPolyTime_le_unary
  have hqGuard : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) encodeUnaryPow2List) encodeBinaryRat
      (fun p ↦ (qGuard p : ℚ)) :=
    (ComputableInPolyTime.ite hlen_le2 hqCoeff (pconst (0 : ℚ))).of_eq fun p ↦ by
      dsimp only [qGuard]; by_cases h : p.2.length ≤ 2 <;> simp [h]
  have hsplit4 := computableInPolyTime_splitSuffixSum qGuard hqGuard 4
  let outerEnc := encodeProdList ea encodeUnaryPow2List
  let loopEnc := encodeProdList outerEnc unaryUnit
  have hK_outer : ComputableInPolyTime outerEnc unaryUnit (fun p ↦ K p.1) := pfst.comp hK
  have har : ComputableInPolyTime loopEnc (encodeProdList ea unaryUnit)
      (fun x : (α × List ℕ) × ℕ ↦ (x.1.1, x.2)) := (pfst.comp pfst).prodMk psnd
  have hvs_loop : ComputableInPolyTime loopEnc encodeUnaryPow2List
      (fun x : (α × List ℕ) × ℕ ↦ x.1.2) := pfst.comp psnd
  have hvslen := hvs_loop.comp computableInPolyTime_unaryPow2List_length
  have hsq_term : ComputableInPolyTime loopEnc encodeBinaryRat
      (fun x : (α × List ℕ) × ℕ ↦
        (splitSuffixSum (fun u ↦ qGuard ((x.1.1, x.2), u)) x.1.2 4 x.1.2.length [] [] : ℚ)) :=
    (har.prodMk (hvs_loop.prodMk (hvslen.prodMk
      ((pconst (ea := loopEnc) ([] : List ℕ)).prodMk (pconst ([] : List ℕ)))))).comp hsplit4
  have hw_term : ComputableInPolyTime loopEnc encodeBinaryRat
      (fun x : (α × List ℕ) × ℕ ↦ (w (x.1.1, x.2) : ℚ)) := har.comp hw
  have hterm := computableInPolyTime_intCast_mul hw_term hsq_term
  let c : α × List ℕ → ℤ := fun p ↦
    ∑ r ∈ Finset.range (K p.1),
      w (p.1, r) * splitSuffixSum (fun u ↦ qGuard ((p.1, r), u)) p.2 4 p.2.length [] []
  refine ⟨c, computableInPolyTime_intCast_sum_range (fun p : α × List ℕ ↦ K p.1)
    (fun x : (α × List ℕ) × ℕ ↦
      w (x.1.1, x.2) *
        splitSuffixSum (fun u ↦ qGuard ((x.1.1, x.2), u)) x.1.2 4 x.1.2.length [] [])
    hK_outer hterm, fun a s hs ↦ ?_⟩
  have hslen : (monomialVarList s).length ≤ 4 := by
    rw [length_monomialVarList]; exact (mem_monomialsOfDegreeLE_iff s).mp hs
  have hguard_eq : ∀ (r : Fin (K a)) (t : Fin (n a) →₀ ℕ),
      (qGuard ((a, r.1), monomialVarList t) : ℚ) = (q a r).coeff t := fun r t ↦ by
    dsimp only [qGuard]
    by_cases ht2 : (monomialVarList t).length ≤ 2
    · simp only [ht2, ↓reduceIte]
      rw [length_monomialVarList] at ht2
      exact hq_spec a r t ((mem_monomialsOfDegreeLE_iff t).mpr ht2)
    · simp only [ht2, ↓reduceIte, Int.cast_zero]
      rw [length_monomialVarList, not_le] at ht2
      have hnot : t ∉ (q a r).support := fun hmem ↦
        not_le_of_gt ht2 ((MvPolynomial.le_totalDegree hmem).trans (hq_deg a r))
      exact (MvPolynomial.notMem_support_iff.mp hnot).symm
  obtain ⟨hnorm, _, _⟩ := canonicalSplits_monomialVarList_spec s
  dsimp only [c]
  push_cast
  rw [MvPolynomial.coeff_sum, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_lt : r < K a := Finset.mem_range.mp hr
  simp only [hr_lt, ↓reduceDIte, MvPolynomial.coeff_C_mul]
  congr 1
  rw [splitSuffixSum_eq_canonicalSplits _ _ hslen, coeff_sq_eq_sum_canonicalSplits]
  push_cast
  rw [List.map_map]
  exact congrArg List.sum <| List.map_congr_left fun p hp ↦ by
    obtain ⟨hp1, hp2⟩ := hnorm p hp
    have h1 := hguard_eq ⟨r, hr_lt⟩ (varListToMonomial (n a) p.1)
    have h2 := hguard_eq ⟨r, hr_lt⟩ (varListToMonomial (n a) p.2)
    rw [← hp1] at h1
    rw [← hp2] at h2
    simp [Function.comp_apply, h1, h2]

private lemma cast_poly_coeff {m n : ℕ} {P : MvPolynomial (Fin m) ℚ}
    {Q : MvPolynomial (Fin n) ℚ} (hd : m = n) (hPQ : P = hd.symm ▸ Q)
    (s : Fin m →₀ ℕ) (hs : s ∈ monomialsOfDegreeLE m 4)
    (c : List ℕ → ℚ)
    (hc : ∀ t ∈ monomialsOfDegreeLE n 4, c (monomialVarList t) = Q.coeff t) :
    c (monomialVarList s) = P.coeff s := by
  subst hd
  rw [hPQ]
  exact hc s hs

/-- Polynomial-time dense `encodeRatPoly 4` builder for a weighted sum of squares of degree-`≤ 2`
integer-coefficient polynomials
`f a = ⟨n a, ∑ r : Fin (K a), MvPolynomial.C (w (a, r.1) : ℚ) * q a r ^ 2, ...⟩`.
Callers only need to verify `qCoeff ((a, r.1), monomialVarList s)` on multi-indices `s` of total
degree at most `2` (`monomialsOfDegreeLE (n a) 2`). -/
theorem computableInPolyTime_encodeRatPoly_sum_sq_quad {α αΓ : Type} {ea : α → List αΓ}
    (n K : α → ℕ) (w : α × ℕ → ℤ)
    (q : ∀ a, Fin (K a) → MvPolynomial (Fin (n a)) ℚ)
    (qCoeff : (α × ℕ) × List ℕ → ℤ)
    (f : α → RatPolyOfDegreeLE 4)
    (hdim : ComputableInPolyTime ea unaryUnit n)
    (hK : ComputableInPolyTime ea unaryUnit K)
    (hw : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryRat
      (fun p ↦ (w p : ℚ)))
    (hqCoeff : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) encodeUnaryPow2List) encodeBinaryRat
      (fun p ↦ (qCoeff p : ℚ)))
    (hq_deg : ∀ a (r : Fin (K a)), (q a r).totalDegree ≤ 2)
    (hq_spec : ∀ a (r : Fin (K a)), ∀ s ∈ monomialsOfDegreeLE (n a) 2,
      (qCoeff ((a, r.1), monomialVarList s) : ℚ) = (q a r).coeff s)
    (hf_dim : ∀ a, (f a).1 = n a)
    (hf_poly : ∀ a, (f a).2.1 =
      (hf_dim a).symm ▸ ∑ r : Fin (K a), MvPolynomial.C (w (a, r.1) : ℚ) * q a r ^ 2) :
    ComputableInPolyTime ea (encodeRatPoly 4) f := by
  obtain ⟨c, hc_poly, hc_spec⟩ :=
    computableInPolyTime_sum_sq_quad_intCoeff n K w q qCoeff hdim hK hw hqCoeff hq_deg hq_spec
  exact computableInPolyTime_encodeRatPoly_of_varList 4 f
    (hdim.of_eq fun a ↦ (hf_dim a).symm) _ hc_poly fun a s hs ↦
      cast_poly_coeff (hf_dim a) (hf_poly a) s hs (fun vs ↦ (c (a, vs) : ℚ)) (hc_spec a)

/-- Polynomial-time dense `encodeRatPoly 4` builder for `(1 / 2)` times a weighted sum of squares
of degree-`≤ 2` integer-coefficient polynomials. -/
theorem computableInPolyTime_encodeRatPoly_half_sum_sq_quad {α αΓ : Type} {ea : α → List αΓ}
    (n K : α → ℕ) (w : α × ℕ → ℤ)
    (q : ∀ a, Fin (K a) → MvPolynomial (Fin (n a)) ℚ)
    (qCoeff : (α × ℕ) × List ℕ → ℤ)
    (f : α → RatPolyOfDegreeLE 4)
    (hdim : ComputableInPolyTime ea unaryUnit n)
    (hK : ComputableInPolyTime ea unaryUnit K)
    (hw : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryRat
      (fun p ↦ (w p : ℚ)))
    (hqCoeff : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) encodeUnaryPow2List) encodeBinaryRat
      (fun p ↦ (qCoeff p : ℚ)))
    (hq_deg : ∀ a (r : Fin (K a)), (q a r).totalDegree ≤ 2)
    (hq_spec : ∀ a (r : Fin (K a)), ∀ s ∈ monomialsOfDegreeLE (n a) 2,
      (qCoeff ((a, r.1), monomialVarList s) : ℚ) = (q a r).coeff s)
    (hf_dim : ∀ a, (f a).1 = n a)
    (hf_poly : ∀ a, (f a).2.1 =
      (hf_dim a).symm ▸ (MvPolynomial.C (1 / 2 : ℚ) *
        ∑ r : Fin (K a), MvPolynomial.C (w (a, r.1) : ℚ) * q a r ^ 2)) :
    ComputableInPolyTime ea (encodeRatPoly 4) f := by
  obtain ⟨c, hc_poly, hc_spec⟩ :=
    computableInPolyTime_sum_sq_quad_intCoeff n K w q qCoeff hdim hK hw hqCoeff hq_deg hq_spec
  exact computableInPolyTime_encodeRatPoly_of_varList 4 f
    (hdim.of_eq fun a ↦ (hf_dim a).symm) _ (computableInPolyTime_intCast_half hc_poly)
    fun a s hs ↦
      cast_poly_coeff (hf_dim a) (hf_poly a) s hs (fun vs ↦ (c (a, vs) : ℚ) / 2) fun t ht ↦ by
        rw [MvPolynomial.coeff_C_mul, ← hc_spec a t ht]; ring

end Computability
