module

public import PaperLib.Dynamics.NilfactorGowers.HypergraphRemoval
public import PaperLib.Dynamics.NilfactorGowers.HypergraphTransference

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finitary Szemerédi Theorem and Varnavides Counting on `ZMod N`

This module deduces the finitary Szemerédi theorem (`szemeredi_nat`) from
`finitary_hypergraph_removal` via Solymosi's cyclic encoding on `ZMod (k * M + 1)`, and combines it
with Markov thresholding and Varnavides averaging to establish the dense cyclic counting lower
bound `dense_zmodAPCount_pos` required by `exists_nat_arithProg_of_genLinearForms`.

## Main declarations

* `Dynamics.szemeredi_nat`: finitary Szemerédi theorem for all lengths `k ≥ 2`.
* `Dynamics.dense_zmodAPCount_pos`: Varnavides `k`-AP counting lower bound for `[0, 1]`-valued
  functions of positive average on `ZMod N`.
-/

@[expose] public section

namespace Dynamics

open scoped BigOperators

/-! ### Section 1: Solymosi Encoding and Finitary Szemerédi Theorem -/

private lemma solymosi_term_eq_sum_erase {k P : ℕ} (j : Fin k)
    (x : Fin k → Fin P) :
    (-(∑ i : Fin k, (i.val : ZMod P) * ((x i).val : ZMod P)) +
        (j.val : ZMod P) * (∑ i : Fin k, ((x i).val : ZMod P))) =
      ∑ i ∈ Finset.univ.erase j,
        ((j.val : ZMod P) - (i.val : ZMod P)) * ((x i).val : ZMod P) := by
  have h1 : (-(∑ i : Fin k, (i.val : ZMod P) * ((x i).val : ZMod P)) +
        (j.val : ZMod P) * (∑ i : Fin k, ((x i).val : ZMod P))) =
      ∑ i : Fin k, ((j.val : ZMod P) - (i.val : ZMod P)) * ((x i).val : ZMod P) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  simp

private lemma solymosi_intersection_degenerate {k M : ℕ} (hk : 2 ≤ k)
    {S : Finset ℕ} (hS : S ⊆ Finset.range M)
    (hnoAP : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S)
    (x : Fin k → Fin (k * M + 1))
    (hx : ∀ j : Fin k,
      (-(∑ i : Fin k, (i.val : ZMod (k * M + 1)) * ((x i).val : ZMod (k * M + 1))) +
        (j.val : ZMod (k * M + 1)) *
          (∑ i : Fin k, ((x i).val : ZMod (k * M + 1)))).val ∈ S) :
    (∑ i : Fin k, ((x i).val : ZMod (k * M + 1))) = 0 := by
  let P : ℕ := k * M + 1
  let d : ZMod P := ∑ i : Fin k, ((x i).val : ZMod P)
  let a : ZMod P := - ∑ i : Fin k, (i.val : ZMod P) * ((x i).val : ZMod P)
  have hltM : ∀ j : Fin k, (a + (j.val : ZMod P) * d).val < M :=
    fun j ↦ Finset.mem_range.mp (hS (hx j))
  have hr_ltP : d.val < P := ZMod.val_lt d
  by_contra hd_ne
  have hr_pos : 0 < d.val := by
    by_contra h0
    have hv0 : d.val = 0 := by omega
    apply hd_ne
    change d = 0
    rw [← ZMod.natCast_zmod_val d, hv0, Nat.cast_zero]
  by_cases hlt1 : d.val < M
  · -- Case 1: `1 ≤ d.val < M` yields a forward `k`-AP in `S`.
    apply hnoAP
    let a₀ : ℕ := (a + ((0 : ℕ) : ZMod P) * d).val
    refine ⟨a₀, d.val, hr_pos, fun i hi ↦ ?_⟩
    have ha₀_lt : a₀ < M := hltM ⟨0, by omega⟩
    have hltP : a₀ + i * d.val < P := by
      have : i ≤ k - 1 := by omega
      have : a₀ + i * d.val < M + (k - 1) * M := by nlinarith
      have : M + (k - 1) * M = k * M := by
        have hk1 : 1 + (k - 1) = k := by omega
        calc M + (k - 1) * M = (1 + (k - 1)) * M := by ring
          _ = k * M := by rw [hk1]
      omega
    have hcast : ((a₀ + i * d.val : ℕ) : ZMod P) = a + (i : ZMod P) * d := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      simp
    have hval : a₀ + i * d.val = (a + (i : ZMod P) * d).val := by
      rw [← hcast, ZMod.val_natCast_of_lt hltP]
    rw [hval]
    exact hx ⟨i, hi⟩
  · by_cases hgt2 : P - M < d.val
    · -- Case 2: `P - M < d.val < P` yields a backward `k`-AP in `S` with step `P - d.val`.
      apply hnoAP
      let r' : ℕ := P - d.val
      let a₀ : ℕ := (a + ((k - 1 : ℕ) : ZMod P) * d).val
      have hr'_pos : 0 < r' := by omega
      have hr'_lt : r' < M := by omega
      have ha₀_lt : a₀ < M := hltM ⟨k - 1, by omega⟩
      have hr'_cast : (r' : ZMod P) = -d := by
        have hsum : d.val + r' = P := by omega
        have h0 : ((d.val + r' : ℕ) : ZMod P) = 0 := by
          rw [hsum, ZMod.natCast_self]
        rw [Nat.cast_add, ZMod.natCast_zmod_val] at h0
        exact eq_neg_of_add_eq_zero_right h0
      refine ⟨a₀, r', hr'_pos, fun i hi ↦ ?_⟩
      have hltP : a₀ + i * r' < P := by
        have : i ≤ k - 1 := by omega
        have : a₀ + i * r' < M + (k - 1) * M := by nlinarith
        have : M + (k - 1) * M = k * M := by
          have hk1 : 1 + (k - 1) = k := by omega
          calc M + (k - 1) * M = (1 + (k - 1)) * M := by ring
            _ = k * M := by rw [hk1]
        omega
      have hcast : ((a₀ + i * r' : ℕ) : ZMod P) =
          a + ((k - 1 - i : ℕ) : ZMod P) * d := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, hr'_cast,
          Nat.cast_sub (by omega : i ≤ k - 1)]
        ring
      have hval : a₀ + i * r' = (a + ((k - 1 - i : ℕ) : ZMod P) * d).val := by
        rw [← hcast, ZMod.val_natCast_of_lt hltP]
      rw [hval]
      exact hx ⟨k - 1 - i, by omega⟩
    · -- Case 3: `M ≤ d.val ≤ P - M` is impossible because `s 0 + d.val < P` equals `s 1 < M`.
      have hs0 : (a + ((0 : ℕ) : ZMod P) * d).val < M := hltM ⟨0, by omega⟩
      have hs1 : (a + ((1 : ℕ) : ZMod P) * d).val < M := hltM ⟨1, by omega⟩
      have hsum_lt : (a + ((0 : ℕ) : ZMod P) * d).val + d.val < P := by omega
      have hcast : (((a + ((0 : ℕ) : ZMod P) * d).val + d.val : ℕ) : ZMod P) =
          a + ((1 : ℕ) : ZMod P) * d := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        simp
      have hval : (a + ((0 : ℕ) : ZMod P) * d).val + d.val =
          (a + ((1 : ℕ) : ZMod P) * d).val := by
        rw [← hcast, ZMod.val_natCast_of_lt hsum_lt]
      omega

private lemma card_solymosi_degenerate_eq {k M : ℕ} (hk : 2 ≤ k)
    {S : Finset ℕ} (hS : S ⊆ Finset.range M) :
    let P : ℕ := k * M + 1
    (Finset.univ.filter fun x : Fin k → Fin P ↦
        (∑ i : Fin k, ((x i).val : ZMod P)) = 0 ∧
        (-(∑ i : Fin k, (i.val : ZMod P) * ((x i).val : ZMod P))).val ∈ S).card =
      S.card * P ^ (k - 2) := by
  intro P
  let I : Finset (Fin k → Fin P) := Finset.univ.filter fun x : Fin k → Fin P ↦
    (∑ i : Fin k, ((x i).val : ZMod P)) = 0 ∧
    (-(∑ i : Fin k, (i.val : ZMod P) * ((x i).val : ZMod P))).val ∈ S
  let T : Finset (ℕ × (Fin (k - 2) → Fin P)) := S ×ˢ Finset.univ
  have hT_card : T.card = S.card * P ^ (k - 2) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [← hT_card]
  refine Finset.card_bij
    (fun x _ ↦
      ((-(∑ i : Fin k, (i.val : ZMod P) * ((x i).val : ZMod P))).val,
       fun t : Fin (k - 2) ↦ x ⟨t.val + 2, by omega⟩)) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hx).2.2, Finset.mem_univ _⟩
  · intro x₁ hx₁ x₂ hx₂ hEq
    have h1 := (Finset.mem_filter.mp hx₁).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    have ha_val : (-(∑ i : Fin k, (i.val : ZMod P) * ((x₁ i).val : ZMod P))).val =
        (-(∑ i : Fin k, (i.val : ZMod P) * ((x₂ i).val : ZMod P))).val :=
      congrArg Prod.fst hEq
    have ha_eq : (-(∑ i : Fin k, (i.val : ZMod P) * ((x₁ i).val : ZMod P))) =
        -(∑ i : Fin k, (i.val : ZMod P) * ((x₂ i).val : ZMod P)) := by
      rw [← ZMod.natCast_zmod_val (-(∑ i : Fin k, (i.val : ZMod P) * ((x₁ i).val : ZMod P))),
        ← ZMod.natCast_zmod_val (-(∑ i : Fin k, (i.val : ZMod P) * ((x₂ i).val : ZMod P))),
        ha_val]
    have htail : ∀ i : Fin k, 2 ≤ i.val → x₁ i = x₂ i := by
      intro i hi
      have hfun := congrFun (congrArg Prod.snd hEq) ⟨i.val - 2, by omega⟩
      have hidx : (⟨i.val - 2 + 2, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
      simpa [hidx] using hfun
    have hsum_split : ∀ (f : Fin k → ZMod P),
        (∑ i : Fin k, f i) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.val), f i := by
      intro f
      have hpart : (Finset.univ : Finset (Fin k)) =
          insert ⟨0, by omega⟩
            (insert ⟨1, by omega⟩ (Finset.univ.filter fun i : Fin k ↦ 2 ≤ i.val)) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        by_cases h0 : i.val = 0
        · exact Or.inl (Fin.ext h0)
        · by_cases h1 : i.val = 1
          · exact Or.inr (Or.inl (Fin.ext h1))
          · exact Or.inr (Or.inr (by omega))
      have h01 : (⟨0, by omega⟩ : Fin k) ∉
          insert ⟨1, by omega⟩ (Finset.univ.filter fun i : Fin k ↦ 2 ≤ i.val) := by
        simp [Fin.ext_iff]
      have h12 : (⟨1, by omega⟩ : Fin k) ∉
          Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.val) := by
        simp
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert h01, Finset.sum_insert h12, add_assoc]
    have hx1_eq : ((x₁ ⟨1, by omega⟩).val : ZMod P) =
        ((x₂ ⟨1, by omega⟩).val : ZMod P) := by
      have hneg := neg_inj.mp ha_eq
      rw [hsum_split, hsum_split] at hneg
      have ht : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.val),
            (i.val : ZMod P) * ((x₁ i).val : ZMod P)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.val),
            (i.val : ZMod P) * ((x₂ i).val : ZMod P) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [htail i (Finset.mem_filter.mp hi).2]
      rw [ht] at hneg
      simpa using hneg
    have hx0_eq : ((x₁ ⟨0, by omega⟩).val : ZMod P) =
        ((x₂ ⟨0, by omega⟩).val : ZMod P) := by
      have hd_eq : (∑ i : Fin k, ((x₁ i).val : ZMod P)) =
          ∑ i : Fin k, ((x₂ i).val : ZMod P) :=
        h1.1.trans h2.1.symm
      rw [hsum_split, hsum_split] at hd_eq
      have ht : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.val),
            ((x₁ i).val : ZMod P)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.val), ((x₂ i).val : ZMod P) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [htail i (Finset.mem_filter.mp hi).2]
      rw [ht, hx1_eq] at hd_eq
      exact add_right_cancel (add_right_cancel hd_eq)
    funext i
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi]
      refine Fin.ext ?_
      have := congrArg ZMod.val hx0_eq
      rwa [ZMod.val_natCast_of_lt (x₁ _).isLt, ZMod.val_natCast_of_lt (x₂ _).isLt] at this
    · by_cases h1 : i.val = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
        rw [hi]
        refine Fin.ext ?_
        have := congrArg ZMod.val hx1_eq
        rwa [ZMod.val_natCast_of_lt (x₁ _).isLt, ZMod.val_natCast_of_lt (x₂ _).isLt] at this
      · exact htail i (by omega)
  · rintro ⟨s, y⟩ hsy
    have hsS : s ∈ S := (Finset.mem_product.mp hsy).1
    have hs_lt : s < P := by
      have : s < M := Finset.mem_range.mp (hS hsS)
      have : M ≤ k * M := Nat.le_mul_of_pos_left M (by omega)
      omega
    let tailSum1 : ZMod P := ∑ t : Fin (k - 2), ((y t).val : ZMod P)
    let tailSum2 : ZMod P :=
      ∑ t : Fin (k - 2), (((t.val + 2 : ℕ) : ZMod P) * ((y t).val : ZMod P))
    let z1 : ZMod P := -(s : ZMod P) - tailSum2
    let z0 : ZMod P := -z1 - tailSum1
    let x : Fin k → Fin P := fun i ↦
      if h0 : i.val = 0 then ⟨z0.val, ZMod.val_lt z0⟩
      else if h1 : i.val = 1 then ⟨z1.val, ZMod.val_lt z1⟩
      else y ⟨i.val - 2, by omega⟩
    have hsplit : ∀ (f : Fin k → ZMod P),
        (∑ i : Fin k, f i) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
          ∑ t : Fin (k - 2), f ⟨t.val + 2, by omega⟩ := by
      intro f
      have hpart : (Finset.univ : Finset (Fin k)) =
          insert ⟨0, by omega⟩
            (insert ⟨1, by omega⟩ (Finset.univ.filter fun i : Fin k ↦ 2 ≤ i.val)) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        by_cases h0 : i.val = 0
        · exact Or.inl (Fin.ext h0)
        · by_cases h1 : i.val = 1
          · exact Or.inr (Or.inl (Fin.ext h1))
          · exact Or.inr (Or.inr (by omega))
      have h01 : (⟨0, by omega⟩ : Fin k) ∉
          insert ⟨1, by omega⟩ (Finset.univ.filter fun i : Fin k ↦ 2 ≤ i.val) := by
        simp [Fin.ext_iff]
      have h12 : (⟨1, by omega⟩ : Fin k) ∉
          Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.val) := by
        simp
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert h01, Finset.sum_insert h12, ← add_assoc]
      congr 1
      symm
      refine Finset.sum_bij (fun (t : Fin (k - 2)) _ ↦ (⟨t.val + 2, by omega⟩ : Fin k))
        (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_left 2 t.val⟩)
        (fun t₁ _ t₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi ↦
          ⟨⟨i.val - 2, by have := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _,
            Fin.ext (by
              have h2 := (Finset.mem_filter.mp hi).2
              change i.val - 2 + 2 = i.val; omega)⟩)
        (fun _ _ ↦ rfl)
    have hx0 : ((x ⟨0, by omega⟩).val : ZMod P) = z0 := by
      simp [x]
    have hx1 : ((x ⟨1, by omega⟩).val : ZMod P) = z1 := by
      simp [x]
    have hxt : ∀ t : Fin (k - 2), x ⟨t.val + 2, by omega⟩ = y t := fun t ↦ by
      have h1 : ¬ (t.val + 2 = 1) := by omega
      simp [x, h1]
    have hd0 : (∑ i : Fin k, ((x i).val : ZMod P)) = 0 := by
      rw [hsplit, hx0, hx1]
      have ht : (∑ t : Fin (k - 2), ((x ⟨t.val + 2, by omega⟩).val : ZMod P)) = tailSum1 :=
        Finset.sum_congr rfl fun t _ ↦ by rw [hxt t]
      rw [ht]; dsimp only [z0]; ring
    have ha_s : -(∑ i : Fin k, (i.val : ZMod P) * ((x i).val : ZMod P)) = (s : ZMod P) := by
      rw [hsplit]
      have ht : (∑ t : Fin (k - 2), (((t.val + 2 : ℕ) : ZMod P) *
            ((x ⟨t.val + 2, by omega⟩).val : ZMod P))) = tailSum2 :=
        Finset.sum_congr rfl fun t _ ↦ by rw [hxt t]
      simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add, hx1]
      rw [ht]; dsimp only [z1]; ring
    have hxI : x ∈ I := Finset.mem_filter.mpr
      ⟨Finset.mem_univ x, hd0, by rw [ha_s, ZMod.val_natCast_of_lt hs_lt]; exact hsS⟩
    refine ⟨x, hxI, Prod.ext ?_ (funext hxt)⟩
    dsimp only
    rw [ha_s, ZMod.val_natCast_of_lt hs_lt]

/-- **Finitary Szemerédi Theorem**: for every progression length `k ≥ 2` and density `α > 0`,
there exists `M₀ ≥ 1` such that every subset `S ⊆ Finset.range M` (`M ≥ M₀`) of size at
least `α * M` contains a `k`-term arithmetic progression with positive common difference. -/
theorem szemeredi_nat (k : ℕ) (hk : 2 ≤ k) {α : ℝ} (hα : 0 < α) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧
      ∀ {M : ℕ}, M₀ ≤ M → ∀ S : Finset ℕ, S ⊆ Finset.range M →
        α * (M : ℝ) ≤ (S.card : ℝ) →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  let ε : ℝ := α / (2 * (k : ℝ) * ((k : ℝ) + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hrem⟩ :=
    finitary_hypergraph_removal k k (fun j : Fin k ↦ Finset.univ.erase j) hε
  obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt hδ
  let M₀ : ℕ := max 1 M₁
  refine ⟨M₀, le_max_left 1 M₁, fun {M} hM S hS hcard ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_left 1 M₁) hM
  have hM_ge : M₁ ≤ M := le_trans (le_max_right 1 M₁) hM
  by_contra hnoAP
  set P : ℕ := k * M + 1
  have hP_pos : 0 < P := Nat.succ_pos _
  have hP_real : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
  let H : Fin k → Finset (Fin k → Fin P) := fun j ↦
    Finset.univ.filter fun x ↦
      (-(∑ i : Fin k, (i.val : ZMod P) * ((x i).val : ZMod P)) +
        (j.val : ZMod P) * (∑ i : Fin k, ((x i).val : ZMod P))).val ∈ S
  have hH_dep : ∀ j (x y : Fin k → Fin P),
      (∀ i ∈ Finset.univ.erase j, x i = y i) → (x ∈ H j ↔ y ∈ H j) := by
    intro j x y hxy
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [solymosi_term_eq_sum_erase j x, solymosi_term_eq_sum_erase j y]
    have hEq : (∑ i ∈ Finset.univ.erase j,
          ((j.val : ZMod P) - (i.val : ZMod P)) * ((x i).val : ZMod P)) =
        ∑ i ∈ Finset.univ.erase j,
          ((j.val : ZMod P) - (i.val : ZMod P)) * ((y i).val : ZMod P) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hxy i hi]
    rw [hEq]
  let I : Finset (Fin k → Fin P) := Finset.univ.filter fun x ↦ ∀ j : Fin k, x ∈ H j
  let D : Finset (Fin k → Fin P) := Finset.univ.filter fun x : Fin k → Fin P ↦
    (∑ i : Fin k, ((x i).val : ZMod P)) = 0 ∧
    (-(∑ i : Fin k, (i.val : ZMod P) * ((x i).val : ZMod P))).val ∈ S
  have hI_eq_D : I = D := by
    ext x
    simp only [I, D, H, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have hd0 := solymosi_intersection_degenerate hk hS hnoAP x hx
      refine ⟨hd0, ?_⟩
      simpa [hd0] using hx ⟨0, by omega⟩
    · rintro ⟨hd0, haS⟩ j
      simpa [hd0] using haS
  have hI_card : I.card = S.card * P ^ (k - 2) := by
    rw [hI_eq_D]
    exact card_solymosi_degenerate_eq hk hS
  have hI_small : (I.card : ℝ) / ((P : ℝ) ^ k) < δ := by
    have hS_leP : S.card ≤ P := by
      have : S.card ≤ M := (Finset.card_le_card hS).trans_eq (Finset.card_range M)
      have : M ≤ k * M := Nat.le_mul_of_pos_left M (by omega)
      omega
    have hI_le : I.card ≤ P ^ (k - 1) := by
      rw [hI_card]
      calc S.card * P ^ (k - 2) ≤ P * P ^ (k - 2) := Nat.mul_le_mul_right _ hS_leP
        _ = P ^ (k - 1) := by
            conv_rhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    have hdiv : (I.card : ℝ) / ((P : ℝ) ^ k) ≤ 1 / (P : ℝ) := by
      have h1 : (I.card : ℝ) ≤ (P : ℝ) ^ (k - 1) := by exact_mod_cast hI_le
      have hpow : (P : ℝ) ^ k = (P : ℝ) ^ (k - 1) * (P : ℝ) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      calc (I.card : ℝ) / ((P : ℝ) ^ k)
          ≤ ((P : ℝ) ^ (k - 1)) / ((P : ℝ) ^ k) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = 1 / (P : ℝ) := by
            rw [hpow]
            field_simp [hP_real.ne']
    have hP_ge : (M₁ : ℝ) + 1 ≤ (P : ℝ) := by
      have : M₁ + 1 ≤ P := by
        have : M ≤ k * M := Nat.le_mul_of_pos_left M (by omega)
        omega
      exact_mod_cast this
    have h1P_lt : 1 / (P : ℝ) < δ :=
      (one_div_le_one_div_of_le (by positivity) hP_ge).trans_lt hM₁
    exact hdiv.trans_lt h1P_lt
  obtain ⟨H', hH'_sub, hH'_dep, hH'_diff, hH'_empty⟩ := hrem hP_pos H hH_dep hI_small
  -- Bound `I.card * P ≤ ∑ j, (H j \ H' j).card` via coordinate replacement along `j`.
  have hI_mul_le : I.card * P ≤ ∑ j : Fin k, (H j \ H' j).card := by
    have hcov : I ⊆ Finset.univ.biUnion fun j : Fin k ↦ I ∩ (H j \ H' j) := by
      intro x hx
      obtain ⟨j, hj⟩ := hH'_empty x
      have hxH : x ∈ H j := (Finset.mem_filter.mp hx).2 j
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_inter.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨hxH, hj⟩⟩⟩
    have hsum_I : I.card ≤ ∑ j : Fin k, (I ∩ (H j \ H' j)).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hfiber : ∀ j : Fin k, (I ∩ (H j \ H' j)).card * P ≤ (H j \ H' j).card := by
      intro j
      have hprod : ((I ∩ (H j \ H' j)) ×ˢ (Finset.univ : Finset (Fin P))).card =
          (I ∩ (H j \ H' j)).card * P := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      rw [← hprod]
      refine Finset.card_le_card_of_injOn (fun p ↦ Function.update p.1 j p.2) ?_ ?_
      · rintro ⟨x, v⟩ hp
        have hx := (Finset.mem_product.mp hp).1
        have hx_sdiff : x ∈ H j \ H' j := (Finset.mem_inter.mp hx).2
        have hagree : ∀ i ∈ Finset.univ.erase j, Function.update x j v i = x i := fun i hi ↦
          Function.update_of_ne (Finset.ne_of_mem_erase hi) v x
        rw [Finset.mem_sdiff] at hx_sdiff
        rw [Finset.mem_coe, Finset.mem_sdiff]
        exact ⟨(hH_dep j _ _ hagree).mpr hx_sdiff.1,
          fun h ↦ hx_sdiff.2 ((hH'_dep j _ _ hagree).mp h)⟩
      · rintro ⟨x₁, v₁⟩ hp₁ ⟨x₂, v₂⟩ hp₂ hEq
        have hv : v₁ = v₂ := by
          have := congrFun hEq j
          simpa using this
        have hne : ∀ i : Fin k, i ≠ j → x₁ i = x₂ i := by
          intro i hij
          have := congrFun hEq i
          simpa [Function.update_of_ne hij] using this
        have hx₁D : x₁ ∈ D := by
          rw [← hI_eq_D]; exact (Finset.mem_inter.mp (Finset.mem_product.mp hp₁).1).1
        have hx₂D : x₂ ∈ D := by
          rw [← hI_eq_D]; exact (Finset.mem_inter.mp (Finset.mem_product.mp hp₂).1).1
        have hd1 := (Finset.mem_filter.mp hx₁D).2.1
        have hd2 := (Finset.mem_filter.mp hx₂D).2.1
        have hxj_z : ((x₁ j).val : ZMod P) = ((x₂ j).val : ZMod P) := by
          have h12 : (∑ i : Fin k, ((x₁ i).val : ZMod P)) =
              ∑ i : Fin k, ((x₂ i).val : ZMod P) := hd1.trans hd2.symm
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at h12
          have he : (∑ i ∈ Finset.univ.erase j, ((x₁ i).val : ZMod P)) =
              ∑ i ∈ Finset.univ.erase j, ((x₂ i).val : ZMod P) :=
            Finset.sum_congr rfl fun i hi ↦ by rw [hne i (Finset.ne_of_mem_erase hi)]
          rw [he] at h12
          exact add_right_cancel h12
        have hxj : x₁ j = x₂ j := Fin.ext (by
          have := congrArg ZMod.val hxj_z
          rwa [ZMod.val_natCast_of_lt (x₁ j).isLt, ZMod.val_natCast_of_lt (x₂ j).isLt] at this)
        refine Prod.ext (funext fun i ↦ ?_) hv
        by_cases hij : i = j
        · subst hij; exact hxj
        · exact hne i hij
    calc I.card * P ≤ (∑ j : Fin k, (I ∩ (H j \ H' j)).card) * P :=
          Nat.mul_le_mul_right P hsum_I
      _ = ∑ j : Fin k, (I ∩ (H j \ H' j)).card * P := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin k, (H j \ H' j).card := Finset.sum_le_sum fun j _ ↦ hfiber j
  -- Derive contradiction: `α / (k + 1) ≤ S.card / P ≤ k * ε = α / (2 * (k + 1))`.
  have hS_div_le : (S.card : ℝ) / (P : ℝ) ≤ (k : ℝ) * ε := by
    have hmul_real : (S.card : ℝ) * (P : ℝ) ^ (k - 1) ≤
        ∑ j : Fin k, ((H j \ H' j).card : ℝ) := by
      have hnat : S.card * P ^ (k - 1) ≤ ∑ j : Fin k, (H j \ H' j).card := by
        have hEq : S.card * P ^ (k - 1) = I.card * P := by
          rw [hI_card, mul_assoc]
          congr 1
          conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
        rw [hEq]; exact hI_mul_le
      exact_mod_cast hnat
    have hpow : (P : ℝ) ^ k = (P : ℝ) ^ (k - 1) * (P : ℝ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    calc (S.card : ℝ) / (P : ℝ)
        = ((S.card : ℝ) * (P : ℝ) ^ (k - 1)) / ((P : ℝ) ^ k) := by
          rw [hpow]; field_simp [hP_real.ne']
      _ ≤ (∑ j : Fin k, ((H j \ H' j).card : ℝ)) / ((P : ℝ) ^ k) :=
          div_le_div_of_nonneg_right hmul_real (by positivity)
      _ = ∑ j : Fin k, (((H j \ H' j).card : ℝ) / ((P : ℝ) ^ k)) := Finset.sum_div _ _ _
      _ ≤ ∑ _j : Fin k, ε := Finset.sum_le_sum fun j _ ↦ hH'_diff j
      _ = (k : ℝ) * ε := by simp [Finset.sum_const]
  have hS_div_ge : α / ((k : ℝ) + 1) ≤ (S.card : ℝ) / (P : ℝ) := by
    have hP_le : (P : ℝ) ≤ ((k : ℝ) + 1) * (M : ℝ) := by
      have : P ≤ (k + 1) * M := by dsimp only [P]; nlinarith
      exact_mod_cast this
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc α / ((k : ℝ) + 1)
        = (α * (M : ℝ)) / (((k : ℝ) + 1) * (M : ℝ)) := by
          have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
          field_simp [hM_pos.ne', hk1_pos.ne']
      _ ≤ (S.card : ℝ) / (((k : ℝ) + 1) * (M : ℝ)) :=
          div_le_div_of_nonneg_right hcard (by positivity)
      _ ≤ (S.card : ℝ) / (P : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hP_real hP_le
  have hke : (k : ℝ) * ε = (α / ((k : ℝ) + 1)) / 2 := by
    dsimp only [ε]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    field_simp [hk_pos.ne', hk1_pos.ne']
  have hpos_rhs : 0 < α / ((k : ℝ) + 1) := by positivity
  linarith

/-! ### Section 2: Markov Thresholding and Varnavides Counting on `ZMod N` -/

/-- **Dense Cyclic Szemerédi Counting Theorem**: for every `k ≥ 3` and `δ > 0`, there exist
`c > 0` and `N₀` such that every `[0, 1]`-valued `g : ZMod N → ℝ` (`N ≥ N₀`) with average
at least `δ` has `zmodAPCountGF k g ≥ c`. -/
theorem dense_zmodAPCount_pos (k : ℕ) (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N →
        ∀ g : ZMod N → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
          δ ≤ zmodAvgGF g → c ≤ zmodAPCountGF k g := by
  obtain ⟨M, hM1, hsz⟩ := szemeredi_nat k (by omega) (by positivity : 0 < δ / 4)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  let c : ℝ := (δ / 2) ^ k * (δ / 4) / ((M : ℝ) ^ 3)
  refine ⟨c, 1, by positivity, ?_⟩
  intro N _ _ g hg havg
  have hN_pos : 0 < N := NeZero.pos N
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  -- Step 1: Markov threshold set `A = {x | δ / 2 ≤ g x}` has `|A| ≥ (δ / 2) * N`.
  let A : Finset (ZMod N) := Finset.univ.filter fun x ↦ δ / 2 ≤ g x
  have hA_card : (δ / 2) * (N : ℝ) ≤ (A.card : ℝ) := by
    have hsum_ge : δ * (N : ℝ) ≤ ∑ x : ZMod N, g x := by
      rw [zmodAvgGF_def] at havg
      rwa [le_div_iff₀ hN_real] at havg
    have hsplit : ∑ x : ZMod N, g x =
        (∑ x ∈ A, g x) + ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ δ / 2 ≤ g x), g x :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ δ / 2 ≤ g x) g).symm
    have h1 : ∑ x ∈ A, g x ≤ (A.card : ℝ) := by
      calc ∑ x ∈ A, g x ≤ ∑ _x ∈ A, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ (hg x).2
        _ = (A.card : ℝ) := by simp
    have h2 : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ δ / 2 ≤ g x), g x ≤
        (N : ℝ) * (δ / 2) := by
      calc ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ δ / 2 ≤ g x), g x
          ≤ ∑ _x ∈ Finset.univ.filter (fun x ↦ ¬ δ / 2 ≤ g x), (δ / 2) :=
            Finset.sum_le_sum fun x hx ↦ (not_le.mp (Finset.mem_filter.mp hx).2).le
        _ = ((Finset.univ.filter (fun x ↦ ¬ δ / 2 ≤ g x)).card : ℝ) * (δ / 2) := by
            simp [Finset.sum_const]
        _ ≤ (N : ℝ) * (δ / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : (Finset.univ.filter (fun x : ZMod N ↦ ¬ δ / 2 ≤ g x)).card ≤ N := by
              calc _ ≤ (Finset.univ : Finset (ZMod N)).card := Finset.card_filter_le _ _
                _ = N := by rw [Finset.card_univ, ZMod.card]
            exact_mod_cast hle
    linarith
  -- Step 2: Varnavides double counting over affine progressions `t ↦ x + t * r` (`t < M`).
  let S : ZMod N → ZMod N → Finset ℕ := fun x r ↦
    (Finset.range M).filter fun t ↦ x + (t : ZMod N) * r ∈ A
  have hsum_S : ∑ p : ZMod N × ZMod N, (S p.1 p.2).card = M * N * A.card := by
    have h1 : ∑ p : ZMod N × ZMod N, (S p.1 p.2).card =
        ∑ r : ZMod N, ∑ t ∈ Finset.range M,
          (Finset.univ.filter fun x : ZMod N ↦ x + (t : ZMod N) * r ∈ A).card := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [S, Finset.card_filter]
      rw [Finset.sum_comm]
    have hinner : ∀ (r : ZMod N) (t : ℕ),
        (Finset.univ.filter fun x : ZMod N ↦ x + (t : ZMod N) * r ∈ A).card = A.card := by
      intro r t
      refine Finset.card_bij (fun x _ ↦ x + (t : ZMod N) * r)
        (fun x hx ↦ (Finset.mem_filter.mp hx).2)
        (fun x₁ _ x₂ _ h ↦ add_right_cancel h)
        (fun y hy ↦ ⟨y - (t : ZMod N) * r,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩, by ring⟩)
    rw [h1]
    simp only [hinner, Finset.sum_const, Finset.card_range, Finset.card_univ, ZMod.card,
      smul_eq_mul]
    ring
  let G : Finset (ZMod N × ZMod N) := Finset.univ.filter fun p ↦
    (δ / 4) * (M : ℝ) ≤ ((S p.1 p.2).card : ℝ)
  have hG_card : (δ / 4) * (N : ℝ) ^ 2 ≤ (G.card : ℝ) := by
    have htot : (δ / 2) * (M : ℝ) * (N : ℝ) ^ 2 ≤
        ∑ p : ZMod N × ZMod N, ((S p.1 p.2).card : ℝ) := by
      have hcast : ∑ p : ZMod N × ZMod N, ((S p.1 p.2).card : ℝ) =
          (M : ℝ) * (N : ℝ) * (A.card : ℝ) := by
        rw [← Nat.cast_sum, hsum_S]; push_cast; rfl
      rw [hcast]
      calc (δ / 2) * (M : ℝ) * (N : ℝ) ^ 2
          = (M : ℝ) * (N : ℝ) * ((δ / 2) * (N : ℝ)) := by ring
        _ ≤ (M : ℝ) * (N : ℝ) * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_left hA_card (by positivity)
    have hsplit : ∑ p : ZMod N × ZMod N, ((S p.1 p.2).card : ℝ) =
        (∑ p ∈ G, ((S p.1 p.2).card : ℝ)) +
        ∑ p ∈ Finset.univ.filter (fun p : ZMod N × ZMod N ↦
          ¬ (δ / 4) * (M : ℝ) ≤ ((S p.1 p.2).card : ℝ)), ((S p.1 p.2).card : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    have hup1 : ∑ p ∈ G, ((S p.1 p.2).card : ℝ) ≤ (G.card : ℝ) * (M : ℝ) := by
      calc ∑ p ∈ G, ((S p.1 p.2).card : ℝ)
          ≤ ∑ _p ∈ G, (M : ℝ) := Finset.sum_le_sum fun p _ ↦ by
            have hle : (S p.1 p.2).card ≤ M :=
              (Finset.card_filter_le _ _).trans_eq (Finset.card_range M)
            exact_mod_cast hle
        _ = (G.card : ℝ) * (M : ℝ) := by simp [Finset.sum_const]
    have hup2 : ∑ p ∈ Finset.univ.filter (fun p : ZMod N × ZMod N ↦
          ¬ (δ / 4) * (M : ℝ) ≤ ((S p.1 p.2).card : ℝ)), ((S p.1 p.2).card : ℝ) ≤
        (N : ℝ) ^ 2 * ((δ / 4) * (M : ℝ)) := by
      calc _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : ZMod N × ZMod N ↦
              ¬ (δ / 4) * (M : ℝ) ≤ ((S p.1 p.2).card : ℝ)), ((δ / 4) * (M : ℝ)) :=
            Finset.sum_le_sum fun p hp ↦ (not_le.mp (Finset.mem_filter.mp hp).2).le
        _ = ((Finset.univ.filter (fun p : ZMod N × ZMod N ↦
              ¬ (δ / 4) * (M : ℝ) ≤ ((S p.1 p.2).card : ℝ))).card : ℝ) *
              ((δ / 4) * (M : ℝ)) := by
            simp [Finset.sum_const]
        _ ≤ (N : ℝ) ^ 2 * ((δ / 4) * (M : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : (Finset.univ.filter (fun p : ZMod N × ZMod N ↦
                ¬ (δ / 4) * (M : ℝ) ≤ ((S p.1 p.2).card : ℝ))).card ≤ N ^ 2 := by
              calc _ ≤ (Finset.univ : Finset (ZMod N × ZMod N)).card := Finset.card_filter_le _ _
                _ = N ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, ZMod.card]; ring
            exact_mod_cast hle
    have hmul : (δ / 4) * (N : ℝ) ^ 2 * (M : ℝ) ≤ (G.card : ℝ) * (M : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hM_pos
  -- Step 3: Extract a `k`-AP from each `p ∈ G` and bound fiber multiplicity by `M ^ 3`.
  let AP : Finset (ZMod N × ZMod N) := Finset.univ.filter fun q ↦
    ∀ i : Fin k, q.1 + (i.val : ZMod N) * q.2 ∈ A
  have hap_ex : ∀ p : ZMod N × ZMod N, p ∈ G →
      ∃ a₀ d₀ : ℕ, 0 < d₀ ∧ ∀ i < k, a₀ + i * d₀ ∈ S p.1 p.2 := fun p hp ↦
    hsz le_rfl (S p.1 p.2) (Finset.filter_subset _ _) (Finset.mem_filter.mp hp).2
  classical
  let a₀ : ZMod N × ZMod N → ℕ := fun p ↦ if h : p ∈ G then (hap_ex p h).choose else 0
  let d₀ : ZMod N × ZMod N → ℕ := fun p ↦
    if h : p ∈ G then (hap_ex p h).choose_spec.choose else 1
  have hd₀_pos : ∀ p ∈ G, 0 < d₀ p := fun p hp ↦ by
    simp only [d₀, hp, ↓reduceDIte]; exact (hap_ex p hp).choose_spec.choose_spec.1
  have hap_mem : ∀ p ∈ G, ∀ i < k, a₀ p + i * d₀ p ∈ S p.1 p.2 := fun p hp i hi ↦ by
    simp only [a₀, d₀, hp, ↓reduceDIte]
    exact (hap_ex p hp).choose_spec.choose_spec.2 i hi
  have ha₀_lt : ∀ p ∈ G, a₀ p < M := fun p hp ↦ by
    have h0 := hap_mem p hp 0 (by omega)
    simp only [zero_mul, add_zero] at h0
    exact Finset.mem_range.mp (Finset.mem_filter.mp h0).1
  have hd₀_lt : ∀ p ∈ G, d₀ p < M := fun p hp ↦ by
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp (hap_mem p hp 1 (by omega))).1
    omega
  have hG_le_AP : G.card ≤ AP.card * M ^ 3 := by
    have hprod_card : (AP ×ˢ (Finset.univ : Finset (Fin M × Fin M × Fin M))).card =
        AP.card * M ^ 3 := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fin]
      ring
    rw [← hprod_card]
    refine Finset.card_le_card_of_injOn
      (fun p ↦
        if h : p ∈ G then
          ((p.1 + (a₀ p : ZMod N) * p.2, (d₀ p : ZMod N) * p.2),
           (⟨a₀ p, ha₀_lt p h⟩, ⟨d₀ p, hd₀_lt p h⟩,
            ⟨(d₀ p * p.2.val) / N, by
              have hlt : d₀ p * p.2.val < M * N :=
                lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt p.2) (hd₀_pos p h))
                  (Nat.mul_le_mul_right N (hd₀_lt p h).le)
              exact Nat.div_lt_of_lt_mul (by rw [mul_comm N M]; exact hlt)⟩))
        else ((0, 0), (⟨0, hM1⟩, ⟨0, hM1⟩, ⟨0, hM1⟩))) ?_ ?_
    · intro p hp
      have hpG : p ∈ G := hp
      simp only [hpG, ↓reduceDIte]
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩,
        Finset.mem_univ _⟩
      have hmem := (Finset.mem_filter.mp (hap_mem p hpG i.val i.isLt)).2
      have hEq : (p.1 + (a₀ p : ZMod N) * p.2) + (i.val : ZMod N) * ((d₀ p : ZMod N) * p.2) =
          p.1 + ((a₀ p + i.val * d₀ p : ℕ) : ZMod N) * p.2 := by
        push_cast; ring
      rw [hEq]; exact hmem
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1G : p₁ ∈ G := hp₁
      have h2G : p₂ ∈ G := hp₂
      simp only [h1G, h2G, ↓reduceDIte] at hEq
      have hq1 : p₁.1 + (a₀ p₁ : ZMod N) * p₁.2 = p₂.1 + (a₀ p₂ : ZMod N) * p₂.2 :=
        congrArg (fun z ↦ z.1.1) hEq
      have hq2 : (d₀ p₁ : ZMod N) * p₁.2 = (d₀ p₂ : ZMod N) * p₂.2 :=
        congrArg (fun z ↦ z.1.2) hEq
      have ha_eq : a₀ p₁ = a₀ p₂ := congrArg (fun z ↦ z.2.1.val) hEq
      have hd_eq : d₀ p₁ = d₀ p₂ := congrArg (fun z ↦ z.2.2.1.val) hEq
      have hdiv_eq : (d₀ p₁ * p₁.2.val) / N = (d₀ p₂ * p₂.2.val) / N :=
        congrArg (fun z ↦ z.2.2.2.val) hEq
      have hmod_eq : (d₀ p₁ * p₁.2.val) % N = (d₀ p₂ * p₂.2.val) % N := by
        have h1 : ((d₀ p₁ * p₁.2.val : ℕ) : ZMod N) = (d₀ p₁ : ZMod N) * p₁.2 := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        have h2 : ((d₀ p₂ * p₂.2.val : ℕ) : ZMod N) = (d₀ p₂ : ZMod N) * p₂.2 := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        have hv : ((d₀ p₁ * p₁.2.val : ℕ) : ZMod N).val =
            ((d₀ p₂ * p₂.2.val : ℕ) : ZMod N).val :=
          congrArg ZMod.val (h1.trans (hq2.trans h2.symm))
        rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
      have hmul_eq : d₀ p₁ * p₁.2.val = d₀ p₁ * p₂.2.val := by
        have h1 := Nat.div_add_mod (d₀ p₁ * p₁.2.val) N
        have h2 := Nat.div_add_mod (d₀ p₂ * p₂.2.val) N
        rw [hdiv_eq, hmod_eq] at h1
        rw [hd_eq] at h1 ⊢
        omega
      have hr_val : p₁.2.val = p₂.2.val :=
        Nat.eq_of_mul_eq_mul_left (hd₀_pos p₁ h1G) hmul_eq
      have hr_eq : p₁.2 = p₂.2 := by
        rw [← ZMod.natCast_zmod_val p₁.2, ← ZMod.natCast_zmod_val p₂.2, hr_val]
      have hx_eq : p₁.1 = p₂.1 := by
        rw [ha_eq, hr_eq] at hq1
        exact add_right_cancel hq1
      exact Prod.ext hx_eq hr_eq
  -- Step 4: Lower bound `zmodAPCountGF k g` by `(δ / 2)^k * AP.card / N^2 ≥ c`.
  have hsum_ap : (AP.card : ℝ) * (δ / 2) ^ k ≤
      ∑ a : ZMod N, ∑ d : ZMod N, ∏ i : Fin k, g (a + (i.val : ZMod N) * d) := by
    rw [← Fintype.sum_prod_type']
    calc (AP.card : ℝ) * (δ / 2) ^ k
        = ∑ _q ∈ AP, (δ / 2) ^ k := by simp [Finset.sum_const]
      _ ≤ ∑ q ∈ AP, ∏ i : Fin k, g (q.1 + (i.val : ZMod N) * q.2) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hqA := (Finset.mem_filter.mp hq).2
          calc (δ / 2) ^ k = ∏ _i : Fin k, (δ / 2) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ ≤ ∏ i : Fin k, g (q.1 + (i.val : ZMod N) * q.2) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
                  (Finset.mem_filter.mp (hqA i)).2
      _ ≤ ∑ q : ZMod N × ZMod N, ∏ i : Fin k, g (q.1 + (i.val : ZMod N) * q.2) :=
          Finset.sum_le_univ_sum_of_nonneg fun q ↦
            Finset.prod_nonneg fun i _ ↦ (hg _).1
  have hAP_ge : (δ / 4) * (N : ℝ) ^ 2 / ((M : ℝ) ^ 3) ≤ (AP.card : ℝ) := by
    have hcast : (G.card : ℝ) ≤ (AP.card : ℝ) * (M : ℝ) ^ 3 := by exact_mod_cast hG_le_AP
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) ^ 3)]
    linarith
  rw [zmodAPCountGF_def]
  calc c = ((δ / 4) * (N : ℝ) ^ 2 / ((M : ℝ) ^ 3)) * (δ / 2) ^ k / ((N : ℝ) ^ 2) := by
        dsimp only [c]; field_simp [hN_real.ne', hM_pos.ne']
    _ ≤ (AP.card : ℝ) * (δ / 2) ^ k / ((N : ℝ) ^ 2) := by gcongr
    _ ≤ (∑ a : ZMod N, ∑ d : ZMod N, ∏ i : Fin k, g (a + (i.val : ZMod N) * d)) /
          ((N : ℝ) ^ 2) := div_le_div_of_nonneg_right hsum_ap (by positivity)

end Dynamics
