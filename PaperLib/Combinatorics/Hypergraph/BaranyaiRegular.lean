module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Rat.Floor
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Vandermonde
import TauCeti.Combinatorics.Network.Rounding

/-!
# Baranyai's Hypergraph Partition and Regular Factorization Theorem

This module formalizes Baranyai's theorem (1975) on degree-almost-regular partitions of complete
uniform hypergraphs and its regular factorization corollary for complete `h`-uniform hypergraphs:

1. **Vertex-subset regularity (`IsRegularOn`)**: `IsRegularOn E K r` asserts that every vertex
   `v ∈ K` belongs to exactly `r` hyperedges of `E`, together with `isRegularOn_def`,
   `isRegularOn_iff`, spanning and handshaking lemmas (`IsRegularOn.biUnion_eq`,
   `IsRegularOn.card_mul_eq_mul_card`), and embedding transport (`IsRegularOn.map`).
2. **Binomial divisibility identities**: `dvd_choose_div_gcd`, `dvd_choose_sub_one_div_gcd`, and
   `choose_div_eq_choose_sub_one_div` for `1 ≤ h ≤ n`.
3. **Baranyai's partition theorem (`baranyai_partition`)**: for any `n h s : ℕ` and any
   `a : Fin s → ℕ` with `∑ j, a j = Nat.choose n h`, the family
   `(Finset.univ : Finset (Fin n)).powersetCard h` partitions into `s` pairwise disjoint parts
   `E j` of cardinalities `#(E j) = a j` such that every vertex `v : Fin n` has degree in `E j`
   within `{⌊(h * a j : ℚ) / n⌋, ⌈(h * a j : ℚ) / n⌉}`. Proved unconditionally under standard Lean
   axioms via Brouwer–Schrijver's inductive network-flow rounding construction
   (`TauCeti.exists_integerRounding_rat` and Vandermonde's identity).
4. **Regular factorizations and extremal witnesses**: `baranyai_factorization_fin` (for `Fin n`),
   `baranyai_factorization_finset` (for an arbitrary finite vertex subset `K : Finset V`),
   `Hypergraph.baranyai_factorization_complete` (for `TauCeti.UniformHypergraph.complete`),
   and concrete witnesses `baranyai_k4_two_factorization`, `baranyai_k5_two_factorization`, and
   `not_exists_two_regular_factorization_k4_two`.

## Main declarations

- `Hypergraph.IsRegularOn`, `Hypergraph.isRegularOn_def`, `Hypergraph.isRegularOn_iff`,
  `Hypergraph.IsRegularOn.biUnion_eq`, `Hypergraph.IsRegularOn.card_mul_eq_mul_card`,
  `Hypergraph.IsRegularOn.map`
- `Hypergraph.dvd_choose_div_gcd`, `Hypergraph.dvd_choose_sub_one_div_gcd`,
  `Hypergraph.choose_div_eq_choose_sub_one_div`
- `Hypergraph.baranyai_partition`
- `Hypergraph.baranyai_factorization_fin`, `Hypergraph.baranyai_factorization_finset`,
  `Hypergraph.baranyai_factorization_complete`
- `Hypergraph.baranyai_k4_two_factorization`, `Hypergraph.baranyai_k5_two_factorization`,
  `Hypergraph.not_exists_two_regular_factorization_k4_two`
-/

public section

open Finset Function

namespace Hypergraph

/-! ### 1. Vertex-Subset Regularity -/

section RegularOn

variable {U V : Type*}

/-- A hyperedge family `E` is **`r`-regular on `K`** if every vertex `v ∈ K` belongs to
exactly `r` hyperedges of `E`. -/
@[expose]
def IsRegularOn [DecidableEq V] (E : Finset (Finset V)) (K : Finset V) (r : ℕ) : Prop :=
  ∀ v ∈ K, #(E.filter (v ∈ ·)) = r

/-- Definitional unfolding of `Hypergraph.IsRegularOn`. -/
lemma isRegularOn_def [DecidableEq V] (E : Finset (Finset V)) (K : Finset V) (r : ℕ) :
    IsRegularOn E K r ↔ ∀ v ∈ K, #(E.filter (v ∈ ·)) = r := Iff.rfl

/-- Characterization of `Hypergraph.IsRegularOn`. -/
theorem isRegularOn_iff [DecidableEq V] {E : Finset (Finset V)} {K : Finset V} {r : ℕ} :
    IsRegularOn E K r ↔ ∀ v ∈ K, #(E.filter (v ∈ ·)) = r := Iff.rfl

/-- Every positive-regular `h`-uniform family inside `K` spans `K`. -/
theorem IsRegularOn.biUnion_eq [DecidableEq V] {E : Finset (Finset V)} {K : Finset V}
    {h r : ℕ} (hE : E ⊆ K.powersetCard h) (hreg : IsRegularOn E K r) (hr : 1 ≤ r) :
    E.biUnion id = K := by
  ext v
  simp only [Finset.mem_biUnion, id_eq]
  refine ⟨fun ⟨e, he, hv⟩ ↦ (Finset.mem_powersetCard.mp (hE he)).1 hv, fun hv ↦ ?_⟩
  have hpos : 0 < #(E.filter (v ∈ ·)) := by
    rw [isRegularOn_iff.mp hreg v hv]
    exact hr
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩

/-- Handshaking identity on `K` for an `r`-regular `h`-uniform family inside `K`:
`#K * r = h * #E`. -/
theorem IsRegularOn.card_mul_eq_mul_card [DecidableEq V] {E : Finset (Finset V)}
    {K : Finset V} {h r : ℕ} (hE : E ⊆ K.powersetCard h) (hreg : IsRegularOn E K r) :
    #K * r = h * #E := by
  calc #K * r
      = ∑ _v ∈ K, r := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ v ∈ K, #(E.filter (v ∈ ·)) :=
        Finset.sum_congr rfl fun v hv ↦ (isRegularOn_iff.mp hreg v hv).symm
    _ = ∑ v ∈ K, ∑ e ∈ E, if v ∈ e then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.card_filter]
    _ = ∑ e ∈ E, ∑ v ∈ K, if v ∈ e then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ E, #e := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have heK : e ⊆ K := (Finset.mem_powersetCard.mp (hE he)).1
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr heK]
    _ = ∑ _e ∈ E, h :=
        Finset.sum_congr rfl fun e he ↦ (Finset.mem_powersetCard.mp (hE he)).2
    _ = h * #E := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Pushing forward a hyperedge family and vertex set along an embedding preserves `IsRegularOn`. -/
theorem IsRegularOn.map [DecidableEq U] [DecidableEq V] {E : Finset (Finset U)}
    {K : Finset U} {r : ℕ} (hreg : IsRegularOn E K r) (f : U ↪ V) :
    IsRegularOn (E.map (Finset.mapEmbedding f).toEmbedding) (K.map f) r := by
  rw [isRegularOn_iff]
  intro v hv
  rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
  have hfilt : (E.map (Finset.mapEmbedding f).toEmbedding).filter (f u ∈ ·) =
      (E.filter (u ∈ ·)).map (Finset.mapEmbedding f).toEmbedding := by
    ext e'
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hfu⟩
      exact ⟨e, ⟨he, (Finset.mem_map' f).mp hfu⟩, rfl⟩
    · rintro ⟨e, ⟨he, hu_e⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, (Finset.mem_map' f).mpr hu_e⟩
  rw [hfilt, Finset.card_map]
  exact isRegularOn_iff.mp hreg u hu

end RegularOn

/-! ### 2. Binomial Divisibility Identities -/

section Divisibility

private lemma mul_choose_sub_one_div_gcd_eq {n h : ℕ} (hh : 1 ≤ h) (hn : h ≤ n) :
    (n / Nat.gcd n h) * Nat.choose (n - 1) (h - 1) = Nat.choose n h * (h / Nat.gcd n h) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hh.trans hn)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hh
  set g := Nat.gcd (m + 1) (r + 1)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (r + 1) (Nat.succ_pos m)
  have habs : (m + 1) * Nat.choose m r = Nat.choose (m + 1) (r + 1) * (r + 1) :=
    Nat.add_one_mul_choose_eq m r
  have hmul : g * ((m + 1) / g * Nat.choose m r) =
      g * (Nat.choose (m + 1) (r + 1) * ((r + 1) / g)) := by
    calc g * ((m + 1) / g * Nat.choose m r)
        = (g * ((m + 1) / g)) * Nat.choose m r := by ring
      _ = (m + 1) * Nat.choose m r := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      _ = Nat.choose (m + 1) (r + 1) * (r + 1) := habs
      _ = Nat.choose (m + 1) (r + 1) * (g * ((r + 1) / g)) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
      _ = g * (Nat.choose (m + 1) (r + 1) * ((r + 1) / g)) := by ring
  simpa using Nat.eq_of_mul_eq_mul_left hg_pos hmul

/-- For `1 ≤ h ≤ n`, `n / Nat.gcd n h` divides `Nat.choose n h`. -/
theorem dvd_choose_div_gcd {n h : ℕ} (hh : 1 ≤ h) (hn : h ≤ n) :
    n / Nat.gcd n h ∣ Nat.choose n h := by
  have hg_pos : 0 < Nat.gcd n h := Nat.gcd_pos_of_pos_right n (by omega)
  have hcop : Nat.Coprime (n / Nat.gcd n h) (h / Nat.gcd n h) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  exact hcop.dvd_of_dvd_mul_right
    ⟨Nat.choose (n - 1) (h - 1), (mul_choose_sub_one_div_gcd_eq hh hn).symm⟩

/-- For `1 ≤ h ≤ n`, `h / Nat.gcd n h` divides `Nat.choose (n - 1) (h - 1)`. -/
theorem dvd_choose_sub_one_div_gcd {n h : ℕ} (hh : 1 ≤ h) (hn : h ≤ n) :
    h / Nat.gcd n h ∣ Nat.choose (n - 1) (h - 1) := by
  have hg_pos : 0 < Nat.gcd n h := Nat.gcd_pos_of_pos_right n (by omega)
  have hcop : Nat.Coprime (n / Nat.gcd n h) (h / Nat.gcd n h) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hmul : h / Nat.gcd n h ∣ (n / Nat.gcd n h) * Nat.choose (n - 1) (h - 1) :=
    ⟨Nat.choose n h, by rw [mul_choose_sub_one_div_gcd_eq hh hn, mul_comm]⟩
  exact hcop.symm.dvd_of_dvd_mul_left hmul

/-- For `1 ≤ h ≤ n`, `Nat.choose n h / (n / Nat.gcd n h)` equals
`Nat.choose (n - 1) (h - 1) / (h / Nat.gcd n h)`. -/
theorem choose_div_eq_choose_sub_one_div {n h : ℕ} (hh : 1 ≤ h) (hn : h ≤ n) :
    Nat.choose n h / (n / Nat.gcd n h) = Nat.choose (n - 1) (h - 1) / (h / Nat.gcd n h) := by
  set B₀ := n / Nat.gcd n h
  set β₀ := h / Nat.gcd n h
  have hg_pos : 0 < Nat.gcd n h := Nat.gcd_pos_of_pos_right n (by omega)
  have hB₀_pos : 0 < B₀ := Nat.div_pos (Nat.gcd_le_left h (by omega)) hg_pos
  have hβ₀_pos : 0 < β₀ := Nat.div_pos (Nat.gcd_le_right n (by omega)) hg_pos
  obtain ⟨q, hq⟩ := dvd_choose_div_gcd hh hn
  have hmul : B₀ * Nat.choose (n - 1) (h - 1) = B₀ * (q * β₀) := by
    calc B₀ * Nat.choose (n - 1) (h - 1)
        = Nat.choose n h * β₀ := mul_choose_sub_one_div_gcd_eq hh hn
      _ = (B₀ * q) * β₀ := by rw [hq]
      _ = B₀ * (q * β₀) := by ring
  have hsub : Nat.choose (n - 1) (h - 1) = q * β₀ := Nat.eq_of_mul_eq_mul_left hB₀_pos hmul
  rw [hq, hsub, Nat.mul_div_cancel_left q hB₀_pos, Nat.mul_div_cancel q hβ₀_pos]

end Divisibility

/-! ### 3. Brouwer–Schrijver Inductive Network Construction and Baranyai's Theorem -/

section Partition

private def liftZero {k : ℕ} (A : Finset (Fin k)) : Finset (Fin (k + 1)) :=
  A.map Fin.castSuccEmb

private def liftOne {k : ℕ} (A : Finset (Fin k)) : Finset (Fin (k + 1)) :=
  insert (Fin.last k) (A.map Fin.castSuccEmb)

private def projFinset {k : ℕ} (B : Finset (Fin (k + 1))) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k ↦ Fin.castSucc i ∈ B)

private lemma last_notMem_liftZero {k : ℕ} (A : Finset (Fin k)) :
    Fin.last k ∉ liftZero A := by
  simp only [liftZero, Finset.mem_map, Fin.castSuccEmb_apply, Fin.ext_iff, Fin.val_last,
    not_exists, not_and]
  intro i _ hi
  exact Nat.ne_of_lt i.isLt hi

private lemma last_mem_liftOne {k : ℕ} (A : Finset (Fin k)) :
    Fin.last k ∈ liftOne A :=
  Finset.mem_insert_self _ _

private lemma card_liftZero {k : ℕ} (A : Finset (Fin k)) :
    #(liftZero A) = #A :=
  Finset.card_map _

private lemma card_liftOne {k : ℕ} (A : Finset (Fin k)) :
    #(liftOne A) = #A + 1 := by
  have hnot : Fin.last k ∉ A.map Fin.castSuccEmb := last_notMem_liftZero A
  rw [liftOne, Finset.card_insert_of_notMem hnot, Finset.card_map]

private lemma castSucc_mem_liftZero {k : ℕ} (A : Finset (Fin k)) (v : Fin k) :
    Fin.castSucc v ∈ liftZero A ↔ v ∈ A :=
  Finset.mem_map' Fin.castSuccEmb

private lemma castSucc_mem_liftOne {k : ℕ} (A : Finset (Fin k)) (v : Fin k) :
    Fin.castSucc v ∈ liftOne A ↔ v ∈ A := by
  have hne : Fin.castSucc v ≠ Fin.last k := Fin.ne_of_lt (Fin.castSucc_lt_last v)
  simp [liftOne, hne]

private lemma projFinset_liftZero {k : ℕ} (A : Finset (Fin k)) :
    projFinset (liftZero A) = A := by
  ext i
  simp [projFinset, castSucc_mem_liftZero]

private lemma projFinset_liftOne {k : ℕ} (A : Finset (Fin k)) :
    projFinset (liftOne A) = A := by
  ext i
  simp [projFinset, castSucc_mem_liftOne]

private lemma liftZero_projFinset {k : ℕ} {B : Finset (Fin (k + 1))} (hB : Fin.last k ∉ B) :
    liftZero (projFinset B) = B := by
  ext x
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · simp [last_notMem_liftZero, hB]
  · simp [castSucc_mem_liftZero, projFinset]

private lemma liftOne_projFinset {k : ℕ} {B : Finset (Fin (k + 1))} (hB : Fin.last k ∈ B) :
    liftOne (projFinset B) = B := by
  ext x
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · simp [last_mem_liftOne, hB]
  · simp [castSucc_mem_liftOne, projFinset]

private def finsetSuccEquiv (k : ℕ) :
    Finset (Fin (k + 1)) ≃ Finset (Fin k) ⊕ Finset (Fin k) where
  toFun B := if Fin.last k ∈ B then Sum.inr (projFinset B) else Sum.inl (projFinset B)
  invFun
    | Sum.inl A => liftZero A
    | Sum.inr A => liftOne A
  left_inv B := by
    by_cases hB : Fin.last k ∈ B
    · simp [hB, liftOne_projFinset hB]
    · simp [hB, liftZero_projFinset hB]
  right_inv x := by
    rcases x with A | A
    · simp [last_notMem_liftZero, projFinset_liftZero]
    · simp [last_mem_liftOne, projFinset_liftOne]

private lemma sum_finset_succ {k : ℕ} (f : Finset (Fin (k + 1)) → ℕ) :
    ∑ B : Finset (Fin (k + 1)), f B =
      ∑ A : Finset (Fin k), f (liftZero A) + ∑ A : Finset (Fin k), f (liftOne A) := by
  rw [Fintype.sum_equiv (finsetSuccEquiv k) _
    (fun x ↦ Sum.casesOn x (fun A ↦ f (liftZero A)) (fun A ↦ f (liftOne A)))]
  · rw [Fintype.sum_sum_type]
  · intro B
    by_cases hB : Fin.last k ∈ B
    · simp [finsetSuccEquiv, hB, liftOne_projFinset hB]
    · simp [finsetSuccEquiv, hB, liftZero_projFinset hB]

private lemma sum_deg_eq_sum_card_mul {k : ℕ} (f : Finset (Fin k) → ℕ) :
    (∑ v : Fin k, ∑ A : Finset (Fin k) with v ∈ A, f A) =
      ∑ A : Finset (Fin k), #A * f A := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    smul_eq_mul]

@[reducible]
private def baranyaiQuiver (k s : ℕ) :
    (Finset (Fin k) ⊕ Fin s ⊕ Unit) → (Finset (Fin k) ⊕ Fin s ⊕ Unit) → Type
  | Sum.inl _, Sum.inr (Sum.inl _) => Unit
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => Unit
  | _, _ => Empty

private instance instFintypeBaranyaiQuiver (k s : ℕ) :
    ∀ x y, Fintype (baranyaiQuiver k s x y)
  | Sum.inl _, Sum.inr (Sum.inl _) => inferInstanceAs (Fintype Unit)
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => inferInstanceAs (Fintype Unit)
  | Sum.inl _, Sum.inl _ => inferInstanceAs (Fintype Empty)
  | Sum.inl _, Sum.inr (Sum.inr _) => inferInstanceAs (Fintype Empty)
  | Sum.inr (Sum.inl _), Sum.inl _ => inferInstanceAs (Fintype Empty)
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => inferInstanceAs (Fintype Empty)
  | Sum.inr (Sum.inr _), _ => inferInstanceAs (Fintype Empty)

private def baranyaiFlow (n h k s : ℕ) (c : Finset (Fin k) → Fin s → ℕ) :
    ∀ ⦃x y⦄, baranyaiQuiver k s x y → ℚ
  | Sum.inl A, Sum.inr (Sum.inl j), _ =>
      ((h - #A : ℕ) : ℚ) / ((n - k : ℕ) : ℚ) * (c A j : ℚ)
  | Sum.inr (Sum.inl j), Sum.inr (Sum.inr _), _ =>
      let S := ∑ A : Finset (Fin k), ((h - #A : ℕ) : ℚ) / ((n - k : ℕ) : ℚ) * (c A j : ℚ)
      S - (⌊S⌋ : ℚ)
  | Sum.inl _, Sum.inl _, e => Empty.elim e
  | Sum.inl _, Sum.inr (Sum.inr _), e => Empty.elim e
  | Sum.inr (Sum.inl _), Sum.inl _, e => Empty.elim e
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _), e => Empty.elim e
  | Sum.inr (Sum.inr _), _, e => Empty.elim e

private lemma sum_baranyaiFlow_out_inl {n h k s : ℕ} (hk : k < n)
    (c : Finset (Fin k) → Fin s → ℕ)
    (hc1 : ∀ A : Finset (Fin k),
      ∑ j : Fin s, c A j = if #A ≤ h then Nat.choose (n - k) (h - #A) else 0)
    (A : Finset (Fin k)) :
    (∑ j : Fin s, ((h - #A : ℕ) : ℚ) / ((n - k : ℕ) : ℚ) * (c A j : ℚ)) =
      if #A + 1 ≤ h then (Nat.choose (n - k - 1) (h - (#A + 1)) : ℚ) else 0 := by
  rw [← Finset.mul_sum]
  have hsum : (∑ j : Fin s, (c A j : ℚ)) =
      ((if #A ≤ h then Nat.choose (n - k) (h - #A) else 0 : ℕ) : ℚ) := by
    exact_mod_cast hc1 A
  rw [hsum]
  by_cases hlt : #A + 1 ≤ h
  · have hle : #A ≤ h := by omega
    simp only [hle, hlt, ↓reduceIte]
    have hnk_pos : (0 : ℚ) < ((n - k : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n - k)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ h - #A)
    have habs : (n - k) * Nat.choose (n - k - 1) (h - (#A + 1)) =
        Nat.choose (n - k) (h - #A) * (h - #A) := by
      have hsub1 : n - k - 1 = m := by omega
      have hsub2 : h - (#A + 1) = r := by omega
      rw [hsub1, hsub2, hm, hr]
      exact Nat.add_one_mul_choose_eq m r
    have habsQ : ((n - k : ℕ) : ℚ) * (Nat.choose (n - k - 1) (h - (#A + 1)) : ℚ) =
        (Nat.choose (n - k) (h - #A) : ℚ) * ((h - #A : ℕ) : ℚ) := by
      exact_mod_cast habs
    rw [div_mul_eq_mul_div, div_eq_iff hnk_pos.ne']
    linarith
  · have heq : h - #A = 0 := by omega
    simp [hlt, heq]

private lemma sum_choose_mul_choose_sub_one {n h k : ℕ} (hh : 1 ≤ h) (hk : k < n) :
    (∑ A : Finset (Fin k),
      if #A + 1 ≤ h then Nat.choose (n - k - 1) (h - (#A + 1)) else 0) =
      Nat.choose (n - 1) (h - 1) := by
  let F : ℕ → ℕ := fun i ↦ if i + 1 ≤ h then Nat.choose (n - k - 1) (h - (i + 1)) else 0
  have hfib : (∑ A : Finset (Fin k), F #A) =
      ∑ i ∈ Finset.range (k + 1),
        ∑ _A ∈ Finset.univ.filter (fun A : Finset (Fin k) ↦ #A = i), F i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun A hA ↦ ?_
      rw [(Finset.mem_filter.mp hA).2]
    · intro A _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A))
  have hpow : ∀ i,
      (∑ _A ∈ Finset.univ.filter (fun A : Finset (Fin k) ↦ #A = i), F i) =
        Nat.choose k i * F i := fun i ↦ by
    have hfilt : Finset.univ.filter (fun A : Finset (Fin k) ↦ #A = i) =
        (Finset.univ : Finset (Fin k)).powersetCard i := by
      ext A
      simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  simp_rw [hpow] at hfib
  have hvand : Nat.choose (n - 1) (h - 1) =
      ∑ i ∈ Finset.range h, Nat.choose k i * Nat.choose (n - k - 1) (h - 1 - i) := by
    have hn1 : n - 1 = k + (n - k - 1) := by omega
    have hsucc : (h - 1).succ = h := by omega
    rw [hn1, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hsucc]
  have hsub1 : (∑ i ∈ Finset.range (k + 1), Nat.choose k i * F i) =
      ∑ i ∈ Finset.range (max (k + 1) h), Nat.choose k i * F i := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left (k + 1) h))
      fun i _ hi2 ↦ ?_
    rw [Finset.mem_range, not_lt] at hi2
    simp only [Nat.choose_eq_zero_of_lt hi2, zero_mul]
  have hsub2 : (∑ i ∈ Finset.range h, Nat.choose k i * Nat.choose (n - k - 1) (h - 1 - i)) =
      ∑ i ∈ Finset.range (max (k + 1) h), Nat.choose k i * F i := by
    calc (∑ i ∈ Finset.range h, Nat.choose k i * Nat.choose (n - k - 1) (h - 1 - i))
        = ∑ i ∈ Finset.range h, Nat.choose k i * F i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hlt : i + 1 ≤ h := Finset.mem_range.mp hi
          have hsub_eq : h - (i + 1) = h - 1 - i := by omega
          simp only [F, hlt, ↓reduceIte, hsub_eq]
      _ = ∑ i ∈ Finset.range (max (k + 1) h), Nat.choose k i * F i := by
          refine Finset.sum_subset (Finset.range_mono (le_max_right (k + 1) h))
            fun i _ hi2 ↦ ?_
          rw [Finset.mem_range, not_lt] at hi2
          have hnot : ¬ (i + 1 ≤ h) := by omega
          simp only [F, hnot, ↓reduceIte, mul_zero]
  exact hfib.trans (hsub1.trans (hsub2.symm.trans hvand.symm))

private lemma floor_rat_div_le_floor_sum {n h k : ℕ} (hk : k < n) (a D : ℕ)
    (hD : D ≤ (h * a : ℤ) - ((n - k : ℕ) : ℤ) * ⌊(h * a : ℚ) / n⌋) :
    ⌊(h * a : ℚ) / n⌋ ≤
      ⌊((h * a : ℚ) - (D : ℚ)) / ((n - k : ℕ) : ℚ)⌋ := by
  set m : ℤ := ⌊(h * a : ℚ) / n⌋
  have hnk_pos : (0 : ℚ) < ((n - k : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hDZ : ((n - k : ℕ) : ℤ) * m ≤ (h * a : ℤ) - D := by omega
  have hDQ : ((n - k : ℕ) : ℚ) * (m : ℚ) ≤ (h * a : ℚ) - (D : ℚ) := by
    exact_mod_cast hDZ
  exact Int.le_floor.mpr ((le_div_iff₀' hnk_pos).mpr hDQ)

private lemma ceil_sum_le_ceil_rat_div {n h k : ℕ} (hk : k < n) (a D : ℕ)
    (hD : (h * a : ℤ) - ((n - k : ℕ) : ℤ) * ⌈(h * a : ℚ) / n⌉ ≤ D) :
    ⌈((h * a : ℚ) - (D : ℚ)) / ((n - k : ℕ) : ℚ)⌉ ≤
      ⌈(h * a : ℚ) / n⌉ := by
  set M : ℤ := ⌈(h * a : ℚ) / n⌉
  have hnk_pos : (0 : ℚ) < ((n - k : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hDZ : (h * a : ℤ) - D ≤ ((n - k : ℕ) : ℤ) * M := by omega
  have hDQ : (h * a : ℚ) - (D : ℚ) ≤ ((n - k : ℕ) : ℚ) * (M : ℚ) := by
    exact_mod_cast hDZ
  exact Int.ceil_le.mpr ((div_le_iff₀' hnk_pos).mpr hDQ)

private lemma deg_sum_succ_lower {n h k : ℕ} (hk : k < n) (a D : ℕ) (S : ℚ)
    (hS : S = ((h * a : ℚ) - (D : ℚ)) / ((n - k : ℕ) : ℚ))
    (hD : (h * a : ℤ) - ((n - k : ℕ) : ℤ) * ⌈(h * a : ℚ) / n⌉ ≤ D) :
    (h * a : ℤ) - ((n - (k + 1) : ℕ) : ℤ) * ⌈(h * a : ℚ) / n⌉ ≤ (D : ℤ) + ⌊S⌋ := by
  set M : ℤ := ⌈(h * a : ℚ) / n⌉
  have hnk_pos : (0 : ℚ) < ((n - k : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hnk_sub : ((n - (k + 1) : ℕ) : ℤ) = ((n - k : ℕ) : ℤ) - 1 := by omega
  have hDQ : (h * a : ℚ) - ((n - k : ℕ) : ℚ) * (M : ℚ) ≤ (D : ℚ) := by
    exact_mod_cast hD
  have hnk1_nonneg : (0 : ℚ) ≤ ((n - k : ℕ) : ℚ) - 1 := by
    have : (1 : ℚ) ≤ ((n - k : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ n - k)
    linarith
  have hmul_le :
      (((h * a : ℤ) - ((n - (k + 1) : ℕ) : ℤ) * M : ℤ) : ℚ) * ((n - k : ℕ) : ℚ) ≤
        ((D : ℚ) + S) * ((n - k : ℕ) : ℚ) := by
    rw [hS, add_mul, div_mul_cancel₀ _ hnk_pos.ne']
    push_cast [hnk_sub]
    nlinarith
  have hboundQ :
      (((h * a : ℤ) - ((n - (k + 1) : ℕ) : ℤ) * M : ℤ) : ℚ) ≤ (D : ℚ) + S :=
    le_of_mul_le_mul_right hmul_le hnk_pos
  have hfloor : (h * a : ℤ) - ((n - (k + 1) : ℕ) : ℤ) * M ≤ ⌊((D : ℤ) : ℚ) + S⌋ :=
    Int.le_floor.mpr hboundQ
  rwa [Int.floor_intCast_add] at hfloor

private lemma deg_sum_succ_upper {n h k : ℕ} (hk : k < n) (a D : ℕ) (S : ℚ)
    (hS : S = ((h * a : ℚ) - (D : ℚ)) / ((n - k : ℕ) : ℚ))
    (hD : D ≤ (h * a : ℤ) - ((n - k : ℕ) : ℤ) * ⌊(h * a : ℚ) / n⌋) :
    (D : ℤ) + ⌈S⌉ ≤ (h * a : ℤ) - ((n - (k + 1) : ℕ) : ℤ) * ⌊(h * a : ℚ) / n⌋ := by
  set m : ℤ := ⌊(h * a : ℚ) / n⌋
  have hnk_pos : (0 : ℚ) < ((n - k : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hnk_sub : ((n - (k + 1) : ℕ) : ℤ) = ((n - k : ℕ) : ℤ) - 1 := by omega
  have hDQ : (D : ℚ) ≤ (h * a : ℚ) - ((n - k : ℕ) : ℚ) * (m : ℚ) := by
    exact_mod_cast hD
  have hnk1_nonneg : (0 : ℚ) ≤ ((n - k : ℕ) : ℚ) - 1 := by
    have : (1 : ℚ) ≤ ((n - k : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ n - k)
    linarith
  have hmul_le :
      ((D : ℚ) + S) * ((n - k : ℕ) : ℚ) ≤
        (((h * a : ℤ) - ((n - (k + 1) : ℕ) : ℤ) * m : ℤ) : ℚ) * ((n - k : ℕ) : ℚ) := by
    rw [hS, add_mul, div_mul_cancel₀ _ hnk_pos.ne']
    push_cast [hnk_sub]
    nlinarith
  have hboundQ :
      (D : ℚ) + S ≤ (((h * a : ℤ) - ((n - (k + 1) : ℕ) : ℤ) * m : ℤ) : ℚ) :=
    le_of_mul_le_mul_right hmul_le hnk_pos
  have hceil : ⌈((D : ℤ) : ℚ) + S⌉ ≤ (h * a : ℤ) - ((n - (k + 1) : ℕ) : ℤ) * m :=
    Int.ceil_le.mpr hboundQ
  rwa [Int.ceil_intCast_add] at hceil

private lemma baranyai_inductive_step {n h k s : ℕ} (hh : 1 ≤ h) (hk : k < n)
    (a : Fin s → ℕ) (c : Finset (Fin k) → Fin s → ℕ)
    (hc1 : ∀ A : Finset (Fin k),
      ∑ j : Fin s, c A j = if #A ≤ h then Nat.choose (n - k) (h - #A) else 0)
    (hc2 : ∀ j : Fin s, ∑ A : Finset (Fin k), c A j = a j)
    (hc3 : ∀ j : Fin s, ∀ v : Fin k,
      ⌊(h * a j : ℚ) / n⌋ ≤ (∑ A : Finset (Fin k) with v ∈ A, c A j : ℤ) ∧
        (∑ A : Finset (Fin k) with v ∈ A, c A j : ℤ) ≤ ⌈(h * a j : ℚ) / n⌉)
    (hc4 : ∀ j : Fin s,
      (h * a j : ℤ) - ((n - k : ℕ) : ℤ) * ⌈(h * a j : ℚ) / n⌉ ≤
          (∑ v : Fin k, ∑ A : Finset (Fin k) with v ∈ A, c A j : ℤ) ∧
        (∑ v : Fin k, ∑ A : Finset (Fin k) with v ∈ A, c A j : ℤ) ≤
          (h * a j : ℤ) - ((n - k : ℕ) : ℤ) * ⌊(h * a j : ℚ) / n⌋) :
    ∃ c' : Finset (Fin (k + 1)) → Fin s → ℕ,
      (∀ B : Finset (Fin (k + 1)),
        ∑ j : Fin s, c' B j = if #B ≤ h then Nat.choose (n - (k + 1)) (h - #B) else 0) ∧
      (∀ j : Fin s, ∑ B : Finset (Fin (k + 1)), c' B j = a j) ∧
      (∀ j : Fin s, ∀ v : Fin (k + 1),
        ⌊(h * a j : ℚ) / n⌋ ≤ (∑ B : Finset (Fin (k + 1)) with v ∈ B, c' B j : ℤ) ∧
          (∑ B : Finset (Fin (k + 1)) with v ∈ B, c' B j : ℤ) ≤ ⌈(h * a j : ℚ) / n⌉) ∧
      (∀ j : Fin s,
        (h * a j : ℤ) - ((n - (k + 1) : ℕ) : ℤ) * ⌈(h * a j : ℚ) / n⌉ ≤
            (∑ v : Fin (k + 1), ∑ B : Finset (Fin (k + 1)) with v ∈ B, c' B j : ℤ) ∧
          (∑ v : Fin (k + 1), ∑ B : Finset (Fin (k + 1)) with v ∈ B, c' B j : ℤ) ≤
            (h * a j : ℤ) - ((n - (k + 1) : ℕ) : ℤ) * ⌊(h * a j : ℚ) / n⌋) := by
  classical
  let f := baranyaiFlow n h k s c
  let S : Fin s → ℚ := fun j ↦
    ∑ A : Finset (Fin k), ((h - #A : ℕ) : ℚ) / ((n - k : ℕ) : ℚ) * (c A j : ℚ)
  let D : Fin s → ℕ := fun j ↦ ∑ v : Fin k, ∑ A : Finset (Fin k) with v ∈ A, c A j
  have hD_cast : ∀ j : Fin s,
      (D j : ℤ) = ∑ v : Fin k, ∑ A : Finset (Fin k) with v ∈ A, (c A j : ℤ) := fun j ↦ by
    simp [D]
  have hS_eq : ∀ j : Fin s, S j = ((h * a j : ℚ) - (D j : ℚ)) / ((n - k : ℕ) : ℚ) := by
    intro j
    have hD_eq : (D j : ℚ) = ∑ A : Finset (Fin k), (#A : ℚ) * (c A j : ℚ) := by
      have hnat : D j = ∑ A : Finset (Fin k), #A * c A j :=
        sum_deg_eq_sum_card_mul (fun A ↦ c A j)
      exact_mod_cast hnat
    have hterm : ∀ A : Finset (Fin k),
        ((h - #A : ℕ) : ℚ) / ((n - k : ℕ) : ℚ) * (c A j : ℚ) =
          ((h : ℚ) * (c A j : ℚ) - (#A : ℚ) * (c A j : ℚ)) / ((n - k : ℕ) : ℚ) := by
      intro A
      by_cases hA : #A ≤ h
      · rw [Nat.cast_sub hA]
        ring
      · have hc0 : c A j = 0 := by
          have hsum0 : ∑ j' : Fin s, c A j' = 0 := by simp [hc1 A, hA]
          exact Nat.eq_zero_of_le_zero
            (hsum0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
        simp [hc0]
    simp_rw [S, hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hD_eq]
    have ha_eq : (∑ A : Finset (Fin k), (c A j : ℚ)) = (a j : ℚ) := by
      exact_mod_cast hc2 j
    rw [ha_eq]
  have hsum_S : (∑ j : Fin s, S j) = (Nat.choose (n - 1) (h - 1) : ℚ) := by
    simp_rw [S]
    rw [Finset.sum_comm]
    have h1 : (∑ A : Finset (Fin k),
        ∑ j : Fin s, ((h - #A : ℕ) : ℚ) / ((n - k : ℕ) : ℚ) * (c A j : ℚ)) =
        ∑ A : Finset (Fin k),
          ((if #A + 1 ≤ h then Nat.choose (n - k - 1) (h - (#A + 1)) else 0 : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      convert sum_baranyaiFlow_out_inl hk c hc1 A using 2
      split_ifs <;> simp
    rw [h1]
    exact_mod_cast sum_choose_mul_choose_sub_one hh hk
  let b : Finset (Fin k) ⊕ Fin s ⊕ Unit → ℤ
    | Sum.inl A => if #A + 1 ≤ h then -(Nat.choose (n - k - 1) (h - (#A + 1)) : ℤ) else 0
    | Sum.inr (Sum.inl j) => ⌊S j⌋
    | Sum.inr (Sum.inr _) => (Nat.choose (n - 1) (h - 1) : ℤ) - ∑ j : Fin s, ⌊S j⌋
  have hb : ∀ x, TauCeti.excessAt f x = (b x : ℚ) := by
    intro x
    rw [TauCeti.excessAt_def]
    rcases x with A | j | u
    · have hin : (∑ w, ∑ e : baranyaiQuiver k s w (Sum.inl A), f e) = 0 := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp
      have hout : (∑ w, ∑ e : baranyaiQuiver k s (Sum.inl A) w, f e) =
          ∑ j : Fin s, ((h - #A : ℕ) : ℚ) / ((n - k : ℕ) : ℚ) * (c A j : ℚ) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp [f, baranyaiFlow]
      rw [hin, hout, zero_sub, sum_baranyaiFlow_out_inl hk c hc1 A]
      dsimp [b]
      split_ifs <;> simp
    · have hin : (∑ w, ∑ e : baranyaiQuiver k s w (Sum.inr (Sum.inl j)), f e) = S j := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp [f, baranyaiFlow, S]
      have hout : (∑ w, ∑ e : baranyaiQuiver k s (Sum.inr (Sum.inl j)) w, f e) =
          S j - (⌊S j⌋ : ℚ) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp [f, baranyaiFlow, S]
      rw [hin, hout]
      simp [b]
    · have hin : (∑ w, ∑ e : baranyaiQuiver k s w (Sum.inr (Sum.inr u)), f e) =
          ∑ j : Fin s, (S j - (⌊S j⌋ : ℚ)) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp [f, baranyaiFlow, S]
      have hout : (∑ w, ∑ e : baranyaiQuiver k s (Sum.inr (Sum.inr u)) w, f e) = 0 := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp
      rw [hin, hout, sub_zero, Finset.sum_sub_distrib, hsum_S]
      simp [b]
  obtain ⟨g, hg_ex, hg_bnd⟩ := TauCeti.exists_integerRounding_rat f b hb
  let d : Finset (Fin k) → Fin s → ℕ := fun A j ↦
    (g (x := Sum.inl A) (y := Sum.inr (Sum.inl j)) ()).toNat
  have hd_nonneg : ∀ A j, 0 ≤ g (x := Sum.inl A) (y := Sum.inr (Sum.inl j)) () := by
    intro A j
    have hnonneg : (0 : ℚ) ≤ f (x := Sum.inl A) (y := Sum.inr (Sum.inl j)) () := by
      simp only [f, baranyaiFlow]
      positivity
    exact (Int.le_floor.mpr hnonneg).trans (hg_bnd _).1
  have hd_cast : ∀ A j, (d A j : ℤ) = g (x := Sum.inl A) (y := Sum.inr (Sum.inl j)) () :=
    fun A j ↦ Int.toNat_of_nonneg (hd_nonneg A j)
  have hd_le : ∀ A j, d A j ≤ c A j := by
    intro A j
    suffices hZ : (d A j : ℤ) ≤ (c A j : ℤ) by exact_mod_cast hZ
    rw [hd_cast]
    refine (hg_bnd _).2.trans (Int.ceil_le.mpr ?_)
    simp only [f, baranyaiFlow]
    by_cases hc0 : c A j = 0
    · simp [hc0]
    · have hpos : 0 < ∑ j' : Fin s, c A j' :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero hc0)
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
      rw [hc1 A] at hpos
      split_ifs at hpos with hA
      · have hle_nk : h - #A ≤ n - k := by
          by_contra hgt
          rw [not_le] at hgt
          rw [Nat.choose_eq_zero_of_lt hgt] at hpos
          omega
        have hnk_pos : (0 : ℚ) < ((n - k : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
        have hdiv_le : ((h - #A : ℕ) : ℚ) / ((n - k : ℕ) : ℚ) ≤ 1 :=
          (div_le_one hnk_pos).mpr (by exact_mod_cast hle_nk)
        exact mul_le_of_le_one_left (Nat.cast_nonneg _) hdiv_le
      · omega
  have hd_sum_j : ∀ A : Finset (Fin k),
      ∑ j : Fin s, d A j = if #A + 1 ≤ h then Nat.choose (n - k - 1) (h - (#A + 1)) else 0 := by
    intro A
    suffices hZ : (∑ j : Fin s, (d A j : ℤ)) =
        (if #A + 1 ≤ h then (Nat.choose (n - k - 1) (h - (#A + 1)) : ℤ) else 0) by
      split_ifs with hlt <;> simp only [hlt, ↓reduceIte] at hZ <;> exact_mod_cast hZ
    have hex := hg_ex (Sum.inl A)
    rw [TauCeti.excessAt_def] at hex
    have hin : (∑ w, ∑ e : baranyaiQuiver k s w (Sum.inl A), g e) = 0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp
    have hout : (∑ w, ∑ e : baranyaiQuiver k s (Sum.inl A) w, g e) =
        ∑ j : Fin s, (d A j : ℤ) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [hd_cast]
    rw [hin, hout, zero_sub] at hex
    dsimp [b] at hex
    omega
  have hd_sum_A : ∀ j : Fin s,
      ⌊S j⌋ ≤ (∑ A : Finset (Fin k), d A j : ℤ) ∧
        (∑ A : Finset (Fin k), d A j : ℤ) ≤ ⌈S j⌉ := by
    intro j
    have hex := hg_ex (Sum.inr (Sum.inl j))
    rw [TauCeti.excessAt_def] at hex
    have hin : (∑ w, ∑ e : baranyaiQuiver k s w (Sum.inr (Sum.inl j)), g e) =
        ∑ A : Finset (Fin k), (d A j : ℤ) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [hd_cast]
    have hout : (∑ w, ∑ e : baranyaiQuiver k s (Sum.inr (Sum.inl j)) w, g e) =
        g (x := Sum.inr (Sum.inl j)) (y := Sum.inr (Sum.inr ())) () := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp
    rw [hin, hout] at hex
    dsimp [b] at hex
    set d' := g (x := Sum.inr (Sum.inl j)) (y := Sum.inr (Sum.inr ())) ()
    have hbnd := hg_bnd (x := Sum.inr (Sum.inl j)) (y := Sum.inr (Sum.inr ())) ()
    have hf_eq : f (x := Sum.inr (Sum.inl j)) (y := Sum.inr (Sum.inr ())) () =
        S j - (⌊S j⌋ : ℚ) := rfl
    rw [hf_eq] at hbnd
    have hd'_nonneg : 0 ≤ d' :=
      (Int.le_floor.mpr (sub_nonneg.mpr (Int.floor_le (S j)))).trans hbnd.1
    have hceil_id : ⌊S j⌋ + ⌈S j - (⌊S j⌋ : ℚ)⌉ = ⌈S j⌉ := by
      have h := Int.ceil_intCast_add ⌊S j⌋ (S j - (⌊S j⌋ : ℚ))
      have hadd : (⌊S j⌋ : ℚ) + (S j - (⌊S j⌋ : ℚ)) = S j := add_sub_cancel _ _
      rw [hadd] at h
      exact h.symm
    have hsum_eq : (∑ A : Finset (Fin k), (d A j : ℤ)) = ⌊S j⌋ + d' := by omega
    rw [hsum_eq]
    exact ⟨by omega, by linarith [hbnd.2, hceil_id]⟩
  let c' : Finset (Fin (k + 1)) → Fin s → ℕ := fun B j ↦
    if Fin.last k ∈ B then d (projFinset B) j else c (projFinset B) j - d (projFinset B) j
  have hc'_zero : ∀ A j, c' (liftZero A) j = c A j - d A j := fun A j ↦ by
    simp [c', last_notMem_liftZero, projFinset_liftZero]
  have hc'_one : ∀ A j, c' (liftOne A) j = d A j := fun A j ↦ by
    simp [c', last_mem_liftOne, projFinset_liftOne]
  have hsum_castSucc : ∀ (j : Fin s) (v : Fin k),
      (∑ B : Finset (Fin (k + 1)) with Fin.castSucc v ∈ B, c' B j) =
        ∑ A : Finset (Fin k) with v ∈ A, c A j := by
    intro j v
    rw [Finset.sum_filter, sum_finset_succ]
    simp_rw [castSucc_mem_liftZero, castSucc_mem_liftOne, hc'_zero, hc'_one,
      ← Finset.sum_add_distrib]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    split_ifs
    · exact Nat.sub_add_cancel (hd_le A j)
    · simp
  have hsum_last : ∀ j : Fin s,
      (∑ B : Finset (Fin (k + 1)) with Fin.last k ∈ B, c' B j) =
        ∑ A : Finset (Fin k), d A j := by
    intro j
    rw [Finset.sum_filter, sum_finset_succ]
    simp [last_notMem_liftZero, last_mem_liftOne, hc'_one]
  refine ⟨c', ?_, ?_, ?_, ?_⟩
  · intro B
    by_cases hB : Fin.last k ∈ B
    · obtain ⟨A, rfl⟩ : ∃ A, B = liftOne A := ⟨projFinset B, (liftOne_projFinset hB).symm⟩
      simp_rw [hc'_one, card_liftOne]
      exact hd_sum_j A
    · obtain ⟨A, rfl⟩ : ∃ A, B = liftZero A := ⟨projFinset B, (liftZero_projFinset hB).symm⟩
      simp_rw [hc'_zero, card_liftZero]
      have hsub_sum : ∑ j : Fin s, (c A j - d A j) =
          (∑ j : Fin s, c A j) - ∑ j : Fin s, d A j := by
        apply Nat.eq_sub_of_add_eq
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hd_le A j)
      rw [hsub_sum, hc1 A, hd_sum_j A]
      by_cases hlt : #A + 1 ≤ h
      · have hle : #A ≤ h := by omega
        simp only [hle, ↓reduceIte, hlt]
        have hnk : n - k = (n - (k + 1)) + 1 := by omega
        have hnk1 : n - k - 1 = n - (k + 1) := by omega
        have hhA : h - #A = (h - (#A + 1)) + 1 := by omega
        rw [hnk1, hnk, hhA, Nat.choose_succ_succ]
        simp only [Nat.succ_eq_add_one]
        omega
      · simp only [hlt, ↓reduceIte, Nat.sub_zero]
        split_ifs with hle
        · have heq : h - #A = 0 := by omega
          simp [heq]
        · rfl
  · intro j
    rw [sum_finset_succ]
    simp_rw [hc'_zero, hc'_one, ← Finset.sum_add_distrib]
    have hadd : ∀ A : Finset (Fin k), c A j - d A j + d A j = c A j :=
      fun A ↦ Nat.sub_add_cancel (hd_le A j)
    simp_rw [hadd]
    exact hc2 j
  · intro j w
    have h4 := hc4 j
    rw [← hD_cast j] at h4
    refine Fin.lastCases ?_ (fun v ↦ ?_) w
    · have hfilt : (∑ B : Finset (Fin (k + 1)) with Fin.last k ∈ B, (c' B j : ℤ)) =
          ∑ A : Finset (Fin k), (d A j : ℤ) := by
        exact_mod_cast hsum_last j
      have hd_ge_floor : ⌊S j⌋ ≤ ∑ A : Finset (Fin k), (d A j : ℤ) := by
        exact_mod_cast (hd_sum_A j).1
      have hd_le_ceil : (∑ A : Finset (Fin k), (d A j : ℤ)) ≤ ⌈S j⌉ := by
        exact_mod_cast (hd_sum_A j).2
      rw [hS_eq j] at hd_ge_floor hd_le_ceil
      rw [hfilt]
      exact ⟨(floor_rat_div_le_floor_sum hk (a j) (D j) h4.2).trans hd_ge_floor,
        hd_le_ceil.trans (ceil_sum_le_ceil_rat_div hk (a j) (D j) h4.1)⟩
    · have hfilt : (∑ B : Finset (Fin (k + 1)) with Fin.castSucc v ∈ B, (c' B j : ℤ)) =
          ∑ A : Finset (Fin k) with v ∈ A, (c A j : ℤ) := by
        exact_mod_cast hsum_castSucc j v
      rw [hfilt]
      exact hc3 j v
  · intro j
    have h4 := hc4 j
    rw [← hD_cast j] at h4
    have hsplit : (∑ w : Fin (k + 1), ∑ B : Finset (Fin (k + 1)) with w ∈ B, (c' B j : ℤ)) =
        (D j : ℤ) + ∑ A : Finset (Fin k), (d A j : ℤ) := by
      have hnat : (∑ w : Fin (k + 1), ∑ B : Finset (Fin (k + 1)) with w ∈ B, c' B j) =
          D j + ∑ A : Finset (Fin k), d A j := by
        rw [Fin.sum_univ_castSucc]
        have h1 : (∑ v : Fin k,
            ∑ B : Finset (Fin (k + 1)) with Fin.castSucc v ∈ B, c' B j) = D j :=
          Finset.sum_congr rfl fun v _ ↦ hsum_castSucc j v
        rw [h1, hsum_last j]
      exact_mod_cast hnat
    have hd_ge : (D j : ℤ) + ⌊S j⌋ ≤ (D j : ℤ) + ∑ A : Finset (Fin k), (d A j : ℤ) := by
      have h1 : ⌊S j⌋ ≤ ∑ A : Finset (Fin k), (d A j : ℤ) := by
        exact_mod_cast (hd_sum_A j).1
      omega
    have hd_le' : (D j : ℤ) + ∑ A : Finset (Fin k), (d A j : ℤ) ≤ (D j : ℤ) + ⌈S j⌉ := by
      have h1 : (∑ A : Finset (Fin k), (d A j : ℤ)) ≤ ⌈S j⌉ := by
        exact_mod_cast (hd_sum_A j).2
      omega
    rw [hsplit]
    exact ⟨(deg_sum_succ_lower hk (a j) (D j) (S j) (hS_eq j) h4.1).trans hd_ge,
      hd_le'.trans (deg_sum_succ_upper hk (a j) (D j) (S j) (hS_eq j) h4.2)⟩

private lemma baranyai_inductive_tower {n h s : ℕ} (hh : 1 ≤ h) (hn : h ≤ n)
    (a : Fin s → ℕ) (ha : ∑ j : Fin s, a j = Nat.choose n h) :
    ∀ k ≤ n, ∃ c : Finset (Fin k) → Fin s → ℕ,
      (∀ A : Finset (Fin k),
        ∑ j : Fin s, c A j = if #A ≤ h then Nat.choose (n - k) (h - #A) else 0) ∧
      (∀ j : Fin s, ∑ A : Finset (Fin k), c A j = a j) ∧
      (∀ j : Fin s, ∀ v : Fin k,
        ⌊(h * a j : ℚ) / n⌋ ≤ (∑ A : Finset (Fin k) with v ∈ A, c A j : ℤ) ∧
          (∑ A : Finset (Fin k) with v ∈ A, c A j : ℤ) ≤ ⌈(h * a j : ℚ) / n⌉) ∧
      (∀ j : Fin s,
        (h * a j : ℤ) - ((n - k : ℕ) : ℤ) * ⌈(h * a j : ℚ) / n⌉ ≤
            (∑ v : Fin k, ∑ A : Finset (Fin k) with v ∈ A, c A j : ℤ) ∧
          (∑ v : Fin k, ∑ A : Finset (Fin k) with v ∈ A, c A j : ℤ) ≤
            (h * a j : ℤ) - ((n - k : ℕ) : ℤ) * ⌊(h * a j : ℚ) / n⌋) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ j ↦ a j, ?_, ?_, ?_, ?_⟩
    · intro A
      have hA0 : A = ∅ := Finset.eq_empty_of_isEmpty A
      rw [hA0]
      simp [ha]
    · intro j
      have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
        ext A
        exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim A ∅),
          fun _ ↦ Finset.mem_univ A⟩
      rw [huniv, Finset.sum_singleton]
    · intro _ v
      exact v.elim0
    · intro j
      simp only [Finset.univ_eq_empty, Finset.sum_empty, tsub_zero]
      have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
      have hfl : ((n : ℤ) : ℚ) * (⌊(h * a j : ℚ) / n⌋ : ℚ) ≤ (h * a j : ℚ) :=
        (le_div_iff₀' hn_pos).mp (Int.floor_le _)
      have hcl : (h * a j : ℚ) ≤ ((n : ℤ) : ℚ) * (⌈(h * a j : ℚ) / n⌉ : ℚ) :=
        (div_le_iff₀' hn_pos).mp (Int.le_ceil _)
      have hflZ : (n : ℤ) * ⌊(h * a j : ℚ) / n⌋ ≤ (h * a j : ℤ) := by exact_mod_cast hfl
      have hclZ : (h * a j : ℤ) ≤ (n : ℤ) * ⌈(h * a j : ℚ) / n⌉ := by exact_mod_cast hcl
      exact ⟨by omega, by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ := ih (by omega)
    exact baranyai_inductive_step hh (by omega) a c hc1 hc2 hc3 hc4

/-- **Baranyai's partition theorem**: for any `n h s : ℕ` and any `a : Fin s → ℕ` summing to
`Nat.choose n h`, the family `(Finset.univ : Finset (Fin n)).powersetCard h` partitions into `s`
pairwise disjoint parts `E j` of cardinalities `#(E j) = a j` whose vertex degrees in each `E j`
lie between `⌊(h * a j : ℚ) / n⌋` and `⌈(h * a j : ℚ) / n⌉`. -/
theorem baranyai_partition (n h s : ℕ) (a : Fin s → ℕ) (ha : ∑ j, a j = Nat.choose n h) :
    ∃ E : Fin s → Finset (Finset (Fin n)),
      (Finset.univ : Finset (Fin n)).powersetCard h = Finset.univ.biUnion E ∧
        Pairwise (Disjoint on E) ∧
        (∀ j, #(E j) = a j) ∧
        ∀ j (v : Fin n),
          ⌊(h * a j : ℚ) / n⌋ ≤ (#((E j).filter (v ∈ ·)) : ℤ) ∧
            (#((E j).filter (v ∈ ·)) : ℤ) ≤ ⌈(h * a j : ℚ) / n⌉ := by
  classical
  by_cases hh0 : h = 0
  · subst hh0
    rw [Nat.choose_zero_right] at ha
    have hex : ∃ j₀ : Fin s, a j₀ = 1 := by
      by_contra hnone
      push Not at hnone
      have hle : ∀ j : Fin s, a j ≤ 0 := fun j ↦ by
        have h1 : a j ≤ 1 := ha ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        have hne : a j ≠ 1 := hnone j
        omega
      have hsum0 : ∑ j : Fin s, a j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hle j)
      omega
    obtain ⟨j₀, hj₀⟩ := hex
    have hother : ∀ j : Fin s, j ≠ j₀ → a j = 0 := by
      intro j hj
      have h2 : a j + a j₀ ≤ ∑ i : Fin s, a i :=
        Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j) (Finset.mem_univ j₀) hj
      omega
    refine ⟨fun j ↦ if j = j₀ then {∅} else ∅, ?_, ?_, ?_, ?_⟩
    · ext e
      simp only [Finset.mem_powersetCard, Finset.subset_univ, Finset.card_eq_zero, true_and,
        Finset.mem_biUnion, Finset.mem_univ]
      constructor
      · rintro rfl
        exact ⟨j₀, by simp⟩
      · rintro ⟨j, hj⟩
        split_ifs at hj with heq
        · exact Finset.mem_singleton.mp hj
        · exact absurd hj (Finset.notMem_empty e)
    · intro j₁ j₂ hne
      rw [onFun]
      by_cases h1 : j₁ = j₀
      · subst h1
        simp [hne.symm]
      · simp [h1]
    · intro j
      by_cases hj : j = j₀ <;> simp [hj, hj₀, hother]
    · intro j v
      have hfilt : (if j = j₀ then ({∅} : Finset (Finset (Fin n))) else ∅).filter (v ∈ ·) =
          ∅ := by
        by_cases hj : j = j₀ <;> simp [hj]
      rw [hfilt]
      simp
  · have hh : 1 ≤ h := Nat.pos_of_ne_zero hh0
    by_cases hn : h ≤ n
    · obtain ⟨c, hc1, hc2, hc3, _⟩ := baranyai_inductive_tower hh hn a ha n le_rfl
      have hsum_A : ∀ A : Finset (Fin n),
          ∑ j : Fin s, c A j = if #A = h then 1 else 0 := by
        intro A
        rw [hc1 A, Nat.sub_self]
        by_cases hle : #A ≤ h
        · simp only [hle, ↓reduceIte]
          by_cases heq : #A = h
          · simp [heq]
          · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ h - #A)
            rw [hr]
            simp [heq]
        · have hne : #A ≠ h := by omega
          simp [hle, hne]
      have hc01 : ∀ A j, c A j = 0 ∨ c A j = 1 := by
        intro A j
        have hle1 : c A j ≤ 1 := by
          have h1 : c A j ≤ ∑ j' : Fin s, c A j' :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          rw [hsum_A A] at h1
          split_ifs at h1 <;> omega
        omega
      let E : Fin s → Finset (Finset (Fin n)) := fun j ↦
        Finset.univ.filter (fun A : Finset (Fin n) ↦ c A j = 1)
      have hmem_E : ∀ j A, A ∈ E j ↔ c A j = 1 := fun j A ↦ by
        simp [E]
      have hcard_of_mem : ∀ j A, A ∈ E j → #A = h := by
        intro j A hA
        by_contra hne
        have hsum0 : ∑ j' : Fin s, c A j' = 0 := by simp [hsum_A A, hne]
        have hc0 : c A j = 0 := Nat.eq_zero_of_le_zero
          (hsum0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
        rw [hmem_E] at hA
        omega
      refine ⟨E, ?_, ?_, ?_, ?_⟩
      · ext A
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_biUnion,
          Finset.mem_univ, hmem_E]
        constructor
        · intro hA
          have hsum1 : ∑ j : Fin s, c A j = 1 := by simp [hsum_A A, hA]
          by_contra hnone
          push Not at hnone
          have hc0 : ∀ j : Fin s, c A j = 0 := fun j ↦ by
            rcases hc01 A j with h0 | h1
            · exact h0
            · exact absurd h1 (hnone j)
          have hsum0 : ∑ j : Fin s, c A j = 0 := Finset.sum_eq_zero fun j _ ↦ hc0 j
          omega
        · rintro ⟨j, hj⟩
          exact hcard_of_mem j A ((hmem_E j A).mpr hj)
      · intro j₁ j₂ hne
        rw [onFun, Finset.disjoint_left]
        intro A hA1 hA2
        have h1 : c A j₁ = 1 := (hmem_E j₁ A).mp hA1
        have h2 : c A j₂ = 1 := (hmem_E j₂ A).mp hA2
        have hle : c A j₁ + c A j₂ ≤ ∑ j : Fin s, c A j :=
          Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₁) (Finset.mem_univ j₂)
            hne
        rw [hsum_A A] at hle
        split_ifs at hle <;> omega
      · intro j
        have hsum_eq : #(E j) = ∑ A : Finset (Fin n), c A j := by
          simp only [E, Finset.card_filter]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rcases hc01 A j with h | h <;> simp [h]
        exact hsum_eq.trans (hc2 j)
      · intro j v
        have hdeg_eq : #((E j).filter (v ∈ ·)) = ∑ A : Finset (Fin n) with v ∈ A, c A j := by
          rw [Finset.card_filter]
          simp only [E, Finset.sum_filter]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          by_cases hv : v ∈ A
          · rcases hc01 A j with h | h <;> simp [hv, h]
          · simp [hv]
        rw [hdeg_eq]
        exact_mod_cast hc3 j v
    · rw [not_le] at hn
      rw [Nat.choose_eq_zero_of_lt hn] at ha
      have ha0 : ∀ j : Fin s, a j = 0 := fun j ↦
        Nat.eq_zero_of_le_zero
          (ha ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
      refine ⟨fun _ ↦ ∅, ?_, ?_, ?_, ?_⟩
      · rw [Finset.powersetCard_eq_empty.mpr (by simpa using hn)]
        ext
        simp
      · intro _ _ _
        exact Finset.disjoint_empty_left _
      · intro j
        simp [ha0 j]
      · intro j v
        simp [ha0 j]

end Partition

/-! ### 4. Regular Factorization Corollaries and Witnesses -/

section Factorization

/-- **Baranyai's factorization theorem on `Fin n`**: for `1 ≤ h ≤ n`, the complete `h`-uniform
hypergraph `(Finset.univ : Finset (Fin n)).powersetCard h` partitions into
`S₀ = Nat.choose n h / (n / Nat.gcd n h)` pairwise disjoint parts of size `B₀ = n / Nat.gcd n h`,
each `(h / Nat.gcd n h)`-regular on `Finset.univ` and covering `Finset.univ`. -/
theorem baranyai_factorization_fin {n h : ℕ} (hh : 1 ≤ h) (hn : h ≤ n) :
    let B₀ := n / Nat.gcd n h
    let β₀ := h / Nat.gcd n h
    let S₀ := Nat.choose n h / B₀
    ∃ E : Fin S₀ → Finset (Finset (Fin n)),
      (Finset.univ : Finset (Fin n)).powersetCard h = Finset.univ.biUnion E ∧
        Pairwise (Disjoint on E) ∧
        (∀ j, #(E j) = B₀) ∧
        (∀ j, IsRegularOn (E j) Finset.univ β₀) ∧
        (∀ j, (E j).biUnion id = Finset.univ) := by
  intro B₀ β₀ S₀
  have hg_pos : 0 < Nat.gcd n h := Nat.gcd_pos_of_pos_right n (by omega)
  have hdvd : B₀ ∣ Nat.choose n h := dvd_choose_div_gcd hh hn
  have ha : ∑ _j : Fin S₀, B₀ = Nat.choose n h := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.div_mul_cancel hdvd]
  obtain ⟨E, hunion, hdisj, hcard, hdeg⟩ := baranyai_partition n h S₀ (fun _ ↦ B₀) ha
  have hrat : (h * B₀ : ℚ) / n = (β₀ : ℚ) := by
    have hmul : h * B₀ = β₀ * n := by
      calc h * B₀
          = (Nat.gcd n h * β₀) * B₀ := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
        _ = β₀ * (Nat.gcd n h * B₀) := by ring
        _ = β₀ * n := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
    rw [div_eq_iff hn_pos.ne']
    exact_mod_cast hmul
  have hreg : ∀ j, IsRegularOn (E j) Finset.univ β₀ := by
    intro j v _
    have hv := hdeg j v
    rw [hrat, Int.floor_natCast, Int.ceil_natCast] at hv
    exact_mod_cast le_antisymm hv.2 hv.1
  have hspan : ∀ j, (E j).biUnion id = Finset.univ := by
    intro j
    have hsub : E j ⊆ (Finset.univ : Finset (Fin n)).powersetCard h := by
      rw [hunion]
      exact Finset.subset_biUnion_of_mem E (Finset.mem_univ j)
    have hβ₀_pos : 1 ≤ β₀ := Nat.div_pos (Nat.gcd_le_right n (by omega)) hg_pos
    exact (hreg j).biUnion_eq hsub hβ₀_pos
  exact ⟨E, hunion, hdisj, hcard, hreg, hspan⟩

/-- **Baranyai's factorization theorem on a finite vertex subset**: for any type `V` with
decidable equality, any `K : Finset V`, and `1 ≤ h ≤ #K`, `K.powersetCard h` partitions into
`S₀ = Nat.choose (#K) h / (#K / Nat.gcd (#K) h)` pairwise disjoint parts of size
`B₀ = #K / Nat.gcd (#K) h`, each `(h / Nat.gcd (#K) h)`-regular on `K` and spanning `K`. -/
theorem baranyai_factorization_finset {V : Type*} [DecidableEq V]
    (K : Finset V) {h : ℕ} (hh : 1 ≤ h) (hK : h ≤ #K) :
    let B₀ := #K / Nat.gcd (#K) h
    let β₀ := h / Nat.gcd (#K) h
    let S₀ := Nat.choose (#K) h / B₀
    ∃ E : Fin S₀ → Finset (Finset V),
      K.powersetCard h = Finset.univ.biUnion E ∧
        Pairwise (Disjoint on E) ∧
        (∀ j, #(E j) = B₀) ∧
        (∀ j, IsRegularOn (E j) K β₀) ∧
        (∀ j, (E j).biUnion id = K) := by
  intro B₀ β₀ S₀
  obtain ⟨E, hunion, hdisj, hcard, hreg, hspan⟩ := baranyai_factorization_fin hh hK
  let e : K ≃ Fin (#K) := K.equivFin
  let φ : Fin (#K) ↪ V := ⟨fun i ↦ (e.symm i).1, Subtype.val_injective.comp e.symm.injective⟩
  have hmap_univ : (Finset.univ : Finset (Fin (#K))).map φ = K := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, φ]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).2, fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩
  let Φ : Finset (Fin (#K)) ↪ Finset V := (Finset.mapEmbedding φ).toEmbedding
  let E' : Fin S₀ → Finset (Finset V) := fun j ↦ (E j).map Φ
  refine ⟨E', ?_, ?_, ?_, ?_, ?_⟩
  · calc K.powersetCard h
        = ((Finset.univ : Finset (Fin (#K))).map φ).powersetCard h := by rw [hmap_univ]
      _ = ((Finset.univ : Finset (Fin (#K))).powersetCard h).map Φ :=
          Finset.powersetCard_map φ h Finset.univ
      _ = (Finset.univ.biUnion E).map Φ := by rw [hunion]
      _ = Finset.univ.biUnion E' := by
          ext e'
          simp only [E', Finset.mem_map, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun ⟨a, ⟨j, ha⟩, hEq⟩ ↦ ⟨j, a, ha, hEq⟩,
            fun ⟨j, a, ha, hEq⟩ ↦ ⟨a, ⟨j, ha⟩, hEq⟩⟩
  · intro j₁ j₂ hne
    rw [onFun, Finset.disjoint_left]
    intro e' he1 he2
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_map.mp he1
    obtain ⟨A₂, hA₂, hEq⟩ := Finset.mem_map.mp he2
    obtain rfl := Φ.injective hEq
    exact Finset.disjoint_left.mp (hdisj hne) hA₁ hA₂
  · intro j
    simpa [E'] using hcard j
  · intro j
    rw [← hmap_univ]
    exact (hreg j).map φ
  · intro j
    ext x
    simp only [E', Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨A', hA', hxA'⟩
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hA'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hxA'
      have hy_u : y ∈ (E j).biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hy⟩
      rw [hspan j] at hy_u
      exact (e.symm y).2
    · intro hx
      have hy_u : e ⟨x, hx⟩ ∈ (E j).biUnion id := by
        rw [hspan j]
        exact Finset.mem_univ _
      obtain ⟨A, hA, hyA⟩ := Finset.mem_biUnion.mp hy_u
      have hx_mem : x ∈ Φ A := Finset.mem_map.mpr ⟨e ⟨x, hx⟩, hyA, by simp [φ]⟩
      exact ⟨Φ A, Finset.mem_map.mpr ⟨A, hA, rfl⟩, hx_mem⟩

/-- Concrete non-vacuity witness (`n = 4, h = 2`): `K_4^2` decomposes into `3` pairwise disjoint
`1`-regular factors (perfect matchings), each of size `2` spanning `Fin 4`. -/
theorem baranyai_k4_two_factorization :
    ∃ E : Fin 3 → Finset (Finset (Fin 4)),
      (Finset.univ : Finset (Fin 4)).powersetCard 2 = Finset.univ.biUnion E ∧
        Pairwise (Disjoint on E) ∧
        (∀ j, #(E j) = 2) ∧
        (∀ j, IsRegularOn (E j) Finset.univ 1) ∧
        (∀ j, (E j).biUnion id = Finset.univ) := by
  have h := baranyai_factorization_fin (n := 4) (h := 2) (by omega) (by omega)
  dsimp only at h
  rw [show Nat.choose 4 2 / (4 / Nat.gcd 4 2) = 3 from by decide,
    show 4 / Nat.gcd 4 2 = 2 from by decide,
    show 2 / Nat.gcd 4 2 = 1 from by decide] at h
  exact h

/-- Concrete non-vacuity witness (`n = 5, h = 2`): `K_5^2` decomposes into `2` pairwise disjoint
`2`-regular factors (Hamiltonian cycles), each of size `5` spanning `Fin 5`. -/
theorem baranyai_k5_two_factorization :
    ∃ E : Fin 2 → Finset (Finset (Fin 5)),
      (Finset.univ : Finset (Fin 5)).powersetCard 2 = Finset.univ.biUnion E ∧
        Pairwise (Disjoint on E) ∧
        (∀ j, #(E j) = 5) ∧
        (∀ j, IsRegularOn (E j) Finset.univ 2) ∧
        (∀ j, (E j).biUnion id = Finset.univ) := by
  have h := baranyai_factorization_fin (n := 5) (h := 2) (by omega) (by omega)
  dsimp only at h
  rw [show Nat.choose 5 2 / (5 / Nat.gcd 5 2) = 2 from by decide,
    show 5 / Nat.gcd 5 2 = 5 from by decide,
    show 2 / Nat.gcd 5 2 = 2 from by decide] at h
  exact h

/-- Sharpness witness (`n = 4, h = 2`): even though `2` divides `Nat.choose 4 2 = 6` and
`h / gcd 4 2 = 1 ∣ 2`, `K_4^2` admits no partition into `2`-regular factors on `Fin 4` (every
`2`-regular factor of `K_4^2` has `4` edges, whereas `4 ∤ 6`). -/
theorem not_exists_two_regular_factorization_k4_two :
    ¬ ∃ (s : ℕ) (E : Fin s → Finset (Finset (Fin 4))),
      (Finset.univ : Finset (Fin 4)).powersetCard 2 = Finset.univ.biUnion E ∧
        Pairwise (Disjoint on E) ∧
        ∀ j, IsRegularOn (E j) Finset.univ 2 := by
  rintro ⟨s, E, hunion, hdisj, hreg⟩
  have hsub : ∀ j, E j ⊆ (Finset.univ : Finset (Fin 4)).powersetCard 2 := fun j ↦ by
    rw [hunion]
    exact Finset.subset_biUnion_of_mem E (Finset.mem_univ j)
  have hcard_j : ∀ j, #(E j) = 4 := by
    intro j
    have hhs := (hreg j).card_mul_eq_mul_card (hsub j)
    simp only [Finset.card_univ, Fintype.card_fin] at hhs
    omega
  have htotal : 6 = s * 4 := by
    calc 6
        = #((Finset.univ : Finset (Fin 4)).powersetCard 2) := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            decide
      _ = #(Finset.univ.biUnion E) := by rw [hunion]
      _ = ∑ j : Fin s, #(E j) :=
          Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ hdisj hne
      _ = ∑ _j : Fin s, 4 := Finset.sum_congr rfl fun j _ ↦ hcard_j j
      _ = s * 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- **Baranyai's factorization theorem for `TauCeti.UniformHypergraph.complete`**: for
`1 ≤ h ≤ |V|`, the complete `h`-uniform hypergraph on `V` decomposes into
`S₀ = choose |V| h / B₀` pairwise edge-disjoint spanning `β₀`-regular `h`-uniform subhypergraphs,
each with `B₀ = |V| / gcd |V| h` edges and vertex degree `β₀ = h / gcd |V| h`. -/
theorem baranyai_factorization_complete {V : Type*} [Fintype V] [DecidableEq V] {h : ℕ}
    (hh : 1 ≤ h) (hV : h ≤ Fintype.card V) :
    let B₀ := Fintype.card V / Nat.gcd (Fintype.card V) h
    let β₀ := h / Nat.gcd (Fintype.card V) h
    let S₀ := Nat.choose (Fintype.card V) h / B₀
    ∃ H : Fin S₀ → TauCeti.UniformHypergraph h V,
      (TauCeti.UniformHypergraph.complete h V).edges =
        Finset.univ.biUnion (fun j ↦ (H j).edges) ∧
        Pairwise (Disjoint on fun j ↦ (H j).edges) ∧
        (∀ j, #(H j).edges = B₀) ∧
        (∀ j, IsRegularOn (H j).edges Finset.univ β₀) ∧
        (∀ j, (H j).edges.biUnion id = Finset.univ) := by
  intro B₀ β₀ S₀
  obtain ⟨E, hunion, hdisj, hcard, hreg, hspan⟩ :=
    baranyai_factorization_finset (Finset.univ : Finset V) hh (by simpa using hV)
  have hedge : ∀ j (e : Finset V), e ∈ E j → e.card = h := by
    intro j e he
    have he_mem : e ∈ (Finset.univ : Finset V).powersetCard h := by
      rw [hunion]
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, he⟩
    exact (Finset.mem_powersetCard.mp he_mem).2
  have hcomp : (TauCeti.UniformHypergraph.complete h V).edges =
      (Finset.univ : Finset V).powersetCard h := by
    ext e
    simp [TauCeti.UniformHypergraph.mem_edges_complete, Finset.mem_powersetCard]
  refine ⟨fun j ↦ ⟨E j, hedge j⟩, ?_, hdisj, hcard, hreg, hspan⟩
  rw [hcomp]
  exact hunion

end Factorization

end Hypergraph
