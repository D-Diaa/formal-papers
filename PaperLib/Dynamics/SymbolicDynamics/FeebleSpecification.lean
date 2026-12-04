module

public import PaperLib.SetTheory.Descriptive.Pi03Completeness
public import PaperLib.Dynamics.SymbolicDynamics.WordFrequency

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Right Feeble Specification and $\boldsymbol{\Pi}^0_3$-Completeness of Generic Points

This module proves the Airey--Jackson--Kwietniak--Mance theorem (2020) for one-sided subshifts
over countable discrete alphabets: if `X : Subshift A ℕ` satisfies `X.HasRightFeebleSpecification`
and admits two distinct shift-invariant Borel probability measures `ν ≠ μ`, then
`PaperLib.Descriptive.eventuallyFalseMatrix` is topologically Wadge reducible to any `B : Set X`
with
`X.genericPoints ν ⊆ B ⊆ X.quasiRegularSet`. Hence every such `B` is $\boldsymbol{\Pi}^0_3$-hard,
and both `X.genericPoints ν` and `X.quasiRegularSet` are $\boldsymbol{\Pi}^0_3$-complete.

## Main declarations

- `wadgeReducible_eventuallyFalseMatrix_of_hasRightFeebleSpecification`: Wadge reduction from
  `PaperLib.Descriptive.eventuallyFalseMatrix` to any `B` between `genericPoints` and
  `quasiRegularSet`.
- `isBoldfacePi0Hard_three_of_hasRightFeebleSpecification`: $\boldsymbol{\Pi}^0_3$-hardness of `B`.
- `isBoldfacePi0Complete_three_genericPoints` and `isBoldfacePi0Complete_three_quasiRegularSet`:
  $\boldsymbol{\Pi}^0_3$-completeness of `X.genericPoints ν` and `X.quasiRegularSet`.
- `isBoldfacePi0Complete_three_quasiRegularSet_top_bool`: witness on `(⊤ : Subshift Bool ℕ)`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace SymbolicDynamics.FullShift.Subshift

private lemma prefixWord_eq_of_isPrefix {A : Type*} {x : ℕ → A} {u v : List A}
    (hv : prefixWord x v.length = v) (huv : u <+: v) : prefixWord x u.length = u :=
  prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦
    ((prefixWord_eq_iff.mp hv).2 i (hi.trans_le huv.length_le)).trans (huv.getElem hi).symm⟩

private lemma prefixWord_isPrefix_of_le {A : Type*} (x : ℕ → A) {m n : ℕ} (hmn : m ≤ n) :
    prefixWord x m <+: prefixWord x n :=
  ⟨prefixWord (shift m x) (n - m), by
    simpa only [show m + (n - m) = n by omega] using (prefixWord_add x m (n - m)).symm⟩

private lemma abs_wordOccCountList_sub_mul_le_length {A : Type*} (w U : List A) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |(wordOccCountList w U : ℝ) - p * (U.length : ℝ)| ≤ (U.length : ℝ) :=
  have h1 : 0 ≤ (wordOccCountList w U : ℝ) := Nat.cast_nonneg _
  have h2 : (wordOccCountList w U : ℝ) ≤ (U.length : ℝ) :=
    Nat.cast_le.mpr (wordOccCountList_le_length w U)
  abs_le.mpr ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) U.length],
    by nlinarith [Nat.cast_nonneg (α := ℝ) U.length]⟩

private lemma abs_wordOccCountList_append_sub_mul_le {A : Type*} (w B₁ B₂ : List A)
    {p₁ p₂ E₁ E₂ : ℝ} (h₁ : |(wordOccCountList w B₁ : ℝ) - p₁ * (B₁.length : ℝ)| ≤ E₁)
    (h₂ : |(wordOccCountList w B₂ : ℝ) - p₂ * (B₂.length : ℝ)| ≤ E₂) :
    |(wordOccCountList w (B₁ ++ B₂) : ℝ) -
        (p₁ * (B₁.length : ℝ) + p₂ * (B₂.length : ℝ))| ≤ E₁ + E₂ + (w.length : ℝ) := by
  rw [show (wordOccCountList w (B₁ ++ B₂) : ℝ) - (p₁ * (B₁.length : ℝ) + p₂ * (B₂.length : ℝ)) =
      ((wordOccCountList w (B₁ ++ B₂) : ℝ) - (wordOccCountList w B₁ : ℝ) -
        (wordOccCountList w B₂ : ℝ)) + ((wordOccCountList w B₁ : ℝ) - p₁ * (B₁.length : ℝ)) +
      ((wordOccCountList w B₂ : ℝ) - p₂ * (B₂.length : ℝ)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_wordOccCountList_append_sub_le w B₁ B₂) h₁)) h₂).trans (by linarith))

private lemma abs_wordOccCountList_append_sub_same_mul_le {A : Type*} (w B₁ B₂ : List A)
    {p E₁ E₂ : ℝ} (h₁ : |(wordOccCountList w B₁ : ℝ) - p * (B₁.length : ℝ)| ≤ E₁)
    (h₂ : |(wordOccCountList w B₂ : ℝ) - p * (B₂.length : ℝ)| ≤ E₂) :
    |(wordOccCountList w (B₁ ++ B₂) : ℝ) - p * ((B₁ ++ B₂).length : ℝ)| ≤
      E₁ + E₂ + (w.length : ℝ) := by
  simpa only [List.length_append, Nat.cast_add, mul_add] using
    abs_wordOccCountList_append_sub_mul_le w B₁ B₂ h₁ h₂

private lemma length_flatten_ge_mul {A : Type*} (Bs : List (List A)) {L_min : ℕ}
    (hBs : ∀ b ∈ Bs, L_min ≤ b.length) : Bs.length * L_min ≤ Bs.flatten.length := by
  induction Bs with
  | nil => simp
  | cons b Bs ih =>
    simp only [List.length_cons, List.flatten_cons, List.length_append, add_mul, one_mul]
    have := hBs b List.mem_cons_self; have := ih fun c hc ↦ hBs c (List.mem_cons_of_mem b hc); omega

private lemma abs_wordOccCountList_flatten_sub_mul_le {A : Type*} (w : List A)
    (Bs : List (List A)) {L_min : ℕ} (hL_min : 1 ≤ L_min) (hBs_len : ∀ b ∈ Bs, L_min ≤ b.length)
    {p δ_blk : ℝ}
    (hBs_freq : ∀ b ∈ Bs, |(wordOccCountList w b : ℝ) / (b.length : ℝ) - p| ≤ δ_blk) :
    |(wordOccCountList w Bs.flatten : ℝ) - p * (Bs.flatten.length : ℝ)| ≤
      (δ_blk + (w.length : ℝ) / (L_min : ℝ)) * (Bs.flatten.length : ℝ) := by
  have hsum_err : |((Bs.map (wordOccCountList w)).sum : ℝ) - p * (Bs.flatten.length : ℝ)| ≤
      δ_blk * (Bs.flatten.length : ℝ) := by
    induction Bs with
    | nil => simp
    | cons b Bs ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, Nat.cast_add]
      have hb_pos : (0 : ℝ) < (b.length : ℝ) :=
        Nat.cast_pos.mpr (hL_min.trans (hBs_len b List.mem_cons_self))
      have hbm : |(wordOccCountList w b : ℝ) - p * (b.length : ℝ)| ≤ δ_blk * (b.length : ℝ) := by
        rw [show (wordOccCountList w b : ℝ) - p * (b.length : ℝ) =
            ((wordOccCountList w b : ℝ) / (b.length : ℝ) - p) * (b.length : ℝ) by
          field_simp [hb_pos.ne'], abs_mul, abs_of_pos hb_pos]
        exact mul_le_mul_of_nonneg_right (hBs_freq b List.mem_cons_self) hb_pos.le
      have ih' := ih (fun c hc ↦ hBs_len c (List.mem_cons_of_mem b hc))
        (fun c hc ↦ hBs_freq c (List.mem_cons_of_mem b hc))
      rw [show (wordOccCountList w b : ℝ) + ((Bs.map (wordOccCountList w)).sum : ℝ) -
          p * ((b.length : ℝ) + (Bs.flatten.length : ℝ)) =
          ((wordOccCountList w b : ℝ) - p * (b.length : ℝ)) +
            (((Bs.map (wordOccCountList w)).sum : ℝ) - p * (Bs.flatten.length : ℝ)) by ring]
      exact (abs_add_le _ _).trans ((add_le_add hbm ih').trans (by linarith))
  have hL_pos : (0 : ℝ) < (L_min : ℝ) := Nat.cast_pos.mpr hL_min
  have hmul : (Bs.length : ℝ) * (L_min : ℝ) ≤ (Bs.flatten.length : ℝ) := by
    exact_mod_cast length_flatten_ge_mul Bs hBs_len
  have hlen_bound : (Bs.length : ℝ) * (w.length : ℝ) ≤
      ((w.length : ℝ) / (L_min : ℝ)) * (Bs.flatten.length : ℝ) := by
    rw [show ((w.length : ℝ) / (L_min : ℝ)) * (Bs.flatten.length : ℝ) =
        (w.length : ℝ) * ((Bs.flatten.length : ℝ) / (L_min : ℝ)) by ring,
      mul_comm (Bs.length : ℝ) (w.length : ℝ)]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hL_pos).mpr hmul) (Nat.cast_nonneg _)
  rw [show (wordOccCountList w Bs.flatten : ℝ) - p * (Bs.flatten.length : ℝ) =
      ((wordOccCountList w Bs.flatten : ℝ) - ((Bs.map (wordOccCountList w)).sum : ℝ)) +
        (((Bs.map (wordOccCountList w)).sum : ℝ) - p * (Bs.flatten.length : ℝ)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (abs_wordOccCountList_flatten_sub_sum_le w Bs)
    hsum_err).trans (by linarith [show δ_blk * (Bs.flatten.length : ℝ) +
      ((w.length : ℝ) / (L_min : ℝ)) * (Bs.flatten.length : ℝ) =
      (δ_blk + (w.length : ℝ) / (L_min : ℝ)) * (Bs.flatten.length : ℝ) by ring]))

private lemma abs_wordOccCountSeq_div_add_sub_le {A : Type*} (w : List A) (x : ℕ → A)
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    |(wordOccCountSeq w x N : ℝ) / (N : ℝ) - (wordOccCountSeq w x M : ℝ) / (M : ℝ)| ≤
      ((N - M : ℕ) : ℝ) / (N : ℝ) := by
  let D : ℕ := N - M; have hND : N = M + D := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hM.trans hMN)
  have hratio0 : 0 ≤ (wordOccCountSeq w x M : ℝ) / (M : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hM_pos.le
  have hratio1 : (wordOccCountSeq w x M : ℝ) / (M : ℝ) ≤ 1 :=
    (div_le_one hM_pos).mpr (Nat.cast_le.mpr (wordOccCountSeq_le w x M))
  have hcD0 : 0 ≤ (wordOccCountSeq w (shift M x) D : ℝ) := Nat.cast_nonneg _
  have hcD1 : (wordOccCountSeq w (shift M x) D : ℝ) ≤ (D : ℝ) :=
    Nat.cast_le.mpr (wordOccCountSeq_le w (shift M x) D)
  rw [show (wordOccCountSeq w x N : ℝ) / (N : ℝ) - (wordOccCountSeq w x M : ℝ) / (M : ℝ) =
      ((wordOccCountSeq w (shift M x) D : ℝ) -
        ((wordOccCountSeq w x M : ℝ) / (M : ℝ)) * (D : ℝ)) / (N : ℝ) by
    rw [show wordOccCountSeq w x N = wordOccCountSeq w x M + wordOccCountSeq w (shift M x) D by
      rw [hND, wordOccCountSeq_add], Nat.cast_add,
      show (N : ℝ) = (M : ℝ) + (D : ℝ) by exact_mod_cast hND]
    field_simp [hN_pos.ne', hM_pos.ne']; ring, abs_div, abs_of_pos hN_pos]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) D],
    by nlinarith [Nat.cast_nonneg (α := ℝ) D]⟩) hN_pos.le

private lemma abs_wordOccCountSeq_div_sub_of_prefixWord {A : Type*} {w B : List A} {x : ℕ → A}
    (hpre : prefixWord x B.length = B) (hB : 1 ≤ B.length) {p E : ℝ}
    (hE : |(wordOccCountList w B : ℝ) - p * (B.length : ℝ)| ≤ E) :
    |(wordOccCountSeq w x B.length : ℝ) / (B.length : ℝ) - p| ≤
      (E + (w.length : ℝ)) / (B.length : ℝ) := by
  have hB_pos : (0 : ℝ) < (B.length : ℝ) := Nat.cast_pos.mpr hB
  have hcmp :
      |(wordOccCountSeq w x B.length : ℝ) - (wordOccCountList w B : ℝ)| ≤ (w.length : ℝ) := by
    simpa only [shift_zero] using abs_wordOccCountSeq_sub_wordOccCountList_le
      (w := w) (x := x) (M := 0) (by simpa only [shift_zero] using hpre)
  rw [show (wordOccCountSeq w x B.length : ℝ) / (B.length : ℝ) - p =
      (((wordOccCountList w B : ℝ) - p * (B.length : ℝ)) +
        ((wordOccCountSeq w x B.length : ℝ) - (wordOccCountList w B : ℝ))) / (B.length : ℝ) by
    field_simp [hB_pos.ne']; ring, abs_div, abs_of_pos hB_pos]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hE hcmp)) hB_pos.le

private def appendCyclesRec {A : Type*} (cyc : List A → List A) (u₀ : List A)
    (targetLen : ℕ) : ℕ → List (List A)
  | 0 => []
  | k + 1 =>
    let acc := appendCyclesRec cyc u₀ targetLen k
    if targetLen ≤ acc.flatten.length then acc else acc ++ [cyc (u₀ ++ acc.flatten)]

private lemma appendCyclesRec_spec {A : Type*} {G : Set (List A)} (cyc : List A → List A)
    {L_min L_max : ℕ} (hL_min : 1 ≤ L_min)
    (hcyc : ∀ u ∈ G, L_min ≤ (cyc u).length ∧ (cyc u).length ≤ L_max ∧ u ++ cyc u ∈ G)
    {u₀ : List A} (hu₀ : u₀ ∈ G) (targetLen : ℕ) :
    u₀ ++ (appendCyclesRec cyc u₀ targetLen targetLen).flatten ∈ G ∧
    (∀ b ∈ appendCyclesRec cyc u₀ targetLen targetLen,
      L_min ≤ b.length ∧ b.length ≤ L_max ∧ ∃ u ∈ G, b = cyc u) ∧
    targetLen ≤ (appendCyclesRec cyc u₀ targetLen targetLen).flatten.length ∧
    (appendCyclesRec cyc u₀ targetLen targetLen).flatten.length < targetLen + L_max := by
  suffices ∀ k : ℕ, u₀ ++ (appendCyclesRec cyc u₀ targetLen k).flatten ∈ G ∧
      (∀ b ∈ appendCyclesRec cyc u₀ targetLen k,
        L_min ≤ b.length ∧ b.length ≤ L_max ∧ ∃ u ∈ G, b = cyc u) ∧
      (targetLen ≤ (appendCyclesRec cyc u₀ targetLen k).flatten.length ∨
        k ≤ (appendCyclesRec cyc u₀ targetLen k).flatten.length) ∧
      (appendCyclesRec cyc u₀ targetLen k).flatten.length < targetLen + L_max by
    rcases this targetLen with ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3.elim id id, h4⟩
  intro k; induction k with
  | zero =>
    refine ⟨by simpa [appendCyclesRec] using hu₀, fun _ hb ↦ by simp [appendCyclesRec] at hb,
      Or.inr (by simp), ?_⟩
    simp only [appendCyclesRec, List.flatten_nil, List.length_nil]
    have := hL_min.trans (hcyc u₀ hu₀).1; have := (hcyc u₀ hu₀).2.1; omega
  | succ k ih =>
    rcases ih with ⟨ihG, ihB, ihProg, ihLt⟩
    simp only [appendCyclesRec]; split_ifs with hdone
    · exact ⟨ihG, ihB, Or.inl hdone, ihLt⟩
    · have ihProg' := ihProg.resolve_left hdone
      obtain ⟨hb_ge, hb_le, hbG⟩ := hcyc _ ihG
      refine ⟨by simpa [List.flatten_concat, List.append_assoc] using hbG, fun b hb ↦ ?_,
        Or.inr (by simp only [List.flatten_concat, List.length_append]; omega),
        by simp only [List.flatten_concat, List.length_append]; omega⟩
      rcases List.mem_append.mp hb with hb | hb
      · exact ihB b hb
      · exact List.mem_singleton.mp hb ▸ ⟨hb_ge, hb_le, _, ihG, rfl⟩

private lemma exists_take_flatten_step {A : Type*} {Q : List A} {Vs : List (List A)}
    {N L_max : ℕ} (hQN : Q.length < N) (hN_lt : N < Q.length + Vs.flatten.length)
    (hVs_le : ∀ b ∈ Vs, b.length ≤ L_max) :
    ∃ k ≤ Vs.length, Q.length + (Vs.take k).flatten.length ≤ N ∧
      N - (Q.length + (Vs.take k).flatten.length) ≤ L_max := by
  classical
  have hex : ∃ k : ℕ, N < Q.length + (Vs.take k).flatten.length :=
    ⟨Vs.length, by simpa only [List.take_length] using hN_lt⟩
  let k_min := Nat.find hex
  have hk_gt : N < Q.length + (Vs.take k_min).flatten.length := Nat.find_spec hex
  have hk_pos : 1 ≤ k_min := by
    by_contra h0; have hk0 : k_min = 0 := by omega
    rw [hk0, List.take_zero, List.flatten_nil, List.length_nil, add_zero] at hk_gt; omega
  have hk_le : k_min ≤ Vs.length := by
    by_contra hgt; push Not at hgt
    have h1 : Vs.take (k_min - 1) = Vs := List.take_of_length_le (by omega)
    have h2 : Vs.take k_min = Vs := List.take_of_length_le (by omega)
    exact Nat.find_min hex (by omega : k_min - 1 < k_min) (by rw [h1]; rwa [h2] at hk_gt)
  set k := k_min - 1; have hk_succ : k + 1 = k_min := by omega
  have hk_lt_len : k < Vs.length := by omega
  have hk_le_N : Q.length + (Vs.take k).flatten.length ≤ N := by
    by_contra hgt; push Not at hgt; exact Nat.find_min hex (by omega : k < k_min) hgt
  have hk_gt' : N < Q.length + ((Vs.take k).flatten.length + Vs[k].length) := by
    simpa only [← hk_succ, List.take_add_one, List.getElem?_eq_getElem hk_lt_len,
      Option.toList_some, List.flatten_concat, List.length_append] using hk_gt
  have := hVs_le Vs[k] (List.getElem_mem hk_lt_len)
  exact ⟨k, by omega, hk_le_N, by omega⟩

private lemma eventuallyFalseMatrix_mem_iff_forall_le {α : ℕ → ℕ → Bool} :
    α ∈ PaperLib.Descriptive.eventuallyFalseMatrix ↔
      ∀ M : ℕ, ∃ T : ℕ, ∀ t ≥ T, (Nat.unpair t).1 ≤ M →
        α (Nat.unpair t).1 (Nat.unpair t).2 = false := by
  rw [PaperLib.Descriptive.mem_eventuallyFalseMatrix_iff]
  refine ⟨fun hα M ↦ ?_, fun h m ↦ ?_⟩
  · choose K hK using hα
    let K₀ : ℕ := (Finset.range (M + 1)).sup K
    let T : ℕ :=
      ((Finset.range (M + 1)).product (Finset.range K₀)).sup (fun p ↦ Nat.pair p.1 p.2) + 1
    refine ⟨T, fun t ht hfst ↦ ?_⟩
    have hmem_m : (Nat.unpair t).1 ∈ Finset.range (M + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hfst)
    have hk_ge : K₀ ≤ (Nat.unpair t).2 := by
      by_contra hk_lt; push Not at hk_lt
      have hp_mem : Nat.unpair t ∈ (Finset.range (M + 1)).product (Finset.range K₀) :=
        Finset.mem_product.mpr ⟨hmem_m, Finset.mem_range.mpr hk_lt⟩
      have hpair_le : Nat.pair (Nat.unpair t).1 (Nat.unpair t).2 < T :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) hp_mem)
      rw [Nat.pair_unpair] at hpair_le; omega
    exact hK (Nat.unpair t).1 (Nat.unpair t).2 ((Finset.le_sup hmem_m).trans hk_ge)
  · by_contra hm; push Not at hm; obtain ⟨T, hT⟩ := h m
    let K : ℕ := (Finset.range T).sup (fun t ↦ (Nat.unpair t).2) + 1
    obtain ⟨k, _, hk_ne⟩ := hm K; let t := Nat.pair m k
    have ht_ge : T ≤ t := by
      by_contra ht_lt; push Not at ht_lt
      have hk_lt : (Nat.unpair t).2 < K := Nat.lt_succ_of_le
        (Finset.le_sup (f := fun s ↦ (Nat.unpair s).2) (Finset.mem_range.mpr ht_lt))
      rw [show (Nat.unpair t).2 = k by simp [t, Nat.unpair_pair]] at hk_lt; omega
    have hfalse := hT t ht_ge (by simp [t, Nat.unpair_pair])
    simp only [t, Nat.unpair_pair] at hfalse; exact hk_ne hfalse

private structure StageSchedule {A : Type*} [TopologicalSpace A]
    (X : Subshift A ℕ) [MeasurableSpace X] (ν μ : Measure X) where
  G : Set (List A)
  hG_sub : G ⊆ prefixLanguage (X : Set (ℕ → A))
  u_init : List A
  hu_init : u_init ∈ G
  w₀ : List A
  hw₀_adm : w₀ ∈ prefixLanguage (X : Set (ℕ → A))
  hw₀_diff : ν.real (X.subshiftCylinder w₀) ≠ μ.real (X.subshiftCylinder w₀)
  F : ℕ → Finset (List A)
  hw₀_F : ∀ t, w₀ ∈ F t
  hF_exhaust : ∀ w : List A, w ≠ [] → ∃ idx, ∀ t ≥ idx, w ∈ F t
  hF_mono : ∀ {s t}, s ≤ t → F s ⊆ F t
  L_min : ℕ → ℕ
  hL_min_pos : ∀ t, 1 ≤ L_min t
  hw_mul_L_min : ∀ t w, w ∈ F t → (t + 2) * w.length ≤ L_min t
  L_ν : ℕ → ℕ
  L_μ : ℕ → ℕ
  hL_min_le_ν : ∀ t, L_min t ≤ L_ν t
  hL_min_le_μ : ∀ t, L_min t ≤ L_μ t
  cyc_ν : ℕ → List A → List A
  cyc_μ : ℕ → List A → List A
  hcyc_ν : ∀ t u, u ∈ G →
    L_min t ≤ (cyc_ν t u).length ∧ (cyc_ν t u).length ≤ L_ν t ∧ u ++ cyc_ν t u ∈ G ∧
    ∀ w ∈ F t, |(wordOccCountList w (cyc_ν t u) : ℝ) / ((cyc_ν t u).length : ℝ) -
      ν.real (X.subshiftCylinder w)| ≤ 1 / ((t : ℝ) + 2)
  hcyc_μ : ∀ t u, u ∈ G →
    L_min t ≤ (cyc_μ t u).length ∧ (cyc_μ t u).length ≤ L_μ t ∧ u ++ cyc_μ t u ∈ G ∧
    ∀ w ∈ F t, |(wordOccCountList w (cyc_μ t u) : ℝ) / ((cyc_μ t u).length : ℝ) -
      μ.real (X.subshiftCylinder w)| ≤ 1 / ((t : ℝ) + 2)

private lemma exists_stageSchedule {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Countable A] (X : Subshift A ℕ) (hspec : X.HasRightFeebleSpecification)
    [MeasurableSpace X] [BorelSpace X] {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hν : MeasurePreserving (X.restrictShift 1) ν ν)
    (hμ : MeasurePreserving (X.restrictShift 1) μ μ) (hνμ : ν ≠ μ) :
    Nonempty (StageSchedule X ν μ) := by
  classical
  rcases hspec with ⟨G, hG_spec⟩
  obtain ⟨u_init, hu_init⟩ : G.Nonempty := hG_spec.2.1
  obtain ⟨w₀, hw₀_ne, hw₀_adm, hw₀_diff⟩ := exists_nonempty_list_measure_subshiftCylinder_ne X hνμ
  let _ : Nonempty {w : List A // w ≠ []} := ⟨⟨w₀, hw₀_ne⟩⟩
  obtain ⟨enumWord, henum_surj⟩ := exists_surjective_nat {w : List A // w ≠ []}
  let F : ℕ → Finset (List A) := fun t ↦
    insert w₀ ((Finset.range (t + 1)).image fun i ↦ (enumWord i).1)
  have hF_ne : ∀ t w, w ∈ F t → w ≠ [] := fun t w hw ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | ⟨i, _, rfl⟩ <;> [exact hw₀_ne; exact (enumWord i).2]
  have hF_mono : ∀ {s t}, s ≤ t → F s ⊆ F t := fun {s t} hst w hw ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hw ⊢
    rcases hw with rfl | ⟨i, hi, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨i, by omega, rfl⟩]
  have hF_exhaust : ∀ w : List A, w ≠ [] → ∃ idx, ∀ t ≥ idx, w ∈ F t := fun w hw_ne ↦ by
    obtain ⟨idx, hidx⟩ := henum_surj ⟨w, hw_ne⟩
    exact ⟨idx, fun t ht ↦ Finset.mem_insert_of_mem <|
      Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr (by omega), congrArg Subtype.val hidx⟩⟩
  let L_min : ℕ → ℕ := fun t ↦ (t + 2) * ((F t).sup List.length + 1)
  have hL_min_pos : ∀ t, 1 ≤ L_min t := fun t ↦ Nat.mul_pos (by omega) (Nat.succ_pos _)
  have h_ex : ∀ (ρ : Measure X), MeasurePreserving (X.restrictShift 1) ρ ρ →
      [IsProbabilityMeasure ρ] → ∀ t, ∃ L_max, L_min t ≤ L_max ∧ ∀ u ∈ G, ∃ blk : List A,
        L_min t ≤ blk.length ∧ blk.length ≤ L_max ∧ u ++ blk ∈ G ∧
        ∀ w ∈ F t, |(wordOccCountList w blk : ℝ) / (blk.length : ℝ) -
          ρ.real (X.subshiftCylinder w)| ≤ 1 / ((t : ℝ) + 2) := fun _ hρ _ t ↦
    exists_spec_cycle_of_measurePreserving X hG_spec hρ (F t) (hF_ne t)
      (by positivity) (hL_min_pos t)
  have h_ν_ex := h_ex ν hν; have h_μ_ex := h_ex μ hμ
  let cyc_ν : ℕ → List A → List A := fun t u ↦
    if hu : u ∈ G then ((h_ν_ex t).choose_spec.2 u hu).choose else []
  let cyc_μ : ℕ → List A → List A := fun t u ↦
    if hu : u ∈ G then ((h_μ_ex t).choose_spec.2 u hu).choose else []
  exact ⟨{
    G := G, hG_sub := hG_spec.1, u_init := u_init, hu_init := hu_init,
    w₀ := w₀, hw₀_adm := hw₀_adm, hw₀_diff := hw₀_diff,
    F := F, hw₀_F := fun t ↦ Finset.mem_insert_self w₀ _,
    hF_exhaust := hF_exhaust, hF_mono := hF_mono, L_min := L_min, hL_min_pos := hL_min_pos,
    hw_mul_L_min := fun t w hw ↦
      Nat.mul_le_mul_left (t + 2) ((Finset.le_sup (f := List.length) hw).trans (Nat.le_succ _)),
    L_ν := fun t ↦ (h_ν_ex t).choose, L_μ := fun t ↦ (h_μ_ex t).choose,
    hL_min_le_ν := fun t ↦ (h_ν_ex t).choose_spec.1,
    hL_min_le_μ := fun t ↦ (h_μ_ex t).choose_spec.1, cyc_ν := cyc_ν, cyc_μ := cyc_μ,
    hcyc_ν := fun t u hu ↦ by
      dsimp only [cyc_ν]; rw [dite_eq_left hu]; exact ((h_ν_ex t).choose_spec.2 u hu).choose_spec
    hcyc_μ := fun t u hu ↦ by
      dsimp only [cyc_μ]; rw [dite_eq_left hu]; exact ((h_μ_ex t).choose_spec.2 u hu).choose_spec
  }⟩

section StageScheduleOps

variable {A : Type*} [TopologicalSpace A] {X : Subshift A ℕ} [MeasurableSpace X] {ν μ : Measure X}

private def stageUBlocks (S : StageSchedule X ν μ) (α : ℕ → ℕ → Bool) (t : ℕ)
    (P : List A) : List (List A) :=
  if α (Nat.unpair t).1 (Nat.unpair t).2 = true then
    let targetU := P.length / ((Nat.unpair t).1 + 1) + 1
    appendCyclesRec (S.cyc_μ t) P targetU targetU
  else []

private def stageVBlocks (S : StageSchedule X ν μ) (α : ℕ → ℕ → Bool) (t : ℕ)
    (P : List A) : List (List A) :=
  let Q := P ++ (stageUBlocks S α t P).flatten
  let targetV := max ((t + 2) * Q.length) ((t + 2) * (S.L_ν (t + 1) + S.L_μ (t + 1)))
  appendCyclesRec (S.cyc_ν t) Q targetV targetV

private def stagePrefix (S : StageSchedule X ν μ) (α : ℕ → ℕ → Bool) : ℕ → List A
  | 0 => S.u_init ++
      (appendCyclesRec (S.cyc_ν 0) S.u_init (S.L_ν 0 + S.L_μ 0) (S.L_ν 0 + S.L_μ 0)).flatten
  | t + 1 =>
    let P := stagePrefix S α t
    P ++ (stageUBlocks S α t P).flatten ++ (stageVBlocks S α t P).flatten

private def stageMid (S : StageSchedule X ν μ) (α : ℕ → ℕ → Bool) (t : ℕ) : List A :=
  stagePrefix S α t ++ (stageUBlocks S α t (stagePrefix S α t)).flatten

private lemma stageBlocks_flatten_err (S : StageSchedule X ν μ) (t : ℕ) {w : List A}
    (hwF : w ∈ S.F t) (Bs : List (List A)) {p : ℝ} (hBs_len : ∀ b ∈ Bs, S.L_min t ≤ b.length)
    (hBs_freq : ∀ b ∈ Bs, |(wordOccCountList w b : ℝ) / (b.length : ℝ) - p| ≤ 1 / ((t : ℝ) + 2)) :
    |(wordOccCountList w Bs.flatten : ℝ) - p * (Bs.flatten.length : ℝ)| ≤
      (2 / ((t : ℝ) + 2)) * (Bs.flatten.length : ℝ) := by
  have hL_pos : (0 : ℝ) < (S.L_min t : ℝ) := Nat.cast_pos.mpr (S.hL_min_pos t)
  have hwL : (w.length : ℝ) / (S.L_min t : ℝ) ≤ 1 / ((t : ℝ) + 2) := by
    rw [div_le_div_iff₀ hL_pos (by positivity), one_mul, mul_comm]
    exact_mod_cast S.hw_mul_L_min t w hwF
  have hsum : (1 : ℝ) / ((t : ℝ) + 2) + (w.length : ℝ) / (S.L_min t : ℝ) ≤ 2 / ((t : ℝ) + 2) := by
    have h2 : (1 : ℝ) / ((t : ℝ) + 2) + 1 / ((t : ℝ) + 2) = 2 / ((t : ℝ) + 2) := by ring
    linarith
  exact (abs_wordOccCountList_flatten_sub_mul_le w Bs (S.hL_min_pos t) hBs_len hBs_freq).trans
    (mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _))

private lemma stageUBlocks_spec (S : StageSchedule X ν μ) (α : ℕ → ℕ → Bool) (t : ℕ)
    {P : List A} (hP : P ∈ S.G) :
    P ++ (stageUBlocks S α t P).flatten ∈ S.G ∧
    (∀ b ∈ stageUBlocks S α t P, S.L_min t ≤ b.length ∧ b.length ≤ S.L_μ t ∧
      ∀ w ∈ S.F t, |(wordOccCountList w b : ℝ) / (b.length : ℝ) -
        μ.real (X.subshiftCylinder w)| ≤ 1 / ((t : ℝ) + 2)) ∧
    (stageUBlocks S α t P).flatten.length < P.length / ((Nat.unpair t).1 + 1) + 1 + S.L_μ t ∧
    (α (Nat.unpair t).1 (Nat.unpair t).2 = true →
      P.length ≤ ((Nat.unpair t).1 + 1) * (stageUBlocks S α t P).flatten.length) ∧
    (α (Nat.unpair t).1 (Nat.unpair t).2 = false → stageUBlocks S α t P = []) := by
  by_cases hbit : α (Nat.unpair t).1 (Nat.unpair t).2 = true
  · let targetU := P.length / ((Nat.unpair t).1 + 1) + 1
    have hU_eq : stageUBlocks S α t P = appendCyclesRec (S.cyc_μ t) P targetU targetU := by
      dsimp only [stageUBlocks]; rw [ite_eq_left hbit]
    rw [hU_eq]
    have hsp := appendCyclesRec_spec (S.cyc_μ t) (S.hL_min_pos t)
      (fun u hu ↦ let h := S.hcyc_μ t u hu; ⟨h.1, h.2.1, h.2.2.1⟩) hP targetU
    refine ⟨hsp.1, fun b hb ↦ ?_, hsp.2.2.2, fun _ ↦ ?_,
      fun hfalse ↦ by cases hbit.symm.trans hfalse⟩
    · obtain ⟨hb_ge, hb_le, u, hu, rfl⟩ := hsp.2.1 b hb
      exact ⟨hb_ge, hb_le, (S.hcyc_μ t u hu).2.2.2⟩
    · have hdiv : P.length < targetU * ((Nat.unpair t).1 + 1) := by
        have := Nat.div_add_mod P.length ((Nat.unpair t).1 + 1)
        have := Nat.mod_lt P.length (Nat.succ_pos (Nat.unpair t).1); dsimp [targetU]; nlinarith
      exact hdiv.le.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hsp.2.2.1)
  · have hU_eq : stageUBlocks S α t P = [] := by dsimp only [stageUBlocks]; rw [ite_eq_right hbit]
    rw [hU_eq, List.flatten_nil, List.append_nil, List.length_nil]
    exact ⟨hP, fun _ hb ↦ by simp at hb, Nat.lt_of_lt_of_le (Nat.succ_pos 0)
      (((S.hL_min_pos t).trans (S.hL_min_le_μ t)).trans (Nat.le_add_left (S.L_μ t) _)),
      fun ht ↦ absurd ht hbit, fun _ ↦ rfl⟩

private lemma stageVBlocks_spec (S : StageSchedule X ν μ) (α : ℕ → ℕ → Bool) (t : ℕ)
    {P : List A} (hP : P ∈ S.G) :
    let Q := P ++ (stageUBlocks S α t P).flatten
    let targetV := max ((t + 2) * Q.length) ((t + 2) * (S.L_ν (t + 1) + S.L_μ (t + 1)))
    Q ++ (stageVBlocks S α t P).flatten ∈ S.G ∧
    (∀ b ∈ stageVBlocks S α t P, S.L_min t ≤ b.length ∧ b.length ≤ S.L_ν t ∧
      ∀ w ∈ S.F t, |(wordOccCountList w b : ℝ) / (b.length : ℝ) -
        ν.real (X.subshiftCylinder w)| ≤ 1 / ((t : ℝ) + 2)) ∧
    targetV ≤ (stageVBlocks S α t P).flatten.length := by
  intro Q targetV
  have hsp := appendCyclesRec_spec (S.cyc_ν t) (S.hL_min_pos t)
    (fun u hu ↦ let h := S.hcyc_ν t u hu; ⟨h.1, h.2.1, h.2.2.1⟩)
    (stageUBlocks_spec S α t hP).1 targetV
  refine ⟨hsp.1, fun b hb ↦ ?_, hsp.2.2.1⟩
  obtain ⟨hb_ge, hb_le, u, hu, rfl⟩ := hsp.2.1 b hb; exact ⟨hb_ge, hb_le, (S.hcyc_ν t u hu).2.2.2⟩

private lemma stagePrefix_inv (S : StageSchedule X ν μ) (α : ℕ → ℕ → Bool) (t : ℕ) :
    stagePrefix S α t ∈ S.G ∧ (t + 1) * (S.L_ν t + S.L_μ t) ≤ (stagePrefix S α t).length := by
  induction t with
  | zero =>
    have hsp := appendCyclesRec_spec (S.cyc_ν 0) (S.hL_min_pos 0)
      (fun u hu ↦ let h := S.hcyc_ν 0 u hu; ⟨h.1, h.2.1, h.2.2.1⟩) S.hu_init (S.L_ν 0 + S.L_μ 0)
    have := hsp.2.2.1
    exact ⟨hsp.1, by simp only [stagePrefix, List.length_append, zero_add, one_mul]; omega⟩
  | succ t ih =>
    have hV := stageVBlocks_spec S α t ih.1; dsimp only at hV
    refine ⟨by simpa only [stagePrefix, List.append_assoc] using hV.1, ?_⟩
    simp only [stagePrefix, List.length_append]
    exact ((le_max_right _ _).trans hV.2.2).trans (Nat.le_add_left _ _)

private lemma stagePrefix_pos (S : StageSchedule X ν μ) (α : ℕ → ℕ → Bool) (t : ℕ) :
    t + 1 ≤ (stagePrefix S α t).length :=
  (Nat.le_mul_of_pos_right (t + 1)
    (by have := S.hL_min_pos t; have := S.hL_min_le_ν t; omega)).trans (stagePrefix_inv S α t).2

private lemma stagePrefix_isPrefix_le (S : StageSchedule X ν μ) (α : ℕ → ℕ → Bool)
    {s t : ℕ} (hst : s ≤ t) : stagePrefix S α s <+: stagePrefix S α t := by
  induction hst with
  | refl => exact List.prefix_rfl
  | @step m _ ih =>
    exact ih.trans (by simp only [stagePrefix, List.append_assoc]; exact List.prefix_append _ _)

private lemma stagePrefix_congr (S : StageSchedule X ν μ) {α β : ℕ → ℕ → Bool} {t : ℕ}
    (h : ∀ s < t, α (Nat.unpair s).1 (Nat.unpair s).2 = β (Nat.unpair s).1 (Nat.unpair s).2) :
    stagePrefix S α t = stagePrefix S β t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hPt := ih fun s hs ↦ h s (hs.trans (Nat.lt_succ_self t))
    have hU : stageUBlocks S α t (stagePrefix S α t) = stageUBlocks S β t (stagePrefix S β t) := by
      dsimp only [stageUBlocks]; rw [h t (Nat.lt_succ_self t), hPt]
    have hV : stageVBlocks S α t (stagePrefix S α t) = stageVBlocks S β t (stagePrefix S β t) := by
      dsimp only [stageVBlocks]; rw [hU, hPt]
    dsimp only [stagePrefix]; rw [hU, hV, hPt]

private def buildSeq (S : StageSchedule X ν μ) (α : ℕ → ℕ → Bool) (n : ℕ) : A :=
  (stagePrefix S α n)[n]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (stagePrefix_pos S α n))

private lemma prefixWord_buildSeq (S : StageSchedule X ν μ) (α : ℕ → ℕ → Bool) (t : ℕ) :
    prefixWord (buildSeq S α) (stagePrefix S α t).length = stagePrefix S α t := by
  refine prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦ ?_⟩
  simp only [buildSeq]
  rcases le_total i t with hit | hti
  · exact (stagePrefix_isPrefix_le S α hit).getElem
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (stagePrefix_pos S α i))
  · exact ((stagePrefix_isPrefix_le S α hti).getElem hi).symm

private def wadgeMap (S : StageSchedule X ν μ) (α : ℕ → ℕ → Bool) : X :=
  ⟨buildSeq S α, mem_of_isClosed_of_forall_prefixWord_mem X.isClosed fun k ↦
    mem_prefixLanguage_of_isPrefix (prefixWord_buildSeq S α k ▸
      prefixWord_isPrefix_of_le (buildSeq S α) ((Nat.le_succ k).trans (stagePrefix_pos S α k)))
      (S.hG_sub (stagePrefix_inv S α k).1)⟩

private lemma continuous_wadgeMap (S : StageSchedule X ν μ) :
    Continuous (wadgeMap S) := by
  refine Continuous.subtype_mk (continuous_pi fun n ↦ ?_) _
  rw [continuous_iff_continuousAt]; intro α₀
  let U : Set (ℕ → ℕ → Bool) := ⋂ s ∈ (Finset.range n : Set ℕ),
    (fun α : ℕ → ℕ → Bool ↦ α (Nat.unpair s).1 (Nat.unpair s).2) ⁻¹'
      {α₀ (Nat.unpair s).1 (Nat.unpair s).2}
  have hU_open : IsOpen U := (Finset.finite_toSet _).isOpen_biInter fun s _ ↦
    (isOpen_discrete _).preimage
      ((continuous_apply (Nat.unpair s).2).comp (continuous_apply (Nat.unpair s).1))
  refine ContinuousAt.congr_of_eventuallyEq
    (continuousAt_const : ContinuousAt (fun _ : ℕ → ℕ → Bool ↦ buildSeq S α₀ n) α₀) ?_
  filter_upwards [hU_open.mem_nhds (by simp [U])] with α hα
  have hagree : ∀ s < n, α (Nat.unpair s).1 (Nat.unpair s).2 =
      α₀ (Nat.unpair s).1 (Nat.unpair s).2 := fun s hs ↦ by
    simp only [U, Set.mem_iInter, Finset.mem_coe, Finset.mem_range, Set.mem_preimage,
      Set.mem_singleton_iff] at hα; exact hα s hs
  simp only [buildSeq, stagePrefix_congr S hagree]

private lemma hw_mul_stagePrefix (S : StageSchedule X ν μ) (α : ℕ → ℕ → Bool) (t : ℕ)
    {w : List A} (hwF : w ∈ S.F t) :
    ((t : ℝ) + 1) * (w.length : ℝ) ≤ ((stagePrefix S α t).length : ℝ) := by
  exact_mod_cast (Nat.mul_le_mul_right w.length (by omega : t + 1 ≤ t + 2)).trans
    ((S.hw_mul_L_min t w hwF).trans (((S.hL_min_le_ν t).trans (Nat.le_add_right _ _)).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos t)).trans (stagePrefix_inv S α t).2)))

private lemma stagePrefix_succ_list_err [IsProbabilityMeasure ν] (S : StageSchedule X ν μ)
    (α : ℕ → ℕ → Bool) (t : ℕ) {w : List A} (hwF : w ∈ S.F t) :
    |(wordOccCountList w (stagePrefix S α (t + 1)) : ℝ) -
      ν.real (X.subshiftCylinder w) * ((stagePrefix S α (t + 1)).length : ℝ)| ≤
    (4 / ((t : ℝ) + 2)) * ((stagePrefix S α (t + 1)).length : ℝ) := by
  let P := stagePrefix S α t; let Q := stageMid S α t; let Vs := stageVBlocks S α t P
  have hV := stageVBlocks_spec S α t (stagePrefix_inv S α t).1; dsimp only at hV
  have hQ_eq : Q = P ++ (stageUBlocks S α t P).flatten := rfl
  have hP1_eq : stagePrefix S α (t + 1) = Q ++ Vs.flatten := rfl
  have happ := abs_wordOccCountList_append_sub_same_mul_le w Q Vs.flatten
    (abs_wordOccCountList_sub_mul_le_length w Q measureReal_nonneg
      (probReal_univ (μ := ν) ▸ measureReal_mono (subset_univ _)))
    (stageBlocks_flatten_err S t hwF Vs (fun b hb ↦ (hV.2.1 b hb).1)
      (fun b hb ↦ (hV.2.1 b hb).2.2 w hwF))
  rw [← hP1_eq] at happ
  have hQ_div : (Q.length : ℝ) ≤ (1 / ((t : ℝ) + 2)) * ((stagePrefix S α (t + 1)).length : ℝ) := by
    have h1 : (t + 2) * Q.length ≤ Vs.flatten.length := hQ_eq ▸ (le_max_left _ _).trans hV.2.2
    have h2r : ((t : ℝ) + 2) * (Q.length : ℝ) ≤ ((stagePrefix S α (t + 1)).length : ℝ) := by
      rw [hP1_eq, List.length_append]
      exact_mod_cast h1.trans (Nat.le_add_left Vs.flatten.length Q.length)
    linarith [show (1 / ((t : ℝ) + 2)) * ((stagePrefix S α (t + 1)).length : ℝ) =
      ((stagePrefix S α (t + 1)).length : ℝ) / ((t : ℝ) + 2) by ring,
      (le_div_iff₀' (by positivity : (0 : ℝ) < (t : ℝ) + 2)).mpr h2r]
  have hw_div : (w.length : ℝ) ≤ (1 / ((t : ℝ) + 2)) * ((stagePrefix S α (t + 1)).length : ℝ) := by
    have h2r : ((t : ℝ) + 2) * (w.length : ℝ) ≤ ((stagePrefix S α (t + 1)).length : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        hw_mul_stagePrefix S α (t + 1) (S.hF_mono (Nat.le_succ t) hwF)
    linarith [show (1 / ((t : ℝ) + 2)) * ((stagePrefix S α (t + 1)).length : ℝ) =
      ((stagePrefix S α (t + 1)).length : ℝ) / ((t : ℝ) + 2) by ring,
      (le_div_iff₀' (by positivity : (0 : ℝ) < (t : ℝ) + 2)).mpr h2r]
  have hV_le : (Vs.flatten.length : ℝ) ≤ ((stagePrefix S α (t + 1)).length : ℝ) := by
    rw [hP1_eq, List.length_append]; exact_mod_cast Nat.le_add_left _ _
  have h2V := mul_le_mul_of_nonneg_left hV_le (by positivity : (0 : ℝ) ≤ 2 / ((t : ℝ) + 2))
  exact happ.trans (by
    linarith [show (1 / ((t : ℝ) + 2)) * ((stagePrefix S α (t + 1)).length : ℝ) +
      (2 / ((t : ℝ) + 2)) * ((stagePrefix S α (t + 1)).length : ℝ) +
      (1 / ((t : ℝ) + 2)) * ((stagePrefix S α (t + 1)).length : ℝ) =
      (4 / ((t : ℝ) + 2)) * ((stagePrefix S α (t + 1)).length : ℝ) by ring])

private lemma stagePrefix_list_err_of_ge_two [IsProbabilityMeasure ν] (S : StageSchedule X ν μ)
    (α : ℕ → ℕ → Bool) {t : ℕ} (ht2 : 2 ≤ t) {w : List A} (hwF : w ∈ S.F (t - 1)) :
    |(wordOccCountList w (stagePrefix S α t) : ℝ) -
      ν.real (X.subshiftCylinder w) * ((stagePrefix S α t).length : ℝ)| ≤
    (4 / ((t : ℝ) + 1)) * ((stagePrefix S α t).length : ℝ) := by
  have ht_sub : t - 1 + 1 = t := by omega
  have h := stagePrefix_succ_list_err S α (t - 1) hwF; rw [ht_sub] at h
  simpa only [show ((t - 1 : ℕ) : ℝ) + 2 = (t : ℝ) + 1 by
    exact_mod_cast (by omega : (t - 1) + 2 = t + 1)] using h

private lemma stagePrefix_seq_err_of_ge_two [IsProbabilityMeasure ν] (S : StageSchedule X ν μ)
    (α : ℕ → ℕ → Bool) {t : ℕ} (ht2 : 2 ≤ t) {w : List A} (hwF : w ∈ S.F (t - 1)) :
    |(wordOccCountSeq w (buildSeq S α) (stagePrefix S α t).length : ℝ) /
        ((stagePrefix S α t).length : ℝ) -
      ν.real (X.subshiftCylinder w)| ≤ 5 / ((t : ℝ) + 1) := by
  have hP_pos_t : 1 ≤ (stagePrefix S α t).length :=
    (Nat.succ_pos t).trans_le (stagePrefix_pos S α t)
  have hcmp := abs_wordOccCountSeq_div_sub_of_prefixWord (prefixWord_buildSeq S α t)
    hP_pos_t (stagePrefix_list_err_of_ge_two S α ht2 hwF)
  have hw_le_P : (w.length : ℝ) ≤ (1 / ((t : ℝ) + 1)) * ((stagePrefix S α t).length : ℝ) := by
    rw [show (1 / ((t : ℝ) + 1)) * ((stagePrefix S α t).length : ℝ) =
        ((stagePrefix S α t).length : ℝ) / ((t : ℝ) + 1) by ring, le_div_iff₀' (by positivity)]
    exact hw_mul_stagePrefix S α t (S.hF_mono (by omega) hwF)
  refine hcmp.trans ((div_le_iff₀ (Nat.cast_pos.mpr hP_pos_t)).mpr ?_)
  linarith [show 5 / ((t : ℝ) + 1) * ((stagePrefix S α t).length : ℝ) =
    (4 / ((t : ℝ) + 1)) * ((stagePrefix S α t).length : ℝ) +
      (1 / ((t : ℝ) + 1)) * ((stagePrefix S α t).length : ℝ) by ring]

private lemma exists_stage_interval (S : StageSchedule X ν μ) (α : ℕ → ℕ → Bool) {T₀ N : ℕ}
    (hN : (stagePrefix S α T₀).length ≤ N) :
    ∃ t ≥ T₀, (stagePrefix S α t).length ≤ N ∧ N < (stagePrefix S α (t + 1)).length := by
  classical
  have hex_gt : ∃ t : ℕ, N < (stagePrefix S α t).length :=
    ⟨N + 1, (Nat.lt_succ_self N).trans_le
      ((Nat.le_succ (N + 1)).trans (stagePrefix_pos S α (N + 1)))⟩
  let t_min := Nat.find hex_gt
  have ht_min_lt : N < (stagePrefix S α t_min).length := Nat.find_spec hex_gt
  have ht_min_pos : 1 ≤ t_min := by
    by_contra h0; have ht0 : t_min = 0 := by omega
    rw [ht0] at ht_min_lt; have := (stagePrefix_isPrefix_le S α (Nat.zero_le T₀)).length_le; omega
  set t := t_min - 1; have ht_succ : t + 1 = t_min := by omega
  have ht_le : (stagePrefix S α t).length ≤ N := by
    by_contra hgt; push Not at hgt; exact Nat.find_min hex_gt (by omega : t < t_min) hgt
  have ht_ge : T₀ ≤ t := by
    by_contra ht_lt; push Not at ht_lt
    have := (stagePrefix_isPrefix_le S α (by omega : t + 1 ≤ T₀)).length_le
    have : N < (stagePrefix S α (t + 1)).length := ht_succ.symm ▸ ht_min_lt; omega
  exact ⟨t, ht_ge, ht_le, ht_succ ▸ ht_min_lt⟩

private lemma wadgeMap_dist_lt_of_mem_stage [IsProbabilityMeasure ν] (S : StageSchedule X ν μ)
    (α : ℕ → ℕ → Bool) {M t N : ℕ} {w : List A} {ε : ℝ} (ht2 : 2 ≤ t)
    (hwF_prev : w ∈ S.F (t - 1)) (hM_bound : (1 : ℝ) / ((M : ℝ) + 1) < ε / 4)
    (ht_err_bound : (1 : ℝ) / ((t : ℝ) + 1) < ε / 64)
    (hmat : (Nat.unpair t).1 ≤ M → α (Nat.unpair t).1 (Nat.unpair t).2 = false)
    (ht_leN : (stagePrefix S α t).length ≤ N)
    (hN_lt : N < (stagePrefix S α (t + 1)).length) :
    dist ((wordOccCountSeq w (buildSeq S α) N : ℝ) / (N : ℝ))
      (ν.real (X.subshiftCylinder w)) < ε := by
  have hP_pos_t : 1 ≤ (stagePrefix S α t).length :=
    (Nat.succ_pos t).trans_le (stagePrefix_pos S α t)
  have hP_seq_err := stagePrefix_seq_err_of_ge_two S α ht2 hwF_prev
  have hwF_t : w ∈ S.F t := S.hF_mono (by omega) hwF_prev
  have hU := stageUBlocks_spec S α t (stagePrefix_inv S α t).1
  have hV := stageVBlocks_spec S α t (stagePrefix_inv S α t).1; dsimp only at hV
  set P := stagePrefix S α t; set Us := stageUBlocks S α t P
  set Q := stageMid S α t; set Vs := stageVBlocks S α t P
  have hQ_eq : Q = P ++ Us.flatten := rfl
  have hQ_len : Q.length = P.length + Us.flatten.length := List.length_append
  have hP1_eq : stagePrefix S α (t + 1) = Q ++ Vs.flatten := rfl
  have hε_pos : 0 < ε := by linarith [show (0 : ℝ) < 1 / ((M : ℝ) + 1) by positivity, hM_bound]
  have hU_len_le : Us.flatten.length ≤ P.length / (M + 1) + S.L_μ t := by
    by_cases hbit : α (Nat.unpair t).1 (Nat.unpair t).2 = true
    · have hm_gt : M < (Nat.unpair t).1 := by
        by_contra hm_le; push Not at hm_le; cases hbit.symm.trans (hmat hm_le)
      have := Nat.div_le_div_left (a := P.length) (by omega : M + 1 ≤ (Nat.unpair t).1 + 1)
        (Nat.succ_pos M)
      have hlt : Us.flatten.length < P.length / ((Nat.unpair t).1 + 1) + 1 + S.L_μ t := hU.2.2.1
      omega
    · rw [show Us = [] from hU.2.2.2.2 (Bool.eq_false_of_not_eq_true hbit)]; simp
  have hL_sum_le : ((S.L_ν t : ℝ) + (S.L_μ t : ℝ)) ≤ (P.length : ℝ) / ((t : ℝ) + 1) := by
    rw [le_div_iff₀' (by positivity)]; exact_mod_cast (stagePrefix_inv S α t).2
  have hLμ_le : (S.L_μ t : ℝ) ≤ (P.length : ℝ) / ((t : ℝ) + 1) :=
    (by linarith [show (0 : ℝ) ≤ (S.L_ν t : ℝ) by positivity] :
      (S.L_μ t : ℝ) ≤ (S.L_ν t : ℝ) + (S.L_μ t : ℝ)).trans hL_sum_le
  have hLν_le : (S.L_ν t : ℝ) ≤ (P.length : ℝ) / ((t : ℝ) + 1) :=
    (by linarith [show (0 : ℝ) ≤ (S.L_μ t : ℝ) by positivity] :
      (S.L_ν t : ℝ) ≤ (S.L_ν t : ℝ) + (S.L_μ t : ℝ)).trans hL_sum_le
  have hU_len_real : (Us.flatten.length : ℝ) ≤
      (1 / ((M : ℝ) + 1) + 1 / ((t : ℝ) + 1)) * (P.length : ℝ) := by
    have h1 : (Us.flatten.length : ℝ) ≤ ((P.length / (M + 1) : ℕ) : ℝ) + (S.L_μ t : ℝ) := by
      exact_mod_cast hU_len_le
    have hdiv : ((P.length / (M + 1) : ℕ) : ℝ) ≤ (P.length : ℝ) / ((M : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self P.length (M + 1)
    linarith [show (1 / ((M : ℝ) + 1) + 1 / ((t : ℝ) + 1)) * (P.length : ℝ) =
      (P.length : ℝ) / ((M : ℝ) + 1) + (P.length : ℝ) / ((t : ℝ) + 1) by ring]
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hP_pos_t.trans ht_leN)
  have hP_le_N_real : (P.length : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ht_leN
  rcases le_or_gt N Q.length with hNQ | hQN
  · have h1r : ((N - P.length : ℕ) : ℝ) ≤ (Us.flatten.length : ℝ) := by
      exact_mod_cast (show N - P.length ≤ Us.flatten.length by omega)
    have hjump' : ((N - P.length : ℕ) : ℝ) / (N : ℝ) ≤ 1 / ((M : ℝ) + 1) + 1 / ((t : ℝ) + 1) :=
      (div_le_iff₀ hN_pos_real).mpr
        (h1r.trans (hU_len_real.trans (mul_le_mul_of_nonneg_left hP_le_N_real (by positivity))))
    have htri := abs_sub_le ((wordOccCountSeq w (buildSeq S α) N : ℝ) / (N : ℝ))
      ((wordOccCountSeq w (buildSeq S α) P.length : ℝ) / (P.length : ℝ))
      (ν.real (X.subshiftCylinder w))
    rw [Real.dist_eq]
    exact htri.trans_lt ((add_le_add
      ((abs_wordOccCountSeq_div_add_sub_le w (buildSeq S α) hP_pos_t ht_leN).trans hjump')
      hP_seq_err).trans_lt (by linarith [show 6 * (1 / ((t : ℝ) + 1)) =
        1 / ((t : ℝ) + 1) + 5 / ((t : ℝ) + 1) by ring, hM_bound, ht_err_bound]))
  · have hP1_len : (stagePrefix S α (t + 1)).length = Q.length + Vs.flatten.length := by
      rw [hP1_eq, List.length_append]
    obtain ⟨k, _, hk_le_N, hk_diff⟩ := exists_take_flatten_step hQN (hP1_len ▸ hN_lt)
      fun b hb ↦ (hV.2.1 b hb).2.1
    set R := Q ++ (Vs.take k).flatten
    have hR_len : R.length = Q.length + (Vs.take k).flatten.length := List.length_append
    have hR_pos : 1 ≤ R.length := by omega
    have hR_pos_real : (0 : ℝ) < (R.length : ℝ) := Nat.cast_pos.mpr hR_pos
    have hR_le_N : R.length ≤ N := hR_len ▸ hk_le_N
    have hk_diff_R : N - R.length ≤ S.L_ν t := hR_len ▸ hk_diff
    have hR_pre : R <+: stagePrefix S α (t + 1) := by
      refine ⟨(Vs.drop k).flatten, ?_⟩
      rw [hP1_eq, List.append_assoc, ← List.flatten_append, List.take_append_drop]
    have hR_pre_seq := prefixWord_eq_of_isPrefix (prefixWord_buildSeq S α (t + 1)) hR_pre
    have hP_le_R : P.length ≤ R.length := by omega
    have hw_le_R : (w.length : ℝ) ≤ (1 / ((t : ℝ) + 1)) * (R.length : ℝ) := by
      rw [show (1 / ((t : ℝ) + 1)) * (R.length : ℝ) = (R.length : ℝ) / ((t : ℝ) + 1) by ring,
        le_div_iff₀' (by positivity)]
      exact (hw_mul_stagePrefix S α t hwF_t).trans (Nat.cast_le.mpr hP_le_R)
    have hR_err_list :
        |(wordOccCountList w R : ℝ) - ν.real (X.subshiftCylinder w) * (R.length : ℝ)| ≤
        (1 / ((M : ℝ) + 1) + 9 / ((t : ℝ) + 1)) * (R.length : ℝ) := by
      have hQ_list_err := abs_wordOccCountList_append_sub_same_mul_le w P Us.flatten
        (stagePrefix_list_err_of_ge_two S α ht2 hwF_prev)
        (abs_wordOccCountList_sub_mul_le_length w Us.flatten measureReal_nonneg
          (probReal_univ (μ := ν) ▸ measureReal_mono (subset_univ _)))
      have hTk_err := stageBlocks_flatten_err S t hwF_t (Vs.take k)
        (fun b hb ↦ (hV.2.1 b (List.mem_of_mem_take hb)).1)
        (fun b hb ↦ (hV.2.1 b (List.mem_of_mem_take hb)).2.2 w hwF_t)
      have happ := abs_wordOccCountList_append_sub_same_mul_le w Q (Vs.take k).flatten
        (hQ_eq ▸ hQ_list_err) hTk_err
      have hP_le_R_real : (P.length : ℝ) ≤ (R.length : ℝ) := Nat.cast_le.mpr hP_le_R
      have hTk_le_R : ((Vs.take k).flatten.length : ℝ) ≤ (R.length : ℝ) := by
        rw [hR_len]; exact_mod_cast Nat.le_add_left _ _
      have hPmul := mul_le_mul_of_nonneg_left hP_le_R_real (by positivity : (0 : ℝ) ≤ 4 / (t + 1))
      have hUmul := hU_len_real.trans (mul_le_mul_of_nonneg_left hP_le_R_real (by positivity))
      have hTkmul : (2 / ((t : ℝ) + 2)) * ((Vs.take k).flatten.length : ℝ) ≤
          (2 / ((t : ℝ) + 1)) * (R.length : ℝ) :=
        (mul_le_mul_of_nonneg_left hTk_le_R (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by gcongr; linarith) (Nat.cast_nonneg _))
      exact happ.trans (by linarith [show (4 / ((t : ℝ) + 1)) * (R.length : ℝ) +
          (1 / ((M : ℝ) + 1) + 1 / ((t : ℝ) + 1)) * (R.length : ℝ) +
          (1 / ((t : ℝ) + 1)) * (R.length : ℝ) + (2 / ((t : ℝ) + 1)) * (R.length : ℝ) +
          (1 / ((t : ℝ) + 1)) * (R.length : ℝ) =
          (1 / ((M : ℝ) + 1) + 9 / ((t : ℝ) + 1)) * (R.length : ℝ) by ring])
    have hR_seq_err := abs_wordOccCountSeq_div_sub_of_prefixWord hR_pre_seq hR_pos hR_err_list
    have hw_div_R := (div_le_iff₀ hR_pos_real).mpr hw_le_R
    rw [show ((1 / ((M : ℝ) + 1) + 9 / ((t : ℝ) + 1)) * (R.length : ℝ) + (w.length : ℝ)) /
        (R.length : ℝ) =
      (1 / ((M : ℝ) + 1) + 9 / ((t : ℝ) + 1)) + (w.length : ℝ) / (R.length : ℝ) by
      field_simp [hR_pos_real.ne']] at hR_seq_err
    have hjump' : ((N - R.length : ℕ) : ℝ) / (N : ℝ) ≤ 1 / ((t : ℝ) + 1) := by
      rw [div_le_iff₀ hN_pos_real]
      have h1 : ((N - R.length : ℕ) : ℝ) ≤ (S.L_ν t : ℝ) := by exact_mod_cast hk_diff_R
      have h3 : (P.length : ℝ) / ((t : ℝ) + 1) ≤ (N : ℝ) / ((t : ℝ) + 1) := by gcongr
      linarith [h1, hLν_le, h3, show (N : ℝ) / ((t : ℝ) + 1) = (1 / ((t : ℝ) + 1)) * N by ring]
    have htri := abs_sub_le ((wordOccCountSeq w (buildSeq S α) N : ℝ) / (N : ℝ))
      ((wordOccCountSeq w (buildSeq S α) R.length : ℝ) / (R.length : ℝ))
      (ν.real (X.subshiftCylinder w))
    have hR_seq_err' :
        |(wordOccCountSeq w (buildSeq S α) R.length : ℝ) / (R.length : ℝ) -
          ν.real (X.subshiftCylinder w)| ≤
        1 / ((M : ℝ) + 1) + 10 / ((t : ℝ) + 1) := by
      have h10 : 9 / ((t : ℝ) + 1) + 1 / ((t : ℝ) + 1) = 10 / ((t : ℝ) + 1) := by ring
      linarith [hR_seq_err, hw_div_R]
    have hjump_seq :=
      (abs_wordOccCountSeq_div_add_sub_le w (buildSeq S α) hR_pos hR_le_N).trans hjump'
    have h11 : 11 * (1 / ((t : ℝ) + 1)) = 1 / ((t : ℝ) + 1) + 10 / ((t : ℝ) + 1) := by ring
    rw [Real.dist_eq]
    linarith [htri, hjump_seq, hR_seq_err', hM_bound, ht_err_bound]

private lemma wadgeMap_mem_genericPoints [IsProbabilityMeasure ν] (S : StageSchedule X ν μ)
    {α : ℕ → ℕ → Bool} (hα : α ∈ PaperLib.Descriptive.eventuallyFalseMatrix) :
    wadgeMap S α ∈ X.genericPoints ν := by
  rw [mem_genericPoints_iff_forall_nonempty_admissible]
  intro w _ hw_ne; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨idx, hw_F⟩ := S.hF_exhaust w hw_ne
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (4 / ε)
  have hM_bound : (1 : ℝ) / ((M : ℝ) + 1) < ε / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    have h1 : 4 / ε < (M : ℝ) := hM_gt; rw [div_lt_iff₀ hε] at h1; linarith
  obtain ⟨T_mat, hT_mat⟩ := eventuallyFalseMatrix_mem_iff_forall_le.mp hα M
  obtain ⟨T_err, hT_err⟩ := exists_nat_gt (64 / ε)
  let T₀ : ℕ := max (max (idx + 1) T_mat) (max T_err 2)
  refine ⟨(stagePrefix S α T₀).length, fun N hN ↦ ?_⟩
  obtain ⟨t, ht_ge, ht_leN, hN_lt⟩ := exists_stage_interval S α hN
  have ht_ge_idx1 : idx + 1 ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht_ge
  have ht_ge_T_mat : T_mat ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht_ge
  have ht_ge_T_err : T_err ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht_ge
  have ht_ge_two : 2 ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht_ge
  have ht_err_bound : (1 : ℝ) / ((t : ℝ) + 1) < ε / 64 := by
    have h1 : 64 / ε < (t : ℝ) := hT_err.trans_le (Nat.cast_le.mpr ht_ge_T_err)
    rw [div_lt_iff₀ hε] at h1; rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    linarith
  exact wadgeMap_dist_lt_of_mem_stage S α ht_ge_two (hw_F (t - 1) (by omega))
    hM_bound ht_err_bound (hT_mat t ht_ge_T_mat) ht_leN hN_lt

private lemma stageMid_seq_mix_err [IsProbabilityMeasure ν] (S : StageSchedule X ν μ)
    (α : ℕ → ℕ → Bool) {t : ℕ} (ht2 : 2 ≤ t) :
    let P := stagePrefix S α t; let Us := stageUBlocks S α t P; let Q := stageMid S α t
    |(wordOccCountSeq S.w₀ (buildSeq S α) Q.length : ℝ) / (Q.length : ℝ) -
      (ν.real (X.subshiftCylinder S.w₀) + ((Us.flatten.length : ℝ) / (Q.length : ℝ)) *
        (μ.real (X.subshiftCylinder S.w₀) - ν.real (X.subshiftCylinder S.w₀)))| ≤
      8 / ((t : ℝ) + 1) := by
  intro P Us Q
  have hQ_eq : Q = P ++ Us.flatten := rfl
  have hQ_len : Q.length = P.length + Us.flatten.length := List.length_append
  have hP_pos_t : 1 ≤ P.length := (Nat.succ_pos t).trans_le (stagePrefix_pos S α t)
  have hQ_pos : 1 ≤ Q.length := by omega
  have hQ_pos_real : (0 : ℝ) < (Q.length : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hU := stageUBlocks_spec S α t (stagePrefix_inv S α t).1
  have hQ_comb : |(wordOccCountList S.w₀ Q : ℝ) -
      (ν.real (X.subshiftCylinder S.w₀) * (P.length : ℝ) +
        μ.real (X.subshiftCylinder S.w₀) * (Us.flatten.length : ℝ))| ≤
      (4 / ((t : ℝ) + 1)) * (P.length : ℝ) +
        (2 / ((t : ℝ) + 1)) * (Us.flatten.length : ℝ) + (S.w₀.length : ℝ) :=
    hQ_eq ▸ abs_wordOccCountList_append_sub_mul_le S.w₀ P Us.flatten
      (stagePrefix_list_err_of_ge_two S α ht2 (S.hw₀_F (t - 1)))
      ((stageBlocks_flatten_err S t (S.hw₀_F t) Us (fun b hb ↦ (hU.2.1 b hb).1)
        (fun b hb ↦ (hU.2.1 b hb).2.2 S.w₀ (S.hw₀_F t))).trans
        (mul_le_mul_of_nonneg_right (by gcongr; linarith) (Nat.cast_nonneg _)))
  have hQ_pre : prefixWord (buildSeq S α) Q.length = Q :=
    prefixWord_eq_of_isPrefix (prefixWord_buildSeq S α (t + 1))
      (by change Q <+: Q ++ (stageVBlocks S α t P).flatten; exact List.prefix_append _ _)
  have hw_le_Q : (S.w₀.length : ℝ) ≤ (1 / ((t : ℝ) + 1)) * (Q.length : ℝ) := by
    rw [show (1 / ((t : ℝ) + 1)) * (Q.length : ℝ) = (Q.length : ℝ) / ((t : ℝ) + 1) by ring,
      le_div_iff₀' (by positivity)]
    exact (hw_mul_stagePrefix S α t (S.hw₀_F t)).trans
      (Nat.cast_le.mpr (hQ_len ▸ Nat.le_add_right P.length Us.flatten.length))
  have hQ_len_r : (Q.length : ℝ) = (P.length : ℝ) + (Us.flatten.length : ℝ) := by
    exact_mod_cast hQ_len
  have hQ_list_mix : |(wordOccCountList S.w₀ Q : ℝ) -
      (ν.real (X.subshiftCylinder S.w₀) + ((Us.flatten.length : ℝ) / (Q.length : ℝ)) *
        (μ.real (X.subshiftCylinder S.w₀) - ν.real (X.subshiftCylinder S.w₀))) *
        (Q.length : ℝ)| ≤ (7 / ((t : ℝ) + 1)) * (Q.length : ℝ) := by
    rw [show (ν.real (X.subshiftCylinder S.w₀) + ((Us.flatten.length : ℝ) / (Q.length : ℝ)) *
        (μ.real (X.subshiftCylinder S.w₀) - ν.real (X.subshiftCylinder S.w₀))) * (Q.length : ℝ) =
      ν.real (X.subshiftCylinder S.w₀) * (P.length : ℝ) +
        μ.real (X.subshiftCylinder S.w₀) * (Us.flatten.length : ℝ) by
      field_simp [hQ_pos_real.ne']; rw [hQ_len_r]; ring]
    have hP4 := mul_le_mul_of_nonneg_left
      (by linarith [show (0 : ℝ) ≤ (Us.flatten.length : ℝ) by positivity] :
        (P.length : ℝ) ≤ (Q.length : ℝ)) (by positivity : (0 : ℝ) ≤ 4 / (t + 1))
    have hU2 := mul_le_mul_of_nonneg_left
      (by linarith [show (0 : ℝ) ≤ (P.length : ℝ) by positivity] :
        (Us.flatten.length : ℝ) ≤ (Q.length : ℝ)) (by positivity : (0 : ℝ) ≤ 2 / (t + 1))
    exact hQ_comb.trans (by linarith [show (4 / ((t : ℝ) + 1)) * (Q.length : ℝ) +
      (2 / ((t : ℝ) + 1)) * (Q.length : ℝ) + (1 / ((t : ℝ) + 1)) * (Q.length : ℝ) =
      (7 / ((t : ℝ) + 1)) * (Q.length : ℝ) by ring])
  refine (abs_wordOccCountSeq_div_sub_of_prefixWord hQ_pre hQ_pos hQ_list_mix).trans ?_
  rw [div_le_iff₀ hQ_pos_real]
  linarith [show 8 / ((t : ℝ) + 1) * (Q.length : ℝ) =
    (7 / ((t : ℝ) + 1)) * (Q.length : ℝ) + (1 / ((t : ℝ) + 1)) * (Q.length : ℝ) by ring]

private lemma wadgeMap_notMem_quasiRegularSet [IsProbabilityMeasure ν] (S : StageSchedule X ν μ)
    {α : ℕ → ℕ → Bool} (hα_not : α ∉ PaperLib.Descriptive.eventuallyFalseMatrix) :
    wadgeMap S α ∉ X.quasiRegularSet := by
  intro hQ_mem
  rw [PaperLib.Descriptive.mem_eventuallyFalseMatrix_iff] at hα_not; push Not at hα_not
  rcases hα_not with ⟨m₀, hm₀⟩
  obtain ⟨r, hr⟩ := hQ_mem S.w₀ S.hw₀_adm
  let δ : ℝ := |μ.real (X.subshiftCylinder S.w₀) - ν.real (X.subshiftCylinder S.w₀)|
  have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr S.hw₀_diff.symm)
  let η : ℝ := δ / (4 * ((m₀ : ℝ) + 2))
  have hη_pos : 0 < η := by positivity
  rw [Metric.tendsto_atTop] at hr; obtain ⟨N₀, hN₀⟩ := hr η hη_pos
  obtain ⟨T_err, hT_err⟩ := exists_nat_gt (128 / η)
  obtain ⟨k, hk_ge, hk_ne⟩ := hm₀ (max N₀ (max T_err 2))
  let t : ℕ := Nat.pair m₀ k
  have ht_ge_max : max N₀ (max T_err 2) ≤ t := hk_ge.trans (Nat.right_le_pair m₀ k)
  have ht_ge_N₀ : N₀ ≤ t := (le_max_left _ _).trans ht_ge_max
  have ht_ge_T : T_err ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht_ge_max
  have ht_ge_two : 2 ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht_ge_max
  have ht_err_bound : (1 : ℝ) / ((t : ℝ) + 1) < η / 128 := by
    have h1 : 128 / η < (t : ℝ) := hT_err.trans_le (Nat.cast_le.mpr ht_ge_T)
    rw [div_lt_iff₀ hη_pos] at h1; rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    linarith
  have hbit : α (Nat.unpair t).1 (Nat.unpair t).2 = true := by
    simp only [t, Nat.unpair_pair]; exact Bool.eq_true_of_not_eq_false hk_ne
  set P := stagePrefix S α t; set Us := stageUBlocks S α t P; set Q := stageMid S α t
  have hP_pos_t : 1 ≤ P.length := (Nat.succ_pos t).trans_le (stagePrefix_pos S α t)
  have hP_ge_N₀ : N₀ ≤ P.length := ht_ge_N₀.trans ((Nat.le_succ t).trans (stagePrefix_pos S α t))
  have hQ_len : Q.length = P.length + Us.flatten.length := List.length_append
  have hQ_pos_real : (0 : ℝ) < (Q.length : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_seq_err := stagePrefix_seq_err_of_ge_two S α ht_ge_two (S.hw₀_F (t - 1))
  have hP_r : |(wordOccCountSeq S.w₀ (buildSeq S α) P.length : ℝ) / (P.length : ℝ) - r| < η := by
    simpa only [Real.dist_eq, wadgeMap] using hN₀ P.length hP_ge_N₀
  have hQ_r : |(wordOccCountSeq S.w₀ (buildSeq S α) Q.length : ℝ) / (Q.length : ℝ) - r| < η := by
    simpa only [Real.dist_eq, wadgeMap] using hN₀ Q.length (by omega)
  have hQP_diff : |(wordOccCountSeq S.w₀ (buildSeq S α) Q.length : ℝ) / (Q.length : ℝ) -
      ν.real (X.subshiftCylinder S.w₀)| < 2 * η + 5 / ((t : ℝ) + 1) := by
    have ht1 := abs_sub_le ((wordOccCountSeq S.w₀ (buildSeq S α) Q.length : ℝ) / (Q.length : ℝ)) r
      (ν.real (X.subshiftCylinder S.w₀))
    have ht2 := abs_sub_le r ((wordOccCountSeq S.w₀ (buildSeq S α) P.length : ℝ) / (P.length : ℝ))
      (ν.real (X.subshiftCylinder S.w₀))
    rw [abs_sub_comm r ((wordOccCountSeq S.w₀ (buildSeq S α) P.length : ℝ) / (P.length : ℝ))] at ht2
    linarith
  have hQ_seq_mix := stageMid_seq_mix_err S α ht_ge_two; dsimp only at hQ_seq_mix
  have hU_ge : P.length ≤ (m₀ + 1) * Us.flatten.length := by
    simpa only [show (Nat.unpair t).1 = m₀ by simp [t, Nat.unpair_pair]] using
      (stageUBlocks_spec S α t (stagePrefix_inv S α t).1).2.2.2.1 hbit
  have hθ_ge : 1 / ((m₀ : ℝ) + 2) ≤ (Us.flatten.length : ℝ) / (Q.length : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hQ_pos_real, one_mul]
    have hUr : (P.length : ℝ) ≤ ((m₀ : ℝ) + 1) * (Us.flatten.length : ℝ) := by exact_mod_cast hU_ge
    have hQr : (Q.length : ℝ) = (P.length : ℝ) + (Us.flatten.length : ℝ) := by exact_mod_cast hQ_len
    linarith
  have hshift_ge : 4 * η ≤ |((Us.flatten.length : ℝ) / (Q.length : ℝ)) *
      (μ.real (X.subshiftCylinder S.w₀) - ν.real (X.subshiftCylinder S.w₀))| := by
    rw [abs_mul, abs_of_nonneg (by positivity),
      show 4 * η = (1 / ((m₀ : ℝ) + 2)) * δ by dsimp [η]; field_simp]
    exact mul_le_mul_of_nonneg_right hθ_ge hδ_pos.le
  have hrev : |((Us.flatten.length : ℝ) / (Q.length : ℝ)) *
      (μ.real (X.subshiftCylinder S.w₀) - ν.real (X.subshiftCylinder S.w₀))| ≤
      |(wordOccCountSeq S.w₀ (buildSeq S α) Q.length : ℝ) / (Q.length : ℝ) -
        ν.real (X.subshiftCylinder S.w₀)| + 8 / ((t : ℝ) + 1) := by
    let A_val := (wordOccCountSeq S.w₀ (buildSeq S α) Q.length : ℝ) / (Q.length : ℝ) -
      ν.real (X.subshiftCylinder S.w₀)
    let B_val := ((Us.flatten.length : ℝ) / (Q.length : ℝ)) *
      (μ.real (X.subshiftCylinder S.w₀) - ν.real (X.subshiftCylinder S.w₀))
    have hdiff : |A_val - B_val| ≤ 8 / ((t : ℝ) + 1) := by
      simpa only [A_val, B_val, sub_add_eq_sub_sub] using hQ_seq_mix
    have htri := abs_sub_le B_val A_val 0
    rw [sub_zero, sub_zero, abs_sub_comm B_val A_val] at htri; linarith
  linarith [hshift_ge, hrev, hQP_diff,
    show 13 * (1 / ((t : ℝ) + 1)) = 5 / ((t : ℝ) + 1) + 8 / ((t : ℝ) + 1) by ring,
    ht_err_bound, hη_pos]

end StageScheduleOps

/-- **Airey--Jackson--Kwietniak--Mance Wadge reduction**: if `X : Subshift A ℕ` over a countable
discrete alphabet satisfies `X.HasRightFeebleSpecification` and admits two distinct shift-invariant
Borel probability measures `ν ≠ μ`, then `PaperLib.Descriptive.eventuallyFalseMatrix` is
continuously Wadge
reducible to every subset `B : Set X` satisfying `X.genericPoints ν ⊆ B ⊆ X.quasiRegularSet`. -/
theorem wadgeReducible_eventuallyFalseMatrix_of_hasRightFeebleSpecification
    {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Countable A]
    (X : Subshift A ℕ) (hspec : X.HasRightFeebleSpecification)
    [MeasurableSpace X] [BorelSpace X] {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hν : MeasurePreserving (X.restrictShift 1) ν ν)
    (hμ : MeasurePreserving (X.restrictShift 1) μ μ) (hνμ : ν ≠ μ)
    {B : Set X} (hG : X.genericPoints ν ⊆ B) (hQ : B ⊆ X.quasiRegularSet) :
    PaperLib.TopologicalSpace.WadgeReducible PaperLib.Descriptive.eventuallyFalseMatrix B := by
  obtain ⟨S⟩ := exists_stageSchedule X hspec hν hμ hνμ
  refine ⟨wadgeMap S, continuous_wadgeMap S, ?_⟩
  ext α; simp only [Set.mem_preimage]
  exact ⟨fun hB ↦ by by_contra hnot; exact wadgeMap_notMem_quasiRegularSet S hnot (hQ hB),
    fun hα ↦ hG (wadgeMap_mem_genericPoints S hα)⟩

/-- **Airey--Jackson--Kwietniak--Mance $\boldsymbol{\Pi}^0_3$-hardness theorem**: if
`X : Subshift A ℕ` over a countable discrete alphabet satisfies `X.HasRightFeebleSpecification` and
admits two distinct shift-invariant Borel probability measures `ν ≠ μ`, then every `B : Set X` with
`X.genericPoints ν ⊆ B ⊆ X.quasiRegularSet` is boldface $\boldsymbol{\Pi}^0_3$-hard in `X`. -/
theorem isBoldfacePi0Hard_three_of_hasRightFeebleSpecification
    {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Countable A]
    (X : Subshift A ℕ) (hspec : X.HasRightFeebleSpecification)
    [MeasurableSpace X] [BorelSpace X] {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hν : MeasurePreserving (X.restrictShift 1) ν ν)
    (hμ : MeasurePreserving (X.restrictShift 1) μ μ) (hνμ : ν ≠ μ)
    {B : Set X} (hG : X.genericPoints ν ⊆ B) (hQ : B ⊆ X.quasiRegularSet) :
    PaperLib.Descriptive.IsBoldfacePi0Hard 3 B :=
  PaperLib.Descriptive.isBoldfacePi0Hard_three_eventuallyFalseMatrix.of_wadgeReducible
    (wadgeReducible_eventuallyFalseMatrix_of_hasRightFeebleSpecification X hspec hν hμ hνμ hG hQ)

/-- **$\boldsymbol{\Pi}^0_3$-completeness of `ν`-generic points**: under right feeble specification
and non-unique shift-invariant probability measures `ν ≠ μ`, `X.genericPoints ν` is boldface
$\boldsymbol{\Pi}^0_3$-complete in `X`. -/
theorem isBoldfacePi0Complete_three_genericPoints
    {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Countable A]
    (X : Subshift A ℕ) (hspec : X.HasRightFeebleSpecification)
    [MeasurableSpace X] [BorelSpace X] {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hν : MeasurePreserving (X.restrictShift 1) ν ν)
    (hμ : MeasurePreserving (X.restrictShift 1) μ μ) (hνμ : ν ≠ μ) :
    PaperLib.Descriptive.IsBoldfacePi0Complete 3 (X.genericPoints ν) :=
  ⟨X.isBoldfacePi0_three_genericPoints ν,
    isBoldfacePi0Hard_three_of_hasRightFeebleSpecification X hspec hν hμ hνμ Subset.rfl
      (X.genericPoints_subset_quasiRegularSet ν)⟩

/-- **$\boldsymbol{\Pi}^0_3$-completeness of the quasi-regular set**: under right feeble
specification and non-unique shift-invariant probability measures `ν ≠ μ`, `X.quasiRegularSet` is
boldface $\boldsymbol{\Pi}^0_3$-complete in `X`. -/
theorem isBoldfacePi0Complete_three_quasiRegularSet
    {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Countable A]
    (X : Subshift A ℕ) (hspec : X.HasRightFeebleSpecification)
    [MeasurableSpace X] [BorelSpace X] {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hν : MeasurePreserving (X.restrictShift 1) ν ν)
    (hμ : MeasurePreserving (X.restrictShift 1) μ μ) (hνμ : ν ≠ μ) :
    PaperLib.Descriptive.IsBoldfacePi0Complete 3 X.quasiRegularSet :=
  ⟨X.isBoldfacePi0_three_quasiRegularSet,
    isBoldfacePi0Hard_three_of_hasRightFeebleSpecification X hspec hν hμ hνμ
      (X.genericPoints_subset_quasiRegularSet ν) Subset.rfl⟩

/-- **Non-vacuity witness on the full binary shift**: `(⊤ : Subshift Bool ℕ).quasiRegularSet` is
boldface $\boldsymbol{\Pi}^0_3$-complete. -/
theorem isBoldfacePi0Complete_three_quasiRegularSet_top_bool :
    PaperLib.Descriptive.IsBoldfacePi0Complete 3 (⊤ : Subshift Bool ℕ).quasiRegularSet := by
  let X : Subshift Bool ℕ := ⊤; let mX : MeasurableSpace X := borel X
  have hB : @BorelSpace X _ mX := ⟨rfl⟩
  let x₀ : X := ⟨Function.const ℕ false, trivial⟩; let x₁ : X := ⟨Function.const ℕ true, trivial⟩
  have hT_meas : @Measurable X X mX mX (X.restrictShift 1) :=
    (X.continuous_restrictShift 1).measurable
  have hmp₀ : @MeasurePreserving X X mX mX (X.restrictShift 1) (Measure.dirac x₀)
      (Measure.dirac x₀) := ⟨hT_meas, by rw [Measure.map_dirac' hT_meas]; rfl⟩
  have hmp₁ : @MeasurePreserving X X mX mX (X.restrictShift 1) (Measure.dirac x₁)
      (Measure.dirac x₁) := ⟨hT_meas, by rw [Measure.map_dirac' hT_meas]; rfl⟩
  have hne_pt : x₀ ≠ x₁ := fun h ↦ Bool.false_ne_true (congrArg (fun z : X ↦ z.1 0) h)
  have hne_meas : (@Measure.dirac X mX x₀) ≠ (@Measure.dirac X mX x₁) := fun heq ↦ by
    have hval := congrArg (fun ρ : @Measure X mX ↦ ρ {x₀}) heq
    have hmeas_sing : @MeasurableSet X mX {x₀} := isClosed_singleton.measurableSet
    simp [Measure.dirac_apply' _ hmeas_sing, hne_pt.symm] at hval
  exact @isBoldfacePi0Complete_three_quasiRegularSet Bool _ _ _ X hasRightFeebleSpecification_top
    mX hB (Measure.dirac x₀) (Measure.dirac x₁) inferInstance inferInstance hmp₀ hmp₁ hne_meas

end SymbolicDynamics.FullShift.Subshift
