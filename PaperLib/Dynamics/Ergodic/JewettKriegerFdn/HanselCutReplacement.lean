module

public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerLift

/-!
# Hansel Cut-Set Replacement (`build_cut_cell_stage`)

This module constructs uniform level-`(n + 1)` tower cells covering any measurable two-sided
`e`-invariant cut subset `E_cut ⊆ S.cell c` of a level-`n` `HTowerStage`, without using Birkhoff's
ergodic theorem.

## Mathematical Strategy
1. Partition `E_cut` into finitely many measurable two-sided `e`-invariant pieces `E_P` indexed by
   the subset `P ⊆ Finset.Icc S.hMin S.hMax` of stage-`n` column heights occurring along each orbit
   (via `orbitSaturation`).
2. On each positive-measure piece `E_P`, let `d := P.gcd id ≥ 1`. Pick one stage-`n` column word
   `col r` of length `r` for each `r ∈ P`, lift it to `Fin (n + 2) → Bool` by appending `false`,
   and form a boundary padding block `pad := col r₀ ^ (n + 2)` of length `L_pad ≥ n + 2` divisible
   by `d`.
3. Define boundary-synced Frobenius blocks `G_base := pad ++ pad` (length `2 * L_pad`) and
   `G_r := pad ++ col r ++ pad` (length `2 * L_pad + r`) for `r ∈ P`. Their lengths are divisible
   by `d` and have exact `gcd = d`.
4. Concatenate all blocks twice into `W_base` (capturing every internal and boundary subword of
   length `≤ n + 2`), repeat `W_base` `q_0` times into `W_rep`, and fill arbitrary large multiples
   `R` of `d` via `W_rep ^ Q ++ frobRem R_rem`.
5. Lift via `exists_alpern_lifted_cell_of_induced` on `(E_P, S.base c ∩ E_P, S.ret c)` and paint
   columns via `exists_base_tower_painting`.

## Main Results
- `isConcatOf_trans`, `isConcatOf_map`: closure of `IsConcatOf` under substitution and symbol maps.
- `abs_subwordFreq_rep_append_sub_le`: subword frequency stability under `W^Q ++ rem`.
- `build_cut_cell_stage`: constructs pairwise disjoint `HTowerCell e μ (n + 1)` cells covering
  `E_cut` up to a `μ`-null set with arbitrary minimum height `hMin'`, error bound `err'`, and
  `Fin.init` column concatenation preservation.

## References
- G. Hansel, *Strict uniformity in ergodic theory*, Math. Z. **135** (1974), 221–248.
-/

public section

namespace PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselCutReplacement

open MeasureTheory Set Filter Finset
open scoped ENNReal
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions
  (itineraryWord subwordFreq)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.BlockConcatenation
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerCore
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerLift

/-! ### 1. General `IsConcatOf` and Subword-Frequency Helpers -/

section WordHelpers

/-- Transitivity of `IsConcatOf`: a concatenation of blocks, each itself in `IsConcatOf 𝒲`, is in
`IsConcatOf 𝒲`. -/
theorem isConcatOf_trans {α : Type*} {𝒰 𝒲 : Set (Σ d : ℕ, Fin d → α)}
    (hsub : ∀ p ∈ 𝒰, IsConcatOf 𝒲 p.2) {N : ℕ} {v : Fin N → α} (hv : IsConcatOf 𝒰 v) :
    IsConcatOf 𝒲 v := by
  rcases hv with ⟨ws, hws_mem, hlen, hv_eq⟩
  have hlist : ∀ (l : List (Σ d : ℕ, Fin d → α)),
      (∀ p ∈ l, p ∈ 𝒰) → IsConcatOf 𝒲 (concatWords l) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨[], (fun _ h => by cases h), rfl, fun i =>
        absurd (lt_of_lt_of_eq i.2 BlockConcatenation.totalLen_nil) (Nat.not_lt_zero _)⟩
    | cons p rest ih =>
      rcases p with ⟨pd, pu⟩
      intro hmem
      have h1 : IsConcatOf 𝒲 pu := hsub ⟨pd, pu⟩ (hmem ⟨pd, pu⟩ (List.mem_cons_self ..))
      have h2 : IsConcatOf 𝒲 (concatWords rest) :=
        ih fun q hq => hmem q (List.mem_cons_of_mem _ hq)
      have happ := h1.append h2
      rcases happ with ⟨ws', hws'_mem, hlen', hEq'⟩
      refine ⟨ws', hws'_mem, by rw [hlen', BlockConcatenation.totalLen_cons], fun i => ?_⟩
      have hcons : totalLen (⟨pd, pu⟩ :: rest) = pd + totalLen rest :=
        BlockConcatenation.totalLen_cons ⟨pd, pu⟩ rest
      have hi_lt : i.1 < pd + totalLen rest := by have := i.2; omega
      rw [← hEq' ⟨i.1, hi_lt⟩]
      by_cases hlt : i.1 < pd
      · rw [BlockConcatenation.concatWords_cons_lt pu rest i hlt]
        simp [hlt]
      · rw [BlockConcatenation.concatWords_cons_ge pu rest i (not_lt.mp hlt)]
        simp [hlt]
  rcases hlist ws hws_mem with ⟨ws', hws'_mem, hlen', hEq'⟩
  refine ⟨ws', hws'_mem, hlen'.trans hlen, fun i => ?_⟩
  rw [hv_eq i, hEq' ⟨i.1, hlen.symm ▸ i.2⟩]

/-- Functoriality of `IsConcatOf` under pointwise alphabet maps `f : α → β`. -/
theorem isConcatOf_map {α β : Type*} (f : α → β) {𝒰 : Set (Σ d : ℕ, Fin d → α)}
    {N : ℕ} {v : Fin N → α} (hv : IsConcatOf 𝒰 v) :
    IsConcatOf ((fun p : Σ d : ℕ, Fin d → α =>
      (⟨p.1, fun t => f (p.2 t)⟩ : Σ d : ℕ, Fin d → β)) '' 𝒰) (fun t => f (v t)) := by
  rcases hv with ⟨ws, hws_mem, hlen, hv_eq⟩
  let mapP : (Σ d : ℕ, Fin d → α) → (Σ d : ℕ, Fin d → β) :=
    fun p => ⟨p.1, fun t => f (p.2 t)⟩
  let ws' : List (Σ d : ℕ, Fin d → β) := ws.map mapP
  have hlen_map : ∀ l : List (Σ d : ℕ, Fin d → α), totalLen (l.map mapP) = totalLen l := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, BlockConcatenation.totalLen_cons, mapP, ih]
  have hcat_map : ∀ (l : List (Σ d : ℕ, Fin d → α)) (i : Fin (totalLen l)),
      f (concatWords l i) = concatWords (l.map mapP) ⟨i.1, by rw [hlen_map]; exact i.2⟩ := by
    intro l
    induction l with
    | nil =>
      intro i
      exact absurd (lt_of_lt_of_eq i.2 BlockConcatenation.totalLen_nil) (Nat.not_lt_zero _)
    | cons p rest ih =>
      rcases p with ⟨pd, pu⟩
      intro i
      have hcons : totalLen (⟨pd, pu⟩ :: rest) = pd + totalLen rest :=
        BlockConcatenation.totalLen_cons ⟨pd, pu⟩ rest
      have hcons_m : totalLen (⟨pd, fun t => f (pu t)⟩ :: rest.map mapP) =
          pd + totalLen (rest.map mapP) :=
        BlockConcatenation.totalLen_cons ⟨pd, fun t => f (pu t)⟩ (rest.map mapP)
      have hlen_r := hlen_map rest
      by_cases hlt : i.1 < pd
      · rw [BlockConcatenation.concatWords_cons_lt pu rest i hlt]
        exact (BlockConcatenation.concatWords_cons_lt (fun t => f (pu t)) (rest.map mapP)
          ⟨i.1, by have := i.2; omega⟩ hlt).symm
      · rw [BlockConcatenation.concatWords_cons_ge pu rest i (not_lt.mp hlt)]
        rw [show concatWords ((⟨pd, pu⟩ :: rest).map mapP) ⟨i.1, by rw [hlen_map]; exact i.2⟩ =
            concatWords (rest.map mapP) ⟨i.1 - pd, by have := i.2; omega⟩ from
          BlockConcatenation.concatWords_cons_ge (fun t => f (pu t)) (rest.map mapP)
            ⟨i.1, by have := i.2; omega⟩ (not_lt.mp hlt)]
        exact ih ⟨i.1 - pd, by have := i.2; omega⟩
  refine ⟨ws', ?_, (hlen_map ws).trans hlen, fun i => ?_⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    exact ⟨p, hws_mem p hp, rfl⟩
  · change f (v i) = _
    rw [hv_eq i]
    exact hcat_map ws ⟨i.1, hlen.symm ▸ i.2⟩

/-- Subword frequency estimate for `Q` consecutive copies of `W` followed by a remainder of length
`R_rem`: `|subwordFreq v w - subwordFreq W w| ≤ L / L_W + R_rem / R`. -/
theorem abs_subwordFreq_rep_append_sub_le {α : Type*} [DecidableEq α]
    {L_W R_rem Q R : ℕ} (hLW : 0 < L_W) (hQ : 0 < Q) (hR : R = Q * L_W + R_rem)
    (W : Fin L_W → α) (v : Fin R → α)
    (hv_rep : ∀ (q : ℕ) (hq : q < Q) (t : Fin L_W),
      v ⟨q * L_W + t.1, by
        have h1 : (q + 1) * L_W ≤ Q * L_W := Nat.mul_le_mul_right L_W hq
        nlinarith [t.2]⟩ = W t)
    {L : ℕ} (w : Fin L → α) :
    |subwordFreq v w - subwordFreq W w| ≤ (L : ℝ) / (L_W : ℝ) + (R_rem : ℝ) / (R : ℝ) := by
  have hR_pos : 0 < R := by nlinarith
  have hLW_pos : (0 : ℝ) < (L_W : ℝ) := Nat.cast_pos.mpr hLW
  have hR_posR : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos
  let occW : Finset (Fin L_W) := Finset.univ.filter fun t =>
    ∃ _ : t.1 + L ≤ L_W, ∀ j : Fin L, W ⟨t.1 + j.1, by omega⟩ = w j
  let occV : Finset (Fin R) := Finset.univ.filter fun i =>
    ∃ _ : i.1 + L ≤ R, ∀ j : Fin L, v ⟨i.1 + j.1, by omega⟩ = w j
  have hcardW_le : occW.card ≤ L_W :=
    (Finset.card_filter_le _ _).trans (by simp)
  -- Lower bound: `Q * occW.card ≤ occV.card`
  have hlow : Q * occW.card ≤ occV.card := by
    have hcard_prod : (Finset.range Q ×ˢ occW).card = Q * occW.card := by
      rw [Finset.card_product, Finset.card_range]
    rw [← hcard_prod]
    refine Finset.card_le_card_of_injOn
      (fun p : ℕ × Fin L_W => if h : p.1 < Q then
        ⟨p.1 * L_W + p.2.1, by
          have h1 : (p.1 + 1) * L_W ≤ Q * L_W := Nat.mul_le_mul_right L_W h
          nlinarith [p.2.2]⟩
        else ⟨0, hR_pos⟩) ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have hq : p.1 < Q := Finset.mem_range.mp hp1
      dsimp only
      simp only [hq, ↓reduceDIte]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.mp hp2).2 with ⟨hW1, hW2⟩
      have hq1 : (p.1 + 1) * L_W ≤ Q * L_W := Nat.mul_le_mul_right L_W hq
      refine ⟨by nlinarith, fun j => ?_⟩
      have htj : p.2.1 + j.1 < L_W := by omega
      have hv_eq := hv_rep p.1 hq ⟨p.2.1 + j.1, htj⟩
      rw [← hW2 j, ← hv_eq]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · intro p₁ hp₁ p₂ hp₂ heq
      have hq₁ : p₁.1 < Q := Finset.mem_range.mp (Finset.mem_product.mp hp₁).1
      have hq₂ : p₂.1 < Q := Finset.mem_range.mp (Finset.mem_product.mp hp₂).1
      simp only [hq₁, hq₂, ↓reduceDIte] at heq
      have hval : p₁.1 * L_W + p₁.2.1 = p₂.1 * L_W + p₂.2.1 := congrArg Fin.val heq
      have h1 : p₁.1 = p₂.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith [p₁.2.2, p₂.2.2]
      have h2 : p₁.2 = p₂.2 := Fin.ext (by nlinarith)
      exact Prod.ext h1 h2
  -- Upper bound: `occV.card ≤ Q * occW.card + Q * L + R_rem`
  have hhigh : occV.card ≤ Q * occW.card + Q * L + R_rem := by
    let A : Finset (Fin R) := occV.filter fun i => i.1 < Q * L_W ∧ i.1 % L_W + L ≤ L_W
    let B : Finset (Fin R) := occV.filter fun i => i.1 < Q * L_W ∧ L_W < i.1 % L_W + L
    let C : Finset (Fin R) := occV.filter fun i => Q * L_W ≤ i.1
    have hcov : occV ⊆ (A ∪ B) ∪ C := by
      intro i hi
      by_cases h1 : i.1 < Q * L_W
      · by_cases h2 : i.1 % L_W + L ≤ L_W
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hi, h1, h2⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hi, h1, not_le.mp h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, not_lt.mp h1⟩)
    have hA : A.card ≤ Q * occW.card := by
      have hcard_prod : (Finset.range Q ×ˢ occW).card = Q * occW.card := by
        rw [Finset.card_product, Finset.card_range]
      rw [← hcard_prod]
      refine Finset.card_le_card_of_injOn
        (fun i : Fin R => (i.1 / L_W, ⟨i.1 % L_W, Nat.mod_lt _ hLW⟩)) ?_ ?_
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiV, hiQ, himod⟩
        have hq : i.1 / L_W < Q := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq, ?_⟩
        simp only [occW, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨himod, fun j => ?_⟩
        rcases (Finset.mem_filter.mp hiV).2 with ⟨_, hV2⟩
        have hdiv : (i.1 / L_W) * L_W + i.1 % L_W = i.1 := by
          rw [mul_comm]; exact Nat.div_add_mod i.1 L_W
        have hv_eq := hv_rep (i.1 / L_W) hq ⟨i.1 % L_W + j.1, by omega⟩
        rw [← hv_eq, ← hV2 j]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · intro i₁ _ i₂ _ heq
        have hq : i₁.1 / L_W = i₂.1 / L_W := congrArg Prod.fst heq
        have hr : i₁.1 % L_W = i₂.1 % L_W := congrArg (fun p => p.2.1) heq
        have h1 := Nat.div_add_mod i₁.1 L_W
        have h2 := Nat.div_add_mod i₂.1 L_W
        exact Fin.ext (by rw [← h1, ← h2, hq, hr])
    have hB : B.card ≤ Q * L := by
      have hcard_prod : (Finset.range Q ×ˢ Finset.range L).card = Q * L := by
        rw [Finset.card_product, Finset.card_range, Finset.card_range]
      rw [← hcard_prod]
      refine Finset.card_le_card_of_injOn
        (fun i : Fin R => (i.1 / L_W, i.1 % L_W + L - (L_W + 1))) ?_ ?_
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨_, hiQ, himod⟩
        have hq : i.1 / L_W < Q := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hm : i.1 % L_W < L_W := Nat.mod_lt _ hLW
        dsimp only
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq, Finset.mem_range.mpr (by omega)⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have hq : i₁.1 / L_W = i₂.1 / L_W := congrArg Prod.fst heq
        have hs : i₁.1 % L_W + L - (L_W + 1) = i₂.1 % L_W + L - (L_W + 1) := congrArg Prod.snd heq
        have hm1 : L_W < i₁.1 % L_W + L := (Finset.mem_filter.mp hi₁).2.2
        have hm2 : L_W < i₂.1 % L_W + L := (Finset.mem_filter.mp hi₂).2.2
        have hr : i₁.1 % L_W = i₂.1 % L_W := by omega
        have h1 := Nat.div_add_mod i₁.1 L_W
        have h2 := Nat.div_add_mod i₂.1 L_W
        exact Fin.ext (by rw [← h1, ← h2, hq, hr])
    have hC : C.card ≤ R_rem := by
      rw [← Finset.card_range R_rem]
      refine Finset.card_le_card_of_injOn (fun i : Fin R => i.1 - Q * L_W) ?_ ?_
      · intro i hi
        have hge : Q * L_W ≤ i.1 := (Finset.mem_filter.mp hi).2
        dsimp only
        exact Finset.mem_range.mpr (by have := i.2; omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : Q * L_W ≤ i₁.1 := (Finset.mem_filter.mp hi₁).2
        have h2 : Q * L_W ≤ i₂.1 := (Finset.mem_filter.mp hi₂).2
        dsimp only at heq
        exact Fin.ext (by omega)
    calc occV.card ≤ ((A ∪ B) ∪ C).card := Finset.card_le_card hcov
      _ ≤ (A ∪ B).card + C.card := Finset.card_union_le _ _
      _ ≤ A.card + B.card + C.card := by linarith [Finset.card_union_le A B]
      _ ≤ Q * occW.card + Q * L + R_rem := by omega
  have hfreq_v : subwordFreq v w = (occV.card : ℝ) / (R : ℝ) := rfl
  have hfreq_W : subwordFreq W w = (occW.card : ℝ) / (L_W : ℝ) := rfl
  rw [hfreq_v, hfreq_W, abs_le]
  have hR_real : (R : ℝ) = (Q : ℝ) * (L_W : ℝ) + (R_rem : ℝ) := by exact_mod_cast hR
  have hQLW_le : (Q : ℝ) * (L_W : ℝ) ≤ (R : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) R_rem]
  have hcW_le : (occW.card : ℝ) ≤ (L_W : ℝ) := by exact_mod_cast hcardW_le
  have hlowR : (Q : ℝ) * (occW.card : ℝ) ≤ (occV.card : ℝ) := by exact_mod_cast hlow
  have hhighR : (occV.card : ℝ) ≤ (Q : ℝ) * (occW.card : ℝ) + (Q : ℝ) * (L : ℝ) + (R_rem : ℝ) := by
    exact_mod_cast hhigh
  constructor
  · have hstep1 : -((R_rem : ℝ) / (R : ℝ)) ≤
        (occV.card : ℝ) / (R : ℝ) - (occW.card : ℝ) / (L_W : ℝ) := by
      have hmul : (occW.card : ℝ) * (R_rem : ℝ) ≤ (L_W : ℝ) * (R_rem : ℝ) :=
        mul_le_mul_of_nonneg_right hcW_le (Nat.cast_nonneg _)
      have hnum : -((R_rem : ℝ) * (L_W : ℝ)) ≤
          (occV.card : ℝ) * (L_W : ℝ) - (R : ℝ) * (occW.card : ℝ) := by nlinarith
      rw [div_sub_div _ _ hR_posR.ne' hLW_pos.ne', ← neg_div,
        div_le_div_iff₀ hR_posR (mul_pos hR_posR hLW_pos)]
      nlinarith
    linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) L) hLW_pos.le]
  · have hQ_div : (Q : ℝ) / (R : ℝ) ≤ 1 / (L_W : ℝ) := by
      rw [div_le_div_iff₀ hR_posR hLW_pos]; linarith
    have hterm1 : (Q : ℝ) * (occW.card : ℝ) / (R : ℝ) ≤ (occW.card : ℝ) / (L_W : ℝ) := by
      rw [div_le_div_iff₀ hR_posR hLW_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) occW.card]
    have hterm2 : (Q : ℝ) * (L : ℝ) / (R : ℝ) ≤ (L : ℝ) / (L_W : ℝ) := by
      rw [div_le_div_iff₀ hR_posR hLW_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) L]
    have hdiv_hi : (occV.card : ℝ) / (R : ℝ) ≤
        (Q : ℝ) * (occW.card : ℝ) / (R : ℝ) + (Q : ℝ) * (L : ℝ) / (R : ℝ) +
          (R_rem : ℝ) / (R : ℝ) := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right hhighR hR_posR.le
    linarith

private lemma concatWords_append_left {α : Type*}
    (a b : List (Σ m : ℕ, Fin m → α)) (k : Fin (totalLen a)) :
    concatWords (a ++ b) ⟨k.1, by rw [BlockConcatenation.totalLen_append]; omega⟩ =
      concatWords a k := by
  induction a with
  | nil => exact Fin.elim0 k
  | cons p rest ih =>
    rcases p with ⟨pd, pu⟩
    have hcons : totalLen (⟨pd, pu⟩ :: rest) = pd + totalLen rest :=
      BlockConcatenation.totalLen_cons ⟨pd, pu⟩ rest
    by_cases hlt : k.1 < pd
    · exact (BlockConcatenation.concatWords_cons_lt pu (rest ++ b) _ hlt).trans
        (BlockConcatenation.concatWords_cons_lt pu rest k hlt).symm
    · exact (BlockConcatenation.concatWords_cons_ge pu (rest ++ b) _ (not_lt.mp hlt)).trans
        ((ih ⟨k.1 - pd, by have := k.2; omega⟩).trans
          (BlockConcatenation.concatWords_cons_ge pu rest k (not_lt.mp hlt)).symm)

private lemma concatWords_append_right {α : Type*}
    (a b : List (Σ m : ℕ, Fin m → α)) (k : Fin (totalLen b)) :
    concatWords (a ++ b) ⟨totalLen a + k.1, by rw [BlockConcatenation.totalLen_append]; omega⟩ =
      concatWords b k := by
  induction a with
  | nil =>
    simp only [List.nil_append, BlockConcatenation.totalLen_nil, zero_add]
  | cons p rest ih =>
    rcases p with ⟨pd, pu⟩
    have hcons : totalLen (⟨pd, pu⟩ :: rest) = pd + totalLen rest :=
      BlockConcatenation.totalLen_cons ⟨pd, pu⟩ rest
    dsimp only [List.cons_append]
    rw [BlockConcatenation.concatWords_cons_ge pu (rest ++ b) _ (by dsimp only; omega)]
    convert ih using 2
    exact Fin.ext (by dsimp only; omega)

private lemma one_div_le_subwordFreq_of_periodic_copy {α : Type*} [DecidableEq α]
    {L_base q₀ L : ℕ} (hL_base_pos : 0 < L_base) (hq₀_pos : 0 < q₀)
    (W_base : Fin L_base → α) (W_rep : Fin (q₀ * L_base) → α)
    (hcopy : ∀ (q : ℕ) (hq : q < q₀) (t : Fin L_base),
      W_rep ⟨q * L_base + t.1, by
        have h1 : (q + 1) * L_base ≤ q₀ * L_base := Nat.mul_le_mul_right L_base hq
        have := t.2; nlinarith⟩ = W_base t)
    (w : Fin L → α) (off : ℕ) (hoff : off + L ≤ L_base)
    (hw : ∀ j : Fin L,
      W_base ⟨off + j.1, lt_of_lt_of_le (Nat.add_lt_add_left j.2 off) hoff⟩ = w j) :
    1 / (L_base : ℝ) ≤ subwordFreq W_rep w := by
  have hL_rep_pos : 0 < q₀ * L_base := Nat.mul_pos hq₀_pos hL_base_pos
  have hL_base_posR : (0 : ℝ) < (L_base : ℝ) := Nat.cast_pos.mpr hL_base_pos
  have hL_rep_posR : (0 : ℝ) < ((q₀ * L_base : ℕ) : ℝ) := Nat.cast_pos.mpr hL_rep_pos
  have hsf : subwordFreq W_rep w =
      (((Finset.univ : Finset (Fin (q₀ * L_base))).filter fun i =>
        ∃ _ : i.1 + L ≤ q₀ * L_base, ∀ j : Fin L, W_rep ⟨i.1 + j.1, by omega⟩ = w j).card : ℝ) /
        ((q₀ * L_base : ℕ) : ℝ) := rfl
  rw [hsf]
  by_cases hL0 : L = 0
  · subst hL0
    have hall : (Finset.univ.filter fun i : Fin (q₀ * L_base) =>
        ∃ _ : i.1 + 0 ≤ q₀ * L_base, ∀ j : Fin 0, W_rep ⟨i.1 + j.1, by omega⟩ = w j) =
        Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨by omega, fun j => Fin.elim0 j⟩
    rw [hall, Finset.card_univ, Fintype.card_fin, div_self hL_rep_posR.ne', div_le_one hL_base_posR]
    exact_mod_cast hL_base_pos
  · have hoff_lt : off < L_base := by omega
    let occ : Finset (Fin (q₀ * L_base)) := Finset.univ.filter fun i : Fin (q₀ * L_base) =>
      ∃ h : i.1 + L ≤ q₀ * L_base,
        ∀ j : Fin L, W_rep ⟨i.1 + j.1, lt_of_lt_of_le (Nat.add_lt_add_left j.2 i.1) h⟩ = w j
    have hcard_ge : q₀ ≤ occ.card := by
      refine le_trans (Finset.card_range q₀).ge ?_
      refine Finset.card_le_card_of_injOn
        (fun q : ℕ => if h : q < q₀ then
          ⟨q * L_base + off, by
            have h1 : (q + 1) * L_base ≤ q₀ * L_base := Nat.mul_le_mul_right L_base h
            nlinarith⟩
          else ⟨0, hL_rep_pos⟩) ?_ ?_
      · intro q hq
        have hq' : q < q₀ := Finset.mem_range.mp hq
        dsimp only
        simp only [hq', ↓reduceDIte]
        have h1 : (q + 1) * L_base ≤ q₀ * L_base := Nat.mul_le_mul_right L_base hq'
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by nlinarith, fun j => ?_⟩⟩
        have hj : off + j.1 < L_base := by have := j.2; omega
        have hc := hcopy q hq' ⟨off + j.1, hj⟩
        rw [← hw j, ← hc]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · intro q₁ hq₁ q₂ hq₂ heq
        have h1 : q₁ < q₀ := Finset.mem_range.mp hq₁
        have h2 : q₂ < q₀ := Finset.mem_range.mp hq₂
        simp only [h1, h2, ↓reduceDIte] at heq
        have hval : q₁ * L_base + off = q₂ * L_base + off := congrArg Fin.val heq
        exact Nat.eq_of_mul_eq_mul_right hL_base_pos (by omega)
    have hcard_eq : (Finset.univ.filter fun i : Fin (q₀ * L_base) =>
        ∃ h : i.1 + L ≤ q₀ * L_base, ∀ j : Fin L, W_rep ⟨i.1 + j.1, by omega⟩ = w j).card =
        occ.card := by
      congr 1
    rw [hcard_eq, div_le_div_iff₀ hL_base_posR hL_rep_posR]
    have hcardR : (q₀ : ℝ) ≤ (occ.card : ℝ) := by exact_mod_cast hcard_ge
    have hcast : ((q₀ * L_base : ℕ) : ℝ) = (q₀ : ℝ) * (L_base : ℝ) := by push_cast; rfl
    rw [hcast]
    nlinarith

end WordHelpers

/-! ### 2. Single-Piece Cut Replacement (`build_cut_piece`) -/

section CutPiece

private lemma cut_piece_col_of_frob {α : Type*} [DecidableEq α]
    (K d F₀ L_rep Q_min R : ℕ) (err' : ℝ) (herr' : 0 < err')
    (hL_rep_pos : 0 < L_rep) (hd_rep : d ∣ L_rep)
    (hQ_min_pos : 0 < Q_min)
    (hQ_min_gt : 4 * ((F₀ * d + L_rep : ℕ) : ℝ) / (err' * (L_rep : ℝ)) < (Q_min : ℝ))
    (hK_div_rep : (K : ℝ) / (L_rep : ℝ) ≤ err' / 4)
    (hR : F₀ * d + Q_min * L_rep ≤ R) (hRdvd : d ∣ R)
    (U : Set (Σ m : ℕ, Fin m → α))
    (W_rep : Fin L_rep → α) (hW_rep_cat : IsConcatOf U W_rep)
    (hFrob : ∀ R' : ℕ, F₀ * d ≤ R' → d ∣ R' → ∃ v : Fin R' → α, IsConcatOf U v) :
    ∃ v : Fin R → α,
      IsConcatOf U v ∧
      ∀ L ≤ K, ∀ w : Fin L → α, |subwordFreq v w - subwordFreq W_rep w| ≤ err' := by
  let Q : ℕ := (R - F₀ * d) / L_rep
  let R_rem : ℕ := R - Q * L_rep
  have hQ_ge : Q_min ≤ Q := (Nat.le_div_iff_mul_le hL_rep_pos).mpr (by omega)
  have hQ_pos : 0 < Q := lt_of_lt_of_le hQ_min_pos hQ_ge
  have hQL_le : Q * L_rep ≤ R - F₀ * d := Nat.div_mul_le_self (R - F₀ * d) L_rep
  have hR_rem_ge : F₀ * d ≤ R_rem := by omega
  have hR_rem_lt : R_rem < F₀ * d + L_rep := by
    have hmod : (R - F₀ * d) % L_rep < L_rep := Nat.mod_lt _ hL_rep_pos
    have hdm : Q * L_rep + (R - F₀ * d) % L_rep = R - F₀ * d := by
      rw [mul_comm]; exact Nat.div_add_mod (R - F₀ * d) L_rep
    omega
  have hR_eq : R = Q * L_rep + R_rem := by omega
  have hR_rem_dvd : d ∣ R_rem := by
    have hQd : d ∣ Q * L_rep := dvd_mul_of_dvd_right hd_rep Q
    exact (Nat.dvd_add_right hQd).mp (hR_eq ▸ hRdvd)
  obtain ⟨rem, hrem_cat⟩ := hFrob R_rem hR_rem_ge hR_rem_dvd
  let v : Fin R → α := fun i =>
    if h : i.1 < Q * L_rep then W_rep ⟨i.1 % L_rep, Nat.mod_lt _ hL_rep_pos⟩
    else rem ⟨i.1 - Q * L_rep, by omega⟩
  have hv_rep : ∀ (q : ℕ) (hq : q < Q) (t : Fin L_rep),
      v ⟨q * L_rep + t.1, by
        have h1 : (q + 1) * L_rep ≤ Q * L_rep := Nat.mul_le_mul_right L_rep hq
        nlinarith [t.2]⟩ = W_rep t := by
    intro q hq t
    have h1 : (q + 1) * L_rep ≤ Q * L_rep := Nat.mul_le_mul_right L_rep hq
    have hlt : q * L_rep + t.1 < Q * L_rep := by nlinarith [t.2]
    simp only [v, hlt, ↓reduceDIte]
    congr 1
    refine Fin.ext ?_
    dsimp only
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt t.2]
  have hv_cat : IsConcatOf U v := by
    have hQrep : ∀ m : ℕ, IsConcatOf U
        (fun i : Fin (m * L_rep) => W_rep ⟨i.1 % L_rep, Nat.mod_lt _ hL_rep_pos⟩) := by
      intro m
      induction m with
      | zero =>
        exact ⟨[], fun _ h => by simp at h, by rw [BlockConcatenation.totalLen_nil]; ring,
          fun i => absurd i.2 (by simp)⟩
      | succ m ih =>
        have happ := ih.append hW_rep_cat
        rcases happ with ⟨ws, hws_mem, hlen, hEq⟩
        refine ⟨ws, hws_mem, by rw [hlen]; ring, fun i => ?_⟩
        have hi_lt : i.1 < m * L_rep + L_rep := by have := i.2; nlinarith
        rw [← hEq ⟨i.1, hi_lt⟩]
        dsimp only
        split_ifs with hlt
        · rfl
        · congr 1; refine Fin.ext ?_
          dsimp only
          have hsub : i.1 = m * L_rep + (i.1 - m * L_rep) := by omega
          conv_lhs => rw [hsub]
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have happ := (hQrep Q).append hrem_cat
    rcases happ with ⟨ws, hws_mem, hlen, hEq⟩
    refine ⟨ws, hws_mem, hlen.trans hR_eq.symm, fun i => ?_⟩
    exact (hEq ⟨i.1, hR_eq ▸ i.2⟩)
  have hv_unif : ∀ L ≤ K, ∀ w : Fin L → α, |subwordFreq v w - subwordFreq W_rep w| ≤ err' := by
    intro L hL w
    have hstep := abs_subwordFreq_rep_append_sub_le hL_rep_pos hQ_pos hR_eq W_rep v hv_rep w
    have h1 : (L : ℝ) / (L_rep : ℝ) ≤ (K : ℝ) / (L_rep : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hL) (Nat.cast_nonneg _)
    have hL_rep_posR : (0 : ℝ) < (L_rep : ℝ) := Nat.cast_pos.mpr hL_rep_pos
    have hR_posR : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by nlinarith)
    have h2 : (R_rem : ℝ) / (R : ℝ) ≤ err' / 4 := by
      rw [div_lt_iff₀ (mul_pos herr' hL_rep_posR)] at hQ_min_gt
      have hR_ge : (Q_min : ℝ) * (L_rep : ℝ) ≤ (R : ℝ) := by
        have : Q_min * L_rep ≤ R := by nlinarith
        exact_mod_cast this
      have hrem_le : (R_rem : ℝ) ≤ ((F₀ * d + L_rep : ℕ) : ℝ) := by
        exact_mod_cast le_of_lt hR_rem_lt
      rw [div_le_div_iff₀ hR_posR (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    linarith
  exact ⟨v, hv_cat, hv_unif⟩

private lemma cut_piece_word_family
    (n H_max : ℕ) (P : Finset ℕ) (hP_ne : P.Nonempty)
    (hP_pos : ∀ r ∈ P, 1 ≤ r) (hP_le : ∀ r ∈ P, r ≤ H_max)
    (col : (r : P) → Fin r.1 → (Fin (n + 2) → Bool))
    (err' : ℝ) (herr' : 0 < err') (hMin' : ℕ) (hhMin' : 1 ≤ hMin') :
    ∃ (H_min_cut : ℕ) (target : ∀ L : ℕ, (Fin L → (Fin (n + 2) → Bool)) → ℝ) (minF : ℝ)
      (colWord : ∀ R : ℕ, H_min_cut ≤ R → P.gcd id ∣ R → (Fin R → (Fin (n + 2) → Bool))),
      hMin' ≤ H_min_cut ∧ 1 ≤ H_min_cut ∧
      (∀ L w, 0 ≤ target L w ∧ target L w ≤ 1) ∧
      0 < minF ∧
      1 / ((2 * (H_max + 2) * (2 * (n + 2) * H_max + H_max) : ℕ) : ℝ) ≤ minF ∧
      (∀ R (hR : H_min_cut ≤ R) (hd : P.gcd id ∣ R),
        ∀ L ≤ n + 2, ∀ w : Fin L → (Fin (n + 2) → Bool),
          |subwordFreq (colWord R hR hd) w - target L w| ≤ err') ∧
      (∀ R (hR : H_min_cut ≤ R) (hd : P.gcd id ∣ R),
        IsConcatOf (Set.range fun r : P => (⟨r.1, col r⟩ : Σ m : ℕ, Fin m → (Fin (n + 2) → Bool)))
          (colWord R hR hd)) ∧
      (∀ {N : ℕ} (v : Fin N → (Fin (n + 2) → Bool)),
        IsConcatOf
          {p | ∃ (R : ℕ) (hR : H_min_cut ≤ R) (hd : P.gcd id ∣ R), p = ⟨R, colWord R hR hd⟩} v →
        ∀ L ≤ n + 2, ∀ w : Fin L → (Fin (n + 2) → Bool),
          (∃ (off : ℕ) (_ : off + L ≤ N), ∀ j : Fin L, v ⟨off + j.1, by omega⟩ = w j) →
          minF ≤ target L w) := by
  classical
  let α := Fin (n + 2) → Bool
  let K : ℕ := n + 2
  let d : ℕ := P.gcd id
  have hd_pos : 0 < d := by
    rcases hP_ne with ⟨r₀, hr₀⟩
    have hne0 : d ≠ 0 := fun h0 => by
      have hdvd : d ∣ r₀ := Finset.gcd_dvd hr₀
      rw [h0, zero_dvd_iff] at hdvd
      have := hP_pos r₀ hr₀; omega
    omega
  have hd_dvd : ∀ r ∈ P, d ∣ r := fun r hr => Finset.gcd_dvd hr
  let colSet : Set (Σ m : ℕ, Fin m → α) :=
    Set.range fun r : P => (⟨r.1, col r⟩ : Σ m : ℕ, Fin m → α)
  -- Padding block `pad := col r₀ ^ K` of length `L_pad = K * r₀ ≥ K`, divisible by `d`.
  let r₀ : P := ⟨hP_ne.choose, hP_ne.choose_spec⟩
  let padList : List (Σ m : ℕ, Fin m → α) := List.replicate K ⟨r₀.1, col r₀⟩
  let L_pad : ℕ := totalLen padList
  let pad : Fin L_pad → α := concatWords padList
  have hL_pad_eq : L_pad = K * r₀.1 := BlockConcatenation.totalLen_replicate K ⟨r₀.1, col r₀⟩
  have hK_le_pad : K ≤ L_pad := by
    have hr₀_pos : 1 ≤ r₀.1 := hP_pos r₀.1 r₀.2
    rw [hL_pad_eq]; nlinarith
  have hd_pad : d ∣ L_pad := by
    rw [hL_pad_eq]; exact dvd_mul_of_dvd_right (hd_dvd r₀.1 r₀.2) K
  have hpad_cat : IsConcatOf colSet pad :=
    ⟨padList, fun p hp => by
      simp only [padList, List.mem_replicate] at hp
      exact ⟨r₀, hp.2.symm⟩, rfl, fun _ => rfl⟩
  let pref : Fin K → α := fun i => pad ⟨i.1, by omega⟩
  let suff : Fin K → α := fun i => pad ⟨L_pad - K + i.1, by omega⟩
  -- Build the finite family of boundary-synced blocks indexed by `Option P`.
  let blockList : Option P → List (Σ m : ℕ, Fin m → α)
    | none => [⟨L_pad, pad⟩, ⟨L_pad, pad⟩]
    | some r => [⟨L_pad, pad⟩, ⟨r.1, col r⟩, ⟨L_pad, pad⟩]
  let u : Option P → Σ m : ℕ, Fin m → α := fun i =>
    ⟨totalLen (blockList i), concatWords (blockList i)⟩
  have hu_len_none : (u none).1 = L_pad + L_pad := by
    simp only [u, blockList, BlockConcatenation.totalLen_cons, BlockConcatenation.totalLen_nil,
      add_zero]
  have hu_len_some : ∀ r : P, (u (some r)).1 = L_pad + (r.1 + L_pad) := fun r => by
    simp only [u, blockList, BlockConcatenation.totalLen_cons, BlockConcatenation.totalLen_nil,
      add_zero]
  have hu_ge : ∀ i : Option P, 2 * L_pad ≤ (u i).1 := by
    intro i; cases i with
    | none => rw [hu_len_none]; omega
    | some r => rw [hu_len_some r]; omega
  have hu_le : ∀ i : Option P, (u i).1 ≤ 2 * (n + 2) * H_max + H_max := by
    have hr₀_le : r₀.1 ≤ H_max := hP_le r₀.1 r₀.2
    have hpad_le : L_pad ≤ (n + 2) * H_max := by
      rw [hL_pad_eq]; exact Nat.mul_le_mul_left K hr₀_le
    intro i; cases i with
    | none => rw [hu_len_none]; nlinarith
    | some r =>
      have hr_le : r.1 ≤ H_max := hP_le r.1 r.2
      rw [hu_len_some r]; nlinarith
  have hu_dvd : ∀ i : Option P, d ∣ (u i).1 := by
    intro i; cases i with
    | none => rw [hu_len_none]; exact dvd_add hd_pad hd_pad
    | some r => rw [hu_len_some r]; exact dvd_add hd_pad (dvd_add (hd_dvd r.1 r.2) hd_pad)
  have hu_gcd : (Finset.univ : Finset (Option P)).gcd (fun i => (u i).1) = d := by
    apply Nat.dvd_antisymm
    · refine Finset.dvd_gcd fun r hr => ?_
      have hg_none : (Finset.univ : Finset (Option P)).gcd (fun i => (u i).1) ∣ (u none).1 :=
        Finset.gcd_dvd (Finset.mem_univ none)
      have hg_some :
          (Finset.univ : Finset (Option P)).gcd (fun i => (u i).1) ∣ (u (some ⟨r, hr⟩)).1 :=
        Finset.gcd_dvd (Finset.mem_univ (some (⟨r, hr⟩ : P)))
      rw [hu_len_none] at hg_none
      rw [hu_len_some ⟨r, hr⟩] at hg_some
      have heq : L_pad + (r + L_pad) = (L_pad + L_pad) + r := by omega
      rw [heq] at hg_some
      exact (Nat.dvd_add_right hg_none).mp hg_some
    · exact Finset.dvd_gcd fun i _ => hu_dvd i
  have hu_bd : ∀ i : Option P, StartsWith pref (u i).2 ∧ EndsWith suff (u i).2 := by
    intro i
    cases i with
    | none =>
      refine ⟨⟨by rw [hu_len_none]; omega, fun j => ?_⟩,
        ⟨by rw [hu_len_none]; omega, fun j => ?_⟩⟩
      · dsimp only [u, blockList]
        rw [BlockConcatenation.concatWords_cons_lt pad [⟨L_pad, pad⟩] _ (by dsimp only; omega)]
      · dsimp only [u, blockList]
        have hlen : totalLen [⟨L_pad, pad⟩, ⟨L_pad, pad⟩] = L_pad + L_pad := hu_len_none
        rw [BlockConcatenation.concatWords_cons_ge pad [⟨L_pad, pad⟩] _ (by dsimp only; omega),
          BlockConcatenation.concatWords_singleton]
        congr 1; exact Fin.ext (by dsimp only; omega)
    | some r =>
      refine ⟨⟨by rw [hu_len_some r]; omega, fun j => ?_⟩,
        ⟨by rw [hu_len_some r]; omega, fun j => ?_⟩⟩
      · dsimp only [u, blockList]
        rw [BlockConcatenation.concatWords_cons_lt pad [⟨r.1, col r⟩, ⟨L_pad, pad⟩] _
          (by dsimp only; omega)]
      · dsimp only [u, blockList]
        have hlen : totalLen [⟨L_pad, pad⟩, ⟨r.1, col r⟩, ⟨L_pad, pad⟩] = L_pad + (r.1 + L_pad) :=
          hu_len_some r
        rw [BlockConcatenation.concatWords_cons_ge pad [⟨r.1, col r⟩, ⟨L_pad, pad⟩] _
          (by dsimp only; omega),
          BlockConcatenation.concatWords_cons_ge (col r) [⟨L_pad, pad⟩] _
            (by dsimp only; omega),
          BlockConcatenation.concatWords_singleton]
        congr 1; exact Fin.ext (by dsimp only; omega)
  have hu_cat : ∀ i : Option P, IsConcatOf colSet (u i).2 := by
    intro i
    refine isConcatOf_trans (fun q hq => ?_)
      (show IsConcatOf {q | q ∈ blockList i} (u i).2 from
        ⟨blockList i, fun _ hp => hp, rfl, fun _ => rfl⟩)
    cases i with
    | none =>
      simp only [blockList, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact hpad_cat
    | some r =>
      simp only [blockList, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact hpad_cat
      · exact IsConcatOf.single ⟨r, rfl⟩
      · exact hpad_cat
  -- Concatenate all `u i` twice into `W_base`.
  let allU : List (Σ m : ℕ, Fin m → α) := (Finset.univ : Finset (Option P)).toList.map u
  let baseBlocks : List (Σ m : ℕ, Fin m → α) := allU ++ allU
  let L_base : ℕ := totalLen baseBlocks
  let W_base : Fin L_base → α := concatWords baseBlocks
  have hallU_ne : allU ≠ [] := by
    intro hnil
    have hmem : u none ∈ allU := List.mem_map.mpr ⟨none, Finset.mem_toList.mpr (Finset.mem_univ _),
      rfl⟩
    rw [hnil] at hmem; cases hmem
  have hallU_len_pos : 0 < totalLen allU := by
    cases h : allU with
    | nil => exact absurd h hallU_ne
    | cons p rest =>
      have hp : p ∈ allU := h ▸ List.mem_cons_self ..
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      rw [BlockConcatenation.totalLen_cons]
      have := hu_ge i; omega
  have hL_base_eq : L_base = totalLen allU + totalLen allU :=
    BlockConcatenation.totalLen_append allU allU
  have hL_base_pos : 0 < L_base := by omega
  have hL_base_le : L_base ≤ 2 * (H_max + 2) * (2 * (n + 2) * H_max + H_max) := by
    have hP_card : P.card ≤ H_max + 1 := by
      calc P.card ≤ (Finset.range (H_max + 1)).card := Finset.card_le_card fun r hr =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (hP_le r hr))
        _ = H_max + 1 := Finset.card_range _
    have hallU_len_list : allU.length ≤ H_max + 2 := by
      dsimp only [allU]
      rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_option,
        Fintype.card_coe]
      omega
    have htot_le : ∀ (l : List (Σ m : ℕ, Fin m → α)) (B : ℕ),
        (∀ p ∈ l, p.1 ≤ B) → totalLen l ≤ l.length * B := by
      intro l B
      induction l with
      | nil => intro _; rw [BlockConcatenation.totalLen_nil]; exact Nat.zero_le _
      | cons p rest ih =>
        intro h
        rw [BlockConcatenation.totalLen_cons, List.length_cons, Nat.succ_mul]
        have h1 := h p (List.mem_cons_self ..)
        have h2 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
        omega
    have hallU_tot : totalLen allU ≤ allU.length * (2 * (n + 2) * H_max + H_max) :=
      htot_le allU _ fun p hp => by
        rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact hu_le i
    have h1 : totalLen allU ≤ (H_max + 2) * (2 * (n + 2) * H_max + H_max) :=
      hallU_tot.trans (Nat.mul_le_mul_right _ hallU_len_list)
    rw [hL_base_eq]; nlinarith
  have hd_allU : d ∣ totalLen allU := by
    have hgen : ∀ l : List (Σ m : ℕ, Fin m → α), (∀ p ∈ l, d ∣ p.1) → d ∣ totalLen l := by
      intro l; induction l with
      | nil => intro _; exact dvd_zero d
      | cons p rest ih =>
        intro h; rw [BlockConcatenation.totalLen_cons]
        exact dvd_add (h p (List.mem_cons_self ..)) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine hgen allU fun p hp => ?_
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact hu_dvd i
  have hd_base : d ∣ L_base := by rw [hL_base_eq]; exact dvd_add hd_allU hd_allU
  have hW_base_mem : ∀ p ∈ baseBlocks, p ∈ u '' (Set.univ : Set (Option P)) := by
    intro p hp
    rcases List.mem_append.mp hp with h | h <;>
    · rcases List.mem_map.mp h with ⟨i, _, rfl⟩
      exact ⟨i, Set.mem_univ i, rfl⟩
  have hW_base_has_u : ∀ i : Option P, ∃ (off : ℕ) (_ : off + (u i).1 ≤ L_base),
      ∀ t : Fin (u i).1, W_base ⟨off + t.1, by omega⟩ = (u i).2 t := by
    intro i
    have hmem : u i ∈ baseBlocks := List.mem_append_left allU
      (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
    obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hmem
    refine ⟨totalLen l₁, ?_, fun t => ?_⟩
    · have : L_base = totalLen l₁ + ((u i).1 + totalLen l₂) := by
        dsimp only [L_base]; rw [hsplit, BlockConcatenation.totalLen_append,
          BlockConcatenation.totalLen_cons]
      omega
    · have h1 := concatWords_append_right l₁ (u i :: l₂)
        ⟨t.1, by rw [BlockConcatenation.totalLen_cons]; omega⟩
      have h2 := BlockConcatenation.concatWords_cons_lt (u i).2 l₂
        ⟨t.1, by rw [BlockConcatenation.totalLen_cons]; dsimp only; omega⟩ t.2
      have hcongr : ∀ {la lb : List (Σ m : ℕ, Fin m → α)} (heq : la = lb)
          (j₁ : Fin (totalLen la)) (j₂ : Fin (totalLen lb)), j₁.1 = j₂.1 →
          concatWords la j₁ = concatWords lb j₂ := by
        rintro l _ rfl j₁ j₂ hj; congr 1; exact Fin.ext hj
      dsimp only [W_base]
      exact (hcongr hsplit _ _ rfl).trans (h1.trans h2)
  have hW_base_has_seam : ∃ (off : ℕ) (_ : off + 2 * K ≤ L_base),
      ∀ t : Fin (2 * K), W_base ⟨off + t.1, by omega⟩ = concatPair suff pref t := by
    have hallU_bd : StartsWith pref (concatWords allU) ∧ EndsWith suff (concatWords allU) := by
      have hgen : ∀ (l : List (Σ m : ℕ, Fin m → α)), l ≠ [] →
          (∀ p ∈ l, StartsWith pref p.2 ∧ EndsWith suff p.2) →
          StartsWith pref (concatWords l) ∧ EndsWith suff (concatWords l) := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons p rest ih =>
          intro _ hmem
          rcases p with ⟨pd, pu⟩
          have hp := hmem ⟨pd, pu⟩ (List.mem_cons_self ..)
          cases rest with
          | nil =>
            rcases hp with ⟨⟨h1, hpref⟩, ⟨h2, hsuff⟩⟩
            dsimp only at h1 h2
            have htl : totalLen [⟨pd, pu⟩] = pd := by
              rw [BlockConcatenation.totalLen_cons, BlockConcatenation.totalLen_nil, add_zero]
            refine ⟨⟨by omega, fun j => ?_⟩, ⟨by omega, fun j => ?_⟩⟩
            · rw [BlockConcatenation.concatWords_singleton]; exact hpref j
            · rw [BlockConcatenation.concatWords_singleton]
              convert hsuff j using 2; exact Fin.ext (by dsimp only; omega)
          | cons q rest' =>
            have htail := ih (List.cons_ne_nil q rest')
              (fun r hr => hmem r (List.mem_cons_of_mem _ hr))
            rcases hp.1 with ⟨hpK, hp_pref⟩
            rcases htail.2 with ⟨htK, ht_suff⟩
            dsimp only at hpK
            have htl : totalLen (⟨pd, pu⟩ :: q :: rest') = pd + totalLen (q :: rest') :=
              BlockConcatenation.totalLen_cons _ _
            refine ⟨⟨by omega, fun j => ?_⟩, ⟨by omega, fun j => ?_⟩⟩
            · rw [BlockConcatenation.concatWords_cons_lt pu (q :: rest') _ (by dsimp only; omega)]
              exact hp_pref j
            · rw [BlockConcatenation.concatWords_cons_ge pu (q :: rest') _ (by dsimp only; omega)]
              convert ht_suff j using 2; exact Fin.ext (by dsimp only; omega)
      refine hgen allU hallU_ne fun p hp => ?_
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      exact hu_bd i
    rcases hallU_bd.1 with ⟨hK_allU, hpref_allU⟩
    rcases hallU_bd.2 with ⟨_, hsuff_allU⟩
    refine ⟨totalLen allU - K, by omega, fun t => ?_⟩
    dsimp only [W_base, baseBlocks]
    have hlen2 : totalLen (allU ++ allU) = totalLen allU + totalLen allU :=
      BlockConcatenation.totalLen_append allU allU
    by_cases ht : t.1 < K
    · rw [concatPair_lt _ _ _ ht]
      have h1 := concatWords_append_left allU allU ⟨totalLen allU - K + t.1, by omega⟩
      exact h1.trans (hsuff_allU ⟨t.1, ht⟩)
    · rw [concatPair_ge _ _ _ (not_lt.mp ht)]
      have h1 := concatWords_append_right allU allU ⟨t.1 - K, by omega⟩
      have hidx : totalLen allU - K + t.1 = totalLen allU + (t.1 - K) := by omega
      have h2 : concatWords (allU ++ allU) ⟨totalLen allU - K + t.1, by omega⟩ =
          concatWords (allU ++ allU) ⟨totalLen allU + (t.1 - K), by omega⟩ := by
        congr 1; exact Fin.ext hidx
      exact h2.trans (h1.trans (hpref_allU ⟨t.1 - K, by omega⟩))
  -- Choose `q₀ ≥ 1` so `K / (q₀ * L_base) ≤ err' / 4`, and set `W_rep := W_base ^ q₀`.
  obtain ⟨q₀_raw, hq₀_raw⟩ := exists_nat_gt (4 * (K : ℝ) / (err' * (L_base : ℝ)))
  let q₀ : ℕ := max 1 q₀_raw
  have hq₀_pos : 0 < q₀ := by omega
  let repBlocks : List (Σ m : ℕ, Fin m → α) := (List.replicate q₀ baseBlocks).flatten
  let L_rep : ℕ := q₀ * L_base
  have hL_rep_pos : 0 < L_rep := Nat.mul_pos hq₀_pos hL_base_pos
  have hd_rep : d ∣ L_rep := dvd_mul_of_dvd_right hd_base q₀
  have hflat : ∀ m : ℕ, totalLen (List.replicate m baseBlocks).flatten = m * L_base := fun m => by
    induction m with
    | zero => rw [List.replicate_zero, List.flatten_nil, BlockConcatenation.totalLen_nil, zero_mul]
    | succ m ih =>
      simp only [List.replicate_succ, List.flatten_cons, BlockConcatenation.totalLen_append, ih,
        L_base]
      ring
  have hrep_len : totalLen repBlocks = L_rep := hflat q₀
  let W_rep : Fin L_rep → α := fun t => concatWords repBlocks ⟨t.1, by rw [hrep_len]; exact t.2⟩
  have hW_rep_copy : ∀ (q : ℕ) (hq : q < q₀) (t : Fin L_base),
      W_rep ⟨q * L_base + t.1, by
        dsimp only [L_rep]
        have h1 : (q + 1) * L_base ≤ q₀ * L_base := Nat.mul_le_mul_right L_base hq
        have := t.2; nlinarith⟩ = W_base t := by
    intro q hq t
    have hq_split : q₀ = q + (1 + (q₀ - q - 1)) := by omega
    have hrep_split : repBlocks =
        (List.replicate q baseBlocks).flatten ++
          (baseBlocks ++ (List.replicate (q₀ - q - 1) baseBlocks).flatten) := by
      dsimp only [repBlocks]
      conv_lhs => rw [hq_split, List.replicate_add, List.flatten_append, List.replicate_add,
        List.flatten_append, List.replicate_one, List.flatten_singleton]
    have h1 := concatWords_append_right (List.replicate q baseBlocks).flatten
      (baseBlocks ++ (List.replicate (q₀ - q - 1) baseBlocks).flatten)
      ⟨t.1, by rw [BlockConcatenation.totalLen_append]; have := t.2; omega⟩
    have h2 := concatWords_append_left baseBlocks
      (List.replicate (q₀ - q - 1) baseBlocks).flatten t
    have hcongr : ∀ {l₁ l₂ : List (Σ m : ℕ, Fin m → α)} (heq : l₁ = l₂)
        (i : Fin (totalLen l₁)) (j : Fin (totalLen l₂)), i.1 = j.1 →
        concatWords l₁ i = concatWords l₂ j := by
      rintro l _ rfl i j hij; congr 1; exact Fin.ext hij
    dsimp only [W_rep, W_base]
    exact (hcongr hrep_split _ _ (by dsimp only; rw [hflat q])).trans (h1.trans h2)
  have hK_div_rep : (K : ℝ) / (L_rep : ℝ) ≤ err' / 4 := by
    have hL_base_posR : (0 : ℝ) < (L_base : ℝ) := Nat.cast_pos.mpr hL_base_pos
    have hL_rep_posR : (0 : ℝ) < (L_rep : ℝ) := Nat.cast_pos.mpr hL_rep_pos
    have hq₀_gt : 4 * (K : ℝ) / (err' * (L_base : ℝ)) < (q₀ : ℝ) :=
      lt_of_lt_of_le hq₀_raw (Nat.cast_le.mpr (le_max_right 1 q₀_raw))
    rw [div_lt_iff₀ (mul_pos herr' hL_base_posR)] at hq₀_gt
    rw [div_le_div_iff₀ hL_rep_posR (by norm_num : (0 : ℝ) < 4)]
    have hcast : (L_rep : ℝ) = (q₀ : ℝ) * (L_base : ℝ) := by exact_mod_cast rfl
    nlinarith
  obtain ⟨F₀, hF₀_pos, hFrob⟩ := exists_frobenius_word_of_gcd_good_blocks
    (Finset.univ : Finset (Option P)) u d K (2 * L_pad) (fun _ _ => 0) 1
    hd_pos (by omega) zero_le_one (fun _ _ _ => ⟨le_rfl, zero_le_one⟩)
    (fun i _ => hu_ge i) (fun i _ => hu_dvd i) hu_gcd
    (fun i _ L _ w => by
      have hsub_nn : 0 ≤ subwordFreq (u i).2 w := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hsub_le1 : subwordFreq (u i).2 w ≤ 1 := by
        have hsf : subwordFreq (u i).2 w =
            (((Finset.univ : Finset (Fin (u i).1)).filter fun k =>
              ∃ h : k.1 + L ≤ (u i).1, ∀ j : Fin L,
                (u i).2 ⟨k.1 + j.1, by omega⟩ = w j).card : ℝ) / ((u i).1 : ℝ) := rfl
        rw [hsf]
        have hpos : (0 : ℝ) < ((u i).1 : ℝ) := Nat.cast_pos.mpr (by have := hu_ge i; omega)
        rw [div_le_one hpos]
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      rw [sub_zero, abs_of_nonneg hsub_nn]; exact hsub_le1)
  obtain ⟨Q_raw, hQ_raw⟩ :=
    exists_nat_gt (4 * ((F₀ * d + L_rep : ℕ) : ℝ) / (err' * (L_rep : ℝ)))
  let Q_min : ℕ := max 1 Q_raw
  have hQ_min_pos : 0 < Q_min := by omega
  have hQ_min_gt : 4 * ((F₀ * d + L_rep : ℕ) : ℝ) / (err' * (L_rep : ℝ)) < (Q_min : ℝ) :=
    lt_of_lt_of_le hQ_raw (Nat.cast_le.mpr (le_max_right 1 Q_raw))
  let H_min_cut : ℕ := max hMin' (F₀ * d + Q_min * L_rep)
  have hH_min_cut_pos : 1 ≤ H_min_cut := le_trans hhMin' (le_max_left _ _)
  have hW_rep_cat : IsConcatOf (u '' (Set.univ : Set (Option P))) W_rep := by
    refine ⟨repBlocks, fun p hp => ?_, hrep_len, fun _ => rfl⟩
    rw [List.mem_flatten] at hp
    rcases hp with ⟨l, hl, hpl⟩
    have hl_eq : l = baseBlocks := (List.mem_replicate.mp hl).2
    exact hW_base_mem p (hl_eq ▸ hpl)
  have hFrob_univ : ∀ R' : ℕ, F₀ * d ≤ R' → d ∣ R' →
      ∃ v : Fin R' → α, IsConcatOf (u '' (Set.univ : Set (Option P))) v := fun R' h1 h2 => by
    obtain ⟨v, hv, _⟩ := hFrob R' h1 h2
    exact ⟨v, by rwa [Finset.coe_univ] at hv⟩
  have hcol_ex : ∀ (R : ℕ) (_ : H_min_cut ≤ R) (_ : d ∣ R),
      ∃ v : Fin R → α,
        IsConcatOf (u '' (Set.univ : Set (Option P))) v ∧
        ∀ L ≤ K, ∀ w : Fin L → α, |subwordFreq v w - subwordFreq W_rep w| ≤ err' :=
    fun R hR hRdvd => cut_piece_col_of_frob K d F₀ L_rep Q_min R err' herr' hL_rep_pos hd_rep
      hQ_min_pos hQ_min_gt hK_div_rep (le_trans (le_max_right _ _) hR) hRdvd
      (u '' (Set.univ : Set (Option P))) W_rep hW_rep_cat hFrob_univ
  choose colWord hcol_u hcol_unif using hcol_ex
  let target : ∀ L : ℕ, (Fin L → α) → ℝ := fun L w => subwordFreq W_rep w
  let minF : ℝ := 1 / (L_base : ℝ)
  have hminF_pos : 0 < minF := by
    have : (0 : ℝ) < (L_base : ℝ) := Nat.cast_pos.mpr hL_base_pos
    positivity
  have hminF_ge :
      1 / ((2 * (H_max + 2) * (2 * (n + 2) * H_max + H_max) : ℕ) : ℝ) ≤ minF := by
    dsimp only [minF]
    have hL_base_posR : (0 : ℝ) < (L_base : ℝ) := Nat.cast_pos.mpr hL_base_pos
    exact one_div_le_one_div_of_le hL_base_posR (by exact_mod_cast hL_base_le)
  have hsubword_in_W_base : ∀ {L : ℕ} (w : Fin L → α) (off : ℕ) (hoff : off + L ≤ L_base),
      (∀ j : Fin L, W_base ⟨off + j.1, lt_of_lt_of_le (Nat.add_lt_add_left j.2 off) hoff⟩ = w j) →
      minF ≤ target L w := fun w off hoff hw =>
    one_div_le_subwordFreq_of_periodic_copy hL_base_pos hq₀_pos W_base W_rep hW_rep_copy w off
      hoff hw
  refine ⟨H_min_cut, target, minF, colWord,
    le_max_left _ _, hH_min_cut_pos, ?_, hminF_pos, hminF_ge, hcol_unif,
    fun R hR hd => isConcatOf_trans (fun p hp => by
      rcases hp with ⟨i, _, rfl⟩; exact hu_cat i) (hcol_u R hR hd),
    fun {N} v hv L hL w hw => ?_⟩
  · intro L w
    have hsf : target L w =
        (((Finset.univ : Finset (Fin L_rep)).filter fun k =>
          ∃ h : k.1 + L ≤ L_rep, ∀ j : Fin L,
            W_rep ⟨k.1 + j.1, by omega⟩ = w j).card : ℝ) / (L_rep : ℝ) := rfl
    rw [hsf]
    have hL_rep_posR : (0 : ℝ) < (L_rep : ℝ) := Nat.cast_pos.mpr hL_rep_pos
    refine ⟨div_nonneg (Nat.cast_nonneg _) hL_rep_posR.le, (div_le_one hL_rep_posR).mpr ?_⟩
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  · have hv_u : IsConcatOf (u '' (Set.univ : Set (Option P))) v := by
      refine isConcatOf_trans (fun p hp => ?_) hv
      rcases hp with ⟨R, hR, hd, rfl⟩
      exact hcol_u R hR hd
    exact subword_allowed_of_isConcatOf_boundarySynced pref suff
      (u '' (Set.univ : Set (Option P))) (fun L' w' => minF ≤ target L' w')
      (fun p hp => by rcases hp with ⟨i, _, rfl⟩; exact hu_bd i)
      (fun p hp L' hL' w' ⟨a, ha, hwa⟩ => by
        rcases hp with ⟨i, _, rfl⟩
        obtain ⟨off, hoff, hW_u⟩ := hW_base_has_u i
        refine hsubword_in_W_base w' (off + a) (by omega) fun j => ?_
        have h1 := hW_u ⟨a + j.1, by omega⟩
        rw [← hwa j, ← h1]; congr 1; exact Fin.ext (by dsimp only; omega))
      (fun L' hL' w' ⟨a, ha, hwa⟩ => by
        obtain ⟨off, hoff, hW_s⟩ := hW_base_has_seam
        refine hsubword_in_W_base w' (off + a) (by omega) fun j => ?_
        have h1 := hW_s ⟨a + j.1, by omega⟩
        rw [← hwa j, ← h1]; congr 1; exact Fin.ext (by dsimp only; omega))
      v hv_u hL w hw

variable {X : Type*} [MeasurableSpace X]

private lemma build_cut_piece [MeasurableSpace.CountablySeparated X]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ)
    (haper : ∀ x : X, ∀ k : ℕ, 1 ≤ k → e^[k] x ≠ x)
    {n : ℕ} (S : HTowerStage e μ n) (c : Fin S.numCells)
    (E_P : Set X) (hE_sub : E_P ⊆ S.cell c) (hE_m : MeasurableSet E_P)
    (hE_fwd : MapsTo e E_P E_P) (hE_bwd : MapsTo e.symm E_P E_P) (hE_pos : 0 < μ E_P)
    (P : Finset ℕ) (hP_ne : P.Nonempty)
    (hP_pos : ∀ r ∈ P, 1 ≤ r)
    (hP_le : ∀ r ∈ P, r ≤ S.hMax)
    (hP_ret : ∀ b ∈ S.base c ∩ E_P, S.ret c b ∈ P)
    (hP_wit : ∀ r ∈ P, ∃ b ∈ S.base c, S.ret c b = r)
    (err' : ℝ) (herr' : 0 < err') (hMin' : ℕ) (hhMin' : 1 ≤ hMin') :
    ∃ C : HTowerCell e μ (n + 1),
      C.cell ⊆ E_P ∧
      μ (E_P \ C.cell) = 0 ∧
      hMin' ≤ C.hMin ∧
      C.errBound ≤ err' ∧
      1 / ((2 * (S.hMax + 2) * (2 * (n + 2) * S.hMax + S.hMax) : ℕ) : ℝ) ≤ C.minFreq ∧
      ∀ b ∈ C.base,
        IsConcatOf (S.columnSet c)
          (fun t : Fin (C.ret b) => Fin.init (itineraryWord e C.part (C.ret b) b t)) := by
  classical
  let α := Fin (n + 2) → Bool
  let d : ℕ := P.gcd id
  have hd_dvd : ∀ r ∈ P, d ∣ r := fun r hr => Finset.gcd_dvd hr
  -- For each `r ∈ P`, pick a lifted stage-`n` column word of length `r`.
  have hcol_ex : ∀ r : P, ∃ col : Fin r.1 → α,
      IsConcatOf (S.columnSet c) (fun t => Fin.init (col t)) := fun r => by
    obtain ⟨b, hb, hrb⟩ := hP_wit r.1 r.2
    let w : Fin r.1 → (Fin (n + 2) → Bool) :=
      fun t => Fin.snoc (itineraryWord e S.part r.1 b t) false
    refine ⟨w, ?_⟩
    have hinit : (fun t : Fin r.1 => Fin.init (w t)) = itineraryWord e S.part r.1 b := by
      funext t i; simp [w, Fin.init]
    rw [hinit]
    refine IsConcatOf.single ⟨b, hb, ?_⟩
    rcases r with ⟨rv, hrP⟩
    dsimp only at hrb ⊢
    subst hrb; rfl
  choose col hcol_cat using hcol_ex
  obtain ⟨H_min_cut, target, minF, colWord, hH_ge_hMin', hH_min_cut_pos, htarget_b,
      hminF_pos, hminF_ge, hcol_unif, hcol_cat_col, hconcat_pos⟩ :=
    cut_piece_word_family n S.hMax P hP_ne hP_pos hP_le col err' herr' hMin' hhMin'
  -- Lift via Alpern `(M, M + 1)` tower on `(E_P, S.base c ∩ E_P, S.ret c)` with `M = H_min_cut`.
  have hB_cov : μ (E_P \ ⋃ b ∈ S.base c ∩ E_P,
      ⋃ k ∈ Finset.range (S.ret c b), {(e : X → X)^[k] b}) = 0 := by
    have hemp : E_P \ (⋃ b ∈ S.base c ∩ E_P,
        ⋃ k ∈ Finset.range (S.ret c b), {(e : X → X)^[k] b}) = ∅ := by
      ext x; simp only [Set.mem_sdiff, mem_iUnion, mem_inter_iff, Finset.mem_range,
        mem_singleton_iff, mem_empty_iff_false, iff_false, not_and, not_not]
      intro hx
      rcases S.cell_covered c x (hE_sub hx) with ⟨b, hb, k, hk, rfl⟩
      have hbE : b ∈ E_P := by
        have hsymm : ∀ m : ℕ, ∀ y : X, (e.symm : X → X)^[m] ((e : X → X)^[m] y) = y := fun m => by
          induction m with
          | zero => intro _; rfl
          | succ m ih =>
            intro y
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, e.symm_apply_apply]
        have hmaps : ∀ m : ℕ, MapsTo ((e.symm : X → X)^[m]) E_P E_P := fun m => by
          induction m with
          | zero => exact mapsTo_id E_P
          | succ m ih => rw [Function.iterate_succ]; exact ih.comp hE_bwd
        exact hsymm k b ▸ hmaps k hx
      exact ⟨b, ⟨hb, hbE⟩, k, hk, rfl⟩
    rw [hemp, measure_empty]
  have hstep_base : ∀ u ∈ S.base c ∩ E_P, (e : X → X)^[S.ret c u] u ∈ S.base c ∩ E_P :=
    fun u hu => ⟨(S.ret_spec c u hu.1).1, by
      have hmaps : ∀ m : ℕ, MapsTo ((e : X → X)^[m]) E_P E_P := fun m => by
        induction m with
        | zero => exact mapsTo_id E_P
        | succ m ih => rw [Function.iterate_succ]; exact ih.comp hE_fwd
      exact hmaps (S.ret c u) hu.2⟩
  obtain ⟨E_new, B_new, hStep, ret_new, hE_new_sub, hE_new_m, hE_new_fwd, hE_new_bwd, hE_new_diff,
      hE_new_pos, hB_new_sub, hB_new_m, hB_new_pos, _, hret_new_m, hhStep, hret_new_spec,
      hE_new_cov, _⟩ :=
    exists_alpern_lifted_cell_of_induced e μ hmp haper hE_m hE_fwd hE_bwd hE_pos
      ((S.measurableSet_base c).inter hE_m) inter_subset_right (S.measurable_ret c)
      (fun b hb => le_trans S.hMin_pos (S.ret_bounds c b hb.1).1)
      (fun b hb => ⟨hstep_base b hb, fun k hk1 hk2 hmem =>
        (S.ret_spec c b hb.1).2 k hk1 hk2 hmem.1⟩)
      hB_cov H_min_cut hH_min_cut_pos ∅ MeasurableSet.empty S.hMax
  have hret_bounds_new : ∀ b ∈ B_new,
      H_min_cut ≤ ret_new b ∧ ret_new b ≤ (H_min_cut + 1) * S.hMax := fun b hb => by
    obtain ⟨hs, hr⟩ := hhStep b hb
    have hbnd := retSum_bounds e hstep_base
      (fun u hu => ⟨le_trans S.hMin_pos (S.ret_bounds c u hu.1).1, (S.ret_bounds c u hu.1).2⟩)
      (hStep b) b (hB_new_sub hb).1
    have hmul : H_min_cut * S.hMax ≤ (H_min_cut + 1) * S.hMax :=
      Nat.mul_le_mul_right S.hMax (Nat.le_succ H_min_cut)
    rw [hr]
    rcases hs with h | h <;> rw [h] at hbnd ⊢ <;> omega
  have hret_dvd_new : ∀ b ∈ B_new, d ∣ ret_new b := fun b hb => by
    obtain ⟨_, hr⟩ := hhStep b hb
    rw [hr]
    exact dvd_retSum e hstep_base (fun u hu => hd_dvd (S.ret c u) (hP_ret u hu))
      (hStep b) b (hB_new_sub hb).1
  let symOf : ℕ → ℕ → α := fun R k =>
    if h : H_min_cut ≤ R ∧ d ∣ R ∧ k < R then colWord R h.1 h.2.1 ⟨k, h.2.2⟩
    else fun _ => false
  obtain ⟨π, hπ_m, hπ_on, _⟩ := exists_base_tower_painting e hE_new_m hE_new_fwd hB_new_m
    (fun b hb => (hB_new_sub hb).2) hret_new_m hret_new_spec hE_new_cov (fun _ => false)
    (fun b k => symOf (ret_new b) k)
    (fun k => (measurable_of_countable (fun R => symOf R k)).comp hret_new_m)
  have hit_eq : ∀ (b : X) (hb : b ∈ B_new),
      itineraryWord e π (ret_new b) b =
        colWord (ret_new b) (hret_bounds_new b hb).1 (hret_dvd_new b hb) := by
    intro b hb
    funext t
    change π (e^[t.1] b) = _
    rw [hπ_on b hb t.1 t.2]
    have h1 := (hret_bounds_new b hb).1
    have h2 := hret_dvd_new b hb
    simp [symOf, h1, h2, t.2]
  refine ⟨{
    cell := E_new
    measurableSet_cell := hE_new_m
    mapsTo_cell := hE_new_fwd
    mapsTo_symm_cell := hE_new_bwd
    measure_cell_pos := hE_new_pos
    base := B_new
    measurableSet_base := hB_new_m
    base_subset_cell := fun b hb => (hB_new_sub hb).2
    measure_base_pos := hB_new_pos
    hMin := H_min_cut
    hMax := (H_min_cut + 1) * S.hMax
    hMin_pos := hH_min_cut_pos
    hMin_le_hMax := by have := S.hMin_pos; have := S.hMin_le_hMax; nlinarith
    ret := ret_new
    measurable_ret := hret_new_m
    ret_bounds := hret_bounds_new
    ret_spec := hret_new_spec
    cell_covered := hE_new_cov
    part := π
    measurable_part := hπ_m
    targetFreq := target
    targetFreq_bounds := htarget_b
    errBound := err'
    errBound_pos := herr'
    minFreq := minF
    minFreq_pos := hminF_pos
    column_uniform := fun b hb L hL w => by
      rw [hit_eq b hb]
      exact hcol_unif (ret_new b) (hret_bounds_new b hb).1 (hret_dvd_new b hb) L hL w
    concat_pos_targetFreq := fun {N} v hv L hL w hw => by
      refine hconcat_pos v ?_ L hL w hw
      refine isConcatOf_trans (fun p hp => ?_) hv
      rcases hp with ⟨b, hb, rfl⟩
      rw [hit_eq b hb]
      exact IsConcatOf.single ⟨ret_new b, (hret_bounds_new b hb).1, hret_dvd_new b hb, rfl⟩ },
    hE_new_sub, hE_new_diff, hH_ge_hMin', le_rfl, hminF_ge, fun b hb => by
      rw [hit_eq b hb]
      have hmap := isConcatOf_map Fin.init
        (hcol_cat_col (ret_new b) (hret_bounds_new b hb).1 (hret_dvd_new b hb))
      refine isConcatOf_trans (fun q hq => ?_) hmap
      rcases hq with ⟨p, ⟨r, rfl⟩, rfl⟩
      exact hcol_cat r⟩

end CutPiece

/-! ### 3. Main Cut-Set Replacement Theorem (`build_cut_cell_stage`) -/

section MainCut

variable {X : Type*} [MeasurableSpace X]

/-- **Cut-Set Replacement Theorem**: any measurable two-sided `e`-invariant subset
`E_cut ⊆ S.cell c` of a level-`n` `HTowerStage` can be covered up to a `μ`-null set by a finite
list of pairwise disjoint level-`(n + 1)` `HTowerCell` cells with minimum height `≥ hMin'`,
column uniformity error `≤ err'`, uniform `minFreq` lower bound depending only on `n` and `S.hMax`,
and every column projecting via `Fin.init` into `IsConcatOf (S.columnSet c)`. -/
theorem build_cut_cell_stage [MeasurableSpace.CountablySeparated X]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ)
    (haper : ∀ x : X, ∀ k : ℕ, 1 ≤ k → e^[k] x ≠ x)
    {n : ℕ} (S : HTowerStage e μ n) (c : Fin S.numCells)
    (E_cut : Set X) (hE_sub : E_cut ⊆ S.cell c) (hE_m : MeasurableSet E_cut)
    (hE_fwd : MapsTo e E_cut E_cut) (hE_bwd : MapsTo e.symm E_cut E_cut)
    (err' : ℝ) (herr' : 0 < err') (hMin' : ℕ) (hhMin' : 1 ≤ hMin') :
    ∃ cells : List (HTowerCell e μ (n + 1)),
      (∀ i : Fin cells.length,
        cells[i].cell ⊆ E_cut ∧
        hMin' ≤ cells[i].hMin ∧
        cells[i].errBound ≤ err' ∧
        1 / ((2 * (S.hMax + 2) * (2 * (n + 2) * S.hMax + S.hMax) : ℕ) : ℝ) ≤
          cells[i].minFreq ∧
        ∀ b ∈ cells[i].base,
          IsConcatOf (S.columnSet c)
            (fun t : Fin (cells[i].ret b) =>
              Fin.init (itineraryWord e cells[i].part (cells[i].ret b) b t))) ∧
      (Pairwise fun i j : Fin cells.length => Disjoint cells[i].cell cells[j].cell) ∧
      μ (E_cut \ ⋃ i : Fin cells.length, cells[i].cell) = 0 := by
  classical
  let I_r : Finset ℕ := Finset.Icc S.hMin S.hMax
  let O : ℕ → Set X := fun r =>
    orbitSaturation e ((S.base c ∩ E_cut) ∩ (S.ret c ⁻¹' {r}))
  have hO_m : ∀ r : ℕ, MeasurableSet (O r) := fun r =>
    measurableSet_orbitSaturation e
      (((S.measurableSet_base c).inter hE_m).inter (S.measurable_ret c (measurableSet_singleton r)))
  have hO_fwd : ∀ r : ℕ, MapsTo e (O r) (O r) := fun r x hx => by
    change x ∈ e ⁻¹' O r; rwa [preimage_orbitSaturation]
  have hO_bwd : ∀ r : ℕ, MapsTo e.symm (O r) (O r) := fun r x hx => by
    have himg : e (e.symm x) ∈ e '' O r := by
      rw [e.apply_symm_apply, image_orbitSaturation]; exact hx
    rcases himg with ⟨y, hy, hyx⟩
    rwa [← e.injective hyx]
  let piece : Finset ℕ → Set X := fun P =>
    E_cut ∩ (⋂ r ∈ P, O r) ∩ (⋂ r ∈ I_r \ P, (O r)ᶜ)
  have hpiece_m : ∀ P : Finset ℕ, MeasurableSet (piece P) := fun P =>
    (hE_m.inter (Finset.measurableSet_biInter P fun r _ => hO_m r)).inter
      (Finset.measurableSet_biInter (I_r \ P) fun r _ => (hO_m r).compl)
  have hpiece_fwd : ∀ P : Finset ℕ, MapsTo e (piece P) (piece P) := fun P x hx => by
    refine ⟨⟨hE_fwd hx.1.1, mem_iInter₂.mpr fun r hr => hO_fwd r (mem_iInter₂.mp hx.1.2 r hr)⟩,
      mem_iInter₂.mpr fun r hr hmem => (mem_iInter₂.mp hx.2 r hr) ?_⟩
    have hpre : x ∈ e ⁻¹' O r := hmem
    rwa [preimage_orbitSaturation] at hpre
  have hpiece_bwd : ∀ P : Finset ℕ, MapsTo e.symm (piece P) (piece P) := fun P x hx => by
    refine ⟨⟨hE_bwd hx.1.1, mem_iInter₂.mpr fun r hr => hO_bwd r (mem_iInter₂.mp hx.1.2 r hr)⟩,
      mem_iInter₂.mpr fun r hr hmem => (mem_iInter₂.mp hx.2 r hr) ?_⟩
    have himg : x ∈ e '' O r := ⟨e.symm x, hmem, e.apply_symm_apply x⟩
    rwa [image_orbitSaturation] at himg
  have hpiece_disj : ∀ P₁ ∈ I_r.powerset, ∀ P₂ ∈ I_r.powerset, P₁ ≠ P₂ →
      Disjoint (piece P₁) (piece P₂) := by
    intro P₁ hP₁ P₂ hP₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    ext r
    have h1 := Finset.mem_powerset.mp hP₁
    have h2 := Finset.mem_powerset.mp hP₂
    constructor
    · intro hr1
      by_contra hr2
      exact (mem_iInter₂.mp hx₂.2 r (Finset.mem_sdiff.mpr ⟨h1 hr1, hr2⟩))
        (mem_iInter₂.mp hx₁.1.2 r hr1)
    · intro hr2
      by_contra hr1
      exact (mem_iInter₂.mp hx₁.2 r (Finset.mem_sdiff.mpr ⟨h2 hr2, hr1⟩))
        (mem_iInter₂.mp hx₂.1.2 r hr2)
  have hpiece_cov : E_cut = ⋃ P ∈ I_r.powerset, piece P := by
    ext x
    simp only [mem_iUnion]
    constructor
    · intro hx
      let Px : Finset ℕ := I_r.filter fun r => x ∈ O r
      refine ⟨Px, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ⟨hx, ?_⟩, ?_⟩
      · exact mem_iInter₂.mpr fun r hr => (Finset.mem_filter.mp hr).2
      · refine mem_iInter₂.mpr fun r hr hmem => ?_
        rcases Finset.mem_sdiff.mp hr with ⟨hrI, hrn⟩
        exact hrn (Finset.mem_filter.mpr ⟨hrI, hmem⟩)
    · rintro ⟨P, _, hxP⟩
      exact hxP.1.1
  let posPs : Finset (Finset ℕ) := I_r.powerset.filter fun P => 0 < μ (piece P)
  have hcell_ex : ∀ P : posPs, ∃ C : HTowerCell e μ (n + 1),
      C.cell ⊆ piece P.1 ∧
      μ (piece P.1 \ C.cell) = 0 ∧
      hMin' ≤ C.hMin ∧
      C.errBound ≤ err' ∧
      1 / ((2 * (S.hMax + 2) * (2 * (n + 2) * S.hMax + S.hMax) : ℕ) : ℝ) ≤ C.minFreq ∧
      ∀ b ∈ C.base,
        IsConcatOf (S.columnSet c)
          (fun t : Fin (C.ret b) =>
            Fin.init (itineraryWord e C.part (C.ret b) b t)) := fun P => by
    have hP_sub : P.1 ⊆ I_r := Finset.mem_powerset.mp (Finset.mem_filter.mp P.2).1
    have hP_posμ : 0 < μ (piece P.1) := (Finset.mem_filter.mp P.2).2
    have hpiece_ne : (piece P.1).Nonempty := by
      by_contra hne
      have hemp : piece P.1 = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hemp, measure_empty] at hP_posμ; exact lt_irrefl 0 hP_posμ
    have hP_ret : ∀ b ∈ S.base c ∩ piece P.1, S.ret c b ∈ P.1 := by
      intro b ⟨hb, hbP⟩
      have hbI : S.ret c b ∈ I_r := Finset.mem_Icc.mpr (S.ret_bounds c b hb)
      have hbO : b ∈ O (S.ret c b) :=
        subset_orbitSaturation e _ ⟨⟨hb, hbP.1.1⟩, rfl⟩
      by_contra hnr
      exact (mem_iInter₂.mp hbP.2 (S.ret c b) (Finset.mem_sdiff.mpr ⟨hbI, hnr⟩)) hbO
    have hP_ne : P.1.Nonempty := by
      rcases hpiece_ne with ⟨x, hx⟩
      rcases S.cell_covered c x (hE_sub hx.1.1) with ⟨b, hb, k, _, rfl⟩
      have hsymm : ∀ m : ℕ, ∀ y : X, (e.symm : X → X)^[m] ((e : X → X)^[m] y) = y := fun m => by
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro y
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, e.symm_apply_apply]
      have hmaps : ∀ m : ℕ, MapsTo ((e.symm : X → X)^[m]) (piece P.1) (piece P.1) := fun m => by
        induction m with
        | zero => exact mapsTo_id _
        | succ m ih => rw [Function.iterate_succ]; exact ih.comp (hpiece_bwd P.1)
      have hbP : b ∈ piece P.1 := hsymm k b ▸ hmaps k hx
      exact ⟨S.ret c b, hP_ret b ⟨hb, hbP⟩⟩
    have hP_wit : ∀ r ∈ P.1, ∃ b ∈ S.base c, S.ret c b = r := by
      intro r hr
      rcases hpiece_ne with ⟨x, hx⟩
      have hxO : x ∈ O r := mem_iInter₂.mp hx.1.2 r hr
      dsimp only [O] at hxO
      rw [orbitSaturation_def] at hxO
      rcases hxO with h | h <;>
      · rcases mem_iUnion.mp h with ⟨_, b, ⟨⟨hb, _⟩, hrb⟩, _⟩
        exact ⟨b, hb, hrb⟩
    exact build_cut_piece e μ hmp haper S c (piece P.1)
      (fun x hx => hE_sub hx.1.1) (hpiece_m P.1) (hpiece_fwd P.1) (hpiece_bwd P.1) hP_posμ
      P.1 hP_ne (fun r hr => le_trans S.hMin_pos (Finset.mem_Icc.mp (hP_sub hr)).1)
      (fun r hr => (Finset.mem_Icc.mp (hP_sub hr)).2)
      hP_ret hP_wit err' herr' hMin' hhMin'
  choose cellOf hcellOf using hcell_ex
  let psList : List {P : Finset ℕ // P ∈ posPs} := posPs.attach.toList
  have hps_nodup : psList.Nodup := Finset.nodup_toList _
  let cells : List (HTowerCell e μ (n + 1)) := psList.map cellOf
  refine ⟨cells, ?_, ?_, ?_⟩
  · intro i
    have hspec := hcellOf (psList[i.1]'(by simpa [cells] using i.2))
    have hget : cells[i] = cellOf (psList[i.1]'(by simpa [cells] using i.2)) := by
      simp [cells]
    rw [hget]
    exact ⟨fun x hx => (hspec.1 hx).1.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
      hspec.2.2.2.2.2⟩
  · intro i j hne
    have hi_lt : i.1 < psList.length := by simpa [cells] using i.2
    have hj_lt : j.1 < psList.length := by simpa [cells] using j.2
    have hget_i : cells[i] = cellOf (psList[i.1]'hi_lt) := by simp [cells]
    have hget_j : cells[j] = cellOf (psList[j.1]'hj_lt) := by simp [cells]
    rw [hget_i, hget_j]
    have hne_P : (psList[i.1]'hi_lt).1 ≠ (psList[j.1]'hj_lt).1 := by
      intro heq
      have hsub_eq : psList[i.1]'hi_lt = psList[j.1]'hj_lt := Subtype.ext heq
      have hij : i.1 = j.1 := (List.Nodup.getElem_inj_iff hps_nodup).mp hsub_eq
      exact hne (Fin.ext hij)
    exact (hpiece_disj _ (Finset.mem_filter.mp (psList[i.1]'hi_lt).2).1
      _ (Finset.mem_filter.mp (psList[j.1]'hj_lt).2).1 hne_P).mono
      (hcellOf _).1 (hcellOf _).1
  · have hsub_diff : E_cut \ (⋃ i : Fin cells.length, cells[i].cell) ⊆
        (⋃ P ∈ I_r.powerset \ posPs, piece P) ∪
        (⋃ P : posPs, piece P.1 \ (cellOf P).cell) := by
      intro x ⟨hxE, hxn⟩
      rw [hpiece_cov] at hxE
      rcases mem_iUnion₂.mp hxE with ⟨P, hP, hxP⟩
      by_cases hpos : P ∈ posPs
      · right
        refine mem_iUnion.mpr ⟨⟨P, hpos⟩, hxP, fun hxC => hxn ?_⟩
        have hmem_l : (⟨P, hpos⟩ : {Q // Q ∈ posPs}) ∈ psList :=
          Finset.mem_toList.mpr (Finset.mem_attach posPs ⟨P, hpos⟩)
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem_l
        let idx : Fin cells.length := ⟨k, by simpa [cells] using hk⟩
        refine mem_iUnion.mpr ⟨idx, ?_⟩
        have hget : cells[idx] = cellOf ⟨P, hpos⟩ := by
          simp [cells, idx, hkeq]
        rwa [hget]
      · left
        exact mem_iUnion₂.mpr ⟨P, Finset.mem_sdiff.mpr ⟨hP, hpos⟩, hxP⟩
    refine measure_mono_null hsub_diff (measure_union_null ?_ ?_)
    · refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun P hP => ?_
      rcases Finset.mem_sdiff.mp hP with ⟨hPow, hnpos⟩
      have h0 : ¬ 0 < μ (piece P) := fun hlt => hnpos (Finset.mem_filter.mpr ⟨hPow, hlt⟩)
      exact nonpos_iff_eq_zero.mp (not_lt.mp h0)
    · exact measure_iUnion_null fun P => (hcellOf P).2.1

end MainCut

end PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselCutReplacement
