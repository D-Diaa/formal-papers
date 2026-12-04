module

public import PaperLib.Combinatorics.LatinSquare.RoutedDiffSym

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Cross-Row-Coset Prolonged Swap Routing and Unified Two-Row Router

This module completes the prolonged column-swap router on `G = ZMod m × (Fin D → ZMod 2)` inside
`(G ⊕ Fin t) × (G ⊕ Fin t)` by establishing the cross-row-coset routing layer (`r_a.1 ≠ r_b.1`) and
unifying all coset configurations under `LatinSquare.exists_routed_twoRowSwap`:

- **Unified two-row prolonged swap router (`LatinSquare.routedTwoRowSwapBound`,
  `LatinSquare.exists_routed_twoRowSwap`)**: when `30 ≤ D`, `Odd m`, and
  `m = 1 ∨ (Nat.Prime m ∧ 521 ≤ m ∧ m ≤ 1021)`, any symbol pair `(a, b)` on clean rows `(r_a, r_b)`
  is exchanged in at most `6 * m + 250` column swaps while avoiding `A`, `exclG`, and the
  prolongation transversal shifts `S_snd`; when `r_a.1 ≠ r_b.1`, two Markov-coupled
  `cosetStepChain` instances targeting an auxiliary coset `k_* ∈ {0, 1, 2} \ {a.1, b.1}` are
  bridged to `r_a` and `r_b` by four calls to `LatinSquare.exists_routed_sameRowDiffSym`.

## Main declarations

- `LatinSquare.routedTwoRowSwapBound`, `LatinSquare.routedTwoRowSwapBound_eq`: explicit swap-count
  budget `6 * m + 250` of a single routed two-row symbol exchange.
- `LatinSquare.exists_routed_twoRowSwap`: unified two-row symbol-exchange router (`≤ 6 * m + 250`
  swaps) across all coset configurations for `m = 1` and odd primes `521 ≤ m ≤ 1021`.
-/

public section

namespace LatinSquare

/-- Swap-length upper bound `6 * m + 250` for a single routed two-row symbol exchange on
`(ZMod m × (Fin D → ZMod 2)) ⊕ Fin t`. -/
@[expose]
def routedTwoRowSwapBound (m : ℕ) : ℕ := 6 * m + 250

/-- Definitional unfolding of `LatinSquare.routedTwoRowSwapBound`. -/
@[simp]
lemma routedTwoRowSwapBound_eq (m : ℕ) : routedTwoRowSwapBound m = 6 * m + 250 := rfl

section DiffRowAndUnified

private lemma card_filter_inj_mem {α β : Type*} [Fintype α]
    {f : α → β} (hf : Function.Injective f) (S : Finset β)
    [DecidablePred (fun a : α ↦ f a ∈ S)] :
    (Finset.univ.filter (fun a : α ↦ f a ∈ S)).card ≤ S.card := by
  classical
  rw [Finset.filter_congr_decidable]
  exact Finset.card_le_card_of_injOn f
    (fun _ h ↦ (Finset.mem_filter.mp h).2) (fun _ _ _ _ h ↦ hf h)

private lemma card_filter_inj_pred {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) (P : β → Prop)
    [DecidablePred P] [DecidablePred (fun a : α ↦ P (f a))] :
    (Finset.univ.filter (fun a : α ↦ P (f a))).card ≤ (Finset.univ.filter P).card := by
  classical
  rw [Finset.filter_congr_decidable Finset.univ (fun a : α ↦ P (f a)),
      Finset.filter_congr_decidable Finset.univ P]
  exact Finset.card_le_card_of_injOn f
    (fun _ ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ hf h)

private lemma card_filter_exists_fin_le {Ω : Type*} [Fintype Ω] (n : ℕ)
    (P : Fin n → Ω → Prop) [∀ j, DecidablePred (P j)]
    [DecidablePred (fun ω ↦ ∃ j : Fin n, P j ω)] {M : ℕ}
    (hP : ∀ j : Fin n, (Finset.univ.filter (P j)).card ≤ M) :
    (Finset.univ.filter (fun ω ↦ ∃ j : Fin n, P j ω)).card ≤ n * M := by
  classical
  rw [Finset.filter_congr_decidable]
  have hsub : Finset.univ.filter (fun ω ↦ ∃ j : Fin n, P j ω) ⊆
      Finset.univ.biUnion (fun j : Fin n ↦ Finset.univ.filter (P j)) := fun ω hω ↦ by
    rcases (Finset.mem_filter.mp hω).2 with ⟨j, hj⟩
    exact Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hj⟩⟩
  calc (Finset.univ.filter (fun ω ↦ ∃ j : Fin n, P j ω)).card
      ≤ (Finset.univ.biUnion (fun j : Fin n ↦ Finset.univ.filter (P j))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j : Fin n, (Finset.univ.filter (P j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin n, M := Finset.sum_le_sum fun j _ ↦ by
        rw [Finset.filter_congr_decidable Finset.univ (P j)]; exact hP j
    _ = n * M := by simp

private lemma elemTwo_nsmul {D : ℕ} (q : ℕ) (v : Fin D → ZMod 2) :
    q • v = if q % 2 = 1 then v else 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [succ_nsmul, ih]
    by_cases hq : q % 2 = 1
    · have hq1 : (q + 1) % 2 ≠ 1 := by omega
      simp only [hq, hq1, ↓reduceIte, elemTwo_add_self]
    · have hq1 : (q + 1) % 2 = 1 := by omega
      simp only [hq, hq1, ↓reduceIte, zero_add]

private lemma prod_snd_nsmul {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (q : ℕ) (p : A × B) : (q • p).2 = q • p.2 := by
  induction q with
  | zero => simp
  | succ q ih => rw [succ_nsmul, succ_nsmul, Prod.snd_add, ih]

private lemma cosetStepRow_snd_eq {m D : ℕ}
    (i_0 : ZMod m) (x : Fin D → ZMod 2) (u : ZMod m × (Fin D → ZMod 2))
    (k_star : ZMod m) (y : Fin D → ZMod 2) (q : ℕ) :
    (cosetStepRow (i_0, x) u (k_star, y) q).2 =
      if q % 2 = 1 then x + (y + u.2) else x := by
  rw [cosetStepRow_def, Prod.snd_add, prod_snd_nsmul, elemTwo_nsmul]
  change x + (if q % 2 = 1 then y - u.2 else 0) = _
  rw [elemTwo_sub_eq_add]
  split_ifs <;> simp

private lemma cosetStepRow_snd_odd {m D : ℕ}
    (i_0 : ZMod m) (x : Fin D → ZMod 2) (u : ZMod m × (Fin D → ZMod 2))
    (k_star : ZMod m) (y : Fin D → ZMod 2) {q : ℕ} (hq : q % 2 = 1) :
    (cosetStepRow (i_0, x) u (k_star, y) q).2 = x + (y + u.2) := by
  rw [cosetStepRow_snd_eq]; simp [hq]

private lemma cosetStepRow_snd_even {m D : ℕ}
    (i_0 : ZMod m) (x : Fin D → ZMod 2) (u : ZMod m × (Fin D → ZMod 2))
    (k_star : ZMod m) (y : Fin D → ZMod 2) {q : ℕ} (hq : q % 2 ≠ 1) :
    (cosetStepRow (i_0, x) u (k_star, y) q).2 = x := by
  rw [cosetStepRow_snd_eq]; simp [hq]

private def halfStepHead {m D : ℕ}
    (φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2))
    (S_snd : Finset (Fin D → ZMod 2))
    (exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2))))
    (badRows badCols : Finset (ZMod m × (Fin D → ZMod 2)))
    (r_0 r_t u : ZMod m × (Fin D → ZMod 2)) (k_star : ZMod m)
    (y x : Fin D → ZMod 2) : Prop :=
  let s := cosetStepCount r_0.1 r_t.1 u.1 k_star
  let s_y : ZMod m × (Fin D → ZMod 2) := (k_star, y)
  let R_st : ZMod m × (Fin D → ZMod 2) := (r_0.1, x)
  let R_en := cosetStepRow R_st u s_y s
  x ≠ r_0.2 ∧ R_en.2 ≠ r_t.2 ∧
  R_st ∉ badRows ∧ R_en ∉ badRows ∧
  u - R_st ∉ badCols ∧ s_y - R_st ∉ badCols ∧ u - R_en ∉ badCols ∧ s_y - R_en ∉ badCols ∧
  ((u.2 + x) - φ₂ x ∉ S_snd ∧ (u.2 + x) - φ₂ (x + (y + u.2)) ∉ S_snd ∧
    (x + y) - φ₂ ((x + y) + u.2) ∉ S_snd ∧ (x + y) - φ₂ x ∉ S_snd) ∧
  ((R_st, s_y - R_st) ∉ exclG ∧ (R_en, u - R_en) ∉ exclG ∧ (R_en, s_y - R_en) ∉ exclG)

private def halfStepSteps {m D t : ℕ}
    (exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2))))
    (A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))
    (r_0 r_t u : ZMod m × (Fin D → ZMod 2)) (k_star : ZMod m)
    (y x : Fin D → ZMod 2) : Prop :=
  let s := cosetStepCount r_0.1 r_t.1 u.1 k_star
  let s_y : ZMod m × (Fin D → ZMod 2) := (k_star, y)
  let R_st : ZMod m × (Fin D → ZMod 2) := (r_0.1, x)
  ∀ q : Fin s,
    (cosetStepRow R_st u s_y q.val, u - cosetStepRow R_st u s_y q.val) ∉ exclG ∧
    (cosetStepRow R_st u s_y (q.val + 1), u - cosetStepRow R_st u s_y q.val) ∉ exclG ∧
    Sum.inl s_y ∉ A (Sum.inl (cosetStepRow R_st u s_y q.val))
      (Sum.inl (u - cosetStepRow R_st u s_y q.val)) ∧
    Sum.inl u ∉ A (Sum.inl (cosetStepRow R_st u s_y (q.val + 1)))
      (Sum.inl (u - cosetStepRow R_st u s_y q.val))

private def halfStepComb {m D t : ℕ}
    (φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2))
    (S_snd : Finset (Fin D → ZMod 2))
    (exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2))))
    (badRows badCols : Finset (ZMod m × (Fin D → ZMod 2)))
    (A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))
    (r_0 r_t u : ZMod m × (Fin D → ZMod 2)) (k_star : ZMod m)
    (y x : Fin D → ZMod 2) : Prop :=
  halfStepHead φ₂ S_snd exclG badRows badCols r_0 r_t u k_star y x ∧
  halfStepSteps exclG A r_0 r_t u k_star y x

private lemma exists_sw_of_halfStepComb {m D t k B : ℕ} [NeZero m]
    (hm : Nat.Prime m) (hodd : Odd m) (hD : 11 ≤ D)
    {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)} (hφ₂ : IsAddOrthomorphism φ₂)
    (S_snd : Finset (Fin D → ZMod 2)) (hS_snd : 24 * S_snd.card ≤ 2 ^ D)
    {M : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    {allowed : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))}
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    (hclean : ∀ r c, (r, c) ∉ exclG → c.2 - φ₂ r.2 ∉ S_snd → IsCleanAddCell M allowed r c)
    (hslack : (1000 * m + 600) * (B + 4 * m + 120 + k + 1) + 40000 ≤ 2 ^ D)
    {r_0 r_t u : ZMod m × (Fin D → ZMod 2)} {k_star : ZMod m}
    (hr_fst : r_0.1 ≠ r_t.1) (hu_fst : u.1 ≠ k_star)
    (hr0_good : r_0 ∉ badRows) (hrt_good : r_t ∉ badRows)
    (hc0_good : u - r_0 ∉ badCols) (hu_good : u ∉ badSyms)
    {y x : Fin D → ZMod 2}
    (hsy_good : (k_star, y) ∉ badSyms)
    (hc_syt_good : (k_star, y) - r_t ∉ badCols)
    (hc0_clean : IsCleanAddCell M allowed r_0 (u - r_0))
    (hct_clean : IsCleanAddCell M allowed r_t ((k_star, y) - r_t))
    (hcomb : halfStepComb φ₂ S_snd exclG badRows badCols A r_0 r_t u k_star y x) :
    ∃ sw, sw.length ≤ 3 * m + 102 ∧
      ValidColSwapList M A allowed
        (Sum.inl r_0) (Sum.inl r_t) (Sum.inl u) (Sum.inl (k_star, y)) sw := by
  classical
  have : Fact (Nat.Prime m) := ⟨hm⟩
  let V := Fin D → ZMod 2
  let s := cosetStepCount r_0.1 r_t.1 u.1 k_star
  let s_y : ZMod m × V := (k_star, y)
  let R_st : ZMod m × V := (r_0.1, x)
  let R_en := cosetStepRow R_st u s_y s
  obtain ⟨⟨hx_ne, hRen_ne2, hRst_row, hRen_row, _, hc_s_st, hc_u_en, _,
    ⟨hsnd1, hsnd2, hsnd3, hsnd4⟩, ⟨hex_st, hex_uen, _⟩⟩, hsteps⟩ := hcomb
  have hr0_st : r_0 ≠ R_st := fun h ↦ hx_ne (congrArg Prod.snd h).symm
  have hRen_fst : R_en.1 = r_t.1 := cosetStepRow_fst_target hm hu_fst
  have hRen_rt : R_en ≠ r_t := fun h ↦ hRen_ne2 (congrArg Prod.snd h)
  have hδ : k_star - u.1 ≠ 0 := sub_ne_zero.mpr hu_fst.symm
  have hs_pos : 0 < s := cosetStepCount_pos hm hr_fst hu_fst
  have hs_lt : s < m := cosetStepCount_lt hm r_0.1 r_t.1 u.1 k_star
  have hsnd_step : ∀ q : ℕ,
      (u - cosetStepRow R_st u s_y q).2 - φ₂ (cosetStepRow R_st u s_y q).2 ∉ S_snd ∧
      (u - cosetStepRow R_st u s_y q).2 - φ₂ (cosetStepRow R_st u s_y (q + 1)).2 ∉ S_snd := by
    intro q
    by_cases hqo : q % 2 = 1
    · have hq1e : (q + 1) % 2 ≠ 1 := by omega
      have hq_snd : (cosetStepRow R_st u s_y q).2 = x + (y + u.2) :=
        cosetStepRow_snd_odd r_0.1 x u k_star y hqo
      have hq1_snd : (cosetStepRow R_st u s_y (q + 1)).2 = x :=
        cosetStepRow_snd_even r_0.1 x u k_star y hq1e
      have hcol : (u - cosetStepRow R_st u s_y q).2 = x + y := by
        rw [Prod.snd_sub, hq_snd, elemTwo_sub_eq_add]
        calc u.2 + (x + (y + u.2)) = (u.2 + u.2) + (x + y) := by abel
          _ = x + y := by rw [elemTwo_add_self, zero_add]
      rw [hcol, hq_snd, hq1_snd]
      exact ⟨by rwa [← add_assoc], hsnd4⟩
    · have hq1o : (q + 1) % 2 = 1 := by omega
      have hq_snd : (cosetStepRow R_st u s_y q).2 = x :=
        cosetStepRow_snd_even r_0.1 x u k_star y hqo
      have hq1_snd : (cosetStepRow R_st u s_y (q + 1)).2 = x + (y + u.2) :=
        cosetStepRow_snd_odd r_0.1 x u k_star y hq1o
      have hcol : (u - cosetStepRow R_st u s_y q).2 = u.2 + x := by
        rw [Prod.snd_sub, hq_snd, elemTwo_sub_eq_add]
      rw [hcol, hq_snd, hq1_snd]
      exact ⟨hsnd1, hsnd2⟩
  let end4 : Finset ((ZMod m × V) × (ZMod m × V)) :=
    {(r_0, u - r_0), (R_st, s_y - R_st), (R_en, u - R_en), (r_t, s_y - r_t)}
  let end4S : Finset (((ZMod m × V) ⊕ Fin t) × ((ZMod m × V) ⊕ Fin t)) :=
    end4.image (fun rc ↦ (Sum.inl rc.1, Sum.inl rc.2))
  have hstep_not_end4 : ∀ q : ℕ, q < s →
      (cosetStepRow R_st u s_y q, u - cosetStepRow R_st u s_y q) ∉ end4 ∧
      (cosetStepRow R_st u s_y (q + 1), u - cosetStepRow R_st u s_y q) ∉ end4 := by
    intro q hqs
    have hRq_fst : ∀ p : ℕ,
        (cosetStepRow R_st u s_y p).1 = r_0.1 + (p : ZMod m) * (k_star - u.1) := by
      intro p
      induction p with
      | zero => simp [R_st]
      | succ p ih =>
        rw [cosetStepRow_def, succ_nsmul, ← add_assoc, Prod.fst_add, ← cosetStepRow_def, ih]
        change r_0.1 + (p : ZMod m) * (k_star - u.1) + (k_star - u.1) =
          r_0.1 + ((p + 1 : ℕ) : ZMod m) * (k_star - u.1)
        push_cast; ring
    have hcol_ne_s_st : (u - cosetStepRow R_st u s_y q).1 ≠ (s_y - R_st).1 := by
      intro hc
      have h1 : u.1 - (r_0.1 + (q : ZMod m) * (k_star - u.1)) = k_star - r_0.1 := by
        simpa [Prod.fst_sub, hRq_fst q, s_y, R_st] using hc
      have hmul : ((q + 1 : ℕ) : ZMod m) * (k_star - u.1) = 0 := by
        push_cast
        calc ((q : ZMod m) + 1) * (k_star - u.1)
            = (k_star - r_0.1) - (u.1 - (r_0.1 + (q : ZMod m) * (k_star - u.1))) := by ring
          _ = 0 := by rw [h1, sub_self]
      have hqz : ((q + 1 : ℕ) : ZMod m) = 0 := (mul_eq_zero.mp hmul).resolve_right hδ
      have hqv := congrArg ZMod.val hqz
      have hq1_lt : q + 1 < m := by omega
      simp only [ZMod.val_natCast_of_lt hq1_lt, ZMod.val_zero] at hqv
      omega
    have hcol_ne_u_en : (u - cosetStepRow R_st u s_y q).1 ≠ (u - R_en).1 := by
      intro hc
      have h1 : (q : ZMod m) * (k_star - u.1) = (s : ZMod m) * (k_star - u.1) := by
        have := congrArg (fun z ↦ u.1 - r_0.1 - z) hc
        have hl : u.1 - r_0.1 - (u - cosetStepRow R_st u s_y q).1 =
            (q : ZMod m) * (k_star - u.1) := by rw [Prod.fst_sub, hRq_fst q]; ring
        have hr : u.1 - r_0.1 - (u - R_en).1 =
            (s : ZMod m) * (k_star - u.1) := by rw [Prod.fst_sub, hRq_fst s]; ring
        exact hl.symm.trans (this.trans hr)
      have hqs_z : (q : ZMod m) = (s : ZMod m) := mul_right_cancel₀ hδ h1
      have hv := congrArg ZMod.val hqs_z
      simp only [ZMod.val_natCast_of_lt (lt_trans hqs hs_lt), ZMod.val_natCast_of_lt hs_lt] at hv
      omega
    refine ⟨fun hm_e ↦ ?_, fun hm_e ↦ ?_⟩
    · simp only [end4, Finset.mem_insert, Finset.mem_singleton] at hm_e
      rcases hm_e with h | h | h | h
      · have hq0 : q = 0 := by
          have hc : (q : ZMod m) * (k_star - u.1) = 0 := by
            have := congrArg Prod.fst (Prod.mk.inj h).2
            rw [Prod.fst_sub, Prod.fst_sub, hRq_fst q] at this
            calc (q : ZMod m) * (k_star - u.1)
                = (u.1 - r_0.1) - (u.1 - (r_0.1 + (q : ZMod m) * (k_star - u.1))) := by ring
              _ = 0 := by rw [this, sub_self]
          have hqz := (mul_eq_zero.mp hc).resolve_right hδ
          have hv := congrArg ZMod.val hqz
          simpa [ZMod.val_natCast_of_lt (lt_trans hqs hs_lt)] using hv
        subst hq0
        exact hr0_st (by simpa using (Prod.mk.inj h).1.symm)
      · exact hcol_ne_s_st (congrArg Prod.fst (Prod.mk.inj h).2)
      · exact hcol_ne_u_en (congrArg Prod.fst (Prod.mk.inj h).2)
      · have hr_eq : (cosetStepRow R_st u s_y q).1 = (cosetStepRow R_st u s_y s).1 :=
          (congrArg Prod.fst (Prod.mk.inj h).1).trans hRen_fst.symm
        rw [hRq_fst q, hRq_fst s] at hr_eq
        have hqs_z := mul_right_cancel₀ hδ (add_left_cancel hr_eq)
        have hv := congrArg ZMod.val hqs_z
        simp only [ZMod.val_natCast_of_lt (lt_trans hqs hs_lt), ZMod.val_natCast_of_lt hs_lt] at hv
        omega
    · simp only [end4, Finset.mem_insert, Finset.mem_singleton] at hm_e
      rcases hm_e with h | h | h | h
      · have hqp1 : ((q + 1 : ℕ) : ZMod m) * (k_star - u.1) = 0 := by
          have hr_eq := congrArg Prod.fst (Prod.mk.inj h).1
          rw [hRq_fst (q + 1)] at hr_eq
          exact add_left_cancel (hr_eq.trans (add_zero _).symm)
        have hqz := (mul_eq_zero.mp hqp1).resolve_right hδ
        have hv := congrArg ZMod.val hqz
        have hq1_lt : q + 1 < m := by omega
        simp only [ZMod.val_natCast_of_lt hq1_lt, ZMod.val_zero] at hv
        omega
      · exact hcol_ne_s_st (congrArg Prod.fst (Prod.mk.inj h).2)
      · exact hcol_ne_u_en (congrArg Prod.fst (Prod.mk.inj h).2)
      · have hr_eq : (cosetStepRow R_st u s_y (q + 1)).1 = (cosetStepRow R_st u s_y s).1 :=
          (congrArg Prod.fst (Prod.mk.inj h).1).trans hRen_fst.symm
        rw [hRq_fst (q + 1), hRq_fst s] at hr_eq
        have hqs_z := mul_right_cancel₀ hδ (add_left_cancel hr_eq)
        by_cases hq1_m : q + 1 = m
        · rw [hq1_m, ZMod.natCast_self] at hqs_z
          have hv := congrArg ZMod.val hqs_z.symm
          simp only [ZMod.val_natCast_of_lt hs_lt, ZMod.val_zero] at hv
          omega
        · have hq1_lt : q + 1 < m := by omega
          have hv := congrArg ZMod.val hqs_z
          simp only [ZMod.val_natCast_of_lt hq1_lt, ZMod.val_natCast_of_lt hs_lt] at hv
          have hRen_eq : cosetStepRow R_st u s_y (q + 1) = R_en := by rw [hv]
          exact hRen_rt (hRen_eq ▸ (Prod.mk.inj h).1)
  obtain ⟨sw_ch, hlen_ch, hv_ch⟩ := exists_cosetStepChain_colSwap hm
    (M := M) (A := A) (allowed := allowed \ end4S)
    (r_a := R_st) (r_b := r_t) (a := u) (b := s_y) hr_fst hu_fst
    (fun q hqs ↦ by
      obtain ⟨hex0, hex1, hav0, hav1⟩ := hsteps ⟨q, hqs⟩
      obtain ⟨hsnd0, hsnd1'⟩ := hsnd_step q
      obtain ⟨hne0, hne1⟩ := hstep_not_end4 q hqs
      have hc0 := hclean _ _ hex0 hsnd0
      have hc1 := hclean _ _ hex1 hsnd1'
      refine ⟨⟨Finset.mem_sdiff.mpr ⟨hc0.1, fun hm_e ↦ hne0 ?_⟩, hc0.2⟩,
        ⟨Finset.mem_sdiff.mpr ⟨hc1.1, fun hm_e ↦ hne1 ?_⟩, hc1.2⟩, hav0, hav1⟩
      · rcases Finset.mem_image.mp hm_e with ⟨rc', hrc', heq⟩
        have : (cosetStepRow R_st u s_y q, u - cosetStepRow R_st u s_y q) = rc' :=
          Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1).symm (Sum.inl.inj (Prod.mk.inj heq).2).symm
        rwa [this]
      · rcases Finset.mem_image.mp hm_e with ⟨rc', hrc', heq⟩
        have : (cosetStepRow R_st u s_y (q + 1), u - cosetStepRow R_st u s_y q) = rc' :=
          Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1).symm (Sum.inl.inj (Prod.mk.inj heq).2).symm
        rwa [this])
  have hnot_ch : ∀ rc ∈ end4, (Sum.inl rc.1, Sum.inl rc.2) ∉ colSwapCells sw_ch :=
    fun rc hrc hm_sw ↦
      (Finset.mem_sdiff.mp (hv_ch.1 hm_sw)).2 (Finset.mem_image.mpr ⟨rc, hrc, rfl⟩)
  -- Intra-coset exchange 1: `(r_0, R_st, u, s_y)` protecting `end2`
  let end2 : Finset ((ZMod m × V) × (ZMod m × V)) := {(R_en, u - R_en), (r_t, s_y - r_t)}
  let end2S : Finset (((ZMod m × V) ⊕ Fin t) × ((ZMod m × V) ⊕ Fin t)) :=
    end2.image (fun rc ↦ (Sum.inl rc.1, Sum.inl rc.2))
  have hend2_le : end2.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hsw_ch_card : (colSwapCellsG sw_ch).card ≤ 2 * m :=
    (card_colSwapCellsG_le sw_ch).trans (by omega)
  have hclean_L2A : ∀ r c, (r, c) ∉ (exclG ∪ colSwapCellsG sw_ch) ∪ end2 →
      c.2 - φ₂ r.2 ∉ S_snd →
      IsCleanAddCell (applyColSwaps M sw_ch) ((allowed \ colSwapCells sw_ch) \ end2S) r c := by
    intro r c hnot hsnd
    have hnot1 : (r, c) ∉ exclG ∪ colSwapCellsG sw_ch := fun h ↦ hnot (Finset.mem_union_left _ h)
    have hnot2 : (r, c) ∉ end2 := fun h ↦ hnot (Finset.mem_union_right _ h)
    have hc := clean_after_applyColSwaps (proj := Prod.snd) hclean sw_ch r c hnot1 hsnd
    refine ⟨Finset.mem_sdiff.mpr ⟨hc.1, fun hm_e ↦ hnot2 ?_⟩, hc.2⟩
    rcases Finset.mem_image.mp hm_e with ⟨rc', hrc', heq⟩
    have : (r, c) = rc' :=
      Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1).symm (Sum.inl.inj (Prod.mk.inj heq).2).symm
    rwa [this]
  have hr0_not_e2 : ∀ c, (Sum.inl r_0, Sum.inl c) ∉ end2S := by
    intro c hm_e
    rcases Finset.mem_image.mp hm_e with ⟨rc', hrc', heq⟩
    have hrc1 : rc'.1 = r_0 := Sum.inl.inj (Prod.mk.inj heq).1
    simp only [end2, Finset.mem_insert, Finset.mem_singleton] at hrc'
    rcases hrc' with rfl | rfl
    · exact hr_fst ((congrArg Prod.fst hrc1.symm).trans hRen_fst)
    · exact hr_fst (congrArg Prod.fst hrc1.symm)
  have hRst_not_e2 : ∀ c, (Sum.inl R_st, Sum.inl c) ∉ end2S := by
    intro c hm_e
    rcases Finset.mem_image.mp hm_e with ⟨rc', hrc', heq⟩
    have hrc1 : rc'.1 = R_st := Sum.inl.inj (Prod.mk.inj heq).1
    simp only [end2, Finset.mem_insert, Finset.mem_singleton] at hrc'
    rcases hrc' with rfl | rfl
    · have hf : R_st.1 = R_en.1 := congrArg Prod.fst hrc1.symm
      exact hr_fst (hf.trans hRen_fst)
    · have hf : R_st.1 = r_t.1 := congrArg Prod.fst hrc1.symm
      exact hr_fst hf
  have hsnd_s_st : (s_y - R_st).2 - φ₂ R_st.2 ∉ S_snd := by
    have : (s_y - R_st).2 = x + y := (elemTwo_sub_eq_add y x).trans (add_comm y x)
    rwa [this]
  have hc0_L2A : IsCleanAddCell (applyColSwaps M sw_ch) ((allowed \ colSwapCells sw_ch) \ end2S)
      r_0 (u - r_0) := by
    have hc := hc0_clean.of_applyColSwaps sw_ch (hnot_ch (r_0, u - r_0) (by simp [end4]))
    exact ⟨Finset.mem_sdiff.mpr ⟨hc.1, hr0_not_e2 _⟩, hc.2⟩
  have hst_L2A : IsCleanAddCell (applyColSwaps M sw_ch) ((allowed \ colSwapCells sw_ch) \ end2S)
      R_st (s_y - R_st) := by
    have hc := (hclean R_st (s_y - R_st) hex_st hsnd_s_st).of_applyColSwaps sw_ch
      (hnot_ch (R_st, s_y - R_st) (by simp [end4]))
    exact ⟨Finset.mem_sdiff.mpr ⟨hc.1, hRst_not_e2 _⟩, hc.2⟩
  have hslack_L2A :
      (1000 * m + 600) * (B + (colSwapCellsG sw_ch).card + end2.card + k + 1) + 40000 ≤ 2 ^ D := by
    have : B + (colSwapCellsG sw_ch).card + end2.card + k + 1 ≤ B + 4 * m + 120 + k + 1 := by omega
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ this) 40000).trans hslack
  obtain ⟨sw_1, hlen_1, hv_1⟩ := exists_routed_sameRowDiffSym hm hodd hD hφ₂ S_snd hS_snd hA
    ((hexcl.union_right (colSwapCellsG sw_ch)).union_right end2) hclean_L2A hslack_L2A
    (r_a := r_0) (r_b := R_st) (a := u) (b := s_y)
    rfl hu_fst hr0_st hr0_good hRst_row hc0_good hc_s_st hu_good hsy_good hc0_L2A hst_L2A
  have hv_ch1 : ValidColSwapList M A allowed
      (Sum.inl r_0) (Sum.inl R_en) (Sum.inl u) (Sum.inl s_y) (sw_ch ++ sw_1) :=
    (hv_ch.mono Finset.sdiff_subset).trans_row_left
      (fun h ↦ hr0_st (Sum.inl.inj h))
      (fun h ↦ hr_fst ((congrArg Prod.fst (Sum.inl.inj h)).trans hRen_fst))
      (fun h ↦ hr_fst ((congrArg Prod.fst (Sum.inl.inj h)).trans hRen_fst))
      (hv_1.mono Finset.sdiff_subset)
  -- Intra-coset exchange 2: `(R_en, r_t, u, s_y)` on `applyColSwaps M (sw_ch ++ sw_1)`
  have hnot_ch1_uen : (Sum.inl R_en, Sum.inl (u - R_en)) ∉ colSwapCells (sw_ch ++ sw_1) := by
    rw [colSwapCells_append]
    intro hm_u
    rcases Finset.mem_union.mp hm_u with h₁ | h₂
    · exact hnot_ch (R_en, u - R_en) (by simp [end4]) h₁
    · exact (Finset.mem_sdiff.mp (hv_1.1 h₂)).2
        (Finset.mem_image.mpr ⟨(R_en, u - R_en), by simp [end2], rfl⟩)
  have hnot_ch1_srt : (Sum.inl r_t, Sum.inl (s_y - r_t)) ∉ colSwapCells (sw_ch ++ sw_1) := by
    rw [colSwapCells_append]
    intro hm_u
    rcases Finset.mem_union.mp hm_u with h₁ | h₂
    · exact hnot_ch (r_t, s_y - r_t) (by simp [end4]) h₁
    · exact (Finset.mem_sdiff.mp (hv_1.1 h₂)).2
        (Finset.mem_image.mpr ⟨(r_t, s_y - r_t), by simp [end2], rfl⟩)
  have hsnd_u_en : (u - R_en).2 - φ₂ R_en.2 ∉ S_snd := (hsnd_step s).1
  have hsw_ch1_card : (colSwapCellsG (sw_ch ++ sw_1)).card ≤ 4 * m + 102 :=
    (card_colSwapCellsG_le (sw_ch ++ sw_1)).trans
      (by rw [List.length_append]; rw [routedDiffSymSwapBound_eq] at hlen_1; omega)
  have hslack_L2B :
      (1000 * m + 600) * (B + (colSwapCellsG (sw_ch ++ sw_1)).card + k + 1) + 40000 ≤ 2 ^ D := by
    have : B + (colSwapCellsG (sw_ch ++ sw_1)).card + k + 1 ≤ B + 4 * m + 120 + k + 1 := by omega
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ this) 40000).trans hslack
  obtain ⟨sw_2, hlen_2, hv_2⟩ := exists_routed_sameRowDiffSym hm hodd hD hφ₂ S_snd hS_snd hA
    (hexcl.union_right (colSwapCellsG (sw_ch ++ sw_1)))
    (clean_after_applyColSwaps (proj := Prod.snd) hclean (sw_ch ++ sw_1)) hslack_L2B
    (r_a := R_en) (r_b := r_t) (a := u) (b := s_y)
    hRen_fst hu_fst hRen_rt hRen_row hrt_good hc_u_en hc_syt_good hu_good hsy_good
    ((hclean R_en (u - R_en) hex_uen hsnd_u_en).of_applyColSwaps (sw_ch ++ sw_1) hnot_ch1_uen)
    (hct_clean.of_applyColSwaps (sw_ch ++ sw_1) hnot_ch1_srt)
  rw [routedDiffSymSwapBound_eq] at hlen_1 hlen_2
  exact ⟨(sw_ch ++ sw_1) ++ sw_2, by rw [List.length_append, List.length_append]; omega,
    hv_ch1.trans_row
      (fun h ↦ hr_fst ((congrArg Prod.fst (Sum.inl.inj h)).trans hRen_fst))
      (fun h ↦ hRen_rt (Sum.inl.inj h))
      (fun h ↦ hr_fst (congrArg Prod.fst (Sum.inl.inj h))) hv_2⟩

private lemma card_not_halfStepHead_le {m D B : ℕ} [NeZero m]
    (hm : Nat.Prime m)
    {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)} (hφ₂ : IsAddOrthomorphism φ₂)
    (S_snd : Finset (Fin D → ZMod 2))
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    {r_0 r_t u : ZMod m × (Fin D → ZMod 2)} {k_star : ZMod m}
    (hu_fst : u.1 ≠ k_star) (hu_good : u ∉ badSyms)
    [DecidablePred (fun yx : (Fin D → ZMod 2) × (Fin D → ZMod 2) ↦
      ¬ halfStepHead φ₂ S_snd exclG badRows badCols r_0 r_t u k_star yx.1 yx.2)] :
    (Finset.univ.filter (fun yx : (Fin D → ZMod 2) × (Fin D → ZMod 2) ↦
      ¬ halfStepHead φ₂ S_snd exclG badRows badCols r_0 r_t u k_star yx.1 yx.2)).card ≤
      (11 * B + 4 * S_snd.card + 2) * 2 ^ D := by
  classical
  rw [Finset.filter_congr_decidable]
  let V := Fin D → ZMod 2
  let s := cosetStepCount r_0.1 r_t.1 u.1 k_star
  let eId : (V × V) ≃ V × V := Equiv.refl _
  let eSwap : (V × V) ≃ V × V := Equiv.prodComm V V
  let eX_XY : (V × V) ≃ V × V :=
    { toFun := fun ⟨y, x⟩ ↦ (x, x + y)
      invFun := fun ⟨x, z⟩ ↦ (x + z, x)
      left_inv := fun ⟨y, x⟩ ↦ Prod.ext (elemTwo_add_cancel_left y x) rfl
      right_inv := fun ⟨x, z⟩ ↦ Prod.ext rfl (elemTwo_add_cancel_left z x) }
  let exUnit (e : (V × V) ≃ V × V) : (V × V) ≃ (Unit × V) × V :=
    e.trans
      { toFun := fun ab ↦ (((), ab.1), ab.2)
        invFun := fun p ↦ (p.1.2, p.2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨(), _⟩, _⟩ ↦ rfl }
  let exEven : (V × V) ≃ (Unit × V) × V :=
    exUnit
      { toFun := fun ⟨y, x⟩ ↦ (x + (y + u.2), u.2 + x)
        invFun := fun ⟨r2, c2⟩ ↦ (r2 + c2, u.2 + c2)
        left_inv := fun ⟨y, x⟩ ↦ Prod.ext
          (by
            calc x + (y + u.2) + (u.2 + x) = y + (x + x) + (u.2 + u.2) := by abel
              _ = y := by rw [elemTwo_add_self, elemTwo_add_self, add_zero, add_zero])
          (elemTwo_add_cancel_left x u.2)
        right_inv := fun ⟨r2, c2⟩ ↦ Prod.ext
          (by
            calc u.2 + c2 + (r2 + c2 + u.2) = r2 + (u.2 + u.2) + (c2 + c2) := by abel
              _ = r2 := by rw [elemTwo_add_self, elemTwo_add_self, add_zero, add_zero])
          (elemTwo_add_cancel_left c2 u.2) }
  let exOdd : (V × V) ≃ (Unit × V) × V := exUnit eX_XY
  have hinj_Rp : ∀ (p : ℕ) (y : V),
      Function.Injective (fun x : V ↦ cosetStepRow (r_0.1, x) u (k_star, y) p) := by
    intro p y x₁ x₂ heq
    dsimp only at heq
    rw [cosetStepRow_def, cosetStepRow_def] at heq
    exact (Prod.mk.inj (add_right_cancel heq)).2
  have b_eq1 := pullback_eq_card_le eId (fun _ ↦ r_0.2)
  have b_eq2 : (Finset.univ.filter (fun yx : V × V ↦
      (cosetStepRow (r_0.1, yx.2) u (k_star, yx.1) s).2 = r_t.2)).card ≤ 1 * Fintype.card V := by
    refine card_pullback_fiber_le eId (fun y x ↦
      (cosetStepRow (r_0.1, x) u (k_star, y) s).2 = r_t.2) (M := 1) fun y ↦ ?_
    simpa only [Finset.mem_singleton] using (card_filter_inj_mem
      (f := fun x : V ↦ (cosetStepRow (r_0.1, x) u (k_star, y) s).2)
      (fun x₁ x₂ h ↦ by
        dsimp only at h
        rw [cosetStepRow_snd_eq, cosetStepRow_snd_eq] at h
        split_ifs at h; exacts [add_right_cancel h, h])
      ({r_t.2} : Finset V)).trans (Finset.card_singleton r_t.2).le
  have b_r1 := pullback_mem_finset_card_le eId (g := fun _ x ↦ (r_0.1, x))
    (fun _ _ _ h ↦ (Prod.mk.inj h).2) (fun _ ↦ badRows) (fun _ ↦ hexcl.1)
  have b_r2 := pullback_mem_finset_card_le eId
    (g := fun y x ↦ cosetStepRow (r_0.1, x) u (k_star, y) s)
    (hinj_Rp s) (fun _ ↦ badRows) (fun _ ↦ hexcl.1)
  have b_c1 := pullback_mem_finset_card_le eId (g := fun _ x ↦ u - (r_0.1, x))
    (fun _ _ _ h ↦ by dsimp only at h; exact (Prod.mk.inj (sub_right_injective h)).2)
    (fun _ ↦ badCols) (fun _ ↦ hexcl.2.1)
  have b_c2 := pullback_mem_finset_card_le eId (g := fun y x ↦ (k_star, y) - (r_0.1, x))
    (fun _ _ _ h ↦ by dsimp only at h; exact (Prod.mk.inj (sub_right_injective h)).2)
    (fun _ ↦ badCols) (fun _ ↦ hexcl.2.1)
  have b_c3 := pullback_mem_finset_card_le eId
    (g := fun y x ↦ u - cosetStepRow (r_0.1, x) u (k_star, y) s)
    (fun y _ _ h ↦ by dsimp only at h; exact hinj_Rp s y (sub_right_injective h))
    (fun _ ↦ badCols) (fun _ ↦ hexcl.2.1)
  have b_c4 := pullback_mem_finset_card_le eId
    (g := fun y x ↦ (k_star, y) - cosetStepRow (r_0.1, x) u (k_star, y) s)
    (fun y _ _ h ↦ by dsimp only at h; exact hinj_Rp s y (sub_right_injective h))
    (fun _ ↦ badCols) (fun _ ↦ hexcl.2.1)
  have b_s1 := pullback_mem_finset_card_le eId (g := fun _ x ↦ (u.2 + x) - φ₂ x)
    (fun _ x₁ x₂ heq ↦ injective_diag_sub_ortho hφ₂ 0 u.2 (by
      dsimp only at heq ⊢
      rwa [add_zero, add_zero, add_comm x₁ u.2, add_comm x₂ u.2]))
    (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s2 := pullback_mem_finset_card_le eSwap
    (g := fun x y ↦ (u.2 + x) - φ₂ (x + (y + u.2)))
    (fun _ _ _ h ↦ add_right_cancel (add_left_cancel (hφ₂.1.injective (sub_right_injective h))))
    (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s3 := pullback_mem_finset_card_le eX_XY
    (g := fun _ z ↦ z - φ₂ (z + u.2))
    (fun _ z₁ z₂ heq ↦ injective_diag_sub_ortho hφ₂ u.2 0 (by
      dsimp only at heq ⊢
      rwa [add_zero, add_zero]))
    (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s4 := pullback_mem_finset_card_le eSwap
    (g := fun x y ↦ (x + y) - φ₂ x)
    (fun _ _ _ h ↦ add_left_cancel (sub_left_injective h))
    (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_ex_st := card_pullback_exclG_le hexcl exOdd r_0.1 (k_star - r_0.1)
  have b_ex_uen : (Finset.univ.filter (fun yx : V × V ↦
      (cosetStepRow (r_0.1, yx.2) u (k_star, yx.1) s,
        u - cosetStepRow (r_0.1, yx.2) u (k_star, yx.1) s) ∈ exclG)).card ≤
      B * Fintype.card V :=
    card_pullback_fiber_le eId
      (fun y x ↦ (cosetStepRow (r_0.1, x) u (k_star, y) s,
        u - cosetStepRow (r_0.1, x) u (k_star, y) s) ∈ exclG) (M := B) fun y ↦
      (card_filter_inj_pred (hinj_Rp s y) (fun r ↦ (r, u - r) ∈ exclG)).trans
        (hexcl.2.2.2.2.2 u hu_good)
  have b_ex_sen : (Finset.univ.filter (fun yx : V × V ↦
      (cosetStepRow (r_0.1, yx.2) u (k_star, yx.1) s,
        (k_star, yx.1) - cosetStepRow (r_0.1, yx.2) u (k_star, yx.1) s) ∈ exclG)).card ≤
      2 * B * 2 ^ D * Fintype.card Unit := by
    have hRen1 : ∀ y x : V, (cosetStepRow (r_0.1, x) u (k_star, y) s).1 = r_t.1 :=
      fun _ _ ↦ cosetStepRow_fst_target hm hu_fst
    by_cases hso : s % 2 = 1
    · have hb := card_pullback_exclG_le hexcl exEven r_t.1 (k_star - r_t.1)
      refine card_filter_mono hb (fun ⟨y, x⟩ hm_ex ↦ ?_) le_rfl
      have hs2 := cosetStepRow_snd_odd r_0.1 x u k_star y hso
      have hcell : (cosetStepRow (r_0.1, x) u (k_star, y) s,
          (k_star, y) - cosetStepRow (r_0.1, x) u (k_star, y) s) =
          ((r_t.1, x + (y + u.2)), (k_star - r_t.1, u.2 + x)) :=
        Prod.ext (Prod.ext (hRen1 y x) hs2) (Prod.ext (by rw [Prod.fst_sub, hRen1]) (by
          rw [Prod.snd_sub, hs2, elemTwo_sub_eq_add]
          calc y + (x + (y + u.2)) = (y + y) + (u.2 + x) := by abel
            _ = u.2 + x := by rw [elemTwo_add_self, zero_add]))
      change ((r_t.1, x + (y + u.2)), (k_star - r_t.1, u.2 + x)) ∈ exclG
      dsimp only at hm_ex
      rwa [← hcell]
    · have hb := card_pullback_exclG_le hexcl exOdd r_t.1 (k_star - r_t.1)
      refine card_filter_mono hb (fun ⟨y, x⟩ hm_ex ↦ ?_) le_rfl
      have hs2 := cosetStepRow_snd_even r_0.1 x u k_star y hso
      have hcell : (cosetStepRow (r_0.1, x) u (k_star, y) s,
          (k_star, y) - cosetStepRow (r_0.1, x) u (k_star, y) s) =
          ((r_t.1, x), (k_star - r_t.1, x + y)) :=
        Prod.ext (Prod.ext (hRen1 y x) hs2) (Prod.ext (by rw [Prod.fst_sub, hRen1])
          (by rw [Prod.snd_sub, hs2, elemTwo_sub_eq_add, add_comm y x]))
      change ((r_t.1, x), (k_star - r_t.1, x + y)) ∈ exclG
      dsimp only at hm_ex
      rwa [← hcell]
  have hG1 := card_filter_or_bound b_eq1 (card_filter_or_bound b_eq2 (card_filter_or_bound b_r1
    (card_filter_or_bound b_r2 (card_filter_or_bound b_c1 (card_filter_or_bound b_c2
      (card_filter_or_bound b_c3 b_c4))))))
  have hG2 := card_filter_or_bound b_s1 (card_filter_or_bound b_s2
    (card_filter_or_bound b_s3 b_s4))
  have hG3 := card_filter_or_bound b_ex_st (card_filter_or_bound b_ex_uen b_ex_sen)
  have h123 := card_filter_or_bound hG1 (card_filter_or_bound hG2 hG3)
  refine card_filter_mono h123 (fun ⟨y, x⟩ hnot ↦ ?_) ?_
  · by_contra hnone; push Not at hnone
    rcases hnone with ⟨⟨he1, he2, hr1, hr2, hc1, hc2, hc3, hc4⟩,
      ⟨hs1, hs2, hs3, hs4⟩, ⟨hex1, hex2, hex3⟩⟩
    apply hnot
    refine ⟨he1, he2, hr1, hr2, hc1, hc2, hc3, hc4, ⟨hs1, hs2, hs3, hs4⟩, ⟨?_, hex2, hex3⟩⟩
    have hp : (k_star, y) - (r_0.1, x) = (k_star - r_0.1, x + y) :=
      Prod.ext rfl ((elemTwo_sub_eq_add y x).trans (add_comm y x))
    rwa [hp]
  · simp only [V, card_vec_elemTwo, Fintype.card_unique, mul_one]
    exact le_of_eq (by ring)

private lemma card_not_halfStepSteps_le {m D t k B : ℕ} [NeZero m]
    (hm : Nat.Prime m)
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    {r_0 r_t u : ZMod m × (Fin D → ZMod 2)} {k_star : ZMod m}
    (hu_good : u ∉ badSyms)
    [DecidablePred (fun yx : (Fin D → ZMod 2) × (Fin D → ZMod 2) ↦
      ¬ halfStepSteps exclG A r_0 r_t u k_star yx.1 yx.2)] :
    (Finset.univ.filter (fun yx : (Fin D → ZMod 2) × (Fin D → ZMod 2) ↦
      ¬ halfStepSteps exclG A r_0 r_t u k_star yx.1 yx.2)).card ≤
      (3 * m * B + 2 * m * k) * 2 ^ D := by
  classical
  rw [Finset.filter_congr_decidable]
  let V := Fin D → ZMod 2
  let s := cosetStepCount r_0.1 r_t.1 u.1 k_star
  have hs_lt : s < m := cosetStepCount_lt hm r_0.1 r_t.1 u.1 k_star
  let eId : (V × V) ≃ V × V := Equiv.refl _
  let eSwap : (V × V) ≃ V × V := Equiv.prodComm V V
  let eXY_Y : (V × V) ≃ V × V :=
    { toFun := fun ⟨y, x⟩ ↦ (x + y, y)
      invFun := fun ⟨z, y⟩ ↦ (y, z + y)
      left_inv := fun ⟨y, x⟩ ↦ Prod.ext rfl (elemTwo_add_cancel_right x y)
      right_inv := fun ⟨z, y⟩ ↦ Prod.ext (elemTwo_add_cancel_right z y) rfl }
  let eX_XY : (V × V) ≃ V × V :=
    { toFun := fun ⟨y, x⟩ ↦ (x, x + y)
      invFun := fun ⟨x, z⟩ ↦ (x + z, x)
      left_inv := fun ⟨y, x⟩ ↦ Prod.ext (elemTwo_add_cancel_left y x) rfl
      right_inv := fun ⟨x, z⟩ ↦ Prod.ext rfl (elemTwo_add_cancel_left z x) }
  let exUnit (e : (V × V) ≃ V × V) : (V × V) ≃ (Unit × V) × V :=
    e.trans
      { toFun := fun ab ↦ (((), ab.1), ab.2)
        invFun := fun p ↦ (p.1.2, p.2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨(), _⟩, _⟩ ↦ rfl }
  let exEven : (V × V) ≃ (Unit × V) × V :=
    exUnit
      { toFun := fun ⟨y, x⟩ ↦ (x + (y + u.2), u.2 + x)
        invFun := fun ⟨r2, c2⟩ ↦ (r2 + c2, u.2 + c2)
        left_inv := fun ⟨y, x⟩ ↦ Prod.ext
          (by
            calc x + (y + u.2) + (u.2 + x) = y + (x + x) + (u.2 + u.2) := by abel
              _ = y := by rw [elemTwo_add_self, elemTwo_add_self, add_zero, add_zero])
          (elemTwo_add_cancel_left x u.2)
        right_inv := fun ⟨r2, c2⟩ ↦ Prod.ext
          (by
            calc u.2 + c2 + (r2 + c2 + u.2) = r2 + (u.2 + u.2) + (c2 + c2) := by abel
              _ = r2 := by rw [elemTwo_add_self, elemTwo_add_self, add_zero, add_zero])
          (elemTwo_add_cancel_left c2 u.2) }
  let exOdd : (V × V) ≃ (Unit × V) × V := exUnit eX_XY
  have hinj_Rp : ∀ (p : ℕ) (y : V),
      Function.Injective (fun x : V ↦ cosetStepRow (r_0.1, x) u (k_star, y) p) := by
    intro p y x₁ x₂ heq
    dsimp only at heq
    rw [cosetStepRow_def, cosetStepRow_def] at heq
    exact (Prod.mk.inj (add_right_cancel heq)).2
  let stepBad (q : Fin s) (yx : V × V) : Prop :=
    ¬ ((cosetStepRow (r_0.1, yx.2) u (k_star, yx.1) q.val,
          u - cosetStepRow (r_0.1, yx.2) u (k_star, yx.1) q.val) ∉ exclG ∧
        (cosetStepRow (r_0.1, yx.2) u (k_star, yx.1) (q.val + 1),
          u - cosetStepRow (r_0.1, yx.2) u (k_star, yx.1) q.val) ∉ exclG ∧
        Sum.inl (k_star, yx.1) ∉ A
          (Sum.inl (cosetStepRow (r_0.1, yx.2) u (k_star, yx.1) q.val))
          (Sum.inl (u - cosetStepRow (r_0.1, yx.2) u (k_star, yx.1) q.val)) ∧
        Sum.inl u ∉ A
          (Sum.inl (cosetStepRow (r_0.1, yx.2) u (k_star, yx.1) (q.val + 1)))
          (Sum.inl (u - cosetStepRow (r_0.1, yx.2) u (k_star, yx.1) q.val)))
  have hG4 : (Finset.univ.filter (fun yx : V × V ↦ ∃ q : Fin s, stepBad q yx)).card ≤
      m * ((3 * B + 2 * k) * 2 ^ D) := by
    refine (card_filter_exists_fin_le s stepBad fun q ↦ ?_).trans
      (Nat.mul_le_mul_right _ (Nat.le_of_lt hs_lt))
    let iq : ZMod m := (cosetStepRow (r_0.1, (0 : V)) u (k_star, (0 : V)) q.val).1
    let iq1 : ZMod m := (cosetStepRow (r_0.1, (0 : V)) u (k_star, (0 : V)) (q.val + 1)).1
    have hRq_fst : ∀ p : ℕ, ∀ y x : V,
        (cosetStepRow (r_0.1, x) u (k_star, y) p).1 =
          (cosetStepRow (r_0.1, (0 : V)) u (k_star, (0 : V)) p).1 := by
      intro p y x
      induction p with
      | zero => rfl
      | succ p ih =>
        have hl : (cosetStepRow (r_0.1, x) u (k_star, y) (p + 1)).1 =
            (cosetStepRow (r_0.1, x) u (k_star, y) p).1 + (k_star - u.1) := by
          rw [cosetStepRow_def, succ_nsmul, ← add_assoc, ← cosetStepRow_def]
          rfl
        have hr : (cosetStepRow (r_0.1, (0 : V)) u (k_star, (0 : V)) (p + 1)).1 =
            (cosetStepRow (r_0.1, (0 : V)) u (k_star, (0 : V)) p).1 + (k_star - u.1) := by
          rw [cosetStepRow_def, succ_nsmul, ← add_assoc, ← cosetStepRow_def]
          rfl
        rw [hl, hr, ih]
    have st1 : (Finset.univ.filter (fun yx : V × V ↦
        (cosetStepRow (r_0.1, yx.2) u (k_star, yx.1) q.val,
          u - cosetStepRow (r_0.1, yx.2) u (k_star, yx.1) q.val) ∈ exclG)).card ≤
        B * Fintype.card V :=
      card_pullback_fiber_le eId
        (fun y x ↦ (cosetStepRow (r_0.1, x) u (k_star, y) q.val,
          u - cosetStepRow (r_0.1, x) u (k_star, y) q.val) ∈ exclG) (M := B) fun y ↦
        (card_filter_inj_pred (hinj_Rp q.val y) (fun r ↦ (r, u - r) ∈ exclG)).trans
          (hexcl.2.2.2.2.2 u hu_good)
    by_cases hqo : q.val % 2 = 1
    · have hq1e : (q.val + 1) % 2 ≠ 1 := by omega
      have hRq_eq : ∀ y x : V,
          cosetStepRow (r_0.1, x) u (k_star, y) q.val = (iq, (x + y) + u.2) := fun y x ↦
        Prod.ext (hRq_fst q.val y x) (by rw [cosetStepRow_snd_odd _ _ _ _ _ hqo, add_assoc])
      have hCq_eq : ∀ y x : V,
          u - cosetStepRow (r_0.1, x) u (k_star, y) q.val = (u.1 - iq, x + y) := fun y x ↦
        Prod.ext (by rw [Prod.fst_sub, hRq_fst q.val y x]) (by
          rw [Prod.snd_sub, cosetStepRow_snd_odd _ _ _ _ _ hqo, elemTwo_sub_eq_add]
          calc u.2 + (x + (y + u.2)) = (u.2 + u.2) + (x + y) := by abel
            _ = x + y := by rw [elemTwo_add_self, zero_add])
      have hRq1_eq : ∀ y x : V,
          cosetStepRow (r_0.1, x) u (k_star, y) (q.val + 1) = (iq1, x) := fun y x ↦
        Prod.ext (hRq_fst (q.val + 1) y x) (cosetStepRow_snd_even _ _ _ _ _ hq1e)
      have st2 := card_pullback_exclG_le hexcl exOdd iq1 (u.1 - iq)
      have st3 := pullback_avoid_cell_card_le hA eXY_Y
        (fun z ↦ (iq, z + u.2)) (fun z ↦ (u.1 - iq, z)) (fun _ ↦ k_star) (fun _ ↦ 0)
      have st4 := pullback_avoid_colSym_card_le hA eXY_Y
        (fun z ↦ (u.1 - iq, z)) (fun _ ↦ u) (fun _ ↦ iq1) (fun z ↦ z)
      have st_all := card_filter_or_bound st1
        (card_filter_or_bound st2 (card_filter_or_bound st3 st4))
      refine card_filter_mono st_all (fun ⟨y, x⟩ hnot ↦ ?_) ?_
      · by_contra hnone; push Not at hnone
        rcases hnone with ⟨h1, h2, h3, h4⟩
        apply hnot
        refine ⟨h1, ?_, ?_, ?_⟩
        · rw [hCq_eq, hRq1_eq]; exact h2
        · rw [hCq_eq, hRq_eq]; dsimp only [eXY_Y] at h3; rwa [add_zero] at h3
        · rw [hCq_eq, hRq1_eq]
          have hrow_eq : (iq1, y + (x + y)) = (iq1, x) :=
            congrArg (Prod.mk iq1) ((add_comm y (x + y)).trans (elemTwo_add_cancel_right x y))
          rw [← hrow_eq]
          exact h4
      · dsimp only [V]
        rw [card_vec_elemTwo, Fintype.card_unique, mul_one]
        exact le_of_eq (by ring)
    · have hq1o : (q.val + 1) % 2 = 1 := by omega
      have hRq_eq : ∀ y x : V,
          cosetStepRow (r_0.1, x) u (k_star, y) q.val = (iq, x) := fun y x ↦
        Prod.ext (hRq_fst q.val y x) (cosetStepRow_snd_even _ _ _ _ _ hqo)
      have hCq_eq : ∀ y x : V,
          u - cosetStepRow (r_0.1, x) u (k_star, y) q.val = (u.1 - iq, u.2 + x) := fun y x ↦
        Prod.ext (by rw [Prod.fst_sub, hRq_fst q.val y x])
          (by rw [Prod.snd_sub, cosetStepRow_snd_even _ _ _ _ _ hqo, elemTwo_sub_eq_add])
      have hRq1_eq : ∀ y x : V,
          cosetStepRow (r_0.1, x) u (k_star, y) (q.val + 1) = (iq1, x + (y + u.2)) := fun y x ↦
        Prod.ext (hRq_fst (q.val + 1) y x) (cosetStepRow_snd_odd _ _ _ _ _ hq1o)
      have st2 := card_pullback_exclG_le hexcl exEven iq1 (u.1 - iq)
      have st3 := pullback_avoid_cell_card_le hA eSwap
        (fun x ↦ (iq, x)) (fun x ↦ (u.1 - iq, u.2 + x)) (fun _ ↦ k_star) (fun _ ↦ 0)
      have st4 := pullback_avoid_colSym_card_le hA eSwap
        (fun x ↦ (u.1 - iq, u.2 + x)) (fun _ ↦ u) (fun _ ↦ iq1) (fun x ↦ x + u.2)
      have st_all := card_filter_or_bound st1
        (card_filter_or_bound st2 (card_filter_or_bound st3 st4))
      refine card_filter_mono st_all (fun ⟨y, x⟩ hnot ↦ ?_) ?_
      · by_contra hnone; push Not at hnone
        rcases hnone with ⟨h1, h2, h3, h4⟩
        apply hnot
        refine ⟨h1, ?_, ?_, ?_⟩
        · rw [hCq_eq, hRq1_eq]; exact h2
        · rw [hCq_eq, hRq_eq]; dsimp only [eSwap] at h3; rwa [add_zero] at h3
        · rw [hCq_eq, hRq1_eq]
          have hrow_eq : (iq1, y + (x + u.2)) = (iq1, x + (y + u.2)) :=
            congrArg (Prod.mk iq1) (by abel)
          rw [← hrow_eq]
          exact h4
      · dsimp only [V]
        rw [card_vec_elemTwo, Fintype.card_unique, mul_one]
        exact le_of_eq (by ring)
  refine card_filter_mono hG4 (fun ⟨y, x⟩ hnot ↦ ?_) (le_of_eq (by ring))
  by_contra hnone
  apply hnot; intro q; by_contra hq
  exact hnone ⟨q, hq⟩

private lemma card_not_halfStepComb_le {m D t k B : ℕ} [NeZero m]
    (hm : Nat.Prime m)
    {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)} (hφ₂ : IsAddOrthomorphism φ₂)
    (S_snd : Finset (Fin D → ZMod 2))
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    {r_0 r_t u : ZMod m × (Fin D → ZMod 2)} {k_star : ZMod m}
    (hu_fst : u.1 ≠ k_star) (hu_good : u ∉ badSyms)
    [DecidablePred (fun yx : (Fin D → ZMod 2) × (Fin D → ZMod 2) ↦
      ¬ halfStepComb φ₂ S_snd exclG badRows badCols A r_0 r_t u k_star yx.1 yx.2)] :
    (Finset.univ.filter (fun yx : (Fin D → ZMod 2) × (Fin D → ZMod 2) ↦
      ¬ halfStepComb φ₂ S_snd exclG badRows badCols A r_0 r_t u k_star yx.1 yx.2)).card ≤
      ((3 * m + 11) * B + 4 * S_snd.card + 2 * m * k + 2) * 2 ^ D := by
  classical
  rw [Finset.filter_congr_decidable]
  have h1 := card_not_halfStepHead_le hm hφ₂ S_snd hexcl (r_0 := r_0) (r_t := r_t) hu_fst hu_good
  have h2 := card_not_halfStepSteps_le hm hexcl hA (r_0 := r_0) (r_t := r_t) (k_star := k_star)
    hu_good
  have h12 := card_filter_or_bound h1 h2
  refine card_filter_mono h12 (fun ⟨y, x⟩ hnot ↦ ?_) (by ring_nf; exact le_rfl)
  by_contra hnone; push Not at hnone
  exact hnot ⟨hnone.1, hnone.2⟩

/-- **Unified Two-Row Prolonged Swap Router**: on `G = ZMod m × (Fin D → ZMod 2)` with `30 ≤ D`,
`Odd m`, `m = 1 ∨ (Nat.Prime m ∧ 521 ≤ m ∧ m ≤ 1021)`, `24 * S_snd.card ≤ 2 ^ D`, and
`2000000 * (B + k + 15000) ≤ 2 ^ D`, for any `r_a, r_b, a, b : G` whose endpoints are good and clean
whenever `a ≠ b`, there exists a valid column-swap list of length at most
`routedTwoRowSwapBound m = 6 * m + 250` exchanging `a` and `b` between `r_a` and `r_b`. -/
theorem exists_routed_twoRowSwap {m D t k B : ℕ} [NeZero m]
    (hD : 30 ≤ D) (hodd : Odd m)
    (hm_cases : m = 1 ∨ (Nat.Prime m ∧ 521 ≤ m ∧ m ≤ 1021))
    {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)} (hφ₂ : IsAddOrthomorphism φ₂)
    (S_snd : Finset (Fin D → ZMod 2)) (hS_snd : 24 * S_snd.card ≤ 2 ^ D)
    {M : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    {allowed : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))}
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    (hclean : ∀ r c, (r, c) ∉ exclG → c.2 - φ₂ r.2 ∉ S_snd → IsCleanAddCell M allowed r c)
    (hslack : 2000000 * (B + k + 15000) ≤ 2 ^ D)
    (r_a r_b a b : ZMod m × (Fin D → ZMod 2))
    (h_end : a ≠ b →
      r_a ≠ r_b ∧ r_a ∉ badRows ∧ r_b ∉ badRows ∧
      a - r_a ∉ badCols ∧ b - r_b ∉ badCols ∧
      a ∉ badSyms ∧ b ∉ badSyms ∧
      IsCleanAddCell M allowed r_a (a - r_a) ∧ IsCleanAddCell M allowed r_b (b - r_b)) :
    ∃ sw, sw.length ≤ routedTwoRowSwapBound m ∧
      ValidColSwapList M A allowed (Sum.inl r_a) (Sum.inl r_b) (Sum.inl a) (Sum.inl b) sw := by
  classical
  by_cases hab : a = b
  · subst hab
    exact ⟨[], Nat.zero_le _, ValidColSwapList.nil _ _ _ _ _ _⟩
  obtain ⟨hr_ne, hra_good, hrb_good, hca_good, hcb_good, ha_good, hb_good, hca_clean, hcb_clean⟩ :=
    h_end hab
  have hD11 : 11 ≤ D := by omega
  have hslack_500 : 500 * (B + k + 26) ≤ 2 ^ D :=
    (Nat.mul_le_mul (by decide : 500 ≤ 2000000)
      (by omega : B + k + 26 ≤ B + k + 15000)).trans hslack
  rcases hm_cases with hm1 | ⟨hm, hm521, hm1021⟩
  · subst hm1
    obtain ⟨sw, hlen, hval⟩ := exists_routed_sameRowSameSym hD11 hφ₂ S_snd hS_snd hA hexcl hclean
      hslack_500 (Subsingleton.elim r_a.1 r_b.1) (Subsingleton.elim a.1 b.1) hr_ne
      hra_good hrb_good hca_good hcb_good ha_good hb_good hca_clean hcb_clean
    exact ⟨sw, by simp [routedTwoRowSwapBound]; omega, hval⟩
  · by_cases hr_fst : r_a.1 = r_b.1
    · by_cases hs_fst : a.1 = b.1
      · obtain ⟨sw, hlen, hval⟩ := exists_routed_sameRowSameSym hD11 hφ₂ S_snd hS_snd hA hexcl
          hclean hslack_500 hr_fst hs_fst hr_ne hra_good hrb_good hca_good hcb_good
          ha_good hb_good hca_clean hcb_clean
        exact ⟨sw, by simp [routedTwoRowSwapBound]; omega, hval⟩
      · have hslack_L2 : (1000 * m + 600) * (B + k + 1) + 40000 ≤ 2 ^ D := by
          calc (1000 * m + 600) * (B + k + 1) + 40000
              ≤ 1022000 * (B + k + 15000) + 40000 :=
                Nat.add_le_add_right
                  (Nat.mul_le_mul (by omega) (by omega)) 40000
            _ ≤ 1022000 * (B + k + 15000) + 978000 * (B + k + 15000) :=
                Nat.add_le_add_left
                  (le_trans (by decide : 40000 ≤ 978000 * 15000)
                    (Nat.mul_le_mul_left 978000 (by omega))) _
            _ = 2000000 * (B + k + 15000) := by ring
            _ ≤ 2 ^ D := hslack
        obtain ⟨sw, hlen, hval⟩ := exists_routed_sameRowDiffSym hm hodd hD11 hφ₂ S_snd hS_snd hA
          hexcl hclean hslack_L2 hr_fst hs_fst hr_ne hra_good hrb_good hca_good hcb_good
          ha_good hb_good hca_clean hcb_clean
        rw [routedDiffSymSwapBound_eq] at hlen
        exact ⟨sw, by simp [routedTwoRowSwapBound]; omega, hval⟩
    · let V := Fin D → ZMod 2
      let Q := 2 ^ D
      have hQ : Fintype.card V = Q := card_vec_elemTwo D
      have hQ30 : 1073741824 ≤ Q := Nat.pow_le_pow_right (n := 2) (by omega) hD
      let candK : Finset (ZMod m) := {0, 1, 2}
      have h01 : (0 : ZMod m) ≠ 1 := by
        intro h; have := congrArg ZMod.val h
        simp [ZMod.val_one'' (by omega : m ≠ 1)] at this
      have h02 : (0 : ZMod m) ≠ 2 := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_zero, show (2 : ZMod m) = ((2 : ℕ) : ZMod m) by rfl,
          ZMod.val_natCast_of_lt (by omega : 2 < m)] at hv
        omega
      have h12 : (1 : ZMod m) ≠ 2 := by
        intro h; have := congrArg ZMod.val h
        have h1 : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega)
        have h2 : (2 : ZMod m).val = 2 := by
          simpa using ZMod.val_natCast_of_lt (by omega : 2 < m)
        omega
      have hcand3 : candK.card = 3 := by
        dsimp [candK]
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
            Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
      obtain ⟨k_star, hk_mem⟩ := Finset.nonempty_of_ne_empty (s := candK \ {a.1, b.1})
        (fun hemp ↦ by
          have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          have hab2 : ({a.1, b.1} : Finset (ZMod m)).card ≤ 2 :=
            (Finset.card_insert_le _ _).trans (by simp)
          omega)
      have hk_not : k_star ∉ ({a.1, b.1} : Finset (ZMod m)) := (Finset.mem_sdiff.mp hk_mem).2
      have ha_ne_k : a.1 ≠ k_star := fun h ↦ hk_not (by simp [h])
      have hb_ne_k : b.1 ≠ k_star := fun h ↦ hk_not (by simp [h])
      let BadA (y x : V) : Prop :=
        ¬ halfStepComb φ₂ S_snd exclG badRows badCols A r_a r_b a k_star y x
      let BadB (y x : V) : Prop :=
        ¬ halfStepComb φ₂ S_snd exclG badRows badCols A r_b r_a b k_star y x
      have hcardA := card_not_halfStepComb_le hm hφ₂ S_snd hexcl hA
        (r_0 := r_a) (r_t := r_b) ha_ne_k ha_good
      have hcardB := card_not_halfStepComb_le hm hφ₂ S_snd hexcl hA
        (r_0 := r_b) (r_t := r_a) hb_ne_k hb_good
      let failA := Finset.univ.filter (fun y : V ↦ Q ≤ (Finset.univ.filter (BadA y)).card)
      let heavyB := Finset.univ.filter (fun y : V ↦ (Q / 2) ≤ (Finset.univ.filter (BadB y)).card)
      have hC_bound : (3 * m + 11) * B + 4 * S_snd.card + 2 * m * k + 2 ≤ Q / 4 := by
        have hmB : (3 * m + 11) * B + 2 * m * k + 2 ≤ 3100 * (B + k + 15000) := by
          have h3m : 3 * m + 11 ≤ 3100 := by omega
          have h2m : 2 * m ≤ 3100 := by omega
          calc (3 * m + 11) * B + 2 * m * k + 2
              ≤ 3100 * B + 3100 * k + 3100 * 15000 :=
                Nat.add_le_add (Nat.add_le_add
                  (Nat.mul_le_mul_right B h3m)
                  (Nat.mul_le_mul_right k h2m)) (by decide)
            _ = 3100 * (B + k + 15000) := by ring
        have h4_hmB : 4 * ((3 * m + 11) * B + 2 * m * k + 2) ≤ 2000000 * (B + k + 15000) :=
          (Nat.mul_le_mul_left 4 hmB).trans
            (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide))
        have h24S : 24 * S_snd.card ≤ Q := hS_snd
        have h2M : 2000000 * (B + k + 15000) ≤ Q := hslack
        omega
      have hfailA : failA.card ≤ Q / 4 := by
        have hm_f := (card_heavy_fst_mul_le BadA Q).trans hcardA
        exact Nat.le_of_mul_le_mul_right
          (hm_f.trans (Nat.mul_le_mul_right Q hC_bound)) (by omega : 0 < Q)
      have hheavyB : heavyB.card ≤ Q / 2 := by
        have hm_h := (card_heavy_fst_mul_le BadB (Q / 2)).trans hcardB
        have hQ2 : 2 * (Q / 2) = Q := by
          have : D = (D - 1) + 1 := by omega
          change 2 * (2 ^ D / 2) = 2 ^ D
          rw [this, Nat.pow_add]; omega
        have hmul2 : heavyB.card * (Q / 2) ≤ (Q / 2) * (Q / 2) := by
          calc heavyB.card * (Q / 2)
              ≤ (Q / 4) * Q := hm_h.trans (Nat.mul_le_mul_right Q hC_bound)
            _ = (Q / 4) * (2 * (Q / 2)) := by rw [hQ2]
            _ = (2 * (Q / 4)) * (Q / 2) := by ring
            _ ≤ (Q / 2) * (Q / 2) := Nat.mul_le_mul_right (Q / 2) (by omega)
        exact Nat.le_of_mul_le_mul_right hmul2 (by omega)
      let badY0 (y : V) : Prop :=
        (k_star, y) ∈ badSyms ∨ (k_star, y) - r_a ∈ badCols ∨ (k_star, y) - r_b ∈ badCols ∨
        (r_a, (k_star, y) - r_a) ∈ exclG ∨ (r_b, (k_star, y) - r_b) ∈ exclG ∨
        ((k_star, y) - r_a).2 - φ₂ r_a.2 ∈ S_snd ∨ ((k_star, y) - r_b).2 - φ₂ r_b.2 ∈ S_snd
      have hbadY0 : (Finset.univ.filter badY0).card < Q / 4 := by
        have y1 := (card_filter_inj_mem (f := fun y : V ↦ (k_star, y))
          (fun _ _ h ↦ (Prod.mk.inj h).2) badSyms).trans hexcl.2.2.1
        have y2 := (card_filter_inj_mem (f := fun y : V ↦ (k_star, y) - r_a)
          (fun _ _ h ↦ by dsimp only at h; exact (Prod.mk.inj (sub_left_injective h)).2)
          badCols).trans hexcl.2.1
        have y3 := (card_filter_inj_mem (f := fun y : V ↦ (k_star, y) - r_b)
          (fun _ _ h ↦ by dsimp only at h; exact (Prod.mk.inj (sub_left_injective h)).2)
          badCols).trans hexcl.2.1
        have y4 := (card_filter_inj_pred (f := fun y : V ↦ (k_star, y) - r_a)
          (fun _ _ h ↦ by dsimp only at h; exact (Prod.mk.inj (sub_left_injective h)).2)
          (fun c ↦ (r_a, c) ∈ exclG)).trans (hexcl.2.2.2.1 r_a hra_good)
        have y5 := (card_filter_inj_pred (f := fun y : V ↦ (k_star, y) - r_b)
          (fun _ _ h ↦ by dsimp only at h; exact (Prod.mk.inj (sub_left_injective h)).2)
          (fun c ↦ (r_b, c) ∈ exclG)).trans (hexcl.2.2.2.1 r_b hrb_good)
        have y6 : (Finset.univ.filter (fun y : V ↦
            ((k_star, y) - r_a).2 - φ₂ r_a.2 ∈ S_snd)).card ≤ S_snd.card :=
          card_filter_inj_mem (fun _ _ h ↦ sub_left_injective (sub_left_injective h)) S_snd
        have y7 : (Finset.univ.filter (fun y : V ↦
            ((k_star, y) - r_b).2 - φ₂ r_b.2 ∈ S_snd)).card ≤ S_snd.card :=
          card_filter_inj_mem (fun _ _ h ↦ sub_left_injective (sub_left_injective h)) S_snd
        have hy_all := card_filter_or_bound y1 (card_filter_or_bound y2 (card_filter_or_bound y3
          (card_filter_or_bound y4 (card_filter_or_bound y5 (card_filter_or_bound y6 y7)))))
        have hy_le : (Finset.univ.filter badY0).card ≤ 5 * B + 2 * S_snd.card :=
          card_filter_mono hy_all (fun _ hy ↦ hy) (by omega)
        have h20B : 20 * B + 40 < Q := by
          have hb1 : 20 * B + 40 < 2000000 * (B + k + 15000) := by
            calc 20 * B + 40
                < 20 * B + 2000000 * 15000 := Nat.add_lt_add_left (by decide) _
              _ ≤ 2000000 * B + 2000000 * k + 2000000 * 15000 :=
                  Nat.add_le_add
                    (le_trans (Nat.mul_le_mul_right B (by decide)) (Nat.le_add_right _ _)) le_rfl
              _ = 2000000 * (B + k + 15000) := by ring
          exact lt_of_lt_of_le hb1 hslack
        have h8S : 8 * S_snd.card ≤ Q := by
          have : 8 * S_snd.card ≤ 24 * S_snd.card := Nat.mul_le_mul_right _ (by decide)
          exact this.trans hS_snd
        omega
      obtain ⟨y, hy_mem⟩ := Finset.nonempty_of_ne_empty
        (s := Finset.univ \ (failA ∪ (heavyB ∪ Finset.univ.filter badY0))) (fun hemp ↦ by
          have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          have u1 := Finset.card_union_le failA (heavyB ∪ Finset.univ.filter badY0)
          have u2 := Finset.card_union_le heavyB (Finset.univ.filter badY0)
          rw [Finset.card_univ, hQ] at hle; omega)
      have hy_not := (Finset.mem_sdiff.mp hy_mem).2
      have hy_not_A : y ∉ failA := fun h ↦ hy_not (Finset.mem_union_left _ h)
      have hy_not_B : y ∉ heavyB := fun h ↦
        hy_not (Finset.mem_union_right _ (Finset.mem_union_left _ h))
      have hy0 : ¬ badY0 y := fun h ↦
        hy_not (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)))
      dsimp only [badY0] at hy0
      push Not at hy0
      rcases hy0 with ⟨hsy_sym, hsy_ca, hsy_cb, hex_sya, hex_syb, hsnd_sya, hsnd_syb⟩
      let s_y : ZMod m × V := (k_star, y)
      let protB : Finset ((ZMod m × V) × (ZMod m × V)) := {(r_b, b - r_b), (r_a, s_y - r_a)}
      let protBS : Finset (((ZMod m × V) ⊕ Fin t) × ((ZMod m × V) ⊕ Fin t)) :=
        protB.image (fun rc ↦ (Sum.inl rc.1, Sum.inl rc.2))
      have hprotB_le : protB.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      let sA := cosetStepCount r_a.1 r_b.1 a.1 k_star
      have hsA_lt : sA < m := cosetStepCount_lt hm r_a.1 r_b.1 a.1 k_star
      let hitProtA (x₁ : V) : Prop :=
        let R_st := (r_a.1, x₁)
        let R_en := cosetStepRow R_st a s_y sA
        (R_st, s_y - R_st) ∈ protB ∨ (R_en, a - R_en) ∈ protB ∨ (R_en, s_y - R_en) ∈ protB ∨
        ∃ q : Fin sA,
          (cosetStepRow R_st a s_y q.val, a - cosetStepRow R_st a s_y q.val) ∈ protB ∨
          (cosetStepRow R_st a s_y (q.val + 1), a - cosetStepRow R_st a s_y q.val) ∈ protB
      have hno_hit_of_goodA : ∀ x₁ : V, ¬ BadA y x₁ → ¬ hitProtA x₁ := by
        intro x₁ hgood hhit
        have hx₁_comb : halfStepComb φ₂ S_snd exclG badRows badCols A r_a r_b a k_star y x₁ := by
          by_contra hn; exact hgood hn
        have hx1_ne : x₁ ≠ r_a.2 := hx₁_comb.1.1
        have hRen_ne : (cosetStepRow (r_a.1, x₁) a s_y sA).2 ≠ r_b.2 := hx₁_comb.1.2.1
        have hRen_fst : (cosetStepRow (r_a.1, x₁) a s_y sA).1 = r_b.1 :=
          cosetStepRow_fst_target hm ha_ne_k
        have hrow_ne : ∀ p : ℕ, p ≤ sA →
            cosetStepRow (r_a.1, x₁) a s_y p ≠ r_a ∧ cosetStepRow (r_a.1, x₁) a s_y p ≠ r_b := by
          intro p hps
          have : Fact (Nat.Prime m) := ⟨hm⟩
          have hδ_a : k_star - a.1 ≠ 0 := sub_ne_zero.mpr ha_ne_k.symm
          have hRp_fst : ∀ r : ℕ,
              (cosetStepRow (r_a.1, x₁) a s_y r).1 = r_a.1 + (r : ZMod m) * (k_star - a.1) := by
            intro r
            induction r with
            | zero => simp
            | succ r ih =>
              rw [cosetStepRow_def, succ_nsmul, ← add_assoc, Prod.fst_add, ← cosetStepRow_def, ih]
              change r_a.1 + (r : ZMod m) * (k_star - a.1) + (k_star - a.1) =
                r_a.1 + ((r + 1 : ℕ) : ZMod m) * (k_star - a.1)
              push_cast; ring
          refine ⟨fun hp_a ↦ ?_, fun hp_b ↦ ?_⟩
          · by_cases hp0 : p = 0
            · subst hp0; exact hx1_ne (congrArg Prod.snd (by simpa using hp_a))
            · have hm0 : (p : ZMod m) * (k_star - a.1) = 0 := by
                have := congrArg Prod.fst hp_a; rw [hRp_fst p] at this
                exact add_left_cancel (this.trans (add_zero _).symm)
              have hpz := (mul_eq_zero.mp hm0).resolve_right hδ_a
              have hv := congrArg ZMod.val hpz
              simp only [ZMod.val_natCast_of_lt (lt_of_le_of_lt hps hsA_lt), ZMod.val_zero] at hv
              omega
          · by_cases hpsA : p = sA
            · subst hpsA; exact hRen_ne (congrArg Prod.snd hp_b)
            · have heq_s : (p : ZMod m) * (k_star - a.1) = (sA : ZMod m) * (k_star - a.1) := by
                have := (congrArg Prod.fst hp_b).trans hRen_fst.symm
                rw [hRp_fst p, hRp_fst sA] at this
                exact add_left_cancel this
              have hpz := mul_right_cancel₀ hδ_a heq_s
              have hv := congrArg ZMod.val hpz
              simp only [ZMod.val_natCast_of_lt (lt_of_le_of_lt hps hsA_lt),
                ZMod.val_natCast_of_lt hsA_lt] at hv
              omega
        have hnot_prot_of_row : ∀ r c, r ≠ r_a → r ≠ r_b → (r, c) ∉ protB := by
          intro r c hra hrb hm_p
          simp only [protB, Finset.mem_insert, Finset.mem_singleton] at hm_p
          rcases hm_p with h | h
          · exact hrb (Prod.mk.inj h).1
          · exact hra (Prod.mk.inj h).1
        rcases hhit with h1 | h2 | h3 | ⟨q, hq0 | hq1⟩
        · exact hnot_prot_of_row _ _ (by simpa using (hrow_ne 0 (Nat.zero_le _)).1)
            (by simpa using (hrow_ne 0 (Nat.zero_le _)).2) h1
        · exact hnot_prot_of_row _ _ (hrow_ne sA le_rfl).1 (hrow_ne sA le_rfl).2 h2
        · exact hnot_prot_of_row _ _ (hrow_ne sA le_rfl).1 (hrow_ne sA le_rfl).2 h3
        · exact hnot_prot_of_row _ _ (hrow_ne q.val (Nat.le_of_lt q.isLt)).1
            (hrow_ne q.val (Nat.le_of_lt q.isLt)).2 hq0
        · exact hnot_prot_of_row _ _ (hrow_ne (q.val + 1) q.isLt).1
            (hrow_ne (q.val + 1) q.isLt).2 hq1
      have hbadA_lt : (Finset.univ.filter (BadA y)).card < Q :=
        Nat.lt_of_not_ge fun hge ↦ hy_not_A (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hge⟩)
      obtain ⟨x₁, hx₁_mem⟩ := Finset.nonempty_of_ne_empty
        (s := Finset.univ \ Finset.univ.filter (BadA y)) (fun hemp ↦ by
          have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          rw [Finset.card_univ, hQ] at hle; omega)
      have hx₁_not_bad : ¬ BadA y x₁ := fun h ↦
        (Finset.mem_sdiff.mp hx₁_mem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, h⟩)
      have hx₁_good : halfStepComb φ₂ S_snd exclG badRows badCols A r_a r_b a k_star y x₁ := by
        by_contra hn; exact hx₁_not_bad hn
      have hx₁_noprot : ¬ hitProtA x₁ := hno_hit_of_goodA x₁ hx₁_not_bad
      have hx₁_combP :
          halfStepComb φ₂ S_snd (exclG ∪ protB) badRows badCols A r_a r_b a k_star y x₁ := by
        dsimp only [hitProtA] at hx₁_noprot
        push Not at hx₁_noprot
        rcases hx₁_noprot with ⟨hp1, hp2, hp3, hpq⟩
        obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, gx1, gx2, gx3⟩, gsteps⟩ := hx₁_good
        refine ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9,
          ⟨fun h ↦ (Finset.mem_union.mp h).elim gx1 hp1,
           fun h ↦ (Finset.mem_union.mp h).elim gx2 hp2,
           fun h ↦ (Finset.mem_union.mp h).elim gx3 hp3⟩⟩, fun q ↦ ?_⟩
        obtain ⟨hqx0, hqx1, hqa0, hqa1⟩ := gsteps q
        obtain ⟨hpq0, hpq1⟩ := hpq q
        exact ⟨fun h ↦ (Finset.mem_union.mp h).elim hqx0 hpq0,
          fun h ↦ (Finset.mem_union.mp h).elim hqx1 hpq1, hqa0, hqa1⟩
      have hclean_PA : ∀ r c, (r, c) ∉ exclG ∪ protB → c.2 - φ₂ r.2 ∉ S_snd →
          IsCleanAddCell M (allowed \ protBS) r c := by
        intro r c hnot hsnd
        have hc := hclean r c (fun h ↦ hnot (Finset.mem_union_left _ h)) hsnd
        refine ⟨Finset.mem_sdiff.mpr ⟨hc.1, fun hm_p ↦ hnot (Finset.mem_union_right _ ?_)⟩, hc.2⟩
        rcases Finset.mem_image.mp hm_p with ⟨rc', hrc', heq⟩
        have : (r, c) = rc' :=
          Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1).symm (Sum.inl.inj (Prod.mk.inj heq).2).symm
        rwa [this]
      have hca_not_pB : (Sum.inl r_a, Sum.inl (a - r_a)) ∉ protBS := by
        intro hm_p
        rcases Finset.mem_image.mp hm_p with ⟨rc', hrc', heq⟩
        have hrc_eq : rc' = (r_a, a - r_a) :=
          Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1) (Sum.inl.inj (Prod.mk.inj heq).2)
        rw [hrc_eq] at hrc'
        simp only [protB, Finset.mem_insert, Finset.mem_singleton] at hrc'
        rcases hrc' with h | h
        · exact hr_fst (congrArg Prod.fst (Prod.mk.inj h).1)
        · have hf : a.1 = s_y.1 := congrArg Prod.fst (sub_left_injective (Prod.mk.inj h).2)
          exact ha_ne_k hf
      have hsyb_not_pB : (Sum.inl r_b, Sum.inl (s_y - r_b)) ∉ protBS := by
        intro hm_p
        rcases Finset.mem_image.mp hm_p with ⟨rc', hrc', heq⟩
        have hrc_eq : rc' = (r_b, s_y - r_b) :=
          Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1) (Sum.inl.inj (Prod.mk.inj heq).2)
        rw [hrc_eq] at hrc'
        simp only [protB, Finset.mem_insert, Finset.mem_singleton] at hrc'
        rcases hrc' with h | h
        · have hf : s_y.1 = b.1 := congrArg Prod.fst (sub_left_injective (Prod.mk.inj h).2)
          exact hb_ne_k hf.symm
        · exact hr_fst (congrArg Prod.fst (Prod.mk.inj h).1).symm
      have hslack_HA :
          (1000 * m + 600) * (B + protB.card + 4 * m + 120 + k + 1) + 40000 ≤ 2 ^ D := by
        calc (1000 * m + 600) * (B + protB.card + 4 * m + 120 + k + 1) + 40000
            ≤ 1022000 * (B + k + 15000) + 40000 :=
              Nat.add_le_add_right
                (Nat.mul_le_mul (by omega) (by omega)) 40000
          _ ≤ 1022000 * (B + k + 15000) + 978000 * (B + k + 15000) :=
              Nat.add_le_add_left
                (le_trans (by decide : 40000 ≤ 978000 * 15000)
                  (Nat.mul_le_mul_left 978000 (by omega))) _
          _ = 2000000 * (B + k + 15000) := by ring
          _ ≤ 2 ^ D := hslack
      obtain ⟨swA, hlenA, hvalA⟩ := exists_sw_of_halfStepComb hm hodd hD11 hφ₂ S_snd hS_snd hA
        (hexcl.union_right protB) hclean_PA hslack_HA hr_fst ha_ne_k hra_good hrb_good
        hca_good ha_good hsy_sym hsy_cb
        ⟨Finset.mem_sdiff.mpr ⟨hca_clean.1, hca_not_pB⟩, hca_clean.2⟩
        ⟨Finset.mem_sdiff.mpr ⟨(hclean r_b (s_y - r_b) hex_syb hsnd_syb).1, hsyb_not_pB⟩,
         (hclean r_b (s_y - r_b) hex_syb hsnd_syb).2⟩
        hx₁_combP
      have hswA_card : (colSwapCellsG swA).card ≤ 6 * m + 204 :=
        (card_colSwapCellsG_le swA).trans (by omega)
      let sB := cosetStepCount r_b.1 r_a.1 b.1 k_star
      have hsB_lt : sB < m := cosetStepCount_lt hm r_b.1 r_a.1 b.1 k_star
      let hitSwA (x₂ : V) : Prop :=
        let R_st := (r_b.1, x₂)
        let R_en := cosetStepRow R_st b s_y sB
        (R_st, s_y - R_st) ∈ colSwapCellsG swA ∨
        (R_en, b - R_en) ∈ colSwapCellsG swA ∨
        (R_en, s_y - R_en) ∈ colSwapCellsG swA ∨
        ∃ q : Fin sB,
          (cosetStepRow R_st b s_y q.val, b - cosetStepRow R_st b s_y q.val) ∈
            colSwapCellsG swA ∨
          (cosetStepRow R_st b s_y (q.val + 1), b - cosetStepRow R_st b s_y q.val) ∈
            colSwapCellsG swA
      have hhitSwA_le : (Finset.univ.filter hitSwA).card ≤ (2 * m + 3) * (6 * m + 204) := by
        have hinj_st : ∀ p : ℕ, Function.Injective
            (fun x₂ : V ↦ cosetStepRow (r_b.1, x₂) b s_y p) := fun p _ _ h ↦ by
          dsimp only at h
          rw [cosetStepRow_def, cosetStepRow_def] at h
          exact (Prod.mk.inj (add_right_cancel h)).2
        have p1 := (card_filter_inj_mem (f := fun x₂ : V ↦ ((r_b.1, x₂), s_y - (r_b.1, x₂)))
          (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).1).2) (colSwapCellsG swA)).trans hswA_card
        have p2 := (card_filter_inj_mem
          (f := fun x₂ : V ↦ (cosetStepRow (r_b.1, x₂) b s_y sB,
            b - cosetStepRow (r_b.1, x₂) b s_y sB))
          (fun _ _ h ↦ hinj_st sB (Prod.mk.inj h).1) (colSwapCellsG swA)).trans hswA_card
        have p3 := (card_filter_inj_mem
          (f := fun x₂ : V ↦ (cosetStepRow (r_b.1, x₂) b s_y sB,
            s_y - cosetStepRow (r_b.1, x₂) b s_y sB))
          (fun _ _ h ↦ hinj_st sB (Prod.mk.inj h).1) (colSwapCellsG swA)).trans hswA_card
        have p4 : (Finset.univ.filter (fun x₂ : V ↦ ∃ q : Fin sB,
            (cosetStepRow (r_b.1, x₂) b s_y q.val,
              b - cosetStepRow (r_b.1, x₂) b s_y q.val) ∈ colSwapCellsG swA ∨
            (cosetStepRow (r_b.1, x₂) b s_y (q.val + 1),
              b - cosetStepRow (r_b.1, x₂) b s_y q.val) ∈ colSwapCellsG swA)).card ≤
            sB * (2 * (6 * m + 204)) := by
          refine card_filter_exists_fin_le sB _ fun q ↦ ?_
          have q0 := (card_filter_inj_mem
            (f := fun x₂ : V ↦ (cosetStepRow (r_b.1, x₂) b s_y q.val,
              b - cosetStepRow (r_b.1, x₂) b s_y q.val))
            (fun _ _ h ↦ hinj_st q.val (Prod.mk.inj h).1) (colSwapCellsG swA)).trans hswA_card
          have q1 := (card_filter_inj_mem
            (f := fun x₂ : V ↦ (cosetStepRow (r_b.1, x₂) b s_y (q.val + 1),
              b - cosetStepRow (r_b.1, x₂) b s_y q.val))
            (fun _ _ h ↦ hinj_st (q.val + 1) (Prod.mk.inj h).1) (colSwapCellsG swA)).trans hswA_card
          exact (card_filter_or_bound q0 q1).trans (le_of_eq (by ring))
        have hp_all := card_filter_or_bound p1
          (card_filter_or_bound p2 (card_filter_or_bound p3 p4))
        calc (Finset.univ.filter hitSwA).card
            ≤ (6 * m + 204) + ((6 * m + 204) + ((6 * m + 204) + sB * (2 * (6 * m + 204)))) :=
              hp_all
          _ ≤ (6 * m + 204) + ((6 * m + 204) + ((6 * m + 204) + m * (2 * (6 * m + 204)))) :=
              Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
                (Nat.mul_le_mul_right _ (Nat.le_of_lt hsB_lt)) _) _) _
          _ = (2 * m + 3) * (6 * m + 204) := by ring
      have hprod_num : (2 * m + 3) * (6 * m + 204) ≤ 13000000 :=
        (Nat.mul_le_mul (by omega : 2 * m + 3 ≤ 2 * 1021 + 3)
          (by omega : 6 * m + 204 ≤ 6 * 1021 + 204)).trans (by norm_num)
      have hbadB_lt : (Finset.univ.filter (BadB y)).card < Q / 2 :=
        Nat.lt_of_not_ge fun hge ↦ hy_not_B (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hge⟩)
      obtain ⟨x₂, hx₂_mem⟩ := Finset.nonempty_of_ne_empty
        (s := Finset.univ \ (Finset.univ.filter (BadB y) ∪ Finset.univ.filter hitSwA))
        (fun hemp ↦ by
          have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          have u1 := Finset.card_union_le (Finset.univ.filter (BadB y)) (Finset.univ.filter hitSwA)
          rw [Finset.card_univ, hQ] at hle; omega)
      have hx₂_not := (Finset.mem_sdiff.mp hx₂_mem).2
      have hx₂_good : halfStepComb φ₂ S_snd exclG badRows badCols A r_b r_a b k_star y x₂ := by
        by_contra hn
        exact hx₂_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x₂, hn⟩))
      have hx₂_nohit : ¬ hitSwA x₂ := fun h ↦
        hx₂_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x₂, h⟩))
      have hx₂_combA : halfStepComb φ₂ S_snd (exclG ∪ colSwapCellsG swA) badRows badCols A
          r_b r_a b k_star y x₂ := by
        dsimp only [hitSwA] at hx₂_nohit
        push Not at hx₂_nohit
        rcases hx₂_nohit with ⟨hp1, hp2, hp3, hpq⟩
        obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, gx1, gx2, gx3⟩, gsteps⟩ := hx₂_good
        refine ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9,
          ⟨fun h ↦ (Finset.mem_union.mp h).elim gx1 hp1,
           fun h ↦ (Finset.mem_union.mp h).elim gx2 hp2,
           fun h ↦ (Finset.mem_union.mp h).elim gx3 hp3⟩⟩, fun q ↦ ?_⟩
        obtain ⟨hqx0, hqx1, hqa0, hqa1⟩ := gsteps q
        obtain ⟨hpq0, hpq1⟩ := hpq q
        exact ⟨fun h ↦ (Finset.mem_union.mp h).elim hqx0 hpq0,
          fun h ↦ (Finset.mem_union.mp h).elim hqx1 hpq1, hqa0, hqa1⟩
      have hnot_swA_bb : (Sum.inl r_b, Sum.inl (b - r_b)) ∉ colSwapCells swA := fun hm_sw ↦
        (Finset.mem_sdiff.mp (hvalA.1 hm_sw)).2
          (Finset.mem_image.mpr ⟨(r_b, b - r_b), by simp [protB], rfl⟩)
      have hnot_swA_sya : (Sum.inl r_a, Sum.inl (s_y - r_a)) ∉ colSwapCells swA := fun hm_sw ↦
        (Finset.mem_sdiff.mp (hvalA.1 hm_sw)).2
          (Finset.mem_image.mpr ⟨(r_a, s_y - r_a), by simp [protB], rfl⟩)
      have hslack_HB :
          (1000 * m + 600) * (B + (colSwapCellsG swA).card + 4 * m + 120 + k + 1) + 40000 ≤
            2 ^ D := by
        calc (1000 * m + 600) * (B + (colSwapCellsG swA).card + 4 * m + 120 + k + 1) + 40000
            ≤ 1022000 * (B + k + 15000) + 40000 :=
              Nat.add_le_add_right
                (Nat.mul_le_mul (by omega) (by omega)) 40000
          _ ≤ 1022000 * (B + k + 15000) + 978000 * (B + k + 15000) :=
              Nat.add_le_add_left
                (le_trans (by decide : 40000 ≤ 978000 * 15000)
                  (Nat.mul_le_mul_left 978000 (by omega))) _
          _ = 2000000 * (B + k + 15000) := by ring
          _ ≤ 2 ^ D := hslack
      obtain ⟨swB, hlenB, hvalB⟩ := exists_sw_of_halfStepComb hm hodd hD11 hφ₂ S_snd hS_snd hA
        (hexcl.union_right (colSwapCellsG swA))
        (clean_after_applyColSwaps (proj := Prod.snd) hclean swA) hslack_HB
        (Ne.symm hr_fst) hb_ne_k hrb_good hra_good hcb_good hb_good hsy_sym hsy_ca
        (hcb_clean.of_applyColSwaps swA hnot_swA_bb)
        ((hclean r_a (s_y - r_a) hex_sya hsnd_sya).of_applyColSwaps swA hnot_swA_sya)
        hx₂_combA
      refine ⟨swA ++ swB, ?_, (hvalA.mono Finset.sdiff_subset).trans_sym hvalB.symm⟩
      rw [List.length_append, routedTwoRowSwapBound_eq]
      omega

end DiffRowAndUnified

end LatinSquare
