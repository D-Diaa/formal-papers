module

public import PaperLib.Probability.ConfigurationModel.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Configuration Model Sequential Avoidance, MGF Domination, and BFS Exploration

Sequential peeling probability bounds for $\mathbb{CM}(\mathbf{d})$: stub-pairing avoidance,
binomial MGF domination, Chernoff upper tail, and subcritical BFS component exploration in
$G(C)[W]$.

## Main declarations

- `fixedPointFreeInvolution_prob_avoid_le`, `configProb_no_edge_between_le`,
  `fixedPointFreeInvolution_mgf_image_inter_le`, `configProb_mgf_stubs_to_subset_le`,
  `configProb_stubs_to_subset_ge_le`, `inducedComponentCard`,
  `configProb_induced_component_gt_le`.
-/

@[expose] public section

namespace ProbabilityTheory.ConfigurationModel

open Finset

private lemma card_filter_subtype_le {α : Type*} [Fintype α] [DecidableEq α] {P : α → Prop}
    (S : Finset α) [DecidablePred P] :
    #(univ.filter (fun x : {a : α // P a} ↦ x.1 ∈ S)) ≤ #S :=
  card_le_card_of_injOn Subtype.val (fun _ hx ↦ mem_coe.mpr (mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma card_filter_subtype_of_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} {S : Finset α} (ha : a ∉ S) (hb : b ∉ S) :
    #(univ.filter (fun x : {x : α // x ≠ a ∧ x ≠ b} ↦ x.1 ∈ S)) = #S :=
  card_bij (fun x _ ↦ x.1) (fun _ hx ↦ (mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun s hs ↦ ⟨⟨s, fun h ↦ ha (h ▸ hs), fun h ↦ hb (h ▸ hs)⟩,
      mem_filter.mpr ⟨mem_univ _, hs⟩, rfl⟩)

private lemma card_filter_subtype_le_sub_one {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} {S : Finset α} (ha : a ∈ S) :
    #(univ.filter (fun x : {x : α // x ≠ a ∧ x ≠ b} ↦ x.1 ∈ S)) ≤ #S - 1 := by
  have hsub : (univ.filter (fun x : {x : α // x ≠ a ∧ x ≠ b} ↦ x.1 ∈ S)).image Subtype.val ⊆
      S.erase a := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx; exact mem_erase.mpr ⟨y.2.1, (mem_filter.mp hy).2⟩
  rw [← card_image_of_injective _ Subtype.val_injective]
  exact (card_le_card hsub).trans_eq (card_erase_of_mem ha)

private lemma card_image_stub_fin {V : Type*} [DecidableEq V] (d : V → ℕ) (v : V) :
    #(univ.image (fun s : Fin (d v) ↦ (⟨v, s⟩ : Stub d))) = d v := by
  rw [card_image_of_injective _ (fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2),
    card_univ, Fintype.card_fin]

private lemma card_config_eq_zero_of_not_even {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (heven : ¬ Even (degreeSequenceSum d)) : Fintype.card (Configuration d) = 0 := by
  have : IsEmpty (Configuration d) := ⟨fun C ↦ heven (by rw [← card_stub]; exact C.even_card)⟩
  exact Fintype.card_eq_zero

private lemma card_univ_fpf_succ {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hcard : Fintype.card α = 2 * (m + 1)) :
    (#(univ : Finset (FixedPointFreeInvolution α)) : ℝ) =
      (2 * (m : ℝ) + 1) * (pairingCount m : ℝ) := by
  rw [card_univ, FixedPointFreeInvolution.card_of_card_eq_two_mul (m + 1) hcard, pairingCount_succ]
  push_cast; ring

private lemma card_compl_pair_eq {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hcard : Fintype.card α = 2 * (m + 1)) (a : α) (b : ↥(univ.erase a)) :
    Fintype.card {x : α // x ≠ a ∧ x ≠ b.1} = 2 * m := by
  have := FixedPointFreeInvolution.card_compl_pair a ⟨b.1, ne_of_mem_erase b.2⟩
  rw [hcard] at this; exact this

private lemma peel_mgf_step {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hcard : Fintype.card α = 2 * (m + 1)) (a : α) (B : Finset α)
    (g : FixedPointFreeInvolution α → ℝ) {c q t : ℝ} (hc : 0 ≤ c)
    (hq : (#B : ℝ) / (2 * (m : ℝ) + 1) ≤ q) (ht : 0 ≤ t)
    (hstep : ∀ b ∈ (univ.erase a).attach,
      (∑ τ : FixedPointFreeInvolution {x : α // x ≠ a ∧ x ≠ b.1},
        g (FixedPointFreeInvolution.extendPair a b.1 (ne_of_mem_erase b.2) τ)) ≤
        (if b.1 ∈ B then Real.exp t else 1) * (pairingCount m : ℝ) * c) :
    (∑ σ : FixedPointFreeInvolution α, g σ) /
      (#(univ : Finset (FixedPointFreeInvolution α)) : ℝ) ≤ (1 - q + q * Real.exp t) * c := by
  have hcard_att : #((univ.erase a).attach) = 2 * m + 1 := by
    rw [card_attach, card_erase_of_mem (mem_univ a), card_univ, hcard]; omega
  let k := #((univ.erase a).attach.filter (fun b ↦ b.1 ∈ B))
  have hk_le_B : k ≤ #B := card_le_card_of_injOn (fun b ↦ b.1)
    (fun _ hb ↦ mem_coe.mpr (mem_filter.mp hb).2) (fun _ _ _ _ h ↦ Subtype.ext h)
  have hk_le_att : k ≤ 2 * m + 1 := (card_filter_le _ _).trans_eq hcard_att
  have hsum_ind : ∑ b ∈ (univ.erase a).attach, (if b.1 ∈ B then Real.exp t else 1) ≤
      (#B : ℝ) * (Real.exp t - 1) + (2 * (m : ℝ) + 1) := by
    have hsplit := (sum_filter_add_sum_filter_not ((univ.erase a).attach)
      (fun b ↦ b.1 ∈ B) (fun b ↦ if b.1 ∈ B then Real.exp t else 1)).symm
    have h1 : ∑ b ∈ (univ.erase a).attach.filter (fun b ↦ b.1 ∈ B),
        (if b.1 ∈ B then Real.exp t else 1) = (k : ℝ) * Real.exp t := by
      rw [sum_congr rfl fun b hb ↦ by
        split_ifs with h <;> [rfl; exact absurd (mem_filter.mp hb).2 h], sum_const, nsmul_eq_mul]
    have hnot : #((univ.erase a).attach.filter (fun b ↦ b.1 ∉ B)) = 2 * m + 1 - k := by
      have := card_filter_add_card_filter_not (s := (univ.erase a).attach) (fun b ↦ b.1 ∈ B)
      rw [hcard_att] at this; omega
    have h2 : ∑ b ∈ (univ.erase a).attach.filter (fun b ↦ b.1 ∉ B),
        (if b.1 ∈ B then Real.exp t else 1) = ((2 * m + 1 - k : ℕ) : ℝ) := by
      rw [sum_congr rfl fun b hb ↦ by
        split_ifs with h <;> [exact absurd h (mem_filter.mp hb).2; rfl],
        sum_const, hnot, nsmul_eq_mul, mul_one]
    rw [hsplit, h1, h2, Nat.cast_sub hk_le_att]
    have hkB : (k : ℝ) ≤ (#B : ℝ) := Nat.cast_le.mpr hk_le_B
    push_cast; nlinarith [show 0 ≤ Real.exp t - 1 by linarith [Real.one_le_exp ht]]
  rw [sum_fixedPointFreeInvolution_eq_sum_partner a, card_univ_fpf_succ hcard]
  calc (∑ b ∈ (univ.erase a).attach, _) / ((2 * (m : ℝ) + 1) * (pairingCount m : ℝ))
      ≤ (∑ b ∈ (univ.erase a).attach,
          (if b.1 ∈ B then Real.exp t else 1) * (pairingCount m : ℝ) * c) /
          ((2 * (m : ℝ) + 1) * (pairingCount m : ℝ)) :=
        div_le_div_of_nonneg_right (sum_le_sum hstep) (by positivity)
    _ ≤ (((#B : ℝ) * (Real.exp t - 1) + (2 * (m : ℝ) + 1)) * (pairingCount m : ℝ) * c) /
          ((2 * (m : ℝ) + 1) * (pairingCount m : ℝ)) := by
        rw [← sum_mul, ← sum_mul]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_ind (Nat.cast_nonneg _)) hc)
          (by positivity)
    _ = (1 + (#B : ℝ) / (2 * (m : ℝ) + 1) * (Real.exp t - 1)) * c := by
        have hp : (pairingCount m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pairingCount_pos m)).ne'
        have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        field_simp; ring
    _ ≤ (1 - q + q * Real.exp t) * c := mul_le_mul_of_nonneg_right (by
        nlinarith [mul_le_mul_of_nonneg_right hq
          (show 0 ≤ Real.exp t - 1 by linarith [Real.one_le_exp ht])]) hc

/-! ### 1. Sequential Stub-Pairing Avoidance -/

/-- Sequential stub-pairing avoidance bound: for disjoint $A, B \subseteq \alpha$ on a finite
type of size $2m$ with $|B| < 2m$, the probability that no element of $A$ pairs into $B$ is at
most $(1 - |B| / (2m))^{\lfloor |A| / 2 \rfloor}$. -/
theorem fixedPointFreeInvolution_prob_avoid_le {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hcard : Fintype.card α = 2 * m) {A B : Finset α}
    (hdisj : Disjoint A B) (hB : #B < 2 * m) :
    (#(univ.filter (fun σ : FixedPointFreeInvolution α ↦ ∀ x ∈ A, σ x ∉ B)) : ℝ) /
      (#(univ : Finset (FixedPointFreeInvolution α)) : ℝ) ≤
      (1 - (#B : ℝ) / (2 * (m : ℝ))) ^ (#A / 2) := by
  induction m generalizing α A B with
  | zero => omega
  | succ m ih =>
    have hcard_pos : 0 < #(univ : Finset (FixedPointFreeInvolution α)) := by
      rw [card_univ, FixedPointFreeInvolution.card_of_card_eq_two_mul (m + 1) hcard]
      exact pairingCount_pos (m + 1)
    by_cases hA : #A < 2
    · rw [Nat.div_eq_of_lt hA, pow_zero, div_le_one (Nat.cast_pos.mpr hcard_pos)]
      exact Nat.cast_le.mpr (card_filter_le _ _)
    · push Not at hA
      obtain ⟨a, haA⟩ := card_pos.mp (by omega : 0 < #A)
      have haB : a ∉ B := disjoint_left.mp hdisj haA
      have hAB_le : #A + #B ≤ 2 * (m + 1) := by
        rw [← card_union_of_disjoint hdisj]; exact (card_le_univ _).trans_eq hcard
      have hB_le : #B ≤ 2 * m := by omega
      have hbase_nonneg : 0 ≤ 1 - (#B : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) := by
        linarith [(div_le_one (by positivity : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ))).mpr
          (by exact_mod_cast hB.le : (#B : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ))]
      have hbase_le_one : 1 - (#B : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) ≤ 1 := by
        linarith [show (0 : ℝ) ≤ (#B : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) by positivity]
      let S_good := (univ.erase a).attach.filter (fun b ↦ b.1 ∉ B)
      have hcard_Sgood : #S_good = 2 * m + 1 - #B := by
        have hsubB : B ⊆ univ.erase a := fun b hb ↦ mem_erase.mpr ⟨fun h ↦ haB (h ▸ hb), mem_univ b⟩
        calc #S_good = #(univ.erase a \ B) := card_bij (fun b _ ↦ b.1)
              (fun b hb ↦ mem_sdiff.mpr ⟨b.2, (mem_filter.mp hb).2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun b hb ↦ ⟨⟨b, (mem_sdiff.mp hb).1⟩,
                mem_filter.mpr ⟨mem_attach _ _, (mem_sdiff.mp hb).2⟩, rfl⟩)
          _ = 2 * m + 1 - #B := by
              rw [card_sdiff_of_subset hsubB, card_erase_of_mem (mem_univ a), card_univ, hcard]
              omega
      let countSub : ∀ b : ↥(univ.erase a), ℝ := fun b ↦
        (#(univ.filter (fun τ : FixedPointFreeInvolution {x : α // x ≠ a ∧ x ≠ b.1} ↦
          ∀ x ∈ univ.filter (fun y : {x : α // x ≠ a ∧ x ≠ b.1} ↦ y.1 ∈ A),
            τ x ∉ univ.filter (fun y : {x : α // x ≠ a ∧ x ≠ b.1} ↦ y.1 ∈ B))) : ℝ)
      have hsplit : (#(univ.filter (fun σ : FixedPointFreeInvolution α ↦
            ∀ x ∈ A, σ x ∉ B)) : ℝ) = ∑ b ∈ S_good, countSub b := by
        have hind := sum_fixedPointFreeInvolution_eq_sum_partner a
          (fun σ : FixedPointFreeInvolution α ↦ if ∀ x ∈ A, σ x ∉ B then (1 : ℝ) else 0)
        simp only [sum_boole] at hind
        have hite : ∑ b ∈ (univ.erase a).attach,
            (∑ τ : FixedPointFreeInvolution {x : α // x ≠ a ∧ x ≠ b.1},
              if ∀ x ∈ A, FixedPointFreeInvolution.extendPair a b.1
                (ne_of_mem_erase b.2) τ x ∉ B then (1 : ℝ) else 0) =
            ∑ b ∈ (univ.erase a).attach, if b.1 ∉ B then countSub b else 0 := by
          refine sum_congr rfl fun b _ ↦ ?_
          by_cases hbB : b.1 ∈ B
          · simp only [hbB, not_true_eq_false, ↓reduceIte]
            exact sum_eq_zero fun τ _ ↦ by
              simp [show ¬ (∀ x ∈ A, FixedPointFreeInvolution.extendPair a b.1
                (ne_of_mem_erase b.2) τ x ∉ B) from fun h ↦ h a haA (by simpa using hbB)]
          · simp only [hbB, not_false_eq_true, ↓reduceIte, sum_boole, countSub]
            congr 2; ext τ; simp only [mem_filter, mem_univ, true_and]
            refine ⟨fun h x hxA ↦ by simpa [x.2.1, x.2.2] using h x.1 hxA, fun h x hxA ↦ ?_⟩
            by_cases hxa : x = a
            · subst hxa; simpa using hbB
            · by_cases hxb : x = b.1
              · subst hxb; simpa [ne_of_mem_erase b.2] using haB
              · simpa [hxa, hxb] using h ⟨x, hxa, hxb⟩ hxA
        simp only [sum_boole] at hite; rw [hind, hite, sum_filter]
      have hterm_le : ∀ b ∈ S_good, countSub b ≤
          (pairingCount m : ℝ) * (1 - (#B : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) ^ (#A / 2 - 1) := by
        intro b hb; have hbB : b.1 ∉ B := (mem_filter.mp hb).2
        let α' := {x : α // x ≠ a ∧ x ≠ b.1}
        have hcard' : Fintype.card α' = 2 * m := card_compl_pair_eq hcard a b
        have hF_eq : #(univ : Finset (FixedPointFreeInvolution α')) = pairingCount m := by
          rw [card_univ, FixedPointFreeInvolution.card_of_card_eq_two_mul m hcard']
        let A' : Finset α' := univ.filter (fun y ↦ y.1 ∈ A)
        let B' : Finset α' := univ.filter (fun y ↦ y.1 ∈ B)
        have hB'_card : #B' = #B := card_filter_subtype_of_disjoint haB hbB
        by_cases hBm : #B = 2 * m
        · rw [show #A / 2 - 1 = 0 by omega, pow_zero, mul_one, ← hF_eq]
          exact Nat.cast_le.mpr (card_filter_le _ _)
        · have hih := ih hcard' (disjoint_filter.mpr fun _ _ hyA hyB ↦
            disjoint_left.mp hdisj hyA hyB) (by omega : #B' < 2 * m)
          rw [hF_eq, hB'_card, div_le_iff₀ (Nat.cast_pos.mpr (pairingCount_pos m)), mul_comm] at hih
          refine hih.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          have hm0 : m ≠ 0 := by rintro rfl; omega
          have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
          have hsub_le : 1 - (#B : ℝ) / (2 * (m : ℝ)) ≤ 1 - (#B : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) := by
            linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg #B) hm_pos
              (by push_cast; linarith : 2 * (m : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ))]
          have hbase'_nonneg : 0 ≤ 1 - (#B : ℝ) / (2 * (m : ℝ)) := by
            linarith [(div_le_one hm_pos).mpr (by exact_mod_cast hB_le : (#B : ℝ) ≤ 2 * (m : ℝ))]
          have hA_sub : #A - 2 ≤ #A' := by
            have hsub : A \ {a, b.1} ⊆ A'.image Subtype.val := fun x hx ↦ by
              obtain ⟨hxA, hxn⟩ := mem_sdiff.mp hx
              simp only [mem_insert, mem_singleton, not_or] at hxn
              exact mem_image.mpr ⟨⟨x, hxn.1, hxn.2⟩, mem_filter.mpr ⟨mem_univ _, hxA⟩, rfl⟩
            have h1 := card_sdiff_add_card_inter A {a, b.1}
            have h2 : #(A ∩ {a, b.1}) ≤ 2 :=
              (card_le_card inter_subset_right).trans (card_le_two (a := a) (b := b.1))
            have h3 := (card_le_card hsub).trans_eq
              (card_image_of_injective _ Subtype.val_injective)
            omega
          refine (pow_le_pow_left₀ hbase'_nonneg hsub_le _).trans
            (pow_le_pow_of_le_one hbase_nonneg hbase_le_one ?_)
          change #A / 2 - 1 ≤ #A' / 2; omega
      have hstep_frac : (2 * (m : ℝ) + 1 - (#B : ℝ)) / (2 * (m : ℝ) + 1) ≤
          1 - (#B : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) := by
        have hm1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
        rw [show (2 * (m : ℝ) + 1 - (#B : ℝ)) / (2 * (m : ℝ) + 1) =
            1 - (#B : ℝ) / (2 * (m : ℝ) + 1) by field_simp]
        linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg #B) hm1
          (by push_cast; linarith : 2 * (m : ℝ) + 1 ≤ 2 * ((m + 1 : ℕ) : ℝ))]
      have hsum_le : ∑ b ∈ S_good, countSub b ≤ (2 * (m : ℝ) + 1 - (#B : ℝ)) *
          ((pairingCount m : ℝ) * (1 - (#B : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) ^ (#A / 2 - 1)) :=
        (sum_le_sum hterm_le).trans_eq (by
          rw [sum_const, nsmul_eq_mul, hcard_Sgood, Nat.cast_sub (by omega : #B ≤ 2 * m + 1)]
          push_cast; ring)
      rw [hsplit, card_univ_fpf_succ hcard]
      calc (∑ b ∈ S_good, countSub b) / ((2 * (m : ℝ) + 1) * (pairingCount m : ℝ))
          ≤ ((2 * (m : ℝ) + 1 - (#B : ℝ)) / (2 * (m : ℝ) + 1)) *
              (1 - (#B : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) ^ (#A / 2 - 1) := by
            have hp : (pairingCount m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pairingCount_pos m)).ne'
            exact (div_le_div_of_nonneg_right hsum_le (by positivity)).trans_eq (by field_simp)
        _ ≤ (1 - (#B : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) ^ (#A / 2) := by
            rw [← show #A / 2 - 1 + 1 = #A / 2 by omega, pow_succ']
            exact mul_le_mul_of_nonneg_right hstep_frac (pow_nonneg hbase_nonneg _)

/-- In $\mathbb{CM}(\mathbf{d})$, for distinct vertices $u \ne v$, the probability that $u$ and $v$
are non-adjacent in $G(C)$ is at most
$\left(1 - \frac{d(v)}{\sum_{w} d(w)}\right)^{\lfloor d(u) / 2 \rfloor}$. -/
theorem configProb_no_edge_between_le {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {u v : V} (huv : u ≠ v) :
    configProb d (fun C ↦ ¬ (C.toSimpleGraph).Adj u v) ≤
      (1 - (d v : ℝ) / (degreeSequenceSum d : ℝ)) ^ (d u / 2) := by
  have hdv_le : d v ≤ degreeSequenceSum d := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ v)
  have hbase_nonneg : 0 ≤ 1 - (d v : ℝ) / (degreeSequenceSum d : ℝ) := by
    by_cases h0 : degreeSequenceSum d = 0
    · simp [h0]
    · linarith [(div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))).mpr
        (Nat.cast_le (α := ℝ).mpr hdv_le)]
  by_cases heven : Even (degreeSequenceSum d)
  · obtain ⟨m, hm⟩ := heven; have hm' : degreeSequenceSum d = 2 * m := by omega
    by_cases hdu : d u = 0
    · rw [hdu, Nat.zero_div, pow_zero]; exact configProb_le_one d _
    · let A : Finset (Stub d) := univ.image (fun s : Fin (d u) ↦ ⟨u, s⟩)
      let B : Finset (Stub d) := univ.image (fun s : Fin (d v) ↦ ⟨v, s⟩)
      have hdisj : Disjoint A B := disjoint_left.mpr fun _ hxA hxB ↦ by
        obtain ⟨_, _, rfl⟩ := mem_image.mp hxA; obtain ⟨_, _, h⟩ := mem_image.mp hxB
        exact huv (congrArg Sigma.fst h).symm
      have hB_lt : #B < 2 * m := by
        rw [card_image_stub_fin]
        have hsum_le : d u + d v ≤ degreeSequenceSum d := by
          rw [degreeSequenceSum_def, ← add_sum_erase _ _ (mem_univ u)]
          exact Nat.add_le_add_left (single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (mem_erase.mpr ⟨huv.symm, mem_univ v⟩)) _
        omega
      have hev : configProb d (fun C ↦ ¬ (C.toSimpleGraph).Adj u v) =
          (#(univ.filter (fun C : Configuration d ↦ ∀ x ∈ A, C x ∉ B)) : ℝ) /
            (#(univ : Finset (Configuration d)) : ℝ) := by
        rw [configProb_def, card_univ]; congr 1; simp only [Nat.cast_inj]; congr 1; ext C
        simp only [mem_filter, mem_univ, true_and, Configuration.toSimpleGraph_adj, huv, ne_eq,
          not_false_eq_true, not_exists, A, B, mem_image]
        refine ⟨fun h x hx t ht ↦ ?_, fun h s hs ↦ ?_⟩
        · obtain ⟨s, rfl⟩ := hx; exact h s (congrArg Sigma.fst ht).symm
        · rcases hC : C ⟨u, s⟩ with ⟨w, t⟩
          simp only [hC] at hs; subst hs; exact h ⟨u, s⟩ ⟨s, rfl⟩ t hC.symm
      rw [hev]
      have hbound := fixedPointFreeInvolution_prob_avoid_le (by rw [card_stub, hm']) hdisj hB_lt
      rwa [card_image_stub_fin, card_image_stub_fin, ← Nat.cast_two, ← Nat.cast_mul, ← hm']
        at hbound
  · rw [configProb_def, card_config_eq_zero_of_not_even heven, Nat.cast_zero, div_zero]
    exact pow_nonneg hbase_nonneg _

/-! ### 2. Binomial MGF Domination and Chernoff Tail -/

private lemma card_filter_extendPair_inter {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} (hab : b ≠ a) {A B : Finset α} (hdisj : Disjoint A B) (haA : a ∈ A)
    (τ : FixedPointFreeInvolution {x : α // x ≠ a ∧ x ≠ b}) :
    #(A.filter fun x ↦ FixedPointFreeInvolution.extendPair a b hab τ x ∈ B) =
      (if b ∈ B then 1 else 0) +
        #((univ.filter (fun y : {x : α // x ≠ a ∧ x ≠ b} ↦ y.1 ∈ A)).filter
          fun x ↦ τ x ∈ univ.filter (fun y : {x : α // x ≠ a ∧ x ≠ b} ↦ y.1 ∈ B)) := by
  let A' := univ.filter (fun y : {x : α // x ≠ a ∧ x ≠ b} ↦ y.1 ∈ A)
  let B' := univ.filter (fun y : {x : α // x ≠ a ∧ x ≠ b} ↦ y.1 ∈ B)
  have haB : a ∉ B := disjoint_left.mp hdisj haA
  have himg_eq : (A'.filter fun x ↦ τ x ∈ B').image Subtype.val =
      (A.filter fun x ↦ FixedPointFreeInvolution.extendPair a b hab τ x ∈ B).erase a := by
    ext x; simp only [mem_image, mem_filter, mem_univ, true_and, mem_erase, A', B']
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨y, hy⟩, ⟨hyA, hyB⟩, rfl⟩
      rw [FixedPointFreeInvolution.extendPair_apply_of_ne _ _ _ _ hy]; exact ⟨hy.1, hyA, hyB⟩
    · rintro ⟨hxa, hxA, hxB⟩
      have hxb : x ≠ b := fun h ↦ by
        subst h; simp only [FixedPointFreeInvolution.extendPair_apply_right] at hxB; exact haB hxB
      rw [FixedPointFreeInvolution.extendPair_apply_of_ne _ _ _ _ ⟨hxa, hxb⟩] at hxB
      exact ⟨⟨x, hxa, hxb⟩, ⟨hxA, hxB⟩, rfl⟩
  have hcard_img : #((A.filter fun x ↦
      FixedPointFreeInvolution.extendPair a b hab τ x ∈ B).erase a) =
      #(A'.filter fun x ↦ τ x ∈ B') := by
    rw [← himg_eq, card_image_of_injective _ Subtype.val_injective]
  by_cases hbB : b ∈ B
  · have ha_mem : a ∈ A.filter fun x ↦ FixedPointFreeInvolution.extendPair a b hab τ x ∈ B :=
      mem_filter.mpr ⟨haA, by simpa using hbB⟩
    simp only [hbB, ↓reduceIte]; rw [← hcard_img, add_comm]; exact (card_erase_add_one ha_mem).symm
  · have ha_nm : a ∉ A.filter fun x ↦ FixedPointFreeInvolution.extendPair a b hab τ x ∈ B :=
      fun h ↦ hbB (by simpa using (mem_filter.mp h).2)
    simp only [hbB, ↓reduceIte, zero_add]; rw [← hcard_img, erase_eq_of_notMem ha_nm]

/-- Binomial MGF domination via sequential stub peeling: for disjoint $A, B \subseteq \alpha$ on a
finite type of size $2m$ with $2|A| < 2m$, $0 \le q$ satisfying $|B| / (2m - 2|A|) \le q$, and
$t \ge 0$, $\mathbb{E}[\exp(t |\{x \in A : \sigma(x) \in B\}|)] \le (1 - q + q e^t)^{|A|}$. -/
theorem fixedPointFreeInvolution_mgf_image_inter_le {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hcard : Fintype.card α = 2 * m) {A B : Finset α} (hdisj : Disjoint A B)
    (hA : 2 * #A < 2 * m) {q t : ℝ} (hq_nonneg : 0 ≤ q)
    (hq : (#B : ℝ) / (2 * (m : ℝ) - 2 * (#A : ℝ)) ≤ q) (ht : 0 ≤ t) :
    (∑ σ : FixedPointFreeInvolution α,
        Real.exp (t * (#(A.filter fun x ↦ σ x ∈ B) : ℝ))) /
      (#(univ : Finset (FixedPointFreeInvolution α)) : ℝ) ≤ (1 - q + q * Real.exp t) ^ #A := by
  induction m generalizing α A B with
  | zero => omega
  | succ m ih =>
    have hexp_ge : 1 ≤ Real.exp t := Real.one_le_exp ht
    have hbase_ge : 1 ≤ 1 - q + q * Real.exp t := by nlinarith
    have hbase_nonneg : 0 ≤ 1 - q + q * Real.exp t := by linarith
    by_cases hA0 : #A = 0
    · rw [hA0, pow_zero, card_eq_zero.mp hA0]
      simp only [filter_empty, card_empty, Nat.cast_zero, mul_zero, Real.exp_zero, sum_const,
        card_univ, nsmul_eq_mul, mul_one]
      have hpos : (0 : ℝ) < (Fintype.card (FixedPointFreeInvolution α) : ℝ) := by
        rw [FixedPointFreeInvolution.card_of_card_eq_two_mul (m + 1) hcard]
        exact Nat.cast_pos.mpr (pairingCount_pos (m + 1))
      rw [div_self hpos.ne']
    · obtain ⟨a, haA⟩ := card_pos.mp (Nat.pos_of_ne_zero hA0)
      have hden_pos : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) - 2 * (#A : ℝ) := by
        have : (#A : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega); linarith
      have hq_ratio : (#B : ℝ) / (2 * (m : ℝ) + 1) ≤ q := by
        have h1 : (1 : ℝ) ≤ (#A : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hA0)
        exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos
          (by push_cast; linarith)).trans hq
      refine (peel_mgf_step hcard a B _ (pow_nonneg hbase_nonneg (#A - 1)) hq_ratio ht ?_).trans
        (by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hA0)])
      intro b _
      let α' := {x : α // x ≠ a ∧ x ≠ b.1}
      have hcard' : Fintype.card α' = 2 * m := card_compl_pair_eq hcard a b
      let A' : Finset α' := univ.filter (fun y ↦ y.1 ∈ A)
      let B' : Finset α' := univ.filter (fun y ↦ y.1 ∈ B)
      have hA'_le : #A' ≤ #A - 1 := card_filter_subtype_le_sub_one haA
      have hden'_pos : (0 : ℝ) < 2 * (m : ℝ) - 2 * (#A' : ℝ) := by
        have : (#A' : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega); linarith
      have hden_le : 2 * ((m + 1 : ℕ) : ℝ) - 2 * (#A : ℝ) ≤ 2 * (m : ℝ) - 2 * (#A' : ℝ) := by
        have hcast : (#A' : ℝ) ≤ ((#A - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hA'_le
        rw [Nat.cast_sub (Nat.pos_of_ne_zero hA0), Nat.cast_one] at hcast; push_cast; linarith
      have hih := ih hcard' (disjoint_filter.mpr fun _ _ hyA hyB ↦
          disjoint_left.mp hdisj hyA hyB) (by omega : 2 * #A' < 2 * m)
        ((div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_filter_subtype_le B))
          hden'_pos.le).trans ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos
            hden_le).trans hq))
      rw [card_univ, FixedPointFreeInvolution.card_of_card_eq_two_mul m hcard',
        div_le_iff₀ (Nat.cast_pos.mpr (pairingCount_pos m))] at hih
      simp_rw [card_filter_extendPair_inter (ne_of_mem_erase b.2) hdisj haA]
      by_cases hbB : b.1 ∈ B
      · simp only [hbB, ↓reduceIte, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add,
          ← mul_sum]
        calc Real.exp t * ∑ τ : FixedPointFreeInvolution α', Real.exp (t * _)
            ≤ Real.exp t * ((1 - q + q * Real.exp t) ^ #A' * (pairingCount m : ℝ)) :=
              mul_le_mul_of_nonneg_left hih (Real.exp_pos t).le
          _ ≤ Real.exp t * ((1 - q + q * Real.exp t) ^ (#A - 1) * (pairingCount m : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ hbase_ge hA'_le) (Nat.cast_nonneg _)) (Real.exp_pos t).le
          _ = Real.exp t * (pairingCount m : ℝ) * (1 - q + q * Real.exp t) ^ (#A - 1) := by ring
      · simp only [hbB, ↓reduceIte, zero_add, one_mul]
        exact hih.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase_ge hA'_le)
          (Nat.cast_nonneg _)).trans_eq (mul_comm _ _))

/-- In $\mathbb{CM}(\mathbf{d})$, for $u \notin W$ and $2 d(u) < \sum_v d(v)$, the MGF of the
number of stubs at $u$ pairing into $W$ satisfies binomial MGF domination. -/
theorem configProb_mgf_stubs_to_subset_le {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {u : V} {W : Finset V} (huW : u ∉ W)
    (hdu : 2 * d u < degreeSequenceSum d) {q t : ℝ} (hq_nonneg : 0 ≤ q)
    (hq : (∑ v ∈ W, (d v : ℝ)) / ((degreeSequenceSum d : ℝ) - 2 * (d u : ℝ)) ≤ q)
    (ht : 0 ≤ t) :
    (∑ C : Configuration d, Real.exp (t * (#(univ.filter fun s : Fin (d u) ↦
        (C ⟨u, s⟩).1 ∈ W) : ℝ))) / (Fintype.card (Configuration d) : ℝ) ≤
      (1 - q + q * Real.exp t) ^ d u := by
  have hexp_ge : 1 ≤ Real.exp t := Real.one_le_exp ht
  by_cases heven : Even (degreeSequenceSum d)
  · obtain ⟨m, hm⟩ := heven; have hm' : degreeSequenceSum d = 2 * m := by omega
    have hm_cast : (degreeSequenceSum d : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm'
    let A : Finset (Stub d) := univ.image (fun s : Fin (d u) ↦ ⟨u, s⟩)
    let B : Finset (Stub d) := univ.filter (fun y : Stub d ↦ y.1 ∈ W)
    have hdisj : Disjoint A B := disjoint_left.mpr fun _ hxA hxB ↦ by
      obtain ⟨_, _, rfl⟩ := mem_image.mp hxA; exact huW (mem_filter.mp hxB).2
    have hbound := fixedPointFreeInvolution_mgf_image_inter_le (by rw [card_stub, hm']) hdisj
      (by rw [card_image_stub_fin, ← hm']; exact hdu) hq_nonneg
      (by rw [card_image_stub_fin, card_filter_stub_fst_mem, Nat.cast_sum, ← hm_cast]; exact hq) ht
    have hcard_eq : ∀ C : Configuration d, #(A.filter fun x ↦ C x ∈ B) =
        #(univ.filter fun s : Fin (d u) ↦ (C ⟨u, s⟩).1 ∈ W) := fun C ↦ card_bij
      (fun _ hx ↦ (mem_image.mp (mem_filter.mp hx).1).choose)
      (fun _ hx ↦ mem_filter.mpr ⟨mem_univ _, by
        rw [(mem_image.mp (mem_filter.mp hx).1).choose_spec.2]
        exact (mem_filter.mp (mem_filter.mp hx).2).2⟩)
      (fun _ hx₁ _ hx₂ h ↦ by
        rw [← (mem_image.mp (mem_filter.mp hx₁).1).choose_spec.2,
          ← (mem_image.mp (mem_filter.mp hx₂).1).choose_spec.2, h])
      (fun s hs ↦ ⟨⟨u, s⟩, mem_filter.mpr ⟨mem_image.mpr ⟨s, mem_univ s, rfl⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2⟩⟩,
        eq_of_heq (Sigma.ext_iff.mp (mem_image.mp
          (mem_image.mpr ⟨s, mem_univ s, rfl⟩ : (⟨u, s⟩ : Stub d) ∈ A)).choose_spec.2).2⟩)
    simp_rw [← hcard_eq]; rw [card_image_stub_fin] at hbound; simpa [card_univ] using hbound
  · rw [card_config_eq_zero_of_not_even heven, Nat.cast_zero, div_zero]
    exact pow_nonneg (by nlinarith) _

private lemma configProb_markov_exp_le {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {P : Configuration d → Prop} [DecidablePred P] (hne : Nonempty (Configuration d))
    (f : Configuration d → ℝ) {thresh t mgf : ℝ} (ht : 0 ≤ t)
    (hmono : ∀ C, P C → thresh ≤ f C)
    (hmgf : (∑ C : Configuration d, Real.exp (t * f C)) /
      (Fintype.card (Configuration d) : ℝ) ≤ mgf) :
    configProb d P ≤ Real.exp (-t * thresh) * mgf := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (Configuration d) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)
  have hmarkov : (#(univ.filter P) : ℝ) * Real.exp (t * thresh) ≤
      ∑ C : Configuration d, Real.exp (t * f C) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun C hC ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hmono C (mem_filter.mp hC).2) ht)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ (Real.exp_pos _).le))
  rw [configProb_def, div_le_iff₀ hcard_pos]
  have hmul := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (-t * thresh)).le
  rw [show Real.exp (-t * thresh) * ((#(univ.filter P) : ℝ) * Real.exp (t * thresh)) =
      (#(univ.filter P) : ℝ) by rw [mul_left_comm, ← Real.exp_add]; simp [neg_mul]] at hmul
  exact hmul.trans ((mul_le_mul_of_nonneg_left (((div_le_iff₀ hcard_pos).mp hmgf).trans_eq
    (mul_comm _ _)) (Real.exp_pos _).le).trans_eq (by ring))

/-- Upper Chernoff tail bound on the number of neighbors of $u$ in $W$ in $G(C)$ for
$u \notin W$. -/
theorem configProb_stubs_to_subset_ge_le {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {u : V} {W : Finset V} (huW : u ∉ W)
    (hdu : 2 * d u < degreeSequenceSum d) {q x : ℝ} (hq_pos : 0 < q)
    (hq : (∑ v ∈ W, (d v : ℝ)) / ((degreeSequenceSum d : ℝ) - 2 * (d u : ℝ)) ≤ q)
    (hx : (d u : ℝ) * q < x) :
    configProb d (fun C ↦ x ≤ (#(W.filter fun v ↦ (C.toSimpleGraph).Adj u v) : ℝ)) ≤
      (Real.exp 1 * (d u : ℝ) * q / x) ^ x := by
  have hx_pos : 0 < x := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hq_pos.le) hx
  by_cases hdu0 : d u = 0
  · have hemp : univ.filter (fun C : Configuration d ↦
        x ≤ (#(W.filter fun v ↦ (C.toSimpleGraph).Adj u v) : ℝ)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro C hC
      have hcard0 : #(W.filter fun v ↦ (C.toSimpleGraph).Adj u v) = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
        obtain ⟨_, s, _⟩ := (Configuration.toSimpleGraph_adj C u v).mp (mem_filter.mp hv).2
        rw [hdu0] at s; exact Fin.elim0 s
      have hle := (mem_filter.mp hC).2; rw [hcard0, Nat.cast_zero] at hle; linarith
    rw [configProb_def, hemp, card_empty, Nat.cast_zero, zero_div, hdu0, Nat.cast_zero,
      mul_zero, zero_mul, zero_div, Real.zero_rpow hx_pos.ne']
  · by_cases heven : Even (degreeSequenceSum d)
    · have hdu_pos : (0 : ℝ) < (d u : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdu0)
      let μ : ℝ := (d u : ℝ) * q; have hμ_pos : 0 < μ := mul_pos hdu_pos hq_pos
      let t : ℝ := Real.log (x / μ)
      have ht_pos : 0 < t := Real.log_pos ((one_lt_div hμ_pos).mpr hx)
      have hmono : ∀ C : Configuration d,
          x ≤ (#(W.filter fun v ↦ (C.toSimpleGraph).Adj u v) : ℝ) →
          x ≤ (#(univ.filter fun s : Fin (d u) ↦ (C ⟨u, s⟩).1 ∈ W) : ℝ) := fun C hC ↦ by
        have hsub : W.filter (fun v ↦ (C.toSimpleGraph).Adj u v) ⊆
            (univ.filter fun s : Fin (d u) ↦ (C ⟨u, s⟩).1 ∈ W).image (fun s ↦ (C ⟨u, s⟩).1) := by
          intro v hv; obtain ⟨hvW, hadj⟩ := mem_filter.mp hv
          obtain ⟨_, s, hs⟩ := (Configuration.toSimpleGraph_adj C u v).mp hadj
          exact mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, hs ▸ hvW⟩, hs⟩
        exact hC.trans (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le))
      have hprob_le := configProb_markov_exp_le (Configuration.nonempty_of_even heven)
        (fun C ↦ (#(univ.filter fun s : Fin (d u) ↦ (C ⟨u, s⟩).1 ∈ W) : ℝ))
        ht_pos.le hmono (configProb_mgf_stubs_to_subset_le huW hdu hq_pos.le hq ht_pos.le)
      have hexp_t : Real.exp t = x / μ := Real.exp_log (div_pos hx_pos hμ_pos)
      have hpow_le : (1 - q + q * Real.exp t) ^ d u ≤ Real.exp x := by
        have hnonneg : 0 ≤ 1 - q + q * Real.exp t := by
          rw [hexp_t]; nlinarith [show 1 ≤ x / μ from (one_le_div hμ_pos).mpr hx.le]
        calc (1 - q + q * Real.exp t) ^ d u ≤ (Real.exp (q * (x / μ - 1))) ^ d u :=
              pow_le_pow_left₀ hnonneg (by
                rw [hexp_t]; linarith [Real.add_one_le_exp (q * (x / μ - 1))]) _
          _ = Real.exp (x - μ) := by rw [← Real.exp_nat_mul]; simp only [μ]; congr 1; field_simp
          _ ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
      refine hprob_le.trans ((mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le).trans_eq ?_)
      rw [← Real.exp_add, Real.rpow_def_of_pos (by positivity : 0 < Real.exp 1 * (d u : ℝ) * q / x)]
      congr 1
      rw [show Real.exp 1 * (d u : ℝ) * q / x = Real.exp 1 / (x / μ) by simp only [μ]; field_simp,
        Real.log_div (Real.exp_pos 1).ne' (div_pos hx_pos hμ_pos).ne', Real.log_exp]; ring
    · rw [configProb_def, card_config_eq_zero_of_not_even heven, Nat.cast_zero, div_zero]
      exact Real.rpow_nonneg (div_nonneg (by positivity) hx_pos.le) _

/-! ### 3. Subcritical BFS Component Exploration -/

private noncomputable def bfsHitCount {V : Type*} [DecidableEq V] (W : Finset V) (m_size : ℕ) :
    ∀ (_steps : ℕ) {α' : Type*} [Fintype α'] [DecidableEq α'],
      (α' → V) → Finset V → FixedPointFreeInvolution α' → ℕ
  | 0, _, _, _, _, _, _ => 0
  | steps + 1, α', _, _, proj, D, σ =>
    if _ : m_size < #D then 0
    else if hne : (univ.filter (fun x : α' ↦ proj x ∈ D)).Nonempty then
      let a := hne.choose; let b := σ a
      (if proj b ∈ W then 1 else 0) + bfsHitCount W m_size steps (fun x ↦ proj x.1)
        (if proj b ∈ W then insert (proj b) D else D) (FixedPointFreeInvolution.peelEquiv a σ).2
    else 0

private lemma bfsHitCount_extendPair {V : Type*} [DecidableEq V] (W : Finset V) (m_size steps : ℕ)
    {α' : Type*} [Fintype α'] [DecidableEq α'] (proj : α' → V) (D : Finset V)
    (hD : ¬ m_size < #D) (hne : (univ.filter (fun x : α' ↦ proj x ∈ D)).Nonempty)
    (b : α') (hb : b ≠ hne.choose)
    (τ : FixedPointFreeInvolution {x : α' // x ≠ hne.choose ∧ x ≠ b}) :
    bfsHitCount W m_size (steps + 1) proj D
        (FixedPointFreeInvolution.extendPair hne.choose b hb τ) =
      (if proj b ∈ W then 1 else 0) + bfsHitCount W m_size steps (fun x ↦ proj x.1)
          (if proj b ∈ W then insert (proj b) D else D) τ := by
  let a := hne.choose
  have hpeel : FixedPointFreeInvolution.peelEquiv a
      (FixedPointFreeInvolution.extendPair a b hb τ) = ⟨⟨b, hb⟩, τ⟩ := by
    rw [← FixedPointFreeInvolution.peelEquiv_symm_apply a ⟨b, hb⟩ τ, Equiv.apply_symm_apply]
  have htau_eq : ∀ {b1 b2 : α'} (_ : b1 ≠ a) (_ : b2 ≠ a), b1 = b2 →
      ∀ (τ1 : FixedPointFreeInvolution {x : α' // x ≠ a ∧ x ≠ b1})
        (τ2 : FixedPointFreeInvolution {x : α' // x ≠ a ∧ x ≠ b2}), τ1 ≍ τ2 →
        (if proj b1 ∈ W then 1 else 0) + bfsHitCount W m_size steps (fun x ↦ proj x.1)
          (if proj b1 ∈ W then insert (proj b1) D else D) τ1 =
        (if proj b2 ∈ W then 1 else 0) + bfsHitCount W m_size steps (fun x ↦ proj x.1)
          (if proj b2 ∈ W then insert (proj b2) D else D) τ2 := by
    rintro b1 b2 _ _ rfl τ1 τ2 hτ; cases eq_of_heq hτ; rfl
  simp only [bfsHitCount, hD, ↓reduceDIte, hne]
  exact htau_eq ((FixedPointFreeInvolution.extendPair a b hb τ).apply_ne_self a) hb
    (FixedPointFreeInvolution.extendPair_apply_left a b hb τ) _ τ (Sigma.ext_iff.mp hpeel).2

private lemma mgf_bfsHitCount_le {V : Type*} [DecidableEq V] (W : Finset V) (m_size steps : ℕ)
    {α' : Type*} [Fintype α'] [DecidableEq α'] {m : ℕ} (hcard : Fintype.card α' = 2 * m)
    (proj : α' → V) (D : Finset V) (hsteps : 2 * steps < 2 * m) {q t : ℝ} (hq_nonneg : 0 ≤ q)
    (hq : (#(univ.filter (fun x : α' ↦ proj x ∈ W)) : ℝ) /
      (2 * (m : ℝ) - 2 * (steps : ℝ)) ≤ q) (ht : 0 ≤ t) :
    (∑ σ : FixedPointFreeInvolution α',
        Real.exp (t * (bfsHitCount W m_size steps proj D σ : ℝ))) /
      (#(univ : Finset (FixedPointFreeInvolution α')) : ℝ) ≤ (1 - q + q * Real.exp t) ^ steps := by
  induction steps generalizing α' m D with
  | zero =>
    simp only [bfsHitCount, Nat.cast_zero, mul_zero, Real.exp_zero, sum_const, card_univ,
      nsmul_eq_mul, mul_one, pow_zero]
    rw [div_self (by
      rw [FixedPointFreeInvolution.card_of_card_eq_two_mul m hcard]
      exact (Nat.cast_pos.mpr (pairingCount_pos m)).ne')]
  | succ steps ih =>
    have hexp_ge : 1 ≤ Real.exp t := Real.one_le_exp ht
    have hbase_ge : 1 ≤ 1 - q + q * Real.exp t := by nlinarith
    rcases m with _ | m
    · omega
    have hpos_card : (0 : ℝ) < (#(univ : Finset (FixedPointFreeInvolution α')) : ℝ) := by
      rw [card_univ, FixedPointFreeInvolution.card_of_card_eq_two_mul (m + 1) hcard]
      exact Nat.cast_pos.mpr (pairingCount_pos (m + 1))
    by_cases hD : m_size < #D
    · simp only [bfsHitCount, hD, ↓reduceDIte, Nat.cast_zero, mul_zero, Real.exp_zero, sum_const,
        nsmul_eq_mul, mul_one]; rw [div_self hpos_card.ne']; exact one_le_pow₀ hbase_ge
    · by_cases hne : (univ.filter (fun x : α' ↦ proj x ∈ D)).Nonempty
      · let a := hne.choose; let B : Finset α' := univ.filter (fun x ↦ proj x ∈ W)
        have hden_pos : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) - 2 * ((steps + 1 : ℕ) : ℝ) := by
          have : ((steps + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega); linarith
        have hq_ratio : (#B : ℝ) / (2 * (m : ℝ) + 1) ≤ q :=
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos (by push_cast; linarith)).trans hq
        refine (peel_mgf_step hcard a B _ (pow_nonneg (by linarith) steps) hq_ratio ht ?_).trans_eq
          (pow_succ' _ _).symm
        intro b _
        let α'' := {x : α' // x ≠ a ∧ x ≠ b.1}
        have hcard'' : Fintype.card α'' = 2 * m := card_compl_pair_eq hcard a b
        have hB''_le : #(univ.filter (fun x : α'' ↦ proj x.1 ∈ W)) ≤ #B :=
          card_le_card_of_injOn Subtype.val
            (fun _ hx ↦ mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩))
            (fun _ _ _ _ h ↦ Subtype.ext h)
        have hq'' : (#(univ.filter (fun x : α'' ↦ proj x.1 ∈ W)) : ℝ) /
            (2 * (m : ℝ) - 2 * (steps : ℝ)) ≤ q := by
          rw [show 2 * (m : ℝ) - 2 * (steps : ℝ) =
              2 * ((m + 1 : ℕ) : ℝ) - 2 * ((steps + 1 : ℕ) : ℝ) by push_cast; ring]
          exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hB''_le) hden_pos.le).trans hq
        have hih := ih hcard'' (fun x ↦ proj x.1)
          (if proj b.1 ∈ W then insert (proj b.1) D else D) (by omega) hq''
        rw [card_univ, FixedPointFreeInvolution.card_of_card_eq_two_mul m hcard'',
          div_le_iff₀ (Nat.cast_pos.mpr (pairingCount_pos m))] at hih
        have hext : ∀ τ : FixedPointFreeInvolution α'',
            bfsHitCount W m_size (steps + 1) proj D
                (FixedPointFreeInvolution.extendPair a b.1 (ne_of_mem_erase b.2) τ) =
              (if proj b.1 ∈ W then 1 else 0) + bfsHitCount W m_size steps (fun x ↦ proj x.1)
                  (if proj b.1 ∈ W then insert (proj b.1) D else D) τ :=
          bfsHitCount_extendPair W m_size steps proj D hD hne b.1 (ne_of_mem_erase b.2)
        simp_rw [hext]
        by_cases hbW : proj b.1 ∈ W
        · have hbB : b.1 ∈ B := mem_filter.mpr ⟨mem_univ _, hbW⟩
          simp only [hbW, hbB, ↓reduceIte, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
            Real.exp_add, ← mul_sum]
          calc Real.exp t * ∑ τ : FixedPointFreeInvolution α'',
                Real.exp (t * (bfsHitCount W m_size steps (fun x ↦ proj x.1)
                  (insert (proj b.1) D) τ : ℝ))
              ≤ Real.exp t * ((1 - q + q * Real.exp t) ^ steps * (pairingCount m : ℝ)) :=
                mul_le_mul_of_nonneg_left (by simpa [hbW] using hih) (Real.exp_pos t).le
            _ = Real.exp t * (pairingCount m : ℝ) * (1 - q + q * Real.exp t) ^ steps := by ring
        · have hbB : b.1 ∉ B := fun h ↦ hbW (mem_filter.mp h).2
          simp only [hbW, hbB, ↓reduceIte, zero_add, one_mul]
          simpa [hbW] using hih.trans_eq (mul_comm _ _)
      · simp only [bfsHitCount, hD, ↓reduceDIte, hne, Nat.cast_zero, mul_zero, Real.exp_zero,
          sum_const, nsmul_eq_mul, mul_one]; rw [div_self hpos_card.ne']; exact one_le_pow₀ hbase_ge

private lemma walk_exit_finset {V : Type*} [DecidableEq V] {G : SimpleGraph V} {W D : Finset V}
    {w : ↥(W : Set V)} (hwD : w.1 ∉ D) :
    ∀ {x : ↥(W : Set V)}, (G.induce (W : Set V)).Walk x w → x.1 ∈ D →
      ∃ v ∈ D, ∃ w' ∈ W \ D, G.Adj v w'
  | _, .nil, hxD => absurd hxD hwD
  | a, @SimpleGraph.Walk.cons _ _ _ b _ hab rest, haD => by
    by_cases hbD : b.1 ∈ D
    · exact walk_exit_finset hwD rest hbD
    · exact ⟨a.1, haD, b.1, mem_sdiff.mpr ⟨b.2, hbD⟩, hab⟩

private noncomputable def inducedReachFinset {V : Type*} {d : V → ℕ} (C : Configuration d)
    (W : Finset V) {u : V} (hu : u ∈ W) : Finset ↥(W : Set V) := by
  classical
  exact univ.filter (fun w : ↥(W : Set V) ↦
    (C.toSimpleGraph.induce (W : Set V)).Reachable ⟨u, hu⟩ w)

private lemma mem_inducedReachFinset {V : Type*} {d : V → ℕ} (C : Configuration d)
    (W : Finset V) {u : V} (hu : u ∈ W) (w : ↥(W : Set V)) :
    w ∈ inducedReachFinset C W hu ↔ (C.toSimpleGraph.induce (W : Set V)).Reachable ⟨u, hu⟩ w := by
  classical
  simp [inducedReachFinset]

private lemma exists_exit_stub_in_range {V : Type*} {d : V → ℕ} (C : Configuration d)
    {W : Finset V} {u : V} (hu : u ∈ W) {m_size : ℕ} {D : Finset V} (huD : u ∈ D)
    (hD : ¬ m_size < #D) (hcomp : m_size < #(inducedReachFinset C W hu))
    {α' : Type*} (emb : α' ↪ Stub d) (σ : FixedPointFreeInvolution α')
    (hσ : ∀ x : α', emb (σ x) = C (emb x))
    (hmiss : ∀ z : Stub d, z ∉ Set.range emb → z.1 ∈ W → z.1 ∈ D) : ∃ x : α', (emb x).1 ∈ D := by
  classical
  have hcomp_not_sub : ∃ w : ↥(W : Set V),
      (C.toSimpleGraph.induce (W : Set V)).Reachable ⟨u, hu⟩ w ∧ w.1 ∉ D := by
    by_contra hnone; push Not at hnone
    have hsubD : ((inducedReachFinset C W hu).image Subtype.val) ⊆ D := fun v hv ↦ by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      exact hnone w ((mem_inducedReachFinset C W hu w).mp hw)
    have := (card_image_of_injective _ Subtype.val_injective).symm.trans_le (card_le_card hsubD)
    omega
  obtain ⟨w, ⟨walk⟩, hwD⟩ := hcomp_not_sub
  obtain ⟨v, hvD, w', hw', hadj⟩ := walk_exit_finset hwD walk huD
  obtain ⟨_, s, hs⟩ := (Configuration.toSimpleGraph_adj C v w').mp hadj
  have hCz_mem : C ⟨v, s⟩ ∈ Set.range emb := by
    by_contra hnot
    exact (mem_sdiff.mp hw').2 (hs ▸ hmiss (C ⟨v, s⟩) hnot (hs ▸ (mem_sdiff.mp hw').1))
  obtain ⟨y, hy⟩ := hCz_mem; exact ⟨σ y, by rw [hσ y, hy, C.apply_apply]; exact hvD⟩

private lemma bfsHitCount_ge_aux {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (C : Configuration d) {W : Finset V} {u : V} (hu : u ∈ W)
    {M m_size : ℕ} (hM : ∀ v ∈ W, d v ≤ M) (hcomp : m_size < #(inducedReachFinset C W hu)) :
    ∀ (steps : ℕ) {α' : Type*} [Fintype α'] [DecidableEq α']
      (emb : α' ↪ Stub d) (σ : FixedPointFreeInvolution α') (D : Finset V),
      (∀ x : α', emb (σ x) = C (emb x)) → u ∈ D → D ⊆ W →
      (∀ z : Stub d, z ∉ Set.range emb → z.1 ∈ W → z.1 ∈ D) →
      m_size * M ≤ steps + #(univ.filter (fun z : Stub d ↦ z ∉ Set.range emb ∧ z.1 ∈ W)) →
      m_size - (#D - 1) ≤ bfsHitCount W m_size steps (fun x ↦ (emb x).1) D σ := by
  intro steps; induction steps with
  | zero =>
    intro α' _ _ emb σ D hσ huD hDW hmiss hbudget
    by_cases hD : m_size < #D
    · omega
    · exfalso
      obtain ⟨x, hxD⟩ := exists_exit_stub_in_range C hu huD hD hcomp emb σ hσ hmiss
      have hinc : univ.filter (fun z : Stub d ↦ z ∉ Set.range emb ∧ z.1 ∈ W) ⊂
          univ.filter (fun z : Stub d ↦ z.1 ∈ D) := Finset.ssubset_iff_subset_ne.mpr
        ⟨fun z hz ↦ mem_filter.mpr ⟨mem_univ _,
          hmiss z (mem_filter.mp hz).2.1 (mem_filter.mp hz).2.2⟩,
        fun heq ↦ by
          have hmem : emb x ∈ univ.filter (fun z : Stub d ↦ z.1 ∈ D) :=
            mem_filter.mpr ⟨mem_univ _, hxD⟩
          rw [← heq] at hmem; exact (mem_filter.mp hmem).2.1 ⟨x, rfl⟩⟩
      have hlt := card_lt_card hinc; rw [card_filter_stub_fst_mem] at hlt
      have hle_M : ∑ v ∈ D, d v ≤ m_size * M := (sum_le_sum fun v hv ↦ hM v (hDW hv)).trans
        (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right M (by omega))
      omega
  | succ steps ih =>
    intro α' _ _ emb σ D hσ huD hDW hmiss hbudget
    by_cases hD : m_size < #D
    · omega
    · have hfront : (univ.filter (fun x : α' ↦ (emb x).1 ∈ D)).Nonempty := by
        obtain ⟨x, hxD⟩ := exists_exit_stub_in_range C hu huD hD hcomp emb σ hσ hmiss
        exact ⟨x, mem_filter.mpr ⟨mem_univ _, hxD⟩⟩
      have hstep_eq : bfsHitCount W m_size (steps + 1) (fun x ↦ (emb x).1) D σ =
          (if (emb (σ hfront.choose)).1 ∈ W then 1 else 0) +
            bfsHitCount W m_size steps (fun x ↦ (emb x.1).1)
              (if (emb (σ hfront.choose)).1 ∈ W then insert (emb (σ hfront.choose)).1 D else D)
              (FixedPointFreeInvolution.peelEquiv hfront.choose σ).2 := by
        simp only [bfsHitCount, hD, ↓reduceDIte, hfront]
      rw [hstep_eq]
      let a := hfront.choose; let b := σ a; let α'' := {x : α' // x ≠ a ∧ x ≠ b}
      let emb' : α'' ↪ Stub d := Function.Embedding.subtype _ |>.trans emb
      let τ := (FixedPointFreeInvolution.peelEquiv a σ).2
      let D' := if (emb b).1 ∈ W then insert (emb b).1 D else D
      have hD_sub : D ⊆ D' := fun v hv ↦ by
        dsimp only [D']; split_ifs <;> [exact mem_insert_of_mem hv; exact hv]
      have hD'W : D' ⊆ W := by
        dsimp only [D']; split_ifs with hbW <;> [exact insert_subset_iff.mpr ⟨hbW, hDW⟩; exact hDW]
      have hmiss' : ∀ z : Stub d, z ∉ Set.range emb' → z.1 ∈ W → z.1 ∈ D' := fun z hz hzW ↦ by
        by_cases hz_old : z ∈ Set.range emb
        · obtain ⟨x, rfl⟩ := hz_old
          rcases (show x = a ∨ x = b by
              by_contra hnot; rw [not_or] at hnot; exact hz ⟨⟨x, hnot⟩, rfl⟩) with rfl | rfl
          · exact hD_sub (mem_filter.mp hfront.choose_spec).2
          · simp only [D', hzW, ↓reduceIte, mem_insert, true_or]
        · exact hD_sub (hmiss z hz_old hzW)
      have hrem_inc : #(univ.filter (fun z : Stub d ↦ z ∉ Set.range emb ∧ z.1 ∈ W)) + 1 ≤
          #(univ.filter (fun z : Stub d ↦ z ∉ Set.range emb' ∧ z.1 ∈ W)) := by
        have hsub : insert (emb a) (univ.filter (fun z : Stub d ↦ z ∉ Set.range emb ∧ z.1 ∈ W)) ⊆
            univ.filter (fun z : Stub d ↦ z ∉ Set.range emb' ∧ z.1 ∈ W) := fun z hz ↦ by
          rcases mem_insert.mp hz with rfl | hz'
          · exact mem_filter.mpr ⟨mem_univ _, fun ⟨y, hy⟩ ↦ y.2.1 (emb.injective hy),
              hDW (mem_filter.mp hfront.choose_spec).2⟩
          · obtain ⟨hz1, hz2⟩ := (mem_filter.mp hz').2
            exact mem_filter.mpr ⟨mem_univ _, fun ⟨y, hy⟩ ↦ hz1 ⟨y.1, hy⟩, hz2⟩
        exact (card_insert_of_notMem (show emb a ∉ univ.filter
          (fun z : Stub d ↦ z ∉ Set.range emb ∧ z.1 ∈ W) from fun h ↦
            (mem_filter.mp h).2.1 ⟨a, rfl⟩)).symm.trans_le (card_le_card hsub)
      have hih := ih emb' τ D' (fun x ↦ hσ x.1) (hD_sub huD) hD'W hmiss' (by omega)
      have hposD : 1 ≤ #D := card_pos.mpr ⟨u, huD⟩
      change _ ≤ (if (emb b).1 ∈ W then 1 else 0) +
        bfsHitCount W m_size steps (fun x ↦ (emb' x).1) D' τ
      by_cases hbW : (emb b).1 ∈ W
      · have hD'_card : #D' ≤ #D + 1 := by simp only [D', hbW, ↓reduceIte]; exact card_insert_le _ _
        simp only [hbW, ↓reduceIte] at hih ⊢; omega
      · have hD'_card : #D' = #D := by simp only [D', hbW, ↓reduceIte]
        simp only [hbW, ↓reduceIte] at hih ⊢; omega

/-- Cardinality of the connected component of `u` in the subgraph of `C.toSimpleGraph`
induced by `W` (returning `0` if `u ∉ W`). -/
noncomputable def inducedComponentCard {V : Type*} {d : V → ℕ}
    (C : Configuration d) (W : Finset V) (u : V) : ℕ := by
  classical
  exact if hu : u ∈ W then
    #(univ.filter (fun w : ↥(W : Set V) ↦
      (C.toSimpleGraph.induce (W : Set V)).Reachable ⟨u, hu⟩ w))
  else 0

theorem inducedComponentCard_def {V : Type*} {d : V → ℕ} (C : Configuration d)
    (W : Finset V) (u : V) [Decidable (u ∈ W)]
    [∀ hu : u ∈ W, DecidablePred ((C.toSimpleGraph.induce (W : Set V)).Reachable ⟨u, hu⟩)] :
    inducedComponentCard C W u =
      if hu : u ∈ W then
        #(univ.filter (fun w : ↥(W : Set V) ↦
          (C.toSimpleGraph.induce (W : Set V)).Reachable ⟨u, hu⟩ w))
      else 0 := by
  classical
  dsimp only [inducedComponentCard]
  split_ifs with hu
  · congr 1; ext w; simp
  · rfl

theorem inducedComponentCard_of_mem {V : Type*} {d : V → ℕ} (C : Configuration d)
    {W : Finset V} {u : V} (hu : u ∈ W)
    [DecidablePred ((C.toSimpleGraph.induce (W : Set V)).Reachable ⟨u, hu⟩)] :
    inducedComponentCard C W u =
      #(univ.filter (fun w : ↥(W : Set V) ↦
        (C.toSimpleGraph.induce (W : Set V)).Reachable ⟨u, hu⟩ w)) := by
  classical
  simp only [inducedComponentCard, hu, ↓reduceDIte]
  congr 1; ext w; simp

@[simp] theorem inducedComponentCard_of_notMem {V : Type*} {d : V → ℕ} (C : Configuration d)
    {W : Finset V} {u : V} (hu : u ∉ W) :
    inducedComponentCard C W u = 0 := by
  classical
  simp [inducedComponentCard, hu]

/-- The induced component of any vertex `u` in $G(C)[W]$ has cardinality at most $|W|$. -/
theorem inducedComponentCard_le_card {V : Type*} {d : V → ℕ} (C : Configuration d)
    (W : Finset V) (u : V) :
    inducedComponentCard C W u ≤ #W := by
  classical
  dsimp only [inducedComponentCard]
  split_ifs with hu
  · exact (card_filter_le _ _).trans_eq (by simp)
  · exact Nat.zero_le _

/-- Subcritical BFS exploration bound: if $W \subseteq V$ has maximum degree $\le M$,
$2 m_{\mathrm{size}} M < \sum_v d(v)$, and
$\frac{\sum_{v \in W} d(v)}{\sum_v d(v) - 2 m_{\mathrm{size}} M} \le q$ with $M q < 1$, then the
connected component of $u \in W$ in $G(C)[W]$ exceeds $m_{\mathrm{size}}$ with probability at
most $(e M q)^{m_{\mathrm{size}}}$. -/
theorem configProb_induced_component_gt_le {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {W : Finset V} {u : V} (hu : u ∈ W) {M m_size : ℕ}
    (hM : ∀ v ∈ W, d v ≤ M) (hsmall : 2 * m_size * M < degreeSequenceSum d)
    {q : ℝ} (hq_pos : 0 < q)
    (hq : (∑ v ∈ W, (d v : ℝ)) / ((degreeSequenceSum d : ℝ) - 2 * (m_size * M : ℝ)) ≤ q)
    (hm_pos : 0 < m_size) (hMq : (M : ℝ) * q < 1) :
    configProb d (fun C ↦ m_size < inducedComponentCard C W u) ≤
      (Real.exp 1 * (M : ℝ) * q) ^ m_size := by
  classical
  have hcard_eq : ∀ C : Configuration d,
      inducedComponentCard C W u = #(inducedReachFinset C W hu) :=
    fun C ↦ inducedComponentCard_of_mem C hu
  simp_rw [hcard_eq]
  by_cases hM0 : M = 0
  · subst hM0
    have hemp : univ.filter (fun C : Configuration d ↦ m_size < #(inducedReachFinset C W hu)) =
        ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro C hC
      have hsub1 : inducedReachFinset C W hu ⊆ {⟨u, hu⟩} := fun w hw ↦ by
        obtain ⟨walk⟩ := (mem_inducedReachFinset C W hu w).mp hw
        cases walk with
        | nil => exact mem_singleton_self _
        | @cons _ b _ hab _ =>
          obtain ⟨_, s, _⟩ := (Configuration.toSimpleGraph_adj C u b.1).mp hab
          rw [Nat.le_zero.mp (hM u hu)] at s; exact Fin.elim0 s
      have := ((mem_filter.mp hC).2).trans_le ((card_le_card hsub1).trans_eq (card_singleton _))
      omega
    rw [configProb_def, hemp, card_empty, Nat.cast_zero, zero_div]; simp [hm_pos.ne']
  · by_cases heven : Even (degreeSequenceSum d)
    · obtain ⟨m, hm⟩ := heven; have hm' : degreeSequenceSum d = 2 * m := by omega
      have hm_cast : (degreeSequenceSum d : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm'
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
      have hMq_pos : 0 < (M : ℝ) * q := mul_pos hM_pos hq_pos
      let t : ℝ := Real.log (1 / ((M : ℝ) * q))
      have ht_pos : 0 < t := Real.log_pos ((one_lt_div hMq_pos).mpr hMq)
      have hmgf := mgf_bfsHitCount_le W m_size (m_size * M) (by rw [card_stub, hm'])
        Sigma.fst {u} (by rw [← hm', ← mul_assoc]; exact hsmall) hq_pos.le
        (by rw [card_filter_stub_fst_mem, Nat.cast_sum, ← hm_cast, Nat.cast_mul]; exact hq)
        ht_pos.le
      rw [card_univ] at hmgf
      have hprob_le := configProb_markov_exp_le (Configuration.nonempty_of_even ⟨m, by omega⟩)
        (fun C ↦ (bfsHitCount W m_size (m_size * M) Sigma.fst {u} C : ℝ)) ht_pos.le
        (fun C hC ↦ Nat.cast_le.mpr (by
          simpa using bfsHitCount_ge_aux C hu hM hC (m_size * M) (Function.Embedding.refl _) C {u}
            (fun _ ↦ rfl) (mem_singleton_self u) (singleton_subset_iff.mpr hu)
            (fun z hz ↦ (hz ⟨z, rfl⟩).elim) (by omega))) hmgf
      have hexp_t : Real.exp t = 1 / ((M : ℝ) * q) := Real.exp_log (div_pos one_pos hMq_pos)
      have hpow_le : (1 - q + q * Real.exp t) ^ (m_size * M) ≤ (Real.exp 1) ^ m_size := by
        have hbase_le : 1 - q + q * Real.exp t ≤ Real.exp (1 / (M : ℝ)) := by
          rw [hexp_t]
          have : 1 - q + q * (1 / ((M : ℝ) * q)) = 1 + (1 / (M : ℝ) - q) := by field_simp; ring
          linarith [Real.add_one_le_exp (1 / (M : ℝ))]
        have hnonneg : 0 ≤ 1 - q + q * Real.exp t := by
          rw [hexp_t]; have : 1 ≤ 1 / ((M : ℝ) * q) := (one_le_div hMq_pos).mpr hMq.le; nlinarith
        calc (1 - q + q * Real.exp t) ^ (m_size * M) ≤ (Real.exp (1 / (M : ℝ))) ^ (m_size * M) :=
              pow_le_pow_left₀ hnonneg hbase_le _
          _ = Real.exp (((m_size * M : ℕ) : ℝ) * (1 / (M : ℝ))) := (Real.exp_nat_mul _ _).symm
          _ = (Real.exp 1) ^ m_size := by
              rw [show ((m_size * M : ℕ) : ℝ) * (1 / (M : ℝ)) = (m_size : ℝ) * 1 by
                push_cast; field_simp, Real.exp_nat_mul]
      have hexp_neg : Real.exp (-t * (m_size : ℝ)) = ((M : ℝ) * q) ^ m_size := by
        rw [show -t * (m_size : ℝ) = (m_size : ℝ) * (-t) by ring, Real.exp_nat_mul,
          Real.exp_neg, hexp_t, one_div, inv_inv]
      exact hprob_le.trans ((mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le).trans_eq
        (by rw [hexp_neg, ← mul_pow]; ring_nf))
    · rw [configProb_def, card_config_eq_zero_of_not_even heven, Nat.cast_zero, div_zero]
      exact pow_nonneg (by positivity) _

end ProbabilityTheory.ConfigurationModel
