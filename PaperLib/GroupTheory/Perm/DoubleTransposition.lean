module

public import PaperLib.GroupTheory.Perm.DoubleTransposition.Basic
public import PaperLib.GroupTheory.Perm.DoubleTransposition.SharedSwap
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Double Transpositions and the Jordan–Manning Primitivity Theorem

This module re-exports the double transposition foundation (`DoubleTransposition.Basic`) and
shared-transposition exclusion (`DoubleTransposition.SharedSwap`), completes the proof of the
Jordan–Manning theorem showing that any finite primitive permutation group of degree at least $9$
containing a double transposition contains the alternating group, and provides concrete sharpness
witnesses at degrees $5$ (via $D_{10}$) and $8$ (via $\mathrm{AGL}_3(2)$).

## Main declarations

- `Equiv.Perm.IsDoubleTransposition`, `Equiv.Perm.isDoubleTransposition_def`,
  `Equiv.Perm.isDoubleTransposition_iff_sq_eq_one_and_card_support` (from `Basic`).
- `Equiv.Perm.IsDoubleTransposition.isThreeCycle_mul_sq_of_card_inter_eq_one`,
  `Equiv.Perm.IsDoubleTransposition.isThreeCycle_or_fiveCycle_mul_of_card_inter_eq_three`,
  `Equiv.Perm.IsDoubleTransposition.exists_shared_swap_or_parallel_of_card_inter_eq_two`
  (from `Basic`).
- `Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isDoubleTransposition_mem`,
  `Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isDoubleTransposition_mem_of_natCard`:
  Jordan–Manning theorem for finite primitive permutation groups of degree $\ge 9$ containing a
  double transposition.
- `Equiv.Perm.exists_isPreprimitive_not_alternatingGroup_le_fin_five`,
  `Equiv.Perm.exists_isPreprimitive_not_alternatingGroup_le_degree_eight`: sharpness witnesses at
  degrees $5$ and $8$.
-/

@[expose] public section

open Finset MulAction Subgroup

namespace Equiv.Perm

private lemma swapMul_eval_a {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) : (Equiv.swap a b * Equiv.swap c d) a = b := by
  rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left]

private lemma swapMul_eval_b {α : Type*} [DecidableEq α] {a b c d : α}
    (hbc : b ≠ c) (hbd : b ≠ d) : (Equiv.swap a b * Equiv.swap c d) b = a := by
  rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_right]

private lemma swapMul_eval_c {α : Type*} [DecidableEq α] {a b c d : α}
    (had : a ≠ d) (hbd : b ≠ d) : (Equiv.swap a b * Equiv.swap c d) c = d := by
  rw [Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]

private lemma swapMul_eval_d {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (hbc : b ≠ c) : (Equiv.swap a b * Equiv.swap c d) d = c := by
  rw [Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

private lemma swapMul_eval_other {α : Type*} [DecidableEq α] {a b c d x : α}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d) :
    (Equiv.swap a b * Equiv.swap c d) x = x := by
  rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxc hxd, Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-! ### Jordan–Manning theorem (Case II and conclusion) -/

section JordanManning

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma caseII_card_ge_three {G : Subgroup (Perm α)}
    (hG : IsPreprimitive G α) (hcard : 9 ≤ Fintype.card α)
    (hno3 : ∀ σ ∈ G, ¬ σ.IsThreeCycle) (hno5 : ∀ σ ∈ G, ¬ (σ.IsCycle ∧ σ.support.card = 5))
    {x : Perm α} (hx : x ∈ G) (hxd : x.IsDoubleTransposition)
    (hparallel : ∀ {u v : Perm α} {a b c d : α},
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      u ∈ G → v ∈ G → u = Equiv.swap a b * Equiv.swap c d → v.IsDoubleTransposition →
      (u.support ∩ v.support).card = 2 →
      ∃ p ∈ ({a, b} : Finset α), ∃ q ∈ ({c, d} : Finset α), ∃ e f : α,
        e ∉ u.support ∧ f ∉ u.support ∧ e ≠ f ∧ v = Equiv.swap p e * Equiv.swap q f)
    {P : Finset (α × α)} (hP_ge2 : 2 ≤ P.card) (hP_ne12 : ∀ p ∈ P, p.1 ≠ p.2)
    (hP_disj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (hP_G : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Equiv.swap p.1 q.1 * Equiv.swap p.2 q.2 ∈ G)
    (hP_max : ∀ Q : Finset (α × α),
      (2 ≤ Q.card ∧ (∀ p ∈ Q, p.1 ≠ p.2) ∧
        (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
        (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Equiv.swap p.1 q.1 * Equiv.swap p.2 q.2 ∈ G)) →
      Q.card ≤ P.card) :
    3 ≤ P.card := by
  by_contra hlt3
  have hP2 : P.card = 2 := by omega
  obtain ⟨p₁, p₂, hp12, hP_eq⟩ := card_eq_two.mp hP2
  have hp₁ : p₁ ∈ P := by rw [hP_eq]; simp
  have hp₂ : p₂ ∈ P := by rw [hP_eq]; simp
  rcases hP_disj p₁ hp₁ p₂ hp₂ hp12 with ⟨h1, h2', h3, h4⟩
  set t := Equiv.swap p₁.1 p₂.1 * Equiv.swap p₁.2 p₂.2
  have htG : t ∈ G := hP_G p₁ hp₁ p₂ hp₂ hp12
  have ht_dt : t.IsDoubleTransposition :=
    ⟨p₁.1, p₂.1, p₁.2, p₂.2, h1, hP_ne12 p₁ hp₁, h2', h3.symm, hP_ne12 p₂ hp₂, h4, rfl⟩
  have ht_supp : t.support = {p₁.1, p₁.2, p₂.1, p₂.2} := by
    rw [IsDoubleTransposition.support_eq h1 (hP_ne12 p₁ hp₁) h2' h3.symm (hP_ne12 p₂ hp₂) h4 rfl]
    ext z; simp only [mem_insert, mem_singleton]; tauto
  obtain ⟨w, hwG, hwdt, hwin, hwout⟩ := exists_conj_straddle_of_isPreprimitive (U := t.support)
    hG hx hxd (by rw [ht_dt.card_support_eq_four]; omega)
    (by rw [ht_dt.card_support_eq_four]; omega)
  have hov := card_inter_eq_zero_or_two_or_four hno3 hno5 htG hwG ht_dt hwdt
  have hne0 : (t.support ∩ w.support).card ≠ 0 := by
    rw [inter_comm]; exact (card_pos.mpr hwin).ne'
  have hne4 : (t.support ∩ w.support).card ≠ 4 := fun h4 ↦ by
    have := card_sdiff_add_card_inter w.support t.support
    rw [inter_comm, h4, hwdt.card_support_eq_four] at this
    have := card_pos.mpr hwout; omega
  have h2 : (t.support ∩ w.support).card = 2 := by omega
  obtain ⟨u, hu, v, hv, e, f, he, hf, hef, hw_eq⟩ :=
    hparallel h1 (hP_ne12 p₁ hp₁) h2' h3.symm (hP_ne12 p₂ hp₂) h4 htG hwG rfl hwdt h2
  have hmake3 : ∀ {a₁ b₁ a₂ b₂ : α},
      a₁ ≠ b₁ → a₁ ≠ a₂ → a₁ ≠ b₂ → b₁ ≠ a₂ → b₁ ≠ b₂ → a₂ ≠ b₂ →
      e ∉ ({a₁, b₁, a₂, b₂} : Finset α) → f ∉ ({a₁, b₁, a₂, b₂} : Finset α) →
      Equiv.swap a₁ a₂ * Equiv.swap b₁ b₂ ∈ G →
      Equiv.swap a₁ e * Equiv.swap b₁ f ∈ G → False := by
    intro a₁ b₁ a₂ b₂ h_a1b1 h_a1a2 h_a1b2 h_b1a2 h_b1b2 h_a2b2 he4 hf4 ht' hw'
    set t' := Equiv.swap a₁ a₂ * Equiv.swap b₁ b₂
    set w' := Equiv.swap a₁ e * Equiv.swap b₁ f
    have he_ne : e ≠ a₁ ∧ e ≠ b₁ ∧ e ≠ a₂ ∧ e ≠ b₂ := by
      simp only [mem_insert, mem_singleton, not_or] at he4
      exact ⟨he4.1, he4.2.1, he4.2.2.1, he4.2.2.2⟩
    have hf_ne : f ≠ a₁ ∧ f ≠ b₁ ∧ f ≠ a₂ ∧ f ≠ b₂ := by
      simp only [mem_insert, mem_singleton, not_or] at hf4
      exact ⟨hf4.1, hf4.2.1, hf4.2.2.1, hf4.2.2.2⟩
    have htw' : Equiv.swap a₂ e * Equiv.swap b₂ f ∈ G := by
      have hconj : t' * w' * t'⁻¹ = Equiv.swap a₂ e * Equiv.swap b₂ f := by
        have hmul1 : t' * (Equiv.swap a₁ e * Equiv.swap b₁ f) * t'⁻¹ =
            (t' * Equiv.swap a₁ e * t'⁻¹) * (t' * Equiv.swap b₁ f * t'⁻¹) := by group
        rw [show w' = Equiv.swap a₁ e * Equiv.swap b₁ f from rfl, hmul1, conj_swap_eq,
          conj_swap_eq, show t' a₁ = a₂ from swapMul_eval_a h_a1b1 h_a1b2,
          show t' b₁ = b₂ from swapMul_eval_c h_a1b2 h_a2b2,
          show t' e = e from swapMul_eval_other he_ne.1 he_ne.2.2.1 he_ne.2.1 he_ne.2.2.2,
          show t' f = f from swapMul_eval_other hf_ne.1 hf_ne.2.2.1 hf_ne.2.1 hf_ne.2.2.2]
      exact hconj ▸ mul_mem (mul_mem ht' hw') (inv_mem ht')
    let P3 : Finset (α × α) := {(a₁, b₁), (a₂, b₂), (e, f)}
    have hP3_card : P3.card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [show (a₂, b₂) ≠ (e, f) from fun h ↦ he_ne.2.2.1 (congrArg Prod.fst h).symm]
      · simp [show (a₁, b₁) ≠ (a₂, b₂) from fun h ↦ h_a1a2 (congrArg Prod.fst h),
          show (a₁, b₁) ≠ (e, f) from fun h ↦ he_ne.1 (congrArg Prod.fst h).symm]
    have hle := hP_max P3 ⟨by omega, ?_, ?_, ?_⟩
    · omega
    · intro p hp; simp only [P3, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    · intro p hp q hq hpq; simp only [P3, mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact False.elim (hpq rfl)
      · exact ⟨h_a1a2, h_a1b2, h_b1a2, h_b1b2⟩
      · exact ⟨he_ne.1.symm, hf_ne.1.symm, he_ne.2.1.symm, hf_ne.2.1.symm⟩
      · exact ⟨h_a1a2.symm, h_b1a2.symm, h_a1b2.symm, h_b1b2.symm⟩
      · exact False.elim (hpq rfl)
      · exact ⟨he_ne.2.2.1.symm, hf_ne.2.2.1.symm, he_ne.2.2.2.symm, hf_ne.2.2.2.symm⟩
      · exact ⟨he_ne.1, he_ne.2.1, hf_ne.1, hf_ne.2.1⟩
      · exact ⟨he_ne.2.2.1, he_ne.2.2.2, hf_ne.2.2.1, hf_ne.2.2.2⟩
      · exact False.elim (hpq rfl)
    · intro p hp q hq hpq; simp only [P3, mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact False.elim (hpq rfl)
      · exact ht'
      · exact hw'
      · rw [Equiv.swap_comm a₂ a₁, Equiv.swap_comm b₂ b₁]; exact ht'
      · exact False.elim (hpq rfl)
      · exact htw'
      · rw [Equiv.swap_comm e a₁, Equiv.swap_comm f b₁]; exact hw'
      · rw [Equiv.swap_comm e a₂, Equiv.swap_comm f b₂]; exact htw'
      · exact False.elim (hpq rfl)
  rw [ht_supp] at he hf
  have hmem_perm : ∀ {z a b c d : α}, z ∉ ({a, b, c, d} : Finset α) →
      z ∉ ({a, d, c, b} : Finset α) ∧ z ∉ ({c, b, a, d} : Finset α) ∧
      z ∉ ({c, d, a, b} : Finset α) := fun hz ↦ by
    simp only [mem_insert, mem_singleton, not_or] at hz ⊢
    exact ⟨⟨hz.1, hz.2.2.2, hz.2.2.1, hz.2.1⟩,
      ⟨hz.2.2.1, hz.2.1, hz.1, hz.2.2.2⟩,
      ⟨hz.2.2.1, hz.2.2.2, hz.1, hz.2.1⟩⟩
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact hmake3 (hP_ne12 p₁ hp₁) h1 h2' h3 h4 (hP_ne12 p₂ hp₂) he hf htG (hw_eq ▸ hwG)
  · exact hmake3 h2' h1 (hP_ne12 p₁ hp₁) (hP_ne12 p₂ hp₂).symm h4.symm h3.symm
      (hmem_perm he).1 (hmem_perm hf).1
      (by rw [Equiv.swap_comm p₂.2 p₁.2]; exact htG) (hw_eq ▸ hwG)
  · exact hmake3 h3.symm h1.symm (hP_ne12 p₂ hp₂) (hP_ne12 p₁ hp₁).symm h4 h2'
      (hmem_perm he).2.1 (hmem_perm hf).2.1
      (by rw [Equiv.swap_comm p₂.1 p₁.1]; exact htG) (hw_eq ▸ hwG)
  · exact hmake3 (hP_ne12 p₂ hp₂) h1.symm h3.symm h2'.symm h4.symm (hP_ne12 p₁ hp₁)
      (hmem_perm he).2.2 (hmem_perm hf).2.2
      (by rw [Equiv.swap_comm p₂.1 p₁.1, Equiv.swap_comm p₂.2 p₁.2]; exact htG) (hw_eq ▸ hwG)

/-- **Jordan–Manning theorem for double transpositions**: any finite primitive permutation group
of degree at least $9$ containing a double transposition contains the alternating group. -/
theorem alternatingGroup_le_of_isPreprimitive_of_isDoubleTransposition_mem
    {G : Subgroup (Perm α)} (hG : IsPreprimitive G α) (hcard : 9 ≤ Fintype.card α)
    {x : Perm α} (hx : x ∈ G) (hxd : x.IsDoubleTransposition) :
    alternatingGroup α ≤ G := by
  by_contra hnotAlt
  have hno3 : ∀ σ ∈ G, ¬ σ.IsThreeCycle := fun σ hσG h3 ↦
    hnotAlt (alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG h3 hσG)
  have hno5 : ∀ σ ∈ G, ¬ (σ.IsCycle ∧ σ.support.card = 5) := fun σ hσG ⟨hc, hs⟩ ↦
    hnotAlt (TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hG
      Nat.prime_five (by rw [Nat.card_eq_fintype_card]; omega) hc hs hσG)
  have hno_shared := not_exists_shared_swap_of_isPreprimitive hG hcard hno3 hno5
  have hparallel : ∀ {u v : Perm α} {a b c d : α},
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      u ∈ G → v ∈ G → u = Equiv.swap a b * Equiv.swap c d → v.IsDoubleTransposition →
      (u.support ∩ v.support).card = 2 →
      ∃ p ∈ ({a, b} : Finset α), ∃ q ∈ ({c, d} : Finset α), ∃ e f : α,
        e ∉ u.support ∧ f ∉ u.support ∧ e ≠ f ∧ v = Equiv.swap p e * Equiv.swap q f := by
    intro u v a b c d hab hac had hbc hbd hcd huG hvG hu hv hinter
    rcases IsDoubleTransposition.exists_shared_swap_or_parallel_of_card_inter_eq_two
        hab hac had hbc hbd hcd hu hv hinter with hsh | hpar
    · exfalso
      rcases hsh with ⟨p, q, r, s, t, w, hpq, hrs, htw, h1cl, h2cl, h1dt, h2dt, hne⟩
      have hcl_le : Subgroup.closure ({u, v} : _root_.Set (Perm α)) ≤ G := by
        rw [Subgroup.closure_le]
        rintro z (rfl | rfl) <;> assumption
      exact hno_shared ⟨p, q, r, s, t, w, hpq, hrs, htw, hcl_le h1cl, hcl_le h2cl, h1dt, h2dt, hne⟩
    · exact hpar
  let ValidPair (P : Finset (α × α)) : Prop :=
    2 ≤ P.card ∧ (∀ p ∈ P, p.1 ≠ p.2) ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Equiv.swap p.1 q.1 * Equiv.swap p.2 q.2 ∈ G)
  have hex_pair : ∃ P : Finset (α × α), ValidPair P := by
    rcases hxd with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hx_eq⟩
    refine ⟨{(a, c), (b, d)}, ?_, ?_, ?_, ?_⟩
    · rw [card_pair (fun h ↦ hab (congrArg Prod.fst h))]
    · intro p hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hac
      · exact hbd
    · intro p hp q hq hpq; simp only [mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact False.elim (hpq rfl)
      · exact ⟨hab, had, hbc.symm, hcd⟩
      · exact ⟨hab.symm, hbc, had.symm, hcd.symm⟩
      · exact False.elim (hpq rfl)
    · intro p hp q hq hpq; simp only [mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact False.elim (hpq rfl)
      · exact hx_eq ▸ hx
      · rw [Equiv.swap_comm b a, Equiv.swap_comm d c]; exact hx_eq ▸ hx
      · exact False.elim (hpq rfl)
  classical
  let validPairs : Finset (Finset (α × α)) := Finset.univ.filter ValidPair
  obtain ⟨P, hP_mem, hP_max⟩ := Finset.exists_max_image validPairs Finset.card
    (let ⟨P₀, hP₀⟩ := hex_pair; ⟨P₀, mem_filter.mpr ⟨mem_univ _, hP₀⟩⟩)
  rcases (mem_filter.mp hP_mem).2 with ⟨hP_ge2, hP_ne12, hP_disj, hP_G⟩
  let fiber (p : α × α) : Finset α := {p.1, p.2}
  have hfiber_card : ∀ p ∈ P, (fiber p).card = 2 := fun p hp ↦ card_pair (hP_ne12 p hp)
  have hfiber_disj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → _root_.Disjoint (fiber p) (fiber q) := by
    intro p hp q hq hpq
    rcases hP_disj p hp q hq hpq with ⟨h1, h2, h3, h4⟩
    rw [Finset.disjoint_left]
    intro z hzp hzq; simp only [fiber, mem_insert, mem_singleton] at hzp hzq
    rcases hzp with rfl | rfl <;> rcases hzq with h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
  set U := P.biUnion fiber
  have hU_card : U.card = 2 * P.card := by
    rw [card_biUnion (fun p hp q hq hpq ↦ hfiber_disj p hp q hq hpq)]
    rw [sum_congr rfl (fun p hp ↦ hfiber_card p hp), sum_const, smul_eq_mul, mul_comm]
  have hpair_dt : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (Equiv.swap p.1 q.1 * Equiv.swap p.2 q.2).support = fiber p ∪ fiber q ∧
        (Equiv.swap p.1 q.1 * Equiv.swap p.2 q.2).IsDoubleTransposition := by
    intro p hp q hq hpq
    rcases hP_disj p hp q hq hpq with ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ⟨p.1, q.1, p.2, q.2, h1, hP_ne12 p hp, h2, h3.symm, hP_ne12 q hq, h4, rfl⟩⟩
    rw [IsDoubleTransposition.support_eq h1 (hP_ne12 p hp) h2 h3.symm (hP_ne12 q hq) h4 rfl]
    ext z; simp [fiber]; tauto
  have hP_ge3 : 3 ≤ P.card :=
    caseII_card_ge_three hG hcard hno3 hno5 hx hxd hparallel hP_ge2 hP_ne12 hP_disj hP_G
      (fun Q hQ ↦ hP_max Q (mem_filter.mpr ⟨mem_univ _, hQ⟩))
  have hhit1_all : ∀ w ∈ G, w.IsDoubleTransposition → ∀ p ∈ P, (w.support ∩ fiber p).card = 1 →
      ∀ q ∈ P, (w.support ∩ fiber q).card = 1 := by
    intro w hwG hwdt p hp h1 q hq
    by_cases hpq : p = q
    · rwa [← hpq]
    · have hov := card_inter_eq_zero_or_two_or_four hno3 hno5 hwG (hP_G p hp q hq hpq)
        hwdt (hpair_dt p hp q hq hpq).2
      have hsplit : (w.support ∩ (Equiv.swap p.1 q.1 * Equiv.swap p.2 q.2).support).card =
          (w.support ∩ fiber p).card + (w.support ∩ fiber q).card := by
        rw [(hpair_dt p hp q hq hpq).1, inter_union_distrib_left, card_union_of_disjoint]
        exact (hfiber_disj p hp q hq hpq).mono inter_subset_right inter_subset_right
      have hq_le : (w.support ∩ fiber q).card ≤ 2 :=
        (card_le_card inter_subset_right).trans_eq (hfiber_card q hq)
      omega
  by_cases hU_full : U.card = Fintype.card α
  · -- Subcase IIa: `U = univ`, so `P.card ≥ 5`.
    have hP5 : 5 ≤ P.card := by omega
    obtain ⟨p₀, hp₀⟩ := card_pos.mp (by omega : 0 < P.card)
    have hnot_block : ¬ IsBlock G (fiber p₀ : _root_.Set α) := fun hB ↦ by
      rcases hB.subsingleton_or_eq_univ with hsub | huniv
      · exact (hP_ne12 p₀ hp₀) (hsub (by simp [fiber]) (by simp [fiber]))
      · have : fiber p₀ = Finset.univ := Finset.coe_injective (by simpa using huniv)
        have h2 := hfiber_card p₀ hp₀; rw [this, card_univ] at h2; omega
    rw [isBlock_iff_smul_eq_of_mem] at hnot_block
    push Not at hnot_block
    obtain ⟨g, x₀, hx₀, hgx₀, hneq⟩ := hnot_block
    set gf₀ : Finset α := (fiber p₀).image (g : Perm α)
    have hgf₀_card : gf₀.card = 2 := by
      rw [card_image_of_injective _ (g : Perm α).injective, hfiber_card p₀ hp₀]
    have hgf₀_inter : (gf₀ ∩ fiber p₀).card = 1 := by
      have hge1 : 1 ≤ (gf₀ ∩ fiber p₀).card := card_pos.mpr
        ⟨(g : Perm α) x₀, mem_inter.mpr ⟨mem_image_of_mem _ hx₀, hgx₀⟩⟩
      have hle2 : (gf₀ ∩ fiber p₀).card ≤ 2 :=
        (card_le_card inter_subset_right).trans_eq (hfiber_card p₀ hp₀)
      have hne2 : (gf₀ ∩ fiber p₀).card ≠ 2 := fun h2 ↦ by
        have hEq : gf₀ ∩ fiber p₀ = fiber p₀ :=
          eq_of_subset_of_card_le inter_subset_right (by rw [h2, hfiber_card p₀ hp₀])
        have hsub : fiber p₀ ⊆ gf₀ := by rw [← hEq]; exact inter_subset_left
        have heq : gf₀ = fiber p₀ :=
          (eq_of_subset_of_card_le hsub (by rw [hgf₀_card, hfiber_card p₀ hp₀])).symm
        apply hneq; ext z
        simpa [gf₀, _root_.Set.mem_smul_set, Subgroup.smul_def, Perm.smul_def] using
          congrArg (fun S : Finset α ↦ z ∈ S) heq
      omega
    obtain ⟨p₁, hp₁e, p₂, hp₂e, hp₁₂⟩ := one_lt_card.mp
      (by rw [card_erase_of_mem hp₀]; omega : 1 < (P.erase p₀).card)
    have hp₁ : p₁ ∈ P := mem_of_mem_erase hp₁e
    have hp₂ : p₂ ∈ P := mem_of_mem_erase hp₂e
    obtain ⟨y₀, hy₀⟩ := card_pos.mp (by
      have := card_sdiff_add_card_inter (fiber p₀) gf₀
      rw [inter_comm, hgf₀_inter, hfiber_card p₀ hp₀] at this; omega : 0 < (fiber p₀ \ gf₀).card)
    have hmust : ∀ p ∈ P, p₀ ≠ p → y₀ ∈ (fiber p).image (g : Perm α) := by
      intro p hp hp₀p
      set t := Equiv.swap p₀.1 p.1 * Equiv.swap p₀.2 p.2
      set gP : Perm α := g.1
      set w := gP * t * gP⁻¹
      have hwG : w ∈ G := mul_mem (mul_mem g.2 (hP_G p₀ hp₀ p hp hp₀p)) (inv_mem g.2)
      have hwdt : w.IsDoubleTransposition := (hpair_dt p₀ hp₀ p hp hp₀p).2.conj gP
      have hw_supp : w.support = gf₀ ∪ (fiber p).image gP := by
        ext z
        have h1 : z ∈ w.support ↔ gP.symm z ∈ t.support := by
          simp only [w, mem_support, Perm.mul_apply, Perm.inv_def]
          exact ⟨fun h heq ↦ h (by rw [heq, Equiv.apply_symm_apply]),
            fun h heq ↦ h (by simpa using congrArg gP.symm heq)⟩
        rw [h1, (hpair_dt p₀ hp₀ p hp hp₀p).1, mem_union, mem_union, mem_image, mem_image]
        exact ⟨fun h ↦ h.imp (fun hu ↦ ⟨_, hu, Equiv.apply_symm_apply _ _⟩)
            (fun hu ↦ ⟨_, hu, Equiv.apply_symm_apply _ _⟩),
          fun h ↦ h.imp (fun ⟨u, hu, heq⟩ ↦ by subst heq; rwa [Equiv.symm_apply_apply])
            (fun ⟨u, hu, heq⟩ ↦ by subst heq; rwa [Equiv.symm_apply_apply])⟩
      by_contra hy₀_notP
      have hcard1 : (w.support ∩ fiber p₀).card = 1 := by
        have heq : w.support ∩ fiber p₀ = gf₀ ∩ fiber p₀ := by
          ext z; simp only [hw_supp, mem_inter, mem_union]
          constructor
          · rintro ⟨hz | hz, hz0⟩
            · exact ⟨hz, hz0⟩
            · by_cases hzg : z ∈ gf₀
              · exact ⟨hzg, hz0⟩
              · have hsd : (fiber p₀ \ gf₀).card = 1 := by
                  have := card_sdiff_add_card_inter (fiber p₀) gf₀
                  rw [inter_comm, hgf₀_inter, hfiber_card p₀ hp₀] at this; omega
                obtain ⟨u, hu⟩ := card_eq_one.mp hsd
                have hzy : z = y₀ := (mem_singleton.mp (hu ▸ mem_sdiff.mpr ⟨hz0, hzg⟩)).trans
                  (mem_singleton.mp (hu ▸ hy₀)).symm
                exact False.elim (hy₀_notP (hzy ▸ hz))
          · rintro ⟨hzg, hz0⟩; exact ⟨Or.inl hzg, hz0⟩
        rw [heq, hgf₀_inter]
      have hall := hhit1_all w hwG hwdt p₀ hp₀ hcard1
      have hsum : (P.biUnion (fun q ↦ w.support ∩ fiber q)).card = P.card := by
        rw [card_biUnion (fun q₁ hq₁ q₂ hq₂ hne ↦
          (hfiber_disj q₁ hq₁ q₂ hq₂ hne).mono inter_subset_right inter_subset_right)]
        rw [sum_congr rfl (fun q hq ↦ hall q hq), sum_const, smul_eq_mul, mul_one]
      have hsub : P.biUnion (fun q ↦ w.support ∩ fiber q) ⊆ w.support := by
        intro z hz; rw [mem_biUnion] at hz; rcases hz with ⟨q, _, hq⟩; exact (mem_inter.mp hq).1
      have hle4 := (card_le_card hsub).trans_eq hwdt.card_support_eq_four; omega
    obtain ⟨u₁, hu₁, heq₁⟩ := mem_image.mp (hmust p₁ hp₁ (ne_of_mem_erase hp₁e).symm)
    obtain ⟨u₂, hu₂, heq₂⟩ := mem_image.mp (hmust p₂ hp₂ (ne_of_mem_erase hp₂e).symm)
    exact Finset.disjoint_left.mp (hfiber_disj p₁ hp₁ p₂ hp₂ hp₁₂) hu₁
      (((g : Perm α).injective (heq₁.trans heq₂.symm)) ▸ hu₂)
  · -- Subcase IIb: `U.card < Fintype.card α`.
    have hU_lt : U.card < Fintype.card α := Nat.lt_of_le_of_ne (card_le_univ U) hU_full
    obtain ⟨w, hwG, hwdt, hwin, hwout⟩ := exists_conj_straddle_of_isPreprimitive hG hx hxd
      (by omega : 1 < U.card) hU_lt
    by_cases hhit1 : ∃ p ∈ P, (w.support ∩ fiber p).card = 1
    · rcases hhit1 with ⟨p₁, hp₁, hp₁_1⟩
      have hall := hhit1_all w hwG hwdt p₁ hp₁ hp₁_1
      have hsum : (w.support ∩ U).card = P.card := by
        have heq : w.support ∩ U = P.biUnion (fun q ↦ w.support ∩ fiber q) := by
          ext z; simp only [U, mem_inter, mem_biUnion]
          exact ⟨fun ⟨hz, q, hq, hzq⟩ ↦ ⟨q, hq, hz, hzq⟩,
            fun ⟨q, hq, hz, hzq⟩ ↦ ⟨hz, q, hq, hzq⟩⟩
        rw [heq, card_biUnion (fun q₁ hq₁ q₂ hq₂ hne ↦
          (hfiber_disj q₁ hq₁ q₂ hq₂ hne).mono inter_subset_right inter_subset_right)]
        rw [sum_congr rfl (fun q hq ↦ hall q hq), sum_const, smul_eq_mul, mul_one]
      have htot := card_sdiff_add_card_inter w.support U
      have := card_pos.mpr hwout
      rw [hwdt.card_support_eq_four, hsum] at htot
      have hP3 : P.card = 3 := by omega
      obtain ⟨q₁, q₂, q₃, h12, h13, h23, hP_eq⟩ := card_eq_three.mp hP3
      have hq₁ : q₁ ∈ P := by rw [hP_eq]; simp
      have hq₂ : q₂ ∈ P := by rw [hP_eq]; simp
      have hq₃ : q₃ ∈ P := by rw [hP_eq]; simp
      have hex_side : ∀ q ∈ P, (q.1 ∈ w.support ∧ q.2 ∉ w.support) ∨
          (q.2 ∈ w.support ∧ q.1 ∉ w.support) := by
        intro q hq
        have h1 := hall q hq
        by_cases hq1w : q.1 ∈ w.support
        · left; refine ⟨hq1w, fun hq2w ↦ ?_⟩
          have hsub : fiber q ⊆ w.support ∩ fiber q := by
            intro z hz; simp only [fiber, mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_inter.mpr ⟨hq1w, by simp [fiber]⟩
            · exact mem_inter.mpr ⟨hq2w, by simp [fiber]⟩
          have := card_le_card hsub; rw [hfiber_card q hq, h1] at this; omega
        · right; refine ⟨?_, hq1w⟩
          obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (w.support ∩ fiber q).card)
          rw [mem_inter, show fiber q = {q.1, q.2} from rfl, mem_insert, mem_singleton] at hz
          rcases hz with ⟨hzw, rfl | rfl⟩
          · exact False.elim (hq1w hzw)
          · exact hzw
      have hcontra_same : ∀ {r s : α × α}, r ∈ P → s ∈ P → r ≠ s →
          (r.1 ∈ w.support ∧ s.1 ∈ w.support ∧ r.2 ∉ w.support ∧ s.2 ∉ w.support) ∨
          (r.2 ∈ w.support ∧ s.2 ∈ w.support ∧ r.1 ∉ w.support ∧ s.1 ∉ w.support) → False := by
        intro r s hr hs hrs hsame
        set t := Equiv.swap r.1 s.1 * Equiv.swap r.2 s.2
        have htG : t ∈ G := hP_G r hr s hs hrs
        have ht_supp : t.support = fiber r ∪ fiber s := (hpair_dt r hr s hs hrs).1
        have hinter2 : (t.support ∩ w.support).card = 2 := by
          rw [inter_comm, ht_supp, inter_union_distrib_left, card_union_of_disjoint
            ((hfiber_disj r hr s hs hrs).mono inter_subset_right inter_subset_right),
            hall r hr, hall s hs]
        rcases hP_disj r hr s hs hrs with ⟨h1, h2', h3, h4⟩
        obtain ⟨u, hu, v, hv, e, f, he_nt, hf_nt, hef, hw_eq⟩ :=
          hparallel h1 (hP_ne12 r hr) h2' h3.symm (hP_ne12 s hs) h4 htG hwG rfl hwdt hinter2
        have hu_t : u ∈ t.support := by
          rw [ht_supp]; simp only [mem_union, fiber, mem_insert, mem_singleton] at hu ⊢; tauto
        have hv_t : v ∈ t.support := by
          rw [ht_supp]; simp only [mem_union, fiber, mem_insert, mem_singleton] at hv ⊢; tauto
        have huf : u ≠ f := fun h ↦ hf_nt (h ▸ hu_t)
        have hue : u ≠ e := fun h ↦ he_nt (h ▸ hu_t)
        have hvf : v ≠ f := fun h ↦ hf_nt (h ▸ hv_t)
        have huv : u ≠ v := by
          simp only [mem_insert, mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact hP_ne12 r hr
          · exact h2'
          · exact h3.symm
          · exact hP_ne12 s hs
        have hu_w : u ∈ w.support := by
          rw [hw_eq, mem_support, swapMul_eval_a huv huf]; exact hue.symm
        have hv_w : v ∈ w.support := by
          rw [hw_eq, mem_support, swapMul_eval_c huf hef]; exact hvf.symm
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hsame with ⟨_, _, hr2, hs2⟩ | ⟨_, _, hr1, hs1⟩
        · rcases hv with rfl | rfl
          · exact hr2 hv_w
          · exact hs2 hv_w
        · rcases hu with rfl | rfl
          · exact hr1 hu_w
          · exact hs1 hu_w
      rcases hex_side q₁ hq₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases hex_side q₂ hq₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
        rcases hex_side q₃ hq₃ with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩
      · exact hcontra_same hq₁ hq₂ h12 (Or.inl ⟨h1a, h2a, h1b, h2b⟩)
      · exact hcontra_same hq₁ hq₂ h12 (Or.inl ⟨h1a, h2a, h1b, h2b⟩)
      · exact hcontra_same hq₁ hq₃ h13 (Or.inl ⟨h1a, h3a, h1b, h3b⟩)
      · exact hcontra_same hq₂ hq₃ h23 (Or.inr ⟨h2a, h3a, h2b, h3b⟩)
      · exact hcontra_same hq₂ hq₃ h23 (Or.inl ⟨h2a, h3a, h2b, h3b⟩)
      · exact hcontra_same hq₁ hq₃ h13 (Or.inr ⟨h1a, h3a, h1b, h3b⟩)
      · exact hcontra_same hq₁ hq₂ h12 (Or.inr ⟨h1a, h2a, h1b, h2b⟩)
      · exact hcontra_same hq₁ hq₂ h12 (Or.inr ⟨h1a, h2a, h1b, h2b⟩)
    · push Not at hhit1
      have h02 : ∀ p ∈ P, (w.support ∩ fiber p).card = 0 ∨ (w.support ∩ fiber p).card = 2 := by
        intro p hp
        have hle : (w.support ∩ fiber p).card ≤ 2 :=
          (card_le_card inter_subset_right).trans_eq (hfiber_card p hp)
        have := hhit1 p hp; omega
      obtain ⟨u₀, hu₀⟩ := hwin
      rw [mem_inter] at hu₀
      obtain ⟨p₁, hp₁, hu₀p₁⟩ := mem_biUnion.mp hu₀.2
      have hp₁_card2 : (w.support ∩ fiber p₁).card = 2 := by
        rcases h02 p₁ hp₁ with h0 | h2
        · exact False.elim (notMem_empty u₀ ((card_eq_zero.mp h0) ▸ mem_inter.mpr ⟨hu₀.1, hu₀p₁⟩))
        · exact h2
      have hp₁_sub : fiber p₁ ⊆ w.support := by
        have hEq : w.support ∩ fiber p₁ = fiber p₁ :=
          eq_of_subset_of_card_le inter_subset_right (by rw [hp₁_card2, hfiber_card p₁ hp₁])
        rw [← hEq]; exact inter_subset_left
      have hp₁_only : ∀ p ∈ P, p ≠ p₁ → _root_.Disjoint w.support (fiber p) := by
        intro p hp hne
        rcases h02 p hp with h0 | h2
        · rwa [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
        · have hsub : fiber p ⊆ w.support := by
            have hEq : w.support ∩ fiber p = fiber p :=
              eq_of_subset_of_card_le inter_subset_right (by rw [h2, hfiber_card p hp])
            rw [← hEq]; exact inter_subset_left
          have h4 : (fiber p₁ ∪ fiber p).card = 4 := by
            have hd : _root_.Disjoint (fiber p₁) (fiber p) := hfiber_disj p₁ hp₁ p hp hne.symm
            rw [card_union_of_disjoint hd, hfiber_card p₁ hp₁, hfiber_card p hp]
          have hsubU : fiber p₁ ∪ fiber p ⊆ w.support ∩ U := by
            intro x hx; rw [mem_union] at hx
            rcases hx with hx | hx
            · exact mem_inter.mpr ⟨hp₁_sub hx, mem_biUnion.mpr ⟨p₁, hp₁, hx⟩⟩
            · exact mem_inter.mpr ⟨hsub hx, mem_biUnion.mpr ⟨p, hp, hx⟩⟩
          have htot := card_sdiff_add_card_inter w.support U
          have hpos := card_pos.mpr hwout
          have h4le := h4 ▸ card_le_card hsubU
          rw [hwdt.card_support_eq_four] at htot; omega
      obtain ⟨p₂, hp₂e⟩ := card_pos.mp
        (by rw [card_erase_of_mem hp₁]; omega : 0 < (P.erase p₁).card)
      have hp₂ : p₂ ∈ P := mem_of_mem_erase hp₂e
      have hp₁₂ : p₁ ≠ p₂ := (ne_of_mem_erase hp₂e).symm
      set t := Equiv.swap p₁.1 p₂.1 * Equiv.swap p₁.2 p₂.2
      have htG : t ∈ G := hP_G p₁ hp₁ p₂ hp₂ hp₁₂
      have ht_supp : t.support = fiber p₁ ∪ fiber p₂ := (hpair_dt p₁ hp₁ p₂ hp₂ hp₁₂).1
      have hinter2 : (t.support ∩ w.support).card = 2 := by
        rw [inter_comm, ht_supp, inter_union_distrib_left,
          Finset.disjoint_iff_inter_eq_empty.mp (hp₁_only p₂ hp₂ hp₁₂.symm), union_empty, hp₁_card2]
      rcases hP_disj p₁ hp₁ p₂ hp₂ hp₁₂ with ⟨h1, h2', h3, h4⟩
      obtain ⟨u, hu, v, hv, e, f, he_not_t, hf_not_t, hef, hw_eq⟩ :=
        hparallel h1 (hP_ne12 p₁ hp₁) h2' h3.symm (hP_ne12 p₂ hp₂) h4 htG hwG rfl hwdt hinter2
      have hu_eq : u = p₁.1 := by
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · rfl
        · exfalso
          have hp21_in : p₂.1 ∈ w.support := by
            rw [hw_eq, mem_support]
            have hne_f : p₂.1 ≠ f := fun h ↦ hf_not_t (h ▸ by rw [ht_supp]; simp [fiber])
            have hne_e : p₂.1 ≠ e := fun h ↦ he_not_t (h ▸ by rw [ht_supp]; simp [fiber])
            have hne_v : p₂.1 ≠ v := by
              simp only [mem_insert, mem_singleton] at hv
              rcases hv with rfl | rfl
              · exact h3.symm
              · exact hP_ne12 p₂ hp₂
            rw [swapMul_eval_a hne_v hne_f]; exact hne_e.symm
          exact Finset.disjoint_left.mp (hp₁_only p₂ hp₂ hp₁₂.symm) hp21_in (by simp [fiber])
      have hv_eq : v = p₁.2 := by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · rfl
        · exfalso
          have hp22_in : p₂.2 ∈ w.support := by
            rw [hw_eq, mem_support]
            have hne_f : p₂.2 ≠ f := fun h ↦ hf_not_t (h ▸ by rw [ht_supp]; simp [fiber])
            have huf : u ≠ f := fun h ↦ hf_not_t (h ▸ by rw [ht_supp, hu_eq]; simp [fiber])
            rw [swapMul_eval_c huf hef]; exact hne_f.symm
          exact Finset.disjoint_left.mp (hp₁_only p₂ hp₂ hp₁₂.symm) hp22_in (by simp [fiber])
      rw [hu_eq, hv_eq] at hw_eq
      have he_notU : e ∉ U := fun heU ↦ by
        obtain ⟨q, hq, heq⟩ := mem_biUnion.mp heU
        have he_w : e ∈ w.support := by
          rw [hw_eq, mem_support]
          have hep1 : e ≠ p₁.1 := fun h ↦ he_not_t (h ▸ by rw [ht_supp]; simp [fiber])
          have hep2 : e ≠ p₁.2 := fun h ↦ he_not_t (h ▸ by rw [ht_supp]; simp [fiber])
          rw [swapMul_eval_b hep2 hef]; exact hep1.symm
        by_cases hqp₁ : q = p₁
        · subst hqp₁; exact he_not_t (by rw [ht_supp]; exact mem_union_left _ heq)
        · exact Finset.disjoint_left.mp (hp₁_only q hq hqp₁) he_w heq
      have hf_notU : f ∉ U := fun hfU ↦ by
        obtain ⟨q, hq, hfq⟩ := mem_biUnion.mp hfU
        have hf_w : f ∈ w.support := by
          rw [hw_eq, mem_support]
          have hep2 : e ≠ p₁.2 := fun h ↦ he_not_t (h ▸ by rw [ht_supp]; simp [fiber])
          have hfp2 : f ≠ p₁.2 := fun h ↦ hf_not_t (h ▸ by rw [ht_supp]; simp [fiber])
          rw [swapMul_eval_d (hP_ne12 p₁ hp₁) hep2]; exact hfp2.symm
        by_cases hqp₁ : q = p₁
        · subst hqp₁; exact hf_not_t (by rw [ht_supp]; exact mem_union_left _ hfq)
        · exact Finset.disjoint_left.mp (hp₁_only q hq hqp₁) hf_w hfq
      have hef_notP : (e, f) ∉ P := fun hmem ↦
        he_notU (mem_biUnion.mpr ⟨(e, f), hmem, by simp [fiber]⟩)
      have hall_ef : ∀ q ∈ P, Equiv.swap q.1 e * Equiv.swap q.2 f ∈ G := by
        intro q hq
        by_cases hqp₁ : q = p₁
        · rw [hqp₁, ← hw_eq]; exact hwG
        · set tq := Equiv.swap p₁.1 q.1 * Equiv.swap p₁.2 q.2
          have htqG : tq ∈ G := hP_G p₁ hp₁ q hq (Ne.symm hqp₁)
          rcases hP_disj p₁ hp₁ q hq (Ne.symm hqp₁) with ⟨_, hq2, _, _⟩
          have hconj : tq * w * tq⁻¹ = Equiv.swap q.1 e * Equiv.swap q.2 f := by
            rw [hw_eq]
            have hmul1 : tq * (Equiv.swap p₁.1 e * Equiv.swap p₁.2 f) * tq⁻¹ =
                (tq * Equiv.swap p₁.1 e * tq⁻¹) * (tq * Equiv.swap p₁.2 f * tq⁻¹) := by group
            rw [hmul1, conj_swap_eq, conj_swap_eq]
            have he_not_q : e ∉ tq.support := fun h ↦ he_notU (by
              rw [(hpair_dt p₁ hp₁ q hq (Ne.symm hqp₁)).1, mem_union] at h
              rcases h with h | h
              · exact mem_biUnion.mpr ⟨p₁, hp₁, h⟩
              · exact mem_biUnion.mpr ⟨q, hq, h⟩)
            have hf_not_q : f ∉ tq.support := fun h ↦ hf_notU (by
              rw [(hpair_dt p₁ hp₁ q hq (Ne.symm hqp₁)).1, mem_union] at h
              rcases h with h | h
              · exact mem_biUnion.mpr ⟨p₁, hp₁, h⟩
              · exact mem_biUnion.mpr ⟨q, hq, h⟩)
            rw [show tq p₁.1 = q.1 from swapMul_eval_a (hP_ne12 p₁ hp₁) hq2,
                show tq p₁.2 = q.2 from swapMul_eval_c hq2 (hP_ne12 q hq),
                notMem_support.mp he_not_q, notMem_support.mp hf_not_q]
          exact hconj ▸ mul_mem (mul_mem htqG hwG) (inv_mem htqG)
      have hnew_valid : ValidPair (insert (e, f) P) := by
        refine ⟨by rw [card_insert_of_notMem hef_notP]; omega, ?_, ?_, ?_⟩
        · intro q hq; rw [mem_insert] at hq
          rcases hq with rfl | hq
          · exact hef
          · exact hP_ne12 q hq
        · intro q₁ hq₁ q₂ hq₂ hne; rw [mem_insert] at hq₁ hq₂
          have hne_ef : ∀ q ∈ P, e ≠ q.1 ∧ e ≠ q.2 ∧ f ≠ q.1 ∧ f ≠ q.2 := fun q hq ↦
            ⟨fun h ↦ he_notU (h ▸ mem_biUnion.mpr ⟨q, hq, by simp [fiber]⟩),
             fun h ↦ he_notU (h ▸ mem_biUnion.mpr ⟨q, hq, by simp [fiber]⟩),
             fun h ↦ hf_notU (h ▸ mem_biUnion.mpr ⟨q, hq, by simp [fiber]⟩),
             fun h ↦ hf_notU (h ▸ mem_biUnion.mpr ⟨q, hq, by simp [fiber]⟩)⟩
          rcases hq₁ with rfl | hq₁ <;> rcases hq₂ with rfl | hq₂
          · exact False.elim (hne rfl)
          · exact hne_ef q₂ hq₂
          · rcases hne_ef q₁ hq₁ with ⟨a1, a2, a3, a4⟩
            exact ⟨a1.symm, a3.symm, a2.symm, a4.symm⟩
          · exact hP_disj q₁ hq₁ q₂ hq₂ hne
        · intro q₁ hq₁ q₂ hq₂ hne; rw [mem_insert] at hq₁ hq₂
          rcases hq₁ with rfl | hq₁ <;> rcases hq₂ with rfl | hq₂
          · exact False.elim (hne rfl)
          · rw [Equiv.swap_comm e q₂.1, Equiv.swap_comm f q₂.2]; exact hall_ef q₂ hq₂
          · exact hall_ef q₁ hq₁
          · exact hP_G q₁ hq₁ q₂ hq₂ hne
      have hle_max := hP_max (insert (e, f) P) (mem_filter.mpr ⟨mem_univ _, hnew_valid⟩)
      rw [card_insert_of_notMem hef_notP] at hle_max; omega

/-- `Nat.card` variant of `alternatingGroup_le_of_isPreprimitive_of_isDoubleTransposition_mem`. -/
theorem alternatingGroup_le_of_isPreprimitive_of_isDoubleTransposition_mem_of_natCard
    {G : Subgroup (Perm α)} (hG : IsPreprimitive G α) (hcard : 9 ≤ Nat.card α)
    {x : Perm α} (hx : x ∈ G) (hxd : x.IsDoubleTransposition) :
    alternatingGroup α ≤ G :=
  alternatingGroup_le_of_isPreprimitive_of_isDoubleTransposition_mem hG
    (by rwa [← Nat.card_eq_fintype_card]) hx hxd

end JordanManning

/-! ### Sharpness witnesses at degrees $5$ and $8$ -/

section Sharpness

/-- **Degree-$5$ sharpness witness**: the dihedral group $D_{10} \le \mathrm{Sym}(\mathrm{Fin}\ 5)$
is primitive of prime degree $5$, contains a double transposition $(1\ 4)(2\ 3)$, and does not
contain $A_5$. -/
theorem exists_isPreprimitive_not_alternatingGroup_le_fin_five :
    ∃ G : Subgroup (Perm (Fin 5)), IsPreprimitive G (Fin 5) ∧
      (∃ x ∈ G, x.IsDoubleTransposition) ∧ ¬ alternatingGroup (Fin 5) ≤ G := by
  let s : Perm (Fin 5) := Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3
  -- Realize `D₁₀` explicitly as the subgroup of affine maps `x ↦ ±x + c` on `Fin 5`.
  let G : Subgroup (Perm (Fin 5)) :=
    { carrier := {σ : Perm (Fin 5) |
        ∃ (ε : Bool) (c : Fin 5), ∀ x : Fin 5,
          σ x = if ε then x + c else -x + c}
      mul_mem' := by
        rintro σ τ ⟨ε₁, c₁, h₁⟩ ⟨ε₂, c₂, h₂⟩
        refine ⟨xor ε₁ ε₂ == false, if ε₁ then c₂ + c₁ else -c₂ + c₁, fun x ↦ ?_⟩
        rw [Perm.mul_apply, h₂ x, h₁]
        cases ε₁ <;> cases ε₂ <;> simp <;> abel
      one_mem' := ⟨true, 0, fun x ↦ by simp⟩
      inv_mem' := by
        rintro σ ⟨ε, c, h⟩
        refine ⟨ε, if ε then -c else c, fun x ↦ ?_⟩
        apply σ.injective
        rw [Perm.inv_def, Equiv.apply_symm_apply, h]
        cases ε
        · simp [add_assoc]
        · simp [add_assoc] }
  have hsG : s ∈ G := by
    refine ⟨false, 0, fun x ↦ ?_⟩
    fin_cases x <;> decide
  have htrans : IsPretransitive G (Fin 5) := by
    refine ⟨fun x y ↦ ?_⟩
    let σ : Perm (Fin 5) := Equiv.addRight (y - x)
    have hσG : σ ∈ G := ⟨true, y - x, fun z ↦ by simp [σ]⟩
    exact ⟨⟨σ, hσG⟩, by change x + (y - x) = y; abel⟩
  have hprim : IsPreprimitive G (Fin 5) :=
    IsPreprimitive.of_prime_card (by rw [Nat.card_fin]; exact Nat.prime_five)
  have hsdt : s.IsDoubleTransposition :=
    ⟨1, 4, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
  have hnotA5 : ¬ alternatingGroup (Fin 5) ≤ G := by
    intro hle
    let τ : Perm (Fin 5) := Equiv.swap (0 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 1
    have hτA5 : τ ∈ alternatingGroup (Fin 5) := by
      rw [mem_alternatingGroup, map_mul, sign_swap (by decide : (0 : Fin 5) ≠ 2),
        sign_swap (by decide : (0 : Fin 5) ≠ 1)]
      decide
    rcases hle hτA5 with ⟨ε, c, h⟩
    have hall : ∀ x : Fin 5, τ x = if ε then x + c else -x + c := h
    revert hall; revert c; revert ε; decide
  exact ⟨G, hprim, ⟨s, hsG, hsdt⟩, hnotA5⟩

/-- **Degree-$8$ boundary sharpness witness**: the affine general linear group $\mathrm{AGL}_3(2)$
acting on $\mathbb{F}_2^3$ (`Fin 3 → ZMod 2`) is primitive of degree $8$, contains a double
transposition (via a linear transvection), and does not contain $A_8$. -/
theorem exists_isPreprimitive_not_alternatingGroup_le_degree_eight :
    ∃ G : Subgroup (Perm (Fin 3 → ZMod 2)),
      Fintype.card (Fin 3 → ZMod 2) = 8 ∧
      IsPreprimitive G (Fin 3 → ZMod 2) ∧
      (∃ x ∈ G, x.IsDoubleTransposition) ∧
      ¬ alternatingGroup (Fin 3 → ZMod 2) ≤ G := by
  let V := Fin 3 → ZMod 2
  -- Define `AGL₃(2)` directly as the subgroup of permutations preserving affine midpoints
  -- (equivalently, `σ (u + v + w) = σ u + σ v + σ w` for all `u, v, w ∈ 𝔽₂³`).
  let G : Subgroup (Perm V) :=
    { carrier := {σ : Perm V | ∀ u v w : V, σ (u + v + w) = σ u + σ v + σ w}
      mul_mem' := fun {σ τ} hσ hτ u v w ↦ by
        simp only [Perm.mul_apply, hτ u v w, hσ (τ u) (τ v) (τ w)]
      one_mem' := fun _ _ _ ↦ rfl
      inv_mem' := fun {σ} hσ u v w ↦ by
        apply σ.injective
        rw [Perm.inv_def, Equiv.apply_symm_apply, hσ, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
  have hadd_self_z2 : ∀ x : ZMod 2, x + x = 0 := by decide
  have hz2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hadd_self : ∀ v : V, v + v = 0 := fun v ↦ by ext i; exact hadd_self_z2 (v i)
  -- `G` is 2-transitive on `V = 𝔽₂³`, hence primitive.
  have h2trans : IsMultiplyPretransitive G V 2 := by
    rw [is_two_pretransitive_iff]
    intro x₁ x₂ y₁ y₂ hx hy
    have hto_e0 : ∀ d : V, d ≠ 0 →
        ∃ L : Perm V, (∀ u v : V, L (u + v) = L u + L v) ∧ L d = ![1, 0, 0] := by
      intro d hd
      have hex_i : ∃ i : Fin 3, d i = 1 := by
        by_contra h; push Not at h
        apply hd; ext i
        rcases hz2_cases (d i) with h0 | h1
        · exact h0
        · exact False.elim (h i h1)
      obtain ⟨i₀, hi₀⟩ := hex_i
      let P : Perm V :=
        { toFun := fun v j ↦ v (Equiv.swap 0 i₀ j)
          invFun := fun v j ↦ v (Equiv.swap 0 i₀ j)
          left_inv := fun v ↦ by ext j; simp
          right_inv := fun v ↦ by ext j; simp }
      have hP_add : ∀ u v : V, P (u + v) = P u + P v := fun u v ↦ by ext j; rfl
      set d₁ := P d
      have hd₁0 : d₁ 0 = 1 := by simp [d₁, P, hi₀]
      let fT (v : V) : V := fun j ↦
        match j.1 with
        | 0 => v 0
        | 1 => v 1 + d₁ 1 * v 0
        | _ => v 2 + d₁ 2 * v 0
      let T : Perm V :=
        { toFun := fT
          invFun := fT
          left_inv := fun v ↦ by
            ext j; fin_cases j <;> simp [fT, add_assoc, hadd_self_z2]
          right_inv := fun v ↦ by
            ext j; fin_cases j <;> simp [fT, add_assoc, hadd_self_z2] }
      have hT_add : ∀ u v : V, T (u + v) = T u + T v := fun u v ↦ by
        ext ⟨n, hj⟩
        change fT (u + v) ⟨n, hj⟩ = fT u ⟨n, hj⟩ + fT v ⟨n, hj⟩
        match n, hj with
        | 0, _ => rfl
        | 1, _ =>
          change (u 1 + v 1) + d₁ 1 * (u 0 + v 0) = (u 1 + d₁ 1 * u 0) + (v 1 + d₁ 1 * v 0)
          rw [mul_add]; abel
        | 2, _ =>
          change (u 2 + v 2) + d₁ 2 * (u 0 + v 0) = (u 2 + d₁ 2 * u 0) + (v 2 + d₁ 2 * v 0)
          rw [mul_add]; abel
        | _ + 3, hj => omega
      refine ⟨T * P, fun u v ↦ by simp [Perm.mul_apply, hP_add, hT_add], ?_⟩
      change fT d₁ = ![1, 0, 0]
      ext j; fin_cases j <;> simp [fT, hd₁0, hadd_self_z2]
    have hex_lin : ∀ d d' : V, d ≠ 0 → d' ≠ 0 →
        ∃ L : Perm V, (∀ u v : V, L (u + v) = L u + L v) ∧ L d = d' := by
      intro d d' hd hd'
      obtain ⟨L₁, hL₁, h1⟩ := hto_e0 d hd
      obtain ⟨L₂, hL₂, h2⟩ := hto_e0 d' hd'
      have hL₂_inv : ∀ u v : V, L₂⁻¹ (u + v) = L₂⁻¹ u + L₂⁻¹ v := fun u v ↦ by
        apply L₂.injective
        rw [Perm.inv_def, Equiv.apply_symm_apply, hL₂, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
      refine ⟨L₂⁻¹ * L₁, fun u v ↦ by simp [Perm.mul_apply, hL₁, hL₂_inv], ?_⟩
      rw [Perm.mul_apply, h1, ← h2, Perm.inv_def, Equiv.symm_apply_apply]
    have hd1 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.symm
    have hd2 : y₂ - y₁ ≠ 0 := sub_ne_zero.mpr hy.symm
    obtain ⟨L, hL_add, hLd⟩ := hex_lin (x₂ - x₁) (y₂ - y₁) hd1 hd2
    have hL0 : L 0 = 0 := by
      have h00 := hL_add 0 0; rw [add_zero] at h00
      have h' := congrArg (fun z ↦ z + L 0) h00
      simpa [hadd_self] using h'.symm
    -- Build affine map `σ v = L (v - x₁) + y₁`.
    let σ : Perm V := Equiv.addRight y₁ * L * Equiv.addRight (-x₁)
    have hσ_app : ∀ v : V, σ v = L (v + -x₁) + y₁ := fun _ ↦ rfl
    have hσG : σ ∈ G := fun u v w ↦ by
      simp only [hσ_app]
      have hsum : u + v + w + -x₁ = (u + -x₁) + (v + -x₁) + (w + -x₁) := by
        have hx0 : -x₁ + -x₁ = 0 := hadd_self (-x₁)
        calc u + v + w + -x₁ = u + v + w + (-x₁ + (-x₁ + -x₁)) := by rw [hx0, add_zero]
          _ = (u + -x₁) + (v + -x₁) + (w + -x₁) := by abel
      rw [hsum, hL_add, hL_add]
      have hy0 : y₁ + y₁ = 0 := hadd_self y₁
      calc L (u + -x₁) + L (v + -x₁) + L (w + -x₁) + y₁
          = L (u + -x₁) + L (v + -x₁) + L (w + -x₁) + (y₁ + (y₁ + y₁)) := by rw [hy0, add_zero]
        _ = (L (u + -x₁) + y₁) + (L (v + -x₁) + y₁) + (L (w + -x₁) + y₁) := by abel
    refine ⟨⟨σ, hσG⟩, ?_, ?_⟩
    · change σ x₁ = y₁
      rw [hσ_app, add_neg_cancel, hL0, zero_add]
    · change σ x₂ = y₂
      rw [hσ_app, ← sub_eq_add_neg, hLd, sub_add_cancel]
  have hprim : IsPreprimitive G V := isPreprimitive_of_is_two_pretransitive h2trans
  -- Construct an explicit linear transvection `τ (v₀, v₁, v₂) = (v₀ + v₁, v₁, v₂)`:
  -- It moves the 4 vectors with `v₁ = 1` in two disjoint pairs: `(0,1,0) ↔ (1,1,0)` and
  -- `(0,1,1) ↔ (1,1,1)`, so it is a double transposition in `G`!
  let a : V := ![0, 1, 0]
  let b : V := ![1, 1, 0]
  let c : V := ![0, 1, 1]
  let d : V := ![1, 1, 1]
  let τ : Perm V := Equiv.swap a b * Equiv.swap c d
  let fτ (v : V) : V := fun j ↦
    match j.1 with
    | 0 => v 0 + v 1
    | 1 => v 1
    | _ => v 2
  have hτ_eval : ∀ v : V, τ v = fτ v := by
    intro v
    have hv : v = ![v 0, v 1, v 2] := by ext j; fin_cases j <;> rfl
    rw [hv]
    rcases hz2_cases (v 0) with h0 | h0 <;> rcases hz2_cases (v 1) with h1 | h1 <;>
      rcases hz2_cases (v 2) with h2 | h2 <;> rw [h0, h1, h2] <;> decide
  have hτG : τ ∈ G := fun u v w ↦ by
    rw [hτ_eval, hτ_eval, hτ_eval, hτ_eval]
    ext ⟨n, hj⟩
    change fτ (u + v + w) ⟨n, hj⟩ = fτ u ⟨n, hj⟩ + fτ v ⟨n, hj⟩ + fτ w ⟨n, hj⟩
    match n, hj with
    | 0, _ =>
      change (u 0 + v 0 + w 0) + (u 1 + v 1 + w 1) = (u 0 + u 1) + (v 0 + v 1) + (w 0 + w 1)
      abel
    | 1, _ => rfl
    | 2, _ => rfl
    | _ + 3, hj => omega
  have hτdt : τ.IsDoubleTransposition :=
    ⟨a, b, c, d, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
  -- Show `¬ alternatingGroup V ≤ G`: the 3-cycle `((0,0,0), (1,0,0), (0,1,0))` is in `A₈`
  -- but does not preserve `u + v + w` (check `u = 0, v = e₀, w = e₂`).
  have hnotA8 : ¬ alternatingGroup V ≤ G := by
    intro hle
    let p₀ : V := ![0, 0, 0]
    let p₁ : V := ![1, 0, 0]
    let p₂ : V := ![0, 1, 0]
    let p₃ : V := ![0, 0, 1]
    let γ : Perm V := Equiv.swap p₀ p₂ * Equiv.swap p₀ p₁
    have hγA8 : γ ∈ alternatingGroup V := by
      rw [mem_alternatingGroup, map_mul, sign_swap (by decide : p₀ ≠ p₂),
        sign_swap (by decide : p₀ ≠ p₁)]
      decide
    have hγG : γ ∈ G := hle hγA8
    have heq := hγG p₀ p₁ p₃
    have hbad : γ (p₀ + p₁ + p₃) ≠ γ p₀ + γ p₁ + γ p₃ := by decide
    exact hbad heq
  exact ⟨G, by decide, hprim, ⟨τ, hτG, hτdt⟩, hnotA8⟩

end Sharpness

end Equiv.Perm
