module

public import PaperLib.Combinatorics.MatroidHodge.SubdivSeq

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperplane Resolution, Piecewise-Linear `γ`-Classes, and Dimension-Drop Vanishing

Builds on `SimplicialFan.SubdivSeq` to establish:

1. `IsResolvedBy`, `pushIntForm`, `exists_resolve_single`, and `exists_resolve_list`: finite
   2-cone subdivision resolution of any finite list of integer linear forms so every form has
   compatible signs on every 2-cone.
2. `gammaClass`, `gammaClass_eq_of_linForms`, `exists_cone_min`, and `isNef_gammaClass`:
   piecewise-linear divisor classes `γ` and their nefness.
3. `balancedDeg_gammaClass_pow_eq_zero_of_dep`: the linear-algebraic dimension-drop vanishing
   theorem for top powers of `γ` when ray vectors modulo constants are linearly dependent on every
   maximal cone.

## Main declarations
- `SimplicialFan.IsResolvedBy`, `SimplicialFan.pushIntForm`,
  `SimplicialFan.exists_resolve_single`, `SimplicialFan.exists_resolve_list`.
- `SimplicialFan.gammaClass`, `SimplicialFan.isNef_gammaClass`,
  `SimplicialFan.balancedDeg_gammaClass_pow_eq_zero_of_dep`.
-/

@[expose] public section

open Finset

namespace SimplicialFan

/-! ### 1. Hyperplane Resolution by 2-Cone Subdivisions -/

/-- A linear form `L : V → ℤ` is **resolved** on `S` if `0 ≤ L u * L v` on every 2-cone `{u, v}`. -/
def IsResolvedBy {V : Type} [Fintype V] [DecidableEq V]
    (S : SimplicialFan V) (L : V → ℤ) : Prop :=
  ∀ u v : V, ({u, v} : Finset V) ∈ S.cones → 0 ≤ L u * L v

/-- Induced integer linear form pushed forward along a `SubdivSeq`. -/
def pushIntForm {V₀ V : Type} [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V} (seq : SubdivSeq S₀ S)
    (L : V₀ → ℤ) (w : V) : ℤ :=
  ∑ v₀ : V₀, (seq.rayCoeff w v₀ : ℤ) * L v₀

lemma pushIntForm_apply {V₀ V : Type} [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V} (seq : SubdivSeq S₀ S)
    (L : V₀ → ℤ) (w : V) :
    pushIntForm seq L w = ∑ v₀ : V₀, (seq.rayCoeff w v₀ : ℤ) * L v₀ := rfl

@[simp] lemma pushIntForm_refl {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (L : V → ℤ) : pushIntForm (SubdivSeq.refl (S₀ := S)) L = L := by
  ext w; simp [pushIntForm]

@[simp] lemma pushIntForm_step_none {V₀ V : Type} [Fintype V₀] [DecidableEq V₀]
    [Fintype V] [DecidableEq V] {S₀ : SimplicialFan V₀} {S : SimplicialFan V}
    (seq : SubdivSeq S₀ S) (u v : V) (hne : u ≠ v) (hcone : ({u, v} : Finset V) ∈ S.cones)
    (L : V₀ → ℤ) :
    pushIntForm (seq.step u v hne hcone) L none = pushIntForm seq L u + pushIntForm seq L v := by
  simp only [pushIntForm, SubdivSeq.rayCoeff_step_none, Nat.cast_add, add_mul,
    Finset.sum_add_distrib]

@[simp] lemma pushIntForm_step_some {V₀ V : Type} [Fintype V₀] [DecidableEq V₀]
    [Fintype V] [DecidableEq V] {S₀ : SimplicialFan V₀} {S : SimplicialFan V}
    (seq : SubdivSeq S₀ S) (u v : V) (hne : u ≠ v) (hcone : ({u, v} : Finset V) ∈ S.cones)
    (L : V₀ → ℤ) (z : V) :
    pushIntForm (seq.step u v hne hcone) L (some z) = pushIntForm seq L z := rfl

lemma pushIntForm_trans {V₀ V₁ V₂ : Type}
    [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {S₀ : SimplicialFan V₀} {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    (seq₁ : SubdivSeq S₀ S₁) (seq₂ : SubdivSeq S₁ S₂) (L : V₀ → ℤ) :
    pushIntForm (seq₁.trans seq₂) L = pushIntForm seq₂ (pushIntForm seq₁ L) := by
  ext w
  simp only [pushIntForm, SubdivSeq.rayCoeff_trans, Nat.cast_sum, Nat.cast_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₀ _ ↦ by ring

lemma IsResolvedBy.subdiv {V : Type} [Fintype V] [DecidableEq V]
    {S : SimplicialFan V} {L : V → ℤ} (hres : S.IsResolvedBy L)
    (u v : V) (hne : u ≠ v) (hcone : ({u, v} : Finset V) ∈ S.cones) :
    (S.subdiv u v hne hcone).IsResolvedBy (Option.elim' (L u + L v) L) := by
  intro a b hab
  rcases a with _ | a <;> rcases b with _ | b
  · simp only [Option.elim'_none]; exact mul_self_nonneg _
  · have hmem := ((mem_subdiv_cones_of_mem_none S u v hne hcone (by simp)).mp hab).2
    have h1 : oldPart ({none, some b} : Finset (Option V)) = {b} := by ext z; simp
    rw [h1] at hmem
    have hub : ({u, b} : Finset V) ∈ S.cones := S.down_closed hmem (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
    have hvb : ({v, b} : Finset V) ∈ S.cones := S.down_closed hmem (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
    simp only [Option.elim'_none, Option.elim'_some, add_mul]
    exact add_nonneg (hres u b hub) (hres v b hvb)
  · have hmem := ((mem_subdiv_cones_of_mem_none S u v hne hcone (by simp)).mp hab).2
    have h1 : oldPart ({some a, none} : Finset (Option V)) = {a} := by ext z; simp
    rw [h1] at hmem
    have hua : ({a, u} : Finset V) ∈ S.cones := S.down_closed hmem (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
    have hva : ({a, v} : Finset V) ∈ S.cones := S.down_closed hmem (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
    simp only [Option.elim'_none, Option.elim'_some, mul_add]
    exact add_nonneg (hres a u hua) (hres a v hva)
  · have hmem := ((mem_subdiv_cones_of_notMem_none S u v hne hcone (by simp)).mp hab).2
    have h1 : oldPart ({some a, some b} : Finset (Option V)) = {a, b} := by ext z; simp
    rw [h1] at hmem
    exact hres a b hmem

lemma IsResolvedBy.subdivSeq {V₀ V : Type}
    [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V} (seq : SubdivSeq S₀ S)
    {L : V₀ → ℤ} (hres : S₀.IsResolvedBy L) : S.IsResolvedBy (pushIntForm seq L) := by
  induction seq with
  | refl => rwa [pushIntForm_refl]
  | @iso V₁ _ _ _ _ _ S₁ _ _ e ih =>
    intro a b hab
    have hcone : ({e.toEquiv.symm a, e.toEquiv.symm b} : Finset V₁) ∈ S₁.cones := by
      have := (e.symm.cones_iff ({a, b} : Finset _)).mp hab
      simpa using this
    exact ih _ _ hcone
  | step s u v hne hcone ih =>
    have h := ih.subdiv u v hne hcone
    have hEq : pushIntForm (s.step u v hne hcone) L =
        Option.elim' (pushIntForm s L u + pushIntForm s L v) (pushIntForm s L) := by
      ext x; cases x with
      | none => exact pushIntForm_step_none s u v hne hcone L
      | some z => rfl
    rwa [hEq]

private lemma bad_weight_subdiv_lt {a b c : ℤ} (hab : a * b < 0) (hc : (a + b) * c < 0) :
    (a * c < 0 ∧ (a + b).natAbs + c.natAbs < a.natAbs + c.natAbs) ∨
    (b * c < 0 ∧ (a + b).natAbs + c.natAbs < b.natAbs + c.natAbs) := by
  rcases lt_or_gt_of_ne (show a ≠ 0 by intro h0; subst h0; simp at hab) with ha | ha
  · have hb : 0 < b := by nlinarith
    by_cases hsum : a + b < 0
    · have hc_pos : 0 < c := by nlinarith
      left; exact ⟨by nlinarith, by omega⟩
    · have hsum_pos : 0 < a + b := by
        by_contra hle; have h0 : a + b = 0 := by omega
        rw [h0, zero_mul] at hc; exact lt_irrefl 0 hc
      have hc_neg : c < 0 := by nlinarith
      right; exact ⟨by nlinarith, by omega⟩
  · have hb : b < 0 := by nlinarith
    by_cases hsum : a + b < 0
    · have hc_pos : 0 < c := by nlinarith
      right; exact ⟨by nlinarith, by omega⟩
    · have hsum_pos : 0 < a + b := by
        by_contra hle; have h0 : a + b = 0 := by omega
        rw [h0, zero_mul] at hc; exact lt_irrefl 0 hc
      have hc_neg : c < 0 := by nlinarith
      left; exact ⟨by nlinarith, by omega⟩

private def badPairs {V : Type} [Fintype V] [DecidableEq V]
    (S : SimplicialFan V) (L : V → ℤ) : Finset (Finset V) :=
  S.cones.filter fun e ↦ e.card = 2 ∧ ∃ u ∈ e, ∃ v ∈ e, L u * L v < 0

private def pairWeight {V : Type} (L : V → ℤ) (e : Finset V) : ℕ :=
  ∑ u ∈ e, (L u).natAbs

private lemma pairWeight_pair {V : Type} [DecidableEq V] (L : V → ℤ) {u v : V} (hne : u ≠ v) :
    pairWeight L {u, v} = (L u).natAbs + (L v).natAbs :=
  Finset.sum_pair hne

private def maxBadWeight {V : Type} [Fintype V] [DecidableEq V]
    (S : SimplicialFan V) (L : V → ℤ) : ℕ :=
  (badPairs S L).sup (pairWeight L)

private def countMaxBad {V : Type} [Fintype V] [DecidableEq V]
    (S : SimplicialFan V) (L : V → ℤ) : ℕ :=
  ((badPairs S L).filter fun e ↦ pairWeight L e = maxBadWeight S L).card

/-- Single-form hyperplane resolution: every integer function `L : V → ℤ` can be resolved by a
finite sequence of 2-cone subdivisions. -/
theorem exists_resolve_single {V : Type} [Fintype V] [DecidableEq V]
    (S : SimplicialFan V) (L : V → ℤ) :
    ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V') (S' : SimplicialFan V')
      (seq : SubdivSeq S S'), S'.IsResolvedBy (pushIntForm seq L) := by
  suffices h : ∀ (M C : ℕ) {V : Type} [Fintype V] [DecidableEq V]
      (S : SimplicialFan V) (L : V → ℤ),
      maxBadWeight S L ≤ M →
      (maxBadWeight S L = M → countMaxBad S L ≤ C) →
      ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V') (S' : SimplicialFan V')
        (seq : SubdivSeq S S'), S'.IsResolvedBy (pushIntForm seq L) from
    h (maxBadWeight S L) (countMaxBad S L) S L le_rfl (fun _ ↦ le_rfl)
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ihM =>
    intro C
    induction C with
    | zero =>
      intro V _ _ S L hM hC
      by_cases hne : (badPairs S L).Nonempty
      · by_cases hEq : maxBadWeight S L = M
        · obtain ⟨e, he_mem, he_max⟩ := Finset.exists_mem_eq_sup (badPairs S L) hne (pairWeight L)
          have hpos : 0 < countMaxBad S L :=
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he_mem, he_max.symm⟩⟩
          exact absurd (hC hEq) (by omega)
        · exact ihM (maxBadWeight S L) (by omega) (countMaxBad S L) S L le_rfl (fun _ ↦ le_rfl)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨V, ‹_›, ‹_›, S, SubdivSeq.refl, ?_⟩
        rw [pushIntForm_refl]
        intro u v huv
        by_contra hneg
        push Not at hneg
        have huv_ne : u ≠ v := by
          intro hEq; subst hEq; linarith [mul_self_nonneg (L u)]
        have hmem : ({u, v} : Finset V) ∈ badPairs S L :=
          Finset.mem_filter.mpr ⟨huv, Finset.card_pair huv_ne, u, by simp, v, by simp, hneg⟩
        rw [hne] at hmem
        exact Finset.notMem_empty _ hmem
    | succ C ihC =>
      intro V _ _ S L hM hC
      by_cases hEq : maxBadWeight S L = M
      · by_cases hne : (badPairs S L).Nonempty
        · obtain ⟨e₀, he₀_mem, he₀_max⟩ :=
            Finset.exists_mem_eq_sup (badPairs S L) hne (pairWeight L)
          have he₀_f := Finset.mem_filter.mp he₀_mem
          obtain ⟨u, v, huv_ne, he₀_eq⟩ := Finset.card_eq_two.mp he₀_f.2.1
          subst he₀_eq
          have huv_neg : L u * L v < 0 := by
            obtain ⟨a, ha, b, hb, hab⟩ := he₀_f.2.2
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd hab (not_lt.mpr (mul_self_nonneg _))
            · exact hab
            · rwa [mul_comm] at hab
            · exact absurd hab (not_lt.mpr (mul_self_nonneg _))
          let S₁ := S.subdiv u v huv_ne he₀_f.1
          let L₁ : Option V → ℤ := Option.elim' (L u + L v) L
          have hW : pairWeight L {u, v} = M := he₀_max.symm.trans hEq
          have hbad₁ : ∀ e ∈ badPairs S₁ L₁,
              (none ∈ e ∧ pairWeight L₁ e < M) ∨
              (none ∉ e ∧ oldPart e ∈ badPairs S L ∧ oldPart e ≠ {u, v} ∧
                pairWeight L₁ e = pairWeight L (oldPart e)) := by
            intro e he
            have hef := Finset.mem_filter.mp he
            obtain ⟨a, b, hab_ne, he_eq⟩ := Finset.card_eq_two.mp hef.2.1
            subst he_eq
            have hab_neg : L₁ a * L₁ b < 0 := by
              obtain ⟨x, hx, y, hy, hxy⟩ := hef.2.2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact absurd hxy (not_lt.mpr (mul_self_nonneg _))
              · exact hxy
              · rwa [mul_comm] at hxy
              · exact absurd hxy (not_lt.mpr (mul_self_nonneg _))
            rcases a with _ | a <;> rcases b with _ | b
            · exact absurd rfl hab_ne
            · left
              refine ⟨by simp, ?_⟩
              rw [pairWeight_pair L₁ hab_ne]
              change (L u + L v).natAbs + (L b).natAbs < M
              have htri := ((mem_subdiv_cones_of_mem_none S u v huv_ne he₀_f.1 (by simp)).mp
                hef.1).2
              have h1 : oldPart ({none, some b} : Finset (Option V)) = {b} := by ext z; simp
              rw [h1] at htri
              change (L u + L v) * L b < 0 at hab_neg
              rcases bad_weight_subdiv_lt huv_neg hab_neg with ⟨hub, hlt⟩ | ⟨hvb, hlt⟩
              · have hub_ne : u ≠ b := fun h ↦ by
                  subst h; linarith [mul_self_nonneg (L u)]
                have hub_mem : ({u, b} : Finset V) ∈ badPairs S L :=
                  Finset.mem_filter.mpr ⟨S.down_closed htri (by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                    tauto), Finset.card_pair hub_ne, u, by simp, b, by simp, hub⟩
                have hle : (L u).natAbs + (L b).natAbs ≤ M := by
                  rw [← pairWeight_pair L hub_ne, ← hEq]
                  exact Finset.le_sup (f := pairWeight L) hub_mem
                omega
              · have hvb_ne : v ≠ b := fun h ↦ by
                  subst h; linarith [mul_self_nonneg (L v)]
                have hvb_mem : ({v, b} : Finset V) ∈ badPairs S L :=
                  Finset.mem_filter.mpr ⟨S.down_closed htri (by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                    tauto), Finset.card_pair hvb_ne, v, by simp, b, by simp, hvb⟩
                have hle : (L v).natAbs + (L b).natAbs ≤ M := by
                  rw [← pairWeight_pair L hvb_ne, ← hEq]
                  exact Finset.le_sup (f := pairWeight L) hvb_mem
                omega
            · left
              refine ⟨by simp, ?_⟩
              rw [pairWeight_pair L₁ hab_ne]
              change (L a).natAbs + (L u + L v).natAbs < M
              have htri := ((mem_subdiv_cones_of_mem_none S u v huv_ne he₀_f.1 (by simp)).mp
                hef.1).2
              have h1 : oldPart ({some a, none} : Finset (Option V)) = {a} := by ext z; simp
              rw [h1] at htri
              change L a * (L u + L v) < 0 at hab_neg
              have hab_neg' : (L u + L v) * L a < 0 := by rwa [mul_comm]
              rcases bad_weight_subdiv_lt huv_neg hab_neg' with ⟨hua, hlt⟩ | ⟨hva, hlt⟩
              · have hua_ne : u ≠ a := fun h ↦ by
                  subst h; linarith [mul_self_nonneg (L u)]
                have hua_mem : ({u, a} : Finset V) ∈ badPairs S L :=
                  Finset.mem_filter.mpr ⟨S.down_closed htri (by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                    tauto), Finset.card_pair hua_ne, u, by simp, a, by simp, hua⟩
                have hle : (L u).natAbs + (L a).natAbs ≤ M := by
                  rw [← pairWeight_pair L hua_ne, ← hEq]
                  exact Finset.le_sup (f := pairWeight L) hua_mem
                omega
              · have hva_ne : v ≠ a := fun h ↦ by
                  subst h; linarith [mul_self_nonneg (L v)]
                have hva_mem : ({v, a} : Finset V) ∈ badPairs S L :=
                  Finset.mem_filter.mpr ⟨S.down_closed htri (by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                    tauto), Finset.card_pair hva_ne, v, by simp, a, by simp, hva⟩
                have hle : (L v).natAbs + (L a).natAbs ≤ M := by
                  rw [← pairWeight_pair L hva_ne, ← hEq]
                  exact Finset.le_sup (f := pairWeight L) hva_mem
                omega
            · right
              have hnotn : none ∉ ({some a, some b} : Finset (Option V)) := by simp
              have hold : oldPart ({some a, some b} : Finset (Option V)) = {a, b} := by
                ext z; simp
              have hcone := (mem_subdiv_cones_of_notMem_none S u v huv_ne he₀_f.1 hnotn).mp hef.1
              rw [hold] at hcone
              have hab_ne' : a ≠ b := fun h ↦ hab_ne (congrArg some h)
              change L a * L b < 0 at hab_neg
              refine ⟨hnotn, ?_, ?_, ?_⟩
              · rw [hold]
                exact Finset.mem_filter.mpr
                  ⟨hcone.2, Finset.card_pair hab_ne', a, by simp, b, by simp, hab_neg⟩
              · rw [hold]; intro hEq'
                apply hcone.1
                rw [hEq']; exact ⟨by simp, by simp⟩
              · rw [hold, pairWeight_pair L₁ hab_ne, pairWeight_pair L hab_ne']; rfl
          have hM₁ : maxBadWeight S₁ L₁ ≤ M := by
            refine Finset.sup_le fun e he ↦ ?_
            rcases hbad₁ e he with ⟨_, hlt⟩ | ⟨_, hold, _, hweq⟩
            · exact hlt.le
            · rw [hweq, ← hEq]; exact Finset.le_sup (f := pairWeight L) hold
          have hC₁ : maxBadWeight S₁ L₁ = M → countMaxBad S₁ L₁ ≤ C := by
            intro hEq₁
            have hinj : ∀ e ∈ (badPairs S₁ L₁).filter (fun e ↦ pairWeight L₁ e = M),
                oldPart e ∈ ((badPairs S L).filter (fun e ↦ pairWeight L e = M)).erase {u, v} := by
              intro e he
              have hef := Finset.mem_filter.mp he
              rcases hbad₁ e hef.1 with ⟨_, hlt⟩ | ⟨_, hold, hne_uv, hweq⟩
              · omega
              · exact Finset.mem_erase.mpr
                  ⟨hne_uv, Finset.mem_filter.mpr ⟨hold, hweq.symm.trans hef.2⟩⟩
            have hcard_le : ((badPairs S₁ L₁).filter (fun e ↦ pairWeight L₁ e = M)).card ≤
                (((badPairs S L).filter (fun e ↦ pairWeight L e = M)).erase {u, v}).card := by
              refine Finset.card_le_card_of_injOn oldPart hinj fun e₁ he₁ e₂ he₂ hEqO ↦ ?_
              have h1 := Finset.mem_filter.mp he₁
              have h2 := Finset.mem_filter.mp he₂
              have hn1 : none ∉ e₁ := by
                rcases hbad₁ e₁ h1.1 with ⟨_, hlt⟩ | ⟨hn, _, _, _⟩
                · omega
                · exact hn
              have hn2 : none ∉ e₂ := by
                rcases hbad₁ e₂ h2.1 with ⟨_, hlt⟩ | ⟨hn, _, _, _⟩
                · omega
                · exact hn
              rw [eq_map_some_of_notMem hn1, eq_map_some_of_notMem hn2, hEqO]
            have huv_in : ({u, v} : Finset V) ∈
                (badPairs S L).filter (fun e ↦ pairWeight L e = M) :=
              Finset.mem_filter.mpr ⟨he₀_mem, hW⟩
            have herase := Finset.card_erase_of_mem huv_in
            have hC_old := hC hEq
            unfold countMaxBad at hC_old ⊢
            rw [hEq₁]
            rw [hEq] at hC_old
            omega
          obtain ⟨V', _, _, S', seq₁, hres₁⟩ := ihC S₁ L₁ hM₁ hC₁
          let seq₀ : SubdivSeq S S₁ := SubdivSeq.refl.step u v huv_ne he₀_f.1
          have hL₁_eq : pushIntForm seq₀ L = L₁ := by
            ext x; cases x with
            | none =>
              rw [pushIntForm_step_none, pushIntForm_refl]; rfl
            | some z =>
              rw [pushIntForm_step_some, pushIntForm_refl]; rfl
          refine ⟨V', ‹_›, ‹_›, S', seq₀.trans seq₁, ?_⟩
          rwa [pushIntForm_trans, hL₁_eq]
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          refine ⟨V, ‹_›, ‹_›, S, SubdivSeq.refl, ?_⟩
          rw [pushIntForm_refl]
          intro u v huv
          by_contra hneg
          push Not at hneg
          have huv_ne : u ≠ v := fun hEq ↦ by subst hEq; linarith [mul_self_nonneg (L u)]
          have hmem : ({u, v} : Finset V) ∈ badPairs S L :=
            Finset.mem_filter.mpr ⟨huv, Finset.card_pair huv_ne, u, by simp, v, by simp, hneg⟩
          rw [hne] at hmem
          exact Finset.notMem_empty _ hmem
      · exact ihM (maxBadWeight S L) (by omega) (countMaxBad S L) S L le_rfl (fun _ ↦ le_rfl)

/-- Simultaneous resolution of any finite list of integer linear forms by 2-cone subdivisions. -/
theorem exists_resolve_list {V : Type} [Fintype V] [DecidableEq V]
    (S : SimplicialFan V) (Ls : List (V → ℤ)) :
    ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V') (S' : SimplicialFan V')
      (seq : SubdivSeq S S'), ∀ L ∈ Ls, S'.IsResolvedBy (pushIntForm seq L) := by
  induction Ls with
  | nil =>
    exact ⟨V, ‹_›, ‹_›, S, SubdivSeq.refl, fun _ h ↦ by simp at h⟩
  | cons L₀ Ls ih =>
    obtain ⟨V₁, _, _, S₁, seq₁, hres₁⟩ := ih
    obtain ⟨V₂, _, _, S₂, seq₂, hres₂⟩ := exists_resolve_single S₁ (pushIntForm seq₁ L₀)
    refine ⟨V₂, ‹_›, ‹_›, S₂, seq₁.trans seq₂, fun L hL ↦ ?_⟩
    rw [pushIntForm_trans]
    rcases List.mem_cons.mp hL with rfl | hmem
    · exact hres₂
    · exact (hres₁ L hmem).subdivSeq seq₂

/-! ### 2. Piecewise-Linear `γ`-Classes, Nefness, and Dimension-Drop Vanishing -/

/-- Piecewise-linear divisor class `∑ u, (v u e₀ - min_i v u i) • x_u` associated to a family of
coordinate functions `v : V → ι → ℝ` and basepoint `e₀ : ι`. -/
noncomputable def gammaClass {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (S : SimplicialFan V) (v : V → ι → ℝ) (e₀ : ι) : S.piece 1 :=
  ⟨∑ u : V, (v u e₀ - Finset.univ.inf' Finset.univ_nonempty (v u)) • S.rayClass u,
    Submodule.sum_mem _ fun u _ ↦ (S.piece 1).smul_mem _ (S.rayClass_mem_one u)⟩

lemma gammaClass_val {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (S : SimplicialFan V) (v : V → ι → ℝ) (e₀ : ι) :
    (gammaClass S v e₀).1 =
      ∑ u : V, (v u e₀ - Finset.univ.inf' Finset.univ_nonempty (v u)) • S.rayClass u := rfl

/-- When all pairwise differences `v · i - v · j` lie in `S.linForms`, `gammaClass S v e` is
independent of the basepoint `e : ι`. -/
lemma gammaClass_eq_of_linForms {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (S : SimplicialFan V) (v : V → ι → ℝ)
    (hlin : ∀ i j : ι, (fun u ↦ v u i - v u j) ∈ S.linForms) (e₁ e₂ : ι) :
    gammaClass S v e₁ = gammaClass S v e₂ := by
  apply Subtype.ext
  have hdiff : (gammaClass S v e₁).1 - (gammaClass S v e₂).1 = 0 := by
    simp only [gammaClass_val, ← Finset.sum_sub_distrib, ← sub_smul]
    have hEq : (∑ u : V, ((v u e₁ - Finset.univ.inf' Finset.univ_nonempty (v u)) -
        (v u e₂ - Finset.univ.inf' Finset.univ_nonempty (v u))) • S.rayClass u) =
        ∑ u : V, (v u e₁ - v u e₂) • S.rayClass u :=
      Finset.sum_congr rfl fun u _ ↦ by ring_nf
    rw [hEq]
    exact S.sum_smul_rayClass_eq_zero (hlin e₁ e₂)
  exact sub_eq_zero.mp hdiff

/-- Existence of a simultaneous minimizer on a cone `τ` when all pairwise differences have
compatible signs on 2-cones. -/
lemma exists_cone_min {V ι : Type} [Fintype V] [DecidableEq V] [Finite ι] [Nonempty ι]
    {S : SimplicialFan V} {v : V → ι → ℝ}
    (hcompat : ∀ u w : V, ({u, w} : Finset V) ∈ S.cones →
      ∀ i j : ι, 0 ≤ (v u i - v u j) * (v w i - v w j))
    {τ : Finset V} (hτ : τ ∈ S.cones) :
    ∃ e : ι, ∀ u ∈ τ, ∀ j : ι, v u e ≤ v u j := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have htot : ∀ i j : ι, (∀ u ∈ τ, v u i ≤ v u j) ∨ (∀ u ∈ τ, v u j ≤ v u i) := by
    intro i j
    by_contra h
    push Not at h
    obtain ⟨⟨u, hu, huj⟩, ⟨w, hw, hwi⟩⟩ := h
    have huw : ({u, w} : Finset V) ∈ S.cones := S.down_closed hτ fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hnn := hcompat u w huw i j
    nlinarith
  suffices h : ∀ (s : Finset ι), s.Nonempty → ∃ e ∈ s, ∀ u ∈ τ, ∀ j ∈ s, v u e ≤ v u j by
    obtain ⟨e, _, he⟩ := h Finset.univ Finset.univ_nonempty
    exact ⟨e, fun u hu j ↦ he u hu j (Finset.mem_univ j)⟩
  intro s hs
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · refine ⟨a, Finset.mem_insert_self a ∅, fun u _ j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact le_rfl
      · exact absurd hj' (Finset.notMem_empty j)
    · obtain ⟨e, he, hmin⟩ := ih ht
      rcases htot a e with hae | hea
      · refine ⟨a, Finset.mem_insert_self a t, fun u hu j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjt
        · exact le_rfl
        · exact (hae u hu).trans (hmin u hu j hjt)
      · refine ⟨e, Finset.mem_insert_of_mem he, fun u hu j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjt
        · exact hea u hu
        · exact hmin u hu j hjt

/-- Nefness of `gammaClass S v e₀` under linear-form membership and 2-cone sign compatibility. -/
theorem isNef_gammaClass {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (S : SimplicialFan V) (v : V → ι → ℝ)
    (hlin : ∀ i j : ι, (fun u ↦ v u i - v u j) ∈ S.linForms)
    (hcompat : ∀ u w : V, ({u, w} : Finset V) ∈ S.cones →
      ∀ i j : ι, 0 ≤ (v u i - v u j) * (v w i - v w j))
    (e₀ : ι) : S.IsNef (gammaClass S v e₀) := by
  intro τ hτ
  obtain ⟨e, he⟩ := exists_cone_min hcompat hτ
  refine ⟨fun u ↦ v u e - Finset.univ.inf' Finset.univ_nonempty (v u), ?_, ?_, ?_⟩
  · exact congrArg Subtype.val (gammaClass_eq_of_linForms S v hlin e₀ e)
  · intro u hu
    have hinf : Finset.univ.inf' Finset.univ_nonempty (v u) = v u e :=
      le_antisymm (Finset.inf'_le (v u) (Finset.mem_univ e))
        (Finset.le_inf' Finset.univ_nonempty (v u) fun j _ ↦ he u hu j)
    linarith
  · intro u _ _
    linarith [Finset.inf'_le (v u) (Finset.mem_univ e)]

/-- **Dimension-Drop Vanishing Theorem**: if `v : V → ι → ℝ` is linear-form compatible and
2-cone sign compatible on a balanced fan `T`, and on every maximal cone `τ` the vectors
`{v u mod ℝ · 1_ι : u ∈ τ}` are linearly dependent, then `deg_T(γ_T^{T.dim}) = 0`. -/
theorem balancedDeg_gammaClass_pow_eq_zero_of_dep :
    ∀ (k : ℕ) {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
      (T : SimplicialFan V) (hbal : T.IsBalanced),
      T.dim = k →
      ∀ (v : V → ι → ℝ),
        (∀ i j : ι, (fun u ↦ v u i - v u j) ∈ T.linForms) →
        (∀ u w : V, ({u, w} : Finset V) ∈ T.cones →
          ∀ i j : ι, 0 ≤ (v u i - v u j) * (v w i - v w j)) →
        (∀ τ ∈ T.cones, τ.card = T.dim →
          ∃ (lam : V → ℝ) (C : ℝ), (∃ w ∈ τ, lam w ≠ 0) ∧
            ∀ i : ι, ∑ w ∈ τ, lam w * v w i = C) →
        ∀ (e₀ : ι),
        T.balancedDeg hbal
          ⟨(gammaClass T v e₀).1 ^ T.dim,
            GradedAlgebra.pow_mem_of_mem_one T.piece (gammaClass T v e₀).2 T.dim⟩ = 0
  | 0, V, ι, _, _, _, _, T, _, hdim, _, _, _, hdep, _ => by
    obtain ⟨lam, _, ⟨w, hw, _⟩, _⟩ := hdep ∅ T.empty_mem (by simp [hdim])
    exact absurd hw (Finset.notMem_empty w)
  | m + 1, V, ι, _, _, _, _, T, hbal, hdim, v, hlin, hcompat, hdep, e₀ => by
    classical
    have hpow : (⟨(gammaClass T v e₀).1 ^ T.dim,
        GradedAlgebra.pow_mem_of_mem_one T.piece (gammaClass T v e₀).2 T.dim⟩ : T.piece T.dim) =
        ∑ u : V, (v u e₀ - Finset.univ.inf' Finset.univ_nonempty (v u)) •
          (⟨T.rayClass u * (gammaClass T v e₀).1 ^ (T.dim - 1), by
            have h1 := SetLike.GradedMul.mul_mem (T.rayClass_mem_one u)
              (GradedAlgebra.pow_mem_of_mem_one T.piece (gammaClass T v e₀).2 (T.dim - 1))
            rwa [show 1 + (T.dim - 1) = T.dim by omega] at h1⟩ : T.piece T.dim) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      rw [hdim, pow_succ', gammaClass_val, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      exact smul_mul_assoc _ _ _
    rw [hpow, map_sum]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [(T.balancedDeg hbal).map_smul]
    by_cases hcu : v u e₀ - Finset.univ.inf' Finset.univ_nonempty (v u) = 0
    · rw [hcu, zero_smul]
    · suffices hdeg0 : T.balancedDeg hbal
          ⟨T.rayClass u * (gammaClass T v e₀).1 ^ (T.dim - 1), by
            have h1 := SetLike.GradedMul.mul_mem (T.rayClass_mem_one u)
              (GradedAlgebra.pow_mem_of_mem_one T.piece (gammaClass T v e₀).2 (T.dim - 1))
            rwa [show 1 + (T.dim - 1) = T.dim by omega] at h1⟩ = 0 by
        rw [hdeg0, smul_zero]
      rw [T.balancedDeg_rayClass_mul hbal u
        ⟨(gammaClass T v e₀).1 ^ (T.dim - 1),
          GradedAlgebra.pow_mem_of_mem_one T.piece (gammaClass T v e₀).2 (T.dim - 1)⟩]
      let m_u : ℝ := Finset.univ.inf' Finset.univ_nonempty (v u)
      obtain ⟨e₁, _, he₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (v u)
      have he₁_eq : v u e₁ = m_u := he₁.symm
      let ι' : Type := {i : ι // v u i = m_u}
      let _ : Nonempty ι' := ⟨⟨e₁, he₁_eq⟩⟩
      let v' : T.StarVert u → ι' → ℝ := fun w i ↦ v w.1 i.1
      have hmin_eq : ∀ w : T.StarVert u,
          Finset.univ.inf' Finset.univ_nonempty (v w.1) =
            Finset.univ.inf' Finset.univ_nonempty (v' w) := by
        intro w
        apply le_antisymm
        · refine Finset.le_inf' Finset.univ_nonempty (v' w) fun i _ ↦ ?_
          exact Finset.inf'_le (v w.1) (Finset.mem_univ i.1)
        · refine Finset.le_inf' Finset.univ_nonempty (v w.1) fun i _ ↦ ?_
          by_cases hi : v u i = m_u
          · exact Finset.inf'_le (v' w) (Finset.mem_univ ⟨i, hi⟩)
          · have hgt : m_u < v u i :=
              lt_of_le_of_ne (Finset.inf'_le (v u) (Finset.mem_univ i)) (Ne.symm hi)
            have hnn := hcompat u w.1 w.2.2 i e₁
            have hle : v w.1 e₁ ≤ v w.1 i := by nlinarith
            exact (Finset.inf'_le (v' w) (Finset.mem_univ ⟨e₁, he₁_eq⟩)).trans hle
      have hstar_gamma : T.starPull u (gammaClass T v e₀).1 =
          (gammaClass (T.star u) v' ⟨e₁, he₁_eq⟩).1 := by
        rw [gammaClass_eq_of_linForms T v hlin e₀ e₁, gammaClass_val, map_sum]
        have hsum_sub : (∑ x : V, T.starPull u
            ((v x e₁ - Finset.univ.inf' Finset.univ_nonempty (v x)) • T.rayClass x)) =
            ∑ x ∈ (Finset.univ : Finset (T.StarVert u)).map ⟨Subtype.val, Subtype.val_injective⟩,
              T.starPull u ((v x e₁ - Finset.univ.inf' Finset.univ_nonempty (v x)) •
                T.rayClass x) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
          rw [map_smul]
          by_cases hxu : x = u
          · subst hxu; rw [he₁_eq, sub_self, zero_smul]
          · have hnot : ({u, x} : Finset V) ∉ T.cones := fun hcone ↦
              hx (Finset.mem_map.mpr ⟨⟨x, hxu, hcone⟩, Finset.mem_univ _, rfl⟩)
            rw [T.starPull_rayClass_of_notMem u x hxu hnot, smul_zero]
        rw [hsum_sub, Finset.sum_map, gammaClass_val]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        dsimp only [Function.Embedding.coeFn_mk]
        rw [map_smul, T.starPull_rayClass_of_mem u w, hmin_eq w]
      have harg_eq : (⟨T.starPull u ((gammaClass T v e₀).1 ^ (T.dim - 1)),
          T.starPull_mem_piece u
            (GradedAlgebra.pow_mem_of_mem_one T.piece (gammaClass T v e₀).2 (T.dim - 1))⟩ :
            (T.star u).piece (T.star u).dim) =
          ⟨(gammaClass (T.star u) v' ⟨e₁, he₁_eq⟩).1 ^ (T.star u).dim,
            GradedAlgebra.pow_mem_of_mem_one (T.star u).piece
              (gammaClass (T.star u) v' ⟨e₁, he₁_eq⟩).2 (T.star u).dim⟩ := by
        apply Subtype.ext
        change T.starPull u ((gammaClass T v e₀).1 ^ (T.dim - 1)) =
          (gammaClass (T.star u) v' ⟨e₁, he₁_eq⟩).1 ^ (T.star u).dim
        rw [map_pow, hstar_gamma]; rfl
      rw [harg_eq]
      refine balancedDeg_gammaClass_pow_eq_zero_of_dep m (T.star u) (hbal.star u)
        (by simp [hdim]) v' ?_ ?_ ?_ ⟨e₁, he₁_eq⟩
      · intro i j
        rw [mem_star_linForms_iff]
        refine ⟨fun x ↦ v x i.1 - v x j.1, hlin i.1 j.1, ?_, fun _ ↦ rfl⟩
        dsimp only; rw [i.2, j.2, sub_self]
      · intro w₁ w₂ hw₁₂ i j
        have hcone : ({w₁.1, w₂.1} : Finset V) ∈ T.cones := by
          have h1 := (mem_star_cones_iff T u).mp hw₁₂
          refine T.down_closed h1 fun z hz ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl
          · exact Or.inr ((T.mem_starLift_iff u _ _).mpr ⟨w₁, by simp, rfl⟩)
          · exact Or.inr ((T.mem_starLift_iff u _ _).mpr ⟨w₂, by simp, rfl⟩)
        exact hcompat w₁.1 w₂.1 hcone i.1 j.1
      · intro τ' hτ' hcard'
        let τ : Finset V := insert u (T.starLift u τ')
        have hτ : τ ∈ T.cones := (mem_star_cones_iff T u).mp hτ'
        have hu_not : u ∉ T.starLift u τ' := T.notMem_starLift u τ'
        have hτ_card : τ.card = T.dim := by
          rw [Finset.card_insert_of_notMem hu_not, T.card_starLift, hcard', star_dim]
          omega
        obtain ⟨lam, C, ⟨w₀, hw₀, hlam₀⟩, hsum⟩ := hdep τ hτ hτ_card
        refine ⟨fun w ↦ lam w.1, C - lam u * m_u, ?_, ?_⟩
        · by_contra hall
          push Not at hall
          have hlam_u : lam u ≠ 0 := by
            rcases Finset.mem_insert.mp hw₀ with rfl | hw₀'
            · exact hlam₀
            · obtain ⟨w, hwτ', rfl⟩ := (T.mem_starLift_iff u τ' _).mp hw₀'
              exact absurd (hall w hwτ') hlam₀
          have hconst : ∀ i : ι, lam u * v u i = C := fun i ↦ by
            have hi := hsum i
            rw [Finset.sum_insert hu_not] at hi
            have hrest : ∑ x ∈ T.starLift u τ', lam x * v x i = 0 := by
              refine Finset.sum_eq_zero fun x hx ↦ ?_
              obtain ⟨w, hwτ', rfl⟩ := (T.mem_starLift_iff u τ' _).mp hx
              rw [hall w hwτ', zero_mul]
            linarith
          have hve : v u e₀ = v u e₁ := mul_left_cancel₀ hlam_u ((hconst e₀).trans (hconst e₁).symm)
          exact hcu (by linarith [he₁_eq])
        · intro i
          have hi := hsum i.1
          rw [Finset.sum_insert hu_not, i.2] at hi
          have hlift : ∑ w ∈ τ', lam w.1 * v' w i = ∑ x ∈ T.starLift u τ', lam x * v x i.1 := by
            refine Finset.sum_nbij Subtype.val
              (fun w hw ↦ (T.mem_starLift_iff u τ' _).mpr ⟨w, hw, rfl⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun x hx ↦ by
                obtain ⟨w, hw, rfl⟩ := (T.mem_starLift_iff u τ' _).mp hx
                exact ⟨w, hw, rfl⟩)
              (fun _ _ ↦ rfl)
          linarith

end SimplicialFan
