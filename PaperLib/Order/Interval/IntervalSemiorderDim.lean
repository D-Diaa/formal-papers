module

public import PaperLib.Combinatorics.Enumerative.Fishburn.IntervalOrder
public import PaperLib.Order.Dimension.Basic
public import PaperLib.Order.Interval.Semiorder

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval Order and Semiorder Dimension Bounds

Defines the universal interval order `Order.UniversalIntervalOrder m` (`I_m`) and proves the
Bogart–Rabinovitch–Trotter interval-order dimension bound, Rabinovitch's semiorder `dim ≤ 3`
theorem, and the finite Scott–Suppes representation theorem.

## Main declarations

* `Order.UniversalIntervalOrder`, `Order.UniversalIntervalOrder.le_def`,
  `Order.UniversalIntervalOrder.lt_iff`: discrete closed-interval poset `I_m`.
* `Order.posetDim_le_universalIntervalOrder_of_isTwoPlusTwoFree`,
  `Order.bogartRabinovitchTrotter_intervalOrder_dim_le`,
  `Order.posetDim_le_of_isIntervalOrder_magnitude_le`: universal interval-order reduction and
  Sperner bound `posetDim α ≤ k + 2` whenever `magnitude α ≤ k.choose (k / 2)`.
* `Order.rabinovitch_semiorder_dim_le_three`,
  `Order.exists_scottSuppesRep_of_finite_isSemiorder`,
  `Order.exists_universalIntervalOrder_dim_witness`: Rabinovitch's bound, finite Scott–Suppes
  representation, and concrete `I_2` witness.
-/

public section

namespace Order

/-- The **universal interval order** `I_m` on `{ (a, b) : Fin m × Fin m | a ≤ b }`, ordered by
`[a, b] < [c, d] ↔ b < c`. -/
@[ext]
structure UniversalIntervalOrder (m : ℕ) where
  /-- Left endpoint of the closed interval. -/
  lo : Fin m
  /-- Right endpoint of the closed interval. -/
  hi : Fin m
  /-- Interval non-emptiness `lo ≤ hi`. -/
  lo_le_hi : lo ≤ hi

namespace UniversalIntervalOrder

instance instDecidableEq (m : ℕ) : DecidableEq (UniversalIntervalOrder m) := fun x y ↦ by
  rw [UniversalIntervalOrder.ext_iff]; exact inferInstance

instance instFintype (m : ℕ) : Fintype (UniversalIntervalOrder m) :=
  Fintype.ofEquiv {p : Fin m × Fin m // p.1 ≤ p.2}
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun x ↦ ⟨(x.lo, x.hi), x.lo_le_hi⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

instance instPartialOrder (m : ℕ) : PartialOrder (UniversalIntervalOrder m) where
  le x y := x = y ∨ x.hi < y.lo
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | h1
    · exact hyz
    · rcases hyz with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (lt_of_lt_of_le (h1.trans_le y.lo_le_hi) h2.le)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | h1
    · rfl
    · rcases hyx with rfl | h2
      · rfl
      · exact False.elim (lt_asymm (h1.trans_le y.lo_le_hi) (h2.trans_le x.lo_le_hi))

instance instDecidableLE (m : ℕ) :
    DecidableRel ((· ≤ ·) : UniversalIntervalOrder m → UniversalIntervalOrder m → Prop) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

instance instDecidableLT (m : ℕ) :
    DecidableRel ((· < ·) : UniversalIntervalOrder m → UniversalIntervalOrder m → Prop) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) (lt_iff_le_not_ge).symm

lemma le_def {m : ℕ} {x y : UniversalIntervalOrder m} :
    x ≤ y ↔ x = y ∨ x.hi < y.lo := Iff.rfl

@[simp, grind =]
lemma lt_iff {m : ℕ} {x y : UniversalIntervalOrder m} :
    x < y ↔ x.hi < y.lo := by
  rw [lt_iff_le_not_ge, le_def, le_def]
  constructor
  · rintro ⟨rfl | h, hny⟩; · exact (hny (Or.inl rfl)).elim
    · exact h
  · intro h
    refine ⟨Or.inr h, fun hyx ↦ ?_⟩
    rcases hyx with heq | h2
    · rw [heq] at h; exact lt_irrefl _ (h.trans_le x.lo_le_hi)
    · exact lt_asymm (h.trans_le y.lo_le_hi) (h2.trans_le x.lo_le_hi)

end UniversalIntervalOrder

/-- Every finite `(2 + 2)`-free partial order (equivalently, finite interval order) `α` with
`PaperLib.Order.magnitude α ≤ m` has `posetDim α ≤ max 2 (posetDim (UniversalIntervalOrder m))`.
-/
theorem posetDim_le_universalIntervalOrder_of_isTwoPlusTwoFree {α : Type*} [Fintype α]
    [DecidableEq α] [PartialOrder α] [DecidableLT α] (hα : PaperLib.Order.IsTwoPlusTwoFree α)
    {m : ℕ} (hm : PaperLib.Order.magnitude α ≤ m) :
    posetDim α ≤ max 2 (posetDim (UniversalIntervalOrder m)) := by
  by_cases htriv : Subsingleton α
  · rw [posetDim_of_subsingleton]; exact Nat.zero_le _
  · have hnt : Nontrivial α := not_subsingleton_iff_nontrivial.mp htriv
    set d := posetDim (UniversalIntervalOrder m)
    let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
    let toInt : α → UniversalIntervalOrder m := fun x ↦
      ⟨Fin.castLE hm (PaperLib.Order.level α x), Fin.castLE hm (PaperLib.Order.uplevel hα x),
        PaperLib.Order.level_le_uplevel hα x⟩
    by_cases hm1 : m ≤ 1
    · have hmax2 : max 2 d = 2 := by
        refine max_eq_left ?_
        have hsub : Subsingleton (UniversalIntervalOrder m) := ⟨fun x y ↦ by
          have h1 := x.lo.isLt; have h2 := y.lo.isLt
          have h3 := x.hi.isLt; have h4 := y.hi.isLt
          exact UniversalIntervalOrder.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
        have hd0 : d = 0 := @posetDim_of_subsingleton (UniversalIntervalOrder m) _ hsub
        omega
      rw [hmax2, posetDim_le_iff_nonempty_orderEmbedding_nat]
      have hno_lt : ∀ x y : α, ¬ x < y := fun x y hxy ↦ by
        have h := (PaperLib.Order.lt_iff_uplevel_lt_level hα x y).mp hxy
        have h1 := (PaperLib.Order.uplevel hα x).isLt
        have h2 := (PaperLib.Order.level α y).isLt
        omega
      refine ⟨{ toFun := fun x r ↦ if r = 0 then (e x).val else Fintype.card α - (e x).val
                inj' := fun x y hxy ↦ e.injective (Fin.ext (by
                  have h0 := congr_fun hxy 0
                  change (e x).val = (e y).val at h0
                  exact h0))
                map_rel_iff' := fun {x y} ↦ ⟨fun h ↦ ?_, fun h r ↦ ?_⟩ }⟩
      · have h0 := h 0
        have h1 := h 1
        change (e x).val ≤ (e y).val at h0
        change Fintype.card α - (e x).val ≤ Fintype.card α - (e y).val at h1
        have heq : (e x).val = (e y).val := by
          have hxl := (e x).isLt
          have hyl := (e y).isLt
          omega
        exact (e.injective (Fin.ext heq)) ▸ le_rfl
      · rcases eq_or_lt_of_le h with rfl | hlt
        · exact le_rfl
        · exact (hno_lt x y hlt).elim
    · have hm2 : 2 ≤ m := by omega
      have hd2 : 2 ≤ d := by
        rw [two_le_posetDim_iff]
        refine ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.mk_le_mk.mpr (by omega)⟩,
          ⟨⟨1, by omega⟩, ⟨1, by omega⟩, le_rfl⟩, ?_, ?_⟩
        · intro h
          rcases UniversalIntervalOrder.le_def.mp h with heq | hlt
          · have hlo : (0 : ℕ) = 1 := congrArg (fun z : UniversalIntervalOrder m ↦ z.lo.val) heq
            omega
          · exact Nat.lt_irrefl 1 hlt
        · intro h
          rcases UniversalIntervalOrder.le_def.mp h with heq | hlt
          · have hlo : (1 : ℕ) = 0 := congrArg (fun z : UniversalIntervalOrder m ↦ z.lo.val) heq
            omega
          · simp [Fin.lt_def] at hlt
      have hmaxd : max 2 d = d := Nat.max_eq_right hd2
      rw [hmaxd, posetDim_le_iff_exists_isRealizer]
      obtain ⟨L, hL⟩ := exists_isRealizer_posetDim (UniversalIntervalOrder m)
      let K : Fin d → α → α → Prop := fun i x y ↦
        (toInt x ≠ toInt y ∧ L i (toInt x) (toInt y)) ∨
          (toInt x = toInt y ∧ (if i.val = 0 then (e x).val ≤ (e y).val else (e y).val ≤ (e x).val))
      refine ⟨K, IsRealizer.of_forall_isLinearOrder (fun i ↦ ?_) (fun x y ↦ ?_)⟩
      · exact
          { refl := fun x ↦ Or.inr ⟨rfl, by split_ifs <;> exact le_rfl⟩
            trans := fun a b c hab hbc ↦ by
              rcases hab with ⟨hab_ne, habL⟩ | ⟨hab_eq, hab_e⟩
              · rcases hbc with ⟨hbc_ne, hbcL⟩ | ⟨hbc_eq, _⟩
                · by_cases hac : toInt a = toInt c
                  · exfalso
                    have hba : L i (toInt b) (toInt a) := hac ▸ hbcL
                    exact hab_ne ((hL.isLinearOrder i).antisymm _ _ habL hba)
                  · exact Or.inl ⟨hac, (hL.isLinearOrder i).trans _ _ _ habL hbcL⟩
                · exact Or.inl ⟨hbc_eq ▸ hab_ne, hbc_eq ▸ habL⟩
              · rcases hbc with ⟨hbc_ne, hbcL⟩ | ⟨hbc_eq, hbc_e⟩
                · exact Or.inl ⟨hab_eq.symm ▸ hbc_ne, hab_eq.symm ▸ hbcL⟩
                · refine Or.inr ⟨hab_eq.trans hbc_eq, ?_⟩
                  split_ifs at hab_e hbc_e ⊢ <;> omega
            antisymm := fun a b hab hba ↦ by
              rcases hab with ⟨hab_ne, habL⟩ | ⟨hab_eq, hab_e⟩
              · rcases hba with ⟨_, hbaL⟩ | ⟨hba_eq, _⟩
                · exact (hab_ne ((hL.isLinearOrder i).antisymm _ _ habL hbaL)).elim
                · exact (hab_ne hba_eq.symm).elim
              · rcases hba with ⟨hba_ne, _⟩ | ⟨_, hba_e⟩
                · exact (hba_ne hab_eq.symm).elim
                · split_ifs at hab_e hba_e
                  · exact e.injective (Fin.ext (le_antisymm hab_e hba_e))
                  · exact e.injective (Fin.ext (le_antisymm hba_e hab_e))
            total := fun a b ↦ by
              by_cases heq : toInt a = toInt b
              · by_cases h0 : i.val = 0
                · rcases le_total (e a).val (e b).val with h | h
                  · exact Or.inl (Or.inr ⟨heq, by simp [h0, h]⟩)
                  · exact Or.inr (Or.inr ⟨heq.symm, by simp [h0, h]⟩)
                · rcases le_total (e b).val (e a).val with h | h
                  · exact Or.inl (Or.inr ⟨heq, by simp [h0, h]⟩)
                  · exact Or.inr (Or.inr ⟨heq.symm, by simp [h0, h]⟩)
              · rcases (hL.isLinearOrder i).total (toInt a) (toInt b) with h | h
                · exact Or.inl (Or.inl ⟨heq, h⟩)
                · exact Or.inr (Or.inl ⟨Ne.symm heq, h⟩) }
      · constructor
        · intro hxy i
          rcases eq_or_lt_of_le hxy with rfl | hlt
          · exact Or.inr ⟨rfl, by split_ifs <;> exact le_rfl⟩
          · have hlt_int : toInt x < toInt y := by
              rw [UniversalIntervalOrder.lt_iff]
              exact (PaperLib.Order.lt_iff_uplevel_lt_level hα x y).mp hlt
            exact Or.inl ⟨hlt_int.ne, hL.le_of_le i hlt_int.le⟩
        · intro hall
          by_cases heq : toInt x = toInt y
          · have h0 := hall ⟨0, by omega⟩
            have h1 := hall ⟨1, by omega⟩
            rcases h0 with ⟨hne, _⟩ | ⟨_, h0e⟩
            · exact (hne heq).elim
            · rcases h1 with ⟨hne, _⟩ | ⟨_, h1e⟩
              · exact (hne heq).elim
              · simp only [↓reduceIte, Nat.one_ne_zero] at h0e h1e
                exact (e.injective (Fin.ext (le_antisymm h0e h1e))) ▸ le_rfl
          · have hint_le : toInt x ≤ toInt y := hL.le_iff.mpr fun i ↦ by
              rcases hall i with ⟨_, h⟩ | ⟨heq', _⟩
              · exact h
              · exact (heq heq').elim
            rcases eq_or_lt_of_le hint_le with h | hlt
            · exact (heq h).elim
            · exact ((PaperLib.Order.lt_iff_uplevel_lt_level hα x y).mpr
                (UniversalIntervalOrder.lt_iff.mp hlt)).le

/-- **Bogart–Rabinovitch–Trotter Theorem**: if `m ≤ k.choose (k / 2)`, then the universal interval
order `UniversalIntervalOrder m` has order dimension at most `k + 2`. -/
theorem bogartRabinovitchTrotter_intervalOrder_dim_le {m k : ℕ}
    (hm : m ≤ k.choose (k / 2)) :
    posetDim (UniversalIntervalOrder m) ≤ k + 2 := by
  classical
  have hinj_ex : ∃ S : Fin m → Finset (Fin k),
      Function.Injective S ∧ ∀ a : Fin m, (S a).card = k / 2 := by
    let T := (Finset.univ : Finset (Fin k)).powersetCard (k / 2)
    have hmT : Fintype.card (Fin m) ≤ Fintype.card T := by
      simp only [T, Fintype.card_fin, Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_univ]
      exact hm
    let em : Fin m ≃ Fin (Fintype.card (Fin m)) := Fintype.equivFin (Fin m)
    let eT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
    let f : Fin m → T := fun a ↦ eT.symm ⟨(em a).val, by have := (em a).isLt; omega⟩
    have hf : Function.Injective f := fun a b hab ↦ em.injective (Fin.ext (by
      have := congrArg (fun t : T ↦ (eT t).val) hab
      simpa [f] using this))
    refine ⟨fun a ↦ (f a).1, fun a b hab ↦ hf (Subtype.ext hab), fun a ↦ ?_⟩
    exact (Finset.mem_powersetCard.mp (f a).2).2
  obtain ⟨S, hSinj, hScard⟩ := hinj_ex
  have hsperner : ∀ a b : Fin m, a ≠ b → ∃ i : Fin k, i ∈ S a ∧ i ∉ S b := by
    intro a b hab
    by_contra! hsub
    have heq : S a = S b := Finset.eq_of_subset_of_card_le hsub (by rw [hScard a, hScard b])
    exact hab (hSinj heq)
  let L0 : UniversalIntervalOrder m → ℕ × ℕ := fun x ↦ (x.lo.val, m - x.hi.val)
  let L1 : UniversalIntervalOrder m → ℕ × ℕ := fun x ↦ (x.hi.val, m - x.lo.val)
  let Li : Fin k → UniversalIntervalOrder m → ℕ × ℕ × ℕ := fun i x ↦
    (if i ∉ S x.lo then 2 * x.lo.val else 2 * x.hi.val + 1, m - x.hi.val, m - x.lo.val)
  let enc : Fin (k + 2) → UniversalIntervalOrder m → ℕ := fun r x ↦
    if hr0 : r.val = 0 then (L0 x).1 * (m + 1) + (L0 x).2
    else if hr1 : r.val = 1 then (L1 x).1 * (m + 1) + (L1 x).2
    else let i : Fin k := ⟨r.val - 2, by omega⟩
      ((Li i x).1 * (m + 1) + (Li i x).2.1) * (m + 1) + (Li i x).2.2
  rw [posetDim_le_iff_nonempty_orderEmbedding_nat]
  have hrel : ∀ x y : UniversalIntervalOrder m,
      (∀ r : Fin (k + 2), enc r x ≤ enc r y) ↔ x ≤ y := by
    intro x y
    constructor
    · intro hall
      by_contra hnot
      have hne : x ≠ y := fun heq ↦ hnot (heq ▸ le_rfl)
      have h0 := hall ⟨0, by omega⟩
      have h1 := hall ⟨1, by omega⟩
      change x.lo.val * (m + 1) + (m - x.hi.val) ≤ y.lo.val * (m + 1) + (m - y.hi.val) at h0
      change x.hi.val * (m + 1) + (m - x.lo.val) ≤ y.hi.val * (m + 1) + (m - y.lo.val) at h1
      have hxlo : x.lo.val ≤ m := x.lo.isLt.le
      have hxhi : x.hi.val ≤ m := x.hi.isLt.le
      have hylo : y.lo.val ≤ m := y.lo.isLt.le
      have hyhi : y.hi.val ≤ m := y.hi.isLt.le
      have hle_lo : x.lo.val ≤ y.lo.val := by
        by_contra hgt
        have hlt : y.lo.val + 1 ≤ x.lo.val := by omega
        nlinarith [show m - y.hi.val ≤ m by omega]
      have hle_hi : x.hi.val ≤ y.hi.val := by
        by_contra hgt
        have hlt : y.hi.val + 1 ≤ x.hi.val := by omega
        nlinarith [show m - y.lo.val ≤ m by omega]
      have hx_not_lt : ¬ x.hi < y.lo := fun h ↦ hnot (Or.inr h)
      have hy_le_x : y.lo ≤ x.hi := Nat.not_lt.mp hx_not_lt
      have hne_lo : x.lo ≠ y.lo := by
        intro heq
        have h0' : m - x.hi.val ≤ m - y.hi.val := by
          have : x.lo.val = y.lo.val := congrArg Fin.val heq
          rw [this] at h0; linarith
        have : x.hi = y.hi := Fin.ext (by omega)
        exact hne (UniversalIntervalOrder.ext heq this)
      obtain ⟨i, hi_in, hi_not⟩ := hsperner x.lo y.lo hne_lo
      have hi_le := hall ⟨i.val + 2, by omega⟩
      dsimp only [enc, Li] at hi_le
      simp only [show i.val + 2 ≠ 0 by omega, ↓reduceDIte,
        show i.val + 2 ≠ 1 by omega, show i.val + 2 - 2 = i.val by omega, Fin.eta] at hi_le
      simp only [hi_in, not_true_eq_false, ↓reduceIte, hi_not, not_false_eq_true] at hi_le
      have hlt_fst : 2 * y.lo.val < 2 * x.hi.val + 1 := by
        have : y.lo.val ≤ x.hi.val := hy_le_x; omega
      have hbound_y : (m - y.hi.val) * (m + 1) + (m - y.lo.val) < (m + 1) * (m + 1) := by
        nlinarith [show m - y.hi.val ≤ m by omega, show m - y.lo.val ≤ m by omega]
      nlinarith
    · intro hxy r
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · have hhi_lo : x.hi.val < y.lo.val := UniversalIntervalOrder.lt_iff.mp hlt
        have hlo_lt : x.lo.val < y.lo.val := lt_of_le_of_lt x.lo_le_hi hhi_lo
        have hhi_lt : x.hi.val < y.hi.val := lt_of_lt_of_le hhi_lo y.lo_le_hi
        have hpoly2 : ∀ a₁ b₁ a₂ b₂ : ℕ, a₁ < a₂ → b₁ ≤ m →
            a₁ * (m + 1) + b₁ ≤ a₂ * (m + 1) + b₂ := fun a₁ b₁ a₂ b₂ ha hb ↦ by nlinarith
        have hpoly3 : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ, a₁ < a₂ → b₁ ≤ m → c₁ ≤ m →
            (a₁ * (m + 1) + b₁) * (m + 1) + c₁ ≤
              (a₂ * (m + 1) + b₂) * (m + 1) + c₂ := by
          intro a₁ b₁ c₁ a₂ b₂ c₂ ha hb hc
          have h1 : a₁ * (m + 1) + b₁ < a₂ * (m + 1) + b₂ := by nlinarith
          nlinarith
        dsimp only [enc, L0, L1, Li]
        split_ifs
        · exact hpoly2 _ _ _ _ hlo_lt (by omega)
        · exact hpoly2 _ _ _ _ hhi_lt (by omega)
        · exact hpoly3 _ _ _ _ _ _ (by omega) (by omega) (by omega)
        · exact hpoly3 _ _ _ _ _ _ (by omega) (by omega) (by omega)
        · exact hpoly3 _ _ _ _ _ _ (by have := x.lo_le_hi; omega) (by omega) (by omega)
        · exact hpoly3 _ _ _ _ _ _ (by have := y.lo_le_hi; omega) (by omega) (by omega)
  exact ⟨{ toFun := fun x r ↦ enc r x
           inj' := fun x y hxy ↦ le_antisymm
             ((hrel x y).mp fun r ↦ le_of_eq (congr_fun hxy r))
             ((hrel y x).mp fun r ↦ le_of_eq (congr_fun hxy r).symm)
           map_rel_iff' := hrel _ _ }⟩

/-- Corollary of Bogart–Rabinovitch–Trotter for any finite interval order `α` whose magnitude is at
most `k.choose (k / 2)`. -/
theorem posetDim_le_of_isIntervalOrder_magnitude_le {α : Type*} [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLT α] (hα : PaperLib.Order.IsIntervalOrder α) {k : ℕ}
    (hm : PaperLib.Order.magnitude α ≤ k.choose (k / 2)) :
    posetDim α ≤ k + 2 := by
  have h22 : PaperLib.Order.IsTwoPlusTwoFree α :=
    (PaperLib.Order.isIntervalOrder_iff_isTwoPlusTwoFree).mp hα
  have hle := (posetDim_le_universalIntervalOrder_of_isTwoPlusTwoFree h22 hm).trans
    (max_le (by omega : 2 ≤ k + 2)
      (bogartRabinovitchTrotter_intervalOrder_dim_le (m := k.choose (k / 2)) (k := k) le_rfl))
  exact hle

private lemma semiorder_ferrers_lt {P : Type*} [PartialOrder P]
    (hS : IsSemiorder (fun x y : P ↦ ¬ y < x)) {x₁ y₁ x₂ y₂ : P}
    (h1 : x₁ < y₁) (h2 : x₂ < y₂) (hn : ¬ x₂ < y₁) : x₁ < y₂ := by
  by_contra h12
  rcases hS.ferrers (x := y₁) (y := y₂) (z := x₂) (w := x₁) hn h12 with h | h
  · exact h h1
  · exact h h2

private lemma semiorder_semitrans_lt {P : Type*} [PartialOrder P]
    (hS : IsSemiorder (fun x y : P ↦ ¬ y < x)) {x₁ y₁ z₁ x₂ : P}
    (h1 : x₁ < y₁) (h2 : y₁ < z₁) (hn : ¬ x₂ < z₁) : x₁ < x₂ := by
  by_contra h12
  rcases hS.semitrans (x := z₁) (y := x₂) (z := x₁) hn h12 y₁ with h | h
  · exact h h2
  · exact h h1

private lemma list_rotate_cycle_prop {P : Type*} [LT P] (w : List (P × Bool)) (r : ℕ)
    (hne : w ≠ [])
    (hstep : ∀ i : ℕ, (hi : i < w.length) →
      let e := w[i]
      let nxt := w[(i + 1) % w.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))
      (if e.2 then e.1 < nxt.1 else ¬ nxt.1 < e.1)) :
    ∀ i : ℕ, (hi : i < (w.rotate r).length) →
      let e := (w.rotate r)[i]
      let nxt := (w.rotate r)[(i + 1) % (w.rotate r).length]'(Nat.mod_lt _
        (by rw [List.length_rotate]; exact List.length_pos_of_ne_nil hne))
      (if e.2 then e.1 < nxt.1 else ¬ nxt.1 < e.1) := by
  intro i hi
  have hlen : (w.rotate r).length = w.length := List.length_rotate w r
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hne
  have h1 : (w.rotate r)[i] = w[(i + r) % w.length]'(Nat.mod_lt _ hpos) :=
    List.getElem_rotate w r i (hlen ▸ hi)
  have h2 : (w.rotate r)[(i + 1) % (w.rotate r).length]'(Nat.mod_lt _ (by rw [hlen]; exact hpos)) =
      w[((i + 1) % w.length + r) % w.length]'(Nat.mod_lt _ hpos) := by
    simp only [hlen, List.getElem_rotate]
  dsimp only
  rw [h1, h2]
  have hmod : ((i + 1) % w.length + r) % w.length = ((i + r) % w.length + 1) % w.length := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod ((i + r) % w.length) 1, Nat.mod_mod, ← Nat.add_mod,
      show i + 1 + r = i + r + 1 by omega]
  have hmod' := hstep ((i + r) % w.length) (Nat.mod_lt _ hpos)
  dsimp only at hmod'
  simpa [hmod] using hmod'

private lemma bool_list_balance : ∀ l : List Bool, (∀ h : l ≠ [], l.getLast h = false) →
    (∀ (i : ℕ) (hi : i + 1 < l.length), (l[i]'(by omega)) = true → l[i + 1] = false) →
    l.countP (fun b ↦ b) ≤ l.countP (fun b ↦ !b) ∧
      (l.countP (fun b ↦ b) = l.countP (fun b ↦ !b) → 4 ≤ l.length →
        l[0]? = some true ∧ l[1]? = some false ∧ l[2]? = some true)
  | [], _, _ => by simp
  | [a], hlast, _ => by
    have ha : a = false := hlast (List.cons_ne_nil _ _)
    subst ha; simp
  | true :: true :: _, _, hadj => by
    have h0 := hadj 0 (by simp) rfl
    simp at h0
  | false :: xs, hlast, hadj => by
    have hxs_last : ∀ h : xs ≠ [], xs.getLast h = false := fun h ↦ by
      simpa [List.getLast_cons h] using hlast (List.cons_ne_nil _ _)
    have hxs_adj : ∀ (i : ℕ) (hi : i + 1 < xs.length),
        (xs[i]'(by omega)) = true → xs[i + 1] = false :=
      fun i hi ↦ hadj (i + 1) (by simp; omega)
    have ih_xs := bool_list_balance xs hxs_last hxs_adj
    simp only [List.countP_cons, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, List.length_cons]
    exact ⟨by omega, fun heq _ ↦ by omega⟩
  | true :: false :: xs, hlast, hadj => by
    have hxs_last : ∀ h : xs ≠ [], xs.getLast h = false := fun h ↦ by
      have hne2 : false :: xs ≠ [] := List.cons_ne_nil _ _
      have h1 := hlast (List.cons_ne_nil _ _)
      rw [List.getLast_cons hne2, List.getLast_cons h] at h1
      exact h1
    have hxs_adj : ∀ (i : ℕ) (hi : i + 1 < xs.length),
        (xs[i]'(by omega)) = true → xs[i + 1] = false :=
      fun i hi ↦ hadj (i + 2) (by simp; omega)
    have ih_xs := bool_list_balance xs hxs_last hxs_adj
    simp only [List.countP_cons, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_zero]
    refine ⟨by omega, fun heq hlen4 ↦ ?_⟩
    have heq_xs : xs.countP (fun b ↦ b) = xs.countP (fun b ↦ !b) := by omega
    rcases xs with _ | ⟨x, ys⟩
    · simp at hlen4
    · cases x
      · have hys_last : ∀ h : ys ≠ [], ys.getLast h = false := fun h ↦ by
          have h1 := hxs_last (List.cons_ne_nil _ _)
          rwa [List.getLast_cons h] at h1
        have hys_adj : ∀ (i : ℕ) (hi : i + 1 < ys.length),
            (ys[i]'(by omega)) = true → ys[i + 1] = false :=
          fun i hi ↦ hxs_adj (i + 1) (by simp; omega)
        have ih_ys := bool_list_balance ys hys_last hys_adj
        simp only [List.countP_cons, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at heq_xs
        omega
      · simp

private lemma semiorder_cycle_nonpos {P : Type*} [PartialOrder P]
    (hS : IsSemiorder (fun x y : P ↦ ¬ y < x)) :
    ∀ (k : ℕ) (w : List (P × Bool)),
      w.length = k → (hne : w ≠ []) →
      (∀ i : ℕ, (hi : i < w.length) →
        let e := w[i]
        let nxt := w[(i + 1) % w.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))
        (if e.2 then e.1 < nxt.1 else ¬ nxt.1 < e.1)) →
      w.countP (·.2) < w.countP (fun p ↦ !p.2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hlen hne hstep
    by_contra! hge
    have hpos : 0 < w.length := List.length_pos_of_ne_nil hne
    have hnot_all_true : ¬ ∀ p ∈ w, p.2 = true := by
      intro hall
      have hwalk : ∀ t : ℕ, (w[t % w.length]'(Nat.mod_lt _ hpos)).1 <
          (w[(t + 1) % w.length]'(Nat.mod_lt _ hpos)).1 := by
        intro t
        have hs := hstep (t % w.length) (Nat.mod_lt _ hpos)
        have hmem := hall _ (List.mem_iff_getElem.mpr ⟨t % w.length, Nat.mod_lt _ hpos, rfl⟩)
        simp only [hmem, ↓reduceIte] at hs
        simpa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] using hs
      have hreach : ∀ t : ℕ, 0 < t →
          (w[0]'hpos).1 < (w[t % w.length]'(Nat.mod_lt _ hpos)).1 := by
        intro t ht
        induction t with
        | zero => omega
        | succ t iht =>
          rcases Nat.eq_zero_or_pos t with rfl | ht0
          · simpa using hwalk 0
          · exact (iht ht0).trans (hwalk t)
      have hcyc := hreach w.length hpos
      simp only [Nat.mod_self] at hcyc
      exact lt_irrefl _ hcyc
    have hex_false : ∃ j : ℕ, ∃ hj : j < w.length, w[j].2 = false := by
      push Not at hnot_all_true
      obtain ⟨p, hp, hpf⟩ := hnot_all_true
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      exact ⟨j, hj, Bool.eq_false_iff.mpr hpf⟩
    obtain ⟨j₀, hj₀, hfalse0⟩ := hex_false
    -- Rotate w so that the last element is false (r = j₀ + 1):
    let w0 := w.rotate (j₀ + 1)
    have hlen1 : w0.length = w.length := List.length_rotate w (j₀ + 1)
    have hw0_len : w0.length = k := hlen1.trans hlen
    have hw0_ne : w0 ≠ [] := by
      intro h; have h0 := congrArg List.length h; rw [List.length_nil, hlen1] at h0; omega
    have hw0_pos : 0 < w0.length := List.length_pos_of_ne_nil hw0_ne
    have hw0_step : ∀ i : ℕ, (hi : i < w0.length) →
        let e := w0[i]
        let nxt := w0[(i + 1) % w0.length]'(Nat.mod_lt _ hw0_pos)
        (if e.2 then e.1 < nxt.1 else ¬ nxt.1 < e.1) :=
      list_rotate_cycle_prop w (j₀ + 1) hne hstep
    have hw0_cT : w0.countP (·.2) = w.countP (·.2) := List.Perm.countP_eq _ (List.rotate_perm w _)
    have hw0_cF : w0.countP (fun p ↦ !p.2) = w.countP (fun p ↦ !p.2) :=
      List.Perm.countP_eq _ (List.rotate_perm w _)
    have hw0_last : w0[w0.length - 1].2 = false := by
      have hget := List.getElem_rotate w (j₀ + 1) (w.length - 1) (by rw [List.length_rotate]; omega)
      have hm : (w.length - 1 + (j₀ + 1)) % w.length = j₀ := by
        rw [show w.length - 1 + (j₀ + 1) = w.length + j₀ by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt hj₀]
      simpa [w0, hlen1, hm] using hfalse0
    rcases Nat.lt_trichotomy k 3 with hk3 | hk3 | hk3
    · have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with hk1 | hk2
      · have hlen1' : w0.length = 1 := hw0_len.trans hk1
        obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hlen1'
        have hpf : p.2 = false := by simpa [hp] using hw0_last
        simp [hp, hpf] at hw0_cT hw0_cF; omega
      · have hlen2 : w0.length = 2 := hw0_len.trans hk2
        obtain ⟨a, b, hab_l⟩ := List.length_eq_two.mp hlen2
        have hw0_last' : b.2 = false := by simpa [hab_l] using hw0_last
        have hcT' : ([a, b] : List (P × Bool)).countP (·.2) = w.countP (·.2) := hab_l ▸ hw0_cT
        have hcF' : ([a, b] : List (P × Bool)).countP (fun p ↦ !p.2) =
            w.countP (fun p ↦ !p.2) := hab_l ▸ hw0_cF
        simp only [List.countP_cons, List.countP_nil, hw0_last', Bool.false_eq_true, ↓reduceIte,
          Bool.not_false] at hcT' hcF'
        have ha : a.2 = true := by
          cases ha' : a.2
          · simp only [ha', Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hcT' hcF'; omega
          · rfl
        have hs0 := hw0_step 0 (by rw [hlen2]; omega)
        have hs1 := hw0_step 1 (by rw [hlen2]; omega)
        simp only [hab_l, List.length_cons, List.length_nil, Nat.reduceAdd,
          List.getElem_cons_zero, List.getElem_cons_succ, Nat.zero_add,
          Nat.mod_eq_of_lt (by decide : 1 < 2), show (1 + 1) % 2 = 0 by decide,
          ha, hw0_last', ↓reduceIte, Bool.false_eq_true] at hs0 hs1
        exact hs1 hs0
    · -- k = 3
      have hlen3 : w0.length = 3 := hw0_len.trans hk3
      obtain ⟨a, b, c, habc_l⟩ := List.length_eq_three.mp hlen3
      have hw0_last' : c.2 = false := by simpa [habc_l] using hw0_last
      have hcT' : ([a, b, c] : List (P × Bool)).countP (·.2) = w.countP (·.2) := habc_l ▸ hw0_cT
      have hcF' : ([a, b, c] : List (P × Bool)).countP (fun p ↦ !p.2) =
          w.countP (fun p ↦ !p.2) := habc_l ▸ hw0_cF
      simp only [List.countP_cons, List.countP_nil, hw0_last', Bool.false_eq_true, ↓reduceIte,
        Bool.not_false] at hcT' hcF'
      have hab : a.2 = true ∧ b.2 = true := by
        cases ha : a.2 <;> cases hb : b.2 <;>
          simp only [ha, hb, Bool.not_true, Bool.not_false, Bool.false_eq_true,
            ↓reduceIte] at hcT' hcF' <;>
          try omega
        exact ⟨rfl, rfl⟩
      have hs0 := hw0_step 0 (by rw [hlen3]; omega)
      have hs1 := hw0_step 1 (by rw [hlen3]; omega)
      have hs2 := hw0_step 2 (by rw [hlen3]; omega)
      simp only [habc_l, List.length_cons, List.length_nil, Nat.reduceAdd,
        List.getElem_cons_zero, List.getElem_cons_succ, Nat.zero_add,
        Nat.mod_eq_of_lt (by decide : 1 < 3), Nat.mod_eq_of_lt (by decide : 2 < 3),
        show (2 + 1) % 3 = 0 by decide, hab.1, hab.2, hw0_last', ↓reduceIte,
        Bool.false_eq_true] at hs0 hs1 hs2
      exact hs2 (hs0.trans hs1)
    · -- k ≥ 4: either find (true, true, false) or (true, false, true)
      have hpair_ex : (∃ (i : ℕ) (hi : i + 2 < w0.length), (w0[i]'(by omega)).2 = true ∧
          (w0[i + 1]'(by omega)).2 = true ∧ (w0[i + 2]'hi).2 = false) ∨
          (∃ (i : ℕ) (hi : i + 2 < w0.length), (w0[i]'(by omega)).2 = true ∧
            (w0[i + 1]'(by omega)).2 = false ∧ (w0[i + 2]'hi).2 = true) := by
        by_cases htt : ∃ (i : ℕ) (hi : i + 1 < w0.length),
            (w0[i]'(by omega)).2 = true ∧ (w0[i + 1]'hi).2 = true
        · left
          let S := (Finset.range (w0.length - 1)).filter fun i ↦
            w0[i]?.map (·.2) = some true ∧ w0[i + 1]?.map (·.2) = some true
          obtain ⟨i, hi, hi0, hi1⟩ := htt
          have hS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by simp [List.getElem?_eq_getElem (by omega : i < w0.length), hi0],
            by simp [List.getElem?_eq_getElem hi, hi1]⟩
          obtain ⟨m, hmS, hmmax⟩ := S.exists_max_image id ⟨i, hS⟩
          have hm_mem := Finset.mem_filter.mp hmS
          have hmlt : m + 1 < w0.length := by
            have := Finset.mem_range.mp hm_mem.1; omega
          have hm0 : (w0[m]'(by omega)).2 = true := by
            have := hm_mem.2.1; rw [List.getElem?_eq_getElem (by omega)] at this; simpa using this
          have hm1 : (w0[m + 1]'hmlt).2 = true := by
            have := hm_mem.2.2; rw [List.getElem?_eq_getElem hmlt] at this; simpa using this
          have hm2lt : m + 2 < w0.length := by
            by_contra hnot
            have hm_eq : m + 1 = w0.length - 1 := by omega
            have hm1' : (w0[w0.length - 1]'(by omega)).2 = true := by
              simpa [hm_eq] using hm1
            rw [hw0_last] at hm1'; cases hm1'
          have hm2f : (w0[m + 2]'hm2lt).2 = false := by
            by_contra hnot
            have hm2t : (w0[m + 2]'hm2lt).2 = true := Bool.eq_true_of_not_eq_false hnot
            have hm1S : m + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
              by simp [List.getElem?_eq_getElem hmlt, hm1],
              by simp [List.getElem?_eq_getElem hm2lt, hm2t]⟩
            have := hmmax (m + 1) hm1S
            change m + 1 ≤ m at this
            omega
          exact ⟨m, hm2lt, hm0, hm1, hm2f⟩
        · right
          push Not at htt
          have hno_tt : ∀ (i : ℕ) (hi : i + 1 < w0.length),
              (w0[i]'(by omega)).2 = true → (w0[i + 1]'hi).2 = false :=
            fun i hi ht ↦ Bool.eq_false_iff.mpr (htt i hi ht)
          have hb := bool_list_balance (w0.map (·.2))
            (fun h ↦ by
              have hmap_len : (w0.map (·.2)).length = w0.length := List.length_map _
              rw [List.getLast_eq_getElem]
              simp only [List.getElem_map, hmap_len]
              exact hw0_last)
            (fun i hi hti ↦ by
              simp only [List.length_map] at hi
              simp only [List.getElem_map] at hti ⊢
              exact hno_tt i hi hti)
          have hm1 : (w0.map (·.2)).countP (fun b ↦ b) = w0.countP (·.2) := by
            rw [List.countP_map]; rfl
          have hm2 : (w0.map (·.2)).countP (fun b ↦ !b) = w0.countP (fun p ↦ !p.2) := by
            rw [List.countP_map]; rfl
          rw [hm1, hm2] at hb
          have heq_cnt : w0.countP (·.2) = w0.countP (fun p ↦ !p.2) := by omega
          have h012 := hb.2 heq_cnt (by rw [List.length_map, hw0_len]; omega)
          have hl0 : (w0.map (·.2))[0]? = some true := h012.1
          have hl1 : (w0.map (·.2))[1]? = some false := h012.2.1
          have hl2 : (w0.map (·.2))[2]? = some true := h012.2.2
          rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)] at hl0 hl1 hl2
          exact ⟨0, by omega, by simpa using hl0, by simpa using hl1, by simpa using hl2⟩
      -- Case (true, true, false) or (true, false, true): erase i+1 and i+2!
      have herase : ∀ (i : ℕ) (hi : i + 2 < w0.length)
          (hb : (w0[i + 1]'(by omega)).2 ≠ (w0[i + 2]'hi).2)
          (hjump : (w0[i]'(by omega)).1 < (w0[(i + 3) % w0.length]'(Nat.mod_lt _ hw0_pos)).1)
          (hi0 : (w0[i]'(by omega)).2 = true), False := by
        intro i hi hb hjump hi0
        let w' := w0.take (i + 1) ++ w0.drop (i + 3)
        have hw'len : w'.length = k - 2 := by
          dsimp [w']; rw [List.length_append, List.length_take, List.length_drop]; omega
        have hw'ne : w' ≠ [] := by
          intro h; have h0 := congrArg List.length h; rw [List.length_nil, hw'len] at h0; omega
        have hw'pos : 0 < w'.length := List.length_pos_of_ne_nil hw'ne
        have hdecomp : w0 = w0.take i ++ [w0[i], w0[i + 1], w0[i + 2]] ++ w0.drop (i + 3) := by
          have h1 := List.take_append_drop (i + 3) w0
          have ha : w0.take (i + 1) = w0.take i ++ [w0[i]'(by omega)] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
          have hb' : w0.take (i + 2) = w0.take (i + 1) ++ [w0[i + 1]'(by omega)] := by
            rw [show i + 2 = (i + 1) + 1 by omega, List.take_add_one,
              List.getElem?_eq_getElem (by omega)]; rfl
          have hc' : w0.take (i + 3) = w0.take (i + 2) ++ [w0[i + 2]'hi] := by
            rw [show i + 3 = (i + 2) + 1 by omega, List.take_add_one,
              List.getElem?_eq_getElem hi]; rfl
          have h2 : w0.take (i + 3) = w0.take i ++ [w0[i], w0[i + 1], w0[i + 2]] := by
            rw [hc', hb', ha, List.append_assoc, List.append_assoc]; rfl
          rw [← h2]; exact h1.symm
        have hw'decomp : w' = w0.take i ++ [w0[i]] ++ w0.drop (i + 3) := by
          dsimp [w']; rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
        have hcntT : w0.countP (·.2) = w'.countP (·.2) + 1 := by
          have hA := congrArg (List.countP (·.2)) hdecomp
          have hB := congrArg (List.countP (·.2)) hw'decomp
          simp only [List.countP_append, List.countP_cons, List.countP_nil] at hA hB
          cases h1b : (w0[i + 1]'(by omega)).2 <;> cases h2b : (w0[i + 2]'hi).2 <;>
            simp only [h1b, h2b, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
              not_false_eq_true] at hb hA hB
          all_goals omega
        have hcntF : w0.countP (fun p ↦ !p.2) = w'.countP (fun p ↦ !p.2) + 1 := by
          have hA := congrArg (List.countP (fun p ↦ !p.2)) hdecomp
          have hB := congrArg (List.countP (fun p ↦ !p.2)) hw'decomp
          simp only [List.countP_append, List.countP_cons, List.countP_nil] at hA hB
          cases h1b : (w0[i + 1]'(by omega)).2 <;> cases h2b : (w0[i + 2]'hi).2 <;>
            simp only [h1b, h2b, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
              ne_eq, not_true_eq_false, not_false_eq_true] at hb hA hB
          all_goals omega
        have hw'step : ∀ (j : ℕ) (hj : j < w'.length),
            let e := w'[j]
            let nxt := w'[(j + 1) % w'.length]'(Nat.mod_lt _ hw'pos)
            (if e.2 then e.1 < nxt.1 else ¬ nxt.1 < e.1) := by
          intro j hj
          have hget : ∀ (m : ℕ) (hm : m < w'.length),
              w'[m] = if m ≤ i then w0[m]'(by omega) else w0[m + 2]'(by omega) := by
            intro m hm
            dsimp only [w']
            have hlen_tk : (w0.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
            by_cases hmi : m ≤ i
            · simp only [hmi, ↓reduceIte]
              rw [List.getElem_append_left (by omega), List.getElem_take]
            · simp only [hmi, ↓reduceIte]
              rw [List.getElem_append_right (by omega), List.getElem_drop]
              simp only [hlen_tk, show i + 3 + (m - (i + 1)) = m + 2 by omega]
          have hmod_lt : (j + 1) % w'.length < w'.length := Nat.mod_lt _ hw'pos
          dsimp only
          rw [hget j hj, hget _ hmod_lt]
          by_cases hji : j < i
          · have hj1 : j + 1 < w'.length := by omega
            have hj1i : j + 1 ≤ i := by omega
            simp only [Nat.mod_eq_of_lt hj1, hji.le, ↓reduceIte, hj1i]
            have := hw0_step j (by omega)
            dsimp only at this
            simp only [Nat.mod_eq_of_lt (by omega : j + 1 < w0.length)] at this
            exact this
          · by_cases hj_eq : j = i
            · subst hj_eq
              simp only [le_rfl, ↓reduceIte]
              by_cases hlast' : j + 1 < w'.length
              · have hnot : ¬ j + 1 ≤ j := by omega
                simp only [Nat.mod_eq_of_lt hlast', hnot, ↓reduceIte, hi0]
                simp only [Nat.mod_eq_of_lt (by omega : j + 3 < w0.length)] at hjump
                exact hjump
              · have hm0 : (j + 1) % w'.length = 0 := by
                  rw [show j + 1 = w'.length by omega, Nat.mod_self]
                have hm0' : (j + 3) % w0.length = 0 := by
                  rw [show j + 3 = w0.length by omega, Nat.mod_self]
                simp only [hm0, Nat.zero_le, ↓reduceIte, hi0]
                simp only [hm0'] at hjump
                exact hjump
            · have hj_gt : i < j := by omega
              have hnotj : ¬ j ≤ i := by omega
              simp only [hnotj, ↓reduceIte]
              by_cases hlast' : j + 1 < w'.length
              · have hnotj1 : ¬ j + 1 ≤ i := by omega
                simp only [Nat.mod_eq_of_lt hlast', hnotj1, ↓reduceIte]
                have := hw0_step (j + 2) (by omega)
                dsimp only at this
                simp only [Nat.mod_eq_of_lt (by omega : j + 2 + 1 < w0.length),
                  show j + 2 + 1 = j + 1 + 2 by omega] at this
                exact this
              · have hm0 : (j + 1) % w'.length = 0 := by
                  rw [show j + 1 = w'.length by omega, Nat.mod_self]
                have hm0' : (j + 2 + 1) % w0.length = 0 := by
                  rw [show j + 2 + 1 = w0.length by omega, Nat.mod_self]
                simp only [hm0, Nat.zero_le, ↓reduceIte]
                have := hw0_step (j + 2) (by omega)
                dsimp only at this
                simp only [hm0'] at this
                exact this
        have hih := ih (k - 2) (by omega) w' hw'len hw'ne hw'step
        omega
      rcases hpair_ex with ⟨i, hi, h0t, h1t, h2f⟩ | ⟨i, hi, h0t, h1f, h2t⟩
      · have hs0 := hw0_step i (by omega)
        have hs1 := hw0_step (i + 1) (by omega)
        have hs2 := hw0_step (i + 2) (by omega)
        simp only [Nat.mod_eq_of_lt (by omega : i + 1 < w0.length),
          Nat.mod_eq_of_lt hi, h0t, h1t, h2f, ↓reduceIte, Bool.false_eq_true] at hs0 hs1 hs2
        exact herase i hi (by simp [h1t, h2f]) (semiorder_semitrans_lt hS hs0 hs1 hs2) h0t
      · have hs0 := hw0_step i (by omega)
        have hs1 := hw0_step (i + 1) (by omega)
        have hs2 := hw0_step (i + 2) (by omega)
        simp only [Nat.mod_eq_of_lt (by omega : i + 1 < w0.length),
          Nat.mod_eq_of_lt hi, h0t, h1f, h2t, ↓reduceIte, Bool.false_eq_true] at hs0 hs1 hs2
        exact herase i hi (by simp [h1f, h2t]) (semiorder_ferrers_lt hS hs0 hs2 hs1) h0t

private noncomputable def semiorderStep {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableRel ((· < ·) : P → P → Prop)] (f : P → ℤ) (x : P) : ℤ :=
  let N : ℤ := Fintype.card P + 2
  max (f x) (Finset.univ.sup' ⟨x, Finset.mem_univ x⟩ fun y ↦
    if y < x then f y + (N + 1) else if ¬ x < y then f y - N else f x)

private noncomputable def semiorderPotential {P : Type*} [PartialOrder P] [Fintype P] : P → ℤ :=
  let _ := Classical.decRel ((· < ·) : P → P → Prop)
  Nat.iterate semiorderStep (Fintype.card P) (fun _ ↦ 0)

private lemma semiorderPotential_spec {P : Type*} [PartialOrder P] [Fintype P]
    (hS : IsSemiorder (fun x y : P ↦ ¬ y < x)) :
    let g := semiorderPotential (P := P)
    let N : ℤ := Fintype.card P + 2
    ∀ x y : P, (y < x → g y + (N + 1) ≤ g x) ∧ (¬ x < y → g y - N ≤ g x) := by
  let _ := Classical.decEq P
  let _ := Classical.decRel ((· < ·) : P → P → Prop)
  let N : ℤ := Fintype.card P + 2
  let bf : ℕ → P → ℤ := fun k ↦ Nat.iterate semiorderStep k (fun _ ↦ 0)
  have hmono : ∀ (k : ℕ) (x : P), bf k x ≤ bf (k + 1) x := fun k x ↦ by
    have hsucc : bf (k + 1) = semiorderStep (bf k) :=
      Function.iterate_succ_apply' semiorderStep k (fun _ ↦ 0)
    rw [hsucc]; exact le_max_left _ _
  have hbf_nonneg : ∀ (k : ℕ) (x : P), 0 ≤ bf k x := fun k x ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hmono k x)
  have hstep_ge : ∀ (k : ℕ) (y x : P),
      (y < x → bf k y + (N + 1) ≤ bf (k + 1) x) ∧
      (¬ x < y → bf k y - N ≤ bf (k + 1) x) := by
    intro k y x
    have hsucc : bf (k + 1) = semiorderStep (bf k) :=
      Function.iterate_succ_apply' semiorderStep k (fun _ ↦ 0)
    rw [hsucc]
    have hsup := Finset.le_sup' (fun z ↦ if z < x then bf k z + (N + 1)
      else if ¬ x < z then bf k z - N else bf k x) (Finset.mem_univ y)
    have hN0 : 0 < N := by dsimp [N]; omega
    refine ⟨fun hyx ↦ ?_, fun hnxy ↦ ?_⟩
    · refine le_trans ?_ (le_trans hsup (le_max_right _ _))
      simp [hyx, N]
    · refine le_trans ?_ (le_trans hsup (le_max_right _ _))
      by_cases hyx : y < x
      · simp only [hyx, ↓reduceIte]; linarith [hN0]
      · simp only [hyx, ↓reduceIte, hnxy]; rfl
  let wgt : List (P × Bool) → ℤ := fun w ↦
    (w.countP (·.2) : ℤ) * (N + 1) - (w.countP (fun p ↦ !p.2) : ℤ) * N
  have hwgt_app : ∀ w₁ w₂ : List (P × Bool), wgt (w₁ ++ w₂) = wgt w₁ + wgt w₂ := by
    intro w₁ w₂; dsimp only [wgt]
    rw [List.countP_append, List.countP_append]; push_cast; ring
  have hvalid : ∀ (k : ℕ) (w : List (P × Bool)) (x : P),
      w ≠ [] → w.length ≤ k →
      (∀ (i : ℕ) (hi : i + 1 < w.length),
        (if (w[i]'(by omega)).2 then (w[i]'(by omega)).1 < (w[i + 1]'hi).1
          else ¬ (w[i + 1]'hi).1 < (w[i]'(by omega)).1)) →
      (∀ h : w ≠ [], if (w.getLast h).2 then (w.getLast h).1 < x else ¬ x < (w.getLast h).1) →
      wgt w ≤ bf k x := by
    intro k
    induction k with
    | zero => intro w _ hne hk; have := List.length_pos_of_ne_nil hne; omega
    | succ k ih =>
      intro w x hne hlen hchain hlast
      by_cases h1 : w.length = 1
      · obtain ⟨⟨y, b⟩, rfl⟩ := List.length_eq_one_iff.mp h1
        have hl := hlast (List.cons_ne_nil _ _)
        simp only [List.getLast_singleton] at hl
        have h0 := hbf_nonneg k y
        dsimp only [wgt]
        cases b
        · simp only [List.countP_cons, Bool.false_eq_true, ↓reduceIte, List.countP_nil,
            Bool.not_false, Nat.zero_add, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_sub]
          simp only [Bool.false_eq_true, ↓reduceIte] at hl
          linarith [(hstep_ge k y x).2 hl]
        · simp only [List.countP_cons, ↓reduceIte, List.countP_nil, Bool.not_true,
            Bool.false_eq_true, Nat.zero_add, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul,
            sub_zero]
          simp only [↓reduceIte] at hl
          linarith [(hstep_ge k y x).1 hl]
      · have hlen2 : 2 ≤ w.length := by have := List.length_pos_of_ne_nil hne; omega
        let w' := w.dropLast
        have hw'ne : w' ≠ [] := by
          intro h; have := congrArg List.length h; simp [w'] at this; omega
        have hw'len : w'.length ≤ k := by simp [w']; omega
        have hdrop_eq : w' ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
        have hget' : ∀ i : ℕ, (hi : i < w'.length) → w'[i] = w[i]'(by simp [w'] at hi; omega) :=
          fun i hi ↦ List.getElem_dropLast hi
        have hchain' : ∀ (i : ℕ) (hi : i + 1 < w'.length),
            (if (w'[i]'(by omega)).2 then (w'[i]'(by omega)).1 < (w'[i + 1]'hi).1
              else ¬ (w'[i + 1]'hi).1 < (w'[i]'(by omega)).1) := by
          intro i hi
          rw [hget' i (by omega), hget' (i + 1) hi]
          exact hchain i (by simp [w'] at hi; omega)
        have hlast' : ∀ h : w' ≠ [],
            if (w'.getLast h).2 then (w'.getLast h).1 < (w.getLast hne).1
            else ¬ (w.getLast hne).1 < (w'.getLast h).1 := by
          intro hw'
          have hw'pos : 0 < w'.length := List.length_pos_of_ne_nil hw'
          have h1' : w'.getLast hw' = w[w'.length - 1]'(by simp [w']; omega) := by
            rw [List.getLast_eq_getElem]; exact hget' _ (by omega)
          have h2' : w.getLast hne = w[w.length - 1]'(by omega) := List.getLast_eq_getElem hne
          rw [h1', h2']
          have hidx : w'.length - 1 + 1 = w.length - 1 := by simp [w']; omega
          have hc := hchain (w'.length - 1) (by omega)
          simp only [hidx] at hc
          exact hc
        have ih' := ih w' (w.getLast hne).1 hw'ne hw'len hchain' hlast'
        have hl := hlast hne
        have hw_wgt : wgt w = wgt w' + wgt [w.getLast hne] := by
          conv_lhs => rw [← hdrop_eq, hwgt_app]
        rw [hw_wgt]
        cases hb : (w.getLast hne).2
        · have hw1 : wgt [w.getLast hne] = -N := by
            dsimp only [wgt]; simp [hb]
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hl
          linarith [(hstep_ge k (w.getLast hne).1 x).2 hl]
        · have hw1 : wgt [w.getLast hne] = N + 1 := by
            dsimp only [wgt]; simp [hb]
          simp only [hb, ↓reduceIte] at hl
          linarith [(hstep_ge k (w.getLast hne).1 x).1 hl]
  have bwitness : ∀ (k : ℕ) (x : P), bf k x = 0 ∨
      ∃ w : List (P × Bool), w ≠ [] ∧ w.length ≤ k ∧
        (∀ (i : ℕ) (hi : i + 1 < w.length),
          (if (w[i]'(by omega)).2 then (w[i]'(by omega)).1 < (w[i + 1]'hi).1
            else ¬ (w[i + 1]'hi).1 < (w[i]'(by omega)).1)) ∧
        (∀ h : w ≠ [], if (w.getLast h).2 then (w.getLast h).1 < x else ¬ x < (w.getLast h).1) ∧
        bf k x = wgt w := by
    intro k
    induction k with
    | zero => intro x; left; rfl
    | succ k ih =>
      intro x
      have hsucc : bf (k + 1) = semiorderStep (bf k) :=
        Function.iterate_succ_apply' semiorderStep k (fun _ ↦ 0)
      rw [hsucc]
      dsimp only [semiorderStep]
      rcases le_total (bf k x) (Finset.univ.sup' ⟨x, Finset.mem_univ x⟩ fun y ↦
          if y < x then bf k y + (N + 1) else if ¬ x < y then bf k y - N else bf k x) with
        hle | hle
      · rw [max_eq_right hle]
        obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' ⟨x, Finset.mem_univ x⟩ fun y ↦
          if y < x then bf k y + (N + 1) else if ¬ x < y then bf k y - N else bf k x
        rw [hy]
        by_cases hyx : y < x
        · simp only [hyx, ↓reduceIte]
          right
          rcases ih y with h0 | ⟨w', hw'ne, hw'len, hw'ch, hw'last, hw'eq⟩
          · refine ⟨[(y, true)], List.cons_ne_nil _ _, by simp, fun i hi ↦ by simp at hi,
              fun _ ↦ by simpa using hyx, ?_⟩
            dsimp only [wgt]; simp [h0]
          · refine ⟨w' ++ [(y, true)], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
              by simp; omega, fun i hi ↦ ?_, fun _ ↦ by simp [hyx], ?_⟩
            · rw [List.length_append, List.length_singleton] at hi
              by_cases hilt : i + 1 < w'.length
              · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
                exact hw'ch i hilt
              · have hieq : i = w'.length - 1 := by omega
                subst hieq
                have heq_l : (w' ++ [(y, true)])[w'.length - 1]'(by simp) =
                    w'[w'.length - 1]'(by have := List.length_pos_of_ne_nil hw'ne; omega) :=
                  List.getElem_append_left (by have := List.length_pos_of_ne_nil hw'ne; omega)
                have heq_r : (w' ++ [(y, true)])[w'.length - 1 + 1]'(by simp; omega) =
                    (y, true) := by
                  have hpos := List.length_pos_of_ne_nil hw'ne
                  have h' : (w' ++ [(y, true)])[w'.length - 1 + 1]'(by simp; omega) =
                      [(y, true)][w'.length - 1 + 1 - w'.length]'(by simp; omega) :=
                    List.getElem_append_right (by omega)
                  simpa [show w'.length - 1 + 1 - w'.length = 0 by omega] using h'
                rw [heq_l, heq_r]
                have hl := hw'last hw'ne
                rwa [List.getLast_eq_getElem] at hl
            · rw [hwgt_app, ← hw'eq]; dsimp only [wgt]; simp
        · by_cases hnxy : ¬ x < y
          · simp only [hyx, ↓reduceIte, hnxy]
            right
            rcases ih y with h0 | ⟨w', hw'ne, hw'len, hw'ch, hw'last, hw'eq⟩
            · refine ⟨[(y, false)], List.cons_ne_nil _ _, by simp, fun i hi ↦ by simp at hi,
                fun _ ↦ by simpa using hnxy, ?_⟩
              dsimp only [wgt]; simp [h0]
            · refine ⟨w' ++ [(y, false)],
                List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
                by simp; omega, fun i hi ↦ ?_, fun _ ↦ by simp [hnxy], ?_⟩
              · rw [List.length_append, List.length_singleton] at hi
                by_cases hilt : i + 1 < w'.length
                · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
                  exact hw'ch i hilt
                · have hieq : i = w'.length - 1 := by omega
                  subst hieq
                  have heq_l : (w' ++ [(y, false)])[w'.length - 1]'(by simp) =
                      w'[w'.length - 1]'(by have := List.length_pos_of_ne_nil hw'ne; omega) :=
                    List.getElem_append_left (by have := List.length_pos_of_ne_nil hw'ne; omega)
                  have heq_r : (w' ++ [(y, false)])[w'.length - 1 + 1]'(by simp; omega) =
                      (y, false) := by
                    have hpos := List.length_pos_of_ne_nil hw'ne
                    have h' : (w' ++ [(y, false)])[w'.length - 1 + 1]'(by simp; omega) =
                        [(y, false)][w'.length - 1 + 1 - w'.length]'(by simp; omega) :=
                      List.getElem_append_right (by omega)
                    simpa [show w'.length - 1 + 1 - w'.length = 0 by omega] using h'
                  rw [heq_l, heq_r]
                  have hl := hw'last hw'ne
                  rwa [List.getLast_eq_getElem] at hl
              · rw [hwgt_app, ← hw'eq]; dsimp only [wgt]; simp; ring
          · simp only [hyx, ↓reduceIte, hnxy]
            rcases ih x with h0 | ⟨w, hw1, hw2, hw3, hw4, hw5⟩
            · exact Or.inl h0
            · exact Or.inr ⟨w, hw1, by omega, hw3, hw4, hw5⟩
      · rw [max_eq_left hle]
        rcases ih x with h0 | ⟨w, hw1, hw2, hw3, hw4, hw5⟩
        · exact Or.inl h0
        · exact Or.inr ⟨w, hw1, by omega, hw3, hw4, hw5⟩
  let n := Fintype.card P
  have hfix : ∀ x : P, bf (n + 1) x = bf n x := by
    intro x
    refine le_antisymm ?_ (hmono n x)
    by_contra! hlt
    have hne0 : bf (n + 1) x ≠ 0 := by linarith [hbf_nonneg n x]
    rcases bwitness (n + 1) x with h0 | ⟨w, hne, hlen, hch, hlast, heq⟩
    · exact hne0 h0
    · by_cases hshort : w.length ≤ n
      · have := hvalid n w x hne hshort hch hlast; linarith
      · have hlen_eq : w.length = n + 1 := by omega
        have hlt_card : (Finset.univ : Finset P).card <
            (Finset.univ : Finset (Fin w.length)).card := by
          simp only [Finset.card_univ, Fintype.card_fin, hlen_eq]; omega
        obtain ⟨a, ha_u, b, hb_u, hab_ne, hab_eq⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card
            (fun (i : Fin w.length) _ ↦ Finset.mem_univ w[i].1)
        clear ha_u hb_u
        wlog hab : a < b generalizing a b
        · exact this b a hab_ne.symm hab_eq.symm (lt_of_le_of_ne (not_lt.mp hab) hab_ne.symm)
        have ha_lt : a.val < w.length := a.isLt
        have hb_lt : b.val < w.length := b.isLt
        have hab_val : a.val < b.val := hab
        have hab_eq' : (w[a.val]'ha_lt).1 = (w[b.val]'hb_lt).1 := hab_eq
        let cyc := (w.drop a.val).take (b.val - a.val)
        have hcyc_len : cyc.length = b.val - a.val := by
          dsimp [cyc]; rw [List.length_take, List.length_drop]; omega
        have hcyc_ne : cyc ≠ [] := by
          intro h; rw [h, List.length_nil] at hcyc_len; omega
        have hcyc_pos : 0 < cyc.length := List.length_pos_of_ne_nil hcyc_ne
        have hcyc_get : ∀ i : ℕ, (hi : i < cyc.length) →
            cyc[i] = w[a.val + i]'(by omega) := fun i hi ↦ by
          dsimp [cyc]; rw [List.getElem_take, List.getElem_drop]
        have hcyc_step : ∀ (i : ℕ) (hi : i < cyc.length),
            let e := cyc[i]
            let nxt := cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ hcyc_pos)
            (if e.2 then e.1 < nxt.1 else ¬ nxt.1 < e.1) := by
          intro i hi
          have hmod_lt : (i + 1) % cyc.length < cyc.length := Nat.mod_lt _ hcyc_pos
          dsimp only
          by_cases hlastc : i + 1 < cyc.length
          · have hnxt : cyc[(i + 1) % cyc.length]'hmod_lt = w[a.val + (i + 1)]'(by omega) := by
              rw [hcyc_get _ hmod_lt]
              congr 1; exact congrArg (a.val + ·) (Nat.mod_eq_of_lt hlastc)
            rw [hcyc_get i hi, hnxt]
            have hc := hch (a.val + i) (by omega)
            simp only [show a.val + i + 1 = a.val + (i + 1) by omega] at hc
            exact hc
          · have hm0 : (i + 1) % cyc.length = 0 := by
              rw [show i + 1 = cyc.length by omega, Nat.mod_self]
            have hnxt : cyc[(i + 1) % cyc.length]'hmod_lt = w[a.val]'ha_lt := by
              rw [hcyc_get _ hmod_lt]
              congr 1; rw [hm0, add_zero]
            rw [hcyc_get i hi, hnxt, hab_eq']
            have hc := hch (a.val + i) (by omega)
            simp only [show a.val + i + 1 = b.val by omega] at hc
            exact hc
        have hcyc_neg := semiorder_cycle_nonpos hS (b.val - a.val) cyc hcyc_len hcyc_ne hcyc_step
        let rest := w.take a.val ++ w.drop b.val
        have hrest_ne : rest ≠ [] := by
          intro h; have := congrArg List.length h
          dsimp only [rest] at this
          rw [List.length_append, List.length_take, List.length_drop, List.length_nil] at this
          omega
        have hrest_len : rest.length ≤ n := by
          dsimp [rest]; rw [List.length_append, List.length_take, List.length_drop]; omega
        have hrest_get : ∀ i : ℕ, (hi : i < rest.length) →
            rest[i] = if i < a.val then w[i]'(by omega)
              else w[i + (b.val - a.val)]'(by
                dsimp [rest] at hi
                rw [List.length_append, List.length_take, List.length_drop] at hi
                omega) := by
          intro i hi; dsimp only [rest]
          have hlen_t : (w.take a.val).length = a.val :=
            List.length_take_of_le (by omega)
          by_cases hia : i < a.val
          · simp only [hia, ↓reduceIte]
            rw [List.getElem_append_left (by omega), List.getElem_take]
          · simp only [hia, ↓reduceIte]
            rw [List.getElem_append_right (by omega), List.getElem_drop]
            simp only [hlen_t, show b.val + (i - a.val) = i + (b.val - a.val) by omega]
        have hrest_ch : ∀ (i : ℕ) (hi : i + 1 < rest.length),
            (if (rest[i]'(by omega)).2 then (rest[i]'(by omega)).1 < (rest[i + 1]'hi).1
              else ¬ (rest[i + 1]'hi).1 < (rest[i]'(by omega)).1) := by
          intro i hi
          rw [hrest_get i (by omega), hrest_get (i + 1) hi]
          by_cases hi1 : i + 1 < a.val
          · have hia : i < a.val := by omega
            simp only [hia, hi1, ↓reduceIte]
            exact hch i (by omega)
          · by_cases hia : i < a.val
            · have hieq : i + 1 = a.val := by omega
              have haa : ¬ a.val < a.val := Nat.lt_irrefl _
              have hba : a.val + (b.val - a.val) = b.val := by omega
              simp only [hia, hieq, haa, ↓reduceIte, hba]
              have hc := hch i (by omega)
              simp only [show i + 1 = a.val by omega] at hc
              rw [hab_eq'] at hc
              exact hc
            · simp only [hia, hi1, ↓reduceIte]
              have hc := hch (i + (b.val - a.val)) (by
                dsimp [rest] at hi
                rw [List.length_append, List.length_take, List.length_drop] at hi
                omega)
              simp only [show i + (b.val - a.val) + 1 = i + 1 + (b.val - a.val) by omega] at hc
              exact hc
        have hrest_last : ∀ h : rest ≠ [],
            if (rest.getLast h).2 then (rest.getLast h).1 < x else ¬ x < (rest.getLast h).1 := by
          intro hr
          have h1' : rest.getLast hr = w.getLast hne := by
            dsimp [rest]
            rw [List.getLast_append_of_ne_nil _ (by
              intro h; have := congrArg List.length h
              simp only [List.length_drop, List.length_nil] at this
              have := b.isLt; omega)]
            exact List.getLast_drop _
          rw [h1']; exact hlast hne
        have hvalid_rest := hvalid n rest x hrest_ne hrest_len hrest_ch hrest_last
        have hw_split : w = w.take a.val ++ cyc ++ w.drop b.val := by
          have h1 := List.take_append_drop b.val w
          have h2 : w.take b.val = w.take a.val ++ cyc := by
            have h3 := List.take_append_drop a.val (w.take b.val)
            rw [List.take_take, min_eq_left (Fin.le_def.mp hab.le)] at h3
            rw [← h3]; congr 1
            dsimp [cyc]; rw [List.drop_take]
          rw [← h2]; exact h1.symm
        have hw_wgt : wgt w = wgt cyc + wgt rest := by
          conv_lhs => rw [hw_split]
          rw [List.append_assoc, hwgt_app, hwgt_app]
          have : wgt rest = wgt (w.take a.val) + wgt (w.drop b.val) := hwgt_app _ _
          linarith
        have hcyc_neg2 : wgt cyc < 0 := by
          dsimp only [wgt]
          have h1 : (cyc.countP (·.2) : ℤ) + 1 ≤ cyc.countP (fun p ↦ !p.2) := by
            exact_mod_cast hcyc_neg
          have h2 : cyc.countP (·.2) ≤ n := by
            have := List.countP_le_length (p := (·.2)) (l := cyc)
            omega
          nlinarith
        linarith
  dsimp only
  intro x y
  refine ⟨fun hyx ↦ ?_, fun hnxy ↦ ?_⟩
  · have h1 := (hstep_ge n y x).1 hyx
    change bf n y + (N + 1) ≤ bf (n + 1) x at h1
    rw [hfix x] at h1; exact h1
  · have h1 := (hstep_ge n y x).2 hnxy
    change bf n y - N ≤ bf (n + 1) x at h1
    rw [hfix x] at h1; exact h1

/-- **Rabinovitch's Semiorder Theorem**: every finite semiorder has order dimension at most `3`. -/
theorem rabinovitch_semiorder_dim_le_three {P : Type*} [PartialOrder P] [Finite P]
    (hS : IsSemiorder (fun x y : P ↦ ¬ y < x)) :
    posetDim P ≤ 3 := by
  classical
  let _ := Fintype.ofFinite P
  let g := semiorderPotential (P := P)
  let N : ℤ := Fintype.card P + 2
  have hN : 0 < N := by dsimp [N]; omega
  have hspec := semiorderPotential_spec (P := P) hS
  let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let fl : P → ℤ := fun x ↦ g x / N
  let fr : P → ℤ := fun x ↦ g x % N
  have hfl_fr : ∀ x : P, g x = N * fl x + fr x ∧ 0 ≤ fr x ∧ fr x < N := fun x ↦ by
    refine ⟨?_, Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩
    linarith [Int.emod_add_mul_ediv (g x) N]
  let key : Fin 3 → P → ℤ ×ₗ ℤ ×ₗ ℤ ×ₗ ℤ := fun i x ↦
    match i with
    | 0 => toLex (fl x, toLex (-fr x, toLex (-(e x).val, 0)))
    | 1 => toLex (fl x / 2, toLex (fr x, toLex (-fl x, (e x).val)))
    | 2 => toLex ((fl x + 1) / 2, toLex (fr x, toLex (-fl x, (e x).val)))
  let L : Fin 3 → P → P → Prop := fun i x y ↦ key i x ≤ key i y
  have hinj : ∀ i : Fin 3, Function.Injective (key i) := fun i x y hxy ↦ by
    fin_cases i
    · have h1 : fl x = fl y := congrArg (fun p : ℤ ×ₗ ℤ ×ₗ ℤ ×ₗ ℤ ↦ (ofLex p).1) hxy
      have h2 : -fr x = -fr y := congrArg (fun p : ℤ ×ₗ ℤ ×ₗ ℤ ×ₗ ℤ ↦ (ofLex (ofLex p).2).1) hxy
      have h3 : (-(e x).val : ℤ) = -(e y).val :=
        congrArg (fun p : ℤ ×ₗ ℤ ×ₗ ℤ ×ₗ ℤ ↦ (ofLex (ofLex (ofLex p).2).2).1) hxy
      exact e.injective (Fin.ext (by omega))
    · have h3 : (e x).val = (e y).val := by
        have := congrArg (fun p : ℤ ×ₗ ℤ ×ₗ ℤ ×ₗ ℤ ↦ (ofLex (ofLex (ofLex p).2).2).2) hxy
        exact Int.ofNat.inj this
      exact e.injective (Fin.ext h3)
    · have h3 : (e x).val = (e y).val := by
        have := congrArg (fun p : ℤ ×ₗ ℤ ×ₗ ℤ ×ₗ ℤ ↦ (ofLex (ofLex (ofLex p).2).2).2) hxy
        exact Int.ofNat.inj this
      exact e.injective (Fin.ext h3)
  rw [posetDim_le_iff_exists_isRealizer]
  refine ⟨L, IsRealizer.of_forall_isLinearOrder (fun i ↦ ?_) (fun x y ↦ ?_)⟩
  · exact
      { refl := fun x ↦ le_rfl
        trans := fun _ _ _ ↦ le_trans
        antisymm := fun _ _ h1 h2 ↦ hinj i (le_antisymm h1 h2)
        total := fun x y ↦ le_total (key i x) (key i y) }
  · constructor
    · intro hxy i
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · have hgx : g x + N < g y := by linarith [(hspec y x).1 hlt]
        obtain ⟨hx1, hx2, hx3⟩ := hfl_fr x
        obtain ⟨hy1, hy2, hy3⟩ := hfl_fr y
        have hfl_lt : fl x < fl y := by nlinarith
        fin_cases i
        · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hfl_lt)
        · by_cases hgap : fl x + 2 ≤ fl y
          · have : fl x / 2 < fl y / 2 := by omega
            exact Prod.Lex.toLex_le_toLex.mpr (Or.inl this)
          · have hfl_eq : fl y = fl x + 1 := by omega
            have hfr_lt : fr x < fr y := by nlinarith
            by_cases hdiv : fl x / 2 = fl y / 2
            · exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨hdiv,
                Prod.Lex.toLex_le_toLex.mpr (Or.inl hfr_lt)⟩)
            · have : fl x / 2 < fl y / 2 := by omega
              exact Prod.Lex.toLex_le_toLex.mpr (Or.inl this)
        · by_cases hgap : fl x + 2 ≤ fl y
          · have : (fl x + 1) / 2 < (fl y + 1) / 2 := by omega
            exact Prod.Lex.toLex_le_toLex.mpr (Or.inl this)
          · have hfl_eq : fl y = fl x + 1 := by omega
            have hfr_lt : fr x < fr y := by nlinarith
            by_cases hdiv : (fl x + 1) / 2 = (fl y + 1) / 2
            · exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨hdiv,
                Prod.Lex.toLex_le_toLex.mpr (Or.inl hfr_lt)⟩)
            · have : (fl x + 1) / 2 < (fl y + 1) / 2 := by omega
              exact Prod.Lex.toLex_le_toLex.mpr (Or.inl this)
    · intro hall
      by_contra hnot
      by_cases hyx : y < x
      · have hgy : g y + N < g x := by linarith [(hspec x y).1 hyx]
        obtain ⟨hx1, hx2, hx3⟩ := hfl_fr x
        obtain ⟨hy1, hy2, hy3⟩ := hfl_fr y
        have hfl_lt : fl y < fl x := by nlinarith
        have h0 := hall 0
        rcases Prod.Lex.toLex_le_toLex.mp h0 with h | ⟨h, _⟩ <;> omega
      · have hxy_lt : ¬ x < y := fun h ↦ hnot h.le
        have hne : x ≠ y := fun heq ↦ hnot (heq ▸ le_rfl)
        have hb1 : g x ≤ g y + N := by linarith [(hspec y x).2 hyx]
        have hb2 : g y ≤ g x + N := by linarith [(hspec x y).2 hxy_lt]
        obtain ⟨hx1, hx2, hx3⟩ := hfl_fr x
        obtain ⟨hy1, hy2, hy3⟩ := hfl_fr y
        have hfl_diff : fl y ≤ fl x + 1 ∧ fl x ≤ fl y + 1 := ⟨by nlinarith, by nlinarith⟩
        have h0 := hall 0
        have h1 := hall 1
        have h2 := hall 2
        have hfl_le : fl x ≤ fl y := by
          rcases Prod.Lex.toLex_le_toLex.mp h0 with h | ⟨h, _⟩ <;> omega
        rcases eq_or_lt_of_le hfl_le with hfl_eq | hfl_lt
        · have hfr_le : fr y ≤ fr x := by
            rcases Prod.Lex.toLex_le_toLex.mp h0 with h | ⟨_, hr0⟩
            · omega
            · rcases Prod.Lex.toLex_le_toLex.mp hr0 with h | ⟨h, _⟩ <;> omega
          have hfr_le' : fr x ≤ fr y := by
            rcases Prod.Lex.toLex_le_toLex.mp h1 with h | ⟨_, hr1⟩
            · omega
            · rcases Prod.Lex.toLex_le_toLex.mp hr1 with h | ⟨h, _⟩ <;> omega
          have hfr_eq : fr x = fr y := le_antisymm hfr_le' hfr_le
          have he0 : ((e y).val : ℤ) ≤ (e x).val := by
            rcases Prod.Lex.toLex_le_toLex.mp h0 with h | ⟨_, hr0⟩
            · omega
            · rcases Prod.Lex.toLex_le_toLex.mp hr0 with h | ⟨_, hr0'⟩
              · omega
              · rcases Prod.Lex.toLex_le_toLex.mp hr0' with h | ⟨h, _⟩ <;> omega
          have he1 : ((e x).val : ℤ) ≤ (e y).val := by
            rcases Prod.Lex.toLex_le_toLex.mp h1 with h | ⟨_, hr1⟩
            · omega
            · rcases Prod.Lex.toLex_le_toLex.mp hr1 with h | ⟨_, hr1'⟩
              · omega
              · rcases Prod.Lex.toLex_le_toLex.mp hr1' with h | ⟨_, h2'⟩ <;> omega
          exact hne (e.injective (Fin.ext (by omega)))
        · have hfl_succ : fl y = fl x + 1 := by omega
          have hfr_le : fr y ≤ fr x := by nlinarith
          by_cases heven : fl x % 2 = 0
          · have hdiv1 : fl x / 2 = fl y / 2 := by omega
            rcases Prod.Lex.toLex_le_toLex.mp h1 with h | ⟨_, hr1⟩
            · omega
            · rcases Prod.Lex.toLex_le_toLex.mp hr1 with h | ⟨hfr_eq, hr1'⟩
              · omega
              · rcases Prod.Lex.toLex_le_toLex.mp hr1' with h | ⟨h, _⟩ <;> omega
          · have hdiv2 : (fl x + 1) / 2 = (fl y + 1) / 2 := by omega
            rcases Prod.Lex.toLex_le_toLex.mp h2 with h | ⟨_, hr2⟩
            · omega
            · rcases Prod.Lex.toLex_le_toLex.mp hr2 with h | ⟨hfr_eq, hr2'⟩
              · omega
              · rcases Prod.Lex.toLex_le_toLex.mp hr2' with h | ⟨h, _⟩ <;> omega

/-- Finite Scott–Suppes integer/rational representation derived for finite semiorders. -/
theorem exists_scottSuppesRep_of_finite_isSemiorder {P : Type*} [PartialOrder P] [Finite P]
    (hS : IsSemiorder (fun x y : P ↦ ¬ y < x)) :
    ∃ u : P → ℝ, IsScottSuppesRep (fun x y : P ↦ ¬ y < x) u := by
  let _ := Fintype.ofFinite P
  let g := semiorderPotential (P := P)
  let N : ℤ := Fintype.card P + 2
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by dsimp [N]; omega : (0 : ℤ) < N)
  have hspec := semiorderPotential_spec (P := P) hS
  refine ⟨fun x ↦ (g x : ℝ) / (N : ℝ), (isScottSuppesRep_iff).mpr fun x y ↦ ?_⟩
  constructor
  · intro hR
    have hle : g x ≤ g y + N := by linarith [(hspec y x).2 hR]
    have hleR : (g x : ℝ) ≤ (g y : ℝ) + (N : ℝ) := by exact_mod_cast hle
    rw [div_le_iff₀ hN, add_mul, one_mul, div_mul_cancel₀ _ hN.ne']
    exact hleR
  · intro hleR
    rw [div_le_iff₀ hN, add_mul, one_mul, div_mul_cancel₀ _ hN.ne'] at hleR
    intro hyx
    have hgt : g y + N < g x := by linarith [(hspec x y).1 hyx]
    have hgtR : (g y : ℝ) + (N : ℝ) < (g x : ℝ) := by exact_mod_cast hgt
    linarith

/-- Witness: `UniversalIntervalOrder 2` has `posetDim ≤ 4`. -/
theorem exists_universalIntervalOrder_dim_witness :
    posetDim (UniversalIntervalOrder 2) ≤ 4 :=
  bogartRabinovitchTrotter_intervalOrder_dim_le (m := 2) (k := 2) (by decide)

end Order
