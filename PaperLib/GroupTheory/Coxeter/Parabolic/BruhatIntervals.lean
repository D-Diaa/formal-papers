/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Grade
public import PaperLib.GroupTheory.Coxeter.CosetInterval
public import PaperLib.GroupTheory.Coxeter.Parabolic.CosetReps
public import TauCeti.GroupTheory.Coxeter.ChainProperty
import PaperLib.GroupTheory.Coxeter.InfiniteDihedral
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Strong Bruhat Order, Weak Orders, Deodhar Lifting, Gradedness, and Verma's Möbius Theorem

Let `cs : CoxeterSystem M W` be an arbitrary (possibly infinite) Coxeter system on a group `W` with
simple generators indexed by `B`. This module develops the strong Bruhat order, weak orders,
Deodhar lifting and parabolic quotient compatibility, interval finiteness, gradedness, the Bruhat
diamond property, and Verma's Möbius function formula on arbitrary Bruhat intervals. All results
are proved unconditionally under standard Lean axioms.

* **Strong Bruhat and weak orders**: `bruhatLe cs`, `rightWeakLe cs`, `leftWeakLe cs`, refinement
  of both weak orders by strong Bruhat order, and the bundled poset carrier `BruhatOrder cs`
  equipped with `PartialOrder`, `OrderBot`, `LocallyFiniteOrder` (valid for infinite Coxeter
  groups), `GradeMinOrder ℕ` (with `grade ℕ a = cs.length a.elem`), and `BoundedOrder` for
  `[Finite W]`;
* **Subword property**: both universal (`bruhat_subword_iff`) and existential
  (`bruhat_exists_subword_iff`) reduced-subword characterizations of `bruhatLe cs u w`;
* **Deodhar's lifting property and parabolic quotients**: left and right lifting
  (`bruhat_lifting_property`, `bruhat_lifting_property_right`), order-preservation of parabolic
  projection `u ≤ w → u^J ≤ w^J`, Deodhar's quotient characterization `u ≤ w ↔ u ≤ w^J` for
  `u ∈ W^J`, Deodhar's Property Z on `W^J` (`parabolic_bruhat_lifting`), downward closure and
  order-embedding of `W_J`, and gradedness of Bruhat order on `W^J`;
* **Finiteness, gradedness, Eulerianity, diamond property, and Verma's Möbius theorem**:
  existence of saturated chains of length `ℓ(w) - ℓ(u)` in every interval `[u, w]`, the Eulerian
  alternating-sum identity `∑ x ∈ Icc u w, (-1)^(ℓ(x) - ℓ(u)) = δ_{u, w}` over any ring `𝕜` and
  arbitrary (possibly infinite) Coxeter group `W`, **Verma's theorem**
  `IncidenceAlgebra.mu 𝕜 u w = (-1)^(ℓ(w) - ℓ(u))` for `u ≤ w`, the **Bruhat diamond property**
  `#(Ioo u w) = 2` for length-2 intervals, and even/odd equinumerosity on nontrivial intervals.

## Main definitions

* `PaperLib.CoxeterSystem.Parabolic.bruhatLe`, `PaperLib.CoxeterSystem.Parabolic.rightWeakLe`,
  `PaperLib.CoxeterSystem.Parabolic.leftWeakLe`: strong Bruhat and right/left weak orders.
* `PaperLib.CoxeterSystem.Parabolic.BruhatOrder`: bundled poset carrier for strong Bruhat order
  with `PartialOrder`, `OrderBot`, `LocallyFiniteOrder`, `GradeMinOrder ℕ`, and `BoundedOrder`
  (when `[Finite W]`).

## Main results

* `PaperLib.CoxeterSystem.Parabolic.bruhat_subword_iff`,
  `PaperLib.CoxeterSystem.Parabolic.bruhat_exists_subword_iff`: universal and existential subword
  characterizations of strong Bruhat order.
* `PaperLib.CoxeterSystem.Parabolic.bruhat_lifting_property`,
  `PaperLib.CoxeterSystem.Parabolic.bruhat_lifting_property_right`,
  `PaperLib.CoxeterSystem.Parabolic.parabolic_bruhat_lifting`: left, right, and parabolic quotient
  lifting properties.
* `PaperLib.CoxeterSystem.Parabolic.exists_saturated_bruhat_chain`,
  `PaperLib.CoxeterSystem.Parabolic.exists_saturated_parabolic_chain`: existence of saturated chains
  in arbitrary Bruhat intervals and parabolic quotients.
* `PaperLib.CoxeterSystem.Parabolic.sum_neg_one_pow_length_sub_Icc_bruhatOrder`,
  `PaperLib.CoxeterSystem.Parabolic.mu_bruhatOrder_eq`,
  `PaperLib.CoxeterSystem.Parabolic.mu_bruhatOrder_of_le`,
  `PaperLib.CoxeterSystem.Parabolic.card_Ioo_bruhatOrder_of_length_add_two`,
  `PaperLib.CoxeterSystem.Parabolic.card_Icc_bruhatOrder_even_eq_odd`: Eulerianity, Verma's Möbius
  function theorem, the Bruhat diamond property, and even/odd length equinumerosity for arbitrary
  Coxeter groups.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics 231,
  Springer, 2005, Chapter 2 (§2.2, §2.7), ISBN 978-3-540-44238-7.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge Studies in Advanced
  Mathematics 29, Cambridge University Press, 1990, §5.9–5.11 and §7.11,
  doi:10.1017/CBO9780511623646.
* V. V. Deodhar, *Some characterizations of Bruhat ordering on a Coxeter group and determination of
  the relative Möbius function*, Invent. Math. 39 (1977), 187–198, doi:10.1007/BF01390109.
* D.-N. Verma, *Möbius inversion for the Bruhat ordering on a Weyl group*, Ann. Sci. École Norm.
  Sup. (4) 4 (1971), 393–398, doi:10.24033/asens.1215.
-/

public section

open CoxeterSystem.Parabolic

namespace PaperLib.CoxeterSystem.Parabolic

/-! ### Strong Bruhat order, weak orders, and the bundled `BruhatOrder` poset -/

section BruhatAndWeakOrders

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **strong Bruhat partial order** on `W`: `bruhatLe cs u w` holds iff `u ≤ w` in the
canonical strong Bruhat order `cs.BruhatLE`. -/
@[expose] def bruhatLe (u w : W) : Prop := cs.BruhatLE u w

/-- Definitional expansion of `bruhatLe`. -/
theorem bruhatLe_def (u w : W) : bruhatLe cs u w = cs.BruhatLE u w := rfl

/-- Reflexivity of strong Bruhat order. -/
@[simp]
theorem bruhatLe_refl (w : W) : bruhatLe cs w w := cs.bruhatLE_refl w

/-- Transitivity of strong Bruhat order. -/
theorem bruhatLe_trans {u v w : W} (h₁ : bruhatLe cs u v) (h₂ : bruhatLe cs v w) :
    bruhatLe cs u w := h₁.trans h₂

/-- Antisymmetry of strong Bruhat order. -/
theorem bruhatLe_antisymm {u w : W} (h₁ : bruhatLe cs u w) (h₂ : bruhatLe cs w u) : u = w :=
  h₁.antisymm h₂

/-- Coxeter length is monotone along strong Bruhat order. -/
theorem bruhatLe_length_le {u w : W} (h : bruhatLe cs u w) : cs.length u ≤ cs.length w :=
  h.length_le

/-- The identity `1` is the bottom element of strong Bruhat order. -/
@[simp]
theorem one_bruhatLe (w : W) : bruhatLe cs 1 w := cs.one_bruhatLE w

/-- Only `1` lies below `1` in strong Bruhat order. -/
@[simp]
theorem bruhatLe_one_iff {w : W} : bruhatLe cs w 1 ↔ w = 1 := cs.bruhatLE_one_iff

/-- Group inversion is an automorphism of strong Bruhat order. -/
@[simp, grind =]
theorem bruhatLe_inv_iff {u w : W} : bruhatLe cs u⁻¹ w⁻¹ ↔ bruhatLe cs u w := cs.bruhatLE_inv_iff

/-- The **right weak order** on `W`: `u ≤_R w` iff `ℓ(u) + ℓ(u⁻¹ w) = ℓ(w)`. -/
@[expose] def rightWeakLe (u w : W) : Prop := cs.RightWeakLE u w

/-- Definitional expansion of `rightWeakLe`. -/
theorem rightWeakLe_def (u w : W) : rightWeakLe cs u w = cs.RightWeakLE u w := rfl

/-- The **left weak order** on `W`: `u ≤_L w` iff `ℓ(w u⁻¹) + ℓ(u) = ℓ(w)`. -/
@[expose] def leftWeakLe (u w : W) : Prop := cs.LeftWeakLE u w

/-- Definitional expansion of `leftWeakLe`. -/
theorem leftWeakLe_def (u w : W) : leftWeakLe cs u w = cs.LeftWeakLE u w := rfl

/-- Right weak order implies strong Bruhat order. -/
theorem rightWeakLe_imp_bruhatLe {u w : W} (h : rightWeakLe cs u w) : bruhatLe cs u w :=
  h.bruhatLE

/-- Left weak order implies strong Bruhat order. -/
theorem leftWeakLe_imp_bruhatLe {u w : W} (h : leftWeakLe cs u w) : bruhatLe cs u w :=
  h.bruhatLE

/-- Every minimal coset representative `cs.minimalCosetRep J w` precedes `w` in the right weak
order. -/
theorem rightWeakLe_minimalCosetRep (J : Set B) (w : W) :
    rightWeakLe cs (cs.minimalCosetRep J w) w := by
  rw [rightWeakLe_def, cs.rightWeakLE_iff]
  have h := length_parabolicFactorization cs J w
  rw [parabolicFactorization_fst_eq, parabolicFactorization_snd_eq] at h
  exact h.symm

/-- For `u ∈ W^J` and `v ∈ W_J`, `u ≤_R u * v` in right weak order and `v ≤_L u * v` in left
weak order. -/
theorem weakLe_of_parabolic_mul {J : Set B} {u v : W} (hu : IsRightMinimalRep cs J u)
    (hv : v ∈ stdParabolicSubgroup cs J) :
    rightWeakLe cs u (u * v) ∧ leftWeakLe cs v (u * v) := by
  have hlen := length_parabolic_add cs hu hv
  refine ⟨?_, ?_⟩
  · rw [rightWeakLe_def, cs.rightWeakLE_iff, inv_mul_cancel_left]
    exact hlen.symm
  · rw [leftWeakLe_def, cs.leftWeakLE_iff, mul_inv_cancel_right]
    exact hlen.symm

end BruhatAndWeakOrders

/-- Bundled poset carrier equipping a Coxeter group `W` with its strong Bruhat partial order,
`LocallyFiniteOrder`, and `GradeMinOrder ℕ` instances without attaching orphan instances to `W`. -/
@[ext]
structure BruhatOrder {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) where
  /-- Construct an element of the strong Bruhat poset from an element of `W`. -/
  ofElem ::
  /-- The underlying element of the Coxeter group `W`. -/
  elem : W

section BruhatOrderAPI

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Equivalence between `BruhatOrder cs` and the underlying Coxeter group `W`. -/
def BruhatOrder.equiv : BruhatOrder cs ≃ W where
  toFun := BruhatOrder.elem
  invFun := BruhatOrder.ofElem
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluating `BruhatOrder.equiv` yields the underlying group element. -/
@[simp, grind =]
theorem BruhatOrder.equiv_apply (a : BruhatOrder cs) : BruhatOrder.equiv cs a = a.elem := by rfl

/-- Evaluating `(BruhatOrder.equiv cs).symm` wraps a group element. -/
@[simp, grind =]
theorem BruhatOrder.equiv_symm_apply (w : W) :
    (BruhatOrder.equiv cs).symm w = BruhatOrder.ofElem w := by rfl

instance BruhatOrder.instDecidableEq [DecidableEq W] : DecidableEq (BruhatOrder cs) :=
  fun a b ↦ decidable_of_iff (a.elem = b.elem) (by cases a; cases b; simp)

instance BruhatOrder.instPartialOrder : PartialOrder (BruhatOrder cs) where
  le a b := bruhatLe cs a.elem b.elem
  le_refl a := bruhatLe_refl cs a.elem
  le_trans _ _ _ h₁ h₂ := bruhatLe_trans cs h₁ h₂
  le_antisymm _ _ h₁ h₂ := BruhatOrder.ext (bruhatLe_antisymm cs h₁ h₂)

/-- Characterization of `≤` in `BruhatOrder cs`. -/
@[simp, grind =]
theorem BruhatOrder.le_iff {a b : BruhatOrder cs} : a ≤ b ↔ bruhatLe cs a.elem b.elem := Iff.rfl

/-- Characterization of `<` in `BruhatOrder cs`. -/
theorem BruhatOrder.lt_iff {a b : BruhatOrder cs} :
    a < b ↔ bruhatLe cs a.elem b.elem ∧ a.elem ≠ b.elem := by
  rw [lt_iff_le_and_ne]
  exact and_congr_right fun _ ↦ ⟨fun h heq ↦ h (BruhatOrder.ext heq), fun h heq ↦ h (by rw [heq])⟩

instance BruhatOrder.instOrderBot : OrderBot (BruhatOrder cs) where
  bot := BruhatOrder.ofElem 1
  bot_le a := one_bruhatLe cs a.elem

/-- The bottom element of `BruhatOrder cs` has underlying element `1`. -/
@[simp, grind =]
theorem BruhatOrder.bot_elem : (⊥ : BruhatOrder cs).elem = 1 := rfl

noncomputable instance BruhatOrder.instOrderTop [Finite W] : OrderTop (BruhatOrder cs) where
  top := BruhatOrder.ofElem cs.longestElement
  le_top a := cs.isLongest_longestElement.bruhatLE a.elem

/-- The top element of `BruhatOrder cs` (for finite `W`) has underlying element
`cs.longestElement`. -/
@[simp, grind =]
theorem BruhatOrder.top_elem [Finite W] : (⊤ : BruhatOrder cs).elem = cs.longestElement := rfl

noncomputable instance BruhatOrder.instBoundedOrder [Finite W] : BoundedOrder (BruhatOrder cs) where

/-- Every closed Bruhat interval `cs.bruhatInterval u w` in an arbitrary (possibly infinite)
Coxeter group is finite. -/
theorem finite_bruhatInterval (u w : W) : (cs.bruhatInterval u w).Finite :=
  (cs.finite_bruhatInterval_lower w).subset fun _ hx ↦ (cs.mem_bruhatInterval.mp hx).2

/-- Every closed interval `Set.Icc a b` in `BruhatOrder cs` is finite. -/
theorem finite_Icc_bruhatOrder (a b : BruhatOrder cs) : (Set.Icc a b).Finite := by
  have hpre : Set.Icc a b = BruhatOrder.ofElem '' cs.bruhatInterval a.elem b.elem := by
    ext x
    simp only [Set.mem_Icc, BruhatOrder.le_iff, Set.mem_image, cs.mem_bruhatInterval]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨x.elem, ⟨h₁, h₂⟩, by cases x; rfl⟩,
      by rintro ⟨y, hy, rfl⟩; exact hy⟩
  rw [hpre]
  exact (finite_bruhatInterval cs a.elem b.elem).image _

/-- Every Coxeter group's strong Bruhat poset is **locally finite**, with zero finiteness
assumption on `W`. -/
noncomputable instance BruhatOrder.instLocallyFiniteOrder :
    LocallyFiniteOrder (BruhatOrder cs) :=
  LocallyFiniteOrder.ofFiniteIcc fun a b ↦ finite_Icc_bruhatOrder cs a b

/-- Membership in `Finset.Icc a b` in `BruhatOrder cs`. -/
theorem BruhatOrder.mem_Icc_iff {a b x : BruhatOrder cs} :
    x ∈ Finset.Icc a b ↔ bruhatLe cs a.elem x.elem ∧ bruhatLe cs x.elem b.elem := by
  simp

/-- Covering relations in `BruhatOrder cs` are precisely Bruhat comparisons increasing Coxeter
length by `1`. -/
theorem BruhatOrder.covBy_iff {a b : BruhatOrder cs} :
    a ⋖ b ↔ bruhatLe cs a.elem b.elem ∧ cs.length a.elem + 1 = cs.length b.elem := by
  constructor
  · intro hcov
    obtain ⟨hle, hne⟩ := (BruhatOrder.lt_iff cs).mp hcov.lt
    obtain ⟨z, haz, hzb, hlenz⟩ := hle.exists_bruhatStep_of_ne hne
    have hzb_lt : BruhatOrder.ofElem (cs := cs) z < b :=
      (BruhatOrder.lt_iff cs).mpr ⟨hzb.bruhatLE, fun heq ↦ by
        change z = b.elem at heq
        rw [heq] at hlenz
        omega⟩
    have ha_eq : a = BruhatOrder.ofElem z := by
      by_contra hane
      have haz_lt : a < BruhatOrder.ofElem z :=
        (BruhatOrder.lt_iff cs).mpr ⟨haz, fun heq ↦ hane (BruhatOrder.ext heq)⟩
      exact hcov.2 haz_lt hzb_lt
    exact ⟨hle, by rw [ha_eq]; exact hlenz⟩
  · rintro ⟨hle, hlen⟩
    refine ⟨(BruhatOrder.lt_iff cs).mpr ⟨hle, fun heq ↦ by rw [heq] at hlen; omega⟩, ?_⟩
    intro c hac hcb
    obtain ⟨hac_le, hac_ne⟩ := (BruhatOrder.lt_iff cs).mp hac
    obtain ⟨hcb_le, hcb_ne⟩ := (BruhatOrder.lt_iff cs).mp hcb
    have h1 : cs.length a.elem < cs.length c.elem := hac_le.length_lt_of_ne hac_ne
    have h2 : cs.length c.elem < cs.length b.elem := hcb_le.length_lt_of_ne hcb_ne
    omega

/-- `BruhatOrder cs` is a **graded poset** with rank function `cs.length` (an instance of
`GradeMinOrder ℕ (BruhatOrder cs)`). -/
noncomputable instance BruhatOrder.instGradeMinOrder : GradeMinOrder ℕ (BruhatOrder cs) where
  grade a := cs.length a.elem
  grade_strictMono a b h := by
    obtain ⟨hle, hne⟩ := (BruhatOrder.lt_iff cs).mp h
    exact hle.length_lt_of_ne hne
  covBy_grade a b h := by
    obtain ⟨_, hlen⟩ := (BruhatOrder.covBy_iff cs).mp h
    exact Order.covBy_iff_add_one_eq.mpr hlen
  isMin_grade a ha := by
    have h1 : a ≤ ⊥ := ha (bot_le : (⊥ : BruhatOrder cs) ≤ a)
    have heq : a.elem = 1 := (bruhatLe_one_iff cs).mp ((BruhatOrder.le_iff cs).mp h1)
    rw [heq, cs.length_one]
    exact isMin_bot

/-- The grading function `grade ℕ` on `BruhatOrder cs` is the Coxeter length `cs.length`. -/
@[simp, grind =]
theorem BruhatOrder.grade_eq_length (a : BruhatOrder cs) :
    grade ℕ a = cs.length a.elem := rfl

end BruhatOrderAPI

/-! ### Subword property and Deodhar's lifting property -/

section SubwordAndLifting

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **Subword property (fixed reduced word)**: for any reduced word `ω` spelling `w`,
`u ≤ w` in strong Bruhat order if and only if `ω` has a **reduced** subword `σ` spelling `u`. -/
theorem bruhat_subword_of_isReduced_iff {u w : W} {ω : List B} (hω : cs.IsReduced ω)
    (hw : cs.wordProd ω = w) :
    bruhatLe cs u w ↔ ∃ σ : List B, σ.Sublist ω ∧ cs.IsReduced σ ∧ cs.wordProd σ = u := by
  subst hw
  constructor
  · intro h
    obtain ⟨σ, hsub, hprod, hlen⟩ := h.exists_sublist_wordProd_eq_length_eq ω rfl
    refine ⟨σ, hsub, ?_, hprod⟩
    change cs.length (cs.wordProd σ) = σ.length
    rw [hprod, hlen]
  · rintro ⟨σ, hsub, -, rfl⟩
    exact cs.bruhatLE_wordProd_of_sublist hω hsub

/-- **Subword property (universal form)**: `u ≤ w` in strong Bruhat order if and only if **every**
reduced word for `w` contains a reduced word for `u` as a subword. -/
theorem bruhat_subword_iff {u w : W} :
    bruhatLe cs u w ↔
      ∀ ω : List B, cs.IsReduced ω → cs.wordProd ω = w →
        ∃ σ : List B, σ.Sublist ω ∧ cs.IsReduced σ ∧ cs.wordProd σ = u := by
  constructor
  · intro h ω hω hw
    exact (bruhat_subword_of_isReduced_iff cs hω hw).mp h
  · intro hall
    obtain ⟨ω, hω, hw⟩ := cs.exists_isReduced w
    exact (bruhat_subword_of_isReduced_iff cs hω hw.symm).mpr (hall ω hω hw.symm)

/-- **Subword property (existential form)**: `u ≤ w` in strong Bruhat order if and only if **some**
reduced word for `w` contains a reduced word for `u` as a subword. -/
theorem bruhat_exists_subword_iff {u w : W} :
    bruhatLe cs u w ↔
      ∃ ω σ : List B, cs.IsReduced ω ∧ cs.wordProd ω = w ∧
        σ.Sublist ω ∧ cs.IsReduced σ ∧ cs.wordProd σ = u := by
  constructor
  · intro h
    obtain ⟨ω, hω, hw⟩ := cs.exists_isReduced w
    obtain ⟨σ, hsub, hσ, hu⟩ := (bruhat_subword_of_isReduced_iff cs hω hw.symm).mp h
    exact ⟨ω, σ, hω, hw.symm, hsub, hσ, hu⟩
  · rintro ⟨ω, σ, hω, hw, hsub, hσ, hu⟩
    exact (bruhat_subword_of_isReduced_iff cs hω hw).mpr ⟨σ, hsub, hσ, hu⟩

/-- **Deodhar's left lifting property** (Deodhar 1977; Björner–Brenti Proposition 2.2.7):
if `s_i u > u` (`¬ cs.IsLeftDescent u i`) and `s_i w < w` (`cs.IsLeftDescent w i`), then
`u ≤ w ↔ s_i u ≤ w` and `u ≤ w ↔ u ≤ s_i w`. -/
theorem bruhat_lifting_property {u w : W} {i : B}
    (hu : ¬ cs.IsLeftDescent u i) (hw : cs.IsLeftDescent w i) :
    (bruhatLe cs u w ↔ bruhatLe cs (cs.simple i * u) w) ∧
    (bruhatLe cs u w ↔ bruhatLe cs u (cs.simple i * w)) := by
  have hu_step : bruhatLe cs u (cs.simple i * u) := by
    have hlt : cs.length u < cs.length (cs.simple i * u) := by
      have := cs.not_isLeftDescent_iff.mp hu
      omega
    exact (cs.bruhatStep_simple_mul i hlt).bruhatLE
  have hw_step : bruhatLe cs (cs.simple i * w) w := by
    have hlt : cs.length (cs.simple i * w) < cs.length w := hw
    have h : cs.BruhatStep (cs.simple i * w) (cs.simple i * (cs.simple i * w)) :=
      cs.bruhatStep_simple_mul i (by simpa [cs.simple_mul_simple_cancel_left] using hlt)
    rw [bruhatLe_def]
    simpa [cs.simple_mul_simple_cancel_left] using h.bruhatLE
  refine ⟨⟨fun h ↦ h.simple_mul_of_isLeftDescent i hw, fun h ↦ hu_step.trans h⟩,
    ⟨fun h ↦ ?_, fun h ↦ h.trans hw_step⟩⟩
  have hsu_w : bruhatLe cs (cs.simple i * u) w := h.simple_mul_of_isLeftDescent i hw
  have hdesc_su : cs.IsLeftDescent (cs.simple i * u) i := by
    rw [CoxeterSystem.IsLeftDescent, cs.simple_mul_simple_cancel_left]
    have := cs.not_isLeftDescent_iff.mp hu
    omega
  have hstep := hsu_w.simple_mul_simple_mul_of_isLeftDescent hdesc_su
  rw [bruhatLe_def]
  simpa [cs.simple_mul_simple_cancel_left] using hstep

/-- **Deodhar's right lifting property**: if `u s_i > u` (`¬ cs.IsRightDescent u i`) and
`w s_i < w` (`cs.IsRightDescent w i`), then `u ≤ w ↔ u s_i ≤ w` and `u ≤ w ↔ u ≤ w s_i`. -/
theorem bruhat_lifting_property_right {u w : W} {i : B}
    (hu : ¬ cs.IsRightDescent u i) (hw : cs.IsRightDescent w i) :
    (bruhatLe cs u w ↔ bruhatLe cs (u * cs.simple i) w) ∧
    (bruhatLe cs u w ↔ bruhatLe cs u (w * cs.simple i)) := by
  have hu' : ¬ cs.IsLeftDescent u⁻¹ i := by rwa [cs.isLeftDescent_inv_iff]
  have hw' : cs.IsLeftDescent w⁻¹ i := by rwa [cs.isLeftDescent_inv_iff]
  have h := bruhat_lifting_property cs hu' hw'
  have hinv_u : cs.simple i * u⁻¹ = (u * cs.simple i)⁻¹ := by
    rw [mul_inv_rev, cs.inv_simple]
  have hinv_w : cs.simple i * w⁻¹ = (w * cs.simple i)⁻¹ := by
    rw [mul_inv_rev, cs.inv_simple]
  rw [hinv_u, hinv_w, bruhatLe_inv_iff, bruhatLe_inv_iff, bruhatLe_inv_iff] at h
  exact h

end SubwordAndLifting

/-! ### Compatibility with parabolic subgroups and minimal coset quotients `W^J` -/

section ParabolicCompatibility

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Parabolic projection `w ↦ cs.minimalCosetRep J w` is monotone in strong Bruhat order. -/
theorem bruhatLe_minimalCosetRep_mono (J : Set B) {u w : W} (h : bruhatLe cs u w) :
    bruhatLe cs (cs.minimalCosetRep J u) (cs.minimalCosetRep J w) :=
  h.minimalCosetRep J

/-- **Deodhar's parabolic projection characterization**: for `u ∈ W^J` and arbitrary `w ∈ W`,
`u ≤ w` in strong Bruhat order if and only if `u ≤ cs.minimalCosetRep J w`. -/
theorem bruhatLe_iff_bruhatLe_minimalCosetRep {J : Set B} {u : W}
    (hu : IsRightMinimalRep cs J u) (w : W) :
    bruhatLe cs u w ↔ bruhatLe cs u (cs.minimalCosetRep J w) := by
  constructor
  · intro h
    have hm := bruhatLe_minimalCosetRep_mono cs J h
    rwa [hu.minimalCosetRep_eq] at hm
  · intro h
    exact h.trans (cs.minimalCosetRep_bruhatLE J w)

/-- Standard parabolic subgroups are downward closed (lower ideals) in strong Bruhat order. -/
theorem mem_stdParabolicSubgroup_of_bruhatLe {J : Set B} {u v : W}
    (hv : v ∈ stdParabolicSubgroup cs J) (huv : bruhatLe cs u v) :
    u ∈ stdParabolicSubgroup cs J :=
  cs.mem_parabolic_of_bruhatLE hv huv

/-- Strong Bruhat order on `stdParabolicSystem cs J` agrees identically with the restriction of
strong Bruhat order on `W`. -/
theorem bruhatLe_stdParabolicSystem_iff (J : Set B) (u v : stdParabolicSubgroup cs J) :
    bruhatLe (stdParabolicSystem cs J) u v ↔ bruhatLe cs u.1 v.1 := by
  obtain ⟨ω, hω, hprod⟩ := (stdParabolicSystem cs J).exists_isReduced v
  have hω' : cs.IsReduced (ω.map Subtype.val) := (stdParabolicSystem_isReduced_iff cs J ω).mp hω
  have hprod' : cs.wordProd (ω.map Subtype.val) = v.1 := by
    rw [← stdParabolicSystem_wordProd, ← hprod]
  rw [bruhat_subword_of_isReduced_iff (stdParabolicSystem cs J) hω hprod.symm,
    bruhat_subword_of_isReduced_iff cs hω' hprod']
  constructor
  · rintro ⟨σ, hsub, hσ, hσu⟩
    refine ⟨σ.map Subtype.val, hsub.map _, (stdParabolicSystem_isReduced_iff cs J σ).mp hσ, ?_⟩
    rw [← stdParabolicSystem_wordProd, hσu]
  · rintro ⟨τ, hsub, hτ, hτu⟩
    obtain ⟨σ, hσω, rfl⟩ := List.sublist_map_iff.mp hsub
    refine ⟨σ, hσω, (stdParabolicSystem_isReduced_iff cs J σ).mpr hτ, ?_⟩
    apply Subtype.ext
    rw [stdParabolicSystem_wordProd, hτu]

/-- **Deodhar's parabolic lifting property (Property Z on `W^J`)**: if `u, w ∈ W^J`,
`¬ cs.IsLeftDescent u i`, and `cs.IsLeftDescent w i`, then `s_i w ∈ W^J`, `u ≤ w ↔ u ≤ s_i w`,
and either `s_i u ∈ W^J` with `u ≤ w ↔ s_i u ≤ w`, or `s_i u = u * s_j` for some `j ∈ J`
with `(s_i u)^J = u`. -/
theorem parabolic_bruhat_lifting {J : Set B} {u w : W} {i : B}
    (hu : IsRightMinimalRep cs J u) (hw : IsRightMinimalRep cs J w)
    (hui : ¬ cs.IsLeftDescent u i) (hwi : cs.IsLeftDescent w i) :
    IsRightMinimalRep cs J (cs.simple i * w) ∧
    (bruhatLe cs u w ↔ bruhatLe cs u (cs.simple i * w)) ∧
    ((IsRightMinimalRep cs J (cs.simple i * u) ∧
        (bruhatLe cs u w ↔ bruhatLe cs (cs.simple i * u) w)) ∨
      (∃ j ∈ J, cs.simple i * u = u * cs.simple j ∧
        cs.minimalCosetRep J (cs.simple i * u) = u)) := by
  have hsw : IsRightMinimalRep cs J (cs.simple i * w) :=
    CoxeterSystem.IsMinimalCosetRep.simple_mul_of_isLeftDescent cs hw hwi
  have hlift := bruhat_lifting_property cs hui hwi
  refine ⟨hsw, hlift.2, ?_⟩
  by_cases hsu : IsRightMinimalRep cs J (cs.simple i * u)
  · exact Or.inl ⟨hsu, hlift.1⟩
  · refine Or.inr ?_
    obtain ⟨j, hjJ, hjeq⟩ := (not_isRightMinimalRep_simple_mul_iff cs hu i).mp hsu
    exact ⟨j, hjJ, hjeq, minimalCosetRep_simple_mul_of_not_isRightMinimalRep cs hu hsu⟩

/-- Covering relations in the induced Bruhat order on `W^J` are exactly length-1 Bruhat steps
inside `W^J`. -/
theorem parabolicQuotient_covBy_iff {J : Set B} {u w : W}
    (hu : IsRightMinimalRep cs J u) (hw : IsRightMinimalRep cs J w) :
    cs.MinimalCosetRepCovBy J u w ↔ bruhatLe cs u w ∧ cs.length u + 1 = cs.length w := by
  rw [cs.minimalCosetRepCovBy_iff]
  exact ⟨fun ⟨_, _, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hu, hw, h1, h2⟩⟩

/-- **Saturated chain property on `W^J`**: for `u ≤ w` in `W^J`, there exists a chain in `W^J`
from `u` to `w` of length `ℓ(w) - ℓ(u)` in which every step is a Bruhat cover of length `+1`. -/
theorem exists_saturated_parabolic_chain {J : Set B} {u w : W}
    (hu : IsRightMinimalRep cs J u) (hw : IsRightMinimalRep cs J w) (h : bruhatLe cs u w) :
    ∃ (C : cs.MinimalCosetRepChain J),
      C.head = ⟨w, hw⟩ ∧ C.last = ⟨u, hu⟩ ∧ C.length = cs.length w - cs.length u := by
  obtain ⟨C, hhead, hlast⟩ := cs.exists_minimalCosetRepChain hu hw h
  have hlen := C.length_last_add_length
  simp only [hhead, hlast] at hlen
  exact ⟨C, hhead, hlast, by omega⟩

/-- **Saturated chain property on arbitrary Bruhat intervals `[u, w]`**: for every `u ≤ w` in `W`,
there exists a function `f : Fin (ℓ(w) - ℓ(u) + 1) → BruhatOrder cs` with `f 0 = ⟨u⟩`,
`f (Fin.last _) = ⟨w⟩`, and `f k ⋖ f (k + 1)` for every step `k`. -/
theorem exists_saturated_bruhat_chain {u w : W} (h : bruhatLe cs u w) :
    ∃ f : Fin (cs.length w - cs.length u + 1) → BruhatOrder cs,
      f 0 = BruhatOrder.ofElem u ∧
      f (Fin.last _) = BruhatOrder.ofElem w ∧
      ∀ k : Fin (cs.length w - cs.length u), f k.castSucc ⋖ f k.succ := by
  obtain ⟨n, hn⟩ : ∃ n, cs.length w - cs.length u = n := ⟨_, rfl⟩
  induction n generalizing w with
  | zero =>
    have hle := bruhatLe_length_le cs h
    have heq : u = w := by
      by_contra hne
      have hlt := h.length_lt_of_ne hne
      omega
    subst heq
    refine ⟨fun _ ↦ BruhatOrder.ofElem u, rfl, rfl, fun k ↦ ?_⟩
    exact Fin.elim0 (k.cast (by omega))
  | succ m ih =>
    have hne : u ≠ w := by
      rintro rfl
      omega
    obtain ⟨z, huz, hzw, hlenz⟩ := h.exists_bruhatStep_of_ne hne
    have hle_uz := bruhatLe_length_le cs huz
    have hm : cs.length z - cs.length u = m := by omega
    obtain ⟨g, hg0, hglast, hgcov⟩ := ih huz hm
    let f : Fin (cs.length w - cs.length u + 1) → BruhatOrder cs := fun k ↦
      if hk : k.val ≤ m then g ⟨k.val, by omega⟩ else BruhatOrder.ofElem w
    refine ⟨f, ?_, ?_, fun k ↦ ?_⟩
    · simp only [f, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
      exact hg0
    · simp only [f, Fin.val_last]
      have hnot : ¬ (cs.length w - cs.length u ≤ m) := by omega
      simp [hnot]
    · by_cases hk : k.val < m
      · have h1 : k.castSucc.val ≤ m := by simp only [Fin.val_castSucc]; omega
        have h2 : k.succ.val ≤ m := by simp only [Fin.val_succ]; omega
        simp only [f, h1, h2, ↓reduceDIte]
        have heq1 : (⟨k.castSucc.val, by omega⟩ : Fin (cs.length z - cs.length u + 1)) =
            (⟨k.val, by omega⟩ : Fin (cs.length z - cs.length u)).castSucc := by
          ext; simp
        have heq2 : (⟨k.succ.val, by omega⟩ : Fin (cs.length z - cs.length u + 1)) =
            (⟨k.val, by omega⟩ : Fin (cs.length z - cs.length u)).succ := by
          ext; simp
        rw [heq1, heq2]
        exact hgcov ⟨k.val, by omega⟩
      · have hkeq : k.val = m := by omega
        have h1 : k.castSucc.val ≤ m := by simp only [Fin.val_castSucc]; omega
        have h2 : ¬ (k.succ.val ≤ m) := by simp only [Fin.val_succ]; omega
        simp only [f, h1, h2, ↓reduceDIte]
        have hge : g ⟨k.castSucc.val, by omega⟩ = BruhatOrder.ofElem z := by
          have : (⟨k.castSucc.val, by omega⟩ : Fin (cs.length z - cs.length u + 1)) =
              Fin.last _ := by
            ext; simp [hkeq, hm]
          rw [this, hglast]
        rw [hge, BruhatOrder.covBy_iff]
        exact ⟨hzw.bruhatLE, hlenz⟩

end ParabolicCompatibility

/-! ### Eulerianity, Verma's Möbius theorem, and the Bruhat diamond property -/

section VermaMobius

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private theorem neg_one_pow_sub_eq_mul {𝕜 : Type*} [Ring 𝕜] {a b : ℕ} (h : a ≤ b) :
    (-1 : 𝕜) ^ (b - a) = (-1 : 𝕜) ^ a * (-1 : 𝕜) ^ b := by
  have h1 : (-1 : 𝕜) ^ a * (-1 : 𝕜) ^ (b - a) = (-1 : 𝕜) ^ b := by
    rw [← pow_add, Nat.add_sub_of_le h]
  have h2 : (-1 : 𝕜) ^ a * ((-1 : 𝕜) ^ a * (-1 : 𝕜) ^ (b - a)) = (-1 : 𝕜) ^ (b - a) := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [← h2, h1]

private theorem not_isRightDescent_mul_simple_of_isRightDescent {w : W} {i : B}
    (hw : cs.IsRightDescent w i) : ¬ cs.IsRightDescent (w * cs.simple i) i := by
  rw [CoxeterSystem.IsRightDescent, mul_assoc, cs.simple_mul_simple_self, mul_one]
  exact not_lt.mpr (le_of_lt hw)

/-- Key Eulerian cancellation lemma: when `w` has right descent `i` and `u` does not, the
alternating length sum over `Finset.Icc u w` vanishes over every ring `𝕜` (no finiteness on `W`). -/
private theorem sum_neg_one_pow_length_Icc_of_not_isRightDescent {𝕜 : Type*} [Ring 𝕜]
    {u w : BruhatOrder cs} {i : B} (hu : ¬ cs.IsRightDescent u.elem i)
    (hw : cs.IsRightDescent w.elem i) :
    ∑ x ∈ Finset.Icc u w, (-1 : 𝕜) ^ cs.length x.elem = 0 := by
  classical
  -- Step 1: Partition `[u, w]` by whether `i` is a right descent.
  let I := Finset.Icc u w
  let A := I.filter fun x ↦ ¬ cs.IsRightDescent x.elem i
  let Bset := I.filter fun x ↦ cs.IsRightDescent x.elem i
  have hdisj : Disjoint A Bset :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  have hunion : A ∪ Bset = I := by
    ext x
    simp only [A, Bset, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ by tauto⟩
  -- Step 2: Match `A` bijectively with `Bset` via right multiplication by `s_i`.
  have hstep : ∀ x ∈ A, BruhatOrder.ofElem (cs := cs) (x.elem * cs.simple i) ∈ Bset := by
    intro x hx
    obtain ⟨hxI, hxnot⟩ := Finset.mem_filter.mp hx
    obtain ⟨hux, hxw⟩ := (BruhatOrder.mem_Icc_iff cs).mp hxI
    rw [Finset.mem_filter, BruhatOrder.mem_Icc_iff]
    have hlt : cs.length x.elem < cs.length (x.elem * cs.simple i) := by
      have := cs.not_isRightDescent_iff.mp hxnot
      omega
    have hxs_le_w : bruhatLe cs (x.elem * cs.simple i) w.elem :=
      hxw.mul_simple_of_isRightDescent i hw
    have hu_le_xs : bruhatLe cs u.elem (x.elem * cs.simple i) :=
      hux.trans (cs.bruhatStep_mul_simple i hlt).bruhatLE
    have hdesc : cs.IsRightDescent (x.elem * cs.simple i) i := by
      rw [CoxeterSystem.IsRightDescent, mul_assoc, cs.simple_mul_simple_self, mul_one]
      exact hlt
    exact ⟨⟨hu_le_xs, hxs_le_w⟩, hdesc⟩
  have hBsum : ∑ x ∈ Bset, (-1 : 𝕜) ^ cs.length x.elem =
      ∑ x ∈ A, (-1 : 𝕜) ^ (cs.length x.elem + 1) := by
    symm
    refine Finset.sum_bij (fun x _ ↦ BruhatOrder.ofElem (cs := cs) (x.elem * cs.simple i))
      hstep ?_ ?_ ?_
    · intro x₁ _ x₂ _ heq
      have hval : x₁.elem * cs.simple i = x₂.elem * cs.simple i := congrArg BruhatOrder.elem heq
      exact BruhatOrder.ext (mul_right_cancel hval)
    · intro y hy
      obtain ⟨hyI, hyi⟩ := Finset.mem_filter.mp hy
      obtain ⟨huy, hyw⟩ := (BruhatOrder.mem_Icc_iff cs).mp hyI
      refine ⟨BruhatOrder.ofElem (cs := cs) (y.elem * cs.simple i), ?_, ?_⟩
      · rw [Finset.mem_filter, BruhatOrder.mem_Icc_iff]
        have hu_le_ys : bruhatLe cs u.elem (y.elem * cs.simple i) :=
          ((bruhat_lifting_property_right cs hu hyi).2).mp huy
        have hys_le_w : bruhatLe cs (y.elem * cs.simple i) w.elem :=
          (cs.bruhatStep_mul_simple_of_isRightDescent i hyi).bruhatLE.trans hyw
        exact ⟨⟨hu_le_ys, hys_le_w⟩, not_isRightDescent_mul_simple_of_isRightDescent cs hyi⟩
      · ext; simp [mul_assoc, cs.simple_mul_simple_self]
    · intro x hx
      have hxnot := (Finset.mem_filter.mp hx).2
      rw [cs.not_isRightDescent_iff.mp hxnot]
  -- Step 3: Cancel opposite-parity contributions from `A` and `Bset`.
  have hsum : ∑ x ∈ I, (-1 : 𝕜) ^ cs.length x.elem =
      ∑ x ∈ A, (-1 : 𝕜) ^ cs.length x.elem + ∑ x ∈ Bset, (-1 : 𝕜) ^ cs.length x.elem := by
    rw [← hunion, Finset.sum_union hdisj]
  rw [hsum, hBsum]
  have hneg : ∑ x ∈ A, (-1 : 𝕜) ^ (cs.length x.elem + 1) =
      -(∑ x ∈ A, (-1 : 𝕜) ^ cs.length x.elem) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pow_succ, mul_neg_one]
  rw [hneg, add_neg_cancel]

private theorem sum_neg_one_pow_length_Icc_of_ne {𝕜 : Type*} [Ring 𝕜]
    {u w : BruhatOrder cs} (hne : u ≠ w) :
    ∑ x ∈ Finset.Icc u w, (-1 : 𝕜) ^ cs.length x.elem = 0 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, cs.length w.elem = n := ⟨_, rfl⟩
  induction n using Nat.strongRecOn generalizing u w with
  | ind n ih =>
    by_cases hle : u ≤ w
    · -- Step 1: Pick a right descent `i` of `w` (`w ≠ 1` since `u < w`).
      have hlt : cs.length u.elem < cs.length w.elem :=
        ((BruhatOrder.le_iff cs).mp hle).length_lt_of_ne (fun h ↦ hne (BruhatOrder.ext h))
      have hw_ne : w.elem ≠ 1 := by
        intro h1
        rw [h1, cs.length_one] at hlt
        omega
      obtain ⟨i, hwi⟩ := cs.exists_rightDescent_of_ne_one hw_ne
      by_cases hui : cs.IsRightDescent u.elem i
      · -- Step 2: Both `u` and `w` descend at `i`; shift down to `u' = u s_i`, `w' = w s_i`.
        let u' : BruhatOrder cs := BruhatOrder.ofElem (u.elem * cs.simple i)
        let w' : BruhatOrder cs := BruhatOrder.ofElem (w.elem * cs.simple i)
        have hu'not : ¬ cs.IsRightDescent u'.elem i :=
          not_isRightDescent_mul_simple_of_isRightDescent cs hui
        have hu'_le_u : u' ≤ u :=
          (cs.bruhatStep_mul_simple_of_isRightDescent i hui).bruhatLE
        have hw'_le_w : w' ≤ w :=
          (cs.bruhatStep_mul_simple_of_isRightDescent i hwi).bruhatLE
        have hsub1 : Finset.Icc u w ⊆ Finset.Icc u' w :=
          Finset.Icc_subset_Icc hu'_le_u le_rfl
        have hsub2 : Finset.Icc u w' ⊆ Finset.Icc u' w' :=
          Finset.Icc_subset_Icc hu'_le_u le_rfl
        -- Step 3: Show `[u', w] \ [u, w] = [u', w'] \ [u, w']` by right lifting.
        have hsdiff :
            Finset.Icc u' w \ Finset.Icc u w = Finset.Icc u' w' \ Finset.Icc u w' := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hu'x, hxw⟩, hnot⟩
            have hnot_ux : ¬ u ≤ x := fun hux ↦ hnot ⟨hux, hxw⟩
            have hxnot : ¬ cs.IsRightDescent x.elem i := fun hxi ↦ hnot_ux <| by
              have hlift := ((bruhat_lifting_property_right cs hu'not hxi).1).mp hu'x
              simpa [u', mul_assoc, cs.simple_mul_simple_self] using hlift
            have hxw' : x ≤ w' := ((bruhat_lifting_property_right cs hxnot hwi).2).mp hxw
            exact ⟨⟨hu'x, hxw'⟩, fun ⟨hux, _⟩ ↦ hnot_ux hux⟩
          · rintro ⟨⟨hu'x, hxw'⟩, hnot⟩
            exact ⟨⟨hu'x, hxw'.trans hw'_le_w⟩, fun ⟨hux, _⟩ ↦ hnot ⟨hux, hxw'⟩⟩
        -- Step 4: Combine vanishing on `[u', w]`, `[u', w']`, and `[u, w']` by induction.
        have hw'len : cs.length w'.elem < n := by
          rw [← hn]; exact hwi
        have hu'_ne_w' : u' ≠ w' := fun h ↦ hne <| BruhatOrder.ext <| by
          have hval : u.elem * cs.simple i = w.elem * cs.simple i :=
            congrArg BruhatOrder.elem h
          exact mul_right_cancel hval
        have hu_ne_w' : u ≠ w' := fun h ↦ by
          have hval : u.elem = w.elem * cs.simple i := congrArg BruhatOrder.elem h
          exact not_isRightDescent_mul_simple_of_isRightDescent cs hwi (hval ▸ hui)
        have h1 := Finset.sum_sdiff hsub1
          (f := fun x : BruhatOrder cs ↦ (-1 : 𝕜) ^ cs.length x.elem)
        have h2 := Finset.sum_sdiff hsub2
          (f := fun x : BruhatOrder cs ↦ (-1 : 𝕜) ^ cs.length x.elem)
        have hIu'w : ∑ x ∈ Finset.Icc u' w, (-1 : 𝕜) ^ cs.length x.elem = 0 :=
          sum_neg_one_pow_length_Icc_of_not_isRightDescent cs hu'not hwi
        have hIu'w' : ∑ x ∈ Finset.Icc u' w', (-1 : 𝕜) ^ cs.length x.elem = 0 :=
          ih (cs.length w'.elem) hw'len hu'_ne_w' rfl
        have hIuw' : ∑ x ∈ Finset.Icc u w', (-1 : 𝕜) ^ cs.length x.elem = 0 :=
          ih (cs.length w'.elem) hw'len hu_ne_w' rfl
        rw [hsdiff, hIu'w] at h1
        rw [hIu'w', hIuw', add_zero] at h2
        rwa [h2, zero_add] at h1
      · exact sum_neg_one_pow_length_Icc_of_not_isRightDescent cs hui hwi
    · have hempty : Finset.Icc u w = ∅ := Finset.Icc_eq_empty hle
      rw [hempty, Finset.sum_empty]

/-- **Eulerian alternating sum on arbitrary Bruhat intervals** (valid for arbitrary, possibly
infinite Coxeter groups and arbitrary rings `𝕜`):
`∑ x ∈ Icc u w, (-1)^{ℓ(x)} = if u = w then (-1)^{ℓ(u)} else 0`. -/
theorem sum_neg_one_pow_length_Icc_bruhatOrder {𝕜 : Type*} [Ring 𝕜] (u w : BruhatOrder cs)
    [Decidable (u = w)] :
    ∑ x ∈ Finset.Icc u w, (-1 : 𝕜) ^ cs.length x.elem =
      if u = w then (-1 : 𝕜) ^ cs.length u.elem else 0 := by
  by_cases heq : u = w
  · subst heq
    simp
  · simp [heq, sum_neg_one_pow_length_Icc_of_ne cs heq]

/-- **Normalized Eulerian alternating sum on arbitrary Bruhat intervals**:
`∑ x ∈ Icc u w, (-1)^{ℓ(x) - ℓ(u)} = if u = w then 1 else 0`. -/
theorem sum_neg_one_pow_length_sub_Icc_bruhatOrder {𝕜 : Type*} [Ring 𝕜]
    (u w : BruhatOrder cs) [Decidable (u = w)] :
    ∑ x ∈ Finset.Icc u w, (-1 : 𝕜) ^ (cs.length x.elem - cs.length u.elem) =
      if u = w then 1 else 0 := by
  have hmul :
      ∑ x ∈ Finset.Icc u w, (-1 : 𝕜) ^ (cs.length x.elem - cs.length u.elem) =
        (-1 : 𝕜) ^ cs.length u.elem * ∑ x ∈ Finset.Icc u w, (-1 : 𝕜) ^ cs.length x.elem := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact neg_one_pow_sub_eq_mul (bruhatLe_length_le cs ((BruhatOrder.mem_Icc_iff cs).mp hx).1)
  rw [hmul, sum_neg_one_pow_length_Icc_bruhatOrder cs u w]
  split_ifs
  · rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  · simp

/-- **Verma's Theorem (1971)** (Björner–Brenti Theorem 2.7.9): in **any** (possibly infinite)
Coxeter group `W` and over any ring `𝕜`, the Möbius function `IncidenceAlgebra.mu 𝕜` of strong
Bruhat order is given by `μ(u, w) = (-1)^{ℓ(w) - ℓ(u)}` for `u ≤ w` and `0` otherwise. -/
theorem mu_bruhatOrder_eq {𝕜 : Type*} [Ring 𝕜] [DecidableEq W] (u w : BruhatOrder cs)
    [Decidable (u ≤ w)] :
    IncidenceAlgebra.mu 𝕜 u w =
      if u ≤ w then (-1 : 𝕜) ^ (cs.length w.elem - cs.length u.elem) else 0 := by
  classical
  let f : IncidenceAlgebra 𝕜 (BruhatOrder cs) :=
    ⟨fun a b ↦ if a ≤ b then (-1 : 𝕜) ^ (cs.length b.elem - cs.length a.elem) else 0,
      fun _ _ h ↦ by simp [h]⟩
  have hfzeta : f * IncidenceAlgebra.zeta 𝕜 = 1 := by
    ext a b
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply]
    have hcongr :
        ∑ x ∈ Finset.Icc a b, f a x * IncidenceAlgebra.zeta 𝕜 x b =
          ∑ x ∈ Finset.Icc a b, (-1 : 𝕜) ^ (cs.length x.elem - cs.length a.elem) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      obtain ⟨hax, hxb⟩ := Finset.mem_Icc.mp hx
      have hfax : f a x = (-1 : 𝕜) ^ (cs.length x.elem - cs.length a.elem) := by
        change (if a ≤ x then _ else _) = _
        simp [hax]
      rw [hfax, IncidenceAlgebra.zeta_of_le hxb, mul_one]
    rw [hcongr]
    exact sum_neg_one_pow_length_sub_Icc_bruhatOrder cs a b
  have hmu : f = IncidenceAlgebra.mu 𝕜 :=
    left_inv_eq_right_inv hfzeta (IncidenceAlgebra.zeta_mul_mu (𝕜 := 𝕜) (α := BruhatOrder cs))
  have hval := congrArg (fun g : IncidenceAlgebra 𝕜 (BruhatOrder cs) ↦ g u w) hmu.symm
  rw [hval]
  by_cases h : u ≤ w
  · simp only [f, IncidenceAlgebra.coe_mk, h, ↓reduceIte]
  · simp only [f, IncidenceAlgebra.coe_mk, h, ↓reduceIte]

/-- **Verma's Möbius formula on Bruhat intervals**: for any `u ≤ w` in `BruhatOrder cs`
(arbitrary, possibly infinite `W`), `IncidenceAlgebra.mu 𝕜 u w = (-1)^{ℓ(w) - ℓ(u)}`. -/
theorem mu_bruhatOrder_of_le {𝕜 : Type*} [Ring 𝕜] [DecidableEq W] {u w : BruhatOrder cs}
    (h : u ≤ w) :
    IncidenceAlgebra.mu 𝕜 u w = (-1 : 𝕜) ^ (cs.length w.elem - cs.length u.elem) := by
  classical
  simpa [h] using mu_bruhatOrder_eq (𝕜 := 𝕜) cs u w

/-- **Bruhat diamond property** (Björner–Brenti Lemma 2.7.3): every Bruhat interval `[u, w]` of
length `2` in any (possibly infinite) Coxeter group has exactly `2` elements strictly between `u`
and `w` (and `4` elements in total). -/
theorem card_Ioo_bruhatOrder_of_length_add_two {u w : BruhatOrder cs} (h : u ≤ w)
    (hlen : cs.length w.elem = cs.length u.elem + 2) :
    (Finset.Ioo u w).card = 2 := by
  classical
  have hne : u ≠ w := by
    rintro rfl
    omega
  have hsum : ∑ x ∈ Finset.Icc u w, (-1 : ℤ) ^ (cs.length x.elem - cs.length u.elem) = 0 := by
    simpa [hne] using sum_neg_one_pow_length_sub_Icc_bruhatOrder (𝕜 := ℤ) cs u w
  have hIcc : Finset.Icc u w = insert u (insert w (Finset.Ioo u w)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
    constructor
    · rintro ⟨hux, hxw⟩
      by_cases hxu : x = u
      · exact Or.inl hxu
      · by_cases hxw' : x = w
        · exact Or.inr (Or.inl hxw')
        · exact Or.inr (Or.inr ⟨lt_of_le_of_ne hux (Ne.symm hxu), lt_of_le_of_ne hxw hxw'⟩)
    · rintro (rfl | rfl | ⟨hux, hxw⟩)
      · exact ⟨le_rfl, h⟩
      · exact ⟨h, le_rfl⟩
      · exact ⟨hux.le, hxw.le⟩
  have hu_not : u ∉ insert w (Finset.Ioo u w) := by
    simp [hne]
  have hw_not : w ∉ Finset.Ioo u w := by
    simp
  rw [hIcc, Finset.sum_insert hu_not, Finset.sum_insert hw_not] at hsum
  have hIoo_sum :
      ∑ x ∈ Finset.Ioo u w, (-1 : ℤ) ^ (cs.length x.elem - cs.length u.elem) =
        -((Finset.Ioo u w).card : ℤ) := by
    have hterm : ∀ x ∈ Finset.Ioo u w,
        (-1 : ℤ) ^ (cs.length x.elem - cs.length u.elem) = -1 := by
      intro x hx
      obtain ⟨hux, hxw⟩ := Finset.mem_Ioo.mp hx
      have h1 : cs.length u.elem < cs.length x.elem :=
        ((BruhatOrder.le_iff cs).mp hux.le).length_lt_of_ne (fun he ↦ hux.ne (BruhatOrder.ext he))
      have h2 : cs.length x.elem < cs.length w.elem :=
        ((BruhatOrder.le_iff cs).mp hxw.le).length_lt_of_ne (fun he ↦ hxw.ne (BruhatOrder.ext he))
      have hsub : cs.length x.elem - cs.length u.elem = 1 := by omega
      rw [hsub, pow_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  rw [hIoo_sum, Nat.sub_self, pow_zero, hlen, Nat.add_sub_cancel_left] at hsum
  norm_num at hsum
  omega

/-- On any nontrivial closed Bruhat interval `[u, w]` (`u < w`) in an arbitrary (possibly infinite)
Coxeter group, the elements of even length and odd length are equinumerous. -/
theorem card_Icc_bruhatOrder_even_eq_odd {u w : BruhatOrder cs} (hlt : u < w) :
    ((Finset.Icc u w).filter fun x ↦ Even (cs.length x.elem)).card =
      ((Finset.Icc u w).filter fun x ↦ Odd (cs.length x.elem)).card := by
  classical
  have hsum : ∑ x ∈ Finset.Icc u w, (-1 : ℤ) ^ cs.length x.elem = 0 := by
    simpa [hlt.ne] using sum_neg_one_pow_length_Icc_bruhatOrder (𝕜 := ℤ) cs u w
  let E := (Finset.Icc u w).filter fun x ↦ Even (cs.length x.elem)
  let O := (Finset.Icc u w).filter fun x ↦ Odd (cs.length x.elem)
  have hdisj : Disjoint E O :=
    Finset.disjoint_filter.mpr fun _ _ he ho ↦ (Nat.not_odd_iff_even.mpr he) ho
  have hunion : E ∪ O = Finset.Icc u w := by
    ext x
    simp only [E, O, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
      (Nat.even_or_odd (cs.length x.elem)).elim (fun he ↦ Or.inl ⟨hx, he⟩)
        (fun ho ↦ Or.inr ⟨hx, ho⟩)⟩
  have hE : ∑ x ∈ E, (-1 : ℤ) ^ cs.length x.elem = (E.card : ℤ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ Even.neg_one_pow (Finset.mem_filter.mp hx).2,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hO : ∑ x ∈ O, (-1 : ℤ) ^ cs.length x.elem = -(O.card : ℤ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ Odd.neg_one_pow (Finset.mem_filter.mp hx).2,
      Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hEq : (E.card : ℤ) + -(O.card : ℤ) = 0 := by
    rw [← hE, ← hO, ← Finset.sum_union hdisj, hunion]
    exact hsum
  change E.card = O.card
  omega

end VermaMobius

/-! ### Non-degenerate intended-domain witnesses (finite `A₂` and infinite dihedral `I_∞`) -/

section Witnesses

/-- Finite intended-domain witness in type `A₂` (`S₃`, `TauCeti.permCoxeterSystem 3`):
for `w = s₀ * s₁` of length `2`, `⊥ ≤ ⟨w⟩`, `(Finset.Ioo ⊥ ⟨w⟩).card = 2` (Bruhat diamond),
and `IncidenceAlgebra.mu ℤ ⊥ ⟨w⟩ = 1`. -/
private theorem permCoxeterSystem_three_bruhat_witness :
    let cs := TauCeti.permCoxeterSystem 3
    let u : BruhatOrder cs := ⊥
    let w : BruhatOrder cs := BruhatOrder.ofElem (cs.simple 0 * cs.simple 1)
    u ≤ w ∧
    cs.length w.elem = 2 ∧
    (Finset.Ioo u w).card = 2 ∧
    IncidenceAlgebra.mu ℤ u w = 1 := by
  let cs := TauCeti.permCoxeterSystem 3
  let u : BruhatOrder cs := ⊥
  let w : BruhatOrder cs := BruhatOrder.ofElem (cs.simple 0 * cs.simple 1)
  have hs01 : cs.simple 0 ≠ cs.simple 1 := fun h ↦
    absurd (cs.simple_injective h) (by decide)
  have hlen : cs.length w.elem = 2 := by
    have hne0 : cs.length (cs.simple 0 * cs.simple 1) ≠ 0 := by
      intro h0
      have h1 : cs.simple 0 * cs.simple 1 = 1 := cs.length_eq_zero_iff.mp h0
      have : cs.simple 0 = cs.simple 1 := by
        calc cs.simple 0 = cs.simple 0 * cs.simple 1 * cs.simple 1 := by
              rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
          _ = cs.simple 1 := by rw [h1, one_mul]
      exact hs01 this
    rcases cs.length_mul_simple (cs.simple 0) 1 with h | h
    · rw [cs.length_simple] at h; exact h
    · rw [cs.length_simple] at h; omega
  have hle : u ≤ w := one_bruhatLe cs w.elem
  have hcard : (Finset.Ioo u w).card = 2 :=
    card_Ioo_bruhatOrder_of_length_add_two cs hle (by simp [u, hlen])
  have hmu : IncidenceAlgebra.mu ℤ u w = 1 := by
    rw [mu_bruhatOrder_of_le cs hle]
    simp [u, hlen]
  exact ⟨hle, hlen, hcard, hmu⟩

/-- Infinite Coxeter group witness in the infinite dihedral group `I_∞`
(`(CoxeterMatrix.infiniteDihedral).toCoxeterSystem`): `W` is genuinely `Infinite`, yet Bruhat
intervals are finite (`LocallyFiniteOrder`), the length-2 interval `[1, s₀ s₁]` satisfies the
Bruhat diamond property `#(Ioo 1 (s₀ s₁)) = 2`, and Verma's Möbius formula gives
`μ(1, s₀ s₁) = 1` and `μ(1, s₀ s₁ s₀) = -1`. -/
private theorem infiniteDihedral_bruhat_mobius_witness :
    let cs := (CoxeterMatrix.infiniteDihedral).toCoxeterSystem
    Infinite (CoxeterMatrix.infiniteDihedral).Group ∧
    ∃ (_ : DecidableEq (CoxeterMatrix.infiniteDihedral).Group),
      let w₂ : BruhatOrder cs := BruhatOrder.ofElem (cs.ofSignedLength 2)
      let w₃ : BruhatOrder cs := BruhatOrder.ofElem (cs.ofSignedLength 3)
      (Finset.Ioo (⊥ : BruhatOrder cs) w₂).card = 2 ∧
      IncidenceAlgebra.mu ℤ (⊥ : BruhatOrder cs) w₂ = 1 ∧
      IncidenceAlgebra.mu ℤ (⊥ : BruhatOrder cs) w₃ = -1 := by
  classical
  let cs := (CoxeterMatrix.infiniteDihedral).toCoxeterSystem
  have hinf : Infinite (CoxeterMatrix.infiniteDihedral).Group :=
    Infinite.of_surjective cs.signedLengthEquiv cs.signedLengthEquiv.surjective
  refine ⟨hinf, inferInstance, ?_⟩
  let w₂ : BruhatOrder cs := BruhatOrder.ofElem (cs.ofSignedLength 2)
  let w₃ : BruhatOrder cs := BruhatOrder.ofElem (cs.ofSignedLength 3)
  have hlen2 : cs.length w₂.elem = 2 := by
    simp [w₂]
  have hlen3 : cs.length w₃.elem = 3 := by
    simp [w₃]
  have hle2 : (⊥ : BruhatOrder cs) ≤ w₂ := bot_le
  have hle3 : (⊥ : BruhatOrder cs) ≤ w₃ := bot_le
  have hcard : (Finset.Ioo (⊥ : BruhatOrder cs) w₂).card = 2 :=
    card_Ioo_bruhatOrder_of_length_add_two cs hle2 (by simp [hlen2])
  have hmu2 : IncidenceAlgebra.mu ℤ (⊥ : BruhatOrder cs) w₂ = 1 := by
    rw [mu_bruhatOrder_of_le cs hle2]
    simp [hlen2]
  have hmu3 : IncidenceAlgebra.mu ℤ (⊥ : BruhatOrder cs) w₃ = -1 := by
    rw [mu_bruhatOrder_of_le cs hle3]
    simp [hlen3]
  exact ⟨hcard, hmu2, hmu3⟩

end Witnesses

end PaperLib.CoxeterSystem.Parabolic
