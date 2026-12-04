/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Constructive.BrouwerTreeExponentiation
public import PaperLib.SetTheory.Ordinal.FormalCantor

/-!
# Cantor Normal Form Embedding into Constructive Brouwer Trees

This module constructs the canonical order embedding `PaperLib.Constructive.BrouwerTree.cnfToBrw`
from the classical ordinal segment `Set.Iio (Ordinal.epsilon.{u} 0)` into any constructive
`Constructive.BrouwerTree` `B`, factoring through the formal Cantor normal form representation
`Order.CantorNormalForm.ofIioEpsilonZero` and constructive `omegaPow`. All definitions and proofs
are verified under standard Lean axioms.

## Main definitions

- `PaperLib.Constructive.BrouwerTree.cnfToBrw`: interpretation of `Set.Iio (Ordinal.epsilon.{u} 0)`
  in any constructive Brouwer tree `B` by well-founded recursion along formal Cantor normal forms.
- `PaperLib.Constructive.BrouwerTree.cnfToBrwOrderEmbedding`: packaged order embedding
  `Set.Iio (Ordinal.epsilon.{u} 0) ↪o B` induced by `cnfToBrw`.
- `PaperLib.Constructive.BrouwerTree.IsCnfBelowEpsilonZero`: predicate characterizing Brouwer trees
  lying in the image of `cnfToBrw`.

## Main results

- `PaperLib.Constructive.BrouwerTree.lt_omega0_opow_of_lt_epsilon_zero`: `o < ω ^ o` for `o < ε₀`.
- `PaperLib.Constructive.BrouwerTree.mem_ofIioEpsilonZero_lt`: every formal CNF exponent of
  `x < ε₀` is strictly smaller than `x`.
- `PaperLib.Constructive.BrouwerTree.cnfToBrw_eq_foldr`, `cnfToBrw_zero`, `cnfToBrw_one`,
  `cnfToBrw_omega0`: recursive unfolding and base-case evaluations of `cnfToBrw`.
- `PaperLib.Constructive.BrouwerTree.cnfToBrw_lt_epsilonZero`,
  `PaperLib.Constructive.BrouwerTree.cnfToBrw_strictMono`,
  `PaperLib.Constructive.BrouwerTree.cnfToBrw_mono`,
  `PaperLib.Constructive.BrouwerTree.cnfToBrw_lt_iff`,
  `PaperLib.Constructive.BrouwerTree.cnfToBrw_le_iff`,
  `PaperLib.Constructive.BrouwerTree.cnfToBrw_inj`,
  `PaperLib.Constructive.BrouwerTree.cnfToBrwOrderEmbedding_apply`:
  boundedness below `epsilonZero B` and strict order-embedding properties.
- `PaperLib.Constructive.BrouwerTree.isCnfBelowEpsilonZero_cnfToBrw`,
  `PaperLib.Constructive.BrouwerTree.isCnfBelowEpsilonZero_zero`,
  `PaperLib.Constructive.BrouwerTree.IsCnfBelowEpsilonZero.lt_epsilonZero`: API for the image
  predicate `IsCnfBelowEpsilonZero`.

## References

- N. Kraus, F. Nordvall Forsberg, and C. Xu, *Connecting Constructive Notions of Ordinals in
  Homotopy Type Theory*, MFCS 2021, LIPIcs **202** (2021), 70:1–70:16
  (doi:10.4230/LIPIcs.MFCS.2021.70).
- W. Sierpiński, *Cardinal and Ordinal Numbers*, Państwowe Wydawnictwo Naukowe, 1958.
- A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics: An Introduction*,
  Studies in Logic and the Foundations of Mathematics, Elsevier, 1988
  (doi:10.1016/S0049-237X(09)X7019-9).
-/

public section

open Constructive Constructive.BrouwerTree
open scoped Constructive

namespace PaperLib.Constructive.BrouwerTree

universe u v

/-- Every ordinal strictly below `ε₀` satisfies `o < ω ^ o`. -/
theorem lt_omega0_opow_of_lt_epsilon_zero {o : Ordinal.{u}} (ho : o < Ordinal.epsilon.{u} 0) :
    o < Ordinal.omega0 ^ o := by
  rw [Ordinal.lt_epsilon_zero] at ho
  rcases ho with ⟨n, hn⟩
  induction n generalizing o with
  | zero => simp at hn
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hn
    rcases lt_or_ge o ((fun a : Ordinal.{u} ↦ Ordinal.omega0 ^ a)^[n] 0) with hlt | hle
    · exact ih hlt
    · exact hn.trans_le ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone hle)

/-- Every exponent occurring in the formal Cantor normal form of `x < ε₀` is strictly less
than `x`. -/
theorem mem_ofIioEpsilonZero_lt {x e : Set.Iio (Ordinal.epsilon.{u} 0)}
    (he : e ∈ (Order.CantorNormalForm.ofIioEpsilonZero x).toList) : e < x := by
  have hmem : e.1 ∈ (Order.CantorNormalForm.ofOrdinal x.1).toList := by
    rw [← Order.CantorNormalForm.map_subtype_ofIioEpsilonZero x, Order.CantorNormalForm.toList_map]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hle : Ordinal.omega0 ^ e.1 ≤ x.1 := by
    rw [← Order.CantorNormalForm.evalOrdinal_ofOrdinal x.1]
    exact Order.CantorNormalForm.opow_le_evalOrdinal_of_mem_toList hmem
  exact Subtype.mk_lt_mk.mpr ((lt_omega0_opow_of_lt_epsilon_zero e.2).trans_le hle)

/-- Canonical embedding of classical ordinals below `ε₀` into a constructive `BrouwerTree`,
defined by well-founded recursion along formal Cantor normal forms. -/
noncomputable def cnfToBrw (B : Type v) [BrouwerTree B]
    (x : Set.Iio (Ordinal.epsilon.{u} 0)) : B :=
  WellFounded.fix (C := fun _ ↦ B) wellFounded_lt
    (fun x rec ↦
      ((Order.CantorNormalForm.ofIioEpsilonZero x).toList.attach.map
        (fun p ↦ omegaPow (rec p.1 (mem_ofIioEpsilonZero_lt p.2)))).foldr add zero)
    x

/-- Unfolding recursion equation for `cnfToBrw` as a right fold over formal Cantor normal form
exponents. -/
theorem cnfToBrw_eq_foldr (B : Type v) [BrouwerTree B]
    (x : Set.Iio (Ordinal.epsilon.{u} 0)) :
    cnfToBrw B x =
      ((Order.CantorNormalForm.ofIioEpsilonZero x).toList.map
        (fun e ↦ omegaPow (cnfToBrw B e))).foldr add zero := by
  conv_lhs => unfold cnfToBrw; rw [WellFounded.fix_eq]
  congr 1
  exact List.attach_map_val (l := (Order.CantorNormalForm.ofIioEpsilonZero x).toList)
    (f := fun e ↦ omegaPow (cnfToBrw B e))

private theorem ofIioEpsilonZero_toList_zero
    (h0 : (0 : Ordinal.{u}) < Ordinal.epsilon.{u} 0) :
    (Order.CantorNormalForm.ofIioEpsilonZero ⟨0, h0⟩).toList = [] := by
  rw [← List.map_eq_nil_iff (f := Subtype.val)]
  change ((Order.CantorNormalForm.map
      (OrderEmbedding.subtype (· ∈ Set.Iio (Ordinal.epsilon.{u} 0)))
      (Order.CantorNormalForm.ofIioEpsilonZero ⟨0, h0⟩)).toList) = []
  rw [Order.CantorNormalForm.map_subtype_ofIioEpsilonZero, Order.CantorNormalForm.toList_ofOrdinal,
    Ordinal.CNF.zero_right]
  rfl

/-- `cnfToBrw` maps `0` to `zero`. -/
@[simp] theorem cnfToBrw_zero (B : Type v) [BrouwerTree B]
    {h0 : (0 : Ordinal.{u}) < Ordinal.epsilon.{u} 0} :
    cnfToBrw B ⟨0, h0⟩ = zero := by
  rw [cnfToBrw_eq_foldr, ofIioEpsilonZero_toList_zero h0]
  rfl

private theorem add_lt_epsilonZero {B : Type v} [BrouwerTree B] {α β : B}
    (hα : α < epsilonZero B) (hβ : β < epsilonZero B) :
    add α β < epsilonZero B := by
  have h1 : add α β < add α (epsilonZero B) := add_lt_add_right α hβ
  have hα' : α < omegaPow (epsilonZero B) := by rwa [omegaPow_epsilonZero]
  have h2 : add α (epsilonZero B) = epsilonZero B := by
    conv_lhs => rw [← omegaPow_epsilonZero (B := B)]
    rw [add_omegaPow_eq_of_lt hα', omegaPow_epsilonZero]
  rwa [h2] at h1

private theorem foldr_add_lt_epsilonZero {B : Type v} [BrouwerTree B]
    {l : List B} (hl : ∀ α ∈ l, α < epsilonZero B) :
    l.foldr add zero < epsilonZero B := by
  induction l with
  | nil =>
    have hz : (zero : B) < omegaPow (epsilonZero B) := zero_lt_omegaPow (epsilonZero B)
    rwa [omegaPow_epsilonZero] at hz
  | cons a t ih =>
    exact add_lt_epsilonZero (hl a List.mem_cons_self)
      (ih fun α hα ↦ hl α (List.mem_cons_of_mem a hα))

/-- Every image `cnfToBrw B x` lies strictly below `epsilonZero B`. -/
theorem cnfToBrw_lt_epsilonZero (B : Type v) [BrouwerTree B]
    (x : Set.Iio (Ordinal.epsilon.{u} 0)) : cnfToBrw B x < epsilonZero B := by
  refine wellFounded_lt.induction (C := fun y ↦ cnfToBrw B y < epsilonZero B) x fun y ih ↦ ?_
  rw [cnfToBrw_eq_foldr]
  refine foldr_add_lt_epsilonZero fun α hα ↦ ?_
  rcases List.mem_map.mp hα with ⟨e, he, rfl⟩
  have he_lt : cnfToBrw B e < epsilonZero B := ih e (mem_ofIioEpsilonZero_lt he)
  have hpow : omegaPow (cnfToBrw B e) < omegaPow (epsilonZero B) := omegaPow_strictMono he_lt
  rwa [omegaPow_epsilonZero] at hpow

private theorem foldr_add_lt_omegaPow {B : Type v} [BrouwerTree B] {β : B}
    {l : List B} (hl : ∀ α ∈ l, α < omegaPow β) :
    l.foldr add zero < omegaPow β := by
  induction l with
  | nil => exact zero_lt_omegaPow β
  | cons a t ih =>
    have h1 : add a (t.foldr add zero) < add a (omegaPow β) :=
      add_lt_add_right a (ih fun α hα ↦ hl α (List.mem_cons_of_mem a hα))
    rwa [add_omegaPow_eq_of_lt (hl a List.mem_cons_self)] at h1

private theorem foldr_omegaPow_strictMono {B : Type v} [BrouwerTree B]
    {f : Set.Iio (Ordinal.epsilon.{u} 0) → B}
    {l₁ l₂ : List (Set.Iio (Ordinal.epsilon.{u} 0))}
    (hl₁ : l₁.SortedGE) (hl₂ : l₂.SortedGE) (hlt : l₁ < l₂)
    (hmono : ∀ b ∈ l₂, ∀ a, a < b → f a < f b) :
    (l₁.map (fun e ↦ omegaPow (f e))).foldr add zero <
      (l₂.map (fun e ↦ omegaPow (f e))).foldr add zero := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact False.elim (List.not_lt_nil [] hlt)
    | cons b t₂ =>
      simp only [List.map_nil, List.foldr_nil, List.map_cons, List.foldr_cons]
      exact lt_of_lt_of_le (zero_lt_omegaPow (f b)) (le_add_right _ _)
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact False.elim (List.not_lt_nil (a :: t₁) hlt)
    | cons b t₂ =>
      rw [List.cons_lt_cons_iff] at hlt
      rcases hlt with hab | ⟨rfl, htl⟩
      · have hbound :
            ((a :: t₁).map (fun e ↦ omegaPow (f e))).foldr add zero < omegaPow (f b) := by
          refine foldr_add_lt_omegaPow fun α hα ↦ ?_
          rcases List.mem_map.mp hα with ⟨z, hz, rfl⟩
          have hza : z ≤ a := by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact le_rfl
            · exact List.rel_of_pairwise_cons hl₁.pairwise hz'
          exact omegaPow_strictMono (hmono b List.mem_cons_self z (hza.trans_lt hab))
        exact lt_of_lt_of_le hbound (le_add_right _ _)
      · have htail :=
          ih hl₁.pairwise.of_cons.sortedGE hl₂.pairwise.of_cons.sortedGE htl
            (fun c hc z hz ↦ hmono c (List.mem_cons_of_mem a hc) z hz)
        exact add_lt_add_right (omegaPow (f a)) htail

/-- `cnfToBrw B` is strictly monotone on `Set.Iio (Ordinal.epsilon.{u} 0)`. -/
@[gcongr] theorem cnfToBrw_strictMono (B : Type v) [BrouwerTree B]
    {x y : Set.Iio (Ordinal.epsilon.{u} 0)} (hxy : x < y) :
    cnfToBrw B x < cnfToBrw B y := by
  have hall : ∀ y x : Set.Iio (Ordinal.epsilon.{u} 0),
      x < y → cnfToBrw B x < cnfToBrw B y := by
    intro y
    refine wellFounded_lt.induction
      (C := fun y ↦ ∀ x : Set.Iio (Ordinal.epsilon.{u} 0), x < y → cnfToBrw B x < cnfToBrw B y)
      y fun y ih x hxy ↦ ?_
    rw [cnfToBrw_eq_foldr B x, cnfToBrw_eq_foldr B y]
    have hlt_cnf :
        (Order.CantorNormalForm.ofIioEpsilonZero x).toList <
          (Order.CantorNormalForm.ofIioEpsilonZero y).toList :=
      Order.CantorNormalForm.epsilonZeroOrderIso.symm.lt_iff_lt.mpr hxy
    exact foldr_omegaPow_strictMono
      (Order.CantorNormalForm.ofIioEpsilonZero x).sortedGE
      (Order.CantorNormalForm.ofIioEpsilonZero y).sortedGE
      hlt_cnf
      (fun b hb a ha ↦ ih b (mem_ofIioEpsilonZero_lt hb) a ha)
  exact hall y x hxy

/-- `cnfToBrw B` is monotone on `Set.Iio (Ordinal.epsilon.{u} 0)`. -/
@[gcongr] theorem cnfToBrw_mono (B : Type v) [BrouwerTree B]
    {x y : Set.Iio (Ordinal.epsilon.{u} 0)} (hxy : x ≤ y) :
    cnfToBrw B x ≤ cnfToBrw B y := by
  rcases lt_or_eq_of_le hxy with hlt | rfl
  · exact le_of_lt (cnfToBrw_strictMono B hlt)
  · exact le_refl _

/-- Order-reflection characterization for `<` under `cnfToBrw`. -/
theorem cnfToBrw_lt_iff (B : Type v) [BrouwerTree B]
    {x y : Set.Iio (Ordinal.epsilon.{u} 0)} :
    cnfToBrw B x < cnfToBrw B y ↔ x < y := by
  refine ⟨fun h ↦ ?_, fun h ↦ cnfToBrw_strictMono B h⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact hlt
  · exact False.elim (not_lt_self _ h)
  · exact False.elim (not_lt_self _ (lt_trans h (cnfToBrw_strictMono B hgt)))

/-- Order-reflection characterization for `≤` under `cnfToBrw`. -/
theorem cnfToBrw_le_iff (B : Type v) [BrouwerTree B]
    {x y : Set.Iio (Ordinal.epsilon.{u} 0)} :
    cnfToBrw B x ≤ cnfToBrw B y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ cnfToBrw_mono B h⟩
  rcases le_or_gt x y with hle | hgt
  · exact hle
  · exact False.elim (not_lt_self _ (lt_of_lt_of_le (cnfToBrw_strictMono B hgt) h))

/-- Injectivity of `cnfToBrw`. -/
theorem cnfToBrw_inj (B : Type v) [BrouwerTree B]
    {x y : Set.Iio (Ordinal.epsilon.{u} 0)} (h : cnfToBrw B x = cnfToBrw B y) : x = y :=
  LE.le.antisymm ((cnfToBrw_le_iff B).mp (h ▸ le_refl _))
    ((cnfToBrw_le_iff B).mp (h.symm ▸ le_refl _))

/-- Order embedding of `Set.Iio (Ordinal.epsilon.{u} 0)` into a constructive `BrouwerTree`,
induced by `cnfToBrw`. -/
@[expose] noncomputable def cnfToBrwOrderEmbedding (B : Type v) [BrouwerTree B] :
    Set.Iio (Ordinal.epsilon.{u} 0) ↪o B where
  toFun := cnfToBrw B
  inj' _ _ h := cnfToBrw_inj B h
  map_rel_iff' := cnfToBrw_le_iff B

/-- Evaluation of `cnfToBrwOrderEmbedding`. -/
@[simp] theorem cnfToBrwOrderEmbedding_apply (B : Type v) [BrouwerTree B]
    (x : Set.Iio (Ordinal.epsilon.{u} 0)) :
    cnfToBrwOrderEmbedding.{u, v} B x = cnfToBrw B x :=
  rfl

/-- Predicate asserting that a Brouwer ordinal `α : B` lies in the Cantor normal form image
below `ε₀`. -/
@[expose] def IsCnfBelowEpsilonZero (B : Type v) [BrouwerTree B] (α : B) : Prop :=
  ∃ x : Set.Iio (Ordinal.epsilon.{0} 0), α = cnfToBrw B x

/-- Every element in the range of `cnfToBrw` (in universe `0`) satisfies
`IsCnfBelowEpsilonZero`. -/
theorem isCnfBelowEpsilonZero_cnfToBrw (B : Type v) [BrouwerTree B]
    (x : Set.Iio (Ordinal.epsilon.{0} 0)) :
    IsCnfBelowEpsilonZero B (cnfToBrw B x) :=
  ⟨x, rfl⟩

/-- `zero` lies in the Cantor normal form image below `ε₀`. -/
@[simp] theorem isCnfBelowEpsilonZero_zero (B : Type v) [BrouwerTree B] :
    IsCnfBelowEpsilonZero B zero :=
  ⟨⟨0, Ordinal.epsilon_pos 0⟩, (cnfToBrw_zero B).symm⟩

/-- Every Brouwer ordinal in the Cantor normal form image below `ε₀` is strictly below
`epsilonZero B`. -/
theorem IsCnfBelowEpsilonZero.lt_epsilonZero (B : Type v) [BrouwerTree B] {α : B}
    (hα : IsCnfBelowEpsilonZero B α) : α < epsilonZero B := by
  rcases hα with ⟨x, rfl⟩
  exact cnfToBrw_lt_epsilonZero B x

private theorem ofOrdinal_one_toList :
    (Order.CantorNormalForm.ofOrdinal (1 : Ordinal.{u})).toList = [0] := by
  rw [Order.CantorNormalForm.toList_ofOrdinal, Ordinal.CNF.ne_zero one_ne_zero]
  have hlog : Ordinal.log Ordinal.omega0 (1 : Ordinal.{u}) = 0 := by
    rw [← Ordinal.opow_zero Ordinal.omega0, Ordinal.log_opow Ordinal.one_lt_omega0]
  rw [hlog, Ordinal.opow_zero, Ordinal.div_one, Ordinal.mod_one, Ordinal.CNF.zero_right]
  simp

private theorem ofOrdinal_omega0_toList :
    (Order.CantorNormalForm.ofOrdinal Ordinal.omega0.{u}).toList = [1] := by
  rw [Order.CantorNormalForm.toList_ofOrdinal,
    Ordinal.CNF.ne_zero Ordinal.omega0_pos.ne']
  have hlog : Ordinal.log Ordinal.omega0 (Ordinal.omega0.{u}) = 1 := by
    conv_lhs => arg 2; rw [← Ordinal.opow_one Ordinal.omega0]
    exact Ordinal.log_opow Ordinal.one_lt_omega0 1
  rw [hlog, Ordinal.opow_one, Ordinal.div_self Ordinal.omega0_pos.ne',
    Ordinal.mod_self, Ordinal.CNF.zero_right]
  simp

private theorem ofIioEpsilonZero_toList_eq_singleton
    {x e : Set.Iio (Ordinal.epsilon.{u} 0)}
    (h : (Order.CantorNormalForm.ofOrdinal x.1).toList = [e.1]) :
    (Order.CantorNormalForm.ofIioEpsilonZero x).toList = [e] := by
  have hmap : ((Order.CantorNormalForm.ofIioEpsilonZero x).toList.map Subtype.val) = [e.1] := by
    change (Order.CantorNormalForm.map
        (OrderEmbedding.subtype (· ∈ Set.Iio (Ordinal.epsilon.{u} 0)))
        (Order.CantorNormalForm.ofIioEpsilonZero x)).toList = [e.1]
    rw [Order.CantorNormalForm.map_subtype_ofIioEpsilonZero]
    exact h
  cases hl : (Order.CantorNormalForm.ofIioEpsilonZero x).toList with
  | nil => simp [hl] at hmap
  | cons a t =>
    rw [hl] at hmap
    simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at hmap
    rcases hmap with ⟨ha, rfl⟩
    congr 1
    exact Subtype.ext ha

private theorem ofIioEpsilonZero_one_toList
    (h1 : (1 : Ordinal.{u}) < Ordinal.epsilon.{u} 0) :
    (Order.CantorNormalForm.ofIioEpsilonZero ⟨1, h1⟩).toList =
      [⟨0, Ordinal.epsilon_pos 0⟩] :=
  ofIioEpsilonZero_toList_eq_singleton ofOrdinal_one_toList

private theorem ofIioEpsilonZero_omega0_toList
    (hω : Ordinal.omega0.{u} < Ordinal.epsilon.{u} 0) :
    (Order.CantorNormalForm.ofIioEpsilonZero ⟨Ordinal.omega0, hω⟩).toList =
      [⟨1, by simpa using Ordinal.iterate_omega0_opow_lt_epsilon_zero 1⟩] :=
  ofIioEpsilonZero_toList_eq_singleton ofOrdinal_omega0_toList

/-- `cnfToBrw` maps `1` to `succ zero`. -/
theorem cnfToBrw_one (B : Type v) [BrouwerTree B]
    {h1 : (1 : Ordinal.{u}) < Ordinal.epsilon.{u} 0} :
    cnfToBrw B ⟨1, h1⟩ = succ zero := by
  rw [cnfToBrw_eq_foldr, ofIioEpsilonZero_one_toList]
  simp [BrouwerTree.add_zero, omegaPow_zero]

/-- `cnfToBrw` maps `ω` to `omega B`. -/
theorem cnfToBrw_omega0 (B : Type v) [BrouwerTree B]
    {hω : Ordinal.omega0.{u} < Ordinal.epsilon.{u} 0} :
    cnfToBrw B ⟨Ordinal.omega0, hω⟩ = omega B := by
  rw [cnfToBrw_eq_foldr, ofIioEpsilonZero_omega0_toList]
  simp [cnfToBrw_one, BrouwerTree.add_zero, omegaPow_succ, omegaPow_zero, BrouwerTree.one_mul]

end PaperLib.Constructive.BrouwerTree
