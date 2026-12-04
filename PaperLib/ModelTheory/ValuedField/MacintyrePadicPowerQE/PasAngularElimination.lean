/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.ModelTheory.Algebra.ValuedField
public import PaperLib.ModelTheory.MultiSorted.Syntax
public import PaperLib.ModelTheory.ValuedField.MacintyrePadicPowerQE.MacintyrePadicPower
public import PaperLib.ModelTheory.ValuedField.RobinsonHollySwissCheese.SwissCheeseBalls
public import Mathlib.RingTheory.LaurentSeries

import PaperLib.RingTheory.HahnSeries.Henselian
import PaperLib.RingTheory.Henselian.Valuation
import Mathlib.ModelTheory.Types
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Holly's Swiss-Cheese Cell Decomposition and Pas's Angular-Component Language

This module develops valued-field cell decomposition and angular-component splitting under
standard Lean axioms:

1. **Holly's Swiss-cheese decomposition and 1-variable quantifier elimination in `ACVF`**: reuses
   the canonical `Valuation.ValuedSwissCheese`, `Valuation.IsBallBoolComb`, and
   `Valuation.IsCanonicalSwissCheeseDecomp` carriers from
   `PaperLib.ModelTheory.ValuedField.RobinsonHollySwissCheese.SwissCheeseBalls` to prove
   one-variable quantifier-free cell decomposition and existential quantifier elimination in
   `Language.valuedRing` (`valStructure A`), together with the `p`-adic coset-ball cell
   decomposition of `ℚ_[p] \ {c}`.
2. **Pas's 3-sorted `(K, Γ, k, ac)` angular-component language and `RV` splitting**: formalizes
   Pas's 3-sorted language, proves the exact sequence `1 → kˣ → RV(K, A) → Γˣ → 1` and its
   `ac`-induced splitting `RVGroup A ≃* kˣ × Γˣ`, proves unique `n`-divisibility in `1 + 𝔪` under
   `[HenselianLocalRing A]` and `[CharZero (IsLocalRing.ResidueField A)]`, characterizes
   `macintyreNthPower` via a first-order `pasLanguage` formula `pasAcPowerFormula`, and constructs
   the canonical leading-coefficient angular component on `LaurentSeries F`.

## Main definitions

- `PaperLib.ModelTheory.ValuedField.PasSort`, `PaperLib.ModelTheory.ValuedField.PasFunc`,
  `PaperLib.ModelTheory.ValuedField.PasRel`, `PaperLib.ModelTheory.ValuedField.pasLanguage`:
  Pas's 3-sorted first-order language `(K, Γ, k, ac)`.
- `PaperLib.ModelTheory.ValuedField.AngularComponent`: angular component map `ac : K → k_A`
  agreeing with the canonical residue map on `Aˣ`.
- `PaperLib.ModelTheory.ValuedField.pasStructure`,
  `PaperLib.ModelTheory.ValuedField.pasAcPowerFormula`: canonical 3-sorted Pas structure and
  first-order `n`-th power formula.
- `PaperLib.ModelTheory.ValuedField.RVGroup`, `PaperLib.ModelTheory.ValuedField.rvUnitIncl`,
  `PaperLib.ModelTheory.ValuedField.rvValHom`, `PaperLib.ModelTheory.ValuedField.rvAcHom`,
  `PaperLib.ModelTheory.ValuedField.rvEquivProd`: leading-term group `RV(K, A) = Kˣ / (1 + 𝔪)`
  and its `ac`-induced product splitting.
- `PaperLib.ModelTheory.ValuedField.laurentAngularComponent`: canonical leading-coefficient
  angular component on `LaurentSeries F`.

## Main results

- `PaperLib.ModelTheory.ValuedField.acvfHolly_swissCheese_oneVarQuantifierElim`: Holly's unique
  canonical Swiss-cheese cell decomposition and 1-variable existential quantifier elimination in
  `ACVF`.
- `PaperLib.ModelTheory.ValuedField.padic_coset_cell_decomposition`: clopen coset-ball cell
  decomposition of `ℚ_[p] \ {c}` for every prime `p` and `n ≥ 1`.
- `PaperLib.ModelTheory.ValuedField.injective_rvUnitIncl`,
  `PaperLib.ModelTheory.ValuedField.surjective_rvValHom`,
  `PaperLib.ModelTheory.ValuedField.range_rvUnitIncl_eq_ker_rvValHom`: exactness of
  `1 → kˣ → RV(K, A) → Γˣ → 1`.
- `PaperLib.ModelTheory.ValuedField.existsUnique_pow_eq_of_mem_principalUnitGroup`: unique
  `n`-divisibility of `1 + 𝔪` in Henselian equicharacteristic-zero valued fields.
- `PaperLib.ModelTheory.ValuedField.pasAngularComponent_equicharZero_residueRV`,
  `PaperLib.ModelTheory.ValuedField.macintyreNthPower_iff_realize_pasAcPowerFormula`,
  `PaperLib.ModelTheory.ValuedField.macintyreNthPower_laurentSeries_iff`: Pas's `RV` splitting and
  first-order `(ac, v)` characterization of `n`-th powers in equicharacteristic zero and on
  `LaurentSeries F`.

## References

* Jan E. Holly, *Canonical forms for definable subsets of algebraically closed and real closed
  valued fields*, The Journal of Symbolic Logic 60(3) (1995), pp. 843–860,
  DOI `10.2307/2275760`.
* Angus Macintyre, *On definable subsets of p-adic fields*, The Journal of Symbolic Logic 41(3)
  (1976), pp. 605–610, DOI `10.2307/2272038`.
* Johan Pas, *Uniform p-adic cell decomposition and local zeta functions*, Journal für die reine
  und angewandte Mathematik 399 (1989), pp. 137–172, DOI `10.1515/crll.1989.399.137`.
* Antonio J. Engler and Alexander Prestel, *Valued Fields*, Springer Monographs in Mathematics,
  Springer-Verlag, Berlin–Heidelberg, 2005, ISBN `978-3-540-24221-5`.

## Tags

model theory, valued field, quantifier elimination, ACVF, Swiss cheese, angular component,
Pas language, leading-term group, Laurent series
-/

public section

universe u v

namespace PaperLib.ModelTheory.ValuedField

open Filter FirstOrder FirstOrder.Language FirstOrder.ValuedField Polynomial
open SetTheory.ErdosRadoSelectiveMacint

/-! ### Section 1: Holly's Swiss-Cheese 1-Variable QE in `ACVF` and `p`-Adic Coset Cells -/

section HollySwissCheese

private noncomputable def polyOfValuedTerm {K : Type u} [Field K] {α : Type v} (v : α → K) :
    Language.valuedRing.Term (α ⊕ Fin 1) → K[X]
  | .var (.inl a) => C (v a)
  | .var (.inr _) => X
  | .func (.inl f) ts => match f with
    | .add => polyOfValuedTerm v (ts 0) + polyOfValuedTerm v (ts 1)
    | .mul => polyOfValuedTerm v (ts 0) * polyOfValuedTerm v (ts 1)
    | .neg => -(polyOfValuedTerm v (ts 0))
    | .zero => 0
    | .one => 1
  | .func (.inr g) _ => Empty.elim (by simpa [Language.valRelLang_functions] using g)

private lemma realize_polyOfValuedTerm {K : Type u} [Field K] (A : ValuationSubring K)
    {α : Type v} (v : α → K) (t : Language.valuedRing.Term (α ⊕ Fin 1)) (x : K) :
    @Term.realize _ K (valStructure A) _ (Sum.elim v ![x]) t = (polyOfValuedTerm v t).eval x := by
  let _ := valStructure A
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  induction t with
  | var z =>
    rcases z with _ | i
    · simp [polyOfValuedTerm]
    · rw [Fin.eq_zero i]
      simp [polyOfValuedTerm]
  | func f ts ih =>
    rw [Term.realize_func]
    rcases f with f | g
    · rw [valStructure_funMap_inl]
      cases f <;> simp [polyOfValuedTerm, ih]
    · exact Empty.elim (by simpa [Language.valRelLang_functions] using g)

private lemma isBallBoolComb_qf {K : Type u} [Field K] [IsAlgClosed K]
    (A : ValuationSubring K) {α : Type v} (φ : Language.valuedRing.BoundedFormula α 1)
    (hφ : φ.IsQF) (v : α → K) :
    Valuation.IsBallBoolComb A.valuation
      {x : K | @BoundedFormula.Realize _ K (valStructure A) _ _ φ v ![x]} := by
  let _ := valStructure A
  let R (ψ : Language.valuedRing.BoundedFormula α 1) : Set K :=
    {x : K | @BoundedFormula.Realize _ K (valStructure A) _ _ ψ v ![x]}
  change Valuation.IsBallBoolComb A.valuation (R φ)
  induction hφ with
  | falsum =>
    have hR : R FirstOrder.Language.BoundedFormula.falsum = ∅ := by ext x; rfl
    rw [hR]
    exact .empty
  | @imp φ₁ φ₂ _ _ ih₁ ih₂ =>
    have hR : R (φ₁ ⟹ φ₂) = (R φ₁)ᶜ ∪ R φ₂ := by
      ext x
      simp [R, imp_iff_not_or]
    rw [hR]
    exact ih₁.compl.union ih₂
  | @of_isAtomic ψ hψ =>
    cases hψ with
    | equal t₁ t₂ =>
      have hR : R (t₁.bdEqual t₂) = {x : K | A.valuation
          ((polyOfValuedTerm v t₁ - polyOfValuedTerm v t₂).eval x) ≤
          A.valuation ((0 : K[X]).eval x)} := by
        ext x
        simp [R, BoundedFormula.realize_bdEqual, realize_polyOfValuedTerm, sub_eq_zero]
      rw [hR]
      exact Valuation.acvfPoly_valLe_mem_ballBoolComb A.valuation _ 0
    | @rel l relSym ts =>
      rcases relSym with r | r
      · exact Empty.elim r
      · cases l with
        | zero => exact Empty.elim r
        | succ l' =>
          cases l' with
          | zero =>
            have hrel : Sum.inr r = Language.valuedRing.valRel := congrArg Sum.inr
              ((Equiv.cast Language.valRelLang_relations_one).injective (Subsingleton.elim _ _))
            have hR : R (Relations.boundedFormula (Sum.inr r) ts) = {x : K | A.valuation
                ((polyOfValuedTerm v (ts 0)).eval x) ≤ A.valuation ((1 : K[X]).eval x)} := by
              ext x
              rw [hrel]
              change @Structure.RelMap _ _ (valStructure A) 1 Language.valuedRing.valRel
                (fun i ↦ @Term.realize _ K (valStructure A) _ (Sum.elim v ![x]) (ts i)) ↔ _
              rw [valStructure_relMap_valRel, realize_polyOfValuedTerm, ← A.valuation_le_one_iff]
              simp
            rw [hR]
            exact Valuation.acvfPoly_valLe_mem_ballBoolComb A.valuation _ 1
          | succ _ => exact Empty.elim r

/-- **Holly's Swiss-cheese cell decomposition and 1-variable quantifier elimination in `ACVF`:**
over any algebraically closed valued field `(K, A)`, every 1-variable QF `valuedRing` formula
admits a unique canonical disjoint `Valuation.ValuedSwissCheese` decomposition with quantifier-free
nonemptiness projection `𝒞.Nonempty ↔ ∃' φ`, as do polynomial valuation sets (`≤`, `<`, `=`). -/
theorem acvfHolly_swissCheese_oneVarQuantifierElim {K : Type u} [Field K] [IsAlgClosed K]
    (A : ValuationSubring K) :
    (∀ {α : Type v} (φ : Language.valuedRing.BoundedFormula α 1), φ.IsQF → ∀ v : α → K,
      ∃! 𝒞 : Finset (Valuation.ValuedSwissCheese A.valuation),
        Valuation.IsCanonicalSwissCheeseDecomp A.valuation
          {x : K | @BoundedFormula.Realize _ K (valStructure A) _ _ φ v ![x]} 𝒞 ∧
        (@BoundedFormula.Realize _ K (valStructure A) _ _ (∃' φ) v Fin.elim0 ↔
          𝒞.Nonempty)) ∧
    (∀ f g : K[X],
      (∃! 𝒞 : Finset (Valuation.ValuedSwissCheese A.valuation),
        Valuation.IsCanonicalSwissCheeseDecomp A.valuation
          {x : K | A.valuation (f.eval x) ≤ A.valuation (g.eval x)} 𝒞) ∧
      (∃! 𝒞 : Finset (Valuation.ValuedSwissCheese A.valuation),
        Valuation.IsCanonicalSwissCheeseDecomp A.valuation
          {x : K | A.valuation (f.eval x) < A.valuation (g.eval x)} 𝒞) ∧
      (∃! 𝒞 : Finset (Valuation.ValuedSwissCheese A.valuation),
        Valuation.IsCanonicalSwissCheeseDecomp A.valuation
          {x : K | f.eval x = g.eval x} 𝒞)) := by
  let _ := valStructure A
  have hnc := Valuation.noFiniteProperSubballCover_of_isAlgClosed A.valuation
  refine ⟨fun {α} φ hφ v ↦ ?_, fun f g ↦ ?_⟩
  · -- Step 1: Decompose the 1-variable QF set into canonical Swiss cheeses and project `∃'`.
    obtain ⟨𝒞, h𝒞, huniq⟩ :=
      Valuation.hollyTheorem_canonicalSwissCheese_decomp_of_isAlgClosed A.valuation
        (isBallBoolComb_qf A φ hφ v)
    have hcov : {x : K | @BoundedFormula.Realize _ K (valStructure A) _ _ φ v ![x]} =
        ⋃ s ∈ 𝒞, s.toSet := (Valuation.isCanonicalSwissCheeseDecomp_iff.mp h𝒞).1
    have hsnoc (x : K) : Fin.snoc (Fin.elim0 : Fin 0 → K) x = ![x] := by ext i; fin_cases i; rfl
    have hqe : @BoundedFormula.Realize _ K (valStructure A) _ _ (∃' φ) v Fin.elim0 ↔
        𝒞.Nonempty := by
      rw [BoundedFormula.realize_ex]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
      · rw [hsnoc] at hx
        obtain ⟨s, hs, _⟩ := Set.mem_iUnion₂.mp (hcov.subset hx)
        exact ⟨s, hs⟩
      · obtain ⟨x, hx⟩ := s.toSet_nonempty hnc
        refine ⟨x, ?_⟩
        rw [hsnoc]
        exact hcov.symm.subset (Set.mem_iUnion₂.mpr ⟨s, hs, hx⟩)
    exact ⟨𝒞, ⟨h𝒞, hqe⟩, fun 𝒞' h𝒞' ↦ huniq 𝒞' h𝒞'.1⟩
  · -- Step 2: Specialize canonical decomposition to polynomial valuation sets (`≤`, `<`, `=`).
    refine ⟨Valuation.acvfPoly_valLe_canonicalSwissCheese_decomp A.valuation f g,
      Valuation.acvfPoly_valLt_canonicalSwissCheese_decomp A.valuation f g, ?_⟩
    have heq : {x : K | f.eval x = g.eval x} =
        {x : K | A.valuation ((f - g).eval x) ≤ A.valuation ((0 : K[X]).eval x)} := by
      ext x
      simp [sub_eq_zero]
    rw [heq]
    exact Valuation.acvfPoly_valLe_canonicalSwissCheese_decomp A.valuation (f - g) 0

private theorem acvfHolly_padicComplexTwo_witness :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (A : ValuationSubring K),
      A ≠ ⊤ ∧
      ∀ (φ : Language.valuedRing.BoundedFormula (Fin 0) 1), φ.IsQF →
        ∃! 𝒞 : Finset (Valuation.ValuedSwissCheese A.valuation),
          Valuation.IsCanonicalSwissCheeseDecomp A.valuation
            {x : K | @BoundedFormula.Realize _ K (valStructure A) _ _ φ Fin.elim0 ![x]} 𝒞 ∧
          (@BoundedFormula.Realize _ K (valStructure A) _ _ (∃' φ) Fin.elim0 Fin.elim0 ↔
            𝒞.Nonempty) := by
  let v := (PadicComplex.valued 2).v
  let A := v.valuationSubring
  have hne : A ≠ ⊤ := by
    intro htop
    have h2 : v (2 : ℂ_[2]) = 1 / (2 : NNReal) := by
      simpa [v] using PadicComplex.valuation_p (p := 2)
    have hmem : (2 : ℂ_[2])⁻¹ ∈ A := htop.symm ▸ Subring.mem_top _
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, h2] at hmem
    norm_num at hmem
  exact ⟨ℂ_[2], inferInstance, inferInstance, A, hne,
    fun φ hφ ↦ (acvfHolly_swissCheese_oneVarQuantifierElim A).1 φ hφ Fin.elim0⟩

/-- **`p`-adic coset-ball cell decomposition:** `ℚ_[p] \ {c}` partitions into
`[(ℚ_[p]ˣ) : (ℚ_[p]ˣ)^n]` pairwise-disjoint open coset cells, each closed in `{x // x ≠ c}`. -/
theorem padic_coset_cell_decomposition {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (c : ℚ_[p]) :
    ∃ u : Fin (padicPowerSubgroup p n).index → ℚ_[p]ˣ,
      let C := fun i ↦ {x : ℚ_[p] | ∃ y : ℚ_[p]ˣ, x - c = (u i : ℚ_[p]) * (y : ℚ_[p]) ^ n}
      Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧ (∀ i, IsOpen (C i)) ∧
      (∀ i, IsClosed ((Subtype.val : {x : ℚ_[p] // x ≠ c} → ℚ_[p]) ⁻¹' C i)) ∧
      (⋃ i, C i) = {x : ℚ_[p] | x ≠ c} := by
  classical
  -- Step 1: Enumerate coset representatives of `ℚ_[p]ˣ ⧸ (ℚ_[p]ˣ)^n`.
  have : (padicPowerSubgroup p n).FiniteIndex := finiteIndex_padicPowerSubgroup hn
  have : Fintype (ℚ_[p]ˣ ⧸ padicPowerSubgroup p n) := Fintype.ofFinite _
  let e : Fin (padicPowerSubgroup p n).index ≃ (ℚ_[p]ˣ ⧸ padicPowerSubgroup p n) :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm :
      Fintype.card (ℚ_[p]ˣ ⧸ padicPowerSubgroup p n) = (padicPowerSubgroup p n).index)).symm
  choose u hu using fun i ↦ QuotientGroup.mk_surjective (e i)
  have hmem (i) (x) : (∃ y : ℚ_[p]ˣ, x - c = (u i : ℚ_[p]) * (y : ℚ_[p]) ^ n) ↔
      (x - c) / (u i : ℚ_[p]) ≠ 0 ∧ macintyreNthPower n ((x - c) / (u i : ℚ_[p])) := by
    simp only [div_ne_zero_iff, (u i).ne_zero, ne_eq, not_false_eq_true, and_true,
      macintyreNthPower_iff]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨by rw [hy]; exact mul_ne_zero (u i).ne_zero (pow_ne_zero n y.ne_zero),
        (y : ℚ_[p]), by rw [hy, mul_div_cancel_left₀ _ (u i).ne_zero]⟩, fun ⟨hx0, y, hy⟩ ↦ ?_⟩
    refine ⟨Units.mk0 y ?_, by
        change x - c = (u i : ℚ_[p]) * y ^ n; rw [hy, mul_div_cancel₀ _ (u i).ne_zero]⟩
    rintro rfl
    rw [zero_pow (by omega)] at hy
    exact hx0 ((div_eq_zero_iff.mp hy.symm).resolve_right (u i).ne_zero)
  refine ⟨u, fun i j hij ↦ Set.disjoint_left.mpr ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · -- Step 2: Pairwise disjointness from distinct cosets in `ℚ_[p]ˣ ⧸ (ℚ_[p]ˣ)^n`.
    rintro x ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    have hmul : u i * y₁ ^ n = u j * y₂ ^ n := Units.ext (by simpa using hy₁.symm.trans hy₂)
    have heq : (u i)⁻¹ * u j = (y₁ * y₂⁻¹) ^ n := by
      rw [← mul_inv_cancel_right ((u i)⁻¹ * u j) (y₂ ^ n), mul_assoc (u i)⁻¹ (u j) (y₂ ^ n),
        ← hmul, mul_pow, inv_pow]
      group
    exact hij (e.injective (by rw [← hu i, ← hu j]; exact QuotientGroup.eq.mpr ⟨_, heq.symm⟩))
  · -- Step 3: Each coset cell is open in `ℚ_[p]` as a preimage of nonzero `n`-th powers.
    dsimp only
    exact (Set.ext fun x ↦ (hmem i x).symm :
        (fun x ↦ (x - c) / (u i : ℚ_[p])) ⁻¹' {z : ℚ_[p] | z ≠ 0 ∧ macintyreNthPower n z} =
          {x : ℚ_[p] | ∃ y : ℚ_[p]ˣ, x - c = (u i : ℚ_[p]) * (y : ℚ_[p]) ^ n}) ▸
      ((isOpen_macintyreNthPower_ne_zero hn).preimage
        ((continuous_id.sub continuous_const).div_const (u i : ℚ_[p])))
  · -- Step 4: Each coset cell is closed in `ℚ_[p] \ {c}` as a preimage of `macintyreNthPower n`.
    dsimp only
    have hpre : (Subtype.val : {x : ℚ_[p] // x ≠ c} → ℚ_[p]) ⁻¹'
        {x : ℚ_[p] | ∃ y : ℚ_[p]ˣ, x - c = (u i : ℚ_[p]) * (y : ℚ_[p]) ^ n} =
        (fun x : {x : ℚ_[p] // x ≠ c} ↦ (x.1 - c) / (u i : ℚ_[p])) ⁻¹'
          {z | macintyreNthPower n z} := by
      ext ⟨x, hxc⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmem]
      exact and_iff_right (div_ne_zero (sub_ne_zero.mpr hxc) (u i).ne_zero)
    rw [hpre]
    exact (isClosed_macintyreNthPower hn).preimage
      ((continuous_subtype_val.sub continuous_const).div_const (u i : ℚ_[p]))
  · -- Step 5: The coset cells cover `ℚ_[p] \ {c}`.
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, ne_eq]
    refine ⟨fun ⟨i, y, hy⟩ hxc ↦ mul_ne_zero (u i).ne_zero (pow_ne_zero n y.ne_zero)
        (by simpa [hxc] using hy.symm), fun hxc ↦ ?_⟩
    let xc : ℚ_[p]ˣ := Units.mk0 (x - c) (sub_ne_zero.mpr hxc)
    let i := e.symm (QuotientGroup.mk xc)
    obtain ⟨y, hy⟩ :=
      QuotientGroup.eq.mp ((hu i).trans (e.apply_symm_apply (QuotientGroup.mk xc)))
    refine ⟨i, y, ?_⟩
    have hxc' : xc = u i * y ^ n := by
      have h' : (u i)⁻¹ * xc = y ^ n := by simpa [powMonoidHom_apply] using hy.symm
      rw [← h']
      group
    simpa [xc] using congrArg Units.val hxc'

end HollySwissCheese

/-! ### Section 2: Pas's 3-Sorted `(K, Γ, k, ac)` Language, `RV` Sequence & Equichar Zero -/

/-- Sorts of Pas's language: valued field (`vf`), value group (`vg`), residue field (`rf`). -/
inductive PasSort : Type | vf | vg | rf deriving DecidableEq

/-- Function symbols of Pas's 3-sorted language `(K, Γ, k, ac)`. -/
inductive PasFunc : (n : ℕ) → (Fin n → PasSort) → PasSort → Type
  | vfZero : PasFunc 0 Fin.elim0 .vf
  | vfOne : PasFunc 0 Fin.elim0 .vf
  | vfAdd : PasFunc 2 (fun _ ↦ .vf) .vf
  | vfMul : PasFunc 2 (fun _ ↦ .vf) .vf
  | vfNeg : PasFunc 1 (fun _ ↦ .vf) .vf
  | rfZero : PasFunc 0 Fin.elim0 .rf
  | rfOne : PasFunc 0 Fin.elim0 .rf
  | rfAdd : PasFunc 2 (fun _ ↦ .rf) .rf
  | rfMul : PasFunc 2 (fun _ ↦ .rf) .rf
  | rfNeg : PasFunc 1 (fun _ ↦ .rf) .rf
  | vgZero : PasFunc 0 Fin.elim0 .vg
  | vgOne : PasFunc 0 Fin.elim0 .vg
  | vgMul : PasFunc 2 (fun _ ↦ .vg) .vg
  | vgInv : PasFunc 1 (fun _ ↦ .vg) .vg
  | val : PasFunc 1 (fun _ ↦ .vf) .vg
  | ac : PasFunc 1 (fun _ ↦ .vf) .rf

/-- Relation symbols of Pas's 3-sorted language: order `≤` on the value group `vg`. -/
inductive PasRel : (n : ℕ) → (Fin n → PasSort) → Type | vgLe : PasRel 2 (fun _ ↦ .vg)

/-- Pas's 3-sorted first-order language `(K, Γ, k, ac)`. -/
@[expose] def pasLanguage : FirstOrder.MSLanguage.{0, 0, 0} PasSort := ⟨PasFunc, PasRel⟩

/-- Definitional unfolding of `pasLanguage`. -/
theorem pasLanguage_def :
    pasLanguage = (⟨PasFunc, PasRel⟩ : FirstOrder.MSLanguage.{0, 0, 0} PasSort) := rfl

/-- Canonical sort carriers `(K, A.ValueGroup, IsLocalRing.ResidueField A)` for Pas's language. -/
abbrev pasCarrier {K : Type u} [Field K] (A : ValuationSubring K) : PasSort → Type u
  | .vf => K
  | .vg => A.ValueGroup
  | .rf => IsLocalRing.ResidueField A

/-- An angular component map `ac : K → k` on a valued field `(K, A)`. -/
@[ext] structure AngularComponent (K : Type u) [Field K] (A : ValuationSubring K) : Type u where
  /-- Underlying angular component map into the residue field. -/
  ac : K → IsLocalRing.ResidueField A
  /-- Zero maps to zero. -/
  map_zero' : ac 0 = 0
  /-- Multiplicativity on the field `K`. -/
  map_mul' : ∀ x y : K, ac (x * y) = ac x * ac y
  /-- Agreement with the canonical residue map on valuation units `Aˣ`. -/
  map_unit' : ∀ u : A, IsUnit u → ac (u : K) = IsLocalRing.residue A u

section AngularComponentAPI

variable {K : Type u} [Field K] {A : ValuationSubring K}

/-- `ac 0 = 0` for an angular component. -/
@[simp] theorem AngularComponent.map_zero (c : AngularComponent K A) : c.ac 0 = 0 := c.map_zero'

/-- Multiplicativity of an angular component. -/
@[simp] theorem AngularComponent.map_mul (c : AngularComponent K A) (x y : K) :
    c.ac (x * y) = c.ac x * c.ac y := c.map_mul' x y

/-- `ac 1 = 1` for an angular component. -/
@[simp] theorem AngularComponent.map_one (c : AngularComponent K A) : c.ac 1 = 1 := by
  simpa using c.map_unit' 1 isUnit_one

/-- Restriction of an angular component `c` to a group homomorphism `Kˣ →* kˣ`. -/
noncomputable def AngularComponent.unitsHom (c : AngularComponent K A) :
    Kˣ →* (IsLocalRing.ResidueField A)ˣ where
  toFun x := Units.mkOfMulEqOne (c.ac (x : K)) (c.ac ((x⁻¹ : Kˣ) : K))
    (by rw [← c.map_mul', Units.mul_inv, c.map_one])
  map_one' := Units.ext (by simp)
  map_mul' _ _ := Units.ext (by simp)

/-- Underlying residue-field element of `c.unitsHom x`. -/
@[simp] theorem AngularComponent.coe_unitsHom_apply (c : AngularComponent K A) (x : Kˣ) :
    (c.unitsHom x : IsLocalRing.ResidueField A) = c.ac (x : K) := by rfl

end AngularComponentAPI

section PasStructureAPI

variable {K : Type u} [Field K] (A : ValuationSubring K) (c : AngularComponent K A)

/-- Canonical `pasLanguage.MSStructure` on `pasCarrier A` induced by `c`. -/
@[expose, instance_reducible] noncomputable def pasStructure :
    pasLanguage.MSStructure (pasCarrier A) where
  funMap {n} {σ} {s} f x := match n, σ, s, f with
    | _, _, _, .vfZero => (0 : K)
    | _, _, _, .vfOne => (1 : K)
    | _, _, _, .vfAdd => x 0 + x 1
    | _, _, _, .vfMul => x 0 * x 1
    | _, _, _, .vfNeg => -(x 0)
    | _, _, _, .rfZero => (0 : IsLocalRing.ResidueField A)
    | _, _, _, .rfOne => (1 : IsLocalRing.ResidueField A)
    | _, _, _, .rfAdd => x 0 + x 1
    | _, _, _, .rfMul => x 0 * x 1
    | _, _, _, .rfNeg => -(x 0)
    | _, _, _, .vgZero => (0 : A.ValueGroup)
    | _, _, _, .vgOne => (1 : A.ValueGroup)
    | _, _, _, .vgMul => x 0 * x 1
    | _, _, _, .vgInv => (x 0)⁻¹
    | _, _, _, .val => A.valuation (x 0)
    | _, _, _, .ac => c.ac (x 0)
  relMap {n} {σ} r := match n, σ, r with | _, _, .vgLe => {x | x 0 ≤ x 1}

/-- Evaluation of `PasFunc.rfOne` in `pasStructure A c`. -/
@[simp] theorem pasStructure_funMap_rfOne (x : ∀ i : Fin 0, pasCarrier A (Fin.elim0 i)) :
    (pasStructure A c).funMap PasFunc.rfOne x = (1 : IsLocalRing.ResidueField A) := rfl

/-- Evaluation of `PasFunc.rfMul` in `pasStructure A c`. -/
@[simp] theorem pasStructure_funMap_rfMul (x : Fin 2 → IsLocalRing.ResidueField A) :
    (pasStructure A c).funMap PasFunc.rfMul x = x 0 * x 1 := rfl

/-- Evaluation of `PasFunc.vgOne` in `pasStructure A c`. -/
@[simp] theorem pasStructure_funMap_vgOne (x : ∀ i : Fin 0, pasCarrier A (Fin.elim0 i)) :
    (pasStructure A c).funMap PasFunc.vgOne x = (1 : A.ValueGroup) := rfl

/-- Evaluation of `PasFunc.vgMul` in `pasStructure A c`. -/
@[simp] theorem pasStructure_funMap_vgMul (x : Fin 2 → A.ValueGroup) :
    (pasStructure A c).funMap PasFunc.vgMul x = x 0 * x 1 := rfl

/-- Evaluation of `PasFunc.vgInv` in `pasStructure A c`. -/
@[simp] theorem pasStructure_funMap_vgInv (x : Fin 1 → A.ValueGroup) :
    (pasStructure A c).funMap PasFunc.vgInv x = (x 0)⁻¹ := rfl

/-- Evaluation of `PasFunc.val` in `pasStructure A c`. -/
@[simp] theorem pasStructure_funMap_val (x : Fin 1 → K) :
    (pasStructure A c).funMap PasFunc.val x = A.valuation (x 0) := rfl

/-- Evaluation of `PasFunc.ac` in `pasStructure A c`. -/
@[simp] theorem pasStructure_funMap_ac (x : Fin 1 → K) :
    (pasStructure A c).funMap PasFunc.ac x = c.ac (x 0) := rfl

/-- Evaluation of `PasRel.vgLe` in `pasStructure A c`. -/
@[simp] theorem pasStructure_relMap_vgLe (x : Fin 2 → A.ValueGroup) :
    x ∈ (pasStructure A c).relMap PasRel.vgLe ↔ x 0 ≤ x 1 := Iff.rfl

end PasStructureAPI

/-- `n`-th power term in the residue-field sort `.rf` of `pasLanguage`. -/
@[expose] def pasRfPow {α : PasSort → Type*}
    (t : pasLanguage.MSTerm α .rf) : ℕ → pasLanguage.MSTerm α .rf
  | 0 => .func .rfOne (fun i ↦ Fin.elim0 i)
  | n + 1 => .func .rfMul ![pasRfPow t n, t]

/-- `n`-th power term in the value-group sort `.vg` of `pasLanguage`. -/
@[expose] def pasVgPow {α : PasSort → Type*}
    (t : pasLanguage.MSTerm α .vg) : ℕ → pasLanguage.MSTerm α .vg
  | 0 => .func .vgOne (fun i ↦ Fin.elim0 i)
  | n + 1 => .func .vgMul ![pasVgPow t n, t]

/-- Realization of `pasRfPow t n` in `pasStructure A c`. -/
@[simp] theorem realize_pasRfPow {K : Type u} [Field K] (A : ValuationSubring K)
    (c : AngularComponent K A) {α : PasSort → Type*} (v : ∀ s, α s → pasCarrier A s)
    (t : pasLanguage.MSTerm α .rf) (n : ℕ) :
    @FirstOrder.MSLanguage.MSTerm.realize _ pasLanguage (pasCarrier A) (pasStructure A c) _ v
        _ (pasRfPow t n) =
      (@FirstOrder.MSLanguage.MSTerm.realize _ pasLanguage (pasCarrier A) (pasStructure A c) _ v
        _ t) ^ n := by
  let _ := pasStructure A c
  induction n with
  | zero => simp [pasRfPow]
  | succ n ih => simp [pasRfPow, ih, pow_succ]

/-- Realization of `pasVgPow t n` in `pasStructure A c`. -/
@[simp] theorem realize_pasVgPow {K : Type u} [Field K] (A : ValuationSubring K)
    (c : AngularComponent K A) {α : PasSort → Type*} (v : ∀ s, α s → pasCarrier A s)
    (t : pasLanguage.MSTerm α .vg) (n : ℕ) :
    @FirstOrder.MSLanguage.MSTerm.realize _ pasLanguage (pasCarrier A) (pasStructure A c) _ v
        _ (pasVgPow t n) =
      (@FirstOrder.MSLanguage.MSTerm.realize _ pasLanguage (pasCarrier A) (pasStructure A c) _ v
        _ t) ^ n := by
  let _ := pasStructure A c
  induction n with
  | zero => simp [pasVgPow]
  | succ n ih => simp [pasVgPow, ih, pow_succ]

/-- Sorted free-variable family with one free valued-field variable. -/
abbrev pasOneVfVar : PasSort → Type
  | .vf => Fin 1
  | .vg => Empty
  | .rf => Empty

/-- First-order `pasLanguage` formula `(∃ y : rf, y^n = ac x₀) ∧ (∃ γ : vg, γ^n = val x₀)`. -/
@[expose] def pasAcPowerFormula (n : ℕ) : pasLanguage.MSFormula pasOneVfVar :=
  let φRf : pasLanguage.MSBoundedFormula pasOneVfVar [] :=
    (FirstOrder.MSLanguage.MSBoundedFormula.equal
      (pasRfPow (.var (Sum.inr FirstOrder.MSLanguage.BVar.zero)) n)
      (.func .ac ![.var (Sum.inl (0 : Fin 1))])).ex .rf
  let φVg : pasLanguage.MSBoundedFormula pasOneVfVar [] :=
    (FirstOrder.MSLanguage.MSBoundedFormula.equal
      (pasVgPow (.var (Sum.inr FirstOrder.MSLanguage.BVar.zero)) n)
      (.func .val ![.var (Sum.inl (0 : Fin 1))])).ex .vg
  φRf ⊓ φVg

/-- Realization of `pasAcPowerFormula n` in `pasStructure A c`. -/
theorem realize_pasAcPowerFormula {K : Type u} [Field K] (A : ValuationSubring K)
    (c : AngularComponent K A) (n : ℕ) (x : K) :
    @FirstOrder.MSLanguage.MSFormula.Realize _ pasLanguage (pasCarrier A) (pasStructure A c) _
        (pasAcPowerFormula n)
        (fun s ↦ match s with | .vf => fun _ ↦ x | .vg => Empty.elim | .rf => Empty.elim) ↔
      macintyreNthPower n (c.ac x) ∧ ∃ γ : A.ValueGroup, γ ^ n = A.valuation x := by
  let _ := pasStructure A c
  simp [pasAcPowerFormula, FirstOrder.MSLanguage.MSFormula.realize_iff,
    FirstOrder.MSLanguage.MSBoundedFormula.realize_inf,
    FirstOrder.MSLanguage.MSBoundedFormula.realize_ex,
    FirstOrder.MSLanguage.MSBoundedFormula.realize_equal,
    FirstOrder.MSLanguage.BVar.cons_zero, macintyreNthPower_iff]

section RVSequence

variable {K : Type u} [Field K] (A : ValuationSubring K)

/-- The leading-term group `RV(K, A) = Kˣ ⧸ A.principalUnitGroup`. -/
abbrev RVGroup : Type u :=
  Kˣ ⧸ A.principalUnitGroup

/-- Valuation map restricted to `Kˣ →* (A.ValueGroup)ˣ`. -/
noncomputable def valUnitsHom : Kˣ →* (A.ValueGroup)ˣ where
  toFun x := Units.mk0 (A.valuation (x : K)) (by simp)
  map_one' := Units.ext (by simp)
  map_mul' _ _ := Units.ext (by simp)

/-- Underlying value-group element of `valUnitsHom A x`. -/
@[simp] theorem coe_valUnitsHom_apply (x : Kˣ) :
    ((valUnitsHom A x : (A.ValueGroup)ˣ) : A.ValueGroup) = A.valuation (x : K) := by rfl

/-- Canonical inclusion `(IsLocalRing.ResidueField A)ˣ →* RVGroup A`. -/
noncomputable def rvUnitIncl : (IsLocalRing.ResidueField A)ˣ →* RVGroup A :=
  (QuotientGroup.lift (A.principalUnitGroup.comap A.unitGroup.subtype)
    ((QuotientGroup.mk' A.principalUnitGroup).comp A.unitGroup.subtype) fun _ h ↦
      (QuotientGroup.eq_one_iff _).mpr h).comp
    A.unitsModPrincipalUnitsEquivResidueFieldUnits.symm.toMonoidHom

private lemma rvUnitIncl_unitGroup (u : A.unitGroup) :
    rvUnitIncl A (A.unitGroupToResidueFieldUnits u) = QuotientGroup.mk (u : Kˣ) := by
  have hq := A.unitsModPrincipalUnitsEquivResidueFieldUnits.symm_apply_eq.mpr
    (A.unitsModPrincipalUnitsEquivResidueFieldUnits_comp_quotientGroup_mk_apply u).symm
  rw [rvUnitIncl, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hq]
  rfl

/-- Canonical valuation homomorphism `RVGroup A →* (A.ValueGroup)ˣ`. -/
noncomputable def rvValHom : RVGroup A →* (A.ValueGroup)ˣ :=
  QuotientGroup.lift A.principalUnitGroup (valUnitsHom A) fun _ hu ↦ Units.ext <| by
    simpa [add_sub_cancel] using
      A.valuation.map_one_add_of_lt ((A.mem_principalUnitGroup_iff _).mp hu)

/-- Evaluation of `rvValHom A` on coset representatives. -/
@[simp] theorem rvValHom_mk (x : Kˣ) :
    rvValHom A (QuotientGroup.mk x) = valUnitsHom A x := by rfl

/-- `rvUnitIncl A` is injective. -/
theorem injective_rvUnitIncl : Function.Injective (rvUnitIncl A) :=
  (injective_iff_map_eq_one _).mpr fun r hr ↦ by
    obtain ⟨u, rfl⟩ := A.surjective_unitGroupToResidueFieldUnits r
    rw [rvUnitIncl_unitGroup, QuotientGroup.eq_one_iff] at hr
    rwa [← MonoidHom.mem_ker, A.ker_unitGroupToResidueFieldUnits]

/-- `rvValHom A` is surjective. -/
theorem surjective_rvValHom : Function.Surjective (rvValHom A) := fun γ ↦
  let ⟨x, hx⟩ := A.valuation_surjective (γ : A.ValueGroup)
  ⟨QuotientGroup.mk (Units.mk0 x (by rintro rfl; simp at hx; exact γ.ne_zero hx.symm)),
    Units.ext hx⟩

/-- Exactness of `1 → kˣ → RV(K, A) → Γˣ → 1`: `range (rvUnitIncl A) = ker (rvValHom A)`. -/
theorem range_rvUnitIncl_eq_ker_rvValHom :
    (rvUnitIncl A).range = (rvValHom A).ker := by
  ext q
  refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ ?_, fun hq ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := A.surjective_unitGroupToResidueFieldUnits r
    rw [rvUnitIncl_unitGroup, MonoidHom.mem_ker, rvValHom_mk]
    exact Units.ext ((A.valuation_eq_one_iff _).mp (A.unitGroupMulEquiv u).isUnit)
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hv : A.valuation (x : K) = 1 := congrArg Units.val hq
    let u := A.unitGroupMulEquiv.symm ⟨⟨(x : K), (A.valuation_le_one_iff _).mp hv.le⟩,
      ⟨(x : K)⁻¹, (A.valuation_le_one_iff _).mp (by rw [map_inv₀, hv, inv_one])⟩,
      Subtype.ext (mul_inv_cancel₀ x.ne_zero), Subtype.ext (inv_mul_cancel₀ x.ne_zero)⟩
    exact ⟨A.unitGroupToResidueFieldUnits u,
      by rw [rvUnitIncl_unitGroup, show (u : Kˣ) = x from Units.ext rfl]⟩

/-- Composite `rvValHom A (rvUnitIncl A r) = 1`. -/
@[simp] theorem rvValHom_comp_rvUnitIncl (r : (IsLocalRing.ResidueField A)ˣ) :
    rvValHom A (rvUnitIncl A r) = 1 :=
  MonoidHom.mem_ker.mp ((range_rvUnitIncl_eq_ker_rvValHom A).le ⟨r, rfl⟩)

/-- Descent of an angular component `c` to a group homomorphism `RVGroup A →* kˣ`. -/
noncomputable def rvAcHom (c : AngularComponent K A) :
    RVGroup A →* (IsLocalRing.ResidueField A)ˣ :=
  QuotientGroup.lift A.principalUnitGroup c.unitsHom fun u hu ↦ by
    let u' : A.unitGroup := ⟨u, A.principal_units_le_units hu⟩
    have h1 : c.unitsHom (u' : Kˣ) = A.unitGroupToResidueFieldUnits u' :=
      Units.ext (c.map_unit' _ (A.unitGroupMulEquiv u').isUnit)
    rw [MonoidHom.mem_ker, show c.unitsHom u = c.unitsHom (u' : Kˣ) from rfl, h1,
      ← MonoidHom.mem_ker, A.ker_unitGroupToResidueFieldUnits]
    exact hu

/-- Evaluation of `rvAcHom A c` on coset representatives. -/
@[simp] theorem rvAcHom_mk (c : AngularComponent K A) (x : Kˣ) :
    rvAcHom A c (QuotientGroup.mk x) = c.unitsHom x := by rfl

/-- `rvAcHom A c` splits `rvUnitIncl A`: `(rvAcHom A c) (rvUnitIncl A r) = r`. -/
@[simp] theorem rvAcHom_comp_rvUnitIncl (c : AngularComponent K A)
    (r : (IsLocalRing.ResidueField A)ˣ) :
    rvAcHom A c (rvUnitIncl A r) = r := by
  obtain ⟨u, rfl⟩ := A.surjective_unitGroupToResidueFieldUnits r
  rw [rvUnitIncl_unitGroup, rvAcHom_mk]
  exact Units.ext (c.map_unit' _ (A.unitGroupMulEquiv u).isUnit)

/-- Explicit `ac`-induced splitting `RVGroup A ≃* kˣ × Γˣ`. -/
noncomputable def rvEquivProd (c : AngularComponent K A) :
    RVGroup A ≃* (IsLocalRing.ResidueField A)ˣ × (A.ValueGroup)ˣ :=
  let φ := (rvAcHom A c).prod (rvValHom A)
  MulEquiv.ofBijective φ ⟨(injective_iff_map_eq_one φ).mpr fun _ hq ↦ by
      obtain ⟨r, rfl⟩ := (range_rvUnitIncl_eq_ker_rvValHom A).ge (Prod.ext_iff.mp hq).2
      rw [show r = 1 by simpa [φ] using (Prod.ext_iff.mp hq).1, map_one],
    fun ⟨r, γ⟩ ↦ let ⟨q₀, hq₀⟩ := surjective_rvValHom A γ
      let w := rvUnitIncl A (r * (rvAcHom A c q₀)⁻¹)
      ⟨w * q₀, Prod.ext (by
          dsimp [φ]; rw [map_mul, rvAcHom_comp_rvUnitIncl, inv_mul_cancel_right])
        (by dsimp [φ]; rw [map_mul, rvValHom_comp_rvUnitIncl, hq₀, one_mul])⟩⟩

/-- First projection of `rvEquivProd A c q`. -/
@[simp] theorem rvEquivProd_fst (c : AngularComponent K A) (q : RVGroup A) :
    (rvEquivProd A c q).1 = rvAcHom A c q := by rfl

/-- Second projection of `rvEquivProd A c q`. -/
@[simp] theorem rvEquivProd_snd (c : AngularComponent K A) (q : RVGroup A) :
    (rvEquivProd A c q).2 = rvValHom A q := by rfl

/-- Action of `rvEquivProd A c` on `(rvUnitIncl A r)`. -/
@[simp] theorem rvEquivProd_rvUnitIncl (c : AngularComponent K A)
    (r : (IsLocalRing.ResidueField A)ˣ) :
    rvEquivProd A c (rvUnitIncl A r) = (r, 1) :=
  Prod.ext (rvAcHom_comp_rvUnitIncl A c r) (rvValHom_comp_rvUnitIncl A r)

/-- Inverse property `(rvEquivProd A c).symm` preserves `rvAcHom`. -/
@[simp] theorem rvAcHom_symm_rvEquivProd (c : AngularComponent K A)
    (p : (IsLocalRing.ResidueField A)ˣ × (A.ValueGroup)ˣ) :
    rvAcHom A c ((rvEquivProd A c).symm p) = p.1 := by
  simpa only [rvEquivProd_fst] using congrArg Prod.fst ((rvEquivProd A c).apply_symm_apply p)

/-- Inverse property `(rvEquivProd A c).symm` preserves `rvValHom`. -/
@[simp] theorem rvValHom_symm_rvEquivProd (c : AngularComponent K A)
    (p : (IsLocalRing.ResidueField A)ˣ × (A.ValueGroup)ˣ) :
    rvValHom A ((rvEquivProd A c).symm p) = p.2 := by
  simpa only [rvEquivProd_snd] using congrArg Prod.snd ((rvEquivProd A c).apply_symm_apply p)

end RVSequence

section EquicharZero

variable {K : Type u} [Field K] (A : ValuationSubring K)
  [HenselianLocalRing A] [CharZero (IsLocalRing.ResidueField A)]

/-- In equicharacteristic zero with `[HenselianLocalRing A]`, every `u ∈ 1 + 𝔪` has a unique
`n`-th root `v ∈ 1 + 𝔪` for every `n ≥ 1`. -/
theorem existsUnique_pow_eq_of_mem_principalUnitGroup {n : ℕ} (hn : 1 ≤ n)
    {u : Kˣ} (hu : u ∈ A.principalUnitGroup) :
    ∃! v : Kˣ, v ∈ A.principalUnitGroup ∧ v ^ n = u := by
  -- Step 1: Verify the Hensel–Rychlík inequality for `f(X) = X^n - u` at `1`.
  have memA {z : Kˣ} (hz : z ∈ A.principalUnitGroup) : (z : K) ∈ A :=
    (A.valuation_le_one_iff _).mp (by simpa [add_sub_cancel] using
      (A.valuation.map_one_add_of_lt ((A.mem_principalUnitGroup_iff _).mp hz)).le)
  let u₀ : A := ⟨(u : K), memA hu⟩
  let f : A[X] := X ^ n - C u₀
  have hfder : f.derivative.eval 1 = (n : A) := by simp [f, derivative_X_pow]
  have hval_der : A.valuation ((f.derivative.eval 1 : A) : K) = 1 := by
    rw [hfder]
    exact (A.valuation_eq_one_iff (n : A)).mp (IsLocalRing.notMem_maximalIdeal.mp fun h ↦
      Nat.cast_ne_zero.mpr (by omega) ((map_natCast (IsLocalRing.residue A) n).symm.trans
        ((IsLocalRing.residue_eq_zero_iff _).mpr h)))
  have hlt : A.valuation (f.eval 1 : A) < A.valuation (f.derivative.eval 1 : A) ^ 2 := by
    rw [hval_der, one_pow]
    change A.valuation ((f.eval 1 : A) : K) < 1
    rw [show ((f.eval 1 : A) : K) = 1 - (u : K) by simp [f, u₀], A.valuation.map_sub_swap]
    exact (A.mem_principalUnitGroup_iff _).mp hu
  -- Step 2: Lift the approximate root `1` uniquely into `1 + 𝔪`.
  obtain ⟨a, ⟨ha_root, ha_ball⟩, ha_uniq⟩ :=
    ValuationSubring.existsUnique_isRoot_valuation_sub_lt A f 1 hlt
  have ha_lt : A.valuation ((a : K) - 1) < 1 := hval_der ▸ ha_ball
  refine ⟨Units.mk0 (a : K) fun h0 ↦ lt_irrefl (1 : A.ValueGroup) (by simp [h0] at ha_lt),
    ⟨(A.mem_principalUnitGroup_iff _).mpr ha_lt, Units.ext (by
      simpa [f, u₀, sub_eq_zero] using congrArg Subtype.val ha_root)⟩,
    fun v' ⟨hm, hp⟩ ↦ Units.ext (congrArg Subtype.val (ha_uniq ⟨(v' : K), memA hm⟩
      ⟨Subtype.ext (by simpa [f, u₀, sub_eq_zero] using congrArg Units.val hp),
        hval_der ▸ (A.mem_principalUnitGroup_iff _).mp hm⟩))⟩

/-- **Pas's equicharacteristic-zero angular-component and `RV` splitting theorem:**
exact `RV` sequence & splitting `RV ≃* kˣ × Γˣ`, unique `n`-th roots in `1 + 𝔪`, and
coset/`(ac, v)`/Pas-formula characterization of `P_n`. -/
theorem pasAngularComponent_equicharZero_residueRV (c : AngularComponent K A)
    {n : ℕ} (hn : 1 ≤ n) :
    (Function.Injective (rvUnitIncl A) ∧ Function.Surjective (rvValHom A) ∧
      (rvUnitIncl A).range = (rvValHom A).ker ∧
      (∀ r : (IsLocalRing.ResidueField A)ˣ, rvEquivProd A c (rvUnitIncl A r) = (r, 1)) ∧
      (∀ q : RVGroup A, (rvEquivProd A c q).2 = rvValHom A q)) ∧
    (∀ u ∈ A.principalUnitGroup, ∃! v ∈ A.principalUnitGroup, v ^ n = u) ∧
    (∀ x y : Kˣ, (QuotientGroup.mk x : RVGroup A) = QuotientGroup.mk y →
      (macintyreNthPower n (x : K) ↔ macintyreNthPower n (y : K))) ∧
    (∀ x : Kˣ, macintyreNthPower n (x : K) ↔
      macintyreNthPower n (c.ac (x : K)) ∧ ∃ γ : A.ValueGroup, γ ^ n = A.valuation (x : K)) := by
  -- Step 1: Invariance of `macintyreNthPower n` on `RV(K, A)` cosets via `1 + 𝔪` divisibility.
  have hf {a b : Kˣ} (hab : (QuotientGroup.mk a : RVGroup A) = QuotientGroup.mk b)
      (ha : macintyreNthPower n (a : K)) : macintyreNthPower n (b : K) := by
    obtain ⟨z, hz⟩ := ha
    obtain ⟨v, ⟨_, hv⟩, -⟩ :=
      existsUnique_pow_eq_of_mem_principalUnitGroup A hn (QuotientGroup.eq.mp hab)
    exact ⟨z * (v : K), by rw [mul_pow, hz, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      show a * v ^ n = b by rw [hv]; group]⟩
  have hinv (x y : Kˣ) (h : (QuotientGroup.mk x : RVGroup A) = QuotientGroup.mk y) :
      macintyreNthPower n (x : K) ↔ macintyreNthPower n (y : K) := ⟨hf h, hf h.symm⟩
  refine ⟨⟨injective_rvUnitIncl A, surjective_rvValHom A, range_rvUnitIncl_eq_ker_rvValHom A,
      fun r ↦ rvEquivProd_rvUnitIncl A c r, fun _ ↦ rfl⟩,
    fun _ hu ↦ existsUnique_pow_eq_of_mem_principalUnitGroup A hn hu, hinv,
    fun x ↦ ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨⟨r, hr⟩, ⟨γ, hγ⟩⟩ ↦ ?_⟩⟩
  · -- Step 2: Forward direction projects `z^n = x` through `c.ac` and `A.valuation`.
    let z₀ := Units.mk0 z (by rintro rfl; rw [zero_pow (by omega)] at hz; exact x.ne_zero hz.symm)
    have hz₀n : z₀ ^ n = x := Units.ext (by simpa [z₀] using hz)
    exact ⟨⟨c.ac z₀, by rw [← c.coe_unitsHom_apply, ← Units.val_pow_eq_pow_val, ← map_pow,
      hz₀n, c.coe_unitsHom_apply]⟩, A.valuation z₀, by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, hz₀n]⟩
  · -- Step 3: Reverse direction lifts `(r₀, γ₀)` via `(rvEquivProd A c).symm` and coset invariance.
    let r₀ := Units.mk0 r (by
      rintro rfl; rw [zero_pow (by omega)] at hr; exact (c.unitsHom x).ne_zero hr.symm)
    let γ₀ := Units.mk0 γ (by
      rintro rfl; rw [zero_pow (by omega)] at hγ
      exact (_root_.map_ne_zero _).mpr x.ne_zero hγ.symm)
    obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective ((rvEquivProd A c).symm (r₀, γ₀))
    have h1 : (((rvEquivProd A c (QuotientGroup.mk (z ^ n))).1 : (IsLocalRing.ResidueField A)ˣ) :
        IsLocalRing.ResidueField A) =
        (((rvEquivProd A c (QuotientGroup.mk x)).1 : (IsLocalRing.ResidueField A)ˣ) :
        IsLocalRing.ResidueField A) := by
      rw [QuotientGroup.mk_pow, map_pow, hz, (rvEquivProd A c).apply_symm_apply]
      simpa [r₀] using hr
    have h2 : (((rvEquivProd A c (QuotientGroup.mk (z ^ n))).2 : (A.ValueGroup)ˣ) :
        A.ValueGroup) =
        (((rvEquivProd A c (QuotientGroup.mk x)).2 : (A.ValueGroup)ˣ) : A.ValueGroup) := by
      rw [QuotientGroup.mk_pow, map_pow, hz, (rvEquivProd A c).apply_symm_apply]
      simpa [γ₀] using hγ
    have heq : rvEquivProd A c (QuotientGroup.mk (z ^ n)) =
        rvEquivProd A c (QuotientGroup.mk x) :=
      Prod.ext (Units.ext h1) (Units.ext h2)
    exact (hinv (z ^ n) x ((rvEquivProd A c).injective heq)).mp ⟨(z : K), by simp⟩

/-- First-order Pas formula translation of `macintyreNthPower` in equicharacteristic zero. -/
theorem macintyreNthPower_iff_realize_pasAcPowerFormula (c : AngularComponent K A)
    {n : ℕ} (hn : 1 ≤ n) (x : Kˣ) :
    macintyreNthPower n (x : K) ↔
      @FirstOrder.MSLanguage.MSFormula.Realize _ pasLanguage (pasCarrier A) (pasStructure A c) _
        (pasAcPowerFormula n)
        (fun s ↦ match s with
          | .vf => fun _ ↦ (x : K)
          | .vg => Empty.elim
          | .rf => Empty.elim) := by
  rw [realize_pasAcPowerFormula]
  exact (pasAngularComponent_equicharZero_residueRV A c hn).2.2.2 x

end EquicharZero

section LaurentSeriesAngularComponent

private def laurentNonnegEquiv (F : Type*) [Field F] :
    HahnSeries.nonnegSubring ℤ F ≃+* (Valued.v (R := LaurentSeries F)).valuationSubring :=
  have hsub (x : LaurentSeries F) : x ∈ HahnSeries.nonnegSubring ℤ F ↔
      x ∈ (Valued.v (R := LaurentSeries F)).valuationSubring := by
    rw [HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero, Valuation.mem_valuationSubring_iff,
      LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero F one_ne_zero]
    simp
  { toFun := fun x ↦ ⟨x.1, (hsub x.1).mp x.2⟩
    invFun := fun x ↦ ⟨x.1, (hsub x.1).mpr x.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl }

/-- Canonical angular component on `LaurentSeries F` via `f.leadingCoeff`. -/
noncomputable def laurentAngularComponent (F : Type*) [Field F] :
    AngularComponent (LaurentSeries F) (Valued.v (R := LaurentSeries F)).valuationSubring where
  ac f := IsLocalRing.residue _ (laurentNonnegEquiv F (HahnSeries.nonnegC ℤ F f.leadingCoeff))
  map_zero' := by rw [HahnSeries.leadingCoeff_zero, map_zero, map_zero, map_zero]
  map_mul' f g := by rw [HahnSeries.leadingCoeff_mul, map_mul, map_mul, map_mul]
  map_unit' u hu := by
    let e := laurentNonnegEquiv F
    let c₀ := HahnSeries.nonnegC ℤ F (u : LaurentSeries F).leadingCoeff
    have hlc : (u : LaurentSeries F).leadingCoeff =
        ((e.symm u : HahnSeries.nonnegSubring ℤ F) : LaurentSeries F).coeff 0 :=
      HahnSeries.leadingCoeff_eq_coeff_zero_of_orderTop_eq_zero
        (HahnSeries.isUnit_nonnegSubring_iff_orderTop_eq_zero.mp
          (e.symm.toRingHom.isUnit_map hu)).1
    have hmap := congrArg (IsLocalRing.ResidueField.mapEquiv e) <|
      (HahnSeries.residueFieldNonnegSubringEquivField ℤ F).injective (by simp [c₀, hlc] :
        HahnSeries.residueFieldNonnegSubringEquivField ℤ F (IsLocalRing.residue _ c₀) =
          HahnSeries.residueFieldNonnegSubringEquivField ℤ F (IsLocalRing.residue _ (e.symm u)))
    simpa [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue,
      RingEquiv.coe_toRingHom, e.apply_symm_apply] using hmap

/-- Over `LaurentSeries F` with `[CharZero F]`, `x ∈ (LaurentSeries F)ˣ` is an `n`-th power iff
`pasAcPowerFormula n` holds in the canonical Pas structure induced by `laurentAngularComponent F`,
and equivalently iff its angular component and valuation are `n`-th powers. -/
theorem macintyreNthPower_laurentSeries_iff (F : Type*) [Field F] [CharZero F] {n : ℕ}
    (hn : 1 ≤ n) (x : (LaurentSeries F)ˣ) :
    (macintyreNthPower n (x : LaurentSeries F) ↔
      @FirstOrder.MSLanguage.MSFormula.Realize _ pasLanguage
        (pasCarrier (Valued.v (R := LaurentSeries F)).valuationSubring)
        (pasStructure (Valued.v (R := LaurentSeries F)).valuationSubring
          (laurentAngularComponent F))
        _ (pasAcPowerFormula n)
        (fun s ↦ match s with
          | .vf => fun _ ↦ (x : LaurentSeries F)
          | .vg => Empty.elim
          | .rf => Empty.elim)) ∧
    (macintyreNthPower n (x : LaurentSeries F) ↔
      macintyreNthPower n ((laurentAngularComponent F).ac (x : LaurentSeries F)) ∧
        ∃ γ : (Valued.v (R := LaurentSeries F)).valuationSubring.ValueGroup,
          γ ^ n = (Valued.v (R := LaurentSeries F)).valuationSubring.valuation
            (x : LaurentSeries F)) := by
  let A := (Valued.v (R := LaurentSeries F)).valuationSubring
  let _ : HenselianLocalRing A := LaurentSeries.henselianLocalRing_valuationSubring F
  let κ : F ≃+* IsLocalRing.ResidueField A :=
    (HahnSeries.residueFieldNonnegSubringEquivField ℤ F).symm.trans
      (IsLocalRing.ResidueField.mapEquiv (laurentNonnegEquiv F))
  have : CharZero (IsLocalRing.ResidueField A) := RingHom.charZero κ.symm.toRingHom
  exact ⟨macintyreNthPower_iff_realize_pasAcPowerFormula A (laurentAngularComponent F) hn x,
    (pasAngularComponent_equicharZero_residueRV A (laurentAngularComponent F) hn).2.2.2 x⟩

private theorem laurentSeries_equicharZero_witness (F : Type*) [Field F] [CharZero F] {n : ℕ}
    (hn : 1 ≤ n) :
    let A := (Valued.v (R := LaurentSeries F)).valuationSubring
    let c := laurentAngularComponent F
    (∀ x : (LaurentSeries F)ˣ, macintyreNthPower n (x : LaurentSeries F) ↔
      @FirstOrder.MSLanguage.MSFormula.Realize _ pasLanguage (pasCarrier A)
        (pasStructure A c) _ (pasAcPowerFormula n)
        (fun s ↦ match s with
          | .vf => fun _ ↦ (x : LaurentSeries F)
          | .vg => Empty.elim
          | .rf => Empty.elim)) ∧
    (∀ x : (LaurentSeries F)ˣ, macintyreNthPower n (x : LaurentSeries F) ↔
      macintyreNthPower n (c.ac (x : LaurentSeries F)) ∧
        ∃ γ : A.ValueGroup, γ ^ n = A.valuation (x : LaurentSeries F)) :=
  ⟨fun x ↦ (macintyreNthPower_laurentSeries_iff F hn x).1,
    fun x ↦ (macintyreNthPower_laurentSeries_iff F hn x).2⟩

private theorem laurentSeries_pasStructure_witness :
    let A := (Valued.v (R := LaurentSeries ℚ)).valuationSubring
    let c := laurentAngularComponent ℚ
    let t : (LaurentSeries ℚ)ˣ :=
      Units.mk0 (HahnSeries.single (1 : ℤ) (1 : ℚ)) (by simp)
    (¬ @FirstOrder.MSLanguage.MSFormula.Realize _ pasLanguage (pasCarrier A)
        (pasStructure A c) _ (pasAcPowerFormula 2)
        (fun s ↦ match s with
          | .vf => fun _ ↦ (t : LaurentSeries ℚ)
          | .vg => Empty.elim
          | .rf => Empty.elim)) ∧
    (@FirstOrder.MSLanguage.MSFormula.Realize _ pasLanguage (pasCarrier A)
        (pasStructure A c) _ (pasAcPowerFormula 2)
        (fun s ↦ match s with
          | .vf => fun _ ↦ ((t ^ 2 : (LaurentSeries ℚ)ˣ) : LaurentSeries ℚ)
          | .vg => Empty.elim
          | .rf => Empty.elim)) := by
  intro A c t
  have hsq2 : macintyreNthPower 2 ((t ^ 2 : (LaurentSeries ℚ)ˣ) : LaurentSeries ℚ) :=
    ⟨(t : LaurentSeries ℚ), by simp⟩
  have hnsq : ¬ macintyreNthPower 2 (t : LaurentSeries ℚ) := by
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      have hc := congrArg (fun f : LaurentSeries ℚ ↦ f.coeff (1 : ℤ)) hy
      simp [t] at hc
    have hord : (y ^ 2).order = (HahnSeries.single (1 : ℤ) (1 : ℚ)).order :=
      congrArg HahnSeries.order hy
    rw [sq, HahnSeries.order_mul hy0 hy0, HahnSeries.order_single one_ne_zero] at hord
    omega
  refine ⟨fun hr ↦ hnsq ((macintyreNthPower_laurentSeries_iff ℚ (n := 2) (by decide) t).1.mpr hr),
    (macintyreNthPower_laurentSeries_iff ℚ (n := 2) (by decide) (t ^ 2)).1.mp hsq2⟩

end LaurentSeriesAngularComponent

end PaperLib.ModelTheory.ValuedField
