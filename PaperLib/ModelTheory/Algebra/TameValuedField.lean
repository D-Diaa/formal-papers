/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.ModelTheory.Algebra.ValuedFieldDefinability
public import PaperLib.ModelTheory.Saturation.Defs
public import PaperLib.RingTheory.Valuation.TameField

import PaperLib.ModelTheory.Algebra.DefectlessInvariance
import PaperLib.ModelTheory.Algebra.SaturatedValuedExtension
import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.TameAKESat
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Model Theory of Tame Valued Fields: Invariance, Relative Embedding, AKE, and Coarsenings

This module proves elementary invariance of tameness
(`PaperLib.FirstOrder.ValuedField.ValElemEquiv.isTame` and `isTame_iff`) unconditionally under
standard Lean axioms (via `PaperLib.ModelTheory.Algebra.DefectlessInvariance`), together with
unconditional base cases and hypothesis-sharpness counterexamples, records a single foundational
published pillar — Kuhlmann's Relative Embedding Lemma for tame valued fields — and deduces from it
both Kuhlmann's equal-characteristic Ax–Kochen/Ershov theorem for divisible tame valued fields and
the Ketelsen–Ramello–Szewczyk non-definability theorem for proper nontrivial coarsenings:

1. **Elementary invariance of tameness** (`PaperLib.FirstOrder.ValuedField.ValElemEquiv.isTame`,
   proved unconditionally under standard Lean axioms):
   F.-V. Kuhlmann (2016), *J. Reine Angew. Math.* **719**, 1–43, DOI `10.1515/crelle-2014-0029`,
   Lemma 4.4.
2. **Relative embedding lemma for tame valued fields**
   (`PaperLib.FirstOrder.ValuedField.exists_valEmbedding_of_isTame_saturated`, published
   `megatheorem`):
   F.-V. Kuhlmann (2016), *J. Reine Angew. Math.* **719**, 1–43, DOI `10.1515/crelle-2014-0029`,
   Lemma 6.1 and Theorem 7.1.
3. **Equal-characteristic Ax–Kochen/Ershov theorem for tame valued fields with divisible value
   group** (`PaperLib.FirstOrder.ValuedField.valElemEquiv_of_isTame_divisible_equalChar`, proved
   from (2) via back-and-forth):
   F.-V. Kuhlmann (2016), *J. Reine Angew. Math.* **719**, 1–43, DOI `10.1515/crelle-2014-0029`,
   Theorem 1.4 & Theorem 7.1.
4. **Non-definability of proper nontrivial coarsenings of tame valuations with divisible value
   group** (`PaperLib.ValuationSubring.not_isValDefinable_coarsening_of_isTame_divisible`, proved
   from (2) via saturated cut realization and back-and-forth):
   M. Ketelsen, S. Ramello, and P. Szewczyk (2024), *J. Symbolic Logic*, DOI
   `10.1017/jsl.2024.55`, Lemma 3.4.

## Main definitions

None (this module proves unconditional base cases, sharpness counterexamples, elementary invariance
of tameness, records Kuhlmann's relative embedding lemma, and deduces equal-characteristic tame AKE
and coarsening non-definability as corollaries).

## Main results

- **Unconditional results, base cases & sharpness under standard Lean axioms**:
  - `PaperLib.ValuationSubring.isValDefinable_self`: `A` is always
    $\mathcal{L}_{\mathrm{val}}$-definable in `(K, A)` (sharpness of `A < W`).
  - `PaperLib.ValuationSubring.isValDefinable_top`: `⊤` is always
    $\mathcal{L}_{\mathrm{val}}$-definable in `(K, A)` (sharpness of `W ≠ ⊤`).
  - `PaperLib.ValuationSubring.isDivisibleValueGroup_top`: `(⊤ : ValuationSubring K)` has a
    divisible value group for every field `K`.
  - `PaperLib.FirstOrder.ValuedField.not_valElemEquiv_top_hahnSeries_rat`: sharpness of `A ≠ ⊤`
    and `B ≠ ⊤` in AKE.
  - `PaperLib.FirstOrder.ValuedField.not_valElemEquiv_hahnSeries_int_rat`: sharpness of
    `IsDivisibleValueGroup` in AKE.
  - `PaperLib.FirstOrder.ValuedField.ValElemEquiv.isTame` and
    `PaperLib.FirstOrder.ValuedField.ValElemEquiv.isTame_iff`:
    elementary invariance of tameness under `ValElemEquiv`.
  - `PaperLib.FirstOrder.ValuedField.exists_valEmbedding_top_top`: unconditional trivial-valuation
    base case of Kuhlmann's relative embedding lemma under standard Lean axioms.
  - `PaperLib.FirstOrder.ValuedField.exists_valEmbedding_sharpness_orderEmb`: sharpness of the
    order-embedding hypothesis on `ρ` in Kuhlmann's relative embedding lemma.
- **Published literature pillar (`megatheorem`)**:
  - `PaperLib.FirstOrder.ValuedField.exists_valEmbedding_of_isTame_saturated`
- **Corollaries (`@[megatheorem_corollary]`)**:
  - `PaperLib.FirstOrder.ValuedField.valElemEquiv_of_isTame_divisible_equalChar`
  - `PaperLib.ValuationSubring.not_isValDefinable_coarsening_of_isTame_divisible`
  - `PaperLib.ValuationSubring.not_isRingDefinable_coarsening_of_isTame_divisible`

## References

- F.-V. Kuhlmann, *The algebra and model theory of tame valued fields*, J. Reine Angew. Math.
  **719** (2016), 1–43, DOI `10.1515/crelle-2014-0029`, Lemma 4.4, Lemma 6.1, Theorem 1.4, and
  Theorem 7.1.
- M. Ketelsen, S. Ramello, and P. Szewczyk, *Definable Henselian valuations in positive residue
  characteristic*, J. Symbolic Logic (2024), DOI `10.1017/jsl.2024.55`, Lemma 3.4.
-/

public section

noncomputable section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.ValuedField IsLocalRing Cardinal

/-! ### 1. Unconditional Base Cases and Sharpness Witnesses Under Standard Lean Axioms -/

namespace PaperLib.ValuationSubring

/-- **Sharpness of `A < W`**: every valuation subring `A` is $\mathcal{L}_{\mathrm{val}}$-definable
in `(K, A)` without parameters via the predicate $\mathcal{O}(x)$. -/
theorem isValDefinable_self {K : Type u} [_root_.Field K] (A : ValuationSubring K) :
    A.IsValDefinable A := by
  refine ⟨0,
    BoundedFormula.rel Language.valuedRing.valRel
      ![Term.var (Sum.inl (Sum.inl (0 : Fin 1)))],
    Fin.elim0,
    fun x ↦ ?_⟩
  let _ := valStructure A
  change x ∈ A ↔ (valStructure A).RelMap Language.valuedRing.valRel ![x]
  rw [valStructure_relMap_valRel]
  rfl

/-- **Sharpness of `W ≠ ⊤`**: the trivial coarsening `⊤` is always
$\mathcal{L}_{\mathrm{val}}$-definable in `(K, A)` via `x = x`. -/
theorem isValDefinable_top {K : Type u} [_root_.Field K] (A : ValuationSubring K) :
    A.IsValDefinable (⊤ : ValuationSubring K) := by
  refine ⟨0,
    BoundedFormula.equal (Term.var (Sum.inl (Sum.inl (0 : Fin 1))))
      (Term.var (Sum.inl (Sum.inl (0 : Fin 1)))),
    Fin.elim0,
    fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ _root_.ValuationSubring.mem_top _⟩⟩

/-- The trivial valuation subring `⊤ : ValuationSubring K` has trivial multiplicative value group
and therefore satisfies `IsDivisibleValueGroup` for every field `K`. -/
theorem isDivisibleValueGroup_top (K : Type u) [_root_.Field K] :
    (⊤ : ValuationSubring K).IsDivisibleValueGroup := by
  intro n _ g
  obtain ⟨x, hx⟩ := (⊤ : ValuationSubring K).valuation_surjective (g : _)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact Units.ne_zero g hx.symm
  let u : (⊤ : ValuationSubring K)ˣ :=
    ⟨⟨x, _root_.ValuationSubring.mem_top x⟩, ⟨x⁻¹, _root_.ValuationSubring.mem_top x⁻¹⟩,
      Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩
  have h1 : (⊤ : ValuationSubring K).valuation x = 1 :=
    (⊤ : ValuationSubring K).valuation_unit u
  have hg1 : g = 1 := Units.ext (hx.symm.trans h1)
  exact ⟨1, by rw [one_pow, hg1]⟩

end PaperLib.ValuationSubring

namespace PaperLib.FirstOrder.ValuedField

private noncomputable def residueFieldTopRingEquiv (K : Type*) [_root_.Field K] :
    ResidueField (⊤ : ValuationSubring K) ≃+* K :=
  let topEquiv : (⊤ : ValuationSubring K) ≃+* K :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, _root_.ValuationSubring.mem_top x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  (ResidueField.mapEquiv topEquiv).trans
    (RingEquiv.ofBijective (IsLocalRing.residue K)
      ⟨(IsLocalRing.residue K).injective, IsLocalRing.residue_surjective⟩).symm

private lemma residueFieldTopRingEquiv_residue {K : Type*} [_root_.Field K]
    (a : (⊤ : ValuationSubring K)) :
    residueFieldTopRingEquiv K (residue (⊤ : ValuationSubring K) a) = a.1 := by
  dsimp only [residueFieldTopRingEquiv]
  rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq]
  rfl

private lemma valuation_top_eq_one {K : Type*} [_root_.Field K] {x : K} (hx : x ≠ 0) :
    (⊤ : ValuationSubring K).valuation x = 1 := by
  let u : (⊤ : ValuationSubring K)ˣ :=
    ⟨⟨x, _root_.ValuationSubring.mem_top x⟩, ⟨x⁻¹, _root_.ValuationSubring.mem_top x⁻¹⟩,
      Subtype.ext (mul_inv_cancel₀ hx), Subtype.ext (inv_mul_cancel₀ hx)⟩
  exact (⊤ : ValuationSubring K).valuation_unit u

/-- **Sharpness of nontriviality (`A ≠ ⊤`, `B ≠ ⊤`) in equal-characteristic AKE**: `(ℚ, ⊤)` and
`(HahnSeries ℚ ℚ, (HahnSeries.valuation ℚ ℚ).valuationSubring)` are both equal-characteristic tame
valued fields with divisible value groups and residue fields isomorphic to `ℚ`, yet fail
`ValElemEquiv`. -/
theorem not_valElemEquiv_top_hahnSeries_rat :
    (⊤ : ValuationSubring ℚ).IsTame ∧
    (⊤ : ValuationSubring ℚ).IsDivisibleValueGroup ∧
    ringChar ℚ = ringChar (ResidueField (⊤ : ValuationSubring ℚ)) ∧
    Nonempty (ResidueField (⊤ : ValuationSubring ℚ) ≃+* ℚ) ∧
    (HahnSeries.valuation ℚ ℚ).valuationSubring.IsTame ∧
    (HahnSeries.valuation ℚ ℚ).valuationSubring.IsDivisibleValueGroup ∧
    ringChar (HahnSeries ℚ ℚ) =
      ringChar (ResidueField (HahnSeries.valuation ℚ ℚ).valuationSubring) ∧
    Nonempty (ResidueField (HahnSeries.valuation ℚ ℚ).valuationSubring ≃+* ℚ) ∧
    ¬ ValElemEquiv (⊤ : ValuationSubring ℚ) (HahnSeries.valuation ℚ ℚ).valuationSubring := by
  let eTop := residueFieldTopRingEquiv ℚ
  let eHahn := HahnSeries.residueFieldValuationSubringEquiv ℚ ℚ
  have _ : CharZero (HahnSeries ℚ ℚ) :=
    (RingHom.charZero_iff (HahnSeries.C : ℚ →+* HahnSeries ℚ ℚ).injective).mp inferInstance
  have _ : CharZero (ResidueField (⊤ : ValuationSubring ℚ)) :=
    (RingHom.charZero_iff eTop.toRingHom.injective).mpr inferInstance
  have _ : CharZero (ResidueField (HahnSeries.valuation ℚ ℚ).valuationSubring) :=
    (RingHom.charZero_iff eHahn.toRingHom.injective).mpr inferInstance
  have hperfTop : PerfectField (ResidueField (⊤ : ValuationSubring ℚ)) :=
    PerfectField.of_ringEquiv eTop.symm
  refine ⟨⟨inferInstance, _root_.ValuationSubring.isDefectless_top (K := ℚ), hperfTop,
      fun p hp _ ↦
        (PaperLib.ValuationSubring.isDivisibleValueGroup_top ℚ).isPDivisibleValueGroup
          hp.ne_zero⟩,
    PaperLib.ValuationSubring.isDivisibleValueGroup_top ℚ,
    ringChar.eq_zero.trans ringChar.eq_zero.symm,
    ⟨eTop⟩,
    HahnSeries.isTame_valuationSubring_rat_rat,
    HahnSeries.isDivisibleValueGroup_valuationSubring_rat_rat,
    ringChar.eq_zero.trans ringChar.eq_zero.symm,
    ⟨eHahn⟩, ?_⟩
  intro hEq
  exact HahnSeries.ne_top_valuationSubring_of_nontrivial ℚ ℚ
    (by
      by_contra hne
      exact (hEq.ne_top_iff.mpr hne) rfl)

/-- **Sharpness of `IsDivisibleValueGroup` in equal-characteristic AKE**:
`(HahnSeries ℤ ℚ, (HahnSeries.valuation ℤ ℚ).valuationSubring)` and
`(HahnSeries ℚ ℚ, (HahnSeries.valuation ℚ ℚ).valuationSubring)` are both nontrivial
equal-characteristic tame valued fields with residue fields isomorphic to `ℚ`, yet are NOT
$\mathcal{L}_{\mathrm{val}}$-elementarily equivalent because `ℤ` is not `2`-divisible. -/
theorem not_valElemEquiv_hahnSeries_int_rat :
    (HahnSeries.valuation ℤ ℚ).valuationSubring ≠ ⊤ ∧
    (HahnSeries.valuation ℤ ℚ).valuationSubring.IsTame ∧
    ringChar (HahnSeries ℤ ℚ) =
      ringChar (ResidueField (HahnSeries.valuation ℤ ℚ).valuationSubring) ∧
    Nonempty (ResidueField (HahnSeries.valuation ℤ ℚ).valuationSubring ≃+* ℚ) ∧
    (HahnSeries.valuation ℚ ℚ).valuationSubring ≠ ⊤ ∧
    (HahnSeries.valuation ℚ ℚ).valuationSubring.IsTame ∧
    ringChar (HahnSeries ℚ ℚ) =
      ringChar (ResidueField (HahnSeries.valuation ℚ ℚ).valuationSubring) ∧
    Nonempty (ResidueField (HahnSeries.valuation ℚ ℚ).valuationSubring ≃+* ℚ) ∧
    ¬ ValElemEquiv (HahnSeries.valuation ℤ ℚ).valuationSubring
        (HahnSeries.valuation ℚ ℚ).valuationSubring := by
  let eZ := HahnSeries.residueFieldValuationSubringEquiv ℤ ℚ
  let eQ := HahnSeries.residueFieldValuationSubringEquiv ℚ ℚ
  have _ : CharZero (HahnSeries ℤ ℚ) :=
    (RingHom.charZero_iff (HahnSeries.C : ℚ →+* HahnSeries ℤ ℚ).injective).mp inferInstance
  have _ : CharZero (HahnSeries ℚ ℚ) :=
    (RingHom.charZero_iff (HahnSeries.C : ℚ →+* HahnSeries ℚ ℚ).injective).mp inferInstance
  have _ : CharZero (ResidueField (HahnSeries.valuation ℤ ℚ).valuationSubring) :=
    (RingHom.charZero_iff eZ.toRingHom.injective).mpr inferInstance
  have _ : CharZero (ResidueField (HahnSeries.valuation ℚ ℚ).valuationSubring) :=
    (RingHom.charZero_iff eQ.toRingHom.injective).mpr inferInstance
  have hTameZ : (HahnSeries.valuation ℤ ℚ).valuationSubring.IsTame := by
    refine HahnSeries.isTame_valuationSubring ℤ ℚ fun p hp hchar ↦ ?_
    let _ := hchar
    exact absurd (CharP.cast_eq_zero ℚ p) (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine ⟨HahnSeries.ne_top_valuationSubring_of_nontrivial ℤ ℚ, hTameZ,
    ringChar.eq_zero.trans ringChar.eq_zero.symm, ⟨eZ⟩,
    HahnSeries.ne_top_valuationSubring_of_nontrivial ℚ ℚ,
    HahnSeries.isTame_valuationSubring_rat_rat,
    ringChar.eq_zero.trans ringChar.eq_zero.symm, ⟨eQ⟩, ?_⟩
  intro hEq
  have hdivZ : ∀ n ≠ 0, ∀ g : (HahnSeries.valuation ℤ ℚ).valuationSubring.ValueGroupˣ,
      ∃ y, y ^ n = g :=
    divisible_valueGroup_of_valElemEquiv hEq.symm
      HahnSeries.isDivisibleValueGroup_valuationSubring_rat_rat
  let A := (HahnSeries.valuation ℤ ℚ).valuationSubring
  let t : HahnSeries ℤ ℚ := HahnSeries.single (1 : ℤ) (1 : ℚ)
  let tInv : HahnSeries ℤ ℚ := HahnSeries.single (-1 : ℤ) (1 : ℚ)
  have ht0 : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have httInv : t * tInv = 1 := by
    dsimp [t, tInv]
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    rfl
  let gt : A.ValueGroupˣ := Units.mk0 (A.valuation t) ((A.valuation.ne_zero_iff).mpr ht0)
  obtain ⟨y, hy⟩ := hdivZ 2 (by decide) gt
  obtain ⟨s, hs⟩ := A.valuation_surjective (y : A.ValueGroup)
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero] at hs
    exact Units.ne_zero y hs.symm
  have hval_eq : A.valuation (s * s) = A.valuation t := by
    rw [← sq, map_pow, hs, ← Units.val_pow_eq_pow_val, hy, Units.val_mk0]
  have hmem1 : (s * s) * tInv ∈ A := by
    rw [← A.valuation_le_one_iff, map_mul, hval_eq, ← map_mul, httInv, map_one]
  have hmem2 : t * (s * s)⁻¹ ∈ A := by
    rw [← A.valuation_le_one_iff, map_mul, map_inv₀, ← hval_eq,
      mul_inv_cancel₀ ((A.valuation.ne_zero_iff).mpr (mul_ne_zero hs0 hs0))]
  have hord1 : (0 : WithTop ℤ) ≤ ((s * s) * tInv).orderTop :=
    (HahnSeries.mem_valuation_valuationSubring_iff _).mp hmem1
  have hord2 : (0 : WithTop ℤ) ≤ (t * (s * s)⁻¹).orderTop :=
    (HahnSeries.mem_valuation_valuationSubring_iff _).mp hmem2
  have hss_ne : s * s ≠ 0 := mul_ne_zero hs0 hs0
  have hss_inv_ne : (s * s)⁻¹ ≠ 0 := inv_ne_zero hss_ne
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hs0)
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hss_inv_ne)
  rw [HahnSeries.orderTop_mul (s * s) tInv, HahnSeries.orderTop_mul s s, ← ha,
    HahnSeries.orderTop_single one_ne_zero] at hord1
  rw [HahnSeries.orderTop_mul t (s * s)⁻¹, HahnSeries.orderTop_single one_ne_zero, ← hb] at hord2
  have hsumZ : (a + a) + b = 0 := by
    have hsum := congrArg HahnSeries.orderTop (mul_inv_cancel₀ hss_ne)
    rw [HahnSeries.orderTop_mul (s * s) (s * s)⁻¹, HahnSeries.orderTop_mul s s, ← ha, ← hb,
      HahnSeries.orderTop_one] at hsum
    exact WithTop.coe_inj.mp hsum
  have hge1 : 0 ≤ (a + a) + (-1 : ℤ) := WithTop.coe_le_coe.mp hord1
  have hle1 : 0 ≤ (1 : ℤ) + b := WithTop.coe_le_coe.mp hord2
  omega

/-! ### 2. Elementary Invariance of Tame Valued Fields -/

/-- **Elementary Invariance of Tame Valued Fields** (F.-V. Kuhlmann, *The algebra and model theory
of tame valued fields*, J. Reine Angew. Math. **719** (2016), 1–43, DOI
`10.1515/crelle-2014-0029`, Lemma 4.4):
if `(K, A)` and `(L, B)` are $\mathcal{L}_{\mathrm{val}}$-elementarily equivalent valued fields and
`A` is tame, then `B` is tame. -/
theorem ValElemEquiv.isTame {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] {A : ValuationSubring K} {B : ValuationSubring L}
    (h : ValElemEquiv A B) (hA : A.IsTame) :
    B.IsTame := by
  have hRes : RingElemEquiv (ResidueField A) (ResidueField B) :=
    residueField_ringElemEquiv_of_valElemEquiv h
  have _ : HenselianLocalRing A := hA.1
  have _ : PerfectField K := hA.perfectField
  refine ⟨henselianLocalRing_of_valElemEquiv h hA.1,
    isDefectless_of_valElemEquiv h hA.2.1,
    hRes.perfectField_iff.mp hA.2.2.1,
    fun p hp hcharB ↦ ?_⟩
  have hcharA : CharP (ResidueField A) p := (hRes.charP_iff p).mpr hcharB
  exact n_divisible_valueGroup_of_valElemEquiv h hp.ne_zero (hA.2.2.2 p hp hcharA)

/-- **Equivalence of tameness across `ValElemEquiv`**. -/
theorem ValElemEquiv.isTame_iff {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] {A : ValuationSubring K} {B : ValuationSubring L}
    (h : ValElemEquiv A B) :
    A.IsTame ↔ B.IsTame :=
  ⟨ValElemEquiv.isTame h, ValElemEquiv.isTame h.symm⟩

/-! ### 3. Relative Embedding Lemma for Tame Valued Fields (Kuhlmann 2016) -/

/-- **Relative Embedding Lemma for Tame Valued Fields**
(F.-V. Kuhlmann, *The algebra and model theory of tame valued fields*, J. Reine Angew. Math. **719**
(2016), 1–43, DOI `10.1515/crelle-2014-0029`, Lemma 6.1 and Theorem 7.1):
let `(K, A)` and `(L, B)` be tame valued fields extending a common tame valued field `(F, O_F)`
with divisible value group via valuation-preserving embeddings `ιK : F →+* K` and `ιL : F →+* L`,
with `K` countable and `(L, B)` `ℵ₁`-saturated. Given any order-preserving embedding of value
groups `ρ : A.ValueGroupˣ →*o B.ValueGroupˣ` (`∀ g₁ g₂, ρ g₁ ≤ ρ g₂ ↔ g₁ ≤ g₂`) compatible with
`ιK` and `ιL`, and any residue-field embedding `σ : ResidueField A →+* ResidueField B` compatible
with `ιK` and `ιL`, there exists a valued-field embedding `φ : K →+* L` over `F` inducing `ρ` on
value groups and `σ` on residue fields. -/
megatheorem exists_valEmbedding_of_isTame_saturated
    {F : Type u} {K : Type v} {L : Type w}
    [_root_.Field F] [_root_.Field K] [_root_.Field L]
    {O_F : ValuationSubring F} {A : ValuationSubring K} {B : ValuationSubring L}
    (hOF_tame : O_F.IsTame) (hOF_div : O_F.IsDivisibleValueGroup)
    (hA_tame : A.IsTame) (hB_tame : B.IsTame)
    [Countable K]
    (hsatB : @Language.IsLambdaSaturated Language.valuedRing L (valStructure B) (Order.succ ℵ₀))
    (ιK : F →+* K) (hιK : A.comap ιK = O_F)
    (ιL : F →+* L) (hιL : B.comap ιL = O_F)
    (ρ : A.ValueGroupˣ →*o B.ValueGroupˣ)
    (hρ_emb : ∀ g₁ g₂ : A.ValueGroupˣ, ρ g₁ ≤ ρ g₂ ↔ g₁ ≤ g₂)
    (hρ : ∀ x : F, (hx : x ≠ 0) →
      ρ (Units.mk0 (A.valuation (ιK x)) ((A.valuation.ne_zero_iff).mpr ((map_ne_zero ιK).mpr hx))) =
        Units.mk0 (B.valuation (ιL x)) ((B.valuation.ne_zero_iff).mpr ((map_ne_zero ιL).mpr hx)))
    (σ : ResidueField A →+* ResidueField B)
    (hσ : ∀ a : O_F,
      σ (residue A ⟨ιK a, (SetLike.ext_iff.mp hιK a.1).mpr a.2⟩) =
        residue B ⟨ιL a, (SetLike.ext_iff.mp hιL a.1).mpr a.2⟩) :
    ∃ (φ : K →+* L) (hφ : B.comap φ = A),
      (∀ c : F, φ (ιK c) = ιL c) ∧
      (∀ x : K, (hx : x ≠ 0) →
        Units.mk0 (B.valuation (φ x)) ((B.valuation.ne_zero_iff).mpr ((map_ne_zero φ).mpr hx)) =
          ρ (Units.mk0 (A.valuation x) ((A.valuation.ne_zero_iff).mpr hx))) ∧
      (∀ a : A, residue B ⟨φ a, (SetLike.ext_iff.mp hφ a.1).mpr a.2⟩ = σ (residue A a))

/-- **Unconditional trivial-valuation base case** of `exists_valEmbedding_of_isTame_saturated`
under standard Lean axioms: when `A = ⊤` and `B = ⊤`, the residue embedding `σ` directly induces
the required valued-field embedding `φ : K →+* L` without countability, saturation, or tameness. -/
theorem exists_valEmbedding_top_top
    {F : Type u} {K : Type v} {L : Type w}
    [_root_.Field F] [_root_.Field K] [_root_.Field L]
    (ιK : F →+* K) (ιL : F →+* L)
    (ρ : (⊤ : ValuationSubring K).ValueGroupˣ →*o (⊤ : ValuationSubring L).ValueGroupˣ)
    (σ : ResidueField (⊤ : ValuationSubring K) →+* ResidueField (⊤ : ValuationSubring L))
    (hσ : ∀ a : (⊤ : ValuationSubring F),
      σ (residue (⊤ : ValuationSubring K) ⟨ιK a, _root_.ValuationSubring.mem_top _⟩) =
        residue (⊤ : ValuationSubring L) ⟨ιL a, _root_.ValuationSubring.mem_top _⟩) :
    ∃ (φ : K →+* L) (hφ : (⊤ : ValuationSubring L).comap φ = (⊤ : ValuationSubring K)),
      (∀ c : F, φ (ιK c) = ιL c) ∧
      (∀ x : K, (hx : x ≠ 0) →
        Units.mk0 ((⊤ : ValuationSubring L).valuation (φ x))
          (((⊤ : ValuationSubring L).valuation.ne_zero_iff).mpr ((map_ne_zero φ).mpr hx)) =
          ρ (Units.mk0 ((⊤ : ValuationSubring K).valuation x)
            (((⊤ : ValuationSubring K).valuation.ne_zero_iff).mpr hx))) ∧
      (∀ a : (⊤ : ValuationSubring K),
        residue (⊤ : ValuationSubring L) ⟨φ a, (SetLike.ext_iff.mp hφ a.1).mpr a.2⟩ =
          σ (residue (⊤ : ValuationSubring K) a)) := by
  let eK := residueFieldTopRingEquiv K
  let eL := residueFieldTopRingEquiv L
  let φ : K →+* L := eL.toRingHom.comp (σ.comp eK.symm.toRingHom)
  refine ⟨φ, by ext x; simp, fun c ↦ ?_, fun x hx ↦ ?_, fun a ↦ ?_⟩
  · have h1 := hσ ⟨c, _root_.ValuationSubring.mem_top c⟩
    have h2 : eK.symm (ιK c) =
        residue (⊤ : ValuationSubring K) ⟨ιK c, _root_.ValuationSubring.mem_top _⟩ := by
      apply eK.injective; rw [eK.apply_symm_apply, residueFieldTopRingEquiv_residue]
    change eL (σ (eK.symm (ιK c))) = ιL c
    rw [h2, h1, residueFieldTopRingEquiv_residue]
  · have hK1 : Units.mk0 ((⊤ : ValuationSubring K).valuation x)
        (((⊤ : ValuationSubring K).valuation.ne_zero_iff).mpr hx) = 1 :=
      Units.ext (valuation_top_eq_one hx)
    have hL1 : Units.mk0 ((⊤ : ValuationSubring L).valuation (φ x))
        (((⊤ : ValuationSubring L).valuation.ne_zero_iff).mpr ((map_ne_zero φ).mpr hx)) = 1 :=
      Units.ext (valuation_top_eq_one ((map_ne_zero φ).mpr hx))
    rw [hK1, hL1, map_one]
  · apply eL.injective
    rw [residueFieldTopRingEquiv_residue]
    change eL (σ (eK.symm a.1)) = eL (σ (residue (⊤ : ValuationSubring K) a))
    have h2 : eK.symm a.1 = residue (⊤ : ValuationSubring K) a := by
      apply eK.injective; rw [eK.apply_symm_apply, residueFieldTopRingEquiv_residue]
    rw [h2]

/-- **Sharpness of `hρ_emb`** in `exists_valEmbedding_of_isTame_saturated`: dropping the
order-embedding condition on `ρ` breaks the theorem, since the trivial monotone homomorphism
`ρ = 1` on `HahnSeries ℚ ℚ` is compatible with `ℚ` yet cannot be realized by any
valuation-preserving endomorphism. -/
theorem exists_valEmbedding_sharpness_orderEmb :
    let K := HahnSeries ℚ ℚ
    let A := (HahnSeries.valuation ℚ ℚ).valuationSubring
    ∃ (ρ : A.ValueGroupˣ →*o A.ValueGroupˣ),
      (∀ x : ℚ, (hx : x ≠ 0) →
        ρ (Units.mk0 (A.valuation (HahnSeries.C x))
          ((A.valuation.ne_zero_iff).mpr ((map_ne_zero HahnSeries.C).mpr hx))) =
        Units.mk0 (A.valuation (HahnSeries.C x))
          ((A.valuation.ne_zero_iff).mpr ((map_ne_zero HahnSeries.C).mpr hx))) ∧
      ¬ ∃ (φ : K →+* K), A.comap φ = A ∧
        ∀ x : K, (hx : x ≠ 0) →
          Units.mk0 (A.valuation (φ x))
            ((A.valuation.ne_zero_iff).mpr ((map_ne_zero φ).mpr hx)) =
          ρ (Units.mk0 (A.valuation x) ((A.valuation.ne_zero_iff).mpr hx)) := by
  let K := HahnSeries ℚ ℚ
  let A := (HahnSeries.valuation ℚ ℚ).valuationSubring
  let ρ : A.ValueGroupˣ →*o A.ValueGroupˣ :=
    { toFun := fun _ ↦ 1, map_one' := rfl, map_mul' := fun _ _ ↦ (mul_one 1).symm
      monotone' := fun _ _ _ ↦ le_rfl }
  refine ⟨ρ, fun x hx ↦ ?_, ?_⟩
  · have hCx : A.valuation (HahnSeries.C x) = 1 := by
      have h1 : HahnSeries.C x ∈ A := by
        rw [HahnSeries.mem_valuation_valuationSubring_iff, HahnSeries.C_apply,
          HahnSeries.orderTop_single hx]
        exact le_rfl
      have h2 : HahnSeries.C x⁻¹ ∈ A := by
        rw [HahnSeries.mem_valuation_valuationSubring_iff, HahnSeries.C_apply,
          HahnSeries.orderTop_single (inv_ne_zero hx)]
        exact le_rfl
      let u : Aˣ := ⟨⟨HahnSeries.C x, h1⟩, ⟨HahnSeries.C x⁻¹, h2⟩,
        Subtype.ext (by
          change HahnSeries.C x * HahnSeries.C x⁻¹ = 1
          rw [← map_mul, mul_inv_cancel₀ hx, map_one]),
        Subtype.ext (by
          change HahnSeries.C x⁻¹ * HahnSeries.C x = 1
          rw [← map_mul, inv_mul_cancel₀ hx, map_one])⟩
      exact A.valuation_unit u
    exact (Units.ext hCx).symm
  · rintro ⟨φ, hφ, hval⟩
    have hne : A ≠ ⊤ := HahnSeries.ne_top_valuationSubring_of_nontrivial ℚ ℚ
    obtain ⟨x, hxA⟩ : ∃ x : K, x ∉ A := by
      by_contra h; push Not at h
      exact hne (SetLike.ext fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦ h y⟩)
    have hx0 : x ≠ 0 := fun h0 ↦ hxA (h0 ▸ A.zero_mem)
    have h1 := congrArg Units.val (hval x hx0)
    change A.valuation (φ x) = 1 at h1
    have hmem : φ x ∈ A := (A.valuation_le_one_iff (φ x)).mp h1.le
    exact hxA ((SetLike.ext_iff.mp hφ x).mp hmem)

/-! ### 4. Unified Back-and-Forth Engine from Kuhlmann's Relative Embedding Lemma -/

section BackAndForthMachinery

private abbrev RStr (R : Type*) [_root_.CommRing R] : Language.ring.Structure R :=
  (FirstOrder.Ring.compatibleRingOfRing R).toStructure

private structure TameBF {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    (A : ValuationSubring K) (B : ValuationSubring L) where
  E : Subfield K
  F : Subfield L
  f : E ≃+* F
  cnt : Countable E
  tameE : (A.comap E.subtype).IsTame
  divE : (A.comap E.subtype).IsDivisibleValueGroup
  val : (B.comap F.subtype).comap f.toRingHom = A.comap E.subtype
  resElem : @Language.ElementarilyEquivalentOnTuples Language.ring
    (ResidueField A) (ResidueField B) (RStr _) (RStr _)
    (A.comap E.subtype)
    (fun a ↦ residue A ⟨a.1.1, a.2⟩)
    (fun a ↦ residue B ⟨(f a.1 : L), (SetLike.ext_iff.mp val a.1).mpr a.2⟩)

private lemma tameBF_val_iff {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} (t : TameBF A B) (x : t.E) :
    (x : K) ∈ A ↔ (t.f x : L) ∈ B :=
  (SetLike.ext_iff.mp t.val x).symm

private def tameBF_symm {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} (t : TameBF A B) : TameBF B A where
  E := t.F
  F := t.E
  f := t.f.symm
  cnt := by
    have _ : Countable t.E := t.cnt
    exact Function.Surjective.countable t.f.surjective
  tameE := by
    have hVE : ValElemEquiv (A.comap t.E.subtype) (B.comap t.F.subtype) := by
      have h1 := ValElemEquiv.of_ringEquiv_comap (B.comap t.F.subtype) t.f
      rwa [t.val] at h1
    exact ValElemEquiv.isTame hVE t.tameE
  divE := by
    have hVE : ValElemEquiv (A.comap t.E.subtype) (B.comap t.F.subtype) := by
      have h1 := ValElemEquiv.of_ringEquiv_comap (B.comap t.F.subtype) t.f
      rwa [t.val] at h1
    exact divisible_valueGroup_of_valElemEquiv hVE t.divE
  val := by
    ext y
    change (t.f.symm y : K) ∈ A ↔ (y : L) ∈ B
    simpa [t.f.apply_symm_apply] using (tameBF_val_iff t (t.f.symm y))
  resElem := by
    intro φ
    let g : (B.comap t.F.subtype) → (A.comap t.E.subtype) :=
      fun b ↦ ⟨t.f.symm b.1, (tameBF_val_iff t (t.f.symm b.1)).mpr (by
        rw [t.f.apply_symm_apply]; exact b.2)⟩
    have h1 := (t.resElem (φ.relabel g)).symm
    let _ := RStr (ResidueField A); let _ := RStr (ResidueField B)
    rw [Formula.realize_relabel, Formula.realize_relabel] at h1
    convert h1 using 2
    · ext b; simp [g]
    · ext b; simp [g]

private lemma realize_boundedFormula_of_tameBF_step
    {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (hforth : ∀ (t : TameBF A B) (a : K),
      ∃ (t' : TameBF A B) (hE : t.E ≤ t'.E), t.F ≤ t'.F ∧ a ∈ t'.E ∧
        ∀ x : t.E, (t'.f ⟨x.1, hE x.2⟩ : L) = (t.f x : L))
    (hback : ∀ (t : TameBF A B) (b : L),
      ∃ (t' : TameBF A B) (hE : t.E ≤ t'.E), t.F ≤ t'.F ∧ b ∈ t'.F ∧
        ∀ x : t.E, (t'.f ⟨x.1, hE x.2⟩ : L) = (t.f x : L)) :
    ∀ {n : ℕ} (φ : Language.valuedRing.BoundedFormula Empty n) (t : TameBF A B)
      (xs : Fin n → t.E),
      @BoundedFormula.Realize _ K (valStructure A) _ _ φ Empty.elim (fun i ↦ (xs i : K)) ↔
        @BoundedFormula.Realize _ L (valStructure B) _ _ φ Empty.elim
          (fun i ↦ (t.f (xs i) : L))
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, t, xs => by
    let _ := valStructure A; let _ := valStructure B
    obtain ⟨z₁, h1K, h1L⟩ := realize_valuedRing_term_sub A B t.f t₁ xs
    obtain ⟨z₂, h2K, h2L⟩ := realize_valuedRing_term_sub A B t.f t₂ xs
    dsimp only [BoundedFormula.Realize]; rw [h1K, h2K, h1L, h2L]
    exact ⟨fun h ↦ congrArg (fun z : t.E ↦ (t.f z : L)) (Subtype.ext h),
      fun h ↦ congrArg Subtype.val (t.f.injective (Subtype.ext h))⟩
  | _, .rel (l := l) r ts, t, xs => by
    rcases r with e | r; · exact Empty.elim e
    rcases l with _ | _ | _; · exact Empty.elim r
    · let _ := valStructure A; let _ := valStructure B
      obtain ⟨z, hK, hL⟩ := realize_valuedRing_term_sub A B t.f (ts 0) xs
      have hr : (Sum.inr r : Language.valuedRing.Relations 1) = Language.valuedRing.valRel := by
        cases r; rfl
      dsimp only [BoundedFormula.Realize]
      rw [hr, valStructure_relMap_valRel, valStructure_relMap_valRel, hK, hL]
      exact tameBF_val_iff t z
    · exact Empty.elim r
  | _, .imp φ₁ φ₂, t, xs => by
    let _ := valStructure A; let _ := valStructure B; simp only [BoundedFormula.realize_imp]
    exact imp_congr (realize_boundedFormula_of_tameBF_step hforth hback φ₁ t xs)
      (realize_boundedFormula_of_tameBF_step hforth hback φ₂ t xs)
  | n, .all φ, t, xs => by
    let _ := valStructure A; let _ := valStructure B; simp only [BoundedFormula.realize_all]
    constructor
    · intro hK b; obtain ⟨t', hE, _, hb, hext⟩ := hback t b
      let a' : t'.E := t'.f.symm ⟨b, hb⟩
      let xs' : Fin (n + 1) → t'.E := Fin.snoc (fun i ↦ ⟨(xs i : K), hE (xs i).2⟩) a'
      rw [show Fin.snoc (fun i ↦ (t.f (xs i) : L)) b = fun i ↦ (t'.f (xs' i) : L) by
          ext i; refine Fin.lastCases (by simp [xs', a']) (fun j ↦ by simp [xs', hext (xs j)]) i,
        ← realize_boundedFormula_of_tameBF_step hforth hback φ t' xs',
        ← show Fin.snoc (fun i ↦ (xs i : K)) (a' : K) = fun i ↦ (xs' i : K) by
          ext i; refine Fin.lastCases (by simp [xs']) (fun j ↦ by simp [xs']) i]
      exact hK a'.1
    · intro hL a; obtain ⟨t', hE, _, ha, hext⟩ := hforth t a
      let xs' : Fin (n + 1) → t'.E := Fin.snoc (fun i ↦ ⟨(xs i : K), hE (xs i).2⟩) ⟨a, ha⟩
      rw [show Fin.snoc (fun i ↦ (xs i : K)) a = fun i ↦ (xs' i : K) by
          ext i; refine Fin.lastCases (by simp [xs']) (fun j ↦ by simp [xs']) i,
        realize_boundedFormula_of_tameBF_step hforth hback φ t' xs',
        ← show Fin.snoc (fun i ↦ (t.f (xs i) : L)) (t'.f ⟨a, ha⟩ : L) =
            fun i ↦ (t'.f (xs' i) : L) by
          ext i; refine Fin.lastCases (by simp [xs']) (fun j ↦ by simp [xs', hext (xs j)]) i]
      exact hL (t'.f ⟨a, ha⟩ : L)

@[megatheorem_corollary]
private lemma tameBF_forth {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (hA_ne : A ≠ ⊤) (hB_ne : B ≠ ⊤)
    (hA_tame : A.IsTame) (hB_tame : B.IsTame)
    (hA_div : A.IsDivisibleValueGroup) (hB_div : B.IsDivisibleValueGroup)
    (hsatB : @Language.IsLambdaSaturated Language.valuedRing L (valStructure B) (Order.succ ℵ₀))
    (t : TameBF A B) (a : K) :
    ∃ (t' : TameBF A B) (hE : t.E ≤ t'.E), t.F ≤ t'.F ∧ a ∈ t'.E ∧
      ∀ x : t.E, (t'.f ⟨x.1, hE x.2⟩ : L) = (t.f x : L) := by
  classical
  have _ : Countable t.E := t.cnt
  have _ : Countable ((t.E : Set K) ∪ {a} : Set K) :=
    (Set.Countable.union (Set.to_countable (t.E : Set K)) (Set.countable_singleton a)).to_subtype
  obtain ⟨E', hE'_cnt, hsub, eE', _⟩ := exists_countable_valElemSub hA_ne ((t.E : Set K) ∪ {a})
  have hEE' : t.E ≤ E' := fun x hx ↦ hsub (Or.inl hx)
  have haE' : a ∈ E' := hsub (Or.inr rfl)
  let AE' : ValuationSubring E' := A.comap E'.subtype
  have hVE' : ValElemEquiv AE' A := by
    let _ := valStructure AE'; let _ := valStructure A
    rw [valElemEquiv_def]; exact eE'.elementarilyEquivalent
  have hAE'_tame : AE'.IsTame := ValElemEquiv.isTame (ValElemEquiv.symm hVE') hA_tame
  have hAE'_div : AE'.IsDivisibleValueGroup :=
    divisible_valueGroup_of_valElemEquiv hVE'.symm hA_div
  let ιK : t.E →+* E' := Subfield.inclusion hEE'
  have hιK : AE'.comap ιK = A.comap t.E.subtype := by ext x; rfl
  let ιL : t.E →+* L := t.F.subtype.comp t.f.toRingHom
  have hιL : B.comap ιL = A.comap t.E.subtype := by
    rw [← _root_.ValuationSubring.comap_comap]; exact t.val
  obtain ⟨gK, gL, H₀, f₀, hH₀_eq, _, _, hgK_at, hgL_at, hH₀_div, hf₀_emb, hf₀_at⟩ :=
    exists_valGroup_sub_map t.divE ιK hιK ιL hιL
  have _ : Countable AE'.ValueGroupˣ := by
    have hsurj : Function.Surjective (fun x : { x : E' // x ≠ 0 } ↦
        Units.mk0 (AE'.valuation x.1) ((AE'.valuation.ne_zero_iff).mpr x.2)) := fun u ↦ by
      obtain ⟨x, hx⟩ := AE'.valuation_surjective (u : AE'.ValueGroup)
      exact ⟨⟨x, fun h0 ↦ u.ne_zero (by rw [← hx, h0, map_zero])⟩, Units.ext hx⟩
    exact Function.Surjective.countable hsurj
  obtain ⟨ρ, hρ_emb, hρ_ext⟩ := exists_valueGroup_orderEmb_extend
    hAE'_div hsatB hB_ne hB_div H₀ hH₀_div f₀ hf₀_emb
  have hρ_compat : ∀ (x : t.E) (hx : x ≠ 0),
      ρ (Units.mk0 (AE'.valuation (ιK x))
        ((AE'.valuation.ne_zero_iff).mpr ((map_ne_zero ιK).mpr hx))) =
      Units.mk0 (B.valuation (ιL x))
        ((B.valuation.ne_zero_iff).mpr ((map_ne_zero ιL).mpr hx)) := fun x hx ↦ by
    let u : (A.comap t.E.subtype).ValueGroupˣ :=
      Units.mk0 ((A.comap t.E.subtype).valuation x)
        (((A.comap t.E.subtype).valuation.ne_zero_iff).mpr hx)
    have hmem : gK u ∈ H₀ := hH₀_eq.symm ▸ ⟨u, rfl⟩
    rw [← hgK_at x hx, hρ_ext ⟨gK u, hmem⟩, hf₀_at u hmem, hgL_at x hx]
  obtain ⟨enum, henum⟩ := exists_surjective_nat (A.comap t.E.subtype)
  let I₀ : Type v := ULift.{v} ℕ
  let r₀ : I₀ → ResidueField A := fun i ↦ residue A ⟨(enum i.down).1.1, (enum i.down).2⟩
  let s₀ : I₀ → ResidueField B := fun i ↦
    residue B ⟨(t.f (enum i.down).1 : L),
      (SetLike.ext_iff.mp t.val (enum i.down).1).mpr (enum i.down).2⟩
  have h₀ : @Language.ElementarilyEquivalentOnTuples Language.ring
      (ResidueField A) (ResidueField B) (RStr _) (RStr _) I₀ r₀ s₀ := fun φ ↦ by
    have h1 := t.resElem (φ.relabel (fun i : I₀ ↦ enum i.down))
    let _ := RStr (ResidueField A); let _ := RStr (ResidueField B)
    rw [Formula.realize_relabel, Formula.realize_relabel] at h1
    exact h1
  obtain ⟨σ, hσ_ext, hσ_elem⟩ := exists_residue_partialElem_extend hsatB (E' := E') r₀ s₀ h₀
  have hσ_compat : ∀ a : A.comap t.E.subtype,
      σ (residue AE' ⟨ιK a, (SetLike.ext_iff.mp hιK a.1).mpr a.2⟩) =
        residue B ⟨ιL a, (SetLike.ext_iff.mp hιL a.1).mpr a.2⟩ := fun a ↦ by
    obtain ⟨n, hn⟩ := henum a
    have hres := residueSubfieldMap_residue A E' ⟨ιK a, (SetLike.ext_iff.mp hιK a.1).mpr a.2⟩
    have hrn : r₀ (ULift.up n) = residue A ⟨a.1.1, a.2⟩ := by simp [r₀, hn]
    have hsn : s₀ (ULift.up n) = residue B ⟨ιL a, (SetLike.ext_iff.mp hιL a.1).mpr a.2⟩ := by
      simp [s₀, hn, ιL]
    rw [← hsn]
    exact hσ_ext (ULift.up n) _ (hres.trans hrn.symm)
  obtain ⟨φ, hφ_comap, hφ_F, _, hφ_res⟩ :=
    exists_valEmbedding_of_isTame_saturated t.tameE t.divE hAE'_tame hB_tame hsatB
      ιK hιK ιL hιL ρ hρ_emb hρ_compat σ hσ_compat
  let F' : Subfield L := φ.fieldRange
  let f' : E' ≃+* F' := RingEquiv.ofBijective
    (φ.codRestrict F' fun x ↦ ⟨x, rfl⟩)
    ⟨fun x y h ↦ φ.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have hFF' : t.F ≤ F' := fun y hy ↦ ⟨ιK (t.f.symm ⟨y, hy⟩), by
    rw [hφ_F]; change (t.f (t.f.symm ⟨y, hy⟩) : L) = y; simp⟩
  have hf'_val : (B.comap F'.subtype).comap f'.toRingHom = AE' := by
    rw [_root_.ValuationSubring.comap_comap]; exact hφ_comap
  let t' : TameBF A B :=
    { E := E', F := F', f := f', cnt := hE'_cnt, tameE := hAE'_tame, divE := hAE'_div
      val := hf'_val
      resElem := fun ψ ↦ by
        let g : AE' → ResidueField AE' := residue AE'
        have h1 := hσ_elem (ψ.relabel g)
        let _ := RStr (ResidueField A); let _ := RStr (ResidueField B)
        rw [Formula.realize_relabel, Formula.realize_relabel] at h1
        convert h1 using 2
        · ext a; exact (residueSubfieldMap_residue A E' a).symm
        · ext a; exact hφ_res a }
  exact ⟨t', hEE', hFF', haE', fun x ↦ hφ_F x⟩

@[megatheorem_corollary]
private lemma tameBF_realize_boundedFormula {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] {A : ValuationSubring K} {B : ValuationSubring L}
    (hA_ne : A ≠ ⊤) (hB_ne : B ≠ ⊤)
    (hA_tame : A.IsTame) (hB_tame : B.IsTame)
    (hA_div : A.IsDivisibleValueGroup) (hB_div : B.IsDivisibleValueGroup)
    (hsatA : @Language.IsLambdaSaturated Language.valuedRing K (valStructure A) (Order.succ ℵ₀))
    (hsatB : @Language.IsLambdaSaturated Language.valuedRing L (valStructure B) (Order.succ ℵ₀))
    {n : ℕ} (φ : Language.valuedRing.BoundedFormula Empty n) (t : TameBF A B) (xs : Fin n → t.E) :
    @BoundedFormula.Realize _ K (valStructure A) _ _ φ Empty.elim (fun i ↦ (xs i : K)) ↔
      @BoundedFormula.Realize _ L (valStructure B) _ _ φ Empty.elim
        (fun i ↦ (t.f (xs i) : L)) :=
  realize_boundedFormula_of_tameBF_step
    (tameBF_forth hA_ne hB_ne hA_tame hB_tame hA_div hB_div hsatB)
    (fun s b ↦ by
      obtain ⟨s', hF, hE, hb, hext⟩ :=
        tameBF_forth hB_ne hA_ne hB_tame hA_tame hB_div hA_div hsatA (tameBF_symm s) b
      refine ⟨tameBF_symm s', hE, hF, hb, fun x ↦ ?_⟩
      have h1 : (s'.f ⟨(s.f x : L), hF (s.f x).2⟩ : K) = x.1 := by
        have h2 := hext (s.f x)
        change (s'.f ⟨(s.f x : L), hF (s.f x).2⟩ : K) = (s.f.symm (s.f x) : K) at h2
        simpa using h2
      have h2 : s'.f ⟨(s.f x : L), hF (s.f x).2⟩ = ⟨x.1, hE x.2⟩ := Subtype.ext h1
      change (s'.f.symm ⟨x.1, hE x.2⟩ : L) = (s.f x : L)
      rw [← h2, s'.f.symm_apply_apply])
    φ t xs

private lemma valuation_eq_one_of_comap_eq_top {P : Type*} {R : Type*} [_root_.Field P]
    [_root_.Field R] (O : ValuationSubring R) (f : P →+* R) (hf : O.comap f = ⊤)
    {x : P} (hx : x ≠ 0) : O.valuation (f x) = 1 := by
  have hm1 : f x ∈ O := (SetLike.ext_iff.mp hf x).mpr (_root_.ValuationSubring.mem_top x)
  have hm2 : f x⁻¹ ∈ O := (SetLike.ext_iff.mp hf x⁻¹).mpr (_root_.ValuationSubring.mem_top x⁻¹)
  let u : Oˣ := ⟨⟨f x, hm1⟩, ⟨f x⁻¹, hm2⟩,
    Subtype.ext (by change f x * f x⁻¹ = 1; rw [← map_mul, mul_inv_cancel₀ hx, map_one]),
    Subtype.ext (by change f x⁻¹ * f x = 1; rw [← map_mul, inv_mul_cancel₀ hx, map_one])⟩
  exact O.valuation_unit u

end BackAndForthMachinery

/-! ### 5. Equal-Characteristic AKE for Divisible Tame Fields (Corollary of Embedding Lemma) -/

/-- **Equal-Characteristic Ax–Kochen/Ershov Theorem for Tame Fields with Divisible Value Group**
(F.-V. Kuhlmann, *The algebra and model theory of tame valued fields*, J. Reine Angew. Math. **719**
(2016), 1–43, DOI `10.1515/crelle-2014-0029`, Theorem 1.4 and Theorem 7.1):
any two nontrivial equal-characteristic tame valued fields `(K, A)` and `(L, B)` with divisible
value groups and $\mathcal{L}_{\mathrm{ring}}$-elementarily equivalent residue fields satisfy
`ValElemEquiv A B`. -/
@[megatheorem_corollary]
theorem valElemEquiv_of_isTame_divisible_equalChar {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] {A : ValuationSubring K} {B : ValuationSubring L}
    (hA_ne : A ≠ ⊤) (hB_ne : B ≠ ⊤)
    (hA_tame : A.IsTame) (hB_tame : B.IsTame)
    (hA_div : A.IsDivisibleValueGroup) (hB_div : B.IsDivisibleValueGroup)
    (hcharK : ringChar K = ringChar (ResidueField A))
    (hcharL : ringChar L = ringChar (ResidueField B))
    (hRes : RingElemEquiv (ResidueField A) (ResidueField B)) :
    ValElemEquiv A B := by
  classical
  obtain ⟨K', _, A', hAA', hsatA'⟩ := exists_aleph1_saturated_valElemEquiv A
  obtain ⟨L', _, B', hBB', hsatB'⟩ := exists_aleph1_saturated_valElemEquiv B
  have hA'_ne : A' ≠ ⊤ := hAA'.ne_top_iff.mp hA_ne
  have hB'_ne : B' ≠ ⊤ := hBB'.ne_top_iff.mp hB_ne
  have hA'_tame : A'.IsTame := ValElemEquiv.isTame hAA' hA_tame
  have hB'_tame : B'.IsTame := ValElemEquiv.isTame hBB' hB_tame
  have hA'_div : A'.IsDivisibleValueGroup := divisible_valueGroup_of_valElemEquiv hAA' hA_div
  have hB'_div : B'.IsDivisibleValueGroup := divisible_valueGroup_of_valElemEquiv hBB' hB_div
  have hResA' : RingElemEquiv (ResidueField A) (ResidueField A') :=
    residueField_ringElemEquiv_of_valElemEquiv hAA'
  have hResB' : RingElemEquiv (ResidueField B) (ResidueField B') :=
    residueField_ringElemEquiv_of_valElemEquiv hBB'
  have hRes' : RingElemEquiv (ResidueField A') (ResidueField B') :=
    hResA'.symm.trans (hRes.trans hResB')
  have hcharK' : ringChar K' = ringChar (ResidueField A') :=
    (ringChar_eq_of_ringElemEquiv hAA'.ringElemEquiv).symm.trans
      (hcharK.trans (ringChar_eq_of_ringElemEquiv hResA'))
  have hcharL' : ringChar L' = ringChar (ResidueField B') :=
    (ringChar_eq_of_ringElemEquiv hBB'.ringElemEquiv).symm.trans
      (hcharL.trans (ringChar_eq_of_ringElemEquiv hResB'))
  obtain ⟨E₀, hE₀_cnt, _, eE₀, _⟩ := exists_countable_valElemSub hA'_ne (∅ : Set K')
  let AE₀ : ValuationSubring E₀ := A'.comap E₀.subtype
  have hVE₀ : ValElemEquiv AE₀ A' := by
    let _ := valStructure AE₀; let _ := valStructure A'
    rw [valElemEquiv_def]; exact eE₀.elementarilyEquivalent
  have hAE₀_tame : AE₀.IsTame := ValElemEquiv.isTame (ValElemEquiv.symm hVE₀) hA'_tame
  have hAE₀_div : AE₀.IsDivisibleValueGroup :=
    divisible_valueGroup_of_valElemEquiv hVE₀.symm hA'_div
  have hResE₀ : RingElemEquiv (ResidueField AE₀) (ResidueField A') :=
    residueField_ringElemEquiv_of_valElemEquiv hVE₀
  have hcharE₀ : ringChar E₀ = ringChar (ResidueField AE₀) :=
    (ringChar_eq_of_ringElemEquiv hVE₀.ringElemEquiv).trans
      (hcharK'.trans (ringChar_eq_of_ringElemEquiv hResE₀).symm)
  obtain ⟨P, _, hperfP, ιK, ιL, hιK, hιL, hP_uniq⟩ :=
    exists_primeField_embed_equalChar hcharE₀ hcharL' (hResE₀.trans hRes')
  have hP_tame : (⊤ : ValuationSubring P).IsTame :=
    ⟨inferInstance, _root_.ValuationSubring.isDefectless_top (K := P),
      PerfectField.of_ringEquiv (residueFieldTopRingEquiv P).symm,
      fun p hp _ ↦ (PaperLib.ValuationSubring.isDivisibleValueGroup_top P).isPDivisibleValueGroup
        hp.ne_zero⟩
  have hP_div : (⊤ : ValuationSubring P).IsDivisibleValueGroup :=
    PaperLib.ValuationSubring.isDivisibleValueGroup_top P
  have _ : Countable AE₀.ValueGroupˣ := by
    have hsurj : Function.Surjective (fun x : { x : E₀ // x ≠ 0 } ↦
        Units.mk0 (AE₀.valuation x.1) ((AE₀.valuation.ne_zero_iff).mpr x.2)) := fun u ↦ by
      obtain ⟨x, hx⟩ := AE₀.valuation_surjective (u : AE₀.ValueGroup)
      exact ⟨⟨x, fun h0 ↦ u.ne_zero (by rw [← hx, h0, map_zero])⟩, Units.ext hx⟩
    exact Function.Surjective.countable hsurj
  obtain ⟨ρ, hρ_emb, _⟩ := exists_valueGroup_orderEmb_extend
    hAE₀_div hsatB' hB'_ne hB'_div
    (⊥ : Subgroup AE₀.ValueGroupˣ)
    (fun _ _ ⟨x, hx⟩ ↦ ⟨1, Subtype.ext (by simp [Subgroup.mem_bot.mp hx])⟩)
    { toFun := fun _ ↦ 1, map_one' := rfl, map_mul' := fun _ _ ↦ (mul_one 1).symm
      monotone' := fun _ _ _ ↦ le_rfl }
    (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by simp [Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy])
  have hρ_compat : ∀ (x : P) (hx : x ≠ 0),
      ρ (Units.mk0 (AE₀.valuation (ιK x))
        ((AE₀.valuation.ne_zero_iff).mpr ((map_ne_zero ιK).mpr hx))) =
      Units.mk0 (B'.valuation (ιL x))
        ((B'.valuation.ne_zero_iff).mpr ((map_ne_zero ιL).mpr hx)) := fun x hx ↦ by
    have hK1 : Units.mk0 (AE₀.valuation (ιK x))
        ((AE₀.valuation.ne_zero_iff).mpr ((map_ne_zero ιK).mpr hx)) = 1 :=
      Units.ext (valuation_eq_one_of_comap_eq_top AE₀ ιK hιK hx)
    have hL1 : Units.mk0 (B'.valuation (ιL x))
        ((B'.valuation.ne_zero_iff).mpr ((map_ne_zero ιL).mpr hx)) = 1 :=
      Units.ext (valuation_eq_one_of_comap_eq_top B' ιL hιL hx)
    rw [hK1, hL1, map_one]
  let I₀ : Type v := PEmpty
  have h₀ : @Language.ElementarilyEquivalentOnTuples Language.ring
      (ResidueField A') (ResidueField B') (RStr _) (RStr _) I₀ PEmpty.elim PEmpty.elim :=
    fun φ ↦ by
      have h1 := ringElemEquiv_iff.mp hRes' (φ.relabel PEmpty.elim)
      let _ := RStr (ResidueField A'); let _ := RStr (ResidueField B')
      simp only [Sentence.Realize, Formula.realize_relabel] at h1
      convert h1 using 2 <;> ext x <;> exact x.elim
  obtain ⟨σ, _, hσ_elem⟩ := exists_residue_partialElem_extend hsatB' (E' := E₀)
    PEmpty.elim PEmpty.elim h₀
  have hσ_compat : ∀ a : (⊤ : ValuationSubring P),
      σ (residue AE₀ ⟨ιK a, (SetLike.ext_iff.mp hιK a.1).mpr a.2⟩) =
        residue B' ⟨ιL a, (SetLike.ext_iff.mp hιL a.1).mpr a.2⟩ := by
    let f1 : P →+* ResidueField B' :=
      σ.comp ((residue AE₀).comp (ιK.codRestrict AE₀.toSubring fun p ↦
        (SetLike.ext_iff.mp hιK p).mpr (_root_.ValuationSubring.mem_top p)))
    let f2 : P →+* ResidueField B' :=
      (residue B').comp (ιL.codRestrict B'.toSubring fun p ↦
        (SetLike.ext_iff.mp hιL p).mpr (_root_.ValuationSubring.mem_top p))
    exact fun a ↦ congrArg (fun f : P →+* ResidueField B' ↦ f a.1) (hP_uniq f1 f2)
  obtain ⟨φ₀, hφ₀_comap, _, _, hφ₀_res⟩ :=
    exists_valEmbedding_of_isTame_saturated hP_tame hP_div hAE₀_tame hB'_tame hsatB'
      ιK hιK ιL hιL ρ hρ_emb hρ_compat σ hσ_compat
  let F₀ : Subfield L' := φ₀.fieldRange
  let f₀ : E₀ ≃+* F₀ := RingEquiv.ofBijective
    (φ₀.codRestrict F₀ fun x ↦ ⟨x, rfl⟩)
    ⟨fun x y h ↦ φ₀.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let t₀ : TameBF A' B' :=
    { E := E₀, F := F₀, f := f₀, cnt := hE₀_cnt, tameE := hAE₀_tame, divE := hAE₀_div
      val := by rw [_root_.ValuationSubring.comap_comap]; exact hφ₀_comap
      resElem := fun ψ ↦ by
        let g : AE₀ → ResidueField AE₀ := residue AE₀
        have h1 := hσ_elem (ψ.relabel g)
        let _ := RStr (ResidueField A'); let _ := RStr (ResidueField B')
        rw [Formula.realize_relabel, Formula.realize_relabel] at h1
        convert h1 using 2
        · ext a; exact (residueSubfieldMap_residue A' E₀ a).symm
        · ext a; exact hφ₀_res a }
  have hA'B' : ValElemEquiv A' B' := by
    rw [valElemEquiv_iff]
    intro τ
    have h1 := tameBF_realize_boundedFormula hA'_ne hB'_ne hA'_tame hB'_tame hA'_div hB'_div
      hsatA' hsatB' τ t₀ Fin.elim0
    simp only [Sentence.Realize, Formula.Realize]
    rwa [show (Empty.elim : Empty → K') = default from Subsingleton.elim _ _,
      show (Empty.elim : Empty → L') = default from Subsingleton.elim _ _,
      show (fun i : Fin 0 ↦ ((Fin.elim0 i : t₀.E) : K')) = default from Subsingleton.elim _ _,
      show (fun i : Fin 0 ↦ (t₀.f (Fin.elim0 i) : L')) = default from Subsingleton.elim _ _] at h1
  exact hAA'.trans (hA'B'.trans hBB'.symm)

end PaperLib.FirstOrder.ValuedField

/-! ### 6. Non-Definability of Proper Nontrivial Coarsenings (Corollary of Embedding Lemma) -/

namespace PaperLib.ValuationSubring

/-- **Non-Definability of Proper Nontrivial Coarsenings in Divisible Tame Valued Fields**
(M. Ketelsen, S. Ramello, and P. Szewczyk, *Definable Henselian valuations in positive residue
characteristic*, J. Symbolic Logic (2024), DOI `10.1017/jsl.2024.55`, Lemma 3.4):
if `(K, A)` is a tame valued field with divisible value group, then no proper nontrivial coarsening
`W` of `A` (`A < W` and `W ≠ ⊤`) is $\mathcal{L}_{\mathrm{val}}$-definable (even with parameters) in
`(K, A)`. -/
@[megatheorem_corollary]
theorem not_isValDefinable_coarsening_of_isTame_divisible {K : Type u} [_root_.Field K]
    {A W : ValuationSubring K} (hA_tame : A.IsTame) (hA_div : A.IsDivisibleValueGroup)
    (hAW : A < W) (hW_top : W ≠ ⊤) :
    ¬ A.IsValDefinable W := by
  classical
  rintro ⟨n, φ, c, hφ⟩
  have hA_ne : A ≠ ⊤ := fun htop ↦ hW_top (eq_top_iff.mpr (htop ▸ le_of_lt hAW))
  obtain ⟨w₀, hw₀W, hw₀A⟩ : ∃ w₀ : K, w₀ ∈ W ∧ w₀ ∉ A := by
    by_contra hall; push Not at hall
    exact (ne_of_lt hAW) (le_antisymm (le_of_lt hAW) fun x hx ↦ hall x hx)
  obtain ⟨z₀, hz₀W⟩ : ∃ z₀ : K, z₀ ∉ W := by
    by_contra hall; push Not at hall
    exact hW_top (SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall x⟩)
  -- Step 1: Downward Löwenheim–Skolem to countable `(K₀, A₀) ≺ (K, A)` containing `c, w₀, z₀`.
  let seed : Set K := Set.range c ∪ {w₀, z₀}
  have _ : Countable seed :=
    (Set.Countable.union (Set.countable_range c)
      ((Set.countable_singleton w₀).union (Set.countable_singleton z₀))).to_subtype
  obtain ⟨K₀, hK₀_cnt, hseed, eK₀, heK₀⟩ :=
    PaperLib.FirstOrder.ValuedField.exists_countable_valElemSub hA_ne seed
  let A₀ : ValuationSubring K₀ := A.comap K₀.subtype
  let W₀ : ValuationSubring K₀ := W.comap K₀.subtype
  have hVE₀ : ValElemEquiv A₀ A := by
    let _ := valStructure A₀; let _ := valStructure A
    rw [valElemEquiv_def]; exact eK₀.elementarilyEquivalent
  have hA₀_tame : A₀.IsTame :=
    PaperLib.FirstOrder.ValuedField.ValElemEquiv.isTame (ValElemEquiv.symm hVE₀) hA_tame
  have hA₀_div : A₀.IsDivisibleValueGroup :=
    divisible_valueGroup_of_valElemEquiv hVE₀.symm hA_div
  let c₀ : Fin n → K₀ := fun i ↦ ⟨c i, hseed (Or.inl ⟨i, rfl⟩)⟩
  have hw₀_mem : w₀ ∈ K₀ := hseed (Or.inr (Or.inl rfl))
  have hz₀_mem : z₀ ∈ K₀ := hseed (Or.inr (Or.inr rfl))
  have hφ₀ : ∀ x : K₀, x ∈ W₀ ↔
      @Formula.Realize _ K₀ (valStructure A₀) _ φ (Sum.elim ![x] c₀) := fun x ↦ by
    let _ := valStructure A₀; let _ := valStructure A
    have h1 := eK₀.map_formula φ (Sum.elim ![x] c₀)
    have h2 : eK₀ ∘ Sum.elim ![x] c₀ = Sum.elim ![(x : K)] c := by
      ext a; rcases a with i | j <;> [fin_cases i; skip] <;> exact heK₀ _
    rw [h2] at h1; exact (hφ x.1).trans h1
  -- Step 2: `ℵ₁`-saturated elementary extension `e : (K₀, A₀) ↪ₑ (K*, A*)`.
  obtain ⟨Ks, _, As, e, hsat⟩ :=
    PaperLib.FirstOrder.ValuedField.exists_aleph1_saturated_valElemEmbedding A₀
  have hVEs : ValElemEquiv A₀ As := by
    let _ := valStructure A₀; let _ := valStructure As
    rw [valElemEquiv_def]; exact e.elementarilyEquivalent
  have hAs_ne : As ≠ ⊤ := hVEs.ne_top_iff.mp fun htop ↦ hw₀A (by
    have : (⟨w₀, hw₀_mem⟩ : K₀) ∈ A₀ := htop ▸ _root_.ValuationSubring.mem_top _
    exact this)
  have hAs_tame : As.IsTame := PaperLib.FirstOrder.ValuedField.ValElemEquiv.isTame hVEs hA₀_tame
  have hAs_div : As.IsDivisibleValueGroup := divisible_valueGroup_of_valElemEquiv hVEs hA₀_div
  let eHom : K₀ →+* Ks := PaperLib.FirstOrder.ValuedField.ringHomOfValElemEmb e
  have heHom_comap : As.comap eHom = A₀ :=
    PaperLib.FirstOrder.ValuedField.comap_ringHomOfValElemEmb e
  let inWs : Ks → Prop := fun x ↦
    @Formula.Realize _ Ks (valStructure As) _ φ (Sum.elim ![x] (e ∘ c₀))
  have hWs_mono : ∀ x y : Ks, inWs x → x ≠ 0 → As.valuation y ≤ As.valuation x → inWs y := by
    let g0 : Fin 1 ⊕ Fin n → Fin n ⊕ Fin 3 := fun
      | Sum.inl _ => Sum.inr (0 : Fin 3) | Sum.inr j => Sum.inl j
    let g1 : Fin 1 ⊕ Fin n → Fin n ⊕ Fin 3 := fun
      | Sum.inl _ => Sum.inr (1 : Fin 3) | Sum.inr j => Sum.inl j
    let φ_x : Language.valuedRing.BoundedFormula (Fin n) 3 :=
      BoundedFormula.relabel (n := 3) (k := 0) g0 φ
    let φ_y : Language.valuedRing.BoundedFormula (Fin n) 3 :=
      BoundedFormula.relabel (n := 3) (k := 0) g1 φ
    let monoF : Language.valuedRing.Formula (Fin n) :=
      ∀' (∀' (∀' (φ_x ⟹ (valPred (ringTerm (&2 : Language.ring.Term (Fin n ⊕ Fin 3))) ⟹
        ((ringTerm (&1 : Language.ring.Term (Fin n ⊕ Fin 3)) ='
          ringTerm ((&2 : Language.ring.Term (Fin n ⊕ Fin 3)) *
            (&0 : Language.ring.Term (Fin n ⊕ Fin 3)))) ⟹ φ_y)))))
    have hrel0 : ∀ {M : Type u} [Language.valuedRing.Structure M] (v : Fin n → M) (x y a : M),
        φ_x.Realize v (Fin.snoc (Fin.snoc (Fin.snoc default x) y) a) ↔
          φ.Realize (Sum.elim ![x] v) := fun v x y a ↦ by
      rw [BoundedFormula.realize_relabel]
      exact Iff.of_eq (congrArg₂ (BoundedFormula.Realize φ)
        (by ext u; rcases u with i | j <;> [fin_cases i; skip] <;> rfl) (Subsingleton.elim _ _))
    have hrel1 : ∀ {M : Type u} [Language.valuedRing.Structure M] (v : Fin n → M) (x y a : M),
        φ_y.Realize v (Fin.snoc (Fin.snoc (Fin.snoc default x) y) a) ↔
          φ.Realize (Sum.elim ![y] v) := fun v x y a ↦ by
      rw [BoundedFormula.realize_relabel]
      exact Iff.of_eq (congrArg₂ (BoundedFormula.Realize φ)
        (by ext u; rcases u with i | j <;> [fin_cases i; skip] <;> rfl) (Subsingleton.elim _ _))
    have hK₀_mono : @Formula.Realize _ K₀ (valStructure A₀) _ monoF c₀ := by
      let _ := valStructure A₀; let _ := FirstOrder.Ring.compatibleRingOfRing K₀
      have _ : Language.valuedRing.ringLHom.IsExpansionOn K₀ := valStructure_isExpansionOn A₀
      simp only [monoF, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        BoundedFormula.realize_bdEqual]
      intro x y a hx ha hmul
      have hxW : x ∈ W₀ := (hφ₀ x).mpr ((hrel0 c₀ x y a).mp hx)
      have haA : a ∈ A₀ := by rw [realize_valPred] at ha; simpa [Fin.snoc] using ha
      have haW : a ∈ W₀ := (le_of_lt hAW) haA
      have hy_eq : y = a * x := by
        simpa [Language.valuedRing.ringLHom.realize_onTerm, FirstOrder.Ring.realize_mul, Fin.snoc]
          using hmul
      exact (hrel1 c₀ x y a).mpr ((hφ₀ y).mp (hy_eq ▸ mul_mem haW hxW))
    have hKs_mono : @Formula.Realize _ Ks (valStructure As) _ monoF (e ∘ c₀) := by
      let _ := valStructure A₀; let _ := valStructure As
      exact (e.map_formula monoF c₀).mpr hK₀_mono
    intro x y hx hx0 hle
    let _ := valStructure As; let _ := FirstOrder.Ring.compatibleRingOfRing Ks
    have _ : Language.valuedRing.ringLHom.IsExpansionOn Ks := valStructure_isExpansionOn As
    simp only [monoF, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_bdEqual] at hKs_mono
    have haA : y / x ∈ As := (As.valuation_le_one_iff (y / x)).mp <| by
      rw [map_div₀]; exact div_le_one_of_le₀ hle zero_le
    exact (hrel1 (e ∘ c₀) x y (y / x)).mp <| hKs_mono x y (y / x)
      ((hrel0 (e ∘ c₀) x y (y / x)).mpr hx)
      (by rw [realize_valPred]; simpa [Fin.snoc] using haA)
      (by simp [Language.valuedRing.ringLHom.realize_onTerm, FirstOrder.Ring.realize_mul,
        Fin.snoc, div_mul_cancel₀ y hx0])
  -- Step 3: Realize the coarsening cut over `e(K₀)` by `x₁ ∈ W*` and `x₂ ∉ W*`.
  let Sin : Set K₀ := { a : K₀ | a ≠ 0 ∧ a ∈ W₀ }
  let Sout : Set K₀ := { b : K₀ | b ∉ W₀ }
  have hSin_lt_Sout : ∀ a ∈ Sin, ∀ b ∈ Sout, A₀.valuation a < A₀.valuation b := fun a ha b hb ↦ by
    by_contra hge
    have hdiv : b / a ∈ A₀ := (A₀.valuation_le_one_iff (b / a)).mp <| by
      rw [map_div₀]; exact div_le_one_of_le₀ (le_of_not_gt hge) zero_le
    have hdivW : b / a ∈ W₀ := (le_of_lt hAW) hdiv
    have hbW : b ∈ W₀ := by
      have := mul_mem hdivW ha.2; rwa [div_mul_cancel₀ b ha.1] at this
    exact hb hbW
  have hSout0 : ∀ b ∈ Sout, b ≠ 0 := fun b hb h0 ↦ hb (h0 ▸ W₀.zero_mem)
  have hw₀_gt1 : 1 < A₀.valuation ⟨w₀, hw₀_mem⟩ :=
    lt_of_not_ge fun hle ↦ hw₀A ((A₀.valuation_le_one_iff ⟨w₀, hw₀_mem⟩).mp hle)
  have hw₀0 : (⟨w₀, hw₀_mem⟩ : K₀) ≠ 0 := fun h0 ↦ hw₀A (by
    have : w₀ = 0 := congrArg Subtype.val h0; exact this ▸ A.zero_mem)
  let yT : Language.ring.Term (K₀ ⊕ Unit) := Term.var (Sum.inr ())
  let cT : K₀ → Language.ring.Term (K₀ ⊕ Unit) := fun a ↦ Term.var (Sum.inl a)
  let φ_cut : Language.valuedRing.Formula (K₀ ⊕ Unit) :=
    φ.relabel (fun | Sum.inl _ => Sum.inr () | Sum.inr j => Sum.inl (c₀ j))
  have hφ_cut_real : ∀ z : Ks,
      @Formula.Realize _ Ks (valStructure As) _ φ_cut (Sum.elim e (fun _ ↦ z)) ↔ inWs z :=
    fun z ↦ by
      let _ := valStructure As; rw [Formula.realize_relabel]
      exact Iff.of_eq (congrArg (Formula.Realize φ) (by
        ext a; rcases a with i | j <;> [fin_cases i; skip] <;> rfl))
  let Φ₁ : (Unit ⊕ Unit) ⊕ (Sin ⊕ Sout) → Language.valuedRing.Formula (K₀ ⊕ Unit) := fun
    | Sum.inl (Sum.inl ()) => ∼(ringTerm (yT.relabel Sum.inl) =' ringTerm 0)
    | Sum.inl (Sum.inr ()) => φ_cut
    | Sum.inr (Sum.inl a) => PaperLib.FirstOrder.ValuedField.valLtForm (cT a.1) yT
    | Sum.inr (Sum.inr b) => PaperLib.FirstOrder.ValuedField.valLtForm yT (cT b.1)
  let Φ₂ : (Unit ⊕ Unit) ⊕ (Sin ⊕ Sout) → Language.valuedRing.Formula (K₀ ⊕ Unit) := fun
    | Sum.inl (Sum.inl ()) => ∼(ringTerm (yT.relabel Sum.inl) =' ringTerm 0)
    | Sum.inl (Sum.inr ()) => ∼φ_cut
    | Sum.inr (Sum.inl a) => PaperLib.FirstOrder.ValuedField.valLtForm (cT a.1) yT
    | Sum.inr (Sum.inr b) => PaperLib.FirstOrder.ValuedField.valLtForm yT (cT b.1)
  have he_val_lt : ∀ a b : K₀, A₀.valuation a < A₀.valuation b ↔
      As.valuation (e a) < As.valuation (e b) := fun a b ↦ by
    rw [← PaperLib.FirstOrder.ValuedField.ringHomOfValElemEmb_apply e a,
      ← PaperLib.FirstOrder.ValuedField.ringHomOfValElemEmb_apply e b]
    exact PaperLib.ValuationSubring.valuation_lt_iff_of_comap_eq heHom_comap
  have he_ne0 : ∀ a : K₀, a ≠ 0 → e a ≠ 0 := fun a ha ↦ by
    rw [← PaperLib.FirstOrder.ValuedField.ringHomOfValElemEmb_apply e a]
    exact (map_ne_zero eHom).mpr ha
  obtain ⟨x₁, hx₁⟩ := PaperLib.FirstOrder.ValuedField.exists_realize_of_finset_sat hsat e Φ₁
    fun s ↦ by
      let slo : Finset K₀ := insert (1 : K₀) (s.biUnion fun o ↦ match o with
        | Sum.inr (Sum.inl a) => {a.1} | _ => ∅)
      have hslo_in : ∀ a ∈ slo, a ∈ Sin := fun a ha ↦ by
        rcases Finset.mem_insert.mp ha with rfl | hmem
        · exact ⟨one_ne_zero, W₀.one_mem⟩
        · rcases Finset.mem_biUnion.mp hmem with ⟨(_ | _) | (a' | _), _, h⟩
          any_goals exact (Finset.notMem_empty _ h).elim
          exact (Finset.mem_singleton.mp h) ▸ a'.2
      obtain ⟨a₀, ha₀_mem, ha₀_max⟩ :=
        slo.exists_max_image A₀.valuation (Finset.insert_nonempty _ _)
      have ha₀_in : a₀ ∈ Sin := hslo_in a₀ ha₀_mem
      let w : K₀ := a₀ * ⟨w₀, hw₀_mem⟩
      have hw0 : w ≠ 0 := mul_ne_zero ha₀_in.1 hw₀0
      have hwW : w ∈ W₀ := mul_mem ha₀_in.2 hw₀W
      refine ⟨e w, fun o ho ↦ ?_⟩
      rcases o with (_ | _) | (a | b)
      · let _ := valStructure As; let _ := FirstOrder.Ring.compatibleRingOfRing Ks
        have _ : Language.valuedRing.ringLHom.IsExpansionOn Ks := valStructure_isExpansionOn As
        simpa [Φ₁, Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
          Language.valuedRing.ringLHom.realize_onTerm, FirstOrder.Ring.realize_zero, yT]
          using he_ne0 w hw0
      · rw [hφ_cut_real]
        let _ := valStructure A₀; let _ := valStructure As
        have h1 := (e.map_formula φ (Sum.elim ![w] c₀)).mpr ((hφ₀ w).mp hwW)
        exact (Iff.of_eq (congrArg (Formula.Realize φ) (by
          ext u; rcases u with i | j <;> [fin_cases i; skip] <;> rfl))).mpr h1
      · rw [PaperLib.FirstOrder.ValuedField.realize_valLtForm As (cT a.1) yT
            (Sum.elim e (fun _ ↦ e w)) (by simpa [yT] using he_ne0 w hw0)]
        have hlt : A₀.valuation a.1 < A₀.valuation w := lt_of_le_of_lt
          (ha₀_max a.1 (Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨Sum.inr (Sum.inl a), ho, Finset.mem_singleton_self a.1⟩)))
          (by
            rw [map_mul]
            exact lt_mul_of_one_lt_right
              (zero_lt_iff.mpr ((A₀.valuation.ne_zero_iff).mpr ha₀_in.1)) hw₀_gt1)
        simpa [cT, yT] using (he_val_lt a.1 w).mp hlt
      · rw [PaperLib.FirstOrder.ValuedField.realize_valLtForm As yT (cT b.1)
            (Sum.elim e (fun _ ↦ e w)) (by simpa [cT] using he_ne0 b.1 (hSout0 b.1 b.2))]
        simpa [cT, yT] using (he_val_lt w b.1).mp (hSin_lt_Sout w ⟨hw0, hwW⟩ b.1 b.2)
  obtain ⟨x₂, hx₂⟩ := PaperLib.FirstOrder.ValuedField.exists_realize_of_finset_sat hsat e Φ₂
    fun s ↦ by
      let shi : Finset K₀ := s.biUnion fun o ↦ match o with
        | Sum.inr (Sum.inr b) => {b.1} | _ => ∅
      have hshi_out : ∀ b ∈ shi, b ∈ Sout := fun b hb ↦ by
        rcases Finset.mem_biUnion.mp hb with ⟨(_ | _) | (_ | b'), _, h⟩
        any_goals exact (Finset.notMem_empty _ h).elim
        exact (Finset.mem_singleton.mp h) ▸ b'.2
      obtain ⟨w, hw_out, hw_lt⟩ : ∃ w : K₀, w ∈ Sout ∧
          ∀ b ∈ shi, A₀.valuation w < A₀.valuation b := by
        rcases shi.eq_empty_or_nonempty with hemp | hne
        · exact ⟨⟨z₀, hz₀_mem⟩, hz₀W, by simp [hemp]⟩
        · obtain ⟨b₀, hb₀_mem, hb₀_min⟩ := shi.exists_min_image A₀.valuation hne
          have hb₀_out : b₀ ∈ Sout := hshi_out b₀ hb₀_mem
          have hb₀0 : b₀ ≠ 0 := hSout0 b₀ hb₀_out
          obtain ⟨u, hu⟩ := hA₀_div 2 (by decide)
            (Units.mk0 (A₀.valuation b₀) ((A₀.valuation.ne_zero_iff).mpr hb₀0))
          obtain ⟨w, hw⟩ := A₀.valuation_surjective (u : A₀.ValueGroup)
          have hw0 : w ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hw, h0, map_zero])
          have hw_sq : A₀.valuation (w * w) = A₀.valuation b₀ := by
            rw [← sq, map_pow, hw, ← Units.val_pow_eq_pow_val, hu, Units.val_mk0]
          have hw_out : w ∈ Sout := fun hwW ↦ by
            have hww : w * w ∈ W₀ := mul_mem hwW hwW
            have hdiv : b₀ / (w * w) ∈ A₀ := (A₀.valuation_le_one_iff _).mp <| by
              rw [map_div₀, hw_sq, div_self ((A₀.valuation.ne_zero_iff).mpr hb₀0)]
            have hdivW : b₀ / (w * w) ∈ W₀ := (le_of_lt hAW) hdiv
            have hb₀W : b₀ ∈ W₀ := by
              have := mul_mem hdivW hww; rwa [div_mul_cancel₀ b₀ (mul_ne_zero hw0 hw0)] at this
            exact hb₀_out hb₀W
          have hb₀_gt1 : 1 < A₀.valuation b₀ := by
            simpa [map_one] using hSin_lt_Sout 1 ⟨one_ne_zero, W₀.one_mem⟩ b₀ hb₀_out
          have hw_gt1 : 1 < A₀.valuation w := by
            by_contra hle
            have h1 : A₀.valuation w ^ 2 ≤ 1 := by
              rw [sq]; exact mul_le_one' (not_lt.mp hle) (not_lt.mp hle)
            rw [← map_pow, sq, hw_sq] at h1
            exact not_lt_of_ge h1 hb₀_gt1
          refine ⟨w, hw_out, fun b hb ↦ lt_of_lt_of_le ?_ (hb₀_min b hb)⟩
          rw [← hw_sq, map_mul]
          exact lt_mul_of_one_lt_right (zero_lt_one.trans hw_gt1) hw_gt1
      have hw0 : w ≠ 0 := hSout0 w hw_out
      refine ⟨e w, fun o ho ↦ ?_⟩
      rcases o with (_ | _) | (a | b)
      · let _ := valStructure As; let _ := FirstOrder.Ring.compatibleRingOfRing Ks
        have _ : Language.valuedRing.ringLHom.IsExpansionOn Ks := valStructure_isExpansionOn As
        simpa [Φ₂, Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
          Language.valuedRing.ringLHom.realize_onTerm, FirstOrder.Ring.realize_zero, yT]
          using he_ne0 w hw0
      · change ¬ @Formula.Realize _ Ks (valStructure As) _ φ_cut (Sum.elim e (fun _ ↦ e w))
        rw [hφ_cut_real]
        intro hW
        let _ := valStructure A₀; let _ := valStructure As
        have hW' : φ.Realize (e ∘ Sum.elim ![w] c₀) :=
          (Iff.of_eq (congrArg (Formula.Realize φ) (by
            ext u; rcases u with i | j <;> [fin_cases i; skip] <;> rfl))).mp hW
        exact hw_out ((hφ₀ w).mpr ((e.map_formula φ (Sum.elim ![w] c₀)).mp hW'))
      · rw [PaperLib.FirstOrder.ValuedField.realize_valLtForm As (cT a.1) yT
            (Sum.elim e (fun _ ↦ e w)) (by simpa [yT] using he_ne0 w hw0)]
        simpa [cT, yT] using (he_val_lt a.1 w).mp (hSin_lt_Sout a.1 a.2 w hw_out)
      · rw [PaperLib.FirstOrder.ValuedField.realize_valLtForm As yT (cT b.1)
            (Sum.elim e (fun _ ↦ e w)) (by simpa [cT] using he_ne0 b.1 (hSout0 b.1 b.2))]
        simpa [cT, yT] using (he_val_lt w b.1).mp (hw_lt b.1
          (Finset.mem_biUnion.mpr ⟨Sum.inr (Sum.inr b), ho, Finset.mem_singleton_self b.1⟩))
  have hx₁0 : x₁ ≠ 0 := by
    let _ := valStructure As; let _ := FirstOrder.Ring.compatibleRingOfRing Ks
    have _ : Language.valuedRing.ringLHom.IsExpansionOn Ks := valStructure_isExpansionOn As
    have h := hx₁ (Sum.inl (Sum.inl ()))
    simpa [Φ₁, Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      Language.valuedRing.ringLHom.realize_onTerm, FirstOrder.Ring.realize_zero, yT] using h
  have hx₁W : inWs x₁ := (hφ_cut_real x₁).mp (hx₁ (Sum.inl (Sum.inr ())))
  have hx₂0 : x₂ ≠ 0 := by
    let _ := valStructure As; let _ := FirstOrder.Ring.compatibleRingOfRing Ks
    have _ : Language.valuedRing.ringLHom.IsExpansionOn Ks := valStructure_isExpansionOn As
    have h := hx₂ (Sum.inl (Sum.inl ()))
    simpa [Φ₂, Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      Language.valuedRing.ringLHom.realize_onTerm, FirstOrder.Ring.realize_zero, yT] using h
  have hx₂_notW : ¬ inWs x₂ := fun h ↦ hx₂ (Sum.inl (Sum.inr ())) ((hφ_cut_real x₂).mpr h)
  -- Step 4: Embed countable `E₁ ≺ (K*, A*)` containing `e(K₀) ∪ {x₁}` over `e(K₀)`
  -- sending `v(x₁) ↦ v(x₂)`.
  let K₀_img : Subfield Ks := eHom.fieldRange
  have _ : Countable K₀_img := Function.Surjective.countable
    (f := fun a : K₀ ↦ (⟨eHom a, ⟨a, rfl⟩⟩ : K₀_img)) (fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩)
  have _ : Countable ((K₀_img : Set Ks) ∪ {x₁} : Set Ks) :=
    (Set.Countable.union (Set.to_countable (K₀_img : Set Ks))
      (Set.countable_singleton x₁)).to_subtype
  obtain ⟨E₁, hE₁_cnt, hE₁_sub, eE₁, _⟩ :=
    PaperLib.FirstOrder.ValuedField.exists_countable_valElemSub hAs_ne ((K₀_img : Set Ks) ∪ {x₁})
  let AE₁ : ValuationSubring E₁ := As.comap E₁.subtype
  have hVE₁ : ValElemEquiv AE₁ As := by
    let _ := valStructure AE₁; let _ := valStructure As
    rw [valElemEquiv_def]; exact eE₁.elementarilyEquivalent
  have hAE₁_tame : AE₁.IsTame :=
    PaperLib.FirstOrder.ValuedField.ValElemEquiv.isTame (ValElemEquiv.symm hVE₁) hAs_tame
  have hAE₁_div : AE₁.IsDivisibleValueGroup :=
    divisible_valueGroup_of_valElemEquiv hVE₁.symm hAs_div
  have hx₁E₁ : x₁ ∈ E₁ := hE₁_sub (Or.inr rfl)
  let x₁E : E₁ := ⟨x₁, hx₁E₁⟩
  have hx₁E0 : x₁E ≠ 0 := fun h0 ↦ hx₁0 (congrArg Subtype.val h0)
  let ιK : K₀ →+* E₁ := eHom.codRestrict E₁ fun a ↦ hE₁_sub (Or.inl ⟨a, rfl⟩)
  have hιK : AE₁.comap ιK = A₀ := by rw [_root_.ValuationSubring.comap_comap]; exact heHom_comap
  obtain ⟨gK, gL, H₀, f₀, hH₀_eq, _, _, hgK_at, hgL_at, hH₀_div, hf₀_emb, hf₀_at⟩ :=
    PaperLib.FirstOrder.ValuedField.exists_valGroup_sub_map hA₀_div ιK hιK eHom heHom_comap
  let g₁ : AE₁.ValueGroupˣ := Units.mk0 (AE₁.valuation x₁E) ((AE₁.valuation.ne_zero_iff).mpr hx₁E0)
  let d₂ : As.ValueGroupˣ := Units.mk0 (As.valuation x₂) ((As.valuation.ne_zero_iff).mpr hx₂0)
  have hcut_a : ∀ a : K₀, a ≠ 0 →
      (As.valuation (e a) < As.valuation x₁ ↔ a ∈ W₀) ∧
      (As.valuation x₁ < As.valuation (e a) ↔ a ∉ W₀) ∧
      (As.valuation (e a) < As.valuation x₂ ↔ a ∈ W₀) ∧
      (As.valuation x₂ < As.valuation (e a) ↔ a ∉ W₀) := fun a ha0 ↦ by
    have hlt1 : a ∈ W₀ → As.valuation (e a) < As.valuation x₁ := fun haW ↦ by
      have h := (PaperLib.FirstOrder.ValuedField.realize_valLtForm As (cT a) yT
        (Sum.elim e (fun _ ↦ x₁)) (by simpa [yT] using hx₁0)).mp
        (hx₁ (Sum.inr (Sum.inl ⟨a, ha0, haW⟩)))
      simpa [cT, yT] using h
    have hgt1 : a ∉ W₀ → As.valuation x₁ < As.valuation (e a) := fun haW ↦ by
      have h := (PaperLib.FirstOrder.ValuedField.realize_valLtForm As yT (cT a)
        (Sum.elim e (fun _ ↦ x₁)) (by simpa [cT] using he_ne0 a ha0)).mp
        (hx₁ (Sum.inr (Sum.inr ⟨a, haW⟩)))
      simpa [cT, yT] using h
    have hlt2 : a ∈ W₀ → As.valuation (e a) < As.valuation x₂ := fun haW ↦ by
      have h := (PaperLib.FirstOrder.ValuedField.realize_valLtForm As (cT a) yT
        (Sum.elim e (fun _ ↦ x₂)) (by simpa [yT] using hx₂0)).mp
        (hx₂ (Sum.inr (Sum.inl ⟨a, ha0, haW⟩)))
      simpa [cT, yT] using h
    have hgt2 : a ∉ W₀ → As.valuation x₂ < As.valuation (e a) := fun haW ↦ by
      have h := (PaperLib.FirstOrder.ValuedField.realize_valLtForm As yT (cT a)
        (Sum.elim e (fun _ ↦ x₂)) (by simpa [cT] using he_ne0 a ha0)).mp
        (hx₂ (Sum.inr (Sum.inr ⟨a, haW⟩)))
      simpa [cT, yT] using h
    refine ⟨⟨fun h ↦ by_contra fun hnW ↦ lt_asymm h (hgt1 hnW), hlt1⟩,
      ⟨fun h haW ↦ lt_asymm h (hlt1 haW), hgt1⟩,
      ⟨fun h ↦ by_contra fun hnW ↦ lt_asymm h (hgt2 hnW), hlt2⟩,
      ⟨fun h haW ↦ lt_asymm h (hlt2 haW), hgt2⟩⟩
  have hE₁_lt : ∀ a : K₀, (ha0 : a ≠ 0) →
      (gK (Units.mk0 (A₀.valuation a) ((A₀.valuation.ne_zero_iff).mpr ha0)) < g₁ ↔
        As.valuation (e a) < As.valuation x₁) ∧
      (g₁ < gK (Units.mk0 (A₀.valuation a) ((A₀.valuation.ne_zero_iff).mpr ha0)) ↔
        As.valuation x₁ < As.valuation (e a)) := fun a ha0 ↦ by
    rw [hgK_at a ha0]
    have hsub_a : E₁.subtype (ιK a) = e a :=
      PaperLib.FirstOrder.ValuedField.ringHomOfValElemEmb_apply e a
    constructor
    · rw [← Units.val_lt_val, Units.val_mk0, Units.val_mk0]
      simpa [hsub_a] using PaperLib.ValuationSubring.valuation_lt_iff_of_comap_eq
        (rfl : As.comap E₁.subtype = AE₁) (x := ιK a) (y := x₁E)
    · rw [← Units.val_lt_val, Units.val_mk0, Units.val_mk0]
      simpa [hsub_a] using PaperLib.ValuationSubring.valuation_lt_iff_of_comap_eq
        (rfl : As.comap E₁.subtype = AE₁) (x := x₁E) (y := ιK a)
  have hg₁_not : g₁ ∉ H₀ := fun hmem ↦ by
    have hmem' : g₁ ∈ gK.range := hH₀_eq ▸ hmem
    obtain ⟨u, hu⟩ := hmem'
    obtain ⟨a, ha⟩ := A₀.valuation_surjective (u : A₀.ValueGroup)
    have ha0 : a ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← ha, h0, map_zero])
    have hu_eq : u = Units.mk0 (A₀.valuation a) ((A₀.valuation.ne_zero_iff).mpr ha0) :=
      Units.ext ha.symm
    rw [hu_eq] at hu
    have hval_eq : As.valuation (e a) = As.valuation x₁ := by
      have h1 := PaperLib.ValuationSubring.valuation_eq_iff_of_comap_eq
        (rfl : As.comap E₁.subtype = AE₁) (x := ιK a) (y := x₁E)
      have h2 := h1.mp (congrArg Units.val ((hgK_at a ha0).symm.trans hu))
      have hsub_a : E₁.subtype (ιK a) = e a :=
        PaperLib.FirstOrder.ValuedField.ringHomOfValElemEmb_apply e a
      simpa [hsub_a] using h2
    by_cases haW : a ∈ W₀
    · exact ne_of_lt ((hcut_a a ha0).1.mpr haW) hval_eq
    · exact ne_of_lt ((hcut_a a ha0).2.1.mpr haW) hval_eq.symm
  have hcut_lt : ∀ h : H₀, (h : AE₁.ValueGroupˣ) < g₁ → f₀ h < d₂ := fun h hlt ↦ by
    have hmem' : h.1 ∈ gK.range := hH₀_eq ▸ h.2
    obtain ⟨u, hu⟩ := hmem'
    change gK u = h.1 at hu
    obtain ⟨a, ha⟩ := A₀.valuation_surjective (u : A₀.ValueGroup)
    have ha0 : a ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← ha, h0, map_zero])
    have hu_eq : u = Units.mk0 (A₀.valuation a) ((A₀.valuation.ne_zero_iff).mpr ha0) :=
      Units.ext ha.symm
    have hlt1 : As.valuation (e a) < As.valuation x₁ :=
      (hE₁_lt a ha0).1.mp (by rwa [← hu_eq, hu])
    have hlt2 : As.valuation (e a) < As.valuation x₂ :=
      (hcut_a a ha0).2.2.1.mpr ((hcut_a a ha0).1.mp hlt1)
    have hf0_eq : f₀ h = gL u := by
      have hmem'' : gK u ∈ H₀ := hu ▸ h.2
      rw [show h = ⟨gK u, hmem''⟩ from Subtype.ext hu.symm, hf₀_at u hmem'']
    rw [hf0_eq, hu_eq, hgL_at a ha0, ← Units.val_lt_val, Units.val_mk0, Units.val_mk0,
      PaperLib.FirstOrder.ValuedField.ringHomOfValElemEmb_apply e a]
    exact hlt2
  have hcut_gt : ∀ h : H₀, g₁ < (h : AE₁.ValueGroupˣ) → d₂ < f₀ h := fun h hgt ↦ by
    have hmem' : h.1 ∈ gK.range := hH₀_eq ▸ h.2
    obtain ⟨u, hu⟩ := hmem'
    change gK u = h.1 at hu
    obtain ⟨a, ha⟩ := A₀.valuation_surjective (u : A₀.ValueGroup)
    have ha0 : a ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← ha, h0, map_zero])
    have hu_eq : u = Units.mk0 (A₀.valuation a) ((A₀.valuation.ne_zero_iff).mpr ha0) :=
      Units.ext ha.symm
    have hgt1 : As.valuation x₁ < As.valuation (e a) :=
      (hE₁_lt a ha0).2.mp (by rwa [← hu_eq, hu])
    have hgt2 : As.valuation x₂ < As.valuation (e a) :=
      (hcut_a a ha0).2.2.2.mpr ((hcut_a a ha0).2.1.mp hgt1)
    have hf0_eq : f₀ h = gL u := by
      have hmem'' : gK u ∈ H₀ := hu ▸ h.2
      rw [show h = ⟨gK u, hmem''⟩ from Subtype.ext hu.symm, hf₀_at u hmem'']
    rw [hf0_eq, hu_eq, hgL_at a ha0, ← Units.val_lt_val, Units.val_mk0, Units.val_mk0,
      PaperLib.FirstOrder.ValuedField.ringHomOfValElemEmb_apply e a]
    exact hgt2
  obtain ⟨H₁, hH₀H₁, f₁, hH₁_div, hf₁_emb, hf₁_ext, hg₁_mem, hf₁_g₁⟩ :=
    PaperLib.FirstOrder.ValuedField.exists_divisible_subgroup_step
      hAE₁_div hAs_div
      H₀ hH₀_div f₀ hf₀_emb hg₁_not hcut_lt hcut_gt
  have _ : Countable AE₁.ValueGroupˣ := by
    have hsurj : Function.Surjective (fun x : { x : E₁ // x ≠ 0 } ↦
        Units.mk0 (AE₁.valuation x.1) ((AE₁.valuation.ne_zero_iff).mpr x.2)) := fun u ↦ by
      obtain ⟨x, hx⟩ := AE₁.valuation_surjective (u : AE₁.ValueGroup)
      exact ⟨⟨x, fun h0 ↦ u.ne_zero (by rw [← hx, h0, map_zero])⟩, Units.ext hx⟩
    exact Function.Surjective.countable hsurj
  obtain ⟨ρ, hρ_emb, hρ_ext⟩ :=
    PaperLib.FirstOrder.ValuedField.exists_valueGroup_orderEmb_extend
      hAE₁_div hsat hAs_ne hAs_div H₁ hH₁_div f₁ hf₁_emb
  have hρ_compat : ∀ (a : K₀) (ha : a ≠ 0),
      ρ (Units.mk0 (AE₁.valuation (ιK a))
        ((AE₁.valuation.ne_zero_iff).mpr ((map_ne_zero ιK).mpr ha))) =
      Units.mk0 (As.valuation (eHom a))
        ((As.valuation.ne_zero_iff).mpr ((map_ne_zero eHom).mpr ha)) := fun a ha ↦ by
    let u : A₀.ValueGroupˣ := Units.mk0 (A₀.valuation a) ((A₀.valuation.ne_zero_iff).mpr ha)
    have hmem : gK u ∈ H₀ := hH₀_eq.symm ▸ ⟨u, rfl⟩
    rw [← hgK_at a ha, hρ_ext ⟨gK u, hH₀H₁ hmem⟩, hf₁_ext ⟨gK u, hmem⟩, hf₀_at u hmem, hgL_at a ha]
  let σ : ResidueField AE₁ →+* ResidueField As :=
    PaperLib.FirstOrder.ValuedField.residueSubfieldMap As E₁
  have hσ_compat : ∀ a : A₀,
      σ (residue AE₁ ⟨ιK a, (SetLike.ext_iff.mp hιK a.1).mpr a.2⟩) =
        residue As ⟨eHom a, (SetLike.ext_iff.mp heHom_comap a.1).mpr a.2⟩ := fun a ↦
    PaperLib.FirstOrder.ValuedField.residueSubfieldMap_residue As E₁
      ⟨ιK a, (SetLike.ext_iff.mp hιK a.1).mpr a.2⟩
  obtain ⟨φ₁, hφ₁_comap, hφ₁_K₀, hφ₁_val, hφ₁_res⟩ :=
    PaperLib.FirstOrder.ValuedField.exists_valEmbedding_of_isTame_saturated
      hA₀_tame hA₀_div hAE₁_tame hAs_tame hsat ιK hιK eHom heHom_comap
      ρ hρ_emb hρ_compat σ hσ_compat
  let F₁ : Subfield Ks := φ₁.fieldRange
  let f₁_eq : E₁ ≃+* F₁ := RingEquiv.ofBijective
    (φ₁.codRestrict F₁ fun x ↦ ⟨x, rfl⟩)
    ⟨fun x y h ↦ φ₁.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have hf₁_val : (As.comap F₁.subtype).comap f₁_eq.toRingHom = AE₁ := by
    rw [_root_.ValuationSubring.comap_comap]; exact hφ₁_comap
  let t₁ : PaperLib.FirstOrder.ValuedField.TameBF As As :=
    { E := E₁, F := F₁, f := f₁_eq, cnt := hE₁_cnt, tameE := hAE₁_tame, divE := hAE₁_div
      val := hf₁_val
      resElem := fun ψ ↦ by
        let _ := PaperLib.FirstOrder.ValuedField.RStr (ResidueField As)
        have h1 : ∀ a : AE₁, residue As ⟨(f₁_eq a.1 : Ks),
            (SetLike.ext_iff.mp hf₁_val a.1).mpr a.2⟩ = residue As ⟨a.1.1, a.2⟩ := fun a ↦
          (hφ₁_res a).trans (PaperLib.FirstOrder.ValuedField.residueSubfieldMap_residue As E₁ a)
        exact iff_of_eq (congrArg (Formula.Realize ψ) (funext fun a ↦ (h1 a).symm)) }
  -- Step 5: Back-and-forth partial elementarity transfers `φ(x₁, e ∘ c₀)` to `φ(φ₁(x₁), e ∘ c₀)`.
  let φ_bd : Language.valuedRing.BoundedFormula Empty (n + 1) :=
    BoundedFormula.relabel (n := n + 1) (k := 0) (fun a : Fin 1 ⊕ Fin n ↦ match a with
      | Sum.inl _ => Sum.inr (0 : Fin (n + 1))
      | Sum.inr j => Sum.inr j.succ) φ
  let xs : Fin (n + 1) → E₁ := Fin.cons x₁E (fun j ↦ ιK (c₀ j))
  have hbf := PaperLib.FirstOrder.ValuedField.tameBF_realize_boundedFormula
    hAs_ne hAs_ne hAs_tame hAs_tame hAs_div hAs_div hsat hsat φ_bd t₁ xs
  have hLHS : @BoundedFormula.Realize _ Ks (valStructure As) _ _ φ_bd Empty.elim
      (fun i ↦ (xs i : Ks)) ↔ inWs x₁ := by
    let _ := valStructure As
    rw [BoundedFormula.realize_relabel]
    exact Iff.of_eq (congrArg₂ (BoundedFormula.Realize φ) (by
      ext a; rcases a with i | j
      · fin_cases i; rfl
      · exact PaperLib.FirstOrder.ValuedField.ringHomOfValElemEmb_apply e (c₀ j))
      (Subsingleton.elim _ _))
  have hRHS : @BoundedFormula.Realize _ Ks (valStructure As) _ _ φ_bd Empty.elim
      (fun i ↦ (t₁.f (xs i) : Ks)) ↔ inWs (φ₁ x₁E) := by
    let _ := valStructure As
    rw [BoundedFormula.realize_relabel]
    exact Iff.of_eq (congrArg₂ (BoundedFormula.Realize φ) (by
      ext a; rcases a with i | j
      · fin_cases i; rfl
      · exact (hφ₁_K₀ (c₀ j)).trans
          (PaperLib.FirstOrder.ValuedField.ringHomOfValElemEmb_apply e (c₀ j)))
      (Subsingleton.elim _ _))
  have hφ₁x₁_W : inWs (φ₁ x₁E) := hRHS.mp (hbf.mp (hLHS.mpr hx₁W))
  have hval_eq : As.valuation (φ₁ x₁E) = As.valuation x₂ := by
    have h1 := congrArg Units.val (hφ₁_val x₁E hx₁E0)
    have h2 : ρ g₁ = d₂ := (hρ_ext ⟨g₁, hg₁_mem⟩).trans hf₁_g₁
    simpa [g₁, d₂, h2] using h1
  exact hx₂_notW (hWs_mono (φ₁ x₁E) x₂ hφ₁x₁_W ((map_ne_zero φ₁).mpr hx₁E0) hval_eq.symm.le)

/-- In a tame valued field `(K, A)` with divisible value group, no proper nontrivial coarsening `W`
(`A < W` and `W ≠ ⊤`) is $\mathcal{L}_{\mathrm{ring}}$-definable (even with parameters) in `K`. -/
@[megatheorem_corollary]
theorem not_isRingDefinable_coarsening_of_isTame_divisible {K : Type u} [_root_.Field K]
    {A W : ValuationSubring K} (hA_tame : A.IsTame) (hA_div : A.IsDivisibleValueGroup)
    (hAW : A < W) (hW_top : W ≠ ⊤) :
    ¬ W.IsRingDefinable :=
  fun hDef ↦ not_isValDefinable_coarsening_of_isTame_divisible hA_tame hA_div hAW hW_top
    (hDef.isValDefinable A)

end PaperLib.ValuationSubring

namespace PaperLib

section NonVacuityWitnesses

private lemma hahnSeries_rat_isTame (k : Type) [_root_.Field k] [CharZero k] [PerfectField k] :
    (HahnSeries.valuation ℚ k).valuationSubring.IsTame :=
  HahnSeries.isTame_valuationSubring ℚ k fun p hp hchar ↦ by
    let _ := hchar
    exact absurd (CharP.cast_eq_zero k p) (Nat.cast_ne_zero.mpr hp.ne_zero)

/- Joint non-vacuity witness for
`PaperLib.FirstOrder.ValuedField.exists_valEmbedding_of_isTame_saturated` on a countable elementary
subfield of `ℚ((ℚ))` into an `ℵ₁`-saturated elementary extension of `ℚ((ℚ))` over `(ℚ, ⊤)`,
proved under standard Lean axioms. -/
example :
    ∃ (K L : Type) (_ : _root_.Field K) (_ : _root_.Field L)
      (A : ValuationSubring K) (B : ValuationSubring L) (_ : Countable K),
      (⊤ : ValuationSubring ℚ).IsTame ∧
      (⊤ : ValuationSubring ℚ).IsDivisibleValueGroup ∧
      A.IsTame ∧ B.IsTame ∧
      @Language.IsLambdaSaturated Language.valuedRing L (valStructure B) (Order.succ ℵ₀) := by
  let A₀ := (HahnSeries.valuation ℚ ℚ).valuationSubring
  obtain ⟨L, _, B, hA₀B, hsatB⟩ :=
    PaperLib.FirstOrder.ValuedField.exists_aleph1_saturated_valElemEquiv A₀
  obtain ⟨K, hK_cnt, _, eK, _⟩ := PaperLib.FirstOrder.ValuedField.exists_countable_valElemSub
    (HahnSeries.ne_top_valuationSubring_of_nontrivial ℚ ℚ) (∅ : Set (HahnSeries ℚ ℚ))
  let A : ValuationSubring K := A₀.comap K.subtype
  have hVE : ValElemEquiv A A₀ := by
    let _ := valStructure A; let _ := valStructure A₀
    rw [valElemEquiv_def]; exact eK.elementarilyEquivalent
  have hQ_tame : (⊤ : ValuationSubring ℚ).IsTame :=
    ⟨inferInstance, _root_.ValuationSubring.isDefectless_top (K := ℚ),
      PerfectField.of_ringEquiv
        (PaperLib.FirstOrder.ValuedField.residueFieldTopRingEquiv ℚ).symm,
      fun p hp _ ↦ (PaperLib.ValuationSubring.isDivisibleValueGroup_top ℚ).isPDivisibleValueGroup
        hp.ne_zero⟩
  exact ⟨K, L, inferInstance, inferInstance, A, B, hK_cnt, hQ_tame,
    PaperLib.ValuationSubring.isDivisibleValueGroup_top ℚ,
    PaperLib.FirstOrder.ValuedField.ValElemEquiv.isTame (ValElemEquiv.symm hVE)
      HahnSeries.isTame_valuationSubring_rat_rat,
    PaperLib.FirstOrder.ValuedField.ValElemEquiv.isTame hA₀B
      HahnSeries.isTame_valuationSubring_rat_rat, hsatB⟩

/- Joint non-vacuity witness for
`PaperLib.FirstOrder.ValuedField.valElemEquiv_of_isTame_divisible_equalChar` on the two
non-isomorphic fields `ℚ((AlgebraicClosure ℚ))` and `ℚ((AlgebraicClosure (ℚ((ℚ)))))`,
proved under standard Lean axioms. -/
example :
    let K := HahnSeries ℚ (AlgebraicClosure ℚ)
    let L := HahnSeries ℚ (AlgebraicClosure (HahnSeries ℚ ℚ))
    let A := (HahnSeries.valuation ℚ (AlgebraicClosure ℚ)).valuationSubring
    let B := (HahnSeries.valuation ℚ (AlgebraicClosure (HahnSeries ℚ ℚ))).valuationSubring
    A ≠ ⊤ ∧ B ≠ ⊤ ∧ A.IsTame ∧ B.IsTame ∧
      A.IsDivisibleValueGroup ∧ B.IsDivisibleValueGroup ∧
      ringChar K = ringChar (ResidueField A) ∧
      ringChar L = ringChar (ResidueField B) ∧
      RingElemEquiv (ResidueField A) (ResidueField B) := by
  let k₁ := AlgebraicClosure ℚ
  let k₂ := AlgebraicClosure (HahnSeries ℚ ℚ)
  let K := HahnSeries ℚ k₁
  let L := HahnSeries ℚ k₂
  let A := (HahnSeries.valuation ℚ k₁).valuationSubring
  let B := (HahnSeries.valuation ℚ k₂).valuationSubring
  have _ : CharZero (HahnSeries ℚ ℚ) :=
    (RingHom.charZero_iff (HahnSeries.C : ℚ →+* HahnSeries ℚ ℚ).injective).mp inferInstance
  have _ : CharZero k₂ :=
    (RingHom.charZero_iff (algebraMap (HahnSeries ℚ ℚ) k₂).injective).mp inferInstance
  have _ : CharZero K := (RingHom.charZero_iff (HahnSeries.C : k₁ →+* K).injective).mp inferInstance
  have _ : CharZero L := (RingHom.charZero_iff (HahnSeries.C : k₂ →+* L).injective).mp inferInstance
  have _ : DivisibleBy ℚ ℕ :=
    ⟨fun q n ↦ q / n, fun q ↦ by simp, fun {n} q hn ↦ by
      rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]⟩
  let eA := HahnSeries.residueFieldValuationSubringEquiv ℚ k₁
  let eB := HahnSeries.residueFieldValuationSubringEquiv ℚ k₂
  have _ : CharZero (ResidueField A) :=
    (RingHom.charZero_iff eA.symm.toRingHom.injective).mp inferInstance
  have _ : CharZero (ResidueField B) :=
    (RingHom.charZero_iff eB.symm.toRingHom.injective).mp inferInstance
  have _ : IsAlgClosed (ResidueField A) := IsAlgClosed.of_ringEquiv k₁ (ResidueField A) eA.symm
  have _ : IsAlgClosed (ResidueField B) := IsAlgClosed.of_ringEquiv k₂ (ResidueField B) eB.symm
  exact ⟨HahnSeries.ne_top_valuationSubring_of_nontrivial ℚ k₁,
    HahnSeries.ne_top_valuationSubring_of_nontrivial ℚ k₂,
    hahnSeries_rat_isTame k₁, hahnSeries_rat_isTame k₂,
    HahnSeries.isDivisibleValueGroup_valuationSubring ℚ k₁,
    HahnSeries.isDivisibleValueGroup_valuationSubring ℚ k₂,
    ringChar.eq_zero.trans ringChar.eq_zero.symm,
    ringChar.eq_zero.trans ringChar.eq_zero.symm,
    RingElemEquiv.of_isAlgClosed_same_char 0⟩

/- Joint non-vacuity witness for
`PaperLib.ValuationSubring.not_isValDefinable_coarsening_of_isTame_divisible` via the composite
valuation on `HahnSeries ℚ (HahnSeries ℚ ℚ)`, proved under standard Lean axioms. -/
example :
    ∃ (K : Type) (_ : _root_.Field K) (A W : ValuationSubring K),
      A.IsTame ∧ A.IsDivisibleValueGroup ∧ A < W ∧ W ≠ ⊤ := by
  let k := HahnSeries ℚ ℚ
  let K := HahnSeries ℚ k
  let W : ValuationSubring K := (HahnSeries.valuation ℚ k).valuationSubring
  let B₀ : ValuationSubring k := (HahnSeries.valuation ℚ ℚ).valuationSubring
  let e : ResidueField W ≃+* k := HahnSeries.residueFieldValuationSubringEquiv ℚ k
  let B : ValuationSubring (ResidueField W) := B₀.comap e.toRingHom
  let A : ValuationSubring K := W.comapResidue B
  have _ : CharZero k := (RingHom.charZero_iff (HahnSeries.C : ℚ →+* k).injective).mp inferInstance
  have _ : PerfectField k := PerfectField.ofCharZero
  have _ : DivisibleBy ℚ ℕ :=
    ⟨fun q n ↦ q / n, fun q ↦ by simp, fun {n} q hn ↦ by
      rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]⟩
  have hB_tame : B.IsTame :=
    (_root_.ValuationSubring.isTame_iff_of_ringEquiv e (A := B) (B := B₀) rfl).mpr
      HahnSeries.isTame_valuationSubring_rat_rat
  have hB_div : B.IsDivisibleValueGroup :=
    (_root_.ValuationSubring.isDivisibleValueGroup_iff_of_ringEquiv e (A := B) (B := B₀) rfl).mpr
      HahnSeries.isDivisibleValueGroup_valuationSubring_rat_rat
  have hA_td := (_root_.ValuationSubring.isTame_and_isDivisibleValueGroup_comapResidue_iff W B).mpr
    ⟨⟨hahnSeries_rat_isTame k, HahnSeries.isDivisibleValueGroup_valuationSubring ℚ k⟩,
      ⟨hB_tame, hB_div⟩⟩
  have hB_ne : B ≠ ⊤ := fun htop ↦ HahnSeries.ne_top_valuationSubring_of_nontrivial ℚ ℚ <| by
    ext x
    simp only [_root_.ValuationSubring.mem_top, iff_true]
    have hmem : e.symm x ∈ B := htop ▸ _root_.ValuationSubring.mem_top _
    change e (e.symm x) ∈ B₀ at hmem
    rwa [e.apply_symm_apply] at hmem
  have hAW : A < W := lt_of_le_of_ne (W.comapResidue_le B) fun hEq ↦ hB_ne <| by
    ext r
    simp only [_root_.ValuationSubring.mem_top, iff_true]
    obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective r
    have hwA : (w : K) ∈ A := hEq.symm ▸ w.2
    obtain ⟨_, hr⟩ := (W.mem_comapResidue_iff).mp hwA
    exact hr
  exact ⟨K, inferInstance, A, W, hA_td.1, hA_td.2, hAW,
    HahnSeries.ne_top_valuationSubring_of_nontrivial ℚ k⟩

end NonVacuityWitnesses

end PaperLib

end
