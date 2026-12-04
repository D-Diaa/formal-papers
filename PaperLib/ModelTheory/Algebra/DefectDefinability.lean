/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Algebra.ValuedFieldDefinability
public import PaperLib.RingTheory.Valuation.TameField
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.FieldTheory.IsRealClosed.Basic
import PaperLib.FieldTheory.KummerExtension.Capelli
import PaperLib.ModelTheory.Algebra.FiniteExtensionInterpretation
import PaperLib.ModelTheory.Algebra.IndependentDefectDefinability
import PaperLib.ModelTheory.Algebra.IsRealClosed.Completeness
import PaperLib.RingTheory.HahnSeries.PClosed
import PaperLib.RingTheory.Henselian.Comparability
import PaperLib.RingTheory.Henselian.Valuation
import PaperLib.RingTheory.Valuation.IndependentDefectCoarsening
import PaperLib.RingTheory.Valuation.PrimeLocalization
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Definability of Valuations via Independent Defect and Canonical $p$-Henselian Valuations

This module establishes valuation definability from independent defect in positive residue
characteristic together with structural overring lemmas, canonical $p$-Henselian base cases, and
hypothesis-sharpness counterexamples, all proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. Overrings (coarsenings) of a common valuation subring are linearly ordered by inclusion.
2. Canonical $p$-Henselian valuations refine every rank-at-most-one Henselian valuation on fields
   admitting a degree-$p$ Galois extension.
3. On any algebraically closed field, `⊤` is a $\emptyset$-definable canonical $p$-Henselian
   valuation subring, and every valuation subring of an algebraic extension of `ZMod p` equals `⊤`.
4. Sharpness witnesses on `AlgebraicClosure (HahnSeries ℚ (ZMod p))` and `HahnSeries ℚ ℝ`
   demonstrating the necessity of non-defectlessness, degree-$p$ Galois extensions, and
   `√-1` at `p = 2` for $\emptyset$-definability of nontrivial valuation subrings.
5. Definable Henselian coarsenings from independent-defect degree-`p` Galois extensions, existence
   of finite separable extensions with independent defect in rank one, and $\emptyset$-definability
   in the algebraically closed residue field case (Ketelsen–Ramello–Szewczyk Theorem 4.11 &
   Lemma 4.12; Kuhlmann–Rzepka Theorem 1.10; Jahnke–Koenigsmann Theorem 3.10).

## Main definitions

None (this module proves structural, base-case, sharpness, and definability theorems).

## Main results

- `PaperLib.ValuationSubring.le_or_le_of_le_of_le`: overrings (coarsenings) of a common valuation
  subring are linearly ordered by inclusion.
- `PaperLib.ValuationSubring.canonicalPHenselian_le_of_rank_le_one`: if `HasDegreePGaloisExt F p`,
  `U` is a Henselian valuation subring of `F` with `U = ⊤ ∨ U.HasRankOne`, and
  `V.IsCanonicalPHenselian p`, then `V ≤ U`.
- `PaperLib.ValuationSubring.isCanonicalPHenselian_top_of_isAlgClosed`: on any algebraically closed
  field, `⊤` is a $\emptyset$-definable canonical $p$-Henselian valuation subring.
- `PaperLib.ValuationSubring.eq_top_of_isAlgebraic_zmod`: on any algebraic extension of `ZMod p`,
  every valuation subring equals `⊤`.
- `PaperLib.ValuationSubring.not_exists_nontrivial_zeroDefinable_algClosure_hahn`: on
  `AlgebraicClosure (HahnSeries ℚ (ZMod p))`, the prolongation of the Hahn valuation is
  nontrivial, rank-one, Henselian, and defectless, and no nontrivial valuation subring of the
  field is $\emptyset$-definable (sharpness of `¬ A.IsDefectless`).
- `PaperLib.ValuationSubring.not_hasDegreePGaloisExt_and_isPDivisibleValueGroup_algClosure_hahn`:
  on `AlgebraicClosure (HahnSeries ℚ (ZMod p))`, the prolongation `A` has residue characteristic
  `p`, no degree-`p` Galois extension of its residue field, and `p`-divisible value group while
  `¬ HasDegreePGaloisExt K p` holds.
- `PaperLib.ValuationSubring.not_exists_nontrivial_zeroDefinable_hahn_rat_real`: sharpness witness
  on `HahnSeries ℚ ℝ` showing that in characteristic `0` without `√-1` (even with
  `HasDegreePGaloisExt R 2`), the canonical `2`-Henselian valuation `A ≠ ⊤` exists while no
  nontrivial valuation subring of `HahnSeries ℚ ℝ` is $\emptyset$-definable.
- `PaperLib.ValuationSubring.exists_formula_coarsening_of_isIndependentDefect`: definable Henselian
  coarsening from an independent-defect degree-`p` Galois extension.
- `PaperLib.ValuationSubring.isRingDefinable_coarsening_of_isIndependentDefect`: parameter-definable
  Henselian coarsening from an independent-defect degree-`p` Galois extension.
- `PaperLib.ValuationSubring.exists_finite_indepDefect_degP_extension`: existence of a finite
  separable extension admitting an independent-defect degree-`p` Galois extension.
- `PaperLib.ValuationSubring.isZeroDefinable_of_not_isDefectless_isAlgClosed`:
  $\emptyset$-definability of `A` in the rank-one algebraically-closed-residue-field case.
- `PaperLib.ValuationSubring.exists_zeroDefinable_coarsening_of_not_isDefectless_isAlgClosed`:
  $\emptyset$-definable Henselian coarsening in the rank-one algebraically-closed-residue-field
  case.

## References

- A. J. Engler and A. Prestel, *Valued Fields*, Springer, 2005,
  DOI `10.1007/3-540-30035-x`.
- F. Jahnke and J. Koenigsmann, *Definable henselian valuations*, J. Symbolic Logic **80** (2015),
  no. 1, 85–99, Theorem 3.10.
- F. Jahnke and J. Koenigsmann, *Uniformly defining $p$-henselian valuations*, Ann. Pure Appl.
  Logic **166** (2015), no. 7–8, 741–754, DOI `10.1016/j.apal.2015.03.003`.
- M. Ketelsen, S. Ramello, and P. Szewczyk, *Definable Henselian valuations in positive residue
  characteristic*, J. Symbolic Logic (2024), DOI `10.1017/jsl.2024.51`, Remark 4.10, Theorem 4.11,
  and Lemma 4.12.
- F.-V. Kuhlmann and A. Rzepka, *The valuation theory of deeply ramified fields and its connection
  with defect extensions*, Trans. Amer. Math. Soc. **376** (2023), no. 4, 2693–2738, Theorem 1.10,
  DOI `10.1090/tran/8763`.
-/

public section

noncomputable section

universe u

open FirstOrder FirstOrder.Language FirstOrder.ValuedField IsLocalRing Polynomial ValuationSubring
open scoped IntermediateField

namespace PaperLib.ValuationSubring

/-! ### 1. Unconditional Structural Lemmas, Base Cases, and Sharpness Under Standard Lean Axioms -/

/-- Any two valuation subrings `D` and `B` coarsening a common valuation subring `V` (`V ≤ D` and
`V ≤ B`) are comparable under inclusion (`D ≤ B ∨ B ≤ D`). -/
theorem le_or_le_of_le_of_le {F : Type u} [_root_.Field F]
    {V D B : ValuationSubring F} (hVD : V ≤ D) (hVB : V ≤ B) :
    D ≤ B ∨ B ≤ D := by
  by_contra! hnot
  rcases hnot with ⟨hDB, hBD⟩
  obtain ⟨x, hxD, hxB⟩ : ∃ x : F, x ∈ D ∧ x ∉ B := Set.not_subset.mp hDB
  obtain ⟨y, hyB, hyD⟩ : ∃ y : F, y ∈ B ∧ y ∉ D := Set.not_subset.mp hBD
  have hx0 : x ≠ 0 := fun h0 ↦ hxB (h0 ▸ B.zero_mem)
  have hy0 : y ≠ 0 := fun h0 ↦ hyD (h0 ▸ D.zero_mem)
  rcases V.mem_or_inv_mem (x * y⁻¹) with hxy | hyx
  · have hx_in_B : x ∈ B := by
      have hmul : (x * y⁻¹) * y ∈ B := B.toSubring.mul_mem (hVB hxy) hyB
      rwa [inv_mul_cancel_right₀ hy0] at hmul
    exact hxB hx_in_B
  · have hy_in_D : y ∈ D := by
      have hinv : (x * y⁻¹)⁻¹ = y * x⁻¹ := by
        rw [mul_inv_rev, inv_inv]
      rw [hinv] at hyx
      have hmul : (y * x⁻¹) * x ∈ D := D.toSubring.mul_mem (hVD hyx) hxD
      rwa [inv_mul_cancel_right₀ hx0] at hmul
    exact hyD hy_in_D

/-- If `F` admits a degree-`p` Galois extension (`HasDegreePGaloisExt F p`), `U` is a Henselian
valuation subring of `F` of rank at most `1` (`U = ⊤ ∨ U.HasRankOne`), and `V` is a canonical
`p`-Henselian valuation subring of `F` (`V.IsCanonicalPHenselian p`), then `V ≤ U`. -/
theorem canonicalPHenselian_le_of_rank_le_one {F : Type u} [_root_.Field F] {p : ℕ}
    {V U : ValuationSubring F} [HenselianLocalRing U] (hGal : HasDegreePGaloisExt F p)
    (hRank : U = ⊤ ∨ U.HasRankOne) (hCanon : V.IsCanonicalPHenselian p) :
    V ≤ U := by
  rcases eq_or_ne U ⊤ with rfl | hU_ne
  · exact ValuationSubring.le_top V
  · have hU_rank : U.HasRankOne := hRank.resolve_left hU_ne
    have hU_pH : U.IsPHenselian p := U.isPHenselian_of_henselianLocalRing p
    have hV_ne : V ≠ ⊤ := hCanon.2.2 hGal ⟨U, hU_ne, hU_pH⟩
    rcases hCanon.2.1 U hU_pH with hVU | hUV
    · exact hVU
    · exact (U.eq_of_le_of_ne_top_of_hasRankOne hU_rank hUV hV_ne).le

/-- **Unconditional base case of JK15 Main Theorem**: in any algebraically closed field `F` and for
every prime `p`, `(⊤ : ValuationSubring F)` satisfies `IsCanonicalPHenselian p` and is
$\emptyset$-definable. -/
theorem isCanonicalPHenselian_top_of_isAlgClosed (F : Type u) [_root_.Field F] [IsAlgClosed F]
    (p : ℕ) [Fact p.Prime] :
    (⊤ : ValuationSubring F).IsCanonicalPHenselian p ∧
      (⊤ : ValuationSubring F).IsZeroDefinable := by
  have hp : p.Prime := Fact.out
  have hNoGal : ¬ HasDegreePGaloisExt F p := by
    rintro ⟨L, _, _, _, _, hfin⟩
    have hsurj : Function.Surjective (algebraMap F L) :=
      ValuationSubring.algebraMap_surjective_of_isAlgClosed (K := F) (L := L)
    let e : F ≃ₐ[F] L := AlgEquiv.ofBijective (Algebra.ofId F L)
      ⟨(algebraMap F L).injective, hsurj⟩
    have h1 : Module.finrank F L = 1 := by
      rw [← LinearEquiv.finrank_eq e.toLinearEquiv, Module.finrank_self]
    exact hp.ne_one (hfin.symm.trans h1)
  refine ⟨⟨(⊤ : ValuationSubring F).isPHenselian_of_henselianLocalRing p,
    fun U _ ↦ Or.inr (ValuationSubring.le_top U), fun hGal _ ↦ False.elim (hNoGal hGal)⟩,
    ⟨BoundedFormula.equal (Term.var (Sum.inl (0 : Fin 1))) (Term.var (Sum.inl (0 : Fin 1))),
      fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ ValuationSubring.mem_top _⟩⟩⟩

/-- In any algebraic extension `F` of `ZMod p`, every valuation subring of `F` equals `⊤`. -/
theorem eq_top_of_isAlgebraic_zmod {p : ℕ} [Fact p.Prime] {F : Type u} [_root_.Field F]
    [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F] (B : ValuationSubring F) :
    B = ⊤ := by
  ext x
  simp only [ValuationSubring.mem_top, iff_true]
  by_cases hx0 : x = 0
  · exact hx0 ▸ B.zero_mem
  · rcases B.mem_or_inv_mem x with hx | hxi
    · exact hx
    · let E : IntermediateField (ZMod p) F := IntermediateField.adjoin (ZMod p) ({x} : Set F)
      have hx_int : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral x
      have _ : FiniteDimensional (ZMod p) E :=
        IntermediateField.adjoin.finiteDimensional hx_int
      have _ : Finite E := Module.finite_of_finite (ZMod p)
      let xE : E := ⟨x, IntermediateField.subset_adjoin (ZMod p) ({x} : Set F) rfl⟩
      have hxE0 : xE ≠ 0 := fun h0 ↦ hx0 (congrArg Subtype.val h0)
      let u : Eˣ := Units.mk0 xE hxE0
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite u)
      have hpowx : x ^ n = 1 := congrArg (fun z : Eˣ ↦ ((z : E) : F)) hpow
      have hxeq : x = (x⁻¹) ^ (n - 1) := by
        have h1 : x * x ^ (n - 1) = 1 := by
          rw [← pow_succ', Nat.sub_add_cancel hn, hpowx]
        have h2 : (x⁻¹) ^ (n - 1) * x ^ (n - 1) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
        exact mul_right_cancel₀ (pow_ne_zero (n - 1) hx0) (h1.trans h2.symm)
      rw [hxeq]
      exact pow_mem hxi (n - 1)

/-- **Hypothesis-sharpness counterexample (necessity of `¬ A.IsDefectless`)**: on the algebraically
closed field `K = AlgebraicClosure (HahnSeries ℚ (ZMod p))`, the prolongation `A` of the Hahn
valuation has rank one, is Henselian and defectless, and NO nontrivial valuation subring `W ≠ ⊤` of
`K` is $\emptyset$-definable in $\mathcal{L}_{\mathrm{ring}}$. -/
theorem not_exists_nontrivial_zeroDefinable_algClosure_hahn (p : ℕ) [Fact p.Prime] :
    let K := AlgebraicClosure (HahnSeries ℚ (ZMod p))
    let A := ((HahnSeries.valuation ℚ (ZMod p)).valuationSubring).algebraicExtension K
    A ≠ ⊤ ∧ A.IsDefectless ∧
      ¬ ∃ W : ValuationSubring K, W ≠ ⊤ ∧ W.IsZeroDefinable := by
  dsimp only
  let K₀ := HahnSeries ℚ (ZMod p)
  let A₀ := (HahnSeries.valuation ℚ (ZMod p)).valuationSubring
  let K := AlgebraicClosure K₀
  let A := A₀.algebraicExtension K
  have hA_comap : A.comap (algebraMap K₀ K) = A₀ := A₀.comap_algebraicExtension (L := K)
  have hA_ne : A ≠ ⊤ := by
    intro htop
    apply HahnSeries.ne_top_valuationSubring_of_nontrivial ℚ (ZMod p)
    have hcom : A.comap (algebraMap K₀ K) = A₀ := hA_comap
    rw [htop] at hcom
    refine hcom.symm.trans ?_
    ext z
    simp
  refine ⟨hA_ne, ValuationSubring.isDefectless_of_isAlgClosed A, ?_⟩
  rintro ⟨W, hW_ne, hW_def⟩
  have _ : CharP K₀ p :=
    ⟨fun n ↦ by
      rw [← map_natCast (HahnSeries.C : ZMod p →+* K₀),
        map_eq_zero_iff _ HahnSeries.C_injective, CharP.cast_eq_zero_iff (ZMod p) p]⟩
  have _ : CharP K p :=
    charP_of_injective_ringHom (algebraMap K₀ K).injective p
  have _ : CharP (AlgebraicClosure (ZMod p)) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
  have hElem : RingElemEquiv K (AlgebraicClosure (ZMod p)) :=
    RingElemEquiv.of_isAlgClosed_same_char p
  obtain ⟨B, -, hWB⟩ := hW_def.exists_valElemEquiv_of_ringElemEquiv hElem
  have hB_ne : B ≠ ⊤ := fun htop ↦ hW_ne (by
    by_contra hne
    exact (hWB.ne_top_iff.mp hne) htop)
  exact hB_ne (eq_top_of_isAlgebraic_zmod (p := p) B)

private theorem not_hasDegreePGaloisExt_of_isSepClosed (E : Type u) [_root_.Field E] [IsSepClosed E]
    (p : ℕ) [Fact p.Prime] : ¬ HasDegreePGaloisExt E p := by
  rintro ⟨L, _, _, _, _, hfin⟩
  have hp : p.Prime := Fact.out
  have _ : Algebra.IsSeparable E L := IsGalois.to_isSeparable
  have hsurj : Function.Surjective (algebraMap E L) :=
    IsSepClosed.algebraMap_surjective (k := E) L
  let e : E ≃ₐ[E] L := AlgEquiv.ofBijective (Algebra.ofId E L)
    ⟨(algebraMap E L).injective, hsurj⟩
  have h1 : Module.finrank E L = 1 := by
    rw [← LinearEquiv.finrank_eq e.toLinearEquiv, Module.finrank_self]
  exact hp.ne_one (hfin.symm.trans h1)

/-- **Positive-residue-characteristic boundary example**: on
`K = AlgebraicClosure (HahnSeries ℚ (ZMod p))`, the unique prolongation `A` of the Hahn valuation
is nontrivial, `p`-Henselian, has residue characteristic `p`, admits no degree-`p` Galois extension
of its residue field, and has a `p`-divisible value group, while `¬ HasDegreePGaloisExt K p` holds
(so `⊤` is canonical `p`-Henselian). -/
theorem not_hasDegreePGaloisExt_and_isPDivisibleValueGroup_algClosure_hahn (p : ℕ) [Fact p.Prime] :
    let K := AlgebraicClosure (HahnSeries ℚ (ZMod p))
    let A := ((HahnSeries.valuation ℚ (ZMod p)).valuationSubring).algebraicExtension K
    A ≠ ⊤ ∧ A.IsPHenselian p ∧ CharP (ResidueField A) p ∧
      ¬ HasDegreePGaloisExt (ResidueField A) p ∧ A.IsPDivisibleValueGroup p ∧
      ¬ HasDegreePGaloisExt K p := by
  dsimp only
  let K₀ := HahnSeries ℚ (ZMod p)
  let A₀ := (HahnSeries.valuation ℚ (ZMod p)).valuationSubring
  let K := AlgebraicClosure K₀
  let A := A₀.algebraicExtension K
  have hp : p.Prime := Fact.out
  have hA_comap : A.comap (algebraMap K₀ K) = A₀ := A₀.comap_algebraicExtension (L := K)
  have hA_ne : A ≠ ⊤ := by
    intro htop
    apply HahnSeries.ne_top_valuationSubring_of_nontrivial ℚ (ZMod p)
    have hcom : A.comap (algebraMap K₀ K) = A₀ := hA_comap
    rw [htop] at hcom
    refine hcom.symm.trans ?_
    ext z
    simp
  have hA_pH : A.IsPHenselian p := A.isPHenselian_of_henselianLocalRing p
  have _ : CharP K₀ p :=
    ⟨fun n ↦ by
      rw [← map_natCast (HahnSeries.C : ZMod p →+* K₀),
        map_eq_zero_iff _ HahnSeries.C_injective, CharP.cast_eq_zero_iff (ZMod p) p]⟩
  have _ : CharP K p := charP_of_injective_ringHom (algebraMap K₀ K).injective p
  have _ : CharP A p :=
    ⟨fun n ↦ by
      have hcoe : ((n : A) : K) = (n : K) := map_natCast A.subtype n
      rw [← Subtype.coe_inj, hcoe, ZeroMemClass.coe_zero]
      exact CharP.cast_eq_zero_iff K p n⟩
  have hCharRes : CharP (ResidueField A) p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr
      (by rw [← map_natCast (IsLocalRing.residue A), CharP.cast_eq_zero A p, map_zero])
  have _ : IsSepClosed (ResidueField A) :=
    ValuationSubring.isSepClosed_residueField_of_isSepClosed A
  have hNoGalRes : ¬ HasDegreePGaloisExt (ResidueField A) p :=
    not_hasDegreePGaloisExt_of_isSepClosed (ResidueField A) p
  have hPDiv : A.IsPDivisibleValueGroup p := by
    intro g
    obtain ⟨x, hx⟩ := A.valuation_surjective (g : A.ValueGroup)
    have hx0 : x ≠ 0 := by rintro rfl; exact g.ne_zero (by simpa using hx.symm)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hp.pos
    have hy0 : y ≠ 0 := fun h0 ↦ hx0 (by rw [← hy, h0, zero_pow hp.ne_zero])
    refine ⟨Units.mk0 (A.valuation y) (A.valuation.ne_zero_iff.mpr hy0), Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hy, hx]
  have hNoGalK : ¬ HasDegreePGaloisExt K p :=
    not_hasDegreePGaloisExt_of_isSepClosed K p
  exact ⟨hA_ne, hA_pH, hCharRes, hNoGalRes, hPDiv, hNoGalK⟩

private theorem hahn_rat_real_not_isSquare_of_coeff_zero_neg
    {x : HahnSeries ℚ ℝ} (hxA : x ∈ (HahnSeries.valuation ℚ ℝ).valuationSubring)
    (hx0 : x.coeff 0 < 0) : ¬ IsSquare x := by
  rintro ⟨r, rfl⟩
  let A := (HahnSeries.valuation ℚ ℝ).valuationSubring
  have hr2A : r * r ∈ A := hxA
  have hrA : r ∈ A := by
    by_contra hrn
    have hgt : 1 < A.valuation r := not_le.mp (mt (A.valuation_le_one_iff r).mp hrn)
    have hsq_gt : 1 < A.valuation (r * r) := by
      rw [map_mul]
      exact hgt.trans (lt_mul_of_one_lt_right (zero_lt_one.trans hgt) hgt)
    exact not_le_of_gt hsq_gt ((A.valuation_le_one_iff _).mpr hr2A)
  have hr_ord : 0 ≤ r.orderTop := (HahnSeries.mem_valuation_valuationSubring_iff r).mp hrA
  have hmul : (r * r).coeff 0 = r.coeff 0 * r.coeff 0 :=
    HahnSeries.coeff_zero_mul_of_nonneg hr_ord hr_ord
  linarith [hx0, hmul, mul_self_nonneg (r.coeff 0)]

private theorem isRealClosed_hahn_rat_real : IsRealClosed (HahnSeries ℚ ℝ) := by
  let R := HahnSeries ℚ ℝ
  let A := (HahnSeries.valuation ℚ ℝ).valuationSubring
  have hNoI : ¬ ∃ i : R, i ^ 2 = -1 := by
    rintro ⟨i, hi⟩
    refine hahn_rat_real_not_isSquare_of_coeff_zero_neg (A.toSubring.neg_mem A.one_mem)
      (by rw [HahnSeries.coeff_neg, HahnSeries.coeff_one]; norm_num) ⟨i, ?_⟩
    rw [← sq, hi]
  let f : R[X] := X ^ 2 + 1
  have hdeg : f.natDegree = 2 := by
    dsimp [f]; rw [← C_1, natDegree_X_pow_add_C]
  have hirr : Irreducible f := by
    have hf_eq : f = X ^ 2 - C (-1 : R) := by
      dsimp [f]; rw [map_neg, map_one, sub_neg_eq_add]
    rw [hf_eq, show (2 : ℕ) = 2 ^ 1 by decide]
    exact (PaperLib.Polynomial.irreducible_X_pow_two_pow_sub_C_iff one_ne_zero).mpr
      ⟨fun b hb ↦ hNoI ⟨b, hb⟩, fun h ↦ by omega⟩
  let K := AdjoinRoot f
  have _ : Fact (Irreducible f) := ⟨hirr⟩
  have _ : FiniteDimensional R K :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hirr.ne_zero).basis
  have hfinK : Module.finrank R K = 2 := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  let B := A.algebraicExtension K
  have _ : HenselianLocalRing B := A.henselianLocalRing_algebraicExtension
  have hB_def : B.IsDefectless :=
    ValuationSubring.isDefectless_algebraicExtension (HahnSeries.isDefectless_valuationSubring ℚ ℝ)
  have _ : DivisibleBy ℚ ℕ :=
    ⟨fun q n ↦ q / n, fun q ↦ by simp, fun {n} q hn ↦ by
      rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]⟩
  have hA_div : A.IsDivisibleValueGroup := HahnSeries.isDivisibleValueGroup_valuationSubring ℚ ℝ
  let i : K := AdjoinRoot.root f
  have hi_sq : i ^ 2 = -1 := by
    have h0 := AdjoinRoot.eval₂_root f
    simp only [f, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h0
    exact add_eq_zero_iff_eq_neg.mp h0
  have hi_int : IsIntegral A i := by
    refine ⟨X ^ 2 + 1, (monic_X_pow 2).add_of_left
      (degree_one_le.trans_lt (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by decide))),
      ?_⟩
    have hcomp : algebraMap A K = (algebraMap R K).comp A.subtype := rfl
    rw [hcomp, ← eval₂_map]
    simpa [f] using AdjoinRoot.eval₂_root f
  have hiB : i ∈ B := (A.mem_algebraicExtension_iff).mpr hi_int
  let ibar : ResidueField B := residue B ⟨i, hiB⟩
  have hibar_sq : ibar ^ 2 = -1 := by
    dsimp [ibar]
    rw [← map_pow, ← map_one (residue B), ← map_neg]
    exact congrArg (residue B) (Subtype.ext hi_sq)
  have _ : A.valuation.HasExtension B.valuation :=
    ValuationSubring.hasExtension_of_comap_eq (A.comap_algebraicExtension (L := K))
  have _ : FiniteDimensional (ResidueField A) (ResidueField B) :=
    A.finiteDimensional_residueField B
  have hnot_surj : ¬ Function.Surjective (algebraMap (ResidueField A) (ResidueField B)) := by
    intro hsurj
    obtain ⟨r, hr⟩ := hsurj ibar
    let eRes := HahnSeries.residueFieldValuationSubringEquiv ℚ ℝ
    have hsq : (eRes r) ^ 2 = -1 := by
      have h1 : algebraMap (ResidueField A) (ResidueField B) r ^ 2 = -1 := hr.symm ▸ hibar_sq
      rw [← map_pow] at h1
      have h2 := congrArg (fun z : ResidueField B ↦ z + 1) h1
      rw [neg_add_cancel, ← map_one (algebraMap (ResidueField A) (ResidueField B)),
        ← map_add] at h2
      have h3 : r ^ 2 + 1 = 0 := (algebraMap (ResidueField A) (ResidueField B)).injective
        (h2.trans (map_zero _).symm)
      have h4 := congrArg eRes h3
      rw [map_add, map_pow, map_one, map_zero] at h4
      exact add_eq_zero_iff_eq_neg.mp h4
    linarith [sq_nonneg (eRes r)]
  have hf_ne1 : A.residueDegree B ≠ 1 :=
    mt (A.residueDegree_eq_one_iff_surjective B).mp hnot_surj
  have hprod : A.ramificationIndex B * A.residueDegree B = 2 := by
    have h := (A.isDefectless_iff_ramificationIndex_mul_residueDegree_eq).mp
      (HahnSeries.isDefectless_valuationSubring ℚ ℝ) K
    exact h.trans hfinK
  have he1 : A.ramificationIndex B = 1 := by
    have hpos_e := A.ramificationIndex_pos B
    have hpos_f := A.residueDegree_pos B
    have hge2_f : 2 ≤ A.residueDegree B := by omega
    nlinarith
  have hf2 : A.residueDegree B = 2 := by
    rw [he1, one_mul] at hprod
    exact hprod
  have hB_div : B.IsDivisibleValueGroup := by
    intro n hn g
    have htop : B.valueGroupSubgroup R = ⊤ := (A.ramificationIndex_eq_one_iff B).mp he1
    rw [← ValueGroup.range_unitMap_eq_valueGroupSubgroup (A := A) (B := B)] at htop
    have hg : g ∈ (ValueGroup.unitMap A B : A.ValueGroupˣ →* B.ValueGroupˣ).range :=
      htop.symm ▸ Subgroup.mem_top g
    obtain ⟨u, hu⟩ := hg
    obtain ⟨v, hv⟩ := hA_div n hn u
    refine ⟨ValueGroup.unitMap A B v, ?_⟩
    rw [← map_pow, hv]
    exact hu
  have _ : IsAlgClosed (ResidueField B) := by
    obtain ⟨K₀, hK₀, hA₀, hK₀_quad, hK₀_alg⟩ :=
      ((IsRealClosed.tfae ℝ).out 1 3).mp IsRealClosed.real_isRealClosed_and_linearOrder_eq.1
    let _ := hK₀
    let _ := hA₀
    have _ := hK₀_quad
    have _ := hK₀_alg
    let eRes := HahnSeries.residueFieldValuationSubringEquiv ℚ ℝ
    let _ : Algebra ℝ (ResidueField B) :=
      RingHom.toAlgebra ((algebraMap (ResidueField A) (ResidueField B)).comp eRes.symm.toRingHom)
    let _ : Algebra ℝ (ResidueField A) := RingHom.toAlgebra eRes.symm.toRingHom
    have _ : IsScalarTower ℝ (ResidueField A) (ResidueField B) :=
      IsScalarTower.of_algebraMap_eq' rfl
    let leq : ℝ ≃ₗ[ℝ] ResidueField A :=
      { toFun := eRes.symm, invFun := eRes, left_inv := eRes.apply_symm_apply,
        right_inv := eRes.symm_apply_apply, map_add' := map_add eRes.symm,
        map_smul' := fun r x ↦ by
          change eRes.symm (r * x) = eRes.symm r * eRes.symm x
          rw [map_mul] }
    have _ : FiniteDimensional ℝ (ResidueField A) := Module.Finite.equiv leq
    have _ : FiniteDimensional ℝ (ResidueField B) :=
      FiniteDimensional.trans ℝ (ResidueField A) (ResidueField B)
    have hfinB : Module.finrank ℝ (ResidueField B) = 2 := by
      have heq := Algebra.finrank_eq_of_equiv_equiv eRes (RingEquiv.refl (ResidueField B))
        (RingHom.ext fun r ↦ by
          change algebraMap (ResidueField A) (ResidueField B) (eRes.symm (eRes r)) =
            algebraMap (ResidueField A) (ResidueField B) r
          rw [eRes.symm_apply_apply])
      rw [← heq, ← A.residueDegree_def, hf2]
    have hfinK₀ : Module.finrank ℝ K₀ = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℝ K₀
    let fB : ResidueField B →ₐ[ℝ] K₀ := IsAlgClosed.lift
    have hfB_inj : Function.Injective fB := fB.toRingHom.injective
    have hfB_surj : Function.Surjective fB :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := fB.toLinearMap)
        (hfinB.trans hfinK₀.symm)).mp hfB_inj
    let eB : K₀ ≃+* ResidueField B :=
      (AlgEquiv.ofBijective fB ⟨hfB_inj, hfB_surj⟩).symm.toRingEquiv
    exact IsAlgClosed.of_ringEquiv K₀ (ResidueField B) eB
  have _ : IsAlgClosed K :=
    ValuationSubring.IsDefectless.isAlgClosed_of_isDivisibleValueGroup_of_isAlgClosed hB_def hB_div
  have h3 : ∃ (L : Type) (hL : _root_.Field L) (hA : Algebra R L),
      let _ := hL; let _ := hA; Algebra.IsQuadraticExtension R L ∧ IsAlgClosed L :=
    ⟨K, inferInstance, inferInstance, ⟨hfinK⟩, inferInstance⟩
  exact ((IsRealClosed.tfae R).out 1 3).mpr h3

private theorem hahn_rat_real_val_le_iff {z w : HahnSeries ℚ ℝ} (hz : z ≠ 0) (hw : w ≠ 0) :
    (HahnSeries.valuation ℚ ℝ).valuationSubring.valuation z ≤
      (HahnSeries.valuation ℚ ℝ).valuationSubring.valuation w ↔ w.order ≤ z.order := by
  let A := (HahnSeries.valuation ℚ ℝ).valuationSubring
  rw [← div_le_one₀ (zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hw)), ← map_div₀,
    A.valuation_le_one_iff, HahnSeries.mem_valuation_valuationSubring_iff,
    ← HahnSeries.order_eq_orderTop_of_ne_zero (div_ne_zero hz hw),
    ← WithTop.coe_zero, WithTop.coe_le_coe]
  have hord : (z / w).order + w.order = z.order := by
    rw [← HahnSeries.order_mul (div_ne_zero hz hw) hw, div_mul_cancel₀ _ hw]
  exact ⟨fun h ↦ hord ▸ le_add_of_nonneg_left h, fun h ↦ by linarith⟩

private theorem hahn_rat_real_hasRankOne :
    (HahnSeries.valuation ℚ ℝ).valuationSubring.HasRankOne := by
  let A := (HahnSeries.valuation ℚ ℝ).valuationSubring
  rw [ValuationSubring.hasRankOne_iff_ne_top_and_mulArchimedean]
  refine ⟨HahnSeries.ne_top_valuationSubring_of_nontrivial ℚ ℝ, ⟨fun x y hy ↦ ?_⟩⟩
  obtain ⟨ax, hax⟩ := A.valuation_surjective (x : A.ValueGroup)
  obtain ⟨ay, hay⟩ := A.valuation_surjective (y : A.ValueGroup)
  have hax0 : ax ≠ 0 := by rintro rfl; exact x.ne_zero (by simpa using hax.symm)
  have hay0 : ay ≠ 0 := by rintro rfl; exact y.ne_zero (by simpa using hay.symm)
  have hay_neg : ay.order < 0 := by
    have h1 : A.valuation (1 : HahnSeries ℚ ℝ) < A.valuation ay := by rw [map_one, hay]; exact hy
    have hlt : ¬ (A.valuation ay ≤ A.valuation (1 : HahnSeries ℚ ℝ)) := not_le_of_gt h1
    rw [hahn_rat_real_val_le_iff hay0 one_ne_zero, HahnSeries.order_one] at hlt
    exact lt_of_not_ge hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (ax.order / ay.order)
  refine ⟨n, ?_⟩
  have hpow0 : ay ^ n ≠ 0 := pow_ne_zero n hay0
  change (x : A.ValueGroup) ≤ (y : A.ValueGroup) ^ n
  rw [← hax, ← hay, ← map_pow, hahn_rat_real_val_le_iff hax0 hpow0, HahnSeries.order_pow]
  have hmul : (n : ℚ) * ay.order < ax.order := by rwa [div_lt_iff_of_neg hay_neg] at hn
  simpa [nsmul_eq_mul] using hmul.le

private theorem isSquare_one_add_four_mul_of_isPHenselian_two {F : Type u} [_root_.Field F]
    [CharZero F] {U : ValuationSubring F} (hU : U.IsPHenselian 2)
    {m : U} (hm : m ∈ IsLocalRing.maximalIdeal U) :
    IsSquare (1 + 4 * (m : F)) := by
  by_contra hnsq
  let u : F := 1 + 4 * (m : F)
  let f : F[X] := X ^ 2 - C u
  have hirr : Irreducible f := by
    dsimp [f]
    rw [show (2 : ℕ) = 2 ^ 1 by decide]
    refine (PaperLib.Polynomial.irreducible_X_pow_two_pow_sub_C_iff one_ne_zero).mpr
      ⟨fun b hb ↦ hnsq ⟨b, by rw [← sq, hb]⟩, fun h ↦ by omega⟩
  let L := AdjoinRoot f
  have _ : Fact (Irreducible f) := ⟨hirr⟩
  have _ : FiniteDimensional F L :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hirr.ne_zero).basis
  have hfin2 : Module.finrank F L = 2 := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    exact Polynomial.natDegree_X_pow_sub_C (R := F) u
  have _ : CharZero L := charZero_of_injective_ringHom (algebraMap F L).injective
  have _ : Algebra.IsQuadraticExtension F L := ⟨hfin2⟩
  have _ : NeZero (2 : F) := ⟨two_ne_zero⟩
  have _ : IsGalois F L :=
    (PaperLib.Algebra.isQuadraticExtension_iff_isGalois_and_card_aut_eq_two.mp
      inferInstance).2.1
  let α : L := AdjoinRoot.root f
  have hα_sq : α ^ 2 = algebraMap F L u := by
    have h0 := AdjoinRoot.eval₂_root f
    simp only [f, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0
    exact sub_eq_zero.mp h0
  have hα_nmem : α ∉ Set.range (algebraMap F L) := by
    rintro ⟨b, hb⟩
    apply hnsq
    refine ⟨b, ?_⟩
    apply (algebraMap F L).injective
    rw [map_mul, ← sq, hb, hα_sq]
  obtain ⟨σ, ⟨_, hσ_neg⟩, _⟩ :=
    PaperLib.Algebra.IsQuadraticExtension.existsUnique_algEquiv_ne_refl_and_apply_eq_neg
      (K := F) (L := L)
  have hσα : σ α = -α := hσ_neg hα_nmem hα_sq
  obtain ⟨B, hBU⟩ := U.exists_comap_eq (L := L)
  have hBσ : B.comap σ.toRingEquiv.toRingHom = B := by
    apply hU L hfin2
    · ext x; rw [mem_comap, mem_comap]
      change σ (algebraMap F L x) ∈ B ↔ x ∈ U
      rw [σ.commutes, ← mem_comap, hBU]
    · exact hBU
  let β : L := (α - 1) / 2
  have h2L : (2 : L) ≠ 0 := two_ne_zero
  have hβ_eq : β ^ 2 + β = algebraMap F L (m : F) := by
    have h4 : (4 : L) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h4
    have hlhs : 4 * (β ^ 2 + β) = (2 * β + 1) ^ 2 - 1 := by ring
    have h2β : 2 * β + 1 = α := by
      dsimp [β]; rw [mul_div_cancel₀ _ h2L, sub_add_cancel]
    rw [hlhs, h2β, hα_sq, map_add, map_one, map_mul, map_ofNat]
    ring
  have hβB : β ∈ B := by
    by_contra hβn
    have hβ0 : β ≠ 0 := fun h0 ↦ hβn (h0 ▸ B.zero_mem)
    have hlt : 1 < B.valuation β := not_le.mp (mt (B.valuation_le_one_iff β).mp hβn)
    have hinv_lt : B.valuation β⁻¹ < 1 := by
      rw [map_inv₀]; exact (inv_lt_one₀ (zero_lt_one.trans hlt)).mpr hlt
    have hinvB : β⁻¹ ∈ B := (B.valuation_le_one_iff _).mp hinv_lt.le
    let βi : B := ⟨β⁻¹, hinvB⟩
    have hβiM : βi ∈ IsLocalRing.maximalIdeal B := (B.valuation_lt_one_iff βi).mpr hinv_lt
    have hmB : algebraMap F L (m : F) ∈ B := mem_comap.mp (hBU.symm ▸ m.2)
    have h1L : (1 : L) = algebraMap F L (m : F) * (β⁻¹) ^ 2 - β⁻¹ := by
      have hmul := congrArg (· * (β⁻¹) ^ 2) hβ_eq
      have h1 : (β ^ 2 + β) * (β⁻¹) ^ 2 = 1 + β⁻¹ := by
        calc (β ^ 2 + β) * (β⁻¹) ^ 2 = (β * β⁻¹) ^ 2 + (β * β⁻¹) * β⁻¹ := by ring
          _ = 1 + β⁻¹ := by rw [mul_inv_cancel₀ hβ0, one_pow, one_mul]
      rw [h1] at hmul
      exact eq_sub_of_add_eq hmul
    have h1B : (1 : B) = ⟨algebraMap F L (m : F), hmB⟩ * βi ^ 2 - βi := Subtype.ext h1L
    have h1M : (1 : B) ∈ IsLocalRing.maximalIdeal B := by
      rw [h1B, sq, ← mul_assoc]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hβiM) hβiM
    exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one h1M
  have hmB : algebraMap F L (m : F) ∈ B := mem_comap.mp (hBU.symm ▸ m.2)
  have hmM : (⟨algebraMap F L (m : F), hmB⟩ : B) ∈ IsLocalRing.maximalIdeal B := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    have hm0 : (m : F) ≠ 0 := by
      rintro h0
      have hz : (⟨algebraMap F L (m : F), hmB⟩ : B) = 0 := Subtype.ext (by simp [h0])
      rw [hz] at hu
      exact not_isUnit_zero hu
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
    have hw_eq : (w : L) = algebraMap F L (m : F)⁻¹ := by
      have hwL := congrArg (fun z : B ↦ (z : L)) hw
      change algebraMap F L (m : F) * (w : L) = 1 at hwL
      rw [map_inv₀]
      exact eq_inv_of_mul_eq_one_right hwL
    have hm_invU : (m : F)⁻¹ ∈ U := by
      have hm_com : (m : F)⁻¹ ∈ B.comap (algebraMap F L) := by
        rw [mem_comap, ← hw_eq]
        exact w.2
      exact (SetLike.ext_iff.mp hBU (m : F)⁻¹).mp hm_com
    exact (IsLocalRing.mem_maximalIdeal _).mp hm
      (isUnit_iff_exists_inv.mpr ⟨⟨(m : F)⁻¹, hm_invU⟩, Subtype.ext (mul_inv_cancel₀ hm0)⟩)
  let βB : B := ⟨β, hβB⟩
  have hprod_eq : βB * (βB + 1) = ⟨algebraMap F L (m : F), hmB⟩ := Subtype.ext <| by
    change β * (β + 1) = algebraMap F L (m : F)
    linear_combination hβ_eq
  have hmem_or : βB ∈ IsLocalRing.maximalIdeal B ∨ βB + 1 ∈ IsLocalRing.maximalIdeal B :=
    Ideal.IsPrime.mem_or_mem inferInstance (hprod_eq.symm ▸ hmM)
  let eσ : B ≃+* B := ValuationSubring.ringEquivOfComap σ.toRingEquiv hBσ
  have heσ_mem : ∀ z : B, z ∈ IsLocalRing.maximalIdeal B ↔ eσ z ∈ IsLocalRing.maximalIdeal B :=
    fun z ↦ by
      rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal]
      exact not_congr
        ⟨fun hu ↦ eσ.toRingHom.isUnit_map hu,
          fun hu ↦ by simpa using eσ.symm.toRingHom.isUnit_map hu⟩
  have heσ_β : eσ βB = -(βB + 1) := Subtype.ext <| by
    change σ ((α - 1) / 2) = -((α - 1) / 2 + 1)
    have h2σ : σ (2 : L) = 2 := map_ofNat σ 2
    rw [map_div₀, map_sub, map_one, h2σ, hσα]
    ring
  have hβ_iff : βB ∈ IsLocalRing.maximalIdeal B ↔ βB + 1 ∈ IsLocalRing.maximalIdeal B := by
    rw [heσ_mem βB, heσ_β, Ideal.neg_mem_iff]
  have hboth : βB ∈ IsLocalRing.maximalIdeal B ∧ βB + 1 ∈ IsLocalRing.maximalIdeal B := by
    rcases hmem_or with h | h
    · exact ⟨h, hβ_iff.mp h⟩
    · exact ⟨hβ_iff.mpr h, h⟩
  have h1M : (1 : B) ∈ IsLocalRing.maximalIdeal B := by
    have h1 : (1 : B) = (βB + 1) - βB := by ring
    rw [h1]
    exact Ideal.sub_mem _ hboth.2 hboth.1
  exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one h1M

private theorem hahn_rat_real_isCanonicalPHenselian_two :
    (HahnSeries.valuation ℚ ℝ).valuationSubring.IsCanonicalPHenselian 2 := by
  let R := HahnSeries ℚ ℝ
  let A := (HahnSeries.valuation ℚ ℝ).valuationSubring
  have hcz : CharZero R := charZero_of_injective_ringHom HahnSeries.C_injective
  have hA_ne : A ≠ ⊤ := HahnSeries.ne_top_valuationSubring_of_nontrivial ℚ ℝ
  have hA_pH : A.IsPHenselian 2 := A.isPHenselian_of_henselianLocalRing 2
  refine ⟨hA_pH, fun U hU ↦ ?_, fun _ _ ↦ hA_ne⟩
  by_contra hinc
  push Not at hinc
  obtain ⟨hnotAU, hnotUA⟩ := hinc
  have hU_ne : U ≠ ⊤ := fun htop ↦ hnotAU (htop ▸ ValuationSubring.le_top A)
  have hAU_top : A ⊔ U = ⊤ := by
    by_contra hW_ne
    have hW_eq : A ⊔ U = A :=
      A.eq_of_le_of_ne_top_of_hasRankOne hahn_rat_real_hasRankOne le_sup_left hW_ne
    exact hnotUA (le_sup_right.trans hW_eq.le)
  have h2_ne : (2 : R) ≠ 0 := by have _ := hcz; norm_num
  obtain ⟨t, -, htA, htU⟩ :=
    ValuationSubring.exists_approx_one_zero_of_sup_eq_top hA_ne hU_ne hAU_top one_ne_zero h2_ne
  rw [map_one] at htA
  have htA_mem : t ∈ A := (A.valuation_le_one_iff t).mp htA.le
  have ht_c0 : t.coeff 0 = 0 := by
    by_cases ht0 : t = 0
    · simp [ht0]
    · have hinv_nmem : t⁻¹ ∉ A := fun hmem ↦ by
        have hle := (A.valuation_le_one_iff t⁻¹).mpr hmem
        rw [map_inv₀] at hle
        exact not_le_of_gt ((one_lt_inv₀ (zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr ht0))).mpr
          htA) hle
      have hord : t.orderTop ≠ 0 := fun h0 ↦ hinv_nmem
        ((HahnSeries.mem_valuation_valuationSubring_iff t⁻¹).mpr
          (HahnSeries.mem_nonnegSubring_iff.mp
            ((HahnSeries.mem_nonnegSubring_and_inv_mem_iff ht0).mpr h0).2))
      exact (HahnSeries.orderTop_pos_iff_coeff_zero_eq_zero_of_nonneg
        ((HahnSeries.mem_valuation_valuationSubring_iff t).mp htA_mem)).mp
          (lt_of_le_of_ne ((HahnSeries.mem_valuation_valuationSubring_iff t).mp htA_mem)
            (Ne.symm hord))
  let x : R := 2 * t - 1
  have hxA : x ∈ A := A.toSubring.sub_mem (A.toSubring.mul_mem (natCast_mem A 2) htA_mem) A.one_mem
  have hx_c0 : x.coeff 0 < 0 := by
    have hc : x.coeff 0 = 2 * t.coeff 0 - 1 := by
      dsimp [x]
      rw [HahnSeries.coeff_sub, two_mul, HahnSeries.coeff_add, HahnSeries.coeff_one]
      simp only [↓reduceIte]
      ring
    rw [hc, ht_c0]
    norm_num
  have hnsq : ¬ IsSquare x := hahn_rat_real_not_isSquare_of_coeff_zero_neg hxA hx_c0
  let m : R := -(1 - t) / 2
  have hm_lt : U.valuation m < 1 := by
    dsimp [m]
    rw [map_div₀, Valuation.map_neg]
    exact (div_lt_one₀ (zero_lt_iff.mpr (U.valuation.ne_zero_iff.mpr h2_ne))).mpr htU
  have hmU : m ∈ U := (U.valuation_le_one_iff m).mp hm_lt.le
  let mU : U := ⟨m, hmU⟩
  have hmM : mU ∈ IsLocalRing.maximalIdeal U := (U.valuation_lt_one_iff mU).mpr hm_lt
  have hsq_m : IsSquare (1 + 4 * (mU : R)) :=
    @isSquare_one_add_four_mul_of_isPHenselian_two R _ hcz U hU mU hmM
  have hx_eq : x = 1 + 4 * (mU : R) := by
    change 2 * t - 1 = 1 + 4 * (-(1 - t) / 2)
    have h42 : (4 : R) * (-(1 - t) / 2) = 2 * (t - 1) := by
      have h4 : (4 : R) = 2 * 2 := by norm_num
      rw [h4, mul_assoc, mul_div_cancel₀ _ h2_ne]
      ring
    rw [h42]
    ring
  exact hnsq (hx_eq ▸ hsq_m)

private lemma polynomial_exists_pos_or_neg_gt (P : ℝ[X]) (hP : P ≠ 0) :
    ∃ M : ℝ, (∀ x : ℝ, M < x → 0 < P.eval x) ∨ (∀ x : ℝ, M < x → P.eval x < 0) := by
  let n := P.natDegree
  let c := P.leadingCoeff
  have hc0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  let S : ℝ := ∑ i ∈ Finset.range n, |P.coeff i|
  let M : ℝ := max 1 (S / |c|)
  have hbound : ∀ x : ℝ, M < x → |∑ i ∈ Finset.range n, P.coeff i * x ^ i| < |c * x ^ n| := by
    intro x hx
    have hx1 : 1 < x := (le_max_left 1 (S / |c|)).trans_lt hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hS : S / |c| < x := (le_max_right 1 (S / |c|)).trans_lt hx
    have hScx : S < |c| * x := by
      rw [mul_comm]
      exact (div_lt_iff₀ (abs_pos.mpr hc0)).mp hS
    have hsum_le : |∑ i ∈ Finset.range n, P.coeff i * x ^ i| ≤ S * x ^ (n - 1) := by
      calc |∑ i ∈ Finset.range n, P.coeff i * x ^ i|
          ≤ ∑ i ∈ Finset.range n, |P.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range n, |P.coeff i| * x ^ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg hx0.le i)]
        _ ≤ ∑ i ∈ Finset.range n, |P.coeff i| * x ^ (n - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hin : i ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1.le hin) (abs_nonneg _)
        _ = S * x ^ (n - 1) := (Finset.sum_mul _ _ _).symm
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · simp only [hn0, Finset.range_zero, Finset.sum_empty, abs_zero, pow_zero, mul_one]
      exact abs_pos.mpr hc0
    · have hpow_pos : 0 < x ^ (n - 1) := pow_pos hx0 (n - 1)
      have hpow_n : x ^ n = x * x ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn_pos]
      have hlt : S * x ^ (n - 1) < |c * x ^ n| := by
        rw [abs_mul, abs_of_pos (pow_pos hx0 n), hpow_n, ← mul_assoc]
        exact mul_lt_mul_of_pos_right hScx hpow_pos
      exact hsum_le.trans_lt hlt
  have heval : ∀ x : ℝ, P.eval x = c * x ^ n + ∑ i ∈ Finset.range n, P.coeff i * x ^ i := by
    intro x
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  rcases hc0.lt_or_gt with hcn | hcp
  · refine ⟨M, Or.inr fun x hx ↦ ?_⟩
    have hx0 : 0 < x := zero_lt_one.trans ((le_max_left 1 (S / |c|)).trans_lt hx)
    have hcx_neg : c * x ^ n < 0 := mul_neg_of_neg_of_pos hcn (pow_pos hx0 n)
    have hb := (abs_lt.mp (hbound x hx)).2
    rw [abs_of_neg hcx_neg] at hb
    rw [heval x]
    linarith
  · refine ⟨M, Or.inl fun x hx ↦ ?_⟩
    have hx0 : 0 < x := zero_lt_one.trans ((le_max_left 1 (S / |c|)).trans_lt hx)
    have hcx_pos : 0 < c * x ^ n := mul_pos hcp (pow_pos hx0 n)
    have hb := (abs_lt.mp (hbound x hx)).1
    rw [abs_of_pos hcx_pos] at hb
    rw [heval x]
    linarith

private noncomputable def orderedRingTermToPoly {R : Type*} [CommRing R] :
    (Language.ring.sum Language.order).Term (Fin 1) → R[X]
  | .var _ => Polynomial.X
  | .func (.inl ringFunc.add) ts => orderedRingTermToPoly (ts 0) + orderedRingTermToPoly (ts 1)
  | .func (.inl ringFunc.mul) ts => orderedRingTermToPoly (ts 0) * orderedRingTermToPoly (ts 1)
  | .func (.inl ringFunc.neg) ts => -orderedRingTermToPoly (ts 0)
  | .func (.inl ringFunc.zero) _ => 0
  | .func (.inl ringFunc.one) _ => 1
  | .func (.inr f) _ => Empty.elim f

private lemma realize_eq_eval_orderedRingTermToPoly {R : Type*} [CommRing R]
    [FirstOrder.Ring.CompatibleRing R] [Language.order.Structure R]
    (t : (Language.ring.sum Language.order).Term (Fin 1)) (v : Fin 1 → R) :
    t.realize v = (orderedRingTermToPoly (R := R) t).eval (v 0) := by
  induction t with
  | var i => rw [Subsingleton.elim i 0]; simp [orderedRingTermToPoly]
  | func f ts ih =>
    rw [Term.realize_func]
    rcases f with f | f
    · rw [LHom.funMap_sumInl]
      cases f with
      | add =>
        change Structure.funMap FirstOrder.Ring.addFunc _ = _
        simp [orderedRingTermToPoly, ih]
      | mul =>
        change Structure.funMap FirstOrder.Ring.mulFunc _ = _
        simp [orderedRingTermToPoly, ih]
      | neg =>
        change Structure.funMap FirstOrder.Ring.negFunc _ = _
        simp [orderedRingTermToPoly, ih]
      | zero =>
        change Structure.funMap FirstOrder.Ring.zeroFunc _ = _
        simp [orderedRingTermToPoly]
      | one =>
        change Structure.funMap FirstOrder.Ring.oneFunc _ = _
        simp [orderedRingTermToPoly]
    · exact Empty.elim f

private lemma eventually_const_of_isQF_orderedRing
    {ψ : (Language.ring.sum Language.order).BoundedFormula (Fin 1) 0}
    (hψ : ψ.IsQF) :
    let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ∃ M : ℝ, (∀ x : ℝ, M < x → ψ.Realize ![x] default) ∨
      (∀ x : ℝ, M < x → ¬ ψ.Realize ![x] default) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  dsimp only
  induction hψ with
  | falsum => exact ⟨0, Or.inr fun _ _ h ↦ h⟩
  | of_isAtomic hA =>
    let proj : Fin 1 ⊕ Fin 0 → Fin 1 := Sum.elim id Fin.elim0
    have hsub : ∀ x : ℝ, Sum.elim (![x] : Fin 1 → ℝ) (default : Fin 0 → ℝ) =
        (![x] : Fin 1 → ℝ) ∘ proj := fun x ↦
      funext fun | .inl _ => rfl | .inr j => j.elim0
    cases hA with
    | equal t₁ t₂ =>
      let P : ℝ[X] :=
        orderedRingTermToPoly (t₁.relabel proj) - orderedRingTermToPoly (t₂.relabel proj)
      have hev : ∀ x : ℝ, (t₁.bdEqual t₂).Realize ![x] default ↔ P.eval x = 0 := fun x ↦ by
        simp only [BoundedFormula.realize_bdEqual, hsub, ← Term.realize_relabel,
          realize_eq_eval_orderedRingTermToPoly, eval_sub, sub_eq_zero, Matrix.cons_val_zero, P]
      by_cases hP : P = 0
      · exact ⟨0, Or.inl fun x _ ↦ (hev x).mpr (by rw [hP, eval_zero])⟩
      · obtain ⟨M, hpos | hneg⟩ := polynomial_exists_pos_or_neg_gt P hP
        · exact ⟨M, Or.inr fun x hx ↦ mt (hev x).mp (hpos x hx).ne'⟩
        · exact ⟨M, Or.inr fun x hx ↦ mt (hev x).mp (hneg x hx).ne⟩
    | rel r ts =>
      rcases r with r | r
      · exact Empty.elim r
      · cases r
        let rLe : (Language.ring.sum Language.order).Relations 2 := Sum.inr Language.orderRel.le
        let P : ℝ[X] := orderedRingTermToPoly ((ts 1).relabel proj) -
          orderedRingTermToPoly ((ts 0).relabel proj)
        have hev : ∀ x : ℝ, (rLe.boundedFormula ts).Realize ![x] default ↔ 0 ≤ P.eval x :=
          fun x ↦ by
            change Structure.RelMap (leSymb : (Language.ring.sum Language.order).Relations 2)
              (fun i ↦ (ts i).realize (Sum.elim ![x] default)) ↔ 0 ≤ P.eval x
            rw [relMap_leSymb, ← sub_nonneg]
            simp only [hsub, ← Term.realize_relabel, realize_eq_eval_orderedRingTermToPoly,
              eval_sub, Matrix.cons_val_zero, P]
        by_cases hP : P = 0
        · exact ⟨0, Or.inl fun x _ ↦ (hev x).mpr (by rw [hP, eval_zero])⟩
        · obtain ⟨M, hpos | hneg⟩ := polynomial_exists_pos_or_neg_gt P hP
          · exact ⟨M, Or.inl fun x hx ↦ (hev x).mpr (hpos x hx).le⟩
          · exact ⟨M, Or.inr fun x hx ↦ mt (hev x).mp (not_le_of_gt (hneg x hx))⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨M₁, hT₁ | hF₁⟩ := ih₁
    · obtain ⟨M₂, hT₂ | hF₂⟩ := ih₂
      · exact ⟨M₂, Or.inl fun x hx _ ↦ hT₂ x hx⟩
      · refine ⟨max M₁ M₂, Or.inr fun x hx himp ↦ ?_⟩
        exact hF₂ x ((le_max_right M₁ M₂).trans_lt hx)
          (himp (hT₁ x ((le_max_left M₁ M₂).trans_lt hx)))
    · exact ⟨M₁, Or.inl fun x hx h₁ ↦ False.elim (hF₁ x hx h₁)⟩

private theorem not_exists_nontrivial_zeroDefinable_real :
    ¬ ∃ B : ValuationSubring ℝ, B ≠ ⊤ ∧ B.IsZeroDefinable := by
  rintro ⟨B, hB_ne, φ, hφ⟩
  let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  let φ_or : (Language.ring.sum Language.order).Formula (Fin 1) := LHom.sumInl.onFormula φ
  have hQE := Structure.hasQuantifierElimination_orderedRing_of_isRealClosed ℝ
  obtain ⟨ψ, hψ_qf, hψ_iff⟩ := hQE.exists_isQF φ_or
  have hB_iff : ∀ x : ℝ, x ∈ B ↔ ψ.Realize ![x] default := fun x ↦ by
    rw [hφ x, ← LHom.realize_onFormula (LHom.sumInl :
      Language.ring →ᴸ Language.ring.sum Language.order) φ]
    exact (Formula.boundedFormula_realize_eq_realize φ_or ![x] default).symm.trans
      (hψ_iff ![x] default)
  obtain ⟨M, hIn | hOut⟩ := eventually_const_of_isQF_orderedRing hψ_qf
  · apply hB_ne
    ext y
    simp only [ValuationSubring.mem_top, iff_true]
    let m : ℝ := max (M + 1) (M + 1 - y)
    have hm1 : M < m := lt_of_lt_of_le (lt_add_one M) (le_max_left _ _)
    have hm2 : M < m + y := by
      have : M + 1 ≤ m + y := by
        have h := le_max_right (M + 1) (M + 1 - y)
        linarith
      linarith
    have hmB : m ∈ B := (hB_iff m).mpr (hIn m hm1)
    have hmyB : m + y ∈ B := (hB_iff (m + y)).mpr (hIn (m + y) hm2)
    have hy_eq : y = (m + y) - m := by ring
    rw [hy_eq]
    exact _root_.sub_mem hmyB hmB
  · obtain ⟨n, hn⟩ := exists_nat_gt M
    exact hOut (n : ℝ) hn ((hB_iff (n : ℝ)).mp (natCast_mem B n))

/-- **Hypothesis-sharpness counterexample (necessity of `p = 2 → ∃ i : F, i ^ 2 = -1`)**:
on `R = HahnSeries ℚ ℝ`, `R` has characteristic zero, admits a degree-`2` Galois extension, has no
square root of `-1`, and carries the nontrivial canonical `2`-Henselian Hahn valuation subring
`A ≠ ⊤`, yet NO nontrivial valuation subring `W ≠ ⊤` of `R` is $\emptyset$-definable in
$\mathcal{L}_{\mathrm{ring}}$. -/
theorem not_exists_nontrivial_zeroDefinable_hahn_rat_real :
    let R := HahnSeries ℚ ℝ
    let A := (HahnSeries.valuation ℚ ℝ).valuationSubring
    CharZero R ∧ HasDegreePGaloisExt R 2 ∧ (¬ ∃ i : R, i ^ 2 = -1) ∧
      A ≠ ⊤ ∧ A.IsCanonicalPHenselian 2 ∧
      ¬ ∃ W : ValuationSubring R, W ≠ ⊤ ∧ W.IsZeroDefinable := by
  dsimp only
  let R := HahnSeries ℚ ℝ
  let A := (HahnSeries.valuation ℚ ℝ).valuationSubring
  have _ : CharZero R := charZero_of_injective_ringHom HahnSeries.C_injective
  have hNoI : ¬ ∃ i : R, i ^ 2 = -1 := by
    rintro ⟨i, hi⟩
    refine hahn_rat_real_not_isSquare_of_coeff_zero_neg (A.toSubring.neg_mem A.one_mem)
      (by rw [HahnSeries.coeff_neg, HahnSeries.coeff_one]; norm_num) ⟨i, ?_⟩
    rw [← sq, hi]
  have hGal : HasDegreePGaloisExt R 2 := by
    let f : R[X] := X ^ 2 + 1
    have hdeg : f.natDegree = 2 := by dsimp [f]; rw [← C_1, natDegree_X_pow_add_C]
    have hirr : Irreducible f := by
      have hf_eq : f = X ^ 2 - C (-1 : R) := by
        dsimp [f]; rw [map_neg, map_one, sub_neg_eq_add]
      rw [hf_eq, show (2 : ℕ) = 2 ^ 1 by decide]
      exact (PaperLib.Polynomial.irreducible_X_pow_two_pow_sub_C_iff one_ne_zero).mpr
        ⟨fun b hb ↦ hNoI ⟨b, hb⟩, fun h ↦ by omega⟩
    let K := AdjoinRoot f
    have _ : Fact (Irreducible f) := ⟨hirr⟩
    have _ : FiniteDimensional R K :=
      Module.Finite.of_basis (AdjoinRoot.powerBasis hirr.ne_zero).basis
    have hfinK : Module.finrank R K = 2 := by
      rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg]
    have _ : Algebra.IsQuadraticExtension R K := ⟨hfinK⟩
    have _ : NeZero (2 : R) := ⟨two_ne_zero⟩
    have hGalK : IsGalois R K :=
      (PaperLib.Algebra.isQuadraticExtension_iff_isGalois_and_card_aut_eq_two.mp
        inferInstance).2.1
    exact ⟨K, inferInstance, inferInstance, inferInstance, hGalK, hfinK⟩
  have hA_ne : A ≠ ⊤ := HahnSeries.ne_top_valuationSubring_of_nontrivial ℚ ℝ
  have hA_can : A.IsCanonicalPHenselian 2 := hahn_rat_real_isCanonicalPHenselian_two
  have _ : IsRealClosed R := isRealClosed_hahn_rat_real
  have hNotDef : ¬ ∃ W : ValuationSubring R, W ≠ ⊤ ∧ W.IsZeroDefinable := by
    rintro ⟨W, hW_ne, hW_def⟩
    let _ := FirstOrder.Ring.compatibleRingOfRing R
    have hElem : RingElemEquiv R ℝ :=
      FirstOrder.OrderedRing.elementarilyEquivalent_ring_real_of_isRealClosed R
    obtain ⟨B, hB_def, hWB⟩ := hW_def.exists_valElemEquiv_of_ringElemEquiv hElem
    have hB_ne : B ≠ ⊤ := fun htop ↦ hW_ne (by
      by_contra hne
      exact (hWB.ne_top_iff.mp hne) htop)
    exact not_exists_nontrivial_zeroDefinable_real ⟨B, hB_ne, hB_def⟩
  exact ⟨inferInstance, hGal, hNoI, hA_ne, hA_can, hNotDef⟩

/-! ### 2. Definability from Independent Defect and Deeply Ramified Rank-One Fields -/

/-- **Definable Henselian Coarsening from Independent Defect** (M. Ketelsen, S. Ramello, and
P. Szewczyk, *Definable Henselian valuations in positive residue characteristic*, J. Symbolic Logic
(2024), DOI `10.1017/jsl.2024.51`, Theorem 4.11):
if `(K, A)` is a Henselian valued field admitting a degree-`p` Galois extension `L = K(θ)` with
independent defect, then there exist an $\mathcal{L}_{\mathrm{ring}}$-formula
`φ(x, y_0, ..., y_{p-1})` without parameters and a nontrivial Henselian coarsening `W` of `A`
defined in `K` by `φ` evaluated at the coefficients
`((minpoly K θ).coeff 0, ..., (minpoly K θ).coeff (p - 1))`. -/
theorem exists_formula_coarsening_of_isIndependentDefect
    {p : ℕ} [Fact p.Prime] {K L : Type u} [_root_.Field K] [_root_.Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (A : ValuationSubring K) [HenselianLocalRing A]
    (hIndep : A.IsIndependentDefect (A.algebraicExtension L)
      (A.comap_algebraicExtension (L := L)) p)
    {theta : L} (hPrim : IntermediateField.adjoin K ({theta} : Set L) = ⊤) :
    ∃ (phi : Language.ring.Formula (Fin 1 ⊕ Fin p)) (W : ValuationSubring K),
      A ≤ W ∧ W ≠ ⊤ ∧ HenselianLocalRing W ∧
      ∀ x : K, x ∈ W ↔
        @Language.Formula.Realize Language.ring K
          (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ phi
          (Sum.elim ![x] (fun i : Fin p ↦ (minpoly K theta).coeff (i : ℕ))) := by
  obtain ⟨hAW, hW_ne, hHW, hW_alg, he, hS1, hS2⟩ := independentDefect_coarsening_spec A hIndep
  let W := (localizationAtPrime (A.algebraicExtension L)
    (A.ramificationIdeal (A.algebraicExtension L)) hIndep.2.2.2.1).comap (algebraMap K L)
  let _ : HenselianLocalRing W := hHW
  have hdeg : Module.finrank K L = p := hIndep.2.1
  have he' : ∀ y : L, y ≠ 0 → ∃ k : K, k ≠ 0 ∧
      y / algebraMap K L k ∈ W.algebraicExtension L ∧
      (y / algebraMap K L k)⁻¹ ∈ W.algebraicExtension L := by
    rw [hW_alg]; exact he
  have hS1' : ∀ y : L, y ∈ (W.algebraicExtension L).nonunits → y ≠ 0 →
      ∃ (σ : L ≃ₐ[K] L) (a : L), a ≠ 0 ∧ σ a / a - 1 ≠ 0 ∧
        y / (σ a / a - 1) ∈ W.algebraicExtension L := by
    rw [hW_alg]; exact hS1
  have hS2' : ∀ (σ : L ≃ₐ[K] L) (a : L), a ≠ 0 →
      σ a / a - 1 ∈ (W.algebraicExtension L).nonunits := by
    rw [hW_alg]; exact hS2
  obtain ⟨φ, hφ⟩ := exists_formula_of_ramification_spec.{u} (p := p)
  exact ⟨φ, W, hAW, hW_ne, hHW, hφ hdeg W hW_ne hPrim he' hS1' hS2'⟩

/-- Parameter-definable Henselian coarsening from an independent-defect degree-`p` Galois extension
(`Ketelsen–Ramello–Szewczyk 2024, Theorem 4.11`). -/
theorem isRingDefinable_coarsening_of_isIndependentDefect
    {p : ℕ} [Fact p.Prime] {K L : Type u} [_root_.Field K] [_root_.Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (A : ValuationSubring K) [HenselianLocalRing A]
    (hIndep : A.IsIndependentDefect (A.algebraicExtension L)
      (A.comap_algebraicExtension (L := L)) p) :
    ∃ W : ValuationSubring K, A ≤ W ∧ W ≠ ⊤ ∧ HenselianLocalRing W ∧ W.IsRingDefinable := by
  have _ : Algebra.IsSeparable K L := IsGalois.to_isSeparable
  obtain ⟨θ, hPrim⟩ := Field.exists_primitive_element K L
  obtain ⟨φ, W, hAW, hW_ne, hW_hens, hφ⟩ :=
    exists_formula_coarsening_of_isIndependentDefect A hIndep hPrim
  exact ⟨W, hAW, hW_ne, hW_hens, p, φ, fun i ↦ (minpoly K θ).coeff (i : ℕ), hφ⟩

/-- **Existence of Finite Separable Extension with Degree-$p$ Independent-Defect Galois Extension**
(M. Ketelsen, S. Ramello, and P. Szewczyk, J. Symbolic Logic (2024), DOI `10.1017/jsl.2024.51`,
Lemma 4.12; F.-V. Kuhlmann and A. Rzepka, Trans. Amer. Math. Soc. **376** (2023), no. 4,
2693–2738, Theorem 1.10):
if `(K, A)` is a non-defectless rank-one Henselian valued field of residue characteristic `p > 0`
such that either `K` is perfect of characteristic `p` or `K` has characteristic `0` with `A / (p)`
semi-perfect, then `K` admits a finite separable extension `K'` (containing a primitive `p`-th root
of unity `zeta`, and `√-1` when `p = 2`, if `CharZero K`) over which `A.algebraicExtension K'`
admits a degree-`p` Galois extension `L / K'` with independent defect. -/
theorem exists_finite_indepDefect_degP_extension
    {p : ℕ} [Fact p.Prime] {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    [HenselianLocalRing A] [CharP (ResidueField A) p] (hRank : A.HasRankOne)
    (hNotDef : ¬ A.IsDefectless)
    (hDeep : (CharP K p ∧ PerfectField K) ∨
      (CharZero K ∧ ∀ a : A, ∃ b : A, (p : A) ∣ a - b ^ p)) :
    ∃ (K' : Type u) (_ : _root_.Field K') (_ : Algebra K K') (_ : FiniteDimensional K K')
      (_ : Algebra.IsSeparable K K')
      (_ : CharZero K → ∃ zeta : K', IsPrimitiveRoot zeta p)
      (_ : CharZero K → p = 2 → ∃ i : K', i ^ 2 = -1)
      (L : Type u) (_ : _root_.Field L) (_ : Algebra K' L) (_ : FiniteDimensional K' L)
      (_ : IsGalois K' L),
      (A.algebraicExtension K').IsIndependentDefect
        ((A.algebraicExtension K').algebraicExtension L)
        ((A.algebraicExtension K').comap_algebraicExtension (L := L)) p := by
  obtain ⟨K', L, _, _, _, _, _, _, _, _, hIndep, hRoots⟩ :=
    exists_indepDefect_degP_separable_extension A hRank hNotDef hDeep
  have hcz : CharZero K → CharZero K' := fun _ ↦
    charZero_of_injective_algebraMap (algebraMap K K').injective
  exact ⟨K', inferInstance, inferInstance, inferInstance, inferInstance,
    fun h ↦ (hRoots (hcz h)).1, fun h hp2 ↦ (hRoots (hcz h)).2 hp2,
    L, inferInstance, inferInstance, inferInstance, inferInstance, hIndep⟩

/-- In the rank-one deeply ramified non-defectless case (in particular, when the residue field is
algebraically closed), `A` itself is $\emptyset$-definable. -/
theorem isZeroDefinable_of_not_isDefectless_isAlgClosed
    {p : ℕ} [Fact p.Prime] {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    [HenselianLocalRing A] [CharP (ResidueField A) p]
    (hRank : A.HasRankOne) (hNotDef : ¬ A.IsDefectless)
    (hDeep : (CharP K p ∧ PerfectField K) ∨
      (CharZero K ∧ ∀ a : A, ∃ b : A, (p : A) ∣ a - b ^ p)) :
    A.IsZeroDefinable := by
  obtain ⟨K', _, _, _, _, hζ, _, L, _, _, _, _, hIndep⟩ :=
    exists_finite_indepDefect_degP_extension A hRank hNotDef hDeep
  obtain ⟨α, hPrimK'⟩ := Field.exists_primitive_element K K'
  have hCharOrRoots : CharP K p ∨ ∃ ζ : K', IsPrimitiveRoot ζ p := by
    rcases hDeep with ⟨hcp, _⟩ | ⟨hcz, _⟩
    · exact Or.inl hcp
    · exact Or.inr (hζ hcz)
  obtain ⟨W', hA'W', hW'_ne, _, hW'_def⟩ :=
    isRingDefinable_coarsening_of_isIndependentDefect (A.algebraicExtension K') hIndep
  have hGalK' : HasDegreePGaloisExt K' p :=
    ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hIndep.2.1⟩
  exact isZeroDefinable_of_finiteExt_coarsening A hRank hPrimK' hGalK' hCharOrRoots
    W' hA'W' hW'_ne hW'_def

/-- **Zero-Definable Henselian Coarsening in the Rank-One Deeply Ramified Non-Defectless Case**
(F. Jahnke and J. Koenigsmann, *Definable henselian valuations*, J. Symbolic Logic **80** (2015),
no. 1, 85–99, Theorem 3.10; M. Ketelsen, S. Ramello, and P. Szewczyk, *Definable Henselian
valuations in positive residue characteristic*, J. Symbolic Logic (2024), DOI
`10.1017/jsl.2024.51`, Remark 4.10; F.-V. Kuhlmann and A. Rzepka, *The valuation theory of deeply
ramified fields and its connection with defect extensions*, Trans. Amer. Math. Soc. **376** (2023),
no. 4, 2693–2738, Theorem 1.10):
if `(K, A)` is a non-defectless rank-one Henselian valued field of residue characteristic `p > 0`
such that either `K` is perfect of characteristic `p` or `K` has characteristic `0` with `A / (p)`
semi-perfect (in particular, whenever `ResidueField A` is algebraically closed), then `K` admits a
nontrivial $\emptyset$-definable Henselian coarsening `W` of `A`. -/
theorem exists_zeroDefinable_coarsening_of_not_isDefectless_isAlgClosed
    {p : ℕ} [Fact p.Prime] {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    [HenselianLocalRing A] [CharP (ResidueField A) p]
    (hRank : A.HasRankOne) (hNotDef : ¬ A.IsDefectless)
    (hDeep : (CharP K p ∧ PerfectField K) ∨
      (CharZero K ∧ ∀ a : A, ∃ b : A, (p : A) ∣ a - b ^ p)) :
    ∃ W : ValuationSubring K, A ≤ W ∧ W ≠ ⊤ ∧ HenselianLocalRing W ∧ W.IsZeroDefinable :=
  ⟨A, le_rfl, ((hasRankOne_iff_ne_top_and_mulArchimedean A).mp hRank).1, inferInstance,
    isZeroDefinable_of_not_isDefectless_isAlgClosed A hRank hNotDef hDeep⟩

end PaperLib.ValuationSubring
