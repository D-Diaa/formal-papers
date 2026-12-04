/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.ChevalleyParam
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Basic

/-!
# Chevalley Big-Cell Isomorphism, Field Point Generation, and Iwahori Factorization

For a valid Dynkin type `t` and Chevalley datum `D : t.ChevalleyDatum ht`, let
`c_D = Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)`. Building on
`ChevalleyParam.ker_bigCellCoordMap_eq_kostantToralDefiningIdeal`, this module establishes:

1. **Localized big-cell isomorphism (`bigCell_of_isUnit_leading_weight_minors`)**: inverting `c_D`
   and the leading weight-block minors gives a ring isomorphism `H_loc ≃+* O_Ω[1/c_D]`, yielding a
   ring-level big-cell factorization over every commutative ring `A` in which `c_D` is a unit.
2. **Field point generation (`points_eq_elementaryPoints`)**: over every field `F` with
   `¬ ringChar F ∣ c_D`, every point `g ∈ D.points F` lies in `elementaryPoints D F`.
3. **Iwahori subgroup factorization (`mem_arcIwahori_iff_bigCell`)**: over `PowerSeries k`
   for a field `k` with `¬ ringChar k ∣ c_D`, the Iwahori subgroup `arcIwahori D k` factors
   as `U⁻(𝔪) · T_D(O) · U⁺(O)`.
-/

public section

open Multiplicative TauCeti TauCeti.DynkinType TauCeti.UniversalEnvelopingAlgebra WithConv

namespace AlgebraicGeometry.Parahoric

universe v

/-! ### 1. Localized Big-Cell Isomorphism and Ring-Level Characterization -/

section RingBigCell

variable {t : DynkinType} {ht : t.Valid}

/-- The product of the leading weight-block minors of the generic matrix in `O(GL_n)`. -/
private noncomputable def leadingMinorProdGL (D : t.ChevalleyDatum ht) :
    GeneralLinear.coordinateHopfAlgebra ℤ D.dim :=
  ∏ a : Fin (Fintype.card (Set.range D.weight)),
    ((GeneralLinear.genericMatrix ℤ D.dim).toSquareBlockProp
      (fun j => weightBlockRank D j ≤ a)).det

private theorem map_leadingMinorProdGL (D : t.ChevalleyDatum ht) {A : Type*} [CommRing A]
    [Algebra ℤ A] (g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
    ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm g).ofConv (leadingMinorProdGL D) =
      ∏ a : Fin (Fintype.card (Set.range D.weight)),
        ((g : Matrix (Fin D.dim) (Fin D.dim) A).toSquareBlockProp
          (fun j => weightBlockRank D j ≤ a)).det := by
  rw [leadingMinorProdGL, map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply]
  congr 1
  ext i j
  rw [Matrix.map_apply, Matrix.toSquareBlockProp_def, Matrix.toSquareBlockProp_def,
    Matrix.of_apply, Matrix.of_apply, GeneralLinear.genericMatrix_apply,
    GeneralLinear.pointsMulEquiv_symm_apply, GeneralLinear.generalLinearToPoint_apply]

private theorem map_leadingMinorProdGL_algHom (D : t.ChevalleyDatum ht) {A : Type*} [CommRing A]
    [Algebra ℤ A] (χ : GeneralLinear.coordinateHopfAlgebra ℤ D.dim →ₐ[ℤ] A) :
    χ (leadingMinorProdGL D) =
      ∏ a : Fin (Fintype.card (Set.range D.weight)),
        (((GeneralLinear.pointToGeneralLinear D.dim (toConv χ) :
          Matrix (Fin D.dim) (Fin D.dim) A)).toSquareBlockProp
            (fun j => weightBlockRank D j ≤ a)).det := by
  rw [leadingMinorProdGL, map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply]
  congr 1
  ext i j
  rw [Matrix.map_apply, Matrix.toSquareBlockProp_def, Matrix.toSquareBlockProp_def,
    Matrix.of_apply, Matrix.of_apply, GeneralLinear.genericMatrix_apply,
    GeneralLinear.pointToGeneralLinear_apply, WithConv.ofConv_toConv]

/-- The coordinate ring `H_ℤ = O(GL_n) ⧸ I_def` of `D.groupScheme`. -/
private abbrev ChevalleyCoordRing (D : t.ChevalleyDatum ht) : Type :=
  GeneralLinear.coordinateHopfAlgebra ℤ D.dim ⧸
    (kostantToralDefiningIdeal (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation
      D.lattice D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
      D.basis D.coordinateWeight).toIdeal

private noncomputable def chevalleyCoordQuotMap (D : t.ChevalleyDatum ht) :
    GeneralLinear.coordinateHopfAlgebra ℤ D.dim →+* ChevalleyCoordRing D :=
  Ideal.Quotient.mk _

/-- The injective ring homomorphism `H_ℤ →+* BigCellRing t` induced by `bigCellCoordMap D`. -/
private noncomputable def bigCellQuotMap (D : t.ChevalleyDatum ht) :
    ChevalleyCoordRing D →+* BigCellRing t :=
  Ideal.Quotient.lift _ (bigCellCoordMap D).toRingHom fun x hx => by
    rw [← ker_bigCellCoordMap_eq_kostantToralDefiningIdeal D] at hx
    exact RingHom.mem_ker.mp hx

private theorem bigCellQuotMap_injective (D : t.ChevalleyDatum ht) :
    Function.Injective (bigCellQuotMap D) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  apply Ideal.Quotient.eq.mpr
  rw [← ker_bigCellCoordMap_eq_kostantToralDefiningIdeal D, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact hab

private theorem isDomain_chevalleyCoordRing (D : t.ChevalleyDatum ht) :
    IsDomain (ChevalleyCoordRing D) := by
  let _ : IsDomain (BigCellRing t) := isDomain_bigCellRing t
  exact Function.Injective.isDomain (bigCellQuotMap D) (bigCellQuotMap_injective D)

private theorem isUnit_bigCellCoordMap_leadingMinorProdGL (D : t.ChevalleyDatum ht) :
    IsUnit (bigCellCoordMap D (leadingMinorProdGL D)) := by
  rw [bigCellCoordMap_apply, map_leadingMinorProdGL]
  refine Finset.prod_induction _ (fun x => IsUnit x) (fun _ _ ha hb => ha.mul hb) isUnit_one
    fun a _ => ?_
  have hL := blockUnitriangular_toDual_of_mem_negativePoints D (BigCellRing t)
    (bigCellParam_neg_mem D (BigCellRing t) (bigCellRootVar t))
  have hU := blockUnitriangular_of_mem_positivePoints D (BigCellRing t)
    (bigCellParam_pos_mem D (BigCellRing t) (bigCellRootVar t))
  have hp : ∀ ⦃i j : Fin D.dim⦄, weightBlockRank D j ≤ weightBlockRank D i →
      weightBlockRank D i ≤ a → weightBlockRank D j ≤ a := fun _ _ h1 h2 => h1.trans h2
  have hdet := Matrix.det_toSquareBlockProp_blockLDU hL hU hp
    (D := ((D.torusPoints (BigCellRing t) (bigCellTorusVar t) :
      Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t)) :
      Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t)))
  have hmat : ((bigCellUniversalPoint D :
      Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t)) :
      Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t)) =
      ((((negRootOrderedList t ht).map fun γ =>
          D.rootSubgroupPoints γ (BigCellRing t) (ofAdd (bigCellRootVar t γ))).prod :
        Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t)) :
        Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t)) *
      ((D.torusPoints (BigCellRing t) (bigCellTorusVar t) :
        Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t)) :
        Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t)) *
      ((((posRootOrderedList t ht).map fun γ =>
          D.rootSubgroupPoints γ (BigCellRing t) (ofAdd (bigCellRootVar t γ))).prod :
        Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t)) :
        Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t)) := by
    rw [bigCellUniversalPoint_def, bigCellParam_def]
    rfl
  change IsUnit (((((bigCellUniversalPoint D :
      Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t)) :
      Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t))).toSquareBlockProp _).det)
  rw [hmat, hdet]
  exact (prBlockTri_torusPoints D (BigCellRing t) (bigCellTorusVar t)
    (weightBlockRank D)).isUnit_det_toSquareBlockProp
    ((Matrix.isUnit_iff_isUnit_det _).mp
      ((D.torusPoints (BigCellRing t) (bigCellTorusVar t) :
        Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t)).isUnit)) hp

/-- **Step B**: over any commutative ring `A` in which `c_D` is a unit, every `g ∈ D.points A`
whose leading weight-block minors are units in `A` belongs to the big cell `bigCellParam D A`. -/
theorem bigCell_of_isUnit_leading_weight_minors (D : t.ChevalleyDatum ht) {A : Type v} [CommRing A]
    (hunit : IsUnit ((Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) : ℕ) : A))
    {g : D.points A}
    (hminors : ∀ a : Fin (Fintype.card (Set.range D.weight)),
      IsUnit (((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A).toSquareBlockProp
          (fun j => weightBlockRank D j ≤ a)).det) :
    ∃ (u : Fin t.numRoots → A) (s : Fin t.rank → Aˣ), bigCellParam D A u s = g := by
  let _ : IsDomain (BigCellRing t) := isDomain_bigCellRing t
  let _ : CharZero (BigCellRing t) := charZero_bigCellRing t
  let _ : IsDomain (ChevalleyCoordRing D) := isDomain_chevalleyCoordRing D
  let cD : ℕ := Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)
  let Δ_H : ChevalleyCoordRing D := chevalleyCoordQuotMap D (leadingMinorProdGL D)
  let H_loc := IntLocalizationAway ((cD : ChevalleyCoordRing D) * Δ_H)
  let O_loc := IntLocalizationAway (cD : BigCellRing t)
  have hΔ_unit_O : IsUnit (bigCellQuotMap D Δ_H) :=
    isUnit_bigCellCoordMap_leadingMinorProdGL D
  let μ_loc : H_loc →+* O_loc :=
    IsLocalization.Away.lift ((cD : ChevalleyCoordRing D) * Δ_H)
      (g := (algebraMap (BigCellRing t) O_loc).comp (bigCellQuotMap D)) <| by
      rw [RingHom.comp_apply, map_mul, map_natCast, map_mul]
      exact (IsLocalization.Away.algebraMap_isUnit (cD : BigCellRing t)).mul
        (hΔ_unit_O.map (algebraMap (BigCellRing t) O_loc))
  have hcD_ne0 : (cD : BigCellRing t) ≠ 0 := by
    exact_mod_cast (fundamentalGroupCard_pos D).ne'
  have hO_sub : Submonoid.powers (cD : BigCellRing t) ≤ nonZeroDivisors (BigCellRing t) := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hcD_ne0)
  have hO_inj : Function.Injective (algebraMap (BigCellRing t) O_loc) :=
    IsLocalization.injective O_loc hO_sub
  have hμ_inj : Function.Injective μ_loc := by
    intro x y hxy
    let S_H := Submonoid.powers ((cD : ChevalleyCoordRing D) * Δ_H)
    obtain ⟨⟨a, sa⟩, rfl⟩ := IsLocalization.mk'_surjective S_H x
    obtain ⟨⟨b, sb⟩, rfl⟩ := IsLocalization.mk'_surjective S_H y
    have hcross : μ_loc (algebraMap (ChevalleyCoordRing D) H_loc (a * sb.1)) =
        μ_loc (algebraMap (ChevalleyCoordRing D) H_loc (b * sa.1)) := by
      have ha : μ_loc (IsLocalization.mk' H_loc a sa) *
          μ_loc (algebraMap _ H_loc sa.1) = μ_loc (algebraMap _ H_loc a) := by
        rw [← map_mul, IsLocalization.mk'_spec]
      have hb : μ_loc (IsLocalization.mk' H_loc b sb) *
          μ_loc (algebraMap _ H_loc sb.1) = μ_loc (algebraMap _ H_loc b) := by
        rw [← map_mul, IsLocalization.mk'_spec]
      calc μ_loc (algebraMap _ H_loc (a * sb.1))
          = μ_loc (algebraMap _ H_loc a) * μ_loc (algebraMap _ H_loc sb.1) := by
              simp [map_mul]
        _ = μ_loc (IsLocalization.mk' H_loc a sa) * μ_loc (algebraMap _ H_loc sa.1) *
              μ_loc (algebraMap _ H_loc sb.1) := by rw [← ha]
        _ = μ_loc (IsLocalization.mk' H_loc b sb) * μ_loc (algebraMap _ H_loc sb.1) *
              μ_loc (algebraMap _ H_loc sa.1) := by rw [hxy]; ring
        _ = μ_loc (algebraMap _ H_loc (b * sa.1)) := by rw [hb, map_mul, map_mul]
    have hab : a * sb.1 = b * sa.1 := by
      apply bigCellQuotMap_injective D
      apply hO_inj
      simpa [μ_loc, IsLocalization.Away.lift_eq] using hcross
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap (ChevalleyCoordRing D) H_loc) (by rw [mul_comm, hab, mul_comm])
  -- Prove surjectivity of `μ_loc : H_loc →+* O_loc` by showing all generators lie in its range.
  have hμ_surj : Function.Surjective μ_loc := by
    let R_img : Subring O_loc := μ_loc.range
    have hcD_unit_R : IsUnit (cD : R_img) := by
      let inv_elt : H_loc := IsLocalization.Away.invSelf ((cD : ChevalleyCoordRing D) * Δ_H)
      refine isUnit_iff_exists_inv.mpr ⟨⟨μ_loc (algebraMap (ChevalleyCoordRing D) H_loc Δ_H *
          inv_elt), ⟨_, rfl⟩⟩, Subtype.ext ?_⟩
      change (cD : O_loc) * μ_loc (algebraMap (ChevalleyCoordRing D) H_loc Δ_H * inv_elt) = 1
      rw [← map_natCast μ_loc cD, ← map_mul]
      have h1 : (cD : H_loc) * (algebraMap (ChevalleyCoordRing D) H_loc Δ_H * inv_elt) = 1 := by
        rw [← map_natCast (algebraMap (ChevalleyCoordRing D) H_loc) cD, ← mul_assoc, ← map_mul]
        exact IsLocalization.Away.mul_invSelf ((cD : ChevalleyCoordRing D) * Δ_H)
      rw [h1, map_one]
    let g_loc : D.points O_loc :=
      (D.pointsPresentation (BigCellRing t)).map (D.pointsPresentation O_loc)
        (algebraMap (BigCellRing t) O_loc) (bigCellUniversalPoint D)
    have hg_loc_mem : ∀ r s : Fin D.dim,
        (((g_loc : Matrix.GeneralLinearGroup (Fin D.dim) O_loc) :
          Matrix (Fin D.dim) (Fin D.dim) O_loc) r s) ∈ R_img := by
      intro r s
      refine ⟨algebraMap (ChevalleyCoordRing D) H_loc
        (chevalleyCoordQuotMap D (GeneralLinear.genericMatrix ℤ D.dim r s)), ?_⟩
      simp only [μ_loc, IsLocalization.Away.lift_eq, RingHom.comp_apply]
      change algebraMap (BigCellRing t) O_loc (bigCellCoordMap D
        (GeneralLinear.genericMatrix ℤ D.dim r s)) = _
      rw [GeneralLinear.genericMatrix_apply, bigCellCoordMap_apply,
        GeneralLinear.pointsMulEquiv_symm_apply, GeneralLinear.generalLinearToPoint_apply,
        GeneralLinear.IntegralPointsPresentation.coe_map]
      rfl
    let M_R : Matrix (Fin D.dim) (Fin D.dim) R_img :=
      Matrix.of fun r s => ⟨(((g_loc : Matrix.GeneralLinearGroup (Fin D.dim) O_loc) :
        Matrix (Fin D.dim) (Fin D.dim) O_loc) r s), hg_loc_mem r s⟩
    have hM_R_map : M_R.map R_img.subtype =
        ((g_loc : Matrix.GeneralLinearGroup (Fin D.dim) O_loc) :
          Matrix (Fin D.dim) (Fin D.dim) O_loc) := by
      ext r s; rfl
    have hM_R_minors : ∀ a : Fin (Fintype.card (Set.range D.weight)),
        IsUnit ((M_R.toSquareBlockProp (fun j => weightBlockRank D j ≤ a)).det) := by
      intro a
      let minor_H : ChevalleyCoordRing D := chevalleyCoordQuotMap D
        (((GeneralLinear.genericMatrix ℤ D.dim).toSquareBlockProp
          (fun j => weightBlockRank D j ≤ a)).det)
      let rest_H : ChevalleyCoordRing D := ∏ b ∈ Finset.univ.erase a,
        chevalleyCoordQuotMap D (((GeneralLinear.genericMatrix ℤ D.dim).toSquareBlockProp
          (fun j => weightBlockRank D j ≤ b)).det)
      have hΔ_eq : Δ_H = minor_H * rest_H := by
        simp only [Δ_H, leadingMinorProdGL, map_prod, minor_H, rest_H]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      let inv_elt : H_loc := IsLocalization.Away.invSelf ((cD : ChevalleyCoordRing D) * Δ_H)
      refine isUnit_iff_exists_inv.mpr ⟨⟨μ_loc (algebraMap (ChevalleyCoordRing D) H_loc
          ((cD : ChevalleyCoordRing D) * rest_H) * inv_elt), ⟨_, rfl⟩⟩, Subtype.ext ?_⟩
      change R_img.subtype (M_R.toSquareBlockProp (fun j => weightBlockRank D j ≤ a)).det *
        μ_loc (algebraMap (ChevalleyCoordRing D) H_loc
          ((cD : ChevalleyCoordRing D) * rest_H) * inv_elt) = 1
      have hdet_eq : R_img.subtype (M_R.toSquareBlockProp (fun j => weightBlockRank D j ≤ a)).det =
          μ_loc (algebraMap (ChevalleyCoordRing D) H_loc minor_H) := by
        rw [RingHom.map_det, RingHom.mapMatrix_apply]
        have hb : (M_R.toSquareBlockProp (fun j => weightBlockRank D j ≤ a)).map R_img.subtype =
            (((g_loc : Matrix.GeneralLinearGroup (Fin D.dim) O_loc) :
              Matrix (Fin D.dim) (Fin D.dim) O_loc).toSquareBlockProp
                (fun j => weightBlockRank D j ≤ a)) := by
          ext i j; rfl
        rw [hb]
        simp only [μ_loc, IsLocalization.Away.lift_eq, RingHom.comp_apply, minor_H]
        change _ = algebraMap (BigCellRing t) O_loc
          (bigCellCoordMap D (((GeneralLinear.genericMatrix ℤ D.dim).toSquareBlockProp
            (fun j => weightBlockRank D j ≤ a)).det))
        rw [AlgHom.map_det, RingHom.map_det, AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply]
        congr 1
        ext i j
        rw [Matrix.map_apply, Matrix.map_apply, Matrix.toSquareBlockProp_def,
          Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.of_apply,
          GeneralLinear.genericMatrix_apply, bigCellCoordMap_apply,
          GeneralLinear.pointsMulEquiv_symm_apply, GeneralLinear.generalLinearToPoint_apply,
          GeneralLinear.IntegralPointsPresentation.coe_map]
        rfl
      rw [hdet_eq, ← map_mul]
      have h1 : algebraMap (ChevalleyCoordRing D) H_loc minor_H *
          (algebraMap (ChevalleyCoordRing D) H_loc ((cD : ChevalleyCoordRing D) * rest_H) *
            inv_elt) = 1 := by
        rw [← mul_assoc, ← map_mul]
        have hcomm : minor_H * ((cD : ChevalleyCoordRing D) * rest_H) =
            (cD : ChevalleyCoordRing D) * Δ_H := by rw [hΔ_eq]; ring
        rw [hcomm]
        exact IsLocalization.Away.mul_invSelf ((cD : ChevalleyCoordRing D) * Δ_H)
      rw [h1, map_one]
    obtain ⟨L_R, D_R, U_R, hL_R, hD_R, hD'_R, hU_R, hDdet_R, hM_eq⟩ :=
      (Matrix.exists_blockLDU_iff (b := weightBlockRank D) M_R).mp fun i =>
        hM_R_minors (weightBlockRank D i)
    -- Compare the block LDU over `R_img` (mapped into `O_loc`) with `g_loc = u⁻ * t * u⁺`.
    let u_loc : Fin t.numRoots → O_loc := fun γ => algebraMap (BigCellRing t) O_loc
      (bigCellRootVar t γ)
    let s_loc : Fin t.rank → O_locˣ := fun i => Units.map
      (algebraMap (BigCellRing t) O_loc).toMonoidHom (bigCellTorusVar t i)
    have hg_loc_eq : g_loc = bigCellParam D O_loc u_loc s_loc := by
      simpa [g_loc, bigCellUniversalPoint_def, u_loc, s_loc] using
        map_bigCellParam D (algebraMap (BigCellRing t) O_loc) (bigCellRootVar t) (bigCellTorusVar t)
    have hLDU_eq := Matrix.eq_of_blockLDU_eq
      (hL_R.map R_img.subtype) (hD_R.map R_img.subtype) (hD'_R.map R_img.subtype)
      (hU_R.map R_img.subtype)
      (blockUnitriangular_toDual_of_mem_negativePoints D O_loc (bigCellParam_neg_mem D O_loc u_loc))
      (prBlockTri_torusPoints D O_loc s_loc (weightBlockRank D))
      (prBlockTri_torusPoints D O_loc s_loc (OrderDual.toDual ∘ weightBlockRank D))
      (blockUnitriangular_of_mem_positivePoints D O_loc (bigCellParam_pos_mem D O_loc u_loc))
      (by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hDdet_R.map R_img.subtype) <| by
      have hm1 : L_R.map R_img.subtype * D_R.map R_img.subtype * U_R.map R_img.subtype =
          M_R.map R_img.subtype := by
        rw [hM_eq, Matrix.map_mul, Matrix.map_mul]
      rw [hm1, hM_R_map, hg_loc_eq, bigCellParam_def]
      rfl
    -- Extract torus variables and their inverses in `R_img`.
    have hs_mem : ∀ i : Fin t.rank,
        (s_loc i : O_loc) ∈ R_img ∧ (((s_loc i)⁻¹ : O_locˣ) : O_loc) ∈ R_img := by
      have hdiag_unit : ∀ j : Fin D.dim, IsUnit (D_R j j) := fun j => by
        have hdiag_R : D_R = Matrix.diagonal (fun j => D_R j j) := by
          ext a b
          have hab := congrFun (congrFun hLDU_eq.2.1 a) b
          change R_img.subtype (D_R a b) = _ at hab
          by_cases h : a = b
          · subst h; simp
          · rw [Matrix.diagonal_apply_ne _ h]
            simpa [D.coe_torusPoints, h] using hab
        rw [hdiag_R, Matrix.det_diagonal] at hDdet_R
        exact isUnit_of_dvd_unit
          (Finset.dvd_prod_of_mem (fun i => D_R i i) (Finset.mem_univ j)) hDdet_R
      have hchar_unit : ∀ w ∈ Submodule.span ℤ (Set.range D.coordinateWeight),
          ∃ u : R_imgˣ, (u : O_loc) = (torusCharacter s_loc w : O_loc) := fun w hw => by
        induction hw using Submodule.span_induction with
        | mem _ hx =>
          obtain ⟨j, rfl⟩ := hx
          obtain ⟨uj, huj⟩ := hdiag_unit j
          refine ⟨uj, ?_⟩
          have hj := congrFun (congrFun hLDU_eq.2.1 j) j
          change R_img.subtype (D_R j j) = _ at hj
          rw [← huj] at hj
          simpa [D.coe_torusPoints] using hj
        | zero => exact ⟨1, by rw [torusCharacter_zero]; rfl⟩
        | add x y _ _ hx hy =>
          obtain ⟨ux, hux⟩ := hx
          obtain ⟨uy, huy⟩ := hy
          refine ⟨ux * uy, ?_⟩
          simp [torusCharacter_add, ← hux, ← huy]
        | smul c x _ hx =>
          obtain ⟨ux, hux⟩ := hx
          refine ⟨ux ^ c, ?_⟩
          have hpow : (((ux ^ c : R_imgˣ) : R_img) : O_loc) =
              ((Units.map R_img.subtype.toMonoidHom ux) ^ c : O_locˣ) := by
            rw [← map_zpow]; rfl
          have hux' : Units.map R_img.subtype.toMonoidHom ux = torusCharacter s_loc x :=
            Units.ext hux
          rw [hpow, hux', torusCharacter_zsmul]
      intro i
      have hmem : Pi.single (M := fun _ => ℤ) i (1 : ℤ) ∈
          Submodule.span ℤ (Set.range D.coordinateWeight) := by
        rw [D.span_range_coordinateWeight_eq_top]; trivial
      obtain ⟨ui, hui⟩ := hchar_unit _ hmem
      simp only [torusCharacter_single, zpow_one] at hui
      have hui_eq : Units.map R_img.subtype.toMonoidHom ui = s_loc i := Units.ext hui
      refine ⟨hui ▸ (ui : R_img).2, ?_⟩
      have hinv : (((ui⁻¹ : R_imgˣ) : R_img) : O_loc) = (((s_loc i)⁻¹ : O_locˣ) : O_loc) := by
        rw [← hui_eq, ← map_inv]; rfl
      exact hinv ▸ ((ui⁻¹ : R_imgˣ) : R_img).2
    -- Extract positive and negative root parameters in `R_img`.
    have hpos_mem := rootParams_mem_subring_of_list_prod_mem D R_img hcD_unit_R (t.weightDegree ht)
      u_loc (posRootOrderedList t ht) (posRootOrderedList_nodup t ht)
      (fun γ hγ => t.weightDegree_root_pos ht ((mem_posRootOrderedList t ht γ).mp hγ))
      (posRootOrderedList_pairwise t ht) fun r s => by
        have hrs := congrFun (congrFun hLDU_eq.2.2 r) s
        rw [← hrs]
        exact (U_R r s).2
    have hneg_mem := rootParams_mem_subring_of_list_prod_mem D R_img hcD_unit_R
      (-(t.weightDegree ht)) u_loc (negRootOrderedList t ht) (negRootOrderedList_nodup t ht)
      (fun γ hγ => by
        simpa using neg_pos.mpr
          (t.weightDegree_root_neg ht ((mem_negRootOrderedList t ht γ).mp hγ)))
      (negRootOrderedList_pairwise t ht) fun r s => by
        have hrs := congrFun (congrFun hLDU_eq.1 r) s
        rw [← hrs]
        exact (L_R r s).2
    have hu_mem : ∀ γ : Fin t.numRoots, u_loc γ ∈ R_img := fun γ => by
      by_cases hp : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)
      · exact hpos_mem γ ((mem_posRootOrderedList t ht γ).mpr hp)
      · exact hneg_mem γ ((mem_negRootOrderedList t ht γ).mpr
          ((not_mem_posRoots_iff_mem_negRoots _ _ _).mp hp))
    -- Every element of `O_loc` lies in `R_img`.
    have hpoly_mem : ∀ p : BigCellPoly t,
        algebraMap (BigCellRing t) O_loc (algebraMap (BigCellPoly t) (BigCellRing t) p) ∈
          R_img := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C z =>
        simp
      | add p q hp hq =>
        simpa [map_add] using R_img.add_mem hp hq
      | mul_X p v hp =>
        rw [map_mul, map_mul]
        refine R_img.mul_mem hp ?_
        cases v with
        | inl γ => rw [← bigCellRootVar_def]; exact hu_mem γ
        | inr i => rw [← coe_bigCellTorusVar]; exact (hs_mem i).1
    have hring_mem : ∀ x : BigCellRing t, algebraMap (BigCellRing t) O_loc x ∈ R_img := by
      intro x
      let S_B : Submonoid (BigCellPoly t) := Submonoid.powers (bigCellTorusProd t)
      obtain ⟨⟨p, sp⟩, rfl⟩ := IsLocalization.mk'_surjective S_B x
      obtain ⟨k, hk⟩ := sp.2
      have hmk : algebraMap (BigCellRing t) O_loc
          (IsLocalization.mk' (BigCellRing t) p sp) =
          algebraMap (BigCellRing t) O_loc (algebraMap (BigCellPoly t) (BigCellRing t) p) *
            (∏ i : Fin t.rank, (((s_loc i)⁻¹ : O_locˣ) : O_loc)) ^ k := by
        have hsp_eq : (sp : BigCellPoly t) = (bigCellTorusProd t) ^ k := hk.symm
        have hunit_prod : IsUnit (algebraMap (BigCellRing t) O_loc
            (algebraMap (BigCellPoly t) (BigCellRing t) (sp : BigCellPoly t))) := by
          rw [hsp_eq, map_pow, map_pow]
          exact ((IsLocalization.Away.algebraMap_isUnit (bigCellTorusProd t)).map _).pow k
        apply hunit_prod.mul_right_cancel
        rw [← map_mul, IsLocalization.mk'_spec, mul_assoc, hsp_eq]
        have hprod_inv : (∏ i : Fin t.rank, (((s_loc i)⁻¹ : O_locˣ) : O_loc)) ^ k *
            algebraMap (BigCellRing t) O_loc
              (algebraMap (BigCellPoly t) (BigCellRing t) ((bigCellTorusProd t) ^ k)) = 1 := by
          rw [map_pow, map_pow, ← mul_pow]
          have h1 : (∏ i : Fin t.rank, (((s_loc i)⁻¹ : O_locˣ) : O_loc)) *
              algebraMap (BigCellRing t) O_loc
                (algebraMap (BigCellPoly t) (BigCellRing t) (bigCellTorusProd t)) = 1 := by
            have hdef : algebraMap (BigCellPoly t) (BigCellRing t) (bigCellTorusProd t) =
                ∏ i : Fin t.rank, algebraMap (BigCellPoly t) (BigCellRing t)
                  (MvPolynomial.X (Sum.inr i)) := by
              rw [← map_prod]; exact congrArg _ (bigCellTorusProd_def t)
            rw [hdef, map_prod, ← Finset.prod_mul_distrib]
            refine Finset.prod_eq_one fun i _ => ?_
            rw [← coe_bigCellTorusVar]
            change (((s_loc i)⁻¹ : O_locˣ) : O_loc) * (s_loc i : O_loc) = 1
            exact Units.inv_mul (s_loc i)
          rw [h1, one_pow]
        rw [hprod_inv, mul_one]
      rw [hmk]
      exact R_img.mul_mem (hpoly_mem p)
        (R_img.pow_mem (R_img.prod_mem fun i _ => (hs_mem i).2) k)
    intro y
    let S_O : Submonoid (BigCellRing t) := Submonoid.powers (cD : BigCellRing t)
    obtain ⟨⟨x, so⟩, rfl⟩ := IsLocalization.mk'_surjective S_O y
    obtain ⟨k, hk⟩ := so.2
    obtain ⟨uc, huc⟩ := hcD_unit_R
    have hmk : IsLocalization.mk' O_loc x so =
        algebraMap (BigCellRing t) O_loc x * (((uc⁻¹ : R_imgˣ) : R_img) : O_loc) ^ k := by
      have hso_eq : (so : BigCellRing t) = (cD : BigCellRing t) ^ k := hk.symm
      have hu : IsUnit (algebraMap (BigCellRing t) O_loc (so : BigCellRing t)) := by
        rw [hso_eq, map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit (cD : BigCellRing t)).pow k
      apply hu.mul_right_cancel
      rw [IsLocalization.mk'_spec, mul_assoc, hso_eq]
      have h1 : (((uc⁻¹ : R_imgˣ) : R_img) : O_loc) * (cD : O_loc) = 1 := by
        have huc' : (((uc : R_imgˣ) : R_img) : O_loc) = (cD : O_loc) := by
          simpa using congrArg (R_img.subtype : R_img → O_loc) huc
        rw [← huc']
        have hmul := congrArg (R_img.subtype : R_img → O_loc) (Units.inv_mul uc)
        rwa [map_mul, map_one] at hmul
      have hk' : (((uc⁻¹ : R_imgˣ) : R_img) : O_loc) ^ k *
          algebraMap (BigCellRing t) O_loc ((cD : BigCellRing t) ^ k) = 1 := by
        rw [map_pow, map_natCast, ← mul_pow, h1, one_pow]
      rw [hk', mul_one]
    have hy_mem : IsLocalization.mk' O_loc x so ∈ R_img := by
      rw [hmk]
      exact R_img.mul_mem (hring_mem x) (R_img.pow_mem ((uc⁻¹ : R_imgˣ) : R_img).2 k)
    exact hy_mem
  -- Use `μ_loc⁻¹` to read off the big-cell coordinates of `g`.
  let μ_equiv : H_loc ≃+* O_loc := RingEquiv.ofBijective μ_loc ⟨hμ_inj, hμ_surj⟩
  let φ_g : ChevalleyCoordRing D →+* A :=
    Ideal.Quotient.lift _
      (((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm g.1).ofConv).toRingHom
      fun x hx => (D.mem_points_iff A g.1).mp g.2 x hx
  let φ_g_loc : H_loc →+* A :=
    IsLocalization.Away.lift ((cD : ChevalleyCoordRing D) * Δ_H) (g := φ_g) <| by
      rw [map_mul, map_natCast]
      refine hunit.mul ?_
      change IsUnit (((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm g.1).ofConv
        (leadingMinorProdGL D))
      rw [map_leadingMinorProdGL]
      exact Finset.prod_induction _ (fun x => IsUnit x) (fun _ _ ha hb => ha.mul hb) isUnit_one
        fun a _ => hminors a
  let ψ : BigCellRing t →+* A :=
    (φ_g_loc.comp μ_equiv.symm.toRingHom).comp (algebraMap (BigCellRing t) O_loc)
  let u : Fin t.numRoots → A := fun γ => ψ (bigCellRootVar t γ)
  let s : Fin t.rank → Aˣ := fun i => Units.map ψ.toMonoidHom (bigCellTorusVar t i)
  refine ⟨u, s, ?_⟩
  have hψ_eq : (D.pointsPresentation (BigCellRing t)).map (D.pointsPresentation A) ψ
      (bigCellUniversalPoint D) = g := by
    apply Subtype.ext
    apply Units.ext
    ext r s'
    rw [GeneralLinear.IntegralPointsPresentation.coe_map]
    change ψ (((bigCellUniversalPoint D : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t)) :
      Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t)) r s') = _
    have hx : (((bigCellUniversalPoint D : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t)) :
        Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t)) r s') =
        bigCellQuotMap D (chevalleyCoordQuotMap D (GeneralLinear.genericMatrix ℤ D.dim r s')) := by
      change _ = bigCellCoordMap D (GeneralLinear.genericMatrix ℤ D.dim r s')
      rw [GeneralLinear.genericMatrix_apply, bigCellCoordMap_apply,
        GeneralLinear.pointsMulEquiv_symm_apply, GeneralLinear.generalLinearToPoint_apply]
    rw [hx]
    have hμ_app : algebraMap (BigCellRing t) O_loc
        (bigCellQuotMap D (chevalleyCoordQuotMap D (GeneralLinear.genericMatrix ℤ D.dim r s'))) =
        μ_equiv (algebraMap (ChevalleyCoordRing D) H_loc
          (chevalleyCoordQuotMap D (GeneralLinear.genericMatrix ℤ D.dim r s'))) := by
      change _ = μ_loc _
      simp [μ_loc, IsLocalization.Away.lift_eq]
    simp only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hμ_app, RingEquiv.symm_apply_apply]
    simp only [φ_g_loc, IsLocalization.Away.lift_eq, φ_g]
    change ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm g.1).ofConv
      (GeneralLinear.genericMatrix ℤ D.dim r s') = _
    rw [GeneralLinear.genericMatrix_apply, GeneralLinear.pointsMulEquiv_symm_apply,
      GeneralLinear.generalLinearToPoint_apply]
  rw [← hψ_eq, bigCellUniversalPoint_def, map_bigCellParam]

end RingBigCell

/-! ### 2. Field Point Generation and Iwahori Subgroup Factorization -/

section FieldGenerationAndIwahori

variable {t : DynkinType} {ht : t.Valid}

private theorem exists_borelSubgroup_valuationSubring_of_matrix_mem (D : t.ChevalleyDatum ht)
    {K : Type*} [Field K] (V : ValuationSubring K)
    (hunitV : IsUnit ((Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) : ℕ) : V))
    (b_K : D.points K) (hb_K : b_K ∈ D.borelSubgroup K)
    (hb_mat_V : ∀ r s : Fin D.dim,
      (((b_K : Matrix.GeneralLinearGroup (Fin D.dim) K) :
        Matrix (Fin D.dim) (Fin D.dim) K) r s) ∈ V ∧
      ((((b_K⁻¹ : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) :
        Matrix (Fin D.dim) (Fin D.dim) K) r s) ∈ V) :
    ∃ b_V ∈ D.borelSubgroup V,
      (D.pointsPresentation V).map (D.pointsPresentation K) V.subtype b_V = b_K := by
  obtain ⟨u_K, hu_K, s_K, hbu⟩ := (D.mem_borelSubgroup_iff K).mp hb_K
  have ht_V : ∀ j : Fin D.dim,
      (torusCharacter s_K (D.coordinateWeight j) : K) ∈ V ∧
      ((torusCharacter s_K (D.coordinateWeight j))⁻¹ : K) ∈ V := by
    intro j
    have hdiag : (((b_K : Matrix.GeneralLinearGroup (Fin D.dim) K) :
        Matrix (Fin D.dim) (Fin D.dim) K) j j) =
        (torusCharacter s_K (D.coordinateWeight j) : K) := by
      rw [← hbu]
      change ((((u_K : Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K) *
        ((D.torusPoints K s_K : Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K)) j j) = _
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · have hu1 := (blockUnitriangular_of_mem_positivePoints D K hu_K).apply_of_eq (i := j)
          (j := j) rfl
        simp [hu1, D.coe_torusPoints]
      · intro k _ hkj; simp [D.coe_torusPoints, hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    let s_inv : Fin t.rank → Kˣ := fun i => (s_K i)⁻¹
    have htor_inv : ∀ r s : Fin D.dim,
        (((D.torusPoints K s_inv : Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K) r s) =
          if r = s then ((torusCharacter s_K (D.coordinateWeight r))⁻¹ : K) else 0 := by
      intro r s
      by_cases hrs : r = s
      · subst hrs
        have hch : torusCharacter s_inv (D.coordinateWeight r) =
            (torusCharacter s_K (D.coordinateWeight r))⁻¹ :=
          eq_inv_of_mul_eq_one_left (by
            have hmul : s_inv * s_K = 1 := by funext i; exact inv_mul_cancel (s_K i)
            rw [← torusCharacter_mul, hmul, torusCharacter_one])
        simp [D.coe_torusPoints, hch]
      · simp [D.coe_torusPoints, hrs]
    have hdiag_inv : ((((b_K⁻¹ : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) :
        Matrix (Fin D.dim) (Fin D.dim) K) j j) =
        ((torusCharacter s_K (D.coordinateWeight j))⁻¹ : K) := by
      have hinv : b_K⁻¹ = D.torusPoints K s_inv * u_K⁻¹ := by
        have hse : s_K⁻¹ = s_inv := rfl
        rw [← hbu, mul_inv_rev, ← map_inv, hse]
      rw [hinv]
      change ((((D.torusPoints K s_inv : Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K) *
        (((u_K⁻¹ : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K)) j j) = _
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · have hu1 := (blockUnitriangular_of_mem_positivePoints D K (inv_mem hu_K)).apply_of_eq
          (i := j) (j := j) rfl
        rw [htor_inv j j, hu1, Matrix.one_apply_eq]
        simp
      · intro k _ hkj; rw [htor_inv j k]; simp [Ne.symm hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact ⟨hdiag ▸ (hb_mat_V j j).1, hdiag_inv ▸ (hb_mat_V j j).2⟩
  have hs_V : ∀ i : Fin t.rank, ∃ si : Vˣ, (si : K) = (s_K i : K) := by
    have hchar : ∀ w ∈ Submodule.span ℤ (Set.range D.coordinateWeight),
        ∃ uw : Vˣ, (uw : K) = (torusCharacter s_K w : K) := fun w hw => by
      induction hw using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨j, rfl⟩ := hx
        refine ⟨⟨⟨(torusCharacter s_K (D.coordinateWeight j) : K), (ht_V j).1⟩,
          ⟨((torusCharacter s_K (D.coordinateWeight j))⁻¹ : K), (ht_V j).2⟩,
          Subtype.ext (mul_inv_cancel₀ (torusCharacter s_K (D.coordinateWeight j)).ne_zero),
          Subtype.ext (inv_mul_cancel₀ (torusCharacter s_K (D.coordinateWeight j)).ne_zero)⟩, rfl⟩
      | zero => exact ⟨1, by rw [torusCharacter_zero]; rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨ux, hux⟩ := hx
        obtain ⟨uy, huy⟩ := hy
        exact ⟨ux * uy, by simp [torusCharacter_add, ← hux, ← huy]⟩
      | smul c x _ hx =>
        obtain ⟨ux, hux⟩ := hx
        refine ⟨ux ^ c, ?_⟩
        have hux' : Units.map V.subtype.toMonoidHom ux = torusCharacter s_K x := Units.ext hux
        have hpow : (((ux ^ c : Vˣ) : V) : K) =
            ((Units.map V.subtype.toMonoidHom ux) ^ c : Kˣ) := by rw [← map_zpow]; rfl
        rw [hpow, hux', torusCharacter_zsmul]
    intro i
    have hmem : Pi.single (M := fun _ => ℤ) i (1 : ℤ) ∈
        Submodule.span ℤ (Set.range D.coordinateWeight) := by
      rw [D.span_range_coordinateWeight_eq_top]; trivial
    obtain ⟨ui, hui⟩ := hchar _ hmem
    exact ⟨ui, by simpa [torusCharacter_single, zpow_one] using hui⟩
  choose s_V hs_V using hs_V
  have htor_map : (D.pointsPresentation V).map (D.pointsPresentation K) V.subtype
      (D.torusPoints V s_V) = D.torusPoints K s_K := by
    rw [D.map_torusPoints]
    congr 1; funext i; exact Units.ext (hs_V i)
  obtain ⟨f_K, hf_K⟩ := (mem_positivePoints_iff_exists_list_prod D K
    (posRootOrderedList_nodup t ht) (mem_posRootOrderedList t ht) u_K).mp hu_K
  let s_inv : Fin t.rank → Kˣ := fun i => (s_K i)⁻¹
  have htor_inv' : ∀ r s : Fin D.dim,
      (((D.torusPoints K s_inv : Matrix.GeneralLinearGroup (Fin D.dim) K) :
        Matrix (Fin D.dim) (Fin D.dim) K) r s) =
        if r = s then ((torusCharacter s_K (D.coordinateWeight r))⁻¹ : K) else 0 := by
    intro r s
    by_cases hrs : r = s
    · subst hrs
      have hch : torusCharacter s_inv (D.coordinateWeight r) =
          (torusCharacter s_K (D.coordinateWeight r))⁻¹ :=
        eq_inv_of_mul_eq_one_left (by
          have hmul : s_inv * s_K = 1 := by funext i; exact inv_mul_cancel (s_K i)
          rw [← torusCharacter_mul, hmul, torusCharacter_one])
      simp [D.coe_torusPoints, hch]
    · simp [D.coe_torusPoints, hrs]
  have hu_mat_V : ∀ r s : Fin D.dim,
      (((u_K : Matrix.GeneralLinearGroup (Fin D.dim) K) :
        Matrix (Fin D.dim) (Fin D.dim) K) r s) ∈ V := by
    have hu_eq : u_K = b_K * D.torusPoints K s_inv := by
      have hse : s_K⁻¹ = s_inv := rfl
      rw [← hse, map_inv, ← hbu]; group
    intro r s
    rw [hu_eq]
    change ((((b_K : Matrix.GeneralLinearGroup (Fin D.dim) K) :
        Matrix (Fin D.dim) (Fin D.dim) K) *
      ((D.torusPoints K s_inv : Matrix.GeneralLinearGroup (Fin D.dim) K) :
        Matrix (Fin D.dim) (Fin D.dim) K)) r s) ∈ V
    rw [Matrix.mul_apply]
    refine V.toSubring.sum_mem fun k _ => V.toSubring.mul_mem (hb_mat_V r k).1 ?_
    rw [htor_inv' k s]
    split_ifs
    · exact (ht_V k).2
    · exact V.toSubring.zero_mem
  have hf_V := rootParams_mem_subring_of_list_prod_mem D V.toSubring hunitV (t.weightDegree ht)
    f_K (posRootOrderedList t ht) (posRootOrderedList_nodup t ht)
    (fun γ hγ => t.weightDegree_root_pos ht ((mem_posRootOrderedList t ht γ).mp hγ))
    (posRootOrderedList_pairwise t ht) (fun r s => by rw [hf_K]; exact hu_mat_V r s)
  classical
  let f_V : Fin t.numRoots → V := fun γ =>
    if h : γ ∈ posRootOrderedList t ht then ⟨f_K γ, hf_V γ h⟩ else 0
  let u_V : D.points V :=
    ((posRootOrderedList t ht).map fun γ => D.rootSubgroupPoints γ V (ofAdd (f_V γ))).prod
  have hu_V_pos : u_V ∈ D.positivePoints V := bigCellParam_pos_mem D V f_V
  have hu_V_map : (D.pointsPresentation V).map (D.pointsPresentation K) V.subtype u_V = u_K := by
    rw [← hf_K]
    simp only [u_V, map_list_prod, List.map_map, Function.comp_def, D.map_rootSubgroupPoints,
      toAdd_ofAdd]
    congr 1
    refine List.map_congr_left fun γ hγ => ?_
    simp [f_V, hγ]
  refine ⟨u_V * D.torusPoints V s_V,
    mul_mem (D.positivePoints_le_borelSubgroup V hu_V_pos)
      (D.range_torusPoints_le_borelSubgroup V ⟨s_V, rfl⟩), ?_⟩
  rw [map_mul, hu_V_map, htor_map, hbu]

private theorem prod_leadingMinor_map_pointToGeneralLinear (D : t.ChevalleyDatum ht)
    {V K : Type*} [CommRing V] [CommRing K] (f : V →+* K)
    (χ : GeneralLinear.coordinateHopfAlgebra ℤ D.dim →ₐ[ℤ] V)
    (g_V : D.points V) (hg_V : g_V.1 = GeneralLinear.pointToGeneralLinear D.dim (toConv χ)) :
    ∏ b : Fin (Fintype.card (Set.range D.weight)),
      ((((D.pointsPresentation V).map (D.pointsPresentation K) f g_V :
        Matrix.GeneralLinearGroup (Fin D.dim) K) :
        Matrix (Fin D.dim) (Fin D.dim) K).toSquareBlockProp
          (fun j => weightBlockRank D j ≤ b)).det =
      f (χ (leadingMinorProdGL D)) := by
  rw [map_leadingMinorProdGL_algHom D χ, map_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j
  rw [Matrix.map_apply, Matrix.toSquareBlockProp_def, Matrix.toSquareBlockProp_def,
    Matrix.of_apply, Matrix.of_apply, GeneralLinear.IntegralPointsPresentation.coe_map, hg_V]
  rfl

private theorem mem_elementaryPoints_of_bigCellParam (D : t.ChevalleyDatum ht) (K : Type*) [Field K]
    {g : D.points K} (hg : ∃ u s, bigCellParam D K u s = g) :
    g ∈ elementaryPoints D K := by
  obtain ⟨u, s, rfl⟩ := hg
  obtain ⟨v, hv, s', u', hu', heq⟩ :=
    (mem_bigCellSet_iff D K _).mp (bigCellParam_mem_bigCellSet D K u s)
  rw [heq]
  exact mul_mem (mul_mem (negativePoints_le_elementaryPoints D K hv)
    (torusPoints_mem_elementaryPoints D K s'))
    (borelSubgroup_le_elementaryPoints D K (D.positivePoints_le_borelSubgroup K hu'))

private theorem mem_elementaryPoints_valuationSubring_of_bigCell (D : t.ChevalleyDatum ht)
    {K : Type*} [Field K] (V : ValuationSubring K)
    (hunitV : IsUnit ((Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) : ℕ) : V))
    (g_V : D.points V)
    (hgK_bc : ∃ u s, bigCellParam D K u s =
      (D.pointsPresentation V).map (D.pointsPresentation K) V.subtype g_V) :
    g_V ∈ elementaryPoints D V := by
  have hgK_elem := mem_elementaryPoints_of_bigCellParam D K hgK_bc
  obtain ⟨b_K, hb_K, k_V, hk_V, hIwa⟩ := iwasawa_decomposition D K V hgK_elem
  have hb_mat_V : ∀ r s : Fin D.dim,
      (((b_K : Matrix.GeneralLinearGroup (Fin D.dim) K) :
        Matrix (Fin D.dim) (Fin D.dim) K) r s) ∈ V ∧
      ((((b_K⁻¹ : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) :
        Matrix (Fin D.dim) (Fin D.dim) K) r s) ∈ V := by
    have hb_eq : b_K = (D.pointsPresentation V).map (D.pointsPresentation K) V.subtype
        (g_V * k_V⁻¹) := by
      rw [map_mul, map_inv, hIwa, mul_assoc, mul_inv_cancel, mul_one]
    have hbinv_eq : b_K⁻¹ = (D.pointsPresentation V).map (D.pointsPresentation K) V.subtype
        (k_V * g_V⁻¹) := by
      rw [hb_eq, ← map_inv, mul_inv_rev, inv_inv]
    intro r s
    constructor
    · rw [hb_eq, GeneralLinear.IntegralPointsPresentation.coe_map]
      exact ((((g_V * k_V⁻¹ : D.points V) : Matrix.GeneralLinearGroup (Fin D.dim) V) :
        Matrix (Fin D.dim) (Fin D.dim) V) r s).2
    · rw [hbinv_eq, GeneralLinear.IntegralPointsPresentation.coe_map]
      exact ((((k_V * g_V⁻¹ : D.points V) : Matrix.GeneralLinearGroup (Fin D.dim) V) :
        Matrix (Fin D.dim) (Fin D.dim) V) r s).2
  obtain ⟨b_V, hb_V, hb_V_map⟩ :=
    exists_borelSubgroup_valuationSubring_of_matrix_mem D V hunitV b_K hb_K hb_mat_V
  have hinj_pts : Function.Injective
      ((D.pointsPresentation V).map (D.pointsPresentation K) V.subtype) := by
    intro x y hxy
    apply Subtype.ext
    apply Matrix.GeneralLinearGroup.map_injective (f := V.subtype) Subtype.val_injective
    rw [← GeneralLinear.IntegralPointsPresentation.coe_map (D.pointsPresentation V)
        (D.pointsPresentation K) V.subtype x,
      ← GeneralLinear.IntegralPointsPresentation.coe_map (D.pointsPresentation V)
        (D.pointsPresentation K) V.subtype y]
    exact congrArg Subtype.val hxy
  have heq_V : g_V = b_V * k_V := hinj_pts (by rw [map_mul, hb_V_map]; exact hIwa)
  rw [heq_V]
  exact mul_mem (borelSubgroup_le_elementaryPoints D V hb_V) hk_V

private theorem eval_weylShiftedMinor (D : t.ChevalleyDatum ht)
    {H_R B : Type*} [CommRing H_R] [CommRing B]
    (q_H : GeneralLinear.coordinateHopfAlgebra ℤ D.dim →+* H_R)
    (l : List (Fin t.rank)) (ψ : H_R →+* B) (h_B : D.points B)
    (hψ : ∀ r s, ψ (q_H (GeneralLinear.genericMatrix ℤ D.dim r s)) =
      ((h_B : Matrix.GeneralLinearGroup (Fin D.dim) B) :
        Matrix (Fin D.dim) (Fin D.dim) B) r s) :
    ψ (∏ a : Fin (Fintype.card (Set.range D.weight)),
        (((((l.map fun i => D.weylElement (t.simpleIndex ht i) ℤ 1).prod⁻¹ :
            Matrix.GeneralLinearGroup (Fin D.dim) ℤ) :
            Matrix (Fin D.dim) (Fin D.dim) ℤ).map (Int.cast : ℤ → H_R) *
          (GeneralLinear.genericMatrix ℤ D.dim).map q_H).toSquareBlockProp
            (fun j => weightBlockRank D j ≤ a)).det) =
      ∏ a : Fin (Fintype.card (Set.range D.weight)),
        (((((l.map fun i => D.weylElement (t.simpleIndex ht i) B 1).prod⁻¹ * h_B : D.points B) :
          Matrix.GeneralLinearGroup (Fin D.dim) B) :
          Matrix (Fin D.dim) (Fin D.dim) B).toSquareBlockProp
            (fun j => weightBlockRank D j ≤ a)).det := by
  let n_Z : D.points ℤ := (l.map fun i => D.weylElement (t.simpleIndex ht i) ℤ 1).prod
  rw [map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  have hnl_B : (D.pointsPresentation ℤ).map (D.pointsPresentation B) (Int.castRingHom B) n_Z⁻¹ =
      ((l.map fun i => D.weylElement (t.simpleIndex ht i) B 1).prod)⁻¹ := by
    rw [map_inv]
    congr 1
    simp only [n_Z, map_list_prod, List.map_map, Function.comp_def]
    refine congrArg List.prod (List.map_congr_left fun i _ => Subtype.ext ?_)
    rw [GeneralLinear.IntegralPointsPresentation.coe_map, D.map_weylElement, map_one]
  ext i j
  rw [Matrix.map_apply, Matrix.toSquareBlockProp_def, Matrix.toSquareBlockProp_def,
    Matrix.of_apply, Matrix.of_apply]
  simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply, map_intCast]
  change _ = (((((l.map fun i => D.weylElement (t.simpleIndex ht i) B 1).prod)⁻¹ :
      Matrix.GeneralLinearGroup (Fin D.dim) B) : Matrix (Fin D.dim) (Fin D.dim) B) *
    ((h_B : Matrix.GeneralLinearGroup (Fin D.dim) B) :
      Matrix (Fin D.dim) (Fin D.dim) B)) i.1 j.1
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hψ k j.1]
  congr 1
  have hentry := congrArg (fun x : D.points B =>
    ((x.1 : Matrix.GeneralLinearGroup (Fin D.dim) B) :
      Matrix (Fin D.dim) (Fin D.dim) B) i.1 k) hnl_B
  rw [GeneralLinear.IntegralPointsPresentation.coe_map] at hentry
  exact hentry

private theorem not_mem_elementaryPoints_contradiction (D : t.ChevalleyDatum ht)
    {H_R V F : Type*} [CommRing H_R] [CommRing V] [IsLocalRing V] [Field F]
    (ι_V : H_R →+* V) (φ_g_R : H_R →+* F)
    (q_H : GeneralLinear.coordinateHopfAlgebra ℤ D.dim →+* H_R)
    (hunitF : IsUnit ((Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) : ℕ) : F))
    (g : D.points F) (hnot : g ∉ elementaryPoints D F)
    (g_V : D.points V) (hgV_elem : g_V ∈ elementaryPoints D V)
    (hdom : ∀ x : H_R, φ_g_R x = 0 → ι_V x ∈ IsLocalRing.maximalIdeal V)
    (hφ_mat : ∀ r s, φ_g_R (q_H (GeneralLinear.genericMatrix ℤ D.dim r s)) =
      ((g : Matrix.GeneralLinearGroup (Fin D.dim) F) :
        Matrix (Fin D.dim) (Fin D.dim) F) r s)
    (hV_mat : ∀ r s, ι_V (q_H (GeneralLinear.genericMatrix ℤ D.dim r s)) =
      ((g_V : Matrix.GeneralLinearGroup (Fin D.dim) V) :
        Matrix (Fin D.dim) (Fin D.dim) V) r s) : False := by
  let κ_V := IsLocalRing.ResidueField V
  let π : V →+* κ_V := IsLocalRing.residue V
  let g_κ : D.points κ_V := (D.pointsPresentation V).map (D.pointsPresentation κ_V) π g_V
  have hg_κ_elem : g_κ ∈ elementaryPoints D κ_V :=
    map_elementaryPoints_le D π ⟨g_V, hgV_elem, rfl⟩
  obtain ⟨l, hl_bc⟩ := exists_weylWord_mul_mem_bigCellSet D κ_V hg_κ_elem
  have hl_elem : ((l.map fun i => D.weylElement (t.simpleIndex ht i) κ_V 1).prod)⁻¹ * g_κ ∈
      elementaryPoints D κ_V :=
    mul_mem (inv_mem (Subgroup.list_prod_mem _ fun _ hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact weylSubgroup_le_elementaryPoints D κ_V (D.weylElement_mem_weylSubgroup κ_V i)))
      hg_κ_elem
  have hminors_κ := (mem_bigCellSet_iff_isUnit_leading_weight_minors D κ_V hl_elem).mp hl_bc
  let Δ_l : H_R := ∏ a : Fin (Fintype.card (Set.range D.weight)),
    (((((l.map fun i => D.weylElement (t.simpleIndex ht i) ℤ 1).prod⁻¹ :
        Matrix.GeneralLinearGroup (Fin D.dim) ℤ) :
        Matrix (Fin D.dim) (Fin D.dim) ℤ).map (Int.cast : ℤ → H_R) *
      (GeneralLinear.genericMatrix ℤ D.dim).map q_H).toSquareBlockProp
        (fun j => weightBlockRank D j ≤ a)).det
  have hΔ_l_ker : φ_g_R Δ_l = 0 := by
    by_contra hne0
    rw [eval_weylShiftedMinor D q_H l φ_g_R g hφ_mat] at hne0
    have hminors_F : ∀ a, IsUnit
        (((((l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod⁻¹ * g : D.points F) :
          Matrix.GeneralLinearGroup (Fin D.dim) F) :
          Matrix (Fin D.dim) (Fin D.dim) F).toSquareBlockProp
            (fun j => weightBlockRank D j ≤ a)).det := fun a =>
      isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mp hne0 a (Finset.mem_univ a))
    have hprod_elem := mem_elementaryPoints_of_bigCellParam D F
      (bigCell_of_isUnit_leading_weight_minors D hunitF hminors_F)
    have hnl_elem : (l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod ∈
        elementaryPoints D F :=
      Subgroup.list_prod_mem _ fun _ hx => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact weylSubgroup_le_elementaryPoints D F (D.weylElement_mem_weylSubgroup F i)
    have hg_elem : g ∈ elementaryPoints D F := by
      have : g = (l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod *
          (((l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod)⁻¹ * g) := by group
      rw [this]
      exact mul_mem hnl_elem hprod_elem
    exact hnot hg_elem
  have hzero_κ : π (ι_V Δ_l) = 0 :=
    (IsLocalRing.residue_eq_zero_iff (ι_V Δ_l)).mpr (hdom Δ_l hΔ_l_ker)
  have hval_κ := eval_weylShiftedMinor D q_H l (π.comp ι_V) g_κ fun r s => by
    rw [RingHom.comp_apply, hV_mat r s, GeneralLinear.IntegralPointsPresentation.coe_map]
    rfl
  have hunit_κ : IsUnit (π (ι_V Δ_l)) := by
    change IsUnit ((π.comp ι_V) Δ_l)
    rw [hval_κ]
    exact Finset.prod_induction _ (fun x => IsUnit x) (fun _ _ ha hb => ha.mul hb) isUnit_one
      fun a _ => hminors_κ a
  exact hunit_κ.ne_zero hzero_κ

private theorem pointToGeneralLinear_genericMatrix_entry (D : t.ChevalleyDatum ht)
    {V : Type*} [CommRing V] (χ : GeneralLinear.coordinateHopfAlgebra ℤ D.dim →ₐ[ℤ] V)
    (g_V : D.points V) (hg_V : g_V.1 = GeneralLinear.pointToGeneralLinear D.dim (toConv χ))
    (r s : Fin D.dim) :
    χ (GeneralLinear.genericMatrix ℤ D.dim r s) =
      ((g_V : Matrix.GeneralLinearGroup (Fin D.dim) V) :
        Matrix (Fin D.dim) (Fin D.dim) V) r s := by
  rw [hg_V, GeneralLinear.pointToGeneralLinear_apply, WithConv.ofConv_toConv,
    GeneralLinear.genericMatrix_apply]

/-- **Step C (Field Point Generation)**: over every field `F` whose characteristic does not divide
`Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)`, every point `g ∈ D.points F` lies in
`elementaryPoints D F`. -/
theorem points_eq_elementaryPoints (D : t.ChevalleyDatum ht) (F : Type v) [Field F]
    (htame : ¬ ringChar F ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    elementaryPoints D F = ⊤ := by
  let _ : IsDomain (BigCellRing t) := isDomain_bigCellRing t
  let _ : CharZero (BigCellRing t) := charZero_bigCellRing t
  let _ : IsDomain (ChevalleyCoordRing D) := isDomain_chevalleyCoordRing D
  have hunitF : IsUnit ((Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) : ℕ) : F) :=
    isUnit_fundamentalGroupCard_of_not_dvd_ringChar D F htame
  rw [eq_top_iff]
  intro g _
  by_contra hnot
  let cD : ℕ := Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)
  let H_R := IntLocalizationAway (cD : ChevalleyCoordRing D)
  have hcD_ne0_H : (cD : ChevalleyCoordRing D) ≠ 0 := fun h0 => by
    have h := congrArg (bigCellQuotMap D) h0
    rw [map_natCast, map_zero] at h
    exact (fundamentalGroupCard_pos D).ne' (Nat.cast_eq_zero.mp h)
  have hH_sub : Submonoid.powers (cD : ChevalleyCoordRing D) ≤
      nonZeroDivisors (ChevalleyCoordRing D) := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hcD_ne0_H)
  let _ : IsDomain H_R := IntLocalizationAway.isDomain hcD_ne0_H
  let K := IntFractionRing H_R
  let φ_g : ChevalleyCoordRing D →+* F :=
    Ideal.Quotient.lift _
      (((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm g.1).ofConv).toRingHom
      fun x hx => (D.mem_points_iff F g.1).mp g.2 x hx
  let φ_g_R : H_R →+* F :=
    IsLocalization.Away.lift (cD : ChevalleyCoordRing D) (g := φ_g)
      (by simpa [cD] using hunitF)
  let 𝔭 : Ideal H_R := RingHom.ker φ_g_R
  have h𝔭_ne_top : 𝔭 ≠ ⊤ := by
    intro htop
    have h1 : (1 : H_R) ∈ 𝔭 := htop ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  let A₀ : Subring K := (algebraMap H_R K).range
  have hinj_HK : Function.Injective (algebraMap H_R K) := IsFractionRing.injective H_R K
  let e_H : H_R ≃+* A₀ := RingEquiv.ofBijective (algebraMap H_R K).rangeRestrict
    ⟨fun a b h => hinj_HK (congrArg Subtype.val h), fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  let I₀ : Ideal A₀ := Ideal.map e_H.toRingHom 𝔭
  have hI₀_ne_top : I₀ ≠ ⊤ := by
    intro htop
    have h1 : (1 : A₀) ∈ I₀ := htop ▸ Submodule.mem_top
    rw [Ideal.mem_map_iff_of_surjective e_H.toRingHom e_H.surjective] at h1
    obtain ⟨x, hx, hx1⟩ := h1
    have hx_eq : x = 1 := e_H.injective (hx1.trans (map_one e_H).symm)
    subst hx_eq
    exact h𝔭_ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 hx isUnit_one)
  obtain ⟨V, hAV, hI_nonunit⟩ := Ideal.image_subset_nonunits_valuationSubring I₀ hI₀_ne_top
  let ι_V : H_R →+* V := (Subring.inclusion hAV).comp e_H.toRingHom
  have hunitV : IsUnit (cD : V) := by
    have huH : IsUnit (cD : H_R) := by
      simpa using IsLocalization.Away.algebraMap_isUnit (cD : ChevalleyCoordRing D)
    simpa [map_natCast] using huH.map ι_V
  have hunitK : IsUnit (cD : K) := by
    simpa [map_natCast] using hunitV.map V.subtype
  let q_H : GeneralLinear.coordinateHopfAlgebra ℤ D.dim →+* H_R :=
    (algebraMap (ChevalleyCoordRing D) H_R).comp (chevalleyCoordQuotMap D)
  let χ_V : GeneralLinear.coordinateHopfAlgebra ℤ D.dim →ₐ[ℤ] V :=
    { (ι_V.comp q_H) with commutes' := fun z => by simp [eq_intCast] }
  let g_gen_V : D.points V :=
    ⟨GeneralLinear.pointToGeneralLinear D.dim (toConv χ_V), by
      rw [D.points_def]
      exact (GeneralLinear.pointToGeneralLinear_mem_hopfIdealPointsSubgroup_iff_toIdeal_le_ker
        D.dim _ V χ_V).mpr fun x hx => by
          rw [RingHom.mem_ker]
          change ι_V (algebraMap (ChevalleyCoordRing D) H_R (chevalleyCoordQuotMap D x)) = 0
          have h0 : chevalleyCoordQuotMap D x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
          rw [h0, map_zero, map_zero]⟩
  have hΔ_ne0_H : chevalleyCoordQuotMap D (leadingMinorProdGL D) ≠ 0 := by
    intro h0
    have h1 := congrArg (bigCellQuotMap D) h0
    rw [map_zero] at h1
    exact (isUnit_bigCellCoordMap_leadingMinorProdGL D).ne_zero h1
  have hgK_bc : ∃ u s, bigCellParam D K u s =
      (D.pointsPresentation V).map (D.pointsPresentation K) V.subtype g_gen_V := by
    refine bigCell_of_isUnit_leading_weight_minors D hunitK fun a => ?_
    have hprod_ne0 : ∏ b : Fin (Fintype.card (Set.range D.weight)),
        ((((D.pointsPresentation V).map (D.pointsPresentation K) V.subtype g_gen_V :
          Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K).toSquareBlockProp
            (fun j => weightBlockRank D j ≤ b)).det ≠ 0 := by
      rw [prod_leadingMinor_map_pointToGeneralLinear D V.subtype χ_V g_gen_V rfl]
      intro h0
      have h0' : algebraMap H_R K (algebraMap (ChevalleyCoordRing D) H_R
          (chevalleyCoordQuotMap D (leadingMinorProdGL D))) = 0 := h0
      have h1 : algebraMap (ChevalleyCoordRing D) H_R
          (chevalleyCoordQuotMap D (leadingMinorProdGL D)) = 0 :=
        hinj_HK (h0'.trans (map_zero (algebraMap H_R K)).symm)
      exact hΔ_ne0_H (IsLocalization.injective H_R hH_sub
        (h1.trans (map_zero (algebraMap (ChevalleyCoordRing D) H_R)).symm))
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mp hprod_ne0 a (Finset.mem_univ a))
  have hgV_elem := mem_elementaryPoints_valuationSubring_of_bigCell D V hunitV g_gen_V hgK_bc
  refine not_mem_elementaryPoints_contradiction D ι_V φ_g_R q_H hunitF g hnot g_gen_V hgV_elem
    (fun x hx => ?_) (fun r s => ?_)
    (fun r s => pointToGeneralLinear_genericMatrix_entry D χ_V g_gen_V rfl r s)
  · exact V.coe_mem_nonunits_iff.mp (hI_nonunit ⟨e_H x, Ideal.mem_map_of_mem _ hx, rfl⟩)
  · simp only [q_H, RingHom.comp_apply, φ_g_R, IsLocalization.Away.lift_eq, φ_g]
    change ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm g.1).ofConv
      (GeneralLinear.genericMatrix ℤ D.dim r s) = _
    rw [GeneralLinear.genericMatrix_apply, GeneralLinear.pointsMulEquiv_symm_apply,
      GeneralLinear.generalLinearToPoint_apply]

/-- The **Iwahori subgroup** of `D.points (PowerSeries k)`: elements whose constant term lies in
`D.borelSubgroup k`. -/
noncomputable def arcIwahori (D : t.ChevalleyDatum ht) (k : Type v) [CommRing k] :
    Subgroup (D.points (PowerSeries k)) :=
  (D.borelSubgroup k).comap
    ((D.pointsPresentation (PowerSeries k)).map (D.pointsPresentation k) PowerSeries.constantCoeff)

@[simp]
theorem mem_arcIwahori_iff (D : t.ChevalleyDatum ht) (k : Type v) [CommRing k]
    (g : D.points (PowerSeries k)) :
    g ∈ arcIwahori D k ↔
      (D.pointsPresentation (PowerSeries k)).map (D.pointsPresentation k) PowerSeries.constantCoeff
        g ∈ D.borelSubgroup k :=
  Iff.rfl

/-- **Iwahori big-cell factorization**: over a field `k` with
`¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)`, the Iwahori subgroup consists
precisely of the big-cell points `bigCellParam D (PowerSeries k) u s` whose negative root
coordinates have zero constant term (and the parameters `(u, s)` are unique). -/
theorem mem_arcIwahori_iff_bigCell (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (g : D.points (PowerSeries k)) :
    g ∈ arcIwahori D k ↔
      ∃ (u : Fin t.numRoots → PowerSeries k) (s : Fin t.rank → (PowerSeries k)ˣ),
        (∀ γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht),
          PowerSeries.constantCoeff (u γ) = 0) ∧
        bigCellParam D (PowerSeries k) u s = g := by
  have hunit_k : IsUnit ((Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) : ℕ) : k) :=
    isUnit_fundamentalGroupCard_of_not_dvd_ringChar D k htame
  have hunit_O : IsUnit ((Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) : ℕ) : PowerSeries k) := by
    simpa [map_natCast] using hunit_k.map PowerSeries.C
  constructor
  · intro hg
    let g₀ := (D.pointsPresentation (PowerSeries k)).map (D.pointsPresentation k)
      PowerSeries.constantCoeff g
    have hminors_O : ∀ a : Fin (Fintype.card (Set.range D.weight)),
        IsUnit (((g : Matrix.GeneralLinearGroup (Fin D.dim) (PowerSeries k)) :
          Matrix (Fin D.dim) (Fin D.dim) (PowerSeries k)).toSquareBlockProp
            (fun j => weightBlockRank D j ≤ a)).det := by
      intro a
      rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply]
      have hblock : (((g : Matrix.GeneralLinearGroup (Fin D.dim) (PowerSeries k)) :
          Matrix (Fin D.dim) (Fin D.dim) (PowerSeries k)).toSquareBlockProp
            (fun j => weightBlockRank D j ≤ a)).map PowerSeries.constantCoeff =
          ((g₀ : Matrix.GeneralLinearGroup (Fin D.dim) k) :
            Matrix (Fin D.dim) (Fin D.dim) k).toSquareBlockProp
              (fun j => weightBlockRank D j ≤ a) := by
        ext i j
        rw [Matrix.map_apply, Matrix.toSquareBlockProp_def, Matrix.toSquareBlockProp_def,
          Matrix.of_apply, Matrix.of_apply, GeneralLinear.IntegralPointsPresentation.coe_map]
        rfl
      rw [hblock]
      exact (blockTriangular_of_mem_borelSubgroup D k hg).isUnit_det_toSquareBlockProp
        ((Matrix.isUnit_iff_isUnit_det _).mp
          ((g₀ : Matrix.GeneralLinearGroup (Fin D.dim) k).isUnit))
        (fun _ _ h1 h2 => h1.trans h2)
    obtain ⟨u, s, rfl⟩ := bigCell_of_isUnit_leading_weight_minors D hunit_O hminors_O
    refine ⟨u, s, ?_, rfl⟩
    have hg₀ : bigCellParam D k (fun γ => PowerSeries.constantCoeff (u γ))
        (fun i => Units.map PowerSeries.constantCoeff.toMonoidHom (s i)) ∈ D.borelSubgroup k := by
      rw [← map_bigCellParam]
      exact hg
    have hneg_in_B : ((negRootOrderedList t ht).map fun γ =>
        D.rootSubgroupPoints γ k (ofAdd (PowerSeries.constantCoeff (u γ)))).prod ∈
        D.borelSubgroup k := by
      have hright : D.torusPoints k
            (fun i => Units.map PowerSeries.constantCoeff.toMonoidHom (s i)) *
          ((posRootOrderedList t ht).map fun γ =>
            D.rootSubgroupPoints γ k (ofAdd (PowerSeries.constantCoeff (u γ)))).prod ∈
          D.borelSubgroup k :=
        mul_mem (D.range_torusPoints_le_borelSubgroup k ⟨_, rfl⟩)
          (D.positivePoints_le_borelSubgroup k (bigCellParam_pos_mem D k _))
      have hmul : ((negRootOrderedList t ht).map fun γ =>
          D.rootSubgroupPoints γ k (ofAdd (PowerSeries.constantCoeff (u γ)))).prod *
          (D.torusPoints k (fun i => Units.map PowerSeries.constantCoeff.toMonoidHom (s i)) *
            ((posRootOrderedList t ht).map fun γ =>
              D.rootSubgroupPoints γ k (ofAdd (PowerSeries.constantCoeff (u γ)))).prod) ∈
          D.borelSubgroup k := by
        rw [bigCellParam_def, mul_assoc] at hg₀
        exact hg₀
      have h := mul_mem hmul (inv_mem hright)
      rwa [mul_inv_cancel_right] at h
    have hneg_eq_one : ((negRootOrderedList t ht).map fun γ =>
        D.rootSubgroupPoints γ k (ofAdd (PowerSeries.constantCoeff (u γ)))).prod = 1 := by
      have hmem : _ ∈ negativePoints D k ⊓ D.borelSubgroup k :=
        ⟨bigCellParam_neg_mem D k _, hneg_in_B⟩
      rw [negativePoints_inf_borelSubgroup_eq_bot] at hmem
      exact Subgroup.mem_bot.mp hmem
    have hprod0 : ((negRootOrderedList t ht).map fun γ =>
        D.rootSubgroupPoints γ k (ofAdd (0 : k))).prod = 1 :=
      List.prod_eq_one fun _ hx => by
        obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hx
        simp
    have hinj := list_prod_rootSubgroupPoints_inj D hunit_k (-(t.weightDegree ht))
      (negRootOrderedList t ht) (negRootOrderedList_nodup t ht)
      (fun γ hγ => by
        simpa using neg_pos.mpr
          (t.weightDegree_root_neg ht ((mem_negRootOrderedList t ht γ).mp hγ)))
      (negRootOrderedList_pairwise t ht) (hneg_eq_one.trans hprod0.symm)
    intro γ hγ
    exact hinj γ ((mem_negRootOrderedList t ht γ).mpr hγ)
  · rintro ⟨u, s, hu0, rfl⟩
    rw [mem_arcIwahori_iff, map_bigCellParam, bigCellParam_def]
    have hneg1 : ((negRootOrderedList t ht).map fun γ =>
        D.rootSubgroupPoints γ k (ofAdd (PowerSeries.constantCoeff (u γ)))).prod = 1 := by
      have hmap1 : ((negRootOrderedList t ht).map fun γ =>
          D.rootSubgroupPoints γ k (ofAdd (PowerSeries.constantCoeff (u γ)))) =
          ((negRootOrderedList t ht).map fun _ => (1 : D.points k)) :=
        List.map_congr_left fun γ hγ => by
          rw [hu0 γ ((mem_negRootOrderedList t ht γ).mp hγ), ofAdd_zero, map_one]
      rw [hmap1, List.prod_eq_one fun x hx => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl]
    rw [hneg1, one_mul]
    exact mul_mem (D.range_torusPoints_le_borelSubgroup k ⟨_, rfl⟩)
      (D.positivePoints_le_borelSubgroup k (bigCellParam_pos_mem D k _))

end FieldGenerationAndIwahori

end AlgebraicGeometry.Parahoric
