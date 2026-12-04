/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.WeilSpecial
public import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
public import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Big-Cell Decomposition and Centralizer Lifting for Parahoric Models

This module establishes the big-cell and centralizer-lifting bridge needed to prove that the
integral points of the Neron dilatation `dilatationAlg k (weilFixedAlg k D x)` lie in the
connected loop group `chevalleyAffineConnected k D`:

1. **`blockLDU_unique`**: over every commutative ring `A`, a big-cell factorization
   `u⁻ * D.torusPoints A s * u⁺` is unique.
2. **Big-cell denominator compatibility**: `eval_chevalleyBigCellDenom_one`,
   `eval_chevalleyBigCellDenom_chevalleyPointsMap`, `eval_chevalleyBigCellDenom_facetConjMap`, and
   `mem_chevalleyBigCell_chevalleyBaseChangePointsEquiv_iff` over any field.
3. **Two-factor big-cell decomposition** (`exists_mul_mem_bigCell_of_facetCentralizerIdComp`):
   over `L = AlgebraicClosure k`, every `L`-point of the identity component of the facet
   centralizer `facetCentralizerAlg k D x` factors as a product of two `L`-points lying in the
   open big cell `chevalleyBigCell D L`.
4. **Centralizer big-cell lifting** (`lift_centralizer_bigCell_point`): every big-cell `L`-point
   commuting with the `μ_N` facet cocharacter lifts via `facetConjMap L D x` to an element of
   `chevalleyAffineConnected L D` whose ramified conjugate is the constant power series point.
5. **Reduction-modulo-`t` kernel criterion**
   (`mem_chevalleyIwahori_of_facetConjMap_constantCoeff_eq_one`): for `x` in the closed fundamental
   alcove, any `g' ∈ D.points (LaurentSeries L)` whose `facetConjMap L D x` is an integral power
   series point with constant term `1` lies in `chevalleyIwahori L D`.
-/

public section

open Multiplicative WithConv TauCeti
open scoped TensorProduct

namespace AlgebraicGeometry.Parahoric

universe u v

variable {t : TauCeti.DynkinType} {ht : t.Valid}

/-! ### 1. Block-LDU Uniqueness over Any Commutative Ring -/

section BlockLDU

/-- **Uniqueness of big-cell factorization**: over every commutative ring `A`, if
`u₁⁻ * D.torusPoints A s₁ * u₁⁺ = u₂⁻ * D.torusPoints A s₂ * u₂⁺`
with `u₁⁻, u₂⁻ ∈ U⁻(A)` and `u₁⁺, u₂⁺ ∈ U⁺(A)`,
then `u₁⁻ = u₂⁻`, `s₁ = s₂`, and `u₁⁺ = u₂⁺`. -/
theorem blockLDU_unique (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    {u1Neg u2Neg : D.points A} (hu1Neg : u1Neg ∈ chevalleyNegPoints D A)
    (hu2Neg : u2Neg ∈ chevalleyNegPoints D A)
    {s₁ s₂ : Fin t.rank → Aˣ}
    {u1Pos u2Pos : D.points A} (hu1Pos : u1Pos ∈ D.positivePoints A)
    (hu2Pos : u2Pos ∈ D.positivePoints A)
    (h : u1Neg * D.torusPoints A s₁ * u1Pos = u2Neg * D.torusPoints A s₂ * u2Pos) :
    u1Neg = u2Neg ∧ s₁ = s₂ ∧ u1Pos = u2Pos := by
  let L : D.points A := u2Neg⁻¹ * u1Neg
  let T : D.points A := D.torusPoints A (s₂ * s₁⁻¹)
  let U : D.points A :=
    D.torusPoints A s₁ * (u2Pos * u1Pos⁻¹) * (D.torusPoints A s₁)⁻¹
  have hL_mem : L ∈ chevalleyNegPoints D A :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ hu2Neg) hu1Neg
  have hU_mem : U ∈ D.positivePoints A :=
    (Subgroup.mem_normalizer_iff.mp
      (D.range_torusPoints_le_normalizer_positivePoints A ⟨s₁, rfl⟩)
      (u2Pos * u1Pos⁻¹)).mp (Subgroup.mul_mem _ hu2Pos (Subgroup.inv_mem _ hu1Pos))
  have hLTU : L = T * U := by
    dsimp only [L, T, U]
    rw [map_mul, map_inv]
    have h' : u2Neg⁻¹ * u1Neg * D.torusPoints A s₁ * u1Pos = D.torusPoints A s₂ * u2Pos := by
      calc u2Neg⁻¹ * u1Neg * D.torusPoints A s₁ * u1Pos
          = u2Neg⁻¹ * (u1Neg * D.torusPoints A s₁ * u1Pos) := by group
        _ = u2Neg⁻¹ * (u2Neg * D.torusPoints A s₂ * u2Pos) := by rw [h]
        _ = D.torusPoints A s₂ * u2Pos := by group
    calc u2Neg⁻¹ * u1Neg
        = (u2Neg⁻¹ * u1Neg * D.torusPoints A s₁ * u1Pos) *
            u1Pos⁻¹ * (D.torusPoints A s₁)⁻¹ := by
          group
      _ = (D.torusPoints A s₂ * u2Pos) * u1Pos⁻¹ * (D.torusPoints A s₁)⁻¹ := by rw [h']
      _ = D.torusPoints A s₂ * (D.torusPoints A s₁)⁻¹ *
            (D.torusPoints A s₁ * (u2Pos * u1Pos⁻¹) * (D.torusPoints A s₁)⁻¹) := by group
  let ML : Matrix (Fin D.dim) (Fin D.dim) A :=
    (L : Matrix.GeneralLinearGroup (Fin D.dim) A)
  let MT : Matrix (Fin D.dim) (Fin D.dim) A :=
    (T : Matrix.GeneralLinearGroup (Fin D.dim) A)
  let MU : Matrix (Fin D.dim) (Fin D.dim) A :=
    (U : Matrix.GeneralLinearGroup (Fin D.dim) A)
  have hL_bu : ML.BlockUnitriangular (OrderDual.toDual ∘ chevalleyWeightRank D) :=
    blockUnitriangular_chevalleyNegPoints D A hL_mem
  have hU_bu : MU.BlockUnitriangular (chevalleyWeightRank D) :=
    blockUnitriangular_positivePoints D A hU_mem
  let d : Fin D.dim → A := fun i =>
    (TauCeti.torusCharacter (s₂ * s₁⁻¹) (D.coordinateWeight i) : Aˣ)
  have hMT_diag : MT = Matrix.diagonal d := by
    change ((D.torusPoints A (s₂ * s₁⁻¹) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A) = Matrix.diagonal d
    rw [D.coe_torusPoints, UniversalEnvelopingAlgebra.kostantTorusMatrix_apply, TauCeti.diagGL_coe]
  have hML_eq : ML = Matrix.diagonal d * MU := by
    have hm : ML = MT * MU := by
      change ((L : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A) = _
      rw [hLTU, Subgroup.coe_mul, Units.val_mul]
    rw [hm, hMT_diag]
  have hML_one : ML = 1 := by
    ext i j
    by_cases hij : chevalleyWeightRank D i = chevalleyWeightRank D j
    · exact hL_bu.apply_of_eq (congrArg OrderDual.toDual hij)
    · have hne : i ≠ j := fun heq => hij (congrArg _ heq)
      rw [Matrix.one_apply_ne hne]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hL_bu.blockTriangular (OrderDual.toDual_lt_toDual.mpr hlt)
      · rw [hML_eq, Matrix.diagonal_mul, hU_bu.blockTriangular hgt, mul_zero]
  have hL_one : L = 1 := by
    apply Subtype.ext
    apply Units.ext
    exact hML_one
  have huNeg_eq : u1Neg = u2Neg := eq_of_inv_mul_eq_one hL_one |>.symm
  have hd_one : ∀ i : Fin D.dim, d i = 1 := by
    intro i
    have hii := congrFun (congrFun hML_one i) i
    rw [Matrix.one_apply_eq, hML_eq, Matrix.diagonal_mul,
      hU_bu.apply_of_eq rfl, Matrix.one_apply_eq, mul_one] at hii
    exact hii
  have hMT_one : MT = 1 := by
    rw [hMT_diag]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hd_one]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hT_one : T = 1 := by
    apply Subtype.ext
    apply Units.ext
    exact hMT_one
  have hs_eq : s₁ = s₂ := by
    have h1 : s₂ * s₁⁻¹ = 1 :=
      chevalley_torusPoints_injective D A (hT_one.trans (map_one _).symm)
    exact (eq_of_mul_inv_eq_one h1).symm
  have huPos_eq : u1Pos = u2Pos := by
    rw [huNeg_eq, hs_eq] at h
    exact mul_left_cancel h
  exact ⟨huNeg_eq, hs_eq, huPos_eq⟩

end BlockLDU

/-! ### 2. Big-Cell Denominator Compatibility -/

section BigCellDenom

/-- Evaluation of the integral big-cell denominator `chevalleyBigCellDenom D` at a point
`g ∈ D.points A`, fixing the canonical `ℤ`-algebra structure on `A`. -/
noncomputable def evalChevalleyBigCellDenom (D : t.ChevalleyDatum ht) {A : Type v} [CommRing A]
    (g : D.points A) : A :=
  ((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g).ofConv (chevalleyBigCellDenom D)

/-- Over any commutative ring `A`, a point `g ∈ D.points A` lies in `chevalleyBigCell D A`
if and only if `evalChevalleyBigCellDenom D g` is a unit in `A`. -/
theorem mem_chevalleyBigCell_iff_isUnit_evalDenom (D : t.ChevalleyDatum ht) {A : Type u}
    [CommRing A] (g : D.points A) :
    g ∈ chevalleyBigCell D A ↔ IsUnit (evalChevalleyBigCellDenom D g) :=
  mem_chevalleyBigCell_iff_isUnit_denom D g

/-- The big-cell denominator evaluates to `1` at the identity point `1 ∈ D.points A`. -/
@[simp]
theorem eval_chevalleyBigCellDenom_one (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    evalChevalleyBigCellDenom D (1 : D.points A) = 1 := by
  change ((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm (1 : D.points A)).ofConv
    (chevalleyBigCellDenom D) = 1
  rw [eval_chevalleyBigCellDenom_of_point]
  refine Finset.prod_eq_one fun i _ => ?_
  have h1 : (((1 : D.points A) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A).toSquareBlockProp
        (fun j => chevalleyWeightRank D j ≤ chevalleyWeightRank D i) = 1 := by
    ext ⟨r, _⟩ ⟨s, _⟩
    simp [Matrix.toSquareBlockProp, Matrix.one_apply]
  rw [h1, Matrix.det_one]

/-- Evaluation of the big-cell denominator is natural with respect to ring homomorphisms
`φ : A →+* B`. -/
theorem eval_chevalleyBigCellDenom_chevalleyPointsMap (D : t.ChevalleyDatum ht)
    {A B : Type v} [CommRing A] [CommRing B] (φ : A →+* B) (g : D.points A) :
    evalChevalleyBigCellDenom D (chevalleyPointsMap D φ g) =
      φ (evalChevalleyBigCellDenom D g) := by
  change ((D.pointsPresentation (CommAlgCat.of ℤ B)).mulEquiv.symm
      (chevalleyPointsMap D φ g)).ofConv (chevalleyBigCellDenom D) =
    φ (((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g).ofConv
      (chevalleyBigCellDenom D))
  rw [eval_chevalleyBigCellDenom_of_point, eval_chevalleyBigCellDenom_of_point, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [RingHom.map_det]
  congr 1
  ext ⟨r, _⟩ ⟨s, _⟩
  simp [Matrix.toSquareBlockProp, coe_chevalleyPointsMap]

/-- Conjugation by the ramified facet cocharacter `facetConjMap k D x` acts on the big-cell
denominator by `laurentRamify k (facetDenom x)`. -/
theorem eval_chevalleyBigCellDenom_facetConjMap (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (g : D.points (LaurentSeries k)) :
    evalChevalleyBigCellDenom D (facetConjMap k D x g) =
      laurentRamify k (facetDenom x) (evalChevalleyBigCellDenom D g) := by
  have hL : evalChevalleyBigCellDenom D (facetConjMap k D x g) =
      ∏ i : Fin D.dim,
        (((facetConjMap k D x g : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
          Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)).toSquareBlockProp
            (fun j => chevalleyWeightRank D j ≤ chevalleyWeightRank D i)).det :=
    eval_chevalleyBigCellDenom_of_point D (facetConjMap k D x g)
  have hR : evalChevalleyBigCellDenom D g =
      ∏ i : Fin D.dim,
        (((g : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
          Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)).toSquareBlockProp
            (fun j => chevalleyWeightRank D j ≤ chevalleyWeightRank D i)).det :=
    eval_chevalleyBigCellDenom_of_point D g
  rw [hL, hR, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  let P : Fin D.dim → Prop := fun j => chevalleyWeightRank D j ≤ chevalleyWeightRank D i
  let d : {j : Fin D.dim // P j} → LaurentSeries k :=
    fun j => HahnSeries.single (facetWeightInt D x j.1) (1 : k)
  let dInv : {j : Fin D.dim // P j} → LaurentSeries k :=
    fun j => HahnSeries.single (-facetWeightInt D x j.1) (1 : k)
  have hmat : (((facetConjMap k D x g :
        Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
        Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)).toSquareBlockProp P) =
      Matrix.diagonal d *
        ((((g : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
          Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)).toSquareBlockProp P).map
          (laurentRamify k (facetDenom x))) *
        Matrix.diagonal dInv := by
    refine Matrix.ext fun ⟨r, hr⟩ ⟨s, hs⟩ => ?_
    simp only [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.map_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal, d, dInv]
    rw [coe_facetConjMap_apply, mul_right_comm,
      HahnSeries.single_mul_single, one_mul, sub_eq_add_neg]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    mul_right_comm, ← Finset.prod_mul_distrib]
  have hprod1 : (∏ j : {j : Fin D.dim // P j}, d j * dInv j) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    simp [d, dInv, HahnSeries.single_mul_single]
  rw [hprod1, one_mul, RingHom.map_det]
  rfl

/-- The big-cell denominator in the base-changed Chevalley Hopf algebra
`chevalleyHopfAlgOver D R`, defined as the evaluation on the universal point. -/
noncomputable def chevalleyBigCellDenomOver (D : t.ChevalleyDatum ht) (R : Type u) [CommRing R] :
    chevalleyHopfAlgOver D R :=
  evalChevalleyBigCellDenom D
    (chevalleyBaseChangePointsEquiv D R (chevalleyHopfAlgOver D R)
      (toConv (AlgHom.id R (chevalleyHopfAlgOver D R))))

/-- Evaluating the big-cell denominator at the point associated to a `T`-valued algebra
homomorphism `p` equals `p.ofConv (chevalleyBigCellDenomOver D R)`. -/
theorem eval_chevalleyBigCellDenom_chevalleyBaseChangePointsEquiv (D : t.ChevalleyDatum ht)
    (R : Type u) [CommRing R] (T : Type u) [CommRing T] [Algebra R T]
    (p : WithConv (chevalleyHopfAlgOver D R →ₐ[R] T)) :
    evalChevalleyBigCellDenom D (chevalleyBaseChangePointsEquiv D R T p) =
      p.ofConv (chevalleyBigCellDenomOver D R) := by
  have hnat := chevalleyBaseChangePointsEquiv_naturality D R p.ofConv
    (toConv (AlgHom.id R (chevalleyHopfAlgOver D R)))
  have hid : toConv (p.ofConv.comp (AlgHom.id R (chevalleyHopfAlgOver D R))) = p := by
    apply WithConv.ofConv_injective
    simp
  rw [hid] at hnat
  rw [hnat, eval_chevalleyBigCellDenom_chevalleyPointsMap]
  rfl

/-- Over a field `L`, the `L`-point associated to `p` lies in `chevalleyBigCell D L` if and
only if `p.ofConv (chevalleyBigCellDenomOver D R) ≠ 0`. -/
theorem mem_chevalleyBigCell_chevalleyBaseChangePointsEquiv_iff (D : t.ChevalleyDatum ht)
    (R : Type u) [CommRing R] (L : Type u) [Field L] [Algebra R L]
    (p : WithConv (chevalleyHopfAlgOver D R →ₐ[R] L)) :
    chevalleyBaseChangePointsEquiv D R L p ∈ chevalleyBigCell D L ↔
      p.ofConv (chevalleyBigCellDenomOver D R) ≠ 0 := by
  rw [mem_chevalleyBigCell_iff_isUnit_evalDenom, isUnit_iff_ne_zero,
    eval_chevalleyBigCellDenom_chevalleyBaseChangePointsEquiv]

end BigCellDenom

/-! ### 3. Two-Factor Big-Cell Decomposition on the Centralizer Identity Component -/

section CentralizerIdComp

/-- Coordinate `k`-Hopf algebra of the identity component of the smooth centralizer
`Z_{G_{D, k}}(μ_N)`. -/
noncomputable abbrev facetCentralizerIdCompAlg (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) : Type u :=
  facetCentralizerAlg k D x ⧸
    (identityComponentHopfIdealAnyField k (facetCentralizerAlg k D x)).toIdeal

/-- Canonical `k`-bialgebra quotient homomorphism from `chevalleyHopfAlgOver D k` to
`facetCentralizerIdCompAlg k D x`. -/
noncomputable def facetCentralizerIdCompQuotBialgHom (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) :
    chevalleyHopfAlgOver D k →ₐc[k] facetCentralizerIdCompAlg k D x :=
  (Bialgebra.Quotient.mkBialgHom (R := k)
      (identityComponentHopfIdealAnyField k (facetCentralizerAlg k D x)).toIdeal).comp
    (Bialgebra.Quotient.mkBialgHom (R := k)
      (BialgHom.centralizerHopfIdeal (facetMuNHom k D x)).toIdeal)

/-- Group homomorphism sending an `L`-point of `facetCentralizerIdCompAlg k D x` to its image in
`D.points L`. -/
noncomputable def facetCentralizerIdCompToPoints (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (L : Type u) [Field L] [Algebra k L] :
    WithConv ((L ⊗[k] facetCentralizerIdCompAlg k D x) →ₐ[L] L) →* D.points L :=
  (chevalleyBaseChangePointsEquiv D k L).toMonoidHom.comp <|
    (BialgHom.mapDomain (facetCentralizerIdCompQuotBialgHom k D x)).comp <|
      (AlgHom.baseChangePointsMulEquiv (k := k) (K := L)
        (A := facetCentralizerIdCompAlg k D x) (R := L)).symm.toMonoidHom

/-- An `L`-point `p` of `facetCentralizerIdCompAlg k D x` maps into `chevalleyBigCell D L`
if and only if `p` does not annihilate the image of `chevalleyBigCellDenomOver D k`. -/
theorem mem_chevalleyBigCell_facetCentralizerIdCompToPoints_iff (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) (L : Type u) [Field L] [Algebra k L]
    (p : WithConv ((L ⊗[k] facetCentralizerIdCompAlg k D x) →ₐ[L] L)) :
    facetCentralizerIdCompToPoints k D x L p ∈ chevalleyBigCell D L ↔
      p.ofConv ((1 : L) ⊗ₜ[k]
        facetCentralizerIdCompQuotBialgHom k D x (chevalleyBigCellDenomOver D k)) ≠ 0 := by
  dsimp only [facetCentralizerIdCompToPoints]
  simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  rw [mem_chevalleyBigCell_chevalleyBaseChangePointsEquiv_iff]
  change ((BialgHom.mapDomain (facetCentralizerIdCompQuotBialgHom k D x) _).ofConv _) ≠ 0 ↔ _
  rw [BialgHom.mapDomain_apply_apply]
  exact Iff.rfl

private theorem leftTranslate_eval {L : Type u} [Field L] {A : Type u} [CommRing A]
    [_root_.HopfAlgebra L A] (p q : WithConv (A →ₐ[L] L)) (a : A) :
    let φ : A →ₐ[L] A :=
      (Algebra.TensorProduct.rid L L A).toAlgHom.comp
        ((Algebra.TensorProduct.map (_root_.HopfAlgebra.antipodeAlgHom L A) p.ofConv).comp
          (Bialgebra.comulAlgHom L A))
    q.ofConv (φ a) = (q⁻¹ * p).ofConv a := by
  dsimp only
  have hinv : (q⁻¹).ofConv = q.ofConv.comp (_root_.HopfAlgebra.antipodeAlgHom L A) := by
    have hq : toConv (q.ofConv.comp (_root_.HopfAlgebra.antipodeAlgHom L A)) = q⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      have h1 := AlgHom.antipode_id_cancel (R := L) (A := A)
      have h2 := congrArg (AlgHom.mapValue q.ofConv) h1
      rw [map_mul, map_one] at h2
      convert h2 using 2
      · apply WithConv.ofConv_injective; ext z; simp [AlgHom.mapValue_apply]
      · apply WithConv.ofConv_injective; ext z; simp [AlgHom.mapValue_apply]
    rw [← hq, ofConv_toConv]
  rw [AlgHom.convMul_def, hinv]
  simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
  induction Coalgebra.comul (R := L) a using TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [map_add]
    rw [hu, hv]
  | tmul u v =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      AlgHom.comp_apply, Algebra.TensorProduct.lmul'_apply_tmul]
    change q.ofConv ((Algebra.TensorProduct.rid L L A)
      ((_root_.HopfAlgebra.antipodeAlgHom L A u) ⊗ₜ[L] p.ofConv v)) = _
    rw [Algebra.TensorProduct.rid_tmul, map_smul, smul_eq_mul, mul_comm]

/-- **Two-factor big-cell decomposition**: over `L = AlgebraicClosure k`, every `L`-point of the
identity component of `Z_{G_{D, k}}(μ_N)` is a product of two `L`-points whose images in
`D.points L` lie in the open big cell `chevalleyBigCell D L`. -/
theorem exists_mul_mem_bigCell_of_facetCentralizerIdComp (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ)
    (p : WithConv
      ((AlgebraicClosure k ⊗[k] facetCentralizerIdCompAlg k D x) →ₐ[AlgebraicClosure k]
        AlgebraicClosure k)) :
    ∃ p₁ p₂ : WithConv
        ((AlgebraicClosure k ⊗[k] facetCentralizerIdCompAlg k D x) →ₐ[AlgebraicClosure k]
          AlgebraicClosure k),
      p₁ * p₂ = p ∧
      facetCentralizerIdCompToPoints k D x (AlgebraicClosure k) p₁ ∈
        chevalleyBigCell D (AlgebraicClosure k) ∧
      facetCentralizerIdCompToPoints k D x (AlgebraicClosure k) p₂ ∈
        chevalleyBigCell D (AlgebraicClosure k) := by
  let L := AlgebraicClosure k
  let M := facetCentralizerIdCompAlg k D x
  let A := L ⊗[k] M
  have hconn : ConnectedSpace (PrimeSpectrum A) := by
    have hgc := geometricallyConnected_quotient_identityComponentHopfIdealAnyField k
      (facetCentralizerAlg k D x)
    rw [TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace_baseChange k L] at hgc
    exact hgc
  have hirr : IrreducibleSpace (PrimeSpectrum A) :=
    _root_.CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace L
      (TauCeti.CommHopfAlgCat.baseChange (K := L) (_root_.CommHopfAlgCat.of k M))
  have hprime : (nilradical A).IsPrime :=
    PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp hirr
  let Δ : A := (1 : L) ⊗ₜ[k]
    facetCentralizerIdCompQuotBialgHom k D x (chevalleyBigCellDenomOver D k)
  let φ : A →ₐ[L] A :=
    (Algebra.TensorProduct.rid L L A).toAlgHom.comp
      ((Algebra.TensorProduct.map (_root_.HopfAlgebra.antipodeAlgHom L A) p.ofConv).comp
        (Bialgebra.comulAlgHom L A))
  have h1_big : (1 : WithConv (A →ₐ[L] L)).ofConv Δ ≠ 0 := by
    rw [← mem_chevalleyBigCell_facetCentralizerIdCompToPoints_iff, map_one,
      mem_chevalleyBigCell_iff_isUnit_evalDenom, eval_chevalleyBigCellDenom_one]
    exact isUnit_one
  have hΔ_not_nil : Δ ∉ nilradical A := by
    intro hnil
    exact h1_big (((mem_nilradical.mp hnil).map (1 : WithConv (A →ₐ[L] L)).ofConv).eq_zero)
  have hφΔ_not_nil : φ Δ ∉ nilradical A := by
    intro hnil
    have h0 : p.ofConv (φ Δ) = 0 := ((mem_nilradical.mp hnil).map p.ofConv).eq_zero
    rw [leftTranslate_eval p p Δ, inv_mul_cancel] at h0
    exact h1_big h0
  have hprod_not_nil : ¬ IsNilpotent (Δ * φ Δ) := by
    intro hnil
    rcases hprime.mem_or_mem (mem_nilradical.mpr hnil) with h1 | h2
    · exact hΔ_not_nil h1
    · exact hφΔ_not_nil h2
  obtain ⟨q, hq⟩ := TauCeti.exists_algHom_apply_ne_zero_of_not_isNilpotent
    (k := L) (K := L) hprod_not_nil
  rw [map_mul] at hq
  have hq1 : q Δ ≠ 0 := left_ne_zero_of_mul hq
  have hq2 : q (φ Δ) ≠ 0 := right_ne_zero_of_mul hq
  refine ⟨toConv q, (toConv q)⁻¹ * p, mul_inv_cancel_left (toConv q) p, ?_, ?_⟩
  · rw [mem_chevalleyBigCell_facetCentralizerIdCompToPoints_iff]
    exact hq1
  · rw [mem_chevalleyBigCell_facetCentralizerIdCompToPoints_iff]
    rw [← leftTranslate_eval p (toConv q) Δ]
    exact hq2

/-- Every `L`-point of `facetCentralizerIdCompAlg k D x` maps to a point in `D.points L`
commuting with the `μ_N` facet cocharacter over `MuNAlg L (facetDenom x)`. -/
theorem facetCentralizerIdCompToPoints_commute_muN (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) (L : Type u) [Field L] [Algebra k L]
    (p : WithConv ((L ⊗[k] facetCentralizerIdCompAlg k D x) →ₐ[L] L)) :
    Commute
      (chevalleyPointsMap D (algebraMap L (MuNAlg L (facetDenom x)))
        (facetCentralizerIdCompToPoints k D x L p))
      (D.torusPoints (MuNAlg L (facetDenom x)) fun r =>
        (muNUnitK L (facetDenom x) (AlgHom.id L (MuNAlg L (facetDenom x)))) ^
          facetCocharVec D x r) := by
  let N := facetDenom x
  let p_k : WithConv (facetCentralizerIdCompAlg k D x →ₐ[k] L) :=
    (AlgHom.baseChangePointsMulEquiv (k := k) (K := L)
      (A := facetCentralizerIdCompAlg k D x) (R := L)).symm p
  let r : WithConv (chevalleyHopfAlgOver D k →ₐ[k] L) :=
    BialgHom.mapDomain (facetCentralizerIdCompQuotBialgHom k D x) p_k
  have hker : (BialgHom.centralizerHopfIdeal (facetMuNHom k D x)).toIdeal ≤
      RingHom.ker r.ofConv := by
    intro y hy
    rw [RingHom.mem_ker]
    change (BialgHom.mapDomain (facetCentralizerIdCompQuotBialgHom k D x) p_k).ofConv y = 0
    rw [BialgHom.mapDomain_apply_apply]
    change p_k.ofConv (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ y)) = 0
    have hy0 : Ideal.Quotient.mk
        (BialgHom.centralizerHopfIdeal (facetMuNHom k D x)).toIdeal y = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hy
    rw [hy0, map_zero, map_zero]
  have hcomm_T := (BialgHom.centralizerHopfIdeal_le_ker_iff_commute_of_injective
    (facetMuNHom k D x) r (AlgHom.id k (L ⊗[k] MuNAlg k N)) Function.injective_id).mp hker
  rw [AlgHom.id_comp, AlgHom.id_comp, commute_iff_eq] at hcomm_T
  have hcomm_G := congrArg (chevalleyBaseChangePointsEquiv D k (L ⊗[k] MuNAlg k N)) hcomm_T
  rw [map_mul, map_mul] at hcomm_G
  have hL : chevalleyBaseChangePointsEquiv D k (L ⊗[k] MuNAlg k N)
      (AlgHom.mapValue (Algebra.TensorProduct.includeLeft (R := k) (S := k)
        (A := L) (B := MuNAlg k N)) r) =
      chevalleyPointsMap D
        (Algebra.TensorProduct.includeLeft (R := k) (S := k)
          (A := L) (B := MuNAlg k N)).toRingHom
        (facetCentralizerIdCompToPoints k D x L p) := by
    rw [AlgHom.mapValue_apply]
    exact chevalleyBaseChangePointsEquiv_naturality D k _ r
  have hR : chevalleyBaseChangePointsEquiv D k (L ⊗[k] MuNAlg k N)
      (BialgHom.mapDomain (facetMuNHom k D x)
        (toConv (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := MuNAlg k N)))) =
      D.torusPoints (L ⊗[k] MuNAlg k N) fun j =>
        (muNUnitK k N (Algebra.TensorProduct.includeRight (R := k) (A := L)
          (B := MuNAlg k N))) ^ facetCocharVec D x j :=
    chevalleyBaseChangePointsEquiv_mapDomain_facetMuNHom k D x (L ⊗[k] MuNAlg k N) _
  rw [hL, hR] at hcomm_G
  let incL : L →ₐ[k] MuNAlg L N := (Algebra.ofId L (MuNAlg L N)).restrictScalars k
  let muKToL : MuNAlg k N →ₐ[k] MuNAlg L N :=
    { toRingHom := MonoidAlgebra.liftNCRingHom
        ((algebraMap L (MuNAlg L N)).comp (algebraMap k L))
        (MonoidAlgebra.of L (MuNChar N))
        (fun _ _ => Commute.all _ _)
      commutes' := fun a => by
        change MonoidAlgebra.liftNCRingHom _ _ _ (MonoidAlgebra.single 1 a) =
          algebraMap L (MuNAlg L N) (algebraMap k L a)
        rw [MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]
        rfl }
  let ψ : (L ⊗[k] MuNAlg k N) →ₐ[k] MuNAlg L N :=
    Algebra.TensorProduct.lift incL muKToL (fun _ _ => Commute.all _ _)
  have hpush := congrArg (chevalleyPointsMap D ψ.toRingHom) hcomm_G
  rw [map_mul, map_mul, ← MonoidHom.comp_apply, ← chevalleyPointsMap_comp,
    chevalleyPointsMap_torusPoints] at hpush
  have hcomp_L : ψ.toRingHom.comp
      (Algebra.TensorProduct.includeLeft (R := k) (S := k)
        (A := L) (B := MuNAlg k N)).toRingHom =
      algebraMap L (MuNAlg L N) := by
    ext a
    simp [ψ, incL, Algebra.ofId_apply]
  have htor_eq : (fun j => Units.map ψ.toRingHom.toMonoidHom
      (muNUnitK k N (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := MuNAlg k N)) ^
        facetCocharVec D x j)) =
      (fun j => muNUnitK L N (AlgHom.id L (MuNAlg L N)) ^ facetCocharVec D x j) := by
    funext j
    rw [map_zpow]
    congr 1
    apply Units.ext
    simp only [Units.coe_map, muNUnitK_val]
    change ψ ((1 : L) ⊗ₜ[k] MonoidAlgebra.single (ofAdd (1 : ZMod N)) 1) =
      MonoidAlgebra.single (ofAdd (1 : ZMod N)) 1
    simp [ψ, muKToL, MonoidAlgebra.liftNCRingHom_single]
  rw [hcomp_L, htor_eq] at hpush
  exact hpush

/-- Compatibility of `facetCentralizerIdCompToPoints` with a `k`-point of `facetCentralizerAlg`
whose kernel lies in `connectedComponent (augmentationPoint)`. -/
theorem facetCentralizerIdCompToPoints_of_connectedComponent (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) (L : Type u) [Field L] [Algebra k L]
    (q : facetCentralizerAlg k D x →ₐ[k] k)
    (hq : AlgHom.kernelPoint q ∈
      connectedComponent (Bialgebra.augmentationPoint k (facetCentralizerAlg k D x))) :
    ∃ p : WithConv ((L ⊗[k] facetCentralizerIdCompAlg k D x) →ₐ[L] L),
      facetCentralizerIdCompToPoints k D x L p =
        chevalleyPointsMap D (algebraMap k L)
          (chevalleyBaseChangePointsEquiv D k k
            (toConv (q.comp (Ideal.Quotient.mkₐ k
              (BialgHom.centralizerHopfIdeal (facetMuNHom k D x)).toIdeal)))) := by
  let _ : IsNoetherianRing (facetCentralizerAlg k D x) :=
    Algebra.FiniteType.isNoetherianRing k (facetCentralizerAlg k D x)
  let _ : LocallyConnectedSpace (PrimeSpectrum (facetCentralizerAlg k D x)) := inferInstance
  let I_id := (identityComponentHopfIdealAnyField k (facetCentralizerAlg k D x)).toIdeal
  have hker_le : I_id ≤ RingHom.ker q.toRingHom := by
    let z₀ : PrimeSpectrum (facetCentralizerAlg k D x) :=
      Bialgebra.augmentationPoint k (facetCentralizerAlg k D x)
    let z : PrimeSpectrum (facetCentralizerAlg k D x) := AlgHom.kernelPoint q
    have hI : I_id = PrimeSpectrum.connectedComponentIdeal z₀ :=
      identityComponentHopfIdealAnyField_toIdeal k (facetCentralizerAlg k D x)
    have hmem :
        z ∈ PrimeSpectrum.zeroLocus (PrimeSpectrum.connectedComponentIdeal z₀ : Set _) := by
      rw [PrimeSpectrum.zeroLocus_connectedComponentIdeal]
      exact hq
    rw [PrimeSpectrum.mem_zeroLocus] at hmem
    have hle : I_id ≤ z.asIdeal := hI.symm ▸ hmem
    rw [AlgHom.kernelPoint_asIdeal] at hle
    exact hle
  let q_id : facetCentralizerIdCompAlg k D x →ₐ[k] k :=
    Ideal.Quotient.liftₐ I_id q (fun y hy => RingHom.mem_ker.mp (hker_le hy))
  let q_L : facetCentralizerIdCompAlg k D x →ₐ[k] L := (Algebra.ofId k L).comp q_id
  let p : WithConv ((L ⊗[k] facetCentralizerIdCompAlg k D x) →ₐ[L] L) :=
    AlgHom.baseChangePointsMulEquiv (k := k) (K := L)
      (A := facetCentralizerIdCompAlg k D x) (R := L) (toConv q_L)
  refine ⟨p, ?_⟩
  dsimp only [facetCentralizerIdCompToPoints, p]
  simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    MulEquiv.symm_apply_apply]
  have hnat := chevalleyBaseChangePointsEquiv_naturality D k (Algebra.ofId k L)
    (toConv (q.comp (Ideal.Quotient.mkₐ k
      (BialgHom.centralizerHopfIdeal (facetMuNHom k D x)).toIdeal)))
  have hring : algebraMap k L = (Algebra.ofId k L).toRingHom := rfl
  rw [hring, ← hnat]
  congr 1
  apply WithConv.ofConv_injective
  ext a
  rw [BialgHom.mapDomain_apply_apply, ofConv_toConv, ofConv_toConv, ofConv_toConv]
  change (Algebra.ofId k L) (q_id (Ideal.Quotient.mk I_id
    (Ideal.Quotient.mk (BialgHom.centralizerHopfIdeal (facetMuNHom k D x)).toIdeal a))) = _
  dsimp only [q_id, Ideal.Quotient.liftₐ_apply]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  rfl

end CentralizerIdComp

/-! ### 4. Lifting Centralizer Big-Cell Points to `chevalleyAffineConnected L D` -/

section CentralizerLift

private theorem chevalleyPointsMap_rootSubgroupPoints (D : t.ChevalleyDatum ht) {A B : Type u}
    [CommRing A] [CommRing B] (φ : A →+* B) (γ : Fin t.numRoots) (a : A) :
    chevalleyPointsMap D φ (D.rootSubgroupPoints γ A (ofAdd a)) =
      D.rootSubgroupPoints γ B (ofAdd (φ a)) := by
  apply Subtype.ext
  rw [coe_chevalleyPointsMap,
    ← GeneralLinear.IntegralPointsPresentation.coe_map
      (D.pointsPresentation A) (D.pointsPresentation B) φ]
  simpa only [toAdd_ofAdd] using congrArg Subtype.val (D.map_rootSubgroupPoints φ γ (ofAdd a))

/-- Action of `facetConjMap` on torus points. -/
theorem facetConjMap_torusPoints (L : Type u) [Field L] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (s : Fin t.rank → (LaurentSeries L)ˣ) :
    facetConjMap L D x (D.torusPoints (LaurentSeries L) s) =
      D.torusPoints (LaurentSeries L)
        (fun r => Units.map (laurentRamify L (facetDenom x)).toMonoidHom (s r)) := by
  apply Subtype.ext
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  rw [coe_facetConjMap_apply, D.coe_torusPoints, D.coe_torusPoints,
    UniversalEnvelopingAlgebra.kostantTorusMatrix_apply,
    UniversalEnvelopingAlgebra.kostantTorusMatrix_apply,
    TauCeti.diagGL_coe, TauCeti.diagGL_coe]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, sub_self, HahnSeries.single_zero_one, one_mul,
      TauCeti.torusCharacter_def]
    rw [← Units.coeHom_apply, ← Units.coeHom_apply, map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [Units.coeHom_apply, map_zpow, Units.coe_map]
    rw [map_zpow₀]
    rfl
  · simp [Matrix.diagonal_apply_ne _ hij]

private theorem dvd_of_single_mul_eq_single {L : Type u} [Field L] (N : ℕ+)
    (r : ℤ) {c : L} (hc : c ≠ 0)
    (h : ((muNUnitK L N (AlgHom.id L (MuNAlg L N)) ^ r : (MuNAlg L N)ˣ) : MuNAlg L N) *
      algebraMap L (MuNAlg L N) c = algebraMap L (MuNAlg L N) c) :
    ((N : ℕ) : ℤ) ∣ r := by
  have hzpow : ∀ m : ℤ, ((muNUnitK L N (AlgHom.id L (MuNAlg L N)) ^ m : (MuNAlg L N)ˣ) :
      MuNAlg L N) = MonoidAlgebra.single (ofAdd (m : ZMod N)) (1 : L) := by
    intro m
    induction m using Int.induction_on with
    | zero => simp [MonoidAlgebra.one_def]
    | succ n ih =>
      rw [zpow_add_one, Units.val_mul, ih, muNUnitK_val, AlgHom.id_apply,
        MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, Int.cast_add, Int.cast_one]
    | pred n ih =>
      rw [zpow_sub_one, Units.val_mul, ih]
      have hmul : ((muNUnitK L N (AlgHom.id L (MuNAlg L N)) : (MuNAlg L N)ˣ) : MuNAlg L N) *
          MonoidAlgebra.single (ofAdd (-1 : ZMod N)) (1 : L) = 1 := by
        rw [muNUnitK_val, AlgHom.id_apply, MonoidAlgebra.single_mul_single, one_mul,
          ← ofAdd_add, add_neg_cancel, ofAdd_zero, MonoidAlgebra.one_def]
      have hinv : ((muNUnitK L N (AlgHom.id L (MuNAlg L N)))⁻¹ : (MuNAlg L N)ˣ).val =
          MonoidAlgebra.single (ofAdd (-1 : ZMod N)) (1 : L) := by
        calc ((muNUnitK L N (AlgHom.id L (MuNAlg L N)))⁻¹ : (MuNAlg L N)ˣ).val
            = ((muNUnitK L N (AlgHom.id L (MuNAlg L N)))⁻¹ : (MuNAlg L N)ˣ).val * 1 :=
              (mul_one _).symm
          _ = ((muNUnitK L N (AlgHom.id L (MuNAlg L N)))⁻¹ : (MuNAlg L N)ˣ).val *
                (((muNUnitK L N (AlgHom.id L (MuNAlg L N)) : (MuNAlg L N)ˣ) : MuNAlg L N) *
                  MonoidAlgebra.single (ofAdd (-1 : ZMod N)) (1 : L)) := by rw [hmul]
          _ = (((muNUnitK L N (AlgHom.id L (MuNAlg L N)))⁻¹ *
                muNUnitK L N (AlgHom.id L (MuNAlg L N)) : (MuNAlg L N)ˣ) : MuNAlg L N) *
                MonoidAlgebra.single (ofAdd (-1 : ZMod N)) (1 : L) := by
              rw [Units.val_mul, mul_assoc]
          _ = MonoidAlgebra.single (ofAdd (-1 : ZMod N)) (1 : L) := by
              rw [inv_mul_cancel, Units.val_one, one_mul]
      rw [hinv, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, Int.cast_sub, Int.cast_one,
        sub_eq_add_neg]
  have hsingle : algebraMap L (MuNAlg L N) c = MonoidAlgebra.single (1 : MuNChar N) c := by
    rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
  rw [hzpow r, hsingle, MonoidAlgebra.single_mul_single, mul_one, one_mul] at h
  have h1 : ofAdd (r : ZMod N) = (1 : MuNChar N) := (MonoidAlgebra.single_left_inj hc).mp h
  have h0 : (r : ZMod N) = 0 := by
    have := congrArg Multiplicative.toAdd h1
    simpa using this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd r N).mp h0

private theorem torusCharacter_muNUnitK (L : Type u) [Field L] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (γ : Fin t.numRoots) :
    TauCeti.torusCharacter
        (fun r => (muNUnitK L (facetDenom x) (AlgHom.id L (MuNAlg L (facetDenom x)))) ^
          facetCocharVec D x r)
        (D.coordinateRoot γ) =
      (muNUnitK L (facetDenom x) (AlgHom.id L (MuNAlg L (facetDenom x)))) ^
        facetRootInt D x γ := by
  have hroot : facetRootInt D x γ =
      ∑ r : Fin t.rank, D.coordinateRoot γ r * facetCocharVec D x r := by
    have hq : (facetRootInt D x γ : ℚ) =
        ((∑ r : Fin t.rank, D.coordinateRoot γ r * facetCocharVec D x r : ℤ) : ℚ) := by
      rw [← facetDenom_mul_root' D x γ]
      have h := root'_cocharRat D γ (facetCocharVec D x)
      rw [cocharRat_facetCocharVec, map_smul, smul_eq_mul] at h
      simpa only [Int.cast_sum, Int.cast_mul] using h
    exact_mod_cast hq
  rw [TauCeti.torusCharacter_def, hroot]
  simp only [← zpow_mul, mul_comm (facetCocharVec D x _), Finset.prod_zpow_eq_zpow_sum]

/-- **Centralizer big-cell lifting**: every big-cell point `m ∈ D.points L` commuting with the
`μ_N` facet cocharacter lifts via `facetConjMap L D x` to an element of
`chevalleyAffineConnected L D` whose ramified conjugate is the constant power series point
`PowerSeries.C m`. -/
theorem lift_centralizer_bigCell_point (L : Type u) [Field L] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (m : D.points L) (hm_big : m ∈ chevalleyBigCell D L)
    (hm_comm : Commute
      (chevalleyPointsMap D (algebraMap L (MuNAlg L (facetDenom x))) m)
      (D.torusPoints (MuNAlg L (facetDenom x)) fun r =>
        (muNUnitK L (facetDenom x) (AlgHom.id L (MuNAlg L (facetDenom x)))) ^
          facetCocharVec D x r)) :
    ∃ g ∈ chevalleyAffineConnected L D,
      facetConjMap L D x g =
        powerSeriesPointsMap L D (chevalleyPointsMap D PowerSeries.C m) := by
  classical
  let N := facetDenom x
  let R := MuNAlg L N
  let δ : D.points R := D.torusPoints R fun r =>
    (muNUnitK L N (AlgHom.id L R)) ^ facetCocharVec D x r
  obtain ⟨uNeg, huNeg, s, uPos, huPos, rfl⟩ := (mem_chevalleyBigCell_iff D L m).mp hm_big
  let lNeg : List (Fin t.numRoots) :=
    (Finset.univ.filter fun γ =>
      γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht)).toList
  have hlNeg_nodup : lNeg.Nodup := Finset.nodup_toList _
  have hlNeg_cover : ∀ γ, γ ∈ lNeg ↔
      γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := fun γ => by
    simp [lNeg]
  let lPos : List (Fin t.numRoots) :=
    (Finset.univ.filter fun γ =>
      γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)).toList
  have hlPos_nodup : lPos.Nodup := Finset.nodup_toList _
  have hlPos_cover : ∀ γ, γ ∈ lPos ↔
      γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := fun γ => by
    simp [lPos]
  obtain ⟨cNeg, hcNeg⟩ :=
    (mem_chevalleyNegPoints_iff_exists_prod D L hlNeg_nodup hlNeg_cover uNeg).mp huNeg
  obtain ⟨cPos, hcPos⟩ :=
    (mem_positivePoints_iff_exists_prod D L hlPos_nodup hlPos_cover uPos).mp huPos
  have hconj_eq : δ * chevalleyPointsMap D (algebraMap L R)
        (uNeg * D.torusPoints L s * uPos) * δ⁻¹ =
      chevalleyPointsMap D (algebraMap L R) (uNeg * D.torusPoints L s * uPos) := by
    rw [← hm_comm.eq, mul_inv_cancel_right]
  have hconj_factor : δ * chevalleyPointsMap D (algebraMap L R)
        (uNeg * D.torusPoints L s * uPos) * δ⁻¹ =
      (δ * chevalleyPointsMap D (algebraMap L R) uNeg * δ⁻¹) *
        D.torusPoints R (fun r => Units.map (algebraMap L R).toMonoidHom (s r)) *
        (δ * chevalleyPointsMap D (algebraMap L R) uPos * δ⁻¹) := by
    rw [map_mul, map_mul, chevalleyPointsMap_torusPoints]
    have hcommT : δ * D.torusPoints R (fun r => Units.map (algebraMap L R).toMonoidHom (s r)) =
        D.torusPoints R (fun r => Units.map (algebraMap L R).toMonoidHom (s r)) * δ := by
      dsimp only [δ]
      rw [← map_mul, ← map_mul]
      congr 1; funext r; exact mul_comm _ _
    calc δ * (chevalleyPointsMap D (algebraMap L R) uNeg *
            D.torusPoints R (fun r => Units.map (algebraMap L R).toMonoidHom (s r)) *
            chevalleyPointsMap D (algebraMap L R) uPos) * δ⁻¹
        = (δ * chevalleyPointsMap D (algebraMap L R) uNeg * δ⁻¹) *
            (δ * D.torusPoints R
              (fun r => Units.map (algebraMap L R).toMonoidHom (s r)) * δ⁻¹) *
            (δ * chevalleyPointsMap D (algebraMap L R) uPos * δ⁻¹) := by group
      _ = (δ * chevalleyPointsMap D (algebraMap L R) uNeg * δ⁻¹) *
            D.torusPoints R (fun r => Units.map (algebraMap L R).toMonoidHom (s r)) *
            (δ * chevalleyPointsMap D (algebraMap L R) uPos * δ⁻¹) := by
          rw [hcommT, mul_inv_cancel_right]
  have huNeg_conj_eq : δ * chevalleyPointsMap D (algebraMap L R) uNeg * δ⁻¹ =
      (lNeg.map fun γ => D.rootSubgroupPoints γ R
        (ofAdd ((((muNUnitK L N (AlgHom.id L R)) ^ facetRootInt D x γ : Rˣ) : R) *
          algebraMap L R (cNeg γ)))).prod := by
    rw [← hcNeg, map_list_prod, List.map_map]
    have hmap : ∀ l : List (Fin t.numRoots),
        δ * (l.map fun γ => chevalleyPointsMap D (algebraMap L R)
            (D.rootSubgroupPoints γ L (ofAdd (cNeg γ)))).prod * δ⁻¹ =
          (l.map fun γ => D.rootSubgroupPoints γ R
            (ofAdd ((((muNUnitK L N (AlgHom.id L R)) ^ facetRootInt D x γ : Rˣ) : R) *
              algebraMap L R (cNeg γ)))).prod := by
      intro l
      induction l with
      | nil => simp
      | cons γ tl ih =>
        simp only [List.map_cons, List.prod_cons]
        let head := chevalleyPointsMap D (algebraMap L R)
          (D.rootSubgroupPoints γ L (ofAdd (cNeg γ)))
        let tail := (tl.map fun γ => chevalleyPointsMap D (algebraMap L R)
          (D.rootSubgroupPoints γ L (ofAdd (cNeg γ)))).prod
        calc δ * (head * tail) * δ⁻¹
            = (δ * head * δ⁻¹) * (δ * tail * δ⁻¹) := by group
          _ = _ := by
              rw [ih]
              congr 1
              dsimp only [head, δ]
              rw [chevalleyPointsMap_rootSubgroupPoints, D.torusPoints_conj_rootSubgroupPoints,
                torusCharacter_muNUnitK]
    simpa only [Function.comp_def] using hmap lNeg
  have huPos_conj_eq : δ * chevalleyPointsMap D (algebraMap L R) uPos * δ⁻¹ =
      (lPos.map fun γ => D.rootSubgroupPoints γ R
        (ofAdd ((((muNUnitK L N (AlgHom.id L R)) ^ facetRootInt D x γ : Rˣ) : R) *
          algebraMap L R (cPos γ)))).prod := by
    rw [← hcPos, map_list_prod, List.map_map]
    have hmap : ∀ l : List (Fin t.numRoots),
        δ * (l.map fun γ => chevalleyPointsMap D (algebraMap L R)
            (D.rootSubgroupPoints γ L (ofAdd (cPos γ)))).prod * δ⁻¹ =
          (l.map fun γ => D.rootSubgroupPoints γ R
            (ofAdd ((((muNUnitK L N (AlgHom.id L R)) ^ facetRootInt D x γ : Rˣ) : R) *
              algebraMap L R (cPos γ)))).prod := by
      intro l
      induction l with
      | nil => simp
      | cons γ tl ih =>
        simp only [List.map_cons, List.prod_cons]
        let head := chevalleyPointsMap D (algebraMap L R)
          (D.rootSubgroupPoints γ L (ofAdd (cPos γ)))
        let tail := (tl.map fun γ => chevalleyPointsMap D (algebraMap L R)
          (D.rootSubgroupPoints γ L (ofAdd (cPos γ)))).prod
        calc δ * (head * tail) * δ⁻¹
            = (δ * head * δ⁻¹) * (δ * tail * δ⁻¹) := by group
          _ = _ := by
              rw [ih]
              congr 1
              dsimp only [head, δ]
              rw [chevalleyPointsMap_rootSubgroupPoints, D.torusPoints_conj_rootSubgroupPoints,
                torusCharacter_muNUnitK]
    simpa only [Function.comp_def] using hmap lPos
  have huNeg_R : chevalleyPointsMap D (algebraMap L R) uNeg ∈ chevalleyNegPoints D R := by
    rw [← hcNeg, map_list_prod, List.map_map]
    refine Subgroup.list_prod_mem _ fun z hz => ?_
    rw [List.mem_map] at hz
    obtain ⟨γ, hγ, rfl⟩ := hz
    dsimp only [Function.comp_def]
    rw [chevalleyPointsMap_rootSubgroupPoints]
    exact rootSubgroupPoints_mem_chevalleyNegPoints D R ((hlNeg_cover γ).mp hγ) _
  have huNeg_conj_R :
      δ * chevalleyPointsMap D (algebraMap L R) uNeg * δ⁻¹ ∈ chevalleyNegPoints D R := by
    rw [huNeg_conj_eq]
    refine Subgroup.list_prod_mem _ fun z hz => ?_
    rw [List.mem_map] at hz
    obtain ⟨γ, hγ, rfl⟩ := hz
    exact rootSubgroupPoints_mem_chevalleyNegPoints D R ((hlNeg_cover γ).mp hγ) _
  have huPos_R : chevalleyPointsMap D (algebraMap L R) uPos ∈ D.positivePoints R := by
    rw [← hcPos, map_list_prod, List.map_map]
    refine Subgroup.list_prod_mem _ fun z hz => ?_
    rw [List.mem_map] at hz
    obtain ⟨γ, hγ, rfl⟩ := hz
    dsimp only [Function.comp_def]
    rw [chevalleyPointsMap_rootSubgroupPoints]
    exact D.rootSubgroupPoints_mem_positivePoints R ((hlPos_cover γ).mp hγ) _
  have huPos_conj_R :
      δ * chevalleyPointsMap D (algebraMap L R) uPos * δ⁻¹ ∈ D.positivePoints R := by
    rw [huPos_conj_eq]
    refine Subgroup.list_prod_mem _ fun z hz => ?_
    rw [List.mem_map] at hz
    obtain ⟨γ, hγ, rfl⟩ := hz
    exact D.rootSubgroupPoints_mem_positivePoints R ((hlPos_cover γ).mp hγ) _
  have hldu_eq : (δ * chevalleyPointsMap D (algebraMap L R) uNeg * δ⁻¹) *
        D.torusPoints R (fun r => Units.map (algebraMap L R).toMonoidHom (s r)) *
        (δ * chevalleyPointsMap D (algebraMap L R) uPos * δ⁻¹) =
      chevalleyPointsMap D (algebraMap L R) uNeg *
        D.torusPoints R (fun r => Units.map (algebraMap L R).toMonoidHom (s r)) *
        chevalleyPointsMap D (algebraMap L R) uPos := by
    rw [← hconj_factor, hconj_eq, map_mul, map_mul, chevalleyPointsMap_torusPoints]
  obtain ⟨heqNeg, _, heqPos⟩ :=
    blockLDU_unique D R huNeg_conj_R huNeg_R huPos_conj_R huPos_R hldu_eq
  have hcoordNeg : ∀ γ ∈ lNeg,
      (((muNUnitK L N (AlgHom.id L R)) ^ facetRootInt D x γ : Rˣ) : R) *
          algebraMap L R (cNeg γ) =
        algebraMap L R (cNeg γ) := by
    rw [huNeg_conj_eq, ← hcNeg, map_list_prod, List.map_map] at heqNeg
    have heqNeg' : (lNeg.map fun γ => D.rootSubgroupPoints γ R
          (ofAdd ((((muNUnitK L N (AlgHom.id L R)) ^ facetRootInt D x γ : Rˣ) : R) *
            algebraMap L R (cNeg γ)))).prod =
        (lNeg.map fun γ => D.rootSubgroupPoints γ R (ofAdd (algebraMap L R (cNeg γ)))).prod := by
      simpa only [Function.comp_def, chevalleyPointsMap_rootSubgroupPoints] using heqNeg
    exact (list_prod_map_rootSubgroupPoints_neg_inj D R hlNeg_nodup
      (fun γ hγ => (hlNeg_cover γ).mp hγ)).mp heqNeg'
  have hcoordPos : ∀ γ ∈ lPos,
      (((muNUnitK L N (AlgHom.id L R)) ^ facetRootInt D x γ : Rˣ) : R) *
          algebraMap L R (cPos γ) =
        algebraMap L R (cPos γ) := by
    rw [huPos_conj_eq, ← hcPos, map_list_prod, List.map_map] at heqPos
    have heqPos' : (lPos.map fun γ => D.rootSubgroupPoints γ R
          (ofAdd ((((muNUnitK L N (AlgHom.id L R)) ^ facetRootInt D x γ : Rˣ) : R) *
            algebraMap L R (cPos γ)))).prod =
        (lPos.map fun γ => D.rootSubgroupPoints γ R (ofAdd (algebraMap L R (cPos γ)))).prod := by
      simpa only [Function.comp_def, chevalleyPointsMap_rootSubgroupPoints] using heqPos
    exact (list_prod_map_rootSubgroupPoints_pos_inj D R hlPos_nodup
      (fun γ hγ => (hlPos_cover γ).mp hγ)).mp heqPos'
  let gNeg : D.points (LaurentSeries L) :=
    (lNeg.map fun γ => D.rootSubgroupPoints γ (LaurentSeries L)
      (ofAdd (HahnSeries.single (-(facetRootInt D x γ / ((N : ℕ) : ℤ))) (cNeg γ)))).prod
  let gT : D.points (LaurentSeries L) :=
    D.torusPoints (LaurentSeries L) fun r =>
      Units.map (HahnSeries.C (Γ := ℤ) (R := L)).toMonoidHom (s r)
  let gPos : D.points (LaurentSeries L) :=
    (lPos.map fun γ => D.rootSubgroupPoints γ (LaurentSeries L)
      (ofAdd (HahnSeries.single (-(facetRootInt D x γ / ((N : ℕ) : ℤ))) (cPos γ)))).prod
  refine ⟨gNeg * gT * gPos, ?_, ?_⟩
  · have hgNeg_mem : gNeg ∈ chevalleyAffineConnected L D := by
      refine Subgroup.list_prod_mem _ fun z hz => ?_
      rw [List.mem_map] at hz
      obtain ⟨γ, _, rfl⟩ := hz
      rw [chevalleyAffineConnected_def]
      exact Subgroup.mem_sup_left
        (rootSubgroupPoints_mem_chevalleyElemPoints D (LaurentSeries L) γ _)
    have hgPos_mem : gPos ∈ chevalleyAffineConnected L D := by
      refine Subgroup.list_prod_mem _ fun z hz => ?_
      rw [List.mem_map] at hz
      obtain ⟨γ, _, rfl⟩ := hz
      rw [chevalleyAffineConnected_def]
      exact Subgroup.mem_sup_left
        (rootSubgroupPoints_mem_chevalleyElemPoints D (LaurentSeries L) γ _)
    have hgT_mem : gT ∈ chevalleyAffineConnected L D := by
      have hI : gT ∈ integralTorus L D := by
        rw [mem_integralTorus_iff]
        refine ⟨fun r => Units.map (PowerSeries.C (R := L)).toMonoidHom (s r), ?_⟩
        rw [powerSeriesPointsMap_torusPoints]
        congr 1; funext r; apply Units.ext
        simp [HahnSeries.ofPowerSeries_C]
      exact chevalleyIwahori_le_affineConnected L D
        ((chevalleyIwahori_inf_weylSubgroup L D ▸ hI).1)
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hgNeg_mem hgT_mem) hgPos_mem
  · rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    congr 1
    · congr 1
      · dsimp only [gNeg]
        rw [← hcNeg, map_list_prod, map_list_prod, map_list_prod, List.map_map, List.map_map,
          List.map_map]
        refine congrArg List.prod (List.map_congr_left fun γ hγ => ?_)
        dsimp only [Function.comp_def]
        rw [facetConjMap_rootSubgroupPoints_single, chevalleyPointsMap_rootSubgroupPoints,
          powerSeriesPointsMap_rootSubgroupPoints, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
        by_cases hcz : cNeg γ = 0
        · simp [hcz]
        · have hdvd := dvd_of_single_mul_eq_single N (facetRootInt D x γ) hcz (hcoordNeg γ hγ)
          have hzero : facetRootInt D x γ + ((N : ℕ) : ℤ) *
              (-(facetRootInt D x γ / ((N : ℕ) : ℤ))) = 0 := by
            rw [mul_neg, Int.mul_ediv_cancel' hdvd, add_neg_cancel]
          rw [hzero]
      · dsimp only [gT]
        rw [facetConjMap_torusPoints, chevalleyPointsMap_torusPoints,
          powerSeriesPointsMap_torusPoints]
        congr 1; funext r; apply Units.ext
        simp [laurentRamify_single, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
    · dsimp only [gPos]
      rw [← hcPos, map_list_prod, map_list_prod, map_list_prod, List.map_map, List.map_map,
        List.map_map]
      refine congrArg List.prod (List.map_congr_left fun γ hγ => ?_)
      dsimp only [Function.comp_def]
      rw [facetConjMap_rootSubgroupPoints_single, chevalleyPointsMap_rootSubgroupPoints,
        powerSeriesPointsMap_rootSubgroupPoints, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
      by_cases hcz : cPos γ = 0
      · simp [hcz]
      · have hdvd := dvd_of_single_mul_eq_single N (facetRootInt D x γ) hcz (hcoordPos γ hγ)
        have hzero : facetRootInt D x γ + ((N : ℕ) : ℤ) *
            (-(facetRootInt D x γ / ((N : ℕ) : ℤ))) = 0 := by
          rw [mul_neg, Int.mul_ediv_cancel' hdvd, add_neg_cancel]
        rw [hzero]

end CentralizerLift

/-! ### 5. Reduction-Modulo-`t` Kernel Criterion -/

section KernelIwahori

private theorem coeff_ofPowerSeries_eq_zero_of_le_zero {L : Type u} [Field L]
    {b : PowerSeries L} (hb0 : PowerSeries.constantCoeff b = 0) {n : ℤ} (hn : n ≤ 0) :
    (HahnSeries.ofPowerSeries ℤ L b).coeff n = 0 := by
  rcases lt_or_eq_of_le hn with hlt | rfl
  · exact (HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero.mp
      ((mem_nonnegSubring_iff_mem_ofPowerSeries_range L _).mpr ⟨b, rfl⟩)) n hlt
  · change (HahnSeries.ofPowerSeries ℤ L b).coeff ((0 : ℕ) : ℤ) = 0
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff]
    exact hb0

/-- **Kernel of reduction modulo `t` lands in the standard Iwahori**: for `x` in the closed
fundamental alcove, if `facetConjMap L D x g' = powerSeriesPointsMap L D h_ps` and
`ev0PointsMap L D h_ps = 1`, then `g' ∈ chevalleyIwahori L D`. -/
theorem mem_chevalleyIwahori_of_facetConjMap_constantCoeff_eq_one (L : Type u) [Field L]
    (D : t.ChevalleyDatum ht) {x : Fin t.rank → ℚ}
    (hx :
      let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
      x ∈ RootPairing.closedFundamentalAlcove (t.rationalRootSystem ht) (t.rationalBase ht))
    {g' : D.points (LaurentSeries L)} {h_ps : D.points (PowerSeries L)}
    (hconj : facetConjMap L D x g' = powerSeriesPointsMap L D h_ps)
    (hev : ev0PointsMap L D h_ps = 1) :
    g' ∈ chevalleyIwahori L D := by
  classical
  let N := facetDenom x
  have hh_big : h_ps ∈ chevalleyBigCell D (PowerSeries L) := by
    rw [mem_chevalleyBigCell_iff_isUnit_evalDenom, PowerSeries.isUnit_iff_constantCoeff]
    have h1 := eval_chevalleyBigCellDenom_chevalleyPointsMap D
      (PowerSeries.constantCoeff (R := L)) h_ps
    have hev' : chevalleyPointsMap D (PowerSeries.constantCoeff (R := L)) h_ps = 1 := by
      have : chevalleyPointsMap D (PowerSeries.constantCoeff (R := L)) h_ps =
          ev0PointsMap L D h_ps := by
        apply Subtype.ext
        rw [coe_chevalleyPointsMap, coe_ev0PointsMap]
      rw [this, hev]
    rw [hev', eval_chevalleyBigCellDenom_one] at h1
    rw [← h1]
    exact isUnit_one
  have hg'_big : g' ∈ chevalleyBigCell D (LaurentSeries L) := by
    rw [mem_chevalleyBigCell_iff_isUnit_evalDenom, isUnit_iff_ne_zero]
    intro h0
    have hram := eval_chevalleyBigCellDenom_facetConjMap L D x g'
    have hps_eq : powerSeriesPointsMap L D h_ps =
        chevalleyPointsMap D (HahnSeries.ofPowerSeries ℤ L) h_ps :=
      Subtype.ext (by rw [coe_powerSeriesPointsMap, coe_chevalleyPointsMap])
    rw [h0, map_zero, hconj, hps_eq, eval_chevalleyBigCellDenom_chevalleyPointsMap] at hram
    have hps_unit := (mem_chevalleyBigCell_iff_isUnit_evalDenom D h_ps).mp hh_big
    exact hps_unit.ne_zero (HahnSeries.ofPowerSeries_injective (hram.trans (map_zero _).symm))
  obtain ⟨hNeg, hhNeg, s_ps, hPos, hhPos, hh_eq⟩ :=
    (mem_chevalleyBigCell_iff D (PowerSeries L) h_ps).mp hh_big
  obtain ⟨uNeg, huNeg, s', uPos, huPos, hg'_eq⟩ :=
    (mem_chevalleyBigCell_iff D (LaurentSeries L) g').mp hg'_big
  let lNeg : List (Fin t.numRoots) :=
    (Finset.univ.filter fun γ =>
      γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht)).toList
  have hlNeg_nodup : lNeg.Nodup := Finset.nodup_toList _
  have hlNeg_cover : ∀ γ, γ ∈ lNeg ↔
      γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := fun γ => by
    simp [lNeg]
  let lPos : List (Fin t.numRoots) :=
    (Finset.univ.filter fun γ =>
      γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)).toList
  have hlPos_nodup : lPos.Nodup := Finset.nodup_toList _
  have hlPos_cover : ∀ γ, γ ∈ lPos ↔
      γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := fun γ => by
    simp [lPos]
  obtain ⟨bNeg, hbNeg⟩ := (mem_chevalleyNegPoints_iff_exists_prod D (PowerSeries L) hlNeg_nodup
    hlNeg_cover hNeg).mp hhNeg
  obtain ⟨bPos, hbPos⟩ := (mem_positivePoints_iff_exists_prod D (PowerSeries L) hlPos_nodup
    hlPos_cover hPos).mp hhPos
  obtain ⟨cNeg, hcNeg⟩ :=
    (mem_chevalleyNegPoints_iff_exists_prod D (LaurentSeries L) hlNeg_nodup
      hlNeg_cover uNeg).mp huNeg
  obtain ⟨cPos, hcPos⟩ := (mem_positivePoints_iff_exists_prod D (LaurentSeries L) hlPos_nodup
    hlPos_cover uPos).mp huPos
  have hev_factors : ev0PointsMap L D hNeg = 1 ∧ ev0PointsMap L D hPos = 1 := by
    have h1 : ev0PointsMap L D hNeg *
        D.torusPoints L (fun r => Units.map PowerSeries.constantCoeff.toMonoidHom (s_ps r)) *
        ev0PointsMap L D hPos = 1 * D.torusPoints L 1 * 1 := by
      rw [← ev0PointsMap_torusPoints, ← map_mul, ← map_mul, ← hh_eq, hev, map_one, one_mul,
        mul_one]
    have hhNeg_L : ev0PointsMap L D hNeg ∈ chevalleyNegPoints D L := by
      rw [← hbNeg, map_list_prod, List.map_map]
      refine Subgroup.list_prod_mem _ fun z hz => ?_
      rw [List.mem_map] at hz; obtain ⟨γ, hγ, rfl⟩ := hz
      dsimp only [Function.comp_def]; rw [ev0PointsMap_rootSubgroupPoints]
      exact rootSubgroupPoints_mem_chevalleyNegPoints D L ((hlNeg_cover γ).mp hγ) _
    have hhPos_L : ev0PointsMap L D hPos ∈ D.positivePoints L := by
      rw [← hbPos, map_list_prod, List.map_map]
      refine Subgroup.list_prod_mem _ fun z hz => ?_
      rw [List.mem_map] at hz; obtain ⟨γ, hγ, rfl⟩ := hz
      dsimp only [Function.comp_def]; rw [ev0PointsMap_rootSubgroupPoints]
      exact D.rootSubgroupPoints_mem_positivePoints L ((hlPos_cover γ).mp hγ) _
    obtain ⟨h1Neg, _, h1Pos⟩ := blockLDU_unique D L hhNeg_L (Subgroup.one_mem _) hhPos_L
      (Subgroup.one_mem _) h1
    exact ⟨h1Neg, h1Pos⟩
  have hbNeg0 : ∀ γ ∈ lNeg, PowerSeries.constantCoeff (bNeg γ) = 0 := by
    have hprod : (lNeg.map fun γ =>
        D.rootSubgroupPoints γ L (ofAdd (PowerSeries.constantCoeff (bNeg γ)))).prod =
        (lNeg.map fun γ => D.rootSubgroupPoints γ L (ofAdd (0 : L))).prod := by
      have h0 : (lNeg.map fun γ => D.rootSubgroupPoints γ L (ofAdd (0 : L))).prod = 1 :=
        List.prod_eq_one fun z hz => by
          rw [List.mem_map] at hz; obtain ⟨γ, _, rfl⟩ := hz; simp
      rw [h0, ← hev_factors.1, ← hbNeg, map_list_prod, List.map_map]
      simp only [Function.comp_def, ev0PointsMap_rootSubgroupPoints]
    exact (list_prod_map_rootSubgroupPoints_neg_inj D L hlNeg_nodup
      (fun γ hγ => (hlNeg_cover γ).mp hγ)).mp hprod
  have hbPos0 : ∀ γ ∈ lPos, PowerSeries.constantCoeff (bPos γ) = 0 := by
    have hprod : (lPos.map fun γ =>
        D.rootSubgroupPoints γ L (ofAdd (PowerSeries.constantCoeff (bPos γ)))).prod =
        (lPos.map fun γ => D.rootSubgroupPoints γ L (ofAdd (0 : L))).prod := by
      have h0 : (lPos.map fun γ => D.rootSubgroupPoints γ L (ofAdd (0 : L))).prod = 1 :=
        List.prod_eq_one fun z hz => by
          rw [List.mem_map] at hz; obtain ⟨γ, _, rfl⟩ := hz; simp
      rw [h0, ← hev_factors.2, ← hbPos, map_list_prod, List.map_map]
      simp only [Function.comp_def, ev0PointsMap_rootSubgroupPoints]
    exact (list_prod_map_rootSubgroupPoints_pos_inj D L hlPos_nodup
      (fun γ hγ => (hlPos_cover γ).mp hγ)).mp hprod
  have hfc_uNeg : facetConjMap L D x uNeg =
      (lNeg.map fun γ => D.rootSubgroupPoints γ (LaurentSeries L)
        (ofAdd (HahnSeries.single (facetRootInt D x γ) (1 : L) *
          laurentRamify L N (cNeg γ)))).prod := by
    rw [← hcNeg, map_list_prod, List.map_map]
    simp only [Function.comp_def, facetConjMap_rootSubgroupPoints]
    rfl
  have hfc_uPos : facetConjMap L D x uPos =
      (lPos.map fun γ => D.rootSubgroupPoints γ (LaurentSeries L)
        (ofAdd (HahnSeries.single (facetRootInt D x γ) (1 : L) *
          laurentRamify L N (cPos γ)))).prod := by
    rw [← hcPos, map_list_prod, List.map_map]
    simp only [Function.comp_def, facetConjMap_rootSubgroupPoints]
    rfl
  have hfc_T : facetConjMap L D x (D.torusPoints (LaurentSeries L) s') =
      D.torusPoints (LaurentSeries L)
        (fun r => Units.map (laurentRamify L N).toMonoidHom (s' r)) :=
    facetConjMap_torusPoints L D x s'
  have hfc_uNeg_mem : facetConjMap L D x uNeg ∈ chevalleyNegPoints D (LaurentSeries L) := by
    rw [hfc_uNeg]
    refine Subgroup.list_prod_mem _ fun z hz => ?_
    rw [List.mem_map] at hz; obtain ⟨γ, hγ, rfl⟩ := hz
    exact rootSubgroupPoints_mem_chevalleyNegPoints D _ ((hlNeg_cover γ).mp hγ) _
  have hfc_uPos_mem : facetConjMap L D x uPos ∈ D.positivePoints (LaurentSeries L) := by
    rw [hfc_uPos]
    refine Subgroup.list_prod_mem _ fun z hz => ?_
    rw [List.mem_map] at hz; obtain ⟨γ, hγ, rfl⟩ := hz
    exact D.rootSubgroupPoints_mem_positivePoints _ ((hlPos_cover γ).mp hγ) _
  have hps_hNeg_mem : powerSeriesPointsMap L D hNeg ∈ chevalleyNegPoints D (LaurentSeries L) := by
    rw [← hbNeg, map_list_prod, List.map_map]
    refine Subgroup.list_prod_mem _ fun z hz => ?_
    rw [List.mem_map] at hz; obtain ⟨γ, hγ, rfl⟩ := hz
    dsimp only [Function.comp_def]; rw [powerSeriesPointsMap_rootSubgroupPoints]
    exact rootSubgroupPoints_mem_chevalleyNegPoints D _ ((hlNeg_cover γ).mp hγ) _
  have hps_hPos_mem : powerSeriesPointsMap L D hPos ∈ D.positivePoints (LaurentSeries L) := by
    rw [← hbPos, map_list_prod, List.map_map]
    refine Subgroup.list_prod_mem _ fun z hz => ?_
    rw [List.mem_map] at hz; obtain ⟨γ, hγ, rfl⟩ := hz
    dsimp only [Function.comp_def]; rw [powerSeriesPointsMap_rootSubgroupPoints]
    exact D.rootSubgroupPoints_mem_positivePoints _ ((hlPos_cover γ).mp hγ) _
  have hLDU_K : facetConjMap L D x uNeg *
        D.torusPoints (LaurentSeries L)
          (fun r => Units.map (laurentRamify L N).toMonoidHom (s' r)) *
        facetConjMap L D x uPos =
      powerSeriesPointsMap L D hNeg *
        D.torusPoints (LaurentSeries L)
          (fun r => Units.map (HahnSeries.ofPowerSeries ℤ L : PowerSeries L →* LaurentSeries L)
            (s_ps r)) *
        powerSeriesPointsMap L D hPos := by
    rw [← hfc_T, ← map_mul, ← map_mul, ← hg'_eq, hconj, hh_eq, map_mul, map_mul,
      powerSeriesPointsMap_torusPoints]
  obtain ⟨heqNeg, heqT, heqPos⟩ := blockLDU_unique D (LaurentSeries L) hfc_uNeg_mem hps_hNeg_mem
    hfc_uPos_mem hps_hPos_mem hLDU_K
  have hcoordNeg : ∀ γ ∈ lNeg,
      HahnSeries.single (facetRootInt D x γ) (1 : L) * laurentRamify L N (cNeg γ) =
        HahnSeries.ofPowerSeries ℤ L (bNeg γ) := by
    rw [hfc_uNeg, ← hbNeg, map_list_prod, List.map_map] at heqNeg
    have heqNeg' : (lNeg.map fun γ => D.rootSubgroupPoints γ (LaurentSeries L)
          (ofAdd (HahnSeries.single (facetRootInt D x γ) (1 : L) *
            laurentRamify L N (cNeg γ)))).prod =
        (lNeg.map fun γ => D.rootSubgroupPoints γ (LaurentSeries L)
          (ofAdd (HahnSeries.ofPowerSeries ℤ L (bNeg γ)))).prod := by
      simpa only [Function.comp_def, powerSeriesPointsMap_rootSubgroupPoints] using heqNeg
    exact (list_prod_map_rootSubgroupPoints_neg_inj D (LaurentSeries L) hlNeg_nodup
      (fun γ hγ => (hlNeg_cover γ).mp hγ)).mp heqNeg'
  have hcoordPos : ∀ γ ∈ lPos,
      HahnSeries.single (facetRootInt D x γ) (1 : L) * laurentRamify L N (cPos γ) =
        HahnSeries.ofPowerSeries ℤ L (bPos γ) := by
    rw [hfc_uPos, ← hbPos, map_list_prod, List.map_map] at heqPos
    have heqPos' : (lPos.map fun γ => D.rootSubgroupPoints γ (LaurentSeries L)
          (ofAdd (HahnSeries.single (facetRootInt D x γ) (1 : L) *
            laurentRamify L N (cPos γ)))).prod =
        (lPos.map fun γ => D.rootSubgroupPoints γ (LaurentSeries L)
          (ofAdd (HahnSeries.ofPowerSeries ℤ L (bPos γ)))).prod := by
      simpa only [Function.comp_def, powerSeriesPointsMap_rootSubgroupPoints] using heqPos
    exact (list_prod_map_rootSubgroupPoints_pos_inj D (LaurentSeries L) hlPos_nodup
      (fun γ hγ => (hlPos_cover γ).mp hγ)).mp heqPos'
  rw [hg'_eq, mem_chevalleyIwahori_iff_exists_neg_torus_pos]
  refine ⟨uNeg, ?_, D.torusPoints (LaurentSeries L) s', ?_, uPos, ?_, rfl⟩
  · rw [← hcNeg]
    refine Subgroup.list_prod_mem _ fun z hz => ?_
    rw [List.mem_map] at hz; obtain ⟨γ, hγ, rfl⟩ := hz
    have hγ_neg := (hlNeg_cover γ).mp hγ
    have hroot_le : facetRootInt D x γ ≤ 0 := by
      have hq : (facetRootInt D x γ : ℚ) ≤ 0 := by
        rw [← facetDenom_mul_root' D x γ]
        exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast (facetDenom x).pos.le)
          (root'_mem_closedFundamentalAlcove_neg hx hγ_neg).2
      exact_mod_cast hq
    have hcoeff_le0 : ∀ m : ℤ, m ≤ 0 → (cNeg γ).coeff m = 0 := by
      intro m hm
      have hidx : facetRootInt D x γ + ((N : ℕ) : ℤ) * m ≤ 0 := by
        have hN : (0 : ℤ) ≤ ((N : ℕ) : ℤ) := Int.natCast_nonneg _
        nlinarith
      have h0 := coeff_ofPowerSeries_eq_zero_of_le_zero (hbNeg0 γ hγ) hidx
      rw [← hcoordNeg γ hγ, HahnSeries.coeff_single_mul, one_mul, add_sub_cancel_left,
        laurentRamify_coeff_mul] at h0
      exact h0
    have hnonneg : cNeg γ ∈ HahnSeries.nonnegSubring ℤ L :=
      HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero.mpr fun m hm => hcoeff_le0 m hm.le
    obtain ⟨a, ha⟩ := (mem_nonnegSubring_iff_mem_ofPowerSeries_range L _).mp hnonneg
    have ha0 : PowerSeries.constantCoeff a = 0 := by
      have h0 := hcoeff_le0 0 le_rfl
      rw [← ha] at h0
      change (HahnSeries.ofPowerSeries ℤ L a).coeff ((0 : ℕ) : ℤ) = 0 at h0
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff] at h0
      exact h0
    rw [← ha, strictNegIwahori_def]
    exact Subgroup.subset_closure ⟨γ, a, hγ_neg, ha0, rfl⟩
  · rw [mem_integralTorus_iff]
    have hval_mem : ∀ r : Fin t.rank,
        ((s' r : (LaurentSeries L)ˣ) : LaurentSeries L) ∈ HahnSeries.nonnegSubring ℤ L ∧
        (((s' r)⁻¹ : (LaurentSeries L)ˣ) : LaurentSeries L) ∈
          HahnSeries.nonnegSubring ℤ L := by
      intro r
      have hr := congrFun heqT r
      have h1 : laurentRamify L N ((s' r : (LaurentSeries L)ˣ) : LaurentSeries L) =
          HahnSeries.ofPowerSeries ℤ L (s_ps r : PowerSeries L) :=
        congrArg Units.val hr
      have h2 : laurentRamify L N (((s' r)⁻¹ : (LaurentSeries L)ˣ) : LaurentSeries L) =
          HahnSeries.ofPowerSeries ℤ L (((s_ps r)⁻¹ : (PowerSeries L)ˣ) : PowerSeries L) := by
        have hr' := congrArg (fun u : (LaurentSeries L)ˣ =>
          ((u⁻¹ : (LaurentSeries L)ˣ) : LaurentSeries L)) hr
        simp only [← map_inv, Units.coe_map] at hr'
        exact hr'
      constructor
      · exact (laurentRamify_mem_nonnegSubring_iff L N _).mp
          (h1.symm ▸ (mem_nonnegSubring_iff_mem_ofPowerSeries_range L _).mpr ⟨_, rfl⟩)
      · exact (laurentRamify_mem_nonnegSubring_iff L N _).mp
          (h2.symm ▸ (mem_nonnegSubring_iff_mem_ofPowerSeries_range L _).mpr ⟨_, rfl⟩)
    have hex : ∀ r : Fin t.rank, ∃ u : (PowerSeries L)ˣ,
        Units.map (HahnSeries.ofPowerSeries ℤ L).toMonoidHom u = s' r := by
      intro r
      obtain ⟨a, ha⟩ := (mem_nonnegSubring_iff_mem_ofPowerSeries_range L _).mp (hval_mem r).1
      obtain ⟨b, hb⟩ := (mem_nonnegSubring_iff_mem_ofPowerSeries_range L _).mp (hval_mem r).2
      have hab : a * b = 1 := HahnSeries.ofPowerSeries_injective <| by
        rw [RingHom.map_mul, ha, hb, Units.mul_inv, RingHom.map_one]
      have hba : b * a = 1 := mul_comm a b ▸ hab
      exact ⟨⟨a, b, hab, hba⟩, Units.ext ha⟩
    choose v hv using hex
    refine ⟨v, ?_⟩
    rw [powerSeriesPointsMap_torusPoints]
    exact congrArg (D.torusPoints (LaurentSeries L)) (funext hv)
  · rw [← hcPos]
    refine Subgroup.list_prod_mem _ fun z hz => ?_
    rw [List.mem_map] at hz; obtain ⟨γ, hγ, rfl⟩ := hz
    have hγ_pos := (hlPos_cover γ).mp hγ
    have hroot_le : facetRootInt D x γ ≤ ((N : ℕ) : ℤ) := by
      have hq : (facetRootInt D x γ : ℚ) ≤ ((N : ℕ) : ℚ) := by
        rw [← facetDenom_mul_root' D x γ]
        have hN : (0 : ℚ) ≤ ((N : ℕ) : ℚ) := by exact_mod_cast (facetDenom x).pos.le
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (root'_mem_closedFundamentalAlcove_pos hx hγ_pos).2 hN
      exact_mod_cast hq
    have hnonneg : cPos γ ∈ HahnSeries.nonnegSubring ℤ L := by
      refine HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero.mpr fun m hm => ?_
      have hidx : facetRootInt D x γ + ((N : ℕ) : ℤ) * m ≤ 0 := by
        have hN : (0 : ℤ) ≤ ((N : ℕ) : ℤ) := Int.natCast_nonneg _
        nlinarith
      have h0 := coeff_ofPowerSeries_eq_zero_of_le_zero (hbPos0 γ hγ) hidx
      rw [← hcoordPos γ hγ, HahnSeries.coeff_single_mul, one_mul, add_sub_cancel_left,
        laurentRamify_coeff_mul] at h0
      exact h0
    obtain ⟨a, ha⟩ := (mem_nonnegSubring_iff_mem_ofPowerSeries_range L _).mp hnonneg
    rw [mem_integralPosPoints_iff]
    refine ⟨D.rootSubgroupPoints γ (PowerSeries L) (ofAdd a),
      D.rootSubgroupPoints_mem_positivePoints (PowerSeries L) hγ_pos _, ?_⟩
    rw [powerSeriesPointsMap_rootSubgroupPoints, ha]

end KernelIwahori

end AlgebraicGeometry.Parahoric
