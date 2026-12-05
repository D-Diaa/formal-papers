module

public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Reflection
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Unit

/-!
# The K3 and Mukai Integral Lattices and Generalized Mukai Pairings

This module develops the integral-lattice foundations of K3 surfaces and their derived and moduli
theories on top of `TauCeti.IntegralLattice` and `LinearMap.BilinForm`:

1. **Standard lattice blocks, the K3 lattice, and the Mukai lattice**:
   `negativeTypeE₈RootLattice` ($E_8(-1)$), `negativeE₈PairLattice` ($E_8(-1)^{\oplus 2}$),
   `hyperbolicPlaneTwo` ($U^{\oplus 2}$), `hyperbolicPlaneThree` ($U^{\oplus 3}$),
   `hyperbolicPlaneFour` ($U^{\oplus 4}$), the rank-$22$ K3 lattice `k3Lattice`
   ($\Lambda_{\mathrm{K3}} = U^{\oplus 3} \oplus E_8(-1)^{\oplus 2}$, signature $(3, 0, 19)$,
   determinant $-1$, Hirzebruch signature $-16$), `mukaiLattice`
   ($\widetilde{\Lambda}_{\mathrm{K3}} = U \oplus \Lambda_{\mathrm{K3}}$, rank $24$, signature
   $(4, 0, 20)$, determinant $1$), `mukaiLatticeIsoHyperbolicFour`, and `k3ToMukaiInr`.
2. **Generalized Mukai vectors, Mukai pairing, twists, and spherical reflections**:
   `mukaiBilinForm B` ($\langle (r, l, s), (r', l', s') \rangle_{\mathrm{Muk}} = B(l, l') - r s'
   - r' s$), `mukaiQuadNorm B`, `mukaiEulerPairing B`, `mukaiDual`, `mukaiExpTwist B d k`,
   `mukaiExpTwistEquiv`, `IsMukaiIsotropic`, `IsSphericalMukaiVector`, and
   `sphericalMukaiReflection B v hv`.
3. **Isometric $U \oplus L$ comparison, Weyl reflections, and concrete witnesses**:
   `mukaiCarrierEquivOrthogonalSum L` ($\mathbb{Z} \times L \times \mathbb{Z} \simeq U \oplus L$),
   `mukaiCarrierEquivMukaiLattice`, intertwining with `TauCeti.IntegralLattice.rootReflection`,
   and `[Nontrivial]` positive and negative witnesses.

## Main declarations

* `AlgebraicGeometry.negativeTypeE₈RootLattice`, `negativeTypeE₈RootLattice_def`,
  `AlgebraicGeometry.negativeE₈PairLattice`, `negativeE₈PairLattice_def`,
  `AlgebraicGeometry.hyperbolicPlaneTwo`, `AlgebraicGeometry.hyperbolicPlaneThree`,
  `AlgebraicGeometry.hyperbolicPlaneFour`, `AlgebraicGeometry.k3Lattice`,
  `AlgebraicGeometry.mukaiLattice`, `AlgebraicGeometry.mukaiLatticeIsoHyperbolicFour`,
  `AlgebraicGeometry.k3ToMukaiInr`, `AlgebraicGeometry.hirzebruchSignature_k3Lattice`.
* `AlgebraicGeometry.mukaiBilinForm`, `AlgebraicGeometry.mukaiQuadNorm`,
  `AlgebraicGeometry.mukaiEulerPairing`, `AlgebraicGeometry.isSymm_mukaiBilinForm_iff`,
  `AlgebraicGeometry.nondegenerate_mukaiBilinForm_iff`, `AlgebraicGeometry.even_mukaiQuadNorm`,
  `AlgebraicGeometry.mukaiDual`, `AlgebraicGeometry.mukaiExpTwist`,
  `AlgebraicGeometry.mukaiExpTwistEquiv`, `AlgebraicGeometry.mukaiExpTwistIsometryEquiv`,
  `AlgebraicGeometry.IsMukaiIsotropic`, `AlgebraicGeometry.IsSphericalMukaiVector`,
  `AlgebraicGeometry.sphericalMukaiReflection`,
  `AlgebraicGeometry.sphericalMukaiReflectionIsometryEquiv`.
* `AlgebraicGeometry.hyperbolicMukaiCoordEquiv`,
  `AlgebraicGeometry.mukaiCarrierEquivOrthogonalSum`,
  `AlgebraicGeometry.mukaiBilinFormIsometryOrthogonalSum`,
  `AlgebraicGeometry.mukaiCarrierEquivMukaiLattice`,
  `AlgebraicGeometry.mukaiBilinFormIsometryMukaiLattice`.
-/

@[expose] public section

open Module TauCeti TauCeti.IntegralLattice

namespace TauCeti.IntegralLattice

section OrthogonalSumHelpers

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The orthogonal sum of two unimodular integral lattices is unimodular. -/
theorem isUnimodular_orthogonalSum_of_isUnimodular {L : IntegralLattice V}
    {M : IntegralLattice W} (hL : L.IsUnimodular) (hM : M.IsUnimodular) :
    (L.orthogonalSum M).IsUnimodular := by
  rw [(L.orthogonalSum M).isUnimodular_iff_discriminant_eq_one, discriminant_orthogonalSum,
    L.isUnimodular_iff_discriminant_eq_one.mp hL, M.isUnimodular_iff_discriminant_eq_one.mp hM,
    mul_one]

/-- The orthogonal sum of two negative-definite integral lattices is negative definite. -/
theorem isNegDef_orthogonalSum_of_isNegDef {L : IntegralLattice V} {M : IntegralLattice W}
    (hL : L.IsNegDef) (hM : M.IsNegDef) : (L.orthogonalSum M).IsNegDef := by
  obtain ⟨hpL, hnL⟩ := L.isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero.mp hL
  obtain ⟨hpM, hnM⟩ := M.isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero.mp hM
  rw [(L.orthogonalSum M).isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero, sigPos_orthogonalSum,
    sigNull_orthogonalSum, hpL, hpM, hnL, hnM, add_zero]
  exact ⟨rfl, rfl⟩

end OrthogonalSumHelpers

end TauCeti.IntegralLattice

namespace AlgebraicGeometry

/-! ### Internal structural helpers for integral lattice blocks -/

section LatticeHelpers

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

private lemma isIndefinite_of_sigPos_pos_of_sigNeg_pos {L : IntegralLattice V}
    (hpos : 0 < L.sigPos) (hneg : 0 < L.sigNeg) : L.IsIndefinite :=
  L.isIndefinite_iff_not_semidef.mpr
    ⟨fun hp ↦ hneg.ne' (L.isPosSemidef_iff_sigNeg_eq_zero.mp hp),
      fun hn ↦ hpos.ne' (L.isNegSemidef_iff_sigPos_eq_zero.mp hn)⟩

private lemma nontrivial_of_finrank_pos {L : IntegralLattice V}
    (h : 0 < Module.finrank ℤ L) : Nontrivial L := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  exact h.ne' (Module.finrank_zero_of_subsingleton (R := ℤ) (M := L))

private lemma finrank_typeE₈RootLattice_aux : Module.finrank ℤ typeE₈RootLattice = 8 := by
  rw [typeE₈RootLattice.finrank_carrier]; simp

private lemma signature_typeE₈RootLattice_aux : typeE₈RootLattice.signature = (8, 0, 0) := by
  simpa only [finrank_typeE₈RootLattice_aux] using isPosDef_typeE₈RootLattice.signature_eq

private lemma sigPos_hyperbolicPlane_aux : hyperbolicPlane.sigPos = 1 :=
  congrArg Prod.fst hyperbolicPlane_signature

private lemma sigNull_hyperbolicPlane_aux : hyperbolicPlane.sigNull = 0 :=
  congrArg (Prod.fst ∘ Prod.snd) hyperbolicPlane_signature

private lemma sigNeg_hyperbolicPlane_aux : hyperbolicPlane.sigNeg = 1 :=
  congrArg (Prod.snd ∘ Prod.snd) hyperbolicPlane_signature

end LatticeHelpers

/-! ### Negative $E_8$ root lattices and iterated hyperbolic planes -/

/-- The negative $E_8$ root lattice $E_8(-1) := -E_8$ on `Fin 8 → ℚ`. -/
noncomputable def negativeTypeE₈RootLattice : IntegralLattice (Fin 8 → ℚ) := -typeE₈RootLattice

/-- Definitional unfolding of `negativeTypeE₈RootLattice`. -/
theorem negativeTypeE₈RootLattice_def : negativeTypeE₈RootLattice = -typeE₈RootLattice := rfl

@[simp, grind =] theorem negativeTypeE₈RootLattice_form :
    negativeTypeE₈RootLattice.form = -typeE₈RootLattice.form := by
  rw [negativeTypeE₈RootLattice_def, neg_form]

@[simp, grind =] theorem integralForm_negativeTypeE₈RootLattice :
    negativeTypeE₈RootLattice.integralForm = -typeE₈RootLattice.integralForm :=
  integralForm_neg typeE₈RootLattice

/-- The negative $E_8$ root lattice $E_8(-1)$ is nondegenerate. -/
instance instIsNondegenerateNegativeTypeE₈RootLattice :
    negativeTypeE₈RootLattice.IsNondegenerate := instIsNondegenerateNeg typeE₈RootLattice

/-- The negative $E_8$ root lattice $E_8(-1)$ is even. -/
theorem isEven_negativeTypeE₈RootLattice : negativeTypeE₈RootLattice.IsEven :=
  (isEven_neg_iff typeE₈RootLattice).mpr isEven_typeE₈RootLattice

/-- The negative $E_8$ root lattice $E_8(-1)$ is negative definite. -/
theorem isNegDef_negativeTypeE₈RootLattice : negativeTypeE₈RootLattice.IsNegDef :=
  (isNegDef_neg_iff typeE₈RootLattice).mpr isPosDef_typeE₈RootLattice

/-- The `ℤ`-rank of $E_8(-1)$ is `8`. -/
@[simp, grind =] theorem finrank_negativeTypeE₈RootLattice :
    Module.finrank ℤ negativeTypeE₈RootLattice = 8 := finrank_typeE₈RootLattice_aux

@[simp, grind =] theorem discriminant_negativeTypeE₈RootLattice :
    negativeTypeE₈RootLattice.discriminant = 1 := by simp [negativeTypeE₈RootLattice_def]

@[simp, grind =] theorem determinant_negativeTypeE₈RootLattice :
    negativeTypeE₈RootLattice.determinant = 1 := by
  rw [negativeTypeE₈RootLattice_def, determinant_neg, finrank_typeE₈RootLattice_aux,
    determinant_typeE₈RootLattice]; norm_num

/-- The negative $E_8$ root lattice $E_8(-1)$ is unimodular. -/
theorem isUnimodular_negativeTypeE₈RootLattice : negativeTypeE₈RootLattice.IsUnimodular :=
  negativeTypeE₈RootLattice.isUnimodular_iff_discriminant_eq_one.mpr
    discriminant_negativeTypeE₈RootLattice

@[simp, grind =] theorem sigPos_negativeTypeE₈RootLattice :
    negativeTypeE₈RootLattice.sigPos = 0 := by
  rw [negativeTypeE₈RootLattice_def, IntegralLattice.sigPos_neg]
  exact congrArg (Prod.snd ∘ Prod.snd) signature_typeE₈RootLattice_aux

@[simp, grind =] theorem sigNull_negativeTypeE₈RootLattice :
    negativeTypeE₈RootLattice.sigNull = 0 := by
  rw [negativeTypeE₈RootLattice_def, IntegralLattice.sigNull_neg]
  exact congrArg (Prod.fst ∘ Prod.snd) signature_typeE₈RootLattice_aux

@[simp, grind =] theorem sigNeg_negativeTypeE₈RootLattice :
    negativeTypeE₈RootLattice.sigNeg = 8 := by
  rw [negativeTypeE₈RootLattice_def, IntegralLattice.sigNeg_neg]
  exact congrArg Prod.fst signature_typeE₈RootLattice_aux

/-- The signature of $E_8(-1)$ is `(0, 0, 8)`. -/
@[grind =] theorem signature_negativeTypeE₈RootLattice :
    negativeTypeE₈RootLattice.signature = (0, 0, 8) :=
  Prod.ext sigPos_negativeTypeE₈RootLattice
    (Prod.ext sigNull_negativeTypeE₈RootLattice sigNeg_negativeTypeE₈RootLattice)

/-- The carrier of $E_8(-1)$ is nontrivial. -/
instance instNontrivialNegativeTypeE₈RootLattice : Nontrivial negativeTypeE₈RootLattice :=
  nontrivial_of_finrank_pos (by rw [finrank_negativeTypeE₈RootLattice]; decide)

/-- The negative $E_8$ pair lattice $E_8(-1)^{\oplus 2} := E_8(-1) \oplus E_8(-1)$. -/
noncomputable def negativeE₈PairLattice : IntegralLattice ((Fin 8 → ℚ) × (Fin 8 → ℚ)) :=
  negativeTypeE₈RootLattice.orthogonalSum negativeTypeE₈RootLattice

/-- Definitional unfolding of `negativeE₈PairLattice`. -/
theorem negativeE₈PairLattice_def :
    negativeE₈PairLattice =
      negativeTypeE₈RootLattice.orthogonalSum negativeTypeE₈RootLattice := rfl

/-- The negative $E_8$ pair lattice $E_8(-1)^{\oplus 2}$ is nondegenerate. -/
instance instIsNondegenerateNegativeE₈PairLattice : negativeE₈PairLattice.IsNondegenerate :=
  instIsNondegenerateOrthogonalSum negativeTypeE₈RootLattice negativeTypeE₈RootLattice

/-- The negative $E_8$ pair lattice $E_8(-1)^{\oplus 2}$ is even. -/
theorem isEven_negativeE₈PairLattice : negativeE₈PairLattice.IsEven :=
  (isEven_orthogonalSum_iff _ _).mpr
    ⟨isEven_negativeTypeE₈RootLattice, isEven_negativeTypeE₈RootLattice⟩

/-- The negative $E_8$ pair lattice $E_8(-1)^{\oplus 2}$ is negative definite. -/
theorem isNegDef_negativeE₈PairLattice : negativeE₈PairLattice.IsNegDef :=
  isNegDef_orthogonalSum_of_isNegDef isNegDef_negativeTypeE₈RootLattice
    isNegDef_negativeTypeE₈RootLattice

@[simp, grind =] theorem finrank_negativeE₈PairLattice :
    Module.finrank ℤ negativeE₈PairLattice = 16 := by
  rw [negativeE₈PairLattice_def, finrank_orthogonalSum, finrank_negativeTypeE₈RootLattice]

@[simp, grind =] theorem discriminant_negativeE₈PairLattice :
    negativeE₈PairLattice.discriminant = 1 := by simp [negativeE₈PairLattice_def]

@[simp, grind =] theorem determinant_negativeE₈PairLattice :
    negativeE₈PairLattice.determinant = 1 := by simp [negativeE₈PairLattice_def]

/-- The negative $E_8$ pair lattice $E_8(-1)^{\oplus 2}$ is unimodular. -/
theorem isUnimodular_negativeE₈PairLattice : negativeE₈PairLattice.IsUnimodular :=
  isUnimodular_orthogonalSum_of_isUnimodular isUnimodular_negativeTypeE₈RootLattice
    isUnimodular_negativeTypeE₈RootLattice

@[simp, grind =] theorem sigPos_negativeE₈PairLattice : negativeE₈PairLattice.sigPos = 0 := by
  simp [negativeE₈PairLattice_def]

@[simp, grind =] theorem sigNull_negativeE₈PairLattice : negativeE₈PairLattice.sigNull = 0 := by
  simp [negativeE₈PairLattice_def]

@[simp, grind =] theorem sigNeg_negativeE₈PairLattice : negativeE₈PairLattice.sigNeg = 16 := by
  simp [negativeE₈PairLattice_def]

/-- The signature of $E_8(-1)^{\oplus 2}$ is `(0, 0, 16)`. -/
@[grind =] theorem signature_negativeE₈PairLattice :
    negativeE₈PairLattice.signature = (0, 0, 16) :=
  Prod.ext sigPos_negativeE₈PairLattice
    (Prod.ext sigNull_negativeE₈PairLattice sigNeg_negativeE₈PairLattice)

/-- The carrier of $E_8(-1)^{\oplus 2}$ is nontrivial. -/
instance instNontrivialNegativeE₈PairLattice : Nontrivial negativeE₈PairLattice :=
  nontrivial_of_finrank_pos (by rw [finrank_negativeE₈PairLattice]; decide)

/-- The standard integral hyperbolic plane $U$ is nondegenerate. -/
instance instIsNondegenerateHyperbolicPlane : hyperbolicPlane.IsNondegenerate :=
  ⟨hyperbolicPlane.determinant_ne_zero_iff.mp (by simp)⟩

/-- The double hyperbolic plane $U^{\oplus 2} := U \oplus U$ of rank `4` and signature
`(2, 0, 2)`. -/
noncomputable def hyperbolicPlaneTwo : IntegralLattice ((Fin 2 → ℚ) × (Fin 2 → ℚ)) :=
  hyperbolicPlane.orthogonalSum hyperbolicPlane

/-- Definitional unfolding of `hyperbolicPlaneTwo`. -/
theorem hyperbolicPlaneTwo_def :
    hyperbolicPlaneTwo = hyperbolicPlane.orthogonalSum hyperbolicPlane := rfl

/-- The double hyperbolic plane $U^{\oplus 2}$ is nondegenerate. -/
instance instIsNondegenerateHyperbolicPlaneTwo : hyperbolicPlaneTwo.IsNondegenerate :=
  instIsNondegenerateOrthogonalSum hyperbolicPlane hyperbolicPlane

/-- The double hyperbolic plane $U^{\oplus 2}$ is even. -/
theorem isEven_hyperbolicPlaneTwo : hyperbolicPlaneTwo.IsEven :=
  (isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlane, isEven_hyperbolicPlane⟩

/-- The double hyperbolic plane $U^{\oplus 2}$ is unimodular. -/
theorem isUnimodular_hyperbolicPlaneTwo : hyperbolicPlaneTwo.IsUnimodular :=
  hyperbolicPlaneTwo.isUnimodular_iff_discriminant_eq_one.mpr (by simp [hyperbolicPlaneTwo_def])

@[simp, grind =] theorem finrank_hyperbolicPlaneTwo : Module.finrank ℤ hyperbolicPlaneTwo = 4 := by
  rw [hyperbolicPlaneTwo_def, finrank_orthogonalSum, hyperbolicPlane.finrank_carrier]; simp

@[simp, grind =] theorem discriminant_hyperbolicPlaneTwo : hyperbolicPlaneTwo.discriminant = 1 := by
  simp [hyperbolicPlaneTwo_def]

@[simp, grind =] theorem determinant_hyperbolicPlaneTwo : hyperbolicPlaneTwo.determinant = 1 := by
  simp [hyperbolicPlaneTwo_def]

@[simp, grind =] theorem sigPos_hyperbolicPlaneTwo : hyperbolicPlaneTwo.sigPos = 2 := by
  simp [hyperbolicPlaneTwo_def, sigPos_hyperbolicPlane_aux]

@[simp, grind =] theorem sigNull_hyperbolicPlaneTwo : hyperbolicPlaneTwo.sigNull = 0 := by
  simp [hyperbolicPlaneTwo_def, sigNull_hyperbolicPlane_aux]

@[simp, grind =] theorem sigNeg_hyperbolicPlaneTwo : hyperbolicPlaneTwo.sigNeg = 2 := by
  simp [hyperbolicPlaneTwo_def, sigNeg_hyperbolicPlane_aux]

/-- The signature of $U^{\oplus 2}$ is `(2, 0, 2)`. -/
@[grind =] theorem signature_hyperbolicPlaneTwo : hyperbolicPlaneTwo.signature = (2, 0, 2) :=
  Prod.ext sigPos_hyperbolicPlaneTwo
    (Prod.ext sigNull_hyperbolicPlaneTwo sigNeg_hyperbolicPlaneTwo)

/-- The double hyperbolic plane $U^{\oplus 2}$ is indefinite. -/
theorem isIndefinite_hyperbolicPlaneTwo : hyperbolicPlaneTwo.IsIndefinite :=
  isIndefinite_of_sigPos_pos_of_sigNeg_pos (by simp) (by simp)

/-- The carrier of $U^{\oplus 2}$ is nontrivial. -/
instance instNontrivialHyperbolicPlaneTwo : Nontrivial hyperbolicPlaneTwo :=
  nontrivial_of_finrank_pos (by rw [finrank_hyperbolicPlaneTwo]; decide)

/-- The triple hyperbolic plane $U^{\oplus 3} := U \oplus U^{\oplus 2}$ of rank `6` and signature
`(3, 0, 3)`. -/
noncomputable def hyperbolicPlaneThree :
    IntegralLattice ((Fin 2 → ℚ) × (Fin 2 → ℚ) × (Fin 2 → ℚ)) :=
  hyperbolicPlane.orthogonalSum hyperbolicPlaneTwo

/-- Definitional unfolding of `hyperbolicPlaneThree`. -/
theorem hyperbolicPlaneThree_def :
    hyperbolicPlaneThree = hyperbolicPlane.orthogonalSum hyperbolicPlaneTwo := rfl

/-- The triple hyperbolic plane $U^{\oplus 3}$ is nondegenerate. -/
instance instIsNondegenerateHyperbolicPlaneThree : hyperbolicPlaneThree.IsNondegenerate :=
  instIsNondegenerateOrthogonalSum hyperbolicPlane hyperbolicPlaneTwo

/-- The triple hyperbolic plane $U^{\oplus 3}$ is even. -/
theorem isEven_hyperbolicPlaneThree : hyperbolicPlaneThree.IsEven :=
  (isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlane, isEven_hyperbolicPlaneTwo⟩

/-- The triple hyperbolic plane $U^{\oplus 3}$ is unimodular. -/
theorem isUnimodular_hyperbolicPlaneThree : hyperbolicPlaneThree.IsUnimodular :=
  hyperbolicPlaneThree.isUnimodular_iff_discriminant_eq_one.mpr (by simp [hyperbolicPlaneThree_def])

@[simp, grind =] theorem finrank_hyperbolicPlaneThree :
    Module.finrank ℤ hyperbolicPlaneThree = 6 := by
  rw [hyperbolicPlaneThree_def, finrank_orthogonalSum, hyperbolicPlane.finrank_carrier,
    finrank_hyperbolicPlaneTwo]
  simp

@[simp, grind =] theorem discriminant_hyperbolicPlaneThree :
    hyperbolicPlaneThree.discriminant = 1 := by simp [hyperbolicPlaneThree_def]

@[simp, grind =] theorem determinant_hyperbolicPlaneThree :
    hyperbolicPlaneThree.determinant = -1 := by simp [hyperbolicPlaneThree_def]

@[simp, grind =] theorem sigPos_hyperbolicPlaneThree : hyperbolicPlaneThree.sigPos = 3 := by
  simp [hyperbolicPlaneThree_def, sigPos_hyperbolicPlane_aux]

@[simp, grind =] theorem sigNull_hyperbolicPlaneThree : hyperbolicPlaneThree.sigNull = 0 := by
  simp [hyperbolicPlaneThree_def, sigNull_hyperbolicPlane_aux]

@[simp, grind =] theorem sigNeg_hyperbolicPlaneThree : hyperbolicPlaneThree.sigNeg = 3 := by
  simp [hyperbolicPlaneThree_def, sigNeg_hyperbolicPlane_aux]

/-- The signature of $U^{\oplus 3}$ is `(3, 0, 3)`. -/
@[grind =] theorem signature_hyperbolicPlaneThree : hyperbolicPlaneThree.signature = (3, 0, 3) :=
  Prod.ext sigPos_hyperbolicPlaneThree
    (Prod.ext sigNull_hyperbolicPlaneThree sigNeg_hyperbolicPlaneThree)

/-- The triple hyperbolic plane $U^{\oplus 3}$ is indefinite. -/
theorem isIndefinite_hyperbolicPlaneThree : hyperbolicPlaneThree.IsIndefinite :=
  isIndefinite_of_sigPos_pos_of_sigNeg_pos (by simp) (by simp)

/-- The carrier of $U^{\oplus 3}$ is nontrivial. -/
instance instNontrivialHyperbolicPlaneThree : Nontrivial hyperbolicPlaneThree :=
  nontrivial_of_finrank_pos (by rw [finrank_hyperbolicPlaneThree]; decide)

/-- The quadruple hyperbolic plane $U^{\oplus 4} := U \oplus U^{\oplus 3}$ of rank `8` and
signature `(4, 0, 4)`. -/
noncomputable def hyperbolicPlaneFour :
    IntegralLattice ((Fin 2 → ℚ) × (Fin 2 → ℚ) × (Fin 2 → ℚ) × (Fin 2 → ℚ)) :=
  hyperbolicPlane.orthogonalSum hyperbolicPlaneThree

/-- Definitional unfolding of `hyperbolicPlaneFour`. -/
theorem hyperbolicPlaneFour_def :
    hyperbolicPlaneFour = hyperbolicPlane.orthogonalSum hyperbolicPlaneThree := rfl

/-- The quadruple hyperbolic plane $U^{\oplus 4}$ is nondegenerate. -/
instance instIsNondegenerateHyperbolicPlaneFour : hyperbolicPlaneFour.IsNondegenerate :=
  instIsNondegenerateOrthogonalSum hyperbolicPlane hyperbolicPlaneThree

/-- The quadruple hyperbolic plane $U^{\oplus 4}$ is even. -/
theorem isEven_hyperbolicPlaneFour : hyperbolicPlaneFour.IsEven :=
  (isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlane, isEven_hyperbolicPlaneThree⟩

/-- The quadruple hyperbolic plane $U^{\oplus 4}$ is unimodular. -/
theorem isUnimodular_hyperbolicPlaneFour : hyperbolicPlaneFour.IsUnimodular :=
  hyperbolicPlaneFour.isUnimodular_iff_discriminant_eq_one.mpr (by simp [hyperbolicPlaneFour_def])

@[simp, grind =] theorem finrank_hyperbolicPlaneFour :
    Module.finrank ℤ hyperbolicPlaneFour = 8 := by
  rw [hyperbolicPlaneFour_def, finrank_orthogonalSum, hyperbolicPlane.finrank_carrier,
    finrank_hyperbolicPlaneThree]
  simp

@[simp, grind =] theorem discriminant_hyperbolicPlaneFour :
    hyperbolicPlaneFour.discriminant = 1 := by simp [hyperbolicPlaneFour_def]

@[simp, grind =] theorem determinant_hyperbolicPlaneFour :
    hyperbolicPlaneFour.determinant = 1 := by simp [hyperbolicPlaneFour_def]

@[simp, grind =] theorem sigPos_hyperbolicPlaneFour : hyperbolicPlaneFour.sigPos = 4 := by
  simp [hyperbolicPlaneFour_def, sigPos_hyperbolicPlane_aux]

@[simp, grind =] theorem sigNull_hyperbolicPlaneFour : hyperbolicPlaneFour.sigNull = 0 := by
  simp [hyperbolicPlaneFour_def, sigNull_hyperbolicPlane_aux]

@[simp, grind =] theorem sigNeg_hyperbolicPlaneFour : hyperbolicPlaneFour.sigNeg = 4 := by
  simp [hyperbolicPlaneFour_def, sigNeg_hyperbolicPlane_aux]

/-- The signature of $U^{\oplus 4}$ is `(4, 0, 4)`. -/
@[grind =] theorem signature_hyperbolicPlaneFour : hyperbolicPlaneFour.signature = (4, 0, 4) :=
  Prod.ext sigPos_hyperbolicPlaneFour
    (Prod.ext sigNull_hyperbolicPlaneFour sigNeg_hyperbolicPlaneFour)

/-- The quadruple hyperbolic plane $U^{\oplus 4}$ is indefinite. -/
theorem isIndefinite_hyperbolicPlaneFour : hyperbolicPlaneFour.IsIndefinite :=
  isIndefinite_of_sigPos_pos_of_sigNeg_pos (by simp) (by simp)

/-- The carrier of $U^{\oplus 4}$ is nontrivial. -/
instance instNontrivialHyperbolicPlaneFour : Nontrivial hyperbolicPlaneFour :=
  nontrivial_of_finrank_pos (by rw [finrank_hyperbolicPlaneFour]; decide)

/-! ### The K3 and Mukai integral lattices -/

/-- The **K3 integral lattice** $\Lambda_{\mathrm{K3}} := U^{\oplus 3} \oplus E_8(-1)^{\oplus 2}$
of rank `22` and signature `(3, 0, 19)`, modeling $H^2(X, \mathbb{Z})$ of any complex K3 surface. -/
noncomputable def k3Lattice := hyperbolicPlaneThree.orthogonalSum negativeE₈PairLattice

/-- Definitional unfolding of `k3Lattice`. -/
theorem k3Lattice_def : k3Lattice = hyperbolicPlaneThree.orthogonalSum negativeE₈PairLattice := rfl

/-- The K3 lattice $\Lambda_{\mathrm{K3}}$ is nondegenerate. -/
instance instIsNondegenerateK3Lattice : k3Lattice.IsNondegenerate :=
  instIsNondegenerateOrthogonalSum hyperbolicPlaneThree negativeE₈PairLattice

/-- The K3 lattice $\Lambda_{\mathrm{K3}}$ is even. -/
theorem isEven_k3Lattice : k3Lattice.IsEven :=
  (isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlaneThree, isEven_negativeE₈PairLattice⟩

/-- The K3 lattice $\Lambda_{\mathrm{K3}}$ is unimodular. -/
theorem isUnimodular_k3Lattice : k3Lattice.IsUnimodular :=
  isUnimodular_orthogonalSum_of_isUnimodular isUnimodular_hyperbolicPlaneThree
    isUnimodular_negativeE₈PairLattice

/-- The `ℤ`-rank of the K3 lattice $\Lambda_{\mathrm{K3}}$ is `22`. -/
@[simp, grind =] theorem finrank_k3Lattice : Module.finrank ℤ k3Lattice = 22 := by
  rw [k3Lattice_def, finrank_orthogonalSum, finrank_hyperbolicPlaneThree,
    finrank_negativeE₈PairLattice]

/-- The discriminant of the K3 lattice $\Lambda_{\mathrm{K3}}$ is `1`. -/
@[simp, grind =] theorem discriminant_k3Lattice : k3Lattice.discriminant = 1 := by
  simp [k3Lattice_def]

/-- The signed determinant of the K3 lattice $\Lambda_{\mathrm{K3}}$ is `-1`. -/
@[simp, grind =] theorem determinant_k3Lattice : k3Lattice.determinant = -1 := by
  simp [k3Lattice_def]

@[simp, grind =] theorem sigPos_k3Lattice : k3Lattice.sigPos = 3 := by simp [k3Lattice_def]

@[simp, grind =] theorem sigNull_k3Lattice : k3Lattice.sigNull = 0 := by simp [k3Lattice_def]

@[simp, grind =] theorem sigNeg_k3Lattice : k3Lattice.sigNeg = 19 := by simp [k3Lattice_def]

/-- The signature `(n₊, n₀, n₋)` of the K3 lattice $\Lambda_{\mathrm{K3}}$ is `(3, 0, 19)`. -/
@[grind =] theorem signature_k3Lattice : k3Lattice.signature = (3, 0, 19) :=
  Prod.ext sigPos_k3Lattice (Prod.ext sigNull_k3Lattice sigNeg_k3Lattice)

/-- The K3 lattice $\Lambda_{\mathrm{K3}}$ is indefinite. -/
theorem isIndefinite_k3Lattice : k3Lattice.IsIndefinite :=
  isIndefinite_of_sigPos_pos_of_sigNeg_pos (by simp) (by simp)

/-- The Hirzebruch signature $n_+ - n_- = 3 - 19$ of $\Lambda_{\mathrm{K3}}$ is `-16`. -/
theorem hirzebruchSignature_k3Lattice : (k3Lattice.sigPos : ℤ) - k3Lattice.sigNeg = -16 := by simp

/-- The carrier of the K3 lattice $\Lambda_{\mathrm{K3}}$ is nontrivial. -/
instance instNontrivialK3Lattice : Nontrivial k3Lattice :=
  nontrivial_of_finrank_pos (by rw [finrank_k3Lattice]; decide)

/-- The **Mukai integral lattice** $\widetilde{\Lambda}_{\mathrm{K3}} := U \oplus
\Lambda_{\mathrm{K3}}$ of rank `24` and signature `(4, 0, 20)`, modeling $H^{2*}(X, \mathbb{Z})$. -/
noncomputable def mukaiLattice := hyperbolicPlane.orthogonalSum k3Lattice

/-- Definitional unfolding of `mukaiLattice`. -/
theorem mukaiLattice_def : mukaiLattice = hyperbolicPlane.orthogonalSum k3Lattice := rfl

/-- The Mukai lattice $\widetilde{\Lambda}_{\mathrm{K3}}$ is nondegenerate. -/
instance instIsNondegenerateMukaiLattice : mukaiLattice.IsNondegenerate :=
  instIsNondegenerateOrthogonalSum hyperbolicPlane k3Lattice

/-- The Mukai lattice $\widetilde{\Lambda}_{\mathrm{K3}}$ is even. -/
theorem isEven_mukaiLattice : mukaiLattice.IsEven :=
  (isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlane, isEven_k3Lattice⟩

/-- The Mukai lattice $\widetilde{\Lambda}_{\mathrm{K3}}$ is unimodular. -/
theorem isUnimodular_mukaiLattice : mukaiLattice.IsUnimodular :=
  mukaiLattice.isUnimodular_iff_discriminant_eq_one.mpr (by simp [mukaiLattice_def])

/-- The `ℤ`-rank of the Mukai lattice $\widetilde{\Lambda}_{\mathrm{K3}}$ is `24`. -/
@[simp, grind =] theorem finrank_mukaiLattice : Module.finrank ℤ mukaiLattice = 24 := by
  rw [mukaiLattice_def, finrank_orthogonalSum, hyperbolicPlane.finrank_carrier, finrank_k3Lattice]
  simp

/-- The discriminant of the Mukai lattice $\widetilde{\Lambda}_{\mathrm{K3}}$ is `1`. -/
@[simp, grind =] theorem discriminant_mukaiLattice : mukaiLattice.discriminant = 1 := by
  simp [mukaiLattice_def]

/-- The signed determinant of the Mukai lattice $\widetilde{\Lambda}_{\mathrm{K3}}$ is `1`. -/
@[simp, grind =] theorem determinant_mukaiLattice : mukaiLattice.determinant = 1 := by
  simp [mukaiLattice_def]

@[simp, grind =] theorem sigPos_mukaiLattice : mukaiLattice.sigPos = 4 := by
  simp [mukaiLattice_def, sigPos_hyperbolicPlane_aux]

@[simp, grind =] theorem sigNull_mukaiLattice : mukaiLattice.sigNull = 0 := by
  simp [mukaiLattice_def, sigNull_hyperbolicPlane_aux]

@[simp, grind =] theorem sigNeg_mukaiLattice : mukaiLattice.sigNeg = 20 := by
  simp [mukaiLattice_def, sigNeg_hyperbolicPlane_aux]

/-- The signature `(n₊, n₀, n₋)` of $\widetilde{\Lambda}_{\mathrm{K3}}$ is `(4, 0, 20)`. -/
@[grind =] theorem signature_mukaiLattice : mukaiLattice.signature = (4, 0, 20) :=
  Prod.ext sigPos_mukaiLattice (Prod.ext sigNull_mukaiLattice sigNeg_mukaiLattice)

/-- The Mukai lattice $\widetilde{\Lambda}_{\mathrm{K3}}$ is indefinite. -/
theorem isIndefinite_mukaiLattice : mukaiLattice.IsIndefinite :=
  isIndefinite_of_sigPos_pos_of_sigNeg_pos (by simp) (by simp)

/-- The carrier of the Mukai lattice $\widetilde{\Lambda}_{\mathrm{K3}}$ is nontrivial. -/
instance instNontrivialMukaiLattice : Nontrivial mukaiLattice :=
  nontrivial_of_finrank_pos (by rw [finrank_mukaiLattice]; decide)

/-- The canonical associativity lattice isometry between $\widetilde{\Lambda}_{\mathrm{K3}} =
U \oplus (U^{\oplus 3} \oplus E_8(-1)^{\oplus 2})$ and $U^{\oplus 4} \oplus E_8(-1)^{\oplus 2}$. -/
noncomputable def mukaiLatticeIsoHyperbolicFour :
    Isometry mukaiLattice (hyperbolicPlaneFour.orthogonalSum negativeE₈PairLattice) :=
  (Isometry.orthogonalSumAssoc hyperbolicPlane hyperbolicPlaneThree negativeE₈PairLattice).symm

/-- Definitional unfolding of `mukaiLatticeIsoHyperbolicFour`. -/
theorem mukaiLatticeIsoHyperbolicFour_def :
    mukaiLatticeIsoHyperbolicFour =
      (Isometry.orthogonalSumAssoc hyperbolicPlane hyperbolicPlaneThree
        negativeE₈PairLattice).symm := rfl

@[simp, grind =] theorem mukaiLatticeIsoHyperbolicFour_apply
    (p : (Fin 2 → ℚ) × ((Fin 2 → ℚ) × (Fin 2 → ℚ) × (Fin 2 → ℚ)) × ((Fin 8 → ℚ) × (Fin 8 → ℚ))) :
    mukaiLatticeIsoHyperbolicFour p = ((p.1, p.2.1), p.2.2) :=
  Isometry.orthogonalSumAssoc_symm_apply hyperbolicPlane hyperbolicPlaneThree
    negativeE₈PairLattice p

@[simp, grind =] theorem mukaiLatticeIsoHyperbolicFour_symm_apply
    (q : ((Fin 2 → ℚ) × (Fin 2 → ℚ) × (Fin 2 → ℚ) × (Fin 2 → ℚ)) × ((Fin 8 → ℚ) × (Fin 8 → ℚ))) :
    mukaiLatticeIsoHyperbolicFour.symm q = (q.1.1, (q.1.2, q.2)) := by
  change (Isometry.orthogonalSumAssoc hyperbolicPlane hyperbolicPlaneThree
    negativeE₈PairLattice).symm.symm q = (q.1.1, (q.1.2, q.2))
  rw [Isometry.symm_symm, Isometry.orthogonalSumAssoc_apply]

/-- The canonical second-factor `ℤ`-linear orthogonal inclusion
$\iota_{\mathrm{K3}} \colon \Lambda_{\mathrm{K3}} \hookrightarrow \widetilde{\Lambda}_{\mathrm{K3}}$
sending $x \mapsto (0, x)$. -/
noncomputable def k3ToMukaiInr : k3Lattice →ₗ[ℤ] mukaiLattice :=
  orthogonalSumInr hyperbolicPlane k3Lattice

/-- Definitional unfolding of `k3ToMukaiInr`. -/
theorem k3ToMukaiInr_def : k3ToMukaiInr = orthogonalSumInr hyperbolicPlane k3Lattice := rfl

@[simp, grind =] theorem orthogonalSumFst_k3ToMukaiInr (x : k3Lattice) :
    orthogonalSumFst hyperbolicPlane k3Lattice (k3ToMukaiInr x) = 0 :=
  orthogonalSumFst_inr hyperbolicPlane k3Lattice x

@[simp, grind =] theorem orthogonalSumSnd_k3ToMukaiInr (x : k3Lattice) :
    orthogonalSumSnd hyperbolicPlane k3Lattice (k3ToMukaiInr x) = x :=
  orthogonalSumSnd_inr hyperbolicPlane k3Lattice x

/-- The inclusion $\Lambda_{\mathrm{K3}} \hookrightarrow \widetilde{\Lambda}_{\mathrm{K3}}$
preserves the integral bilinear pairing. -/
@[simp, grind =] theorem integralForm_k3ToMukaiInr (x y : k3Lattice) :
    mukaiLattice.integralForm (k3ToMukaiInr x) (k3ToMukaiInr y) =
      k3Lattice.integralForm x y := by
  change (hyperbolicPlane.orthogonalSum k3Lattice).integralForm
      (orthogonalSumInr hyperbolicPlane k3Lattice x)
      (orthogonalSumInr hyperbolicPlane k3Lattice y) = k3Lattice.integralForm x y
  simp only [integralForm_orthogonalSum, orthogonalSumFst_inr, orthogonalSumSnd_inr, map_zero,
    zero_add]

/-- The inclusion $\Lambda_{\mathrm{K3}} \hookrightarrow \widetilde{\Lambda}_{\mathrm{K3}}$
preserves the integral quadratic norm. -/
@[simp, grind =] theorem integralNorm_k3ToMukaiInr (x : k3Lattice) :
    mukaiLattice.integralNorm (k3ToMukaiInr x) = k3Lattice.integralNorm x := by
  rw [mukaiLattice.integralNorm_apply, k3Lattice.integralNorm_apply, integralForm_k3ToMukaiInr]

/-- The inclusion $\Lambda_{\mathrm{K3}} \hookrightarrow \widetilde{\Lambda}_{\mathrm{K3}}$ is
injective. -/
theorem k3ToMukaiInr_injective : Function.Injective k3ToMukaiInr := fun x y hxy ↦ by
  simpa only [orthogonalSumSnd_k3ToMukaiInr] using
    congrArg (orthogonalSumSnd hyperbolicPlane k3Lattice) hxy

/-! ### Generalized Mukai vectors, Mukai pairing, twists, and spherical reflections -/

section MukaiPairing

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The **generalized Mukai bilinear form** on `R × L × R` associated with
`B : LinearMap.BilinForm R L`, sending `v = (r, l, s)` and `w = (r', l', s')` to
$\langle v, w \rangle_{\mathrm{Muk}, B} = B(l, l') - r s' - r' s$. -/
def mukaiBilinForm (B : LinearMap.BilinForm R L) : LinearMap.BilinForm R (R × L × R) :=
  LinearMap.mk₂ R (fun v w ↦ B v.2.1 w.2.1 - v.1 * w.2.2 - w.1 * v.2.2)
    (fun v₁ v₂ w ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c v w ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun v w₁ w₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun c v w ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

@[simp, grind =] theorem mukaiBilinForm_apply (B : LinearMap.BilinForm R L) (v w : R × L × R) :
    mukaiBilinForm B v w = B v.2.1 w.2.1 - v.1 * w.2.2 - w.1 * v.2.2 := rfl

/-- The **Mukai quadratic norm** $q_{\mathrm{Muk}, B}(v) := \langle v, v \rangle_{\mathrm{Muk}, B} =
B(l, l) - 2 r s$ of a Mukai vector `v = (r, l, s) : R × L × R`. -/
def mukaiQuadNorm (B : LinearMap.BilinForm R L) (v : R × L × R) : R := mukaiBilinForm B v v

/-- Definitional unfolding of `mukaiQuadNorm`. -/
theorem mukaiQuadNorm_def (B : LinearMap.BilinForm R L) (v : R × L × R) :
    mukaiQuadNorm B v = mukaiBilinForm B v v := rfl

@[simp, grind =] theorem mukaiQuadNorm_apply (B : LinearMap.BilinForm R L) (v : R × L × R) :
    mukaiQuadNorm B v = B v.2.1 v.2.1 - 2 * (v.1 * v.2.2) := by
  rw [mukaiQuadNorm_def, mukaiBilinForm_apply]; ring

/-- Polarization law for `mukaiQuadNorm` when `B` is symmetric. -/
theorem mukaiQuadNorm_add {B : LinearMap.BilinForm R L} (hB : B.IsSymm) (v w : R × L × R) :
    mukaiQuadNorm B (v + w) =
      mukaiQuadNorm B v + mukaiQuadNorm B w + 2 * mukaiBilinForm B v w := by
  simp only [mukaiQuadNorm_apply, mukaiBilinForm_apply, Prod.fst_add, Prod.snd_add,
    hB.apply_add_self]; ring

/-- The **Mukai Euler pairing** $\chi_B(v, w) := -\langle v, w \rangle_{\mathrm{Muk}, B} =
r s' + r' s - B(l, l')$ on `R × L × R`. -/
def mukaiEulerPairing (B : LinearMap.BilinForm R L) (v w : R × L × R) : R := -mukaiBilinForm B v w

/-- Definitional unfolding of `mukaiEulerPairing`. -/
theorem mukaiEulerPairing_def (B : LinearMap.BilinForm R L) (v w : R × L × R) :
    mukaiEulerPairing B v w = -mukaiBilinForm B v w := rfl

@[simp, grind =] theorem mukaiEulerPairing_apply (B : LinearMap.BilinForm R L) (v w : R × L × R) :
    mukaiEulerPairing B v w = v.1 * w.2.2 + w.1 * v.2.2 - B v.2.1 w.2.1 := by
  rw [mukaiEulerPairing_def, mukaiBilinForm_apply]; ring

/-- The generalized Mukai bilinear form `mukaiBilinForm B` is symmetric if and only if `B` is
symmetric. -/
@[simp, grind =] theorem isSymm_mukaiBilinForm_iff (B : LinearMap.BilinForm R L) :
    (mukaiBilinForm B).IsSymm ↔ B.IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def, LinearMap.BilinForm.isSymm_def]
  refine ⟨fun h l l' ↦ by simpa using h (0, l, 0) (0, l', 0), fun h v w ↦ ?_⟩
  simp only [mukaiBilinForm_apply, h v.2.1 w.2.1]; ring

@[simp, grind =] theorem separatingLeft_mukaiBilinForm_iff (B : LinearMap.BilinForm R L) :
    (mukaiBilinForm B).SeparatingLeft ↔ B.SeparatingLeft := by
  refine ⟨fun h l hl ↦ ?_, fun h v hv ↦ ?_⟩
  · exact congrArg (Prod.fst ∘ Prod.snd) (h (0, l, 0) fun w ↦ by simp [hl w.2.1])
  · have hr : v.1 = 0 := by
      simpa only [mukaiBilinForm_apply, map_zero, mul_one, zero_mul, sub_zero, zero_sub,
        neg_eq_zero] using hv (0, 0, 1)
    have hs : v.2.2 = 0 := by
      simpa only [mukaiBilinForm_apply, map_zero, mul_zero, one_mul, sub_zero, zero_sub,
        neg_eq_zero] using hv (1, 0, 0)
    exact Prod.ext hr (Prod.ext (h v.2.1 fun l' ↦ by simpa using hv (0, l', 0)) hs)

@[simp, grind =] theorem flip_mukaiBilinForm (B : LinearMap.BilinForm R L) :
    LinearMap.flip (mukaiBilinForm B) = mukaiBilinForm (LinearMap.flip B) := by
  apply LinearMap.BilinForm.ext; intro v w; simp; ring

@[simp, grind =] theorem separatingRight_mukaiBilinForm_iff (B : LinearMap.BilinForm R L) :
    (mukaiBilinForm B).SeparatingRight ↔ B.SeparatingRight := by
  rw [← LinearMap.flip_separatingLeft, flip_mukaiBilinForm, separatingLeft_mukaiBilinForm_iff,
    LinearMap.flip_separatingLeft]

/-- The generalized Mukai bilinear form `mukaiBilinForm B` is nondegenerate if and only if `B` is
nondegenerate. -/
@[simp, grind =] theorem nondegenerate_mukaiBilinForm_iff (B : LinearMap.BilinForm R L) :
    (mukaiBilinForm B).Nondegenerate ↔ B.Nondegenerate := by
  simp only [LinearMap.BilinForm.Nondegenerate, LinearMap.Nondegenerate,
    separatingLeft_mukaiBilinForm_iff, separatingRight_mukaiBilinForm_iff]

/-- Whenever `B l l` is even for every `l : L`, the Mukai quadratic norm `mukaiQuadNorm B v` is
even for every `v : R × L × R` (in particular over `R = ℤ` on any even lattice). -/
theorem even_mukaiQuadNorm {B : LinearMap.BilinForm R L} (hB : ∀ l : L, Even (B l l))
    (v : R × L × R) : Even (mukaiQuadNorm B v) := by
  obtain ⟨m, hm⟩ := hB v.2.1
  exact ⟨m - v.1 * v.2.2, by rw [mukaiQuadNorm_apply, hm]; ring⟩

/-- The **Mukai dual involution** `(r, l, s) ↦ (r, -l, s)` on `R × L × R`. -/
def mukaiDual : (R × L × R) ≃ₗ[R] (R × L × R) where
  toFun v := (v.1, -v.2.1, v.2.2)
  invFun v := (v.1, -v.2.1, v.2.2)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp
  map_add' v w := by ext <;> simp [add_comm]
  map_smul' c v := by ext <;> simp

@[simp, grind =] theorem mukaiDual_apply (v : R × L × R) : mukaiDual v = (v.1, -v.2.1, v.2.2) := rfl

@[simp, grind =] theorem mukaiDual_symm :
    (mukaiDual : (R × L × R) ≃ₗ[R] (R × L × R)).symm = mukaiDual := rfl

/-- The Mukai dual map `(r, l, s) ↦ (r, -l, s)` is an involution. -/
theorem mukaiDual_mukaiDual (v : R × L × R) : mukaiDual (mukaiDual v) = v := by ext <;> simp

/-- The Mukai dual involution preserves `mukaiBilinForm B` for every bilinear form `B`. -/
theorem mukaiBilinForm_mukaiDual (B : LinearMap.BilinForm R L) (v w : R × L × R) :
    mukaiBilinForm B (mukaiDual v) (mukaiDual w) = mukaiBilinForm B v w := by simp

/-- The **exponential Mukai twist** $T_{d, k} \colon R \times L \times R \to R \times L \times R$
sending $(r, l, s) \mapsto (r, l + r \cdot d, s + B(d, l) + r k)$. -/
def mukaiExpTwist (B : LinearMap.BilinForm R L) (d : L) (k : R) :
    (R × L × R) →ₗ[R] (R × L × R) where
  toFun v := (v.1, v.2.1 + v.1 • d, v.2.2 + B d v.2.1 + v.1 * k)
  map_add' v w := Prod.ext rfl (Prod.ext
    (by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel)
    (by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring))
  map_smul' c v := Prod.ext rfl (Prod.ext
    (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_eq_mul, mul_smul])
    (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_eq_mul]; ring))

@[simp, grind =] theorem mukaiExpTwist_apply (B : LinearMap.BilinForm R L) (d : L) (k : R)
    (v : R × L × R) :
    mukaiExpTwist B d k v = (v.1, v.2.1 + v.1 • d, v.2.2 + B d v.2.1 + v.1 * k) := rfl

@[simp, grind =] theorem mukaiExpTwist_zero (B : LinearMap.BilinForm R L) :
    mukaiExpTwist B 0 0 = LinearMap.id := by apply LinearMap.ext; intro v; ext <;> simp

/-- **Exponential composition law for Mukai twists.** For all $d_1, d_2 \in L$ and $k_1, k_2 \in R$,
$T_{d_1, k_1} \circ T_{d_2, k_2} = T_{d_1 + d_2,\, k_1 + k_2 + B(d_1, d_2)}$. -/
theorem mukaiExpTwist_comp (B : LinearMap.BilinForm R L) (d₁ d₂ : L) (k₁ k₂ : R) :
    (mukaiExpTwist B d₁ k₁).comp (mukaiExpTwist B d₂ k₂) =
      mukaiExpTwist B (d₁ + d₂) (k₁ + k₂ + B d₁ d₂) := by
  apply LinearMap.ext; intro v
  exact Prod.ext rfl (Prod.ext
    (by simp only [LinearMap.comp_apply, mukaiExpTwist_apply, smul_add]; abel)
    (by simp only [LinearMap.comp_apply, mukaiExpTwist_apply, map_add, map_smul,
          LinearMap.add_apply, smul_eq_mul]; ring))

/-- Left-inverse identity $T_{-d, k} \circ T_{d, k} = \mathrm{id}$ when $B(d, d) = 2 k$. -/
theorem mukaiExpTwist_comp_neg_left (B : LinearMap.BilinForm R L) {d : L} {k : R}
    (hd : B d d = 2 * k) : (mukaiExpTwist B (-d) k).comp (mukaiExpTwist B d k) = .id := by
  rw [mukaiExpTwist_comp, neg_add_cancel, show k + k + B (-d) d = 0 by
    rw [LinearMap.BilinForm.neg_left, hd]; ring, mukaiExpTwist_zero]

/-- Right-inverse identity $T_{d, k} \circ T_{-d, k} = \mathrm{id}$ when $B(d, d) = 2 k$. -/
theorem mukaiExpTwist_comp_neg_right (B : LinearMap.BilinForm R L) {d : L} {k : R}
    (hd : B d d = 2 * k) : (mukaiExpTwist B d k).comp (mukaiExpTwist B (-d) k) = .id := by
  rw [mukaiExpTwist_comp, add_neg_cancel, show k + k + B d (-d) = 0 by
    rw [LinearMap.BilinForm.neg_right, hd]; ring, mukaiExpTwist_zero]

/-- When $B(d, d) = 2 k$, the exponential Mukai twist $T_{d, k}$ is an `R`-linear equivalence of
`R × L × R` with explicit inverse $T_{-d, k}$. -/
def mukaiExpTwistEquiv (B : LinearMap.BilinForm R L) (d : L) (k : R) (hd : B d d = 2 * k) :
    (R × L × R) ≃ₗ[R] (R × L × R) :=
  LinearEquiv.ofLinearMap (mukaiExpTwist B d k) (mukaiExpTwist B (-d) k)
    (mukaiExpTwist_comp_neg_right B hd) (mukaiExpTwist_comp_neg_left B hd)

/-- Definitional unfolding of `mukaiExpTwistEquiv`. -/
theorem mukaiExpTwistEquiv_def (B : LinearMap.BilinForm R L) (d : L) (k : R)
    (hd : B d d = 2 * k) :
    mukaiExpTwistEquiv B d k hd =
      LinearEquiv.ofLinearMap (mukaiExpTwist B d k) (mukaiExpTwist B (-d) k)
        (mukaiExpTwist_comp_neg_right B hd) (mukaiExpTwist_comp_neg_left B hd) := rfl

@[simp, grind =] theorem mukaiExpTwistEquiv_apply (B : LinearMap.BilinForm R L) (d : L) (k : R)
    (hd : B d d = 2 * k) (v : R × L × R) :
    mukaiExpTwistEquiv B d k hd v = mukaiExpTwist B d k v := rfl

@[simp, grind =] theorem mukaiExpTwistEquiv_symm_apply (B : LinearMap.BilinForm R L) (d : L)
    (k : R) (hd : B d d = 2 * k) (v : R × L × R) :
    (mukaiExpTwistEquiv B d k hd).symm v = mukaiExpTwist B (-d) k v := rfl

/-- **Isometry theorem for exponential Mukai twists.** When `B` is symmetric and $B(d, d) = 2 k$,
the exponential Mukai twist $T_{d, k}$ preserves `mukaiBilinForm B`. -/
theorem mukaiBilinForm_mukaiExpTwist {B : LinearMap.BilinForm R L} (hB : B.IsSymm) {d : L}
    {k : R} (hd : B d d = 2 * k) (v w : R × L × R) :
    mukaiBilinForm B (mukaiExpTwist B d k v) (mukaiExpTwist B d k w) =
      mukaiBilinForm B v w := by
  simp only [mukaiBilinForm_apply, mukaiExpTwist_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hB.eq v.2.1 d, hd]; ring

/-- When `B` is symmetric and $B(d, d) = 2 k$, `mukaiExpTwist` preserves `mukaiQuadNorm B`. -/
theorem mukaiQuadNorm_mukaiExpTwist {B : LinearMap.BilinForm R L} (hB : B.IsSymm) {d : L}
    {k : R} (hd : B d d = 2 * k) (v : R × L × R) :
    mukaiQuadNorm B (mukaiExpTwist B d k v) = mukaiQuadNorm B v :=
  mukaiBilinForm_mukaiExpTwist hB hd v v

/-- When `B` is symmetric and $B(d, d) = 2 k$, `mukaiExpTwist` bundled as an isometry equivalence
of `mukaiBilinForm B` with inverse `mukaiExpTwist B (-d) k`. -/
def mukaiExpTwistIsometryEquiv (B : LinearMap.BilinForm R L) (d : L) (k : R) (hB : B.IsSymm)
    (hd : B d d = 2 * k) : (mukaiBilinForm B).IsometryEquiv (mukaiBilinForm B) where
  toLinearEquiv := mukaiExpTwistEquiv B d k hd
  map_app' v w := mukaiBilinForm_mukaiExpTwist hB hd v w

@[simp, grind =] theorem mukaiExpTwistIsometryEquiv_apply (B : LinearMap.BilinForm R L) (d : L)
    (k : R) (hB : B.IsSymm) (hd : B d d = 2 * k) (v : R × L × R) :
    mukaiExpTwistIsometryEquiv B d k hB hd v = mukaiExpTwist B d k v := rfl

@[simp, grind =] theorem mukaiExpTwistIsometryEquiv_symm_apply (B : LinearMap.BilinForm R L)
    (d : L) (k : R) (hB : B.IsSymm) (hd : B d d = 2 * k) (v : R × L × R) :
    (mukaiExpTwistIsometryEquiv B d k hB hd).symm v = mukaiExpTwist B (-d) k v := rfl

/-- A Mukai vector `v : R × L × R` is **Mukai isotropic** with respect to `B` when `v ≠ 0` and
`mukaiQuadNorm B v = 0`. -/
def IsMukaiIsotropic (B : LinearMap.BilinForm R L) (v : R × L × R) : Prop :=
  v ≠ 0 ∧ mukaiQuadNorm B v = 0

@[simp, grind =] theorem isMukaiIsotropic_iff (B : LinearMap.BilinForm R L) (v : R × L × R) :
    IsMukaiIsotropic B v ↔ v ≠ 0 ∧ mukaiQuadNorm B v = 0 := Iff.rfl

/-- A Mukai vector `v : R × L × R` is a **spherical Mukai vector** with respect to `B` when
`mukaiQuadNorm B v = 2`. -/
def IsSphericalMukaiVector (B : LinearMap.BilinForm R L) (v : R × L × R) : Prop :=
  mukaiQuadNorm B v = 2

@[simp, grind =] theorem isSphericalMukaiVector_iff (B : LinearMap.BilinForm R L)
    (v : R × L × R) : IsSphericalMukaiVector B v ↔ mukaiQuadNorm B v = 2 := Iff.rfl

/-- The **spherical Mukai reflection** $s_v \colon R \times L \times R \xrightarrow{\sim} R \times
L \times R$ associated with a spherical Mukai vector $v$ ($q_{\mathrm{Muk}, B}(v) = 2$), sending
$w \mapsto w - \langle v, w \rangle_{\mathrm{Muk}, B}\, v$. -/
def sphericalMukaiReflection (B : LinearMap.BilinForm R L) (v : R × L × R)
    (hv : IsSphericalMukaiVector B v) : (R × L × R) ≃ₗ[R] (R × L × R) :=
  have hinv : Function.Involutive (fun w ↦ w - mukaiBilinForm B v w • v) := fun w ↦ by
    dsimp only; have hvv : mukaiBilinForm B v v = 2 := hv
    have hc : mukaiBilinForm B v (w - mukaiBilinForm B v w • v) = -mukaiBilinForm B v w := by
      rw [map_sub, map_smul, smul_eq_mul, hvv]; ring
    rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
  { toFun := fun w ↦ w - mukaiBilinForm B v w • v, invFun := fun w ↦ w - mukaiBilinForm B v w • v
    left_inv := hinv, right_inv := hinv
    map_add' := fun w₁ w₂ ↦ by rw [map_add, add_smul]; abel
    map_smul' := fun c w ↦ by
      simp only [map_smul, RingHom.id_apply, smul_sub, smul_eq_mul, mul_smul] }

/-- Pointwise action formula `s_v(w) = w - ⟨v, w⟩_{Muk, B} • v` for `sphericalMukaiReflection`. -/
@[grind =] theorem sphericalMukaiReflection_apply (B : LinearMap.BilinForm R L) (v : R × L × R)
    (hv : IsSphericalMukaiVector B v) (w : R × L × R) :
    sphericalMukaiReflection B v hv w = w - mukaiBilinForm B v w • v := rfl

@[simp, grind =] theorem sphericalMukaiReflection_symm (B : LinearMap.BilinForm R L) (v : R × L × R)
    (hv : IsSphericalMukaiVector B v) :
    (sphericalMukaiReflection B v hv).symm = sphericalMukaiReflection B v hv := rfl

/-- The spherical Mukai reflection sends its defining spherical vector `v` to `-v`. -/
@[simp, grind =] theorem sphericalMukaiReflection_self (B : LinearMap.BilinForm R L) (v : R × L × R)
    (hv : IsSphericalMukaiVector B v) :
    sphericalMukaiReflection B v hv v = -v := by
  have hvv : mukaiBilinForm B v v = 2 := hv
  rw [sphericalMukaiReflection_apply, hvv, ← one_add_one_eq_two, add_smul, one_smul]; abel

/-- The spherical Mukai reflection is an involution on `R × L × R`. -/
@[simp, grind =] theorem sphericalMukaiReflection_apply_apply (B : LinearMap.BilinForm R L)
    (v : R × L × R) (hv : IsSphericalMukaiVector B v) (w : R × L × R) :
    sphericalMukaiReflection B v hv (sphericalMukaiReflection B v hv w) = w :=
  (sphericalMukaiReflection B v hv).left_inv w

/-- **Isometry theorem for spherical Mukai reflections.** When `B` is symmetric and `v` is a
spherical Mukai vector ($q_{\mathrm{Muk}, B}(v) = 2$), `sphericalMukaiReflection B v hv` preserves
`mukaiBilinForm B`. -/
theorem mukaiBilinForm_sphericalMukaiReflection {B : LinearMap.BilinForm R L} (hB : B.IsSymm)
    (v : R × L × R) (hv : IsSphericalMukaiVector B v) (w₁ w₂ : R × L × R) :
    mukaiBilinForm B (sphericalMukaiReflection B v hv w₁) (sphericalMukaiReflection B v hv w₂) =
      mukaiBilinForm B w₁ w₂ := by
  have hSymm : (mukaiBilinForm B).IsSymm := (isSymm_mukaiBilinForm_iff B).mpr hB
  have hvv : mukaiBilinForm B v v = 2 := hv
  simp only [sphericalMukaiReflection_apply, LinearMap.BilinForm.sub_left,
    LinearMap.BilinForm.sub_right, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right, hSymm.eq w₁ v, hvv]; ring

/-- For symmetric `B` and spherical `v`, `sphericalMukaiReflection` preserves `mukaiQuadNorm B`. -/
theorem mukaiQuadNorm_sphericalMukaiReflection {B : LinearMap.BilinForm R L} (hB : B.IsSymm)
    (v : R × L × R) (hv : IsSphericalMukaiVector B v) (w : R × L × R) :
    mukaiQuadNorm B (sphericalMukaiReflection B v hv w) = mukaiQuadNorm B w :=
  mukaiBilinForm_sphericalMukaiReflection hB v hv w w

/-- For symmetric `B` and spherical `v`, `sphericalMukaiReflection B v hv` bundled as an isometry
equivalence of `mukaiBilinForm B`. -/
def sphericalMukaiReflectionIsometryEquiv (B : LinearMap.BilinForm R L) (v : R × L × R)
    (hB : B.IsSymm) (hv : IsSphericalMukaiVector B v) :
    (mukaiBilinForm B).IsometryEquiv (mukaiBilinForm B) where
  toLinearEquiv := sphericalMukaiReflection B v hv
  map_app' w₁ w₂ := mukaiBilinForm_sphericalMukaiReflection hB v hv w₁ w₂

@[simp, grind =] theorem sphericalMukaiReflectionIsometryEquiv_apply (B : LinearMap.BilinForm R L)
    (v : R × L × R) (hB : B.IsSymm) (hv : IsSphericalMukaiVector B v) (w : R × L × R) :
    sphericalMukaiReflectionIsometryEquiv B v hB hv w = sphericalMukaiReflection B v hv w := rfl

end MukaiPairing

/-! ### Isometric $U \oplus L$ comparison and Weyl root-reflection bridge -/

section OrthogonalSumBridge

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The signed hyperbolic coordinate `ℤ`-linear equivalence `(r, s) ↦ (-r) • e₀ + s • e₁` from
`ℤ × ℤ` onto `TauCeti.IntegralLattice.hyperbolicPlane`, matching the Mukai sign $-r s' - r' s$. -/
noncomputable def hyperbolicMukaiCoordEquiv : (ℤ × ℤ) ≃ₗ[ℤ] hyperbolicPlane where
  toFun p := (-p.1) • hyperbolicPlaneBasis 0 + p.2 • hyperbolicPlaneBasis 1
  invFun u := (-hyperbolicPlaneBasis.repr u 0, hyperbolicPlaneBasis.repr u 1)
  left_inv p := by ext <;> simp [Basis.repr_self]
  right_inv u := by
    have hu := hyperbolicPlaneBasis.sum_repr u
    rw [Fin.sum_univ_two] at hu
    simpa only [neg_neg] using hu
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, neg_add, add_smul]; abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add]
    rw [← mul_neg, mul_smul, mul_smul]

@[simp, grind =] theorem hyperbolicMukaiCoordEquiv_apply (p : ℤ × ℤ) :
    hyperbolicMukaiCoordEquiv p =
      (-p.1) • hyperbolicPlaneBasis 0 + p.2 • hyperbolicPlaneBasis 1 := rfl

@[simp, grind =] theorem hyperbolicMukaiCoordEquiv_symm_apply (u : hyperbolicPlane) :
    hyperbolicMukaiCoordEquiv.symm u =
      (-hyperbolicPlaneBasis.repr u 0, hyperbolicPlaneBasis.repr u 1) := rfl

/-- Pairing evaluation of `hyperbolicPlane.integralForm` under `hyperbolicMukaiCoordEquiv`. -/
theorem integralForm_hyperbolicMukaiCoordEquiv (p q : ℤ × ℤ) :
    hyperbolicPlane.integralForm (hyperbolicMukaiCoordEquiv p) (hyperbolicMukaiCoordEquiv q) =
      -(p.1 * q.2) - q.1 * p.2 := by
  have hgram (i j : Fin 2) :
      hyperbolicPlane.integralForm (hyperbolicPlaneBasis i) (hyperbolicPlaneBasis j) =
        if i.val = j.val then 0 else 1 := by
    rw [← hyperbolicPlane.gramMatrix_apply hyperbolicPlaneBasis, gramMatrix_hyperbolicPlaneBasis]
    fin_cases i <;> fin_cases j <;> simp
  rw [hyperbolicMukaiCoordEquiv_apply, hyperbolicMukaiCoordEquiv_apply]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hgram, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, zero_ne_one]
  ring

/-- The explicit `ℤ`-linear equivalence $\Phi_L \colon \mathbb{Z} \times L \times \mathbb{Z}
\xrightarrow{\sim} U \oplus L$ sending $(r, l, s)$ to $((-r) e_0 + s e_1, l)$ inside
`hyperbolicPlane.orthogonalSum L`. -/
noncomputable def mukaiCarrierEquivOrthogonalSum (L : IntegralLattice V) :
    (ℤ × L × ℤ) ≃ₗ[ℤ] hyperbolicPlane.orthogonalSum L :=
  ({ toFun := fun v : ℤ × L × ℤ ↦ ((v.1, v.2.2), v.2.1), invFun := fun p ↦ (p.1.1, p.2, p.1.2)
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : (ℤ × L × ℤ) ≃ₗ[ℤ] (ℤ × ℤ) × L).trans
    ((hyperbolicMukaiCoordEquiv.prodCongr (.refl ℤ L)).trans
      (orthogonalSumCarrierEquiv hyperbolicPlane L).symm)

@[simp, grind =] theorem orthogonalSumCarrierEquiv_mukaiCarrierEquivOrthogonalSum
    (L : IntegralLattice V) (v : ℤ × L × ℤ) :
    orthogonalSumCarrierEquiv hyperbolicPlane L (mukaiCarrierEquivOrthogonalSum L v) =
      ((-v.1) • hyperbolicPlaneBasis 0 + v.2.2 • hyperbolicPlaneBasis 1, v.2.1) := by
  simp [mukaiCarrierEquivOrthogonalSum]

/-- First-factor hyperbolic-plane projection of `mukaiCarrierEquivOrthogonalSum L v`. -/
@[grind =] theorem orthogonalSumFst_mukaiCarrierEquivOrthogonalSum (L : IntegralLattice V)
    (v : ℤ × L × ℤ) :
    orthogonalSumFst hyperbolicPlane L (mukaiCarrierEquivOrthogonalSum L v) =
      (-v.1) • hyperbolicPlaneBasis 0 + v.2.2 • hyperbolicPlaneBasis 1 := by
  rw [orthogonalSumFst_apply, orthogonalSumCarrierEquiv_mukaiCarrierEquivOrthogonalSum]

/-- Second-factor `L`-projection of `mukaiCarrierEquivOrthogonalSum L v`. -/
@[grind =] theorem orthogonalSumSnd_mukaiCarrierEquivOrthogonalSum (L : IntegralLattice V)
    (v : ℤ × L × ℤ) :
    orthogonalSumSnd hyperbolicPlane L (mukaiCarrierEquivOrthogonalSum L v) = v.2.1 := by
  rw [orthogonalSumSnd_apply, orthogonalSumCarrierEquiv_mukaiCarrierEquivOrthogonalSum]

@[simp, grind =] theorem mukaiCarrierEquivOrthogonalSum_symm_apply (L : IntegralLattice V)
    (p : hyperbolicPlane.orthogonalSum L) :
    (mukaiCarrierEquivOrthogonalSum L).symm p =
      (-hyperbolicPlaneBasis.repr (orthogonalSumFst hyperbolicPlane L p) 0,
        orthogonalSumSnd hyperbolicPlane L p,
        hyperbolicPlaneBasis.repr (orthogonalSumFst hyperbolicPlane L p) 1) := by
  simp [mukaiCarrierEquivOrthogonalSum]

@[simp, grind =] theorem mukaiCarrierEquivOrthogonalSum_zero_mid_zero (L : IntegralLattice V)
    (l : L) :
    mukaiCarrierEquivOrthogonalSum L (0, l, 0) = orthogonalSumInr hyperbolicPlane L l := by
  apply (orthogonalSumCarrierEquiv hyperbolicPlane L).injective; simp

/-- **Isometric $U \oplus L$ comparison.** For every integral lattice `L`, the equivalence
`mukaiCarrierEquivOrthogonalSum L` carries `mukaiBilinForm L.integralForm` to the integral bilinear
form of `hyperbolicPlane.orthogonalSum L`. -/
@[grind =] theorem integralForm_mukaiCarrierEquivOrthogonalSum (L : IntegralLattice V)
    (v w : ℤ × L × ℤ) :
    (hyperbolicPlane.orthogonalSum L).integralForm
        (mukaiCarrierEquivOrthogonalSum L v) (mukaiCarrierEquivOrthogonalSum L w) =
      mukaiBilinForm L.integralForm v w := by
  rw [integralForm_orthogonalSum, orthogonalSumFst_mukaiCarrierEquivOrthogonalSum,
    orthogonalSumFst_mukaiCarrierEquivOrthogonalSum,
    orthogonalSumSnd_mukaiCarrierEquivOrthogonalSum,
    orthogonalSumSnd_mukaiCarrierEquivOrthogonalSum, ← hyperbolicMukaiCoordEquiv_apply (v.1, v.2.2),
    ← hyperbolicMukaiCoordEquiv_apply (w.1, w.2.2), integralForm_hyperbolicMukaiCoordEquiv,
    mukaiBilinForm_apply]; ring

/-- `mukaiCarrierEquivOrthogonalSum L` carries `mukaiQuadNorm L.integralForm` to the integral norm
on `hyperbolicPlane.orthogonalSum L`. -/
@[grind =] theorem integralNorm_mukaiCarrierEquivOrthogonalSum (L : IntegralLattice V)
    (v : ℤ × L × ℤ) :
    (hyperbolicPlane.orthogonalSum L).integralNorm (mukaiCarrierEquivOrthogonalSum L v) =
      mukaiQuadNorm L.integralForm v := by
  rw [(hyperbolicPlane.orthogonalSum L).integralNorm_apply,
    integralForm_mukaiCarrierEquivOrthogonalSum, mukaiQuadNorm_def]

/-- Evenness of an integral lattice `L` implies evenness of `mukaiQuadNorm L.integralForm` on
`ℤ × L × ℤ`. -/
theorem even_mukaiQuadNorm_integralForm {L : IntegralLattice V} (hL : L.IsEven)
    (v : ℤ × L × ℤ) : Even (mukaiQuadNorm L.integralForm v) :=
  even_mukaiQuadNorm
    (fun l ↦ by
      rw [← L.integralNorm_apply]
      exact (L.even_integralNorm_iff l).mpr (hL.exists_norm_eq_two_mul l)) v

/-- Under `mukaiCarrierEquivOrthogonalSum L`, a spherical Mukai reflection in `v` corresponds to
the lattice root reflection `TauCeti.IntegralLattice.rootReflection` in the norm-`2` vector
`mukaiCarrierEquivOrthogonalSum L v` inside `(hyperbolicPlane.orthogonalSum L).weylGroup`. -/
theorem mukaiCarrierEquivOrthogonalSum_sphericalMukaiReflection (L : IntegralLattice V)
    (v : ℤ × L × ℤ) (hv : IsSphericalMukaiVector L.integralForm v) (w : ℤ × L × ℤ) :
    mukaiCarrierEquivOrthogonalSum L (sphericalMukaiReflection L.integralForm v hv w) =
      (rootReflection (mukaiCarrierEquivOrthogonalSum L v)
        (by rw [integralNorm_mukaiCarrierEquivOrthogonalSum]; exact hv)).carrierEquiv
        (mukaiCarrierEquivOrthogonalSum L w) := by
  rw [sphericalMukaiReflection_apply, map_sub, map_zsmul, rootReflection_carrierEquiv_apply,
    integralForm_mukaiCarrierEquivOrthogonalSum]

/-- Bundled bilinear-form isometry equivalence from `mukaiBilinForm L.integralForm` onto
`(hyperbolicPlane.orthogonalSum L).integralForm`. -/
noncomputable def mukaiBilinFormIsometryOrthogonalSum (L : IntegralLattice V) :
    (mukaiBilinForm L.integralForm).IsometryEquiv
      (hyperbolicPlane.orthogonalSum L).integralForm where
  toLinearEquiv := mukaiCarrierEquivOrthogonalSum L
  map_app' v w := integralForm_mukaiCarrierEquivOrthogonalSum L v w

@[simp, grind =] theorem mukaiBilinFormIsometryOrthogonalSum_apply (L : IntegralLattice V)
    (v : ℤ × L × ℤ) :
    mukaiBilinFormIsometryOrthogonalSum L v = mukaiCarrierEquivOrthogonalSum L v := rfl

end OrthogonalSumBridge

/-- Specialization of `mukaiCarrierEquivOrthogonalSum` to `L = k3Lattice`, identifying the K3
Mukai vector module `ℤ × k3Lattice × ℤ` with `mukaiLattice`. -/
noncomputable def mukaiCarrierEquivMukaiLattice : (ℤ × k3Lattice × ℤ) ≃ₗ[ℤ] mukaiLattice :=
  mukaiCarrierEquivOrthogonalSum k3Lattice

/-- Definitional unfolding of `mukaiCarrierEquivMukaiLattice`. -/
theorem mukaiCarrierEquivMukaiLattice_def :
    mukaiCarrierEquivMukaiLattice = mukaiCarrierEquivOrthogonalSum k3Lattice := rfl

@[simp, grind =] theorem mukaiCarrierEquivMukaiLattice_zero_mid_zero (x : k3Lattice) :
    mukaiCarrierEquivMukaiLattice (0, x, 0) = k3ToMukaiInr x :=
  mukaiCarrierEquivOrthogonalSum_zero_mid_zero k3Lattice x

/-- `mukaiCarrierEquivMukaiLattice` identifies `mukaiBilinForm k3Lattice.integralForm`
isometrically with `mukaiLattice.integralForm`. -/
@[simp, grind =] theorem integralForm_mukaiCarrierEquivMukaiLattice (v w : ℤ × k3Lattice × ℤ) :
    mukaiLattice.integralForm
        (mukaiCarrierEquivMukaiLattice v) (mukaiCarrierEquivMukaiLattice w) =
      mukaiBilinForm k3Lattice.integralForm v w :=
  integralForm_mukaiCarrierEquivOrthogonalSum k3Lattice v w

@[simp, grind =] theorem integralNorm_mukaiCarrierEquivMukaiLattice (v : ℤ × k3Lattice × ℤ) :
    mukaiLattice.integralNorm (mukaiCarrierEquivMukaiLattice v) =
      mukaiQuadNorm k3Lattice.integralForm v :=
  integralNorm_mukaiCarrierEquivOrthogonalSum k3Lattice v

/-- Bundled bilinear-form isometry equivalence between `mukaiBilinForm k3Lattice.integralForm` and
`mukaiLattice.integralForm`. -/
noncomputable def mukaiBilinFormIsometryMukaiLattice :
    (mukaiBilinForm k3Lattice.integralForm).IsometryEquiv mukaiLattice.integralForm :=
  mukaiBilinFormIsometryOrthogonalSum k3Lattice

@[simp, grind =] theorem mukaiBilinFormIsometryMukaiLattice_apply (v : ℤ × k3Lattice × ℤ) :
    mukaiBilinFormIsometryMukaiLattice v = mukaiCarrierEquivMukaiLattice v := rfl

/-! ### Concrete witnesses for K3 and Mukai lattice properties -/

section Witnesses

variable {L : Type*} [AddCommGroup L]

/-- The point Mukai vector `(0, 0, 1)` over `ℤ` is Mukai isotropic for any `B`. -/
theorem isMukaiIsotropic_pointClass (B : LinearMap.BilinForm ℤ L) :
    IsMukaiIsotropic B (0, 0, 1) := ⟨by simp, by simp⟩

/-- The point Mukai vector `(0, 0, 1)` over `ℤ` is not spherical for any `B`. -/
theorem not_isSphericalMukaiVector_pointClass (B : LinearMap.BilinForm ℤ L) :
    ¬ IsSphericalMukaiVector B (0, 0, 1) := by simp

/-- The Mukai vector `(1, 0, -1)` over `ℤ` is spherical ($q_{\mathrm{Muk}}(1, 0, -1) = 2$). -/
theorem isSphericalMukaiVector_one_zero_neg_one (B : LinearMap.BilinForm ℤ L) :
    IsSphericalMukaiVector B (1, 0, -1) := by simp

/-- The spherical Mukai vector `(1, 0, -1)` over `ℤ` is not Mukai isotropic. -/
theorem not_isMukaiIsotropic_one_zero_neg_one (B : LinearMap.BilinForm ℤ L) :
    ¬ IsMukaiIsotropic B (1, 0, -1) := by simp

/-- The Mukai vector `(1, 0, 1)` over `ℤ` has Mukai quadratic norm `-2`. -/
@[grind =] theorem mukaiQuadNorm_one_zero_one (B : LinearMap.BilinForm ℤ L) :
    mukaiQuadNorm B (1, 0, 1) = -2 := by simp

/-- The Mukai vector `(1, 0, 1)` over `ℤ` is not Mukai isotropic. -/
theorem not_isMukaiIsotropic_one_zero_one (B : LinearMap.BilinForm ℤ L) :
    ¬ IsMukaiIsotropic B (1, 0, 1) := by simp

/-- The Mukai vector `(1, 0, 1)` over `ℤ` is not spherical. -/
theorem not_isSphericalMukaiVector_one_zero_one (B : LinearMap.BilinForm ℤ L) :
    ¬ IsSphericalMukaiVector B (1, 0, 1) := by simp
end Witnesses

/-- Non-vacuity witness: `ℤ × k3Lattice × ℤ` admits a Mukai isotropic vector. -/
theorem exists_isMukaiIsotropic_k3Lattice :
    ∃ v : ℤ × k3Lattice × ℤ, IsMukaiIsotropic k3Lattice.integralForm v :=
  ⟨(0, 0, 1), isMukaiIsotropic_pointClass k3Lattice.integralForm⟩

/-- Non-tautology witness: `ℤ × k3Lattice × ℤ` admits a non-isotropic Mukai vector. -/
theorem exists_not_isMukaiIsotropic_k3Lattice :
    ∃ v : ℤ × k3Lattice × ℤ, ¬ IsMukaiIsotropic k3Lattice.integralForm v :=
  ⟨(1, 0, -1), not_isMukaiIsotropic_one_zero_neg_one k3Lattice.integralForm⟩

/-- Non-vacuity witness: `ℤ × k3Lattice × ℤ` admits a spherical Mukai vector. -/
theorem exists_isSphericalMukaiVector_k3Lattice :
    ∃ v : ℤ × k3Lattice × ℤ, IsSphericalMukaiVector k3Lattice.integralForm v :=
  ⟨(1, 0, -1), isSphericalMukaiVector_one_zero_neg_one k3Lattice.integralForm⟩

/-- Non-tautology witness: `ℤ × k3Lattice × ℤ` admits a non-spherical Mukai vector. -/
theorem exists_not_isSphericalMukaiVector_k3Lattice :
    ∃ v : ℤ × k3Lattice × ℤ, ¬ IsSphericalMukaiVector k3Lattice.integralForm v :=
  ⟨(1, 0, 1), not_isSphericalMukaiVector_one_zero_one k3Lattice.integralForm⟩

/-- Separation witness: the positive rank-one root lattice $A_1 \cong \langle 2 \rangle$
(`TauCeti.IntegralLattice.a1`) on `ℚ` has discriminant `2`, hence is even and not unimodular. -/
theorem isEven_and_not_isUnimodular_a1 : a1.IsEven ∧ ¬ a1.IsUnimodular := by
  refine ⟨isEven_a1, ?_⟩
  rw [a1.isUnimodular_iff_discriminant_eq_one, ← rankOne_two, rankOne_discriminant]; decide

/-- Separation witness: the unit rank-one lattice $\langle 1 \rangle$ (`rankOne 1`) on `ℚ` is
unimodular and not even. -/
theorem isUnimodular_and_not_isEven_rankOne_one :
    (rankOne 1).IsUnimodular ∧ ¬ (rankOne 1).IsEven := by
  refine ⟨(isUnimodular_rankOne_iff 1).mpr isUnit_one, ?_⟩
  rw [isEven_rankOne_iff]; decide

/-- Separation witness: the standard unit lattice $I_1$ (`unitLattice (Fin 1)`) is unimodular and
not even. -/
theorem isUnimodular_and_not_isEven_unitLattice_one :
    (unitLattice (Fin 1)).IsUnimodular ∧ ¬ (unitLattice (Fin 1)).IsEven :=
  ⟨isUnimodular_unitLattice (Fin 1), not_isEven_unitLattice (Fin 1)⟩

end AlgebraicGeometry
