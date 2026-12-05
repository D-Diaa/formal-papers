module

public import PaperLib.AlgebraicGeometry.K3Surface.Lattice
public import PaperLib.LinearAlgebra.IntegralLattice.Gluing.Basic
public import PaperLib.LinearAlgebra.IntegralLattice.Primitive
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.OrthogonalGroup
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Discriminant
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic

/-!
# The Cubic Fourfold Middle Cohomology Lattice, Primitive Lattice, and Root Classes

Integral-lattice foundations of smooth complex cubic fourfolds on `TauCeti.IntegralLattice` and
`PaperLib.LinearAlgebra.IntegralLattice`:
1. **Primitive lattice $\Lambda_0 = U^{\oplus 2} \oplus E_8^{\oplus 2} \oplus A_2$**:
   `positiveE₈PairLattice` and `cubicFourfoldPrimitiveLattice` (rank $22$, signature $(20, 0, 2)$,
   discriminant $3$), `cubicFourfoldPrimitiveDiscriminantQuadraticIsometry` onto
   `typeAStandardQuadraticModule 2`, and the $O(\Lambda_0) \to \{\pm 1\}$ discriminant action.
2. **Full cohomology lattice $\Lambda = H^4(X, \mathbb{Z}) = \langle 3 \rangle \perp_\gamma
   \Lambda_0$**: `cubicFourfoldCohomologyLattice` (rank $23$, signature $(21, 0, 2)$, odd
   unimodular), `cubicFourfoldHyperplaneSq` ($h^2$, norm $3$), `cubicFourfoldPrimitiveToCohomology`,
   and `cubicFourfoldPrimitiveIsoOrthogonalHyperplaneSq`.
3. **Short and long roots**: `IsCubicShortRoot` (norm $2$), `IsCubicLongRoot` (norm $6$,
   $3 \mid (v, x)$), isometry invariance, and concrete `[Nontrivial]` witnesses in $\Lambda_0$.

## Main declarations

* `PaperLib.AlgebraicGeometry.positiveE₈PairLattice`,
  `PaperLib.AlgebraicGeometry.cubicFourfoldPrimitiveLattice`,
  `PaperLib.AlgebraicGeometry.cubicFourfoldPrimitiveDiscriminantEquiv`,
  `PaperLib.AlgebraicGeometry.cubicFourfoldPrimitiveDiscriminantQuadraticIsometry`,
  `PaperLib.AlgebraicGeometry.neg_notMem_discriminantKernel_cubicFourfoldPrimitiveLattice`,
  `PaperLib.AlgebraicGeometry.mem_or_neg_mul_mem_discriminantKernel_cubicFourfoldPrimitiveLattice`,
  `PaperLib.AlgebraicGeometry.cubicFourfoldGlueEquiv`,
  `PaperLib.AlgebraicGeometry.cubicFourfoldCohomologyLattice`,
  `PaperLib.AlgebraicGeometry.cubicFourfoldHyperplaneSq`,
  `PaperLib.AlgebraicGeometry.cubicFourfoldPrimitiveToCohomology`,
  `PaperLib.AlgebraicGeometry.orthogonal_span_cubicFourfoldHyperplaneSq_eq_range`,
  `PaperLib.AlgebraicGeometry.cubicFourfoldPrimitiveIsoOrthogonalHyperplaneSq`,
  `PaperLib.AlgebraicGeometry.IsCubicShortRoot`,
  `PaperLib.AlgebraicGeometry.IsCubicLongRoot`,
  `PaperLib.AlgebraicGeometry.cubicFourfoldShortRootWitness`,
  `PaperLib.AlgebraicGeometry.cubicFourfoldLongRootWitness`,
  `PaperLib.AlgebraicGeometry.cubicFourfoldNonRootWitness`.

## References

* Brendan Hassett, "Special Cubic Fourfolds", *Compositio Mathematica*, 2000
  (DOI: 10.1023/a:1001706324425).
* Daniel Huybrechts, *The Geometry of Cubic Hypersurfaces*, Cambridge University Press, 2023
  (DOI: 10.1017/9781009280020).
* Viacheslav V. Nikulin, "Integral symmetric bilinear forms and some of their applications",
  *Mathematics of the USSR-Izvestiya*, 1980 (DOI: 10.1070/im1980v014n01abeh001060).
* Claire Voisin, "Théorème de Torelli pour les cubiques de $\mathbb{P}^5$",
  *Inventiones Mathematicae*, 1986 (DOI: 10.1007/bf01389270).
-/

public section

namespace PaperLib.AlgebraicGeometry

open Module TensorProduct TauCeti TauCeti.IntegralLattice
open _root_.AlgebraicGeometry

section LatticeHelpers
variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
private lemma isIndefinite_of_sig {L : IntegralLattice V} (hp : 0 < L.sigPos) (hn : 0 < L.sigNeg) :
    L.IsIndefinite := L.isIndefinite_iff_not_semidef.mpr
  ⟨fun h ↦ hn.ne' (L.isPosSemidef_iff_sigNeg_eq_zero.mp h),
    fun h ↦ hp.ne' (L.isNegSemidef_iff_sigPos_eq_zero.mp h)⟩

private lemma nontrivial_of_finrank_pos {L : IntegralLattice V} (h : 0 < Module.finrank ℤ L) :
    Nontrivial L := by
  by_contra hs; rw [not_nontrivial_iff_subsingleton] at hs
  exact h.ne' (Module.finrank_zero_of_subsingleton (R := ℤ) (M := L))

private lemma finrank_E₈ : Module.finrank ℤ typeE₈RootLattice = 8 := by
  rw [typeE₈RootLattice.finrank_carrier]; simp

private lemma sig_E₈ : typeE₈RootLattice.signature = (8, 0, 0) := by
  simpa only [finrank_E₈] using isPosDef_typeE₈RootLattice.signature_eq

private lemma sigPos_E₈ : typeE₈RootLattice.sigPos = 8 := congrArg Prod.fst sig_E₈

private lemma sigNull_E₈ : typeE₈RootLattice.sigNull = 0 := congrArg (Prod.fst ∘ Prod.snd) sig_E₈

private lemma sigNeg_E₈ : typeE₈RootLattice.sigNeg = 0 := congrArg (Prod.snd ∘ Prod.snd) sig_E₈

private lemma finrank_A₂ : Module.finrank ℤ (typeARootLattice 2) = 2 := by
  rw [(typeARootLattice 2).finrank_carrier]; simp

private lemma sig_A₂ : (typeARootLattice 2).signature = (2, 0, 0) := by
  simpa only [finrank_A₂] using (isPosDef_typeARootLattice 2).signature_eq

private lemma sigPos_A₂ : (typeARootLattice 2).sigPos = 2 := congrArg Prod.fst sig_A₂

private lemma sigNull_A₂ : (typeARootLattice 2).sigNull = 0 := congrArg (Prod.fst ∘ Prod.snd) sig_A₂

private lemma sigNeg_A₂ : (typeARootLattice 2).sigNeg = 0 := congrArg (Prod.snd ∘ Prod.snd) sig_A₂

private lemma isPosDef_orthogonalSum_of_isPosDef {L : IntegralLattice V} {M : IntegralLattice W}
    (hL : L.IsPosDef) (hM : M.IsPosDef) : (L.orthogonalSum M).IsPosDef := by
  obtain ⟨hnL, hmL⟩ := L.isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero.mp hL
  obtain ⟨hnM, hmM⟩ := M.isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero.mp hM
  rw [(L.orthogonalSum M).isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero, sigNull_orthogonalSum,
    sigNeg_orthogonalSum, hnL, hnM, hmL, hmM, add_zero]; exact ⟨rfl, rfl⟩
end LatticeHelpers

/-! ### Positive $E_8$ pair and the primitive cubic fourfold lattice $\Lambda_0$ -/
/-- The positive $E_8$ pair lattice $E_8^{\oplus 2} := E_8 \oplus E_8$ of rank `16` and signature
`(16, 0, 0)`. -/
noncomputable def positiveE₈PairLattice : IntegralLattice ((Fin 8 → ℚ) × (Fin 8 → ℚ)) :=
  typeE₈RootLattice.orthogonalSum typeE₈RootLattice

/-- Definitional unfolding of `positiveE₈PairLattice`. -/
theorem positiveE₈PairLattice_def :
    positiveE₈PairLattice = typeE₈RootLattice.orthogonalSum typeE₈RootLattice := (rfl)

/-- The positive $E_8$ pair lattice $E_8^{\oplus 2}$ is nondegenerate. -/
instance instIsNondegeneratePositiveE₈PairLattice : positiveE₈PairLattice.IsNondegenerate :=
  instIsNondegenerateOrthogonalSum typeE₈RootLattice typeE₈RootLattice

/-- The positive $E_8$ pair lattice $E_8^{\oplus 2}$ is even. -/
theorem isEven_positiveE₈PairLattice : positiveE₈PairLattice.IsEven :=
  (isEven_orthogonalSum_iff _ _).mpr ⟨isEven_typeE₈RootLattice, isEven_typeE₈RootLattice⟩

/-- The positive $E_8$ pair lattice $E_8^{\oplus 2}$ is positive definite. -/
theorem isPosDef_positiveE₈PairLattice : positiveE₈PairLattice.IsPosDef :=
  isPosDef_orthogonalSum_of_isPosDef isPosDef_typeE₈RootLattice isPosDef_typeE₈RootLattice

/-- The positive $E_8$ pair lattice $E_8^{\oplus 2}$ is unimodular. -/
theorem isUnimodular_positiveE₈PairLattice : positiveE₈PairLattice.IsUnimodular :=
  isUnimodular_orthogonalSum_of_isUnimodular isUnimodular_typeE₈RootLattice
    isUnimodular_typeE₈RootLattice

/-- The `ℤ`-rank of $E_8^{\oplus 2}$ is `16`. -/
@[simp, grind =] theorem finrank_positiveE₈PairLattice :
    Module.finrank ℤ positiveE₈PairLattice = 16 := by
  rw [positiveE₈PairLattice_def, finrank_orthogonalSum, finrank_E₈]

/-- The discriminant of $E_8^{\oplus 2}$ is `1`. -/
@[simp, grind =] theorem discriminant_positiveE₈PairLattice :
    positiveE₈PairLattice.discriminant = 1 := by simp [positiveE₈PairLattice_def]

/-- The signed determinant of $E_8^{\oplus 2}$ is `1`. -/
@[simp, grind =] theorem determinant_positiveE₈PairLattice :
    positiveE₈PairLattice.determinant = 1 := by simp [positiveE₈PairLattice_def]

/-- The positive inertia index of $E_8^{\oplus 2}$ is `16`. -/
@[simp, grind =] theorem sigPos_positiveE₈PairLattice : positiveE₈PairLattice.sigPos = 16 := by
  simp [positiveE₈PairLattice_def, sigPos_E₈]

/-- The nullity of $E_8^{\oplus 2}$ is `0`. -/
@[simp, grind =] theorem sigNull_positiveE₈PairLattice : positiveE₈PairLattice.sigNull = 0 := by
  simp [positiveE₈PairLattice_def, sigNull_E₈]

/-- The negative inertia index of $E_8^{\oplus 2}$ is `0`. -/
@[simp, grind =] theorem sigNeg_positiveE₈PairLattice : positiveE₈PairLattice.sigNeg = 0 := by
  simp [positiveE₈PairLattice_def, sigNeg_E₈]

/-- The signature of $E_8^{\oplus 2}$ is `(16, 0, 0)`. -/
@[grind =] theorem signature_positiveE₈PairLattice :
    positiveE₈PairLattice.signature = (16, 0, 0) := Prod.ext sigPos_positiveE₈PairLattice
  (Prod.ext sigNull_positiveE₈PairLattice sigNeg_positiveE₈PairLattice)

/-- The carrier of $E_8^{\oplus 2}$ is nontrivial. -/
instance instNontrivialPositiveE₈PairLattice : Nontrivial positiveE₈PairLattice :=
  nontrivial_of_finrank_pos (by rw [finrank_positiveE₈PairLattice]; decide)

/-- Ambient rational space of $U^{\oplus 2} \oplus E_8^{\oplus 2}$. -/
abbrev CubicFourfoldUnimodularSpace := ((Fin 2 → ℚ) × (Fin 2 → ℚ)) × ((Fin 8 → ℚ) × (Fin 8 → ℚ))

/-- Ambient rational space of $\Lambda_0$. -/
abbrev CubicFourfoldPrimitiveSpace := CubicFourfoldUnimodularSpace × (Fin 2 → ℚ)

/-- Ambient rational space of $\Lambda = H^4(X, \mathbb{Z})$. -/
abbrev CubicFourfoldCohomologySpace := ℚ × CubicFourfoldPrimitiveSpace

/-- The even unimodular core $U^{\oplus 2} \oplus E_8^{\oplus 2}$ of rank `20`. -/
noncomputable def cubicFourfoldUnimodularLattice : IntegralLattice CubicFourfoldUnimodularSpace :=
  hyperbolicPlaneTwo.orthogonalSum positiveE₈PairLattice

/-- Definitional unfolding of `cubicFourfoldUnimodularLattice`. -/
theorem cubicFourfoldUnimodularLattice_def :
    cubicFourfoldUnimodularLattice =
      hyperbolicPlaneTwo.orthogonalSum positiveE₈PairLattice := (rfl)

/-- The unimodular block $U^{\oplus 2} \oplus E_8^{\oplus 2}$ is nondegenerate. -/
instance instIsNondegenerateCubicFourfoldUnimodularLattice :
    cubicFourfoldUnimodularLattice.IsNondegenerate :=
  instIsNondegenerateOrthogonalSum hyperbolicPlaneTwo positiveE₈PairLattice

/-- The unimodular block $U^{\oplus 2} \oplus E_8^{\oplus 2}$ is even. -/
theorem isEven_cubicFourfoldUnimodularLattice : cubicFourfoldUnimodularLattice.IsEven :=
  (isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlaneTwo, isEven_positiveE₈PairLattice⟩

/-- The block $U^{\oplus 2} \oplus E_8^{\oplus 2}$ is unimodular. -/
theorem isUnimodular_cubicFourfoldUnimodularLattice :
    cubicFourfoldUnimodularLattice.IsUnimodular := isUnimodular_orthogonalSum_of_isUnimodular
  isUnimodular_hyperbolicPlaneTwo isUnimodular_positiveE₈PairLattice

/-- The discriminant group of $U^{\oplus 2} \oplus E_8^{\oplus 2}$ is trivial. -/
instance instSubsingletonDiscriminantGroupCubicFourfoldUnimodularLattice :
    Subsingleton cubicFourfoldUnimodularLattice.DiscriminantGroup :=
  cubicFourfoldUnimodularLattice.isUnimodular_iff_subsingleton_discriminantGroup.mp
    isUnimodular_cubicFourfoldUnimodularLattice

/-- The **primitive cubic fourfold lattice** $\Lambda_0 := (U^{\oplus 2} \oplus E_8^{\oplus 2})
\oplus A_2$ of rank `22`, signature `(20, 0, 2)`, and discriminant `3`. -/
@[expose] noncomputable def cubicFourfoldPrimitiveLattice :
    IntegralLattice CubicFourfoldPrimitiveSpace :=
  cubicFourfoldUnimodularLattice.orthogonalSum (typeARootLattice 2)

/-- Definitional unfolding of `cubicFourfoldPrimitiveLattice`. -/
theorem cubicFourfoldPrimitiveLattice_def : cubicFourfoldPrimitiveLattice =
    cubicFourfoldUnimodularLattice.orthogonalSum (typeARootLattice 2) := (rfl)

/-- The primitive cubic fourfold lattice $\Lambda_0$ is nondegenerate. -/
noncomputable instance instIsNondegenerateCubicFourfoldPrimitiveLattice :
    cubicFourfoldPrimitiveLattice.IsNondegenerate :=
  instIsNondegenerateOrthogonalSum cubicFourfoldUnimodularLattice (typeARootLattice 2)

/-- The primitive cubic fourfold lattice $\Lambda_0$ is even. -/
theorem isEven_cubicFourfoldPrimitiveLattice : cubicFourfoldPrimitiveLattice.IsEven :=
  (isEven_orthogonalSum_iff _ _).mpr
    ⟨isEven_cubicFourfoldUnimodularLattice, isEven_typeARootLattice 2⟩

/-- The `ℤ`-rank of $\Lambda_0$ is `22`. -/
@[simp, grind =] theorem finrank_cubicFourfoldPrimitiveLattice :
    Module.finrank ℤ cubicFourfoldPrimitiveLattice = 22 := by
  rw [cubicFourfoldPrimitiveLattice_def, cubicFourfoldUnimodularLattice_def, finrank_orthogonalSum,
    finrank_orthogonalSum, finrank_hyperbolicPlaneTwo, finrank_positiveE₈PairLattice, finrank_A₂]

/-- The positive inertia index of $\Lambda_0$ is `20`. -/
@[simp, grind =] theorem sigPos_cubicFourfoldPrimitiveLattice :
    cubicFourfoldPrimitiveLattice.sigPos = 20 := by
  simp [cubicFourfoldPrimitiveLattice_def, cubicFourfoldUnimodularLattice_def, sigPos_A₂]

/-- The nullity of $\Lambda_0$ is `0`. -/
@[simp, grind =] theorem sigNull_cubicFourfoldPrimitiveLattice :
    cubicFourfoldPrimitiveLattice.sigNull = 0 := by
  simp [cubicFourfoldPrimitiveLattice_def, cubicFourfoldUnimodularLattice_def, sigNull_A₂]

/-- The negative inertia index of $\Lambda_0$ is `2`. -/
@[simp, grind =] theorem sigNeg_cubicFourfoldPrimitiveLattice :
    cubicFourfoldPrimitiveLattice.sigNeg = 2 := by
  simp [cubicFourfoldPrimitiveLattice_def, cubicFourfoldUnimodularLattice_def, sigNeg_A₂]

/-- The signature `(n₊, n₀, n₋)` of $\Lambda_0$ is `(20, 0, 2)`. -/
@[simp, grind =] theorem signature_cubicFourfoldPrimitiveLattice :
    cubicFourfoldPrimitiveLattice.signature = (20, 0, 2) := Prod.ext
  sigPos_cubicFourfoldPrimitiveLattice
  (Prod.ext sigNull_cubicFourfoldPrimitiveLattice sigNeg_cubicFourfoldPrimitiveLattice)

/-- The primitive cubic fourfold lattice $\Lambda_0$ is indefinite. -/
theorem isIndefinite_cubicFourfoldPrimitiveLattice :
    cubicFourfoldPrimitiveLattice.IsIndefinite := isIndefinite_of_sig (by simp) (by simp)

/-- The signed determinant of $\Lambda_0$ is `3`. -/
@[simp, grind =] theorem determinant_cubicFourfoldPrimitiveLattice :
    cubicFourfoldPrimitiveLattice.determinant = 3 := by
  simp [cubicFourfoldPrimitiveLattice_def, cubicFourfoldUnimodularLattice_def]

/-- The discriminant of $\Lambda_0$ is `3`. -/
@[simp, grind =] theorem discriminant_cubicFourfoldPrimitiveLattice :
    cubicFourfoldPrimitiveLattice.discriminant = 3 := by
  simp [cubicFourfoldPrimitiveLattice_def, cubicFourfoldUnimodularLattice_def]

/-- The carrier of $\Lambda_0$ is nontrivial. -/
instance instNontrivialCubicFourfoldPrimitiveLattice : Nontrivial cubicFourfoldPrimitiveLattice :=
  nontrivial_of_finrank_pos (by rw [finrank_cubicFourfoldPrimitiveLattice]; decide)

/-! ### Discriminant group and quadratic form of $\Lambda_0$ -/
/-- Canonical additive equivalence `ZMod 3 ≃+ cubicFourfoldPrimitiveLattice.DiscriminantGroup`
sending `1` to the discriminant class `(0, ω₁)` supported on the $A_2$ summand. -/
noncomputable def cubicFourfoldPrimitiveDiscriminantEquiv :
    ZMod 3 ≃+ cubicFourfoldPrimitiveLattice.DiscriminantGroup where
  toFun a := (cubicFourfoldUnimodularLattice.discriminantGroupOrthogonalSumEquiv
    (typeARootLattice 2)).symm (0, typeADiscriminantGroupEquiv 2 a)
  invFun x := (typeADiscriminantGroupEquiv 2).symm
    (cubicFourfoldUnimodularLattice.discriminantGroupOrthogonalSumEquiv (typeARootLattice 2) x).2
  left_inv a := by simp
  right_inv x := by
    let e := cubicFourfoldUnimodularLattice.discriminantGroupOrthogonalSumEquiv (typeARootLattice 2)
    apply e.injective; rw [e.apply_symm_apply]
    exact Prod.ext (Subsingleton.elim _ _) ((typeADiscriminantGroupEquiv 2).apply_symm_apply _)
  map_add' a b := by
    have hp : ((0 : cubicFourfoldUnimodularLattice.DiscriminantGroup),
        typeADiscriminantGroupEquiv 2 (a + b)) =
        (0, typeADiscriminantGroupEquiv 2 a) + (0, typeADiscriminantGroupEquiv 2 b) := by
      ext <;> simp
    rw [hp, map_add]; rfl

/-- Forward evaluation of `cubicFourfoldPrimitiveDiscriminantEquiv`. -/
@[grind =] theorem cubicFourfoldPrimitiveDiscriminantEquiv_apply (a : ZMod 3) :
    cubicFourfoldPrimitiveDiscriminantEquiv a =
      (cubicFourfoldUnimodularLattice.discriminantGroupOrthogonalSumEquiv
        (typeARootLattice 2)).symm (0, typeADiscriminantGroupEquiv 2 a) := (rfl)

/-- Inverse evaluation of `cubicFourfoldPrimitiveDiscriminantEquiv`. -/
@[grind =] theorem cubicFourfoldPrimitiveDiscriminantEquiv_symm_apply
    (x : cubicFourfoldPrimitiveLattice.DiscriminantGroup) :
    cubicFourfoldPrimitiveDiscriminantEquiv.symm x = (typeADiscriminantGroupEquiv 2).symm
      (cubicFourfoldUnimodularLattice.discriminantGroupOrthogonalSumEquiv
        (typeARootLattice 2) x).2 := (rfl)

/-- The discriminant group of $\Lambda_0$ has cardinality `3`. -/
@[simp, grind =] theorem natCard_discriminantGroup_cubicFourfoldPrimitiveLattice :
    Nat.card cubicFourfoldPrimitiveLattice.DiscriminantGroup = 3 := by
  rw [natCard_discriminantGroup, discriminant_cubicFourfoldPrimitiveLattice]

/-- Evaluation of `discriminantQuadraticMap` of $\Lambda_0$ on
`cubicFourfoldPrimitiveDiscriminantEquiv a`. -/
@[simp] theorem discriminantQuadraticMap_cubicFourfoldPrimitiveDiscriminantEquiv (a : ZMod 3) :
    cubicFourfoldPrimitiveLattice.discriminantQuadraticMap isEven_cubicFourfoldPrimitiveLattice
        (cubicFourfoldPrimitiveDiscriminantEquiv a) =
      (typeAStandardQuadraticModule 2).quadratic a := by
  let z : (cubicFourfoldUnimodularLattice.orthogonalSum (typeARootLattice 2)).DiscriminantGroup :=
    cubicFourfoldPrimitiveDiscriminantEquiv a
  let e := cubicFourfoldUnimodularLattice.discriminantQuadraticIsometryOrthogonalSum
    (typeARootLattice 2) isEven_cubicFourfoldUnimodularLattice (isEven_typeARootLattice 2)
  have hprod := e.map_app z
  rw [(cubicFourfoldUnimodularLattice.discriminantQuadraticIsometryOrthogonalSum_apply
    (typeARootLattice 2) isEven_cubicFourfoldUnimodularLattice (isEven_typeARootLattice 2)
    z).trans (LinearEquiv.apply_symm_apply _ _)] at hprod
  change cubicFourfoldUnimodularLattice.discriminantQuadraticMap
    isEven_cubicFourfoldUnimodularLattice 0 + (typeARootLattice 2).discriminantQuadraticMap
      (isEven_typeARootLattice 2) (typeADiscriminantGroupEquiv 2 a) = _ at hprod
  rw [map_zero, zero_add] at hprod
  exact hprod.symm.trans (by simpa [typeADiscriminantQuadraticIsometry_apply] using
    (typeADiscriminantQuadraticIsometry 2).map_app a)

/-- Evaluation of `discriminantPairing` of $\Lambda_0$ on
`cubicFourfoldPrimitiveDiscriminantEquiv`. -/
@[simp] theorem discriminantPairing_cubicFourfoldPrimitiveDiscriminantEquiv (a b : ZMod 3) :
    cubicFourfoldPrimitiveLattice.discriminantPairing (cubicFourfoldPrimitiveDiscriminantEquiv a)
        (cubicFourfoldPrimitiveDiscriminantEquiv b) =
      (typeAStandardQuadraticModule 2).toFiniteBilinearModule.pairing a b := by
  rw [← (typeAStandardQuadraticModule 2).polar_eq_pairing a b,
    ← cubicFourfoldPrimitiveLattice.polar_discriminantQuadraticMap
      isEven_cubicFourfoldPrimitiveLattice]
  simp only [QuadraticMap.polar, ← map_add cubicFourfoldPrimitiveDiscriminantEquiv,
    discriminantQuadraticMap_cubicFourfoldPrimitiveDiscriminantEquiv]; rfl

/-- Canonical isometry identifying the discriminant quadratic module of $\Lambda_0$ with
`typeAStandardQuadraticModule 2` on `ZMod 3` (`q(1) = 1/3 mod ℤ`, `b(1, 1) = 2/3 mod ℤ`). -/
noncomputable def cubicFourfoldPrimitiveDiscriminantQuadraticIsometry :
    FiniteQuadraticModule.Isometry
      (cubicFourfoldPrimitiveLattice.discriminantQuadraticModule
        isEven_cubicFourfoldPrimitiveLattice) (typeAStandardQuadraticModule 2) where
  toLinearEquiv := cubicFourfoldPrimitiveDiscriminantEquiv.symm.toIntLinearEquiv
  map_app' x := by
    change cubicFourfoldPrimitiveLattice.DiscriminantGroup at x
    change (typeAStandardQuadraticModule 2).quadratic
      (cubicFourfoldPrimitiveDiscriminantEquiv.symm x) =
      cubicFourfoldPrimitiveLattice.discriminantQuadraticMap isEven_cubicFourfoldPrimitiveLattice x
    rw [← discriminantQuadraticMap_cubicFourfoldPrimitiveDiscriminantEquiv,
      cubicFourfoldPrimitiveDiscriminantEquiv.apply_symm_apply x]

/-- Forward evaluation of `cubicFourfoldPrimitiveDiscriminantQuadraticIsometry`. -/
@[simp, grind =] theorem cubicFourfoldPrimitiveDiscriminantQuadraticIsometry_apply
    (x : cubicFourfoldPrimitiveLattice.DiscriminantGroup) :
    cubicFourfoldPrimitiveDiscriminantQuadraticIsometry x =
      cubicFourfoldPrimitiveDiscriminantEquiv.symm x := (rfl)

/-- Inverse evaluation of `cubicFourfoldPrimitiveDiscriminantQuadraticIsometry`. -/
@[simp, grind =] theorem cubicFourfoldPrimitiveDiscriminantQuadraticIsometry_symm_apply
    (a : ZMod 3) : cubicFourfoldPrimitiveDiscriminantQuadraticIsometry.symm a =
      cubicFourfoldPrimitiveDiscriminantEquiv a := (rfl)

/-- Negation `-1 ∈ O(Λ₀)` does not lie in `Õ(Λ₀)` because `A_{Λ₀} ≃ ℤ/3ℤ` is not `2`-elementary. -/
theorem neg_notMem_discriminantKernel_cubicFourfoldPrimitiveLattice :
    Isometry.neg cubicFourfoldPrimitiveLattice ∉
      Isometry.discriminantKernel cubicFourfoldPrimitiveLattice := by
  rw [Isometry.neg_mem_discriminantKernel_iff]; intro h
  have h1 := h (cubicFourfoldPrimitiveDiscriminantEquiv 1)
  rw [← map_zsmul cubicFourfoldPrimitiveDiscriminantEquiv] at h1
  exact absurd (cubicFourfoldPrimitiveDiscriminantEquiv.injective (h1.trans
    (map_zero cubicFourfoldPrimitiveDiscriminantEquiv).symm)) (by decide)

/-- Every self-isometry `g ∈ O(Λ₀)` acts on `A_{Λ₀} ≃ ℤ/3ℤ` as either `1` or `-1`. -/
theorem discriminantGroupEquiv_cubicFourfoldPrimitiveLattice_eq_id_or_neg
    (g : Isometry cubicFourfoldPrimitiveLattice cubicFourfoldPrimitiveLattice) :
    g.discriminantGroupEquiv = LinearEquiv.refl ℤ _ ∨
      g.discriminantGroupEquiv = LinearEquiv.neg ℤ := by
  let e := cubicFourfoldPrimitiveDiscriminantEquiv
  let c : ZMod 3 := e.symm (g.discriminantGroupEquiv (e 1))
  have hce : e c = g.discriminantGroupEquiv (e 1) := e.apply_symm_apply _
  have hc0 : c ≠ 0 := fun h0 ↦ by
    have hge : g.discriminantGroupEquiv (e 1) = 0 := by rw [← hce, h0, map_zero]
    exact absurd (e.injective ((g.discriminantGroupEquiv.injective
      (hge.trans (map_zero _).symm)).trans (map_zero e).symm)) (by decide)
  have hlt : c.val < 3 := c.isLt
  have hc_cases : c = 1 ∨ c = -1 := by
    interval_cases hval : c.val
    · exact False.elim (hc0 ((ZMod.val_eq_zero c).mp hval))
    · exact Or.inl (by rw [← ZMod.natCast_zmod_val c, hval, Nat.cast_one])
    · exact Or.inr (by rw [← ZMod.natCast_zmod_val c, hval]; decide)
  rcases hc_cases with hc1 | hcn1
  · refine Or.inl (LinearEquiv.ext fun x ↦ ?_)
    obtain ⟨a, rfl⟩ := e.surjective x; obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    rw [← zsmul_one, map_zsmul e, map_zsmul, ← hce, hc1, LinearEquiv.refl_apply]
  · refine Or.inr (LinearEquiv.ext fun x ↦ ?_)
    obtain ⟨a, rfl⟩ := e.surjective x; obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    rw [← zsmul_one, map_zsmul e, map_zsmul, ← hce, hcn1, map_neg, smul_neg, LinearEquiv.neg_apply]

/-- For every self-isometry `g ∈ O(Λ₀)`, either `g ∈ Õ(Λ₀)` or `(-1) * g ∈ Õ(Λ₀)`. -/
theorem mem_or_neg_mul_mem_discriminantKernel_cubicFourfoldPrimitiveLattice
    (g : Isometry cubicFourfoldPrimitiveLattice cubicFourfoldPrimitiveLattice) :
    g ∈ Isometry.discriminantKernel cubicFourfoldPrimitiveLattice ∨
      Isometry.neg cubicFourfoldPrimitiveLattice * g ∈
        Isometry.discriminantKernel cubicFourfoldPrimitiveLattice := by
  rcases discriminantGroupEquiv_cubicFourfoldPrimitiveLattice_eq_id_or_neg g with hid | hneg
  · exact Or.inl (by rw [← Isometry.ker_discriminantGroupHom, MonoidHom.mem_ker,
      Isometry.discriminantGroupHom_apply]; exact hid)
  · refine Or.inr (by rw [← Isometry.ker_discriminantGroupHom, MonoidHom.mem_ker, map_mul,
      Isometry.discriminantGroupHom_apply, Isometry.discriminantGroupHom_apply,
      Isometry.discriminantGroupEquiv_neg, hneg, LinearEquiv.mul_eq_trans]; ext x; simp)

/-! ### Full cubic fourfold middle cohomology lattice $\Lambda = H^4(X, \mathbb{Z})$ -/
/-- Canonical additive equivalence `(⊤ : AddSubgroup (rankOne 3).DiscriminantGroup) ≃+
(⊤ : AddSubgroup cubicFourfoldPrimitiveLattice.DiscriminantGroup)` sending `rankOneClass 3`
(`1/3 mod ℤ`) to `cubicFourfoldPrimitiveDiscriminantEquiv 1` (`(0, ω₁)`). -/
noncomputable def cubicFourfoldGlueEquiv : (⊤ : AddSubgroup (rankOne 3).DiscriminantGroup) ≃+
      (⊤ : AddSubgroup cubicFourfoldPrimitiveLattice.DiscriminantGroup) :=
  AddSubgroup.topEquiv.trans ((rankOneDiscriminantEquiv 3).trans
    (cubicFourfoldPrimitiveDiscriminantEquiv.trans AddSubgroup.topEquiv.symm))

/-- Definitional unfolding of `cubicFourfoldGlueEquiv`. -/
theorem cubicFourfoldGlueEquiv_def :
    cubicFourfoldGlueEquiv = AddSubgroup.topEquiv.trans ((rankOneDiscriminantEquiv 3).trans
      (cubicFourfoldPrimitiveDiscriminantEquiv.trans AddSubgroup.topEquiv.symm)) := (rfl)

/-- Forward subtype evaluation of `cubicFourfoldGlueEquiv`. -/
@[simp, grind =] theorem coe_cubicFourfoldGlueEquiv_apply
    (x : (⊤ : AddSubgroup (rankOne 3).DiscriminantGroup)) :
    (cubicFourfoldGlueEquiv x : cubicFourfoldPrimitiveLattice.DiscriminantGroup) =
      cubicFourfoldPrimitiveDiscriminantEquiv (rankOneDiscriminantEquiv 3 x.1) := (rfl)

/-- Inverse subtype evaluation of `cubicFourfoldGlueEquiv`. -/
@[simp, grind =] theorem coe_cubicFourfoldGlueEquiv_symm_apply
    (y : (⊤ : AddSubgroup cubicFourfoldPrimitiveLattice.DiscriminantGroup)) :
    (cubicFourfoldGlueEquiv.symm y : (rankOne 3).DiscriminantGroup) =
      (rankOneDiscriminantEquiv 3).symm (cubicFourfoldPrimitiveDiscriminantEquiv.symm y.1) := (rfl)

/-- **Bilinear anti-isometry of the cubic fourfold glue map**: on `rankOne 3`, `1/3 + ℤ` has
self-pairing `1/3 mod ℤ`, whereas `(0, ω₁)` on `Λ₀` has self-pairing `2/3 = -1/3 mod ℤ`. -/
theorem isBilinearAntiIsometry_cubicFourfoldGlueEquiv :
    IsBilinearAntiIsometry (rankOne 3) cubicFourfoldPrimitiveLattice cubicFourfoldGlueEquiv := by
  rw [isBilinearAntiIsometry_iff]; rintro ⟨ux, -⟩ ⟨uy, -⟩
  induction ux using Submodule.Quotient.induction_on with | _ dx =>
  induction uy using Submodule.Quotient.induction_on with | _ dy =>
  obtain ⟨k, rfl⟩ := exists_zsmul_rankOneDualGen 3 dx
  obtain ⟨l, rfl⟩ := exists_zsmul_rankOneDualGen 3 dy
  let qk : (rankOne 3).DiscriminantGroup := Submodule.Quotient.mk (k • rankOneDualGen 3)
  let ql : (rankOne 3).DiscriminantGroup := Submodule.Quotient.mk (l • rankOneDualGen 3)
  change cubicFourfoldPrimitiveLattice.discriminantPairing
    (cubicFourfoldPrimitiveDiscriminantEquiv (rankOneDiscriminantEquiv 3 qk))
    (cubicFourfoldPrimitiveDiscriminantEquiv (rankOneDiscriminantEquiv 3 ql)) =
    -(rankOne 3).discriminantPairing qk ql
  have hqk : qk = k • rankOneClass 3 := (zsmul_rankOneClass 3 k).symm
  have hql : ql = l • rankOneClass 3 := (zsmul_rankOneClass 3 l).symm
  rw [hqk, hql, rankOneDiscriminantEquiv_zsmul_rankOneClass,
    rankOneDiscriminantEquiv_zsmul_rankOneClass,
    discriminantPairing_cubicFourfoldPrimitiveDiscriminantEquiv,
    typeAStandardQuadraticModule_pairing_intCast, discriminantPairing_zsmul_rankOneClass]
  push_cast
  rw [← AddCircle.coe_neg, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨k * l, by ring⟩

/-- The **full middle cohomology lattice of a smooth cubic fourfold**
$\Lambda = H^4(X, \mathbb{Z}) := \langle 3 \rangle \perp_\gamma \Lambda_0$, constructed by Nikulin
partial gluing of `rankOne 3` and `cubicFourfoldPrimitiveLattice` along `cubicFourfoldGlueEquiv`. -/
@[expose] noncomputable def cubicFourfoldCohomologyLattice :
    IntegralLattice CubicFourfoldCohomologySpace :=
  partialGlue (rankOne 3) cubicFourfoldPrimitiveLattice cubicFourfoldGlueEquiv
    isBilinearAntiIsometry_cubicFourfoldGlueEquiv

/-- Definitional unfolding of `cubicFourfoldCohomologyLattice`. -/
theorem cubicFourfoldCohomologyLattice_def :
    cubicFourfoldCohomologyLattice = partialGlue (rankOne 3) cubicFourfoldPrimitiveLattice
      cubicFourfoldGlueEquiv isBilinearAntiIsometry_cubicFourfoldGlueEquiv := (rfl)

/-- The full cubic fourfold cohomology lattice $\Lambda$ is nondegenerate. -/
noncomputable instance instIsNondegenerateCubicFourfoldCohomologyLattice :
    cubicFourfoldCohomologyLattice.IsNondegenerate :=
  instIsNondegeneratePartialGlue (rankOne 3) cubicFourfoldPrimitiveLattice cubicFourfoldGlueEquiv
    isBilinearAntiIsometry_cubicFourfoldGlueEquiv

private lemma sigPos_r3 : (rankOne 3).sigPos = 1 :=
  congrArg Prod.fst (rankOne_signature_of_pos (by decide : (0 : ℤ) < 3))

private lemma sigNull_r3 : (rankOne 3).sigNull = 0 :=
  congrArg (Prod.fst ∘ Prod.snd) (rankOne_signature_of_pos (by decide : (0 : ℤ) < 3))

private lemma sigNeg_r3 : (rankOne 3).sigNeg = 0 :=
  congrArg (Prod.snd ∘ Prod.snd) (rankOne_signature_of_pos (by decide : (0 : ℤ) < 3))

/-- The signature `(n₊, n₀, n₋)` of the full cubic fourfold lattice $\Lambda$ is `(21, 0, 2)`. -/
@[simp, grind =] theorem signature_cubicFourfoldCohomologyLattice :
    cubicFourfoldCohomologyLattice.signature = (21, 0, 2) := by
  rw [cubicFourfoldCohomologyLattice_def, signature_partialGlue, sigPos_r3, sigNull_r3, sigNeg_r3,
    sigPos_cubicFourfoldPrimitiveLattice, sigNull_cubicFourfoldPrimitiveLattice,
    sigNeg_cubicFourfoldPrimitiveLattice]

/-- The positive inertia index of $\Lambda$ is `21`. -/
@[simp, grind =] theorem sigPos_cubicFourfoldCohomologyLattice :
    cubicFourfoldCohomologyLattice.sigPos = 21 :=
  congrArg Prod.fst signature_cubicFourfoldCohomologyLattice

/-- The nullity of $\Lambda$ is `0`. -/
@[simp, grind =] theorem sigNull_cubicFourfoldCohomologyLattice :
    cubicFourfoldCohomologyLattice.sigNull = 0 :=
  congrArg (Prod.fst ∘ Prod.snd) signature_cubicFourfoldCohomologyLattice

/-- The negative inertia index of $\Lambda$ is `2`. -/
@[simp, grind =] theorem sigNeg_cubicFourfoldCohomologyLattice :
    cubicFourfoldCohomologyLattice.sigNeg = 2 :=
  congrArg (Prod.snd ∘ Prod.snd) signature_cubicFourfoldCohomologyLattice

/-- The `ℤ`-rank of the full cubic fourfold lattice $\Lambda$ is `23`. -/
@[simp, grind =] theorem finrank_cubicFourfoldCohomologyLattice :
    Module.finrank ℤ cubicFourfoldCohomologyLattice = 23 := by
  rw [cubicFourfoldCohomologyLattice.finrank_eq_of_signature_eq
    (by rw [signature_cubicFourfoldCohomologyLattice, signature_orthogonalSum, sigPos_r3,
      sigNull_r3, sigNeg_r3, sigPos_cubicFourfoldPrimitiveLattice,
      sigNull_cubicFourfoldPrimitiveLattice, sigNeg_cubicFourfoldPrimitiveLattice] :
      cubicFourfoldCohomologyLattice.signature =
        ((rankOne 3).orthogonalSum cubicFourfoldPrimitiveLattice).signature),
    finrank_orthogonalSum, finrank_rankOne, finrank_cubicFourfoldPrimitiveLattice]

/-- The discriminant of the full cubic fourfold lattice $\Lambda$ is `1`. -/
@[simp, grind =] theorem discriminant_cubicFourfoldCohomologyLattice :
    cubicFourfoldCohomologyLattice.discriminant = 1 := by
  have h := discriminant_partialGlue_mul_natCard_sq (rankOne 3) cubicFourfoldPrimitiveLattice
    cubicFourfoldGlueEquiv isBilinearAntiIsometry_cubicFourfoldGlueEquiv
  have hcard : Nat.card (⊤ : AddSubgroup (rankOne 3).DiscriminantGroup) = 3 := by
    rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv, natCard_rankOne_discriminantGroup]; rfl
  rw [← cubicFourfoldCohomologyLattice_def, hcard, rankOne_discriminant,
    discriminant_cubicFourfoldPrimitiveLattice] at h
  have h' : cubicFourfoldCohomologyLattice.discriminant * 9 = 9 := by simpa using h
  omega

/-- The signed determinant of the full cubic fourfold lattice $\Lambda$ is `1`. -/
@[simp, grind =] theorem determinant_cubicFourfoldCohomologyLattice :
    cubicFourfoldCohomologyLattice.determinant = 1 := by
  rw [determinant_eq_neg_one_pow_sigNeg_mul_discriminant, sigNeg_cubicFourfoldCohomologyLattice,
    discriminant_cubicFourfoldCohomologyLattice]; norm_num

/-- The full cubic fourfold cohomology lattice $\Lambda$ is unimodular. -/
theorem isUnimodular_cubicFourfoldCohomologyLattice :
    cubicFourfoldCohomologyLattice.IsUnimodular :=
  cubicFourfoldCohomologyLattice.isUnimodular_iff_discriminant_eq_one.mpr
    discriminant_cubicFourfoldCohomologyLattice

/-- The full cubic fourfold lattice $\Lambda$ is indefinite. -/
theorem isIndefinite_cubicFourfoldCohomologyLattice :
    cubicFourfoldCohomologyLattice.IsIndefinite := isIndefinite_of_sig (by simp) (by simp)

/-- The carrier of the full cubic fourfold lattice $\Lambda$ is nontrivial. -/
instance instNontrivialCubicFourfoldCohomologyLattice :
    Nontrivial cubicFourfoldCohomologyLattice :=
  nontrivial_of_finrank_pos (by rw [finrank_cubicFourfoldCohomologyLattice]; decide)

/-- The generator `1` of the rank-one lattice `⟨3⟩`. -/
noncomputable def rankOneThreeOne : rankOne 3 := ⟨1, (mem_rankOne_carrier_iff 3 1).mpr ⟨1, by simp⟩⟩

/-- Ambient coercion of `rankOneThreeOne`. -/
@[simp, grind =] theorem coe_rankOneThreeOne : ((rankOneThreeOne : rankOne 3) : ℚ) = 1 := (rfl)

/-- The distinguished **hyperplane-square class** $h^2 \in \Lambda = H^4(X, \mathbb{Z})$ of self-
intersection $3$, given by the image of $1 \in \langle 3 \rangle$ under `partialGlueLeft`. -/
noncomputable def cubicFourfoldHyperplaneSq : cubicFourfoldCohomologyLattice :=
  partialGlueLeft (rankOne 3) cubicFourfoldPrimitiveLattice cubicFourfoldGlueEquiv
    isBilinearAntiIsometry_cubicFourfoldGlueEquiv rankOneThreeOne

/-- Definitional unfolding of `cubicFourfoldHyperplaneSq`. -/
theorem cubicFourfoldHyperplaneSq_def :
    cubicFourfoldHyperplaneSq = partialGlueLeft (rankOne 3) cubicFourfoldPrimitiveLattice
      cubicFourfoldGlueEquiv isBilinearAntiIsometry_cubicFourfoldGlueEquiv rankOneThreeOne := (rfl)

/-- Ambient coordinates `(1, 0)` of `cubicFourfoldHyperplaneSq`. -/
@[simp, grind =] theorem coe_cubicFourfoldHyperplaneSq :
    (cubicFourfoldHyperplaneSq : CubicFourfoldCohomologySpace) = (1, 0) :=
  coe_partialGlueLeft_apply (rankOne 3) cubicFourfoldPrimitiveLattice
    cubicFourfoldGlueEquiv isBilinearAntiIsometry_cubicFourfoldGlueEquiv rankOneThreeOne

/-- Canonical primitive `ℤ`-linear isometric embedding
$\iota_0 \colon \Lambda_0 \hookrightarrow \Lambda$ via `partialGlueRight`. -/
noncomputable def cubicFourfoldPrimitiveToCohomology :
    cubicFourfoldPrimitiveLattice →ₗ[ℤ] cubicFourfoldCohomologyLattice :=
  partialGlueRight (rankOne 3) cubicFourfoldPrimitiveLattice cubicFourfoldGlueEquiv
    isBilinearAntiIsometry_cubicFourfoldGlueEquiv

/-- Definitional unfolding of `cubicFourfoldPrimitiveToCohomology`. -/
theorem cubicFourfoldPrimitiveToCohomology_def :
    cubicFourfoldPrimitiveToCohomology = partialGlueRight (rankOne 3) cubicFourfoldPrimitiveLattice
      cubicFourfoldGlueEquiv isBilinearAntiIsometry_cubicFourfoldGlueEquiv := (rfl)

/-- Ambient coordinates `(0, x)` of `cubicFourfoldPrimitiveToCohomology x`. -/
@[simp, grind =] theorem coe_cubicFourfoldPrimitiveToCohomology_apply
    (x : cubicFourfoldPrimitiveLattice) :
    (cubicFourfoldPrimitiveToCohomology x : CubicFourfoldCohomologySpace) =
      (0, (x : CubicFourfoldPrimitiveSpace)) :=
  coe_partialGlueRight_apply (rankOne 3) cubicFourfoldPrimitiveLattice cubicFourfoldGlueEquiv
    isBilinearAntiIsometry_cubicFourfoldGlueEquiv x

/-- The primitive embedding $\iota_0 \colon \Lambda_0 \hookrightarrow \Lambda$ is injective. -/
theorem cubicFourfoldPrimitiveToCohomology_injective :
    Function.Injective cubicFourfoldPrimitiveToCohomology :=
  partialGlueRight_injective (rankOne 3) cubicFourfoldPrimitiveLattice cubicFourfoldGlueEquiv
    isBilinearAntiIsometry_cubicFourfoldGlueEquiv

/-- The primitive embedding $\iota_0$ preserves the integral bilinear pairing. -/
@[simp, grind =] theorem integralForm_cubicFourfoldPrimitiveToCohomology
    (x y : cubicFourfoldPrimitiveLattice) :
    cubicFourfoldCohomologyLattice.integralForm (cubicFourfoldPrimitiveToCohomology x)
        (cubicFourfoldPrimitiveToCohomology y) = cubicFourfoldPrimitiveLattice.integralForm x y :=
  integralForm_partialGlueRight (rankOne 3) cubicFourfoldPrimitiveLattice cubicFourfoldGlueEquiv
    isBilinearAntiIsometry_cubicFourfoldGlueEquiv x y

/-- The primitive embedding $\iota_0$ preserves the integral quadratic norm. -/
@[simp, grind =] theorem integralNorm_cubicFourfoldPrimitiveToCohomology
    (x : cubicFourfoldPrimitiveLattice) :
    cubicFourfoldCohomologyLattice.integralNorm (cubicFourfoldPrimitiveToCohomology x) =
      cubicFourfoldPrimitiveLattice.integralNorm x := by
  rw [integralNorm_apply, integralNorm_apply, integralForm_cubicFourfoldPrimitiveToCohomology]

/-- The hyperplane-square class $h^2 \in \Lambda$ has self-intersection $(h^2, h^2) = 3$. -/
@[simp, grind =] theorem integralNorm_cubicFourfoldHyperplaneSq :
    cubicFourfoldCohomologyLattice.integralNorm cubicFourfoldHyperplaneSq = 3 := by
  change (partialGlue (rankOne 3) cubicFourfoldPrimitiveLattice cubicFourfoldGlueEquiv
      isBilinearAntiIsometry_cubicFourfoldGlueEquiv).integralNorm
      (partialGlueLeft (rankOne 3) cubicFourfoldPrimitiveLattice cubicFourfoldGlueEquiv
        isBilinearAntiIsometry_cubicFourfoldGlueEquiv rankOneThreeOne) = 3
  rw [integralNorm_apply, integralForm_partialGlueLeft, ← integralNorm_apply]
  simpa using integralNorm_rankOne_eq rankOneThreeOne (k := 1) coe_rankOneThreeOne

/-- The full cubic fourfold cohomology lattice $\Lambda$ is odd (not even). -/
theorem not_isEven_cubicFourfoldCohomologyLattice : ¬ cubicFourfoldCohomologyLattice.IsEven := by
  intro hev
  have h2 : Even (cubicFourfoldCohomologyLattice.integralNorm cubicFourfoldHyperplaneSq) :=
    (cubicFourfoldCohomologyLattice.even_integralNorm_iff cubicFourfoldHyperplaneSq).mpr
      (hev.exists_norm_eq_two_mul cubicFourfoldHyperplaneSq)
  rw [integralNorm_cubicFourfoldHyperplaneSq] at h2; exact Int.not_even_iff_odd.mpr ⟨1, rfl⟩ h2

/-- The rank-one sublattice $\mathbb{Z} h^2 \le \Lambda$ spanned by `cubicFourfoldHyperplaneSq` is
saturated (primitive) in $\Lambda$. -/
theorem isSaturated_span_cubicFourfoldHyperplaneSq :
    (Submodule.span ℤ {cubicFourfoldHyperplaneSq}).IsSaturated := by
  let f : rankOne 3 →ₗ[ℤ] cubicFourfoldCohomologyLattice := partialGlueLeft (rankOne 3)
    cubicFourfoldPrimitiveLattice cubicFourfoldGlueEquiv
    isBilinearAntiIsometry_cubicFourfoldGlueEquiv
  have hspan : Submodule.span ℤ {cubicFourfoldHyperplaneSq} = LinearMap.range f := by
    refine le_antisymm (Submodule.span_singleton_le_iff_mem _ _ |>.mpr ⟨rankOneThreeOne, rfl⟩) ?_
    rintro _ ⟨w, rfl⟩; obtain ⟨k, hk⟩ := (mem_rankOne_carrier_iff 3 (w : ℚ)).mp w.2
    have hw : w = k • rankOneThreeOne := Subtype.ext (by
      change (w : ℚ) = (k • (1 : ℚ)); rw [← hk, zsmul_eq_mul, mul_one])
    rw [hw, map_zsmul f]
    exact Submodule.smul_mem _ k (Submodule.mem_span_singleton_self cubicFourfoldHyperplaneSq)
  rw [hspan, Submodule.isSaturated_iff_isTorsionFree_quotient]
  exact isTorsionFree_quotient_range_partialGlueLeft (rankOne 3) cubicFourfoldPrimitiveLattice
    cubicFourfoldGlueEquiv isBilinearAntiIsometry_cubicFourfoldGlueEquiv

/-- The orthogonal complement $\langle h^2 \rangle^\perp \le \Lambda$ equals the image of the
primitive cubic fourfold lattice $\Lambda_0$ under `cubicFourfoldPrimitiveToCohomology`. -/
theorem orthogonal_span_cubicFourfoldHyperplaneSq_eq_range :
    cubicFourfoldCohomologyLattice.integralForm.orthogonal
        (Submodule.span ℤ {cubicFourfoldHyperplaneSq}) =
      LinearMap.range cubicFourfoldPrimitiveToCohomology := by
  have hrange : LinearMap.range cubicFourfoldPrimitiveToCohomology =
      LinearMap.ker ((LinearMap.fst ℤ ℚ CubicFourfoldPrimitiveSpace).comp
        cubicFourfoldCohomologyLattice.carrier.subtype) :=
    range_partialGlueRight (rankOne 3) cubicFourfoldPrimitiveLattice cubicFourfoldGlueEquiv
      isBilinearAntiIsometry_cubicFourfoldGlueEquiv
  rw [hrange]; ext z
  rw [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_ker, LinearMap.comp_apply,
    LinearMap.fst_apply, Submodule.subtype_apply]
  have hpair_iff : cubicFourfoldCohomologyLattice.integralForm cubicFourfoldHyperplaneSq z = 0 ↔
      z.1.1 = 0 := by
    rw [← Int.cast_eq_zero (α := ℚ), integralForm_cast]
    have hf : cubicFourfoldCohomologyLattice.form =
        ((rankOne 3).orthogonalSum cubicFourfoldPrimitiveLattice).form :=
      partialGlue_form (rankOne 3) cubicFourfoldPrimitiveLattice cubicFourfoldGlueEquiv
        isBilinearAntiIsometry_cubicFourfoldGlueEquiv
    rw [hf, orthogonalSum_form, LinearMap.BilinForm.prod_apply, coe_cubicFourfoldHyperplaneSq,
      map_zero, LinearMap.zero_apply, add_zero, rankOne_form_apply]; simp only [Int.cast_ofNat]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨fun hz ↦ hpair_iff.mp (hz _ (Submodule.mem_span_singleton_self _)), fun hz y hy ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [LinearMap.BilinForm.smul_left, hpair_iff.mpr hz, mul_zero]

/-- The orthogonal complement submodule $\langle h^2 \rangle^\perp \le \Lambda$. -/
noncomputable abbrev cubicFourfoldHyperplaneOrthogonal :
    Submodule ℤ cubicFourfoldCohomologyLattice :=
  cubicFourfoldCohomologyLattice.integralForm.orthogonal
    (Submodule.span ℤ {cubicFourfoldHyperplaneSq})

/-- Canonical `ℤ`-linear equivalence between `cubicFourfoldPrimitiveLattice` and the carrier of
`cubicFourfoldCohomologyLattice.restrict cubicFourfoldHyperplaneOrthogonal`. -/
noncomputable def cubicFourfoldPrimitiveOrthogonalCarrierEquiv :
    cubicFourfoldPrimitiveLattice ≃ₗ[ℤ]
      cubicFourfoldCohomologyLattice.restrict cubicFourfoldHyperplaneOrthogonal :=
  ((LinearEquiv.ofInjective cubicFourfoldPrimitiveToCohomology
      cubicFourfoldPrimitiveToCohomology_injective).trans
      (LinearEquiv.ofEq _ _ orthogonal_span_cubicFourfoldHyperplaneSq_eq_range.symm)).trans
    (cubicFourfoldCohomologyLattice.restrictCarrierEquiv cubicFourfoldHyperplaneOrthogonal)

/-- `cubicFourfoldPrimitiveOrthogonalCarrierEquiv` preserves the integral bilinear pairing. -/
theorem integralForm_cubicFourfoldPrimitiveOrthogonalCarrierEquiv
    (x y : cubicFourfoldPrimitiveLattice) :
    (cubicFourfoldCohomologyLattice.restrict cubicFourfoldHyperplaneOrthogonal).integralForm
        (cubicFourfoldPrimitiveOrthogonalCarrierEquiv x)
        (cubicFourfoldPrimitiveOrthogonalCarrierEquiv y) =
      cubicFourfoldPrimitiveLattice.integralForm x y := by
  let e : cubicFourfoldPrimitiveLattice ≃ₗ[ℤ] cubicFourfoldHyperplaneOrthogonal :=
    (LinearEquiv.ofInjective cubicFourfoldPrimitiveToCohomology
      cubicFourfoldPrimitiveToCohomology_injective).trans
      (LinearEquiv.ofEq _ _ orthogonal_span_cubicFourfoldHyperplaneSq_eq_range.symm)
  exact (cubicFourfoldCohomologyLattice.integralForm_restrictCarrierEquiv _ (e x) (e y)).trans
    (integralForm_cubicFourfoldPrimitiveToCohomology x y)

/-- Canonical lattice isometry $\Lambda_0 \xrightarrow{\sim} \langle h^2 \rangle^\perp$ between
`cubicFourfoldPrimitiveLattice` and `cubicFourfoldCohomologyLattice.restrict (⟨h²⟩⊥)`. -/
noncomputable def cubicFourfoldPrimitiveIsoOrthogonalHyperplaneSq :
    Isometry cubicFourfoldPrimitiveLattice (cubicFourfoldCohomologyLattice.restrict
      (cubicFourfoldCohomologyLattice.integralForm.orthogonal
        (Submodule.span ℤ {cubicFourfoldHyperplaneSq}))) :=
  Isometry.ofCarrierEquiv cubicFourfoldPrimitiveOrthogonalCarrierEquiv
    integralForm_cubicFourfoldPrimitiveOrthogonalCarrierEquiv

/-- Carrier equivalence of `cubicFourfoldPrimitiveIsoOrthogonalHyperplaneSq`. -/
@[simp, grind =] theorem carrierEquiv_cubicFourfoldPrimitiveIsoOrthogonalHyperplaneSq :
    cubicFourfoldPrimitiveIsoOrthogonalHyperplaneSq.carrierEquiv =
      cubicFourfoldPrimitiveOrthogonalCarrierEquiv :=
  Isometry.carrierEquiv_ofCarrierEquiv cubicFourfoldPrimitiveOrthogonalCarrierEquiv
    integralForm_cubicFourfoldPrimitiveOrthogonalCarrierEquiv

/-- Rational inclusion evaluation of `cubicFourfoldPrimitiveOrthogonalCarrierEquiv`. -/
@[simp] theorem restrictMap_cubicFourfoldPrimitiveOrthogonalCarrierEquiv
    (x : cubicFourfoldPrimitiveLattice) :
    cubicFourfoldCohomologyLattice.restrictMap cubicFourfoldHyperplaneOrthogonal
        (cubicFourfoldPrimitiveOrthogonalCarrierEquiv x) =
      (cubicFourfoldPrimitiveToCohomology x : CubicFourfoldCohomologySpace) := by
  let u : cubicFourfoldHyperplaneOrthogonal := ((LinearEquiv.ofInjective
    cubicFourfoldPrimitiveToCohomology cubicFourfoldPrimitiveToCohomology_injective).trans
    (LinearEquiv.ofEq _ _ orthogonal_span_cubicFourfoldHyperplaneSq_eq_range.symm)) x
  change cubicFourfoldCohomologyLattice.restrictMap cubicFourfoldHyperplaneOrthogonal
    (cubicFourfoldCohomologyLattice.restrictCarrierEquiv _ u) = _
  rw [cubicFourfoldCohomologyLattice.coe_restrictCarrierEquiv_apply _ u,
    cubicFourfoldCohomologyLattice.restrictMap_tmul, one_smul]; rfl

/-! ### Short roots, long roots, and concrete witnesses in $\Lambda_0$ -/

section CubicRoots
variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
/-- A vector `v` in an integral lattice `L` is a **short root** (nodal root) when `(v, v) = 2`. -/
def IsCubicShortRoot (L : IntegralLattice V) (v : L) : Prop := L.integralNorm v = 2

/-- Definitional characterization of `IsCubicShortRoot`. -/
@[grind =] theorem isCubicShortRoot_iff (L : IntegralLattice V) (v : L) :
    IsCubicShortRoot L v ↔ L.integralNorm v = 2 := Iff.rfl

/-- A vector `v` in an integral lattice `L` is a **long root** when `(v, v) = 6` and `3 ∣ (v, x)`
for all `x : L`. -/
def IsCubicLongRoot (L : IntegralLattice V) (v : L) : Prop :=
  L.integralNorm v = 6 ∧ ∀ x : L, (3 : ℤ) ∣ L.integralForm v x

/-- Definitional characterization of `IsCubicLongRoot`. -/
@[grind =] theorem isCubicLongRoot_iff (L : IntegralLattice V) (v : L) :
    IsCubicLongRoot L v ↔ L.integralNorm v = 6 ∧ ∀ x : L, (3 : ℤ) ∣ L.integralForm v x := Iff.rfl

/-- No vector is simultaneously a short root and a long root. -/
theorem IsCubicShortRoot.not_isCubicLongRoot {L : IntegralLattice V} {v : L}
    (hv : IsCubicShortRoot L v) : ¬ IsCubicLongRoot L v := by
  rintro ⟨h6, -⟩; rw [isCubicShortRoot_iff] at hv; omega

/-- Every short root is nonzero. -/
theorem IsCubicShortRoot.ne_zero {L : IntegralLattice V} {v : L} (hv : IsCubicShortRoot L v) :
    v ≠ 0 := by rintro rfl; rw [isCubicShortRoot_iff, map_zero] at hv; omega

/-- Every long root is nonzero. -/
theorem IsCubicLongRoot.ne_zero {L : IntegralLattice V} {v : L} (hv : IsCubicLongRoot L v) :
    v ≠ 0 := by rintro rfl; rcases hv with ⟨h6, -⟩; rw [map_zero] at h6; omega

/-- Negation preserves short roots. -/
@[simp] theorem isCubicShortRoot_neg_iff (L : IntegralLattice V) (v : L) :
    IsCubicShortRoot L (-v) ↔ IsCubicShortRoot L v := by simp [IsCubicShortRoot]

/-- Negation preserves long roots. -/
@[simp] theorem isCubicLongRoot_neg_iff (L : IntegralLattice V) (v : L) :
    IsCubicLongRoot L (-v) ↔ IsCubicLongRoot L v := by
  simp only [isCubicLongRoot_iff, integralNorm_neg, LinearMap.BilinForm.neg_left, dvd_neg]

/-- Lattice isometries preserve and reflect short roots. -/
@[simp] theorem isCubicShortRoot_carrierEquiv_iff {L : IntegralLattice V} {M : IntegralLattice W}
    (e : Isometry L M) (v : L) : IsCubicShortRoot M (e.carrierEquiv v) ↔ IsCubicShortRoot L v := by
  simp [IsCubicShortRoot, integralNorm_apply]

/-- Lattice isometries preserve and reflect long roots. -/
@[simp] theorem isCubicLongRoot_carrierEquiv_iff {L : IntegralLattice V} {M : IntegralLattice W}
    (e : Isometry L M) (v : L) : IsCubicLongRoot M (e.carrierEquiv v) ↔ IsCubicLongRoot L v := by
  rw [isCubicLongRoot_iff, isCubicLongRoot_iff]
  refine and_congr (by simp [integralNorm_apply])
    ⟨fun h x ↦ by simpa using h (e.carrierEquiv x),
      fun h y ↦ by obtain ⟨x, rfl⟩ := e.carrierEquiv.surjective y; simpa using h x⟩
end CubicRoots

private lemma integralForm_inr_typeA₂ (w : typeARootLattice 2) (x : cubicFourfoldPrimitiveLattice) :
    cubicFourfoldPrimitiveLattice.integralForm
        (orthogonalSumInr cubicFourfoldUnimodularLattice (typeARootLattice 2) w) x =
      (typeARootLattice 2).integralForm w
        (orthogonalSumSnd cubicFourfoldUnimodularLattice (typeARootLattice 2) x) := by
  let x' : cubicFourfoldUnimodularLattice.orthogonalSum (typeARootLattice 2) := x
  have h := integralForm_orthogonalSum cubicFourfoldUnimodularLattice (typeARootLattice 2)
    (orthogonalSumInr cubicFourfoldUnimodularLattice (typeARootLattice 2) w) x'
  rw [orthogonalSumFst_inr, orthogonalSumSnd_inr, LinearMap.BilinForm.zero_left, zero_add] at h
  exact h

private lemma integralNorm_inr_typeA₂ (w : typeARootLattice 2) :
    cubicFourfoldPrimitiveLattice.integralNorm
        (orthogonalSumInr cubicFourfoldUnimodularLattice (typeARootLattice 2) w) =
      (typeARootLattice 2).integralNorm w := by
  let w' : cubicFourfoldPrimitiveLattice :=
    orthogonalSumInr cubicFourfoldUnimodularLattice (typeARootLattice 2) w
  rw [cubicFourfoldPrimitiveLattice.integralNorm_apply w', integralForm_inr_typeA₂,
    integralNorm_apply]
  exact congrArg ((typeARootLattice 2).integralForm w)
    (orthogonalSumSnd_inr cubicFourfoldUnimodularLattice (typeARootLattice 2) w)

private lemma form_A₂_basis (i j : Fin 2) :
    (typeARootLattice 2).integralForm (typeASimpleRootBasis 2 i) (typeASimpleRootBasis 2 j) =
      CartanMatrix.A 2 i j := by rw [← gramMatrix_apply, gramMatrix_typeASimpleRootBasis]

/-- Concrete **short root** witness $\alpha_0 \in A_2 \subset \Lambda_0$ of norm `2`. -/
noncomputable def cubicFourfoldShortRootWitness : cubicFourfoldPrimitiveLattice :=
  orthogonalSumInr cubicFourfoldUnimodularLattice (typeARootLattice 2) (typeASimpleRootBasis 2 0)

/-- `cubicFourfoldShortRootWitness` is a short root of `cubicFourfoldPrimitiveLattice`. -/
theorem isCubicShortRoot_cubicFourfoldShortRootWitness :
    IsCubicShortRoot cubicFourfoldPrimitiveLattice cubicFourfoldShortRootWitness := by
  rw [isCubicShortRoot_iff, cubicFourfoldShortRootWitness, integralNorm_inr_typeA₂,
    integralNorm_apply, form_A₂_basis]; decide

/-- `cubicFourfoldShortRootWitness` is not a long root of `cubicFourfoldPrimitiveLattice`. -/
theorem not_isCubicLongRoot_cubicFourfoldShortRootWitness :
    ¬ IsCubicLongRoot cubicFourfoldPrimitiveLattice cubicFourfoldShortRootWitness :=
  isCubicShortRoot_cubicFourfoldShortRootWitness.not_isCubicLongRoot

/-- Concrete **long root** witness $\alpha_0 - \alpha_1 \in A_2 \subset \Lambda_0$ of norm `6` and
divisibility `3`. -/
noncomputable def cubicFourfoldLongRootWitness : cubicFourfoldPrimitiveLattice :=
  orthogonalSumInr cubicFourfoldUnimodularLattice (typeARootLattice 2)
    (typeASimpleRootBasis 2 0 - typeASimpleRootBasis 2 1)

/-- `cubicFourfoldLongRootWitness` is a long root of `cubicFourfoldPrimitiveLattice`. -/
theorem isCubicLongRoot_cubicFourfoldLongRootWitness :
    IsCubicLongRoot cubicFourfoldPrimitiveLattice cubicFourfoldLongRootWitness := by
  rw [isCubicLongRoot_iff]
  have h00 : CartanMatrix.A 2 0 0 = 2 := by decide
  have h01 : CartanMatrix.A 2 0 1 = -1 := by decide
  have h10 : CartanMatrix.A 2 1 0 = -1 := by decide
  have h11 : CartanMatrix.A 2 1 1 = 2 := by decide
  refine ⟨by rw [cubicFourfoldLongRootWitness, integralNorm_inr_typeA₂, integralNorm_apply]
             simp only [map_sub, LinearMap.sub_apply, form_A₂_basis, h00, h01, h10, h11]; norm_num,
    fun x ↦ ?_⟩
  let y := orthogonalSumSnd cubicFourfoldUnimodularLattice (typeARootLattice 2) x
  rw [cubicFourfoldLongRootWitness, integralForm_inr_typeA₂]
  change (3 : ℤ) ∣ (typeARootLattice 2).integralForm
    (typeASimpleRootBasis 2 0 - typeASimpleRootBasis 2 1) y
  rw [← (typeASimpleRootBasis 2).sum_repr y, Fin.sum_univ_two]
  simp only [map_add, map_sub, map_zsmul, LinearMap.sub_apply, smul_eq_mul,
    form_A₂_basis, h00, h01, h10, h11]
  exact ⟨(typeASimpleRootBasis 2).repr y 0 - (typeASimpleRootBasis 2).repr y 1, by ring⟩

/-- `cubicFourfoldLongRootWitness` is not a short root of `cubicFourfoldPrimitiveLattice`. -/
theorem not_isCubicShortRoot_cubicFourfoldLongRootWitness :
    ¬ IsCubicShortRoot cubicFourfoldPrimitiveLattice cubicFourfoldLongRootWitness :=
  fun hs ↦ hs.not_isCubicLongRoot isCubicLongRoot_cubicFourfoldLongRootWitness

/-- Concrete **nonzero non-root** witness $2 \alpha_0 \in A_2 \subset \Lambda_0$ of norm `8`. -/
noncomputable def cubicFourfoldNonRootWitness : cubicFourfoldPrimitiveLattice :=
  (2 : ℤ) • cubicFourfoldShortRootWitness

/-- The integral norm of `cubicFourfoldNonRootWitness` is `8`. -/
@[simp] theorem integralNorm_cubicFourfoldNonRootWitness :
    cubicFourfoldPrimitiveLattice.integralNorm cubicFourfoldNonRootWitness = 8 := by
  have h2 : cubicFourfoldPrimitiveLattice.integralNorm cubicFourfoldShortRootWitness = 2 :=
    isCubicShortRoot_cubicFourfoldShortRootWitness
  rw [cubicFourfoldNonRootWitness, integralNorm_apply] at *
  simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, h2]; norm_num

/-- `cubicFourfoldNonRootWitness` is nonzero in `cubicFourfoldPrimitiveLattice`. -/
theorem cubicFourfoldNonRootWitness_ne_zero : cubicFourfoldNonRootWitness ≠ 0 := fun h0 ↦ by
  have hn := integralNorm_cubicFourfoldNonRootWitness; rw [h0, map_zero] at hn; omega

/-- `cubicFourfoldNonRootWitness` is not a short root of `cubicFourfoldPrimitiveLattice`. -/
theorem not_isCubicShortRoot_cubicFourfoldNonRootWitness :
    ¬ IsCubicShortRoot cubicFourfoldPrimitiveLattice cubicFourfoldNonRootWitness := by
  rw [isCubicShortRoot_iff, integralNorm_cubicFourfoldNonRootWitness]; decide

/-- `cubicFourfoldNonRootWitness` is not a long root of `cubicFourfoldPrimitiveLattice`. -/
theorem not_isCubicLongRoot_cubicFourfoldNonRootWitness :
    ¬ IsCubicLongRoot cubicFourfoldPrimitiveLattice cubicFourfoldNonRootWitness := by
  rw [isCubicLongRoot_iff, integralNorm_cubicFourfoldNonRootWitness]; rintro ⟨h8, -⟩; omega

/-- Nontrivial existence of a short root in `cubicFourfoldPrimitiveLattice`. -/
theorem exists_isCubicShortRoot_cubicFourfoldPrimitiveLattice :
    ∃ v : cubicFourfoldPrimitiveLattice, IsCubicShortRoot cubicFourfoldPrimitiveLattice v :=
  ⟨cubicFourfoldShortRootWitness, isCubicShortRoot_cubicFourfoldShortRootWitness⟩

/-- Nontrivial existence of a long root in `cubicFourfoldPrimitiveLattice`. -/
theorem exists_isCubicLongRoot_cubicFourfoldPrimitiveLattice :
    ∃ v : cubicFourfoldPrimitiveLattice, IsCubicLongRoot cubicFourfoldPrimitiveLattice v :=
  ⟨cubicFourfoldLongRootWitness, isCubicLongRoot_cubicFourfoldLongRootWitness⟩

/-- Nontrivial existence of a nonzero non-root vector in `cubicFourfoldPrimitiveLattice`. -/
theorem exists_ne_zero_not_isCubicRoot_cubicFourfoldPrimitiveLattice :
    ∃ v, v ≠ 0 ∧ ¬ IsCubicShortRoot cubicFourfoldPrimitiveLattice v ∧
      ¬ IsCubicLongRoot cubicFourfoldPrimitiveLattice v :=
  ⟨cubicFourfoldNonRootWitness, cubicFourfoldNonRootWitness_ne_zero,
    not_isCubicShortRoot_cubicFourfoldNonRootWitness,
    not_isCubicLongRoot_cubicFourfoldNonRootWitness⟩

end PaperLib.AlgebraicGeometry
