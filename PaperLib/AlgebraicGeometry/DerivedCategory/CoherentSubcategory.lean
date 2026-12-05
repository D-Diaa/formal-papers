module

public import PaperLib.AlgebraicGeometry.DerivedSheaves.Quasicoherent.Basic
public import PaperLib.AlgebraicGeometry.DerivedSheaves.Quasicoherent.Counterexample
public import PaperLib.AlgebraicGeometry.DerivedSheaves.Quasicoherent.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian

import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation

/-!
# Weak Serre Retract Closure and Coherent Derived Subcategories of Schemes

Retract stability (thickness) of weak Serre classes and `D_P(C)`, `D^{±, b}_P(C)`, together with
the finitely presented / coherent derived subcategories `D_fp(X)` and `D^{±, b}_fp(X)` (`D_coh(X)`
and `Dᵇ_coh(X)` on locally Noetherian schemes `X`):

* **Weak Serre retract closure & thick cohomological subcategories**: every weak Serre class `P` is
  retract-stable via `R ≅ ker(𝟙_M - r ≫ i)`, and `t`-structure aisles, coaisles, and `±, b`-bounded
  subcategories are retract-stable, making `cohomological* P` and `derivedQuasicoherent* X` thick,
  with `M[-n] ∈ Dᵇ_P(C) ↔ P M` and `Q.obj K ∈ Dᵇ_P(C)` for bounded complexes in `P`.
* **Finitely presented / coherent derived subcategories (`D_fp(X)` / `D_coh(X)`)**:
  `derivedFinitePresentation* X` specializes `cohomological*` to `isFinitePresentation` (realizing
  `D_coh(X)` and `Dᵇ_coh(X)` on `[IsLocallyNoetherian X]` via
  `isPseudoCoherent_iff_isFinitePresentation`, zero aliases). On `[IsLocallyNoetherian X]`,
  `isFinitePresentation` is a weak Serre class inside `isQuasicoherent`, making
  `derivedFinitePresentation* X` thick triangulated subcategories inside `derivedQuasicoherent* X`,
  preserved by `truncLE`/`truncGE` and open immersions, containing bounded complexes of finitely
  presented `𝒪_X`-modules; `(ℤ~)[0]` and `(ℚ~)[0]` on `Spec (.of ℤ)` separate them.

## Main declarations

* `CategoryTheory.ObjectProperty.instIsStableUnderRetractsInf`,
  `CategoryTheory.ObjectProperty.instIsStableUnderRetractsOfIsWeakSerreClass`,
  `CategoryTheory.ObjectProperty.prop_homology_of_isWeakSerreClass`,
  `CategoryTheory.Triangulated.TStructure.instIsStableUnderRetractsLe`,
  `CategoryTheory.Triangulated.TStructure.instIsStableUnderRetractsGe`,
  `CategoryTheory.Triangulated.TStructure.instIsStableUnderRetractsBounded`.
* `DerivedCategory.instIsStableUnderRetractsCohomological`,
  `DerivedCategory.instIsStableUnderRetractsCohomologicalBounded`,
  `DerivedCategory.cohomologicalBounded_singleFunctor_obj_iff`,
  `DerivedCategory.cohomological_Q_obj_of_forall_X`,
  `DerivedCategory.cohomologicalBounded_Q_obj_of_isStrictlyGE_of_isStrictlyLE`.
* `AlgebraicGeometry.Scheme.Modules.instIsStableUnderRetractsDerivedQuasicoherent`,
  `AlgebraicGeometry.Scheme.Modules.instIsStableUnderRetractsDerivedQuasicoherentBounded`,
  `AlgebraicGeometry.Scheme.Modules.derivedQuasicoherentBounded_singleFunctor_obj_iff`,
  `AlgebraicGeometry.Scheme.Modules.derivedFinitePresentation`,
  `AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationPlus`,
  `AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationMinus`,
  `AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded`,
  `AlgebraicGeometry.Scheme.Modules.derivedFinitePresentation_restrictFunctor`,
  `AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded_restrictFunctor`,
  `AlgebraicGeometry.Scheme.Modules.instIsWeakSerreClassIsFinitePresentation`,
  `AlgebraicGeometry.Scheme.Modules.instIsWeakSerreClassIsFinitePresentationMod`,
  `AlgebraicGeometry.Scheme.Modules.instIsTriangulatedDerivedFinitePresentation`,
  `AlgebraicGeometry.Scheme.Modules.instIsStableUnderRetractsDerivedFinitePresentation`,
  `AlgebraicGeometry.Scheme.Modules.derivedFinitePresentation_le_derivedQuasicoherent`,
  `AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded_Q_obj`,
  `AlgebraicGeometry.Scheme.Modules.derivedFinitePresentation_spec_int_separation_witness`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated ZeroObject

universe w w' v u

namespace CategoryTheory.ObjectProperty
section WeakSerreRetracts
variable {C : Type u} [Category.{v} C]
/-- The binary intersection `P₁ ⊓ P₂` of retract-stable object properties is retract-stable. -/
instance instIsStableUnderRetractsInf (P₁ P₂ : ObjectProperty C) [P₁.IsStableUnderRetracts]
    [P₂.IsStableUnderRetracts] : (P₁ ⊓ P₂).IsStableUnderRetracts :=
  ⟨fun h hY ↦ ⟨P₁.prop_of_retract h hY.1, P₂.prop_of_retract h hY.2⟩⟩
variable [Abelian C]
/-- **Retract closure of weak Serre classes**: in any abelian category `C`, every weak Serre class
`P` is stable under retracts via `R ≅ ker(𝟙 M - r ≫ i)`. -/
instance instIsStableUnderRetractsOfIsWeakSerreClass (P : ObjectProperty C) [P.IsWeakSerreClass] :
    P.IsStableUnderRetracts where
  of_retract {R M} h hM := by
    let f : M ⟶ M := 𝟙 M - h.r ≫ h.i
    have hkf : h.i ≫ f = 0 := by simp [f]
    exact P.prop_of_isLimit_kernelFork (KernelFork.IsLimit.ofι' h.i hkf fun g hg ↦ ⟨g ≫ h.r,
      (sub_eq_zero.1 (by simpa [f, Preadditive.comp_sub, Category.assoc] using hg)).symm⟩) hM hM

/-- A weak Serre class `P` passes from `K.X (c.prev i)`, `K.X i`, and `K.X (c.next i)` to
`K.homology i`. -/
theorem prop_homology_of_isWeakSerreClass (P : ObjectProperty C) [P.IsWeakSerreClass]
    {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c) (i : ι)
    (hprev : P (K.X (c.prev i))) (hi : P (K.X i)) (hnext : P (K.X (c.next i))) : P (K.homology i) :=
  P.prop_of_isColimit_cokernelCofork (K.sc i).homologyIsCokernel hprev
    (P.prop_of_isLimit_kernelFork (K.sc i).cyclesIsKernel hi hnext)
end WeakSerreRetracts
end CategoryTheory.ObjectProperty

namespace CategoryTheory.Triangulated.TStructure
section RetractStability
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)
/-- The aisle `t.le n` of any `t`-structure is stable under retracts. -/
instance instIsStableUnderRetractsLe (n : ℤ) : (t.le n).IsStableUnderRetracts where
  of_retract h hY := by
    rw [t.le_iff_isLE, t.isLE_iff_isZero_truncGT_obj] at hY ⊢
    exact Limits.IsZero.of_mono (h.map (t.truncGT n)).i hY

/-- The coaisle `t.ge n` of any `t`-structure is stable under retracts. -/
instance instIsStableUnderRetractsGe (n : ℤ) : (t.ge n).IsStableUnderRetracts where
  of_retract h hY := by
    rw [t.ge_iff_isGE, t.isGE_iff_isZero_truncLE_obj (n - 1) n (by lia)] at hY ⊢
    exact Limits.IsZero.of_mono (h.map (t.truncLE (n - 1))).i hY

/-- `t.plus` is stable under retracts for any `t`-structure `t`. -/
instance instIsStableUnderRetractsPlus : t.plus.IsStableUnderRetracts := ⟨fun {X Y} h ⟨a, ha⟩ ↦
  ⟨a, (t.ge_iff_isGE X a).1 ((t.ge a).prop_of_retract h ((t.ge_iff_isGE Y a).2 ha))⟩⟩

/-- `t.minus` is stable under retracts for any `t`-structure `t`. -/
instance instIsStableUnderRetractsMinus : t.minus.IsStableUnderRetracts := ⟨fun {X Y} h ⟨b, hb⟩ ↦
  ⟨b, (t.le_iff_isLE X b).1 ((t.le b).prop_of_retract h ((t.le_iff_isLE Y b).2 hb))⟩⟩

/-- `t.bounded = t.plus ⊓ t.minus` is stable under retracts for any `t`-structure `t`. -/
instance instIsStableUnderRetractsBounded : t.bounded.IsStableUnderRetracts :=
  inferInstanceAs (t.plus ⊓ t.minus).IsStableUnderRetracts
end RetractStability
end CategoryTheory.Triangulated.TStructure

namespace DerivedCategory
section CohomologicalRetracts
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  (P : ObjectProperty C) [P.IsStableUnderRetracts]
/-- Whenever `P` is retract-stable in `C`, `cohomological P` is retract-stable in `D(C)`. -/
instance instIsStableUnderRetractsCohomological : (cohomological P).IsStableUnderRetracts :=
  ⟨fun h hY n ↦ P.prop_of_retract (h.map (DerivedCategory.homologyFunctor C n)) (hY n)⟩

/-- Whenever `P` is retract-stable in `C`, `cohomologicalPlus P` is retract-stable in `D(C)`. -/
instance instIsStableUnderRetractsCohomologicalPlus : (cohomologicalPlus P).IsStableUnderRetracts :=
  by rw [cohomologicalPlus_def]; infer_instance

/-- Whenever `P` is retract-stable in `C`, `cohomologicalMinus P` is retract-stable in `D(C)`. -/
instance instIsStableUnderRetractsCohomologicalMinus :
    (cohomologicalMinus P).IsStableUnderRetracts := by rw [cohomologicalMinus_def]; infer_instance

/-- Whenever `P` is retract-stable in `C`, `cohomologicalBounded P` is retract-stable in `D(C)`. -/
instance instIsStableUnderRetractsCohomologicalBounded :
    (cohomologicalBounded P).IsStableUnderRetracts := by
  rw [cohomologicalBounded_def]; infer_instance
end CohomologicalRetracts
section CohomologicalMonotone
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {P Q : ObjectProperty C}
/-- Monotonicity of `cohomological` with respect to `P ≤ Q`. -/
theorem cohomological_mono (hPQ : P ≤ Q) : cohomological P ≤ cohomological Q :=
  fun _ hK n ↦ hPQ _ (hK n)

/-- Monotonicity of `cohomologicalPlus` with respect to `P ≤ Q`. -/
theorem cohomologicalPlus_mono (hPQ : P ≤ Q) : cohomologicalPlus P ≤ cohomologicalPlus Q :=
  fun _ hK ↦ ⟨cohomological_mono hPQ _ hK.1, hK.2⟩

/-- Monotonicity of `cohomologicalMinus` with respect to `P ≤ Q`. -/
theorem cohomologicalMinus_mono (hPQ : P ≤ Q) : cohomologicalMinus P ≤ cohomologicalMinus Q :=
  fun _ hK ↦ ⟨cohomological_mono hPQ _ hK.1, hK.2⟩

/-- Monotonicity of `cohomologicalBounded` with respect to `P ≤ Q`. -/
theorem cohomologicalBounded_mono (hPQ : P ≤ Q) : cohomologicalBounded P ≤ cohomologicalBounded Q :=
  fun _ hK ↦ ⟨cohomological_mono hPQ _ hK.1, hK.2⟩
end CohomologicalMonotone
section CohomologicalBoundedCriteria
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] (P : ObjectProperty C)
/-- Shift invariance of `cohomologicalPlus P`. -/
@[grind =] theorem cohomologicalPlus_shift_iff [P.IsClosedUnderIsomorphisms]
    (K : DerivedCategory C) (k : ℤ) : cohomologicalPlus P (K⟦k⟧) ↔ cohomologicalPlus P K := by
  have : (cohomologicalPlus P).IsStableUnderShift ℤ := by rw [cohomologicalPlus_def]; infer_instance
  exact (cohomologicalPlus P).prop_shift_iff_of_isStableUnderShift K k

/-- Shift invariance of `cohomologicalMinus P`. -/
@[grind =] theorem cohomologicalMinus_shift_iff [P.IsClosedUnderIsomorphisms] (K) (k : ℤ) :
    cohomologicalMinus P (K⟦k⟧) ↔ cohomologicalMinus P K := by
  have : (cohomologicalMinus P).IsStableUnderShift ℤ := by
    rw [cohomologicalMinus_def]; infer_instance
  exact (cohomologicalMinus P).prop_shift_iff_of_isStableUnderShift K k

/-- Shift invariance of `cohomologicalBounded P`. -/
@[grind =] theorem cohomologicalBounded_shift_iff [P.IsClosedUnderIsomorphisms] (K) (k : ℤ) :
    cohomologicalBounded P (K⟦k⟧) ↔ cohomologicalBounded P K := by
  have : (cohomologicalBounded P).IsStableUnderShift ℤ := by
    rw [cohomologicalBounded_def]; infer_instance
  exact (cohomologicalBounded P).prop_shift_iff_of_isStableUnderShift K k

/-- **Bounded single-complex criterion**: `(singleFunctor C n).obj M` lies in
`cohomologicalBounded P` if and only if `P M` holds. -/
@[grind =] theorem cohomologicalBounded_singleFunctor_obj_iff [P.IsClosedUnderIsomorphisms]
    [P.ContainsZero] (n : ℤ) (M : C) :
    cohomologicalBounded P ((DerivedCategory.singleFunctor C n).obj M) ↔ P M :=
  ⟨fun h ↦ (cohomological_singleFunctor_obj_iff P n M).1 h.1,
    cohomologicalBounded_singleFunctor_obj P n⟩
section WeakSerreBounded
variable [P.IsWeakSerreClass]
/-- Canonical lower truncation `τ_{≤ m}` preserves `cohomologicalPlus P`. -/
theorem cohomologicalPlus_truncLE {K : DerivedCategory C} (hK : cohomologicalPlus P K) (m : ℤ) :
    cohomologicalPlus P ((DerivedCategory.TStructure.t.truncLE m).obj K) :=
  let ⟨hP, ⟨a, _⟩⟩ := hK; ⟨cohomological_truncLE P hP m, ⟨a, inferInstance⟩⟩

/-- Canonical upper truncation `τ_{≥ m}` preserves `cohomologicalPlus P`. -/
theorem cohomologicalPlus_truncGE {K : DerivedCategory C} (hK : cohomologicalPlus P K) (m : ℤ) :
    cohomologicalPlus P ((DerivedCategory.TStructure.t.truncGE m).obj K) :=
  ⟨cohomological_truncGE P hK.1 m, ⟨m, inferInstance⟩⟩

/-- Canonical lower truncation `τ_{≤ m}` preserves `cohomologicalMinus P`. -/
theorem cohomologicalMinus_truncLE {K : DerivedCategory C} (hK : cohomologicalMinus P K) (m : ℤ) :
    cohomologicalMinus P ((DerivedCategory.TStructure.t.truncLE m).obj K) :=
  ⟨cohomological_truncLE P hK.1 m, ⟨m, inferInstance⟩⟩

/-- Canonical upper truncation `τ_{≥ m}` preserves `cohomologicalMinus P`. -/
theorem cohomologicalMinus_truncGE {K : DerivedCategory C} (hK : cohomologicalMinus P K) (m : ℤ) :
    cohomologicalMinus P ((DerivedCategory.TStructure.t.truncGE m).obj K) :=
  let ⟨hP, ⟨b, _⟩⟩ := hK; ⟨cohomological_truncGE P hP m, ⟨b, inferInstance⟩⟩

/-- Canonical lower truncation `τ_{≤ m}` preserves `cohomologicalBounded P`. -/
theorem cohomologicalBounded_truncLE {K : DerivedCategory C} (hK : cohomologicalBounded P K)
    (m : ℤ) : cohomologicalBounded P ((DerivedCategory.TStructure.t.truncLE m).obj K) :=
  let ⟨hP, ⟨a, _⟩, _⟩ := hK; ⟨cohomological_truncLE P hP m, ⟨a, inferInstance⟩, ⟨m, inferInstance⟩⟩

/-- Canonical upper truncation `τ_{≥ m}` preserves `cohomologicalBounded P`. -/
theorem cohomologicalBounded_truncGE {K : DerivedCategory C} (hK : cohomologicalBounded P K)
    (m : ℤ) : cohomologicalBounded P ((DerivedCategory.TStructure.t.truncGE m).obj K) :=
  let ⟨hP, _, ⟨b, _⟩⟩ := hK; ⟨cohomological_truncGE P hP m, ⟨m, inferInstance⟩, ⟨b, inferInstance⟩⟩

/-- Every cochain complex `K` with terms in `P` projects to `cohomological P`. -/
theorem cohomological_Q_obj_of_forall_X (K : CochainComplex C ℤ) (hK : ∀ n : ℤ, P (K.X n)) :
    cohomological P (DerivedCategory.Q.obj K) :=
  (cohomological_Q_obj_iff P K).2 fun n ↦
    P.prop_homology_of_isWeakSerreClass K n (hK _) (hK _) (hK _)

/-- Every strictly bounded cochain complex `K` (`K.IsStrictlyGE a`, `K.IsStrictlyLE b`) with terms
in `P` projects to `cohomologicalBounded P`. -/
theorem cohomologicalBounded_Q_obj_of_isStrictlyGE_of_isStrictlyLE
    (K : CochainComplex C ℤ) (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    (hK : ∀ n : ℤ, P (K.X n)) : cohomologicalBounded P (DerivedCategory.Q.obj K) :=
  ⟨cohomological_Q_obj_of_forall_X P K hK, ⟨a, inferInstance⟩, ⟨b, inferInstance⟩⟩
end WeakSerreBounded
end CohomologicalBoundedCriteria
end DerivedCategory

namespace AlgebraicGeometry.Scheme.Modules
open DerivedCategory
section QuasicoherentRetractsAndSingleBounded
variable (X : Scheme.{u})
/-- Retract stability of `SheafOfModules.isQuasicoherent X.ringCatSheaf` on `X.Modules`. -/
instance instIsStableUnderRetractsIsQuasicoherentMod :
    ObjectProperty.IsStableUnderRetracts (C := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) :=
  ObjectProperty.instIsStableUnderRetractsOfIsWeakSerreClass (C := X.Modules) _
variable [HasDerivedCategory.{w} X.Modules]
/-- `derivedQuasicoherent X` is stable under retracts in `DerivedCategory X.Modules`. -/
instance instIsStableUnderRetractsDerivedQuasicoherent :
    (derivedQuasicoherent X).IsStableUnderRetracts :=
  instIsStableUnderRetractsCohomological (C := X.Modules) _

/-- `derivedQuasicoherentPlus X` is stable under retracts in `DerivedCategory X.Modules`. -/
instance instIsStableUnderRetractsDerivedQuasicoherentPlus :
    (derivedQuasicoherentPlus X).IsStableUnderRetracts :=
  instIsStableUnderRetractsCohomologicalPlus (C := X.Modules) _

/-- `derivedQuasicoherentMinus X` is stable under retracts in `DerivedCategory X.Modules`. -/
instance instIsStableUnderRetractsDerivedQuasicoherentMinus :
    (derivedQuasicoherentMinus X).IsStableUnderRetracts :=
  instIsStableUnderRetractsCohomologicalMinus (C := X.Modules) _

/-- `derivedQuasicoherentBounded X` is stable under retracts in `DerivedCategory X.Modules`. -/
instance instIsStableUnderRetractsDerivedQuasicoherentBounded :
    (derivedQuasicoherentBounded X).IsStableUnderRetracts :=
  instIsStableUnderRetractsCohomologicalBounded (C := X.Modules) _

/-- **Bounded single-complex criterion for `Dᵇ_qc(X)`**. -/
@[grind =] theorem derivedQuasicoherentBounded_singleFunctor_obj_iff (n : ℤ) (M : X.Modules) :
    derivedQuasicoherentBounded X ((singleFunctor X.Modules n).obj M) ↔ M.IsQuasicoherent :=
  cohomologicalBounded_singleFunctor_obj_iff (C := X.Modules) _ n M
end QuasicoherentRetractsAndSingleBounded
section FinitePresentationGeneral
/-- Every finitely presented `𝒪_X`-module is quasi-coherent (`FP(X) ≤ QCoh(X)`). -/
theorem isFinitePresentation_le_isQuasicoherent (X : Scheme.{u}) :
    (SheafOfModules.isFinitePresentation X.ringCatSheaf : ObjectProperty X.Modules) ≤
      SheafOfModules.isQuasicoherent X.ringCatSheaf := by
  intro M hM; have : M.IsFinitePresentation := hM
  exact SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M

/-- The zero `𝒪_X`-module on any scheme `X` is finitely presented. -/
instance instIsFinitePresentationZero (X : Scheme.{u}) : (0 : X.Modules).IsFinitePresentation :=
  (IsPseudoCoherent.of_isZero (isZero_zero X.Modules)).isFinitePresentation

/-- `SheafOfModules.isFinitePresentation X.ringCatSheaf` contains `0` in `SheafOfModules`. -/
instance instContainsZeroIsFinitePresentation (X : Scheme.{u}) :
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).ContainsZero :=
  ⟨(0 : X.Modules), isZero_zero X.Modules, instIsFinitePresentationZero X⟩

/-- Isomorphism closure of `SheafOfModules.isFinitePresentation X.ringCatSheaf` on `X.Modules`. -/
instance instIsClosedUnderIsomorphismsIsFinitePresentationMod (X : Scheme.{u}) :
    ObjectProperty.IsClosedUnderIsomorphisms (C := X.Modules)
      (SheafOfModules.isFinitePresentation X.ringCatSheaf) :=
  ⟨fun e h ↦ (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso e h⟩

/-- Zero containment of `SheafOfModules.isFinitePresentation X.ringCatSheaf` on `X.Modules`. -/
instance instContainsZeroIsFinitePresentationMod (X : Scheme.{u}) :
    ObjectProperty.ContainsZero (C := X.Modules)
      (SheafOfModules.isFinitePresentation X.ringCatSheaf) :=
  ⟨(0 : X.Modules), isZero_zero X.Modules, instIsFinitePresentationZero X⟩

/-- Cokernel closure of `SheafOfModules.isFinitePresentation X.ringCatSheaf` on `X.Modules`. -/
instance instIsClosedUnderCokernelsIsFinitePresentationMod (X : Scheme.{u}) :
    ObjectProperty.IsClosedUnderCokernels (C := X.Modules)
      (SheafOfModules.isFinitePresentation X.ringCatSheaf) where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hM, hN⟩; rename_i M N
    have : M.IsFinitePresentation := hM; have : N.IsFinitePresentation := hN
    have : M.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M
    have : M.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation M
    exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
      (colimit.isoColimitCocone ⟨k, hk⟩) (isFinitePresentation_cokernel f)

/-- Cokernel closure of `SheafOfModules.isFinitePresentation` on `SheafOfModules`. -/
instance instIsClosedUnderCokernelsIsFinitePresentation (X : Scheme.{u}) :
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hM, hN⟩; rename_i M N; let M' : X.Modules := M; let N' : X.Modules := N
    have : M'.IsFinitePresentation := hM; have : N'.IsFinitePresentation := hN
    have : M'.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M'
    have : M'.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation M'
    exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
      (colimit.isoColimitCocone ⟨k, hk⟩) (isFinitePresentation_cokernel (M := M') (N := N') f)
end FinitePresentationGeneral
section DerivedFinitePresentationDefs
variable (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]
/-- Finitely presented derived subcategory `D_fp(X)` (`D_coh(X)` on `[IsLocallyNoetherian X]` via
`isPseudoCoherent_iff_isFinitePresentation`). -/
def derivedFinitePresentation : ObjectProperty (DerivedCategory X.Modules) :=
  cohomological (C := X.Modules) (SheafOfModules.isFinitePresentation X.ringCatSheaf)

/-- Definitional unfolding of `derivedFinitePresentation`. -/
theorem derivedFinitePresentation_def : derivedFinitePresentation X =
    cohomological (C := X.Modules) (SheafOfModules.isFinitePresentation X.ringCatSheaf) := rfl

/-- Cohomological characterization of `derivedFinitePresentation X`. -/
@[grind =] theorem derivedFinitePresentation_iff (K : DerivedCategory X.Modules) :
    derivedFinitePresentation X K ↔
      ∀ n : ℤ, ((homologyFunctor X.Modules n).obj K).IsFinitePresentation :=
  cohomological_iff (C := X.Modules) _ K

/-- Bounded-below finitely presented derived subcategory `D⁺_fp(X)` (`D⁺_coh(X)`). -/
def derivedFinitePresentationPlus : ObjectProperty (DerivedCategory X.Modules) :=
  cohomologicalPlus (C := X.Modules) (SheafOfModules.isFinitePresentation X.ringCatSheaf)

/-- Definitional unfolding of `derivedFinitePresentationPlus`. -/
theorem derivedFinitePresentationPlus_def : derivedFinitePresentationPlus X =
    cohomologicalPlus (C := X.Modules) (SheafOfModules.isFinitePresentation X.ringCatSheaf) := rfl

/-- Characterization of `derivedFinitePresentationPlus X` via `derivedFinitePresentation X` and
`TStructure.t.plus`. -/
@[simp, grind =] theorem derivedFinitePresentationPlus_iff (K : DerivedCategory X.Modules) :
    derivedFinitePresentationPlus X K ↔ derivedFinitePresentation X K ∧ TStructure.t.plus K :=
  cohomologicalPlus_iff (C := X.Modules) _ K

/-- Bounded-above finitely presented derived subcategory `D⁻_fp(X)` (`D⁻_coh(X)`). -/
def derivedFinitePresentationMinus : ObjectProperty (DerivedCategory X.Modules) :=
  cohomologicalMinus (C := X.Modules) (SheafOfModules.isFinitePresentation X.ringCatSheaf)

/-- Definitional unfolding of `derivedFinitePresentationMinus`. -/
theorem derivedFinitePresentationMinus_def : derivedFinitePresentationMinus X =
    cohomologicalMinus (C := X.Modules) (SheafOfModules.isFinitePresentation X.ringCatSheaf) := rfl

/-- Characterization of `derivedFinitePresentationMinus X` via `derivedFinitePresentation X` and
`TStructure.t.minus`. -/
@[simp, grind =] theorem derivedFinitePresentationMinus_iff (K : DerivedCategory X.Modules) :
    derivedFinitePresentationMinus X K ↔ derivedFinitePresentation X K ∧ TStructure.t.minus K :=
  cohomologicalMinus_iff (C := X.Modules) _ K

/-- Bounded finitely presented derived subcategory `Dᵇ_fp(X)` (`Dᵇ_coh(X)`). -/
def derivedFinitePresentationBounded : ObjectProperty (DerivedCategory X.Modules) :=
  cohomologicalBounded (C := X.Modules) (SheafOfModules.isFinitePresentation X.ringCatSheaf)

/-- Definitional unfolding of `derivedFinitePresentationBounded`. -/
theorem derivedFinitePresentationBounded_def : derivedFinitePresentationBounded X =
    cohomologicalBounded (C := X.Modules) (SheafOfModules.isFinitePresentation X.ringCatSheaf) :=
  rfl

/-- Characterization of `derivedFinitePresentationBounded X` via `derivedFinitePresentation X` and
`TStructure.t.bounded`. -/
@[simp, grind =] theorem derivedFinitePresentationBounded_iff (K : DerivedCategory X.Modules) :
    derivedFinitePresentationBounded X K ↔ derivedFinitePresentation X K ∧ TStructure.t.bounded K :=
  cohomologicalBounded_iff (C := X.Modules) _ K
end DerivedFinitePresentationDefs
section DerivedFinitePresentationGeneralAPI
variable (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]
/-- Isomorphism closure of `derivedFinitePresentation X`. -/
instance instIsClosedUnderIsomorphismsDerivedFinitePresentation :
    (derivedFinitePresentation X).IsClosedUnderIsomorphisms :=
  instIsClosedUnderIsomorphismsCohomological (C := X.Modules) _

/-- Isomorphism closure of `derivedFinitePresentationPlus X`. -/
instance instIsClosedUnderIsomorphismsDerivedFinitePresentationPlus :
    (derivedFinitePresentationPlus X).IsClosedUnderIsomorphisms :=
  instIsClosedUnderIsomorphismsCohomologicalPlus (C := X.Modules) _

/-- Isomorphism closure of `derivedFinitePresentationMinus X`. -/
instance instIsClosedUnderIsomorphismsDerivedFinitePresentationMinus :
    (derivedFinitePresentationMinus X).IsClosedUnderIsomorphisms :=
  instIsClosedUnderIsomorphismsCohomologicalMinus (C := X.Modules) _

/-- Isomorphism closure of `derivedFinitePresentationBounded X`. -/
instance instIsClosedUnderIsomorphismsDerivedFinitePresentationBounded :
    (derivedFinitePresentationBounded X).IsClosedUnderIsomorphisms :=
  instIsClosedUnderIsomorphismsCohomologicalBounded (C := X.Modules) _

/-- `derivedFinitePresentation X` contains `0` in `DerivedCategory X.Modules`. -/
instance instContainsZeroDerivedFinitePresentation : (derivedFinitePresentation X).ContainsZero :=
  instContainsZeroCohomological (C := X.Modules) _

/-- `derivedFinitePresentation X` is stable under all integer shifts `⟦k⟧` (`k : ℤ`). -/
instance instIsStableUnderShiftDerivedFinitePresentation :
    (derivedFinitePresentation X).IsStableUnderShift ℤ :=
  instIsStableUnderShiftCohomological (C := X.Modules) _

/-- Characterization of `derivedFinitePresentation X` on objects `Q.obj K`. -/
@[grind =] theorem derivedFinitePresentation_Q_obj_iff (K : CochainComplex X.Modules ℤ) :
    derivedFinitePresentation X (Q.obj K) ↔
      ∀ n : ℤ, (K.homology n).IsFinitePresentation :=
  cohomological_Q_obj_iff (C := X.Modules) _ K

/-- Shift invariance of `derivedFinitePresentation X`. -/
@[simp, grind =] theorem derivedFinitePresentation_shift_iff (K) (k : ℤ) :
    derivedFinitePresentation X (K⟦k⟧) ↔ derivedFinitePresentation X K :=
  cohomological_shift_iff (C := X.Modules) _ K k

/-- Shift invariance of `derivedFinitePresentationPlus X`. -/
@[grind =] theorem derivedFinitePresentationPlus_shift_iff (K) (k : ℤ) :
    derivedFinitePresentationPlus X (K⟦k⟧) ↔ derivedFinitePresentationPlus X K :=
  cohomologicalPlus_shift_iff (C := X.Modules) _ K k

/-- Shift invariance of `derivedFinitePresentationMinus X`. -/
@[grind =] theorem derivedFinitePresentationMinus_shift_iff (K) (k : ℤ) :
    derivedFinitePresentationMinus X (K⟦k⟧) ↔ derivedFinitePresentationMinus X K :=
  cohomologicalMinus_shift_iff (C := X.Modules) _ K k

/-- Shift invariance of `derivedFinitePresentationBounded X`. -/
@[grind =] theorem derivedFinitePresentationBounded_shift_iff (K) (k : ℤ) :
    derivedFinitePresentationBounded X (K⟦k⟧) ↔ derivedFinitePresentationBounded X K :=
  cohomologicalBounded_shift_iff (C := X.Modules) _ K k

/-- **Single-complex criterion for `D_fp(X)`**. -/
@[simp, grind =] theorem derivedFinitePresentation_singleFunctor_obj_iff (n : ℤ) (M : X.Modules) :
    derivedFinitePresentation X ((singleFunctor X.Modules n).obj M) ↔ M.IsFinitePresentation :=
  cohomological_singleFunctor_obj_iff (C := X.Modules) _ n M

/-- **Bounded single-complex criterion for `Dᵇ_fp(X)`**. -/
@[grind =] theorem derivedFinitePresentationBounded_singleFunctor_obj_iff (n : ℤ) (M : X.Modules) :
    derivedFinitePresentationBounded X ((singleFunctor X.Modules n).obj M) ↔
      M.IsFinitePresentation :=
  cohomologicalBounded_singleFunctor_obj_iff (C := X.Modules) _ n M

/-- Inclusion `D_fp(X) ≤ D_qc(X)` on any scheme `X`. -/
theorem derivedFinitePresentation_le_derivedQuasicoherent :
    derivedFinitePresentation X ≤ derivedQuasicoherent X :=
  cohomological_mono (isFinitePresentation_le_isQuasicoherent X)

/-- Inclusion `D⁺_fp(X) ≤ D⁺_qc(X)` on any scheme `X`. -/
theorem derivedFinitePresentationPlus_le_derivedQuasicoherentPlus :
    derivedFinitePresentationPlus X ≤ derivedQuasicoherentPlus X :=
  cohomologicalPlus_mono (isFinitePresentation_le_isQuasicoherent X)

/-- Inclusion `D⁻_fp(X) ≤ D⁻_qc(X)` on any scheme `X`. -/
theorem derivedFinitePresentationMinus_le_derivedQuasicoherentMinus :
    derivedFinitePresentationMinus X ≤ derivedQuasicoherentMinus X :=
  cohomologicalMinus_mono (isFinitePresentation_le_isQuasicoherent X)

/-- Inclusion `Dᵇ_fp(X) ≤ Dᵇ_qc(X)` on any scheme `X`. -/
theorem derivedFinitePresentationBounded_le_derivedQuasicoherentBounded :
    derivedFinitePresentationBounded X ≤ derivedQuasicoherentBounded X :=
  cohomologicalBounded_mono (isFinitePresentation_le_isQuasicoherent X)
section OpenRestriction
variable {X} {U : Scheme.{u}} [HasDerivedCategory.{w'} U.Modules] (j : U ⟶ X) [IsOpenImmersion j]
/-- Derived open-immersion restriction preserves `derivedFinitePresentation`. -/
theorem derivedFinitePresentation_restrictFunctor {K : DerivedCategory X.Modules}
    (hK : derivedFinitePresentation X K) :
    derivedFinitePresentation U ((restrictFunctor j).mapDerivedCategory.obj K) :=
  @cohomological_mapDerivedCategory X.Modules _ _ _ U.Modules _ _ _
    (restrictFunctor j) _ _ _ (SheafOfModules.isFinitePresentation X.ringCatSheaf)
    (SheafOfModules.isFinitePresentation U.ringCatSheaf)
    (instIsClosedUnderIsomorphismsIsFinitePresentationMod U)
    (fun M hM ↦ @isFinitePresentation_restrict _ _ j _ M hM) K hK

/-- Derived open-immersion restriction preserves `derivedFinitePresentationPlus`. -/
theorem derivedFinitePresentationPlus_restrictFunctor {K} (hK : derivedFinitePresentationPlus X K) :
    derivedFinitePresentationPlus U ((restrictFunctor j).mapDerivedCategory.obj K) :=
  ⟨derivedFinitePresentation_restrictFunctor j hK.1, plus_mapDerivedCategory _ hK.2⟩

/-- Derived open-immersion restriction preserves `derivedFinitePresentationMinus`. -/
theorem derivedFinitePresentationMinus_restrictFunctor {K}
    (hK : derivedFinitePresentationMinus X K) :
    derivedFinitePresentationMinus U ((restrictFunctor j).mapDerivedCategory.obj K) :=
  ⟨derivedFinitePresentation_restrictFunctor j hK.1, minus_mapDerivedCategory _ hK.2⟩

/-- Derived open-immersion restriction preserves `derivedFinitePresentationBounded`. -/
theorem derivedFinitePresentationBounded_restrictFunctor {K}
    (hK : derivedFinitePresentationBounded X K) :
    derivedFinitePresentationBounded U ((restrictFunctor j).mapDerivedCategory.obj K) :=
  ⟨derivedFinitePresentation_restrictFunctor j hK.1,
    (restrictFunctor j).bounded_mapDerivedCategory K hK.2⟩
end OpenRestriction
end DerivedFinitePresentationGeneralAPI
section LocallyNoetherianWeakSerre
/-- On `[IsLocallyNoetherian X]`, the ambient kernel of a morphism from a finitely presented
`𝒪_X`-module to a quasi-coherent `𝒪_X`-module is finitely presented. -/
instance isFinitePresentation_kernel_of_isFinitePresentation {X : Scheme.{u}}
    [IsLocallyNoetherian X] {M N : X.Modules} (f : M ⟶ N)
    [M.IsFinitePresentation] [N.IsQuasicoherent] :
    (kernel f).IsFinitePresentation := by
  have : M.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M
  have : M.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation M
  refine isFinitePresentation_of_isFinitePresentation_restrict _ (fun U : X.affineOpens ↦ U.1)
    (iSup_affineOpens_eq_top X) fun U ↦ ?_
  have hU := U.2; have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let R := restrictFunctor hU.fromSpec
  have : (R.obj M).IsQuasicoherent := isQuasicoherent_restrictFunctor _ _
  have : (R.obj N).IsQuasicoherent := isQuasicoherent_restrictFunctor _ _
  have : (R.obj M).IsFiniteType := isFiniteType_restrict hU.fromSpec M
  have : ((kernel f).restrict hU.fromSpec).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation (Spec Γ(X, U.1)).ringCatSheaf).prop_of_iso
      (PreservesKernel.iso R f).symm inferInstance
  exact (SheafOfModules.isFinitePresentation U.1.toScheme.ringCatSheaf).prop_of_iso
    (((restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app _).symm ≪≫
      (restrictFunctorCongr hU.isoSpec_hom_fromSpec).app _)
    (isFinitePresentation_restrict hU.isoSpec.hom ((kernel f).restrict hU.fromSpec))

/-- **Extension closure of coherent (`IsFinitePresentation`) sheaves on `[IsLocallyNoetherian X]`**:
in any short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` in `X.Modules`, if `F₁` and `F₃` are finitely
presented, then `F₂` is finitely presented. -/
theorem isFinitePresentation_X₂_of_shortExact {X : Scheme.{u}} [IsLocallyNoetherian X]
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₁ : S.X₁.IsFinitePresentation) (h₃ : S.X₃.IsFinitePresentation) :
    S.X₂.IsFinitePresentation := by
  have : S.X₁.IsFinitePresentation := h₁; have : S.X₃.IsFinitePresentation := h₃
  have hq₁ : S.X₁.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation S.X₁
  have hq₃ : S.X₃.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation S.X₃
  have : S.X₂.IsQuasicoherent := isQuasicoherent_X₂_of_shortExact hS hq₁ hq₃
  have : S.X₁.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation S.X₁
  have : S.X₃.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation S.X₃
  suffices S.X₂.IsFiniteType from
    (isPseudoCoherent_of_isLocallyNoetherian S.X₂).isFinitePresentation
  refine TauCeti.AlgebraicGeometry.isFiniteType_of_isFiniteType_restrict_affineOpens S.X₂ fun U ↦ ?_
  have hU := U.2; have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let R := CommRingCat.of Γ(X, U.1); let F := restrictFunctor hU.fromSpec
  have hSF : (S.map F).ShortExact := hS.map_of_exact F
  have : (S.map F).X₁.IsQuasicoherent := isQuasicoherent_restrictFunctor _ S.X₁
  have : (S.map F).X₂.IsQuasicoherent := isQuasicoherent_restrictFunctor _ S.X₂
  have : (S.map F).X₃.IsQuasicoherent := isQuasicoherent_restrictFunctor _ S.X₃
  have : (S.map F).X₁.IsFiniteType := isFiniteType_restrict hU.fromSpec S.X₁
  have : (S.map F).X₃.IsFiniteType := isFiniteType_restrict hU.fromSpec S.X₃
  let ΓF := moduleSpecΓFunctor (R := R)
  have hSΓ := TauCeti.AlgebraicGeometry.shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent hSF
  have hsurj : Function.Surjective (ΓF.map (S.map F).g).hom :=
    (ModuleCat.epi_iff_surjective _).1 hSΓ.epi_g
  have hex : Function.Exact (ΓF.map (S.map F).f).hom (ΓF.map (S.map F).g).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact ((S.map F).map ΓF)).1 hSΓ.exact
  have : Module.Finite R (ΓF.obj (S.map F).X₁) := finite_moduleSpecΓ (S.map F).X₁
  have : Module.Finite R (ΓF.obj (S.map F).X₃) := finite_moduleSpecΓ (S.map F).X₃
  have hfin₂ : Module.Finite R (ΓF.obj (S.map F).X₂) :=
    ⟨Submodule.fg_of_fg_map_of_fg_inf_ker (ΓF.map (S.map F).g).hom
      (by rw [Submodule.map_top, LinearMap.range_eq_top.2 hsurj]; exact Module.Finite.fg_top)
      (by rw [top_inf_eq, LinearMap.exact_iff.1 hex, ← Submodule.map_top]
          exact Submodule.FG.map (ΓF.map (S.map F).f).hom Module.Finite.fg_top)⟩
  have hft_tilde : (tilde (ΓF.obj (S.map F).X₂)).IsFiniteType :=
    @ModuleCat.isFiniteType_tilde R (ΓF.obj (S.map F).X₂) hfin₂
  have hiso : IsIso ((S.map F).X₂).fromTildeΓ := isIso_fromTildeΓ_of_isQuasicoherent (S.map F).X₂
  have : ((S.map F).X₂).IsFiniteType :=
    @SheafOfModules.IsFiniteType.of_iso _ _ _ _ _ _ (tilde (ΓF.obj (S.map F).X₂)) (S.map F).X₂
      (@asIso _ _ _ _ ((S.map F).X₂).fromTildeΓ hiso) hft_tilde
  exact SheafOfModules.IsFiniteType.of_iso (R := U.1.toScheme.ringCatSheaf)
    (M := ((S.map F).X₂).restrict hU.isoSpec.hom)
    (((restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app S.X₂).symm ≪≫
      (restrictFunctorCongr hU.isoSpec_hom_fromSpec).app S.X₂)

/-- Kernel closure of `SheafOfModules.isFinitePresentation X.ringCatSheaf` on `X.Modules`. -/
instance instIsClosedUnderKernelsIsFinitePresentationMod (X : Scheme.{u}) [IsLocallyNoetherian X] :
    ObjectProperty.IsClosedUnderKernels (C := X.Modules)
      (SheafOfModules.isFinitePresentation X.ringCatSheaf) where
  kernels_le := by
    rintro _ ⟨f, k, hk, hM, hN⟩; rename_i M N
    have : M.IsFinitePresentation := hM; have : N.IsFinitePresentation := hN
    have : N.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation N
    exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
      (limit.isoLimitCone ⟨k, hk⟩) (isFinitePresentation_kernel_of_isFinitePresentation f)

/-- Extension closure of `SheafOfModules.isFinitePresentation X.ringCatSheaf` on `X.Modules`. -/
instance instIsClosedUnderExtensionsIsFinitePresentationMod (X : Scheme.{u})
    [IsLocallyNoetherian X] : ObjectProperty.IsClosedUnderExtensions (C := X.Modules)
      (SheafOfModules.isFinitePresentation X.ringCatSheaf) :=
  ⟨isFinitePresentation_X₂_of_shortExact⟩

/-- **Weak Serre structure of `Coh(X) = FP(X)` on `X.Modules`** when `[IsLocallyNoetherian X]`. -/
instance instIsWeakSerreClassIsFinitePresentationMod (X : Scheme.{u}) [IsLocallyNoetherian X] :
    ObjectProperty.IsWeakSerreClass (C := X.Modules)
      (SheafOfModules.isFinitePresentation X.ringCatSheaf) where

/-- Retract stability of `SheafOfModules.isFinitePresentation X.ringCatSheaf` on `X.Modules`. -/
instance instIsStableUnderRetractsIsFinitePresentationMod (X : Scheme.{u}) [IsLocallyNoetherian X] :
    ObjectProperty.IsStableUnderRetracts (C := X.Modules)
      (SheafOfModules.isFinitePresentation X.ringCatSheaf) :=
  ObjectProperty.instIsStableUnderRetractsOfIsWeakSerreClass (C := X.Modules) _

/-- Kernel closure of `SheafOfModules.isFinitePresentation` on `SheafOfModules`. -/
instance instIsClosedUnderKernelsIsFinitePresentation (X : Scheme.{u}) [IsLocallyNoetherian X] :
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hM, hN⟩; rename_i M N; let M' : X.Modules := M; let N' : X.Modules := N
    have : M'.IsFinitePresentation := hM; have : N'.IsFinitePresentation := hN
    have : N'.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation N'
    exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
      (limit.isoLimitCone ⟨k, hk⟩)
      (isFinitePresentation_kernel_of_isFinitePresentation (M := M') (N := N') f)

/-- Extension closure of `SheafOfModules.isFinitePresentation` on `SheafOfModules`. -/
instance instIsClosedUnderExtensionsIsFinitePresentation (X : Scheme.{u}) [IsLocallyNoetherian X] :
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    let S_mod : ShortComplex X.Modules := ShortComplex.mk (C := X.Modules) S.f S.g S.zero
    have : Mono S.f := hS.mono_f
    exact isFinitePresentation_X₂_of_shortExact
      { exact := ShortComplex.exact_of_f_is_kernel S_mod hS.fIsKernel,
        mono_f := hS.mono_f, epi_g := hS.epi_g } h₁ h₃

/-- **Weak Serre structure of `Coh(X) = FP(X)` on `SheafOfModules`** (`[IsLocallyNoetherian X]`). -/
instance instIsWeakSerreClassIsFinitePresentation (X : Scheme.{u}) [IsLocallyNoetherian X] :
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).IsWeakSerreClass where
end LocallyNoetherianWeakSerre
section LocallyNoetherianDerivedCoherent
variable (X : Scheme.{u}) [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules]
/-- Triangulated structure of `derivedFinitePresentation X` (`D_coh(X)`). -/
instance instIsTriangulatedDerivedFinitePresentation :
    (derivedFinitePresentation X).IsTriangulated :=
  instIsTriangulatedCohomological (C := X.Modules) _

/-- Retract stability of `derivedFinitePresentation X` (`D_coh(X)`). -/
instance instIsStableUnderRetractsDerivedFinitePresentation :
    (derivedFinitePresentation X).IsStableUnderRetracts :=
  instIsStableUnderRetractsCohomological (C := X.Modules) _

/-- Induced `t`-structure on `derivedFinitePresentation X`. -/
instance instHasInducedTStructureDerivedFinitePresentation :
    (derivedFinitePresentation X).HasInducedTStructure TStructure.t :=
  instHasInducedTStructureCohomological (C := X.Modules) _

/-- Triangulated structure of `derivedFinitePresentationPlus X` (`D⁺_coh(X)`). -/
instance instIsTriangulatedDerivedFinitePresentationPlus :
    (derivedFinitePresentationPlus X).IsTriangulated :=
  instIsTriangulatedCohomologicalPlus (C := X.Modules) _

/-- Retract stability of `derivedFinitePresentationPlus X`. -/
instance instIsStableUnderRetractsDerivedFinitePresentationPlus :
    (derivedFinitePresentationPlus X).IsStableUnderRetracts :=
  instIsStableUnderRetractsCohomologicalPlus (C := X.Modules) _

/-- Induced `t`-structure on `derivedFinitePresentationPlus X`. -/
instance instHasInducedTStructureDerivedFinitePresentationPlus :
    (derivedFinitePresentationPlus X).HasInducedTStructure TStructure.t :=
  instHasInducedTStructureCohomologicalPlus (C := X.Modules) _

/-- Triangulated structure of `derivedFinitePresentationMinus X` (`D⁻_coh(X)`). -/
instance instIsTriangulatedDerivedFinitePresentationMinus :
    (derivedFinitePresentationMinus X).IsTriangulated :=
  instIsTriangulatedCohomologicalMinus (C := X.Modules) _

/-- Retract stability of `derivedFinitePresentationMinus X`. -/
instance instIsStableUnderRetractsDerivedFinitePresentationMinus :
    (derivedFinitePresentationMinus X).IsStableUnderRetracts :=
  instIsStableUnderRetractsCohomologicalMinus (C := X.Modules) _

/-- Induced `t`-structure on `derivedFinitePresentationMinus X`. -/
instance instHasInducedTStructureDerivedFinitePresentationMinus :
    (derivedFinitePresentationMinus X).HasInducedTStructure TStructure.t :=
  instHasInducedTStructureCohomologicalMinus (C := X.Modules) _

/-- Triangulated structure of `derivedFinitePresentationBounded X` (`Dᵇ_coh(X)`). -/
instance instIsTriangulatedDerivedFinitePresentationBounded :
    (derivedFinitePresentationBounded X).IsTriangulated :=
  instIsTriangulatedCohomologicalBounded (C := X.Modules) _

/-- Retract stability of `derivedFinitePresentationBounded X` (`Dᵇ_coh(X)`). -/
instance instIsStableUnderRetractsDerivedFinitePresentationBounded :
    (derivedFinitePresentationBounded X).IsStableUnderRetracts :=
  instIsStableUnderRetractsCohomologicalBounded (C := X.Modules) _

/-- Induced `t`-structure on `derivedFinitePresentationBounded X`. -/
instance instHasInducedTStructureDerivedFinitePresentationBounded :
    (derivedFinitePresentationBounded X).HasInducedTStructure TStructure.t :=
  instHasInducedTStructureCohomologicalBounded (C := X.Modules) _
variable {X}
/-- Canonical lower truncation `τ_{≤ m}` preserves `derivedFinitePresentation X`. -/
theorem derivedFinitePresentation_truncLE {K} (hK : derivedFinitePresentation X K) (m : ℤ) :
    derivedFinitePresentation X ((TStructure.t.truncLE m).obj K) :=
  cohomological_truncLE (C := X.Modules) _ hK m

/-- Canonical upper truncation `τ_{≥ m}` preserves `derivedFinitePresentation X`. -/
theorem derivedFinitePresentation_truncGE {K} (hK : derivedFinitePresentation X K) (m : ℤ) :
    derivedFinitePresentation X ((TStructure.t.truncGE m).obj K) :=
  cohomological_truncGE (C := X.Modules) _ hK m

/-- Canonical lower truncation `τ_{≤ m}` preserves `derivedFinitePresentationPlus X`. -/
theorem derivedFinitePresentationPlus_truncLE {K} (hK : derivedFinitePresentationPlus X K) (m : ℤ) :
    derivedFinitePresentationPlus X ((TStructure.t.truncLE m).obj K) :=
  cohomologicalPlus_truncLE (C := X.Modules) _ hK m

/-- Canonical upper truncation `τ_{≥ m}` preserves `derivedFinitePresentationPlus X`. -/
theorem derivedFinitePresentationPlus_truncGE {K} (hK : derivedFinitePresentationPlus X K) (m : ℤ) :
    derivedFinitePresentationPlus X ((TStructure.t.truncGE m).obj K) :=
  cohomologicalPlus_truncGE (C := X.Modules) _ hK m

/-- Canonical lower truncation `τ_{≤ m}` preserves `derivedFinitePresentationMinus X`. -/
theorem derivedFinitePresentationMinus_truncLE {K} (hK : derivedFinitePresentationMinus X K)
    (m : ℤ) : derivedFinitePresentationMinus X ((TStructure.t.truncLE m).obj K) :=
  cohomologicalMinus_truncLE (C := X.Modules) _ hK m

/-- Canonical upper truncation `τ_{≥ m}` preserves `derivedFinitePresentationMinus X`. -/
theorem derivedFinitePresentationMinus_truncGE {K} (hK : derivedFinitePresentationMinus X K)
    (m : ℤ) : derivedFinitePresentationMinus X ((TStructure.t.truncGE m).obj K) :=
  cohomologicalMinus_truncGE (C := X.Modules) _ hK m

/-- Canonical lower truncation `τ_{≤ m}` preserves `derivedFinitePresentationBounded X`. -/
theorem derivedFinitePresentationBounded_truncLE {K} (hK : derivedFinitePresentationBounded X K)
    (m : ℤ) : derivedFinitePresentationBounded X ((TStructure.t.truncLE m).obj K) :=
  cohomologicalBounded_truncLE (C := X.Modules) _ hK m

/-- Canonical upper truncation `τ_{≥ m}` preserves `derivedFinitePresentationBounded X`. -/
theorem derivedFinitePresentationBounded_truncGE {K} (hK : derivedFinitePresentationBounded X K)
    (m : ℤ) : derivedFinitePresentationBounded X ((TStructure.t.truncGE m).obj K) :=
  cohomologicalBounded_truncGE (C := X.Modules) _ hK m

/-- Cochain complexes of finitely presented sheaves project to `derivedFinitePresentation X`. -/
theorem derivedFinitePresentation_Q_obj_of_forall_X (K : CochainComplex X.Modules ℤ)
    (hK : ∀ n : ℤ, (K.X n).IsFinitePresentation) : derivedFinitePresentation X (Q.obj K) :=
  cohomological_Q_obj_of_forall_X (C := X.Modules) _ K hK

/-- **Bounded complexes of finitely presented sheaves lie in `Dᵇ_coh(X)`**. -/
theorem derivedFinitePresentationBounded_Q_obj (K : CochainComplex X.Modules ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] (hK : ∀ n : ℤ, (K.X n).IsFinitePresentation) :
    derivedFinitePresentationBounded X (Q.obj K) :=
  cohomologicalBounded_Q_obj_of_isStrictlyGE_of_isStrictlyLE (C := X.Modules) _ K a b hK
end LocallyNoetherianDerivedCoherent
section SpecIntWitnesses
private lemma not_finite_int_rat : ¬ Module.Finite ℤ ℚ := by
  rintro ⟨s, hs⟩; classical
  let D : ℕ := ∏ x ∈ s, x.den
  have hD_pos : 0 < D := Finset.prod_pos fun x _ ↦ x.den_pos
  have hmem : ((2 * D : ℕ) : ℚ)⁻¹ ∈ (⊤ : Submodule ℤ ℚ) := trivial
  rw [← hs] at hmem
  have hmul : ∀ q ∈ Submodule.span ℤ (s : Set ℚ), ∃ z : ℤ, q * (D : ℚ) = z := by
    intro q hq; refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hq
    · intro x hx; obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun y : ℚ ↦ y.den) hx
      exact ⟨x.num * k, by
        calc x * (D : ℚ) = x * (x.den : ℚ) * (k : ℚ) := by push_cast [D, hk]; ring
          _ = ((x.num * (k : ℤ) : ℤ) : ℚ) := by rw [Rat.mul_den_eq_num]; push_cast; ring⟩
    · rintro x y - - ⟨zx, hzx⟩ ⟨zy, hzy⟩; exact ⟨zx + zy, by rw [add_mul, hzx, hzy, Int.cast_add]⟩
    · rintro n x - ⟨zx, hzx⟩; exact ⟨n * zx, by rw [zsmul_eq_mul, mul_assoc, hzx, Int.cast_mul]⟩
  obtain ⟨z, hz⟩ := hmul _ hmem
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hD_pos.ne'
  have hhalf : (2 : ℚ)⁻¹ = z := by
    calc (2 : ℚ)⁻¹ = ((2 * D : ℕ) : ℚ)⁻¹ * (D : ℚ) := by push_cast; field_simp
      _ = z := hz
  have h2z : (1 : ℚ) = 2 * (z : ℚ) := by
    have := congrArg ((2 : ℚ) * ·) hhalf; norm_num at this; exact this
  have h2z_int : (1 : ℤ) = 2 * z := by exact_mod_cast h2z
  lia

private lemma not_isZero_singleFunctor_tilde (R : CommRingCat.{u}) (M : ModuleCat.{u} R)
    [Nontrivial M] [HasDerivedCategory.{w} (Spec R).Modules] :
    ¬ IsZero ((singleFunctor (Spec R).Modules 0).obj (tilde M)) := by
  intro hz
  have hid_sh : (𝟙 (tilde M) : (tilde M : (Spec R).Modules) ⟶ tilde M) = 0 :=
    (singleFunctor (Spec R).Modules 0).map_injective
      ((CategoryTheory.Functor.map_id _ _).trans
        ((hz.eq_of_src _ _).trans (CategoryTheory.Functor.map_zero _ _ _).symm))
  let ΓF := moduleSpecΓFunctor (R := R)
  have : ΓF.Additive := ΓF.additive_of_preserves_binary_products
  have hid_Γ : (𝟙 (ΓF.obj (tilde M)) : ΓF.obj (tilde M) ⟶ ΓF.obj (tilde M)) = 0 := by
    rw [← ΓF.map_id, hid_sh, ΓF.map_zero]
  let e : M ≅ ΓF.obj (tilde M) := (tilde.toTildeΓNatIso (R := R)).app M
  have hid_M : (𝟙 M : M ⟶ M) = 0 := by
    rw [← e.hom_inv_id, ← Category.id_comp e.inv, hid_Γ, zero_comp, comp_zero]
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  exact hx (by simpa using ConcreteCategory.congr_hom hid_M x)

/-- The associated sheaf `ℚ~` on `Spec (.of ℤ)` is quasi-coherent but not finitely presented. -/
theorem not_isFinitePresentation_tilde_rat_spec_int :
    ¬ (tilde (ModuleCat.of (CommRingCat.of ℤ) ℚ)).IsFinitePresentation := by
  rw [ModuleCat.isFinitePresentation_tilde_iff]; intro hfp
  exact not_finite_int_rat (inferInstanceAs (Module.Finite ℤ (ModuleCat.of (CommRingCat.of ℤ) ℚ)))
section WithDerivedCategory
variable [HasDerivedCategory.{w} (Spec (CommRingCat.of ℤ)).Modules]
/-- `(ℤ~)[0]` belongs to `derivedFinitePresentationBounded (Spec (.of ℤ))` and is nonzero. -/
theorem derivedFinitePresentationBounded_singleFunctor_tilde_int_spec_int :
    derivedFinitePresentationBounded (Spec (CommRingCat.of ℤ))
      ((singleFunctor (Spec (CommRingCat.of ℤ)).Modules 0).obj
        (tilde (ModuleCat.of (CommRingCat.of ℤ) ℤ))) ∧
    ¬ IsZero ((singleFunctor (Spec (CommRingCat.of ℤ)).Modules 0).obj
      (tilde (ModuleCat.of (CommRingCat.of ℤ) ℤ))) :=
  ⟨(derivedFinitePresentationBounded_singleFunctor_obj_iff _ 0 _).2 inferInstance,
    not_isZero_singleFunctor_tilde (.of ℤ) (ModuleCat.of (CommRingCat.of ℤ) ℤ)⟩

/-- `(ℚ~)[0]` is in `derivedQuasicoherentBounded (Spec (.of ℤ))`, nonzero, and not in `D_fp`. -/
theorem derivedQuasicoherentBounded_not_derivedFinitePresentation_tilde_rat_spec_int :
    derivedQuasicoherentBounded (Spec (CommRingCat.of ℤ))
      ((singleFunctor (Spec (CommRingCat.of ℤ)).Modules 0).obj
        (tilde (ModuleCat.of (CommRingCat.of ℤ) ℚ))) ∧
    ¬ IsZero ((singleFunctor (Spec (CommRingCat.of ℤ)).Modules 0).obj
      (tilde (ModuleCat.of (CommRingCat.of ℤ) ℚ))) ∧
    ¬ derivedFinitePresentation (Spec (CommRingCat.of ℤ))
      ((singleFunctor (Spec (CommRingCat.of ℤ)).Modules 0).obj
        (tilde (ModuleCat.of (CommRingCat.of ℤ) ℚ))) :=
  ⟨(derivedQuasicoherentBounded_singleFunctor_obj_iff _ 0 _).2 inferInstance,
    not_isZero_singleFunctor_tilde (.of ℤ) (ModuleCat.of (CommRingCat.of ℤ) ℚ), fun h ↦
      not_isFinitePresentation_tilde_rat_spec_int
        ((derivedFinitePresentation_singleFunctor_obj_iff _ 0 _).1 h)⟩

/-- **Separation witness on `Spec (.of ℤ)`**: `IsLocallyNoetherian (Spec (.of ℤ))` with nonzero
`(ℤ~)[0] ∈ Dᵇ_fp` and nonzero `(ℚ~)[0] ∈ Dᵇ_qc \ D_fp`. -/
theorem derivedFinitePresentation_spec_int_separation_witness :
    IsLocallyNoetherian (Spec (CommRingCat.of ℤ)) ∧
      (∃ K : DerivedCategory (Spec (CommRingCat.of ℤ)).Modules,
        derivedFinitePresentationBounded (Spec (CommRingCat.of ℤ)) K ∧ ¬ IsZero K) ∧
      (∃ L : DerivedCategory (Spec (CommRingCat.of ℤ)).Modules,
        derivedQuasicoherentBounded (Spec (CommRingCat.of ℤ)) L ∧ ¬ IsZero L ∧
        ¬ derivedFinitePresentation (Spec (CommRingCat.of ℤ)) L) :=
  ⟨inferInstance,
    ⟨_, derivedFinitePresentationBounded_singleFunctor_tilde_int_spec_int⟩,
    ⟨_, derivedQuasicoherentBounded_not_derivedFinitePresentation_tilde_rat_spec_int⟩⟩
end WithDerivedCategory
end SpecIntWitnesses
end AlgebraicGeometry.Scheme.Modules
