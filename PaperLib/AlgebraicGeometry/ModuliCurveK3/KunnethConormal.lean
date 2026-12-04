module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.TwoChartKunneth
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
public import TauCeti.AlgebraicGeometry.Curves.AffineCover
public import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Künneth Euler Characteristics and the Global Diagonal Conormal Isomorphism

This module establishes the three characteristic-free geometric ingredients needed to compute
Euler characteristics on finite Cartesian powers of a connected smooth proper curve $C / k$:

1. Line-bundle-class wrappers `HasFiniteCohomClass` and `eulerCharClass` together with the
   effective Cartier divisor twist short-exact-sequence recursion
   `hasFiniteCohomClass_iff_and_eulerCharClass_mul_ideal`.
2. Künneth product formula `hasFiniteCohomClass_and_eulerCharClass_boxTensor` for
   $p_1^* a \otimes p_2^* b$ on $X 	imes_k C$, proved from `TwoChartKunneth` via effective
   Cartier twists and triviality of line bundles on finite $k$-schemes.
3. The global conormal isomorphism $\Omega_{X/k} \cong \Delta^* \mathcal{I}_\Delta$ for any
   separated $k$-scheme $X$ (`diagonalConormalIso`), identifying the diagonal self-restriction
   $\Delta^* [\mathcal{I}_\Delta] = [\Omega_{C/k}]$.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct BigOperators

namespace AlgebraicGeometry

universe u

/-! ### 1. Line-Bundle-Class Cohomology and Effective Cartier Twists -/

section LineBundleClassCohom

variable (k : Type u) [Field k] {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))]

/-- Whether every representative of a line-bundle class `a` on a `k`-scheme `X` has finite
eventually vanishing cohomology. -/
def HasFiniteCohomClass (a : LineBundleClass X) : Prop :=
  LineBundleClass.lift (fun L ↦ HasFiniteCohom k X L.obj)
    (fun _ _ ⟨e⟩ ↦ propext ⟨HasFiniteCohom.of_iso k e, HasFiniteCohom.of_iso k e.symm⟩) a

/-- The total Euler characteristic of a line-bundle class `a` on a `k`-scheme `X`. -/
def eulerCharClass (a : LineBundleClass X) : ℤ :=
  LineBundleClass.lift (fun L ↦ eulerChar k L.obj)
    (fun _ _ ⟨e⟩ ↦ eulerChar_congr k e) a

@[simp]
theorem hasFiniteCohomClass_mk (L : InvertibleSheaf X) :
    HasFiniteCohomClass k (LineBundleClass.mk L) ↔ HasFiniteCohom k X L.obj := by
  simp [HasFiniteCohomClass]

@[simp]
theorem eulerCharClass_mk (L : InvertibleSheaf X) :
    eulerCharClass k (LineBundleClass.mk L) = eulerChar k L.obj := by
  simp [eulerCharClass]

@[simp]
theorem hasFiniteCohomClass_one :
    HasFiniteCohomClass k (1 : LineBundleClass X) ↔ HasFiniteCohom k X (𝟙_ X.Modules) := by
  rw [← LineBundleClass.mk_trivial, hasFiniteCohomClass_mk]
  exact ⟨HasFiniteCohom.of_iso k (InvertibleSheaf.trivialObjIsoUnit X),
    HasFiniteCohom.of_iso k (InvertibleSheaf.trivialObjIsoUnit X).symm⟩

@[simp]
theorem eulerCharClass_one :
    eulerCharClass k (1 : LineBundleClass X) = eulerChar k (𝟙_ X.Modules) := by
  rw [← LineBundleClass.mk_trivial, eulerCharClass_mk]
  exact eulerChar_congr k (InvertibleSheaf.trivialObjIsoUnit X)

/-- Pulling back a line-bundle class along an isomorphism over `Spec k` preserves
`HasFiniteCohomClass` and `eulerCharClass`. -/
theorem hasFiniteCohomClass_and_eulerCharClass_iso {Y : Scheme.{u}}
    [Scheme.Over Y (Spec (.of k))] (f : Y ⟶ X) [IsIso f] [Scheme.Hom.IsOver f (Spec (.of k))]
    (a : LineBundleClass X) :
    (HasFiniteCohomClass k (LineBundleClass.pullback f a) ↔ HasFiniteCohomClass k a) ∧
      (HasFiniteCohomClass k a →
        eulerCharClass k (LineBundleClass.pullback f a) = eulerCharClass k a) := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  rw [LineBundleClass.pullback_mk, hasFiniteCohomClass_mk, hasFiniteCohomClass_mk,
    eulerCharClass_mk, eulerCharClass_mk]
  let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hE : E.obj = L.obj := rfl
  let u : 𝟙_ X.Modules ⟶ (pushforward f).obj (𝟙_ Y.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have hu : IsIso u := by
    refine Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun U ↦ ?_
    have hbij : Function.Bijective (u.app U) :=
      (ConcreteCategory.bijective_of_isIso (f.app U))
    exact (ConcreteCategory.isIso_iff_bijective (u.app U)).mpr hbij
  let eiso : L.obj ≅ (pushforward f).obj ((InvertibleSheaf.pullback f).obj L).obj :=
    (ρ_ L.obj).symm ≪≫ (MonoidalCategory.whiskerLeftIso L.obj (asIso u)) ≪≫
      FiniteLocallyFreeSheaf.tensorPushforwardUnitIso f E ≪≫
      (pushforward f).mapIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E))
  have hiff : HasFiniteCohom k X ((pushforward f).obj ((InvertibleSheaf.pullback f).obj L).obj) ↔
      HasFiniteCohom k Y ((InvertibleSheaf.pullback f).obj L).obj :=
    hasFiniteCohom_pushforward_iff_of_isClosedImmersion k f _
  refine ⟨⟨fun h ↦ HasFiniteCohom.of_iso k eiso.symm (hiff.mpr h),
      fun h ↦ hiff.mp (HasFiniteCohom.of_iso k eiso h)⟩, fun h ↦ ?_⟩
  have hY : HasFiniteCohom k Y ((InvertibleSheaf.pullback f).obj L).obj :=
    hiff.mp (HasFiniteCohom.of_iso k eiso h)
  rw [← eulerChar_pushforward_of_isClosedImmersion k f _ hY]
  exact (eulerChar_congr k eiso).symm

/-- Twisting a line-bundle class by the ideal sheaf of an effective Cartier divisor preserves
`HasFiniteCohomClass` (in both directions) whenever the restriction to the divisor has finite
cohomology, and subtracts the Euler characteristic of the restriction. -/
theorem hasFiniteCohomClass_iff_and_eulerCharClass_mul_ideal {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (a : LineBundleClass X)
    (hsub : HasFiniteCohomClass k (LineBundleClass.pullback I.subschemeι a)) :
    (HasFiniteCohomClass k (a * LineBundleClass.mk hI.toInvertibleSheaf) ↔
        HasFiniteCohomClass k a) ∧
      (HasFiniteCohomClass k a →
        eulerCharClass k (a * LineBundleClass.mk hI.toInvertibleSheaf) =
          eulerCharClass k a - eulerCharClass k (LineBundleClass.pullback I.subschemeι a)) := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  rw [LineBundleClass.pullback_mk, hasFiniteCohomClass_mk] at hsub
  rw [← LineBundleClass.mk_tensorProduct, hasFiniteCohomClass_mk, hasFiniteCohomClass_mk,
    eulerCharClass_mk, eulerCharClass_mk, LineBundleClass.pullback_mk, eulerCharClass_mk]
  let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hE : E.obj = L.obj := ObjectProperty.ιOfLE_obj_obj _ L
  let S : ShortComplex X.Modules :=
    (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft E.obj)
  have hS : S.ShortExact := I.shortExact_tensor_toPushforwardSubscheme E.obj
  let e1 : S.X₁ ≅ (InvertibleSheaf.tensorProduct L hI.toInvertibleSheaf).obj :=
    (eqToIso ((congrArg (· ⊗ I.sheaf) hE).trans
      (congrArg (L.obj ⊗ ·) hI.toInvertibleSheaf_obj.symm))) ≪≫
      (InvertibleSheaf.tensorProductObjIso L hI.toInvertibleSheaf).symm
  let e2 : S.X₂ ≅ L.obj :=
    (eqToIso ((congrArg (· ⊗ _) hE).trans
      (congrArg (L.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm))) ≪≫ ρ_ L.obj
  let e3 : S.X₃ ≅
      (pushforward I.subschemeι).obj ((InvertibleSheaf.pullback I.subschemeι).obj L).obj :=
    (eqToIso (congrArg (E.obj ⊗ (pushforward I.subschemeι).obj ·)
      (TauCeti.SheafOfModules.tensorUnit_eq I.subscheme.sheaf).symm)) ≪≫
      FiniteLocallyFreeSheaf.tensorPushforwardUnitIso I.subschemeι E ≪≫
      (pushforward I.subschemeι).mapIso
        (eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj I.subschemeι E).trans
          (by rw [hE, InvertibleSheaf.pullback_obj_obj])))
  have h3 : HasFiniteCohom k X S.X₃ :=
    HasFiniteCohom.of_iso k e3.symm
      ((hasFiniteCohom_pushforward_iff_of_isClosedImmersion k I.subschemeι _).mpr hsub)
  refine ⟨⟨fun h1 ↦ HasFiniteCohom.of_iso k e2
      (HasFiniteCohom.of_shortExact_mid k hS (HasFiniteCohom.of_iso k e1.symm h1) h3),
    fun h2 ↦ HasFiniteCohom.of_iso k e1
      (HasFiniteCohom.of_shortExact_left k hS (HasFiniteCohom.of_iso k e2.symm h2) h3)⟩,
    fun h2 ↦ ?_⟩
  have h2' : HasFiniteCohom k X S.X₂ := HasFiniteCohom.of_iso k e2.symm h2
  have h1' : HasFiniteCohom k X S.X₁ := HasFiniteCohom.of_shortExact_left k hS h2' h3
  have hex := eulerChar_shortExact k hS h1' h2' h3
  have he1 : eulerChar k S.X₁ =
      eulerChar k (InvertibleSheaf.tensorProduct L hI.toInvertibleSheaf).obj :=
    eulerChar_congr k e1
  have he2 : eulerChar k S.X₂ = eulerChar k L.obj := eulerChar_congr k e2
  have he3 : eulerChar k S.X₃ =
      eulerChar k ((InvertibleSheaf.pullback I.subschemeι).obj L).obj :=
    (eulerChar_congr k e3).trans
      (eulerChar_pushforward_of_isClosedImmersion k I.subschemeι _ hsub)
  linarith

/-- Version of `hasFiniteCohomClass_iff_and_eulerCharClass_mul_ideal` for a closed immersion `j`
whose kernel ideal sheaf is effective Cartier. -/
theorem hasFiniteCohomClass_iff_and_eulerCharClass_mul_ker {Y : Scheme.{u}}
    [Scheme.Over Y (Spec (.of k))] (j : Y ⟶ X) [IsClosedImmersion j]
    [Scheme.Hom.IsOver j (Spec (.of k))] (hj : j.ker.IsEffectiveCartier)
    (a : LineBundleClass X) (hsub : HasFiniteCohomClass k (LineBundleClass.pullback j a)) :
    (HasFiniteCohomClass k (a * LineBundleClass.mk hj.toInvertibleSheaf) ↔
        HasFiniteCohomClass k a) ∧
      (HasFiniteCohomClass k a →
        eulerCharClass k (a * LineBundleClass.mk hj.toInvertibleSheaf) =
          eulerCharClass k a - eulerCharClass k (LineBundleClass.pullback j a)) := by
  let e : j.ker.subscheme ⟶ Y := IsClosedImmersion.lift j j.ker.subschemeι j.ker.ker_subschemeι.ge
  have hefac : e ≫ j = j.ker.subschemeι :=
    IsClosedImmersion.lift_fac j j.ker.subschemeι j.ker.ker_subschemeι.ge
  have _ : IsIso e := IsClosedImmersion.isIso_lift j j.ker.subschemeι j.ker.ker_subschemeι.symm
  have _ : Scheme.Hom.IsOver e (Spec (.of k)) := ⟨by
    rw [← comp_over j (Spec (.of k)), ← Category.assoc, hefac,
      comp_over j.ker.subschemeι (Spec (.of k))]⟩
  have hpb : LineBundleClass.pullback j.ker.subschemeι a =
      LineBundleClass.pullback e (LineBundleClass.pullback j a) := by
    rw [← hefac, ← LineBundleClass.pullback_comp]
  have ⟨hisoIff, hisoChi⟩ :=
    hasFiniteCohomClass_and_eulerCharClass_iso k e (LineBundleClass.pullback j a)
  have hsub' : HasFiniteCohomClass k (LineBundleClass.pullback j.ker.subschemeι a) := by
    rw [hpb]
    exact hisoIff.mpr hsub
  have ⟨hiff, hchi⟩ := hasFiniteCohomClass_iff_and_eulerCharClass_mul_ideal k hj a hsub'
  refine ⟨hiff, fun ha ↦ ?_⟩
  rw [hchi ha, hpb, hisoChi hsub]

end LineBundleClassCohom

/-! ### 2. Smooth Proper Curves and Künneth Product Formula -/

section CurveKunneth

variable (k : Type u) [Field k]

/-- On a finite `k`-scheme, every line-bundle class is trivial. -/
private lemma lineBundleClass_eq_one_of_isFinite {D : Scheme.{u}} [Scheme.Over D (Spec (.of k))]
    [IsFinite (D ↘ Spec (.of k))] (b : LineBundleClass D) : b = 1 := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective b
  obtain ⟨e⟩ := FiniteLocallyFreeSheaf.FixedRank.nonempty_iso_free_of_isFinite k
    ((InvertibleSheaf.toFixedRankOne D).obj L)
  have hLobj : ((InvertibleSheaf.toFixedRankOne D).obj L).obj.obj = L.obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj D L]
    exact ObjectProperty.ιOfLE_obj_obj _ L
  have hFobj : (FiniteLocallyFreeSheaf.FixedRank.free D 1).obj.obj =
      (SheafOfModules.free (R := D.ringCatSheaf) (ULift.{u} (Fin 1)) : D.Modules) := by
    rw [FiniteLocallyFreeSheaf.FixedRank.free_obj, FiniteLocallyFreeSheaf.free_obj]
  have hL : L.obj ≅ 𝟙_ D.Modules :=
    (eqToIso hLobj.symm) ≪≫
      ((Scheme.Modules.isFiniteLocallyFree D).ι.mapIso
        ((FiniteLocallyFreeSheaf.isConstantRank D 1).ι.mapIso e)) ≪≫
      (eqToIso hFobj) ≪≫
      coproductUniqueIso (fun _ : ULift.{u} (Fin 1) ↦ SheafOfModules.unit D.ringCatSheaf) ≪≫
      eqToIso (TauCeti.SheafOfModules.tensorUnit_eq D.sheaf).symm
  exact LineBundleClass.mk_eq_one_iff.mpr ⟨hL⟩

/-- A scheme finite over `Spec k` has finite cohomology concentrated in degree `0`, with Euler
characteristic equal to its rank over `Spec k`. -/
theorem hasFiniteCohom_and_eulerChar_of_isFinite {D : Scheme.{u}}
    [Scheme.Over D (Spec (.of k))] [IsFinite (D ↘ Spec (.of k))] (s : Spec (.of k)) :
    HasFiniteCohom k D (𝟙_ D.Modules) ∧
      eulerChar k (𝟙_ D.Modules) = ((D ↘ Spec (.of k)).finrank s : ℤ) := by
  have _ : IsAffine D := isAffine_of_isAffineHom (D ↘ Spec (.of k))
  let _ : Algebra k Γ(D, ⊤) := (baseRingToGlobalSections k D).toAlgebra
  have halg : algebraMap k Γ(D, ⊤) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (D ↘ Spec (.of k)).appTop).hom :=
    RingHom.ext fun r ↦ baseRingToGlobalSections_apply k D r
  have hfinTop : Module.Finite k Γ(𝟙_ D.Modules, ⊤) :=
    (D ↘ Spec (.of k)).moduleFinite_appTop halg
  have hvan : ∀ q : ℕ, 1 ≤ q → Subsingleton (Cohomology (𝟙_ D.Modules) q) := fun q hq ↦ by
    cases q with
    | zero => omega
    | succ q => exact subsingleton_cohomology_succ_of_isAffine (𝟙_ D.Modules) q
  have hfin0 : FiniteDimensional k (Cohomology (𝟙_ D.Modules) 0) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k D (𝟙_ D.Modules)).symm
  have hfinD : HasFiniteCohom k D (𝟙_ D.Modules) := by
    refine ⟨fun q ↦ ?_, 1, hvan⟩
    cases q with
    | zero => exact hfin0
    | succ q =>
      have := hvan (q + 1) (by omega)
      infer_instance
  refine ⟨hfinD, ?_⟩
  rw [eulerChar_eq_eulerCharBelow_of_vanish k hvan, eulerCharBelow_succ, eulerCharBelow_zero,
    zero_add, pow_zero, one_mul,
    (cohomologyZeroBaseLinearEquiv k D (𝟙_ D.Modules)).finrank_eq]
  exact congrArg (Nat.cast (R := ℤ))
    ((D ↘ Spec (.of k)).finrank_eq_finrank_of_field halg s).symm

/-- Every morphism from a scheme to `Spec k` (with `k` a field) is flat. -/
theorem flat_over_spec_field (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] :
    Flat (X ↘ Spec (.of k)) := by
  refine (HasRingHomProperty.iff_of_source_openCover (P := @Flat) X.affineCover).mpr fun i ↦ ?_
  let f : X.affineCover.X i ⟶ Spec (.of k) := X.affineCover.f i ≫ (X ↘ Spec (.of k))
  let _ : Algebra k Γ(X.affineCover.X i, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  have hflat1 : (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have hflat0 : ((Scheme.ΓSpecIso (.of k)).hom).hom.Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).hom)
  have hcomp : f.appTop.hom =
      (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom).comp
        ((Scheme.ΓSpecIso (.of k)).hom).hom := by
    change f.appTop.hom = ((Scheme.ΓSpecIso (.of k)).hom ≫
      (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom
    rw [Iso.hom_inv_id_assoc]
  rw [hcomp]
  exact hflat0.comp hflat1

/-- Every proper scheme over `Spec k` is quasi-compact and has affine diagonal over `Spec ℤ`. -/
theorem compactSpace_and_isAffineHom_diagonal_of_isProper (X : Scheme.{u})
    [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] :
    CompactSpace X ∧ IsAffineHom (pullback.diagonal (terminal.from X)) := by
  have _ : QuasiCompact (X ↘ Spec (.of k)) := inferInstance
  have hcp : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have _ : IsSeparated (X ↘ Spec (.of k)) := inferInstance
  have _ : IsSeparated (terminal.from (Spec (.of k))) := inferInstance
  have hterm : (X ↘ Spec (.of k)) ≫ terminal.from (Spec (.of k)) = terminal.from X :=
    terminal.hom_ext _ _
  have _ : IsSeparated (terminal.from X) := hterm ▸ inferInstance
  exact ⟨hcp, inferInstance⟩

/-- On a connected smooth proper curve `C` over `k`, every line-bundle class has finite
eventually vanishing cohomology and Euler characteristic `deg b + χ(𝒪_C)`. -/
theorem hasFiniteCohomClass_and_eulerCharClass_curve {C : Scheme.{u}}
    [Scheme.Over C (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [ConnectedSpace C]
    (b : LineBundleClass C) :
    HasFiniteCohomClass k b ∧
      eulerCharClass k b = b.eulerDegree k + eulerChar k (𝟙_ C.Modules) := by
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
  have : ∀ x : C, IsRegularLocalRing (C.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth (C ↘ Spec (.of k))
  have : IsIntegral C := isIntegral_of_connected_of_isRegularLocalRing_stalk C
  have hdim : topologicalKrullDim C = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (C ↘ Spec (.of k))
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (by exact_mod_cast hdim.le)
  have _ := finiteDimensional_cohomology_one_trivial_of_isProper k hdim
  have _ := InvertibleSheaf.finiteDimensional_cohomology_zero k
    (coheight_le_of_relativeDimensionLE_of_field (d := 1) (C ↘ Spec (.of k)))
    (InvertibleSheaf.trivial C)
  have ⟨_, _⟩ := compactSpace_and_isAffineHom_diagonal_of_isProper k C
  obtain ⟨W₀, W₁, hW₀, hW₁, hWcov⟩ := C.exists_two_affine_opens_of_smooth (k := k)
  have hW₀₁ : IsAffineOpen (W₀ ⊓ W₁) := hW₀.inf hW₁
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective b
  have hfd0 : FiniteDimensional k (Cohomology L.obj 0) :=
    L.finiteDimensional_cohomology_of_isIntegral k (i := 0) (by omega)
  have hfd1 : FiniteDimensional k (Cohomology L.obj 1) :=
    L.finiteDimensional_cohomology_of_isIntegral k (i := 1) (by omega)
  have hvanL : ∀ q : ℕ, 2 ≤ q → Subsingleton (Cohomology L.obj q) :=
    subsingleton_cohomology_of_two_le_of_isAffineOpen L.obj hW₀ hW₁ hW₀₁ hWcov
  have hvanO : ∀ q : ℕ, 2 ≤ q → Subsingleton (Cohomology (𝟙_ C.Modules) q) :=
    subsingleton_cohomology_of_two_le_of_isAffineOpen (𝟙_ C.Modules) hW₀ hW₁ hW₀₁ hWcov
  have hfinL : HasFiniteCohom k C L.obj := by
    refine ⟨fun q ↦ ?_, 2, hvanL⟩
    match q with
    | 0 => exact hfd0
    | 1 => exact hfd1
    | q + 2 =>
      have := hvanL (q + 2) (by omega)
      infer_instance
  rw [hasFiniteCohomClass_mk, eulerCharClass_mk, LineBundleClass.eulerDegree_mk,
    InvertibleSheaf.eulerDegree_def, eulerChar_eq_eulerCharBelow_of_vanish k hvanL,
    eulerChar_eq_eulerCharBelow_of_vanish k hvanO]
  refine ⟨hfinL, ?_⟩
  rw [eulerCharBelow_congr k (InvertibleSheaf.trivialObjIsoUnit C) 2]
  ring

/-- **Künneth formula for box tensor products on `X ×_k C`.** For any quasi-compact `k`-scheme
`X` with affine diagonal, connected smooth proper curve `C / k`, and `Z = X ×_k C`, pulling back
`a : Pic(X)` (with finite cohomology) and arbitrary `b : Pic(C)` yields finite cohomology with
multiplicative Euler characteristic. -/
theorem hasFiniteCohomClass_and_eulerCharClass_boxTensor {X C Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over C (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))]
    [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [ConnectedSpace C]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ C}
    [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (C ↘ Spec (.of k)))
    (a : LineBundleClass X) (ha : HasFiniteCohomClass k a) (b : LineBundleClass C) :
    HasFiniteCohomClass k (LineBundleClass.pullback p₁ a * LineBundleClass.pullback p₂ b) ∧
      eulerCharClass k (LineBundleClass.pullback p₁ a * LineBundleClass.pullback p₂ b) =
        eulerCharClass k a * eulerCharClass k b := by
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have ⟨_, _⟩ := compactSpace_and_isAffineHom_diagonal_of_isProper k C
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
  have : IsNoetherian C := {}
  have : ∀ x : C, IsRegularLocalRing (C.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth (C ↘ Spec (.of k))
  have : IsIntegral C := isIntegral_of_connected_of_isRegularLocalRing_stalk C
  have hdim : topologicalKrullDim C = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (C ↘ Spec (.of k))
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (by exact_mod_cast hdim.le)
  have _ := finiteDimensional_cohomology_one_trivial_of_isProper k hdim
  have _ := InvertibleSheaf.finiteDimensional_cohomology_zero k
    (coheight_le_of_relativeDimensionLE_of_field (d := 1) (C ↘ Spec (.of k)))
    (InvertibleSheaf.trivial C)
  have _ : Flat (X ↘ Spec (.of k)) := flat_over_spec_field k X
  have _ : Flat p₂ := MorphismProperty.of_isPullback H inferInstance
  -- Define the target predicate `P b` on `LineBundleClass C`.
  let P (c : LineBundleClass C) : Prop :=
    HasFiniteCohomClass k (LineBundleClass.pullback p₁ a * LineBundleClass.pullback p₂ c) ∧
      eulerCharClass k (LineBundleClass.pullback p₁ a * LineBundleClass.pullback p₂ c) =
        eulerCharClass k a * eulerCharClass k c
  -- Step 1: `P 1` directly from `TwoChartKunneth`.
  have hP1 : P 1 := by
    obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
    rw [hasFiniteCohomClass_mk] at ha
    obtain ⟨W₀, W₁, hW₀, hW₁, hWcov⟩ := C.exists_two_affine_opens_of_smooth (k := k)
    have hW₀₁ : IsAffineOpen (W₀ ⊓ W₁) := hW₀.inf hW₁
    have h𝒪C : HasFiniteCohom k C (𝟙_ C.Modules) :=
      (hasFiniteCohomClass_one k).mp (hasFiniteCohomClass_and_eulerCharClass_curve k 1).1
    have hkun := hasFiniteCohom_and_eulerChar_pullback_fst_of_twoAffineCover k H
      hW₀ hW₁ hW₀₁ hWcov h𝒪C L.obj ha
    simp only [P, LineBundleClass.pullback_one, mul_one, LineBundleClass.pullback_mk,
      hasFiniteCohomClass_mk, eulerCharClass_mk, eulerCharClass_one,
      InvertibleSheaf.pullback_obj_obj]
    exact ⟨hkun.1, by rw [hkun.2, mul_comm]⟩
  -- Step 2: `P c ↔ P (c * mk hI.toInvertibleSheaf)` for any effective Cartier `I` on `C`.
  have htwist : ∀ (I : C.IdealSheafData) (hI : I.IsEffectiveCartier) (c : LineBundleClass C),
      P (c * LineBundleClass.mk hI.toInvertibleSheaf) ↔ P c := by
    intro I hI c
    have _ : IsFinite (I.subschemeι ≫ C ↘ Spec (.of k)) := hI.isFinite_subschemeι_comp
    have _ : IsFinite (I.subscheme ↘ Spec (.of k)) :=
      inferInstanceAs (IsFinite (I.subschemeι ≫ C ↘ Spec (.of k)))
    have _ : IsAffine I.subscheme := isAffine_of_isAffineHom (I.subscheme ↘ Spec (.of k))
    have hIp₂ : (I.comap p₂).IsEffectiveCartier := hI.comap p₂
    have hpbI : LineBundleClass.pullback p₂ (LineBundleClass.mk hI.toInvertibleSheaf) =
        LineBundleClass.mk hIp₂.toInvertibleSheaf :=
      hI.pullback_mk_toInvertibleSheaf hIp₂
    -- The closed subscheme `(I.comap p₂).subscheme` is `X ×_k I.subscheme`.
    have hsq : IsPullback ((I.comap p₂).subschemeι ≫ p₁)
        (Scheme.IdealSheafData.subschemeMap (I.comap p₂) I p₂ (I.le_map_comap p₂))
        (X ↘ Spec (.of k)) (I.subscheme ↘ Spec (.of k)) :=
      (I.isPullback_subschemeMap_comap (C ↘ Spec (.of k)) H.flip).flip
    have _ : Scheme.Hom.IsOver ((I.comap p₂).subschemeι ≫ p₁) (Spec (.of k)) := ⟨by
      rw [Category.assoc, comp_over p₁ (Spec (.of k)),
        comp_over (I.comap p₂).subschemeι (Spec (.of k))]⟩
    have _ : Scheme.Hom.IsOver
        (Scheme.IdealSheafData.subschemeMap (I.comap p₂) I p₂ (I.le_map_comap p₂))
        (Spec (.of k)) := ⟨by
      change Scheme.IdealSheafData.subschemeMap (I.comap p₂) I p₂ (I.le_map_comap p₂) ≫
        (I.subschemeι ≫ C ↘ Spec (.of k)) = (I.comap p₂).subschemeι ≫ Z ↘ Spec (.of k)
      rw [← Category.assoc, Scheme.IdealSheafData.subschemeMap_subschemeι, Category.assoc,
        comp_over p₂ (Spec (.of k))]⟩
    -- On `(I.comap p₂).subscheme`, the restriction of `p₁^* a * p₂^* c` equals `q₁^* a` because
    -- `c|_{I.subscheme} = 1` on the finite `k`-scheme `I.subscheme`.
    have hrestr : LineBundleClass.pullback (I.comap p₂).subschemeι
          (LineBundleClass.pullback p₁ a * LineBundleClass.pullback p₂ c) =
        LineBundleClass.pullback ((I.comap p₂).subschemeι ≫ p₁) a := by
      rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_comp (I.comap p₂).subschemeι p₁ a,
        LineBundleClass.pullback_comp (I.comap p₂).subschemeι p₂ c,
        ← Scheme.IdealSheafData.subschemeMap_subschemeι (I.comap p₂) I p₂ (I.le_map_comap p₂),
        ← LineBundleClass.pullback_comp
          (Scheme.IdealSheafData.subschemeMap (I.comap p₂) I p₂ (I.le_map_comap p₂))
          I.subschemeι c,
        lineBundleClass_eq_one_of_isFinite k (LineBundleClass.pullback I.subschemeι c),
        LineBundleClass.pullback_one, mul_one]
    -- Apply `TwoChartKunneth` with `W₀ = W₁ = ⊤` on the affine finite scheme `I.subscheme`.
    obtain ⟨hfinD, hchiD⟩ := hasFiniteCohom_and_eulerChar_of_isFinite k (D := I.subscheme) default
    have hsub_kun :
        HasFiniteCohomClass k (LineBundleClass.pullback (I.comap p₂).subschemeι
          (LineBundleClass.pullback p₁ a * LineBundleClass.pullback p₂ c)) ∧
        eulerCharClass k (LineBundleClass.pullback (I.comap p₂).subschemeι
          (LineBundleClass.pullback p₁ a * LineBundleClass.pullback p₂ c)) =
        ((I.subschemeι ≫ C ↘ Spec (.of k)).finrank default : ℤ) * eulerCharClass k a := by
      rw [hrestr]
      obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
      rw [hasFiniteCohomClass_mk] at ha
      have hk := hasFiniteCohom_and_eulerChar_pullback_fst_of_twoAffineCover k hsq
        (isAffineOpen_top I.subscheme) (isAffineOpen_top I.subscheme)
        (by simpa using isAffineOpen_top I.subscheme) (by simp) hfinD L.obj ha
      rw [LineBundleClass.pullback_mk, hasFiniteCohomClass_mk, eulerCharClass_mk,
        eulerCharClass_mk, InvertibleSheaf.pullback_obj_obj]
      exact ⟨hk.1, by rw [hk.2, hchiD]; rfl⟩
    have ⟨hiff, hchi⟩ := hasFiniteCohomClass_iff_and_eulerCharClass_mul_ideal k hIp₂
      (LineBundleClass.pullback p₁ a * LineBundleClass.pullback p₂ c) hsub_kun.1
    have hmul_eq : LineBundleClass.pullback p₁ a *
          LineBundleClass.pullback p₂ (c * LineBundleClass.mk hI.toInvertibleSheaf) =
        (LineBundleClass.pullback p₁ a * LineBundleClass.pullback p₂ c) *
          LineBundleClass.mk hIp₂.toInvertibleSheaf := by
      rw [LineBundleClass.pullback_mul, hpbI, mul_assoc]
    have hcurve_diff : eulerCharClass k (c * LineBundleClass.mk hI.toInvertibleSheaf) =
        eulerCharClass k c - ((I.subschemeι ≫ C ↘ Spec (.of k)).finrank default : ℤ) := by
      rw [(hasFiniteCohomClass_and_eulerCharClass_curve k _).2,
        (hasFiniteCohomClass_and_eulerCharClass_curve k c).2,
        LineBundleClass.eulerDegree_mul_of_smooth, LineBundleClass.eulerDegree_mk,
        hI.eulerDegree_toInvertibleSheaf k I default]
      ring
    simp only [P, hmul_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have hc_fin := hiff.mp h1
      refine ⟨hc_fin, ?_⟩
      have h3 := hchi hc_fin
      rw [hsub_kun.2] at h3
      rw [hcurve_diff] at h2
      linarith
    · rintro ⟨hc_fin, h2⟩
      refine ⟨hiff.mpr hc_fin, ?_⟩
      rw [hchi hc_fin, hsub_kun.2, h2, hcurve_diff]
      ring
  -- Step 3: Write `b = [𝒪_C(E)] * [𝒪_C(F)]⁻¹` with `E, F` effective Cartier divisors.
  obtain ⟨E, F, hE, hF, rfl⟩ :=
    Scheme.CartierDivisor.exists_isEffective_toLineBundleClass_mul_inv_eq
      (coheight_le_of_relativeDimensionLE_of_field (d := 1) (C ↘ Spec (.of k))) b
  have hPE : P E.toLineBundleClass := by
    have h1 := (htwist hE.sectionsIdealSheaf hE.isEffectiveCartier_sectionsIdealSheaf
      E.toLineBundleClass).mp
    rw [hE.mk_toInvertibleSheaf_sectionsIdealSheaf, mul_inv_cancel] at h1
    exact h1 hP1
  have hPEF := (htwist hF.sectionsIdealSheaf hF.isEffectiveCartier_sectionsIdealSheaf
    E.toLineBundleClass).mpr hPE
  rwa [hF.mk_toInvertibleSheaf_sectionsIdealSheaf] at hPEF

end CurveKunneth

/-! ### 3. Global Conormal Isomorphism `Ω_{X/k} ≅ Δ^* (Δ.ker.sheaf)` -/

section DiagonalConormal

variable (k : Type u) [Field k]

/-- On an affine open `U` of `X`, the product open `p₁⁻¹ U ⊓ p₂⁻¹ U` in `X ×_k X` is affine, and
its coordinate ring is `k`-algebra isomorphic to `Γ(X, U) ⊗_k Γ(X, U)`. -/
private lemma affine_diagProd_open {X Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ p₂ : Z ⟶ X} [Scheme.Hom.IsOver p₁ (Spec (.of k))]
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (X ↘ Spec (.of k))) (U : X.affineOpens) :
    let U₂ : Z.Opens := p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ U.1
    let _ : Algebra k Γ(X, U.1) :=
      ((X.baseRingToStructurePresheaf k).app (op U.1)).hom.toAlgebra
    let _ : Algebra k Γ(Z, U₂) :=
      ((Z.baseRingToStructurePresheaf k).app (op U₂)).hom.toAlgebra
    IsAffineOpen U₂ ∧
      ∃ e : Γ(X, U.1) ⊗[k] Γ(X, U.1) ≃ₐ[k] Γ(Z, U₂),
        (∀ a : Γ(X, U.1), e (a ⊗ₜ[k] 1) = p₁.appLE U.1 U₂ inf_le_left a) ∧
        (∀ b : Γ(X, U.1), e (1 ⊗ₜ[k] b) = p₂.appLE U.1 U₂ inf_le_right b) := by
  intro U₂ _ _
  have hU : IsAffineOpen U.1 := U.2
  have hleTop : U.1 ≤ (X ↘ Spec (.of k)) ⁻¹ᵁ ⊤ := le_top
  let hsq := Scheme.Hom.isPullback_resLE H (US := ⊤) (UT := U.1) (UX := U.1)
    hleTop hleTop (rfl : U₂ = p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ U.1)
  have hUtop : (X ↘ Spec (.of k)).resLE ⊤ U.1 hleTop =
      hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U.1))) ≫
        (Spec (.of k)).topIso.inv := by
    rw [← cancel_mono (⊤ : (Spec (.of k)).Opens).ι, Category.assoc, Category.assoc,
      Scheme.Hom.resLE_comp_ι, Scheme.toIso_inv_ι, Category.comp_id]
    rw [← hU.isoSpec_hom_fromSpec, Category.assoc]
    have hspec : hU.fromSpec ≫ (X ↘ Spec (.of k)) =
        Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U.1))) := by
      have hfrom := IsAffineOpen.SpecMap_appLE_fromSpec (X ↘ Spec (.of k))
        (isAffineOpen_top (Spec (.of k))) hU hleTop
      rw [← hfrom, IsAffineOpen.fromSpec_top]
      have hinv : (Spec (.of k)).isoSpec.inv = Spec.map (Scheme.ΓSpecIso (.of k)).inv := by
        rw [← cancel_mono (Spec (.of k)).isoSpec.hom, Iso.inv_hom_id, Scheme.isoSpec_Spec_hom,
          ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
      rw [hinv, ← Spec.map_comp]
      congr 1
      exact (Scheme.baseRingToStructurePresheaf_app_eq_appLE k X U.1).symm
    rw [hspec]
  -- Build the scheme isomorphism `U₂.toScheme ≅ Spec (Γ(X, U) ⊗_k Γ(X, U))`.
  let eTop := (Spec (.of k)).topIso
  let fA : Spec (.of Γ(X, U.1)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U.1)))
  let ePb : pullback ((X ↘ Spec (.of k)).resLE ⊤ U.1 hleTop)
        ((X ↘ Spec (.of k)).resLE ⊤ U.1 hleTop) ≅ pullback fA fA :=
    asIso (pullback.map _ _ _ _ hU.isoSpec.hom hU.isoSpec.hom eTop.hom
      (by simp [hUtop, eTop, fA]) (by simp [hUtop, eTop, fA]))
  let eSch : U₂.toScheme ≅ Spec (.of (Γ(X, U.1) ⊗[k] Γ(X, U.1))) :=
    hsq.isoPullback ≪≫ ePb ≪≫ pullbackSpecIso k Γ(X, U.1) Γ(X, U.1)
  have hU₂ : IsAffineOpen U₂ := isAffine_of_isAffineHom eSch.hom
  -- Extract the ring equivalence `Γ(X, U) ⊗_k Γ(X, U) ≃+* Γ(Z, U₂)`.
  let eRingIso : CommRingCat.of (Γ(X, U.1) ⊗[k] Γ(X, U.1)) ≅ Γ(Z, U₂) :=
    (Scheme.ΓSpecIso (.of (Γ(X, U.1) ⊗[k] Γ(X, U.1)))).symm ≪≫
      Scheme.Γ.mapIso eSch.op ≪≫ U₂.topIso
  let eRing : Γ(X, U.1) ⊗[k] Γ(X, U.1) ≃+* Γ(Z, U₂) := eRingIso.commRingCatIsoToRingEquiv
  let incL : Γ(X, U.1) ⟶ CommRingCat.of (Γ(X, U.1) ⊗[k] Γ(X, U.1)) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      Γ(X, U.1) →+* Γ(X, U.1) ⊗[k] Γ(X, U.1))
  let incR : Γ(X, U.1) ⟶ CommRingCat.of (Γ(X, U.1) ⊗[k] Γ(X, U.1)) :=
    CommRingCat.ofHom (AlgHom.toRingHom
      (Algebra.TensorProduct.includeRight : Γ(X, U.1) →ₐ[k] Γ(X, U.1) ⊗[k] Γ(X, U.1)))
  have he1 : ∀ a : Γ(X, U.1), eRing (a ⊗ₜ[k] 1) = p₁.appLE U.1 U₂ inf_le_left a := by
    intro a
    have hf1 : eSch.hom ≫ Spec.map incL = p₁.resLE U.1 U₂ inf_le_left ≫ hU.isoSpec.hom := by
      simp only [eSch, ePb, incL, Iso.trans_hom, Category.assoc, asIso_hom]
      rw [pullbackSpecIso_hom_fst]
      simp only [fA, pullback.map, pullback.lift_fst, hsq.isoPullback_hom_fst_assoc]
    have hmap := congrArg (fun g : U₂.toScheme ⟶ Spec Γ(X, U.1) ↦
      U₂.topIso.hom (g.appTop ((Scheme.ΓSpecIso Γ(X, U.1)).inv a))) hf1
    dsimp only at hmap
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply] at hmap
    have hLHS : U₂.topIso.hom (eSch.hom.appTop
          ((Spec.map incL).appTop ((Scheme.ΓSpecIso Γ(X, U.1)).inv a))) =
        eRing (a ⊗ₜ[k] 1) := by
      have hnat := congrArg (fun φ ↦ φ a) (Scheme.ΓSpecIso_inv_naturality incL)
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hnat
      rw [← hnat]
      rfl
    have hRHS : U₂.topIso.hom ((p₁.resLE U.1 U₂ inf_le_left).appTop
          (hU.isoSpec.hom.appTop ((Scheme.ΓSpecIso Γ(X, U.1)).inv a))) =
        p₁.appLE U.1 U₂ inf_le_left a := by
      have hUiso : hU.isoSpec.hom.appTop ((Scheme.ΓSpecIso Γ(X, U.1)).inv a) =
          U.1.topIso.inv a := by
        rw [hU.isoSpec_hom_appTop, ← CommRingCat.comp_apply, Iso.inv_hom_id_assoc]
      have hw := congrArg (fun φ ↦ φ (U.1.topIso.inv a))
        (arrowResLEAppIso p₁ U.1 U₂ inf_le_left).hom.w
      change p₁.appLE U.1 U₂ inf_le_left (U.1.topIso.hom (U.1.topIso.inv a)) =
        U₂.topIso.hom ((p₁.resLE U.1 U₂ inf_le_left).appTop (U.1.topIso.inv a)) at hw
      rw [hUiso, ← hw]
      change p₁.appLE U.1 U₂ inf_le_left ((U.1.topIso.inv ≫ U.1.topIso.hom) a) = _
      rw [Iso.inv_hom_id, CommRingCat.id_apply]
    exact hLHS.symm.trans (hmap.trans hRHS)
  have he2 : ∀ b : Γ(X, U.1), eRing (1 ⊗ₜ[k] b) = p₂.appLE U.1 U₂ inf_le_right b := by
    intro b
    have hf2 : eSch.hom ≫ Spec.map incR = p₂.resLE U.1 U₂ inf_le_right ≫ hU.isoSpec.hom := by
      simp only [eSch, ePb, incR, Iso.trans_hom, Category.assoc, asIso_hom]
      have hR : (pullbackSpecIso k Γ(X, U.1) Γ(X, U.1)).hom ≫
          Spec.map (CommRingCat.ofHom (AlgHom.toRingHom
            (Algebra.TensorProduct.includeRight :
              Γ(X, U.1) →ₐ[k] Γ(X, U.1) ⊗[k] Γ(X, U.1)))) = pullback.snd _ _ :=
        pullbackSpecIso_hom_snd k Γ(X, U.1) Γ(X, U.1)
      rw [hR]
      simp only [fA, pullback.map, pullback.lift_snd, hsq.isoPullback_hom_snd_assoc]
    have hmap := congrArg (fun g : U₂.toScheme ⟶ Spec Γ(X, U.1) ↦
      U₂.topIso.hom (g.appTop ((Scheme.ΓSpecIso Γ(X, U.1)).inv b))) hf2
    dsimp only at hmap
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply] at hmap
    have hLHS : U₂.topIso.hom (eSch.hom.appTop
          ((Spec.map incR).appTop ((Scheme.ΓSpecIso Γ(X, U.1)).inv b))) =
        eRing (1 ⊗ₜ[k] b) := by
      have hnat := congrArg (fun φ ↦ φ b) (Scheme.ΓSpecIso_inv_naturality incR)
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hnat
      rw [← hnat]
      rfl
    have hRHS : U₂.topIso.hom ((p₂.resLE U.1 U₂ inf_le_right).appTop
          (hU.isoSpec.hom.appTop ((Scheme.ΓSpecIso Γ(X, U.1)).inv b))) =
        p₂.appLE U.1 U₂ inf_le_right b := by
      have hUiso : hU.isoSpec.hom.appTop ((Scheme.ΓSpecIso Γ(X, U.1)).inv b) =
          U.1.topIso.inv b := by
        rw [hU.isoSpec_hom_appTop, ← CommRingCat.comp_apply, Iso.inv_hom_id_assoc]
      have hw := congrArg (fun φ ↦ φ (U.1.topIso.inv b))
        (arrowResLEAppIso p₂ U.1 U₂ inf_le_right).hom.w
      change p₂.appLE U.1 U₂ inf_le_right (U.1.topIso.hom (U.1.topIso.inv b)) =
        U₂.topIso.hom ((p₂.resLE U.1 U₂ inf_le_right).appTop (U.1.topIso.inv b)) at hw
      rw [hUiso, ← hw]
      change p₂.appLE U.1 U₂ inf_le_right ((U.1.topIso.inv ≫ U.1.topIso.hom) b) = _
      rw [Iso.inv_hom_id, CommRingCat.id_apply]
    exact hLHS.symm.trans (hmap.trans hRHS)
  let eAlg : Γ(X, U.1) ⊗[k] Γ(X, U.1) ≃ₐ[k] Γ(Z, U₂) :=
    { eRing with
      commutes' r := by
        have hr : algebraMap k (Γ(X, U.1) ⊗[k] Γ(X, U.1)) r =
            (algebraMap k Γ(X, U.1) r) ⊗ₜ[k] 1 := rfl
        change eRing (algebraMap k (Γ(X, U.1) ⊗[k] Γ(X, U.1)) r) = algebraMap k Γ(Z, U₂) r
        rw [hr, he1]
        change p₁.appLE U.1 U₂ inf_le_left
            ((X.baseRingToStructurePresheaf k).app (op U.1) r) =
          (Z.baseRingToStructurePresheaf k).app (op U₂) r
        have hcomp : ((X.baseRingToStructurePresheaf k).app (op U.1) ≫
              p₁.appLE U.1 U₂ inf_le_left) =
            (Z.baseRingToStructurePresheaf k).app (op U₂) := by
          rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,
            Scheme.baseRingToStructurePresheaf_app_eq_appLE, Category.assoc]
          have hc : (X ↘ Spec (.of k)).appLE ⊤ U.1 le_top ≫ p₁.appLE U.1 U₂ inf_le_left =
              (p₁ ≫ X ↘ Spec (.of k)).appLE ⊤ U₂ le_top :=
            Scheme.Hom.appLE_comp_appLE p₁ (X ↘ Spec (.of k)) ⊤ U.1 U₂ le_top inf_le_left
          rw [hc]
          congr 1
          rw [comp_over p₁ (Spec (.of k))]
        exact congrArg (fun φ ↦ φ r) hcomp }
  exact ⟨hU₂, eAlg, he1, he2⟩

/-- Any section `s ∈ Γ(Z, U)` annihilated by a quasi-compact morphism `f : X ⟶ Z` lies in
`f.ker.sections U`. -/
private lemma mem_ker_sections_of_app_eq_zero {X Z : Scheme.{u}} (f : X ⟶ Z) [QuasiCompact f]
    {U : Z.Opens} {s : Γ(Z, U)} (hs : f.app U s = 0) : s ∈ f.ker.sections U := by
  refine f.ker.mem_sections_of_forall_exists fun x hx ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  have hVU' : V ≤ U := hVU
  refine ⟨V, homOfLE hVU', hxV, ?_⟩
  rw [Scheme.IdealSheafData.sections_eq_ideal (U := ⟨V, hV⟩), Scheme.Hom.ker_apply]
  change f.app V (Z.presheaf.map (homOfLE hVU').op s) = 0
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.naturality, ConcreteCategory.comp_apply, hs,
    map_zero]

private lemma diagonal_preimage_inf {X Z : Scheme.{u}} {p₁ p₂ : Z ⟶ X} (Δ : X ⟶ Z)
    (hΔ1 : Δ ≫ p₁ = 𝟙 X) (hΔ2 : Δ ≫ p₂ = 𝟙 X) (U : X.Opens) :
    Δ ⁻¹ᵁ (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ U) = U := by
  rw [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
    hΔ1, hΔ2, Scheme.Hom.id_preimage, inf_idem]

private def diagonalDiffSec {X Z : Scheme.{u}} {p₁ p₂ : Z ⟶ X} (Δ : X ⟶ Z) [QuasiCompact Δ]
    (hΔ1 : Δ ≫ p₁ = 𝟙 X) (hΔ2 : Δ ≫ p₂ = 𝟙 X) (U : X.Opens) (a : Γ(X, U)) :
    Γ(Δ.ker.sheaf, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ U) :=
  Δ.ker.sectionMk (p₂.appLE U (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ U) inf_le_right a -
      p₁.appLE U (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ U) inf_le_left a) <| by
    have hΔU := diagonal_preimage_inf Δ hΔ1 hΔ2 U
    refine mem_ker_sections_of_app_eq_zero Δ ?_
    have hmap : Δ.app (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ U) =
        Δ.appLE (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ U) U hΔU.ge ≫
          X.presheaf.map (eqToHom hΔU).op := by
      rw [Scheme.Hom.appLE_map, Scheme.Hom.app_eq_appLE]
    rw [hmap, CommRingCat.comp_apply, map_sub, ← CommRingCat.comp_apply,
      ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_eq_id_of_eq_id hΔ2, Scheme.Hom.appLE_eq_id_of_eq_id hΔ1,
      sub_self, map_zero]

private lemma diagonalConormalDeriv_mul {X Z : Scheme.{u}}
    {p₁ p₂ : Z ⟶ X} (Δ : X ⟶ Z) [QuasiCompact Δ] (hΔ1 : Δ ≫ p₁ = 𝟙 X) (hΔ2 : Δ ≫ p₂ = 𝟙 X)
    (U : X.Opens) (a b : Γ(X, U)) :
    Δ.pullbackSectionsLE Δ.ker.sheaf (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ U) U
        (diagonal_preimage_inf Δ hΔ1 hΔ2 U).ge (diagonalDiffSec Δ hΔ1 hΔ2 U (a * b)) =
      a • Δ.pullbackSectionsLE Δ.ker.sheaf (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ U) U
          (diagonal_preimage_inf Δ hΔ1 hΔ2 U).ge (diagonalDiffSec Δ hΔ1 hΔ2 U b) +
        b • Δ.pullbackSectionsLE Δ.ker.sheaf (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ U) U
          (diagonal_preimage_inf Δ hΔ1 hΔ2 U).ge (diagonalDiffSec Δ hΔ1 hΔ2 U a) := by
  let U₂ : Z.Opens := p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ U
  have hΔU := diagonal_preimage_inf Δ hΔ1 hΔ2 U
  have hmul : diagonalDiffSec Δ hΔ1 hΔ2 U (a * b) =
      p₁.appLE U U₂ inf_le_left a • diagonalDiffSec Δ hΔ1 hΔ2 U b +
        p₂.appLE U U₂ inf_le_right b • diagonalDiffSec Δ hΔ1 hΔ2 U a := by
    refine Δ.ker.sheafι_app_injective U₂ ?_
    have h1 := Scheme.Modules.Hom.app_smul Δ.ker.sheafι
      (p₁.appLE U U₂ inf_le_left a) (diagonalDiffSec Δ hΔ1 hΔ2 U b)
    have h2 := Scheme.Modules.Hom.app_smul Δ.ker.sheafι
      (p₂.appLE U U₂ inf_le_right b) (diagonalDiffSec Δ hΔ1 hΔ2 U a)
    rw [map_add, h1, h2]
    simp only [diagonalDiffSec, Scheme.IdealSheafData.sheafι_app_sectionMk, map_mul]
    change p₂.appLE U U₂ inf_le_right a * p₂.appLE U U₂ inf_le_right b -
        p₁.appLE U U₂ inf_le_left a * p₁.appLE U U₂ inf_le_left b =
      p₁.appLE U U₂ inf_le_left a *
          (p₂.appLE U U₂ inf_le_right b - p₁.appLE U U₂ inf_le_left b) +
        p₂.appLE U U₂ inf_le_right b *
          (p₂.appLE U U₂ inf_le_right a - p₁.appLE U U₂ inf_le_left a)
    ring
  let f := Δ.pullbackSectionsLE Δ.ker.sheaf U₂ U hΔU.ge
  have hΔp1 : Δ.appLE U₂ U hΔU.ge (p₁.appLE U U₂ inf_le_left a) = a := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_eq_id_of_eq_id hΔ1, CommRingCat.id_apply]
  have hΔp2 : Δ.appLE U₂ U hΔU.ge (p₂.appLE U U₂ inf_le_right b) = b := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_eq_id_of_eq_id hΔ2, CommRingCat.id_apply]
  change f (diagonalDiffSec Δ hΔ1 hΔ2 U (a * b)) = _
  rw [hmul, f.map_add, f.map_smulₛₗ, f.map_smulₛₗ]
  have hf1 : (Δ.appLE U₂ U hΔU.ge).hom (p₁.appLE U U₂ inf_le_left a) = a := hΔp1
  have hf2 : (Δ.appLE U₂ U hΔU.ge).hom (p₂.appLE U U₂ inf_le_right b) = b := hΔp2
  rw [hf1, hf2]

private def diagonalConormalDeriv {X Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ p₂ : Z ⟶ X} [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (Δ : X ⟶ Z) [QuasiCompact Δ] (hΔ1 : Δ ≫ p₁ = 𝟙 X) (hΔ2 : Δ ≫ p₂ = 𝟙 X) :
    ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf).Derivation k where
  d {U} :=
    { toFun a := Δ.pullbackSectionsLE Δ.ker.sheaf (p₁ ⁻¹ᵁ U.unop ⊓ p₂ ⁻¹ᵁ U.unop)
        U.unop (diagonal_preimage_inf Δ hΔ1 hΔ2 U.unop).ge (diagonalDiffSec Δ hΔ1 hΔ2 U.unop a)
      map_zero' := by
        have h0 : diagonalDiffSec Δ hΔ1 hΔ2 U.unop 0 = 0 := by
          refine Δ.ker.sheafι_app_injective (p₁ ⁻¹ᵁ U.unop ⊓ p₂ ⁻¹ᵁ U.unop) ?_
          simp only [diagonalDiffSec, Scheme.IdealSheafData.sheafι_app_sectionMk,
            map_zero, sub_self]
          rfl
        rw [h0, map_zero]
        rfl
      map_add' a b := by
        have hadd : diagonalDiffSec Δ hΔ1 hΔ2 U.unop (a + b) =
            diagonalDiffSec Δ hΔ1 hΔ2 U.unop a + diagonalDiffSec Δ hΔ1 hΔ2 U.unop b := by
          refine Δ.ker.sheafι_app_injective (p₁ ⁻¹ᵁ U.unop ⊓ p₂ ⁻¹ᵁ U.unop) ?_
          simp only [diagonalDiffSec, Scheme.IdealSheafData.sheafι_app_sectionMk, map_add]
          abel
        rw [hadd, map_add]
        rfl }
  d_mul {U} a b := diagonalConormalDeriv_mul Δ hΔ1 hΔ2 U.unop a b
  d_map {U V} i a := by
    let U₂ := p₁ ⁻¹ᵁ U.unop ⊓ p₂ ⁻¹ᵁ U.unop
    let V₂ := p₁ ⁻¹ᵁ V.unop ⊓ p₂ ⁻¹ᵁ V.unop
    have hΔU := diagonal_preimage_inf Δ hΔ1 hΔ2 U.unop
    have hΔV := diagonal_preimage_inf Δ hΔ1 hΔ2 V.unop
    have hle : V₂ ≤ U₂ :=
      inf_le_inf (p₁.preimage_mono i.unop.le) (p₂.preimage_mono i.unop.le)
    have hres : diagonalDiffSec Δ hΔ1 hΔ2 V.unop (X.presheaf.map i a) =
        Δ.ker.sheaf.presheaf.map (homOfLE hle).op (diagonalDiffSec Δ hΔ1 hΔ2 U.unop a) := by
      refine Δ.ker.sheafι_app_injective V₂ ?_
      rw [Scheme.IdealSheafData.sheafι_app_map]
      simp only [diagonalDiffSec, Scheme.IdealSheafData.sheafι_app_sectionMk, map_sub]
      congr 1 <;>
        (simp only [← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]; rfl)
    change Δ.pullbackSectionsLE Δ.ker.sheaf V₂ V.unop hΔV.ge
        (diagonalDiffSec Δ hΔ1 hΔ2 V.unop (X.presheaf.map i a)) =
      ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf).presheaf.map i
        (Δ.pullbackSectionsLE Δ.ker.sheaf U₂ U.unop hΔU.ge (diagonalDiffSec Δ hΔ1 hΔ2 U.unop a))
    rw [hres, Scheme.Hom.pullbackSectionsLE_map Δ Δ.ker.sheaf U₂ V.unop
        (i.unop.le.trans hΔU.ge) (homOfLE hle) hΔV.ge,
      Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply]
    have hcomp := Functor.map_comp_apply ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf).presheaf
      (homOfLE hΔU.ge).op i (Δ.pullbackSections Δ.ker.sheaf U₂ (diagonalDiffSec Δ hΔ1 hΔ2 U.unop a))
    have heq : (homOfLE hΔU.ge).op ≫ i = (homOfLE (i.unop.le.trans hΔU.ge)).op :=
      Subsingleton.elim _ _
    rw [heq] at hcomp
    exact hcomp
  d_app {U} r := by
    let U₂ := p₁ ⁻¹ᵁ U.unop ⊓ p₂ ⁻¹ᵁ U.unop
    have hΔU := diagonal_preimage_inf Δ hΔ1 hΔ2 U.unop
    have hUop : (X.baseRingToStructurePresheaf k).app U =
        (X.baseRingToStructurePresheaf k).app (op U.unop) := rfl
    have h0 : diagonalDiffSec Δ hΔ1 hΔ2 U.unop ((X.baseRingToStructurePresheaf k).app U r) = 0 := by
      refine Δ.ker.sheafι_app_injective U₂ ?_
      simp only [diagonalDiffSec, Scheme.IdealSheafData.sheafι_app_sectionMk, map_zero]
      have h1 : p₁.appLE U.unop U₂ inf_le_left ((X.baseRingToStructurePresheaf k).app U r) =
          (Z.baseRingToStructurePresheaf k).app (op U₂) r := by
        have hc : ((X.baseRingToStructurePresheaf k).app U ≫ p₁.appLE U.unop U₂ inf_le_left) =
            (Z.baseRingToStructurePresheaf k).app (op U₂) := by
          rw [hUop, Scheme.baseRingToStructurePresheaf_app_eq_appLE,
            Scheme.baseRingToStructurePresheaf_app_eq_appLE, Category.assoc]
          have hle := Scheme.Hom.appLE_comp_appLE p₁ (X ↘ Spec (.of k)) ⊤ U.unop U₂ le_top
            inf_le_left
          rw [hle]
          congr 1
          rw [comp_over p₁ (Spec (.of k))]
        exact congrArg (fun φ ↦ φ r) hc
      have h2 : p₂.appLE U.unop U₂ inf_le_right ((X.baseRingToStructurePresheaf k).app U r) =
          (Z.baseRingToStructurePresheaf k).app (op U₂) r := by
        have hc : ((X.baseRingToStructurePresheaf k).app U ≫ p₂.appLE U.unop U₂ inf_le_right) =
            (Z.baseRingToStructurePresheaf k).app (op U₂) := by
          rw [hUop, Scheme.baseRingToStructurePresheaf_app_eq_appLE,
            Scheme.baseRingToStructurePresheaf_app_eq_appLE, Category.assoc]
          have hle := Scheme.Hom.appLE_comp_appLE p₂ (X ↘ Spec (.of k)) ⊤ U.unop U₂ le_top
            inf_le_right
          rw [hle]
          congr 1
          rw [comp_over p₂ (Spec (.of k))]
        exact congrArg (fun φ ↦ φ r) hc
      rw [h1, h2, sub_self]
      rfl
    dsimp only [Functor.id_obj]
    change Δ.pullbackSectionsLE Δ.ker.sheaf U₂ U.unop hΔU.ge
        (diagonalDiffSec Δ hΔ1 hΔ2 U.unop ((X.baseRingToStructurePresheaf k).app U r)) = 0
    rw [h0, map_zero]

private def diagonalConormalHom {X Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ p₂ : Z ⟶ X} [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (Δ : X ⟶ Z) [QuasiCompact Δ] (hΔ1 : Δ ≫ p₁ = 𝟙 X) (hΔ2 : Δ ≫ p₂ = 𝟙 X) :
    X.relativeDifferentials k ⟶ (Scheme.Modules.pullback Δ).obj Δ.ker.sheaf :=
  (X.relativeDifferentialsHomEquiv k _).symm (diagonalConormalDeriv k Δ hΔ1 hΔ2)

private lemma exists_diagonalConormalBwd {X Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ p₂ : Z ⟶ X}
    (Δ : X ⟶ Z) [IsClosedImmersion Δ] (hΔ1 : Δ ≫ p₁ = 𝟙 X) (hΔ2 : Δ ≫ p₂ = 𝟙 X)
    (U : X.affineOpens) :
    let U₂ : Z.Opens := p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ U.1
    let _ : Algebra k Γ(X, U.1) :=
      ((X.baseRingToStructurePresheaf k).app (op U.1)).hom.toAlgebra
    let _ : Algebra k Γ(Z, U₂) :=
      ((Z.baseRingToStructurePresheaf k).app (op U₂)).hom.toAlgebra
    IsAffineOpen U₂ →
    ∀ (e : Γ(X, U.1) ⊗[k] Γ(X, U.1) ≃ₐ[k] Γ(Z, U₂)),
      (∀ a, e (a ⊗ₜ[k] 1) = p₁.appLE U.1 U₂ inf_le_left a) →
      (∀ b, e (1 ⊗ₜ[k] b) = p₂.appLE U.1 U₂ inf_le_right b) →
      (∀ z : Γ(X, U.1) ⊗[k] Γ(X, U.1),
        Δ.appLE U₂ U.1 (diagonal_preimage_inf Δ hΔ1 hΔ2 U.1).ge (e z) =
          Algebra.TensorProduct.lmul' k z) ∧
      (∀ s : Γ(Δ.ker.sheaf, U₂),
        e.symm (Δ.ker.sheafι.app U₂ s : Γ(Z, U₂)) ∈ KaehlerDifferential.ideal k Γ(X, U.1)) ∧
      ∃ bwd : Γ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf, U.1) →ₗ[Γ(X, U.1)]
          Ω[Γ(X, U.1)⁄k],
        ∀ a : Γ(X, U.1),
          bwd (Δ.pullbackSectionsLE Δ.ker.sheaf U₂ U.1 (diagonal_preimage_inf Δ hΔ1 hΔ2 U.1).ge
            (diagonalDiffSec Δ hΔ1 hΔ2 U.1 a)) = KaehlerDifferential.D k Γ(X, U.1) a := by
  intro U₂ _ _ hU₂ e he1 he2
  let hΔU := diagonal_preimage_inf Δ hΔ1 hΔ2
  let diffSec := diagonalDiffSec Δ hΔ1 hΔ2
  let ιSec : Γ(Δ.ker.sheaf, U₂) → Γ(Z, U₂) := fun s ↦ Δ.ker.sheafι.app U₂ s
  have hι_add : ∀ s₁ s₂, ιSec (s₁ + s₂) = ιSec s₁ + ιSec s₂ :=
    fun s₁ s₂ ↦ map_add (Δ.ker.sheafι.app U₂).hom s₁ s₂
  have hι_smul : ∀ (b : Γ(Z, U₂)) (s : Γ(Δ.ker.sheaf, U₂)), ιSec (b • s) = b * ιSec s :=
    fun b s ↦ Scheme.Modules.Hom.app_smul Δ.ker.sheafι b s
  have hΔU₂_aff : IsAffineOpen (Δ ⁻¹ᵁ U₂) := (hΔU U.1).symm ▸ U.2
  have hπe : ∀ z : Γ(X, U.1) ⊗[k] Γ(X, U.1),
      Δ.appLE U₂ U.1 (hΔU U.1).ge (e z) = Algebra.TensorProduct.lmul' k z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a b =>
      have htmul : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : Γ(X, U.1))) * ((1 : Γ(X, U.1)) ⊗ₜ[k] b) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [htmul, map_mul, map_mul, he1, he2, map_mul, ← CommRingCat.comp_apply,
        ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE,
        Scheme.Hom.appLE_eq_id_of_eq_id hΔ1, Scheme.Hom.appLE_eq_id_of_eq_id hΔ2,
        CommRingCat.id_apply, CommRingCat.id_apply]
      simp
  have hker_mem : ∀ s : Γ(Δ.ker.sheaf, U₂),
      e.symm (ιSec s) ∈ KaehlerDifferential.ideal k Γ(X, U.1) := by
    intro s
    rw [KaehlerDifferential.ideal, RingHom.mem_ker, ← hπe, e.apply_symm_apply]
    have hmem : ιSec s ∈ Δ.ker.ideal ⟨U₂, hU₂⟩ := by
      rw [← Δ.ker.sections_eq_ideal ⟨U₂, hU₂⟩]
      exact Δ.ker.sheafι_app_mem U₂ s
    rw [Scheme.Hom.ker_apply] at hmem
    have happ : Δ.app U₂ (ιSec s) = 0 := hmem
    have hres : Δ.appLE U₂ U.1 (hΔU U.1).ge (ιSec s) =
        X.presheaf.map (homOfLE (hΔU U.1).ge).op (Δ.app U₂ (ιSec s)) := rfl
    rw [hres, happ, map_zero]
  have hfrom_smul : ∀ (b : Γ(Z, U₂)) (s : Γ(Δ.ker.sheaf, U₂)),
      KaehlerDifferential.fromIdeal k Γ(X, U.1) ⟨e.symm (ιSec (b • s)), hker_mem (b • s)⟩ =
        Δ.appLE U₂ U.1 (hΔU U.1).ge b •
          KaehlerDifferential.fromIdeal k Γ(X, U.1) ⟨e.symm (ιSec s), hker_mem s⟩ := by
    intro b s
    have hsm : e.symm (ιSec (b • s)) = e.symm b * e.symm (ιSec s) := by
      rw [hι_smul, map_mul]
    have hπb : Δ.appLE U₂ U.1 (hΔU U.1).ge b =
        Algebra.TensorProduct.lmul' k (e.symm b) := by
      rw [← hπe (e.symm b), e.apply_symm_apply]
    rw [hπb]
    let z := e.symm b
    let y : KaehlerDifferential.ideal k Γ(X, U.1) := ⟨e.symm (ιSec s), hker_mem s⟩
    have hdiff_I : z - (Algebra.TensorProduct.lmul' k z) ⊗ₜ[k] (1 : Γ(X, U.1)) ∈
        KaehlerDifferential.ideal k Γ(X, U.1) := by
      rw [KaehlerDifferential.ideal, RingHom.mem_ker, map_sub]
      simp
    have hcot : (KaehlerDifferential.ideal k Γ(X, U.1)).toCotangent
          ⟨e.symm (ιSec (b • s)), hker_mem (b • s)⟩ =
        (KaehlerDifferential.ideal k Γ(X, U.1)).toCotangent
          ((Algebra.TensorProduct.lmul' k z ⊗ₜ[k] (1 : Γ(X, U.1))) • y) := by
      rw [← sub_eq_zero, ← map_sub, Ideal.toCotangent_eq_zero]
      change e.symm (ιSec (b • s)) -
          (Algebra.TensorProduct.lmul' k z ⊗ₜ[k] (1 : Γ(X, U.1))) * y.1 ∈
        KaehlerDifferential.ideal k Γ(X, U.1) ^ 2
      rw [hsm, ← sub_mul, pow_two]
      exact Ideal.mul_mem_mul hdiff_I y.2
    change (KaehlerDifferential.ideal k Γ(X, U.1)).toCotangent _ = _
    rw [hcot, _root_.map_smul]
    exact IsScalarTower.algebraMap_smul (Γ(X, U.1) ⊗[k] Γ(X, U.1))
      (Algebra.TensorProduct.lmul' k z)
      ((KaehlerDifferential.ideal k Γ(X, U.1)).toCotangent y)
  let ρ : Γ(X, Δ ⁻¹ᵁ U₂) ≃+* Γ(X, U.1) :=
    (X.presheaf.mapIso (eqToIso (hΔU U.1).symm).op).commRingCatIsoToRingEquiv
  have hρ_app : ∀ b : Γ(Z, U₂), ρ (Δ.app U₂ b) = Δ.appLE U₂ U.1 (hΔU U.1).ge b := fun b ↦ by
    change X.presheaf.map (eqToHom (hΔU U.1).symm).op (Δ.app U₂ b) = _
    rw [← CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
  let Ω_res : ModuleCat Γ(X, Δ ⁻¹ᵁ U₂) :=
    (ModuleCat.restrictScalars ρ.toRingHom).obj (ModuleCat.of Γ(X, U.1) Ω[Γ(X, U.1)⁄k])
  let Ω_resZ : ModuleCat Γ(Z, U₂) :=
    (ModuleCat.restrictScalars (Δ.app U₂).hom).obj Ω_res
  let f₀ : ModuleCat.of Γ(Z, U₂) Γ(Δ.ker.sheaf, U₂) ⟶ Ω_resZ :=
    ModuleCat.ofHom (Y := Ω_resZ)
      { toFun s := KaehlerDifferential.fromIdeal k Γ(X, U.1) ⟨e.symm (ιSec s), hker_mem s⟩
        map_add' s₁ s₂ := by
          have hadd : (⟨e.symm (ιSec (s₁ + s₂)), hker_mem (s₁ + s₂)⟩ :
                KaehlerDifferential.ideal k Γ(X, U.1)) =
              ⟨e.symm (ιSec s₁), hker_mem s₁⟩ + ⟨e.symm (ιSec s₂), hker_mem s₂⟩ :=
            Subtype.ext (by
              change e.symm (ιSec (s₁ + s₂)) = e.symm (ιSec s₁) + e.symm (ιSec s₂)
              rw [hι_add, map_add])
          change KaehlerDifferential.fromIdeal k Γ(X, U.1) _ =
            KaehlerDifferential.fromIdeal k Γ(X, U.1) _ +
              KaehlerDifferential.fromIdeal k Γ(X, U.1) _
          rw [hadd, map_add]
        map_smul' b s := by
          change KaehlerDifferential.fromIdeal k Γ(X, U.1) _ =
            ρ (Δ.app U₂ b) • KaehlerDifferential.fromIdeal k Γ(X, U.1) _
          rw [hρ_app, hfrom_smul] }
  let liftHom : (ModuleCat.extendScalars (Δ.app U₂).hom).obj
      (ModuleCat.of Γ(Z, U₂) Γ(Δ.ker.sheaf, U₂)) ⟶ Ω_res :=
    ((ModuleCat.extendRestrictScalarsAdj (Δ.app U₂).hom).homEquiv _ _).symm f₀
  have hlift_one : ∀ s : Γ(Δ.ker.sheaf, U₂),
      liftHom ((ModuleCat.extendRestrictScalarsAdj (Δ.app U₂).hom).unit.app
        (ModuleCat.of Γ(Z, U₂) Γ(Δ.ker.sheaf, U₂)) s) =
        KaehlerDifferential.fromIdeal k Γ(X, U.1) ⟨e.symm (ιSec s), hker_mem s⟩ := fun s ↦
    congrArg (fun g : ModuleCat.of Γ(Z, U₂) Γ(Δ.ker.sheaf, U₂) ⟶ Ω_resZ ↦ g s)
      (((ModuleCat.extendRestrictScalarsAdj (Δ.app U₂).hom).homEquiv _ _).apply_symm_apply f₀)
  let pbEq := Δ.pullbackSectionsEquiv Δ.ker.sheaf hU₂ hΔU₂_aff
  let resU : Γ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf, U.1) →
      Γ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf, Δ ⁻¹ᵁ U₂) :=
    ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf).presheaf.map (eqToHom (hΔU U.1)).op
  let bwdFun : Γ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf, U.1) → Ω[Γ(X, U.1)⁄k] :=
    fun t ↦ liftHom (pbEq.symm (resU t))
  have hbwd_pullback : ∀ s : Γ(Δ.ker.sheaf, U₂),
      bwdFun (Δ.pullbackSectionsLE Δ.ker.sheaf U₂ U.1 (hΔU U.1).ge s) =
        KaehlerDifferential.fromIdeal k Γ(X, U.1) ⟨e.symm (ιSec s), hker_mem s⟩ := by
    intro s
    have hres : resU (Δ.pullbackSectionsLE Δ.ker.sheaf U₂ U.1 (hΔU U.1).ge s) =
        Δ.pullbackSections Δ.ker.sheaf U₂ s := by
      dsimp only [resU]
      rw [Scheme.Hom.pullbackSectionsLE_apply,
        ← ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf).presheaf.map_comp_apply]
      have heq : (homOfLE (hΔU U.1).ge).op ≫ (eqToHom (hΔU U.1)).op = 𝟙 _ :=
        Subsingleton.elim _ _
      rw [heq, CategoryTheory.Functor.map_id]
      exact ConcreteCategory.id_apply _
    dsimp only [bwdFun]
    rw [hres, Δ.pullbackSectionsEquiv_symm_pullbackSections Δ.ker.sheaf hU₂ hΔU₂_aff s]
    exact hlift_one s
  have hbwd_add : ∀ t₁ t₂, bwdFun (t₁ + t₂) = bwdFun t₁ + bwdFun t₂ := fun t₁ t₂ ↦ by
    dsimp only [bwdFun, resU]
    rw [map_add, pbEq.symm.map_add, map_add liftHom.hom]
    rfl
  have hbwd_smul : ∀ (a : Γ(X, U.1)) t, bwdFun (a • t) = a • bwdFun t := by
    intro a t
    have hres_sm : resU (a • t) = ρ.symm a • resU t := by
      dsimp only [resU]
      rw [((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf).map_smul]
      rfl
    dsimp only [bwdFun]
    rw [hres_sm, pbEq.symm.map_smul, liftHom.hom.map_smul]
    change ρ (ρ.symm a) • liftHom (pbEq.symm (resU t)) = _
    rw [RingEquiv.apply_symm_apply]
    rfl
  let bwd : Γ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf, U.1) →ₗ[Γ(X, U.1)]
      Ω[Γ(X, U.1)⁄k] :=
    { toFun := bwdFun, map_add' := hbwd_add, map_smul' := hbwd_smul }
  refine ⟨hπe, hker_mem, bwd, fun a ↦ ?_⟩
  change bwdFun _ = _
  rw [hbwd_pullback]
  have hsub : e.symm (ιSec (diffSec U.1 a)) =
      (1 : Γ(X, U.1)) ⊗ₜ[k] a - a ⊗ₜ[k] (1 : Γ(X, U.1)) := by
    apply e.injective
    rw [e.apply_symm_apply, map_sub, he2, he1]
    exact Scheme.IdealSheafData.sheafι_app_sectionMk Δ.ker _ _
  have hsub' : (⟨e.symm (ιSec (diffSec U.1 a)), hker_mem (diffSec U.1 a)⟩ :
        KaehlerDifferential.ideal k Γ(X, U.1)) =
      ⟨1 ⊗ₜ[k] a - a ⊗ₜ[k] 1, KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k a⟩ :=
    Subtype.ext hsub
  rw [hsub']
  rfl

private lemma isIso_diagonalConormalHom_app {X Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ p₂ : Z ⟶ X} [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (X ↘ Spec (.of k)))
    (Δ : X ⟶ Z) [IsClosedImmersion Δ] (hΔ1 : Δ ≫ p₁ = 𝟙 X) (hΔ2 : Δ ≫ p₂ = 𝟙 X)
    (U : X.affineOpens) :
    IsIso ((diagonalConormalHom k Δ hΔ1 hΔ2).app U.1) := by
  let φ := diagonalConormalHom k Δ hΔ1 hΔ2
  let hΔU := diagonal_preimage_inf Δ hΔ1 hΔ2
  let diffSec := diagonalDiffSec Δ hΔ1 hΔ2
  have hφd : ∀ (V : X.Opens) (a : Γ(X, V)),
      φ.app V ((X.universalDerivation k).d a) =
        Δ.pullbackSectionsLE Δ.ker.sheaf (p₁ ⁻¹ᵁ V ⊓ p₂ ⁻¹ᵁ V) V (hΔU V).ge (diffSec V a) :=
    fun V a ↦ congrArg (fun D ↦ D.d (X := op V) a)
      (X.relativeDifferentialsHomEquiv_symm_fac k (diagonalConormalDeriv k Δ hΔ1 hΔ2))
  let U₂ : Z.Opens := p₁ ⁻¹ᵁ U.1 ⊓ p₂ ⁻¹ᵁ U.1
  let ιSec : Γ(Δ.ker.sheaf, U₂) → Γ(Z, U₂) := fun s ↦ Δ.ker.sheafι.app U₂ s
  have hι_inj : Function.Injective ιSec := fun _ _ h ↦ Δ.ker.sheafι_app_injective U₂ h
  have hι_add : ∀ s₁ s₂, ιSec (s₁ + s₂) = ιSec s₁ + ιSec s₂ :=
    fun s₁ s₂ ↦ map_add (Δ.ker.sheafι.app U₂).hom s₁ s₂
  have hι_zero : ιSec 0 = 0 := map_zero (Δ.ker.sheafι.app U₂).hom
  have hι_smul : ∀ (b : Γ(Z, U₂)) (s : Γ(Δ.ker.sheaf, U₂)), ιSec (b • s) = b * ιSec s :=
    fun b s ↦ Scheme.Modules.Hom.app_smul Δ.ker.sheafι b s
  have hι_mk : ∀ (x : Γ(Z, U₂)) (hx : x ∈ Δ.ker.sections U₂),
      ιSec (Δ.ker.sectionMk x hx) = x :=
    fun x hx ↦ Scheme.IdealSheafData.sheafι_app_sectionMk Δ.ker x hx
  let _ : Algebra k Γ(X, U.1) :=
    ((X.baseRingToStructurePresheaf k).app (op U.1)).hom.toAlgebra
  let _ : Algebra k Γ(Z, U₂) :=
    ((Z.baseRingToStructurePresheaf k).app (op U₂)).hom.toAlgebra
  obtain ⟨hU₂, e, he1, he2⟩ := affine_diagProd_open k H U
  obtain ⟨hπe, hker_mem, bwd, hbwd_diff⟩ :=
    exists_diagonalConormalBwd k Δ hΔ1 hΔ2 U hU₂ e he1 he2
  have hΔU₂_aff : IsAffineOpen (Δ ⁻¹ᵁ U₂) := (hΔU U.1).symm ▸ U.2
  let ρ : Γ(X, Δ ⁻¹ᵁ U₂) ≃+* Γ(X, U.1) :=
    (X.presheaf.mapIso (eqToIso (hΔU U.1).symm).op).commRingCatIsoToRingEquiv
  have hρ_app : ∀ b : Γ(Z, U₂), ρ (Δ.app U₂ b) = Δ.appLE U₂ U.1 (hΔU U.1).ge b := fun b ↦ by
    change X.presheaf.map (eqToHom (hΔU U.1).symm).op (Δ.app U₂ b) = _
    rw [← CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
  let eΩ : Ω[Γ(X, U.1)⁄k] ≃ₗ[Γ(X, U.1)] Γ(X.relativeDifferentials k, U.1) :=
    relativeDifferentialsSectionsEquiv k X U
  let fwd : Ω[Γ(X, U.1)⁄k] →ₗ[Γ(X, U.1)] Γ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf, U.1) :=
    { toFun ω := φ.app U.1 (eΩ ω)
      map_add' ω₁ ω₂ := by rw [eΩ.map_add, map_add]
      map_smul' r ω := by
        rw [RingHom.id_apply, eΩ.map_smul, Scheme.Modules.Hom.app_smul] }
  have hfwd_D : ∀ a : Γ(X, U.1),
      fwd (KaehlerDifferential.D k Γ(X, U.1) a) =
        Δ.pullbackSectionsLE Δ.ker.sheaf U₂ U.1 (hΔU U.1).ge (diffSec U.1 a) := fun a ↦ by
    change φ.app U.1 (eΩ (KaehlerDifferential.D k Γ(X, U.1) a)) = _
    have hD := relativeDifferentialsSectionsEquiv_D k X U a
    exact (congrArg (φ.app U.1) hD).trans (hφd U.1 a)
  have hleft : bwd.comp fwd = LinearMap.id := by
    have hgen : ∀ a : Γ(X, U.1), bwd (fwd (KaehlerDifferential.D k Γ(X, U.1) a)) =
        KaehlerDifferential.D k Γ(X, U.1) a := fun a ↦ by
      rw [hfwd_D a, hbwd_diff a]
    refine LinearMap.ext fun ω ↦ ?_
    have hmem : ω ∈ Submodule.span Γ(X, U.1) (Set.range (KaehlerDifferential.D k Γ(X, U.1))) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨a, rfl⟩
      exact hgen a
    · simp
    · intro x y _ _ hx hy
      simp only [map_add, hx, hy]
    · intro r x _ hx
      simp only [_root_.map_smul, hx]
  have hright : fwd.comp bwd = LinearMap.id := by
    let pbEq := Δ.pullbackSectionsEquiv Δ.ker.sheaf hU₂ hΔU₂_aff
    let resU : Γ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf, U.1) →
        Γ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf, Δ ⁻¹ᵁ U₂) :=
      ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf).presheaf.map (eqToHom (hΔU U.1)).op
    have hsec : ∀ s : Γ(Δ.ker.sheaf, U₂),
        fwd (bwd (Δ.pullbackSectionsLE Δ.ker.sheaf U₂ U.1 (hΔU U.1).ge s)) =
          Δ.pullbackSectionsLE Δ.ker.sheaf U₂ U.1 (hΔU U.1).ge s := by
      intro s
      have hmem_z : e.symm (ιSec s) ∈
          (KaehlerDifferential.ideal k Γ(X, U.1)).restrictScalars Γ(X, U.1) := hker_mem s
      rw [← KaehlerDifferential.submodule_span_range_eq_ideal] at hmem_z
      have hmain : ∀ z : Γ(X, U.1) ⊗[k] Γ(X, U.1),
          z ∈ Submodule.span Γ(X, U.1)
              (Set.range fun v : Γ(X, U.1) ↦ (1 : Γ(X, U.1)) ⊗ₜ[k] v - v ⊗ₜ[k] 1) →
          ∀ (hzI : e z ∈ Δ.ker.sections U₂),
            fwd (bwd (Δ.pullbackSectionsLE Δ.ker.sheaf U₂ U.1 (hΔU U.1).ge
              (Δ.ker.sectionMk (e z) hzI))) =
            Δ.pullbackSectionsLE Δ.ker.sheaf U₂ U.1 (hΔU U.1).ge
              (Δ.ker.sectionMk (e z) hzI) := by
        intro z hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨v, rfl⟩ hzI
          have hs_eq : Δ.ker.sectionMk (e (1 ⊗ₜ[k] v - v ⊗ₜ[k] 1)) hzI = diffSec U.1 v :=
            hι_inj (by rw [hι_mk, map_sub, he2, he1]; exact (hι_mk _ _).symm)
          rw [hs_eq]
          have h1 : bwd (Δ.pullbackSectionsLE Δ.ker.sheaf U₂ U.1 (hΔU U.1).ge
              (diffSec U.1 v)) = KaehlerDifferential.D k Γ(X, U.1) v := by
            rw [← hfwd_D v]
            exact congrArg (fun f : _ →ₗ[_] _ ↦ f (KaehlerDifferential.D k Γ(X, U.1) v)) hleft
          rw [h1, hfwd_D v]
        · intro hz0
          have hs0 : Δ.ker.sectionMk (e 0) hz0 = 0 :=
            hι_inj (by rw [hι_mk, map_zero, hι_zero])
          rw [hs0, map_zero, map_zero, map_zero]
        · intro x y hx hy ihx ihy hxy
          have hxI : e x ∈ Δ.ker.sections U₂ := by
            rw [Δ.ker.sections_eq_ideal ⟨U₂, hU₂⟩, Scheme.Hom.ker_apply]
            rw [KaehlerDifferential.submodule_span_range_eq_ideal] at hx
            have h0 : Δ.appLE U₂ U.1 (hΔU U.1).ge (e x) = 0 := by
              rw [hπe]; exact hx
            have hρ0 : ρ (Δ.app U₂ (e x)) = 0 := (hρ_app (e x)).trans h0
            exact ρ.injective (hρ0.trans (map_zero ρ).symm)
          have hyI : e y ∈ Δ.ker.sections U₂ := by
            rw [Δ.ker.sections_eq_ideal ⟨U₂, hU₂⟩, Scheme.Hom.ker_apply]
            rw [KaehlerDifferential.submodule_span_range_eq_ideal] at hy
            have h0 : Δ.appLE U₂ U.1 (hΔU U.1).ge (e y) = 0 := by
              rw [hπe]; exact hy
            have hρ0 : ρ (Δ.app U₂ (e y)) = 0 := (hρ_app (e y)).trans h0
            exact ρ.injective (hρ0.trans (map_zero ρ).symm)
          have hadd : Δ.ker.sectionMk (e (x + y)) hxy =
              Δ.ker.sectionMk (e x) hxI + Δ.ker.sectionMk (e y) hyI :=
            hι_inj (by rw [hι_mk, map_add, hι_add, hι_mk, hι_mk])
          rw [hadd, map_add, map_add, map_add, ihx hxI, ihy hyI]
        · intro u x hx ihx hux
          have hxI : e x ∈ Δ.ker.sections U₂ := by
            rw [Δ.ker.sections_eq_ideal ⟨U₂, hU₂⟩, Scheme.Hom.ker_apply]
            rw [KaehlerDifferential.submodule_span_range_eq_ideal] at hx
            have h0 : Δ.appLE U₂ U.1 (hΔU U.1).ge (e x) = 0 := by
              rw [hπe]; exact hx
            have hρ0 : ρ (Δ.app U₂ (e x)) = 0 := (hρ_app (e x)).trans h0
            exact ρ.injective (hρ0.trans (map_zero ρ).symm)
          have hsm : Δ.ker.sectionMk (e (u • x)) hux =
              p₁.appLE U.1 U₂ inf_le_left u • Δ.ker.sectionMk (e x) hxI := by
            refine hι_inj ?_
            rw [hι_mk, hι_smul, hι_mk]
            have hux' : u • x = (u ⊗ₜ[k] (1 : Γ(X, U.1))) * x := by
              rw [Algebra.smul_def]
              rfl
            rw [hux', map_mul, he1]
          rw [hsm, map_smulₛₗ]
          have hΔu : Δ.appLE U₂ U.1 (hΔU U.1).ge (p₁.appLE U.1 U₂ inf_le_left u) = u := by
            rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
              Scheme.Hom.appLE_eq_id_of_eq_id hΔ1, CommRingCat.id_apply]
          change fwd (bwd ((Δ.appLE U₂ U.1 (hΔU U.1).ge (p₁.appLE U.1 U₂ inf_le_left u)) • _)) =
            (Δ.appLE U₂ U.1 (hΔU U.1).ge (p₁.appLE U.1 U₂ inf_le_left u)) • _
          rw [hΔu, bwd.map_smul, fwd.map_smul, ihx hxI]
      have hs_mk : s = Δ.ker.sectionMk (e (e.symm (ιSec s)))
          (by rw [e.apply_symm_apply]; exact Δ.ker.sheafι_app_mem U₂ s) :=
        hι_inj (by rw [hι_mk, e.apply_symm_apply])
      conv_lhs => rw [hs_mk]
      conv_rhs => rw [hs_mk]
      exact hmain _ hmem_z _
    let resInv : Γ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf, Δ ⁻¹ᵁ U₂) →
        Γ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf, U.1) :=
      ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf).presheaf.map (eqToHom (hΔU U.1).symm).op
    have hmain_w : ∀ w, fwd (bwd (resInv (pbEq w))) = resInv (pbEq w) := by
      intro w
      induction w using TensorProduct.inductionOn with
      | add x y hx hy =>
        have hadd : pbEq (x + y) = pbEq x + pbEq y := pbEq.map_add x y
        dsimp only [resInv] at hx hy ⊢
        rw [hadd, map_add, bwd.map_add, fwd.map_add, hx, hy]
      | tmul a' s =>
        let a₀ : Γ(X, Δ ⁻¹ᵁ U₂) := a'
        let A_res := (ModuleCat.restrictScalars (Δ.app U₂).hom).obj
          (ModuleCat.of Γ(X, Δ ⁻¹ᵁ U₂) Γ(X, Δ ⁻¹ᵁ U₂))
        let oneA : A_res := (1 : Γ(X, Δ ⁻¹ᵁ U₂))
        let oneT : (ModuleCat.extendScalars (Δ.app U₂).hom).obj
            (.of Γ(Z, U₂) Γ(Δ.ker.sheaf, U₂)) := oneA ⊗ₜ[Γ(Z, U₂)] s
        have htm : pbEq (a' ⊗ₜ[Γ(Z, U₂)] s) = a₀ • pbEq oneT := by
          have heq : (a' ⊗ₜ[Γ(Z, U₂)] s :
                (ModuleCat.extendScalars (Δ.app U₂).hom).obj
                  (.of Γ(Z, U₂) Γ(Δ.ker.sheaf, U₂))) = a₀ • oneT := by
            let prodA : A_res := a₀ * 1
            have hmul : prodA = a' := mul_one a₀
            exact congrArg (· ⊗ₜ[Γ(Z, U₂)] s) hmul.symm
          exact (congrArg pbEq heq).trans (pbEq.map_smul a₀ oneT)
        rw [htm]
        have hpb1 : pbEq oneT = Δ.pullbackSections Δ.ker.sheaf U₂ s :=
          Δ.pullbackSectionsEquiv_one_tmul Δ.ker.sheaf hU₂ hΔU₂_aff s
        have hres_sm : resInv (a₀ • pbEq oneT) =
            ρ a₀ • Δ.pullbackSectionsLE Δ.ker.sheaf U₂ U.1 (hΔU U.1).ge s := by
          dsimp only [resInv]
          rw [hpb1, ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf).map_smul,
            Scheme.Hom.pullbackSectionsLE_apply]
          rfl
        rw [hres_sm, bwd.map_smul, fwd.map_smul, hsec s]
    refine LinearMap.ext fun t ↦ ?_
    have ht : t = resInv (pbEq (pbEq.symm (resU t))) := by
      rw [LinearEquiv.apply_symm_apply]
      dsimp only [resInv, resU]
      rw [← ((Scheme.Modules.pullback Δ).obj Δ.ker.sheaf).presheaf.map_comp_apply]
      have heq : (eqToHom (hΔU U.1)).op ≫ (eqToHom (hΔU U.1).symm).op = 𝟙 _ :=
        Subsingleton.elim _ _
      rw [heq, CategoryTheory.Functor.map_id]
      exact (ConcreteCategory.id_apply _).symm
    rw [ht]
    exact hmain_w _
  have hbij_fwd : Function.Bijective fwd :=
    Function.bijective_iff_has_inverse.mpr ⟨bwd,
      fun ω ↦ congrArg (fun f : _ →ₗ[_] _ ↦ f ω) hleft,
      fun t ↦ congrArg (fun f : _ →ₗ[_] _ ↦ f t) hright⟩
  have hbij_φ : Function.Bijective (φ.app U.1) := by
    have heq : (φ.app U.1 : _ → _) = fwd ∘ eΩ.symm := by
      ext s
      simp [fwd]
    rw [heq]
    exact hbij_fwd.comp eΩ.symm.bijective
  exact (ConcreteCategory.isIso_iff_bijective (φ.app U.1)).mpr hbij_φ

/-- **Global conormal isomorphism.** For any scheme `X` over `Spec k` and pullback square
`Z = X ×_k X` with diagonal `Δ : X ⟶ Z` that is a closed immersion (e.g. when `X` is separated),
there is a canonical isomorphism `Ω_{X/k} ≅ Δ^* (Δ.ker.sheaf)`. -/
def diagonalConormalIso {X Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ p₂ : Z ⟶ X} [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (X ↘ Spec (.of k)))
    (Δ : X ⟶ Z) [IsClosedImmersion Δ] (hΔ1 : Δ ≫ p₁ = 𝟙 X) (hΔ2 : Δ ≫ p₂ = 𝟙 X) :
    X.relativeDifferentials k ≅ (Scheme.Modules.pullback Δ).obj Δ.ker.sheaf :=
  have : IsIso (diagonalConormalHom k Δ hΔ1 hΔ2) :=
    Scheme.Modules.Hom.isIso_of_isBasis (diagonalConormalHom k Δ hΔ1 hΔ2)
      (B := fun U : X.affineOpens ↦ U.1)
      (by convert X.isBasis_affineOpens; ext W; simp [Scheme.affineOpens])
      (fun U ↦ isIso_diagonalConormalHom_app k H Δ hΔ1 hΔ2 U)
  asIso (diagonalConormalHom k Δ hΔ1 hΔ2)

/-- On a connected smooth proper curve `C` over `k`, the diagonal `Δ : C ⟶ C ×_k C` is a closed
immersion whose ideal sheaf is effective Cartier, and `Δ^* [Δ.ker] = [Ω_{C/k}]`. -/
theorem pullback_diagonal_ker_eq_relativeDifferentials {C Z : Scheme.{u}}
    [Scheme.Over C (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    {p₁ p₂ : Z ⟶ C} [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (H : IsPullback p₁ p₂ (C ↘ Spec (.of k)) (C ↘ Spec (.of k)))
    (Δ : C ⟶ Z) (hΔ1 : Δ ≫ p₁ = 𝟙 C) (hΔ2 : Δ ≫ p₂ = 𝟙 C) :
    IsClosedImmersion Δ ∧ Δ.ker.IsEffectiveCartier ∧
      ∀ (hΔ : Δ.ker.IsEffectiveCartier),
        LineBundleClass.pullback Δ (LineBundleClass.mk hΔ.toInvertibleSheaf) =
          LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k C) := by
  have _ : IsSeparated (C ↘ Spec (.of k)) := inferInstance
  have _ : IsSeparated p₁ := MorphismProperty.of_isPullback H.flip inferInstance
  have _ : SmoothOfRelativeDimension 1 p₁ := MorphismProperty.of_isPullback H.flip inferInstance
  have _ : IsClosedImmersion Δ := Δ.isClosedImmersion_of_comp_eq_id hΔ1
  have hrel : Δ.ker.IsRelativeEffectiveCartier p₁ :=
    Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension (f := p₁) Δ hΔ1
  refine ⟨inferInstance, hrel.isEffectiveCartier, fun hΔ ↦ ?_⟩
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff,
    InvertibleSheaf.pullback_obj_obj,
    Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj,
    InvertibleSheaf.relativeDifferentials_obj k C]
  exact ⟨(diagonalConormalIso k H Δ hΔ1 hΔ2).symm⟩

end DiagonalConormal

end AlgebraicGeometry
