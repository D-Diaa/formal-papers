module

public import PaperLib.RepresentationTheory.Quiver.EuclideanTame
public import PaperLib.RepresentationTheory.Quiver.KroneckerTube
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Basic

import PaperLib.RepresentationTheory.Quiver.EuclideanDefect
import PaperLib.RepresentationTheory.Quiver.HereditaryDuality
import PaperLib.RepresentationTheory.Quiver.KroneckerDefect
import PaperLib.RepresentationTheory.Quiver.RegularSimple
import PaperLib.RepresentationTheory.Quiver.RegularTranslate
import PaperLib.RepresentationTheory.Quiver.RegularTubeRealization
import PaperLib.RepresentationTheory.Quiver.RegularTubeSubcategory
import PaperLib.RepresentationTheory.Quiver.StandardResolution
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.CategoryTheory.Exact.Functor
import TauCeti.CategoryTheory.Exact.YonedaExt.Abelian
import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum
import TauCeti.RepresentationTheory.Quiver.Kronecker.EulerForm
import TauCeti.RepresentationTheory.Quiver.Kronecker.Line

/-!
# Regular Tube Decomposition of Euclidean Path Algebras and Sharpness Witnesses

Establishes the Auslander--Reiten regular tube decomposition for Euclidean path algebras over
algebraically closed fields under standard Lean axioms, together with explicit witnesses for the
Kronecker quiver:

1. **Regular tube decomposition (`euclidean_regular_tube_decomposition`,
   `exists_isExactRegularTube_of_isRegularIndec`)**:
   Over an algebraically closed field $k$ and a Euclidean quiver $Q$, the regular indecomposables
   of `pathAlgebra k Q` are covered by finitely many non-homogeneous exact regular tubes
   (`2 ≤ r i`) and a family of homogeneous exact regular tubes (`r = 1`).
2. **Kronecker tube base case (`isExactRegularTube_kroneckerTube`)**:
   Over an *arbitrary* field $k$, `kroneckerTube k` forms an exact regular tube of rank `1`
   (`IsExactRegularTube 1 (kroneckerTube k)`).
3. **Algebraic-closure sharpness counterexample (`not_exists_tubeCat_equiv_regularIndec_rat`)**:
   Over `ℚ`, the regular simple representation `ℚ² ⇉ ℚ²` given by `(J, I)` with `J² = -I` has
   endomorphism field `ℚ(i)` and cannot belong to any exact regular tube equivalent to
   `TubeCat ℚ r`, refuting `exists_isExactRegularTube_of_isRegularIndec` when `[IsAlgClosed k]` is
   dropped.

## Main declarations

* `RepresentationTheory.Quiver.euclidean_regular_tube_decomposition`,
  `RepresentationTheory.Quiver.exists_isExactRegularTube_of_isRegularIndec`.
* `RepresentationTheory.Quiver.isExactRegularTube_kroneckerTube`.
* `RepresentationTheory.Quiver.not_exists_tubeCat_equiv_regularIndec_rat`.

## References

* C. M. Ringel, *Tame Algebras and Integral Quadratic Forms*, Lecture Notes in Math. **1099**,
  Springer (1984), §3.6.
* D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative Algebras*,
  Vol. 2: *Tubes and Concealed Algebras of Euclidean Type*, LMS Student Texts **71**,
  Cambridge Univ. Press (2007), Ch. XI–XIII.
-/

public section

namespace RepresentationTheory.Quiver

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti TauCeti.Quiver
open TauCeti.QuiverRep TauCeti.ExactStructure PaperLib PaperLib.RepresentationTheory.Quiver
open Function (iterate_succ_apply iterate_succ_apply' iterate_add_apply iterate_zero_apply)
open scoped BigOperators ZeroObject ModuleCat

universe u v w

/-! ### 1. Regular Tube Decomposition of Euclidean Path Algebras -/

section RegularTubeDecomposition

private lemma iterate_arTransObj_mem_orbitTube
    {k : Type (max u v w)} [Field k] [IsAlgClosed k] {Q : Type v} [_root_.Quiver.{w} Q]
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS : isRegularSimple k (pathAlgebra k Q) S)
    {T : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hT : isRegularSimple k (pathAlgebra k Q) T) (t : ℕ)
    (hiso : Nonempty ((arTransObj k)^[t] S.obj ≅ T.obj)) :
    orbitTube.{u, v, w} hS T := by
  have _ : FiniteDimensional k S.obj := (ModuleCat.finDimProp_iff k (pathAlgebra k Q) _).mp S.2
  have haux : ∀ m : ℕ, ∃ u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS),
      Nonempty ((arTransObj k)^[m] S.obj ≅ (orbitSimple.{u, v, w} hS u).obj) := by
    intro m
    induction m with
    | zero =>
      exact ⟨⟨0⟩, ⟨eqToIso ((iterate_zero_apply (arTransObj k) S.obj).trans
        (congrArg (·.obj) (orbitSimple_zero.{u, v, w} hS)).symm)⟩⟩
    | succ m ih =>
      obtain ⟨u, ⟨eu⟩⟩ := ih
      have _ : FiniteDimensional k ((arTransObj k)^[m] S.obj) :=
        finiteDimensional_iterate_arTransObj k m S.obj
      have _ : FiniteDimensional k (orbitSimple.{u, v, w} hS u).obj :=
        (ModuleCat.finDimProp_iff k (pathAlgebra k Q) _).mp (orbitSimple.{u, v, w} hS u).2
      obtain ⟨e1⟩ := nonempty_iso_arTransObj_of_iso k eu
      obtain ⟨e2⟩ := nonempty_iso_arTransObj_orbitSimple.{u, v, w} hS u
      exact ⟨⟨u.val - 1⟩, ⟨eqToIso (iterate_succ_apply' (arTransObj k) m S.obj) ≪≫ e1 ≪≫ e2⟩⟩
  obtain ⟨u, ⟨eu⟩⟩ := haux t
  obtain ⟨e⟩ := hiso
  exact (regularSimple_mem_orbitTube_iff.{u, v, w} hS hT).mpr ⟨u, ⟨e.symm ≪≫ eu⟩⟩

/-- **Auslander--Reiten regular tube decomposition**: for any algebraically closed field $k$ and any
Euclidean quiver $Q$, there exist finitely many non-homogeneous exact regular tubes of ranks
`r i ≥ 2` such that every regular indecomposable left `pathAlgebra k Q`-module lies either in one
of these non-homogeneous tubes or in a homogeneous exact regular tube of rank `1`. -/
theorem euclidean_regular_tube_decomposition
    (k : Type (max u v w)) [Field k] [IsAlgClosed k]
    (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q] :
    ∃ (n : ℕ) (r : Fin n → ℕ)
      (Tube : Fin n → ObjectProperty ((ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)),
      (∀ i, 2 ≤ r i ∧ IsExactRegularTube.{u, v, w} (r i) (Tube i)) ∧
      ∀ ⦃R : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory⦄,
        isRegularIndec k (pathAlgebra k Q) R →
        (∃ i, Tube i R) ∨
          ∃ H : ObjectProperty ((ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory),
            IsExactRegularTube.{u, v, w} 1 H ∧ H R := by
  obtain ⟨n, S, hS, hge2, _, hcov⟩ :=
    exists_finite_nonhomogeneous_regularSimple_orbits.{u, v, w} k Q
  refine ⟨n, fun i ↦ regularSimplePeriod.{u, v, w} (hS i), fun i ↦ orbitTube.{u, v, w} (hS i),
    fun i ↦ ⟨hge2 i, isExactRegularTube_orbitTube.{u, v, w} (hS i)⟩, fun R hR ↦ ?_⟩
  let _ : (ModuleCat.finDimProp k (pathAlgebra k Q)).IsClosedUnderFiniteProducts := .mk'
  have hRegClass : regularClass k (pathAlgebra k Q) R :=
    PaperLib.CategoryTheory.ObjectProperty.le_addClosure (isRegularIndec k (pathAlgebra k Q)) R hR
  have hnzR : ¬ IsZero R := fun hz ↦ ((isRegularIndec_iff k (pathAlgebra k Q) R).mp hR).1.1 hz
  obtain ⟨T, hT, ι, hmono⟩ := exists_isRegularSimple_mono_of_regularClass.{u, v, w}
    (totalDim.{u, v, w} k Q R.obj) R (le_refl _) hRegClass hnzR
  have hnt : ¬ Subsingleton (T ⟶ R) := fun hsub ↦ hT.not_isZero <| by
    have hι0_hom : ι.hom = 0 := congrArg (·.hom) (hsub.elim ι 0)
    have hTid : (𝟙 T.obj) = 0 := (cancel_mono ι.hom).mp (by simp [hι0_hom])
    exact (IsZero.iff_id_eq_zero T).mpr ((ModuleCat.finDimProp k (pathAlgebra k Q)).hom_ext hTid)
  by_cases hp : 2 ≤ regularSimplePeriod.{u, v, w} hT
  · obtain ⟨i, t, he⟩ := hcov hT hp
    have hT_mem : orbitTube.{u, v, w} (hS i) T :=
      iterate_arTransObj_mem_orbitTube.{u, v, w} (hS i) hT t he
    refine Or.inl ⟨i, ?_⟩
    by_contra hnot
    exact hnt (orbitTube_hom_orthogonal_right.{u, v, w} (hS i) hR hnot hT_mem)
  · have hpos := regularSimplePeriod_pos.{u, v, w} hT
    have hp1 : regularSimplePeriod.{u, v, w} hT = 1 := by omega
    refine Or.inr ⟨orbitTube.{u, v, w} hT, hp1 ▸ isExactRegularTube_orbitTube.{u, v, w} hT, ?_⟩
    have hT_mem : orbitTube.{u, v, w} hT T :=
      Eq.subst (motive := fun X ↦ orbitTube.{u, v, w} hT X)
        (orbitSimple_zero.{u, v, w} hT) (orbitTube_orbitSimple.{u, v, w} hT ⟨0⟩)
    by_contra hnot
    exact hnt (orbitTube_hom_orthogonal_right.{u, v, w} hT hR hnot hT_mem)

/-- Every regular indecomposable module over a Euclidean path algebra over an algebraically closed
field lies in an exact regular tube. -/
theorem exists_isExactRegularTube_of_isRegularIndec
    {k : Type (max u v w)} [Field k] [IsAlgClosed k]
    {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q]
    {R : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hR : isRegularIndec k (pathAlgebra k Q) R) :
    ∃ (r : ℕ)
      (Tube : ObjectProperty ((ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)),
      IsExactRegularTube.{u, v, w} r Tube ∧ Tube R := by
  obtain ⟨n, r, Tube, hTube, hCov⟩ := euclidean_regular_tube_decomposition.{u, v, w} k Q
  rcases hCov hR with ⟨i, hi⟩ | ⟨H, hH, hHR⟩
  · exact ⟨r i, Tube i, (hTube i).2, hi⟩
  · exact ⟨1, H, hH, hHR⟩

end RegularTubeDecomposition

/-! ### 2. Kronecker Tube Base Case (Arbitrary Field `k`) -/

section KroneckerBaseCase

local instance instFinDimFullSubObjERT {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) : FiniteDimensional k M.obj :=
  (ModuleCat.finDimProp_iff k Λ _).mp M.2

local instance instClosedUnderFiniteProductsFinDimERT (k Λ : Type u) [Field k] [Ring Λ]
    [Algebra k Λ] : (ModuleCat.finDimProp k Λ).IsClosedUnderFiniteProducts := .mk'

local instance instIsKrullSchmidtFinDimPropERT {k Λ : Type u} [Field k] [Ring Λ]
    [Algebra k Λ] : TauCeti.IsKrullSchmidt (ModuleCat.finDimProp k Λ).FullSubcategory := by
  refine (ModuleCat.finDimProp k Λ).isKrullSchmidt_fullSubcategory_of_exists_iso_biproduct
    fun X hX ↦ ?_
  have : FiniteDimensional k X := (ModuleCat.finDimProp_iff k Λ X).mp hX
  have : IsArtinian Λ X := isArtinian_of_tower k inferInstance
  obtain ⟨n, P, hP, ⟨e⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct X
  refine ⟨n, P, fun i ↦ (TauCeti.indecomposable_iff_isLocalRing_end (P i) ?_).mp (hP i), ⟨e⟩⟩
  have : FiniteDimensional k (P i) := (ModuleCat.finDimProp_iff k Λ (P i)).mp
    ((ModuleCat.finDimProp k Λ).prop_of_retract
      ⟨biproduct.ι P i ≫ e.inv, e.hom ≫ biproduct.π P i, by simp⟩ hX)
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_tower k inferInstance, isArtinian_of_tower k inferInstance⟩

private abbrev krQ : Type := Kronecker (Fin 2)

private abbrev krAlg (k : Type u) [Field k] : Type u := pathAlgebra k krQ

private abbrev krFM (k : Type u) [Field k] : Type (u + 1) :=
  (ModuleCat.finDimProp k (krAlg k)).FullSubcategory

private abbrev c₀ : CyclicQuiver 1 := cyclicVertex 1 0

private abbrev p₀ : Paths (CyclicQuiver 1) := (Paths.of (CyclicQuiver 1)).obj c₀

private lemma cyclicQuiver_one_subsingleton (u v : CyclicQuiver 1) : u = v := by
  ext; exact Subsingleton.elim _ _

private noncomputable abbrev fmHom {k : Type u} [Field k] {M N : krFM k} (f : M.obj ⟶ N.obj) :
    M ⟶ N :=
  (ModuleCat.finDimProp k (krAlg k)).homMk f

private lemma fm_ext {k : Type u} [Field k] {M N : krFM k} {f g : M ⟶ N} (h : f.hom = g.hom) :
    f = g :=
  (ModuleCat.finDimProp k (krAlg k)).hom_ext h

private lemma finMod_isZero_iff {k : Type u} [Field k] (M : krFM k) :
    IsZero M ↔ IsZero M.obj :=
  (IsZero.iff_id_eq_zero M).trans
    ⟨fun h ↦ (IsZero.iff_id_eq_zero M.obj).mpr (congrArg (·.hom) h),
     fun h ↦ fm_ext ((IsZero.iff_id_eq_zero M.obj).mp h)⟩

private lemma finMod_indec_iff {k : Type u} [Field k] (M : krFM k) :
    Indecomposable M ↔ Indecomposable M.obj := by
  simp only [indecomposable_iff_idempotent_eq_zero_or_id, finMod_isZero_iff]
  exact and_congr_right fun _ ↦ ⟨fun h e he ↦
    (h (fmHom e) (fm_ext he)).imp
      (congrArg InducedCategory.Hom.hom) (congrArg InducedCategory.Hom.hom),
    fun h e he ↦ (h e.hom (congrArg (·.hom) he)).imp fm_ext fm_ext⟩

private lemma eval_quiverRepFunctor_map {k : Type u} [Field k] {M N : ModuleCat.{u} (krAlg k)}
    (f : M ⟶ N) (v : krQ) :
    ((quiverRepFunctor k krQ).map f).app ((Paths.of krQ).obj v) =
      ModuleCat.ofHom (vertexComponentMap (Q := krQ) k f.hom v) := by
  rw [quiverRepFunctor_map]
  exact quiverRepHomOfModule_app k krQ f.hom v

private lemma fullSub_shortExact_map {C : Type*} [Category* C] [Abelian C]
    (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
    {S : ShortComplex P.FullSubcategory} (hS : S.ShortExact) :
    (S.map P.ι).ShortExact :=
  have := hS.mono_f
  have := hS.epi_g
  have := P.preservesKernels_ι
  have := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  have := P.preservesEpimorphisms_ι_of_isNormalMonoCategory
  .mk' (ShortComplex.exact_of_f_is_kernel _ (KernelFork.mapIsLimit (.ofι S.f S.zero)
    hS.fIsKernel P.ι)) (P.ι.map_mono S.f) (P.ι.map_epi S.g)

private lemma fullSub_shortExact_of_map {C : Type*} [Category* C] [Abelian C]
    (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
    [P.IsClosedUnderFiniteProducts] {S : ShortComplex P.FullSubcategory}
    (hS : (S.map P.ι).ShortExact) : S.ShortExact :=
  (ExactStructure.abelian_conflation S).mp
    ((TauCeti.ExactStructure.reflectsConflations_abelian_of_faithful P.ι).reflects_conflation
      ((ExactStructure.abelian_conflation (S.map P.ι)).mpr hS))

private noncomputable abbrev krArrow₁ {k : Type u} [Field k] (M : ModuleCat.{u} (krAlg k)) :
    vertexComponent (Q := krQ) k M Kronecker.src →ₗ[k]
      vertexComponent (Q := krQ) k M Kronecker.tgt :=
  pathMap (Q := krQ) k M (Kronecker.arrowPath (A := Fin 2) 1)

private lemma krArrow₁_naturality_apply {k : Type u} [Field k] {M N : ModuleCat.{u} (krAlg k)}
    (f : M ⟶ N) (x : vertexComponent (Q := krQ) k M Kronecker.src) :
    vertexComponentMap (Q := krQ) k f.hom Kronecker.tgt (krArrow₁ M x) =
      krArrow₁ N (vertexComponentMap (Q := krQ) k f.hom Kronecker.src x) :=
  LinearMap.congr_fun
    (vertexComponentMap_comp_pathMap (Q := krQ) k f.hom (Kronecker.arrowPath (A := Fin 2) 1)) x

private noncomputable def biproduct_finDimProp_iso {k : Type u} [Field k] {n : ℕ}
    (A : Fin n → krFM k) : (⨁ A).obj ≅ ⨁ (fun i ↦ (A i).obj) :=
  (ModuleCat.finDimProp k (krAlg k)).ι.mapBiproduct A

private noncomputable def biprod_finDimProp_iso {k : Type u} [Field k] (X Y : krFM k) :
    (X ⊞ Y).obj ≅ X.obj ⊞ Y.obj :=
  let _ : PreservesBinaryBiproducts (ModuleCat.finDimProp k (krAlg k)).ι :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  (ModuleCat.finDimProp k (krAlg k)).ι.mapBiprod X Y

private lemma indecomposable_of_kroneckerTotalDim_eq_one {k : Type u} [Field k] (X : krFM k)
    (h1 : kroneckerTotalDim X.obj = 1) : Indecomposable X := by
  obtain ⟨n, A, hInd, ⟨e⟩⟩ := IsKrullSchmidt.exists_iso_biproduct X
  have hsum : ∑ i : Fin n, kroneckerTotalDim (A i).obj = 1 := by
    have hfd (i : Fin n) : FiniteDimensional k (A i).obj := inferInstance
    let e' := (ModuleCat.finDimProp k (krAlg k)).ι.mapIso e
    change kroneckerTotalDim ((ModuleCat.finDimProp k (krAlg k)).ι.obj X) = 1 at h1
    rw [kroneckerTotalDim_eq_of_iso (e' ≪≫ biproduct_finDimProp_iso A),
      kroneckerTotalDim_biproduct] at h1
    exact h1
  have hge : ∀ i : Fin n, 1 ≤ kroneckerTotalDim (A i).obj := fun i ↦ by
    have hiA : Indecomposable (A i) :=
      (IsKrullSchmidt.indecomposable_iff_isLocalRing_end _).mpr (hInd i)
    exact kroneckerTotalDim_pos_of_not_isZero (A i).obj ((finMod_indec_iff (A i)).mp hiA).1
  have hn : n = 1 := by
    have hle : n ≤ ∑ i : Fin n, kroneckerTotalDim (A i).obj := by
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ ↦ hge i
    rcases n with _ | m
    · simp at hsum
    · omega
  subst hn
  have hi0 : Indecomposable (A 0) :=
    (IsKrullSchmidt.indecomposable_iff_isLocalRing_end _).mpr (hInd 0)
  let bIso : (⨁ A) ≅ A 0 :=
    { hom := biproduct.π A 0
      inv := biproduct.ι A 0
      hom_inv_id := biproduct.hom_ext' _ _ fun i ↦ by
        fin_cases i; simp
      inv_hom_id := by simp }
  exact hi0.of_iso (e ≪≫ bIso).symm

private lemma split_ext_pushout_biprod {C : Type*} [Category* C] [Abelian C]
    [HasExt.{u} C] [EnoughProjectives C] {Z A B : C}
    (e : (ExactStructure.abelian C).Extension Z (A ⊞ B))
    (hB : Subsingleton (Ext.{u} Z B 1)) :
    ∃ e₁ : (ExactStructure.abelian C).Extension Z A, Nonempty (e.obj ≅ e₁.obj ⊞ B) := by
  let _ : Subsingleton ((ExactStructure.abelian C).Ext1 Z B) :=
    (ExactStructure.Ext1.abelianEquiv Z B).subsingleton_congr.mpr hB
  let e₁ := e.pushout (biprod.fst : A ⊞ B ⟶ A)
  have h0 : (ExactStructure.Ext1.mk e).pushout (biprod.snd : A ⊞ B ⟶ B) = 0 := Subsingleton.elim _ _
  have heq : ExactStructure.Ext1.mk e = (ExactStructure.Ext1.mk e₁).pushout biprod.inl := by
    calc ExactStructure.Ext1.mk e
        = (ExactStructure.Ext1.mk e).pushout (𝟙 (A ⊞ B)) :=
          (ExactStructure.Ext1.pushout_id _).symm
      _ = (ExactStructure.Ext1.mk e).pushout
            (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
          simp
      _ = (ExactStructure.Ext1.mk e).pushout (biprod.fst ≫ biprod.inl) +
            (ExactStructure.Ext1.mk e).pushout (biprod.snd ≫ biprod.inr) :=
          ExactStructure.Ext1.pushout_add _ _ _
      _ = (ExactStructure.Ext1.mk e₁).pushout biprod.inl +
            ((ExactStructure.Ext1.mk e).pushout biprod.snd).pushout biprod.inr := by
          rw [← ExactStructure.Ext1.pushout_pushout, ← ExactStructure.Ext1.pushout_pushout,
            ExactStructure.Ext1.pushout_mk]
      _ = (ExactStructure.Ext1.mk e₁).pushout biprod.inl := by
          rw [h0, ExactStructure.Ext1.zero_pushout, add_zero]
  have _ := e₁.shortExact.mono_f
  have hmono : Mono (biprod.map e₁.f (𝟙 B)) :=
    ⟨fun {W} u v huv ↦ biprod.hom_ext _ _
      ((cancel_mono e₁.f).mp (by simpa using huv =≫ biprod.fst))
      (by simpa using huv =≫ biprod.snd)⟩
  have hepi : Epi ((biprod.fst : e₁.obj ⊞ B ⟶ e₁.obj) ≫ e₁.g) :=
    have _ := e₁.shortExact.epi_g; epi_comp _ _
  have hzero : biprod.map e₁.f (𝟙 B) ≫ (biprod.fst ≫ e₁.g) = 0 := by
    apply biprod.hom_ext' <;> simp
  let fstFork {W : C} (k : W ⟶ e₁.obj ⊞ B)
      (hk : k ≫ (biprod.fst : e₁.obj ⊞ B ⟶ e₁.obj) ≫ e₁.g = 0) :
      KernelFork e₁.shortComplex.g :=
    KernelFork.ofι (k ≫ biprod.fst) (by simpa [Category.assoc] using hk)
  have hlim : IsLimit (KernelFork.ofι (biprod.map e₁.f (𝟙 B)) hzero) :=
    KernelFork.IsLimit.ofι _ _
      (fun k hk ↦ biprod.lift (e₁.shortExact.fIsKernel.lift (fstFork k hk)) (k ≫ biprod.snd))
      (fun k hk ↦ by
        apply biprod.hom_ext
        · rw [Category.assoc, biprod.map_fst, biprod.lift_fst_assoc]
          exact e₁.shortExact.fIsKernel.fac (fstFork k hk) WalkingParallelPair.zero
        · simp)
      (fun k hk m hm ↦ by
        apply biprod.hom_ext
        · simp only [biprod.lift_fst]
          apply (cancel_mono e₁.f).mp
          erw [e₁.shortExact.fIsKernel.fac (fstFork k hk) WalkingParallelPair.zero]
          simpa [fstFork, Fork.ι_ofι, Category.assoc] using hm =≫ biprod.fst
        · simpa using hm =≫ biprod.snd)
  let e' : (ExactStructure.abelian C).Extension Z (A ⊞ B) :=
    { obj := e₁.obj ⊞ B
      f := biprod.map e₁.f (𝟙 B)
      g := biprod.fst ≫ e₁.g
      zero := hzero
      conflation := (ExactStructure.abelian_conflation _).mpr
        (ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hlim) hmono hepi) }
  have hrel1 : (e₁.pushout biprod.inl).Rel e' :=
    ExactStructure.Extension.pushout_rel biprod.inl (by simp [e']) (by simp [e'])
  have hrel2 : e.Rel e' :=
    (ExactStructure.Ext1.mk_eq_mk_iff e e').mp
      (heq.trans ((ExactStructure.Ext1.pushout_mk e₁ biprod.inl).trans
        ((ExactStructure.Ext1.mk_eq_mk_iff _ _).mpr hrel1)))
  exact ⟨e₁, ⟨((ExactStructure.Extension.rel_iff e e').mp hrel2).choose⟩⟩

private lemma split_ext_pullback_biprod {C : Type*} [Category* C] [Abelian C]
    [HasExt.{u} C] [EnoughProjectives C] {A B Z : C}
    (e : (ExactStructure.abelian C).Extension (A ⊞ B) Z)
    (hB : Subsingleton (Ext.{u} B Z 1)) :
    ∃ e₁ : (ExactStructure.abelian C).Extension A Z, Nonempty (e.obj ≅ e₁.obj ⊞ B) := by
  let _ : Subsingleton ((ExactStructure.abelian C).Ext1 B Z) :=
    (ExactStructure.Ext1.abelianEquiv B Z).subsingleton_congr.mpr hB
  let e₁ := e.pullback (biprod.inl : A ⟶ A ⊞ B)
  have h0 : (ExactStructure.Ext1.mk e).pullback (biprod.inr : B ⟶ A ⊞ B) = 0 :=
    Subsingleton.elim _ _
  have heq : ExactStructure.Ext1.mk e = (ExactStructure.Ext1.mk e₁).pullback biprod.fst := by
    calc ExactStructure.Ext1.mk e
        = (ExactStructure.Ext1.mk e).pullback (𝟙 (A ⊞ B)) :=
          (ExactStructure.Ext1.pullback_id _).symm
      _ = (ExactStructure.Ext1.mk e).pullback
            (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
          simp
      _ = (ExactStructure.Ext1.mk e).pullback (biprod.fst ≫ biprod.inl) +
            (ExactStructure.Ext1.mk e).pullback (biprod.snd ≫ biprod.inr) :=
          ExactStructure.Ext1.pullback_add _ _ _
      _ = (ExactStructure.Ext1.mk e₁).pullback biprod.fst +
            ((ExactStructure.Ext1.mk e).pullback biprod.inr).pullback biprod.snd := by
          rw [← ExactStructure.Ext1.pullback_pullback, ← ExactStructure.Ext1.pullback_pullback,
            ExactStructure.Ext1.pullback_mk]
      _ = (ExactStructure.Ext1.mk e₁).pullback biprod.fst := by
          rw [h0, ExactStructure.Ext1.zero_pullback, add_zero]
  have _ := e₁.shortExact.mono_f
  have _ := e₁.shortExact.epi_g
  have hmono : Mono (e₁.f ≫ (biprod.inl : e₁.obj ⟶ e₁.obj ⊞ B)) := mono_comp _ _
  have hepi : Epi (biprod.map e₁.g (𝟙 B)) :=
    ⟨fun {W} u v huv ↦ biprod.hom_ext' _ _
      ((cancel_epi e₁.g).mp (by simpa using biprod.inl ≫= huv))
      (by simpa using biprod.inr ≫= huv)⟩
  have hzero : (e₁.f ≫ biprod.inl) ≫ biprod.map e₁.g (𝟙 B) = 0 := by simp
  let fstFork {W : C} (k : W ⟶ e₁.obj ⊞ B) (hk : k ≫ biprod.map e₁.g (𝟙 B) = 0) :
      KernelFork e₁.shortComplex.g :=
    KernelFork.ofι (k ≫ biprod.fst) (by
      have h1 := hk =≫ biprod.fst
      simpa [Category.assoc] using h1)
  have hlim : IsLimit (KernelFork.ofι (e₁.f ≫ biprod.inl) hzero) :=
    KernelFork.IsLimit.ofι _ _
      (fun k hk ↦ e₁.shortExact.fIsKernel.lift (fstFork k hk))
      (fun k hk ↦ by
        have hksnd : k ≫ biprod.snd = 0 := by simpa using hk =≫ biprod.snd
        have hkfac : e₁.shortExact.fIsKernel.lift (fstFork k hk) ≫ e₁.f = k ≫ biprod.fst :=
          e₁.shortExact.fIsKernel.fac (fstFork k hk) WalkingParallelPair.zero
        rw [← Category.assoc, hkfac]
        apply biprod.hom_ext
        · simp
        · simp [hksnd])
      (fun k hk m hm ↦ by
        apply (cancel_mono e₁.f).mp
        erw [e₁.shortExact.fIsKernel.fac (fstFork k hk) WalkingParallelPair.zero]
        simpa [fstFork, Fork.ι_ofι, Category.assoc] using hm =≫ biprod.fst)
  let e' : (ExactStructure.abelian C).Extension (A ⊞ B) Z :=
    { obj := e₁.obj ⊞ B
      f := e₁.f ≫ biprod.inl
      g := biprod.map e₁.g (𝟙 B)
      zero := hzero
      conflation := (ExactStructure.abelian_conflation _).mpr
        (ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hlim) hmono hepi) }
  have hrel1 : e'.Rel (e₁.pullback biprod.fst) :=
    ExactStructure.Extension.rel_pullback biprod.fst (by simp [e'])
      (by apply biprod.hom_ext' <;> simp [e'])
  have hrel2 : e.Rel e' :=
    (ExactStructure.Ext1.mk_eq_mk_iff e e').mp
      (heq.trans ((ExactStructure.Ext1.pullback_mk e₁ biprod.fst).trans
        ((ExactStructure.Ext1.mk_eq_mk_iff _ _).mpr hrel1.symm)))
  exact ⟨e₁, ⟨((ExactStructure.Extension.rel_iff e e').mp hrel2).choose⟩⟩

private lemma forall_eq_zero_of_sum_eq_zero_of_nonpos {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, f i ≤ 0) (hs : ∑ i ∈ s, f i = 0) : ∀ i ∈ s, f i = 0 := by
  intro i hi
  have hnonneg : ∀ j ∈ s, 0 ≤ -f j := fun j hj ↦ by linarith [hf j hj]
  have hneg : ∑ j ∈ s, -f j = 0 := by simp [hs]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hneg i hi
  omega

private lemma forall_eq_zero_of_sum_eq_zero_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hs : ∑ i ∈ s, f i = 0) : ∀ i ∈ s, f i = 0 :=
  fun i hi ↦ (Finset.sum_eq_zero_iff_of_nonneg hf).mp hs i hi

private lemma biprod_split_krFM {k : Type u} [Field k] {P₁ P₂ : ObjectProperty (krFM k)} {n : ℕ}
    (A : Fin n → krFM k) (hA : ∀ i, P₁ (A i) ∨ P₂ (A i)) :
    ∃ (m₁ m₂ : ℕ) (B₁ : Fin m₁ → krFM k) (B₂ : Fin m₂ → krFM k),
      (∀ j, P₁ (B₁ j)) ∧ (∀ j, P₂ (B₂ j)) ∧ Nonempty (⨁ A ≅ (⨁ B₁) ⊞ (⨁ B₂)) := by
  classical
  let f₁ (j : {i // P₁ (A i)}) := A j.1; let f₂ (j : {i // ¬ P₁ (A i)}) := A j.1
  let e₁ := Fintype.equivFin {i // P₁ (A i)}; let e₂ := Fintype.equivFin {i // ¬ P₁ (A i)}
  let eS : ⨁ A ≅ (⨁ f₁) ⊞ (⨁ f₂) := ⟨biprod.lift (biproduct.lift fun j ↦ biproduct.π A j.1)
    (biproduct.lift fun j ↦ biproduct.π A j.1), biproduct.lift fun i ↦ if h : P₁ (A i) then
      biprod.fst ≫ biproduct.π f₁ ⟨i, h⟩ else biprod.snd ≫ biproduct.π f₂ ⟨i, h⟩,
    biproduct.hom_ext _ _ fun i ↦ by by_cases h : P₁ (A i) <;> simp [f₁, f₂, h],
    by apply biprod.hom_ext <;> apply biprod.hom_ext' <;> apply biproduct.hom_ext <;>
      rintro ⟨i, h⟩ <;> simp [f₁, f₂, h]⟩
  exact ⟨_, _, fun l ↦ A (e₁.symm l).1, fun l ↦ A (e₂.symm l).1, fun l ↦ (e₁.symm l).2,
    fun l ↦ (hA (e₂.symm l).1).resolve_left (e₂.symm l).2, ⟨eS ≪≫ biprod.mapIso
      (biproduct.whiskerEquiv e₁ fun x ↦ eqToIso (congrArg f₁ (e₁.symm_apply_apply x)))
      (biproduct.whiskerEquiv e₂ fun x ↦ eqToIso (congrArg f₂ (e₂.symm_apply_apply x)))⟩⟩

private lemma subsingleton_dual_iff_krTube {k : Type u} [Field k] {V : Type u} [AddCommGroup V]
    [Module k V] : Subsingleton (Module.Dual k V) ↔ Subsingleton V :=
  ⟨fun h ↦ ⟨fun x y ↦ by_contra fun hne ↦ let b := Module.Basis.ofVectorSpace k V
    let ⟨j, hj⟩ := Finsupp.ne_iff.mp fun h0 ↦ sub_ne_zero.mpr hne (b.repr.injective (h0.trans
      (map_zero _).symm))
    hj (congrArg (· (x - y)) (h.elim (b.coord j) 0))⟩,
   fun h ↦ ⟨fun _ _ ↦ LinearMap.ext fun x ↦ by simp [h.elim x 0]⟩⟩

private lemma krTube_orth_S_inf_by_dim {k : Type u} [Field k] :
    ∀ (n : ℕ) (R : krFM k), kroneckerTotalDim R.obj ≤ n →
      isRegularIndec k (krAlg k) R → ¬ kroneckerTube k R →
      Subsingleton (R ⟶ kroneckerTubeSimple k) ∧ Subsingleton (kroneckerTubeSimple k ⟶ R) := by
  classical
  have := kroneckerTube_containsZero k
  have := kroneckerTube_isClosedUnderIsomorphisms k
  have := kroneckerTube_isClosedUnderExtensions k
  have := kroneckerTube_isClosedUnderKernels k
  have := kroneckerTube_isClosedUnderCokernels k
  have := kroneckerTube_isClosedUnderFiniteProducts k
  have := kroneckerTube_isStableUnderRetracts k
  have := instIsHereditaryPathAlgebra k krQ
  have := instIsHereditaryPathAlgebraOp k krQ
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro R hRn hRegR hnTubeR
  let G := quiverRepFunctor.{u, 0, 0, u} k krQ
  let S := kroneckerTubeSimple k
  obtain ⟨hsS, htS⟩ := kroneckerTubeSimple_dim k
  have hRegR' := (isRegularIndec_iff k (krAlg k) R).mp hRegR
  have hiR : Indecomposable R := hRegR'.1
  constructor
  · refine subsingleton_of_forall_eq 0 fun f ↦ by_contra fun hf0 ↦ ?_
    let im := LinearMap.range f.hom.hom
    let I_mod : ModuleCat.{u} (krAlg k) := ModuleCat.of (krAlg k) im
    have : FiniteDimensional k I_mod :=
      FiniteDimensional.of_injective (im.subtype.restrictScalars k) Subtype.val_injective
    let I : krFM k := ⟨I_mod, (ModuleCat.finDimProp_iff k (krAlg k) _).mpr inferInstance⟩
    let π : R ⟶ I :=
      (ModuleCat.finDimProp k (krAlg k)).homMk (ModuleCat.ofHom f.hom.hom.rangeRestrict)
    let ι : I ⟶ S := (ModuleCat.finDimProp k (krAlg k)).homMk (ModuleCat.ofHom im.subtype)
    have : Epi π.hom := (ModuleCat.epi_iff_surjective _).mpr f.hom.hom.surjective_rangeRestrict
    have : Mono ι.hom := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
    have hcomp : π ≫ ι = f := fm_ext rfl
    have hι_inj_v : ∀ v : krQ, Function.Injective (vertexComponentMap (Q := krQ) k ι.hom.hom v) :=
      fun v ↦ by
        have hm := ((evaluation (Paths krQ) (ModuleCat k)).obj ((Paths.of krQ).obj v)).map_mono
          (G.map ι.hom)
        change Mono ((G.map ι.hom).app ((Paths.of krQ).obj v)) at hm
        rw [eval_quiverRepFunctor_map] at hm
        exact (ModuleCat.mono_iff_injective _).mp hm
    have hds_le : kroneckerDimSrc I.obj ≤ 1 := by
      rw [kroneckerDimSrc_eq_finrank, ← hsS, kroneckerDimSrc_eq_finrank]
      exact LinearMap.finrank_le_finrank_of_injective (hι_inj_v Kronecker.src)
    have hdt_le : kroneckerDimTgt I.obj ≤ 1 := by
      rw [kroneckerDimTgt_eq_finrank, ← htS, kroneckerDimTgt_eq_finrank]
      exact LinearMap.finrank_le_finrank_of_injective (hι_inj_v Kronecker.tgt)
    have hkr1_inj : Function.Injective (krArrow₁ I.obj) := fun x y hxy ↦ (hι_inj_v Kronecker.src) <|
      (kroneckerTube_bijective_arrow1 (kroneckerTubeSimple_mem k)).1 <| by
        have hx := krArrow₁_naturality_apply ι.hom x
        have hy := krArrow₁_naturality_apply ι.hom y
        rw [← hx, ← hy, hxy]
    have hds_dt : kroneckerDimSrc I.obj ≤ kroneckerDimTgt I.obj := by
      rw [kroneckerDimSrc_eq_finrank, kroneckerDimTgt_eq_finrank]
      exact LinearMap.finrank_le_finrank_of_injective hkr1_inj
    have hI_nz : ¬ IsZero I.obj := fun h0 ↦ hf0 (by
      rw [← hcomp]
      exact fm_ext ((congrArg (· ≫ ι.hom) (h0.eq_of_tgt π.hom 0)).trans Limits.zero_comp))
    have htot_pos : 0 < kroneckerTotalDim I.obj := kroneckerTotalDim_pos_of_not_isZero I.obj hI_nz
    have hcases : (kroneckerDimSrc I.obj = 0 ∧ kroneckerDimTgt I.obj = 1) ∨
        (kroneckerDimSrc I.obj = 1 ∧ kroneckerDimTgt I.obj = 1) := by
      rw [kroneckerTotalDim_def] at htot_pos; omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h1s, h1t⟩
    · have hiI : Indecomposable I :=
        indecomposable_of_kroneckerTotalDim_eq_one I (by rw [kroneckerTotalDim_def, h0, h1])
      have hPI : isPreprojectiveIndec k (krAlg k) I :=
        (isPreprojectiveIndec_kronecker_iff I).mpr
          ⟨hiI, by rw [kroneckerDefect_def, h0, h1]; decide⟩
      have hsub := subsingleton_hom_of_not_preproj_preproj_kronecker hiR hRegR'.2.1 hPI
      exact hf0 (hcomp ▸ (congrArg (· ≫ ι) (hsub.elim π 0)).trans Limits.zero_comp)
    · have hsI' : Module.finrank k (vertexComponent (Q := krQ) k I.obj Kronecker.src) = 1 := by
        rwa [← kroneckerDimSrc_eq_finrank]
      have htI' : Module.finrank k (vertexComponent (Q := krQ) k I.obj Kronecker.tgt) = 1 := by
        rwa [← kroneckerDimTgt_eq_finrank]
      have hsS' : Module.finrank k (vertexComponent (Q := krQ) k S.obj Kronecker.src) = 1 := by
        rwa [← kroneckerDimSrc_eq_finrank]
      have htS' : Module.finrank k (vertexComponent (Q := krQ) k S.obj Kronecker.tgt) = 1 := by
        rwa [← kroneckerDimTgt_eq_finrank]
      have happ : ∀ v : krQ, IsIso ((G.map ι.hom).app ((Paths.of krQ).obj v)) := fun v ↦ by
        rw [eval_quiverRepFunctor_map]
        cases v
        · have hbij :
              Function.Bijective (vertexComponentMap (Q := krQ) k ι.hom.hom Kronecker.src) :=
            ⟨hι_inj_v Kronecker.src, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
              (hsI'.trans hsS'.symm)).mp (hι_inj_v Kronecker.src)⟩
          exact (LinearEquiv.ofBijective _ hbij).toModuleIso.isIso_hom
        · have hbij :
              Function.Bijective (vertexComponentMap (Q := krQ) k ι.hom.hom Kronecker.tgt) :=
            ⟨hι_inj_v Kronecker.tgt, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
              (htI'.trans htS'.symm)).mp (hι_inj_v Kronecker.tgt)⟩
          exact (LinearEquiv.ofBijective _ hbij).toModuleIso.isIso_hom
      have : ∀ v : Paths krQ, IsIso ((G.map ι.hom).app v) := happ
      have : IsIso (G.map ι.hom) := NatIso.isIso_of_isIso_app (G.map ι.hom)
      have : IsIso ι.hom := isIso_of_reflects_iso ι.hom G
      have hf_epi : Epi f.hom := by
        rw [← congrArg (·.hom) hcomp]
        exact epi_comp π.hom ι.hom
      let K_mod := Limits.kernel f.hom
      have : FiniteDimensional k K_mod :=
        FiniteDimensional.of_injective
          ((Limits.kernel.ι f.hom).hom.restrictScalars k)
          ((ModuleCat.mono_iff_injective (Limits.kernel.ι f.hom)).mp inferInstance)
      let K : krFM k := ⟨K_mod, (ModuleCat.finDimProp_iff k (krAlg k) _).mpr inferInstance⟩
      let sc : ShortComplex (ModuleCat.{u} (krAlg k)) :=
        ShortComplex.mk (Limits.kernel.ι f.hom) f.hom (Limits.kernel.condition f.hom)
      have hsc : sc.ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel sc (Limits.kernelIsKernel _))
          inferInstance hf_epi
      have hK_def : kroneckerDefect K.obj = 0 := by
        have hd := kroneckerDefect_shortExact hsc
        have hR0 := (isRegularIndec_kronecker_iff R).mp hRegR
        have hS0 := kroneckerTube_defect_eq_zero (kroneckerTubeSimple_mem k)
        change kroneckerDefect R.obj = kroneckerDefect K.obj +
          kroneckerDefect (kroneckerTubeSimple k).obj at hd
        omega
      have hK_tot : kroneckerTotalDim K.obj + 2 = kroneckerTotalDim R.obj := by
        have ht := kroneckerTotalDim_shortExact hsc
        have hS2 : kroneckerTotalDim S.obj = 2 := by
          rw [kroneckerTotalDim_def, hsS, htS]
        change kroneckerTotalDim R.obj = kroneckerTotalDim K.obj + kroneckerTotalDim S.obj at ht
        omega
      obtain ⟨m, A, hIndA, ⟨eK⟩⟩ := IsKrullSchmidt.exists_iso_biproduct K
      have hiA : ∀ j, Indecomposable (A j) := fun j ↦
        (IsKrullSchmidt.indecomposable_iff_isLocalRing_end _).mpr (hIndA j)
      have hA_nonpos : ∀ j, kroneckerDefect (A j).obj ≤ 0 := fun j ↦ by
        by_contra hlt
        have hPI : isPreinjectiveIndec k (krAlg k) (A j) :=
          (isPreinjectiveIndec_kronecker_iff (A j)).mpr ⟨hiA j, by omega⟩
        have hsub := subsingleton_hom_preinj_of_not_preinj_kronecker hPI hiR hRegR'.2.2
        let m₀ : A j ⟶ R := biproduct.ι A j ≫ eK.inv ≫ fmHom (Limits.kernel.ι f.hom)
        have : Mono (biproduct.ι A j) := inferInstance
        have : Mono eK.inv := inferInstance
        have : Mono (fmHom (Limits.kernel.ι f.hom) : K ⟶ R) :=
          (ModuleCat.finDimProp k (krAlg k)).ι.mono_of_mono_map
            (show Mono (Limits.kernel.ι f.hom) from inferInstance)
        have : Mono (eK.inv ≫ (fmHom (Limits.kernel.ι f.hom) : K ⟶ R)) := mono_comp _ _
        have hm0 : Mono m₀ := mono_comp (biproduct.ι A j) _
        have h0' : m₀ = 0 := hsub.elim m₀ 0
        exact (hiA j).1 ((IsZero.iff_id_eq_zero _).mpr
          ((cancel_mono m₀).mp (by simp [h0'])))
      have hsum_def : ∑ j : Fin m, kroneckerDefect (A j).obj = 0 := by
        have hb := kroneckerDefect_eq_of_iso ((ModuleCat.finDimProp k (krAlg k)).ι.mapIso eK ≪≫
          biproduct_finDimProp_iso A)
        rw [kroneckerDefect_biproduct] at hb
        change kroneckerDefect K.obj = ∑ i : Fin m, kroneckerDefect (A i).obj at hb
        linarith
      have hA_zero : ∀ j, kroneckerDefect (A j).obj = 0 := fun j ↦
        forall_eq_zero_of_sum_eq_zero_of_nonpos Finset.univ _ (fun i _ ↦ hA_nonpos i) hsum_def j
          (Finset.mem_univ j)
      have hA_reg : ∀ j, isRegularIndec k (krAlg k) (A j) := fun j ↦
        (isRegularIndec_kronecker_iff (A j)).mpr ⟨hiA j, hA_zero j⟩
      obtain ⟨m₁, m₂, B₁, B₂, hB₁, hB₂, ⟨eSplit⟩⟩ :=
        biprod_split_krFM (P₁ := kroneckerTube k)
          (P₂ := fun M ↦ isRegularIndec k (krAlg k) M ∧ ¬ kroneckerTube k M)
          A fun j ↦ if ht : kroneckerTube k (A j) then .inl ht else .inr ⟨hA_reg j, ht⟩
      let K_in : krFM k := ⨁ B₁
      let K_out : krFM k := ⨁ B₂
      have hK_in_tube : kroneckerTube k K_in :=
        (kroneckerTube k).prop_of_isLimit (biproduct.isLimit B₁) fun j ↦ hB₁ j.as
      have hK_iso : K ≅ K_in ⊞ K_out := eK ≪≫ eSplit
      have hB₂_sub : ∀ j, Subsingleton (B₂ j ⟶ S) := fun j ↦ by
        have hlt_tot : kroneckerTotalDim (B₂ j).obj < n := by
          have hb_out : kroneckerTotalDim K_out.obj = ∑ i, kroneckerTotalDim (B₂ i).obj := by
            rw [kroneckerTotalDim_eq_of_iso (biproduct_finDimProp_iso B₂),
              kroneckerTotalDim_biproduct]
          have hle_j : kroneckerTotalDim (B₂ j).obj ≤ kroneckerTotalDim K_out.obj := by
            rw [hb_out]
            exact Finset.single_le_sum (f := fun i ↦ kroneckerTotalDim (B₂ i).obj)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          have hK_bip := kroneckerTotalDim_eq_of_iso ((ModuleCat.finDimProp k (krAlg k)).ι.mapIso
            hK_iso ≪≫ biprod_finDimProp_iso K_in K_out)
          change kroneckerTotalDim K.obj = kroneckerTotalDim (K_in.obj ⊞ K_out.obj) at hK_bip
          rw [kroneckerTotalDim_biprod] at hK_bip
          omega
        exact (ih (kroneckerTotalDim (B₂ j).obj) hlt_tot (B₂ j) (le_refl _) (hB₂ j).1 (hB₂ j).2).1
      have hK_out_hom : Subsingleton (K_out.obj ⟶ S.obj) := by
        refine subsingleton_of_forall_eq 0 fun u ↦ ?_
        have hsub' : Subsingleton (K_out ⟶ S) := ⟨fun u₁ u₂ ↦ biproduct.hom_ext' _ _ fun j ↦
          (hB₂_sub j).elim _ _⟩
        have hu' : fmHom u = (0 : K_out ⟶ S) := hsub'.elim _ 0
        exact congrArg (·.hom) hu'
      have hK_out_tau : Subsingleton (K_out.obj ⟶ arTransObj k S.obj) := by
        obtain ⟨eτ⟩ := kroneckerTubeSimple_nonempty_iso_tau k
        exact ⟨fun u v ↦ (cancel_mono eτ.hom).mp (hK_out_hom.elim (u ≫ eτ.hom) (v ≫ eτ.hom))⟩
      have hExt_sub : Subsingleton (Ext.{u} S.obj K_out.obj 1) := by
        have : FiniteDimensional k (Ext.{u} (G.obj S.obj) (G.obj K_out.obj) 1) :=
          finiteDimensional_ext_one.{u, 0, 0, u}
            (isFinDim_quiverRepFunctor_obj k krQ S.obj inferInstance)
            (isFinDim_quiverRepFunctor_obj k krQ K_out.obj inferInstance)
        have : FiniteDimensional k (Ext.{u} S.obj K_out.obj 1) :=
          (LinearEquiv.ofBijective
            (G.mapExtLinearMap k S.obj K_out.obj 1)
            (G.mapExt_bijective_of_preservesProjectiveObjects S.obj K_out.obj 1)
          ).symm.finiteDimensional
        exact ((hereditaryARExtDualEquiv k S.obj K_out.obj).toEquiv.trans
          (Equiv.refl _)).subsingleton_congr.mp hK_out_tau |>
            subsingleton_dual_iff_krTube.mp
      let isoK_mod : K_mod ≅ K_in.obj ⊞ K_out.obj :=
        (ModuleCat.finDimProp k (krAlg k)).ι.mapIso hK_iso ≪≫
          biprod_finDimProp_iso K_in K_out
      let extR : (ExactStructure.abelian (ModuleCat.{u} (krAlg k))).Extension
          S.obj (K_in.obj ⊞ K_out.obj) :=
        { obj := R.obj
          f := isoK_mod.inv ≫ Limits.kernel.ι f.hom
          g := f.hom
          zero := by simp
          conflation := (ExactStructure.abelian_conflation _).mpr <|
            ShortComplex.shortExact_of_iso (ShortComplex.isoMk isoK_mod (Iso.refl R.obj)
              (Iso.refl S.obj) (by simp [sc]) (by simp [S, sc])) hsc }
      obtain ⟨e₁, ⟨eSplitR⟩⟩ := split_ext_pushout_biprod extR hExt_sub
      have hfd_M₁ : FiniteDimensional k e₁.obj :=
        (ModuleCat.finDimProp_iff k (krAlg k) _).mp
          ((ModuleCat.finDimProp k (krAlg k)).prop_X₂_of_shortExact e₁.shortExact K_in.2 S.2)
      let M₁ : krFM k := ⟨e₁.obj, (ModuleCat.finDimProp_iff k (krAlg k) _).mpr hfd_M₁⟩
      have hR_iso : R ≅ M₁ ⊞ K_out :=
        (ModuleCat.finDimProp k (krAlg k)).isoMk
          (eSplitR ≪≫ (biprod_finDimProp_iso M₁ K_out).symm)
      have hM₁_nz : ¬ IsZero M₁ := fun h0 ↦ (kroneckerTubeSimple_indec k).1 <| by
        have h0' : IsZero e₁.obj := (finMod_isZero_iff M₁).mp h0
        have : Epi e₁.g := e₁.shortExact.epi_g
        have hg0 : e₁.g = 0 := h0'.eq_of_src e₁.g 0
        exact (finMod_isZero_iff S).mpr ((IsZero.iff_id_eq_zero _).mpr
          ((cancel_epi e₁.g).mp (by simp [hg0])))
      have hK_out_z : IsZero K_out := by
        rcases hiR.2 M₁ K_out hR_iso with h1 | h2
        · exact absurd h1 hM₁_nz
        · exact h2
      have hK_tube : kroneckerTube k K := by
        let eKI : K ≅ K_in := hK_iso ≪≫
          ⟨biprod.fst, biprod.inl, biprod.hom_ext' _ _ (by simp) (hK_out_z.eq_of_src _ _),
            by simp⟩
        exact (kroneckerTube k).prop_of_iso eKI.symm hK_in_tube
      have hsc_fm : (ShortComplex.mk (fmHom (Limits.kernel.ι f.hom) : K ⟶ R) f
          (fm_ext (Limits.kernel.condition f.hom))).ShortExact :=
        fullSub_shortExact_of_map _ hsc
      exact hnTubeR
        ((kroneckerTube k).prop_X₂_of_shortExact hsc_fm hK_tube (kroneckerTubeSimple_mem k))
  · refine subsingleton_of_forall_eq 0 fun g ↦ by_contra fun hg0 ↦ ?_
    let im := LinearMap.range g.hom.hom
    let I_mod : ModuleCat.{u} (krAlg k) := ModuleCat.of (krAlg k) im
    have : FiniteDimensional k I_mod :=
      FiniteDimensional.of_injective (im.subtype.restrictScalars k) Subtype.val_injective
    let I : krFM k := ⟨I_mod, (ModuleCat.finDimProp_iff k (krAlg k) _).mpr inferInstance⟩
    let π : S ⟶ I :=
      (ModuleCat.finDimProp k (krAlg k)).homMk (ModuleCat.ofHom g.hom.hom.rangeRestrict)
    let ι : I ⟶ R := (ModuleCat.finDimProp k (krAlg k)).homMk (ModuleCat.ofHom im.subtype)
    have : Epi π.hom := (ModuleCat.epi_iff_surjective _).mpr g.hom.hom.surjective_rangeRestrict
    have : Mono ι.hom := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
    have hcomp : π ≫ ι = g := fm_ext rfl
    have hπ_sur_v : ∀ v : krQ, Function.Surjective (vertexComponentMap (Q := krQ) k π.hom.hom v) :=
      fun v ↦ by
        have he := ((evaluation (Paths krQ) (ModuleCat k)).obj ((Paths.of krQ).obj v)).map_epi
          (G.map π.hom)
        change Epi ((G.map π.hom).app ((Paths.of krQ).obj v)) at he
        rw [eval_quiverRepFunctor_map] at he
        exact (ModuleCat.epi_iff_surjective _).mp he
    have hds_le : kroneckerDimSrc I.obj ≤ 1 := by
      rw [kroneckerDimSrc_eq_finrank, ← hsS, kroneckerDimSrc_eq_finrank]
      exact LinearMap.finrank_le_finrank_of_surjective (hπ_sur_v Kronecker.src)
    have hdt_le : kroneckerDimTgt I.obj ≤ 1 := by
      rw [kroneckerDimTgt_eq_finrank, ← htS, kroneckerDimTgt_eq_finrank]
      exact LinearMap.finrank_le_finrank_of_surjective (hπ_sur_v Kronecker.tgt)
    have hkr1_sur : Function.Surjective (krArrow₁ I.obj) := fun z ↦ by
      obtain ⟨y, rfl⟩ := hπ_sur_v Kronecker.tgt z
      obtain ⟨x, hx⟩ := (kroneckerTube_bijective_arrow1 (kroneckerTubeSimple_mem k)).2 y
      refine ⟨vertexComponentMap (Q := krQ) k π.hom.hom Kronecker.src x, ?_⟩
      have hn := krArrow₁_naturality_apply π.hom x
      rw [← hn, hx]
    have hdt_ds : kroneckerDimTgt I.obj ≤ kroneckerDimSrc I.obj := by
      rw [kroneckerDimTgt_eq_finrank, kroneckerDimSrc_eq_finrank]
      exact LinearMap.finrank_le_finrank_of_surjective hkr1_sur
    have hI_nz : ¬ IsZero I.obj := fun h0 ↦ hg0 (by
      rw [← hcomp]
      exact fm_ext ((congrArg (π.hom ≫ ·) (h0.eq_of_src ι.hom 0)).trans Limits.comp_zero))
    have htot_pos : 0 < kroneckerTotalDim I.obj := kroneckerTotalDim_pos_of_not_isZero I.obj hI_nz
    have hcases : (kroneckerDimSrc I.obj = 1 ∧ kroneckerDimTgt I.obj = 0) ∨
        (kroneckerDimSrc I.obj = 1 ∧ kroneckerDimTgt I.obj = 1) := by
      rw [kroneckerTotalDim_def] at htot_pos; omega
    rcases hcases with ⟨h1, h0⟩ | ⟨h1s, h1t⟩
    · have hiI : Indecomposable I :=
        indecomposable_of_kroneckerTotalDim_eq_one I (by rw [kroneckerTotalDim_def, h0, h1])
      have hPI : isPreinjectiveIndec k (krAlg k) I :=
        (isPreinjectiveIndec_kronecker_iff I).mpr
          ⟨hiI, by rw [kroneckerDefect_def, h0, h1]; decide⟩
      have hsub := subsingleton_hom_preinj_of_not_preinj_kronecker hPI hiR hRegR'.2.2
      exact hg0 (hcomp ▸ (congrArg (π ≫ ·) (hsub.elim ι 0)).trans Limits.comp_zero)
    · have hsS' : Module.finrank k (vertexComponent (Q := krQ) k S.obj Kronecker.src) = 1 := by
        rwa [← kroneckerDimSrc_eq_finrank]
      have htS' : Module.finrank k (vertexComponent (Q := krQ) k S.obj Kronecker.tgt) = 1 := by
        rwa [← kroneckerDimTgt_eq_finrank]
      have hsI' : Module.finrank k (vertexComponent (Q := krQ) k I.obj Kronecker.src) = 1 := by
        rwa [← kroneckerDimSrc_eq_finrank]
      have htI' : Module.finrank k (vertexComponent (Q := krQ) k I.obj Kronecker.tgt) = 1 := by
        rwa [← kroneckerDimTgt_eq_finrank]
      have happ : ∀ v : krQ, IsIso ((G.map π.hom).app ((Paths.of krQ).obj v)) := fun v ↦ by
        rw [eval_quiverRepFunctor_map]
        cases v
        · have hbij :
              Function.Bijective (vertexComponentMap (Q := krQ) k π.hom.hom Kronecker.src) :=
            ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
              (hsS'.trans hsI'.symm)).mpr (hπ_sur_v Kronecker.src), hπ_sur_v Kronecker.src⟩
          exact (LinearEquiv.ofBijective _ hbij).toModuleIso.isIso_hom
        · have hbij :
              Function.Bijective (vertexComponentMap (Q := krQ) k π.hom.hom Kronecker.tgt) :=
            ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
              (htS'.trans htI'.symm)).mpr (hπ_sur_v Kronecker.tgt), hπ_sur_v Kronecker.tgt⟩
          exact (LinearEquiv.ofBijective _ hbij).toModuleIso.isIso_hom
      have : ∀ v : Paths krQ, IsIso ((G.map π.hom).app v) := happ
      have : IsIso (G.map π.hom) := NatIso.isIso_of_isIso_app (G.map π.hom)
      have : IsIso π.hom := isIso_of_reflects_iso π.hom G
      have hg_mono : Mono g.hom := by
        rw [← congrArg (·.hom) hcomp]
        exact mono_comp π.hom ι.hom
      let Q_mod := Limits.cokernel g.hom
      have : FiniteDimensional k Q_mod :=
        (Module.Finite.of_surjective ((Limits.cokernel.π g.hom).hom.restrictScalars k)
          ((ModuleCat.epi_iff_surjective (Limits.cokernel.π g.hom)).mp inferInstance))
      let Q : krFM k := ⟨Q_mod, (ModuleCat.finDimProp_iff k (krAlg k) _).mpr inferInstance⟩
      let sc : ShortComplex (ModuleCat.{u} (krAlg k)) :=
        ShortComplex.mk g.hom (Limits.cokernel.π g.hom) (Limits.cokernel.condition g.hom)
      have hsc : sc.ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel sc
          (Limits.cokernelIsCokernel _)) hg_mono inferInstance
      have hQ_def : kroneckerDefect Q.obj = 0 := by
        have hd := kroneckerDefect_shortExact hsc
        have hR0 := (isRegularIndec_kronecker_iff R).mp hRegR
        have hS0 := kroneckerTube_defect_eq_zero (kroneckerTubeSimple_mem k)
        change kroneckerDefect R.obj =
          kroneckerDefect (kroneckerTubeSimple k).obj + kroneckerDefect Q.obj at hd
        omega
      have hQ_tot : kroneckerTotalDim Q.obj + 2 = kroneckerTotalDim R.obj := by
        have ht := kroneckerTotalDim_shortExact hsc
        have hS2 : kroneckerTotalDim S.obj = 2 := by
          rw [kroneckerTotalDim_def, hsS, htS]
        change kroneckerTotalDim R.obj = kroneckerTotalDim S.obj + kroneckerTotalDim Q.obj at ht
        omega
      obtain ⟨m, A, hIndA, ⟨eQ⟩⟩ := IsKrullSchmidt.exists_iso_biproduct Q
      have hiA : ∀ j, Indecomposable (A j) := fun j ↦
        (IsKrullSchmidt.indecomposable_iff_isLocalRing_end _).mpr (hIndA j)
      have hA_nonneg : ∀ j, 0 ≤ kroneckerDefect (A j).obj := fun j ↦ by
        by_contra hlt
        have hPP : isPreprojectiveIndec k (krAlg k) (A j) :=
          (isPreprojectiveIndec_kronecker_iff (A j)).mpr ⟨hiA j, by omega⟩
        have hsub := subsingleton_hom_of_not_preproj_preproj_kronecker hiR hRegR'.2.1 hPP
        let p₀' : R ⟶ A j := fmHom (Limits.cokernel.π g.hom) ≫ eQ.hom ≫ biproduct.π A j
        have : Epi (fmHom (Limits.cokernel.π g.hom) : R ⟶ Q) :=
          (ModuleCat.finDimProp k (krAlg k)).ι.epi_of_epi_map
            (show Epi (Limits.cokernel.π g.hom) from inferInstance)
        have : Epi eQ.hom := inferInstance
        have : Epi (biproduct.π A j) := inferInstance
        have : Epi (eQ.hom ≫ biproduct.π A j) := epi_comp _ _
        have hp0 : Epi p₀' :=
          epi_comp (fmHom (Limits.cokernel.π g.hom)) (eQ.hom ≫ biproduct.π A j)
        have h0' : p₀' = 0 := hsub.elim p₀' 0
        exact (hiA j).1 ((IsZero.iff_id_eq_zero _).mpr
          ((cancel_epi p₀').mp (by simp [h0'])))
      have hsum_def : ∑ j : Fin m, kroneckerDefect (A j).obj = 0 := by
        have hb := kroneckerDefect_eq_of_iso ((ModuleCat.finDimProp k (krAlg k)).ι.mapIso eQ ≪≫
          biproduct_finDimProp_iso A)
        rw [kroneckerDefect_biproduct] at hb
        change kroneckerDefect Q.obj = ∑ i : Fin m, kroneckerDefect (A i).obj at hb
        linarith
      have hA_zero : ∀ j, kroneckerDefect (A j).obj = 0 := fun j ↦
        forall_eq_zero_of_sum_eq_zero_of_nonneg Finset.univ _ (fun i _ ↦ hA_nonneg i) hsum_def j
          (Finset.mem_univ j)
      have hA_reg : ∀ j, isRegularIndec k (krAlg k) (A j) := fun j ↦
        (isRegularIndec_kronecker_iff (A j)).mpr ⟨hiA j, hA_zero j⟩
      obtain ⟨m₁, m₂, B₁, B₂, hB₁, hB₂, ⟨eSplit⟩⟩ :=
        biprod_split_krFM (P₁ := kroneckerTube k)
          (P₂ := fun M ↦ isRegularIndec k (krAlg k) M ∧ ¬ kroneckerTube k M)
          A fun j ↦ if ht : kroneckerTube k (A j) then .inl ht else .inr ⟨hA_reg j, ht⟩
      let Q_in : krFM k := ⨁ B₁
      let Q_out : krFM k := ⨁ B₂
      have hQ_in_tube : kroneckerTube k Q_in :=
        (kroneckerTube k).prop_of_isLimit (biproduct.isLimit B₁) fun j ↦ hB₁ j.as
      have hQ_iso : Q ≅ Q_in ⊞ Q_out := eQ ≪≫ eSplit
      have hB₂_sub : ∀ j, Subsingleton (S ⟶ B₂ j) := fun j ↦ by
        have hlt_tot : kroneckerTotalDim (B₂ j).obj < n := by
          have hb_out : kroneckerTotalDim Q_out.obj = ∑ i, kroneckerTotalDim (B₂ i).obj := by
            rw [kroneckerTotalDim_eq_of_iso (biproduct_finDimProp_iso B₂),
              kroneckerTotalDim_biproduct]
          have hle_j : kroneckerTotalDim (B₂ j).obj ≤ kroneckerTotalDim Q_out.obj := by
            rw [hb_out]
            exact Finset.single_le_sum (f := fun i ↦ kroneckerTotalDim (B₂ i).obj)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          have hQ_bip := kroneckerTotalDim_eq_of_iso ((ModuleCat.finDimProp k (krAlg k)).ι.mapIso
            hQ_iso ≪≫ biprod_finDimProp_iso Q_in Q_out)
          change kroneckerTotalDim Q.obj = kroneckerTotalDim (Q_in.obj ⊞ Q_out.obj) at hQ_bip
          rw [kroneckerTotalDim_biprod] at hQ_bip
          omega
        exact (ih (kroneckerTotalDim (B₂ j).obj) hlt_tot (B₂ j) (le_refl _) (hB₂ j).1 (hB₂ j).2).2
      have hQ_out_hom : Subsingleton (S.obj ⟶ Q_out.obj) := by
        refine subsingleton_of_forall_eq 0 fun u ↦ ?_
        have hsub' : Subsingleton (S ⟶ Q_out) := ⟨fun u₁ u₂ ↦ biproduct.hom_ext _ _ fun j ↦
          (hB₂_sub j).elim _ _⟩
        have hu' : fmHom u = (0 : S ⟶ Q_out) := hsub'.elim _ 0
        exact congrArg (·.hom) hu'
      have hQ_out_tauInv : Subsingleton (arInvTransObj k S.obj ⟶ Q_out.obj) := by
        obtain ⟨eτi⟩ := kroneckerTubeSimple_nonempty_iso_tauInv k
        exact ⟨fun u v ↦ (cancel_epi eτi.inv).mp (hQ_out_hom.elim (eτi.inv ≫ u) (eτi.inv ≫ v))⟩
      have hS_tauQ : Subsingleton (S.obj ⟶ arTransObj k Q_out.obj) :=
        (hereditaryARAdjEquiv k S.obj Q_out.obj).toEquiv.subsingleton_congr.mp hQ_out_tauInv
      have hExt_sub : Subsingleton (Ext.{u} Q_out.obj S.obj 1) := by
        have : FiniteDimensional k (Ext.{u} (G.obj Q_out.obj) (G.obj S.obj) 1) :=
          finiteDimensional_ext_one.{u, 0, 0, u}
            (isFinDim_quiverRepFunctor_obj k krQ Q_out.obj inferInstance)
            (isFinDim_quiverRepFunctor_obj k krQ S.obj inferInstance)
        have : FiniteDimensional k (Ext.{u} Q_out.obj S.obj 1) :=
          (LinearEquiv.ofBijective
            (G.mapExtLinearMap k Q_out.obj S.obj 1)
            (G.mapExt_bijective_of_preservesProjectiveObjects Q_out.obj S.obj 1)
          ).symm.finiteDimensional
        exact ((hereditaryARExtDualEquiv k Q_out.obj S.obj).toEquiv.trans
          (Equiv.refl _)).subsingleton_congr.mp hS_tauQ |>
            subsingleton_dual_iff_krTube.mp
      let isoQ_mod : Q_mod ≅ Q_in.obj ⊞ Q_out.obj :=
        (ModuleCat.finDimProp k (krAlg k)).ι.mapIso hQ_iso ≪≫
          biprod_finDimProp_iso Q_in Q_out
      let extR : (ExactStructure.abelian (ModuleCat.{u} (krAlg k))).Extension
          (Q_in.obj ⊞ Q_out.obj) S.obj :=
        { obj := R.obj
          f := g.hom
          g := Limits.cokernel.π g.hom ≫ isoQ_mod.hom
          zero := by simp
          conflation := (ExactStructure.abelian_conflation _).mpr <|
            ShortComplex.shortExact_of_iso (ShortComplex.isoMk (Iso.refl S.obj) (Iso.refl R.obj)
              isoQ_mod (by simp [S, sc]) (by simp [sc])) hsc }
      obtain ⟨e₁, ⟨eSplitR⟩⟩ := split_ext_pullback_biprod extR hExt_sub
      have hfd_M₁ : FiniteDimensional k e₁.obj :=
        (ModuleCat.finDimProp_iff k (krAlg k) _).mp
          ((ModuleCat.finDimProp k (krAlg k)).prop_X₂_of_shortExact e₁.shortExact S.2 Q_in.2)
      let M₁ : krFM k := ⟨e₁.obj, (ModuleCat.finDimProp_iff k (krAlg k) _).mpr hfd_M₁⟩
      have hR_iso : R ≅ M₁ ⊞ Q_out :=
        (ModuleCat.finDimProp k (krAlg k)).isoMk
          (eSplitR ≪≫ (biprod_finDimProp_iso M₁ Q_out).symm)
      have hM₁_nz : ¬ IsZero M₁ := fun h0 ↦ (kroneckerTubeSimple_indec k).1 <| by
        have h0' : IsZero e₁.obj := (finMod_isZero_iff M₁).mp h0
        have : Mono e₁.f := e₁.shortExact.mono_f
        have hf0' : e₁.f = 0 := h0'.eq_of_tgt e₁.f 0
        exact (finMod_isZero_iff S).mpr ((IsZero.iff_id_eq_zero _).mpr
          ((cancel_mono e₁.f).mp (by simp [hf0'])))
      have hQ_out_z : IsZero Q_out := by
        rcases hiR.2 M₁ Q_out hR_iso with h1 | h2
        · exact absurd h1 hM₁_nz
        · exact h2
      have hQ_tube : kroneckerTube k Q := by
        let eQI : Q ≅ Q_in := hQ_iso ≪≫
          ⟨biprod.fst, biprod.inl, biprod.hom_ext' _ _ (by simp) (hQ_out_z.eq_of_src _ _),
            by simp⟩
        exact (kroneckerTube k).prop_of_iso eQI.symm hQ_in_tube
      have hsc_fm : (ShortComplex.mk g (fmHom (Limits.cokernel.π g.hom) : R ⟶ Q)
          (fm_ext (Limits.cokernel.condition g.hom))).ShortExact :=
        fullSub_shortExact_of_map _ hsc
      exact hnTubeR
        ((kroneckerTube k).prop_X₂_of_shortExact hsc_fm (kroneckerTubeSimple_mem k) hQ_tube)

private lemma preservesZeroMorphisms_of_isEquiv {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [HasZeroObject C₁]
    (F : C₁ ⥤ C₂) [F.IsEquivalence] :
    F.PreservesZeroMorphisms where
  map_zero X Y := by
    have h0 : IsZero (F.obj (0 : C₁)) := F.map_isZero (isZero_zero C₁)
    have h1 : F.map (0 : X ⟶ (0 : C₁)) = 0 := h0.eq_of_tgt _ 0
    calc F.map (0 : X ⟶ Y)
        = F.map ((0 : X ⟶ (0 : C₁)) ≫ (0 : (0 : C₁) ⟶ Y)) := by rw [Limits.zero_comp]
      _ = F.map (0 : X ⟶ (0 : C₁)) ≫ F.map (0 : (0 : C₁) ⟶ Y) := F.map_comp _ _
      _ = 0 := by rw [h1, Limits.zero_comp]

private lemma krTube_orth_lift_tubeCat {k : Type u} [Field k] {R : krFM k}
    (hRegR : isRegularIndec k (krAlg k) R) (hnTubeR : ¬ kroneckerTube k R) :
    ∀ (n : ℕ) (Y : TubeCat.{u} k 1),
      Module.finrank k (Y.obj.obj c₀) ≤ n →
      Subsingleton (R ⟶ ((kroneckerTubeEquivTubeCat k).inverse.obj Y).obj) ∧
        Subsingleton (((kroneckerTubeEquivTubeCat k).inverse.obj Y).obj ⟶ R) := by
  classical
  have := kroneckerTube_containsZero k
  have := kroneckerTube_isClosedUnderKernels k
  have := kroneckerTube_isClosedUnderCokernels k
  have := kroneckerTube_isClosedUnderFiniteProducts k
  have : (kroneckerTubeEquivTubeCat k).inverse.IsEquivalence :=
    (kroneckerTubeEquivTubeCat k).isEquivalence_inverse
  have : (kroneckerTubeEquivTubeCat k).inverse.PreservesZeroMorphisms :=
    preservesZeroMorphisms_of_isEquiv (kroneckerTubeEquivTubeCat k).inverse
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro Y hnY
  let FY := (kroneckerTubeEquivTubeCat k).inverse.obj Y
  by_cases h0 : Module.finrank k (Y.obj.obj c₀) = 0
  · have hsubY : ∀ v : CyclicQuiver 1, Subsingleton (Y.obj.obj v) := fun v ↦ by
      rw [cyclicQuiver_one_subsingleton v c₀]
      have : FiniteDimensional k (Y.obj.obj c₀) := isFinDim_iff.mp Y.property.1 c₀
      exact Module.finrank_zero_iff.mp h0
    have hzY : IsZero Y := (isZero_tubeCat_iff_forall_subsingleton Y).mpr hsubY
    have hzFY : IsZero FY.obj :=
      (kroneckerTube k).ι.map_isZero ((kroneckerTubeEquivTubeCat k).inverse.map_isZero hzY)
    exact ⟨⟨fun a b ↦ (hzFY.eq_of_tgt a 0).trans (hzFY.eq_of_tgt b 0).symm⟩,
      ⟨fun a b ↦ (hzFY.eq_of_src a 0).trans (hzFY.eq_of_src b 0).symm⟩⟩
  · have hnt0 : Nontrivial (Y.obj.obj c₀) :=
      Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h0)
    have hnzY : ¬ IsZero Y := fun hz ↦ by
      have : Subsingleton (Y.obj.obj c₀) :=
        ((isZero_tubeCat_iff_forall_subsingleton Y).mp hz) c₀
      exact false_of_nontrivial_of_subsingleton (Y.obj.obj c₀)
    obtain ⟨a, ι₀, hmono₀⟩ := exists_simple_mono_of_not_isZero hnzY
    let eS : tubeIndec k 1 0 0 ≅ tubeIndec k 1 a a :=
      (tubeIndecIsoAddMul (k := k) 1 0 0 a).symm ≪≫ eqToIso (by congr 1 <;> simp)
    let ι : tubeIndec k 1 0 0 ⟶ Y := eS.hom ≫ ι₀
    have hmono : Mono ι := mono_comp eS.hom ι₀
    let Q := Limits.cokernel ι
    let sc : ShortComplex (TubeCat.{u} k 1) :=
      ShortComplex.mk ι (Limits.cokernel.π ι) (Limits.cokernel.condition ι)
    have hsc : sc.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel sc
        (Limits.cokernelIsCokernel ι)) hmono inferInstance
    let sc' := (sc.map (kroneckerTubeEquivTubeCat k).inverse).map (kroneckerTube k).ι
    have hsc' : sc'.ShortExact := by
      have hsc_t : (sc.map (kroneckerTubeEquivTubeCat k).inverse).ShortExact :=
        hsc.map_of_exact (kroneckerTubeEquivTubeCat k).inverse
      exact fullSub_shortExact_map _ hsc_t
    have hdim_add : Module.finrank k (Y.obj.obj c₀) =
        Module.finrank k ((tubeIndec k 1 0 0).obj.obj c₀) +
          Module.finrank k (Q.obj.obj c₀) := by
      let ev := (evaluation (Paths (CyclicQuiver 1)) (ModuleCat k)).obj p₀
      have hsc_rep : ((sc.map (isTubeNilpotent k 1).ι).map ev).ShortExact :=
        (fullSub_shortExact_map _ hsc).map_of_exact ev
      have hfd1 : FiniteDimensional k (((sc.map (isTubeNilpotent k 1).ι).map ev).X₁) :=
        isFinDim_iff.mp (tubeIndec k 1 0 0).property.1 c₀
      have hfd2 : FiniteDimensional k (((sc.map (isTubeNilpotent k 1).ι).map ev).X₂) :=
        isFinDim_iff.mp Y.property.1 c₀
      have hfd3 : FiniteDimensional k (((sc.map (isTubeNilpotent k 1).ι).map ev).X₃) :=
        isFinDim_iff.mp Q.property.1 c₀
      have hsum_rk :=
        (LinearMap.ker
          (((sc.map (isTubeNilpotent k 1).ι).map ev).g.hom)).finrank_quotient_add_finrank
      rw [((((sc.map (isTubeNilpotent k 1).ι).map ev).g.hom).quotKerEquivOfSurjective
          hsc_rep.moduleCat_surjective_g).finrank_eq,
        ← hsc_rep.exact.moduleCat_range_eq_ker,
        (LinearEquiv.ofInjective _ hsc_rep.moduleCat_injective_f).finrank_eq.symm] at hsum_rk
      change Module.finrank k (Q.obj.obj c₀) +
        Module.finrank k ((tubeIndec k 1 0 0).obj.obj c₀) =
        Module.finrank k (Y.obj.obj c₀) at hsum_rk
      omega
    have hS1 : Module.finrank k ((tubeIndec k 1 0 0).obj.obj c₀) = 1 := by
      have hsum := sum_finrank_tubeIndec (k := k) (r := 1) 0 0
      have hcard1 : (Finset.univ : Finset (CyclicQuiver 1)) = {c₀} := by
        ext v; simp [cyclicQuiver_one_subsingleton v c₀]
      rw [hcard1, Finset.sum_singleton] at hsum; simpa using hsum
    have hQlt : Module.finrank k (Q.obj.obj c₀) < n := by omega
    obtain ⟨hRQ, hQR⟩ := ih _ hQlt Q (le_refl _)
    have hSorth := krTube_orth_S_inf_by_dim (kroneckerTotalDim R.obj) R (le_refl _) hRegR hnTubeR
    have hRS : Subsingleton (R ⟶ sc'.X₁) := by
      change Subsingleton (R ⟶ ((kroneckerTubeEquivTubeCat k).inverse.obj (tubeIndec k 1 0 0)).obj)
      rw [kroneckerTubeSimple_def]; exact hSorth.1
    have hSR : Subsingleton (sc'.X₁ ⟶ R) := by
      change Subsingleton (((kroneckerTubeEquivTubeCat k).inverse.obj (tubeIndec k 1 0 0)).obj ⟶ R)
      rw [kroneckerTubeSimple_def]; exact hSorth.2
    have := hsc'.mono_f
    have := hsc'.epi_g
    constructor
    · refine subsingleton_of_forall_eq 0 fun f ↦ ?_
      have hfQ : f ≫ sc'.g = 0 := hRQ.elim (f ≫ sc'.g) 0
      obtain ⟨u, hu⟩ := hsc'.exact.lift' f hfQ
      have hu0 : u = 0 := hRS.elim u 0
      rw [← hu, hu0, Limits.zero_comp]
    · refine subsingleton_of_forall_eq 0 fun g ↦ ?_
      have hSg : sc'.f ≫ g = 0 := hSR.elim (sc'.f ≫ g) 0
      obtain ⟨v, hv⟩ := hsc'.exact.desc' g hSg
      have hv0 : v = 0 := hQR.elim v 0
      rw [← hv, hv0, Limits.comp_zero]

private lemma krTube_hom_orthogonal (k : Type u) [Field k] :
    ∀ ⦃R U : krFM k⦄, isRegularIndec k (krAlg k) R → ¬ kroneckerTube k R →
      kroneckerTube k U → Subsingleton (R ⟶ U) := by
  intro R U hRegR hnTubeR hU
  let Y := (kroneckerTubeEquivTubeCat k).functor.obj ⟨U, hU⟩
  let e := (kroneckerTubeEquivTubeCat k).unitIso.app ⟨U, hU⟩
  have hsub := (krTube_orth_lift_tubeCat hRegR hnTubeR _ Y (le_refl _)).1
  exact ⟨fun f g ↦ (cancel_mono ((kroneckerTube k).ι.mapIso e).hom).mp
    (hsub.elim (f ≫ e.hom.hom) (g ≫ e.hom.hom))⟩

private lemma krTube_tauClosed (k : Type u) [Field k] :
    IsTauClosedClass k (krAlg k) (kroneckerTube k) := by
  rw [isTauClosedClass_iff]
  refine ⟨kroneckerTube_containsZero k, kroneckerTube_isStableUnderRetracts k, fun U hiU hU ↦ ?_⟩
  by_contra hnT
  let T : krFM k := ⟨arTransObj k U.obj, (ModuleCat.finDimProp_iff k (krAlg k) _).mpr inferInstance⟩
  have hRegU : isRegularIndec k (krAlg k) U :=
    (isRegularIndec_kronecker_iff U).mpr ⟨hiU, kroneckerTube_defect_eq_zero hU⟩
  have hRegT : isRegularIndec k (krAlg k) T := isRegularIndec_arTransObj hRegU
  let Y := (kroneckerTubeEquivTubeCat k).functor.obj ⟨U, hU⟩
  let e := (kroneckerTubeEquivTubeCat k).unitIso.app ⟨U, hU⟩
  have hsub' := (krTube_orth_lift_tubeCat hRegT hnT _ Y (le_refl _)).2
  have hsub_hom : Subsingleton (U.obj ⟶ T.obj) := ⟨fun f g ↦ by
    have hU' : Subsingleton (U ⟶ T) := ⟨fun a b ↦
      (cancel_epi ((kroneckerTube k).ι.mapIso e).inv).mp
        (hsub'.elim (e.inv.hom ≫ a) (e.inv.hom ≫ b))⟩
    exact congrArg (·.hom) (hU'.elim ((ModuleCat.finDimProp k (krAlg k)).homMk f)
      ((ModuleCat.finDimProp k (krAlg k)).homMk g))⟩
  have := instIsHereditaryPathAlgebra k krQ
  let G := quiverRepFunctor.{u, 0, 0, u} k krQ
  have hfdG : IsFinDim k krQ (G.obj U.obj) :=
    isFinDim_quiverRepFunctor_obj k krQ U.obj inferInstance
  have hExt_sub : Subsingleton (Ext.{u} U.obj U.obj 1) := by
    have : FiniteDimensional k (Ext.{u} (G.obj U.obj) (G.obj U.obj) 1) :=
      finiteDimensional_ext_one.{u, 0, 0, u} hfdG hfdG
    have : FiniteDimensional k (Ext.{u} U.obj U.obj 1) :=
      (LinearEquiv.ofBijective (G.mapExtLinearMap k U.obj U.obj 1)
        (G.mapExt_bijective_of_preservesProjectiveObjects U.obj U.obj 1)).symm.finiteDimensional
    exact ((hereditaryARExtDualEquiv k U.obj U.obj).toEquiv.trans
      (Equiv.refl _)).subsingleton_congr.mp hsub_hom |> subsingleton_dual_iff_krTube.mp
  have hExt0 : Module.finrank k (Ext.{u} (G.obj U.obj) (G.obj U.obj) 1) = 0 := by
    have hExt_sub' : Subsingleton (Ext.{u} (G.obj U.obj) (G.obj U.obj) 1) :=
      (LinearEquiv.ofBijective (G.mapExtLinearMap k U.obj U.obj 1)
        (G.mapExt_bijective_of_preservesProjectiveObjects U.obj U.obj 1)
      ).toEquiv.subsingleton_congr.mp hExt_sub
    exact Module.finrank_zero_of_subsingleton
  have heul := eulerForm_eq_finrank_hom_sub_finrank_ext_one.{u, 0, 0, u} hfdG hfdG
  have hd0 : (fun v ↦ (dimVector (G.obj U.obj) v : ℤ)) .src =
      (fun v ↦ (dimVector (G.obj U.obj) v : ℤ)) .tgt := by
    have hdef := kroneckerTube_defect_eq_zero hU
    rw [kroneckerDefect_def, kroneckerDimSrc_def, kroneckerDimTgt_def] at hdef
    exact sub_eq_zero.mp hdef
  have heul0 : eulerForm krQ (fun v ↦ (dimVector (G.obj U.obj) v : ℤ))
      (fun v ↦ (dimVector (G.obj U.obj) v : ℤ)) = 0 := by
    rw [← TauCeti.titsForm_def]
    exact (TauCeti.Quiver.Kronecker.titsForm_eq_zero_iff (A := Fin 2)
      (Fintype.card_fin 2) _).mpr hd0
  have hnt : Nontrivial (G.obj U.obj ⟶ G.obj U.obj) :=
    ⟨⟨𝟙 _, 0, fun h0 ↦ ((finMod_indec_iff U).mp hiU).1 ((IsZero.iff_id_eq_zero U.obj).mpr
      (G.map_injective (by simpa using h0)))⟩⟩
  have : FiniteDimensional k (G.obj U.obj ⟶ G.obj U.obj) :=
    TauCeti.QuiverRep.finiteDimensional_hom hfdG hfdG
  have hpos : 0 < Module.finrank k (G.obj U.obj ⟶ G.obj U.obj) := Module.finrank_pos
  omega

/-- Over an *arbitrary* field `k`, `kroneckerTube k` is an exact regular tube of rank `1` under
standard Lean axioms (providing an explicit rank-1 witness complementing
`euclidean_regular_tube_decomposition`). -/
theorem isExactRegularTube_kroneckerTube (k : Type u) [Field k] :
    IsExactRegularTube.{u, 0, 0} 1 (kroneckerTube k) where
  r_pos := Nat.one_pos
  containsZero := kroneckerTube_containsZero k
  closedUnderKernels := kroneckerTube_isClosedUnderKernels k
  closedUnderCokernels := kroneckerTube_isClosedUnderCokernels k
  closedUnderFiniteProducts := kroneckerTube_isClosedUnderFiniteProducts k
  closedUnderExtensions := kroneckerTube_isClosedUnderExtensions k
  le_regularClass := kroneckerTube_le_regularClass k
  tauClosed := krTube_tauClosed k
  hom_orthogonal := krTube_hom_orthogonal k
  equivTubeCat := ⟨kroneckerTubeEquivTubeCat k⟩

end KroneckerBaseCase

/-! ### 3. Algebraic-Closure Sharpness Counterexample over `ℚ` -/

section AlgebraicClosureSharpness

private abbrev krQ_rat : Type := Kronecker (Fin 2)

private abbrev krAlg_rat : Type := pathAlgebra ℚ krQ_rat

private noncomputable def jLinearRat : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v := ![-v 1, v 0]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp

private lemma jLinearRat_sq (v : Fin 2 → ℚ) : jLinearRat (jLinearRat v) = -v := by
  ext i; fin_cases i <;> simp [jLinearRat]

private noncomputable def ratJRep : QuiverRep.{0, 0, 0, 0} ℚ krQ_rat :=
  kroneckerRep ℚ (ModuleCat.of ℚ (Fin 2 → ℚ)) (ModuleCat.of ℚ (Fin 2 → ℚ))
    ![ModuleCat.ofHom jLinearRat, 𝟙 (ModuleCat.of ℚ (Fin 2 → ℚ))]

private lemma indecomposable_ratJRep : Indecomposable ratJRep := by
  rw [TauCeti.indecomposable_iff_idempotent_eq_zero_or_id]
  refine ⟨fun hz ↦ ?_, fun e he ↦ ?_⟩
  · have h0 : (𝟙 (ModuleCat.of ℚ (Fin 2 → ℚ))) = 0 :=
      congrArg (fun u : ratJRep ⟶ ratJRep ↦ u.app (Quiver.Kronecker.src : Paths krQ_rat))
        ((IsZero.iff_id_eq_zero ratJRep).mp hz)
    have h1 : ![(1 : ℚ), 0] = (0 : Fin 2 → ℚ) := by
      simpa using ConcreteCategory.congr_hom h0 ![(1 : ℚ), 0]
    exact one_ne_zero (congrFun h1 0)
  · have hnat1 : e.app (Quiver.Kronecker.tgt : Paths krQ_rat) =
        e.app (Quiver.Kronecker.src : Paths krQ_rat) := by
      have h := kroneckerRep_hom_naturality e (1 : Fin 2)
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
      exact (Category.id_comp _).symm.trans (h.trans (Category.comp_id _))
    have hnat0 := kroneckerRep_hom_naturality e (0 : Fin 2)
    simp only [Matrix.cons_val_zero] at hnat0
    let A : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := (e.app (Quiver.Kronecker.src : Paths krQ_rat)).hom
    have hAt : (e.app (Quiver.Kronecker.tgt : Paths krQ_rat)).hom = A :=
      congrArg ModuleCat.Hom.hom hnat1
    have hAJ : jLinearRat.comp A = A.comp jLinearRat := by
      have hc := congrArg ModuleCat.Hom.hom hnat0
      change (e.app (Quiver.Kronecker.tgt : Paths krQ_rat)).hom.comp jLinearRat =
        jLinearRat.comp A at hc
      rw [hAt] at hc
      exact hc.symm
    let e₀ : Fin 2 → ℚ := ![1, 0]
    let e₁ : Fin 2 → ℚ := ![0, 1]
    let a : ℚ := A e₀ 0
    let b : ℚ := A e₀ 1
    have hAe0 : A e₀ = ![a, b] := by ext i; fin_cases i <;> rfl
    have hJe0 : jLinearRat e₀ = e₁ := by ext i; fin_cases i <;> simp [jLinearRat, e₀, e₁]
    have hAe1 : A e₁ = ![-b, a] := by
      have h1 := LinearMap.congr_fun hAJ e₀
      change jLinearRat (A e₀) = A (jLinearRat e₀) at h1
      rw [hJe0, hAe0] at h1
      rw [← h1]; ext i; fin_cases i <;> simp [jLinearRat]
    have hAA : A (A e₀) = A e₀ := by
      have hc := congrArg (fun nt : ratJRep ⟶ ratJRep ↦
        (nt.app (Quiver.Kronecker.src : Paths krQ_rat)).hom e₀) he
      exact hc
    have hbasis : A e₀ = a • e₀ + b • e₁ := by
      rw [hAe0]; ext i; fin_cases i <;> simp [e₀, e₁]
    have hAA_eval : A (A e₀) = ![a ^ 2 - b ^ 2, 2 * a * b] := by
      rw [hbasis, map_add, map_smul, map_smul, hAe0, hAe1]
      ext i; fin_cases i <;> simp <;> ring
    rw [hAA_eval, hAe0] at hAA
    have heq0 : a ^ 2 - b ^ 2 = a := congrFun hAA 0
    have heq1 : 2 * a * b = b := congrFun hAA 1
    have hfac : b * (2 * a - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hb0 | ha_half
    · have ha01 : a * (a - 1) = 0 := by
        have hsq : a ^ 2 = a := by rw [hb0] at heq0; linarith
        linarith
      rcases mul_eq_zero.mp ha01 with ha0 | ha1
      · have hA0 : A = 0 := LinearMap.ext fun v ↦ by
          have hv : v = v 0 • e₀ + v 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
          rw [hv, map_add, map_smul, map_smul, hAe0, hAe1, ha0, hb0]
          ext i; fin_cases i <;> simp
        left; apply kroneckerRep_hom_ext <;> apply ModuleCat.hom_ext
        · exact hA0
        · rw [hAt]; exact hA0
      · have ha1' : a = 1 := sub_eq_zero.mp ha1
        have hAid : A = LinearMap.id := LinearMap.ext fun v ↦ by
          have hv : v = v 0 • e₀ + v 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
          rw [hv, map_add, map_smul, map_smul, hAe0, hAe1, ha1', hb0]
          ext i; fin_cases i <;> simp [e₀, e₁]
        right; apply kroneckerRep_hom_ext <;> apply ModuleCat.hom_ext
        · exact hAid
        · rw [hAt]; exact hAid
    · have h2a : a = 1 / 2 := by linarith
      have hb_neg : b ^ 2 = -1 / 4 := by rw [h2a] at heq0; linarith
      have hb_nn : 0 ≤ b ^ 2 := sq_nonneg b
      linarith

/-- Over `ℚ` (without `[IsAlgClosed k]`), there exists a finite-dimensional regular indecomposable
module `R₀` over `pathAlgebra ℚ (Kronecker (Fin 2))` (having endomorphism field `ℚ(i)`) that
cannot belong to any exact regular tube `Tube` equivalent to `TubeCat ℚ r`, demonstrating the
sharpness of `[IsAlgClosed k]` in `exists_isExactRegularTube_of_isRegularIndec`. -/
theorem not_exists_tubeCat_equiv_regularIndec_rat :
    ∃ R₀ : (ModuleCat.finDimProp ℚ (pathAlgebra ℚ (Kronecker (Fin 2)))).FullSubcategory,
      isRegularIndec ℚ (pathAlgebra ℚ (Kronecker (Fin 2))) R₀ ∧
        ∀ (r : ℕ)
          (Tube : ObjectProperty
            ((ModuleCat.finDimProp ℚ (pathAlgebra ℚ (Kronecker (Fin 2)))).FullSubcategory)),
          IsExactRegularTube.{0, 0, 0} r Tube → ¬ Tube R₀ := by
  let E := quiverRepEquivalence.{0, 0, 0, 0} ℚ krQ_rat
  let G := quiverRepFunctor.{0, 0, 0, 0} ℚ krQ_rat
  have hfd_rep : IsFinDim ℚ krQ_rat ratJRep :=
    isFinDim_iff.mpr fun v ↦ by cases v <;> exact inferInstanceAs (FiniteDimensional ℚ (Fin 2 → ℚ))
  have hfd_mod : FiniteDimensional ℚ (E.functor.obj ratJRep) :=
    module_finite_quiverRepEquivalenceFunctorObj_of_isFinDim ℚ krQ_rat ratJRep hfd_rep
  let R₀ : (ModuleCat.finDimProp ℚ krAlg_rat).FullSubcategory :=
    ⟨E.functor.obj ratJRep, (ModuleCat.finDimProp_iff ℚ krAlg_rat _).mpr hfd_mod⟩
  have hIndR₀ : Indecomposable R₀ := by
    have hModInd : Indecomposable R₀.obj :=
      E.functor.indecomposable_obj_of_map_bijective indecomposable_ratJRep
        (E.fullyFaithfulFunctor.map_bijective _ _)
    have hzero : IsZero R₀ ↔ IsZero R₀.obj :=
      (IsZero.iff_id_eq_zero R₀).trans
        ⟨fun h ↦ (IsZero.iff_id_eq_zero R₀.obj).mpr (congrArg (·.hom) h),
         fun h ↦ (ModuleCat.finDimProp ℚ krAlg_rat).hom_ext ((IsZero.iff_id_eq_zero R₀.obj).mp h)⟩
    rw [indecomposable_iff_idempotent_eq_zero_or_id, hzero]
    refine ⟨hModInd.1, fun e he ↦ ?_⟩
    exact ((indecomposable_iff_idempotent_eq_zero_or_id.mp hModInd).2 e.hom
      (congrArg (·.hom) he)).imp (ModuleCat.finDimProp ℚ krAlg_rat).hom_ext
        (ModuleCat.finDimProp ℚ krAlg_rat).hom_ext
  have hIsoG : G.obj R₀.obj ≅ ratJRep :=
    eqToIso (show G.obj (E.functor.obj ratJRep) = (E.functor ⋙ E.inverse).obj ratJRep from by
      rw [quiverRepEquivalence_inverse.{0, 0, 0, 0} ℚ krQ_rat]; rfl) ≪≫
      (E.unitIso.app ratJRep).symm
  have hd := dimVector_eq_of_iso hIsoG
  have hds : kroneckerDimSrc R₀.obj = 2 := by
    change dimVector (G.obj R₀.obj) .src = 2
    rw [congrFun hd .src, dimVector_apply]; exact Module.finrank_fin_fun ℚ
  have hdt : kroneckerDimTgt R₀.obj = 2 := by
    change dimVector (G.obj R₀.obj) .tgt = 2
    rw [congrFun hd .tgt, dimVector_apply]; exact Module.finrank_fin_fun ℚ
  have hRegR₀ : isRegularIndec ℚ krAlg_rat R₀ :=
    (isRegularIndec_kronecker_iff R₀).mpr
      ⟨hIndR₀, by rw [kroneckerDefect_def, hds, hdt, sub_self]⟩
  refine ⟨R₀, hRegR₀, fun r Tube hTube hR₀Tube ↦ ?_⟩
  have : NeZero r := hTube.neZero
  have := hTube.containsZero
  have := hTube.closedUnderKernels
  have := hTube.closedUnderCokernels
  have := hTube.closedUnderFiniteProducts
  let jNat : ratJRep ⟶ ratJRep := kroneckerRepHom (ModuleCat.ofHom jLinearRat)
    (ModuleCat.ofHom jLinearRat) fun a : Fin 2 ↦ by
      fin_cases a
      · simp
      · simp
  have hjNat_sq : jNat ≫ jNat = -𝟙 ratJRep := by
    refine kroneckerRep_hom_ext ?_ ?_
    · have hsrc : jNat.app Quiver.Kronecker.src = ModuleCat.ofHom jLinearRat :=
        kroneckerRepHom_app_src _ _ _
      change jNat.app Quiver.Kronecker.src ≫ jNat.app Quiver.Kronecker.src =
        -𝟙 (ModuleCat.of ℚ (Fin 2 → ℚ))
      rw [hsrc]
      apply ModuleCat.hom_ext; ext x
      change jLinearRat (jLinearRat x) = -x
      exact jLinearRat_sq x
    · have htgt : jNat.app Quiver.Kronecker.tgt = ModuleCat.ofHom jLinearRat :=
        kroneckerRepHom_app_tgt _ _ _
      change jNat.app Quiver.Kronecker.tgt ≫ jNat.app Quiver.Kronecker.tgt =
        -𝟙 (ModuleCat.of ℚ (Fin 2 → ℚ))
      rw [htgt]
      apply ModuleCat.hom_ext; ext x
      change jLinearRat (jLinearRat x) = -x
      exact jLinearRat_sq x
  let J₀ : End (⟨R₀, hR₀Tube⟩ : Tube.FullSubcategory) :=
    End.of (Tube.homMk ((ModuleCat.finDimProp ℚ krAlg_rat).homMk (E.functor.map jNat)))
  have hJ₀_sq : J₀ * J₀ + 1 = 0 := by
    apply End.ext; apply Tube.hom_ext; apply (ModuleCat.finDimProp ℚ krAlg_rat).hom_ext
    change E.functor.map jNat ≫ E.functor.map jNat + 𝟙 R₀.obj = 0
    rw [← E.functor.map_comp, hjNat_sq, E.functor.map_neg, E.functor.map_id, neg_add_cancel]
  let eqv := hTube.equivTubeCat.some
  have : eqv.functor.PreservesZeroMorphisms := preservesZeroMorphisms_of_isEquiv eqv.functor
  have : eqv.functor.Additive := Functor.additive_of_preserves_binary_products eqv.functor
  have : eqv.inverse.PreservesZeroMorphisms := preservesZeroMorphisms_of_isEquiv eqv.inverse
  let Y : TubeCat.{0} ℚ r := eqv.functor.obj ⟨R₀, hR₀Tube⟩
  have hIndY : Indecomposable Y := by
    rw [indecomposable_iff_idempotent_eq_zero_or_id]
    refine ⟨fun hz ↦ hIndR₀.1 ?_, fun e he ↦ ?_⟩
    · have hz' : IsZero (eqv.inverse.obj Y) := eqv.inverse.map_isZero hz
      have hz'' : IsZero (⟨R₀, hR₀Tube⟩ : Tube.FullSubcategory) :=
        hz'.of_iso (eqv.unitIso.app ⟨R₀, hR₀Tube⟩)
      exact (IsZero.iff_id_eq_zero R₀).mpr
        (congrArg (·.hom) ((IsZero.iff_id_eq_zero _).mp hz''))
    · let u := eqv.unitIso.app ⟨R₀, hR₀Tube⟩
      let e₀ : R₀ ⟶ R₀ := u.hom.hom ≫ (eqv.inverse.map e).hom ≫ u.inv.hom
      have hu2 : u.inv.hom ≫ u.hom.hom = 𝟙 (eqv.inverse.obj Y).obj :=
        congrArg (·.hom) u.inv_hom_id
      have he₀ : e₀ ≫ e₀ = e₀ := by
        dsimp [e₀]
        simp only [Category.assoc]
        rw [reassoc_of% hu2, Category.id_comp]
        have hmap : (eqv.inverse.map e).hom ≫ (eqv.inverse.map e).hom =
            (eqv.inverse.map e).hom := by
          change (eqv.inverse.map e ≫ eqv.inverse.map e).hom = (eqv.inverse.map e).hom
          rw [← eqv.inverse.map_comp, he]
        rw [reassoc_of% hmap]
      rcases (indecomposable_iff_idempotent_eq_zero_or_id.mp hIndR₀).2 e₀ he₀ with hz | hid
      · left
        have hcon : u.inv.hom ≫ e₀ ≫ u.hom.hom = 0 := by rw [hz]; simp
        have hm0 : (eqv.inverse.map e).hom = 0 := by
          change (u.inv.hom ≫ u.hom.hom) ≫ (eqv.inverse.map e).hom ≫
            (u.inv.hom ≫ u.hom.hom) = 0 at hcon
          rw [hu2] at hcon
          erw [Category.id_comp, Category.comp_id] at hcon
          exact hcon
        exact eqv.inverse.map_injective
          ((Tube.hom_ext hm0).trans (eqv.inverse.map_zero _ _).symm)
      · right
        have hcon : u.inv.hom ≫ e₀ ≫ u.hom.hom = 𝟙 (eqv.inverse.obj Y).obj := by
          rw [hid]
          erw [Category.id_comp]; exact hu2
        have hm1 : (eqv.inverse.map e).hom = 𝟙 (eqv.inverse.obj Y).obj := by
          change (u.inv.hom ≫ u.hom.hom) ≫ (eqv.inverse.map e).hom ≫
            (u.inv.hom ≫ u.hom.hom) = 𝟙 (eqv.inverse.obj Y).obj at hcon
          rw [hu2] at hcon
          erw [Category.id_comp, Category.comp_id] at hcon
          exact hcon
        exact eqv.inverse.map_injective
          ((Tube.hom_ext hm1).trans (eqv.inverse.map_id _).symm)
  obtain ⟨a, b, hab, ⟨isoY⟩⟩ := exists_iso_tubeIndec_of_indecomposable hIndY
  let J₁ : End (tubeIndec ℚ r a b) :=
    End.of (isoY.inv ≫ eqv.functor.map J₀.asHom ≫ isoY.hom)
  have hJ₁_sq : J₁ * J₁ + 1 = 0 := by
    apply End.ext
    have hmul : (J₁ * J₁).asHom = isoY.inv ≫ eqv.functor.map (J₀ * J₀).asHom ≫ isoY.hom := by
      simp [J₁, End.mul_asHom, eqv.functor.map_comp, Category.assoc]
    have hzero : (isoY.inv ≫ eqv.functor.map (J₀ * J₀ + 1).asHom ≫ isoY.hom) = 0 := by
      have h0' : (J₀ * J₀ + 1).asHom = 0 := congrArg End.asHom hJ₀_sq
      rw [h0', eqv.functor.map_zero, Limits.zero_comp, Limits.comp_zero]
    rw [End.add_asHom, End.one_asHom, hmul]
    rw [End.add_asHom, End.one_asHom, eqv.functor.map_add, eqv.functor.map_id,
      Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, isoY.inv_hom_id] at hzero
    exact hzero
  let q : ℚ := tubeTopEval hab J₁
  have hq_sq : q ^ 2 + 1 = 0 := by
    have h0 := congrArg (tubeTopEval hab) hJ₁_sq
    simpa [q, sq, map_add, map_mul, map_one, map_zero] using h0
  have hsq_nn : 0 ≤ q ^ 2 := sq_nonneg q
  linarith

end AlgebraicClosureSharpness

end RepresentationTheory.Quiver
