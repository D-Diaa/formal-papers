module

public import PaperLib.RepresentationTheory.Quiver.EuclideanTame
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Basic

import PaperLib.RepresentationTheory.Quiver.StandardResolution
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.RepresentationTheory.Quiver.Kronecker.EulerForm

/-!
# Kronecker Dimension Vectors, Defect Formula, and Component Orthogonality

Dimension vectors, defect classification, and Hom-orthogonality for finite-dimensional
representations of the Kronecker quiver `TauCeti.Quiver.Kronecker (Fin 2)` over an arbitrary
field `k`:

1. **Kronecker defect (`kroneckerDimSrc`, `kroneckerDimTgt`, `kroneckerDefect`,
   `kroneckerTotalDim`)**: the defect
   $\partial(M) = \dim_k M_{\mathrm{src}} - \dim_k M_{\mathrm{tgt}}$
   and total dimension $\dim_k M_{\mathrm{src}} + \dim_k M_{\mathrm{tgt}}$, with invariance under
   isomorphisms and additivity on biproducts and short exact sequences.
2. **Defect characterization of AR components**:
   - `isPreprojectiveIndec_kronecker_iff`: $M$ is preprojective indecomposable iff $M$ is
     indecomposable and $\partial(M) < 0$.
   - `isPreinjectiveIndec_kronecker_iff`: $M$ is preinjective indecomposable iff $M$ is
     indecomposable and $\partial(M) > 0$.
   - `isRegularIndec_kronecker_iff`: $M$ is regular indecomposable iff $M$ is indecomposable and
     $\partial(M) = 0$.
3. **Component Hom-orthogonality (`subsingleton_hom_preinj_of_not_preinj_kronecker`,
   `subsingleton_hom_of_not_preproj_preproj_kronecker`)**:
   $\mathrm{Hom}(Q, R) = 0$ for preinjective $Q$ and non-preinjective indecomposable $R$, and
   $\mathrm{Hom}(R, P) = 0$ for non-preprojective indecomposable $R$ and preprojective $P$.

## Main declarations

* `RepresentationTheory.Quiver.kroneckerDimSrc`,
  `RepresentationTheory.Quiver.kroneckerDimTgt`,
  `RepresentationTheory.Quiver.kroneckerDefect`,
  `RepresentationTheory.Quiver.kroneckerTotalDim`,
  `RepresentationTheory.Quiver.kroneckerDim_arTransObj`.
* `RepresentationTheory.Quiver.isPreprojectiveIndec_kronecker_iff`,
  `RepresentationTheory.Quiver.isPreinjectiveIndec_kronecker_iff`,
  `RepresentationTheory.Quiver.isRegularIndec_kronecker_iff`.
* `RepresentationTheory.Quiver.subsingleton_hom_preinj_of_not_preinj_kronecker`,
  `RepresentationTheory.Quiver.subsingleton_hom_of_not_preproj_preproj_kronecker`.

## Source correspondence

* C. M. Ringel, *Tame Algebras and Integral Quadratic Forms*, Lecture Notes in Math. **1099**,
  Springer (1984), §3.2 and §3.6.
* D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative Algebras*,
  Vol. 2: *Tubes and Concealed Algebras of Euclidean Type*, LMS Student Texts **71**,
  Cambridge Univ. Press (2007), Ch. XI (§XI.4).
-/

public section

namespace RepresentationTheory.Quiver

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti TauCeti.Quiver
open TauCeti.QuiverRep PaperLib
open Function (iterate_succ_apply iterate_succ_apply' iterate_zero_apply)
open scoped BigOperators ZeroObject ModuleCat

universe u

private abbrev krQ : Type := Kronecker (Fin 2)

private abbrev krAlg (k : Type u) [Field k] : Type u := pathAlgebra k krQ

private abbrev krFM (k : Type u) [Field k] : Type (u + 1) :=
  (ModuleCat.finDimProp k (krAlg k)).FullSubcategory

local instance instFinDimFullSubObjKrDefect {k : Type u} [Field k]
    (M : (ModuleCat.finDimProp k (pathAlgebra k (Kronecker (Fin 2)))).FullSubcategory) :
    FiniteDimensional k M.obj :=
  (ModuleCat.finDimProp_iff k (pathAlgebra k (Kronecker (Fin 2))) _).mp M.2

private lemma krFM_ext {k : Type u} [Field k] {M N : krFM k} {f g : M ⟶ N} (h : f.hom = g.hom) :
    f = g :=
  (ModuleCat.finDimProp k (krAlg k)).hom_ext h

private lemma krFM_isZero_iff {k : Type u} [Field k] (M : krFM k) :
    IsZero M ↔ IsZero M.obj :=
  (IsZero.iff_id_eq_zero M).trans
    ⟨fun h ↦ (IsZero.iff_id_eq_zero M.obj).mpr (congrArg (·.hom) h),
     fun h ↦ krFM_ext ((IsZero.iff_id_eq_zero M.obj).mp h)⟩

private lemma krFM_indec_iff {k : Type u} [Field k] (M : krFM k) :
    Indecomposable M ↔ Indecomposable M.obj := by
  simp only [indecomposable_iff_idempotent_eq_zero_or_id, krFM_isZero_iff]
  exact and_congr_right fun _ ↦ ⟨fun h e he ↦
    (h ((ModuleCat.finDimProp k (krAlg k)).homMk e) (krFM_ext he)).imp
      (congrArg InducedCategory.Hom.hom) (congrArg InducedCategory.Hom.hom),
    fun h e he ↦ (h e.hom (congrArg (·.hom) he)).imp krFM_ext krFM_ext⟩

private noncomputable def mkKrFM {k : Type u} [Field k] (M : ModuleCat.{u} (krAlg k))
    [FiniteDimensional k M] : krFM k :=
  ⟨M, (ModuleCat.finDimProp_iff k (krAlg k) M).mpr ‹_›⟩

/-! ### 1. Kronecker Dimension Vector, Defect, and Total Dimension -/

section KroneckerDefectDefs

/-- Dimension at the source vertex `Kronecker.src` of a Kronecker module. -/
@[expose] noncomputable def kroneckerDimSrc {k : Type u} [Field k]
    (M : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2)))) : ℕ :=
  dimVector ((quiverRepFunctor.{u, 0, 0, u} k (Kronecker (Fin 2))).obj M) Kronecker.src

/-- Dimension at the target vertex `Kronecker.tgt` of a Kronecker module. -/
@[expose] noncomputable def kroneckerDimTgt {k : Type u} [Field k]
    (M : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2)))) : ℕ :=
  dimVector ((quiverRepFunctor.{u, 0, 0, u} k (Kronecker (Fin 2))).obj M) Kronecker.tgt

/-- The Kronecker defect $\partial(M) = \dim_k M_{\mathrm{src}} - \dim_k M_{\mathrm{tgt}}$. -/
@[expose] noncomputable def kroneckerDefect {k : Type u} [Field k]
    (M : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2)))) : ℤ :=
  (kroneckerDimSrc M : ℤ) - kroneckerDimTgt M

/-- The total dimension $\dim_k M_{\mathrm{src}} + \dim_k M_{\mathrm{tgt}}$ of a Kronecker
module. -/
@[expose] noncomputable def kroneckerTotalDim {k : Type u} [Field k]
    (M : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2)))) : ℕ :=
  kroneckerDimSrc M + kroneckerDimTgt M

/-- Definition unfolding lemma for `kroneckerDimSrc`. -/
theorem kroneckerDimSrc_def {k : Type u} [Field k]
    (M : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2)))) :
    kroneckerDimSrc M =
      dimVector ((quiverRepFunctor.{u, 0, 0, u} k (Kronecker (Fin 2))).obj M) Kronecker.src := rfl

/-- Definition unfolding lemma for `kroneckerDimTgt`. -/
theorem kroneckerDimTgt_def {k : Type u} [Field k]
    (M : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2)))) :
    kroneckerDimTgt M =
      dimVector ((quiverRepFunctor.{u, 0, 0, u} k (Kronecker (Fin 2))).obj M) Kronecker.tgt := rfl

/-- Definition unfolding lemma for `kroneckerDefect`. -/
theorem kroneckerDefect_def {k : Type u} [Field k]
    (M : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2)))) :
    kroneckerDefect M = (kroneckerDimSrc M : ℤ) - kroneckerDimTgt M := rfl

/-- Definition unfolding lemma for `kroneckerTotalDim`. -/
theorem kroneckerTotalDim_def {k : Type u} [Field k]
    (M : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2)))) :
    kroneckerTotalDim M = kroneckerDimSrc M + kroneckerDimTgt M := rfl

/-- Source vertex dimension equals the `k`-finrank of `vertexComponent k M Kronecker.src`. -/
theorem kroneckerDimSrc_eq_finrank {k : Type u} [Field k]
    (M : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2)))) :
    kroneckerDimSrc M =
      Module.finrank k (vertexComponent (Q := Kronecker (Fin 2)) k M Kronecker.src) := by
  rw [kroneckerDimSrc_def, quiverRepFunctor_obj, dimVector_quiverRepOfModule]

/-- Target vertex dimension equals the `k`-finrank of `vertexComponent k M Kronecker.tgt`. -/
theorem kroneckerDimTgt_eq_finrank {k : Type u} [Field k]
    (M : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2)))) :
    kroneckerDimTgt M =
      Module.finrank k (vertexComponent (Q := Kronecker (Fin 2)) k M Kronecker.tgt) := by
  rw [kroneckerDimTgt_def, quiverRepFunctor_obj, dimVector_quiverRepOfModule]

/-- The source dimension of the zero Kronecker module is `0`. -/
@[simp] theorem kroneckerDimSrc_zero {k : Type u} [Field k] :
    kroneckerDimSrc (0 : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2)))) = 0 :=
  congrFun (dimVector_eq_zero_of_isZero
    ((quiverRepFunctor.{u, 0, 0, u} k krQ).map_isZero (isZero_zero _))) .src

/-- The target dimension of the zero Kronecker module is `0`. -/
@[simp] theorem kroneckerDimTgt_zero {k : Type u} [Field k] :
    kroneckerDimTgt (0 : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2)))) = 0 :=
  congrFun (dimVector_eq_zero_of_isZero
    ((quiverRepFunctor.{u, 0, 0, u} k krQ).map_isZero (isZero_zero _))) .tgt

/-- The defect of the zero Kronecker module is `0`. -/
@[simp] theorem kroneckerDefect_zero {k : Type u} [Field k] :
    kroneckerDefect (0 : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2)))) = 0 := by
  simp [kroneckerDefect]

/-- The total dimension of the zero Kronecker module is `0`. -/
@[simp] theorem kroneckerTotalDim_zero {k : Type u} [Field k] :
    kroneckerTotalDim (0 : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2)))) = 0 := by
  simp [kroneckerTotalDim]

/-- Isomorphic Kronecker modules have identical source and target vertex dimensions. -/
theorem kroneckerDim_eq_of_iso {k : Type u} [Field k]
    {M N : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2)))} (e : M ≅ N) :
    kroneckerDimSrc M = kroneckerDimSrc N ∧ kroneckerDimTgt M = kroneckerDimTgt N := by
  have hd := dimVector_eq_of_iso ((quiverRepFunctor.{u, 0, 0, u} k krQ).mapIso e)
  exact ⟨by simpa [kroneckerDimSrc] using congrFun hd .src,
    by simpa [kroneckerDimTgt] using congrFun hd .tgt⟩

/-- Isomorphic Kronecker modules have the same defect. -/
theorem kroneckerDefect_eq_of_iso {k : Type u} [Field k]
    {M N : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2)))} (e : M ≅ N) :
    kroneckerDefect M = kroneckerDefect N := by
  obtain ⟨hs, ht⟩ := kroneckerDim_eq_of_iso e; simp [kroneckerDefect, hs, ht]

/-- Isomorphic Kronecker modules have the same total dimension. -/
theorem kroneckerTotalDim_eq_of_iso {k : Type u} [Field k]
    {M N : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2)))} (e : M ≅ N) :
    kroneckerTotalDim M = kroneckerTotalDim N := by
  obtain ⟨hs, ht⟩ := kroneckerDim_eq_of_iso e; simp [kroneckerTotalDim, hs, ht]

/-- Vertex dimensions of finite-dimensional Kronecker modules are additive on biproducts. -/
theorem kroneckerDim_biprod {k : Type u} [Field k]
    (M N : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2))))
    [FiniteDimensional k M] [FiniteDimensional k N] :
    kroneckerDimSrc (M ⊞ N) = kroneckerDimSrc M + kroneckerDimSrc N ∧
      kroneckerDimTgt (M ⊞ N) = kroneckerDimTgt M + kroneckerDimTgt N := by
  let G := quiverRepFunctor.{u, 0, 0, u} k (Kronecker (Fin 2))
  have hfd : ∀ X : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2))), FiniteDimensional k X →
      ∀ v : Kronecker (Fin 2), FiniteDimensional k ((G.obj X).obj ((Paths.of _).obj v)) :=
    fun X _ v ↦
      isFinDim_iff.mp (isFinDim_quiverRepFunctor_obj k (Kronecker (Fin 2)) X inferInstance) v
  have : PreservesBinaryBiproduct M N G := preservesBinaryBiproduct_of_preservesBiproduct G M N
  have hd := (dimVector_eq_of_iso (G.mapBiprod M N)).trans
    (dimVector_biprod (G.obj M) (G.obj N) (hfd M ‹_›) (hfd N ‹_›))
  exact ⟨(congrFun hd .src :), (congrFun hd .tgt :)⟩

/-- Defect is additive on biproducts of finite-dimensional Kronecker modules. -/
theorem kroneckerDefect_biprod {k : Type u} [Field k]
    (M N : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2))))
    [FiniteDimensional k M] [FiniteDimensional k N] :
    kroneckerDefect (M ⊞ N) = kroneckerDefect M + kroneckerDefect N := by
  obtain ⟨hs, ht⟩ := kroneckerDim_biprod M N; simp [kroneckerDefect, hs, ht]; ring

/-- Total dimension is additive on biproducts of finite-dimensional Kronecker modules. -/
theorem kroneckerTotalDim_biprod {k : Type u} [Field k]
    (M N : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2))))
    [FiniteDimensional k M] [FiniteDimensional k N] :
    kroneckerTotalDim (M ⊞ N) = kroneckerTotalDim M + kroneckerTotalDim N := by
  obtain ⟨hs, ht⟩ := kroneckerDim_biprod M N; simp [kroneckerTotalDim, hs, ht]; ring

/-- Vertex dimensions of finite-dimensional Kronecker modules are additive on short exact
sequences. -/
theorem kroneckerDim_shortExact {k : Type u} [Field k]
    {S : ShortComplex (ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2))))}
    (hS : S.ShortExact) [FiniteDimensional k S.X₁] [FiniteDimensional k S.X₃] :
    kroneckerDimSrc S.X₂ = kroneckerDimSrc S.X₁ + kroneckerDimSrc S.X₃ ∧
      kroneckerDimTgt S.X₂ = kroneckerDimTgt S.X₁ + kroneckerDimTgt S.X₃ := by
  let G := quiverRepFunctor.{u, 0, 0, u} k (Kronecker (Fin 2))
  have hfd : ∀ X : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2))), FiniteDimensional k X →
      ∀ v : Kronecker (Fin 2), FiniteDimensional k ((G.obj X).obj ((Paths.of _).obj v)) :=
    fun X _ v ↦
      isFinDim_iff.mp (isFinDim_quiverRepFunctor_obj k (Kronecker (Fin 2)) X inferInstance) v
  have hd := dimVector_add_of_shortExact (hS.map_of_exact G) (hfd S.X₁ ‹_›) (hfd S.X₃ ‹_›)
  exact ⟨(congrFun hd .src :), (congrFun hd .tgt :)⟩

/-- Defect is additive on short exact sequences of finite-dimensional Kronecker modules. -/
theorem kroneckerDefect_shortExact {k : Type u} [Field k]
    {S : ShortComplex (ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2))))}
    (hS : S.ShortExact) [FiniteDimensional k S.X₁] [FiniteDimensional k S.X₃] :
    kroneckerDefect S.X₂ = kroneckerDefect S.X₁ + kroneckerDefect S.X₃ := by
  obtain ⟨hs, ht⟩ := kroneckerDim_shortExact hS; simp [kroneckerDefect, hs, ht]; ring

/-- Total dimension is additive on short exact sequences of finite-dimensional Kronecker
modules. -/
theorem kroneckerTotalDim_shortExact {k : Type u} [Field k]
    {S : ShortComplex (ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2))))}
    (hS : S.ShortExact) [FiniteDimensional k S.X₁] [FiniteDimensional k S.X₃] :
    kroneckerTotalDim S.X₂ = kroneckerTotalDim S.X₁ + kroneckerTotalDim S.X₃ := by
  obtain ⟨hs, ht⟩ := kroneckerDim_shortExact hS; simp [kroneckerTotalDim, hs, ht]; ring

/-- Every nonzero finite-dimensional Kronecker module has strictly positive total dimension. -/
theorem kroneckerTotalDim_pos_of_not_isZero {k : Type u} [Field k]
    (M : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2)))) [FiniteDimensional k M]
    (hM : ¬ IsZero M) : 0 < kroneckerTotalDim M := by
  by_contra h0
  have hds : dimVector ((quiverRepFunctor.{u, 0, 0, u} k (Kronecker (Fin 2))).obj M) .src = 0 := by
    change kroneckerDimSrc M = 0
    dsimp only [kroneckerTotalDim] at h0
    omega
  have hdt : dimVector ((quiverRepFunctor.{u, 0, 0, u} k (Kronecker (Fin 2))).obj M) .tgt = 0 := by
    change kroneckerDimTgt M = 0
    dsimp only [kroneckerTotalDim] at h0
    omega
  have hz : dimVector ((quiverRepFunctor.{u, 0, 0, u} k (Kronecker (Fin 2))).obj M) = 0 := by
    funext v; cases v <;> assumption
  have hzr : IsZero ((quiverRepFunctor.{u, 0, 0, u} k (Kronecker (Fin 2))).obj M) :=
    isZero_of_dimVector_eq_zero (fun (v : Kronecker (Fin 2)) ↦ isFinDim_iff.mp
      (isFinDim_quiverRepFunctor_obj k (Kronecker (Fin 2)) M inferInstance) v) hz
  apply hM
  rw [IsZero.iff_id_eq_zero]
  exact (quiverRepFunctor k (Kronecker (Fin 2))).map_injective (by
    rw [(quiverRepFunctor k (Kronecker (Fin 2))).map_id,
      (quiverRepFunctor k (Kronecker (Fin 2))).map_zero]
    exact (IsZero.iff_id_eq_zero _).mp hzr)

private lemma krDim_biproduct {k : Type u} [Field k] {n : ℕ}
    (A : Fin n → ModuleCat.{u} (krAlg k)) [∀ i, FiniteDimensional k (A i)] :
    kroneckerDimSrc (⨁ A) = ∑ i, kroneckerDimSrc (A i) ∧
      kroneckerDimTgt (⨁ A) = ∑ i, kroneckerDimTgt (A i) := by
  induction n with
  | zero =>
    have hz : IsZero (⨁ A) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ fun i ↦ i.elim0)
    have hzr := dimVector_eq_zero_of_isZero ((quiverRepFunctor.{u, 0, 0, u} k krQ).map_isZero hz)
    simp only [kroneckerDimSrc, kroneckerDimTgt]
    rw [hzr]
    simp
  | succ n ih =>
    let A' : Fin n → ModuleCat.{u} (krAlg k) := fun i ↦ A i.castSucc
    have : ∀ j, FiniteDimensional k (A' j) := fun j ↦ inferInstance
    let e : (⨁ A : ModuleCat.{u} (krAlg k)) ≅ (⨁ A' : ModuleCat.{u} (krAlg k)) ⊞ A (Fin.last n) :=
      { hom := biproduct.desc (Fin.lastCases biprod.inr fun i ↦ biproduct.ι A' i ≫ biprod.inl)
        inv := biprod.desc (biproduct.desc fun i ↦ biproduct.ι A i.castSucc)
          (biproduct.ι A (Fin.last n))
        hom_inv_id := by
          apply biproduct.hom_ext'; intro j
          induction j using Fin.lastCases with
          | last => simp
          | cast i => simp [A']
        inv_hom_id := by
          apply biprod.hom_ext'
          · apply biproduct.hom_ext'; intro i; simp [A']
          · simp }
    have : (ModuleCat.finDimProp k (krAlg k)).IsClosedUnderFiniteProducts := .mk'
    have hfd' : (ModuleCat.finDimProp k (krAlg k)) (⨁ A' : ModuleCat.{u} (krAlg k)) :=
      (ModuleCat.finDimProp k (krAlg k)).prop_of_isLimit (biproduct.isLimit A') fun j ↦
        (ModuleCat.finDimProp_iff k (krAlg k) (A' j.as)).mpr inferInstance
    have : FiniteDimensional k (⨁ A' : ModuleCat.{u} (krAlg k)) :=
      (ModuleCat.finDimProp_iff k (krAlg k) (⨁ A' : ModuleCat.{u} (krAlg k))).mp hfd'
    obtain ⟨hs₁, ht₁⟩ := kroneckerDim_eq_of_iso e
    obtain ⟨hs₂, ht₂⟩ := kroneckerDim_biprod (⨁ A' : ModuleCat.{u} (krAlg k)) (A (Fin.last n))
    obtain ⟨ihs, iht⟩ := ih A'
    exact ⟨by rw [hs₁, hs₂, ihs, Fin.sum_univ_castSucc],
      by rw [ht₁, ht₂, iht, Fin.sum_univ_castSucc]⟩

/-- Total dimension of a finite biproduct of finite-dimensional Kronecker modules. -/
theorem kroneckerTotalDim_biproduct {k : Type u} [Field k] {n : ℕ}
    (A : Fin n → ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2))))
    [∀ i, FiniteDimensional k (A i)] :
    kroneckerTotalDim (⨁ A) = ∑ i, kroneckerTotalDim (A i) := by
  obtain ⟨hs, ht⟩ := krDim_biproduct A
  simp only [kroneckerTotalDim, hs, ht, Finset.sum_add_distrib]

/-- Defect of a finite biproduct of finite-dimensional Kronecker modules. -/
theorem kroneckerDefect_biproduct {k : Type u} [Field k] {n : ℕ}
    (A : Fin n → ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2))))
    [∀ i, FiniteDimensional k (A i)] :
    kroneckerDefect (⨁ A) = ∑ i, kroneckerDefect (A i) := by
  obtain ⟨hs, ht⟩ := krDim_biproduct A
  simp only [kroneckerDefect, hs, ht, Nat.cast_sum, Finset.sum_sub_distrib]

end KroneckerDefectDefs

/-! ### 2. Defect Classification of Preprojective, Regular, and Preinjective Modules -/

section KroneckerDefectClassification

private lemma kronecker_path_card_src_tgt :
    Nat.card (_root_.Quiver.Path (Kronecker.src : krQ) .src) = 1 ∧
      Nat.card (_root_.Quiver.Path (Kronecker.src : krQ) .tgt) = 2 ∧
      Nat.card (_root_.Quiver.Path (Kronecker.tgt : krQ) .src) = 0 ∧
      Nat.card (_root_.Quiver.Path (Kronecker.tgt : krQ) .tgt) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : Unique (_root_.Quiver.Path (Kronecker.src : krQ) .src) :=
      ⟨⟨.nil⟩, fun p ↦ Kronecker.path_src_src_eq_nil p⟩
    exact Nat.card_unique
  · rw [Nat.card_congr Kronecker.pathEquivArrow, Nat.card_eq_fintype_card, Fintype.card_fin]
  · have : IsEmpty (_root_.Quiver.Path (Kronecker.tgt : krQ) .src) :=
      ⟨fun p ↦ Kronecker.src_ne_tgt (Kronecker.isSink_tgt.eq_of_path p).symm⟩
    exact Nat.card_of_isEmpty
  · have : Unique (_root_.Quiver.Path (Kronecker.tgt : krQ) .tgt) :=
      ⟨⟨.nil⟩, fun p ↦ Kronecker.path_tgt_tgt_eq_nil p⟩
    exact Nat.card_unique

private lemma krDim_indecProjModule (k : Type u) [Field k] :
    kroneckerDimSrc (indecProjModule k krQ .src) = 1 ∧
      kroneckerDimTgt (indecProjModule k krQ .src) = 2 ∧
      kroneckerDimSrc (indecProjModule k krQ .tgt) = 0 ∧
      kroneckerDimTgt (indecProjModule k krQ .tgt) = 1 := by
  have hd : ∀ i v, dimVector ((quiverRepFunctor.{u, 0, 0, u} k krQ).obj
      (indecProjModule k krQ i)) v = Nat.card (_root_.Quiver.Path i v) := fun i v ↦ by
    rw [congrFun (dimVector_eq_of_iso (indecProjModuleIso k krQ i)) v, dimVector_indecProjRep]
  obtain ⟨hss, hst, hts, htt⟩ := kronecker_path_card_src_tgt
  exact ⟨(hd .src .src).trans hss, (hd .src .tgt).trans hst,
    (hd .tgt .src).trans hts, (hd .tgt .tgt).trans htt⟩

private lemma krDim_indecInjModule (k : Type u) [Field k] :
    kroneckerDimSrc (indecInjModule k krQ .src) = 1 ∧
      kroneckerDimTgt (indecInjModule k krQ .src) = 0 ∧
      kroneckerDimSrc (indecInjModule k krQ .tgt) = 2 ∧
      kroneckerDimTgt (indecInjModule k krQ .tgt) = 1 := by
  have hd : ∀ i v, dimVector ((quiverRepFunctor.{u, 0, 0, u} k krQ).obj
      (indecInjModule k krQ i)) v = Nat.card (_root_.Quiver.Path v i) := fun i v ↦ by
    rw [congrFun (dimVector_eq_of_iso (indecInjModuleIso k krQ i)) v, dimVector_indecInjRep]
  obtain ⟨hss, hst, hts, htt⟩ := kronecker_path_card_src_tgt
  exact ⟨(hd .src .src).trans hss, (hd .src .tgt).trans hts,
    (hd .tgt .src).trans hst, (hd .tgt .tgt).trans htt⟩

private lemma fd_indec_proj_inj_kr (k : Type u) [Field k] (i : krQ) :
    FiniteDimensional k (indecProjModule k krQ i) ∧
      FiniteDimensional k (indecInjModule k krQ i) ∧
      Indecomposable (indecProjModule k krQ i) ∧
      Indecomposable (indecInjModule k krQ i) := by
  let E := quiverRepEquivalence.{u, 0, 0, u} k krQ
  let G := quiverRepFunctor.{u, 0, 0, u} k krQ
  have hPath (a b : krQ) : Finite (_root_.Quiver.Path a b) :=
    let := finite_paths_of_isAcyclic (Kronecker.isAcyclic (A := Fin 2))
    Finite.of_injective (fun q : _root_.Quiver.Path a b ↦ (⟨a, b, q⟩ : Σ x y : krQ, _))
      fun _ _ h ↦ by simpa using h
  let r2m {R : QuiverRep.{u, 0, 0, u} k krQ} {M : ModuleCat.{u} (krAlg k)}
      (hf : IsFinDim k krQ R) (hi : Indecomposable R) (e : G.obj M ≅ R) :
      FiniteDimensional k M ∧ Indecomposable M :=
    let isoM := E.functor.mapIso e.symm ≪≫ eqToIso (congrArg (fun F ↦ E.functor.obj (F.obj M))
      (quiverRepEquivalence_inverse.{u, 0, 0, u} k krQ).symm) ≪≫ E.counitIso.app M
    have : Module.Finite k (E.functor.obj R) :=
      module_finite_quiverRepEquivalenceFunctorObj_of_isFinDim (k := k) (Q := krQ) R hf
    ⟨(isoM.toLinearEquiv.restrictScalars k).finiteDimensional,
      (E.functor.indecomposable_obj_of_map_bijective hi
        ((Functor.FullyFaithful.ofFullyFaithful E.functor).map_bijective _ _)).of_iso isoM⟩
  have hP := r2m (isFinDim_iff.mpr fun a ↦ @finiteDimensional_indecProjRep_obj k krQ _ _ i a
      (hPath i a))
    (indecomposable_indecProjRep_of_isAcyclic Kronecker.isAcyclic i) (indecProjModuleIso k krQ i)
  have hI := r2m (isFinDim_iff.mpr fun a ↦ @finiteDimensional_indecInjRep_obj k krQ _ _ i a
      (hPath a i))
    (indecomposable_indecInjRep_of_isAcyclic Kronecker.isAcyclic i) (indecInjModuleIso k krQ i)
  exact ⟨hP.1, hI.1, hP.2, hI.2⟩

private lemma subsingleton_hom_of_not_projective {Λ : Type u} [Ring Λ] [Ring.IsHereditary Λ]
    {M P : ModuleCat.{u} Λ} (hiM : Indecomposable M) (hnP : ¬ Projective M)
    [Projective P] : Subsingleton (M ⟶ P) :=
  subsingleton_of_forall_eq 0 fun f ↦ by_contra fun hf ↦ hnP <| by
    let im := LinearMap.range f.hom
    have : Module.Projective Λ P := (IsProjective.iff_projective P).mpr inferInstance
    have : Module.Projective Λ im := Ring.IsHereditary.projective_of_submodule' im
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f.hom.rangeRestrict LinearMap.id
      f.hom.surjective_rangeRestrict
    have hri : (ModuleCat.ofHom s : ModuleCat.of Λ im ⟶ M) ≫
        ModuleCat.ofHom f.hom.rangeRestrict = 𝟙 _ := ModuleCat.hom_ext hs
    have hidem : (ModuleCat.ofHom f.hom.rangeRestrict ≫
        (ModuleCat.ofHom s : ModuleCat.of Λ im ⟶ M)) ≫
        (ModuleCat.ofHom f.hom.rangeRestrict ≫ (ModuleCat.ofHom s : ModuleCat.of Λ im ⟶ M)) =
        ModuleCat.ofHom f.hom.rangeRestrict ≫ (ModuleCat.ofHom s : ModuleCat.of Λ im ⟶ M) := by
      simp [reassoc_of% hri]
    rcases (indecomposable_iff_idempotent_eq_zero_or_id.mp hiM).2 _ hidem with hz | hid
    · exact absurd (by
        change ModuleCat.ofHom f.hom.rangeRestrict ≫ ModuleCat.ofHom im.subtype = 0
        rw [← Category.comp_id (ModuleCat.ofHom f.hom.rangeRestrict), ← hri,
          ← Category.assoc (ModuleCat.ofHom f.hom.rangeRestrict) _
            (ModuleCat.ofHom f.hom.rangeRestrict), hz, zero_comp, zero_comp]) hf
    · have e : ModuleCat.of Λ im ≅ M := ⟨ModuleCat.ofHom s, ModuleCat.ofHom f.hom.rangeRestrict,
        hri, hid⟩
      exact Projective.of_iso e ((IsProjective.iff_projective (ModuleCat.of Λ im)).mp inferInstance)

/-- Action of `arTransObj` on the dimension vector of a non-projective indecomposable
finite-dimensional Kronecker module: $(a, b) \mapsto (3a - 2b, 2a - b)$. -/
theorem kroneckerDim_arTransObj {k : Type u} [Field k]
    (M : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 2))))
    [FiniteDimensional k M] (hiM : Indecomposable M) (hnP : ¬ Projective M) :
    (kroneckerDimSrc (arTransObj k M) : ℤ) =
        3 * kroneckerDimSrc M - 2 * kroneckerDimTgt M ∧
      (kroneckerDimTgt (arTransObj k M) : ℤ) =
        2 * kroneckerDimSrc M - kroneckerDimTgt M := by
  let G := quiverRepFunctor.{u, 0, 0, u} k krQ
  have hcomp : ∀ i : krQ,
      (dimVector (G.obj (arTransObj k M)) i : ℤ) =
        -eulerForm krQ (fun v ↦ (dimVector (G.obj M) v : ℤ))
          (fun v ↦ (dimVector (G.obj (indecProjModule k krQ i)) v : ℤ)) := fun i ↦ by
    have ⟨hfdP, _, _, _⟩ := fd_indec_proj_inj_kr k i
    have : Subsingleton (M ⟶ indecProjModule k krQ i) :=
      subsingleton_hom_of_not_projective hiM hnP
    have hP0 : Module.finrank k (M ⟶ indecProjModule k krQ i) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hGP0 : Module.finrank k (G.obj M ⟶ G.obj (indecProjModule k krQ i)) = 0 :=
      (G.homLinearEquiv k M _).symm.finrank_eq.trans hP0
    have hExtBij : Function.Bijective
        (G.mapExtLinearMap k M (indecProjModule k krQ i) 1) :=
      G.mapExt_bijective_of_preservesProjectiveObjects M _ 1
    have hExtEq : Module.finrank k (Ext M (indecProjModule k krQ i) 1) =
        Module.finrank k (Ext (G.obj M) (G.obj (indecProjModule k krQ i)) 1) :=
      (LinearEquiv.ofBijective _ hExtBij).finrank_eq
    have : FiniteDimensional k (Ext (G.obj M) (G.obj (indecProjModule k krQ i)) 1) :=
      finiteDimensional_ext_one.{u, 0, 0, u} (isFinDim_quiverRepFunctor_obj k krQ M ‹_›)
        (isFinDim_quiverRepFunctor_obj k krQ _ hfdP)
    have : FiniteDimensional k (Ext M (indecProjModule k krQ i) 1) :=
      (LinearEquiv.ofBijective _ hExtBij).symm.finiteDimensional
    have hdu := (hereditaryARExtDualEquiv k M (indecProjModule k krQ i)).finrank_eq
    rw [Subspace.dual_finrank_eq, hExtEq] at hdu
    have heul := eulerForm_eq_finrank_hom_sub_finrank_ext_one.{u, 0, 0, u}
      (isFinDim_quiverRepFunctor_obj k krQ M ‹_›)
      (isFinDim_quiverRepFunctor_obj k krQ _ hfdP)
    rw [hGP0, Nat.cast_zero, zero_sub] at heul
    rw [← finrank_hom_indecProjModule (k := k) (Q := krQ) i (arTransObj k M), hdu]
    linarith
  obtain ⟨hps1, hps2, hpt1, hpt2⟩ := krDim_indecProjModule k
  have hs := hcomp .src
  have ht := hcomp .tgt
  rw [TauCeti.Quiver.Kronecker.eulerForm_apply] at hs ht
  change (kroneckerDimSrc (arTransObj k M) : ℤ) =
    -(kroneckerDimSrc M * kroneckerDimSrc (indecProjModule k krQ .src) +
      kroneckerDimTgt M * kroneckerDimTgt (indecProjModule k krQ .src) -
      (Fintype.card (Fin 2) : ℤ) *
        (kroneckerDimSrc M * kroneckerDimTgt (indecProjModule k krQ .src))) at hs
  change (kroneckerDimTgt (arTransObj k M) : ℤ) =
    -(kroneckerDimSrc M * kroneckerDimSrc (indecProjModule k krQ .tgt) +
      kroneckerDimTgt M * kroneckerDimTgt (indecProjModule k krQ .tgt) -
      (Fintype.card (Fin 2) : ℤ) *
        (kroneckerDimSrc M * kroneckerDimTgt (indecProjModule k krQ .tgt))) at ht
  rw [hps1, hps2] at hs; rw [hpt1, hpt2] at ht
  simp only [Fintype.card_fin, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hs ht
  constructor <;> linarith

private lemma krDefect_arTransObj {k : Type u} [Field k] (M : ModuleCat.{u} (krAlg k))
    [FiniteDimensional k M] (hiM : Indecomposable M) (hnP : ¬ Projective M) :
    kroneckerDefect (arTransObj k M) = kroneckerDefect M ∧
      (kroneckerTotalDim (arTransObj k M) : ℤ) =
        kroneckerTotalDim M + 4 * kroneckerDefect M := by
  obtain ⟨hs, ht⟩ := kroneckerDim_arTransObj M hiM hnP
  simp only [kroneckerDefect, kroneckerTotalDim, Nat.cast_add]; constructor <;> linarith

private lemma krDefect_arInvTransObj {k : Type u} [Field k] (M : ModuleCat.{u} (krAlg k))
    [FiniteDimensional k M] (hiM : Indecomposable M) (hnI : ¬ Injective M) :
    kroneckerDefect (arInvTransObj k M) = kroneckerDefect M ∧
      (kroneckerTotalDim (arInvTransObj k M) : ℤ) =
        kroneckerTotalDim M - 4 * kroneckerDefect M := by
  let M' := arInvTransObj k M
  have hiM' : Indecomposable M' := (indecomposable_arInvTransObj_iff k M hiM).mpr hnI
  obtain ⟨e⟩ := nonempty_iso_arTransObj_arInvTransObj k M hiM hnI
  have hnP' : ¬ Projective M' := fun hp ↦
    hiM.1 (((isZero_arTransObj_iff k M').mpr hp).of_iso e.symm)
  obtain ⟨hd, ht⟩ := krDefect_arTransObj M' hiM' hnP'
  rw [kroneckerDefect_eq_of_iso e] at hd; rw [kroneckerTotalDim_eq_of_iso e] at ht
  constructor <;> linarith

private lemma exists_dual_apply_ne_zero {k : Type u} [Field k] {V : Type u} [AddCommGroup V]
    [Module k V] {x : V} (hx0 : x ≠ 0) : ∃ φ : Module.Dual k V, φ x ≠ 0 := by
  let b := Module.Basis.ofVectorSpace k V
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp fun h0 ↦ hx0 (b.repr.injective (h0.trans (map_zero _).symm))
  exact ⟨b.coord j, hj⟩

private noncomputable def krHom {k : Type u} [Field k] {ρ σ : QuiverRep.{u, 0, 0, u} k krQ}
    (p : ρ.obj ((Paths.of krQ).obj .src) ⟶ σ.obj ((Paths.of krQ).obj .src))
    (q : ρ.obj ((Paths.of krQ).obj .tgt) ⟶ σ.obj ((Paths.of krQ).obj .tgt))
    (w : ∀ a, ρ.map (Kronecker.arrowPath a) ≫ q = p ≫ σ.map (Kronecker.arrowPath a)) :
    ρ ⟶ σ :=
  kroneckerHom p q w

private lemma krHom_app_src {k : Type u} [Field k] {ρ σ : QuiverRep.{u, 0, 0, u} k krQ}
    (p : ρ.obj ((Paths.of krQ).obj .src) ⟶ σ.obj ((Paths.of krQ).obj .src))
    (q : ρ.obj ((Paths.of krQ).obj .tgt) ⟶ σ.obj ((Paths.of krQ).obj .tgt))
    (w : ∀ a, ρ.map (Kronecker.arrowPath a) ≫ q = p ≫ σ.map (Kronecker.arrowPath a)) :
    (krHom p q w).app ((Paths.of krQ).obj .src) = p :=
  kroneckerHom_app_src p q w

private lemma krHom_app_tgt {k : Type u} [Field k] {ρ σ : QuiverRep.{u, 0, 0, u} k krQ}
    (p : ρ.obj ((Paths.of krQ).obj .src) ⟶ σ.obj ((Paths.of krQ).obj .src))
    (q : ρ.obj ((Paths.of krQ).obj .tgt) ⟶ σ.obj ((Paths.of krQ).obj .tgt))
    (w : ∀ a, ρ.map (Kronecker.arrowPath a) ≫ q = p ≫ σ.map (Kronecker.arrowPath a)) :
    (krHom p q w).app ((Paths.of krQ).obj .tgt) = q :=
  kroneckerHom_app_tgt p q w

private lemma krDefect_proj_indec {k : Type u} [Field k] (P : ModuleCat.{u} (krAlg k))
    [FiniteDimensional k P] (hiP : Indecomposable P) [Projective P] :
    kroneckerDefect P = -1 := by
  let G := quiverRepFunctor.{u, 0, 0, u} k krQ
  have hfdV : ∀ v : krQ, FiniteDimensional k ((G.obj P).obj ((Paths.of krQ).obj v)) := fun v ↦
    isFinDim_iff.mp (isFinDim_quiverRepFunctor_obj k krQ P inferInstance) v
  obtain ⟨hps1, hps2, hpt1, hpt2⟩ := krDim_indecProjModule k
  by_cases h0 : kroneckerDimSrc P = 0
  · have h0' : Module.finrank k ((G.obj P).obj ((Paths.of krQ).obj .src)) = 0 := by
      simpa only [kroneckerDimSrc, dimVector_apply, G] using h0
    have : FiniteDimensional k ((G.obj P).obj ((Paths.of krQ).obj .src)) := hfdV .src
    have hsub_src : Subsingleton ((G.obj P).obj ((Paths.of krQ).obj .src)) :=
      (Module.finrank_zero_iff (R := k)).mp h0'
    have hpos := kroneckerTotalDim_pos_of_not_isZero P hiP.1
    have hgt : 0 < Module.finrank k ((G.obj P).obj ((Paths.of krQ).obj .tgt)) := by
      have : 0 < kroneckerDimTgt P := by dsimp [kroneckerTotalDim] at hpos; omega
      simpa only [kroneckerDimTgt, dimVector_apply, G] using this
    have : Nontrivial ((G.obj P).obj ((Paths.of krQ).obj .tgt)) :=
      Module.finrank_pos_iff.mp hgt
    obtain ⟨y, hy0⟩ := exists_ne (0 : (G.obj P).obj ((Paths.of krQ).obj .tgt))
    obtain ⟨φ, hφ⟩ := exists_dual_apply_ne_zero (k := k) hy0
    let y₀ := (φ y)⁻¹ • y
    have hφy : φ y₀ = 1 := by simp [y₀, map_smul, inv_mul_cancel₀ hφ]
    let pt := indecProjRep k krQ .tgt
    let b_tgt : pt.obj ((Paths.of krQ).obj .tgt) :=
      indecProjRepBasis k (.tgt : krQ) .tgt _root_.Quiver.Path.nil
    let u : pt ⟶ G.obj P := (indecProjRepHomEquiv .tgt (G.obj P)).symm y₀
    let q_src : (G.obj P).obj ((Paths.of krQ).obj .src) ⟶ pt.obj ((Paths.of krQ).obj .src) := 0
    let q_tgt : (G.obj P).obj ((Paths.of krQ).obj .tgt) ⟶ pt.obj ((Paths.of krQ).obj .tgt) :=
      ModuleCat.ofHom ((LinearMap.toSpanSingleton k (pt.obj ((Paths.of krQ).obj .tgt))
        b_tgt).comp (φ : Module.Dual k ((G.obj P).obj ((Paths.of krQ).obj .tgt))))
    let q : G.obj P ⟶ pt := krHom q_src q_tgt fun a ↦ by
      apply ModuleCat.hom_ext; ext z
      have hz : z = 0 := hsub_src.elim z 0
      rw [hz, map_zero, map_zero]
    have hqu : u ≫ q = 𝟙 pt := (indecProjRepHomEquiv .tgt pt).injective <| by
      have hid_b : indecProjRepHomEquiv .tgt pt (𝟙 pt) = b_tgt := by
        rw [indecProjRepHomEquiv_apply]; rfl
      rw [indecProjRepHomEquiv_comp, LinearEquiv.apply_symm_apply, hid_b, krHom_app_tgt]
      change (LinearMap.toSpanSingleton k (pt.obj ((Paths.of krQ).obj .tgt)) b_tgt) (φ y₀) = b_tgt
      rw [hφy, LinearMap.toSpanSingleton_apply, one_smul]
    rcases (indecomposable_iff_idempotent_eq_zero_or_id.mp
        (G.indecomposable_obj_of_map_bijective hiP
          ((Functor.FullyFaithful.ofFullyFaithful G).map_bijective _ _))).2
        (q ≫ u) (by simp [reassoc_of% hqu]) with hz | hid
    · exfalso
      have h0'' : u = 0 := by rw [← Category.id_comp u, ← hqu, Category.assoc, hz, comp_zero]
      have hx := congrArg (indecProjRepHomEquiv .tgt (G.obj P)) h0''
      rw [LinearEquiv.apply_symm_apply, map_zero] at hx
      have : φ y₀ = 0 := by rw [hx, map_zero]
      exact one_ne_zero (hφy.symm.trans this)
    · have iso : G.obj P ≅ pt := ⟨q, u, hid, hqu⟩
      have hd := dimVector_eq_of_iso (iso ≪≫ (indecProjModuleIso k krQ .tgt).symm)
      have hs' := congrFun hd .src; have ht' := congrFun hd .tgt
      change kroneckerDimSrc P = kroneckerDimSrc (indecProjModule k krQ .tgt) at hs'
      change kroneckerDimTgt P = kroneckerDimTgt (indecProjModule k krQ .tgt) at ht'
      simp [kroneckerDefect, hs', ht', hpt1, hpt2]
  · have hpos_s : 0 < Module.finrank k ((G.obj P).obj ((Paths.of krQ).obj .src)) := by
      have : 0 < kroneckerDimSrc P := Nat.pos_of_ne_zero h0
      simpa only [kroneckerDimSrc, dimVector_apply, G] using this
    have : Nontrivial ((G.obj P).obj ((Paths.of krQ).obj .src)) :=
      Module.finrank_pos_iff.mp hpos_s
    obtain ⟨x, hx0⟩ := exists_ne (0 : (G.obj P).obj ((Paths.of krQ).obj .src))
    obtain ⟨φ, hφ⟩ := exists_dual_apply_ne_zero (k := k) hx0
    let x₀ := (φ x)⁻¹ • x
    have hφx : φ x₀ = 1 := by simp [x₀, map_smul, inv_mul_cancel₀ hφ]
    let ps := indecProjRep k krQ .src
    let b_src : ps.obj ((Paths.of krQ).obj .src) :=
      indecProjRepBasis k (.src : krQ) .src _root_.Quiver.Path.nil
    let S : QuiverRep.{u, 0, 0, u} k krQ := kroneckerRep k (ModuleCat.of k k) 0 0
    have hS_tgt_zero : IsZero (S.obj ((Paths.of krQ).obj .tgt)) := by
      rw [Paths.of_obj, kroneckerRep_obj_tgt]; exact Limits.isZero_zero _
    have hS_tgt_sub : Subsingleton (S.obj ((Paths.of krQ).obj .tgt)) :=
      ModuleCat.subsingleton_of_isZero hS_tgt_zero
    let eS : S.obj ((Paths.of krQ).obj .src) ≃ₗ[k] k :=
      (eqToIso (show S.obj ((Paths.of krQ).obj .src) = ModuleCat.of k k from by
        rw [Paths.of_obj, kroneckerRep_obj_src])).toLinearEquiv
    let π : ps ⟶ S := (indecProjRepHomEquiv .src S).symm (eS.symm (1 : k))
    have hπ_epi : Epi π := by
      have happ_s : Epi (π.app ((Paths.of krQ).obj .src)) :=
        (ModuleCat.epi_iff_surjective _).mpr fun c ↦ ⟨eS c • b_src, by
          have hπ1 : (π.app ((Paths.of krQ).obj .src)).hom b_src = eS.symm 1 := by
            rw [← indecProjRepHomEquiv_apply .src S π]
            exact LinearEquiv.apply_symm_apply _ _
          rw [map_smul, hπ1, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]⟩
      have happ_t : Epi (π.app ((Paths.of krQ).obj .tgt)) :=
        (ModuleCat.epi_iff_surjective _).mpr fun c ↦ ⟨0, hS_tgt_sub.elim _ _⟩
      exact (NatTrans.epi_iff_epi_app π).mpr fun v ↦ by
        cases v
        · exact happ_s
        · exact happ_t
    let f_src : (G.obj P).obj ((Paths.of krQ).obj .src) ⟶ S.obj ((Paths.of krQ).obj .src) :=
      ModuleCat.ofHom (eS.symm.toLinearMap.comp φ)
    let f_tgt : (G.obj P).obj ((Paths.of krQ).obj .tgt) ⟶ S.obj ((Paths.of krQ).obj .tgt) := 0
    let f : G.obj P ⟶ S := krHom f_src f_tgt fun a ↦ by
      apply ModuleCat.hom_ext; ext z; exact hS_tgt_sub.elim _ _
    have : Projective (G.obj P) := (G.asEquivalence.map_projective_iff P).mpr ‹_›
    let h : G.obj P ⟶ ps := Projective.factorThru f π
    have hf : h ≫ π = f := Projective.factorThru_comp f π
    have hc : (h.app ((Paths.of krQ).obj .src)).hom x₀ ≠ 0 := fun hz ↦ by
      have h1 := congrArg (fun g : G.obj P ⟶ S ↦
        eS ((g.app ((Paths.of krQ).obj .src)).hom x₀)) hf
      change eS ((π.app ((Paths.of krQ).obj .src)).hom
        ((h.app ((Paths.of krQ).obj .src)).hom x₀)) =
        eS ((f.app ((Paths.of krQ).obj .src)).hom x₀) at h1
      rw [hz, map_zero, map_zero, krHom_app_src] at h1
      have hfx : eS (f_src.hom x₀) = φ x₀ := LinearEquiv.apply_symm_apply eS (φ x₀)
      rw [hfx, hφx] at h1
      exact one_ne_zero h1.symm
    obtain ⟨c, hcx⟩ := exists_eq_smul_indecProjRepBasis_nil k (.src : krQ)
      (fun p ↦ Kronecker.isAcyclic.eq_nil p) (h.app ((Paths.of krQ).obj .src) x₀)
    have hcx' : (h.app ((Paths.of krQ).obj .src)).hom x₀ = c • b_src := hcx
    have hc0 : c ≠ 0 := fun hc0 ↦ hc (by rw [hcx', hc0, zero_smul])
    let u : ps ⟶ G.obj P := (indecProjRepHomEquiv .src (G.obj P)).symm (c⁻¹ • x₀)
    have huh : u ≫ h = 𝟙 ps := (indecProjRepHomEquiv .src ps).injective <| by
      have hid_b : indecProjRepHomEquiv .src ps (𝟙 ps) = b_src := by
        rw [indecProjRepHomEquiv_apply]; rfl
      have hnil : c⁻¹ • (c • b_src) = b_src := by
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      have h1 : (h.app ((Paths.of krQ).obj .src)).hom (c⁻¹ • x₀) = b_src := by
        rw [map_smul, hcx']; exact hnil
      rw [indecProjRepHomEquiv_comp, LinearEquiv.apply_symm_apply, hid_b, h1]
    rcases (indecomposable_iff_idempotent_eq_zero_or_id.mp
        (G.indecomposable_obj_of_map_bijective hiP
          ((Functor.FullyFaithful.ofFullyFaithful G).map_bijective _ _))).2
        (h ≫ u) (by simp [reassoc_of% huh]) with hz | hid
    · exfalso
      have h0' : u = 0 := by rw [← Category.id_comp u, ← huh, Category.assoc, hz, comp_zero]
      have hx0' := congrArg (indecProjRepHomEquiv .src (G.obj P)) h0'
      rw [LinearEquiv.apply_symm_apply, map_zero] at hx0'
      exact hc (by rw [← smul_inv_smul₀ hc0 x₀, hx0', smul_zero, map_zero])
    · have iso : G.obj P ≅ ps := ⟨h, u, hid, huh⟩
      have hd := dimVector_eq_of_iso (iso ≪≫ (indecProjModuleIso k krQ .src).symm)
      have hs' := congrFun hd .src; have ht' := congrFun hd .tgt
      change kroneckerDimSrc P = kroneckerDimSrc (indecProjModule k krQ .src) at hs'
      change kroneckerDimTgt P = kroneckerDimTgt (indecProjModule k krQ .src) at ht'
      simp [kroneckerDefect, hs', ht', hps1, hps2]

private lemma krDefect_inj_indec {k : Type u} [Field k] (I : ModuleCat.{u} (krAlg k))
    [FiniteDimensional k I] (hiI : Indecomposable I) [Injective I] :
    kroneckerDefect I = 1 := by
  let G := quiverRepFunctor.{u, 0, 0, u} k krQ
  have hfdV : ∀ v : krQ, FiniteDimensional k ((G.obj I).obj ((Paths.of krQ).obj v)) := fun v ↦
    isFinDim_iff.mp (isFinDim_quiverRepFunctor_obj k krQ I inferInstance) v
  obtain ⟨his1, his2, hit1, hit2⟩ := krDim_indecInjModule k
  by_cases h0 : kroneckerDimTgt I = 0
  · have h0' : Module.finrank k ((G.obj I).obj ((Paths.of krQ).obj .tgt)) = 0 := by
      simpa only [kroneckerDimTgt, dimVector_apply, G] using h0
    have : FiniteDimensional k ((G.obj I).obj ((Paths.of krQ).obj .tgt)) := hfdV .tgt
    have hsub_tgt : Subsingleton ((G.obj I).obj ((Paths.of krQ).obj .tgt)) :=
      (Module.finrank_zero_iff (R := k)).mp h0'
    have hpos := kroneckerTotalDim_pos_of_not_isZero I hiI.1
    have hgt : 0 < Module.finrank k ((G.obj I).obj ((Paths.of krQ).obj .src)) := by
      have : 0 < kroneckerDimSrc I := by dsimp [kroneckerTotalDim] at hpos; omega
      simpa only [kroneckerDimSrc, dimVector_apply, G] using this
    have : Nontrivial ((G.obj I).obj ((Paths.of krQ).obj .src)) :=
      Module.finrank_pos_iff.mp hgt
    obtain ⟨x, hx0⟩ := exists_ne (0 : (G.obj I).obj ((Paths.of krQ).obj .src))
    obtain ⟨φ, hφ⟩ := exists_dual_apply_ne_zero (k := k) hx0
    let x₀ := (φ x)⁻¹ • x
    have hφx : φ x₀ = 1 := by simp [x₀, map_smul, inv_mul_cancel₀ hφ]
    let is_rep := indecInjRep k krQ .src
    let q : G.obj I ⟶ is_rep := (indecInjRepHomEquiv .src (G.obj I)).symm φ
    let u_src : is_rep.obj ((Paths.of krQ).obj .src) ⟶ (G.obj I).obj ((Paths.of krQ).obj .src) :=
      ModuleCat.ofHom ((LinearMap.toSpanSingleton k ((G.obj I).obj ((Paths.of krQ).obj .src))
        (x₀ : (G.obj I).obj ((Paths.of krQ).obj .src))).comp
        (LinearMap.proj (_root_.Quiver.Path.nil : _root_.Quiver.Path (Kronecker.src : krQ) .src)))
    let u_tgt : is_rep.obj ((Paths.of krQ).obj .tgt) ⟶ (G.obj I).obj ((Paths.of krQ).obj .tgt) := 0
    let u : is_rep ⟶ G.obj I := krHom u_src u_tgt fun a ↦ by
      apply ModuleCat.hom_ext; ext z; exact hsub_tgt.elim _ _
    let c1 : is_rep.obj ((Paths.of krQ).obj .src) :=
      fun _ : _root_.Quiver.Path (Kronecker.src : krQ) .src ↦ (1 : k)
    have hu_c1 : u_src.hom c1 = x₀ := one_smul k x₀
    have hqu : u ≫ q = 𝟙 is_rep := (indecInjRepHomEquiv .src is_rep).injective <| by
      rw [indecInjRepHomEquiv_comp, LinearEquiv.apply_symm_apply]
      apply LinearMap.ext; intro f0
      have hf0 : f0 = (f0 _root_.Quiver.Path.nil) • c1 := funext fun p ↦ by
        rw [Kronecker.path_src_src_eq_nil p]
        change f0 _root_.Quiver.Path.nil = (f0 _root_.Quiver.Path.nil) * (1 : k)
        exact (mul_one _).symm
      rw [hf0, map_smul, map_smul]
      have hu1 : (u.app ((Paths.of krQ).obj .src)).hom c1 = x₀ := by
        rw [krHom_app_src]; exact hu_c1
      have hid_c1 : indecInjRepHomEquiv .src is_rep (𝟙 is_rep) c1 = (1 : k) := by
        rw [indecInjRepHomEquiv_apply]; rfl
      change (f0 .nil) • φ ((u.app ((Paths.of krQ).obj .src)).hom c1) =
        (f0 .nil) • (indecInjRepHomEquiv .src is_rep (𝟙 is_rep) c1)
      rw [hu1, hφx, hid_c1]
    rcases (indecomposable_iff_idempotent_eq_zero_or_id.mp
        (G.indecomposable_obj_of_map_bijective hiI
          ((Functor.FullyFaithful.ofFullyFaithful G).map_bijective _ _))).2
        (q ≫ u) (by simp [reassoc_of% hqu]) with hz | hid
    · exfalso
      have h0'' : u = 0 := by rw [← Category.id_comp u, ← hqu, Category.assoc, hz, comp_zero]
      have hv := congrArg (fun g : is_rep ⟶ G.obj I ↦ (g.app ((Paths.of krQ).obj .src)).hom c1)
        h0''
      have hv0 : ((0 : is_rep ⟶ G.obj I).app ((Paths.of krQ).obj .src)).hom c1 = 0 := by simp
      rw [hv0] at hv
      have h1 : φ ((u.app ((Paths.of krQ).obj .src)).hom c1) = 1 := by
        rw [krHom_app_src, hu_c1, hφx]
      rw [hv, map_zero] at h1
      exact zero_ne_one h1
    · have iso : G.obj I ≅ is_rep := ⟨q, u, hid, hqu⟩
      have hd := dimVector_eq_of_iso (iso ≪≫ (indecInjModuleIso k krQ .src).symm)
      have hs' := congrFun hd .src; have ht' := congrFun hd .tgt
      change kroneckerDimSrc I = kroneckerDimSrc (indecInjModule k krQ .src) at hs'
      change kroneckerDimTgt I = kroneckerDimTgt (indecInjModule k krQ .src) at ht'
      simp [kroneckerDefect, hs', ht', his1, his2]
  · have hpos_t : 0 < Module.finrank k ((G.obj I).obj ((Paths.of krQ).obj .tgt)) := by
      have : 0 < kroneckerDimTgt I := Nat.pos_of_ne_zero h0
      simpa only [kroneckerDimTgt, dimVector_apply, G] using this
    have : Nontrivial ((G.obj I).obj ((Paths.of krQ).obj .tgt)) :=
      Module.finrank_pos_iff.mp hpos_t
    obtain ⟨y, hy0⟩ := exists_ne (0 : (G.obj I).obj ((Paths.of krQ).obj .tgt))
    obtain ⟨φ, hφ⟩ := exists_dual_apply_ne_zero (k := k) hy0
    let y₀ := (φ y)⁻¹ • y
    have hφy : φ y₀ = 1 := by simp [y₀, map_smul, inv_mul_cancel₀ hφ]
    let it_rep := indecInjRep k krQ .tgt
    let S : QuiverRep.{u, 0, 0, u} k krQ := kroneckerRep k 0 (ModuleCat.of k k) 0
    have hS_src_zero : IsZero (S.obj ((Paths.of krQ).obj .src)) := by
      rw [Paths.of_obj, kroneckerRep_obj_src]; exact Limits.isZero_zero _
    have hS_src_sub : Subsingleton (S.obj ((Paths.of krQ).obj .src)) :=
      ModuleCat.subsingleton_of_isZero hS_src_zero
    let eS : S.obj ((Paths.of krQ).obj .tgt) ≃ₗ[k] k :=
      (eqToIso (show S.obj ((Paths.of krQ).obj .tgt) = ModuleCat.of k k from by
        rw [Paths.of_obj, kroneckerRep_obj_tgt])).toLinearEquiv
    let f_src : S.obj ((Paths.of krQ).obj .src) ⟶ (G.obj I).obj ((Paths.of krQ).obj .src) := 0
    let f_tgt : S.obj ((Paths.of krQ).obj .tgt) ⟶ (G.obj I).obj ((Paths.of krQ).obj .tgt) :=
      ModuleCat.ofHom ((LinearMap.toSpanSingleton k ((G.obj I).obj ((Paths.of krQ).obj .tgt))
        (y₀ : (G.obj I).obj ((Paths.of krQ).obj .tgt))).comp eS.toLinearMap)
    let f : S ⟶ G.obj I := krHom f_src f_tgt fun a ↦ by
      apply ModuleCat.hom_ext; ext z
      have hz : z = 0 := hS_src_sub.elim z 0
      rw [hz, map_zero, map_zero]
    let ι : S ⟶ it_rep := (indecInjRepHomEquiv .tgt S).symm eS.toLinearMap
    have hι_id : indecInjRepHomEquiv .tgt S ι = eS.toLinearMap :=
      LinearEquiv.apply_symm_apply _ _
    have hι_mono : Mono ι := by
      have hm_s : Mono (ι.app ((Paths.of krQ).obj .src)) := (ModuleCat.mono_iff_injective _).mpr
        fun a b _ ↦ hS_src_sub.elim a b
      have hm_t : Mono (ι.app ((Paths.of krQ).obj .tgt)) := (ModuleCat.mono_iff_injective _).mpr
        fun a b hab ↦ eS.injective <| by
          have ha : eS a = (ι.app ((Paths.of krQ).obj .tgt)).hom a .nil := by
            rw [← indecInjRepHomEquiv_apply .tgt S ι a, hι_id]; rfl
          have hb : eS b = (ι.app ((Paths.of krQ).obj .tgt)).hom b .nil := by
            rw [← indecInjRepHomEquiv_apply .tgt S ι b, hι_id]; rfl
          rw [ha, hb]
          exact congrArg (fun fn : (_root_.Quiver.Path (Kronecker.tgt : krQ) .tgt → k) ↦ fn .nil)
            hab
      exact (NatTrans.mono_iff_mono_app ι).mpr fun v ↦ by
        cases v
        · exact hm_s
        · exact hm_t
    have : Injective (G.obj I) := (G.asEquivalence.map_injective_iff I).mpr ‹_›
    let u : it_rep ⟶ G.obj I := Injective.factorThru f ι
    have hιu : ι ≫ u = f := Injective.comp_factorThru f ι
    let ψ : Module.Dual k (it_rep.obj ((Paths.of krQ).obj .tgt)) :=
      φ.comp (u.app ((Paths.of krQ).obj .tgt)).hom
    let c1 : it_rep.obj ((Paths.of krQ).obj .tgt) :=
      fun _ : _root_.Quiver.Path (Kronecker.tgt : krQ) .tgt ↦ (1 : k)
    let s1 : S.obj ((Paths.of krQ).obj .tgt) := eS.symm (1 : k)
    have hψ_nil : ψ c1 = 1 := by
      have h1 := congrArg (fun g : S ⟶ G.obj I ↦ (g.app ((Paths.of krQ).obj .tgt)).hom s1) hιu
      change (u.app ((Paths.of krQ).obj .tgt)).hom ((ι.app ((Paths.of krQ).obj .tgt)).hom s1) =
        (f.app ((Paths.of krQ).obj .tgt)).hom s1 at h1
      have hs1_eq : (ι.app ((Paths.of krQ).obj .tgt)).hom s1 .nil = eS s1 := by
        rw [← indecInjRepHomEquiv_apply .tgt S ι s1, hι_id]; rfl
      have hι1 : (ι.app ((Paths.of krQ).obj .tgt)).hom s1 = c1 := funext fun p ↦
        (congrArg ((ι.app ((Paths.of krQ).obj .tgt)).hom s1)
          (Kronecker.path_tgt_tgt_eq_nil p)).trans
          (hs1_eq.trans (LinearEquiv.apply_symm_apply eS 1))
      have hf1 : (f.app ((Paths.of krQ).obj .tgt)).hom s1 = y₀ := by
        rw [krHom_app_tgt]
        change (LinearMap.toSpanSingleton k ((G.obj I).obj ((Paths.of krQ).obj .tgt)) y₀)
          (eS s1) = y₀
        rw [LinearEquiv.apply_symm_apply, LinearMap.toSpanSingleton_apply, one_smul]
      rw [hι1, hf1] at h1
      change φ ((u.app ((Paths.of krQ).obj .tgt)).hom c1) = 1
      rw [h1, hφy]
    let q : G.obj I ⟶ it_rep := (indecInjRepHomEquiv .tgt (G.obj I)).symm φ
    have hqu : u ≫ q = 𝟙 it_rep := (indecInjRepHomEquiv .tgt it_rep).injective <| by
      rw [indecInjRepHomEquiv_comp, LinearEquiv.apply_symm_apply]
      apply LinearMap.ext; intro f0
      have hf0 : f0 = (f0 _root_.Quiver.Path.nil) • c1 := funext fun p ↦ by
        rw [Kronecker.path_tgt_tgt_eq_nil p]
        change f0 _root_.Quiver.Path.nil = (f0 _root_.Quiver.Path.nil) * (1 : k)
        exact (mul_one _).symm
      rw [hf0, map_smul, map_smul]
      have hid_c1 : indecInjRepHomEquiv .tgt it_rep (𝟙 it_rep) c1 = (1 : k) := by
        rw [indecInjRepHomEquiv_apply]; rfl
      change (f0 .nil) • ψ c1 = (f0 .nil) • (indecInjRepHomEquiv .tgt it_rep (𝟙 it_rep) c1)
      rw [hψ_nil, hid_c1]
    rcases (indecomposable_iff_idempotent_eq_zero_or_id.mp
        (G.indecomposable_obj_of_map_bijective hiI
          ((Functor.FullyFaithful.ofFullyFaithful G).map_bijective _ _))).2
        (q ≫ u) (by simp [reassoc_of% hqu]) with hz | hid
    · exact absurd (by
        have h0'' : u = 0 := by rw [← Category.id_comp u, ← hqu, Category.assoc, hz, comp_zero]
        have hv := congrArg (fun g : it_rep ⟶ G.obj I ↦
          (g.app ((Paths.of krQ).obj .tgt)).hom c1) h0''
        have hv0 : ((0 : it_rep ⟶ G.obj I).app ((Paths.of krQ).obj .tgt)).hom c1 = 0 := by simp
        rw [hv0] at hv
        dsimp [ψ] at hψ_nil; rw [hv, map_zero] at hψ_nil; exact hψ_nil.symm)
        one_ne_zero
    · have iso : G.obj I ≅ it_rep := ⟨q, u, hid, hqu⟩
      have hd := dimVector_eq_of_iso (iso ≪≫ (indecInjModuleIso k krQ .tgt).symm)
      have hs' := congrFun hd .src; have ht' := congrFun hd .tgt
      change kroneckerDimSrc I = kroneckerDimSrc (indecInjModule k krQ .tgt) at hs'
      change kroneckerDimTgt I = kroneckerDimTgt (indecInjModule k krQ .tgt) at ht'
      simp [kroneckerDefect, hs', ht', hit1, hit2]

/-- Over an arbitrary field `k`, a finite-dimensional Kronecker module is preprojective
indecomposable if and only if it is indecomposable with strictly negative defect. -/
theorem isPreprojectiveIndec_kronecker_iff {k : Type u} [Field k]
    (M : (ModuleCat.finDimProp k (pathAlgebra k (Kronecker (Fin 2)))).FullSubcategory) :
    isPreprojectiveIndec k (pathAlgebra k (Kronecker (Fin 2))) M ↔
      Indecomposable M ∧ kroneckerDefect M.obj < 0 := by
  classical
  rw [isPreprojectiveIndec_iff]
  refine ⟨fun ⟨hi, hex⟩ ↦ ⟨hi, ?_⟩, fun ⟨hi, hneg⟩ ↦ ⟨hi, ?_⟩⟩
  · let t := Nat.find hex
    have ht : Projective ((arTransObj k)^[t] M.obj) := Nat.find_spec hex
    have hstep : ∀ s ≤ t, Indecomposable ((arTransObj k)^[s] M.obj) ∧
        kroneckerDefect ((arTransObj k)^[s] M.obj) = kroneckerDefect M.obj := fun s hs ↦ by
      induction s with
      | zero => exact ⟨(krFM_indec_iff M).mp hi, rfl⟩
      | succ s ih =>
        obtain ⟨his, hds⟩ := ih (Nat.le_of_succ_le hs)
        have : FiniteDimensional k ((arTransObj k)^[s] M.obj) :=
          finiteDimensional_iterate_arTransObj k s M.obj
        have hnP : ¬ Projective ((arTransObj k)^[s] M.obj) :=
          Nat.find_min hex (Nat.lt_of_succ_le hs)
        rw [iterate_succ_apply']
        exact ⟨(indecomposable_arTransObj_iff k _ his).mpr hnP,
          (krDefect_arTransObj _ his hnP).1.trans hds⟩
    obtain ⟨hit, hdt⟩ := hstep t (le_refl t)
    have : FiniteDimensional k ((arTransObj k)^[t] M.obj) :=
      finiteDimensional_iterate_arTransObj k t M.obj
    rw [← hdt, krDefect_proj_indec _ hit]; omega
  · suffices hgen : ∀ n (X : krFM k), kroneckerTotalDim X.obj ≤ n → Indecomposable X →
        kroneckerDefect X.obj < 0 → ∃ t : ℕ, Projective ((arTransObj k)^[t] X.obj) from
      hgen (kroneckerTotalDim M.obj) M (le_refl _) hi hneg
    intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro X hn hiX hdX
    by_cases hP : Projective X.obj
    · exact ⟨0, hP⟩
    · let T : krFM k := mkKrFM (arTransObj k X.obj)
      have hiT : Indecomposable T := (krFM_indec_iff _).mpr
        ((indecomposable_arTransObj_iff k X.obj ((krFM_indec_iff X).mp hiX)).mpr hP)
      obtain ⟨hdT, htot⟩ := krDefect_arTransObj X.obj ((krFM_indec_iff X).mp hiX) hP
      have hlt : kroneckerTotalDim T.obj < n := by
        change kroneckerTotalDim (arTransObj k X.obj) < n
        have hpos := kroneckerTotalDim_pos_of_not_isZero X.obj ((krFM_indec_iff X).mp hiX).1
        omega
      obtain ⟨t, ht⟩ := ih _ hlt T (le_refl _) hiT (hdT.symm ▸ hdX)
      exact ⟨t + 1, by rw [iterate_succ_apply]; exact ht⟩

/-- Over an arbitrary field `k`, a finite-dimensional Kronecker module is preinjective
indecomposable if and only if it is indecomposable with strictly positive defect. -/
theorem isPreinjectiveIndec_kronecker_iff {k : Type u} [Field k]
    (M : (ModuleCat.finDimProp k (pathAlgebra k (Kronecker (Fin 2)))).FullSubcategory) :
    isPreinjectiveIndec k (pathAlgebra k (Kronecker (Fin 2))) M ↔
      Indecomposable M ∧ 0 < kroneckerDefect M.obj := by
  classical
  rw [isPreinjectiveIndec_iff]
  refine ⟨fun ⟨hi, hex⟩ ↦ ⟨hi, ?_⟩, fun ⟨hi, hpos⟩ ↦ ⟨hi, ?_⟩⟩
  · let t := Nat.find hex
    have ht : Injective ((arInvTransObj k)^[t] M.obj) := Nat.find_spec hex
    have hstep : ∀ s ≤ t, Indecomposable ((arInvTransObj k)^[s] M.obj) ∧
        kroneckerDefect ((arInvTransObj k)^[s] M.obj) = kroneckerDefect M.obj := fun s hs ↦ by
      induction s with
      | zero => exact ⟨(krFM_indec_iff M).mp hi, rfl⟩
      | succ s ih =>
        obtain ⟨his, hds⟩ := ih (Nat.le_of_succ_le hs)
        have : FiniteDimensional k ((arInvTransObj k)^[s] M.obj) :=
          finiteDimensional_iterate_arInvTransObj k s M.obj
        have hnI : ¬ Injective ((arInvTransObj k)^[s] M.obj) :=
          Nat.find_min hex (Nat.lt_of_succ_le hs)
        rw [iterate_succ_apply']
        exact ⟨(indecomposable_arInvTransObj_iff k _ his).mpr hnI,
          (krDefect_arInvTransObj _ his hnI).1.trans hds⟩
    obtain ⟨hit, hdt⟩ := hstep t (le_refl t)
    have : FiniteDimensional k ((arInvTransObj k)^[t] M.obj) :=
      finiteDimensional_iterate_arInvTransObj k t M.obj
    rw [← hdt, krDefect_inj_indec _ hit]; omega
  · suffices hgen : ∀ n (X : krFM k), kroneckerTotalDim X.obj ≤ n → Indecomposable X →
        0 < kroneckerDefect X.obj → ∃ t : ℕ, Injective ((arInvTransObj k)^[t] X.obj) from
      hgen (kroneckerTotalDim M.obj) M (le_refl _) hi hpos
    intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro X hn hiX hdX
    by_cases hI : Injective X.obj
    · exact ⟨0, hI⟩
    · let T : krFM k := mkKrFM (arInvTransObj k X.obj)
      have hiT : Indecomposable T := (krFM_indec_iff _).mpr
        ((indecomposable_arInvTransObj_iff k X.obj ((krFM_indec_iff X).mp hiX)).mpr hI)
      obtain ⟨hdT, htot⟩ := krDefect_arInvTransObj X.obj ((krFM_indec_iff X).mp hiX) hI
      have hlt : kroneckerTotalDim T.obj < n := by
        change kroneckerTotalDim (arInvTransObj k X.obj) < n
        omega
      obtain ⟨t, ht⟩ := ih _ hlt T (le_refl _) hiT (hdT.symm ▸ hdX)
      exact ⟨t + 1, by rw [iterate_succ_apply]; exact ht⟩

/-- Over an arbitrary field `k`, a finite-dimensional Kronecker module is regular indecomposable if
and only if it is indecomposable with zero defect. -/
theorem isRegularIndec_kronecker_iff {k : Type u} [Field k]
    (M : (ModuleCat.finDimProp k (pathAlgebra k (Kronecker (Fin 2)))).FullSubcategory) :
    isRegularIndec k (pathAlgebra k (Kronecker (Fin 2))) M ↔
      Indecomposable M ∧ kroneckerDefect M.obj = 0 := by
  simp only [isRegularIndec_iff]
  rw [isPreprojectiveIndec_kronecker_iff, isPreinjectiveIndec_kronecker_iff]
  refine and_congr_right fun hi ↦ ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hz ↦ ?_⟩
  · have h1' : ¬ kroneckerDefect M.obj < 0 := fun hlt ↦ h1 ⟨hi, hlt⟩
    have h2' : ¬ 0 < kroneckerDefect M.obj := fun hgt ↦ h2 ⟨hi, hgt⟩
    omega
  · exact ⟨fun ⟨_, h⟩ ↦ by omega, fun ⟨_, h⟩ ↦ by omega⟩

end KroneckerDefectClassification

/-! ### 3. Component Hom-Orthogonality for the Kronecker Quiver -/

section KroneckerOrthogonality

private lemma subsingleton_dual_iff_kr {k : Type u} [Field k] {V : Type u} [AddCommGroup V]
    [Module k V] : Subsingleton (Module.Dual k V) ↔ Subsingleton V :=
  ⟨fun h ↦ ⟨fun x y ↦ by_contra fun hne ↦ let b := Module.Basis.ofVectorSpace k V
    let ⟨j, hj⟩ := Finsupp.ne_iff.mp fun h0 ↦ sub_ne_zero.mpr hne (b.repr.injective (h0.trans
      (map_zero _).symm))
    hj (congrArg (· (x - y)) (h.elim (b.coord j) 0))⟩,
   fun h ↦ ⟨fun _ _ ↦ LinearMap.ext fun x ↦ by simp [h.elim x 0]⟩⟩

private lemma injective_iff_projective_finDimDual_kr {k : Type u} [Field k]
    (M : ModuleCat.{u} (krAlg k)) [FiniteDimensional k M] :
    Injective M ↔ Module.Projective (krAlg k)ᵐᵒᵖ (ModuleCat.finDimDual k M) := by
  rw [← isZero_arInvTransObj_iff k M, arInvTransObj_def, ModuleCat.isZero_iff_subsingleton,
    (ModuleCat.finDimDualLeftEquiv k _).toEquiv.subsingleton_congr, subsingleton_dual_iff_kr,
    ← ModuleCat.isZero_iff_subsingleton, isZero_arTransObj_iff k, IsProjective.iff_projective]

private lemma subsingleton_hom_inj_of_defect_nonpos {k : Type u} [Field k] {Q R : krFM k}
    [Injective Q.obj] (hiR : Indecomposable R) (hdR : kroneckerDefect R.obj ≤ 0) :
    Subsingleton (Q.obj ⟶ R.obj) :=
  subsingleton_of_forall_eq 0 fun f ↦ by_contra fun hf ↦ by
    have := instIsHereditaryPathAlgebraOp k krQ
    let im := LinearMap.range f.hom
    let M : ModuleCat.{u} (krAlg k) := ModuleCat.of (krAlg k) im
    have : FiniteDimensional k M :=
      FiniteDimensional.of_injective (im.subtype.restrictScalars k) Subtype.val_injective
    let π : Q.obj ⟶ M := ModuleCat.ofHom f.hom.rangeRestrict
    let ι : M ⟶ R.obj := ModuleCat.ofHom im.subtype
    have : Mono ι := (ModuleCat.mono_iff_injective ι).mpr Subtype.val_injective
    have : Epi π := (ModuleCat.epi_iff_surjective π).mpr f.hom.surjective_rangeRestrict
    have : Module.Projective (krAlg k)ᵐᵒᵖ (ModuleCat.finDimDual k Q.obj) :=
      (injective_iff_projective_finDimDual_kr Q.obj).mp inferInstance
    have : Module.Projective (krAlg k)ᵐᵒᵖ
        (LinearMap.range (ModuleCat.finDimDualMap k π).hom) :=
      Ring.IsHereditary.projective_of_submodule' _
    have : Module.Projective (krAlg k)ᵐᵒᵖ (ModuleCat.finDimDual k M) := .of_equiv
      (LinearEquiv.ofInjective _ ((ModuleCat.mono_iff_injective _).mp
        (ModuleCat.mono_finDimDualMap_of_epi k π))).symm
    have : Injective M := (injective_iff_projective_finDimDual_kr M).mpr inferInstance
    have hr : ι ≫ Injective.factorThru (𝟙 M) ι = 𝟙 M := Injective.comp_factorThru _ _
    rcases (indecomposable_iff_idempotent_eq_zero_or_id.mp ((krFM_indec_iff R).mp hiR)).2
        (Injective.factorThru (𝟙 M) ι ≫ ι) (by simp [reassoc_of% hr]) with hz | hid
    · apply hf
      change π ≫ ι = 0
      rw [← Category.id_comp ι, ← hr, Category.assoc ι _ ι, hz, comp_zero, comp_zero]
    · have : Injective R.obj := Injective.of_iso ⟨ι, Injective.factorThru (𝟙 M) ι, hr, hid⟩
        inferInstance
      have hd := krDefect_inj_indec R.obj ((krFM_indec_iff R).mp hiR)
      omega

private lemma subsingleton_hom_preinj_aux {k : Type u} [Field k] (t : ℕ) :
    ∀ {Q R : krFM k}, Indecomposable Q → Injective ((arInvTransObj k)^[t] Q.obj) →
      Indecomposable R → kroneckerDefect R.obj ≤ 0 → Subsingleton (Q.obj ⟶ R.obj) := by
  induction t with
  | zero =>
    intro Q R _ hIQ hiR hdR
    rw [iterate_zero_apply] at hIQ
    exact subsingleton_hom_inj_of_defect_nonpos hiR hdR
  | succ t ih =>
    intro Q R hiQ hIQ hiR hdR
    by_cases hQ0 : Injective Q.obj
    · exact subsingleton_hom_inj_of_defect_nonpos hiR hdR
    · have hnIR : ¬ Injective R.obj := fun hI ↦ by
        have hd := krDefect_inj_indec R.obj ((krFM_indec_iff R).mp hiR)
        omega
      let Q' : krFM k := mkKrFM (arInvTransObj k Q.obj)
      let R' : krFM k := mkKrFM (arInvTransObj k R.obj)
      have hiQ' : Indecomposable Q' := (krFM_indec_iff _).mpr
        ((indecomposable_arInvTransObj_iff k Q.obj ((krFM_indec_iff Q).mp hiQ)).mpr hQ0)
      have hiR' : Indecomposable R' := (krFM_indec_iff _).mpr
        ((indecomposable_arInvTransObj_iff k R.obj ((krFM_indec_iff R).mp hiR)).mpr hnIR)
      have hIQ' : Injective ((arInvTransObj k)^[t] Q'.obj) := by
        change Injective ((arInvTransObj k)^[t] (arInvTransObj k Q.obj))
        rwa [← iterate_succ_apply]
      have hdR' : kroneckerDefect R'.obj ≤ 0 := by
        change kroneckerDefect (arInvTransObj k R.obj) ≤ 0
        rw [(krDefect_arInvTransObj R.obj ((krFM_indec_iff R).mp hiR) hnIR).1]; exact hdR
      have hsub := ih hiQ' hIQ' hiR' hdR'
      obtain ⟨eR⟩ := nonempty_iso_arTransObj_arInvTransObj k R.obj ((krFM_indec_iff R).mp hiR) hnIR
      have := instIsHereditaryPathAlgebra k krQ
      have := instIsHereditaryPathAlgebraOp k krQ
      have hsub' : Subsingleton (arInvTransObj k Q.obj ⟶ R'.obj) := hsub
      have hadj : Subsingleton (Q.obj ⟶ arTransObj k R'.obj) :=
        ((hereditaryARAdjEquiv k Q.obj R'.obj).toEquiv).subsingleton_congr.mp hsub'
      exact ((Iso.refl Q.obj).homCongr eR).subsingleton_congr.mp hadj

/-- Over an arbitrary field `k`, there are no nonzero morphisms from a preinjective indecomposable
Kronecker module to a non-preinjective indecomposable Kronecker module. -/
theorem subsingleton_hom_preinj_of_not_preinj_kronecker {k : Type u} [Field k]
    {Q R : (ModuleCat.finDimProp k (pathAlgebra k (Kronecker (Fin 2)))).FullSubcategory}
    (hQ : isPreinjectiveIndec k (pathAlgebra k (Kronecker (Fin 2))) Q)
    (hiR : Indecomposable R)
    (hnR : ¬ isPreinjectiveIndec k (pathAlgebra k (Kronecker (Fin 2))) R) :
    Subsingleton (Q ⟶ R) := by
  rw [isPreinjectiveIndec_iff] at hQ
  obtain ⟨t, ht⟩ := hQ.2
  have hdR : kroneckerDefect R.obj ≤ 0 := by
    by_contra hlt; exact hnR ((isPreinjectiveIndec_kronecker_iff R).mpr ⟨hiR, by omega⟩)
  have hsub := subsingleton_hom_preinj_aux t hQ.1 ht hiR hdR
  exact ⟨fun f g ↦ krFM_ext (hsub.elim f.hom g.hom)⟩

private lemma subsingleton_hom_not_proj_proj {k : Type u} [Field k] {R P : krFM k}
    (hiR : Indecomposable R) (hdR : 0 ≤ kroneckerDefect R.obj) [Projective P.obj] :
    Subsingleton (R.obj ⟶ P.obj) := by
  have := instIsHereditaryPathAlgebra k krQ
  have hnP : ¬ Projective R.obj := fun hp ↦ by
    have hd := krDefect_proj_indec R.obj ((krFM_indec_iff R).mp hiR)
    omega
  exact subsingleton_hom_of_not_projective ((krFM_indec_iff R).mp hiR) hnP

private lemma subsingleton_hom_preproj_aux {k : Type u} [Field k] (t : ℕ) :
    ∀ {R P : krFM k}, Indecomposable R → 0 ≤ kroneckerDefect R.obj →
      Indecomposable P → Projective ((arTransObj k)^[t] P.obj) → Subsingleton (R.obj ⟶ P.obj) := by
  induction t with
  | zero =>
    intro R P hiR hdR _ hPP
    rw [iterate_zero_apply] at hPP
    exact subsingleton_hom_not_proj_proj hiR hdR
  | succ t ih =>
    intro R P hiR hdR hiP hPP
    by_cases hP0 : Projective P.obj
    · exact subsingleton_hom_not_proj_proj hiR hdR
    · have hnPR : ¬ Projective R.obj := fun hp ↦ by
        have hd := krDefect_proj_indec R.obj ((krFM_indec_iff R).mp hiR)
        omega
      let R' : krFM k := mkKrFM (arTransObj k R.obj)
      let P' : krFM k := mkKrFM (arTransObj k P.obj)
      have hiR' : Indecomposable R' := (krFM_indec_iff _).mpr
        ((indecomposable_arTransObj_iff k R.obj ((krFM_indec_iff R).mp hiR)).mpr hnPR)
      have hiP' : Indecomposable P' := (krFM_indec_iff _).mpr
        ((indecomposable_arTransObj_iff k P.obj ((krFM_indec_iff P).mp hiP)).mpr hP0)
      have hPP' : Projective ((arTransObj k)^[t] P'.obj) := by
        change Projective ((arTransObj k)^[t] (arTransObj k P.obj))
        rwa [← iterate_succ_apply]
      have hdR' : 0 ≤ kroneckerDefect R'.obj := by
        change 0 ≤ kroneckerDefect (arTransObj k R.obj)
        rw [(krDefect_arTransObj R.obj ((krFM_indec_iff R).mp hiR) hnPR).1]; exact hdR
      have hsub := ih hiR' hdR' hiP' hPP'
      obtain ⟨eR⟩ := nonempty_iso_arInvTransObj_arTransObj k R.obj ((krFM_indec_iff R).mp hiR) hnPR
      have := instIsHereditaryPathAlgebra k krQ
      have := instIsHereditaryPathAlgebraOp k krQ
      have hsub' : Subsingleton (R'.obj ⟶ arTransObj k P.obj) := hsub
      have hadj : Subsingleton (arInvTransObj k R'.obj ⟶ P.obj) :=
        ((hereditaryARAdjEquiv k R'.obj P.obj).symm.toEquiv).subsingleton_congr.mp hsub'
      exact (eR.homCongr (Iso.refl P.obj)).subsingleton_congr.mp hadj

/-- Over an arbitrary field `k`, there are no nonzero morphisms from a non-preprojective
indecomposable Kronecker module to a preprojective indecomposable Kronecker module. -/
theorem subsingleton_hom_of_not_preproj_preproj_kronecker {k : Type u} [Field k]
    {R P : (ModuleCat.finDimProp k (pathAlgebra k (Kronecker (Fin 2)))).FullSubcategory}
    (hiR : Indecomposable R)
    (hnR : ¬ isPreprojectiveIndec k (pathAlgebra k (Kronecker (Fin 2))) R)
    (hP : isPreprojectiveIndec k (pathAlgebra k (Kronecker (Fin 2))) P) :
    Subsingleton (R ⟶ P) := by
  rw [isPreprojectiveIndec_iff] at hP
  obtain ⟨t, ht⟩ := hP.2
  have hdR : 0 ≤ kroneckerDefect R.obj := by
    by_contra hlt; exact hnR ((isPreprojectiveIndec_kronecker_iff R).mpr ⟨hiR, by omega⟩)
  have hsub := subsingleton_hom_preproj_aux t hiR hdR hP.1 ht
  exact ⟨fun f g ↦ krFM_ext (hsub.elim f.hom g.hom)⟩

end KroneckerOrthogonality

end RepresentationTheory.Quiver
