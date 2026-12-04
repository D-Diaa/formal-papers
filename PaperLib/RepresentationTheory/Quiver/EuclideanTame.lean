module

public import PaperLib.CategoryTheory.Localization.ObjectProperty.WeakTorsionPair
public import PaperLib.RepresentationTheory.Quiver.HereditaryDuality
public import PaperLib.RepresentationTheory.Quiver.UniserialTube
public import PaperLib.RepresentationTheory.Tilting.TorsionPair.CrawleyBoevey
public import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.FullSubcategory
public import TauCeti.CategoryTheory.Skeletal
public import TauCeti.Combinatorics.Quiver.Embedding
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.PositiveSemidefinite
public import TauCeti.RepresentationTheory.Quiver.FiniteRepType.PosDef
public import TauCeti.RepresentationTheory.Quiver.Kronecker.FiniteRepType
public import TauCeti.RepresentationTheory.Quiver.Representation.Injective.Classification
public import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Classification
public import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Module

import TauCeti.RepresentationTheory.GrothendieckGroup.Quiver.ExtEuler
import TauCeti.RepresentationTheory.Quiver.AffineE6.Basic
import TauCeti.RepresentationTheory.Quiver.Representation.ExtendByZero
import TauCeti.RepresentationTheory.Quiver.Representation.Injective.EulerForm
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Euclidean Quivers, Preprojective/Regular/Preinjective Components, and Exact Regular Tubes

Foundational representation theory of Euclidean quivers and Auslander–Reiten component classes in
finite-dimensional module categories `(ModuleCat.finDimProp k Λ).FullSubcategory`:

1. **Euclidean quivers and vertex-deletion finiteness**: `IsEuclideanQuiver`, positive
   semidefiniteness of the Tits form (`titsForm_nonneg_of_isEuclideanQuiver`), strictly positive
   radical vectors (`exists_pos_radical_vector_of_isEuclideanQuiver`), vertex deletion
   `DeleteVertex` and `isFiniteRepType_deleteVertex`, and finiteness of indecomposables
   orthogonal to vertex projectives or injectives
   (`finite_skeleton_indec_subsingleton_hom_indecProjModule`,
   `finite_skeleton_indec_subsingleton_hom_indecInjModule`).
2. **Preprojective, regular, and preinjective components**: `isPreprojectiveIndec`,
   `isPreinjectiveIndec`, `isRegularIndec`, their additive closures `preprojClass`,
   `preinjClass`, `regularClass`, `nonPreprojClass`, Krull–Schmidt component decompositions, and
   `τ`-closure (`IsTauClosedClass`, `isRegularIndec_arTransObj`).
3. **Exact regular tubes**: `IsExactRegularTube`, characterizing full abelian subcategories
   equivalent to `TubeCat k r` ($r \ge 1$) inside `regularClass k (pathAlgebra k Q)` that are
   closed under kernels, cokernels, finite products, extensions, and `τ`, and right Hom-orthogonal
   to all regular indecomposables outside the tube.

## Main declarations

* `RepresentationTheory.Quiver.IsEuclideanQuiver`,
  `RepresentationTheory.Quiver.instIsEuclideanQuiverKronecker`,
  `RepresentationTheory.Quiver.titsForm_nonneg_of_isEuclideanQuiver`,
  `RepresentationTheory.Quiver.exists_pos_radical_vector_of_isEuclideanQuiver`,
  `RepresentationTheory.Quiver.DeleteVertex`,
  `RepresentationTheory.Quiver.posDef_titsForm_deleteVertex`,
  `RepresentationTheory.Quiver.isFiniteRepType_deleteVertex`,
  `RepresentationTheory.Quiver.finite_skeleton_indec_subsingleton_hom_indecProjModule`,
  `RepresentationTheory.Quiver.indecInjModule`,
  `RepresentationTheory.Quiver.finite_skeleton_indec_subsingleton_hom_indecInjModule`.
* `RepresentationTheory.Quiver.isPreprojectiveIndec`,
  `RepresentationTheory.Quiver.isPreinjectiveIndec`,
  `RepresentationTheory.Quiver.isRegularIndec`,
  `RepresentationTheory.Quiver.preprojClass`, `RepresentationTheory.Quiver.preinjClass`,
  `RepresentationTheory.Quiver.regularClass`, `RepresentationTheory.Quiver.nonPreprojClass`,
  `RepresentationTheory.Quiver.exists_biprod_iso_preprojClass_nonPreprojClass`,
  `RepresentationTheory.Quiver.exists_biprod_iso_preproj_regular_preinj`,
  `RepresentationTheory.Quiver.isRegularIndec_arTransObj`,
  `RepresentationTheory.Quiver.IsTauClosedClass`.
* `RepresentationTheory.Quiver.IsExactRegularTube`,
  `RepresentationTheory.Quiver.isExactRegularTube_iff`.

## Source correspondence

* C. M. Ringel, *Tame Algebras and Integral Quadratic Forms*, Lecture Notes in Math. **1099**,
  Springer (1984), §3.1 and §3.6.
* D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative Algebras*,
  Vol. 2: *Tubes and Concealed Algebras of Euclidean Type*, LMS Student Texts **71**,
  Cambridge Univ. Press (2007), Ch. XI–XIII.
-/

public section

namespace RepresentationTheory.Quiver

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti PaperLib
open CategoryTheory.ObjectProperty (toSkeleton_eq_toSkeleton_iff_nonempty_iso)
open PaperLib.CategoryTheory.ObjectProperty
  (addClosure le_addClosure biproduct_mem_addClosure addClosure_mono addClosure_iff)
open Function (iterate_succ_apply iterate_succ_apply' iterate_add_apply iterate_zero_apply)
open scoped BigOperators ZeroObject ModuleCat

universe u v w

/-! ### 1. Euclidean Quivers and Vertex-Deletion Representation-Finiteness -/

section EuclideanQuiver

/-- A finite quiver `Q` is **Euclidean** if it is acyclic and admits a vertex bijection to a
valid `t : TauCeti.AffineDynkinType` matching undirected arrow counts with `-t.cartanMatrix`. -/
class IsEuclideanQuiver (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] : Prop where
  /-- A Euclidean quiver has no nontrivial directed cycles. -/
  isAcyclic : TauCeti.Quiver.IsAcyclic Q
  /-- Existence of a valid affine Dynkin diagram matching undirected arrow multiplicities. -/
  exists_affineDynkin :
    ∃ t : AffineDynkinType, t.Valid ∧ ∃ e : Q ≃ Fin t.nodes, ∀ i j : Q, i ≠ j →
      (Fintype.card (i ⟶ j) : ℤ) + (Fintype.card (j ⟶ i) : ℤ) = -t.cartanMatrix (e i) (e j)

/-- Logical characterization of `IsEuclideanQuiver`. -/
@[simp, grind =] theorem isEuclideanQuiver_iff (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] :
    IsEuclideanQuiver Q ↔ TauCeti.Quiver.IsAcyclic Q ∧
      ∃ t : AffineDynkinType, t.Valid ∧ ∃ e : Q ≃ Fin t.nodes, ∀ i j : Q, i ≠ j →
        (Fintype.card (i ⟶ j) : ℤ) + (Fintype.card (j ⟶ i) : ℤ) = -t.cartanMatrix (e i) (e j) :=
  ⟨fun h ↦ ⟨h.isAcyclic, h.exists_affineDynkin⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every Euclidean path algebra `pathAlgebra k Q` is finite-dimensional over `k`. -/
instance instFiniteDimensionalPathAlgebraOfIsEuclideanQuiver (k : Type u) [DivisionRing k]
    (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q] : FiniteDimensional k (pathAlgebra k Q) :=
  finiteDimensional_pathAlgebra_of_isAcyclic k Q IsEuclideanQuiver.isAcyclic

/-- Every path space of a Euclidean quiver is finite. -/
instance instFinitePathOfIsEuclideanQuiver {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (a b : Q) :
    Finite (_root_.Quiver.Path a b) :=
  let := finite_paths_of_isAcyclic (IsEuclideanQuiver.isAcyclic (Q := Q))
  Finite.of_injective (fun q : _root_.Quiver.Path a b ↦ (⟨a, b, q⟩ : Σ x y : Q, _))
    fun _ _ h ↦ by simpa using h

/-- The Kronecker quiver `• ⇉ •` (`TauCeti.Quiver.Kronecker (Fin 2)`) is Euclidean (`Ã₁`). -/
instance instIsEuclideanQuiverKronecker :
    IsEuclideanQuiver (TauCeti.Quiver.Kronecker (Fin 2)) where
  isAcyclic := TauCeti.Quiver.Kronecker.isAcyclic
  exists_affineDynkin :=
    let e : TauCeti.Quiver.Kronecker (Fin 2) ≃ Fin (AffineDynkinType.A 1).nodes :=
      TauCeti.Quiver.Kronecker.vertexEquiv.trans
        (finCongr (show 2 = (AffineDynkinType.A 1).nodes from rfl))
    ⟨.A 1, AffineDynkinType.valid_A.mpr (le_refl 1), e, fun i j hij ↦ by
      have hst : Fintype.card (TauCeti.Quiver.Kronecker.src (A := Fin 2) ⟶ .tgt) = 2 :=
        (Fintype.card_congr (Equiv.refl (Fin 2))).trans (Fintype.card_fin 2)
      have hts : Fintype.card (TauCeti.Quiver.Kronecker.tgt (A := Fin 2) ⟶ .src) = 0 :=
        @Fintype.card_eq_zero _ _ ⟨fun x ↦ x.elim⟩
      have hcart : (AffineDynkinType.A 1).cartanMatrix (e i) (e j) = -2 :=
        (AffineDynkinType.cartanMatrix_A_one_apply (e i) (e j)).trans
          (ite_eq_right (fun h ↦ hij (e.injective h)))
      rw [hcart]; cases i <;> cases j
      · exact absurd rfl hij
      · rw [hst, hts]; norm_num
      · rw [hts, hst]; norm_num
      · exact absurd rfl hij⟩

private lemma isEmpty_hom_self_of_isAcyclic {Q : Type v} [_root_.Quiver.{w} Q]
    (hQ : TauCeti.Quiver.IsAcyclic Q) (i : Q) : IsEmpty (i ⟶ i) :=
  ⟨fun a ↦ _root_.Quiver.Path.cons_ne_nil _root_.Quiver.Path.nil a
    (hQ.eq_nil (_root_.Quiver.Path.nil.cons a))⟩

private lemma titsPolarForm_single_single_eq_cartan {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] (hQ : TauCeti.Quiver.IsAcyclic Q)
    {t : AffineDynkinType} {e : Q ≃ Fin t.nodes}
    (he : ∀ i j : Q, i ≠ j →
      (Fintype.card (i ⟶ j) : ℤ) + (Fintype.card (j ⟶ i) : ℤ) = -t.cartanMatrix (e i) (e j))
    (i j : Q) : titsPolarForm Q (Pi.single i 1) (Pi.single j 1) = t.cartanMatrix (e i) (e j) := by
  rw [titsPolarForm_single_single]; rcases eq_or_ne i j with rfl | hij
  · have := isEmpty_hom_self_of_isAcyclic hQ i
    rw [ite_eq_left rfl, Fintype.card_eq_zero, AffineDynkinType.cartanMatrix_apply_same t (e i)]
    norm_num
  · rw [ite_eq_right hij, he i j hij]; ring

private lemma two_mul_titsForm_cast_real_eq_dotProduct {Q : Type v} [_root_.Quiver.{w} Q]
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] (hQ : TauCeti.Quiver.IsAcyclic Q)
    {t : AffineDynkinType} {e : Q ≃ Fin t.nodes}
    (he : ∀ i j : Q, i ≠ j →
      (Fintype.card (i ⟶ j) : ℤ) + (Fintype.card (j ⟶ i) : ℤ) = -t.cartanMatrix (e i) (e j))
    (d : Q → ℤ) : (2 * (titsForm Q d : ℝ)) =
      dotProduct (fun a : Fin t.nodes ↦ (d (e.symm a) : ℝ))
        (Matrix.mulVec t.realCartanMatrix fun a : Fin t.nodes ↦ (d (e.symm a) : ℝ)) := by
  classical
  have hd : d = ∑ i : Q, d i • Pi.single i (1 : ℤ) := by ext j; simp [Pi.single_apply]
  have hpol : titsPolarForm Q d d = 2 * titsForm Q d := by
    rw [titsPolarForm_def, ← titsForm_def]; ring
  have hrow (i : Q) : titsPolarForm Q (Pi.single i 1) d =
      ∑ j : Q, t.cartanMatrix (e i) (e j) * d j := by
    rw [show titsPolarForm Q (Pi.single i 1) d =
      titsPolarForm Q (Pi.single i 1) (∑ j : Q, d j • Pi.single j (1 : ℤ)) by rw [← hd], map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, smul_eq_mul, titsPolarForm_single_single_eq_cartan hQ he i j, mul_comm]
  have hexp : titsPolarForm Q d d = ∑ i : Q, ∑ j : Q, d i * t.cartanMatrix (e i) (e j) * d j := by
    rw [show titsPolarForm Q d d = titsPolarForm Q (∑ i : Q, d i • Pi.single i (1 : ℤ)) d by
      rw [← hd], map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul₂, smul_eq_mul, hrow i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
  rw [← (by push_cast; rfl : ((2 * titsForm Q d : ℤ) : ℝ) = 2 * (titsForm Q d : ℝ)), ← hpol, hexp]
  simp only [Int.cast_sum, Int.cast_mul, dotProduct, Matrix.mulVec,
    AffineDynkinType.realCartanMatrix_apply]
  rw [← e.symm.sum_comp]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← e.symm.sum_comp, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Equiv.apply_symm_apply]; ring

/-- The Tits form of every Euclidean quiver is positive semidefinite (`0 ≤ titsForm Q d`). -/
theorem titsForm_nonneg_of_isEuclideanQuiver {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (d : Q → ℤ) : 0 ≤ titsForm Q d := by
  obtain ⟨t, ht, e, he⟩ := IsEuclideanQuiver.exists_affineDynkin (Q := Q)
  have hpsd := (AffineDynkinType.posSemidef_realCartanMatrix ht).dotProduct_mulVec_nonneg
    (fun a ↦ (d (e.symm a) : ℝ))
  rw [star_trivial, ← two_mul_titsForm_cast_real_eq_dotProduct
    (IsEuclideanQuiver.isAcyclic (Q := Q)) he d] at hpsd
  have h2 : (0 : ℤ) ≤ 2 * titsForm Q d := by exact_mod_cast hpsd
  omega

/-- Every Euclidean quiver possesses a strictly positive integer vector `δ` in the radical of its
polarized Tits form (`titsForm Q δ = 0` and `∀ d, titsPolarForm Q δ d = 0`). -/
theorem exists_pos_radical_vector_of_isEuclideanQuiver (Q : Type v) [_root_.Quiver.{w} Q]
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] :
    ∃ δ : Q → ℤ, (∀ i : Q, 0 < δ i) ∧ titsForm Q δ = 0 ∧
      ∀ d : Q → ℤ, titsPolarForm Q δ d = 0 := by
  classical
  obtain ⟨t, ht, e, he⟩ := IsEuclideanQuiver.exists_affineDynkin (Q := Q)
  let δ : Q → ℤ := fun i ↦ t.marks (e i)
  have hpol_single : ∀ j : Q, titsPolarForm Q δ (Pi.single j 1) = 0 := fun j ↦ by
    conv_lhs => rw [show δ = ∑ i : Q, δ i • Pi.single i (1 : ℤ) by ext u; simp [Pi.single_apply]]
    rw [map_sum, LinearMap.sum_apply, show (∑ i : Q, titsPolarForm Q (δ i • Pi.single i 1)
      (Pi.single j 1)) = ∑ i : Q, δ i * t.cartanMatrix (e i) (e j) from Finset.sum_congr rfl
      fun i _ ↦ by rw [LinearMap.map_smul₂, smul_eq_mul,
        titsPolarForm_single_single_eq_cartan (IsEuclideanQuiver.isAcyclic (Q := Q)) he i j]]
    have hmul := congrFun (AffineDynkinType.cartanMatrix_mulVec_marks_eq_zero ht) (e j)
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hmul; rw [← e.symm.sum_comp]
    simpa [δ, (AffineDynkinType.isSymm_cartanMatrix t).apply, mul_comm] using hmul
  have hpol : ∀ d : Q → ℤ, titsPolarForm Q δ d = 0 := fun d ↦ by
    conv_lhs => rw [show d = ∑ j : Q, d j • Pi.single j (1 : ℤ) by ext u; simp [Pi.single_apply]]
    rw [map_sum]; exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, hpol_single j, smul_zero]
  have htits : titsForm Q δ = 0 := by
    have h0 := hpol δ; rw [titsPolarForm_def, ← titsForm_def] at h0; omega
  exact ⟨δ, fun i ↦ AffineDynkinType.marks_pos (e i), htits, hpol⟩

/-- The induced subquiver `DeleteVertex Q v` obtained by deleting a vertex `v` from `Q`. -/
@[expose] def DeleteVertex (Q : Type v) (v : Q) : Type v := {u : Q // u ≠ v}

instance instQuiverDeleteVertex {Q : Type v} [_root_.Quiver.{w} Q] (v : Q) :
    _root_.Quiver.{w} (DeleteVertex Q v) where Hom a b := a.1 ⟶ b.1

instance instFintypeDeleteVertex {Q : Type v} [Fintype Q] [DecidableEq Q] (v : Q) :
    Fintype (DeleteVertex Q v) := Subtype.fintype (fun u : Q ↦ u ≠ v)

instance instFiniteDeleteVertex {Q : Type v} [Finite Q] (v : Q) :
    Finite (DeleteVertex Q v) := Subtype.finite

instance instFintypeHomDeleteVertex {Q : Type v} [_root_.Quiver.{w} Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (v : Q) (a b : DeleteVertex Q v) :
    Fintype (a ⟶ b) := inferInstanceAs (Fintype (a.1 ⟶ b.1))

/-- Canonical quiver embedding `DeleteVertex Q v ↪ Q`. -/
@[expose] def deleteVertexEmbedding (Q : Type v) [_root_.Quiver.{w} Q] (v : Q) :
    QuiverEmbedding (DeleteVertex Q v) Q := ⟨⟨Subtype.val, id⟩, Subtype.val_injective, id⟩

private lemma sum_deleteVertex_eq {Q : Type v} [Fintype Q] [DecidableEq Q] (v : Q) (f : Q → ℤ)
    (hfv : f v = 0) : (∑ u : DeleteVertex Q v, f u.1) = ∑ a : Q, f a := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a : Q ↦ a ≠ v) f]
  have h2 : (∑ u : {a : Q // ¬ a ≠ v}, f u.1) = 0 := Finset.sum_eq_zero fun u _ ↦ by
    rw [Classical.not_not.mp u.2, hfv]
  change (∑ u : DeleteVertex Q v, f u.1) = (∑ u : DeleteVertex Q v, f u.1) + _; rw [h2, add_zero]

/-- Deleting any vertex `v` from a Euclidean quiver yields a quiver with positive definite Tits
form. -/
theorem posDef_titsForm_deleteVertex {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] [IsEuclideanQuiver Q] (v : Q) :
    (titsForm (DeleteVertex Q v)).PosDef := by
  obtain ⟨t, ht, e, he⟩ := IsEuclideanQuiver.exists_affineDynkin (Q := Q); intro d' hd'
  let d : Q → ℤ := fun u ↦ if hu : u ≠ v then d' ⟨u, hu⟩ else 0
  have hd_eq : titsForm (DeleteVertex Q v) d' = titsForm Q d := by
    rw [titsForm_def, titsForm_def, eulerForm_eq_sum_card, eulerForm_eq_sum_card]; congr 1
    · refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans
        (sum_deleteVertex_eq v (fun a ↦ d a * d a) (by simp [d]))
      dsimp only [d]; rw [dite_eq_left u.2]; rfl
    · refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (sum_deleteVertex_eq v
        (fun a ↦ ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * (d a * d b)) (by simp [d]))
      refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans (sum_deleteVertex_eq v
        (fun b ↦ (Fintype.card (a.1 ⟶ b) : ℤ) * (d a.1 * d b)) (by simp [d]))
      have hcard : Fintype.card (a ⟶ b) = Fintype.card (a.1 ⟶ b.1) := rfl
      dsimp only [d]; rw [dite_eq_left a.2, dite_eq_left b.2, hcard]; rfl
  rw [hd_eq]; have hnonneg := titsForm_nonneg_of_isEuclideanQuiver d
  by_contra hnotpos; have hzero : titsForm Q d = 0 := by omega
  let x : Fin t.nodes → ℝ := fun a ↦ (d (e.symm a) : ℝ)
  have hdot0 : dotProduct x (Matrix.mulVec t.realCartanMatrix x) = 0 := by
    change dotProduct (fun a ↦ (d (e.symm a) : ℝ))
      (Matrix.mulVec t.realCartanMatrix fun a ↦ (d (e.symm a) : ℝ)) = 0
    rw [← two_mul_titsForm_cast_real_eq_dotProduct (IsEuclideanQuiver.isAcyclic (Q := Q)) he d,
      hzero]; norm_num
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    ((AffineDynkinType.dotProduct_realCartanMatrix_mulVec_eq_zero_iff_mem_span_marks ht x).mp hdot0)
  have hcv : c * (t.marks (e v) : ℝ) = 0 := by simpa [x, d] using congrFun hc (e v)
  have hmpos : (0 : ℝ) < (t.marks (e v) : ℝ) := by exact_mod_cast AffineDynkinType.marks_pos (e v)
  have hc0 : c = 0 := (mul_eq_zero.mp hcv).resolve_right (ne_of_gt hmpos)
  apply hd'; funext u; rcases u with ⟨u, hu'⟩
  have hu := congrFun hc (e u)
  simp only [hc0, zero_smul, Pi.zero_apply, x, Equiv.symm_apply_apply] at hu
  have hdu : d u = 0 := by exact_mod_cast hu.symm
  exact (by simpa [d, hu'] using hdu : d' ⟨u, hu'⟩ = 0)

/-- Deleting any vertex `v` from a Euclidean quiver yields a quiver of finite representation type
over every field `k`. -/
theorem isFiniteRepType_deleteVertex.{x} (k : Type u) [Field k] {Q : Type v} [_root_.Quiver.{w} Q]
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (v : Q) :
    IsFiniteRepType.{u, v, w, max v w x} k (DeleteVertex Q v) := by
  classical exact isFiniteRepType_of_titsForm_posDef (posDef_titsForm_deleteVertex v)

private noncomputable def restrictDeleteVertexRep {k : Type u} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] (i : Q) (N : QuiverRep.{u, v, w, max u v w} k Q) :
    QuiverRep.{u, v, w, max u v w} k (DeleteVertex Q i) :=
  Paths.lift ((deleteVertexEmbedding Q i).toPrefunctor ⋙q Paths.of Q) ⋙ N

private noncomputable def extendByZeroRestrictIso {k : Type u} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] (i : Q) (N : QuiverRep.{u, v, w, max u v w} k Q)
    (hNi : IsZero (N.obj ((Paths.of Q).obj i))) :
    (deleteVertexEmbedding Q i).extendByZeroRep (restrictDeleteVertexRep i N) ≅ N := by
  classical
  let φ := deleteVertexEmbedding Q i; let N' := restrictDeleteVertexRep i N
  let appMap : ∀ a : Q, ((φ.extendByZeroRep N').obj ((Paths.of Q).obj a)) ⟶
      N.obj ((Paths.of Q).obj a) := fun a ↦
    if ha : a ≠ i then (φ.extendByZeroRepVertexSpaceEquiv N' ⟨a, ha⟩).toModuleIso.hom else 0
  have happ_iso : ∀ a : Q, IsIso (appMap a) := fun a ↦ by
    by_cases ha : a ≠ i
    · rw [show appMap a = _ from dite_eq_left ha]
      exact (φ.extendByZeroRepVertexSpaceEquiv N' ⟨a, ha⟩).toModuleIso.isIso_hom
    · have hai : a = i := Classical.not_not.mp ha; rw [show appMap a = 0 from dite_eq_right ha]
      have hsrc : IsZero ((φ.extendByZeroRep N').obj ((Paths.of Q).obj a)) :=
        φ.isZero_extendByZeroRep_obj_of_not_mem_range N' a
          (by rintro ⟨⟨_, hu⟩, heq⟩; exact hu (heq.trans hai))
      have htgt : IsZero (N.obj ((Paths.of Q).obj a)) := hai ▸ hNi
      rw [hsrc.eq_of_src (0 : _ ⟶ _) (hsrc.iso htgt).hom]; exact (hsrc.iso htgt).isIso_hom
  let natHom : φ.extendByZeroRep N' ⟶ N := Paths.liftNatTrans appMap fun {a b} α ↦ by
    by_cases ha : a ≠ i
    · by_cases hb : b ≠ i
      · rw [show appMap a = _ from dite_eq_left ha, show appMap b = _ from dite_eq_left hb]
        refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
        let u : DeleteVertex Q i := ⟨a, ha⟩; let u' : DeleteVertex Q i := ⟨b, hb⟩
        let α' : u ⟶ u' := α
        have hlhs : ((φ.extendByZeroRep N').map α.toPath ≫
            (φ.extendByZeroRepVertexSpaceEquiv N' u').toModuleIso.hom) x =
            φ.extendByZeroRepFiberEquiv N' b
              (QuiverRep.mapₗ k Q (φ.extendByZeroRep N') α.toPath x) ⟨u', rfl⟩ :=
          φ.extendByZeroRepVertexSpaceEquiv_apply N' u' _
        have h1 := congrFun (φ.extendByZeroRepFiberEquiv_map_apply N' α x) ⟨u', rfl⟩
        have h2 := φ.extendByZeroMap_map_apply N' α' (φ.extendByZeroRepFiberEquiv N' a x)
        have h3 : QuiverRep.mapₗ k (DeleteVertex Q i) N' α'.toPath
            (φ.extendByZeroRepFiberEquiv N' a x ⟨u, rfl⟩) =
            ((φ.extendByZeroRepVertexSpaceEquiv N' u).toModuleIso.hom ≫ N.map α.toPath) x := by
          have hx' : φ.extendByZeroRepVertexSpaceEquiv N' u x =
              φ.extendByZeroRepFiberEquiv N' a x ⟨u, rfl⟩ :=
            φ.extendByZeroRepVertexSpaceEquiv_apply N' u x
          rw [← hx', QuiverRep.mapₗ_apply]
          change N.map ((Paths.lift (φ.toPrefunctor ⋙q Paths.of Q)).map α'.toPath)
            (φ.extendByZeroRepVertexSpaceEquiv N' u x) = _
          rw [Paths.lift_toPath]; rfl
        exact ((hlhs.trans h1).trans h2).trans h3
      · exact ((Classical.not_not.mp hb) ▸ hNi).eq_of_tgt _ _
    · have hai : a = i := Classical.not_not.mp ha
      exact (φ.isZero_extendByZeroRep_obj_of_not_mem_range N' a
        (by rintro ⟨⟨_, hu⟩, heq⟩; exact hu (heq.trans hai))).eq_of_src _ _
  let : ∀ a : Paths Q, IsIso (natHom.app a) := fun a ↦ happ_iso a
  let : IsIso natHom := NatIso.isIso_of_isIso_app natHom
  exact asIso natHom

/-- Over any Euclidean quiver `Q`, for each `i : Q` there are only finitely many isomorphism
classes of finite-dimensional indecomposable representations `N` with `IsZero (N.obj i)`. -/
theorem finite_skeleton_indec_quiverRep_isZero_obj (k : Type u) [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (i : Q) :
    Finite (Skeleton (ObjectProperty.FullSubcategory
      (fun N : QuiverRep.{u, v, w, max u v w} k Q ↦
        IsFinDim k Q N ∧ Indecomposable N ∧ IsZero (N.obj ((Paths.of Q).obj i))))) := by
  classical
  let φ := deleteVertexEmbedding Q i
  have hfin := isFiniteRepType_deleteVertex.{u, v, w, max u v w} k i
  let P_sub : ObjectProperty (QuiverRep.{u, v, w, max u v w} k (DeleteVertex Q i)) :=
    fun M ↦ IsFinDim k (DeleteVertex Q i) M ∧ Indecomposable M
  let P_amb : ObjectProperty (QuiverRep.{u, v, w, max u v w} k Q) :=
    fun N ↦ IsFinDim k Q N ∧ Indecomposable N ∧ IsZero (N.obj ((Paths.of Q).obj i))
  let : Finite (Skeleton (ObjectProperty.FullSubcategory P_sub)) :=
    (isFiniteRepType_iff (k := k) (Q := DeleteVertex Q i)).mp hfin
  let isoN : ∀ (Z : QuiverRep.{u, v, w, max u v w} k Q), IsZero (Z.obj ((Paths.of Q).obj i)) →
      ((φ.extendByZeroFunctor k).obj (restrictDeleteVertexRep i Z) ≅ Z) := fun Z hZ ↦
    eqToIso (φ.extendByZeroFunctor_obj (M := restrictDeleteVertexRep i Z)) ≪≫
      extendByZeroRestrictIso i Z hZ
  let toSub : Skeleton (ObjectProperty.FullSubcategory P_amb) →
      Skeleton (ObjectProperty.FullSubcategory P_sub) := fun X ↦
    let N := ((fromSkeleton _).obj X).obj; let hN := ((fromSkeleton _).obj X).property
    let N' := restrictDeleteVertexRep i N
    have hind : Indecomposable N' := by
      have hiE := hN.2.1.of_iso (isoN N hN.2.2).symm
      rw [TauCeti.indecomposable_iff_idempotent_eq_zero_or_id] at hiE ⊢
      refine ⟨fun h0 ↦ hiE.1 ((φ.extendByZeroFunctor k).map_isZero h0), fun e he ↦ ?_⟩
      rcases hiE.2 ((φ.extendByZeroFunctor k).map e) (by rw [← Functor.map_comp, he]) with hz | hid
      · left; exact (φ.fullyFaithfulExtendByZeroFunctor k).map_injective
          (hz.trans ((φ.extendByZeroFunctor k).map_zero N' N').symm)
      · right; exact (φ.fullyFaithfulExtendByZeroFunctor k).map_injective
          (hid.trans ((φ.extendByZeroFunctor k).map_id N').symm)
    toSkeleton ⟨N', isFinDim_iff.mpr fun u ↦ isFinDim_iff.mp hN.1 u.1, hind⟩
  refine Finite.of_injective toSub fun X Y hXY ↦ ?_
  obtain ⟨e_sub⟩ := (toSkeleton_eq_toSkeleton_iff_nonempty_iso P_sub _ _).mp hXY
  let NX := ((fromSkeleton _).obj X).obj; let hNX := ((fromSkeleton _).obj X).property
  let NY := ((fromSkeleton _).obj Y).obj; let hNY := ((fromSkeleton _).obj Y).property
  have hcls := (toSkeleton_eq_toSkeleton_iff_nonempty_iso P_amb hNX hNY).mpr
    ⟨(isoN NX hNX.2.2).symm ≪≫ (φ.extendByZeroFunctor k).mapIso e_sub ≪≫ isoN NY hNY.2.2⟩
  rwa [toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj] at hcls

/-- Over any Euclidean quiver `Q`, for each vertex `i : Q` there are only finitely many
isomorphism classes of finite-dimensional indecomposable `pathAlgebra k Q`-modules `N` satisfying
`Subsingleton (indecProjModule k Q i ⟶ N)` (`Hom(Pᵢ, N) = 0`). -/
theorem finite_skeleton_indec_subsingleton_hom_indecProjModule (k : Type u) [Field k]
    {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q] (i : Q) :
    Finite (Skeleton (ObjectProperty.FullSubcategory
      (fun N : ModuleCat.{max u v w} (pathAlgebra k Q) ↦
        FiniteDimensional k N ∧ Indecomposable N ∧
          Subsingleton (indecProjModule k Q i ⟶ N)))) := by
  let E := quiverRepEquivalence.{u, v, w, max u v w} k Q
  let G := quiverRepFunctor.{u, v, w, max u v w} k Q
  let P_mod : ObjectProperty (ModuleCat.{max u v w} (pathAlgebra k Q)) :=
    fun N ↦ FiniteDimensional k N ∧ Indecomposable N ∧ Subsingleton (indecProjModule k Q i ⟶ N)
  let P_rep : ObjectProperty (QuiverRep.{u, v, w, max u v w} k Q) :=
    fun R ↦ IsFinDim k Q R ∧ Indecomposable R ∧ IsZero (R.obj ((Paths.of Q).obj i))
  let := finite_skeleton_indec_quiverRep_isZero_obj k (Q := Q) i
  let φ : Skeleton (ObjectProperty.FullSubcategory P_mod) →
      Skeleton (ObjectProperty.FullSubcategory P_rep) := fun X ↦
    let N := ((fromSkeleton _).obj X).obj; let hN := ((fromSkeleton _).obj X).property
    let := hN.1
    let := (indecProjModuleHomEquiv k Q i N).toEquiv.subsingleton_congr.mp hN.2.2
    toSkeleton ⟨G.obj N, isFinDim_quiverRepFunctor_obj k Q N inferInstance,
      G.indecomposable_obj_of_map_bijective hN.2.1
        ((Functor.FullyFaithful.ofFullyFaithful G).map_bijective _ _),
      ModuleCat.isZero_of_subsingleton _⟩
  refine Finite.of_injective φ fun X Y hXY ↦ ?_
  obtain ⟨e_rep⟩ := (toSkeleton_eq_toSkeleton_iff_nonempty_iso P_rep _ _).mp hXY
  let NX := ((fromSkeleton _).obj X).obj; let hNX := ((fromSkeleton _).obj X).property
  let NY := ((fromSkeleton _).obj Y).obj; let hNY := ((fromSkeleton _).obj Y).property
  have cIso : ∀ M : ModuleCat.{max u v w} (pathAlgebra k Q), E.functor.obj (G.obj M) ≅ M :=
    fun M ↦ eqToIso (congrArg (fun F ↦ E.functor.obj (F.obj M))
      (quiverRepEquivalence_inverse.{u, v, w, max u v w} k Q).symm) ≪≫ E.counitIso.app M
  have hcls := (toSkeleton_eq_toSkeleton_iff_nonempty_iso P_mod hNX hNY).mpr
    ⟨(cIso NX).symm ≪≫ E.functor.mapIso e_rep ≪≫ cIso NY⟩
  rwa [toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj] at hcls

/-- The vertex injective `Iᵢ` as a left module over `pathAlgebra k Q`. -/
noncomputable def indecInjModule (k : Type u) [Field k] (Q : Type v) [_root_.Quiver.{w} Q]
    [Finite Q] (i : Q) : ModuleCat.{max u v w} (pathAlgebra k Q) :=
  (quiverRepEquivalence.{u, v, w, max u v w} k Q).functor.obj (indecInjRep k Q i)

/-- The representation associated to `indecInjModule k Q i` is isomorphic to
`indecInjRep k Q i`. -/
noncomputable def indecInjModuleIso (k : Type u) [Field k] (Q : Type v) [_root_.Quiver.{w} Q]
    [Finite Q] (i : Q) :
    (quiverRepFunctor.{u, v, w, max u v w} k Q).obj (indecInjModule k Q i) ≅ indecInjRep k Q i :=
  eqToIso (congrArg (fun F ↦ F.obj (indecInjModule k Q i))
    (quiverRepEquivalence_inverse.{u, v, w, max u v w} k Q).symm) ≪≫
    ((quiverRepEquivalence.{u, v, w, max u v w} k Q).unitIso.app (indecInjRep k Q i)).symm

instance instInjectiveIndecInjModule (k : Type u) [Field k] (Q : Type v) [_root_.Quiver.{w} Q]
    [Finite Q] (i : Q) : Injective (indecInjModule k Q i) :=
  ((quiverRepEquivalence.{u, v, w, max u v w} k Q).map_injective_iff
    (indecInjRep k Q i)).mpr inferInstance

/-- Universal property `(N ⟶ indecInjModule k Q i) ≃ₗ[k] Dual k (N_i)` in `ModuleCat (kQ)`. -/
noncomputable def indecInjModuleHomEquiv (k : Type u) [Field k] (Q : Type v)
    [_root_.Quiver.{w} Q] [Finite Q] (i : Q) (N : ModuleCat.{max u v w} (pathAlgebra k Q)) :
    (N ⟶ indecInjModule k Q i) ≃ₗ[k]
      Module.Dual k (((quiverRepFunctor.{u, v, w, max u v w} k Q).obj N).obj
        ((Paths.of Q).obj i)) :=
  (((quiverRepFunctor.{u, v, w, max u v w} k Q).homLinearEquiv k N (indecInjModule k Q i)).trans
    (Linear.homCongr k (Iso.refl _) (indecInjModuleIso k Q i))).trans (indecInjRepHomEquiv i _)

/-- Over any Euclidean quiver `Q`, for each vertex `i : Q` there are only finitely many
isomorphism classes of finite-dimensional indecomposable `pathAlgebra k Q`-modules `N` satisfying
`Subsingleton (N ⟶ indecInjModule k Q i)` (`Hom(N, Iᵢ) = 0`). -/
theorem finite_skeleton_indec_subsingleton_hom_indecInjModule (k : Type u) [Field k]
    {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q] (i : Q) :
    Finite (Skeleton (ObjectProperty.FullSubcategory
      (fun N : ModuleCat.{max u v w} (pathAlgebra k Q) ↦
        FiniteDimensional k N ∧ Indecomposable N ∧
          Subsingleton (N ⟶ indecInjModule k Q i)))) := by
  have hEq : (fun N : ModuleCat.{max u v w} (pathAlgebra k Q) ↦
      FiniteDimensional k N ∧ Indecomposable N ∧ Subsingleton (N ⟶ indecInjModule k Q i)) =
      (fun N : ModuleCat.{max u v w} (pathAlgebra k Q) ↦
        FiniteDimensional k N ∧ Indecomposable N ∧ Subsingleton (indecProjModule k Q i ⟶ N)) := by
    ext N; refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [(indecInjModuleHomEquiv k Q i N).toEquiv.subsingleton_congr,
      (indecProjModuleHomEquiv k Q i N).toEquiv.subsingleton_congr]
    let V := ((quiverRepFunctor.{u, v, w, max u v w} k Q).obj N).obj ((Paths.of Q).obj i)
    refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h ↦ ⟨fun φ ψ ↦ LinearMap.ext fun x ↦ ?_⟩⟩
    · by_contra hne; let b := Module.Basis.ofVectorSpace k V
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp (fun h0 ↦ sub_ne_zero.mpr hne
        (b.repr.injective (h0.trans (map_zero _).symm)))
      exact hj (congrArg (fun f : Module.Dual k V ↦ f (x - y)) (h.elim (b.coord j) 0))
    · rw [h.elim x 0, map_zero, map_zero]
  rw [hEq]; exact finite_skeleton_indec_subsingleton_hom_indecProjModule k i

end EuclideanQuiver

/-! ### 2. Preprojective, Regular, and Preinjective Component Classes -/

section ComponentClasses

local instance instFinDimFullSubObjEuclideanTame {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) : FiniteDimensional k M.obj :=
  (ModuleCat.finDimProp_iff k Λ _).mp M.2

local instance instClosedUnderFiniteProductsFinDimEuclideanTame (k Λ : Type u) [Field k] [Ring Λ]
    [Algebra k Λ] : (ModuleCat.finDimProp k Λ).IsClosedUnderFiniteProducts := .mk'

local instance instIsKrullSchmidtFinDimPropEuclideanTame {k Λ : Type u} [Field k] [Ring Λ]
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

private abbrev mkFinMod {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] (M : ModuleCat.{u} Λ)
    [FiniteDimensional k M] : (ModuleCat.finDimProp k Λ).FullSubcategory :=
  ⟨M, (ModuleCat.finDimProp_iff k Λ M).mpr ‹_›⟩

private abbrev isoFinMod {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {M N : (ModuleCat.finDimProp k Λ).FullSubcategory} (e : M.obj ≅ N.obj) : M ≅ N :=
  (ModuleCat.finDimProp k Λ).isoMk e

private abbrev objIsoFinMod {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {M N : (ModuleCat.finDimProp k Λ).FullSubcategory} (e : M ≅ N) : M.obj ≅ N.obj :=
  (ModuleCat.finDimProp k Λ).ι.mapIso e

private abbrev fmHom {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {M N : (ModuleCat.finDimProp k Λ).FullSubcategory} (f : M.obj ⟶ N.obj) : M ⟶ N :=
  (ModuleCat.finDimProp k Λ).homMk f

private lemma fm_ext {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {M N : (ModuleCat.finDimProp k Λ).FullSubcategory} {f g : M ⟶ N} (h : f.hom = g.hom) :
    f = g :=
  (ModuleCat.finDimProp k Λ).hom_ext h

private lemma finMod_isZero_iff {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) : IsZero M ↔ IsZero M.obj :=
  (IsZero.iff_id_eq_zero M).trans
    ⟨fun h ↦ (IsZero.iff_id_eq_zero M.obj).mpr (congrArg (·.hom) h),
     fun h ↦ fm_ext ((IsZero.iff_id_eq_zero M.obj).mp h)⟩

private lemma finMod_indec_iff {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) : Indecomposable M ↔ Indecomposable M.obj := by
  simp only [indecomposable_iff_idempotent_eq_zero_or_id, finMod_isZero_iff]
  exact and_congr_right fun _ ↦ ⟨fun h e he ↦ (h (fmHom e) (fm_ext he)).imp
    (congrArg InducedCategory.Hom.hom) (congrArg InducedCategory.Hom.hom),
    fun h e he ↦ (h e.hom (congrArg (·.hom) he)).imp fm_ext fm_ext⟩

private noncomputable def finModTau {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] (M : (ModuleCat.finDimProp k Λ).FullSubcategory) :
    (ModuleCat.finDimProp k Λ).FullSubcategory :=
  ⟨arTransObj k M.obj, (ModuleCat.finDimProp_iff k Λ _).mpr inferInstance⟩

private noncomputable def finModTauInv {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] (M : (ModuleCat.finDimProp k Λ).FullSubcategory) :
    (ModuleCat.finDimProp k Λ).FullSubcategory :=
  ⟨arInvTransObj k M.obj, (ModuleCat.finDimProp_iff k Λ _).mpr inferInstance⟩

private lemma finModTau_iter_obj {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] (t : ℕ) (M : (ModuleCat.finDimProp k Λ).FullSubcategory) :
    ((finModTau (k := k) (Λ := Λ))^[t] M).obj = (arTransObj k)^[t] M.obj := by
  induction t generalizing M <;> simp [finModTau, iterate_succ_apply, *]

private lemma finModTauInv_iter_obj {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] (t : ℕ) (M : (ModuleCat.finDimProp k Λ).FullSubcategory) :
    ((finModTauInv (k := k) (Λ := Λ))^[t] M).obj = (arInvTransObj k)^[t] M.obj := by
  induction t generalizing M <;> simp [finModTauInv, iterate_succ_apply, *]

private lemma arT_finMod {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]
    {M N : (ModuleCat.finDimProp k Λ).FullSubcategory} (e : M ≅ N) :
    Nonempty (finModTau M ≅ finModTau N) :=
  (nonempty_iso_arTransObj_of_iso k (objIsoFinMod e)).map isoFinMod

private lemma arIT_finMod {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]
    {M N : (ModuleCat.finDimProp k Λ).FullSubcategory} (e : M ≅ N) :
    Nonempty (finModTauInv M ≅ finModTauInv N) :=
  (nonempty_iso_arInvTransObj_of_iso k (objIsoFinMod e)).map isoFinMod

private lemma iter_iso_fn {C : Type*} [Category* C] {F : C → C}
    (hF : ∀ {X Y : C}, (X ≅ Y) → Nonempty (F X ≅ F Y)) (t : ℕ) {X Y : C} (e : X ≅ Y) :
    Nonempty (F^[t] X ≅ F^[t] Y) := by
  induction t generalizing X Y with
  | zero => exact ⟨e⟩ | succ _ ih => obtain ⟨e'⟩ := hF e; simpa [iterate_succ_apply] using ih e'

private lemma iter_zero_fn {C : Type*} [Category* C] {F : C → C}
    (h0 : ∀ {Z : C}, IsZero Z → IsZero (F Z)) (s : ℕ) {Z : C} (hZ : IsZero Z) :
    IsZero (F^[s] Z) := by
  induction s generalizing Z with
  | zero => exact hZ | succ _ ih => rw [iterate_succ_apply]; exact ih (h0 hZ)

private lemma iter_indec_iso_fn {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {F G : (ModuleCat.finDimProp k Λ).FullSubcategory → (ModuleCat.finDimProp k Λ).FullSubcategory}
    {Q₀ : ModuleCat.{u} Λ → Prop}
    (hs : ∀ {M : (ModuleCat.finDimProp k Λ).FullSubcategory}, Indecomposable M → ¬ Q₀ M.obj →
      Indecomposable (F M) ∧ Nonempty (M ≅ G (F M)))
    (hG : ∀ {M N : (ModuleCat.finDimProp k Λ).FullSubcategory}, (M ≅ N) → Nonempty (G M ≅ G N))
    (s : ℕ) {X : (ModuleCat.finDimProp k Λ).FullSubcategory} (hiX : Indecomposable X)
    (hnQ : ∀ r < s, ¬ Q₀ (F^[r] X).obj) :
    Indecomposable (F^[s] X) ∧ Nonempty (X ≅ G^[s] (F^[s] X)) := by
  induction s with
  | zero => exact ⟨hiX, ⟨Iso.refl X⟩⟩
  | succ s ih =>
    obtain ⟨his, ⟨es⟩⟩ := ih fun r hr ↦ hnQ r (Nat.lt_succ_of_lt hr)
    obtain ⟨_, ⟨erec⟩⟩ := hs his (hnQ s (Nat.lt_succ_self s))
    exact ⟨by rwa [iterate_succ_apply'], ⟨es ≪≫ (iterate_succ_apply G s (F^[s + 1] X) ▸
      iterate_succ_apply' F s X ▸ (iter_iso_fn hG s erec).some)⟩⟩

private lemma tau_step_finMod {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] {M : (ModuleCat.finDimProp k Λ).FullSubcategory}
    (hiM : Indecomposable M) (hnP : ¬ Projective M.obj) :
    Indecomposable (finModTau M) ∧ Nonempty (M ≅ finModTauInv (finModTau M)) :=
  ⟨(finMod_indec_iff _).mpr
    ((indecomposable_arTransObj_iff k M.obj ((finMod_indec_iff M).mp hiM)).mpr hnP),
   (nonempty_iso_arInvTransObj_arTransObj k M.obj ((finMod_indec_iff M).mp hiM) hnP).map
    (isoFinMod ·.symm)⟩

private lemma tauInv_step_finMod {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] {M : (ModuleCat.finDimProp k Λ).FullSubcategory}
    (hiM : Indecomposable M) (hnI : ¬ Injective M.obj) :
    Indecomposable (finModTauInv M) ∧ Nonempty (M ≅ finModTau (finModTauInv M)) :=
  ⟨(finMod_indec_iff _).mpr
    ((indecomposable_arInvTransObj_iff k M.obj ((finMod_indec_iff M).mp hiM)).mpr hnI),
   (nonempty_iso_arTransObj_arInvTransObj k M.obj ((finMod_indec_iff M).mp hiM) hnI).map
    (isoFinMod ·.symm)⟩

section ComponentDefs

variable (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

/-- Preprojective indecomposable modules in `(ModuleCat.finDimProp k Λ).FullSubcategory`. -/
def isPreprojectiveIndec : ObjectProperty ((ModuleCat.finDimProp k Λ).FullSubcategory) :=
  fun M ↦ Indecomposable M ∧ ∃ t : ℕ, Projective ((arTransObj k)^[t] M.obj)

/-- Characterization of `isPreprojectiveIndec`. -/
@[simp, grind =] theorem isPreprojectiveIndec_iff
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) :
    isPreprojectiveIndec k Λ M ↔
      Indecomposable M ∧ ∃ t : ℕ, Projective ((arTransObj k)^[t] M.obj) := Iff.rfl

/-- Preinjective indecomposable modules in `(ModuleCat.finDimProp k Λ).FullSubcategory`. -/
def isPreinjectiveIndec : ObjectProperty ((ModuleCat.finDimProp k Λ).FullSubcategory) :=
  fun M ↦ Indecomposable M ∧ ∃ t : ℕ, Injective ((arInvTransObj k)^[t] M.obj)

/-- Characterization of `isPreinjectiveIndec`. -/
@[simp, grind =] theorem isPreinjectiveIndec_iff
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) :
    isPreinjectiveIndec k Λ M ↔
      Indecomposable M ∧ ∃ t : ℕ, Injective ((arInvTransObj k)^[t] M.obj) := Iff.rfl

/-- Regular indecomposable modules in `(ModuleCat.finDimProp k Λ).FullSubcategory`. -/
def isRegularIndec : ObjectProperty ((ModuleCat.finDimProp k Λ).FullSubcategory) :=
  fun M ↦ Indecomposable M ∧ ¬ isPreprojectiveIndec k Λ M ∧ ¬ isPreinjectiveIndec k Λ M

/-- Characterization of `isRegularIndec`. -/
@[simp, grind =] theorem isRegularIndec_iff
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) :
    isRegularIndec k Λ M ↔
      Indecomposable M ∧ ¬ isPreprojectiveIndec k Λ M ∧ ¬ isPreinjectiveIndec k Λ M := Iff.rfl

/-- Preprojective additive subcategory $\mathcal{P}$. -/
abbrev preprojClass : ObjectProperty ((ModuleCat.finDimProp k Λ).FullSubcategory) :=
  addClosure (isPreprojectiveIndec k Λ)

/-- Preinjective additive subcategory $\mathcal{Q}$. -/
abbrev preinjClass : ObjectProperty ((ModuleCat.finDimProp k Λ).FullSubcategory) :=
  addClosure (isPreinjectiveIndec k Λ)

/-- Regular additive subcategory $\mathcal{R}$. -/
abbrev regularClass : ObjectProperty ((ModuleCat.finDimProp k Λ).FullSubcategory) :=
  addClosure (isRegularIndec k Λ)

/-- Additive closure of all non-preprojective indecomposables. -/
abbrev nonPreprojClass : ObjectProperty ((ModuleCat.finDimProp k Λ).FullSubcategory) :=
  addClosure (fun M ↦ Indecomposable M ∧ ¬ isPreprojectiveIndec k Λ M)

end ComponentDefs

section ComponentClosure

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

/-- Isomorphism invariance of `isPreprojectiveIndec`. -/
instance instIsClosedUnderIsomorphismsIsPreprojectiveIndec :
    (isPreprojectiveIndec k Λ).IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨hi, t, hp⟩ ↦ ⟨hi.of_iso e, t, Projective.of_iso (by
    simpa only [finModTau_iter_obj] using objIsoFinMod (iter_iso_fn arT_finMod t e).some) hp⟩⟩

/-- Isomorphism invariance of `isPreinjectiveIndec`. -/
instance instIsClosedUnderIsomorphismsIsPreinjectiveIndec :
    (isPreinjectiveIndec k Λ).IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨hi, t, hi'⟩ ↦ ⟨hi.of_iso e, t, Injective.of_iso (by
    simpa only [finModTauInv_iter_obj] using objIsoFinMod (iter_iso_fn arIT_finMod t e).some) hi'⟩⟩

/-- Isomorphism invariance of `isRegularIndec`. -/
instance instIsClosedUnderIsomorphismsIsRegularIndec :
    (isRegularIndec k Λ).IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨hi, hnp, hni⟩ ↦ ⟨hi.of_iso e, fun hp ↦ hnp ((isPreprojectiveIndec k Λ).prop_of_iso
    e.symm hp), fun hi' ↦ hni ((isPreinjectiveIndec k Λ).prop_of_iso e.symm hi')⟩⟩

omit [FiniteDimensional k Λ] in
private lemma orbit_iff_finMod
    {F G : (ModuleCat.finDimProp k Λ).FullSubcategory → (ModuleCat.finDimProp k Λ).FullSubcategory}
    {Fm Gm : ModuleCat.{u} Λ → ModuleCat.{u} Λ}
    (hFm : ∀ t (X : (ModuleCat.finDimProp k Λ).FullSubcategory), (F^[t] X).obj = Fm^[t] X.obj)
    (hGm : ∀ t (X : (ModuleCat.finDimProp k Λ).FullSubcategory), (G^[t] X).obj = Gm^[t] X.obj)
    {Q₀ Q' : ModuleCat.{u} Λ → Prop}
    (hFi : ∀ {M N : (ModuleCat.finDimProp k Λ).FullSubcategory}, (M ≅ N) → Nonempty (F M ≅ F N))
    (hGi : ∀ {M N : (ModuleCat.finDimProp k Λ).FullSubcategory}, (M ≅ N) → Nonempty (G M ≅ G N))
    (hQi : ∀ {M N : ModuleCat.{u} Λ}, (M ≅ N) → Q₀ M → Q₀ N)
    (hGz0 : ∀ {Z : (ModuleCat.finDimProp k Λ).FullSubcategory}, IsZero Z → IsZero (G Z))
    (hGzQ : ∀ {X : (ModuleCat.finDimProp k Λ).FullSubcategory}, Q' X.obj → IsZero (G X))
    (hsF : ∀ {X : (ModuleCat.finDimProp k Λ).FullSubcategory}, Indecomposable X → ¬ Q₀ X.obj →
      Indecomposable (F X) ∧ Nonempty (X ≅ G (F X)))
    (hsG : ∀ {X : (ModuleCat.finDimProp k Λ).FullSubcategory}, Indecomposable X → ¬ Q' X.obj →
      Indecomposable (G X) ∧ Nonempty (X ≅ F (G X)))
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) :
    (Indecomposable M ∧ ∃ t : ℕ, Q₀ (Fm^[t] M.obj)) ↔ Indecomposable M ∧ ∃ (t : ℕ)
      (P₀ : ModuleCat.{u} Λ), FiniteDimensional k P₀ ∧ Indecomposable P₀ ∧ Q₀ P₀ ∧
        Nonempty (M.obj ≅ Gm^[t] P₀) := by
  classical
  refine and_congr_right fun hi ↦ ⟨fun hex ↦ ?_, fun ⟨t, P, hfd, hiP, hqP, ⟨e⟩⟩ ↦ ?_⟩
  · have hex' : ∃ t, Q₀ (F^[t] M).obj := by simpa only [hFm] using hex
    obtain ⟨hiP, ⟨eM⟩⟩ := iter_indec_iso_fn hsF hGi (Nat.find hex') hi fun _ ↦ Nat.find_min hex'
    exact ⟨_, _, inferInstance, (finMod_indec_iff _).mp hiP, Nat.find_spec hex',
      ⟨by simpa only [hGm] using objIsoFinMod eM⟩⟩
  · let P₀ := @mkFinMod k Λ _ _ _ P hfd
    let e₀ : M ≅ G^[t] P₀ := isoFinMod (by simpa only [hGm] using e)
    obtain ⟨_, ⟨eP⟩⟩ := iter_indec_iso_fn hsG hFi t ((finMod_indec_iff P₀).mpr hiP) fun r hr hq ↦ by
      rw [show t = (t - (r + 1)) + (r + 1) by omega, iterate_add_apply] at e₀
      exact hi.1 ((iter_zero_fn hGz0 _ (iterate_succ_apply' G r P₀ ▸ hGzQ hq)).of_iso e₀)
    exact ⟨t, by rw [← hFm]; exact hQi (objIsoFinMod (eP ≪≫ (iter_iso_fn hFi t e₀).some.symm)) hqP⟩

/-- Inverse-translate characterization of preprojective indecomposables. -/
theorem isPreprojectiveIndec_iff_exists_iso_iterate_arInvTransObj
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) :
    isPreprojectiveIndec k Λ M ↔ Indecomposable M ∧ ∃ (t : ℕ) (P : ModuleCat.{u} Λ),
      FiniteDimensional k P ∧ Indecomposable P ∧ Projective P ∧
        Nonempty (M.obj ≅ (arInvTransObj k)^[t] P) :=
  orbit_iff_finMod finModTau_iter_obj finModTauInv_iter_obj arT_finMod arIT_finMod
    Projective.of_iso (fun hZ ↦ (finMod_isZero_iff _).mpr ((isZero_arInvTransObj_iff k _).mpr
      ((finMod_isZero_iff _).mp hZ).injective)) (fun h ↦ (finMod_isZero_iff _).mpr
      ((isZero_arInvTransObj_iff k _).mpr h)) tau_step_finMod tauInv_step_finMod M

/-- Translate characterization of preinjective indecomposables. -/
theorem isPreinjectiveIndec_iff_exists_iso_iterate_arTransObj
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) :
    isPreinjectiveIndec k Λ M ↔ Indecomposable M ∧ ∃ (t : ℕ) (I : ModuleCat.{u} Λ),
      FiniteDimensional k I ∧ Indecomposable I ∧ Injective I ∧
        Nonempty (M.obj ≅ (arTransObj k)^[t] I) :=
  orbit_iff_finMod finModTauInv_iter_obj finModTau_iter_obj arIT_finMod arT_finMod
    Injective.of_iso (fun hZ ↦ (finMod_isZero_iff _).mpr ((isZero_arTransObj_iff k _).mpr
      ((finMod_isZero_iff _).mp hZ).projective)) (fun h ↦ (finMod_isZero_iff _).mpr
      ((isZero_arTransObj_iff k _).mpr h)) tauInv_step_finMod tau_step_finMod M

/-- Every regular object belongs to the non-preprojective class. -/
theorem regularClass_le_nonPreprojClass : regularClass k Λ ≤ nonPreprojClass k Λ :=
  addClosure_mono fun _ ⟨hi, hnp, _⟩ ↦ ⟨hi, hnp⟩

private lemma biprod_split_cat {C : Type*} [Category* C] [Abelian C] [HasFiniteBiproducts C]
    {P₁ P₂ : ObjectProperty C} {n : ℕ} (A : Fin n → C) (hA : ∀ i, P₁ (A i) ∨ P₂ (A i)) :
    let _ : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
    ∃ (m₁ m₂ : ℕ) (B₁ : Fin m₁ → C) (B₂ : Fin m₂ → C),
      (∀ j, P₁ (B₁ j)) ∧ (∀ j, P₂ (B₂ j)) ∧ Nonempty (⨁ A ≅ (⨁ B₁) ⊞ (⨁ B₂)) := by
  classical
  let f₁ (j : {i // P₁ (A i)}) := A j.1; let f₂ (j : {i // ¬ P₁ (A i)}) := A j.1
  let e₁ := Fintype.equivFin {i // P₁ (A i)}; let e₂ := Fintype.equivFin {i // ¬ P₁ (A i)}
  let _ : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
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

omit [FiniteDimensional k Λ] in
private lemma ks_dec_finMod (X : (ModuleCat.finDimProp k Λ).FullSubcategory) :
    ∃ (n : ℕ) (A : Fin n → (ModuleCat.finDimProp k Λ).FullSubcategory) (_ : X ≅ ⨁ A),
      (∀ i, Indecomposable (A i)) ∧ ∀ i, Nonempty (Retract (A i) X) :=
  let ⟨n, A, hl, ⟨e⟩⟩ := IsKrullSchmidt.exists_iso_biproduct X
  ⟨n, A, e, fun i ↦ (IsKrullSchmidt.indecomposable_iff_isLocalRing_end _).mpr (hl i),
    fun i ↦ ⟨⟨biproduct.ι A i ≫ e.inv, e.hom ≫ biproduct.π A i, by simp⟩⟩⟩

omit [FiniteDimensional k Λ] in
private lemma indec_addClosure_finMod
    {P₀ : ObjectProperty ((ModuleCat.finDimProp k Λ).FullSubcategory)}
    [P₀.IsClosedUnderIsomorphisms]
    (hInd : ∀ ⦃Z : (ModuleCat.finDimProp k Λ).FullSubcategory⦄, P₀ Z → Indecomposable Z)
    {X : (ModuleCat.finDimProp k Λ).FullSubcategory} (hiX : Indecomposable X)
    (hX : addClosure P₀ X) : P₀ X := by
  obtain ⟨n, A, hA, ⟨r⟩⟩ := (addClosure_iff P₀ X).mp hX
  let := (IsKrullSchmidt.indecomposable_iff_isLocalRing_end X).mp hiX
  let u (j : Fin n) := End.of (r.i ≫ biproduct.π A j ≫ biproduct.ι A j ≫ r.r)
  have h1 : (∑ j : Fin n, u j) = 1 := End.ext <| by
    let f : End X →+ (X ⟶ X) := ⟨⟨End.asHom, rfl⟩, fun _ _ ↦ rfl⟩
    have hu : (∑ j, u j).asHom = r.i ≫ (∑ j, biproduct.π A j ≫ biproduct.ι A j) ≫ r.r := by
      change f (∑ j, u j) = _; rw [map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [f, u]; simp only [Category.assoc]
    change (∑ j, u j).asHom = 𝟙 X; rw [hu, biproduct.total, Category.id_comp, r.retract]
  obtain ⟨j, _, huj⟩ := IsLocalRing.exists_of_isUnit_sum (h1 ▸ isUnit_one)
  obtain ⟨v, hv⟩ := huj.exists_right_inv
  let p := v.asHom ≫ r.i ≫ biproduct.π A j; let q := biproduct.ι A j ≫ r.r
  have hpq : p ≫ q = 𝟙 X := by simpa [p, q, u, Category.assoc] using congrArg End.asHom hv
  rcases (indecomposable_iff_idempotent_eq_zero_or_id.mp (hInd (hA j))).2 (q ≫ p)
      (by simp [reassoc_of% hpq]) with hz | hid
  · exact absurd ((IsZero.iff_id_eq_zero X).mpr (by rw [← hpq, ← Category.id_comp (p ≫ q), hpq,
      ← hpq, Category.assoc p q (p ≫ q), ← Category.assoc q p q, hz, zero_comp, comp_zero])) hiX.1
  · exact P₀.prop_of_iso ⟨q, p, hid, hpq⟩ (hA j)

/-- Krull–Schmidt decomposition into preprojective and non-preprojective summands. -/
theorem exists_biprod_iso_preprojClass_nonPreprojClass
    (X : (ModuleCat.finDimProp k Λ).FullSubcategory) :
    ∃ X_P X_nonP : (ModuleCat.finDimProp k Λ).FullSubcategory,
      preprojClass k Λ X_P ∧ nonPreprojClass k Λ X_nonP ∧ Nonempty (X ≅ X_P ⊞ X_nonP) := by
  classical
  obtain ⟨_, A, eX, hiA, _⟩ := ks_dec_finMod X
  obtain ⟨_, _, B₁, B₂, hB₁, hB₂, ⟨eB⟩⟩ := biprod_split_cat (P₁ := isPreprojectiveIndec k Λ)
    (P₂ := fun M ↦ Indecomposable M ∧ ¬ isPreprojectiveIndec k Λ M) A fun i ↦
      if hp : isPreprojectiveIndec k Λ (A i) then .inl hp else .inr ⟨hiA i, hp⟩
  exact ⟨⨁ B₁, ⨁ B₂, biproduct_mem_addClosure B₁ hB₁, biproduct_mem_addClosure B₂ hB₂,
    ⟨eX ≪≫ eB⟩⟩

/-- Krull–Schmidt decomposition into preprojective, regular, and preinjective summands. -/
theorem exists_biprod_iso_preproj_regular_preinj
    (X : (ModuleCat.finDimProp k Λ).FullSubcategory) :
    ∃ X_P X_R X_Q : (ModuleCat.finDimProp k Λ).FullSubcategory,
      preprojClass k Λ X_P ∧ regularClass k Λ X_R ∧ preinjClass k Λ X_Q ∧
        Nonempty (X ≅ (X_P ⊞ X_R) ⊞ X_Q) := by
  classical
  obtain ⟨_, A, eX, hiA, _⟩ := ks_dec_finMod X
  obtain ⟨_, _, B_PR, B_Q, hPR, hQ, ⟨e1⟩⟩ := biprod_split_cat
    (P₁ := fun M ↦ isPreprojectiveIndec k Λ M ∨ isRegularIndec k Λ M)
    (P₂ := isPreinjectiveIndec k Λ) A fun i ↦ if hq : isPreinjectiveIndec k Λ (A i) then .inr hq
      else .inl (if hp : isPreprojectiveIndec k Λ (A i) then .inl hp else .inr ⟨hiA i, hp, hq⟩)
  obtain ⟨_, _, B_P, B_R, hP, hR, ⟨e2⟩⟩ := biprod_split_cat B_PR hPR
  exact ⟨⨁ B_P, ⨁ B_R, ⨁ B_Q, biproduct_mem_addClosure B_P hP, biproduct_mem_addClosure B_R hR,
    biproduct_mem_addClosure B_Q hQ, ⟨eX ≪≫ e1 ≪≫ biprod.mapIso e2 (Iso.refl _)⟩⟩

/-- Every regular indecomposable has regular Auslander–Reiten translate `arTransObj`. -/
theorem isRegularIndec_arTransObj {R : (ModuleCat.finDimProp k Λ).FullSubcategory}
    (hR : isRegularIndec k Λ R) :
    isRegularIndec k Λ
      ⟨arTransObj k R.obj, (ModuleCat.finDimProp_iff k Λ _).mpr inferInstance⟩ := by
  obtain ⟨hiR, hnpR, hniR⟩ := hR
  obtain ⟨hiτ, ⟨erec⟩⟩ := tau_step_finMod hiR fun hp ↦ hnpR ⟨hiR, 0, hp⟩
  refine ⟨hiτ, fun ⟨_, s, hs⟩ ↦ hnpR ⟨hiR, s + 1, by
    change Projective ((arTransObj k)^[s] (finModTau R).obj) at hs
    rw [← finModTau_iter_obj] at hs ⊢; rwa [iterate_succ_apply]⟩, fun ⟨_, s, hs⟩ ↦ ?_⟩
  cases s with
  | zero =>
    rw [iterate_zero_apply] at hs
    have h0 : IsZero (finModTauInv (finModTau R)) := (finMod_isZero_iff _).mpr <| by
      change IsZero (arInvTransObj k (finModTau R).obj)
      rw [isZero_arInvTransObj_iff k (finModTau R).obj]; exact hs
    exact hiR.1 (h0.of_iso erec)
  | succ r =>
    have := finiteDimensional_iterate_arInvTransObj k r (finModTauInv (finModTau R)).obj
    have := finiteDimensional_iterate_arInvTransObj k r R.obj
    obtain ⟨er⟩ := iter_iso_fn (arIT_finMod (k := k) (Λ := Λ)) r erec.symm
    change Injective ((arInvTransObj k)^[r] (arInvTransObj k (arTransObj k R.obj))) at hs
    exact hniR ⟨hiR, r, Injective.of_iso (by simpa [finModTauInv_iter_obj] using objIsoFinMod er)
      (by simpa [finModTauInv, finModTau] using hs)⟩

end ComponentClosure

section TauClosedClass

/-- `C₀` on `(ModuleCat.finDimProp k Λ).FullSubcategory` is `τ`-closed (zero, retract-closed,
and `τ`-stable on indecomposables). -/
def IsTauClosedClass (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]
    (C₀ : ObjectProperty ((ModuleCat.finDimProp k Λ).FullSubcategory)) : Prop :=
  C₀.ContainsZero ∧ C₀.IsStableUnderRetracts ∧
    ∀ ⦃X : (ModuleCat.finDimProp k Λ).FullSubcategory⦄, Indecomposable X → C₀ X →
      C₀ ⟨arTransObj k X.obj, (ModuleCat.finDimProp_iff k Λ _).mpr inferInstance⟩

/-- Logical characterization of `IsTauClosedClass`. -/
@[simp, grind =] theorem isTauClosedClass_iff (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] (C₀ : ObjectProperty ((ModuleCat.finDimProp k Λ).FullSubcategory)) :
    IsTauClosedClass k Λ C₀ ↔ C₀.ContainsZero ∧ C₀.IsStableUnderRetracts ∧
      ∀ ⦃X : (ModuleCat.finDimProp k Λ).FullSubcategory⦄, Indecomposable X → C₀ X →
        C₀ ⟨arTransObj k X.obj, (ModuleCat.finDimProp_iff k Λ _).mpr inferInstance⟩ := Iff.rfl

end TauClosedClass

section TauClosedClosure

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

/-- Additive closures of isomorphism-closed `τ`-stable indecomposable classes are `τ`-closed. -/
theorem isTauClosedClass_addClosure
    {P₀ : ObjectProperty ((ModuleCat.finDimProp k Λ).FullSubcategory)}
    [P₀.IsClosedUnderIsomorphisms]
    (hInd : ∀ ⦃Z : (ModuleCat.finDimProp k Λ).FullSubcategory⦄, P₀ Z → Indecomposable Z)
    (hTau : ∀ ⦃Z : (ModuleCat.finDimProp k Λ).FullSubcategory⦄, P₀ Z →
      addClosure P₀ ⟨arTransObj k Z.obj, (ModuleCat.finDimProp_iff k Λ _).mpr inferInstance⟩) :
    IsTauClosedClass k Λ (addClosure P₀) :=
  ⟨inferInstance, inferInstance, fun _ hiX hX ↦ hTau (indec_addClosure_finMod hInd hiX hX)⟩

/-- `preprojClass k Λ` is `τ`-closed over any finite-dimensional `k`-algebra `Λ`. -/
theorem isTauClosedClass_preprojClass : IsTauClosedClass k Λ (preprojClass k Λ) :=
  isTauClosedClass_addClosure (fun _ h ↦ h.1) fun P ⟨hi, t, ht⟩ ↦ by
    by_cases hp : Projective P.obj
    · exact (preprojClass k Λ).prop_of_isZero ((finMod_isZero_iff _).mpr
        ((isZero_arTransObj_iff k P.obj).mpr hp))
    · cases t with
      | zero => exact absurd ht hp
      | succ s =>
        exact le_addClosure _ _ ⟨(tau_step_finMod hi hp).1, s,
          by change Projective ((arTransObj k)^[s] (arTransObj k P.obj))
             rw [← iterate_succ_apply (arTransObj k)]; exact ht⟩

/-- `regularClass k Λ` is `τ`-closed over any finite-dimensional `k`-algebra `Λ`. -/
theorem isTauClosedClass_regularClass : IsTauClosedClass k Λ (regularClass k Λ) :=
  isTauClosedClass_addClosure (fun _ h ↦ h.1) fun _ h ↦
    le_addClosure _ _ (isRegularIndec_arTransObj h)

end TauClosedClosure

end ComponentClasses

/-! ### 3. Exact Regular Tubes `IsExactRegularTube` -/

section ExactRegularTubes

/-- An **exact regular tube** of rank `r ≥ 1` over a finite acyclic/Euclidean path algebra
`pathAlgebra k Q` is a full subcategory `Tube` inside finite-dimensional left `pathAlgebra k Q`-
modules that:
- contains zero and is closed under kernels, cokernels, finite products, and extensions (making it
  an exact abelian subcategory of `mod(kQ)` with ambiently matching short exact sequences);
- lies in `regularClass k (pathAlgebra k Q)` and is `τ`-closed (`IsTauClosedClass`);
- is right Hom-orthogonal to all regular indecomposables outside `Tube`; and
- is categorically equivalent to `TubeCat.{max u v w} k r`. -/
structure IsExactRegularTube {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [FiniteDimensional k (pathAlgebra k Q)] (r : ℕ)
    (Tube : ObjectProperty ((ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)) :
    Prop where
  /-- The rank of the tube is strictly positive (`r ≥ 1`). -/
  r_pos : 0 < r
  /-- `Tube` contains zero. -/
  containsZero : Tube.ContainsZero
  /-- `Tube` is closed under kernels. -/
  closedUnderKernels : Tube.IsClosedUnderKernels
  /-- `Tube` is closed under cokernels. -/
  closedUnderCokernels : Tube.IsClosedUnderCokernels
  /-- `Tube` is closed under finite products. -/
  closedUnderFiniteProducts : Tube.IsClosedUnderFiniteProducts
  /-- `Tube` is closed under extensions. -/
  closedUnderExtensions : Tube.IsClosedUnderExtensions
  /-- Every module in `Tube` lies in `regularClass`. -/
  le_regularClass : Tube ≤ regularClass k (pathAlgebra k Q)
  /-- `Tube` is `τ`-closed. -/
  tauClosed : IsTauClosedClass k (pathAlgebra k Q) Tube
  /-- Every regular indecomposable outside `Tube` is left Hom-orthogonal to `Tube`. -/
  hom_orthogonal : ∀ ⦃R U : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory⦄,
    isRegularIndec k (pathAlgebra k Q) R → ¬ Tube R → Tube U → Subsingleton (R ⟶ U)
  /-- Category equivalence `Tube.FullSubcategory ≌ TubeCat.{max u v w} k r`. -/
  equivTubeCat : Nonempty (Tube.FullSubcategory ≌ TubeCat.{max u v w} k r)

/-- Any exact regular tube has `NeZero r`. -/
theorem IsExactRegularTube.neZero {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [FiniteDimensional k (pathAlgebra k Q)] {r : ℕ}
    {Tube : ObjectProperty ((ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)}
    (h : IsExactRegularTube.{u, v, w} r Tube) : NeZero r :=
  ⟨Nat.ne_of_gt h.r_pos⟩

/-- Logical characterization of `IsExactRegularTube`. -/
@[simp, grind =] theorem isExactRegularTube_iff {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [FiniteDimensional k (pathAlgebra k Q)] (r : ℕ)
    (Tube : ObjectProperty ((ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)) :
    IsExactRegularTube.{u, v, w} r Tube ↔
      0 < r ∧ Tube.ContainsZero ∧ Tube.IsClosedUnderKernels ∧ Tube.IsClosedUnderCokernels ∧
      Tube.IsClosedUnderFiniteProducts ∧ Tube.IsClosedUnderExtensions ∧
      Tube ≤ regularClass k (pathAlgebra k Q) ∧ IsTauClosedClass k (pathAlgebra k Q) Tube ∧
      (∀ ⦃R U : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory⦄,
        isRegularIndec k (pathAlgebra k Q) R → ¬ Tube R → Tube U → Subsingleton (R ⟶ U)) ∧
      Nonempty (Tube.FullSubcategory ≌ TubeCat.{max u v w} k r) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩,
   fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

end ExactRegularTubes

end RepresentationTheory.Quiver
