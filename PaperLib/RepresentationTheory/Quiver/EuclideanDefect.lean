module

public import PaperLib.RepresentationTheory.Quiver.EuclideanTame
public import PaperLib.RepresentationTheory.AuslanderReiten.EulerFormQuiverBridge.CartanCoxeterBridge

import PaperLib.RepresentationTheory.Quiver.StandardResolution
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.QuadraticForm.PosDef
import TauCeti.RepresentationTheory.Quiver.EulerForm
import TauCeti.RepresentationTheory.Quiver.Representation.Injective.EulerForm
import TauCeti.RepresentationTheory.Quiver.Representation.Projective.EulerForm
import TauCeti.RepresentationTheory.Quiver.Representation.Simple

/-!
# Euclidean Radical, Defect Functional, and Coxeter Action

For an arbitrary finite Euclidean quiver `Q` and field `k`, this module develops the canonical
Euclidean radical vector $\delta_Q$, the defect functional $\partial_Q(d) = \langle \delta_Q,
d \rangle_Q$, and the Auslander–Reiten Coxeter transformation $\Phi_Q$ on integer dimension vectors:

1. **Euclidean base vertex, radical, and defect**: `euclideanBaseVertex`, `euclideanRadical`,
   `titsForm_euclideanRadical`, `titsPolarForm_euclideanRadical`, and `euclideanDefect`.
2. **Integer dimension vectors and total dimension**: `intDimVector` and `totalDim`, additivity on
   biproducts and short exact sequences, and evaluation on vertex projectives and injectives.
3. **Coxeter transformation and periodicity modulo radical**: `coxeterTransform`, Auslander–Reiten
   action `intDimVector_arTransObj_eq_coxeterTransform` and
   `intDimVector_arInvTransObj_eq_coxeterTransform_symm`, and the fundamental periodicity
   `coxeterTransform_pow_eq_add_smul_radical`.

## Main definitions

* `PaperLib.RepresentationTheory.Quiver.euclideanBaseVertex`,
  `PaperLib.RepresentationTheory.Quiver.euclideanRadical`,
  `PaperLib.RepresentationTheory.Quiver.euclideanDefect`,
  `PaperLib.RepresentationTheory.Quiver.intDimVector`,
  `PaperLib.RepresentationTheory.Quiver.totalDim`,
  `PaperLib.RepresentationTheory.Quiver.coxeterTransform`.

## Main results

* `PaperLib.RepresentationTheory.Quiver.titsForm_euclideanRadical`,
  `PaperLib.RepresentationTheory.Quiver.titsPolarForm_euclideanRadical`,
  `PaperLib.RepresentationTheory.Quiver.euclideanDefect_intDimVector_indecProjModule`,
  `PaperLib.RepresentationTheory.Quiver.euclideanDefect_intDimVector_indecInjModule`,
  `PaperLib.RepresentationTheory.Quiver.intDimVector_arTransObj_eq_coxeterTransform`,
  `PaperLib.RepresentationTheory.Quiver.coxeterTransform_pow_eq_add_smul_radical`.

## References

* C. M. Ringel, *Tame Algebras and Integral Quadratic Forms*, Lecture Notes in Math. **1099**,
  Springer (1984), §3.1, §3.6, and §4.3.
* D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative Algebras*,
  Vol. 2: *Tubes and Concealed Algebras of Euclidean Type*, LMS Student Texts **71**,
  Cambridge Univ. Press (2007), Ch. XI–XIII.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti
open _root_.RepresentationTheory.Quiver
open Function (iterate_succ_apply iterate_succ_apply' iterate_add_apply iterate_zero_apply)
open scoped BigOperators ZeroObject ModuleCat Matrix

namespace PaperLib.RepresentationTheory.Quiver

universe u v w

/-! ### 1. Euclidean Base Vertex, Radical Vector, and Defect Functional -/

section RadicalAndDefect

private noncomputable def euclDynkinType (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] : AffineDynkinType :=
  Classical.choose (IsEuclideanQuiver.exists_affineDynkin (Q := Q))

private lemma euclDynkinType_valid (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] : (euclDynkinType Q).Valid :=
  (Classical.choose_spec (IsEuclideanQuiver.exists_affineDynkin (Q := Q))).1

private noncomputable def euclDynkinEquiv (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] : Q ≃ Fin (euclDynkinType Q).nodes :=
  Classical.choose (Classical.choose_spec (IsEuclideanQuiver.exists_affineDynkin (Q := Q))).2

private lemma euclDynkinEquiv_spec (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (i j : Q) (hij : i ≠ j) :
    (Fintype.card (i ⟶ j) : ℤ) + (Fintype.card (j ⟶ i) : ℤ) =
      -(euclDynkinType Q).cartanMatrix (euclDynkinEquiv Q i) (euclDynkinEquiv Q j) :=
  Classical.choose_spec
    (Classical.choose_spec (IsEuclideanQuiver.exists_affineDynkin (Q := Q))).2 i j hij

/-- Distinguished extending vertex `i₀ : Q` corresponding to the affine node of the underlying
affine Dynkin diagram. -/
noncomputable def euclideanBaseVertex (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] : Q :=
  (euclDynkinEquiv Q).symm (euclDynkinType Q).affineNode

/-- Canonical positive radical vector `δ_Q : Q → ℤ` of a Euclidean quiver `Q`. -/
noncomputable def euclideanRadical (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] : Q → ℤ :=
  fun i ↦ ((euclDynkinType Q).marks (euclDynkinEquiv Q i) : ℤ)

/-- Every coordinate of `euclideanRadical Q` is strictly positive. -/
theorem euclideanRadical_pos {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (i : Q) :
    0 < euclideanRadical Q i :=
  AffineDynkinType.marks_pos (euclDynkinEquiv Q i)

/-- At `euclideanBaseVertex Q`, the Euclidean radical vector has coordinate `1`. -/
theorem euclideanRadical_baseVertex (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] :
    euclideanRadical Q (euclideanBaseVertex Q) = 1 := by
  dsimp only [euclideanRadical, euclideanBaseVertex]
  rw [(euclDynkinEquiv Q).apply_symm_apply, AffineDynkinType.marks_affineNode]

private lemma isEmpty_hom_self_eucl {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (i : Q) : IsEmpty (i ⟶ i) :=
  ⟨fun a ↦ _root_.Quiver.Path.cons_ne_nil _root_.Quiver.Path.nil a
    ((IsEuclideanQuiver.isAcyclic (Q := Q)).eq_nil (_root_.Quiver.Path.nil.cons a))⟩

private lemma titsPolarForm_single_single_eucl {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] [IsEuclideanQuiver Q] (i j : Q) :
    TauCeti.titsPolarForm Q (Pi.single i 1) (Pi.single j 1) =
      (euclDynkinType Q).cartanMatrix (euclDynkinEquiv Q i) (euclDynkinEquiv Q j) := by
  rw [TauCeti.titsPolarForm_single_single]
  rcases eq_or_ne i j with rfl | hij
  · have := isEmpty_hom_self_eucl i
    rw [ite_eq_left rfl, Fintype.card_eq_zero, AffineDynkinType.cartanMatrix_apply_same]
    norm_num
  · rw [ite_eq_right hij, euclDynkinEquiv_spec Q i j hij]; ring

/-- `euclideanRadical Q` lies in the radical of the polarized Tits form `titsPolarForm Q`. -/
theorem titsPolarForm_euclideanRadical {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (d : Q → ℤ) :
    TauCeti.titsPolarForm Q (euclideanRadical Q) d = 0 := by
  classical
  let t := euclDynkinType Q
  let e := euclDynkinEquiv Q
  have hpol_single (j : Q) :
      TauCeti.titsPolarForm Q (euclideanRadical Q) (Pi.single j 1) = 0 := by
    conv_lhs =>
      rw [show euclideanRadical Q = ∑ i : Q, euclideanRadical Q i • Pi.single i (1 : ℤ) from by
        ext u; simp [Pi.single_apply]]
    rw [map_sum, LinearMap.sum_apply,
      show (∑ i : Q, TauCeti.titsPolarForm Q (euclideanRadical Q i • Pi.single i 1)
          (Pi.single j 1)) =
        ∑ i : Q, euclideanRadical Q i * t.cartanMatrix (e i) (e j) from
        Finset.sum_congr rfl fun i _ ↦ by
          rw [LinearMap.map_smul₂, smul_eq_mul, titsPolarForm_single_single_eucl i j]]
    have hmul := congrFun (AffineDynkinType.cartanMatrix_mulVec_marks_eq_zero
      (euclDynkinType_valid Q)) (e j)
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hmul
    rw [← e.symm.sum_comp]
    simpa [euclideanRadical, t, e, (AffineDynkinType.isSymm_cartanMatrix t).apply,
      mul_comm] using hmul
  conv_lhs =>
    rw [show d = ∑ j : Q, d j • Pi.single j (1 : ℤ) from by ext u; simp [Pi.single_apply]]
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, hpol_single j, smul_zero]

/-- The Tits quadratic form vanishes on `euclideanRadical Q`. -/
theorem titsForm_euclideanRadical (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] :
    TauCeti.titsForm Q (euclideanRadical Q) = 0 := by
  have h0 := titsPolarForm_euclideanRadical (euclideanRadical Q)
  rw [TauCeti.titsPolarForm_def, ← TauCeti.titsForm_def] at h0
  omega

/-- The **Euclidean defect** functional $\partial_Q(d) = \langle \delta_Q, d \rangle_Q$. -/
noncomputable def euclideanDefect (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (d : Q → ℤ) : ℤ :=
  TauCeti.eulerForm Q (euclideanRadical Q) d

/-- Definitional unfolding of `euclideanDefect`. -/
theorem euclideanDefect_def {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (d : Q → ℤ) :
    euclideanDefect Q d = TauCeti.eulerForm Q (euclideanRadical Q) d := by rfl

/-- The defect of the zero vector is `0`. -/
@[simp] theorem euclideanDefect_zero {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] :
    euclideanDefect Q (0 : Q → ℤ) = 0 := by
  rw [euclideanDefect_def, map_zero]

/-- `euclideanDefect` is additive. -/
theorem euclideanDefect_add {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (d₁ d₂ : Q → ℤ) :
    euclideanDefect Q (d₁ + d₂) = euclideanDefect Q d₁ + euclideanDefect Q d₂ := by
  rw [euclideanDefect_def, map_add, euclideanDefect_def, euclideanDefect_def]

/-- `euclideanDefect` respects `ℤ`-scalar multiplication. -/
theorem euclideanDefect_smul {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (c : ℤ) (d : Q → ℤ) :
    euclideanDefect Q (c • d) = c * euclideanDefect Q d := by
  rw [euclideanDefect_def, map_smul, smul_eq_mul, euclideanDefect_def]

/-- `euclideanDefect` respects subtraction. -/
theorem euclideanDefect_sub {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (d₁ d₂ : Q → ℤ) :
    euclideanDefect Q (d₁ - d₂) = euclideanDefect Q d₁ - euclideanDefect Q d₂ := by
  rw [euclideanDefect_def, map_sub, euclideanDefect_def, euclideanDefect_def]

/-- `euclideanDefect` respects negation. -/
theorem euclideanDefect_neg {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (d : Q → ℤ) :
    euclideanDefect Q (-d) = -euclideanDefect Q d := by
  rw [euclideanDefect_def, map_neg, euclideanDefect_def]

/-- The radical vector `euclideanRadical Q` has defect `0`. -/
@[simp] theorem euclideanDefect_radical (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] :
    euclideanDefect Q (euclideanRadical Q) = 0 := by
  rw [euclideanDefect_def, ← TauCeti.titsForm_def, titsForm_euclideanRadical]

/-- Right evaluation of the Euler form against `euclideanRadical Q` equals minus the defect. -/
theorem eulerForm_right_euclideanRadical {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (d : Q → ℤ) :
    TauCeti.eulerForm Q d (euclideanRadical Q) = -euclideanDefect Q d := by
  have h0 := titsPolarForm_euclideanRadical d
  rw [TauCeti.titsPolarForm_def, ← euclideanDefect_def] at h0
  linarith

end RadicalAndDefect

/-! ### 2. Integer Dimension Vectors and Total Dimension -/

section DimensionVectors

/-- Integer dimension vector of a `pathAlgebra k Q`-module `M`. -/
noncomputable def intDimVector (k : Type (max u v w)) [Field k] (Q : Type v)
    [_root_.Quiver.{w} Q] [Finite Q] (M : ModuleCat.{max u v w} (pathAlgebra k Q)) : Q → ℤ :=
  fun i ↦
    (TauCeti.dimVector ((TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q).obj M) i : ℤ)

/-- Total `k`-dimension of a `pathAlgebra k Q`-module `M`, summed over all vertices of `Q`. -/
noncomputable def totalDim (k : Type (max u v w)) [Field k] (Q : Type v)
    [_root_.Quiver.{w} Q] [Fintype Q] (M : ModuleCat.{max u v w} (pathAlgebra k Q)) : ℕ :=
  ∑ i : Q,
    TauCeti.dimVector ((TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q).obj M) i

/-- Coordinate evaluation of `intDimVector`. -/
@[simp] theorem intDimVector_apply {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Finite Q] (M : ModuleCat.{max u v w} (pathAlgebra k Q)) (i : Q) :
    intDimVector.{u, v, w} k Q M i =
      (TauCeti.dimVector
        ((TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q).obj M) i : ℤ) := by rfl

/-- Every coordinate of `intDimVector` is nonnegative. -/
theorem intDimVector_nonneg {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Finite Q] (M : ModuleCat.{max u v w} (pathAlgebra k Q)) (i : Q) :
    0 ≤ intDimVector.{u, v, w} k Q M i :=
  Int.natCast_nonneg _

/-- The integer dimension vector of the zero module vanishes identically. -/
theorem intDimVector_zero_eq {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Finite Q] :
    intDimVector.{u, v, w} k Q (0 : ModuleCat.{max u v w} (pathAlgebra k Q)) = 0 := by
  funext i
  have hzr := TauCeti.dimVector_eq_zero_of_isZero
    ((TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q).map_isZero (isZero_zero _))
  change (TauCeti.dimVector
    ((TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q).obj
      (0 : ModuleCat.{max u v w} (pathAlgebra k Q))) i : ℤ) = 0
  rw [hzr]
  rfl

/-- Isomorphic modules have identical `intDimVector`. -/
theorem intDimVector_eq_of_iso {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Finite Q] {M N : ModuleCat.{max u v w} (pathAlgebra k Q)}
    (e : M ≅ N) : intDimVector.{u, v, w} k Q M = intDimVector.{u, v, w} k Q N := by
  funext i
  simp only [intDimVector_apply.{u, v, w}]
  rw [TauCeti.dimVector_eq_of_iso
    ((TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q).mapIso e)]

private lemma vertex_finDim {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Finite Q] (M : ModuleCat.{max u v w} (pathAlgebra k Q))
    [FiniteDimensional k M] (v : Q) :
    FiniteDimensional k
      (((TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q).obj M).obj
        ((Paths.of Q).obj v)) :=
  TauCeti.isFinDim_iff.mp
    (TauCeti.isFinDim_quiverRepFunctor_obj.{max u v w, v, w, max u v w} k Q M inferInstance) v

/-- `intDimVector` is additive on binary biproducts of finite-dimensional modules. -/
theorem intDimVector_biprod {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Finite Q] (M N : ModuleCat.{max u v w} (pathAlgebra k Q))
    [FiniteDimensional k M] [FiniteDimensional k N] :
    intDimVector.{u, v, w} k Q (M ⊞ N) =
      intDimVector.{u, v, w} k Q M + intDimVector.{u, v, w} k Q N := by
  let G := TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q
  have : PreservesBinaryBiproduct M N G := preservesBinaryBiproduct_of_preservesBiproduct G M N
  have hd := (TauCeti.dimVector_eq_of_iso (G.mapBiprod M N)).trans
    (TauCeti.dimVector_biprod (G.obj M) (G.obj N)
      (vertex_finDim.{u, v, w} M) (vertex_finDim.{u, v, w} N))
  funext i
  have hdi := congrFun hd i
  dsimp only [G, Pi.add_apply] at hdi
  change (TauCeti.dimVector
    ((TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q).obj (M ⊞ N)) i : ℤ) = _
  rw [hdi, Nat.cast_add]; rfl

/-- `intDimVector` is additive on short exact sequences of finite-dimensional modules. -/
theorem intDimVector_shortExact {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Finite Q]
    {S : ShortComplex (ModuleCat.{max u v w} (pathAlgebra k Q))}
    (hS : S.ShortExact) [FiniteDimensional k S.X₁] [FiniteDimensional k S.X₃] :
    intDimVector.{u, v, w} k Q S.X₂ =
      intDimVector.{u, v, w} k Q S.X₁ + intDimVector.{u, v, w} k Q S.X₃ := by
  let G := TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q
  have hd := TauCeti.dimVector_add_of_shortExact (hS.map_of_exact G)
    (vertex_finDim.{u, v, w} S.X₁) (vertex_finDim.{u, v, w} S.X₃)
  funext i
  have hdi := congrFun hd i
  change TauCeti.dimVector (G.obj S.X₂) i =
    TauCeti.dimVector (G.obj S.X₁) i + TauCeti.dimVector (G.obj S.X₃) i at hdi
  dsimp only [G] at hdi
  change (TauCeti.dimVector
    ((TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q).obj S.X₂) i : ℤ) = _
  rw [hdi, Nat.cast_add]; rfl

/-- Definitional unfolding of `totalDim`. -/
theorem totalDim_def {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] (M : ModuleCat.{max u v w} (pathAlgebra k Q)) :
    totalDim.{u, v, w} k Q M = ∑ i : Q,
      TauCeti.dimVector
        ((TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q).obj M) i := by rfl

/-- The total dimension of the zero module is `0`. -/
@[simp] theorem totalDim_zero {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] :
    totalDim.{u, v, w} k Q (0 : ModuleCat.{max u v w} (pathAlgebra k Q)) = 0 := by
  rw [totalDim_def.{u, v, w}, TauCeti.dimVector_eq_zero_of_isZero
    ((TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q).map_isZero (isZero_zero _))]
  simp

/-- A finite-dimensional module has total dimension `0` iff it is a zero object. -/
theorem totalDim_eq_zero_iff_isZero {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] (M : ModuleCat.{max u v w} (pathAlgebra k Q))
    [FiniteDimensional k M] :
    totalDim.{u, v, w} k Q M = 0 ↔ IsZero M := by
  let G := TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hz : TauCeti.dimVector (G.obj M) = 0 := by
      funext i
      exact (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    have hzr := TauCeti.isZero_of_dimVector_eq_zero (vertex_finDim.{u, v, w} M) hz
    rw [IsZero.iff_id_eq_zero]
    exact G.map_injective (by
      rw [G.map_id, G.map_zero]
      exact (IsZero.iff_id_eq_zero _).mp hzr)
  · rw [totalDim_def.{u, v, w}, TauCeti.dimVector_eq_zero_of_isZero (G.map_isZero h)]
    simp

/-- Every nonzero finite-dimensional module has strictly positive total dimension. -/
theorem totalDim_pos_of_not_isZero {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] (M : ModuleCat.{max u v w} (pathAlgebra k Q))
    [FiniteDimensional k M] (hM : ¬ IsZero M) : 0 < totalDim.{u, v, w} k Q M :=
  Nat.pos_of_ne_zero fun h ↦ hM ((totalDim_eq_zero_iff_isZero.{u, v, w} M).mp h)

/-- Isomorphic modules have identical `totalDim`. -/
theorem totalDim_eq_of_iso {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] {M N : ModuleCat.{max u v w} (pathAlgebra k Q)}
    (e : M ≅ N) : totalDim.{u, v, w} k Q M = totalDim.{u, v, w} k Q N := by
  simp only [totalDim_def.{u, v, w}]
  rw [TauCeti.dimVector_eq_of_iso
    ((TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q).mapIso e)]

/-- `totalDim` is additive on binary biproducts of finite-dimensional modules. -/
theorem totalDim_biprod {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] (M N : ModuleCat.{max u v w} (pathAlgebra k Q))
    [FiniteDimensional k M] [FiniteDimensional k N] :
    totalDim.{u, v, w} k Q (M ⊞ N) =
      totalDim.{u, v, w} k Q M + totalDim.{u, v, w} k Q N := by
  have hd : (totalDim.{u, v, w} k Q (M ⊞ N) : ℤ) =
      totalDim.{u, v, w} k Q M + totalDim.{u, v, w} k Q N := by
    simp only [totalDim_def.{u, v, w}, Nat.cast_sum, ← intDimVector_apply.{u, v, w},
      intDimVector_biprod.{u, v, w}, Pi.add_apply, Finset.sum_add_distrib]
  exact Int.ofNat.inj hd

/-- `totalDim` is additive on short exact sequences of finite-dimensional modules. -/
theorem totalDim_shortExact {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q]
    {S : ShortComplex (ModuleCat.{max u v w} (pathAlgebra k Q))}
    (hS : S.ShortExact) [FiniteDimensional k S.X₁] [FiniteDimensional k S.X₃] :
    totalDim.{u, v, w} k Q S.X₂ =
      totalDim.{u, v, w} k Q S.X₁ + totalDim.{u, v, w} k Q S.X₃ := by
  have hd : (totalDim.{u, v, w} k Q S.X₂ : ℤ) =
      totalDim.{u, v, w} k Q S.X₁ + totalDim.{u, v, w} k Q S.X₃ := by
    simp only [totalDim_def.{u, v, w}, Nat.cast_sum, ← intDimVector_apply.{u, v, w},
      intDimVector_shortExact.{u, v, w} hS, Pi.add_apply, Finset.sum_add_distrib]
  exact Int.ofNat.inj hd

/-- `euclideanDefect` of `intDimVector` is invariant under module isomorphism. -/
theorem euclideanDefect_intDimVector_eq_of_iso {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {M N : ModuleCat.{max u v w} (pathAlgebra k Q)} (e : M ≅ N) :
    euclideanDefect Q (intDimVector.{u, v, w} k Q M) =
      euclideanDefect Q (intDimVector.{u, v, w} k Q N) := by
  rw [intDimVector_eq_of_iso.{u, v, w} e]

/-- `euclideanDefect` of `intDimVector` is additive on binary biproducts of finite-dimensional
modules. -/
theorem euclideanDefect_intDimVector_biprod {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (M N : ModuleCat.{max u v w} (pathAlgebra k Q))
    [FiniteDimensional k M] [FiniteDimensional k N] :
    euclideanDefect Q (intDimVector.{u, v, w} k Q (M ⊞ N)) =
      euclideanDefect Q (intDimVector.{u, v, w} k Q M) +
        euclideanDefect Q (intDimVector.{u, v, w} k Q N) := by
  rw [intDimVector_biprod.{u, v, w}, euclideanDefect_add]

/-- `euclideanDefect` of `intDimVector` is additive on short exact sequences of finite-dimensional
modules. -/
theorem euclideanDefect_intDimVector_shortExact {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {S : ShortComplex (ModuleCat.{max u v w} (pathAlgebra k Q))}
    (hS : S.ShortExact) [FiniteDimensional k S.X₁] [FiniteDimensional k S.X₃] :
    euclideanDefect Q (intDimVector.{u, v, w} k Q S.X₂) =
      euclideanDefect Q (intDimVector.{u, v, w} k Q S.X₁) +
        euclideanDefect Q (intDimVector.{u, v, w} k Q S.X₃) := by
  rw [intDimVector_shortExact.{u, v, w} hS, euclideanDefect_add]

private lemma intDimVector_indecProjModule_eq (k : Type (max u v w)) [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Finite Q] (i : Q) :
    intDimVector.{u, v, w} k Q (indecProjModule k Q i) =
      fun v ↦ (TauCeti.dimVector (TauCeti.indecProjRep k Q i) v : ℤ) := by
  funext v
  simp only [intDimVector_apply.{u, v, w}]
  rw [TauCeti.dimVector_eq_of_iso (TauCeti.indecProjModuleIso k Q i)]

private lemma intDimVector_indecInjModule_eq (k : Type (max u v w)) [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Finite Q] (i : Q) :
    intDimVector.{u, v, w} k Q (indecInjModule k Q i) =
      fun v ↦ (TauCeti.dimVector (TauCeti.indecInjRep k Q i) v : ℤ) := by
  funext v
  simp only [intDimVector_apply.{u, v, w}]
  rw [TauCeti.dimVector_eq_of_iso (indecInjModuleIso k Q i)]

/-- The defect of the vertex projective `Pᵢ = indecProjModule k Q i` equals `-δ_Q(i)`. -/
theorem euclideanDefect_intDimVector_indecProjModule {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (i : Q) :
    euclideanDefect Q (intDimVector.{u, v, w} k Q (indecProjModule k Q i)) =
      -euclideanRadical Q i := by
  rw [intDimVector_indecProjModule_eq.{u, v, w}]
  have h1 := eulerForm_right_euclideanRadical
    (fun v ↦ (TauCeti.dimVector (TauCeti.indecProjRep k Q i) v : ℤ))
  have h2 := TauCeti.eulerForm_dimVector_indecProjRep Q k i (euclideanRadical Q)
  linarith

/-- The defect of the vertex injective `Iᵢ = indecInjModule k Q i` equals `+δ_Q(i)`. -/
theorem euclideanDefect_intDimVector_indecInjModule {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (i : Q) :
    euclideanDefect Q (intDimVector.{u, v, w} k Q (indecInjModule k Q i)) =
      euclideanRadical Q i := by
  rw [intDimVector_indecInjModule_eq.{u, v, w}, euclideanDefect_def]
  exact TauCeti.eulerForm_dimVector_indecInjRep Q k i (euclideanRadical Q)

end DimensionVectors

/-! ### 3. Coxeter Transformation, AR Action, and Periodicity Modulo Radical -/

section CoxeterAction

/-- The integral Coxeter automorphism $\Phi_Q \colon \mathbb{Z}^{Q_0} \xrightarrow{\sim}
\mathbb{Z}^{Q_0}$ of a Euclidean quiver $Q$. -/
noncomputable def coxeterTransform (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] : (Q → ℤ) ≃ₗ[ℤ] (Q → ℤ) :=
  let _ := Classical.decEq Q
  RepresentationTheory.QuiverPathInterop.coxeterEquiv Q IsEuclideanQuiver.isAcyclic

private lemma decidableEq_eq {Q : Type v} (d₁ d₂ : DecidableEq Q) : d₁ = d₂ :=
  funext fun a ↦ funext fun b ↦ Subsingleton.elim (d₁ a b) (d₂ a b)

/-- Matrix evaluation of `coxeterTransform Q`. -/
theorem coxeterTransform_apply {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] [IsEuclideanQuiver Q] (d : Q → ℤ) :
    coxeterTransform Q d =
      RepresentationTheory.QuiverPathInterop.coxeterMatrix Q IsEuclideanQuiver.isAcyclic *ᵥ d := by
  dsimp only [coxeterTransform]
  rw [decidableEq_eq (Classical.decEq Q) ‹DecidableEq Q›]
  exact RepresentationTheory.QuiverPathInterop.coxeterEquiv_apply Q IsEuclideanQuiver.isAcyclic d

/-- Matrix evaluation of `(coxeterTransform Q).symm`. -/
theorem coxeterTransform_symm_apply {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] [IsEuclideanQuiver Q] (d : Q → ℤ) :
    (coxeterTransform Q).symm d =
      RepresentationTheory.QuiverPathInterop.coxeterInvMatrix Q
        IsEuclideanQuiver.isAcyclic *ᵥ d := by
  dsimp only [coxeterTransform]
  rw [decidableEq_eq (Classical.decEq Q) ‹DecidableEq Q›]
  exact RepresentationTheory.QuiverPathInterop.coxeterEquiv_symm_apply Q
    IsEuclideanQuiver.isAcyclic d

private lemma eulerForm_coxeter_right {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (d e : Q → ℤ) :
    TauCeti.eulerForm Q e (coxeterTransform Q d) = -TauCeti.eulerForm Q d e := by
  classical
  rw [coxeterTransform_apply]
  exact RepresentationTheory.QuiverPathInterop.ringelEulerBilinearForm_coxeter_right Q
    IsEuclideanQuiver.isAcyclic d e

private lemma eulerForm_coxeter_invariant {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (d e : Q → ℤ) :
    TauCeti.eulerForm Q (coxeterTransform Q d) (coxeterTransform Q e) =
      TauCeti.eulerForm Q d e := by
  classical
  rw [coxeterTransform_apply, coxeterTransform_apply]
  exact RepresentationTheory.QuiverPathInterop.ringelEulerBilinearForm_coxeter_invariant Q
    IsEuclideanQuiver.isAcyclic d e

private lemma titsForm_coxeter_invariant' {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (d : Q → ℤ) :
    TauCeti.titsForm Q (coxeterTransform Q d) = TauCeti.titsForm Q d := by
  rw [TauCeti.titsForm_def, TauCeti.titsForm_def, eulerForm_coxeter_invariant]

/-- The Coxeter transformation preserves `euclideanDefect`. -/
theorem euclideanDefect_coxeterTransform {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (d : Q → ℤ) :
    euclideanDefect Q (coxeterTransform Q d) = euclideanDefect Q d := by
  rw [euclideanDefect_def, eulerForm_coxeter_right, eulerForm_right_euclideanRadical, neg_neg]

/-- The inverse Coxeter transformation preserves `euclideanDefect`. -/
theorem euclideanDefect_coxeterTransform_symm {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (d : Q → ℤ) :
    euclideanDefect Q ((coxeterTransform Q).symm d) = euclideanDefect Q d := by
  simpa using (euclideanDefect_coxeterTransform ((coxeterTransform Q).symm d)).symm

/-- The Coxeter transformation fixes the Euclidean radical vector $\delta_Q$. -/
theorem coxeterTransform_radical (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] :
    coxeterTransform Q (euclideanRadical Q) = euclideanRadical Q := by
  funext i
  have h1 := TauCeti.eulerForm_dimVector_indecProjRep Q ℚ i
    (coxeterTransform Q (euclideanRadical Q))
  have h2 := eulerForm_coxeter_right (euclideanRadical Q)
    (fun v ↦ (TauCeti.dimVector (TauCeti.indecProjRep ℚ Q i) v : ℤ))
  have h3 := eulerForm_right_euclideanRadical
    (fun v ↦ (TauCeti.dimVector (TauCeti.indecProjRep ℚ Q i) v : ℤ))
  rw [euclideanDefect_def] at h3
  have h4 := TauCeti.eulerForm_dimVector_indecProjRep Q ℚ i (euclideanRadical Q)
  linarith

private lemma coxeterTransform_symm_radical (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] :
    (coxeterTransform Q).symm (euclideanRadical Q) = euclideanRadical Q := by
  apply (coxeterTransform Q).injective
  rw [LinearEquiv.apply_symm_apply, coxeterTransform_radical]

private lemma linearEquiv_iterate_sub {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] M) (t : ℕ) (x y : M) : e^[t] (x - y) = e^[t] x - e^[t] y := by
  induction t generalizing x y with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply, iterate_succ_apply, iterate_succ_apply, map_sub, ih]

private lemma linearEquiv_iterate_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] M) (t : ℕ) (c : R) (x : M) : e^[t] (c • x) = c • e^[t] x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply, iterate_succ_apply, map_smul, ih]

private lemma linearEquiv_symm_iterate_cancel {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] M) (t : ℕ) (x : M) : (e.symm)^[t] (e^[t] x) = x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply, iterate_succ_apply', e.symm_apply_apply, ih]

private lemma fd_indec_proj_inj_eucl (k : Type (max u v w)) [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (i : Q) :
    FiniteDimensional k (indecProjModule k Q i) ∧
      FiniteDimensional k (indecInjModule k Q i) ∧
      Indecomposable (indecProjModule k Q i) ∧
      Indecomposable (indecInjModule k Q i) := by
  let E := TauCeti.quiverRepEquivalence.{max u v w, v, w, max u v w} k Q
  let G := TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q
  let r2m {R : TauCeti.QuiverRep.{max u v w, v, w, max u v w} k Q}
      {M : ModuleCat.{max u v w} (pathAlgebra k Q)}
      (hf : TauCeti.IsFinDim k Q R) (hi : Indecomposable R) (e : G.obj M ≅ R) :
      FiniteDimensional k M ∧ Indecomposable M :=
    let isoM := E.functor.mapIso e.symm ≪≫ eqToIso (congrArg (fun F ↦ E.functor.obj (F.obj M))
      (TauCeti.quiverRepEquivalence_inverse.{max u v w, v, w, max u v w} k Q).symm) ≪≫
      E.counitIso.app M
    have : Module.Finite k (E.functor.obj R) :=
      TauCeti.module_finite_quiverRepEquivalenceFunctorObj_of_isFinDim (k := k) (Q := Q) R hf
    ⟨(isoM.toLinearEquiv.restrictScalars k).finiteDimensional,
      (E.functor.indecomposable_obj_of_map_bijective hi
        ((Functor.FullyFaithful.ofFullyFaithful E.functor).map_bijective _ _)).of_iso isoM⟩
  have hP := r2m (TauCeti.isFinDim_iff.mpr fun (a : Q) ↦
      @TauCeti.finiteDimensional_indecProjRep_obj k Q _ _ i a
        (instFinitePathOfIsEuclideanQuiver (Q := Q) i a))
    (TauCeti.indecomposable_indecProjRep_of_isAcyclic IsEuclideanQuiver.isAcyclic i)
    (TauCeti.indecProjModuleIso k Q i)
  have hI := r2m (TauCeti.isFinDim_iff.mpr fun (a : Q) ↦
      @TauCeti.finiteDimensional_indecInjRep_obj k Q _ _ i a
        (instFinitePathOfIsEuclideanQuiver (Q := Q) a i))
    (TauCeti.indecomposable_indecInjRep_of_isAcyclic IsEuclideanQuiver.isAcyclic i)
    (indecInjModuleIso k Q i)
  exact ⟨hP.1, hI.1, hP.2, hI.2⟩

/-- Every vertex projective module `indecProjModule k Q i` over a Euclidean quiver is
finite-dimensional over `k`. -/
theorem finiteDimensional_indecProjModule (k : Type (max u v w)) [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (i : Q) : FiniteDimensional k (indecProjModule k Q i) :=
  (fd_indec_proj_inj_eucl.{u, v, w} k i).1

/-- Every vertex injective module `indecInjModule k Q i` over a Euclidean quiver is
finite-dimensional over `k`. -/
theorem finiteDimensional_indecInjModule (k : Type (max u v w)) [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (i : Q) : FiniteDimensional k (indecInjModule k Q i) :=
  (fd_indec_proj_inj_eucl.{u, v, w} k i).2.1

/-- Every vertex projective module `indecProjModule k Q i` over a Euclidean quiver is
indecomposable. -/
theorem indecomposable_indecProjModule (k : Type (max u v w)) [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (i : Q) : Indecomposable (indecProjModule k Q i) :=
  (fd_indec_proj_inj_eucl.{u, v, w} k i).2.2.1

/-- Every vertex injective module `indecInjModule k Q i` over a Euclidean quiver is
indecomposable. -/
theorem indecomposable_indecInjModule (k : Type (max u v w)) [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (i : Q) : Indecomposable (indecInjModule k Q i) :=
  (fd_indec_proj_inj_eucl.{u, v, w} k i).2.2.2

/-- Over a hereditary ring `Λ`, there are no nonzero morphisms from a non-projective indecomposable
module `M` to a projective module `P`. -/
theorem subsingleton_hom_of_not_projective_of_isHereditary {Λ : Type u} [Ring Λ]
    [Ring.IsHereditary Λ] {M P : ModuleCat.{u} Λ} (hiM : Indecomposable M) (hnP : ¬ Projective M)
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

/-- For a non-projective indecomposable finite-dimensional module `M`, the dimension vector of
`arTransObj k M` is given by `coxeterTransform Q (intDimVector k Q M)`. -/
theorem intDimVector_arTransObj_eq_coxeterTransform {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (M : ModuleCat.{max u v w} (pathAlgebra k Q)) [FiniteDimensional k M]
    (hiM : Indecomposable M) (hnP : ¬ Projective M) :
    intDimVector.{u, v, w} k Q (arTransObj k M) =
      coxeterTransform Q (intDimVector.{u, v, w} k Q M) := by
  let G := TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q
  funext i
  have hfdP := finiteDimensional_indecProjModule.{u, v, w} k i
  have : Subsingleton (M ⟶ indecProjModule k Q i) :=
    subsingleton_hom_of_not_projective_of_isHereditary hiM hnP
  have hGP0 : Module.finrank k (G.obj M ⟶ G.obj (indecProjModule k Q i)) = 0 :=
    (G.homLinearEquiv k M _).symm.finrank_eq.trans Module.finrank_zero_of_subsingleton
  have hExtBij : Function.Bijective (G.mapExtLinearMap k M (indecProjModule k Q i) 1) :=
    G.mapExt_bijective_of_preservesProjectiveObjects M _ 1
  have hExtEq : Module.finrank k (Ext M (indecProjModule k Q i) 1) =
      Module.finrank k (Ext (G.obj M) (G.obj (indecProjModule k Q i)) 1) :=
    (LinearEquiv.ofBijective _ hExtBij).finrank_eq
  have : FiniteDimensional k (Ext (G.obj M) (G.obj (indecProjModule k Q i)) 1) :=
    TauCeti.QuiverRep.finiteDimensional_ext_one.{max u v w, v, w, max u v w}
      (TauCeti.isFinDim_quiverRepFunctor_obj.{max u v w, v, w, max u v w} k Q M ‹_›)
      (TauCeti.isFinDim_quiverRepFunctor_obj.{max u v w, v, w, max u v w} k Q _ hfdP)
  have : FiniteDimensional k (Ext M (indecProjModule k Q i) 1) :=
    (LinearEquiv.ofBijective _ hExtBij).symm.finiteDimensional
  have hdu := (hereditaryARExtDualEquiv k M (indecProjModule k Q i)).finrank_eq
  rw [Subspace.dual_finrank_eq, hExtEq] at hdu
  have heul := TauCeti.QuiverRep.eulerForm_eq_finrank_hom_sub_finrank_ext_one.{max u v w, v, w,
      max u v w}
    (TauCeti.isFinDim_quiverRepFunctor_obj.{max u v w, v, w, max u v w} k Q M ‹_›)
    (TauCeti.isFinDim_quiverRepFunctor_obj.{max u v w, v, w, max u v w} k Q _ hfdP)
  rw [hGP0, Nat.cast_zero, zero_sub] at heul
  have hdim_lhs : intDimVector.{u, v, w} k Q (arTransObj k M) i =
      (Module.finrank k (indecProjModule k Q i ⟶ arTransObj k M) : ℤ) := by
    rw [intDimVector_apply.{u, v, w}, TauCeti.finrank_hom_indecProjModule]
  have hdim_rhs : (coxeterTransform Q (intDimVector.{u, v, w} k Q M)) i =
      -TauCeti.eulerForm Q (intDimVector.{u, v, w} k Q M)
        (intDimVector.{u, v, w} k Q (indecProjModule k Q i)) := by
    rw [intDimVector_indecProjModule_eq.{u, v, w},
      ← TauCeti.eulerForm_dimVector_indecProjRep Q k i
        (coxeterTransform Q (intDimVector.{u, v, w} k Q M)),
      eulerForm_coxeter_right]
  rw [hdim_lhs, hdim_rhs, hdu]
  have hM_eq : (fun v ↦ (TauCeti.dimVector (G.obj M) v : ℤ)) =
      intDimVector.{u, v, w} k Q M := by funext v; rfl
  have hP_eq : (fun v ↦ (TauCeti.dimVector (G.obj (indecProjModule k Q i)) v : ℤ)) =
      intDimVector.{u, v, w} k Q (indecProjModule k Q i) := by funext v; rfl
  rw [hM_eq, hP_eq] at heul
  linarith

/-- For a non-injective indecomposable finite-dimensional module `M`, the dimension vector of
`arInvTransObj k M` is given by `(coxeterTransform Q).symm (intDimVector k Q M)`. -/
theorem intDimVector_arInvTransObj_eq_coxeterTransform_symm {k : Type (max u v w)} [Field k]
    {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q] (M : ModuleCat.{max u v w} (pathAlgebra k Q)) [FiniteDimensional k M]
    (hiM : Indecomposable M) (hnI : ¬ Injective M) :
    intDimVector.{u, v, w} k Q (arInvTransObj k M) =
      (coxeterTransform Q).symm (intDimVector.{u, v, w} k Q M) := by
  let M' := arInvTransObj k M
  have hiM' : Indecomposable M' := (indecomposable_arInvTransObj_iff k M hiM).mpr hnI
  obtain ⟨e⟩ := nonempty_iso_arTransObj_arInvTransObj k M hiM hnI
  have hnP' : ¬ Projective M' := fun hp ↦
    hiM.1 (((isZero_arTransObj_iff k M').mpr hp).of_iso e.symm)
  have hτ := intDimVector_arTransObj_eq_coxeterTransform.{u, v, w} M' hiM' hnP'
  rw [intDimVector_eq_of_iso.{u, v, w} e] at hτ
  exact (coxeterTransform Q).eq_symm_apply.mpr hτ.symm

private lemma exists_iso_indecProjRep_of_indec {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Finite Q] (hQ : TauCeti.Quiver.IsAcyclic Q)
    (M : TauCeti.QuiverRep.{max u v w, v, w, max u v w} k Q)
    (hfin : TauCeti.IsFinDim k Q M) (hM : Indecomposable M) [Projective M] :
    ∃ i : Q, Nonempty (M ≅ TauCeti.indecProjRep k Q i) := by
  classical
  obtain ⟨i, f, hf⟩ := TauCeti.exists_epi_simpleRep_of_isFinDim hQ M hfin hM.1
  let S := TauCeti.simpleRep.{max u v w, v, w} k Q i
  let P := TauCeti.indecProjRep.{max u v w, v, w} k Q i
  let π : P ⟶ S := TauCeti.indecProjRepHom i S (TauCeti.simpleRepGenerator k i)
  have hπ_app (b : Q) : Epi (π.app ((Paths.of Q).obj b)) :=
    (ModuleCat.epi_iff_surjective _).mpr fun y ↦ by
      by_cases hb : b = i
      · subst b
        obtain ⟨c, hc⟩ := TauCeti.exists_eq_smul_simpleRepGenerator (x := y)
        refine ⟨c • TauCeti.indecProjRepBasis k i i _root_.Quiver.Path.nil, ?_⟩
        have hsmul :
            (π.app ((Paths.of Q).obj i))
                (c • TauCeti.indecProjRepBasis k i i _root_.Quiver.Path.nil) =
              c • (π.app ((Paths.of Q).obj i))
                (TauCeti.indecProjRepBasis k i i _root_.Quiver.Path.nil) :=
          map_smul _ c _
        rw [hsmul, TauCeti.indecProjRepHom_app_nil, hc]
      · have hzero : IsZero (S.obj ((Paths.of Q).obj b)) :=
          TauCeti.isZero_simpleRep_obj (k := k) (Q := Q) hb
        exact ⟨0, (ModuleCat.subsingleton_of_isZero hzero).elim _ _⟩
  have hπ : Epi π := (NatTrans.epi_iff_epi_app π).mpr hπ_app
  let g : M ⟶ P := Projective.factorThru f π
  have hg : g ≫ π = f := Projective.factorThru_comp f π
  have hf_surj : Function.Surjective (f.app ((Paths.of Q).obj i)) :=
    (ModuleCat.epi_iff_surjective _).mp ((NatTrans.epi_iff_epi_app f).mp hf _)
  obtain ⟨x, hx⟩ := hf_surj (TauCeti.simpleRepGenerator k i)
  obtain ⟨c, hc⟩ := TauCeti.exists_eq_smul_indecProjRepBasis_nil k i (fun p ↦ hQ.eq_nil p)
    (g.app ((Paths.of Q).obj i) x)
  have hc1 : c = 1 := by
    have h1 := congrArg (fun φ : M ⟶ S ↦ φ.app ((Paths.of Q).obj i) x) hg
    change (π.app ((Paths.of Q).obj i)) (g.app ((Paths.of Q).obj i) x) =
      (f.app ((Paths.of Q).obj i)) x at h1
    have hsmul :
        (π.app ((Paths.of Q).obj i))
            (c • TauCeti.indecProjRepBasis k i i _root_.Quiver.Path.nil) =
          c • (π.app ((Paths.of Q).obj i))
            (TauCeti.indecProjRepBasis k i i _root_.Quiver.Path.nil) :=
      map_smul _ c _
    rw [hc, hsmul, TauCeti.indecProjRepHom_app_nil, hx] at h1
    have hsub : (c - 1) • TauCeti.simpleRepGenerator k i = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right
      (TauCeti.simpleRepGenerator_ne_zero (k := k) i))
  have hnil : g.app ((Paths.of Q).obj i) x =
      TauCeti.indecProjRepBasis k i i _root_.Quiver.Path.nil := by
    rw [hc, hc1, one_smul]
  have hsplit : IsSplitEpi g :=
    TauCeti.isSplitEpi_of_app_eq_indecProjRepBasis_nil k g hnil
  let s : P ⟶ M := section_ g
  have hsg : s ≫ g = 𝟙 P := IsSplitEpi.id g
  rcases (TauCeti.indecomposable_iff_idempotent_eq_zero_or_id.mp hM).2 (g ≫ s)
      (by simp [reassoc_of% hsg]) with hz | hid
  · exfalso
    apply TauCeti.not_isZero_indecProjRep (k := k) (Q := Q) i
    rw [IsZero.iff_id_eq_zero]
    calc
      𝟙 P = s ≫ g := hsg.symm
      _ = (s ≫ g) ≫ (s ≫ g) := by rw [hsg, Category.id_comp]
      _ = s ≫ (g ≫ s) ≫ g := by simp only [Category.assoc]
      _ = 0 := by rw [hz, zero_comp, comp_zero]
  · exact ⟨i, ⟨⟨g, s, hid, hsg⟩⟩⟩

private lemma exists_iso_indecInjRep_of_indec {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Finite Q] (hQ : TauCeti.Quiver.IsAcyclic Q)
    (M : TauCeti.QuiverRep.{max u v w, v, w, max u v w} k Q)
    (hM : Indecomposable M) [Injective M] :
    ∃ i : Q, Nonempty (M ≅ TauCeti.indecInjRep k Q i) := by
  classical
  obtain ⟨i, f, hf⟩ := TauCeti.exists_mono_simpleRep_of_not_isZero hQ hM.1
  let S := TauCeti.simpleRep.{max u v w, v, w} k Q i
  let I := TauCeti.indecInjRep.{max u v w, v, w} k Q i
  let ι : S ⟶ I := TauCeti.indecInjRepHom i S (TauCeti.simpleRepSelfEquiv k i).toLinearMap
  have hι_app (b : Q) : Mono (ι.app ((Paths.of Q).obj b)) :=
    (ModuleCat.mono_iff_injective _).mpr fun x y hxy ↦ by
      by_cases hb : b = i
      · subst b
        apply (TauCeti.simpleRepSelfEquiv k i).injective
        have heval (z : S.obj ((Paths.of Q).obj i)) :
            (ι.app ((Paths.of Q).obj i)).hom z (_root_.Quiver.Path.nil : _root_.Quiver.Path i i) =
              TauCeti.simpleRepSelfEquiv k i z := by
          rw [TauCeti.indecInjRepHom_app_apply]
          change TauCeti.simpleRepSelfEquiv k i
            ((S.map (𝟙 ((Paths.of Q).obj i))) z) = _
          rw [S.map_id]; rfl
        rw [← heval x, ← heval y, hxy]
      · exact (ModuleCat.subsingleton_of_isZero
          (TauCeti.isZero_simpleRep_obj (k := k) (Q := Q) hb)).elim _ _
  have hι : Mono ι := (NatTrans.mono_iff_mono_app ι).mpr hι_app
  let g : I ⟶ M := Injective.factorThru f ι
  have hg : ι ≫ g = f := Injective.comp_factorThru f ι
  have hf_inj : Function.Injective (f.app ((Paths.of Q).obj i)).hom :=
    (ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app f).mp hf _)
  have hι_gen (p : _root_.Quiver.Path i i) :
      (ι.app ((Paths.of Q).obj i)).hom (TauCeti.simpleRepGenerator k i) p = 1 := by
    rw [hQ.eq_nil p, TauCeti.indecInjRepHom_app_apply]
    change TauCeti.simpleRepSelfEquiv k i ((S.map (𝟙 ((Paths.of Q).obj i))) _) = 1
    rw [S.map_id]; exact TauCeti.simpleRepSelfEquiv_apply_generator k i
  have hginj : Function.Injective (g.app ((Paths.of Q).obj i)) :=
    (injective_iff_map_eq_zero _).mpr fun v hv ↦ by
      have hv_eq : v = v _root_.Quiver.Path.nil •
          (ι.app ((Paths.of Q).obj i)).hom (TauCeti.simpleRepGenerator k i) := by
        funext (p : _root_.Quiver.Path i i)
        change v p = v _root_.Quiver.Path.nil *
          (ι.app ((Paths.of Q).obj i)).hom (TauCeti.simpleRepGenerator k i) p
        rw [hQ.eq_nil p, hι_gen _root_.Quiver.Path.nil, mul_one]; rfl
      have hv0 : v _root_.Quiver.Path.nil •
          (f.app ((Paths.of Q).obj i)).hom (TauCeti.simpleRepGenerator k i) = 0 := by
        calc
          v _root_.Quiver.Path.nil •
              (f.app ((Paths.of Q).obj i)).hom (TauCeti.simpleRepGenerator k i)
            = v _root_.Quiver.Path.nil •
                (g.app ((Paths.of Q).obj i)).hom
                  ((ι.app ((Paths.of Q).obj i)).hom (TauCeti.simpleRepGenerator k i)) := by
              rw [← hg]; rfl
          _ = (g.app ((Paths.of Q).obj i)).hom (v _root_.Quiver.Path.nil •
                (ι.app ((Paths.of Q).obj i)).hom (TauCeti.simpleRepGenerator k i)) :=
              ((g.app ((Paths.of Q).obj i)).hom.map_smul _ _).symm
          _ = (g.app ((Paths.of Q).obj i)).hom v := by rw [← hv_eq]
          _ = 0 := hv
      have hfgen : (f.app ((Paths.of Q).obj i)).hom (TauCeti.simpleRepGenerator k i) ≠ 0 :=
        fun h0 ↦ TauCeti.simpleRepGenerator_ne_zero (k := k) i
          (hf_inj (h0.trans (map_zero _).symm))
      have hnil0 : v _root_.Quiver.Path.nil = 0 := (smul_eq_zero.mp hv0).resolve_right hfgen
      rw [hv_eq, hnil0, zero_smul]
  have hsplit : IsSplitMono g :=
    TauCeti.isSplitMono_of_indecInjRep_app_injective (i := i) (X := M) g hginj
  let r : M ⟶ I := retraction g
  have hgr : g ≫ r = 𝟙 I := IsSplitMono.id g
  rcases (TauCeti.indecomposable_iff_idempotent_eq_zero_or_id.mp hM).2 (r ≫ g)
      (by simp [reassoc_of% hgr]) with hz | hid
  · exfalso
    apply TauCeti.not_isZero_indecInjRep (k := k) (Q := Q) i
    rw [IsZero.iff_id_eq_zero]
    calc
      𝟙 I = g ≫ r := hgr.symm
      _ = (g ≫ r) ≫ (g ≫ r) := by rw [hgr, Category.id_comp]
      _ = g ≫ (r ≫ g) ≫ r := by simp only [Category.assoc]
      _ = 0 := by rw [hz, zero_comp, comp_zero]
  · exact ⟨i, ⟨⟨r, g, hid, hgr⟩⟩⟩

private lemma exists_iso_indecProjModule_of_indec {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (M : ModuleCat.{max u v w} (pathAlgebra k Q)) [FiniteDimensional k M]
    (hiM : Indecomposable M) [Projective M] :
    ∃ i : Q, Nonempty (M ≅ indecProjModule k Q i) := by
  let G := TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q
  have : Projective (G.obj M) := (G.asEquivalence.map_projective_iff M).mpr ‹_›
  obtain ⟨i, ⟨e⟩⟩ :=
    exists_iso_indecProjRep_of_indec.{u, v, w} IsEuclideanQuiver.isAcyclic (G.obj M)
      (TauCeti.isFinDim_quiverRepFunctor_obj.{max u v w, v, w, max u v w} k Q M inferInstance)
      (G.indecomposable_obj_of_map_bijective hiM
        ((Functor.FullyFaithful.ofFullyFaithful G).map_bijective _ _))
  exact ⟨i, ⟨G.preimageIso (e ≪≫ (TauCeti.indecProjModuleIso k Q i).symm)⟩⟩

private lemma exists_iso_indecInjModule_of_indec {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (M : ModuleCat.{max u v w} (pathAlgebra k Q))
    (hiM : Indecomposable M) [Injective M] :
    ∃ i : Q, Nonempty (M ≅ indecInjModule k Q i) := by
  let G := TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q
  have : Injective (G.obj M) := (G.asEquivalence.map_injective_iff M).mpr ‹_›
  obtain ⟨i, ⟨e⟩⟩ :=
    exists_iso_indecInjRep_of_indec.{u, v, w} IsEuclideanQuiver.isAcyclic (G.obj M)
      (G.indecomposable_obj_of_map_bijective hiM
        ((Functor.FullyFaithful.ofFullyFaithful G).map_bijective _ _))
  exact ⟨i, ⟨G.preimageIso (e ≪≫ (indecInjModuleIso k Q i).symm)⟩⟩

/-- Every indecomposable finite-dimensional projective module has strictly negative Euclidean
defect. -/
theorem euclideanDefect_neg_of_indecomposable_projective {k : Type (max u v w)} [Field k]
    {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q] (M : ModuleCat.{max u v w} (pathAlgebra k Q)) [FiniteDimensional k M]
    (hiM : Indecomposable M) [Projective M] :
    euclideanDefect Q (intDimVector.{u, v, w} k Q M) < 0 := by
  obtain ⟨i, ⟨e⟩⟩ := exists_iso_indecProjModule_of_indec.{u, v, w} M hiM
  rw [euclideanDefect_intDimVector_eq_of_iso.{u, v, w} e,
    euclideanDefect_intDimVector_indecProjModule.{u, v, w}]
  exact neg_lt_zero.mpr (euclideanRadical_pos i)

/-- Every indecomposable injective module has strictly positive Euclidean defect. -/
theorem euclideanDefect_pos_of_indecomposable_injective {k : Type (max u v w)} [Field k]
    {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q] (M : ModuleCat.{max u v w} (pathAlgebra k Q))
    (hiM : Indecomposable M) [Injective M] :
    0 < euclideanDefect Q (intDimVector.{u, v, w} k Q M) := by
  obtain ⟨i, ⟨e⟩⟩ := exists_iso_indecInjModule_of_indec.{u, v, w} M hiM
  rw [euclideanDefect_intDimVector_eq_of_iso.{u, v, w} e,
    euclideanDefect_intDimVector_indecInjModule.{u, v, w}]
  exact euclideanRadical_pos i

private lemma sum_deleteVertex_eucl {Q : Type v} [Fintype Q] [DecidableEq Q] (v : Q) (f : Q → ℤ)
    (hfv : f v = 0) : (∑ u : DeleteVertex Q v, f u.1) = ∑ a : Q, f a := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a : Q ↦ a ≠ v) f]
  have h2 : (∑ u : {a : Q // ¬ a ≠ v}, f u.1) = 0 := Finset.sum_eq_zero fun u _ ↦ by
    rw [Classical.not_not.mp u.2, hfv]
  change (∑ u : DeleteVertex Q v, f u.1) = (∑ u : DeleteVertex Q v, f u.1) + _
  rw [h2, add_zero]

private lemma titsForm_deleteVertex_restrict {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] (v : Q) (d : Q → ℤ) (hdv : d v = 0) :
    TauCeti.titsForm (DeleteVertex Q v) (fun u ↦ d u.1) = TauCeti.titsForm Q d := by
  rw [TauCeti.titsForm_def, TauCeti.titsForm_def, TauCeti.eulerForm_eq_sum_card,
    TauCeti.eulerForm_eq_sum_card]
  congr 1
  · exact sum_deleteVertex_eucl v (fun a ↦ d a * d a) (by simp [hdv])
  · refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans
      (sum_deleteVertex_eucl v (fun a ↦ ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * (d a * d b))
        (by simp [hdv]))
    exact sum_deleteVertex_eucl v (fun b ↦ (Fintype.card (a.1 ⟶ b) : ℤ) * (d a.1 * d b))
      (by simp [hdv])

private lemma titsForm_sub_smul_radical {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] (d : Q → ℤ) (a : ℤ) :
    TauCeti.titsForm Q (d - a • euclideanRadical Q) = TauCeti.titsForm Q d := by
  rw [TauCeti.titsForm_sub, QuadraticMap.map_smul, titsForm_euclideanRadical, smul_zero, add_zero,
    TauCeti.titsPolarForm_comm, LinearMap.map_smul₂, titsPolarForm_euclideanRadical, smul_zero,
    sub_zero]

private lemma exists_coxeter_pow_mod_radical (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] :
    ∃ (m : ℕ) (c : ℤ), 0 < m ∧ c ≠ 0 ∧
      ∀ d : Q → ℤ, (coxeterTransform Q)^[m] d =
        d + (c * euclideanDefect Q d) • euclideanRadical Q := by
  classical
  let Φ := coxeterTransform Q
  let δ := euclideanRadical Q
  let i₀ := euclideanBaseVertex Q
  let r : Q → ℕ → (DeleteVertex Q i₀ → ℤ) := fun v n u ↦
    ((Φ^[n] (Pi.single v (1 : ℤ))) - ((Φ^[n] (Pi.single v (1 : ℤ))) i₀) • δ) u.1
  have htits_inv (t : ℕ) (w : Q → ℤ) : TauCeti.titsForm Q (Φ^[t] w) = TauCeti.titsForm Q w := by
    induction t with
    | zero => rfl
    | succ t ih => rw [iterate_succ_apply', titsForm_coxeter_invariant', ih]
  have hr_tits (v : Q) (n : ℕ) :
      TauCeti.titsForm (DeleteVertex Q i₀) (r v n) = TauCeti.titsForm Q (Pi.single v (1 : ℤ)) := by
    let x := Φ^[n] (Pi.single v (1 : ℤ))
    have hx₀ : (x - (x i₀) • δ) i₀ = 0 := by simp [δ, i₀, euclideanRadical_baseVertex]
    change TauCeti.titsForm (DeleteVertex Q i₀) (fun u ↦ (x - (x i₀) • δ) u.1) = _
    rw [titsForm_deleteVertex_restrict i₀ _ hx₀, titsForm_sub_smul_radical, htits_inv n _]
  have hpd := posDef_titsForm_deleteVertex (Q := Q) i₀
  let S (v : Q) := {x : DeleteVertex Q i₀ → ℤ |
    TauCeti.titsForm (DeleteVertex Q i₀) x ≤ TauCeti.titsForm Q (Pi.single v (1 : ℤ))}
  have (v : Q) : Finite (S v) :=
    (hpd.finite_setOf_apply_le (TauCeti.titsForm Q (Pi.single v (1 : ℤ)))).to_subtype
  obtain ⟨a', b', hab', hfab⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n v ↦ (⟨r v n, le_of_eq (hr_tits v n)⟩ : S v))
  obtain ⟨a, b, hab, hr_eq⟩ : ∃ a b : ℕ, a < b ∧ ∀ v : Q, r v a = r v b := by
    rcases lt_or_gt_of_ne hab' with h | h
    · exact ⟨a', b', h, fun v ↦ congrArg Subtype.val (congrFun hfab v)⟩
    · exact ⟨b', a', h, fun v ↦ (congrArg Subtype.val (congrFun hfab v)).symm⟩
  let m := b - a
  have hm_pos : 0 < m := Nat.sub_pos_of_lt hab
  have hba : a + m = b := Nat.add_sub_cancel' (le_of_lt hab)
  have hΦ_inv_rad : ∀ n : ℕ, (Φ.symm)^[n] δ = δ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', ih, coxeterTransform_symm_radical]
  have h_basis (v : Q) :
      Φ^[m] (Pi.single v (1 : ℤ)) = Pi.single v (1 : ℤ) +
        ((Φ^[b] (Pi.single v (1 : ℤ))) i₀ - (Φ^[a] (Pi.single v (1 : ℤ))) i₀) • δ := by
    have hdiff : Φ^[b] (Pi.single v (1 : ℤ)) - Φ^[a] (Pi.single v (1 : ℤ)) =
        ((Φ^[b] (Pi.single v (1 : ℤ))) i₀ - (Φ^[a] (Pi.single v (1 : ℤ))) i₀) • δ := by
      funext u; by_cases hu : u = i₀
      · subst hu; simp [δ, i₀, euclideanRadical_baseVertex]
      · have hru := congrFun (hr_eq v) ⟨u, hu⟩
        dsimp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hru ⊢; linarith
    have happ := congrArg ((Φ.symm)^[a]) hdiff
    conv_lhs at happ =>
      rw [linearEquiv_iterate_sub Φ.symm a, ← hba, iterate_add_apply Φ a m,
        linearEquiv_symm_iterate_cancel Φ a _, linearEquiv_symm_iterate_cancel Φ a _]
    rw [linearEquiv_iterate_smul Φ.symm a, hΦ_inv_rad a] at happ
    exact sub_eq_iff_eq_add'.mp happ
  let φ : (Q → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun d ↦ ∑ v : Q, d v *
        ((Φ^[b] (Pi.single v (1 : ℤ))) i₀ - (Φ^[a] (Pi.single v (1 : ℤ))) i₀)
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun s d ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] }
  have hΦm (d : Q → ℤ) : Φ^[m] d = d + φ d • δ := by
    have hd : d = ∑ v : Q, d v • Pi.single v (1 : ℤ) := by ext u; simp [Pi.single_apply]
    conv_lhs => rw [hd]
    have hlin : ∀ (t : ℕ) (x : Q → ℤ), Φ^[t] x = (Φ.toLinearMap ^ t) x := fun t x ↦ by
      induction t generalizing x with
      | zero => rfl
      | succ t ih => rw [iterate_succ_apply', pow_succ', mul_apply_eq_comp, ih]; rfl
    rw [hlin m, map_sum]
    conv_lhs => arg 2; ext v; rw [map_smul, ← hlin m, h_basis v, smul_add, smul_smul]
    rw [Finset.sum_add_distrib, ← hd, ← Finset.sum_smul]; rfl
  have heul_pow (t : ℕ) (x y : Q → ℤ) :
      TauCeti.eulerForm Q (Φ^[t] x) (Φ^[t] y) = TauCeti.eulerForm Q x y := by
    induction t with
    | zero => rfl
    | succ t ih => rw [iterate_succ_apply', iterate_succ_apply', eulerForm_coxeter_invariant, ih]
  have hcross (x y : Q → ℤ) : φ x * euclideanDefect Q y = φ y * euclideanDefect Q x := by
    have he := heul_pow m x y
    rw [hΦm x, hΦm y] at he
    dsimp only [δ] at he
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ← euclideanDefect_def, euclideanDefect_radical, eulerForm_right_euclideanRadical] at he
    linarith
  let k₀ : Type (max v w) := ULift.{max v w} ℚ
  let P₀ := indecProjModule k₀ Q i₀
  let v₀ : Q → ℤ := intDimVector.{0, v, w} k₀ Q P₀
  have hv₀_def : euclideanDefect Q v₀ = -1 := by
    rw [show v₀ = intDimVector.{0, v, w} k₀ Q (indecProjModule k₀ Q i₀) from rfl,
      euclideanDefect_intDimVector_indecProjModule.{0, v, w}, euclideanRadical_baseVertex]
  let c : ℤ := -φ v₀
  have hΦm_c (d : Q → ℤ) : Φ^[m] d = d + (c * euclideanDefect Q d) • δ := by
    have h1 := hcross d v₀; rw [hv₀_def] at h1
    rw [hΦm d, show φ d = c * euclideanDefect Q d by linarith]
  have hc_ne0 : c ≠ 0 := by
    intro hc0
    have hfix : ∀ d : Q → ℤ, Φ^[m] d = d :=
      fun d ↦ by rw [hΦm_c, hc0, zero_mul, zero_smul, add_zero]
    let w₀ : Q → ℤ := ∑ j ∈ Finset.range m, Φ^[j] v₀
    have hΦw : Φ w₀ = w₀ := by
      dsimp only [w₀]; rw [map_sum]
      have hs1 : (∑ j ∈ Finset.range m, Φ (Φ^[j] v₀)) = ∑ j ∈ Finset.range m, Φ^[j + 1] v₀ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [iterate_succ_apply']
      have h1 := Finset.sum_range_succ (fun j ↦ Φ^[j] v₀) m
      have h2 := Finset.sum_range_succ' (fun j ↦ Φ^[j] v₀) m
      rw [iterate_zero_apply] at h2
      rw [hfix v₀] at h1
      rw [hs1, ← sub_eq_iff_eq_add.mpr (h1.symm.trans h2), add_sub_cancel_right]
    have htits0 : TauCeti.titsForm Q w₀ = 0 := by
      have h0 := eulerForm_coxeter_right w₀ w₀
      rw [hΦw, ← TauCeti.titsForm_def] at h0; linarith
    have hw_sub : w₀ - w₀ i₀ • δ = 0 := by
      have hsub_tits : TauCeti.titsForm (DeleteVertex Q i₀)
          (fun u ↦ (w₀ - w₀ i₀ • δ) u.1) = 0 := by
        rw [titsForm_deleteVertex_restrict i₀ _ (by simp [δ, i₀, euclideanRadical_baseVertex]),
          titsForm_sub_smul_radical, htits0]
      have hsub_zero : ∀ u : DeleteVertex Q i₀, (w₀ - w₀ i₀ • δ) u.1 = 0 := fun u ↦ by
        by_contra hu
        have hpos := hpd (fun u ↦ (w₀ - w₀ i₀ • δ) u.1) fun h0 ↦ hu (congrFun h0 u)
        omega
      funext u; by_cases hu : u = i₀
      · subst hu; simp [δ, i₀, euclideanRadical_baseVertex]
      · exact hsub_zero ⟨u, hu⟩
    have hdef0 : euclideanDefect Q w₀ = 0 := by
      rw [sub_eq_zero.mp hw_sub, euclideanDefect_smul, euclideanDefect_radical, mul_zero]
    have hterm (j : ℕ) : TauCeti.eulerForm Q δ (Φ^[j] v₀) = -1 := by
      rw [← euclideanDefect_def]
      induction j with
      | zero => exact hv₀_def
      | succ j ih => rw [iterate_succ_apply', euclideanDefect_coxeterTransform, ih]
    have hdefm : euclideanDefect Q w₀ = -(m : ℤ) := by
      dsimp only [w₀]; rw [euclideanDefect_def, map_sum]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_range,
        smul_neg, nsmul_eq_mul, mul_one]
    rw [hdefm] at hdef0; omega
  exact ⟨m, c, hm_pos, hc_ne0, hΦm_c⟩

/-- Multiple-period Coxeter iteration formula forward modulo `euclideanRadical`. -/
theorem coxeterTransform_mul_pow_eq_add {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] {m : ℕ} {c : ℤ}
    (hm : ∀ x : Q → ℤ,
      (coxeterTransform Q)^[m] x = x + (c * euclideanDefect Q x) • euclideanRadical Q)
    (d : Q → ℤ) (r : ℕ) :
    (coxeterTransform Q)^[r * m] d =
      d + ((r : ℤ) * (c * euclideanDefect Q d)) • euclideanRadical Q := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, add_comm (r * m) m, iterate_add_apply, hm, ih]
    have hdef : euclideanDefect Q
        (d + ((r : ℤ) * (c * euclideanDefect Q d)) • euclideanRadical Q) =
        euclideanDefect Q d := by
      rw [euclideanDefect_add, euclideanDefect_smul, euclideanDefect_radical, mul_zero, add_zero]
    rw [hdef]; ext u; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- Multiple-period inverse Coxeter iteration formula modulo `euclideanRadical`. -/
theorem coxeterTransform_symm_mul_pow_eq_sub {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] {m : ℕ} {c : ℤ}
    (hm : ∀ x : Q → ℤ,
      (coxeterTransform Q)^[m] x = x + (c * euclideanDefect Q x) • euclideanRadical Q)
    (d : Q → ℤ) (r : ℕ) :
    ((coxeterTransform Q).symm)^[r * m] d =
      d - ((r : ℤ) * (c * euclideanDefect Q d)) • euclideanRadical Q := by
  have hr (t : ℕ) (a : ℤ) :
      (coxeterTransform Q)^[t] (a • euclideanRadical Q) = a • euclideanRadical Q := by
    induction t with
    | zero => rfl
    | succ t ih => rw [iterate_succ_apply', ih, map_smul, coxeterTransform_radical]
  have hfwd : (coxeterTransform Q)^[r * m]
      (d - ((r : ℤ) * (c * euclideanDefect Q d)) • euclideanRadical Q) = d := by
    rw [linearEquiv_iterate_sub (coxeterTransform Q), hr, coxeterTransform_mul_pow_eq_add hm]
    abel
  calc
    ((coxeterTransform Q).symm)^[r * m] d
      = ((coxeterTransform Q).symm)^[r * m] ((coxeterTransform Q)^[r * m]
          (d - ((r : ℤ) * (c * euclideanDefect Q d)) • euclideanRadical Q)) :=
        congrArg (((coxeterTransform Q).symm)^[r * m]) hfwd.symm
    _ = d - ((r : ℤ) * (c * euclideanDefect Q d)) • euclideanRadical Q :=
      linearEquiv_symm_iterate_cancel (coxeterTransform Q) _ _

/-- Periodicity of the Coxeter transformation modulo `euclideanRadical`: there exist `m > 0` and
`c > 0` such that $\Phi_Q^m(d) = d + c\,\partial_Q(d)\,\delta_Q$ for every $d \in \mathbb{Z}^{Q_0}$.
-/
theorem coxeterTransform_pow_eq_add_smul_radical (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] :
    ∃ (m : ℕ) (c : ℤ), 0 < m ∧ 0 < c ∧
      ∀ d : Q → ℤ, (coxeterTransform Q)^[m] d =
        d + (c * euclideanDefect Q d) • euclideanRadical Q := by
  obtain ⟨m, c, hm_pos, hc_ne0, hΦm_c⟩ := exists_coxeter_pow_mod_radical Q
  refine ⟨m, c, hm_pos, ?_, hΦm_c⟩
  by_contra hle
  have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hle) hc_ne0
  let i₀ := euclideanBaseVertex Q
  let k₀ : Type (max v w) := ULift.{max v w} ℚ
  let P₀ := indecProjModule k₀ Q i₀
  let v₀ : Q → ℤ := intDimVector.{0, v, w} k₀ Q P₀
  have hv₀_def : euclideanDefect Q v₀ = -1 := by
    rw [show v₀ = intDimVector.{0, v, w} k₀ Q (indecProjModule k₀ Q i₀) from rfl,
      euclideanDefect_intDimVector_indecProjModule.{0, v, w}, euclideanRadical_baseVertex]
  have hP₀_fd : FiniteDimensional k₀ P₀ := finiteDimensional_indecProjModule.{0, v, w} k₀ i₀
  have hP₀_ind : Indecomposable P₀ := indecomposable_indecProjModule.{0, v, w} k₀ i₀
  have hstep : ∀ n : ℕ,
      Indecomposable ((arInvTransObj k₀)^[n] P₀) ∧
        intDimVector.{0, v, w} k₀ Q ((arInvTransObj k₀)^[n] P₀) =
          ((coxeterTransform Q).symm)^[n] v₀ ∧
        euclideanDefect Q (intDimVector.{0, v, w} k₀ Q ((arInvTransObj k₀)^[n] P₀)) = -1 := by
    intro n
    induction n with
    | zero => exact ⟨hP₀_ind, rfl, hv₀_def⟩
    | succ n ih =>
      obtain ⟨hi_n, hdim_n, hdef_n⟩ := ih
      have : FiniteDimensional k₀ ((arInvTransObj k₀)^[n] P₀) :=
        finiteDimensional_iterate_arInvTransObj k₀ n P₀
      have hnI : ¬ Injective ((arInvTransObj k₀)^[n] P₀) := fun hI ↦ by
        have hpos :=
          euclideanDefect_pos_of_indecomposable_injective.{0, v, w}
            ((arInvTransObj k₀)^[n] P₀) hi_n
        omega
      rw [iterate_succ_apply']
      exact ⟨(indecomposable_arInvTransObj_iff k₀ _ hi_n).mpr hnI,
        by rw [intDimVector_arInvTransObj_eq_coxeterTransform_symm.{0, v, w} _ hi_n hnI, hdim_n,
          iterate_succ_apply'],
        by rw [intDimVector_arInvTransObj_eq_coxeterTransform_symm.{0, v, w} _ hi_n hnI,
          euclideanDefect_coxeterTransform_symm, hdef_n]⟩
  let t := (v₀ i₀).toNat + 1
  have hnonneg_t := intDimVector_nonneg.{0, v, w} ((arInvTransObj k₀)^[t * m] P₀) i₀
  rw [(hstep (t * m)).2.1, coxeterTransform_symm_mul_pow_eq_sub hΦm_c v₀ t, hv₀_def] at hnonneg_t
  dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, i₀] at hnonneg_t
  rw [euclideanRadical_baseVertex, mul_one] at hnonneg_t
  have h0 : 0 ≤ v₀ i₀ := intDimVector_nonneg.{0, v, w} P₀ i₀
  have ht_gt : v₀ i₀ < (t : ℤ) := by dsimp only [t]; omega
  nlinarith

end CoxeterAction

end PaperLib.RepresentationTheory.Quiver
