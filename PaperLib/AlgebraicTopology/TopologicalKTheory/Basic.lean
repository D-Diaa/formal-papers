module

public import PaperLib.Topology.ComplexProjectiveSpace.Projectivization
public import PaperLib.Topology.VectorBundle.SectionModule
public import Mathlib.Algebra.DualNumber
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Dual
public import TauCeti.Topology.VectorBundle.FiniteRank.Monoidal
public import TauCeti.Topology.VectorBundle.FiniteRank.Pullback
public import TauCeti.Topology.VectorBundle.FiniteRank.Tensor

import TauCeti.Topology.VectorBundle.FiniteRank.Complement

/-!
# Topological Complex $K$-Theory of Finite-Rank Vector Bundles

This module constructs the topological complex Grothendieck ring `PaperLib.TopKZero B` of a
topological space `B` as the split Grothendieck ring `TauCeti.SplitK0 (FiniteRankBundleCore ℂ B)`,
together with its rank augmentation over nonempty bases (and vanishing of $K^0(\varnothing)$ over
empty bases), contravariant pullback functoriality, dual involution, line-bundle invertibility,
stable triviality criterion over compact normal bases, abstract first Chern class parity calculus,
and concrete line-bundle and dual-number models over complex projective spaces
`TauCeti.ComplexProjectiveSpace n`.

## Main declarations

- `PaperLib.instEssentiallySmallFiniteRankBundleCore`: essential smallness of
  `FiniteRankBundleCore 𝕜 B` in universe `max u v`.
- `PaperLib.FiniteRankBundleCore.pullback_tensorObj`,
  `PaperLib.FiniteRankBundleCore.dualTensorIso`,
  `PaperLib.FiniteRankBundleCore.tensorDualIsoTrivialOfRankEqOne`: bundle-level pullback/duality
  tensor compatibilities and rank-one evaluation pairing.
- `PaperLib.TopKZero`, `PaperLib.TopKZero.of`, `PaperLib.TopKZero.rankHom`,
  `PaperLib.TopKZero.pullbackHom`, `PaperLib.TopKZero.dualHom`,
  `PaperLib.TopKZero.nontrivial_topKZero_iff`: topological complex $K^0(B)$ ring, class map, rank
  augmentation, contravariant pullback, dual involution, and empty/nonempty dichotomy.
- `PaperLib.FiniteRankBundleCore.IsStablyTrivial`,
  `PaperLib.TopKZero.isStablyTrivial_iff_of_eq_natCast`: stable triviality and its $K^0$-ring
  characterization over compact normal spaces.
- `PaperLib.IsFirstChernHom`, `PaperLib.IsFirstChernHom.two_dvd_of_one_add_mul_eq`,
  `PaperLib.IsFirstChernHom.two_dvd_of_eq_dual_mul`: axiomatic first Chern class derivation
  calculus and parity extraction theorems.
- `PaperLib.ComplexProjectiveSpace.tautologicalLineCore`,
  `PaperLib.ComplexProjectiveSpace.hyperplaneLineCore`,
  `PaperLib.instIsFirstChernHomDualNumber`,
  `PaperLib.not_isFirstChernHom_idDual`: canonical rank-one bundle cores over $\mathbb{CP}^n$ and
  dual-number Chern class model.
-/

noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory VectorBundleCore
open scoped Kronecker

namespace PaperLib

open TauCeti

universe u v w z

/-! ### 1. Essential smallness and bundle-level tensor/dual/pullback isomorphisms -/

/-- `FiniteRankBundleCore 𝕜 B` is essentially small in universe `max u v`, since both its carrier
type and morphism types live in `Type (max u v)`. -/
public instance instEssentiallySmallFiniteRankBundleCore {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    {B : Type u} [TopologicalSpace B] :
    EssentiallySmall.{max u v} (FiniteRankBundleCore 𝕜 B) :=
  essentiallySmall_of_small_of_locallySmall (FiniteRankBundleCore 𝕜 B)

namespace FiniteRankBundleCore

open TauCeti.FiniteRankBundleCore

section PullbackAndTrivial

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
  {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pulling back finite-rank cores along a continuous map commutes strictly with the monoidal
tensor product `A ⊗ D`. -/
@[simp, grind =]
public theorem pullback_tensorObj (A D : FiniteRankBundleCore 𝕜 Y) (f : C(X, Y)) :
    (A ⊗ D).pullback f = A.pullback f ⊗ D.pullback f :=
  rfl

/-- Canonical isomorphism between `A ⊞ D` and the geometric Whitney sum `whitneySum A D`. -/
public def biprodIsoWhitneySum (A D : FiniteRankBundleCore 𝕜 X) :
    A ⊞ D ≅ whitneySum A D :=
  (BinaryBiproduct.isBilimit A D).isLimit.conePointUniqueUpToIso
    (whitneyBiconeIsBilimit A D).isLimit

/-- Over a nonempty base, isomorphic finite-rank bundle cores have the same rank. -/
public theorem rank_eq_of_iso [Nonempty X] {A D : FiniteRankBundleCore 𝕜 X} (e : A ≅ D) :
    A.rank = D.rank := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hlin : Module.finrank 𝕜 (Fin A.rank → 𝕜) = Module.finrank 𝕜 (Fin D.rank → 𝕜) :=
    ((fiberFunctor (𝕜 := 𝕜) x).mapIso e).toLinearEquiv.finrank_eq
  rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at hlin

/-- Over a nonempty base, the rank of `A ⊞ D` is `A.rank + D.rank`. -/
@[simp, grind =]
public theorem rank_biprod [Nonempty X] (A D : FiniteRankBundleCore 𝕜 X) :
    (A ⊞ D).rank = A.rank + D.rank :=
  (rank_eq_of_iso (biprodIsoWhitneySum A D)).trans (rank_whitneySum A D)

/-- Over an empty base, any two finite-rank bundle cores are canonically isomorphic. -/
public def isoOfIsEmpty [IsEmpty X] (A D : FiniteRankBundleCore 𝕜 X) : A ≅ D where
  hom :=
    { operator := fun i ↦ isEmptyElim i
      compatible := fun i ↦ isEmptyElim i }
  inv :=
    { operator := fun i ↦ isEmptyElim i
      compatible := fun i ↦ isEmptyElim i }
  hom_inv_id := hom_ext fun x ↦ isEmptyElim x
  inv_hom_id := hom_ext fun x ↦ isEmptyElim x

/-- The Whitney sum `whitneySum (trivial 𝕜 X m) (trivial 𝕜 X n)` is isomorphic to
`trivial 𝕜 X (m + n)` via `splitCoords`. -/
public def whitneySumTrivialIso (m n : ℕ) :
    whitneySum (trivial 𝕜 X m) (trivial 𝕜 X n) ≅ trivial 𝕜 X (m + n) :=
  constIso (fun _ ↦ Set.inter_self _)
    (ContinuousLinearEquiv.refl 𝕜 (Fin (m + n) → 𝕜))
    fun i j x _ _ ↦ by
      ext v k
      have hsc := splitCoords_coordChange_whitneySum (trivial 𝕜 X m) (trivial 𝕜 X n) i j x v
      have hsc' :
          splitCoords (𝕜 := 𝕜) m n
              ((whitneySum (trivial 𝕜 X m) (trivial 𝕜 X n)).core.coordChange i j x v) =
            splitCoords (𝕜 := 𝕜) m n v :=
        hsc
      exact congrFun ((splitCoords (𝕜 := 𝕜) m n).injective hsc') k

/-- Trivial bundle cores decompose additively in rank: `trivial 𝕜 X (m + n) ≅ trivial 𝕜 X m ⊞
trivial 𝕜 X n`. -/
public def trivialAddIso (m n : ℕ) :
    trivial 𝕜 X (m + n) ≅ trivial 𝕜 X m ⊞ trivial 𝕜 X n :=
  (whitneySumTrivialIso m n).symm ≪≫ (biprodIsoWhitneySum (trivial 𝕜 X m) (trivial 𝕜 X n)).symm

/-- Tensor products of trivial bundle cores are trivial of multiplied rank:
`trivial 𝕜 X m ⊗ trivial 𝕜 X n ≅ trivial 𝕜 X (m * n)`. -/
public def trivialMulIso (m n : ℕ) :
    trivial 𝕜 X m ⊗ trivial 𝕜 X n ≅ trivial 𝕜 X (m * n) :=
  constIso (fun _ ↦ Set.inter_self _)
    (ContinuousLinearEquiv.refl 𝕜 (Fin (trivial 𝕜 X m ⊗ trivial 𝕜 X n).rank → 𝕜))
    fun i j x _ _ ↦ by
      ext v k
      exact congrArg (fun S : (Fin (m * n) → 𝕜) →L[𝕜] (Fin (m * n) → 𝕜) ↦ S v k)
        (ContinuousLinearMap.id_kronecker_id (R := 𝕜) (m := m) (n := n))

end PullbackAndTrivial

section RankOneLinearAlgebra

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]

private lemma rank_one_clm_eq_smul_id (T : (Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜)) :
    T = T (fun _ ↦ 1) 0 • ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜) := by
  ext v i
  fin_cases i
  have hv : v = v 0 • (fun _ : Fin 1 ↦ (1 : 𝕜)) := by
    ext j
    fin_cases j
    simp
  conv_lhs => rw [hv]
  rw [map_smul]
  simp [mul_comm]

end RankOneLinearAlgebra

section DualTensor

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {B : Type u} [TopologicalSpace B]

private lemma piTranspose_kronecker {m m' n n' : ℕ}
    (f : (Fin m → 𝕜) →L[𝕜] (Fin m' → 𝕜)) (g : (Fin n → 𝕜) →L[𝕜] (Fin n' → 𝕜)) :
    (f.kronecker g).piTranspose = f.piTranspose.kronecker g.piTranspose := by
  refine ContinuousLinearMap.coe_injective <| LinearMap.toMatrix'.injective ?_
  rw [ContinuousLinearMap.toMatrix'_piTranspose, ContinuousLinearMap.toMatrix'_kronecker,
    ContinuousLinearMap.toMatrix'_kronecker, ContinuousLinearMap.toMatrix'_piTranspose,
    ContinuousLinearMap.toMatrix'_piTranspose]
  ext k l
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective l
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
    Matrix.kroneckerMap_apply]

private lemma piTranspose_eq_self_of_fin_one (T : (Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜)) :
    T.piTranspose = T := by
  conv_lhs => rw [rank_one_clm_eq_smul_id T]
  conv_rhs => rw [rank_one_clm_eq_smul_id T]
  rw [ContinuousLinearMap.piTranspose_smul, ContinuousLinearMap.piTranspose_id]

/-- The dual of a tensor product `(A ⊗ D).dual` is isomorphic to the tensor product of the duals
`A.dual ⊗ D.dual`, with the identity coordinate operator on every fibre. -/
public def dualTensorIso (A D : FiniteRankBundleCore 𝕜 B) :
    (A ⊗ D).dual ≅ A.dual ⊗ D.dual :=
  constIso (fun _ ↦ rfl) (ContinuousLinearEquiv.refl 𝕜 (Fin (A ⊗ D).dual.rank → 𝕜))
    fun i j x _ _ ↦ by
      ext v k
      change ((A ⊗ D).dual.core.coordChange i j x) v k =
        ((A.dual ⊗ D.dual).core.coordChange i j x) v k
      change ((A.core.coordChange j i x).kronecker (D.core.coordChange j i x)).piTranspose v k =
        ((A.core.coordChange j i x).piTranspose.kronecker
          (D.core.coordChange j i x).piTranspose) v k
      rw [piTranspose_kronecker]

@[simp, grind =]
public theorem fiberMap_dualTensorIso_hom (A D : FiniteRankBundleCore 𝕜 B) (x : B) :
    (dualTensorIso A D).hom.fiberMap x =
      ContinuousLinearMap.id 𝕜 (Fin (A.rank * D.rank) → 𝕜) :=
  fiberMap_constIso_hom _ _ _ x

@[simp, grind =]
public theorem fiberMap_dualTensorIso_inv (A D : FiniteRankBundleCore 𝕜 B) (x : B) :
    (dualTensorIso A D).inv.fiberMap x =
      ContinuousLinearMap.id 𝕜 (Fin (A.rank * D.rank) → 𝕜) :=
  fiberMap_constIso_inv _ _ _ x

/-- The dual of a binary biproduct `(A ⊞ D).dual` is isomorphic to `A.dual ⊞ D.dual`. -/
public def dualBiprodIso (A D : FiniteRankBundleCore 𝕜 B) :
    (A ⊞ D).dual ≅ A.dual ⊞ D.dual :=
  (dualFunctor 𝕜 B).mapIso (biprodIsoWhitneySum A D).op.symm ≪≫
    dualWhitneySumIso A D ≪≫ (biprodIsoWhitneySum A.dual D.dual).symm

private lemma tensorDual_coordChange_eq_id_of_rank_eq_one (L : FiniteRankBundleCore 𝕜 B)
    (hL : L.rank = 1) {i j x : B} (hi : x ∈ L.core.baseSet i) (hj : x ∈ L.core.baseSet j) :
    (L ⊗ L.dual).core.coordChange i j x =
      ContinuousLinearMap.id 𝕜 (Fin (L ⊗ L.dual).rank → 𝕜) := by
  cases L with
  | mk rk c hidx =>
    dsimp at hL hi hj
    subst hL
    change (c.coordChange i j x).kronecker (c.coordChange j i x).piTranspose =
      ContinuousLinearMap.id 𝕜 (Fin (1 * 1) → 𝕜)
    rw [piTranspose_eq_self_of_fin_one (c.coordChange j i x)]
    have hcomp : (c.coordChange i j x).comp (c.coordChange j i x) =
        ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜) :=
      ContinuousLinearMap.ext fun v ↦
        (c.coordChange_comp j i j x ⟨⟨hj, hi⟩, hj⟩ v).trans (c.coordChange_self j x hj v)
    have hscalar := congrArg (fun S : (Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜) ↦ S (fun _ ↦ 1) 0) hcomp
    rw [rank_one_clm_eq_smul_id (c.coordChange i j x),
      rank_one_clm_eq_smul_id (c.coordChange j i x)] at hscalar ⊢
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      Pi.smul_apply, smul_eq_mul, mul_one] at hscalar
    rw [ContinuousLinearMap.smul_kronecker, ContinuousLinearMap.kronecker_smul,
      ContinuousLinearMap.id_kronecker_id, smul_smul, mul_comm, hscalar, one_smul]

/-- For a rank-one bundle core `L` (`L.rank = 1`), the evaluation pairing identifies `L ⊗ L.dual`
with the trivial line bundle `trivial 𝕜 B 1`. -/
public def tensorDualIsoTrivialOfRankEqOne (L : FiniteRankBundleCore 𝕜 B) (hL : L.rank = 1) :
    L ⊗ L.dual ≅ trivial 𝕜 B 1 := by
  have hmul : (L ⊗ L.dual).rank = (trivial 𝕜 B 1).rank := by
    change L.rank * L.rank = 1
    rw [hL, mul_one]
  let e : (Fin (L ⊗ L.dual).rank → 𝕜) ≃L[𝕜] (Fin (trivial 𝕜 B 1).rank → 𝕜) :=
    (ContinuousLinearEquiv.piCongrLeft 𝕜 (fun _ ↦ 𝕜) (finCongr hmul.symm)).symm
  have hinter : ∀ i, (L ⊗ L.dual).core.baseSet i = L.core.baseSet i := fun _ ↦ Set.inter_self _
  have hfwd_inter :
      ∀ i j x, x ∈ (L ⊗ L.dual).core.baseSet i → x ∈ (L ⊗ L.dual).core.baseSet j →
        e.toContinuousLinearMap.comp ((L ⊗ L.dual).core.coordChange i j x) =
          ((trivial 𝕜 B 1).core.coordChange i j x).comp e.toContinuousLinearMap := by
    intro i j x hxi hxj
    rw [hinter] at hxi hxj
    rw [tensorDual_coordChange_eq_id_of_rank_eq_one L hL hxi hxj, ContinuousLinearMap.comp_id]
    ext v k
    rfl
  let fwd : L ⊗ L.dual ⟶ trivial 𝕜 B 1 :=
    constHom (fun _ ↦ Set.subset_univ _) e.toContinuousLinearMap hfwd_inter
  let bwd : trivial 𝕜 B 1 ⟶ L ⊗ L.dual :=
    { operator := fun _ _ ↦ ContinuousMap.const _ e.symm.toContinuousLinearMap
      compatible := fun i i' j j' x _ _ hj hj' v ↦ by
        rw [hinter] at hj hj'
        change (L ⊗ L.dual).core.coordChange j j' x (e.symm v) = e.symm v
        rw [tensorDual_coordChange_eq_id_of_rank_eq_one L hL hj hj', ContinuousLinearMap.id_apply] }
  have hfwd : ∀ x : B, fwd.fiberMap x = e.toContinuousLinearMap :=
    fiberMap_constHom (fun _ ↦ Set.subset_univ _) e.toContinuousLinearMap hfwd_inter
  have hbwd : ∀ x : B, bwd.fiberMap x = e.symm.toContinuousLinearMap := fun x ↦ by
    rw [CoordinateHom.fiberMap_def]
    rfl
  exact
    { hom := fwd
      inv := bwd
      hom_inv_id := hom_ext fun x ↦ by
        rw [fiberMap_comp, hfwd, hbwd, fiberMap_id]
        exact e.coe_symm_comp_coe
      inv_hom_id := hom_ext fun x ↦ by
        rw [fiberMap_comp, hfwd, hbwd, fiberMap_id]
        exact e.coe_comp_coe_symm }

end DualTensor

end FiniteRankBundleCore

/-! ### 2. `TopKZero`, rank homomorphism, pullback, and dual involution -/

/-- Topological complex $K^0$-ring of a topological space `B`, defined as the split Grothendieck
ring `SplitK0 (FiniteRankBundleCore ℂ B)` of point-indexed finite-rank complex vector bundles. -/
@[expose]
public def TopKZero (B : Type u) [TopologicalSpace B] : Type u :=
  SplitK0.{u} (FiniteRankBundleCore ℂ B)

namespace TopKZero

section BasicAPI

variable {B : Type u} [TopologicalSpace B]

/-- Commutative ring structure on `TopKZero B` inherited from Whitney sums and tensor products of
complex finite-rank bundle cores. -/
public instance instCommRing : CommRing (TopKZero B) :=
  inferInstanceAs (CommRing (SplitK0.{u} (FiniteRankBundleCore ℂ B)))

/-- The $K^0$-class `[A]` of a finite-rank complex vector bundle core `A` over `B`. -/
@[expose]
public def of (A : FiniteRankBundleCore ℂ B) : TopKZero B :=
  SplitK0.of A

/-- Definitional unfolding of `TopKZero.of` as `SplitK0.of`. -/
public theorem of_def (A : FiniteRankBundleCore ℂ B) :
    of A = (SplitK0.of A : SplitK0.{u} (FiniteRankBundleCore ℂ B)) :=
  rfl

/-- Isomorphic finite-rank complex vector bundle cores define the same class in `TopKZero B`. -/
public theorem of_congr {A D : FiniteRankBundleCore ℂ B} (e : A ≅ D) : of A = of D :=
  SplitK0.of_congr e

/-- The class of a binary biproduct `A ⊞ D` in `TopKZero B` is the sum `of A + of D`. -/
@[simp, grind =]
public theorem of_biprod (A D : FiniteRankBundleCore ℂ B) : of (A ⊞ D) = of A + of D :=
  SplitK0.of_biprod A D

/-- The class of a Whitney sum `whitneySum A D` in `TopKZero B` is the sum `of A + of D`. -/
@[simp, grind =]
public theorem of_whitneySum (A D : FiniteRankBundleCore ℂ B) :
    of (FiniteRankBundleCore.whitneySum A D) = of A + of D := by
  rw [← of_congr (FiniteRankBundleCore.biprodIsoWhitneySum A D), of_biprod]

/-- The class of a tensor product `A ⊗ D` in `TopKZero B` is the product `of A * of D`. -/
@[simp, grind =]
public theorem of_tensor (A D : FiniteRankBundleCore ℂ B) : of (A ⊗ D) = of A * of D :=
  (SplitK0.of_mul_of A D).symm

/-- The class of the rank-zero trivial bundle `trivial ℂ B 0` in `TopKZero B` is `0`. -/
@[grind =]
public theorem of_trivial_zero : of (FiniteRankBundleCore.trivial ℂ B 0) = 0 :=
  SplitK0.of_eq_zero_of_isZero FiniteRankBundleCore.isZero_trivial_zero

/-- The class of the rank-one trivial bundle `trivial ℂ B 1` in `TopKZero B` is `1`. -/
@[grind =]
public theorem of_trivial_one : of (FiniteRankBundleCore.trivial ℂ B 1) = 1 :=
  SplitK0.one_def.symm

/-- The class of the rank-`n` trivial bundle `trivial ℂ B n` in `TopKZero B` is `(n : TopKZero B)`.
-/
@[simp, grind =]
public theorem of_trivial (n : ℕ) : of (FiniteRankBundleCore.trivial ℂ B n) = (n : TopKZero B) := by
  induction n with
  | zero => exact of_trivial_zero
  | succ n ih =>
    rw [of_congr (FiniteRankBundleCore.trivialAddIso n 1), of_biprod, ih, of_trivial_one,
      Nat.cast_add, Nat.cast_one]

/-- Two additive group homomorphisms out of `TopKZero B` agreeing on all bundle classes `of A` are
equal. -/
@[ext]
public theorem hom_ext {G : Type*} [AddMonoid G] {f g : TopKZero B →+ G}
    (h : ∀ A : FiniteRankBundleCore ℂ B, f (of A) = g (of A)) : f = g :=
  SplitK0.hom_ext h

/-- Two ring homomorphisms out of `TopKZero B` agreeing on all bundle classes `of A` are equal. -/
@[ext]
public theorem ringHom_ext {R : Type*} [NonAssocSemiring R] {f g : TopKZero B →+* R}
    (h : ∀ A : FiniteRankBundleCore ℂ B, f (of A) = g (of A)) : f = g :=
  SplitK0.ringHom_ext h

/-- Induction principle for elements of `TopKZero B` generated by bundle classes `of A`. -/
@[elab_as_elim]
public theorem induction_on {motive : TopKZero B → Prop} (x : TopKZero B) (zero : motive 0)
    (of : ∀ A : FiniteRankBundleCore ℂ B, motive (TopKZero.of A))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (neg : ∀ a, motive a → motive (-a)) : motive x :=
  SplitK0.induction_on x zero of add neg

/-- Over an empty base `B`, `TopKZero B` is the trivial zero ring. -/
public instance instSubsingletonTopKZero [IsEmpty B] : Subsingleton (TopKZero B) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using induction_on with
  | zero => rfl
  | of A =>
    rw [of_congr (FiniteRankBundleCore.isoOfIsEmpty A (FiniteRankBundleCore.trivial ℂ B 0)),
      of_trivial_zero]
  | add _ _ ha hb => rw [ha, hb, add_zero]
  | neg _ ha => rw [ha, neg_zero]

end BasicAPI

section RankHom

/-- Biproduct-additive rank invariant `A ↦ (A.rank : ℤ)` over a nonempty base `B`. -/
@[expose]
public def rankInvariant (B : Type u) [TopologicalSpace B] [Nonempty B] :
    SplitK0.AdditiveInvariant (FiniteRankBundleCore ℂ B) ℤ where
  obj A := (A.rank : ℤ)
  map_iso {_ _} e := congrArg Int.ofNat (FiniteRankBundleCore.rank_eq_of_iso e)
  map_biprod A D := by
    change ((A ⊞ D).rank : ℤ) = (A.rank : ℤ) + (D.rank : ℤ)
    rw [FiniteRankBundleCore.rank_biprod, Nat.cast_add]

/-- Virtual rank ring homomorphism `TopKZero B →+* ℤ` over a nonempty base `B`, sending `[A]` to
`(A.rank : ℤ)`. -/
@[expose]
public def rankHom (B : Type u) [TopologicalSpace B] [Nonempty B] : TopKZero B →+* ℤ :=
  SplitK0.liftRingHom (rankInvariant B) rfl fun A D ↦ by
    change ((A ⊗ D).rank : ℤ) = (A.rank : ℤ) * (D.rank : ℤ)
    rw [FiniteRankBundleCore.rank_tensorObj, Nat.cast_mul]

/-- Evaluating `rankHom B` on a bundle class `of A` returns `(A.rank : ℤ)`. -/
@[simp, grind =]
public theorem rankHom_of {B : Type u} [TopologicalSpace B] [Nonempty B]
    (A : FiniteRankBundleCore ℂ B) :
    rankHom B (of A) = (A.rank : ℤ) :=
  SplitK0.liftRingHom_of (rankInvariant B) _ _ A

/-- Over every nonempty topological space `B`, `TopKZero B` is a nontrivial commutative ring. -/
public instance instNontrivialTopKZero (B : Type u) [TopologicalSpace B] [Nonempty B] :
    Nontrivial (TopKZero B) :=
  (rankHom B).domain_nontrivial

/-- Sharp nontriviality dichotomy: `TopKZero B` is nontrivial if and only if `B` is nonempty. -/
public theorem nontrivial_topKZero_iff {B : Type u} [TopologicalSpace B] :
    Nontrivial (TopKZero B) ↔ Nonempty B := by
  refine ⟨fun hnt ↦ ?_, fun hne ↦ instNontrivialTopKZero B⟩
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  exact false_of_nontrivial_of_subsingleton (TopKZero B)

end RankHom

section PullbackHom

/-- Biproduct-additive pullback invariant sending `A` over `Y` to `of (A.pullback f)` in
`TopKZero X`. -/
@[expose]
public def pullbackInvariant {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    SplitK0.AdditiveInvariant (FiniteRankBundleCore ℂ Y) (TopKZero X) where
  obj A := of (A.pullback f)
  map_iso {_ _} e := of_congr ((FiniteRankBundleCore.pullbackFunctor f).mapIso e)
  map_biprod A D := by
    have : PreservesBinaryBiproducts (FiniteRankBundleCore.pullbackFunctor (𝕜 := ℂ) f) :=
      preservesBinaryBiproducts_of_preservesBiproducts _
    exact (of_congr ((FiniteRankBundleCore.pullbackFunctor (𝕜 := ℂ) f).mapBiprod A D)).trans
      (of_biprod (A.pullback f) (D.pullback f))

/-- Contravariant pullback ring homomorphism `f^* : TopKZero Y →+* TopKZero X` along a continuous
map `f : C(X, Y)`, sending `[A]` to `[A.pullback f]`. -/
@[expose]
public def pullbackHom {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : TopKZero Y →+* TopKZero X :=
  SplitK0.liftRingHom (pullbackInvariant f) of_trivial_one fun A D ↦
    of_tensor (A.pullback f) (D.pullback f)

/-- `pullbackHom f` sends the class of `A` to the class of `A.pullback f`. -/
@[simp, grind =]
public theorem pullbackHom_of {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (A : FiniteRankBundleCore ℂ Y) :
    pullbackHom f (of A) = of (A.pullback f) :=
  SplitK0.liftRingHom_of (pullbackInvariant f) _ _ A

/-- Pullback along the identity continuous map is the identity ring homomorphism on `TopKZero X`. -/
@[simp, grind =]
public theorem pullbackHom_id (X : Type u) [TopologicalSpace X] :
    pullbackHom (ContinuousMap.id X) = RingHom.id (TopKZero X) := by
  ext A
  simp

/-- Contravariant functoriality of `pullbackHom`: `(g.comp f)^* = f^* ∘ g^*`. -/
public theorem pullbackHom_comp {X : Type u} {Y : Type w} {Z : Type z}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) :
    pullbackHom (g.comp f) = (pullbackHom f).comp (pullbackHom g) := by
  ext A
  simp [← FiniteRankBundleCore.pullback_comp]

/-- Pulling back preserves virtual rank over nonempty spaces `X` and `Y`. -/
@[simp, grind =]
public theorem rankHom_pullbackHom {X : Type u} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [Nonempty Y] (f : C(X, Y)) (y : TopKZero Y) :
    rankHom X (pullbackHom f y) = rankHom Y y := by
  have hhom : (rankHom X).comp (pullbackHom f) = rankHom Y := by
    ext A
    simp
  exact DFunLike.congr_fun hhom y

end PullbackHom

section DualHom

/-- Biproduct-additive dual bundle invariant sending `A` to `of A.dual` in `TopKZero B`. -/
@[expose]
public def dualInvariant (B : Type u) [TopologicalSpace B] :
    SplitK0.AdditiveInvariant (FiniteRankBundleCore ℂ B) (TopKZero B) where
  obj A := of A.dual
  map_iso {_ _} e := of_congr ((FiniteRankBundleCore.dualFunctor ℂ B).mapIso e.op).symm
  map_biprod A D := by
    rw [of_congr (FiniteRankBundleCore.dualBiprodIso A D), of_biprod]

/-- Dual bundle involution ring homomorphism `TopKZero B →+* TopKZero B`, sending `[A]` to
`[A.dual]`. -/
@[expose]
public def dualHom (B : Type u) [TopologicalSpace B] : TopKZero B →+* TopKZero B :=
  SplitK0.liftRingHom (dualInvariant B)
    (by
      change of (FiniteRankBundleCore.trivial ℂ B 1).dual = 1
      rw [FiniteRankBundleCore.dual_trivial, of_trivial_one])
    fun A D ↦ (of_congr (FiniteRankBundleCore.dualTensorIso A D)).trans (of_tensor A.dual D.dual)

/-- `dualHom B` sends the class of `A` to `of A.dual`. -/
@[simp, grind =]
public theorem dualHom_of {B : Type u} [TopologicalSpace B] (A : FiniteRankBundleCore ℂ B) :
    dualHom B (of A) = of A.dual :=
  SplitK0.liftRingHom_of (dualInvariant B) _ _ A

/-- Duality on `TopKZero B` is an involution: `dualHom B (dualHom B x) = x`. -/
@[simp, grind =]
public theorem dualHom_dualHom {B : Type u} [TopologicalSpace B] (x : TopKZero B) :
    dualHom B (dualHom B x) = x := by
  have hcomp : (dualHom B).comp (dualHom B) = RingHom.id (TopKZero B) := by
    ext A
    simp only [RingHom.comp_apply, dualHom_of, RingHom.id_apply]
    exact of_congr (FiniteRankBundleCore.dualDualIso A)
  exact DFunLike.congr_fun hcomp x

/-- Duality preserves virtual rank over any nonempty base `B`. -/
@[simp, grind =]
public theorem rankHom_dualHom {B : Type u} [TopologicalSpace B] [Nonempty B] (x : TopKZero B) :
    rankHom B (dualHom B x) = rankHom B x := by
  have hcomp : (rankHom B).comp (dualHom B) = rankHom B := by
    ext A
    simp
  exact DFunLike.congr_fun hcomp x

/-- Pullback commutes with the dual involution on `TopKZero`. -/
public theorem pullbackHom_dualHom {X : Type u} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (y : TopKZero Y) :
    pullbackHom f (dualHom Y y) = dualHom X (pullbackHom f y) := by
  have hcomp : (pullbackHom f).comp (dualHom Y) = (dualHom X).comp (pullbackHom f) := by
    ext A
    simp
  exact DFunLike.congr_fun hcomp y

/-- In `TopKZero B`, the class of any rank-one complex vector bundle core `L` (`L.rank = 1`)
multiplies with its dual class `of L.dual` to `1`. -/
public theorem of_mul_of_dual_eq_one_of_rank_eq_one {B : Type u} [TopologicalSpace B]
    {L : FiniteRankBundleCore ℂ B} (hL : L.rank = 1) :
    of L * of L.dual = 1 := by
  rw [← of_tensor, of_congr (FiniteRankBundleCore.tensorDualIsoTrivialOfRankEqOne L hL),
    of_trivial_one]

/-- In `TopKZero B`, `dualHom B (of L) * of L = 1` for every rank-one bundle core `L`. -/
public theorem dualHom_of_mul_of_eq_one_of_rank_eq_one {B : Type u} [TopologicalSpace B]
    {L : FiniteRankBundleCore ℂ B} (hL : L.rank = 1) :
    dualHom B (of L) * of L = 1 := by
  rw [dualHom_of, mul_comm, of_mul_of_dual_eq_one_of_rank_eq_one hL]

/-- The class `of L` of every rank-one bundle core `L` (`L.rank = 1`) is a unit in `TopKZero B`. -/
public theorem isUnit_of_rank_eq_one {B : Type u} [TopologicalSpace B]
    {L : FiniteRankBundleCore ℂ B} (hL : L.rank = 1) :
    IsUnit (of L) :=
  IsUnit.of_mul_eq_one (of L.dual) (of_mul_of_dual_eq_one_of_rank_eq_one hL)

end DualHom

end TopKZero

/-! ### 3. Stable triviality over compact normal spaces -/

namespace FiniteRankBundleCore

open TauCeti.FiniteRankBundleCore

/-- A complex finite-rank bundle core `A` over `B` is **stably trivial** if adding a trivial bundle
of some rank `k` makes it isomorphic to the trivial bundle of rank `A.rank + k`. -/
@[expose]
public def IsStablyTrivial {B : Type u} [TopologicalSpace B] (A : FiniteRankBundleCore ℂ B) :
    Prop :=
  ∃ k : ℕ, Nonempty (A ⊞ trivial ℂ B k ≅ trivial ℂ B (A.rank + k))

/-- Definitional unfolding of `FiniteRankBundleCore.IsStablyTrivial`. -/
public theorem isStablyTrivial_def {B : Type u} [TopologicalSpace B]
    (A : FiniteRankBundleCore ℂ B) :
    IsStablyTrivial A =
      ∃ k : ℕ, Nonempty (A ⊞ trivial ℂ B k ≅ trivial ℂ B (A.rank + k)) :=
  rfl

/-- Logical characterization of `FiniteRankBundleCore.IsStablyTrivial`. -/
public theorem isStablyTrivial_iff {B : Type u} [TopologicalSpace B]
    (A : FiniteRankBundleCore ℂ B) :
    IsStablyTrivial A ↔
      ∃ k : ℕ, Nonempty (A ⊞ trivial ℂ B k ≅ trivial ℂ B (A.rank + k)) :=
  Iff.rfl

/-- Every bundle core isomorphic to a trivial bundle of its own rank is stably trivial. -/
public theorem isStablyTrivial_of_iso_trivial {B : Type u} [TopologicalSpace B]
    {A : FiniteRankBundleCore ℂ B} (e : A ≅ trivial ℂ B A.rank) :
    IsStablyTrivial A :=
  ⟨0, ⟨biprod.mapIso e (Iso.refl _) ≪≫ (trivialAddIso A.rank 0).symm⟩⟩

/-- Every trivial bundle core `trivial ℂ B n` is stably trivial. -/
public theorem isStablyTrivial_trivial {B : Type u} [TopologicalSpace B] (n : ℕ) :
    IsStablyTrivial (trivial ℂ B n) :=
  isStablyTrivial_of_iso_trivial (Iso.refl _)

/-- Stable triviality is preserved across bundle isomorphisms. -/
public theorem IsStablyTrivial.of_iso {B : Type u} [TopologicalSpace B]
    {A D : FiniteRankBundleCore ℂ B} (e : A ≅ D) (hA : IsStablyTrivial A) :
    IsStablyTrivial D := by
  by_cases hB : Nonempty B
  · have hrk : A.rank = D.rank := rank_eq_of_iso e
    obtain ⟨k, ⟨ek⟩⟩ := hA
    refine ⟨k, ⟨biprod.mapIso e.symm (Iso.refl _) ≪≫ ek ≪≫ ?_⟩⟩
    rw [hrk]
  · rw [not_nonempty_iff] at hB
    exact ⟨0, ⟨isoOfIsEmpty _ _⟩⟩

end FiniteRankBundleCore

namespace TopKZero

/-- Any stably trivial complex bundle core `A` has class `(A.rank : TopKZero B)` in `TopKZero B`. -/
public theorem of_eq_natCast_of_isStablyTrivial {B : Type u} [TopologicalSpace B]
    {A : FiniteRankBundleCore ℂ B} (hA : FiniteRankBundleCore.IsStablyTrivial A) :
    of A = (A.rank : TopKZero B) := by
  obtain ⟨k, ⟨ek⟩⟩ := hA
  have hsum := of_congr ek
  rw [of_biprod, of_trivial, of_trivial, Nat.cast_add] at hsum
  exact add_right_cancel hsum

/-- Over a compact normal base `B`, a complex finite-rank bundle core `A` is stably trivial if and
only if its class in `TopKZero B` equals `(A.rank : TopKZero B)`. -/
public theorem isStablyTrivial_iff_of_eq_natCast {B : Type u} [TopologicalSpace B]
    [CompactSpace B] [NormalSpace B] (A : FiniteRankBundleCore ℂ B) :
    FiniteRankBundleCore.IsStablyTrivial A ↔ of A = (A.rank : TopKZero B) := by
  refine ⟨of_eq_natCast_of_isStablyTrivial, fun hEq ↦ ?_⟩
  have hEq' :
      (SplitK0.of A : SplitK0.{u} (FiniteRankBundleCore ℂ B)) =
        SplitK0.of (FiniteRankBundleCore.trivial ℂ B A.rank) := by
    rwa [← of_def, ← of_def, of_trivial]
  rw [SplitK0.of_eq_of_iff] at hEq'
  obtain ⟨T, ⟨eT⟩⟩ := hEq'
  obtain ⟨k, D, ⟨eTD⟩⟩ := FiniteRankBundleCore.exists_biprod_iso_trivial T
  refine ⟨k, ⟨?_⟩⟩
  calc A ⊞ FiniteRankBundleCore.trivial ℂ B k
    _ ≅ A ⊞ (T ⊞ D) := biprod.mapIso (Iso.refl A) eTD.symm
    _ ≅ (A ⊞ T) ⊞ D := (biprod.associator A T D).symm
    _ ≅ (FiniteRankBundleCore.trivial ℂ B A.rank ⊞ T) ⊞ D := biprod.mapIso eT (Iso.refl D)
    _ ≅ FiniteRankBundleCore.trivial ℂ B A.rank ⊞ (T ⊞ D) :=
      biprod.associator (FiniteRankBundleCore.trivial ℂ B A.rank) T D
    _ ≅ FiniteRankBundleCore.trivial ℂ B A.rank ⊞ FiniteRankBundleCore.trivial ℂ B k :=
      biprod.mapIso (Iso.refl _) eTD
    _ ≅ FiniteRankBundleCore.trivial ℂ B (A.rank + k) :=
      (FiniteRankBundleCore.trivialAddIso A.rank k).symm

end TopKZero

/-! ### 4. First Chern class homomorphism and parity extraction -/

/-- Axiomatic first Chern class homomorphism `c1 : R →+ H` on a commutative ring `R` equipped with
a rank homomorphism `rk : R →+* ℤ` and dual ring homomorphism `dual : R →+* R`:
`c1 (x * y) = rk x • c1 y + rk y • c1 x` and `c1 (dual x) = - c1 x`. -/
public class IsFirstChernHom {R : Type*} [CommRing R] {H : Type*} [AddCommGroup H]
    (rk : R →+* ℤ) (dual : R →+* R) (c1 : R →+ H) : Prop where
  /-- Derivation law for the first Chern class of a tensor product. -/
  map_mul : ∀ x y : R, c1 (x * y) = rk x • c1 y + rk y • c1 x
  /-- Dualizing negates the first Chern class. -/
  map_dual : ∀ x : R, c1 (dual x) = -c1 x

/-- Characterization of `IsFirstChernHom rk dual c1` by its product derivation and dual negation
laws. -/
@[grind =]
public theorem isFirstChernHom_iff {R : Type*} [CommRing R] {H : Type*} [AddCommGroup H]
    (rk : R →+* ℤ) (dual : R →+* R) (c1 : R →+ H) :
    IsFirstChernHom rk dual c1 ↔
      (∀ x y : R, c1 (x * y) = rk x • c1 y + rk y • c1 x) ∧
        ∀ x : R, c1 (dual x) = -c1 x :=
  ⟨fun h ↦ ⟨h.map_mul, h.map_dual⟩, fun ⟨hm, hd⟩ ↦ ⟨hm, hd⟩⟩

namespace IsFirstChernHom

section General

variable {R : Type*} [CommRing R] {H : Type*} [AddCommGroup H]
  (rk : R →+* ℤ) (dual : R →+* R) (c1 : R →+ H) [hChern : IsFirstChernHom rk dual c1]

include hChern in
/-- Any first Chern class homomorphism vanishes on `1 : R`. -/
public theorem map_one_eq_zero : c1 1 = 0 := by
  have h1 := hChern.map_mul 1 1
  rw [mul_one, _root_.map_one rk, one_zsmul] at h1
  exact left_eq_add.mp h1

include hChern in
/-- Any first Chern class homomorphism vanishes on natural-number casts `(n : R)`. -/
public theorem map_natCast_eq_zero (n : ℕ) : c1 (n : R) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, map_add, ih, map_one_eq_zero rk dual c1, add_zero]

include hChern in
/-- Any first Chern class homomorphism vanishes on integer casts `(m : R)`. -/
public theorem map_intCast_eq_zero (m : ℤ) : c1 (m : R) = 0 := by
  cases m with
  | ofNat n =>
    simp [map_natCast_eq_zero rk dual c1]
  | negSucc n =>
    rw [Int.cast_negSucc, map_neg, map_natCast_eq_zero rk dual c1, neg_zero]

include hChern in
/-- On an element `x` of virtual rank `1`, `c1 (x ^ n) = (n : ℤ) • c1 x` for all `n : ℕ`. -/
public theorem map_pow (x : R) (hx : rk x = 1) (n : ℕ) :
    c1 (x ^ n) = (n : ℤ) • c1 x := by
  induction n with
  | zero =>
    simp [map_one_eq_zero rk dual c1]
  | succ n ih =>
    rw [pow_succ, hChern.map_mul, _root_.map_pow, hx, one_pow, one_zsmul, ih,
      Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul, add_comm (c1 x)]
    simp

/-- **Product-relation rank identity**: if `(1 + h) * w = (2 * d : ℤ)` in `R` with `rk h = 1`,
then `rk w = d`. -/
public theorem rk_eq_of_one_add_mul_eq {h w : R} {d : ℤ}
    (hh : rk h = 1) (hw : (1 + h) * w = ((2 * d : ℤ) : R)) :
    rk w = d := by
  have hrk := congrArg rk hw
  rw [_root_.map_mul, map_add, _root_.map_one, hh, map_intCast] at hrk
  have hrk' : (2 : ℤ) * rk w = (2 : ℤ) * d := by
    simpa [one_add_one_eq_two] using hrk
  exact mul_left_cancel₀ (by decide) hrk'

include hChern in
/-- **Product-relation first Chern identity**: if `(1 + h) * w = (2 * d : ℤ)` in `R` with
`rk h = 1`, then `2 • c1 w = -(d • c1 h)` in `H`. -/
public theorem two_smul_c1_eq_neg_smul_of_one_add_mul_eq {h w : R} {d : ℤ}
    (hh : rk h = 1) (hw : (1 + h) * w = ((2 * d : ℤ) : R)) :
    (2 : ℤ) • c1 w = -(d • c1 h) := by
  have hrkw : rk w = d := rk_eq_of_one_add_mul_eq rk hh hw
  have hc := congrArg c1 hw
  rw [hChern.map_mul, map_intCast_eq_zero rk dual c1, map_add, _root_.map_one rk, hh, hrkw,
    map_add, map_one_eq_zero rk dual c1, zero_add, one_add_one_eq_two] at hc
  exact eq_neg_of_add_eq_zero_left hc

include hChern in
/-- **Product-relation parity extraction**: if `(1 + h) * w = (2 * d : ℤ)` with `rk h = 1` and some
additive functional `φ : H →+ ℤ` evaluates `c1 h` to an odd integer, then `2 ∣ d`. -/
public theorem two_dvd_of_one_add_mul_eq {h w : R} {d : ℤ}
    (hh : rk h = 1) (hw : (1 + h) * w = ((2 * d : ℤ) : R))
    (hodd : ∃ φ : H →+ ℤ, Odd (φ (c1 h))) :
    (2 : ℤ) ∣ d := by
  obtain ⟨φ, k, hk⟩ := hodd
  have hc := congrArg φ (two_smul_c1_eq_neg_smul_of_one_add_mul_eq rk dual c1 hh hw)
  rw [map_zsmul, map_neg, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, hk] at hc
  have hdvd : (2 : ℤ) ∣ d * (2 * k + 1) := ⟨-φ (c1 w), by
    change (2 : ℤ) * φ (c1 w) = -(d * (2 * k + 1)) at hc
    linarith⟩
  have hcop : IsCoprime (2 : ℤ) (2 * k + 1) := ⟨-k, 1, by ring⟩
  exact hcop.dvd_of_dvd_mul_right hdvd

include hChern in
/-- **Product-relation parity extraction over `H ≃+ ℤ`**: if `(1 + h) * w = (2 * d : ℤ)` with
`rk h = 1` and `c1 h` is a generator (`±1`) under an isomorphism `H ≃+ ℤ`, then `2 ∣ d`. -/
public theorem two_dvd_of_one_add_mul_eq_of_equiv_int {h w : R} {d : ℤ}
    (hh : rk h = 1) (hw : (1 + h) * w = ((2 * d : ℤ) : R))
    (he : ∃ e : H ≃+ ℤ, e (c1 h) = 1 ∨ e (c1 h) = -1) :
    (2 : ℤ) ∣ d := by
  obtain ⟨e, he1⟩ := he
  refine two_dvd_of_one_add_mul_eq rk dual c1 hh hw ⟨e.toAddMonoidHom, ?_⟩
  rcases he1 with hpos | hneg
  · exact ⟨0, by simp [hpos]⟩
  · exact ⟨-1, by simp [hneg]⟩

include hChern in
/-- **Twisted self-duality first Chern identity**: if `v = dual v * h` in `R` with `rk h = 1` and
`rk v = d`, then `2 • c1 v = d • c1 h` in `H`. -/
public theorem two_smul_c1_eq_smul_of_eq_dual_mul {h v : R} {d : ℤ}
    (hh : rk h = 1) (hrkv : rk v = d) (hv : v = dual v * h) :
    (2 : ℤ) • c1 v = d • c1 h := by
  have hrk_dual : rk (dual v) = d := by
    have hr := congrArg rk hv
    rw [_root_.map_mul, hh, mul_one] at hr
    exact hr.symm.trans hrkv
  have hc := congrArg c1 hv
  rw [hChern.map_mul, hChern.map_dual, hrk_dual, hh, one_zsmul] at hc
  rw [two_zsmul]
  exact (eq_add_of_add_neg_eq hc.symm).symm

include hChern in
/-- **Twisted self-duality parity extraction**: if `v = dual v * h` with `rk h = 1`, `rk v = d`,
and some additive functional `φ : H →+ ℤ` evaluates `c1 h` to an odd integer, then `2 ∣ d`. -/
public theorem two_dvd_of_eq_dual_mul {h v : R} {d : ℤ}
    (hh : rk h = 1) (hrkv : rk v = d) (hv : v = dual v * h)
    (hodd : ∃ φ : H →+ ℤ, Odd (φ (c1 h))) :
    (2 : ℤ) ∣ d := by
  obtain ⟨φ, k, hk⟩ := hodd
  have hc := congrArg φ (two_smul_c1_eq_smul_of_eq_dual_mul rk dual c1 hh hrkv hv)
  rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, hk] at hc
  have hdvd : (2 : ℤ) ∣ d * (2 * k + 1) := ⟨φ (c1 v), by
    change (2 : ℤ) * φ (c1 v) = d * (2 * k + 1) at hc
    linarith⟩
  have hcop : IsCoprime (2 : ℤ) (2 * k + 1) := ⟨-k, 1, by ring⟩
  exact hcop.dvd_of_dvd_mul_right hdvd

include hChern in
/-- **Twisted self-duality parity extraction over `H ≃+ ℤ`**: if `v = dual v * h` with
`rk h = 1`, `rk v = d`, and `c1 h` is a generator (`±1`) under an isomorphism `H ≃+ ℤ`, then
`2 ∣ d`. -/
public theorem two_dvd_of_eq_dual_mul_of_equiv_int {h v : R} {d : ℤ}
    (hh : rk h = 1) (hrkv : rk v = d) (hv : v = dual v * h)
    (he : ∃ e : H ≃+ ℤ, e (c1 h) = 1 ∨ e (c1 h) = -1) :
    (2 : ℤ) ∣ d := by
  obtain ⟨e, he1⟩ := he
  refine two_dvd_of_eq_dual_mul rk dual c1 hh hrkv hv ⟨e.toAddMonoidHom, ?_⟩
  rcases he1 with hpos | hneg
  · exact ⟨0, by simp [hpos]⟩
  · exact ⟨-1, by simp [hneg]⟩

end General

end IsFirstChernHom

/-! ### 5. Concrete witnesses over complex projective space and Chern class rings -/

namespace ComplexProjectiveSpace

open Bundle.ContSection TauCeti.ComplexProjectiveSpace

/-- Canonical rank-one finite-rank complex bundle core `γ_n^1` of the tautological line bundle
`ComplexProjectiveSpace.TautologicalLine n` over `ℂℙ^n`, obtained by reindexing its model fibre
`ℂ` along `(ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm : ℂ ≃L[ℂ] (Fin 1 → ℂ)`. -/
@[expose]
public def tautologicalLineCore (n : ℕ) :
    FiniteRankBundleCore ℂ (TauCeti.ComplexProjectiveSpace n) :=
  coreOfModelEquiv (TautologicalLine n) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm

/-- Canonical rank-one hyperplane (dual tautological) bundle core `𝒪_{\mathbb{CP}^n}(1)` over
`ℂℙ^n`, defined as `(tautologicalLineCore n).dual`. -/
@[expose]
public def hyperplaneLineCore (n : ℕ) :
    FiniteRankBundleCore ℂ (TauCeti.ComplexProjectiveSpace n) :=
  (tautologicalLineCore n).dual

/-- Definitional unfolding of `ComplexProjectiveSpace.tautologicalLineCore`. -/
public theorem tautologicalLineCore_def (n : ℕ) :
    tautologicalLineCore n =
      coreOfModelEquiv (TautologicalLine n) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm :=
  rfl

/-- Definitional unfolding of `ComplexProjectiveSpace.hyperplaneLineCore`. -/
public theorem hyperplaneLineCore_def (n : ℕ) :
    hyperplaneLineCore n = (tautologicalLineCore n).dual :=
  rfl

/-- The tautological line bundle core `tautologicalLineCore n` has rank `1`. -/
@[simp, grind =]
public theorem rank_tautologicalLineCore (n : ℕ) : (tautologicalLineCore n).rank = 1 :=
  rfl

/-- The hyperplane line bundle core `hyperplaneLineCore n` has rank `1`. -/
@[simp, grind =]
public theorem rank_hyperplaneLineCore (n : ℕ) : (hyperplaneLineCore n).rank = 1 :=
  rfl

/-- In `TopKZero (ComplexProjectiveSpace n)`, the tautological line class and the hyperplane line
class are multiplicative inverses. -/
@[simp]
public theorem of_tautologicalLineCore_mul_of_hyperplaneLineCore (n : ℕ) :
    TopKZero.of (tautologicalLineCore n) * TopKZero.of (hyperplaneLineCore n) = 1 :=
  TopKZero.of_mul_of_dual_eq_one_of_rank_eq_one (rank_tautologicalLineCore n)

/-- Every continuous global section `s` of `tautologicalLineCore n` induces a continuous global
section of `TautologicalLine n` with the same vanishing locus. -/
private theorem exists_continuous_nowhereZero_tautologicalLine_of_iso_trivial (n : ℕ)
    (e : tautologicalLineCore n ≅
      TauCeti.FiniteRankBundleCore.trivial ℂ (TauCeti.ComplexProjectiveSpace n) 1) :
    ∃ s : C(TauCeti.ComplexProjectiveSpace n, Bundle.TotalSpace ℂ (TautologicalLine n)),
      (∀ p, (s p).proj = p) ∧ ∀ p, (s p).2 ≠ 0 := by
  let φ : ℂ ≃L[ℂ] (Fin 1 → ℂ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  let secTriv :
      ContSection ℂ
        (Fin (TauCeti.FiniteRankBundleCore.trivial ℂ (TauCeti.ComplexProjectiveSpace n) 1).rank →
          ℂ)
        (TauCeti.FiniteRankBundleCore.trivial ℂ (TauCeti.ComplexProjectiveSpace n) 1).core.Fiber :=
    (trivialCoreLinearEquiv (𝕜 := ℂ) (B := TauCeti.ComplexProjectiveSpace n) 1).symm
      (fun _ ↦ ContinuousMap.const _ (1 : ℂ))
  let secCore :
      ContSection ℂ (Fin (coreOfModelEquiv (TautologicalLine n) φ).rank → ℂ)
        (coreOfModelEquiv (TautologicalLine n) φ).core.Fiber :=
    (mapCoreIso e).symm secTriv
  let secLine : ContSection ℂ ℂ (TautologicalLine n) :=
    (coreOfModelEquivLinearEquiv (TautologicalLine n) φ).symm secCore
  refine ⟨⟨fun p ↦ Bundle.TotalSpace.mk' ℂ p (secLine p), secLine.continuous_toTotalSpace⟩,
    fun _ ↦ rfl, fun p hzero ↦ ?_⟩
  have hcoreZero : secCore p = 0 := by
    have hline :
        TauCeti.pointIndexedCoreFiberEquiv ℂ ℂ (TautologicalLine n) p (φ.symm (secCore p)) =
          0 := by
      simpa [secLine, coreOfModelEquivLinearEquiv_symm_apply] using hzero
    exact φ.symm.injective
      ((TauCeti.pointIndexedCoreFiberEquiv ℂ ℂ (TautologicalLine n) p).injective
        (hline.trans (TauCeti.pointIndexedCoreFiberEquiv ℂ ℂ (TautologicalLine n) p).map_zero.symm))
  have htrivZero : secTriv p = 0 := by
    have hmap : e.inv.fiberMap p (secTriv p) = 0 := by
      change ((mapCoreIso e).symm secTriv) p = 0 at hcoreZero
      rwa [mapCoreIso_symm_apply] at hcoreZero
    have hiso : Function.Bijective (e.inv.fiberMap p) :=
      (TauCeti.FiniteRankBundleCore.isIso_iff_bijective e.inv).1 inferInstance p
    exact hiso.1 (hmap.trans (e.inv.fiberMap p).map_zero.symm)
  have hval : (secTriv p) (0 : Fin 1) = (1 : ℂ) := by
    change ((trivialCoreLinearEquiv (𝕜 := ℂ) (B := TauCeti.ComplexProjectiveSpace n) 1).symm
      (fun _ ↦ ContinuousMap.const _ (1 : ℂ)) p) (0 : Fin 1) = 1
    rw [trivialCoreLinearEquiv_symm_apply]
    rfl
  change secTriv p (0 : Fin 1) = 1 at hval
  rw [htrivZero] at hval
  exact zero_ne_one hval

/-- For every `n ≥ 1`, the tautological line bundle core `tautologicalLineCore n` over
`ComplexProjectiveSpace n` is not isomorphic to the trivial rank-1 bundle core. -/
public theorem not_nonempty_tautologicalLineCore_iso_trivial {n : ℕ} (hn : 0 < n) :
    ¬ Nonempty
      (tautologicalLineCore n ≅
        TauCeti.FiniteRankBundleCore.trivial ℂ (TauCeti.ComplexProjectiveSpace n) 1) :=
  fun ⟨e⟩ ↦ not_exists_continuous_nowhereZero_section_tautologicalLine hn
    (exists_continuous_nowhereZero_tautologicalLine_of_iso_trivial n e)

/-- Over a point (`n = 0`), `tautologicalLineCore 0` is isomorphic to the trivial rank-1 bundle
core. -/
public theorem nonempty_tautologicalLineCore_zero_iso_trivial :
    Nonempty
      (tautologicalLineCore 0 ≅
        TauCeti.FiniteRankBundleCore.trivial ℂ (TauCeti.ComplexProjectiveSpace 0) 1) := by
  let eFiber : (Fin (tautologicalLineCore 0).rank → ℂ) ≃L[ℂ] (Fin 1 → ℂ) :=
    ContinuousLinearEquiv.refl ℂ (Fin 1 → ℂ)
  have hbase :
      ∀ i : TauCeti.ComplexProjectiveSpace 0,
        (tautologicalLineCore 0).core.baseSet i =
          (TauCeti.FiniteRankBundleCore.trivial ℂ
            (TauCeti.ComplexProjectiveSpace 0) 1).core.baseSet i := by
    intro i
    apply Set.eq_univ_of_forall
    intro x
    rw [Subsingleton.elim x i]
    exact (tautologicalLineCore 0).mem_baseSet_self i
  refine ⟨TauCeti.FiniteRankBundleCore.constIso hbase eFiber fun i j x hi hj ↦ ?_⟩
  have hxi : x = i := Subsingleton.elim x i
  have hxj : x = j := Subsingleton.elim x j
  subst hxi; subst hxj
  rw [TauCeti.FiniteRankBundleCore.coordChange_self,
    TauCeti.FiniteRankBundleCore.coordChange_self,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

/-- Sharp triviality dichotomy for `tautologicalLineCore n`: it is isomorphic to the trivial rank-1
bundle core if and only if `n = 0`. -/
public theorem nonempty_tautologicalLineCore_iso_trivial_iff (n : ℕ) :
    Nonempty
      (tautologicalLineCore n ≅
        TauCeti.FiniteRankBundleCore.trivial ℂ (TauCeti.ComplexProjectiveSpace n) 1) ↔
        n = 0 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · exact False.elim (not_nonempty_tautologicalLineCore_iso_trivial hn h)
  · subst hn
    exact nonempty_tautologicalLineCore_zero_iso_trivial

/-- Over a point (`n = 0`), `tautologicalLineCore 0` is stably trivial, witnessing non-vacuity of
`IsStablyTrivial` and `isStablyTrivial_iff_of_eq_natCast`. -/
public theorem isStablyTrivial_tautologicalLineCore_zero :
    FiniteRankBundleCore.IsStablyTrivial (tautologicalLineCore 0) := by
  obtain ⟨e⟩ := nonempty_tautologicalLineCore_zero_iso_trivial
  exact FiniteRankBundleCore.isStablyTrivial_of_iso_trivial e

end ComplexProjectiveSpace

section ChernClassWitnesses

open DualNumber

/-- Rank augmentation on `DualNumber ℤ = ℤ[ε]` (`ε^2 = 0`), sending `a + bε` to `a`. -/
@[expose]
public def dualNumberRankHom : DualNumber ℤ →+* ℤ :=
  (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom

/-- Dual involution on `DualNumber ℤ`, sending `a + bε` to `a - bε`. -/
@[expose]
public def dualNumberDualHom : DualNumber ℤ →+* DualNumber ℤ :=
  (DualNumber.lift
    ⟨(Algebra.ofId ℤ (DualNumber ℤ), (-ε : DualNumber ℤ)),
      by simp, fun a ↦ Commute.all _ _⟩).toRingHom

/-- First Chern class additive homomorphism on `DualNumber ℤ`, sending `a + bε` to `b`. -/
@[expose]
public def dualNumberChernHom : DualNumber ℤ →+ ℤ :=
  { toFun := TrivSqZeroExt.snd
    map_zero' := rfl
    map_add' := fun _ _ ↦ rfl }

/-- `DualNumber ℤ` with `dualNumberRankHom`, `dualNumberDualHom`, and `dualNumberChernHom` gives
a nontrivial witness of `IsFirstChernHom`, modeling `K^0(ℂℙ^1) ≃ ℤ[ε]/(ε^2)`. -/
public instance instIsFirstChernHomDualNumber :
    IsFirstChernHom dualNumberRankHom dualNumberDualHom dualNumberChernHom where
  map_mul x y := by
    change TrivSqZeroExt.snd (x * y) =
      x.fst • TrivSqZeroExt.snd y + y.fst • TrivSqZeroExt.snd x
    rw [DualNumber.snd_mul, zsmul_eq_mul, zsmul_eq_mul]
    simp [mul_comm]
  map_dual x := by
    change TrivSqZeroExt.snd ((DualNumber.lift
      ⟨(Algebra.ofId ℤ (DualNumber ℤ), (-ε : DualNumber ℤ)),
        by simp, fun a ↦ Commute.all _ _⟩) x) = -x.snd
    rw [DualNumber.lift_apply_apply]
    simp [DualNumber.snd_eps]

/-- Negative witness: replacing the dual involution by `RingHom.id (DualNumber ℤ)` violates
`IsFirstChernHom`, since `dualNumberChernHom (id ε) = 1 ≠ -1`. -/
public theorem not_isFirstChernHom_idDual :
    ¬ IsFirstChernHom dualNumberRankHom (RingHom.id (DualNumber ℤ)) dualNumberChernHom := by
  intro h
  have hd := h.map_dual (ε : DualNumber ℤ)
  change TrivSqZeroExt.snd (ε : DualNumber ℤ) = -TrivSqZeroExt.snd (ε : DualNumber ℤ) at hd
  rw [DualNumber.snd_eps] at hd
  omega

end ChernClassWitnesses

end PaperLib

end

