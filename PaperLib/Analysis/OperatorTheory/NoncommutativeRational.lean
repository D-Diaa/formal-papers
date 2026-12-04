module
public import PaperLib.Analysis.OperatorAlgebras.FreeHardySpace.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Topology.Algebra.Module.Trace

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot

/-!
# Noncommutative Rational Realizations, Kraus Maps, and Evans–Høegh-Krohn Rigidity
Operator-theoretic foundations for noncommutative rational functions regular at the origin and
finite-dimensional Perron–Frobenius theory of irreducible unital completely positive Kraus maps:
1. Block Schur complement kernel isomorphism
   (`PaperLib.ContinuousLinearMap.schurComplementKerEquiv`).
2. Coordinate conjugation (`PaperLib.EuclideanSpace.conjVec`), intertwining CP maps (`psiMap`),
   Kraus maps (`krausMap`, `krausDual`), trace duality, and transpose-channel equivalence.
3. Evans–Høegh-Krohn rigidity (`ker_krausMap_sub_one`, `exists_strictlyPositive_krausDual_fixed`)
   and joint similarity of transposed row coisometries with unitary uniqueness.
4. Kronecker operators (`kronCLM`, `diagEquiv`) and vectorization (`vecEquiv`,
   `kerOneSubSumKronCLMEquivPsiMap`).
5. Descriptor and Fornasini–Marchesini (FM) realizations
   (`PaperLib.NCRational.DescriptorRealization`, `PaperLib.NCRational.FMRealization`), linear
   pencils, Schur-complement eigenspace isomorphism (`eigenspaceEquiv`), canonical NC rational
   inner realization (`ncRationalInnerFM`), and a `Fin 2` witness.

## Main declarations
* `PaperLib.ContinuousLinearMap.schurComplementKerEquiv`,
  `PaperLib.ContinuousLinearMap.finrank_ker_schurComplement_eq`
* `PaperLib.EuclideanSpace.conjVec`, `PaperLib.ContinuousLinearMap.psiMap`,
  `PaperLib.ContinuousLinearMap.krausMap`, `PaperLib.ContinuousLinearMap.krausDual`,
  `PaperLib.ContinuousLinearMap.isRowCoisometry_transpose_iff_krausDual_one`
* `PaperLib.ContinuousLinearMap.ker_krausMap_sub_one`,
  `PaperLib.ContinuousLinearMap.exists_strictlyPositive_krausDual_fixed`,
  `PaperLib.ContinuousLinearMap.exists_isRowCoisometry_similar_transpose`,
  `PaperLib.ContinuousLinearMap.exists_unitary_conj_eq_of_isRowCoisometry_similar_transpose`
* `PaperLib.ContinuousLinearMap.kronCLM`, `PaperLib.ContinuousLinearMap.diagEquiv`,
  `PaperLib.ContinuousLinearMap.vecEquiv`,
  `PaperLib.ContinuousLinearMap.kerOneSubSumKronCLMEquivPsiMap`
* `PaperLib.NCRational.DescriptorRealization`, `PaperLib.NCRational.FMRealization`,
  `PaperLib.NCRational.linearPencil`, `PaperLib.NCRational.FMRealization.eigenspaceEquiv`,
  `PaperLib.NCRational.ncRationalInnerFM`
-/

public section

open scoped InnerProductSpace Matrix

namespace PaperLib

private def kerEquivOfIntertwine {R V W : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] (e : V ≃ₗ[R] W) {F : V →ₗ[R] V} {G : W →ₗ[R] W}
    (h : ∀ x, e (F x) = G (e x)) : LinearMap.ker F ≃ₗ[R] LinearMap.ker G where
  toFun x := ⟨e x.1, by rw [LinearMap.mem_ker, ← h, x.2, map_zero]⟩
  invFun y := ⟨e.symm y.1, by
    rw [LinearMap.mem_ker]; apply e.injective; rw [h, e.apply_symm_apply, map_zero]; exact y.2⟩
  map_add' _ _ := Subtype.ext (map_add e _ _); map_smul' _ _ := Subtype.ext (map_smul e _ _)
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)

/-! ### 1. Block Schur complement kernel isomorphism -/

namespace ContinuousLinearMap
open _root_.ContinuousLinearMap
section SchurComplement
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
/-- **Block Schur complement kernel isomorphism.** Given automorphisms $A : E \simeq E$ and
$D : F \simeq F$ and maps $B : F \to E$, $C : E \to F$,
$\ker(A - B D^{-1} C) \simeq \ker(D - C A^{-1} B)$ via $v \mapsto D^{-1}(C v)$ and
$w \mapsto A^{-1}(B w)$. -/
noncomputable def schurComplementKerEquiv (A : E ≃L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F)
    (D : F ≃L[𝕜] F) :
    LinearMap.ker ((A : E →L[𝕜] E) - B.comp ((D.symm : F →L[𝕜] F).comp C)).toLinearMap ≃ₗ[𝕜]
      LinearMap.ker ((D : F →L[𝕜] F) - C.comp ((A.symm : E →L[𝕜] E).comp B)).toLinearMap where
  toFun v := ⟨D.symm (C v.1), by
    have hv : A v.1 = B (D.symm (C v.1)) := sub_eq_zero.mp v.2
    change D (D.symm (C v.1)) - C (A.symm (B (D.symm (C v.1)))) = 0
    rw [D.apply_symm_apply, ← hv, A.symm_apply_apply, sub_self]⟩
  invFun w := ⟨A.symm (B w.1), by
    have hw : D w.1 = C (A.symm (B w.1)) := sub_eq_zero.mp w.2
    change A (A.symm (B w.1)) - B (D.symm (C (A.symm (B w.1)))) = 0
    rw [A.apply_symm_apply, ← hw, D.symm_apply_apply, sub_self]⟩
  map_add' _ _ := Subtype.ext (by simp only [Submodule.coe_add, map_add])
  map_smul' _ _ := Subtype.ext (by simp only [SetLike.val_smul, map_smul, RingHom.id_apply])
  left_inv v := Subtype.ext <| by
    have hv : A v.1 = B (D.symm (C v.1)) := sub_eq_zero.mp v.2
    change A.symm (B (D.symm (C v.1))) = v.1; rw [← hv, A.symm_apply_apply]
  right_inv w := Subtype.ext <| by
    have hw : D w.1 = C (A.symm (B w.1)) := sub_eq_zero.mp w.2
    change D.symm (C (A.symm (B w.1))) = w.1; rw [← hw, D.symm_apply_apply]
lemma schurComplementKerEquiv_apply (A : E ≃L[𝕜] E) (B : F →L[𝕜] E)
    (C : E →L[𝕜] F) (D : F ≃L[𝕜] F)
    (v : LinearMap.ker ((A : E →L[𝕜] E) - B.comp ((D.symm : F →L[𝕜] F).comp C)).toLinearMap) :
    ((schurComplementKerEquiv A B C D v : _) : F) = D.symm (C v.1) := by rfl
lemma schurComplementKerEquiv_symm_apply (A : E ≃L[𝕜] E) (B : F →L[𝕜] E)
    (C : E →L[𝕜] F) (D : F ≃L[𝕜] F)
    (w : LinearMap.ker ((D : F →L[𝕜] F) - C.comp ((A.symm : E →L[𝕜] E).comp B)).toLinearMap) :
    (((schurComplementKerEquiv A B C D).symm w : _) : E) = A.symm (B w.1) := by rfl
/-- The two Schur complements have nontrivial kernels simultaneously. -/
theorem nontrivial_ker_schurComplement_iff (A : E ≃L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F)
    (D : F ≃L[𝕜] F) :
    Nontrivial
        (LinearMap.ker ((A : E →L[𝕜] E) - B.comp ((D.symm : F →L[𝕜] F).comp C)).toLinearMap) ↔
      Nontrivial
        (LinearMap.ker ((D : F →L[𝕜] F) - C.comp ((A.symm : E →L[𝕜] E).comp B)).toLinearMap) :=
  (schurComplementKerEquiv A B C D).toEquiv.nontrivial_congr
/-- The kernels of the two Schur complements have equal `Module.finrank`. -/
theorem finrank_ker_schurComplement_eq (A : E ≃L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F)
    (D : F ≃L[𝕜] F) :
    Module.finrank 𝕜
        (LinearMap.ker ((A : E →L[𝕜] E) - B.comp ((D.symm : F →L[𝕜] F).comp C)).toLinearMap) =
      Module.finrank 𝕜
        (LinearMap.ker ((D : F →L[𝕜] F) - C.comp ((A.symm : E →L[𝕜] E).comp B)).toLinearMap) :=
  (schurComplementKerEquiv A B C D).finrank_eq
end SchurComplement
end ContinuousLinearMap

/-! ### 2. Entrywise conjugation, intertwining CP maps, Kraus maps, and unital quantum channels -/

namespace EuclideanSpace
/-- Entrywise complex conjugation on `EuclideanSpace ℂ ι`, as an involutive real-linear isometry. -/
noncomputable def conjVec (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι where
  toFun x := WithLp.toLp 2 (fun i ↦ star (x i)); invFun x := WithLp.toLp 2 (fun i ↦ star (x i))
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp [Complex.real_smul]
  left_inv _ := by ext i; simp
  right_inv _ := by ext i; simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
section ConjVec
variable {ι : Type*} [Fintype ι]
lemma conjVec_def (x : EuclideanSpace ℂ ι) :
    conjVec ι x = WithLp.toLp 2 (fun i ↦ star (x i)) := by rfl
@[simp, grind =] lemma conjVec_apply (x : EuclideanSpace ℂ ι) (i : ι) :
    conjVec ι x i = star (x i) := by rfl
@[simp] lemma conjVec_symm : (conjVec ι).symm = conjVec ι := by rfl
@[simp] lemma conjVec_conjVec (x : EuclideanSpace ℂ ι) : conjVec ι (conjVec ι x) = x := by
  ext i; simp
theorem conjVec_smul (c : ℂ) (x : EuclideanSpace ℂ ι) :
    conjVec ι (c • x) = star c • conjVec ι x := by ext i; simp
theorem inner_conjVec (x y : EuclideanSpace ℂ ι) : ⟪conjVec ι x, conjVec ι y⟫_ℂ = ⟪y, x⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
theorem conjVec_toEuclideanCLM [DecidableEq ι] (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    conjVec ι (Matrix.toEuclideanCLM (𝕜 := ℂ) A x) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (A.map star) (conjVec ι x) := by
  ext i
  rw [conjVec_apply, Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply, star_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [star_mul']
end ConjVec
end EuclideanSpace
namespace ContinuousLinearMap
open _root_.ContinuousLinearMap
section PsiMap
variable {E H ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
/-- The intertwining completely positive map $\psi_{Y, Z}(X) = \sum_{j \in \iota} Y_j X Z_j^*$. -/
noncomputable def psiMap (Y : ι → (H →L[ℂ] H)) (Z : ι → (E →L[ℂ] E)) :
    (E →L[ℂ] H) →L[ℂ] (E →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ ∑ j : ι, (Y j).comp (X.comp (Z j).adjoint)
      map_add' := fun _ _ ↦ by simp [comp_add, add_comp, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [smul_comp, Finset.smul_sum] }
    (∑ j : ι, ‖Y j‖ * ‖Z j‖) fun X ↦ (norm_sum_le _ _).trans <| by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 := opNorm_comp_le (Y j) (X.comp (Z j).adjoint)
      have h2 := opNorm_comp_le X (Z j).adjoint
      rw [LinearIsometryEquiv.norm_map adjoint (Z j)] at h2
      linarith [h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))]
lemma psiMap_def (Y : ι → (H →L[ℂ] H)) (Z : ι → (E →L[ℂ] E)) (X : E →L[ℂ] H) :
    psiMap Y Z X = ∑ j : ι, (Y j).comp (X.comp (Z j).adjoint) := by rfl
@[simp, grind =] lemma psiMap_apply (Y : ι → (H →L[ℂ] H)) (Z : ι → (E →L[ℂ] E)) (X : E →L[ℂ] H) :
    psiMap Y Z X = ∑ j : ι, (Y j).comp (X.comp (Z j).adjoint) := by rfl
/-- Right similarity equivariance of `psiMap`. -/
theorem psiMap_conj_right {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [CompleteSpace E'] (Y : ι → (H →L[ℂ] H)) (Z : ι → (E →L[ℂ] E)) (S : E ≃L[ℂ] E')
    (X : E →L[ℂ] H) :
    psiMap Y (fun j ↦ (S : E →L[ℂ] E').comp ((Z j).comp (S.symm : E' →L[ℂ] E)))
        (X.comp (S : E →L[ℂ] E').adjoint) = (psiMap Y Z X).comp (S : E →L[ℂ] E').adjoint := by
  ext x; simp only [psiMap_apply, sum_apply, comp_apply, adjoint_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (S : E →L[ℂ] E').adjoint.comp (S.symm : E' →L[ℂ] E).adjoint = 1 := by
    rw [← adjoint_comp, show (S.symm : E' →L[ℂ] E).comp (S : E →L[ℂ] E') = 1 from by ext y; simp,
      ← star_eq_adjoint, star_one]
  simpa only [comp_apply, one_def, id_apply] using
    congrArg (fun f : E →L[ℂ] E ↦ Y j (X (f ((Z j).adjoint ((S : E →L[ℂ] E').adjoint x))))) h1
/-- Right conjugation induces a linear isomorphism on fixed-point spaces of `psiMap`. -/
noncomputable def kerOneSubPsiMapConjRight {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℂ E'] [CompleteSpace E'] (Y : ι → (H →L[ℂ] H)) (Z : ι → (E →L[ℂ] E))
    (S : E ≃L[ℂ] E') :
    LinearMap.ker (1 - psiMap Y Z).toLinearMap ≃ₗ[ℂ]
      LinearMap.ker (1 - psiMap Y (fun j ↦
        (S : E →L[ℂ] E').comp ((Z j).comp (S.symm : E' →L[ℂ] E)))).toLinearMap :=
  kerEquivOfIntertwine
    { toFun := fun X ↦ X.comp (S : E →L[ℂ] E').adjoint
      invFun := fun X' ↦ X'.comp (S.symm : E' →L[ℂ] E).adjoint
      map_add' := fun _ _ ↦ add_comp _ _ _, map_smul' := fun _ _ ↦ smul_comp _ _ _
      left_inv := fun X ↦ by
        dsimp only; rw [comp_assoc, ← adjoint_comp, show (S.symm : E' →L[ℂ] E).comp
          (S : E →L[ℂ] E') = 1 from by ext y; simp, ← star_eq_adjoint, star_one]; ext y; rfl
      right_inv := fun X' ↦ by
        dsimp only; rw [comp_assoc, ← adjoint_comp, show (S : E →L[ℂ] E').comp
          (S.symm : E' →L[ℂ] E) = 1 from by ext y; simp, ← star_eq_adjoint, star_one]; ext y; rfl }
    fun X ↦ by
      change (X - psiMap Y Z X).comp (S : E →L[ℂ] E').adjoint =
        X.comp (S : E →L[ℂ] E').adjoint - psiMap Y _ (X.comp (S : E →L[ℂ] E').adjoint)
      rw [sub_comp, psiMap_conj_right]
/-- Left similarity equivariance of `psiMap`. -/
theorem psiMap_conj_left {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (Y : ι → (H →L[ℂ] H)) (Z : ι → (E →L[ℂ] E)) (S : H ≃L[ℂ] H') (X : E →L[ℂ] H) :
    psiMap (fun j ↦ (S : H →L[ℂ] H').comp ((Y j).comp (S.symm : H' →L[ℂ] H))) Z
        ((S : H →L[ℂ] H').comp X) = (S : H →L[ℂ] H').comp (psiMap Y Z X) := by
  ext x; simp [psiMap_apply, sum_apply, map_sum]
/-- Left conjugation induces a linear isomorphism on fixed-point spaces of `psiMap`. -/
noncomputable def kerOneSubPsiMapConjLeft {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] (Y : ι → (H →L[ℂ] H)) (Z : ι → (E →L[ℂ] E)) (S : H ≃L[ℂ] H') :
    LinearMap.ker (1 - psiMap Y Z).toLinearMap ≃ₗ[ℂ]
      LinearMap.ker (1 - psiMap (fun j ↦
        (S : H →L[ℂ] H').comp ((Y j).comp (S.symm : H' →L[ℂ] H))) Z).toLinearMap :=
  kerEquivOfIntertwine
    { toFun := fun X ↦ (S : H →L[ℂ] H').comp X, invFun := fun X' ↦ (S.symm : H' →L[ℂ] H).comp X'
      map_add' := fun _ _ ↦ comp_add _ _ _, map_smul' := fun _ _ ↦ comp_smul _ _ _
      left_inv := fun _ ↦ by ext x; simp, right_inv := fun _ ↦ by ext x; simp }
    fun X ↦ by
      change (S : H →L[ℂ] H').comp (X - psiMap Y Z X) =
        (S : H →L[ℂ] H').comp X - psiMap _ Z ((S : H →L[ℂ] H').comp X)
      rw [comp_sub, psiMap_conj_left]
end PsiMap
section KrausMap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι]
/-- The Kraus completely positive map $\Phi_T(X) = \sum_{j \in \iota} T_j X T_j^*$. -/
noncomputable def krausMap (T : ι → (H →L[ℂ] H)) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := psiMap T T
lemma krausMap_def (T : ι → (H →L[ℂ] H)) : krausMap T = psiMap T T := by rfl
@[simp, grind =] lemma krausMap_apply (T : ι → (H →L[ℂ] H)) (X : H →L[ℂ] H) :
    krausMap T X = ∑ j : ι, T j * X * (T j).adjoint := by
  change ∑ j : ι, (T j).comp (X.comp (T j).adjoint) = _
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_def, comp_assoc]
lemma krausMap_adjoint (T : ι → (H →L[ℂ] H)) (X : H →L[ℂ] H) :
    (krausMap T X).adjoint = krausMap T X.adjoint := by
  rw [krausMap_apply, krausMap_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [mul_def, adjoint_comp, adjoint_adjoint, comp_assoc]
/-- The Kraus map preserves positive operators. -/
theorem krausMap_isPositive (T : ι → (H →L[ℂ] H)) {X : H →L[ℂ] H} (hX : X.IsPositive) :
    (krausMap T X).IsPositive := by
  rw [isPositive_iff_complex] at hX ⊢; intro x
  have hinner : ⟪krausMap T X x, x⟫_ℂ = ∑ j : ι, ⟪X ((T j).adjoint x), (T j).adjoint x⟫_ℂ := by
    rw [krausMap_apply, sum_apply, sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ by
      change ⟪T j (X ((T j).adjoint x)), x⟫_ℂ = _; rw [← adjoint_inner_right]
  rw [hinner, map_sum, Complex.ofReal_sum]
  exact ⟨Finset.sum_congr rfl fun j _ ↦ (hX ((T j).adjoint x)).1,
    Finset.sum_nonneg fun j _ ↦ (hX ((T j).adjoint x)).2⟩
/-- `krausMap T` is unital if and only if `T` is a row coisometry. -/
theorem krausMap_one_eq_one_iff (T : ι → (H →L[ℂ] H)) : krausMap T 1 = 1 ↔ IsRowCoisometry T := by
  rw [krausMap_apply, isRowCoisometry_iff]; simp only [mul_one]
/-- The dual Kraus map $\Phi_T^*(X) = \sum_{j \in \iota} T_j^* X T_j$. -/
noncomputable def krausDual (T : ι → (H →L[ℂ] H)) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  krausMap (fun j ↦ (T j).adjoint)
lemma krausDual_def (T : ι → (H →L[ℂ] H)) :
    krausDual T = krausMap (fun j ↦ (T j).adjoint) := by rfl
@[simp, grind =] lemma krausDual_apply (T : ι → (H →L[ℂ] H)) (X : H →L[ℂ] H) :
    krausDual T X = ∑ j : ι, (T j).adjoint * X * T j := by
  rw [krausDual_def, krausMap_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [adjoint_adjoint]
lemma krausDual_adjoint (T : ι → (H →L[ℂ] H)) (X : H →L[ℂ] H) :
    (krausDual T X).adjoint = krausDual T X.adjoint := krausMap_adjoint _ X
/-- The dual Kraus map preserves positive operators. -/
theorem krausDual_isPositive (T : ι → (H →L[ℂ] H)) {X : H →L[ℂ] H} (hX : X.IsPositive) :
    (krausDual T X).IsPositive := krausMap_isPositive _ hX
/-- **Trace duality between `krausMap` and `krausDual`.** -/
theorem traceCLM_mul_krausMap [FiniteDimensional ℂ H] (T : ι → (H →L[ℂ] H)) (X Y : H →L[ℂ] H) :
    TauCeti.traceCLM ℂ H (X * krausMap T Y) = TauCeti.traceCLM ℂ H (krausDual T X * Y) := by
  rw [krausMap_apply, krausDual_apply, Finset.mul_sum, Finset.sum_mul, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simpa only [mul_def, comp_assoc] using traceCLM_comp_comm (X * T j * Y) (T j).adjoint
/-- For a row coisometry `T` on a finite-dimensional space, `krausDual T` preserves trace. -/
theorem traceCLM_krausDual [FiniteDimensional ℂ H] {T : ι → (H →L[ℂ] H)} (hT : IsRowCoisometry T)
    (X : H →L[ℂ] H) : TauCeti.traceCLM ℂ H (krausDual T X) = TauCeti.traceCLM ℂ H X := by
  have h := traceCLM_mul_krausMap T X 1
  rw [(krausMap_one_eq_one_iff T).mpr hT, mul_one, mul_one] at h; exact h.symm
end KrausMap
section ChannelEquiv
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
private lemma sum_toEuclideanCLM_mul_adjoint (A : ι → Matrix κ κ ℂ) :
    ∑ j : ι, Matrix.toEuclideanCLM (𝕜 := ℂ) (A j) *
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (A j)).adjoint =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (∑ j : ι, A j * (A j)ᴴ) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.adjoint_toEuclideanCLM, ← map_mul]
/-- For a matrix tuple `T`, `Tᵀ` is a row coisometry iff `Tᴴ` is a row coisometry. -/
theorem isRowCoisometry_transpose_iff_adjoint (T : ι → Matrix κ κ ℂ) :
    IsRowCoisometry (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)ᵀ) ↔
      IsRowCoisometry (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)ᴴ) := by
  rw [isRowCoisometry_iff, isRowCoisometry_iff, sum_toEuclideanCLM_mul_adjoint,
    sum_toEuclideanCLM_mul_adjoint, ← map_one (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)),
    EquivLike.apply_eq_iff_eq, EquivLike.apply_eq_iff_eq]
  have h1 : ∑ j : ι, (T j)ᵀ * ((T j)ᵀ)ᴴ = (∑ j : ι, (T j)ᴴ * T j)ᵀ := by
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_mul]; rfl
  rw [h1]; simp only [Matrix.conjTranspose_conjTranspose]
  exact ⟨fun h ↦ by simpa using congrArg Matrix.transpose h,
    fun h ↦ by rw [h, Matrix.transpose_one]⟩
/-- **Unital quantum channel characterization.** `Tᵀ` is a row coisometry iff
`krausDual T 1 = 1`. -/
theorem isRowCoisometry_transpose_iff_krausDual_one (T : ι → Matrix κ κ ℂ) :
    IsRowCoisometry (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)ᵀ) ↔
      krausDual (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)) 1 = 1 := by
  rw [isRowCoisometry_transpose_iff_adjoint, ← krausMap_one_eq_one_iff, krausDual_def]
  simp only [Matrix.adjoint_toEuclideanCLM]
end ChannelEquiv

/-! ### 3. Evans–Høegh-Krohn Perron–Frobenius rigidity and SSS joint similarity -/
section PositiveHelpers
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
private lemma eq_zero_of_isPositive_re_inner_eq_zero {P : K →L[ℂ] K} (hP : P.IsPositive)
    {x : K} (hx : (⟪P x, x⟫_ℂ).re = 0) : P x = 0 := by
  have h0 : hP.toLinearMap.sqrt x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp <| by
    rw [hP.toLinearMap.norm_sqrt_apply_sq x]; exact hx)
  change (P : K →ₗ[ℂ] K) x = 0; rw [← hP.toLinearMap.sqrt_sq, LinearMap.comp_apply, h0, map_zero]
private lemma opNorm_le_re_traceCLM_of_isPositive {Q : K →L[ℂ] K} (hQ : Q.IsPositive) :
    ‖Q‖ ≤ (TauCeti.traceCLM ℂ K Q).re := by
  have hQsym := hQ.toLinearMap.isSymmetric; set n := Module.finrank ℂ K
  let b := hQsym.eigenvectorBasis (rfl : Module.finrank ℂ K = n)
  let lam := hQsym.eigenvalues (rfl : Module.finrank ℂ K = n)
  have hQb (i : Fin n) : Q (b i) = (lam i : ℂ) • b i := hQsym.apply_eigenvectorBasis rfl i
  have hlam (i : Fin n) : 0 ≤ lam i := by
    have h := hQ.re_inner_nonneg_left (b i)
    rw [hQb i, inner_smul_left, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h; simpa using h
  have htr : (TauCeti.traceCLM ℂ K Q).re = ∑ i : Fin n, lam i := by
    rw [TauCeti.traceCLM_apply, LinearMap.trace_eq_sum_inner (Q : K →ₗ[ℂ] K) b, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change (⟪b i, Q (b i)⟫_ℂ).re = lam i
      rw [hQb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have htr0 : 0 ≤ (TauCeti.traceCLM ℂ K Q).re := htr ▸ Finset.sum_nonneg fun i _ ↦ hlam i
  refine opNorm_le_bound Q htr0 fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg htr0 (norm_nonneg _)), mul_pow,
    ← b.sum_sq_norm_inner_right (Q x), ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hinner : ⟪b i, Q x⟫_ℂ = (lam i : ℂ) * ⟪b i, x⟫_ℂ := by
    change ⟪b i, (Q : K →ₗ[ℂ] K) x⟫_ℂ = _; rw [← hQsym (b i) x]
    change ⟪Q (b i), x⟫_ℂ = _; rw [hQb i, inner_smul_left, Complex.conj_ofReal]
  rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam i), mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (hlam i) htr0).mpr <|
    htr ▸ Finset.single_le_sum (fun j _ ↦ hlam j) (Finset.mem_univ i)) (sq_nonneg _)
end PositiveHelpers
section EvansHoeghKrohn
variable {K ι : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [FiniteDimensional ℂ K] [Fintype ι]
private lemma eq_smul_one_of_krausMap_eq_self_sa {Z : ι → (K →L[ℂ] K)}
    (hcoiso : IsRowCoisometry Z) (hirr : IsIrreducibleTuple Z)
    {A : K →L[ℂ] K} (hAsa : IsSelfAdjoint A) (hAfix : krausMap Z A = A) :
    ∃ r : ℝ, A = (r : ℂ) • 1 := by
  have : Nontrivial K := hirr.nontrivial
  have hAsym : (A : K →ₗ[ℂ] K).IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hAsa
  set n := Module.finrank ℂ K; have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  let b := hAsym.eigenvectorBasis (rfl : Module.finrank ℂ K = n)
  let lam := hAsym.eigenvalues (rfl : Module.finrank ℂ K = n)
  have hAb (i : Fin n) : A (b i) = (lam i : ℂ) • b i := hAsym.apply_eigenvectorBasis rfl i
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ lam Finset.univ_nonempty
  set r : ℝ := lam i₀; let P : K →L[ℂ] K := (r : ℂ) • 1 - A
  have hPpos : P.IsPositive := by
    rw [isPositive_iff_complex]; intro x
    have hPx : P x = ∑ i : Fin n, (((r - lam i : ℝ) : ℂ) * ⟪b i, x⟫_ℂ) • b i := by
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, show P (b i) = ((r - lam i : ℝ) : ℂ) • b i from by
        change (r : ℂ) • b i - A (b i) = _; rw [hAb i, Complex.ofReal_sub, sub_smul],
        smul_smul, mul_comm]
    have hinner : ⟪P x, x⟫_ℂ = ((∑ i : Fin n, (r - lam i) * ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [hPx, sum_inner, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, map_mul, Complex.conj_ofReal, mul_assoc,
        ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
    rw [hinner, RCLike.re_to_complex, Complex.ofReal_re]
    exact ⟨rfl, Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sub_nonneg.mpr (hi₀ i (Finset.mem_univ i))) (sq_nonneg _)⟩
  have hPfix : krausMap Z P = P := by
    change krausMap Z ((r : ℂ) • 1 - A) = _
    rw [map_sub, map_smul, (krausMap_one_eq_one_iff Z).mpr hcoiso, hAfix]
  have hker_inv : ∀ j : ι, ∀ x ∈ LinearMap.ker P.toLinearMap,
      (Z j).adjoint x ∈ LinearMap.ker P.toLinearMap := fun j x hx ↦ by
    have hsum0 : ∑ k : ι, (⟪P ((Z k).adjoint x), (Z k).adjoint x⟫_ℂ).re = 0 := by
      have h0 : (⟪krausMap Z P x, x⟫_ℂ).re = 0 := by
        rw [hPfix, show P x = 0 from hx, inner_zero_left, Complex.zero_re]
      rw [krausMap_apply, sum_apply, sum_inner, Complex.re_sum] at h0
      simpa only [mul_def, comp_apply, ← adjoint_inner_right] using h0
    exact eq_zero_of_isPositive_re_inner_eq_zero hPpos
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hPpos.re_inner_nonneg_left _).mp hsum0 j
        (Finset.mem_univ j))
  have hbi₀ : b i₀ ∈ LinearMap.ker P.toLinearMap := by
    change (r : ℂ) • b i₀ - A (b i₀) = 0; rw [hAb i₀, sub_self]
  have htop : LinearMap.ker P.toLinearMap = ⊤ :=
    (((isIrreducibleTuple_iff_forall_submodule _).mp
      ((isIrreducibleTuple_adjoint_iff Z).mpr hirr)).2 _ hker_inv).resolve_left fun hbot ↦
      b.orthonormal.ne_zero i₀ (by rwa [hbot, Submodule.mem_bot] at hbi₀)
  refine ⟨r, ext fun x ↦ ?_⟩
  exact (sub_eq_zero.mp (LinearMap.mem_ker.mp (htop.symm ▸ trivial) : P x = 0)).symm
/-- **Evans–Høegh-Krohn fixed-point uniqueness.** Every fixed point of `krausMap Z` for an
irreducible finite-dimensional row coisometry `Z` is a scalar multiple of the identity. -/
theorem eq_smul_one_of_krausMap_eq_self {Z : ι → (K →L[ℂ] K)} (hcoiso : IsRowCoisometry Z)
    (hirr : IsIrreducibleTuple Z) {X : K →L[ℂ] K} (hX : krausMap Z X = X) :
    ∃ c : ℂ, X = c • 1 := by
  let A : K →L[ℂ] K := (2 : ℂ)⁻¹ • (X + X.adjoint)
  let B : K →L[ℂ] K := (-(Complex.I / 2)) • (X - X.adjoint)
  have h2 : starRingEnd ℂ (2 : ℂ) = 2 := by rw [map_ofNat]
  have hAsa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, star_eq_adjoint, map_smulₛₗ, map_add, adjoint_adjoint, add_comm]
    simp [A, h2]
  have hBsa : IsSelfAdjoint B := by
    rw [IsSelfAdjoint, star_eq_adjoint, map_smulₛₗ, map_sub, adjoint_adjoint,
      show starRingEnd ℂ (-(Complex.I / 2)) = Complex.I / 2 by simp [h2, neg_div],
      ← neg_sub, smul_neg, ← neg_smul]
  obtain ⟨a, ha⟩ := eq_smul_one_of_krausMap_eq_self_sa hcoiso hirr hAsa
    (by simp only [A, map_smul, map_add, ← krausMap_adjoint, hX])
  obtain ⟨b, hb⟩ := eq_smul_one_of_krausMap_eq_self_sa hcoiso hirr hBsa
    (by simp only [B, map_smul, map_sub, ← krausMap_adjoint, hX])
  refine ⟨(a : ℂ) + Complex.I * (b : ℂ), ?_⟩
  rw [add_smul, ← smul_smul, ← ha, ← hb]; ext x
  simp only [A, B, add_apply, sub_apply, smul_apply, smul_smul,
    show Complex.I * -(Complex.I / 2) = (2 : ℂ)⁻¹ by
      rw [mul_neg, mul_div_assoc', Complex.I_mul_I]; ring]
  module
/-- The fixed-point space `ker (krausMap Z - 1)` is the complex line spanned by `1`. -/
theorem ker_krausMap_sub_one {Z : ι → (K →L[ℂ] K)} (hcoiso : IsRowCoisometry Z)
    (hirr : IsIrreducibleTuple Z) :
    LinearMap.ker (krausMap Z - 1).toLinearMap = Submodule.span ℂ {(1 : K →L[ℂ] K)} := by
  ext X; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  change krausMap Z X - X = 0 ↔ ∃ c : ℂ, c • (1 : K →L[ℂ] K) = X; rw [sub_eq_zero]
  refine ⟨fun h ↦ let ⟨c, hc⟩ := eq_smul_one_of_krausMap_eq_self hcoiso hirr h; ⟨c, hc.symm⟩, ?_⟩
  rintro ⟨c, rfl⟩; rw [map_smul, (krausMap_one_eq_one_iff Z).mpr hcoiso]
/-- `ker (krausMap Z - 1)` is one-dimensional for an irreducible row coisometry `Z`. -/
theorem finrank_ker_krausMap_sub_one {Z : ι → (K →L[ℂ] K)} (hcoiso : IsRowCoisometry Z)
    (hirr : IsIrreducibleTuple Z) :
    Module.finrank ℂ (LinearMap.ker (krausMap Z - 1).toLinearMap) = 1 := by
  have : Nontrivial K := hirr.nontrivial
  rw [ker_krausMap_sub_one hcoiso hirr, finrank_span_singleton one_ne_zero]
/-- **Trace-duality eigenspace dimension equality.** `ker (krausDual T - 1)` and
`ker (krausMap T - 1)` have equal complex dimension on any finite-dimensional Hilbert space. -/
theorem finrank_ker_krausDual_sub_one_eq (T : ι → (K →L[ℂ] K)) :
    Module.finrank ℂ (LinearMap.ker (krausDual T - 1).toLinearMap) =
      Module.finrank ℂ (LinearMap.ker (krausMap T - 1).toLinearMap) := by
  let V := K →L[ℂ] K
  let pair : V →ₗ[ℂ] Module.Dual ℂ V :=
    { toFun := fun X ↦
        { toFun := fun Y ↦ TauCeti.traceCLM ℂ K (X * Y)
          map_add' := fun _ _ ↦ by rw [mul_add, map_add]
          map_smul' := fun _ _ ↦ by rw [mul_smul_comm, map_smul]; rfl }
      map_add' := fun X₁ X₂ ↦ LinearMap.ext fun Y ↦ by
        change TauCeti.traceCLM ℂ K ((X₁ + X₂) * Y) =
          TauCeti.traceCLM ℂ K (X₁ * Y) + TauCeti.traceCLM ℂ K (X₂ * Y)
        rw [add_mul, map_add]
      map_smul' := fun c X ↦ LinearMap.ext fun Y ↦ by
        change TauCeti.traceCLM ℂ K ((c • X) * Y) = c * TauCeti.traceCLM ℂ K (X * Y)
        rw [smul_mul_assoc, map_smul, smul_eq_mul] }
  have hpair_inj : Function.Injective pair := (injective_iff_map_eq_zero pair).mpr fun X hX ↦ by
    let b := stdOrthonormalBasis ℂ K
    have hre : (TauCeti.traceCLM ℂ K (X * X.adjoint)).re = 0 := by
      simpa [pair] using congrArg Complex.re (LinearMap.congr_fun hX X.adjoint)
    have hsum : ∑ i, ‖X.adjoint (b i)‖ ^ 2 = 0 := by
      rw [TauCeti.traceCLM_apply, LinearMap.trace_eq_sum_inner _ b, Complex.re_sum] at hre
      rw [← hre]; exact Finset.sum_congr rfl fun i _ ↦ by
        change ‖X.adjoint (b i)‖ ^ 2 = (⟪b i, X (X.adjoint (b i))⟫_ℂ).re
        rw [← adjoint_inner_left, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
    have hadj0 : X.adjoint = 0 := ContinuousLinearMap.coe_injective <| b.toBasis.ext fun i ↦ by
      simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)))
    simpa using congrArg adjoint hadj0
  let e : V ≃ₗ[ℂ] Module.Dual ℂ V := LinearEquiv.ofBijective pair ⟨hpair_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℂ) (V := V)).symm).mp hpair_inj⟩
  have hker := kerEquivOfIntertwine e (F := (krausDual T - 1).toLinearMap)
    (G := (krausMap T - 1).toLinearMap.dualMap) fun X ↦ LinearMap.ext fun Y ↦ by
      change TauCeti.traceCLM ℂ K ((krausDual T X - X) * Y) =
        TauCeti.traceCLM ℂ K (X * (krausMap T Y - Y))
      rw [sub_mul, mul_sub, map_sub, map_sub, traceCLM_mul_krausMap]
  have h1 := LinearMap.finrank_range_add_finrank_ker (krausMap T - 1).toLinearMap
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (LinearMap.range (krausMap T - 1).toLinearMap)
  have h3 : Module.finrank ℂ (LinearMap.ker (krausDual T - 1).toLinearMap) =
      Module.finrank ℂ (LinearMap.range (krausMap T - 1).toLinearMap).dualAnnihilator := by
    rw [hker.finrank_eq, LinearMap.ker_dualMap_eq_dualAnnihilator_range]
  omega
/-- **Evans–Høegh-Krohn existence and strict positivity of the dual fixed point.** For an
irreducible finite-dimensional row coisometry `Z`, there exists a strictly positive invertible
operator $P$ fixed by `krausDual Z` with `ker (krausDual Z - 1) = ℂ ∙ P`. -/
theorem exists_strictlyPositive_krausDual_fixed {Z : ι → (K →L[ℂ] K)} (hcoiso : IsRowCoisometry Z)
    (hirr : IsIrreducibleTuple Z) :
    ∃ P : K →L[ℂ] K,
      P.IsPositive ∧ (∀ x : K, x ≠ 0 → 0 < (⟪P x, x⟫_ℂ).re) ∧ IsUnit P ∧
        krausDual Z P = P ∧ LinearMap.ker (krausDual Z - 1).toLinearMap = Submodule.span ℂ {P} := by
  have : Nontrivial K := hirr.nontrivial
  have : ProperSpace (K →L[ℂ] K) := FiniteDimensional.proper ℂ (K →L[ℂ] K)
  have hpos_smul {Q : K →L[ℂ] K} (hQ : Q.IsPositive) {r : ℝ} (hr : 0 ≤ r) :
      ((r : ℂ) • Q).IsPositive := by
    rw [isPositive_iff_complex] at hQ ⊢; intro x
    rw [smul_apply, inner_smul_left, Complex.conj_ofReal, ← (hQ x).1, ← Complex.ofReal_mul]
    exact ⟨by simp, by simpa using mul_nonneg hr (hQ x).2⟩
  let S : Set (K →L[ℂ] K) := {Q | Q.IsPositive ∧ TauCeti.traceCLM ℂ K Q = 1}
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded
    (((by
      have heq : {Q : K →L[ℂ] K | Q.IsPositive} =
          ⋂ x : K, {Q : K →L[ℂ] K | (⟪Q x, x⟫_ℂ).re = ⟪Q x, x⟫_ℂ} ∩
            {Q : K →L[ℂ] K | 0 ≤ (⟪Q x, x⟫_ℂ).re} := by ext Q; simp [isPositive_iff_complex]
      rw [heq]; refine isClosed_iInter fun x ↦ IsClosed.inter
        (isClosed_eq (Complex.continuous_ofReal.comp
          (Complex.continuous_re.comp ((apply ℂ K x).continuous.inner continuous_const)))
          ((apply ℂ K x).continuous.inner continuous_const))
        (isClosed_le continuous_const
          (Complex.continuous_re.comp ((apply ℂ K x).continuous.inner continuous_const)))
      : IsClosed {Q : K →L[ℂ] K | Q.IsPositive})).inter
      (isClosed_eq (TauCeti.traceCLM ℂ K).continuous continuous_const))
    ((Metric.isBounded_closedBall (x := (0 : K →L[ℂ] K)) (r := 1)).subset fun Q hQ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (opNorm_le_re_traceCLM_of_isPositive hQ.1).trans (by rw [hQ.2]; simp))
  have hdim_ne : (Module.finrank ℂ K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  let Q₀ : K →L[ℂ] K := (((Module.finrank ℂ K : ℝ)⁻¹ : ℝ) : ℂ) • (1 : K →L[ℂ] K)
  have hQ₀_mem : Q₀ ∈ S := ⟨hpos_smul isPositive_one (by positivity), by
    have h1 : ((1 : K →L[ℂ] K) : K →ₗ[ℂ] K) = LinearMap.id := rfl
    rw [map_smul, TauCeti.traceCLM_apply, h1, LinearMap.trace_id, Complex.ofReal_inv,
      Complex.ofReal_natCast, smul_eq_mul, inv_mul_cancel₀ hdim_ne]⟩
  let Φ := krausDual Z
  have hpow_mem (k : ℕ) : (Φ^[k]) Q₀ ∈ S := by
    induction k with
    | zero => exact hQ₀_mem
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨krausDual_isPositive Z ih.1, (traceCLM_krausDual hcoiso _).trans ih.2⟩
  let seq (N : ℕ) : K →L[ℂ] K :=
    ((((N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k ∈ Finset.range (N + 1), (Φ^[k]) Q₀
  have hseq_mem (N : ℕ) : seq N ∈ S := by
    have hNne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    refine ⟨hpos_smul ?_ (by positivity), ?_⟩
    · rw [isPositive_iff_complex]; intro x; rw [sum_apply, sum_inner,
        show ∑ k ∈ Finset.range (N + 1), ⟪(Φ^[k]) Q₀ x, x⟫_ℂ =
          ((∑ k ∈ Finset.range (N + 1), (⟪(Φ^[k]) Q₀ x, x⟫_ℂ).re : ℝ) : ℂ) from by
            rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun k _ ↦
              ((isPositive_iff_complex _).mp (hpow_mem k).1 x).1.symm]
      exact ⟨by simp, by simpa using Finset.sum_nonneg fun k _ ↦
        (hpow_mem k).1.re_inner_nonneg_left x⟩
    · rw [map_smul, map_sum, Finset.sum_congr rfl fun k _ ↦ (hpow_mem k).2, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, Complex.ofReal_inv, Complex.ofReal_natCast,
        smul_eq_mul, inv_mul_cancel₀ hNne]
  obtain ⟨P, hP_mem, φ, hφ_mono, hφ_lim⟩ := hS_compact.tendsto_subseq hseq_mem
  have hdiff (N : ℕ) : ‖Φ (seq N) - seq N‖ ≤ 2 / ((N + 1 : ℕ) : ℝ) := by
    have htele : Φ (seq N) - seq N =
        ((((N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • ((Φ^[N + 1]) Q₀ - Q₀) := by
      simp only [seq, map_smul, map_sum, ← smul_sub]; congr 1
      rw [Finset.sum_congr rfl fun k _ ↦ (Function.iterate_succ_apply' Φ k Q₀).symm,
        ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun k ↦ (Φ^[k]) Q₀) (N + 1)]; simp
    rw [htele, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖(Φ^[N + 1]) Q₀‖ ≤ 1 :=
      (opNorm_le_re_traceCLM_of_isPositive (hpow_mem (N + 1)).1).trans
        (by rw [(hpow_mem (N + 1)).2]; simp)
    have h2 : ‖Q₀‖ ≤ 1 :=
      (opNorm_le_re_traceCLM_of_isPositive hQ₀_mem.1).trans (by rw [hQ₀_mem.2]; simp)
    calc ((N + 1 : ℕ) : ℝ)⁻¹ * ‖(Φ^[N + 1]) Q₀ - Q₀‖
        ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * (1 + 1) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) (by positivity)
      _ = 2 / ((N + 1 : ℕ) : ℝ) := by ring
  have hPfix : krausDual Z P = P := sub_eq_zero.mp <| tendsto_nhds_unique
    ((Φ.continuous.tendsto P |>.comp hφ_lim).sub hφ_lim) <| by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ hdiff (φ m)) ?_
      have htop : Filter.Tendsto (fun m : ℕ ↦ ((φ m + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp
          (Filter.tendsto_atTop_mono (fun m ↦ Nat.le_succ (φ m)) hφ_mono.tendsto_atTop)
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp htop).const_mul 2
  have hPne : P ≠ 0 := fun h0 ↦ (zero_ne_one (α := ℂ)) (by simpa [h0] using hP_mem.2)
  have hker_inv : ∀ j : ι, ∀ x ∈ LinearMap.ker P.toLinearMap,
      Z j x ∈ LinearMap.ker P.toLinearMap := fun j x hx ↦ by
    have hsum0 : ∑ k : ι, (⟪P (Z k x), Z k x⟫_ℂ).re = 0 := by
      have h0 : (⟪krausDual Z P x, x⟫_ℂ).re = 0 := by
        rw [hPfix, show P x = 0 from hx, inner_zero_left, Complex.zero_re]
      rw [krausDual_apply, sum_apply, sum_inner, Complex.re_sum] at h0
      simpa only [mul_def, comp_apply, adjoint_inner_left] using h0
    exact eq_zero_of_isPositive_re_inner_eq_zero hP_mem.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hP_mem.1.re_inner_nonneg_left _).mp hsum0 j
        (Finset.mem_univ j))
  have hker_bot : LinearMap.ker P.toLinearMap = ⊥ :=
    (((isIrreducibleTuple_iff_forall_submodule Z).mp hirr).2 _ hker_inv).resolve_right fun htop ↦
      hPne (ext fun x ↦ LinearMap.mem_ker.mp (htop.symm ▸ trivial))
  refine ⟨P, hP_mem.1, fun x hx ↦ lt_of_le_of_ne (hP_mem.1.re_inner_nonneg_left x) fun h0 ↦
      hx (by rw [← Submodule.mem_bot (R := ℂ), ← hker_bot, LinearMap.mem_ker]
             exact eq_zero_of_isPositive_re_inner_eq_zero hP_mem.1 h0.symm),
    isUnit_iff_bijective.mpr ⟨LinearMap.ker_eq_bot.mp hker_bot,
      LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker_bot)⟩, hPfix, ?_⟩
  have hle : Submodule.span ℂ {P} ≤ LinearMap.ker (krausDual Z - 1).toLinearMap :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (by
      rw [LinearMap.mem_ker]; change krausDual Z P - P = 0; rw [hPfix, sub_self])
  exact (Submodule.eq_of_le_of_finrank_eq hle <| by
    rw [finrank_span_singleton hPne, finrank_ker_krausDual_sub_one_eq,
      finrank_ker_krausMap_sub_one hcoiso hirr]).symm
end EvansHoeghKrohn
section TransposeIrreducible
variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]
/-- The transposed matrix tuple `(T_jᵀ)_{j ∈ ι}` is irreducible iff `T` is irreducible. -/
theorem isIrreducibleTuple_transpose_iff (T : ι → Matrix κ κ ℂ) :
    IsIrreducibleTuple (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)ᵀ) ↔
      IsIrreducibleTuple (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)) := by
  have hdir (M : ι → Matrix κ κ ℂ) :
      IsIrreducibleTuple (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (M j)ᵀ) →
        IsIrreducibleTuple (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (M j)) := fun hMt ↦ by
    rw [← isIrreducibleTuple_adjoint_iff, isIrreducibleTuple_iff_forall_submodule]
    rw [isIrreducibleTuple_iff_forall_submodule] at hMt
    refine ⟨hMt.1, fun L hL ↦ ?_⟩
    let L' : Submodule ℂ (EuclideanSpace ℂ κ) :=
      { carrier := EuclideanSpace.conjVec κ '' (L : Set (EuclideanSpace ℂ κ))
        add_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨_, L.add_mem hx hy, map_add _ x y⟩
        zero_mem' := ⟨0, L.zero_mem, map_zero _⟩
        smul_mem' := by
          rintro c _ ⟨x, hx, rfl⟩
          exact ⟨_, L.smul_mem (star c) hx, by rw [EuclideanSpace.conjVec_smul, star_star]⟩ }
    have hL'_inv : ∀ j : ι, ∀ y ∈ L', Matrix.toEuclideanCLM (𝕜 := ℂ) (M j)ᵀ y ∈ L' := by
      rintro j _ ⟨x, hx, rfl⟩
      have hconj : Matrix.toEuclideanCLM (𝕜 := ℂ) (M j)ᵀ (EuclideanSpace.conjVec κ x) =
          EuclideanSpace.conjVec κ ((Matrix.toEuclideanCLM (𝕜 := ℂ) (M j)).adjoint x) := by
        rw [Matrix.adjoint_toEuclideanCLM, EuclideanSpace.conjVec_toEuclideanCLM]
        exact congrArg (fun N ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) N (EuclideanSpace.conjVec κ x))
          (by ext r s; simp)
      exact hconj ▸ ⟨_, hL j x hx, rfl⟩
    rcases hMt.2 L' hL'_inv with hbot | htop
    · left; rw [eq_bot_iff]; intro x hx
      have hm : EuclideanSpace.conjVec κ x ∈ L' := ⟨x, hx, rfl⟩
      rw [hbot, Submodule.mem_bot] at hm; simpa using congrArg (EuclideanSpace.conjVec κ) hm
    · right; rw [eq_top_iff]; intro x _
      obtain ⟨y, hy, hyx⟩ : EuclideanSpace.conjVec κ x ∈ L' := by rw [htop]; trivial
      exact (show y = x by simpa using congrArg (EuclideanSpace.conjVec κ) hyx) ▸ hy
  exact ⟨hdir T, fun h ↦ hdir (fun j ↦ (T j)ᵀ) (by simpa only [Matrix.transpose_transpose] using h)⟩
private lemma transpose_isPositive_of_isPositive {P : Matrix κ κ ℂ}
    (hP : (Matrix.toEuclideanCLM (𝕜 := ℂ) P).IsPositive) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) Pᵀ).IsPositive := by
  rw [isPositive_iff_complex] at hP ⊢; intro x
  have hinner : ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Pᵀ x, x⟫_ℂ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) P (EuclideanSpace.conjVec κ x),
        EuclideanSpace.conjVec κ x⟫_ℂ := by
    rw [← EuclideanSpace.inner_conjVec, EuclideanSpace.conjVec_toEuclideanCLM,
      show Pᵀ.map star = Pᴴ from rfl, ← Matrix.adjoint_toEuclideanCLM, adjoint_inner_right]
  rw [hinner]; exact hP (EuclideanSpace.conjVec κ x)
end TransposeIrreducible
section TransposeSimilarity
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
/-- **Joint similarity of transposed row coisometries (SSS lemma).** For an irreducible matrix row
coisometry `T`, there exists an invertible Hermitian matrix `S` such that `S⁻¹ * (T j)ᵀ * S` is
an irreducible row coisometry. -/
theorem exists_isRowCoisometry_similar_transpose (T : ι → Matrix κ κ ℂ)
    (hcoiso : IsRowCoisometry (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)))
    (hirr : IsIrreducibleTuple (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j))) :
    ∃ S : Matrix κ κ ℂ,
      IsUnit S ∧ S.IsHermitian ∧
        IsRowCoisometry (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (S⁻¹ * (T j)ᵀ * S)) ∧
        IsIrreducibleTuple (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (S⁻¹ * (T j)ᵀ * S)) := by
  obtain ⟨P_op, hPpos, _, hPunit, hPfix, _⟩ := exists_strictlyPositive_krausDual_fixed hcoiso hirr
  set P : Matrix κ κ ℂ := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm P_op
  have hP_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) P = P_op := StarAlgEquiv.apply_symm_apply _ _
  have hP_mat : ∑ j : ι, (T j)ᴴ * P * T j = P :=
    EquivLike.injective (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)) <| by
      rw [map_sum, hP_eq, ← hPfix, krausDual_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_mul, map_mul, Matrix.adjoint_toEuclideanCLM, hP_eq]
  have hPt_fix : ∑ j : ι, (T j)ᵀ * Pᵀ * ((T j)ᵀ)ᴴ = Pᵀ := by
    have h := congrArg Matrix.transpose hP_mat; rw [Matrix.transpose_sum] at h
    have htr (A : Matrix κ κ ℂ) : Aᴴᵀ = Aᵀᴴ := rfl
    simpa only [Matrix.transpose_mul, htr, Matrix.mul_assoc] using h
  have hPt_pos : (Matrix.toEuclideanCLM (𝕜 := ℂ) Pᵀ).IsPositive :=
    transpose_isPositive_of_isPositive (hP_eq.symm ▸ hPpos)
  have hP_unit : IsUnit P := by
    have hu : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℂ) P) := hP_eq.symm ▸ hPunit
    simpa using hu.map (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)).symm
  have hPt_det : Pᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det P).mp hP_unit)
  set S : Matrix κ κ ℂ := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
    (LinearMap.toContinuousLinearMap hPt_pos.toLinearMap.sqrt)
  have hS_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) S =
      LinearMap.toContinuousLinearMap hPt_pos.toLinearMap.sqrt := StarAlgEquiv.apply_symm_apply _ _
  have hS_sq : S * S = Pᵀ := EquivLike.injective (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)) <| by
    rw [map_mul, hS_eq]; exact ContinuousLinearMap.coe_injective hPt_pos.toLinearMap.sqrt_sq
  have hS_herm : S.IsHermitian :=
    EquivLike.injective (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)) <| by
      rw [← Matrix.adjoint_toEuclideanCLM, hS_eq]
      exact ContinuousLinearMap.coe_injective hPt_pos.toLinearMap.sqrt_isPositive.adjoint_eq
  have hS_det : S.det ≠ 0 := fun h0 ↦ hPt_det (by rw [← hS_sq, Matrix.det_mul, h0, zero_mul])
  refine ⟨S, (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hS_det), hS_herm, ?_, ?_⟩
  · rw [isRowCoisometry_iff, sum_toEuclideanCLM_mul_adjoint]
    have hinvH : (S⁻¹)ᴴ = S⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hS_herm.eq]
    have hsum : ∑ j : ι, (S⁻¹ * (T j)ᵀ * S) * (S⁻¹ * (T j)ᵀ * S)ᴴ = 1 := by
      have hterm (j : ι) : (S⁻¹ * (T j)ᵀ * S) * (S⁻¹ * (T j)ᵀ * S)ᴴ =
          S⁻¹ * ((T j)ᵀ * Pᵀ * ((T j)ᵀ)ᴴ) * S⁻¹ := by
        simp only [Matrix.conjTranspose_mul, hS_herm.eq, hinvH, Matrix.mul_assoc]
        congr 2; rw [← Matrix.mul_assoc S S, hS_sq]
      simp_rw [hterm]; rw [← Finset.sum_mul, ← Finset.mul_sum, hPt_fix, ← hS_sq, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS_det), Matrix.one_mul,
        Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS_det)]
    rw [hsum, map_one]
  · let e : EuclideanSpace ℂ κ ≃L[ℂ] EuclideanSpace ℂ κ := (S.toEuclideanCLE hS_det).symm
    have heq : (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (S⁻¹ * (T j)ᵀ * S)) =
        fun j ↦ (e : _ →L[ℂ] _).comp
          ((Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)ᵀ).comp (e.symm : _ →L[ℂ] _)) := by
      funext j; ext x; simp [e, Matrix.toEuclideanCLM_apply, Matrix.mulVec_mulVec]
    rw [heq]; exact ((isIrreducibleTuple_transpose_iff T).mpr hirr).conj_equiv e
/-- **Unitary uniqueness of row-coisometric similarities of `row(Tᵀ)`.** Any two row coisometries
jointly similar to `Tᵀ` (for an irreducible row coisometry `T`) are jointly unitarily equivalent. -/
theorem exists_unitary_conj_eq_of_isRowCoisometry_similar_transpose (T : ι → Matrix κ κ ℂ)
    (hcoiso : IsRowCoisometry (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)))
    (hirr : IsIrreducibleTuple (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)))
    {S R : Matrix κ κ ℂ} (hS : IsUnit S) (hR : IsUnit R)
    (hZS : IsRowCoisometry (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (S⁻¹ * (T j)ᵀ * S)))
    (hZR : IsRowCoisometry (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (R⁻¹ * (T j)ᵀ * R))) :
    ∃ U ∈ Matrix.unitaryGroup κ ℂ, ∀ j : ι,
      R⁻¹ * (T j)ᵀ * R = U * (S⁻¹ * (T j)ᵀ * S) * Uᴴ := by
  have : Nontrivial (EuclideanSpace ℂ κ) := hirr.nontrivial
  obtain ⟨P_op, hPpos, hP_posdef, _, _, hker_span⟩ :=
    exists_strictlyPositive_krausDual_fixed hcoiso hirr
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : EuclideanSpace ℂ κ)
  have hpos_coeff : ∀ {M : Matrix κ κ ℂ}, IsUnit M →
      IsRowCoisometry (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (M⁻¹ * (T j)ᵀ * M)) →
      ∃ r : ℝ, 0 < r ∧ (r : ℂ) • P_op = Matrix.toEuclideanCLM (𝕜 := ℂ) (M * Mᴴ)ᵀ := by
    intro M hM hZM
    have hMdet : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hM)
    have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMdet)
    have hM_invH : (M⁻¹)ᴴ * Mᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hM_mul_inv, Matrix.conjTranspose_one]
    have hsum1 : ∑ j : ι, (M⁻¹ * (T j)ᵀ * M) * (M⁻¹ * (T j)ᵀ * M)ᴴ = 1 :=
      EquivLike.injective (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)) <| by
        rw [← sum_toEuclideanCLM_mul_adjoint, map_one, isRowCoisometry_iff.mp hZM]
    have hMMt : ∑ j : ι, (T j)ᴴ * (M * Mᴴ)ᵀ * T j = (M * Mᴴ)ᵀ := by
      have hMM : ∑ j : ι, (T j)ᵀ * (M * Mᴴ) * ((T j)ᵀ)ᴴ = M * Mᴴ := by
        have h := congrArg (fun X ↦ M * X * Mᴴ) hsum1
        rw [Matrix.mul_one, Finset.mul_sum, Finset.sum_mul] at h; conv_rhs => rw [← h]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc (T j)ᵀ * (M * Mᴴ) * ((T j)ᵀ)ᴴ
            = (M * M⁻¹) * (T j)ᵀ * (M * Mᴴ) * ((T j)ᵀ)ᴴ * ((M⁻¹)ᴴ * Mᴴ) := by
              rw [hM_mul_inv, hM_invH, Matrix.one_mul, Matrix.mul_one]
          _ = M * (M⁻¹ * (T j)ᵀ * M * (M⁻¹ * (T j)ᵀ * M)ᴴ) * Mᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have h := congrArg Matrix.transpose hMM; rw [Matrix.transpose_sum] at h
      have htr (A : Matrix κ κ ℂ) : Aᵀᴴᵀ = Aᴴ := rfl
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, htr, Matrix.mul_assoc] using h
    have hmem : Matrix.toEuclideanCLM (𝕜 := ℂ) (M * Mᴴ)ᵀ ∈ LinearMap.ker
        (krausDual (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)) - 1).toLinearMap := by
      rw [LinearMap.mem_ker, coe_coe, sub_apply, one_def, id_apply, krausDual_apply]
      have hsum_op : ∑ j : ι, (Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)).adjoint *
          Matrix.toEuclideanCLM (𝕜 := ℂ) (M * Mᴴ)ᵀ * Matrix.toEuclideanCLM (𝕜 := ℂ) (T j) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (M * Mᴴ)ᵀ := by
        calc _ = ∑ j : ι, Matrix.toEuclideanCLM (𝕜 := ℂ) ((T j)ᴴ * (M * Mᴴ)ᵀ * T j) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_mul, Matrix.adjoint_toEuclideanCLM]
          _ = Matrix.toEuclideanCLM (𝕜 := ℂ) (M * Mᴴ)ᵀ := by rw [← map_sum, hMMt]
      rw [hsum_op, sub_self]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hker_span ▸ hmem)
    have hMpos : (Matrix.toEuclideanCLM (𝕜 := ℂ) (M * Mᴴ)ᵀ).IsPositive :=
      transpose_isPositive_of_isPositive (by
        rw [map_mul, ← Matrix.adjoint_toEuclideanCLM]; exact isPositive_self_comp_adjoint _)
    have hMH_det : Mᴴ.det ≠ 0 := by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hMdet
    have hq_pos : 0 < (⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (M * Mᴴ)ᵀ x₀, x₀⟫_ℂ).re := by
      have h1 : ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (M * Mᴴ) (EuclideanSpace.conjVec κ x₀),
          EuclideanSpace.conjVec κ x₀⟫_ℂ =
          ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) Mᴴ (EuclideanSpace.conjVec κ x₀)‖ ^ 2 : ℝ) : ℂ) := by
        rw [map_mul, mul_def, comp_apply, ← Matrix.adjoint_toEuclideanCLM, ← adjoint_inner_right,
          inner_self_eq_norm_sq_to_K]; simp
      have hmap : (M * Mᴴ)ᵀ.map star = M * Mᴴ := by
        calc (M * Mᴴ)ᵀ.map star = (M * Mᴴ)ᴴ := rfl
          _ = M * Mᴴ := by simp
      rw [← EuclideanSpace.inner_conjVec, EuclideanSpace.conjVec_toEuclideanCLM, hmap,
        ← inner_conj_symm, h1, Complex.conj_ofReal, Complex.ofReal_re]
      refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hx₀ ?_)
      have h0' : Mᴴ.toEuclideanCLE hMH_det (EuclideanSpace.conjVec κ x₀) =
          Mᴴ.toEuclideanCLE hMH_det 0 := by
        rw [map_zero, Matrix.toEuclideanCLE_apply, ← Matrix.toEuclideanCLM_apply]; exact h0
      simpa using congrArg (EuclideanSpace.conjVec κ) ((Mᴴ.toEuclideanCLE hMH_det).injective h0')
    have hval := congrArg (fun A : EuclideanSpace ℂ κ →L[ℂ] _ ↦ ⟪A x₀, x₀⟫_ℂ) hc
    rw [smul_apply, inner_smul_left, ((isPositive_iff_complex _).mp hPpos x₀).1.symm,
      ((isPositive_iff_complex _).mp hMpos x₀).1.symm] at hval
    set p : ℝ := (⟪P_op x₀, x₀⟫_ℂ).re
    set q : ℝ := (⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (M * Mᴴ)ᵀ x₀, x₀⟫_ℂ).re
    have hstar : starRingEnd ℂ c = ((q / p : ℝ) : ℂ) := by
      rw [Complex.ofReal_div]
      exact (eq_div_iff (Complex.ofReal_ne_zero.mpr (hP_posdef x₀ hx₀).ne')).mpr hval
    refine ⟨q / p, div_pos hq_pos (hP_posdef x₀ hx₀), ?_⟩
    rwa [show c = ((q / p : ℝ) : ℂ) by simpa using congrArg (starRingEnd ℂ) hstar] at hc
  obtain ⟨rS, hrS, hcS⟩ := hpos_coeff hS hZS; obtain ⟨rR, hrR, hcR⟩ := hpos_coeff hR hZR
  set r : ℝ := rR / rS; have hr : 0 < r := div_pos hrR hrS
  have hRR_eq : R * Rᴴ = (r : ℂ) • (S * Sᴴ) := by
    have ht : (R * Rᴴ)ᵀ = (r : ℂ) • (S * Sᴴ)ᵀ :=
      EquivLike.injective (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)) <| by
        rw [map_smul, ← hcR, ← hcS, smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ hrS.ne']
    simpa [Matrix.transpose_smul] using congrArg Matrix.transpose ht
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  have hR_inv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR)
  have hR_mul_invH : Rᴴ * (R⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hR_inv_mul, Matrix.conjTranspose_one]
  set s : ℝ := Real.sqrt r
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr; have hs_sq : s * s = r := Real.mul_self_sqrt hr.le
  let U : Matrix κ κ ℂ := (s : ℂ) • (R⁻¹ * S)
  have hU_mem : U ∈ Matrix.unitaryGroup κ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; change U * Uᴴ = 1
    calc ((s : ℂ) • (R⁻¹ * S)) * ((s : ℂ) • (R⁻¹ * S))ᴴ
        = ((s : ℂ) * (s : ℂ)) • (R⁻¹ * (S * Sᴴ) * (R⁻¹)ᴴ) := by
          simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]
      _ = R⁻¹ * ((r : ℂ) • (S * Sᴴ)) * (R⁻¹)ᴴ := by
          rw [← Complex.ofReal_mul, hs_sq, Matrix.mul_smul, Matrix.smul_mul]
      _ = 1 := by rw [← hRR_eq, ← Matrix.mul_assoc R⁻¹ R, hR_inv_mul, Matrix.one_mul, hR_mul_invH]
  refine ⟨U, hU_mem, fun j ↦ ?_⟩
  have hU_Sinv : U * S⁻¹ = (s : ℂ) • R⁻¹ := by
    simp only [U, Matrix.smul_mul, Matrix.mul_assoc, hS_mul_inv, Matrix.mul_one]
  have hS_UH : S * Uᴴ = (s⁻¹ : ℂ) • R := by
    have hSS : S * Sᴴ = (r⁻¹ : ℂ) • (R * Rᴴ) := by
      rw [hRR_eq, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
    simp only [U, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.mul_smul,
      Complex.star_def, Complex.conj_ofReal]
    rw [← Matrix.mul_assoc S Sᴴ, hSS, Matrix.smul_mul, Matrix.mul_assoc, hR_mul_invH,
      Matrix.mul_one, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      show s * r⁻¹ = s⁻¹ by rw [← hs_sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul],
      Complex.ofReal_inv]
  symm
  calc U * (S⁻¹ * (T j)ᵀ * S) * Uᴴ
      = ((s : ℂ) • R⁻¹) * (T j)ᵀ * ((s⁻¹ : ℂ) • R) := by
        rw [← hU_Sinv, ← hS_UH]; simp only [Matrix.mul_assoc]
    _ = ((s⁻¹ : ℂ) * (s : ℂ)) • (R⁻¹ * (T j)ᵀ * R) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = R⁻¹ * (T j)ᵀ * R := by
        rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne'), one_smul]
end TransposeSimilarity

/-! ### 4. Kronecker operators on $\ell^2(\kappa; H)$ and vectorization -/
section DiagEquiv
variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
/-- Diagonal amplification of $S : H \simeq H'$ to
`PiLp 2 (fun _ : κ ↦ H) ≃L[ℂ] PiLp 2 (fun _ : κ ↦ H')`. -/
noncomputable def diagEquiv (κ : Type*) (S : H ≃L[ℂ] H') :
    PiLp 2 (fun _ : κ ↦ H) ≃L[ℂ] PiLp 2 (fun _ : κ ↦ H') :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ ↦ H)).trans
    ((ContinuousLinearEquiv.piCongrRight fun _ : κ ↦ S).trans
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ ↦ H')).symm)
@[simp, grind =] lemma diagEquiv_apply {κ : Type*} (S : H ≃L[ℂ] H') (v : PiLp 2 (fun _ : κ ↦ H))
    (r : κ) : diagEquiv κ S v r = S (v r) := by rfl
@[simp, grind =] lemma diagEquiv_symm_apply {κ : Type*} (S : H ≃L[ℂ] H')
    (v : PiLp 2 (fun _ : κ ↦ H')) (r : κ) : (diagEquiv κ S).symm v r = S.symm (v r) := by rfl
end DiagEquiv
section KroneckerVectorization
variable {H H' κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [Fintype κ]
/-- The Hilbert-space Kronecker operator $Z \otimes A$ on `PiLp 2 (fun _ : κ ↦ H)`. -/
noncomputable def kronCLM (Z : H →L[ℂ] H) (A : Matrix κ κ ℂ) :
    PiLp 2 (fun _ : κ ↦ H) →L[ℂ] PiLp 2 (fun _ : κ ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ ↦ H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun r ↦ ∑ s : κ, A r s • Z.comp (PiLp.proj 2 (fun _ : κ ↦ H) s))
lemma kronCLM_def (Z : H →L[ℂ] H) (A : Matrix κ κ ℂ) : kronCLM Z A =
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ ↦ H)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun r ↦
          ∑ s : κ, A r s • Z.comp (PiLp.proj 2 (fun _ : κ ↦ H) s)) := by rfl
@[simp, grind =] lemma kronCLM_apply (Z : H →L[ℂ] H) (A : Matrix κ κ ℂ)
    (v : PiLp 2 (fun _ : κ ↦ H)) (r : κ) : kronCLM Z A v r = ∑ s : κ, A r s • Z (v s) := by
  simp [kronCLM_def, sum_apply]
@[simp] lemma kronCLM_zero_left (A : Matrix κ κ ℂ) : kronCLM (0 : H →L[ℂ] H) A = 0 := by
  ext v r; simp
lemma kronCLM_add_right (Z : H →L[ℂ] H) (A₁ A₂ : Matrix κ κ ℂ) :
    kronCLM Z (A₁ + A₂) = kronCLM Z A₁ + kronCLM Z A₂ := by
  ext v r; simp [add_smul, Finset.sum_add_distrib]
lemma kronCLM_smul_right (c : ℂ) (Z : H →L[ℂ] H) (A : Matrix κ κ ℂ) :
    kronCLM Z (c • A) = c • kronCLM Z A := by ext v r; simp [smul_smul, Finset.smul_sum]
/-- Multiplicativity: $(Z_1 \otimes A_1)(Z_2 \otimes A_2) = (Z_1 Z_2) \otimes (A_1 A_2)$. -/
theorem kronCLM_mul (Z₁ Z₂ : H →L[ℂ] H) (A₁ A₂ : Matrix κ κ ℂ) :
    kronCLM Z₁ A₁ * kronCLM Z₂ A₂ = kronCLM (Z₁ * Z₂) (A₁ * A₂) := by
  ext v r; rw [mul_def, comp_apply, kronCLM_apply, kronCLM_apply]
  simp only [kronCLM_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, Matrix.mul_apply,
    Finset.sum_smul, mul_def, comp_apply]
  rw [Finset.sum_comm]
/-- The Hilbert-space adjoint of $Z \otimes A$ is $Z^* \otimes A^*$. -/
theorem adjoint_kronCLM [CompleteSpace H] (Z : H →L[ℂ] H) (A : Matrix κ κ ℂ) :
    (kronCLM Z A).adjoint = kronCLM Z.adjoint Aᴴ := by
  refine ContinuousLinearMap.ext fun w ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  simp only [kronCLM_apply, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
    rw [adjoint_inner_left, Matrix.conjTranspose_apply, Complex.star_def, starRingEnd_self_apply]
/-- Similarity equivariance of `kronCLM` under conjugation by `S : H ≃L[ℂ] H'`. -/
theorem kronCLM_conj (S : H ≃L[ℂ] H') (Z : H →L[ℂ] H) (A : Matrix κ κ ℂ) :
    kronCLM ((S : H →L[ℂ] H').comp (Z.comp (S.symm : H' →L[ℂ] H))) A =
      (diagEquiv κ S : _ →L[ℂ] _).comp ((kronCLM Z A).comp ((diagEquiv κ S).symm : _ →L[ℂ] _)) := by
  ext v r; simp [map_sum]
end KroneckerVectorization
section Vectorization
/-- Canonical vectorization isomorphism identifying `PiLp 2 (fun _ : κ ↦ H)` with
`EuclideanSpace ℂ κ →L[ℂ] H`, sending `v` to $x \mapsto \sum_{r \in \kappa} x_r v_r$. -/
noncomputable def vecEquiv (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (κ : Type*) [Fintype κ] [DecidableEq κ] :
    PiLp 2 (fun _ : κ ↦ H) ≃ₗ[ℂ] (EuclideanSpace ℂ κ →L[ℂ] H) where
  toFun v := ∑ r : κ,
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ ↦ ℂ) r).comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ ↦ ℂ)).toContinuousLinearMap).smulRight (v r)
  invFun X := WithLp.toLp 2 (fun r ↦ X (EuclideanSpace.single r 1))
  map_add' _ _ := by ext x; simp [sum_apply, smul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext x; simp only [sum_apply, PiLp.smul_apply, smulRight_apply, smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ smul_comm _ _ _
  left_inv v := by
    ext r; dsimp only; rw [sum_apply]
    have hterm (i : κ) : (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ ↦ ℂ) i).comp
        (PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ ↦ ℂ)).toContinuousLinearMap).smulRight (v i))
        (EuclideanSpace.single r 1) = (if i = r then v r else 0) := by
      change (EuclideanSpace.single r (1 : ℂ) i) • v i = _
      rw [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
      by_cases hi : i = r
      · subst hi; simp
      · simp [hi]
    simp_rw [hterm]; simp
  right_inv X := by
    ext x
    have hx : x = ∑ r : κ, x r • EuclideanSpace.single r (1 : ℂ) := by
      ext s; rw [WithLp.ofLp_sum, Finset.sum_apply]
      have hterm (r : κ) : (x r • EuclideanSpace.single r (1 : ℂ)).ofLp s =
          if s = r then x r else 0 := by
        rw [PiLp.smul_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
        by_cases h : s = r <;> simp [h]
      simp_rw [hterm]; simp
    conv_rhs => rw [hx, map_sum]
    rw [sum_apply]; exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul]; rfl
variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype κ] [DecidableEq κ]
lemma vecEquiv_def (v : PiLp 2 (fun _ : κ ↦ H)) (x : EuclideanSpace ℂ κ) :
    vecEquiv H κ v x = ∑ r : κ, x r • v r := by
  change (∑ r : κ, (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ ↦ ℂ) r).comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ ↦ ℂ)).toContinuousLinearMap).smulRight (v r))) x = _
  simp [sum_apply]
@[simp, grind =] lemma vecEquiv_apply (v : PiLp 2 (fun _ : κ ↦ H)) (x : EuclideanSpace ℂ κ) :
    vecEquiv H κ v x = ∑ r : κ, x r • v r := vecEquiv_def v x
@[simp, grind =] lemma vecEquiv_symm_apply (X : EuclideanSpace ℂ κ →L[ℂ] H) (r : κ) :
    (vecEquiv H κ).symm X r = X (EuclideanSpace.single r 1) := by rfl
/-- Vectorization intertwines $Z \otimes M$ with $X \mapsto Z \circ X \circ M^{\mathsf{T}}$. -/
theorem vecEquiv_kronCLM (Z : H →L[ℂ] H) (M : Matrix κ κ ℂ) (v : PiLp 2 (fun _ : κ ↦ H)) :
    vecEquiv H κ (kronCLM Z M v) =
      Z.comp ((vecEquiv H κ v).comp (Matrix.toEuclideanCLM (𝕜 := ℂ) Mᵀ)) := by
  ext x
  simp only [vecEquiv_apply, kronCLM_apply, comp_apply, Matrix.toEuclideanCLM_apply_apply,
    Matrix.transpose_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
/-- Vectorization intertwines $\sum_j Y_j \otimes T_j^*$ with $\psi_{Y, T^{\mathsf{T}}}$. -/
theorem vecEquiv_sum_kronCLM_conjTranspose {ι : Type*} [Fintype ι] (Y : ι → (H →L[ℂ] H))
    (T : ι → Matrix κ κ ℂ) (v : PiLp 2 (fun _ : κ ↦ H)) :
    vecEquiv H κ ((∑ j : ι, kronCLM (Y j) (T j)ᴴ) v) =
      psiMap Y (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)ᵀ) (vecEquiv H κ v) := by
  rw [sum_apply, map_sum, psiMap_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [vecEquiv_kronCLM, Matrix.adjoint_toEuclideanCLM]; rfl
/-- Canonical linear equivalence identifying $\ker(I - \sum_j Y_j \otimes T_j^*)$ with
$\ker(I - \psi_{Y, T^{\mathsf{T}}})$. -/
noncomputable def kerOneSubSumKronCLMEquivPsiMap {ι : Type*} [Fintype ι] (Y : ι → (H →L[ℂ] H))
    (T : ι → Matrix κ κ ℂ) :
    LinearMap.ker (1 - ∑ j : ι, kronCLM (Y j) (T j)ᴴ).toLinearMap ≃ₗ[ℂ]
      LinearMap.ker
        (1 - psiMap Y (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)ᵀ)).toLinearMap :=
  kerEquivOfIntertwine (vecEquiv H κ) fun v ↦ by
    change vecEquiv H κ (v - (∑ j : ι, kronCLM (Y j) (T j)ᴴ) v) =
      vecEquiv H κ v - psiMap Y _ (vecEquiv H κ v)
    rw [map_sub, vecEquiv_sum_kronCLM_conjTranspose]
end Vectorization
end ContinuousLinearMap

/-! ### 5. Descriptor and Fornasini–Marchesini (FM) realizations of NC rational functions -/

namespace NCRational
section OuterAndRight
variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- The rank-one outer-product matrix $b c^* \in M_\kappa(\mathbb{C})$. -/
def outerMatrix (b c : EuclideanSpace ℂ κ) : Matrix κ κ ℂ := Matrix.of fun r s ↦ b r * star (c s)
lemma outerMatrix_def (b c : EuclideanSpace ℂ κ) :
    outerMatrix b c = Matrix.of fun r s ↦ b r * star (c s) := by rfl
@[simp, grind =] lemma outerMatrix_apply (b c : EuclideanSpace ℂ κ) (r s : κ) :
    outerMatrix b c r s = b r * star (c s) := by rfl
/-- The tensor embedding $I_H \otimes b : H \to \bigoplus_{r \in \kappa}^{\ell^2} H$. -/
noncomputable def tensorVecRight (b : EuclideanSpace ℂ κ) : H →L[ℂ] PiLp 2 (fun _ : κ ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ ↦ H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun r ↦ b r • ContinuousLinearMap.id ℂ H)
lemma tensorVecRight_def (b : EuclideanSpace ℂ κ) : tensorVecRight (H := H) b =
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ ↦ H)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun r ↦ b r • ContinuousLinearMap.id ℂ H) := by rfl
@[simp, grind =] lemma tensorVecRight_apply (b : EuclideanSpace ℂ κ) (ξ : H) (r : κ) :
    tensorVecRight b ξ r = b r • ξ := by rfl
end OuterAndRight
section TensorHelpers
variable {H H' κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [Fintype κ]
private lemma isUnit_mul_inv_val {α : Type*} [Monoid α] {a : α} (h : IsUnit a) :
    a * h.unit⁻¹.val = 1 := by simpa only [h.unit_spec] using h.unit.mul_inv
private lemma isUnit_inv_mul_val {α : Type*} [Monoid α] {a : α} (h : IsUnit a) :
    h.unit⁻¹.val * a = 1 := by simpa only [h.unit_spec] using h.unit.inv_mul
/-- Left multiplication of $b c^*$ by a matrix $M$ produces $(M b) c^*$. -/
theorem mul_outerMatrix [DecidableEq κ] (M : Matrix κ κ ℂ) (b c : EuclideanSpace ℂ κ) :
    M * outerMatrix b c = outerMatrix (Matrix.toEuclideanCLM (𝕜 := ℂ) M b) c := by
  ext r s
  rw [Matrix.mul_apply, outerMatrix_apply, Matrix.toEuclideanCLM_apply_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [outerMatrix_apply, mul_assoc]
/-- The tensor functional $I_H \otimes c^* : \bigoplus_{r \in \kappa}^{\ell^2} H \to H$. -/
noncomputable def tensorVecLeft (c : EuclideanSpace ℂ κ) : PiLp 2 (fun _ : κ ↦ H) →L[ℂ] H :=
  ∑ r : κ, star (c r) • PiLp.proj 2 (fun _ : κ ↦ H) r
lemma tensorVecLeft_def (c : EuclideanSpace ℂ κ) :
    tensorVecLeft (H := H) c = ∑ r : κ, star (c r) • PiLp.proj 2 (fun _ : κ ↦ H) r := by rfl
@[simp, grind =] lemma tensorVecLeft_apply (c : EuclideanSpace ℂ κ)
    (v : PiLp 2 (fun _ : κ ↦ H)) : tensorVecLeft c v = ∑ r : κ, star (c r) • v r := by
  simp [tensorVecLeft_def, sum_apply]
/-- The Hilbert-space adjoint of $I_H \otimes c$ is $I_H \otimes c^*$. -/
@[simp] theorem adjoint_tensorVecRight [CompleteSpace H] (c : EuclideanSpace ℂ κ) :
    (tensorVecRight (H := H) c).adjoint = tensorVecLeft c := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℂ fun ξ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, tensorVecLeft_apply, sum_inner]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [tensorVecRight_apply, inner_smul_left, inner_smul_right, Complex.star_def,
      starRingEnd_self_apply]
/-- Composing $I_H \otimes c^*$ with $I_H \otimes b$ yields $\langle c, b \rangle I_H$. -/
theorem tensorVecLeft_comp_tensorVecRight (c b : EuclideanSpace ℂ κ) :
    (tensorVecLeft (H := H) c).comp (tensorVecRight b) = ⟪c, b⟫_ℂ • 1 := by
  ext ξ
  simp only [ContinuousLinearMap.comp_apply, tensorVecLeft_apply, tensorVecRight_apply,
    smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, smul_smul,
    PiLp.inner_apply, RCLike.inner_apply, ← Finset.sum_smul]
  congr 1; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
/-- The affine linear pencil $L_A(Z) = I - \sum_{j \in \iota} Z_j \otimes A_j$. -/
noncomputable def linearPencil {ι : Type*} [Fintype ι] (A : ι → Matrix κ κ ℂ)
    (Z : ι → (H →L[ℂ] H)) : PiLp 2 (fun _ : κ ↦ H) →L[ℂ] PiLp 2 (fun _ : κ ↦ H) :=
  1 - ∑ j : ι, ContinuousLinearMap.kronCLM (Z j) (A j)
lemma linearPencil_def {ι : Type*} [Fintype ι] (A : ι → Matrix κ κ ℂ) (Z : ι → (H →L[ℂ] H)) :
    linearPencil A Z = 1 - ∑ j : ι, ContinuousLinearMap.kronCLM (Z j) (A j) := by rfl
@[simp] lemma linearPencil_zero {ι : Type*} [Fintype ι] (A : ι → Matrix κ κ ℂ) :
    linearPencil A (fun _ ↦ (0 : H →L[ℂ] H)) = 1 := by simp [linearPencil_def]
theorem isUnit_linearPencil_zero {ι : Type*} [Fintype ι] (A : ι → Matrix κ κ ℂ) :
    IsUnit (linearPencil A (fun _ ↦ (0 : H →L[ℂ] H))) := by rw [linearPencil_zero]; exact isUnit_one
/-- Similarity equivariance of linear pencils under conjugation by `S : H ≃L[ℂ] H'`. -/
theorem linearPencil_conj {ι : Type*} [Fintype ι] (S : H ≃L[ℂ] H') (A : ι → Matrix κ κ ℂ)
    (Z : ι → (H →L[ℂ] H)) :
    linearPencil A (fun j ↦ (S : H →L[ℂ] H').comp ((Z j).comp (S.symm : H' →L[ℂ] H))) =
      (ContinuousLinearMap.diagEquiv κ S : _ →L[ℂ] _).comp
        ((linearPencil A Z).comp ((ContinuousLinearMap.diagEquiv κ S).symm : _ →L[ℂ] _)) := by
  ext v r; simp [linearPencil_def, sum_apply, map_sum]
private lemma linearPencil_inv_conj {ι : Type*} [Fintype ι] (S : H ≃L[ℂ] H') (A : ι → Matrix κ κ ℂ)
    (Z : ι → (H →L[ℂ] H)) (hZ : IsUnit (linearPencil A Z))
    (hZ' : IsUnit (linearPencil A
      (fun j ↦ (S : H →L[ℂ] H').comp ((Z j).comp (S.symm : H' →L[ℂ] H))))) :
    hZ'.unit⁻¹.val = (ContinuousLinearMap.diagEquiv κ S : _ →L[ℂ] _).comp
      (hZ.unit⁻¹.val.comp ((ContinuousLinearMap.diagEquiv κ S).symm : _ →L[ℂ] _)) := by
  set D := ContinuousLinearMap.diagEquiv κ S
  have hL : linearPencil A (fun j ↦ (S : H →L[ℂ] H').comp ((Z j).comp (S.symm : H' →L[ℂ] H))) *
      ((D : _ →L[ℂ] _).comp (hZ.unit⁻¹.val.comp (D.symm : _ →L[ℂ] _))) = 1 := by
    rw [linearPencil_conj S A Z]; ext v s
    change D (linearPencil A Z (D.symm (D (hZ.unit⁻¹.val (D.symm v))))) s = v s
    rw [D.symm_apply_apply, show linearPencil A Z (hZ.unit⁻¹.val (D.symm v)) = D.symm v from
      DFunLike.congr_fun (isUnit_mul_inv_val hZ) (D.symm v), D.apply_symm_apply]
  simpa only [← mul_assoc, isUnit_inv_mul_val hZ', one_mul, mul_one] using
    (congrArg (fun f ↦ hZ'.unit⁻¹.val * f) hL).symm
end TensorHelpers

/-! #### Descriptor and Fornasini–Marchesini (FM) realizations -/
/-- A **descriptor realization** $(A, b, c)$ representing
$r(Z) = (I \otimes c^*)(I - \sum_{j \in \iota} Z_j \otimes A_j)^{-1}(I \otimes b)$. -/
@[ext] structure DescriptorRealization (ι κ : Type*) where
  /-- The state-transition matrix tuple $(A_j)_{j \in \iota}$. -/
  A : ι → Matrix κ κ ℂ
  /-- The input vector $b \in \mathbb{C}^\kappa$. -/
  b : EuclideanSpace ℂ κ
  /-- The output vector $c \in \mathbb{C}^\kappa$. -/
  c : EuclideanSpace ℂ κ

namespace DescriptorRealization
section Eval
variable {H H' ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [Fintype ι] [Fintype κ]
/-- Evaluation of a descriptor realization $r = (A, b, c)$ at $Z$ in its domain. -/
noncomputable def eval (r : DescriptorRealization ι κ) (Z : ι → (H →L[ℂ] H))
    (hZ : IsUnit (linearPencil r.A Z)) : H →L[ℂ] H :=
  (tensorVecLeft r.c).comp (hZ.unit⁻¹.val.comp (tensorVecRight r.b))
lemma eval_def (r : DescriptorRealization ι κ) (Z : ι → (H →L[ℂ] H))
    (hZ : IsUnit (linearPencil r.A Z)) :
    r.eval Z hZ = (tensorVecLeft r.c).comp (hZ.unit⁻¹.val.comp (tensorVecRight r.b)) := by rfl
@[simp] lemma eval_zero (r : DescriptorRealization ι κ) :
    r.eval (fun _ ↦ (0 : H →L[ℂ] H)) (isUnit_linearPencil_zero r.A) = ⟪r.c, r.b⟫_ℂ • 1 := by
  have hinv : (isUnit_linearPencil_zero (H := H) r.A).unit⁻¹.val = 1 := by
    have h0 : linearPencil (H := H) r.A (fun _ ↦ 0) = 1 := linearPencil_zero r.A
    have hm := isUnit_mul_inv_val (isUnit_linearPencil_zero (H := H) r.A)
    have h1 := congrArg (· * (isUnit_linearPencil_zero (H := H) r.A).unit⁻¹.val) h0
    rw [one_mul] at h1; exact h1.symm.trans hm
  rw [eval_def, hinv, show (1 : PiLp 2 (fun _ : κ ↦ H) →L[ℂ] _).comp (tensorVecRight r.b) =
    tensorVecRight r.b from by ext x s; rfl, tensorVecLeft_comp_tensorVecRight]
/-- Similarity invariance of descriptor evaluation under conjugation by `S : H ≃L[ℂ] H'`. -/
theorem eval_conj (r : DescriptorRealization ι κ) (S : H ≃L[ℂ] H') (Z : ι → (H →L[ℂ] H))
    (hZ : IsUnit (linearPencil r.A Z))
    (hZ' : IsUnit (linearPencil r.A
      (fun j ↦ (S : H →L[ℂ] H').comp ((Z j).comp (S.symm : H' →L[ℂ] H))))) :
    r.eval (fun j ↦ (S : H →L[ℂ] H').comp ((Z j).comp (S.symm : H' →L[ℂ] H))) hZ' =
      (S : H →L[ℂ] H').comp ((r.eval Z hZ).comp (S.symm : H' →L[ℂ] H)) := by
  rw [eval_def, eval_def, linearPencil_inv_conj S r.A Z hZ hZ']; ext x
  have hR : (ContinuousLinearMap.diagEquiv κ S).symm (tensorVecRight r.b x) =
      tensorVecRight r.b (S.symm x) := by ext s; simp
  have hL : ∀ v : PiLp 2 (fun _ : κ ↦ H),
      tensorVecLeft r.c (ContinuousLinearMap.diagEquiv κ S v) = S (tensorVecLeft r.c v) :=
    fun v ↦ by simp [map_sum]
  simp [hR, hL]
end Eval
section Coeff
variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]
/-- Formal Taylor coefficient $\langle c, A^w b \rangle$ of a descriptor realization at $w$. -/
noncomputable def coeff (r : DescriptorRealization ι κ) (w : FreeMonoid ι) : ℂ :=
  ⟪r.c, Matrix.toEuclideanCLM (𝕜 := ℂ) (FreeMonoid.lift r.A w) r.b⟫_ℂ
lemma coeff_def (r : DescriptorRealization ι κ) (w : FreeMonoid ι) :
    r.coeff w = ⟪r.c, Matrix.toEuclideanCLM (𝕜 := ℂ) (FreeMonoid.lift r.A w) r.b⟫_ℂ := by rfl
@[simp] lemma coeff_one (r : DescriptorRealization ι κ) : r.coeff 1 = ⟪r.c, r.b⟫_ℂ := by
  simp [coeff_def]
end Coeff
end DescriptorRealization
/-- A **Fornasini–Marchesini (FM) realization** $(A, B, C, D)$ representing
$r(Z) = D I + (I \otimes C^*)(I - \sum_{j \in \iota} Z_j \otimes A_j)^{-1}(\sum_{j \in \iota} Z_j
\otimes B_j)$. -/
@[ext] structure FMRealization (ι κ : Type*) where
  /-- The state-transition matrix tuple $(A_j)_{j \in \iota}$. -/
  A : ι → Matrix κ κ ℂ
  /-- The input vector tuple $(B_j)_{j \in \iota}$. -/
  B : ι → EuclideanSpace ℂ κ
  /-- The output vector $C \in \mathbb{C}^\kappa$. -/
  C : EuclideanSpace ℂ κ
  /-- The value $D = r(0) \in \mathbb{C}$ at the origin. -/
  D : ℂ

namespace FMRealization
section Shifted
variable {ι κ : Type*}
/-- The shifted transition tuple $A^{(\lambda)}_j = A_j + (\lambda - D)^{-1} B_j C^*$. -/
noncomputable def shiftedA (r : FMRealization ι κ) (lam : ℂ) (j : ι) : Matrix κ κ ℂ :=
  r.A j + (lam - r.D)⁻¹ • outerMatrix (r.B j) r.C
lemma shiftedA_def (r : FMRealization ι κ) (lam : ℂ) (j : ι) :
    r.shiftedA lam j = r.A j + (lam - r.D)⁻¹ • outerMatrix (r.B j) r.C := by rfl
/-- Formal Taylor coefficient of an FM realization at $w \in \mathbb{F}_\iota^+$. -/
noncomputable def coeff [Fintype κ] [DecidableEq κ] (r : FMRealization ι κ)
    (w : FreeMonoid ι) : ℂ :=
  FreeMonoid.mulCasesOn (star w) r.D fun j u ↦
    ⟪r.C, Matrix.toEuclideanCLM (𝕜 := ℂ) (FreeMonoid.lift r.A (star u)) (r.B j)⟫_ℂ
lemma coeff_def [Fintype κ] [DecidableEq κ] (r : FMRealization ι κ) (w : FreeMonoid ι) :
    r.coeff w = FreeMonoid.mulCasesOn (star w) r.D fun j u ↦
      ⟪r.C, Matrix.toEuclideanCLM (𝕜 := ℂ) (FreeMonoid.lift r.A (star u)) (r.B j)⟫_ℂ := by rfl
@[simp] lemma coeff_one [Fintype κ] [DecidableEq κ] (r : FMRealization ι κ) : r.coeff 1 = r.D := by
  simp [coeff_def]
@[simp] lemma coeff_mul_of [Fintype κ] [DecidableEq κ] (r : FMRealization ι κ) (u : FreeMonoid ι)
    (j : ι) : r.coeff (u * FreeMonoid.of j) =
      ⟪r.C, Matrix.toEuclideanCLM (𝕜 := ℂ) (FreeMonoid.lift r.A u) (r.B j)⟫_ℂ := by
  simp [coeff_def, star_mul, FreeMonoid.star_of]
end Shifted
section Eval
variable {H H' ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [Fintype ι] [Fintype κ]
/-- The input block operator $\sum_{j \in \iota} Z_j \otimes B_j$. -/
noncomputable def inputCLM (r : FMRealization ι κ) (Z : ι → (H →L[ℂ] H)) :
    H →L[ℂ] PiLp 2 (fun _ : κ ↦ H) := ∑ j : ι, (tensorVecRight (r.B j)).comp (Z j)
lemma inputCLM_def (r : FMRealization ι κ) (Z : ι → (H →L[ℂ] H)) :
    r.inputCLM Z = ∑ j : ι, (tensorVecRight (r.B j)).comp (Z j) := by rfl
@[simp, grind =] lemma inputCLM_apply (r : FMRealization ι κ) (Z : ι → (H →L[ℂ] H)) (ξ : H)
    (s : κ) : r.inputCLM Z ξ s = ∑ j : ι, r.B j s • Z j ξ := by simp [inputCLM_def, sum_apply]
/-- Evaluation of an FM realization $r = (A, B, C, D)$ at $Z$ in its domain. -/
noncomputable def eval (r : FMRealization ι κ) (Z : ι → (H →L[ℂ] H))
    (hZ : IsUnit (linearPencil r.A Z)) : H →L[ℂ] H :=
  r.D • 1 + (tensorVecLeft r.C).comp (hZ.unit⁻¹.val.comp (r.inputCLM Z))
lemma eval_def (r : FMRealization ι κ) (Z : ι → (H →L[ℂ] H)) (hZ : IsUnit (linearPencil r.A Z)) :
    r.eval Z hZ = r.D • 1 + (tensorVecLeft r.C).comp (hZ.unit⁻¹.val.comp (r.inputCLM Z)) := by rfl
@[simp] lemma eval_zero (r : FMRealization ι κ) :
    r.eval (fun _ ↦ (0 : H →L[ℂ] H)) (isUnit_linearPencil_zero r.A) = r.D • 1 := by
  have hin : r.inputCLM (fun _ ↦ (0 : H →L[ℂ] H)) = 0 := by ext ξ s; simp
  rw [eval_def, hin, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero, add_zero]
/-- Similarity invariance of FM realization evaluation under conjugation by `S : H ≃L[ℂ] H'`. -/
theorem eval_conj (r : FMRealization ι κ) (S : H ≃L[ℂ] H') (Z : ι → (H →L[ℂ] H))
    (hZ : IsUnit (linearPencil r.A Z))
    (hZ' : IsUnit (linearPencil r.A
      (fun j ↦ (S : H →L[ℂ] H').comp ((Z j).comp (S.symm : H' →L[ℂ] H))))) :
    r.eval (fun j ↦ (S : H →L[ℂ] H').comp ((Z j).comp (S.symm : H' →L[ℂ] H))) hZ' =
      (S : H →L[ℂ] H').comp ((r.eval Z hZ).comp (S.symm : H' →L[ℂ] H)) := by
  rw [eval_def, eval_def, linearPencil_inv_conj S r.A Z hZ hZ']; ext x
  have hIn : (ContinuousLinearMap.diagEquiv κ S).symm (r.inputCLM
      (fun j ↦ (S : H →L[ℂ] H').comp ((Z j).comp (S.symm : H' →L[ℂ] H))) x) =
      r.inputCLM Z (S.symm x) := by ext s; simp [map_sum]
  have hL : ∀ v : PiLp 2 (fun _ : κ ↦ H),
      tensorVecLeft r.C (ContinuousLinearMap.diagEquiv κ S v) = S (tensorVecLeft r.C v) :=
    fun v ↦ by simp [map_sum]
  simp [hIn, hL, map_smul]
/-- **Schur-complement eigenspace isomorphism for FM realizations.** For $Z$ in the domain of $r$
and $\lambda \ne D$, $\ker(\lambda I - r(Z)) \simeq \ker L_{A^{(\lambda)}}(Z)$, with inverse
sending $v$ to $(\lambda - D)^{-1}(I \otimes C^*) v$. -/
noncomputable def eigenspaceEquiv (r : FMRealization ι κ) (Z : ι → (H →L[ℂ] H))
    (hZ : IsUnit (linearPencil r.A Z)) {lam : ℂ} (hlam : lam ≠ r.D) :
    LinearMap.ker (lam • (1 : H →L[ℂ] H) - r.eval Z hZ).toLinearMap ≃ₗ[ℂ]
      LinearMap.ker (linearPencil (r.shiftedA lam) Z).toLinearMap := by
  have hc : lam - r.D ≠ 0 := sub_ne_zero.mpr hlam
  let Aeq : H ≃L[ℂ] H :=
    { toFun := fun x ↦ (lam - r.D) • x, invFun := fun x ↦ (lam - r.D)⁻¹ • x
      map_add' := fun _ _ ↦ smul_add _ _ _, map_smul' := fun _ _ ↦ smul_comm _ _ _
      left_inv := fun _ ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      right_inv := fun _ ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  let Deq := ContinuousLinearEquiv.unitsEquiv ℂ (PiLp 2 (fun _ : κ ↦ H)) hZ.unit
  have hS1 : (Aeq : H →L[ℂ] H) - (tensorVecLeft r.C).comp ((Deq.symm : _ →L[ℂ] _).comp
      (r.inputCLM Z)) = lam • (1 : H →L[ℂ] H) - r.eval Z hZ := by
    rw [eval_def]; ext x
    change (lam - r.D) • x - tensorVecLeft r.C (hZ.unit⁻¹.val (r.inputCLM Z x)) =
      lam • x - (r.D • x + tensorVecLeft r.C (hZ.unit⁻¹.val (r.inputCLM Z x)))
    rw [sub_smul, sub_add_eq_sub_sub]
  have hS2 : (Deq : _ →L[ℂ] _) - (r.inputCLM Z).comp ((Aeq.symm : H →L[ℂ] H).comp
      (tensorVecLeft r.C)) = linearPencil (r.shiftedA lam) Z := by
    have hterm : (r.inputCLM Z).comp ((Aeq.symm : H →L[ℂ] H).comp (tensorVecLeft r.C)) =
        ∑ j : ι, (lam - r.D)⁻¹ • ContinuousLinearMap.kronCLM (Z j) (outerMatrix (r.B j) r.C) := by
      ext v s; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, inputCLM_apply,
        sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change r.B j s • Z j ((lam - r.D)⁻¹ • tensorVecLeft r.C v) = _
      rw [smul_apply, PiLp.smul_apply, ContinuousLinearMap.kronCLM_apply, tensorVecLeft_apply,
        map_smul, map_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [map_smul, smul_smul, smul_smul, smul_smul, outerMatrix_apply]; congr 1; ring
    have hsum : ∑ j : ι, ContinuousLinearMap.kronCLM (Z j) (r.shiftedA lam j) =
        (∑ j : ι, ContinuousLinearMap.kronCLM (Z j) (r.A j)) +
          ∑ j : ι, (lam - r.D)⁻¹ • ContinuousLinearMap.kronCLM (Z j) (outerMatrix (r.B j) r.C) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [shiftedA_def, ContinuousLinearMap.kronCLM_add_right,
          ContinuousLinearMap.kronCLM_smul_right]
    change linearPencil r.A Z - _ = linearPencil (r.shiftedA lam) Z
    rw [hterm, linearPencil_def, linearPencil_def, hsum, sub_sub]
  exact (LinearEquiv.ofEq _ _
      (congrArg (fun f : H →L[ℂ] H ↦ LinearMap.ker f.toLinearMap) hS1.symm)).trans
    ((ContinuousLinearMap.schurComplementKerEquiv Aeq (tensorVecLeft r.C) (r.inputCLM Z) Deq).trans
      (LinearEquiv.ofEq _ _
        (congrArg (fun f : PiLp 2 (fun _ : κ ↦ H) →L[ℂ] _ ↦ LinearMap.ker f.toLinearMap) hS2)))
lemma eigenspaceEquiv_symm_apply (r : FMRealization ι κ) (Z : ι → (H →L[ℂ] H))
    (hZ : IsUnit (linearPencil r.A Z)) {lam : ℂ} (hlam : lam ≠ r.D)
    (v : LinearMap.ker (linearPencil (r.shiftedA lam) Z).toLinearMap) :
    (((r.eigenspaceEquiv Z hZ hlam).symm v : _) : H) = (lam - r.D)⁻¹ • tensorVecLeft r.C v.1 := by
  rfl
/-- If $v \in \ker L_{A^{(\lambda)}}(Z)$, then $(I \otimes C^*) v$ is a $\lambda$-eigenvector of
$r(Z)$. -/
theorem eval_tensorVecLeft_of_mem_ker_shiftedA (r : FMRealization ι κ) (Z : ι → (H →L[ℂ] H))
    (hZ : IsUnit (linearPencil r.A Z)) {lam : ℂ} (hlam : lam ≠ r.D)
    {v : PiLp 2 (fun _ : κ ↦ H)} (hv : linearPencil (r.shiftedA lam) Z v = 0) :
    r.eval Z hZ (tensorVecLeft r.C v) = lam • tensorVecLeft r.C v := by
  have hmem := ((r.eigenspaceEquiv Z hZ hlam).symm ⟨v, hv⟩).2
  rw [LinearMap.mem_ker] at hmem
  change (lam • (1 : H →L[ℂ] H) - r.eval Z hZ) _ = 0 at hmem
  rw [eigenspaceEquiv_symm_apply, map_smul] at hmem
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hmem).resolve_left
    (inv_ne_zero (sub_ne_zero.mpr hlam)))).symm
/-- The $\lambda$-eigenspace of $r(Z)$ has the same `Module.finrank` as
$\ker L_{A^{(\lambda)}}(Z)$. -/
theorem finrank_eigenspace_eq_finrank_ker_shiftedA (r : FMRealization ι κ) (Z : ι → (H →L[ℂ] H))
    (hZ : IsUnit (linearPencil r.A Z)) {lam : ℂ} (hlam : lam ≠ r.D) :
    Module.finrank ℂ (LinearMap.ker (lam • (1 : H →L[ℂ] H) - r.eval Z hZ).toLinearMap) =
      Module.finrank ℂ (LinearMap.ker (linearPencil (r.shiftedA lam) Z).toLinearMap) :=
  (r.eigenspaceEquiv Z hZ hlam).finrank_eq
end Eval
end FMRealization
/-- Convert a descriptor realization $(A, b, c)$ to the equivalent FM realization
$(A, (A_j b)_j, c, \langle c, b \rangle)$. -/
noncomputable def DescriptorRealization.toFM {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (r : DescriptorRealization ι κ) : FMRealization ι κ where
  A := r.A; B := fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (r.A j) r.b; C := r.c; D := ⟪r.c, r.b⟫_ℂ
@[simp] lemma DescriptorRealization.toFM_A {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (r : DescriptorRealization ι κ) : r.toFM.A = r.A := by rfl
@[simp] lemma DescriptorRealization.toFM_B {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (r : DescriptorRealization ι κ) (j : ι) :
    r.toFM.B j = Matrix.toEuclideanCLM (𝕜 := ℂ) (r.A j) r.b := by rfl
@[simp] lemma DescriptorRealization.toFM_C {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (r : DescriptorRealization ι κ) : r.toFM.C = r.c := by rfl
@[simp] lemma DescriptorRealization.toFM_D {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (r : DescriptorRealization ι κ) : r.toFM.D = ⟪r.c, r.b⟫_ℂ := by rfl
/-- `DescriptorRealization.toFM` agrees with `r` in operator evaluation on the entire domain. -/
theorem DescriptorRealization.toFM_eval {H ι κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (r : DescriptorRealization ι κ) (Z : ι → (H →L[ℂ] H)) (hZ : IsUnit (linearPencil r.A Z)) :
    r.toFM.eval Z (by simpa using hZ) = r.eval Z hZ := by
  have hZ' : IsUnit (linearPencil r.toFM.A Z) := by simpa using hZ
  have hL : hZ'.unit⁻¹.val * linearPencil r.A Z = 1 := by
    simpa only [toFM_A] using isUnit_inv_mul_val hZ'
  have hinv_eq : hZ'.unit⁻¹.val = hZ.unit⁻¹.val := by
    rw [← mul_one hZ'.unit⁻¹.val, ← isUnit_mul_inv_val hZ, ← mul_assoc, hL, one_mul]
  rw [FMRealization.eval_def, DescriptorRealization.eval_def, hinv_eq]
  have hin : r.toFM.inputCLM Z =
      ((1 : PiLp 2 (fun _ : κ ↦ H) →L[ℂ] _) - linearPencil r.A Z).comp (tensorVecRight r.b) := by
    ext ξ s; rw [FMRealization.inputCLM_apply, ContinuousLinearMap.comp_apply,
      sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, linearPencil_def,
      sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, sub_sub_cancel,
      sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toFM_B, ContinuousLinearMap.kronCLM_apply, Matrix.toEuclideanCLM_apply_apply,
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [tensorVecRight_apply, map_smul, smul_smul]
  have hinv_sub : hZ.unit⁻¹.val.comp (1 - linearPencil r.A Z) = hZ.unit⁻¹.val - 1 := by
    change hZ.unit⁻¹.val * (1 - linearPencil r.A Z) = _
    rw [mul_sub, mul_one, isUnit_inv_mul_val hZ]
  rw [hin, ← ContinuousLinearMap.comp_assoc (hZ.unit⁻¹.val), hinv_sub,
    ContinuousLinearMap.sub_comp, show (1 : PiLp 2 (fun _ : κ ↦ H) →L[ℂ] _).comp
      (tensorVecRight r.b) = tensorVecRight r.b from by ext x s; rfl,
    ContinuousLinearMap.comp_sub, toFM_C, toFM_D, tensorVecLeft_comp_tensorVecRight]
  abel
/-- `DescriptorRealization.toFM` has the same formal Taylor coefficients as `r`. -/
theorem DescriptorRealization.toFM_coeff {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (r : DescriptorRealization ι κ) (w : FreeMonoid ι) : r.toFM.coeff w = r.coeff w := by
  have hw : w = star (star w) := (star_star w).symm
  generalize star w = v at hw
  cases v using FreeMonoid.inductionOn' with
  | one => subst hw; simp
  | of_mul j u =>
    rw [hw, star_mul, FreeMonoid.star_of, FMRealization.coeff_mul_of,
      DescriptorRealization.coeff_def, map_mul, FreeMonoid.lift_eval_of, map_mul,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, toFM_A, toFM_B, toFM_C]

/-! #### Canonical NC rational inner realization and multiplicity-one eigenspace -/
section NCRationalInner
variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]
/-- The canonical FM realization attached to a matrix tuple `T` and vector `x`:
$A_j = T_j^*(I - x x^*)$, $B_j = T_j^* x$, $C = x$, $D = 0$. -/
noncomputable def ncRationalInnerFM (T : ι → Matrix κ κ ℂ) (x : EuclideanSpace ℂ κ) :
    FMRealization ι κ where
  A := fun j ↦ (T j)ᴴ * (1 - outerMatrix x x)
  B := fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)ᴴ x; C := x; D := 0
@[simp] lemma ncRationalInnerFM_A (T : ι → Matrix κ κ ℂ) (x : EuclideanSpace ℂ κ) (j : ι) :
    (ncRationalInnerFM T x).A j = (T j)ᴴ * (1 - outerMatrix x x) := by rfl
@[simp] lemma ncRationalInnerFM_B (T : ι → Matrix κ κ ℂ) (x : EuclideanSpace ℂ κ) (j : ι) :
    (ncRationalInnerFM T x).B j = Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)ᴴ x := by rfl
@[simp] lemma ncRationalInnerFM_C (T : ι → Matrix κ κ ℂ) (x : EuclideanSpace ℂ κ) :
    (ncRationalInnerFM T x).C = x := by rfl
@[simp] lemma ncRationalInnerFM_D (T : ι → Matrix κ κ ℂ) (x : EuclideanSpace ℂ κ) :
    (ncRationalInnerFM T x).D = 0 := by rfl
@[simp] lemma ncRationalInnerFM_shiftedA_one (T : ι → Matrix κ κ ℂ) (x : EuclideanSpace ℂ κ)
    (j : ι) : (ncRationalInnerFM T x).shiftedA 1 j = (T j)ᴴ := by
  rw [FMRealization.shiftedA_def]
  simp only [ncRationalInnerFM_A, ncRationalInnerFM_B, ncRationalInnerFM_C, ncRationalInnerFM_D,
    sub_zero, inv_one, one_smul, Matrix.mul_sub, Matrix.mul_one, mul_outerMatrix, sub_add_cancel]
end NCRationalInner

/-! #### Nontrivial `Fin 2` separating witness -/
/-- Explicit `Fin 2` witness: $E_{01}, E_{10} \in M_2(\mathbb{C})$ form an irreducible row
coisometry whose dual Kraus map is unital (a unital quantum channel). -/
theorem exists_unital_quantum_channel_fin_two :
    ∃ T : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      PaperLib.ContinuousLinearMap.IsRowCoisometry
        (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)) ∧
      PaperLib.ContinuousLinearMap.IsIrreducibleTuple
        (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)) ∧
      ContinuousLinearMap.krausDual (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)) 1 = 1 := by
  let T : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦
    if j = 0 then Matrix.single 0 1 1 else Matrix.single 1 0 1
  have hT0H : (T 0)ᴴ = T 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [T, Matrix.single]
  have hT1H : (T 1)ᴴ = T 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [T, Matrix.single]
  have hcoiso : PaperLib.ContinuousLinearMap.IsRowCoisometry
      (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)) := by
    rw [PaperLib.ContinuousLinearMap.isRowCoisometry_iff]
    have hmat : ∑ j : Fin 2, T j * (T j)ᴴ = 1 := by
      rw [Fin.sum_univ_two, hT0H, hT1H]
      ext i j; fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Matrix.single]
    rw [show ∑ j : Fin 2, Matrix.toEuclideanCLM (𝕜 := ℂ) (T j) *
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)).adjoint =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (∑ j : Fin 2, T j * (T j)ᴴ) from by
          rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Matrix.adjoint_toEuclideanCLM, ← map_mul], hmat, map_one]
  have hdual : ContinuousLinearMap.krausDual
      (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)) 1 = 1 := by
    rw [← ContinuousLinearMap.isRowCoisometry_transpose_iff_krausDual_one,
      ContinuousLinearMap.isRowCoisometry_transpose_iff_adjoint,
      PaperLib.ContinuousLinearMap.isRowCoisometry_iff, Fin.sum_univ_two, hT0H, hT1H]
    simpa [Fin.sum_univ_two, add_comm] using
      PaperLib.ContinuousLinearMap.isRowCoisometry_iff.mp hcoiso
  have hirr : PaperLib.ContinuousLinearMap.IsIrreducibleTuple
      (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (T j)) := by
    rw [PaperLib.ContinuousLinearMap.isIrreducibleTuple_iff_forall_submodule]
    refine ⟨inferInstance, fun K hK ↦ or_iff_not_imp_left.mpr fun hKne ↦ ?_⟩
    obtain ⟨x, hxK, hx0⟩ := K.exists_mem_ne_zero_of_ne_bot hKne
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have hT0 (y : EuclideanSpace ℂ (Fin 2)) :
        Matrix.toEuclideanCLM (𝕜 := ℂ) (T 0) y = y 1 • e₀ := by
      ext i; rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
      fin_cases i <;> simp [T, e₀, Matrix.single]
    have hT1 (y : EuclideanSpace ℂ (Fin 2)) :
        Matrix.toEuclideanCLM (𝕜 := ℂ) (T 1) y = y 0 • e₁ := by
      ext i; rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
      fin_cases i <;> simp [T, e₁, Matrix.single]
    have hdec (y : EuclideanSpace ℂ (Fin 2)) : y = y 0 • e₀ + y 1 • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    have hcoord : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx0 (by rw [hdec x, h.1, h.2]; simp)
    have he : e₀ ∈ K ∧ e₁ ∈ K := by
      rcases hcoord with h0 | h1
      · have he₁ : e₁ ∈ K := by
          have hm : (x 0)⁻¹ • (x 0 • e₁) ∈ K := K.smul_mem _ (hT1 x ▸ hK 1 x hxK)
          rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at hm
        exact ⟨by simpa [hT0, e₁] using hK 0 e₁ he₁, he₁⟩
      · have he₀ : e₀ ∈ K := by
          have hm : (x 1)⁻¹ • (x 1 • e₀) ∈ K := K.smul_mem _ (hT0 x ▸ hK 0 x hxK)
          rwa [smul_smul, inv_mul_cancel₀ h1, one_smul] at hm
        exact ⟨he₀, by simpa [hT1, e₀] using hK 1 e₀ he₀⟩
    exact eq_top_iff.mpr fun y _ ↦ hdec y ▸ K.add_mem (K.smul_mem _ he.1) (K.smul_mem _ he.2)
  exact ⟨T, hcoiso, hirr, hdual⟩

end NCRational

end PaperLib
