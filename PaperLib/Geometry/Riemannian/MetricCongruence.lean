module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Hom

import PaperLib.Statistics.Whitening.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

/-!
# Congruent Riemannian Metrics and Positive-Definite Metric Square Roots

Given a smooth Riemannian metric `ḡ` on a smooth manifold `M` and a smooth field of invertible
fiberwise linear endomorphisms `P : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x`, the
congruent metric `g = Pᵀ ḡ P` is defined fiberwise by `g_x(u, v) = ḡ_x(P_x u, P_x v)`.

When `M` has finite-dimensional model space `E`, any two smooth Riemannian metrics `ḡ` and `g` on
`M` are related by a unique smooth `ḡ`-self-adjoint positive-definite endomorphism field `P` such
that `g_x(u, v) = ḡ_x(P_x u, P_x v)` for all `x ∈ M` and `u, v ∈ T_x M` (and similarly on any
open subset `U ⊆ M`).

## Main declarations

* `Bundle.ContMDiffRiemannianMetric.congruent`: pull back a smooth Riemannian metric `ḡ` along an
  invertible smooth endomorphism field `P` via
  `(ḡ.congruent P hP).inner x u v = ḡ.inner x (P x u) (P x v)`.
* `Bundle.ContMDiffRiemannianMetric.congruent_inner`,
  `Bundle.ContMDiffRiemannianMetric.congruent_id`,
  `Bundle.ContMDiffRiemannianMetric.congruent_comp`,
  `Bundle.ContMDiffRiemannianMetric.congruent_smul_id`.
* `Bundle.ContMDiffRiemannianMetric.IsSelfAdjointEndo`,
  `Bundle.ContMDiffRiemannianMetric.IsPosDefEndo`: fiberwise self-adjointness and strict
  positive-definiteness of an endomorphism with respect to `ḡ`.
* `Bundle.ContMDiffRiemannianMetric.existsUnique_selfAdjoint_posDef_congruent`,
  `Bundle.ContMDiffRiemannianMetric.existsUnique_selfAdjoint_posDef_congruent_open`: global and
  local existence and uniqueness of the smooth `ḡ`-self-adjoint positive-definite square root `P`
  relating two smooth Riemannian metrics `ḡ` and `g`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Chapter 2.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer, 2018, Chapter 2.
-/

noncomputable section

public section

open Bundle FiberBundle Manifold Matrix Module Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace Bundle
namespace ContMDiffRiemannianMetric

section Congruence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def congruentInner
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (P : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (P x)).comp ((g.inner x).comp (P x))

private lemma congruentInner_apply
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (P : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M)
    (v w : TangentSpace I x) :
    congruentInner g P x v w = g.inner x (P x v) (P x w) := rfl

private lemma isVonNBounded_congruentInner
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (P : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (hP : ∀ x, (P x).IsInvertible) (x : M) :
    Bornology.IsVonNBounded ℝ {v : TangentSpace I x | congruentInner g P x v v < 1} := by
  obtain ⟨e, he⟩ := hP x
  have hsub :
      {v : TangentSpace I x | congruentInner g P x v v < 1} ⊆
        e.symm '' {w : TangentSpace I x | g.inner x w w < 1} := by
    intro v hv
    refine ⟨P x v, ?_, ?_⟩
    · simpa only [mem_ofPred_eq, congruentInner_apply] using hv
    · have hp : (e : TangentSpace I x →L[ℝ] TangentSpace I x) = P x := he
      simp [← hp]
  exact ((g.isVonNBounded x).image e.symm.toContinuousLinearMap).subset hsub

private lemma contMDiff_congruentInner
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (P : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (hP_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        x (P x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
        (congruentInner g P x)) := by
  intro x₀
  have hP0 := (contMDiffAt_hom_bundle (f := fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
    (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (P x))).mp (hP_smooth x₀)
  exact Bundle.contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates
    (f := id) (g.contMDiff x₀) hP0.2

/-- The congruent Riemannian metric `Pᵀ g P` induced from a smooth Riemannian metric `g` by a
smooth field of invertible endomorphisms `P` of the tangent bundle, given fiberwise by
`(g.congruent P hP).inner x u v = g.inner x (P x u) (P x v)`. -/
def congruent
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (P : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (hP_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        x (P x)))
    (hP_inv : ∀ x, (P x).IsInvertible) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) where
  inner := congruentInner g P
  symm x v w := g.symm x (P x v) (P x w)
  pos x v hv := by
    obtain ⟨e, he⟩ := hP_inv x
    have hPv : P x v ≠ 0 := by
      intro h0
      have hv0 : e v = 0 := by
        have hp : (e : TangentSpace I x →L[ℝ] TangentSpace I x) = P x := he
        change (e : TangentSpace I x →L[ℝ] TangentSpace I x) v = 0
        rw [hp]
        exact h0
      exact hv (e.injective (hv0.trans (map_zero e).symm))
    exact g.pos x (P x v) hPv
  isVonNBounded := isVonNBounded_congruentInner g P hP_inv
  contMDiff := contMDiff_congruentInner g P hP_smooth

/-- Pointwise inner product of a congruent Riemannian metric `Pᵀ g P`. -/
@[simp, grind =]
theorem congruent_inner
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (P : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (hP_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        x (P x)))
    (hP_inv : ∀ x, (P x).IsInvertible) (x : M) (u v : TangentSpace I x) :
    (g.congruent P hP_smooth hP_inv).inner x u v = g.inner x (P x u) (P x v) := by
  simp [congruent, congruentInner]

/-- Congruent pullback by the identity endomorphism field recovers `g`. -/
@[simp]
theorem congruent_id
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (P : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (hP_id : ∀ x, P x = ContinuousLinearMap.id ℝ (TangentSpace I x))
    (hP_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        x (P x)))
    (hP_inv : ∀ x, (P x).IsInvertible) :
    g.congruent P hP_smooth hP_inv = g := by
  ext x u v
  simp [hP_id]

/-- Functoriality of congruent pullback under pointwise composition of endomorphism fields. -/
theorem congruent_comp
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (P Q : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (hP_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        x (P x)))
    (hP_inv : ∀ x, (P x).IsInvertible)
    (hQ_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        x (Q x)))
    (hQ_inv : ∀ x, (Q x).IsInvertible) :
    (g.congruent P hP_smooth hP_inv).congruent Q hQ_smooth hQ_inv =
      g.congruent (fun x ↦ (P x).comp (Q x)) (hP_smooth.clm_bundle_comp hQ_smooth)
        (fun x ↦ (hP_inv x).comp (hQ_inv x)) := by
  ext x u v
  simp

/-- Scalar dilation `P_x = a(x) • id` induces conformal rescaling by `a(x)^2`. -/
theorem congruent_smul_id
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a : M → ℝ) (ha : ContMDiff I 𝓘(ℝ) ∞ a) (ha_ne : ∀ x, a x ≠ 0)
    (hP_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        x (a x • ContinuousLinearMap.id ℝ (TangentSpace I x))))
    (hP_inv : ∀ x, (a x • ContinuousLinearMap.id ℝ (TangentSpace I x)).IsInvertible) :
    g.congruent (fun x ↦ a x • ContinuousLinearMap.id ℝ (TangentSpace I x)) hP_smooth hP_inv =
      g.rescale (fun x ↦ a x ^ 2) (ha.pow 2) (fun x ↦ sq_pos_of_ne_zero (ha_ne x)) := by
  ext x u v
  simp only [congruent_inner, smul_apply, ContinuousLinearMap.id_apply,
    rescale_inner, map_smul, smul_eq_mul]
  ring

end Congruence

section SelfAdjointPosDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An endomorphism `A : TangentSpace I x →L[ℝ] TangentSpace I x` is `g`-self-adjoint if
`g_x(A u, v) = g_x(u, A v)` for all `u, v ∈ TangentSpace I x`. -/
def IsSelfAdjointEndo {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x : M) (A : TangentSpace I x →L[ℝ] TangentSpace I x) : Prop :=
  ∀ u v : TangentSpace I x, g.inner x (A u) v = g.inner x u (A v)

/-- Unfolding lemma for `IsSelfAdjointEndo`. -/
theorem isSelfAdjointEndo_def {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x : M) (A : TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsSelfAdjointEndo g x A ↔ ∀ u v : TangentSpace I x, g.inner x (A u) v = g.inner x u (A v) :=
  Iff.rfl

/-- An endomorphism `A : TangentSpace I x →L[ℝ] TangentSpace I x` is `g`-positive-definite if
`0 < g_x(A u, u)` for every nonzero `u ∈ TangentSpace I x`. -/
def IsPosDefEndo {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x : M) (A : TangentSpace I x →L[ℝ] TangentSpace I x) : Prop :=
  ∀ u : TangentSpace I x, u ≠ 0 → 0 < g.inner x (A u) u

/-- Unfolding lemma for `IsPosDefEndo`. -/
theorem isPosDefEndo_def {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x : M) (A : TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsPosDefEndo g x A ↔ ∀ u : TangentSpace I x, u ≠ 0 → 0 < g.inner x (A u) u :=
  Iff.rfl

/-- Any `g`-positive-definite endomorphism of a finite-dimensional tangent space is invertible. -/
theorem IsPosDefEndo.isInvertible [FiniteDimensional ℝ E] {n : ℕ∞ω}
    {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
    {x : M} {A : TangentSpace I x →L[ℝ] TangentSpace I x} (hA : IsPosDefEndo g x A) :
    A.IsInvertible := by
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hu0
    have hpos := hA u hu0
    rw [hu, map_zero, zero_apply] at hpos
    exact lt_irrefl 0 hpos
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    ((trivializationAt E (TangentSpace I) x).linearEquivAt ℝ x
      (mem_baseSet_trivializationAt E (TangentSpace I) x)).finiteDimensional
  let e : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x :=
    LinearEquiv.ofInjectiveEndo A.toLinearMap hinj
  exact ⟨e.toContinuousLinearEquiv, by ext v; rfl⟩

end SelfAdjointPosDef

section PolarSquareRoot

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

private abbrev symMatSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {S | S.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' ha hb := ha.add hb
  smul_mem' c _ ha := ha.smul c

private abbrev SymMat (d : ℕ) := symMatSubmodule d

private def symmetrizeVecL (d : ℕ) : (Fin d × Fin d → ℝ) →L[ℝ] SymMat d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        ⟨Matrix.of fun i j ↦ (v (i, j) + v (j, i)) / 2, by
          ext i j
          simp [add_comm]⟩
      map_add' := fun v w ↦ by
        ext i j
        simp only [Matrix.of_apply, Pi.add_apply, Submodule.coe_add, Matrix.add_apply]
        ring
      map_smul' := fun c v ↦ by
        ext i j
        simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Submodule.coe_smul, Matrix.smul_apply]
        ring }

private lemma symmetrizeVecL_of_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    (symmetrizeVecL d (fun ij ↦ A ij.1 ij.2)).1 = A := by
  ext i j
  have hij : A j i = A i j := congrFun (congrFun hA i) j
  simp [symmetrizeVecL, hij]

private def projSymMat (d : ℕ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] SymMat d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦
        ⟨Matrix.of fun i j ↦ (A i j + A j i) / 2, by
          ext i j
          simp [add_comm]⟩
      map_add' := fun A B ↦ by
        ext i j
        simp only [Matrix.of_apply, Matrix.add_apply, Submodule.coe_add]
        ring
      map_smul' := fun c A ↦ by
        ext i j
        simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
          Submodule.coe_smul]
        ring }

private lemma projSymMat_of_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    projSymMat d A = ⟨A, hA⟩ := by
  ext i j
  have hij : A j i = A i j := congrFun (congrFun hA i) j
  simp [projSymMat, hij]

private def symMatSq {d : ℕ} (X : SymMat d) : SymMat d :=
  ⟨X.1 * X.1, by
    change (X.1 * X.1)ᵀ = X.1 * X.1
    rw [Matrix.transpose_mul, X.2.eq]⟩

private def symMatSylvester {d : ℕ} (P : SymMat d) : SymMat d →ₗ[ℝ] SymMat d where
  toFun H := ⟨P.1 * H.1 + H.1 * P.1, by
    change (P.1 * H.1 + H.1 * P.1)ᵀ = P.1 * H.1 + H.1 * P.1
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      P.2.eq, H.2.eq, add_comm]⟩
  map_add' H₁ H₂ := by
    ext
    simp [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c H := by
    ext
    simp

private lemma symMatSylvester_injective {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) :
    Function.Injective (symMatSylvester ⟨P, hP.isHermitian⟩) := by
  rw [injective_iff_map_eq_zero]
  intro H hH
  have hH0 : P * H.1 + H.1 * P = 0 := congrArg Subtype.val hH
  have hHerm : P.IsHermitian := hP.isHermitian
  let U : Matrix (Fin d) (Fin d) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin d) ℝ := hHerm.eigenvectorUnitary.2
  have hU_mul_star : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hU_unit
  have hdiag : star U * P * U = Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) := by
    have hdiag0 := Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary (𝕜 := ℝ) hHerm
    simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] using hdiag0
  let K : Matrix (Fin d) (Fin d) ℝ := star U * H.1 * U
  have hK0 : Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) * K +
      K * Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) = 0 := by
    calc
      Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) * K +
          K * Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues)
        = (star U * P * U) * (star U * H.1 * U) + (star U * H.1 * U) * (star U * P * U) := by
            rw [hdiag]
      _ = star U * P * (U * star U) * H.1 * U + star U * H.1 * (U * star U) * P * U := by
            simp only [Matrix.mul_assoc]
      _ = star U * (P * H.1 + H.1 * P) * U := by
            rw [hU_mul_star]
            simp only [Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hH0, Matrix.mul_zero, Matrix.zero_mul]
  have hK_entry : ∀ i j : Fin d, K i j = 0 := by
    intro i j
    have hij := congrFun (congrFun hK0 i) j
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] at hij
    have hpos_i : 0 < hHerm.eigenvalues i := hP.eigenvalues_pos i
    have hpos_j : 0 < hHerm.eigenvalues j := hP.eigenvalues_pos j
    have hne : hHerm.eigenvalues i + hHerm.eigenvalues j ≠ 0 := by linarith
    have hmul : (hHerm.eigenvalues i + hHerm.eigenvalues j) * K i j = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hK_eq_zero : K = 0 := by
    ext i j
    exact hK_entry i j
  have hH_rec : H.1 = U * K * star U := by
    calc
      H.1 = (U * star U) * H.1 * (U * star U) := by rw [hU_mul_star, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * H.1 * U) * star U := by simp only [Matrix.mul_assoc]
      _ = U * K * star U := rfl
  apply Subtype.ext
  simp [hH_rec, hK_eq_zero]

private lemma contDiff_symMatSq (d : ℕ) : ContDiff ℝ ∞ (@symMatSq d) := by
  have hentry : ∀ i j : Fin d, ContDiff ℝ ∞ (fun X : SymMat d ↦ X.1 i j) := by
    intro i j
    let evalIJ : SymMat d →L[ℝ] ℝ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin d → ℝ) i)).comp
        (Submodule.subtypeL (R := ℝ) (symMatSubmodule d))
    exact evalIJ.contDiff
  have hpi : ContDiff ℝ ∞ (fun X : SymMat d ↦ (X.1 * X.1 : Matrix (Fin d) (Fin d) ℝ)) := by
    change ContDiff ℝ ∞ (fun X : SymMat d ↦ fun i j ↦ (X.1 * X.1) i j)
    rw [contDiff_pi]
    intro i
    rw [contDiff_pi]
    intro j
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun k _ ↦ (hentry i k).mul (hentry k j)
  have heq : (@symMatSq d) = fun X : SymMat d ↦ projSymMat d (X.1 * X.1) := by
    funext X
    exact (projSymMat_of_isSymm (by
      change (X.1 * X.1)ᵀ = X.1 * X.1
      rw [Matrix.transpose_mul, X.2.eq])).symm
  rw [heq]
  exact ((projSymMat d).contDiff).comp hpi

private lemma hasFDerivAt_symMatSq {d : ℕ} (P : SymMat d) :
    HasFDerivAt (@symMatSq d) ((symMatSylvester P).toContinuousLinearMap) P := by
  let evalIJ (i j : Fin d) : SymMat d →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin d → ℝ) i)).comp
      (Submodule.subtypeL (R := ℝ) (symMatSubmodule d))
  have hentry (i j : Fin d) :
      HasFDerivAt (fun X : SymMat d ↦ (X.1 * X.1) i j)
        (∑ k : Fin d, (P.1 k j • evalIJ i k + P.1 i k • evalIJ k j)) P := by
    have hmul (k : Fin d) :
        HasFDerivAt (fun X : SymMat d ↦ evalIJ i k X * evalIJ k j X)
          (evalIJ i k P • evalIJ k j + evalIJ k j P • evalIJ i k) P :=
      ((evalIJ i k).hasFDerivAt (x := P)).mul ((evalIJ k j).hasFDerivAt (x := P))
    have hsum := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hmul k
    have hfun : (fun X : SymMat d ↦ (X.1 * X.1) i j) =
        ∑ k : Fin d, fun X : SymMat d ↦ evalIJ i k X * evalIJ k j X := by
      funext X
      rw [Finset.sum_apply]
      rfl
    have hder_eq : (∑ k : Fin d, (P.1 k j • evalIJ i k + P.1 i k • evalIJ k j)) =
        ∑ k : Fin d, (evalIJ i k P • evalIJ k j + evalIJ k j P • evalIJ i k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change P.1 k j • evalIJ i k + P.1 i k • evalIJ k j =
        P.1 i k • evalIJ k j + P.1 k j • evalIJ i k
      rw [add_comm]
    rw [hfun, hder_eq]
    exact hsum
  have hpi :
      HasFDerivAt (fun X : SymMat d ↦ (X.1 * X.1 : Matrix (Fin d) (Fin d) ℝ))
        (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
          ∑ k : Fin d, (P.1 k j • evalIJ i k + P.1 i k • evalIJ k j)) P := by
    change HasFDerivAt (fun X : SymMat d ↦ fun i j ↦ (X.1 * X.1) i j) _ P
    exact hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ hentry i j
  have heq_fn : (@symMatSq d) = fun X : SymMat d ↦ projSymMat d (X.1 * X.1) := by
    funext X
    exact (projSymMat_of_isSymm (by
      change (X.1 * X.1)ᵀ = X.1 * X.1
      rw [Matrix.transpose_mul, X.2.eq])).symm
  rw [heq_fn]
  have hcomp := ((projSymMat d).hasFDerivAt (x := P.1 * P.1)).comp P hpi
  have hder :
      (projSymMat d).comp (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
          ∑ k : Fin d, (P.1 k j • evalIJ i k + P.1 i k • evalIJ k j)) =
        (symMatSylvester P).toContinuousLinearMap := by
    refine DFunLike.ext _ _ fun H ↦ Subtype.ext ?_
    have hsymm : (P.1 * H.1 + H.1 * P.1).IsSymm := by
      change (P.1 * H.1 + H.1 * P.1)ᵀ = P.1 * H.1 + H.1 * P.1
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, P.2.eq, H.2.eq,
        add_comm]
    have hmat :
        ((ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
            ∑ k : Fin d, (P.1 k j • evalIJ i k + P.1 i k • evalIJ k j)) H :
          Matrix (Fin d) (Fin d) ℝ) = P.1 * H.1 + H.1 * P.1 := by
      ext i j
      simp only [ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply,
        add_apply, smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply, evalIJ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change P.1 k j * H.1 i k + P.1 i k * H.1 k j = P.1 i k * H.1 k j + H.1 i k * P.1 k j
      ring
    change (projSymMat d ((ContinuousLinearMap.pi _) H)).1 = P.1 * H.1 + H.1 * P.1
    rw [hmat, projSymMat_of_isSymm hsymm]
  exact hder ▸ hcomp

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isOpen_symMat_posDef (d : ℕ) : IsOpen {X : SymMat d | X.1.PosDef} := by
  by_cases hd : d = 0
  · subst hd
    have huniv : {X : SymMat 0 | X.1.PosDef} = Set.univ := by
      ext X
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      refine ⟨X.2, fun v hv ↦ False.elim (hv (Subsingleton.elim v 0))⟩
    rw [huniv]
    exact isOpen_univ
  · have : NeZero d := ⟨hd⟩
    have hne_sphere : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    have hcomp_sphere : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      isCompact_sphere _ _
    have hofLp_cont : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp) :=
      PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)
    have hquad_cont (A : Fin d → Fin d → ℝ) :
        Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp ⬝ᵥ (Matrix.of A *ᵥ u.ofLp)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
      refine continuous_sum_finset Finset.univ _ fun i _ ↦ ?_
      refine ((continuous_apply i).comp hofLp_cont).mul ?_
      refine continuous_sum_finset Finset.univ _ fun j _ ↦ ?_
      exact continuous_const.mul ((continuous_apply j).comp hofLp_cont)
    let U_mat : Set (Fin d → Fin d → ℝ) :=
      {A | ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        0 < u.ofLp ⬝ᵥ (Matrix.of A *ᵥ u.ofLp)}
    have hU_open : IsOpen U_mat := by
      rw [Metric.isOpen_iff]
      intro A₀ hA₀
      obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
        hcomp_sphere.exists_isMinOn hne_sphere (hquad_cont A₀).continuousOn
      have hm_pos : 0 < u₀.ofLp ⬝ᵥ (Matrix.of A₀ *ᵥ u₀.ofLp) := hA₀ u₀ hu₀_mem
      set m := u₀.ofLp ⬝ᵥ (Matrix.of A₀ *ᵥ u₀.ofLp)
      refine ⟨m / ((d : ℝ) ^ 2 + 1), div_pos hm_pos (by positivity), fun A hA_dist u hu_mem ↦ ?_⟩
      have hm_le : m ≤ u.ofLp ⬝ᵥ (Matrix.of A₀ *ᵥ u.ofLp) := hu₀_min hu_mem
      have hu_coord (i : Fin d) : |u.ofLp i| ≤ 1 := by
        have h1 : ‖u.ofLp i‖ ≤ ‖u‖ := PiLp.norm_apply_le u i
        have h2 : ‖u‖ = 1 := by simpa using hu_mem
        simpa [Real.norm_eq_abs, h2] using h1
      have hentry_le (i j : Fin d) : |A i j - A₀ i j| ≤ dist A A₀ := by
        have h1 : ‖(A - A₀) i j‖ ≤ ‖A - A₀‖ :=
          (norm_le_pi_norm ((A - A₀) i) j).trans (norm_le_pi_norm (A - A₀) i)
        simpa [Real.norm_eq_abs, dist_eq_norm] using h1
      have hdiff_bound :
          |u.ofLp ⬝ᵥ ((Matrix.of A - Matrix.of A₀) *ᵥ u.ofLp)| ≤ (d : ℝ) ^ 2 * dist A A₀ := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.of_apply]
        calc
          |∑ i, u.ofLp i * ∑ j, (A i j - A₀ i j) * u.ofLp j|
            ≤ ∑ i, |u.ofLp i * ∑ j, (A i j - A₀ i j) * u.ofLp j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i, |u.ofLp i| * |∑ j, (A i j - A₀ i j) * u.ofLp j| :=
                Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
          _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, dist A A₀ := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                calc
                  |u.ofLp i| * |∑ j, (A i j - A₀ i j) * u.ofLp j|
                    ≤ 1 * ∑ j, |(A i j - A₀ i j) * u.ofLp j| := by
                        gcongr
                        · exact hu_coord i
                        · exact Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _j : Fin d, dist A A₀ := by
                        rw [one_mul]
                        refine Finset.sum_le_sum fun j _ ↦ ?_
                        rw [abs_mul]
                        calc
                          |A i j - A₀ i j| * |u.ofLp j| ≤ dist A A₀ * 1 := by
                            gcongr
                            · exact hentry_le i j
                            · exact hu_coord j
                          _ = dist A A₀ := mul_one _
          _ = (d : ℝ) ^ 2 * dist A A₀ := by simp [sq, mul_assoc]
      have hdist_lt : (d : ℝ) ^ 2 * dist A A₀ < m := by
        have hd_pos : 0 < (d : ℝ) ^ 2 := sq_pos_of_ne_zero (Nat.cast_ne_zero.mpr hd)
        have h1 : (d : ℝ) ^ 2 * dist A A₀ < (d : ℝ) ^ 2 * (m / ((d : ℝ) ^ 2 + 1)) :=
          mul_lt_mul_of_pos_left hA_dist hd_pos
        have h2 : (d : ℝ) ^ 2 * (m / ((d : ℝ) ^ 2 + 1)) ≤ m := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg (d : ℝ)]
        linarith
      have hsplit : u.ofLp ⬝ᵥ (Matrix.of A *ᵥ u.ofLp) =
          u.ofLp ⬝ᵥ (Matrix.of A₀ *ᵥ u.ofLp) +
            u.ofLp ⬝ᵥ ((Matrix.of A - Matrix.of A₀) *ᵥ u.ofLp) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.of_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have habs := neg_abs_le (u.ofLp ⬝ᵥ ((Matrix.of A - Matrix.of A₀) *ᵥ u.ofLp))
      linarith
    have hpre : (fun X : SymMat d ↦ (X.1 : Fin d → Fin d → ℝ)) ⁻¹' U_mat =
        {X : SymMat d | X.1.PosDef} := by
      ext X
      simp only [mem_ofPred_eq, U_mat, Matrix.posDef_iff_dotProduct_mulVec,
        star_trivial, Metric.mem_sphere, dist_zero_right]
      refine ⟨fun hs ↦ ⟨X.2, fun v hv ↦ ?_⟩,
        fun ⟨_, hpd⟩ u hu ↦ hpd fun h0 ↦ by
          have hu0 : u = 0 := (WithLp.ofLp_injective (p := 2)) h0
          simp [hu0] at hu⟩
      let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
      have hw : w ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
      have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      let u : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
      have hu_mem : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnw]
      have hu_pos : 0 < u.ofLp ⬝ᵥ (X.1 *ᵥ u.ofLp) := hs u hu_mem
      have hquad : u.ofLp ⬝ᵥ (X.1 *ᵥ u.ofLp) = (‖w‖⁻¹) ^ 2 * (v ⬝ᵥ (X.1 *ᵥ v)) := by
        simp only [u, w, WithLp.ofLp_smul, dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hquad] at hu_pos
      exact pos_of_mul_pos_right hu_pos (sq_nonneg _)
    have htoPi : Continuous (fun X : SymMat d ↦ (X.1 : Fin d → Fin d → ℝ)) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      let evalIJ : SymMat d →L[ℝ] ℝ :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin d → ℝ) i)).comp
          (Submodule.subtypeL (R := ℝ) (symMatSubmodule d))
      exact evalIJ.continuous
    rw [← hpre]
    exact hU_open.preimage htoPi

private lemma contDiffAt_covSqrt_symMat {d : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) :
    ContDiffAt ℝ ∞ (fun X : SymMat d ↦ Matrix.covSqrt X.1) ⟨S₀, hS₀.isHermitian⟩ := by
  let P₀ : SymMat d := ⟨Matrix.covSqrt S₀, Matrix.isSymm_covSqrt S₀⟩
  have hP₀_pos : P₀.1.PosDef := hS₀.posDef_covSqrt
  have hsq_P₀ : symMatSq P₀ = ⟨S₀, hS₀.isHermitian⟩ :=
    Subtype.ext hS₀.posSemidef.covSqrt_mul_self
  let L : SymMat d ≃L[ℝ] SymMat d :=
    (LinearEquiv.ofInjectiveEndo (symMatSylvester P₀)
      (symMatSylvester_injective hP₀_pos)).toContinuousLinearEquiv
  have hf : ContDiffAt ℝ ∞ (@symMatSq d) P₀ := (contDiff_symMatSq d).contDiffAt
  have hf' : HasFDerivAt (@symMatSq d) (L : SymMat d →L[ℝ] SymMat d) P₀ := by
    have hL : (L : SymMat d →L[ℝ] SymMat d) = (symMatSylvester P₀).toContinuousLinearMap := by
      ext H
      rfl
    rw [hL]
    exact hasFDerivAt_symMatSq P₀
  have hinv_smooth : ContDiffAt ℝ ∞ (hf.localInverse hf' (by simp)) (symMatSq P₀) :=
    hf.to_localInverse hf' (by simp)
  rw [hsq_P₀] at hinv_smooth
  have hcont_inv : ContinuousAt (hf.localInverse hf' (by simp)) ⟨S₀, hS₀.isHermitian⟩ :=
    hinv_smooth.continuousAt
  have h_open_pos : IsOpen {X : SymMat d | X.1.PosDef} := isOpen_symMat_posDef d
  have h_mem_pos : (hf.localInverse hf' (by simp)) ⟨S₀, hS₀.isHermitian⟩ ∈
      {X : SymMat d | X.1.PosDef} := by
    have heq : (hf.localInverse hf' (by simp)) ⟨S₀, hS₀.isHermitian⟩ = P₀ := by
      rw [← hsq_P₀]
      exact (hf.hasStrictFDerivAt hf' (by simp)).localInverse_apply_image
    rw [mem_ofPred_eq, heq]
    exact hP₀_pos
  have h_ev_pos : ∀ᶠ Y in 𝓝 ⟨S₀, hS₀.isHermitian⟩,
      ((hf.localInverse hf' (by simp)) Y).1.PosDef :=
    hcont_inv (h_open_pos.mem_nhds h_mem_pos)
  have h_ev_rinv : ∀ᶠ Y in 𝓝 ⟨S₀, hS₀.isHermitian⟩,
      symMatSq ((hf.localInverse hf' (by simp)) Y) = Y := by
    rw [← hsq_P₀]
    exact (hf.hasStrictFDerivAt hf' (by simp)).eventually_right_inverse
  refine (((Submodule.subtypeL (R := ℝ) (symMatSubmodule d)).contDiff.contDiffAt).comp _
      hinv_smooth).congr_of_eventuallyEq ?_
  filter_upwards [h_ev_pos, h_ev_rinv] with Y hY_pos hY_sq
  have hY_sq_val : ((hf.localInverse hf' (by simp)) Y).1 *
      ((hf.localInverse hf' (by simp)) Y).1 = Y.1 := congrArg Subtype.val hY_sq
  have hY_psd : Y.1.PosSemidef := by
    rw [← hY_sq_val]
    set S := ((hf.localInverse hf' (by simp)) Y).1
    have hS_symm : S.IsSymm := ((hf.localInverse hf' (by simp)) Y).2
    have hS_eq : S * S = Sᴴ * S := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm.eq]
    rw [hS_eq]
    exact Matrix.posSemidef_conjTranspose_mul_self S
  exact ((hY_psd.eq_covSqrt_iff hY_pos.posSemidef).mpr hY_sq_val).symm

private def posDefPolarFactor {d : ℕ} (Gbar G : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let Sbar := Matrix.covSqrt Gbar
  let SbarInv := Matrix.posDefInvSqrt Gbar
  let B := Matrix.covSqrt (SbarInv * G * SbarInv)
  SbarInv * B * Sbar

private lemma leftMul_posDefPolarFactor_eq {d : ℕ} {Gbar G : Matrix (Fin d) (Fin d) ℝ}
    (hGbar : Gbar.PosDef) :
    Gbar * posDefPolarFactor Gbar G =
      Matrix.covSqrt Gbar *
        Matrix.covSqrt (Matrix.posDefInvSqrt Gbar * G * Matrix.posDefInvSqrt Gbar) *
        Matrix.covSqrt Gbar := by
  dsimp only [posDefPolarFactor]
  conv_lhs => arg 1; rw [← hGbar.posSemidef.covSqrt_mul_self]
  calc
    (Matrix.covSqrt Gbar * Matrix.covSqrt Gbar) *
        (Matrix.posDefInvSqrt Gbar *
          Matrix.covSqrt (Matrix.posDefInvSqrt Gbar * G * Matrix.posDefInvSqrt Gbar) *
          Matrix.covSqrt Gbar)
      = Matrix.covSqrt Gbar * (Matrix.covSqrt Gbar * Matrix.posDefInvSqrt Gbar) *
          Matrix.covSqrt (Matrix.posDefInvSqrt Gbar * G * Matrix.posDefInvSqrt Gbar) *
          Matrix.covSqrt Gbar := by simp only [Matrix.mul_assoc]
    _ = Matrix.covSqrt Gbar *
          Matrix.covSqrt (Matrix.posDefInvSqrt Gbar * G * Matrix.posDefInvSqrt Gbar) *
          Matrix.covSqrt Gbar := by rw [hGbar.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]

private lemma conjugate_posDef_of_symm {d : ℕ} {S A : Matrix (Fin d) (Fin d) ℝ}
    (hS_unit : IsUnit S) (hS_symm : Sᵀ = S) (hA : A.PosDef) :
    (S * A * S).PosDef := by
  have h1 : S * A * S = S * A * star S := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hS_symm]
  rw [h1]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hS_unit).mpr hA

private lemma leftMul_posDefPolarFactor_posDef {d : ℕ} {Gbar G : Matrix (Fin d) (Fin d) ℝ}
    (hGbar : Gbar.PosDef) (hG : G.PosDef) :
    (Gbar * posDefPolarFactor Gbar G).PosDef := by
  rw [leftMul_posDefPolarFactor_eq hGbar]
  have hmid := conjugate_posDef_of_symm hGbar.posDef_posDefInvSqrt.isUnit
    hGbar.isSymm_posDefInvSqrt.eq hG
  exact conjugate_posDef_of_symm hGbar.posDef_covSqrt.isUnit (Matrix.isSymm_covSqrt Gbar).eq
    hmid.posDef_covSqrt

private lemma posDefPolarFactor_selfAdjoint {d : ℕ} {Gbar G : Matrix (Fin d) (Fin d) ℝ}
    (hGbar : Gbar.PosDef) (hG : G.PosDef) :
    Gbar * posDefPolarFactor Gbar G = (posDefPolarFactor Gbar G)ᵀ * Gbar := by
  have hsymm : (Gbar * posDefPolarFactor Gbar G).IsSymm :=
    (leftMul_posDefPolarFactor_posDef hGbar hG).isHermitian
  have hGbar_t : Gbarᵀ = Gbar := by simpa using hGbar.isHermitian.eq
  calc
    Gbar * posDefPolarFactor Gbar G = (Gbar * posDefPolarFactor Gbar G)ᵀ := hsymm.eq.symm
    _ = (posDefPolarFactor Gbar G)ᵀ * Gbarᵀ := Matrix.transpose_mul _ _
    _ = (posDefPolarFactor Gbar G)ᵀ * Gbar := by rw [hGbar_t]

private lemma posDefPolarFactor_congruence {d : ℕ} {Gbar G : Matrix (Fin d) (Fin d) ℝ}
    (hGbar : Gbar.PosDef) (hG : G.PosDef) :
    (posDefPolarFactor Gbar G)ᵀ * Gbar * posDefPolarFactor Gbar G = G := by
  rw [← posDefPolarFactor_selfAdjoint hGbar hG]
  dsimp only [posDefPolarFactor]
  set Sbar := Matrix.covSqrt Gbar
  set SbarInv := Matrix.posDefInvSqrt Gbar
  have hmid := conjugate_posDef_of_symm hGbar.posDef_posDefInvSqrt.isUnit
    hGbar.isSymm_posDefInvSqrt.eq hG
  set B := Matrix.covSqrt (SbarInv * G * SbarInv)
  have hB_sq : B * B = SbarInv * G * SbarInv := hmid.posSemidef.covSqrt_mul_self
  have hGbar_sq : Sbar * Sbar = Gbar := hGbar.posSemidef.covSqrt_mul_self
  have hinv_l : SbarInv * Sbar = 1 := hGbar.posDefInvSqrt_mul_covSqrt
  have hinv_r : Sbar * SbarInv = 1 := hGbar.covSqrt_mul_posDefInvSqrt
  calc
    Gbar * (SbarInv * B * Sbar) * (SbarInv * B * Sbar)
      = (Sbar * Sbar) * (SbarInv * B * Sbar) * (SbarInv * B * Sbar) := by rw [← hGbar_sq]
    _ = Sbar * (Sbar * SbarInv) * B * (Sbar * SbarInv) * B * Sbar := by simp only [Matrix.mul_assoc]
    _ = Sbar * (B * B) * Sbar := by
          rw [hinv_r, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Sbar * (SbarInv * G * SbarInv) * Sbar := by rw [hB_sq]
    _ = (Sbar * SbarInv) * G * (SbarInv * Sbar) := by simp only [Matrix.mul_assoc]
    _ = G := by rw [hinv_r, hinv_l, Matrix.one_mul, Matrix.mul_one]

private lemma posDefPolarFactor_unique {d : ℕ} {Gbar G P : Matrix (Fin d) (Fin d) ℝ}
    (hGbar : Gbar.PosDef) (hG : G.PosDef)
    (hP_sa : Gbar * P = Pᵀ * Gbar) (hP_pd : (Gbar * P).PosDef)
    (hP_eq : Pᵀ * Gbar * P = G) :
    P = posDefPolarFactor Gbar G := by
  set Sbar := Matrix.covSqrt Gbar
  set SbarInv := Matrix.posDefInvSqrt Gbar
  have hGbar_sq : Sbar * Sbar = Gbar := hGbar.posSemidef.covSqrt_mul_self
  have hinv_l : SbarInv * Sbar = 1 := hGbar.posDefInvSqrt_mul_covSqrt
  let B : Matrix (Fin d) (Fin d) ℝ := Sbar * P * SbarInv
  have hB_eq : B = SbarInv * (Gbar * P) * SbarInv := by
    calc
      B = (SbarInv * Sbar) * Sbar * P * SbarInv := by rw [hinv_l, Matrix.one_mul]
      _ = SbarInv * ((Sbar * Sbar) * P) * SbarInv := by simp only [Matrix.mul_assoc]
      _ = SbarInv * (Gbar * P) * SbarInv := by rw [hGbar_sq]
  have hB_pos : B.PosDef := hB_eq ▸ conjugate_posDef_of_symm
    hGbar.posDef_posDefInvSqrt.isUnit hGbar.isSymm_posDefInvSqrt.eq hP_pd
  have hmid := conjugate_posDef_of_symm hGbar.posDef_posDefInvSqrt.isUnit
    hGbar.isSymm_posDefInvSqrt.eq hG
  have hB_sq : B * B = SbarInv * G * SbarInv := by
    calc
      B * B = (Sbar * P * SbarInv) * (Sbar * P * SbarInv) := rfl
      _ = Sbar * P * (SbarInv * Sbar) * P * SbarInv := by simp only [Matrix.mul_assoc]
      _ = Sbar * P * P * SbarInv := by rw [hinv_l, Matrix.mul_one]
      _ = (SbarInv * Sbar) * Sbar * P * P * SbarInv := by rw [hinv_l, Matrix.one_mul]
      _ = SbarInv * ((Sbar * Sbar) * P) * P * SbarInv := by simp only [Matrix.mul_assoc]
      _ = SbarInv * (Gbar * P) * P * SbarInv := by rw [hGbar_sq]
      _ = SbarInv * (Pᵀ * Gbar * P) * SbarInv := by rw [hP_sa]; simp only [Matrix.mul_assoc]
      _ = SbarInv * G * SbarInv := by rw [hP_eq]
  have hB_cov : B = Matrix.covSqrt (SbarInv * G * SbarInv) :=
    (hmid.posSemidef.eq_covSqrt_iff hB_pos.posSemidef).mpr hB_sq
  dsimp only [posDefPolarFactor]
  rw [← hB_cov]
  calc
    P = (SbarInv * Sbar) * P * (SbarInv * Sbar) := by rw [hinv_l, Matrix.one_mul, Matrix.mul_one]
    _ = SbarInv * (Sbar * P * SbarInv) * Sbar := by simp only [Matrix.mul_assoc]

private def matToCLM (d : ℕ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
      map_add' := fun A B ↦ by ext v i; simp [Matrix.mulVec, dotProduct]
      map_smul' := fun c A ↦ by ext v i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum] }

private def clmToMat (d : ℕ) : ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦ Matrix.of fun i j ↦ T (Pi.single j 1) i
      map_add' := fun S T ↦ by ext i j; simp
      map_smul' := fun c T ↦ by ext i j; simp }

private lemma matToCLM_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matToCLM d (A * B) = matToCLM d A * matToCLM d B := by
  ext v i; simp [matToCLM, ContinuousLinearMap.mul_def, Matrix.mulVec_mulVec]

private lemma matToCLM_one (d : ℕ) : matToCLM d 1 = 1 := by ext v i; simp [matToCLM]

private lemma contDiffAt_matrix_mul {d : ℕ} {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {A B : α → Matrix (Fin d) (Fin d) ℝ} {x₀ : α}
    (hA : ContDiffAt ℝ ∞ A x₀) (hB : ContDiffAt ℝ ∞ B x₀) :
    ContDiffAt ℝ ∞ (fun x ↦ A x * B x) x₀ := by
  change ContDiffAt ℝ ∞ (fun x ↦ fun i j ↦ ∑ k, A x i k * B x k j) x₀
  rw [contDiffAt_pi]; intro i; rw [contDiffAt_pi]; intro j
  exact ContDiffAt.sum fun k _ ↦
    ((contDiffAt_pi.mp (contDiffAt_pi.mp hA i) k)).mul
      ((contDiffAt_pi.mp (contDiffAt_pi.mp hB k) j))

private lemma contDiffAt_posDefPolarFactor {d : ℕ} {Gbar₀ G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hGbar₀ : Gbar₀.PosDef) (hG₀ : G₀.PosDef) :
    ContDiffAt ℝ ∞
      (fun p : SymMat d × SymMat d ↦ posDefPolarFactor p.1.1 p.2.1)
      (⟨Gbar₀, hGbar₀.isHermitian⟩, ⟨G₀, hG₀.isHermitian⟩) := by
  let pt : SymMat d × SymMat d := (⟨Gbar₀, hGbar₀.isHermitian⟩, ⟨G₀, hG₀.isHermitian⟩)
  have hSbar : ContDiffAt ℝ ∞ (fun p : SymMat d × SymMat d ↦ Matrix.covSqrt p.1.1) pt :=
    ContDiffAt.comp (g := fun X : SymMat d ↦ Matrix.covSqrt X.1)
      (f := fun p : SymMat d × SymMat d ↦ p.1) pt (contDiffAt_covSqrt_symMat hGbar₀) contDiffAt_fst
  have hSbar_clm : ContDiffAt ℝ ∞ (fun p : SymMat d × SymMat d ↦
      matToCLM d (Matrix.covSqrt p.1.1)) pt :=
    ((matToCLM d).contDiff.contDiffAt).comp pt hSbar
  have hunit_clm : IsUnit (matToCLM d (Matrix.covSqrt Gbar₀)) := by
    have hmul1 : matToCLM d (Matrix.covSqrt Gbar₀) *
        matToCLM d (Matrix.posDefInvSqrt Gbar₀) = 1 := by
      rw [← matToCLM_mul, hGbar₀.covSqrt_mul_posDefInvSqrt, matToCLM_one]
    have hmul2 : matToCLM d (Matrix.posDefInvSqrt Gbar₀) *
        matToCLM d (Matrix.covSqrt Gbar₀) = 1 := by
      rw [← matToCLM_mul, hGbar₀.posDefInvSqrt_mul_covSqrt, matToCLM_one]
    exact ⟨⟨matToCLM d (Matrix.covSqrt Gbar₀), matToCLM d (Matrix.posDefInvSqrt Gbar₀),
      hmul1, hmul2⟩, rfl⟩
  have hSbar_clm_inv : ContDiffAt ℝ ∞
      (fun p : SymMat d × SymMat d ↦ Ring.inverse (matToCLM d (Matrix.covSqrt p.1.1))) pt :=
    hSbar_clm.inverse hunit_clm
  have hSbarInv : ContDiffAt ℝ ∞
      (fun p : SymMat d × SymMat d ↦ Matrix.posDefInvSqrt p.1.1) pt := by
    refine (((clmToMat d).contDiff.contDiffAt).comp pt hSbar_clm_inv).congr_of_eventuallyEq ?_
    have h_ev_unit : ∀ᶠ p in 𝓝 pt, IsUnit (matToCLM d (Matrix.covSqrt p.1.1)) :=
      hSbar_clm.continuousAt (Units.isOpen.mem_nhds hunit_clm)
    filter_upwards [h_ev_unit] with p hp
    obtain ⟨u, hu⟩ := hp
    have hrinv_clm : matToCLM d (Matrix.covSqrt p.1.1) *
        Ring.inverse (matToCLM d (Matrix.covSqrt p.1.1)) = 1 := by
      rw [← hu, Ring.inverse_unit, Units.mul_inv]
    have hrinv_mat : Matrix.covSqrt p.1.1 *
        clmToMat d (Ring.inverse (matToCLM d (Matrix.covSqrt p.1.1))) = 1 := by
      ext i j
      have h := congrFun (congrFun (congrArg (clmToMat d) hrinv_clm) i) j
      simp only [clmToMat, matToCLM, ContinuousLinearMap.mul_def, Matrix.mulVec, dotProduct,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.of_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        Matrix.mulVecLin_apply, one_apply_eq_self, Pi.single_apply,
        Matrix.mul_apply, Matrix.one_apply, eq_comm (a := i)] at h ⊢
      exact h
    dsimp only [Function.comp_def]
    rw [Matrix.posDefInvSqrt_def]
    exact inv_eq_right_inv hrinv_mat
  have hG_val : ContDiffAt ℝ ∞ (fun p : SymMat d × SymMat d ↦ p.2.1) pt :=
    ((Submodule.subtypeL (R := ℝ) (symMatSubmodule d)).contDiff.contDiffAt).comp pt contDiffAt_snd
  have h_invSqrt_symm (S : Matrix (Fin d) (Fin d) ℝ) :
      (Matrix.posDefInvSqrt S)ᵀ = Matrix.posDefInvSqrt S := by
    rw [Matrix.posDefInvSqrt_def, Matrix.transpose_nonsing_inv, (Matrix.isSymm_covSqrt S).eq]
  let mid_fn : SymMat d × SymMat d → SymMat d := fun p ↦
    ⟨Matrix.posDefInvSqrt p.1.1 * p.2.1 * Matrix.posDefInvSqrt p.1.1, by
      change (Matrix.posDefInvSqrt p.1.1 * p.2.1 * Matrix.posDefInvSqrt p.1.1)ᵀ =
        Matrix.posDefInvSqrt p.1.1 * p.2.1 * Matrix.posDefInvSqrt p.1.1
      rw [Matrix.transpose_mul, Matrix.transpose_mul, h_invSqrt_symm p.1.1,
        p.2.2.eq, Matrix.mul_assoc]⟩
  have hmid_smooth : ContDiffAt ℝ ∞ mid_fn pt := by
    have hmid_eq : mid_fn = fun p : SymMat d × SymMat d ↦
        projSymMat d (Matrix.posDefInvSqrt p.1.1 * p.2.1 * Matrix.posDefInvSqrt p.1.1) := by
      funext p; exact (projSymMat_of_isSymm (mid_fn p).2).symm
    rw [hmid_eq]
    exact ((projSymMat d).contDiff.contDiffAt).comp pt
      (contDiffAt_matrix_mul (contDiffAt_matrix_mul hSbarInv hG_val) hSbarInv)
  have hmid₀ := conjugate_posDef_of_symm hGbar₀.posDef_posDefInvSqrt.isUnit
    hGbar₀.isSymm_posDefInvSqrt.eq hG₀
  have hB_smooth : ContDiffAt ℝ ∞
      (fun p : SymMat d × SymMat d ↦
        Matrix.covSqrt (Matrix.posDefInvSqrt p.1.1 * p.2.1 * Matrix.posDefInvSqrt p.1.1)) pt :=
    ContDiffAt.comp (g := fun X : SymMat d ↦ Matrix.covSqrt X.1) (f := mid_fn) pt
      (contDiffAt_covSqrt_symMat hmid₀) hmid_smooth
  exact contDiffAt_matrix_mul (contDiffAt_matrix_mul hSbarInv hB_smooth) hSbar

private lemma contDiffAt_posDefPolarFactor_vec {d : ℕ} {Gbar₀ G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hGbar₀ : Gbar₀.PosDef) (hG₀ : G₀.PosDef) :
    ContDiffAt ℝ ∞
      (fun p : (Fin d × Fin d → ℝ) × (Fin d × Fin d → ℝ) ↦
        fun ij : Fin d × Fin d ↦
          posDefPolarFactor (symmetrizeVecL d p.1).1 (symmetrizeVecL d p.2).1 ij.1 ij.2)
      ((fun ij : Fin d × Fin d ↦ Gbar₀ ij.1 ij.2), (fun ij : Fin d × Fin d ↦ G₀ ij.1 ij.2)) := by
  let pt0 : (Fin d × Fin d → ℝ) × (Fin d × Fin d → ℝ) :=
    ((fun ij : Fin d × Fin d ↦ Gbar₀ ij.1 ij.2), (fun ij : Fin d × Fin d ↦ G₀ ij.1 ij.2))
  let f1 : (Fin d × Fin d → ℝ) × (Fin d × Fin d → ℝ) → SymMat d × SymMat d :=
    fun p ↦ (symmetrizeVecL d p.1, symmetrizeVecL d p.2)
  have hf1 : ContDiffAt ℝ ∞ f1 pt0 :=
    ((symmetrizeVecL d).contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk
      ((symmetrizeVecL d).contDiff.contDiffAt.comp _ contDiffAt_snd)
  have h1 : ContDiffAt ℝ ∞
      (fun p : (Fin d × Fin d → ℝ) × (Fin d × Fin d → ℝ) ↦
        fun (i j : Fin d) ↦ posDefPolarFactor (symmetrizeVecL d p.1).1 (symmetrizeVecL d p.2).1 i j)
      pt0 := by
    have hpt : f1 pt0 = (⟨Gbar₀, hGbar₀.isHermitian⟩, ⟨G₀, hG₀.isHermitian⟩) :=
      Prod.ext
        (Subtype.ext (symmetrizeVecL_of_isSymm hGbar₀.isHermitian))
        (Subtype.ext (symmetrizeVecL_of_isSymm hG₀.isHermitian))
    have h₀ : ContDiffAt ℝ ∞
        (fun q : SymMat d × SymMat d ↦ posDefPolarFactor q.1.1 q.2.1) (f1 pt0) := by
      rw [hpt]; exact contDiffAt_posDefPolarFactor hGbar₀ hG₀
    exact h₀.comp pt0 hf1
  rw [contDiffAt_pi]; intro ij
  exact (contDiffAt_pi.mp (contDiffAt_pi.mp h1 ij.1) ij.2)

section ManifoldPolarSqrt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private noncomputable def localPolarEndo
    (gbar g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (α x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  let b := (trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hx
  let Gbar : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gbar.toRiemannianMetric⟩
    Riemannian.Tensor.chartGramMatrix (I := I) α x
  let G : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    Riemannian.Tensor.chartGramMatrix (I := I) α x
  ((LinearMap.toMatrix b b).symm (posDefPolarFactor Gbar G)).toContinuousLinearMap

private lemma localPolarEndo_spec
    (gbar g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (α x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    IsSelfAdjointEndo gbar x (localPolarEndo gbar g α x hx) ∧
      IsPosDefEndo gbar x (localPolarEndo gbar g α x hx) ∧
      ∀ u v : TangentSpace I x,
        g.inner x u v = gbar.inner x (localPolarEndo gbar g α x hx u)
          (localPolarEndo gbar g α x hx v) := by
  let b := (trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hx
  have hx_chart : x ∈ (chartAt H α).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  let Gbar : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gbar.toRiemannianMetric⟩
    Riemannian.Tensor.chartGramMatrix (I := I) α x
  let G : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    Riemannian.Tensor.chartGramMatrix (I := I) α x
  have hGbar_pos : Gbar.PosDef := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gbar.toRiemannianMetric⟩
    exact Riemannian.Tensor.posDef_chartGramMatrix (I := I) α hx
  have hG_pos : G.PosDef := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    exact Riemannian.Tensor.posDef_chartGramMatrix (I := I) α hx
  have hGbar_entry (i j) : Gbar i j = gbar.inner x (b i) (b j) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gbar.toRiemannianMetric⟩
    have h1 : Gbar i j = ⟪Riemannian.Tensor.chartLocalFrame (I := I) α i x,
        Riemannian.Tensor.chartLocalFrame (I := I) α j x⟫_ℝ :=
      Riemannian.Tensor.chartGramMatrix_apply (I := I) α x i j
    rw [h1]
    simp only [Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source, hx_chart]
    rfl
  have hG_entry (i j) : G i j = g.inner x (b i) (b j) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    have h1 : G i j = ⟪Riemannian.Tensor.chartLocalFrame (I := I) α i x,
        Riemannian.Tensor.chartLocalFrame (I := I) α j x⟫_ℝ :=
      Riemannian.Tensor.chartGramMatrix_apply (I := I) α x i j
    rw [h1]
    simp only [Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source, hx_chart]
    rfl
  let Pmat := posDefPolarFactor Gbar G
  have hP_basis (j) : localPolarEndo gbar g α x hx (b j) = ∑ i, Pmat i j • b i := by
    have hrepr (i) : b.repr (localPolarEndo gbar g α x hx (b j)) i = Pmat i j := by
      have h1 :
          LinearMap.toMatrix b b (localPolarEndo gbar g α x hx).toLinearMap i j = Pmat i j := by
        simp [localPolarEndo, Pmat, Gbar, G, b]
      simpa [LinearMap.toMatrix_apply] using h1
    conv_lhs => rw [← b.sum_repr (localPolarEndo gbar g α x hx (b j))]
    simp only [hrepr]
  have h_inner_gbar (u v : TangentSpace I x) :
      gbar.inner x u v = (b.repr u) ⬝ᵥ (Gbar *ᵥ b.repr v) := by
    have hu : u = ∑ i, b.repr u i • b i := (b.sum_repr u).symm
    have hv : v = ∑ j, b.repr v j • b j := (b.sum_repr v).symm
    calc
      gbar.inner x u v = gbar.inner x (∑ i, b.repr u i • b i) (∑ j, b.repr v j • b j) := by
            conv_lhs => rw [hu, hv]
      _ = ∑ i, b.repr u i * ∑ j, Gbar i j * b.repr v j := by
            simp only [map_sum, map_smul, FunLike.coe_sum,
              FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              hGbar_entry]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (b.repr u) ⬝ᵥ (Gbar *ᵥ b.repr v) := by
            simp [dotProduct, Matrix.mulVec]
  have h_inner_g (u v : TangentSpace I x) :
      g.inner x u v = (b.repr u) ⬝ᵥ (G *ᵥ b.repr v) := by
    have hu : u = ∑ i, b.repr u i • b i := (b.sum_repr u).symm
    have hv : v = ∑ j, b.repr v j • b j := (b.sum_repr v).symm
    calc
      g.inner x u v = g.inner x (∑ i, b.repr u i • b i) (∑ j, b.repr v j • b j) := by
            conv_lhs => rw [hu, hv]
      _ = ∑ i, b.repr u i * ∑ j, G i j * b.repr v j := by
            simp only [map_sum, map_smul, FunLike.coe_sum,
              FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              hG_entry]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (b.repr u) ⬝ᵥ (G *ᵥ b.repr v) := by
            simp [dotProduct, Matrix.mulVec]
  have h_repr_P (u : TangentSpace I x) :
      b.repr (localPolarEndo gbar g α x hx u) = Pmat *ᵥ b.repr u := by
    ext i
    have hu : u = ∑ j, b.repr u j • b j := (b.sum_repr u).symm
    calc
      b.repr (localPolarEndo gbar g α x hx u) i
        = b.repr (∑ j, b.repr u j • localPolarEndo gbar g α x hx (b j)) i := by
            conv_lhs => rw [hu]
            simp only [map_sum, map_smul]
      _ = ∑ j, b.repr u j * Pmat i j := by
            simp [hP_basis, map_sum, map_smul, Finsupp.single_apply]
      _ = (Pmat *ᵥ b.repr u) i := by
            simp [Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [IsSelfAdjointEndo]
    intro u v
    rw [h_inner_gbar, h_inner_gbar, h_repr_P, h_repr_P]
    calc
      (Pmat *ᵥ b.repr u) ⬝ᵥ (Gbar *ᵥ b.repr v)
        = (b.repr u ᵥ* Pmatᵀ) ⬝ᵥ (Gbar *ᵥ b.repr v) := by
            rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = (b.repr u) ⬝ᵥ (Pmatᵀ *ᵥ (Gbar *ᵥ b.repr v)) := by
            rw [← Matrix.dotProduct_mulVec]
      _ = (b.repr u) ⬝ᵥ ((Pmatᵀ * Gbar) *ᵥ b.repr v) := by rw [Matrix.mulVec_mulVec]
      _ = (b.repr u) ⬝ᵥ ((Gbar * Pmat) *ᵥ b.repr v) := by
            rw [← posDefPolarFactor_selfAdjoint hGbar_pos hG_pos]
      _ = (b.repr u) ⬝ᵥ (Gbar *ᵥ (Pmat *ᵥ b.repr v)) := by rw [Matrix.mulVec_mulVec]
  · simp only [IsPosDefEndo]
    intro u hu
    rw [h_inner_gbar, h_repr_P]
    have hvec : (⇑(b.repr u) : Fin (Module.finrank ℝ E) → ℝ) ≠ 0 :=
      fun h0 ↦ hu (b.repr.injective (DFunLike.coe_injective (by simpa using h0)))
    have hpd := (Matrix.posDef_iff_dotProduct_mulVec.mp
      (leftMul_posDefPolarFactor_posDef hGbar_pos hG_pos)).2 hvec
    have hdp : (Pmat *ᵥ b.repr u) ⬝ᵥ (Gbar *ᵥ b.repr u) =
        (⇑(b.repr u)) ⬝ᵥ ((Gbar * Pmat) *ᵥ b.repr u) := by
      calc
        (Pmat *ᵥ b.repr u) ⬝ᵥ (Gbar *ᵥ b.repr u)
          = (b.repr u ᵥ* Pmatᵀ) ⬝ᵥ (Gbar *ᵥ b.repr u) := by
              rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = (b.repr u) ⬝ᵥ (Pmatᵀ *ᵥ (Gbar *ᵥ b.repr u)) := by
              rw [← Matrix.dotProduct_mulVec]
        _ = (b.repr u) ⬝ᵥ ((Pmatᵀ * Gbar) *ᵥ b.repr u) := by rw [Matrix.mulVec_mulVec]
        _ = (b.repr u) ⬝ᵥ ((Gbar * Pmat) *ᵥ b.repr u) := by
              rw [← posDefPolarFactor_selfAdjoint hGbar_pos hG_pos]
    simpa only [star_trivial, hdp] using hpd
  · intro u v
    have hvec_tr : (b.repr u) ᵥ* Pmatᵀ = Pmat *ᵥ b.repr u := by
      ext i
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [h_inner_g, h_inner_gbar, h_repr_P, h_repr_P]
    calc
      (b.repr u) ⬝ᵥ (G *ᵥ b.repr v)
        = (b.repr u) ⬝ᵥ ((Pmatᵀ * Gbar * Pmat) *ᵥ b.repr v) := by
            rw [posDefPolarFactor_congruence hGbar_pos hG_pos]
      _ = (b.repr u) ⬝ᵥ ((Pmatᵀ * Gbar) *ᵥ (Pmat *ᵥ b.repr v)) := by
            rw [← Matrix.mulVec_mulVec]
      _ = (b.repr u) ⬝ᵥ (Pmatᵀ *ᵥ (Gbar *ᵥ (Pmat *ᵥ b.repr v))) := by
            rw [← Matrix.mulVec_mulVec]
      _ = (b.repr u ᵥ* Pmatᵀ) ⬝ᵥ (Gbar *ᵥ (Pmat *ᵥ b.repr v)) := by
            rw [← Matrix.dotProduct_mulVec]
      _ = (Pmat *ᵥ b.repr u) ⬝ᵥ (Gbar *ᵥ (Pmat *ᵥ b.repr v)) := by rw [hvec_tr]

private lemma localPolarEndo_unique
    (gbar g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (P Q : TangentSpace I x →L[ℝ] TangentSpace I x)
    (hP_sa : IsSelfAdjointEndo gbar x P) (hP_pd : IsPosDefEndo gbar x P)
    (hP_eq : ∀ u v, g.inner x u v = gbar.inner x (P u) (P v))
    (hQ_sa : IsSelfAdjointEndo gbar x Q) (hQ_pd : IsPosDefEndo gbar x Q)
    (hQ_eq : ∀ u v, g.inner x u v = gbar.inner x (Q u) (Q v)) :
    P = Q := by
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) x
  let b := (trivializationAt E (TangentSpace I) x).basisAt (Module.finBasis ℝ E) hx
  let Gbar : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gbar.toRiemannianMetric⟩
    Riemannian.Tensor.chartGramMatrix (I := I) x x
  let G : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    Riemannian.Tensor.chartGramMatrix (I := I) x x
  have hGbar_pos : Gbar.PosDef := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gbar.toRiemannianMetric⟩
    exact Riemannian.Tensor.posDef_chartGramMatrix (I := I) x hx
  have hG_pos : G.PosDef := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    exact Riemannian.Tensor.posDef_chartGramMatrix (I := I) x hx
  have hGbar_entry (i j) : Gbar i j = gbar.inner x (b i) (b j) := by
    simp only [Gbar, b, Riemannian.Tensor.chartGramMatrix_apply,
      Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source x (mem_chart_source H x)]
    rfl
  have hG_entry (i j) : G i j = g.inner x (b i) (b j) := by
    simp only [G, b, Riemannian.Tensor.chartGramMatrix_apply,
      Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source x (mem_chart_source H x)]
    rfl
  have _ := hG_pos
  have h_mat_eq (R : TangentSpace I x →L[ℝ] TangentSpace I x)
      (hR_sa : IsSelfAdjointEndo gbar x R) (hR_pd : IsPosDefEndo gbar x R)
      (hR_eq : ∀ u v, g.inner x u v = gbar.inner x (R u) (R v)) :
      LinearMap.toMatrix b b R.toLinearMap = posDefPolarFactor Gbar G := by
    set Rmat := LinearMap.toMatrix b b R.toLinearMap
    have hR_basis (j) : R (b j) = ∑ i, Rmat i j • b i := by
      have hrepr (i) : b.repr (R (b j)) i = Rmat i j := by
        simp [Rmat, LinearMap.toMatrix_apply]
      conv_lhs => rw [← b.sum_repr (R (b j))]
      simp only [hrepr]
    have h_inner_gbar (u v : TangentSpace I x) :
        gbar.inner x u v = (b.repr u) ⬝ᵥ (Gbar *ᵥ b.repr v) := by
      have hu : u = ∑ i, b.repr u i • b i := (b.sum_repr u).symm
      have hv : v = ∑ j, b.repr v j • b j := (b.sum_repr v).symm
      calc
        gbar.inner x u v = gbar.inner x (∑ i, b.repr u i • b i) (∑ j, b.repr v j • b j) := by
              conv_lhs => rw [hu, hv]
        _ = ∑ i, b.repr u i * ∑ j, Gbar i j * b.repr v j := by
              simp only [map_sum, map_smul, FunLike.coe_sum,
                FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                hGbar_entry]
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (b.repr u) ⬝ᵥ (Gbar *ᵥ b.repr v) := by simp [dotProduct, Matrix.mulVec]
    have h_repr_R (u : TangentSpace I x) : b.repr (R u) = Rmat *ᵥ b.repr u := by
      ext i
      have hu : u = ∑ j, b.repr u j • b j := (b.sum_repr u).symm
      calc
        b.repr (R u) i = b.repr (∑ j, b.repr u j • R (b j)) i := by
              conv_lhs => rw [hu]
              simp only [map_sum, map_smul]
        _ = ∑ j, b.repr u j * Rmat i j := by
              simp [hR_basis, map_sum, map_smul, Finsupp.single_apply]
        _ = (Rmat *ᵥ b.repr u) i := by simp [Matrix.mulVec, dotProduct, mul_comm]
    have hRmat_sa : Gbar * Rmat = Rmatᵀ * Gbar := by
      ext i j
      have h1 := hR_sa (b i) (b j)
      rw [h_inner_gbar, h_inner_gbar, h_repr_R, h_repr_R] at h1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Basis.repr_self, Finsupp.single_apply, ite_mul, mul_ite, one_mul, zero_mul,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1 ⊢
      exact h1.symm
    have hRmat_pd : (Gbar * Rmat).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, ?_⟩
      · have hGt : Gbarᵀ = Gbar := hGbar_pos.isHermitian.eq
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul, hGt, ← hRmat_sa]
      · intro w hw
        let u := b.repr.symm (Finsupp.equivFunOnFinite.symm w)
        have hw_eq : (b.repr u : Fin (Module.finrank ℝ E) → ℝ) = w := by
          ext k
          simp [u]
        have hu : u ≠ 0 := by
          intro h0
          apply hw
          rw [← hw_eq, h0, map_zero]
          rfl
        have hpos := hR_pd u hu
        rw [h_inner_gbar, h_repr_R, hw_eq] at hpos
        have hdp : (Rmat *ᵥ w) ⬝ᵥ (Gbar *ᵥ w) = w ⬝ᵥ ((Gbar * Rmat) *ᵥ w) := by
          calc
            (Rmat *ᵥ w) ⬝ᵥ (Gbar *ᵥ w)
              = (w ᵥ* Rmatᵀ) ⬝ᵥ (Gbar *ᵥ w) := by
                  rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
            _ = w ⬝ᵥ (Rmatᵀ *ᵥ (Gbar *ᵥ w)) := by rw [← Matrix.dotProduct_mulVec]
            _ = w ⬝ᵥ ((Rmatᵀ * Gbar) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
            _ = w ⬝ᵥ ((Gbar * Rmat) *ᵥ w) := by rw [hRmat_sa]
        simpa only [star_trivial, hdp] using hpos
    have hRmat_eq : Rmatᵀ * Gbar * Rmat = G := by
      ext i j
      have h1 : G i j = ∑ l, ∑ k, Rmat l i * Gbar l k * Rmat k j := by
        rw [hG_entry, hR_eq (b i) (b j), hR_basis i, hR_basis j]
        simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hGbar_entry, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    exact posDefPolarFactor_unique hGbar_pos hG_pos hRmat_sa hRmat_pd hRmat_eq
  have hPQ_mat : LinearMap.toMatrix b b P.toLinearMap = LinearMap.toMatrix b b Q.toLinearMap :=
    (h_mat_eq P hP_sa hP_pd hP_eq).trans (h_mat_eq Q hQ_sa hQ_pd hQ_eq).symm
  ext u
  have hlin : P.toLinearMap u = Q.toLinearMap u := by
    have h := (LinearMap.toMatrix b b).injective hPQ_mat
    exact DFunLike.congr_fun h u
  exact hlin

private noncomputable def polarSquareRootEndo
    (gbar g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  localPolarEndo gbar g x x (mem_baseSet_trivializationAt E (TangentSpace I) x)

private lemma contMDiff_polarSquareRootEndo
    (gbar g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (polarSquareRootEndo gbar g x)) := by
  intro x₀
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hopen : IsOpen e.baseSet := e.open_baseSet
  let bE := Module.finBasis ℝ E
  let Gbar_mat : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ := fun y ↦
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨gbar.toRiemannianMetric⟩
    Riemannian.Tensor.chartGramMatrix (I := I) x₀ y
  let G_mat : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ := fun y ↦
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
    Riemannian.Tensor.chartGramMatrix (I := I) x₀ y
  have hGbar_symm (y : M) : (Gbar_mat y).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Gbar_mat, Riemannian.Tensor.chartGramMatrix_apply]
    exact gbar.symm y _ _
  have hG_symm (y : M) : (G_mat y).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, G_mat, Riemannian.Tensor.chartGramMatrix_apply]
    exact g.symm y _ _
  let Gbar_vec : M → (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) → ℝ) :=
    fun y ij ↦ Gbar_mat y ij.1 ij.2
  let G_vec : M → (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) → ℝ) :=
    fun y ij ↦ G_mat y ij.1 ij.2
  let _ : IsManifold I (∞ + 1) M := by
    have htop : (∞ : ℕ∞ω) + 1 = ∞ := by simp
    rw [htop]
    infer_instance
  have hGbar_vec_smooth :
      ContMDiffAt I 𝓘(ℝ, Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) → ℝ) ∞
        Gbar_vec x₀ := by
    rw [contMDiffAt_pi_module_iff]
    intro ij
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨gbar.toRiemannianMetric⟩
    exact (Riemannian.Tensor.contMDiffOn_chartGramMatrix_entry (I := I) x₀ ij.1 ij.2).contMDiffAt
      (hopen.mem_nhds hx₀)
  have hG_vec_smooth :
      ContMDiffAt I 𝓘(ℝ, Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) → ℝ) ∞
        G_vec x₀ := by
    rw [contMDiffAt_pi_module_iff]
    intro ij
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
    exact (Riemannian.Tensor.contMDiffOn_chartGramMatrix_entry (I := I) x₀ ij.1 ij.2).contMDiffAt
      (hopen.mem_nhds hx₀)
  have hGbar₀_pos : (Gbar_mat x₀).PosDef := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨gbar.toRiemannianMetric⟩
    exact Riemannian.Tensor.posDef_chartGramMatrix (I := I) x₀ hx₀
  have hG₀_pos : (G_mat x₀).PosDef := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
    exact Riemannian.Tensor.posDef_chartGramMatrix (I := I) x₀ hx₀
  let Pmat_fn : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ := fun y ↦
    posDefPolarFactor (Gbar_mat y) (G_mat y)
  let Pmat_vec : M → (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) → ℝ) :=
    fun y ij ↦ Pmat_fn y ij.1 ij.2
  have hPmat_vec_smooth :
      ContMDiffAt I 𝓘(ℝ, Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) → ℝ) ∞
        Pmat_vec x₀ := by
    have hcomp := (contDiffAt_posDefPolarFactor_vec hGbar₀_pos hG₀_pos).contMDiffAt.comp x₀
      (hGbar_vec_smooth.prodMk_space hG_vec_smooth)
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    ext ij
    have h1 := symmetrizeVecL_of_isSymm (hGbar_symm y)
    have h2 := symmetrizeVecL_of_isSymm (hG_symm y)
    simp only [Function.comp_def, Pmat_vec, Pmat_fn]
    rw [h1, h2]
  let coordMap : (Fin (Module.finrank ℝ E) → ℝ) ≃ₗ[ℝ] E :=
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (Module.finrank ℝ E))).symm.trans bE.repr.symm
  let Ploc : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y := fun y ↦
    (e.symmL ℝ y).comp
      (coordMap.toContinuousLinearMap.comp
        ((Matrix.mulVecLin (Pmat_fn y)).toContinuousLinearMap.comp
          (coordMap.symm.toContinuousLinearMap.comp (e.continuousLinearMapAt ℝ y))))
  have hPloc_eq_on : ∀ y ∈ e.baseSet, polarSquareRootEndo gbar g y = Ploc y := by
    intro y hy
    have hspec_loc := localPolarEndo_spec gbar g x₀ y hy
    have hspec_glob := localPolarEndo_spec gbar g y y
      (mem_baseSet_trivializationAt E (TangentSpace I) y)
    have h_eq_local : polarSquareRootEndo gbar g y = localPolarEndo gbar g x₀ y hy :=
      localPolarEndo_unique gbar g y _ _ hspec_glob.1 hspec_glob.2.1 hspec_glob.2.2
        hspec_loc.1 hspec_loc.2.1 hspec_loc.2.2
    rw [h_eq_local]
    ext v
    apply (e.linearEquivAt ℝ y hy).injective
    have h_triv_eq (w : TangentSpace I y) :
        (e.linearEquivAt ℝ y hy) w = e.continuousLinearMapAt ℝ y w :=
      (Trivialization.linearEquivAt_apply e y hy w).trans
        (Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy w).symm
    rw [h_triv_eq, h_triv_eq]
    have h_ploc_apply : e.continuousLinearMapAt ℝ y (Ploc y v) =
        coordMap (Pmat_fn y *ᵥ coordMap.symm (e.continuousLinearMapAt ℝ y v)) := by
      dsimp only [Ploc]
      rw [ContinuousLinearMap.comp_apply, e.symmL_apply hy,
        Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hy]
      exact congrArg Prod.snd (e.apply_mk_symm hy _)
    rw [h_ploc_apply]
    let by_basis := e.basisAt bE hy
    have hv : v = ∑ j, by_basis.repr v j • by_basis j := (by_basis.sum_repr v).symm
    have h_coord_v : coordMap.symm (e.continuousLinearMapAt ℝ y v) = by_basis.repr v := by
      ext j
      rw [← h_triv_eq]
      change bE.repr ((e.linearEquivAt ℝ y hy) v) j =
        (bE.map (e.linearEquivAt ℝ y hy).symm).repr v j
      rw [Basis.map_repr]
      rfl
    rw [h_coord_v]
    have h_basis_triv (i) : e.continuousLinearMapAt ℝ y (by_basis i) = bE i := by
      rw [← h_triv_eq]
      change (e.linearEquivAt ℝ y hy) ((bE.map (e.linearEquivAt ℝ y hy).symm) i) = bE i
      rw [Basis.map_apply, LinearEquiv.apply_symm_apply]
    have h_lhs : localPolarEndo gbar g x₀ y hy v =
        ∑ i, ∑ j, (Pmat_fn y i j * by_basis.repr v j) • by_basis i := by
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul]
      have h_col (j) : localPolarEndo gbar g x₀ y hy (by_basis j) =
          ∑ k, Pmat_fn y k j • by_basis k := by
        have hrepr (k) : by_basis.repr (localPolarEndo gbar g x₀ y hy (by_basis j)) k =
            Pmat_fn y k j := by
          dsimp only [localPolarEndo, Pmat_fn, Gbar_mat, G_mat, by_basis, bE, e]
          simp [Finsupp.single_apply]
        conv_lhs => rw [← by_basis.sum_repr (localPolarEndo gbar g x₀ y hy (by_basis j))]
        simp only [hrepr]
      simp only [h_col, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [smul_smul, mul_comm]
    rw [h_lhs]
    simp only [map_sum, map_smul, h_basis_triv]
    apply coordMap.symm.injective
    rw [coordMap.symm_apply_apply]
    ext i
    simp [coordMap, Matrix.mulVec, dotProduct, map_sum, map_smul, Pi.single_apply]
  have hPloc_smooth : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (Ploc y)) x₀ := by
    rw [TauCeti.contMDiffAt_hom_bundle_iff]
    intro v₀
    let p₀ : TotalSpace E (TangentSpace I : M → Type _) := ⟨x₀, v₀⟩
    have hp₀_src : p₀ ∈ e.source := by
      rw [e.mem_source]
      exact hx₀
    have h_proj_smooth :
        ContMDiffAt (I.prod 𝓘(ℝ, E)) I ∞
          (Bundle.TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M) p₀ :=
      contMDiffAt_proj (TangentSpace I)
    have h_triv : ContMDiffAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun p : TotalSpace E (TangentSpace I : M → Type _) ↦
          e.continuousLinearMapAt ℝ p.proj p.2) p₀ := by
      have h1 := (Trivialization.contMDiffOn (HB := H) (IB := I) (n := ∞) e).contMDiffAt
        (e.open_source.mem_nhds hp₀_src)
      have h2 := contMDiffAt_snd.comp p₀ h1
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [h_proj_smooth.continuousAt (hopen.mem_nhds hx₀)] with p hp
      exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp p.2
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨h_proj_smooth, ?_⟩
    let coordProj (j : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).comp
        coordMap.symm.toContinuousLinearMap
    have h_mulVec : ContMDiffAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞
        (fun p : TotalSpace E (TangentSpace I : M → Type _) ↦
          Pmat_fn p.proj *ᵥ coordMap.symm (e.continuousLinearMapAt ℝ p.proj p.2)) p₀ := by
      rw [contMDiffAt_pi_module_iff]
      intro i
      have hsum : ContMDiffAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
          (fun p : TotalSpace E (TangentSpace I : M → Type _) ↦
            ∑ j, Pmat_fn p.proj i j * coordProj j (e.continuousLinearMapAt ℝ p.proj p.2)) p₀ := by
        refine ContMDiffAt.sum fun j _ ↦ ?_
        have h1 : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ Pmat_fn y i j) x₀ :=
          contMDiffAt_pi_module_iff.mp hPmat_vec_smooth (i, j)
        have h2 : ContMDiffAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
            (fun p : TotalSpace E (TangentSpace I : M → Type _) ↦
              coordProj j (e.continuousLinearMapAt ℝ p.proj p.2)) p₀ :=
          ((coordProj j).contDiff.contDiffAt.contMDiffAt).comp p₀ h_triv
        exact (h1.comp p₀ h_proj_smooth).mul h2
      refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
      simp [Matrix.mulVec, dotProduct, coordProj]
    have h_in : ContMDiffAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun p : TotalSpace E (TangentSpace I : M → Type _) ↦
          coordMap (Pmat_fn p.proj *ᵥ
            coordMap.symm (e.continuousLinearMapAt ℝ p.proj p.2))) p₀ :=
      (coordMap.toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt).comp p₀ h_mulVec
    refine h_in.congr_of_eventuallyEq ?_
    filter_upwards [h_proj_smooth.continuousAt (hopen.mem_nhds hx₀)] with p hp
    have h_eq : (e ⟨p.proj, Ploc p.proj p.2⟩).2 =
        e.continuousLinearMapAt ℝ p.proj (Ploc p.proj p.2) :=
      (Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp (Ploc p.proj p.2)).symm
    change (e ⟨p.proj, Ploc p.proj p.2⟩).2 = _
    rw [h_eq]
    dsimp only [Ploc]
    rw [ContinuousLinearMap.comp_apply, e.symmL_apply hp,
      Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp]
    exact congrArg Prod.snd (e.apply_mk_symm hp _)
  refine hPloc_smooth.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hx₀] with y hy
  exact congrArg (TotalSpace.mk' (E →L[ℝ] E) y) (hPloc_eq_on y hy)

/-- **Existence and uniqueness of the smooth `ḡ`-self-adjoint positive-definite square root**:
for any two smooth Riemannian metrics `ḡ` and `g` on a finite-dimensional smooth manifold `M`,
there exists a unique smooth field of endomorphisms
`P : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x`
that is fiberwise `ḡ`-self-adjoint and `ḡ`-positive-definite and satisfies
`g_x(u, v) = ḡ_x(P_x u, P_x v)` for all `x ∈ M` and `u, v ∈ T_x M`. -/
theorem existsUnique_selfAdjoint_posDef_congruent
    (gbar g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ∃! P : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (P x)) ∧
      (∀ x, IsSelfAdjointEndo gbar x (P x)) ∧
      (∀ x, IsPosDefEndo gbar x (P x)) ∧
      (∀ x u v, g.inner x u v = gbar.inner x (P x u) (P x v)) := by
  refine ⟨polarSquareRootEndo gbar g, ⟨contMDiff_polarSquareRootEndo gbar g, ?_, ?_, ?_⟩, ?_⟩
  · intro x; exact (localPolarEndo_spec gbar g x x _).1
  · intro x; exact (localPolarEndo_spec gbar g x x _).2.1
  · intro x u v; exact (localPolarEndo_spec gbar g x x _).2.2 u v
  · intro Q ⟨_, hQ_sa, hQ_pd, hQ_eq⟩
    funext x
    exact localPolarEndo_unique gbar g x (Q x) (polarSquareRootEndo gbar g x)
      (hQ_sa x) (hQ_pd x) (hQ_eq x)
      (localPolarEndo_spec gbar g x x _).1
      (localPolarEndo_spec gbar g x x _).2.1
      (localPolarEndo_spec gbar g x x _).2.2

/-- Local version on any open set `U : Opens M`: there exists a unique smooth `ḡ|_U`-self-adjoint
positive-definite endomorphism field `P` on `U` such that
`(g|_U)_x(u, v) = (ḡ|_U)_x(P_x u, P_x v)` for all `x ∈ U` and `u, v ∈ T_x U`. -/
theorem existsUnique_selfAdjoint_posDef_congruent_open
    (gbar g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (U : Opens M) :
    ∃! P : Π x : U, TangentSpace I x →L[ℝ] TangentSpace I x,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun x : U ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y : U ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (P x)) ∧
      (∀ x : U, IsSelfAdjointEndo (gbar.restrictOpenTangentSpace U) x (P x)) ∧
      (∀ x : U, IsPosDefEndo (gbar.restrictOpenTangentSpace U) x (P x)) ∧
      (∀ (x : U) (u v : TangentSpace I x),
        (g.restrictOpenTangentSpace U).inner x u v =
          (gbar.restrictOpenTangentSpace U).inner x (P x u) (P x v)) :=
  existsUnique_selfAdjoint_posDef_congruent
    (gbar.restrictOpenTangentSpace U) (g.restrictOpenTangentSpace U)

end ManifoldPolarSqrt

end PolarSquareRoot

end ContMDiffRiemannianMetric
end Bundle
