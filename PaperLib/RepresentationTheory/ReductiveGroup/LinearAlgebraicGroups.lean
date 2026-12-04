module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Galois
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.PseudoReductive
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.ScalarExtension
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Etale.Descent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Descent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Descent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.RationalPoint
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Connected
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Faithful
import TauCeti.Algebra.AlgebraicGroup.Smooth.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Smooth.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Unipotent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Unipotent.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.NormalSubgroup
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
import TauCeti.FieldTheory.Galois.Complex
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Linear Algebraic Groups, Component Actions, Jordan Equivariance, and Unipotent Radicals

Component-group Galois actions and cotangent Lie algebra differentials, automorphism equivariance
of multiplicative Jordan decompositions with imperfect-field failure, and perfect-field Galois
descent of the geometric unipotent radical alongside the imperfect pseudo-reductive dichotomy
under standard Lean axioms.

## Main declarations

- In `TauCeti.FiniteTypeCommHopfAlgCat`, `smul_one_geometricComponentGroup`,
  `geometricallyConnected_iff_subsingleton_geometricComponentGroup`, and
  `geometricallyConnected_iff_forall_geometricComponent_eq_one`, together with
  `Bialgebra.dualCotangentLieHom`: Galois invariance of `1 ∈ π₀(G_{k̄})`, geometric connectedness
  criteria, and cotangent-dual Lie differentials of bialgebra morphisms.
- `HopfAlgebra.Point.jordanDecomposition_aut`, `HopfAlgebra.Point.semisimplePart_aut`,
  `HopfAlgebra.Point.unipotentPart_aut`,
  `HopfAlgebra.Point.mem_range_algebraicClosure_iff_semisimplePart_and_unipotentPart`,
  `HopfAlgebra.ImperfectJordanWitness.exists_imperfect_jordan_parts_not_rational`: automorphism
  equivariance and perfect-field rationality of Jordan parts, and `[[0, t], [1, 0]] ∈ GL₂(𝔽₂(t))`.
- In `TauCeti.FiniteTypeCommHopfAlgCat`, `smoothUnipotentCommHopfAlgProperty_of_baseChange`,
  `baseChangeHopfIdeal_unipotentRadicalDefiningIdeal_linear_algebraic_groups`, and
  `pseudoReductiveCommHopfAlgProperty_iff_reductive_of_perfectField`, together with
  `HopfAlgebra.ImperfectUnipotentRadicalWitness` for `Res_{k'/k} 𝔾_m`:
  perfect-field descent of `R_u(G_{k̄})`, pseudo-reductive vs. reductive equivalence over perfect
  fields, and the `Res_{k'/k} 𝔾_m` witness over `𝔽₂(t)`.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct Matrix Polynomial

/-! ### 1. Geometric Component Group Action and Lie Algebra Functoriality -/

namespace TauCeti.FiniteTypeCommHopfAlgCat

section ComponentGroup

open TauCeti

universe u
variable {k : Type u} [Field k]

/-- The absolute Galois group fixes the identity component `1` in the geometric component group
`π₀(G_{k̄})` of a finite-type affine `k`-group scheme. -/
theorem smul_one_geometricComponentGroup
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) (σ : Field.absoluteGaloisGroup k) :
    σ • (1 : geometricComponentGroup H) = 1 :=
  MulDistribMulAction.smul_one σ

/-- **Geometric connectedness via `π₀(G_{k̄})`**: a finite-type affine `k`-group scheme represented
by `H` is geometrically connected if and only if its geometric component group is a subsingleton. -/
theorem geometricallyConnected_iff_subsingleton_geometricComponentGroup
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    geometricallyConnectedCommHopfAlgProperty k H.obj ↔
      Subsingleton (geometricComponentGroup H) := by
  rw [geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace_baseChange k
    (AlgebraicClosure k) H.obj]
  refine ⟨fun h ↦ by let _ := h; infer_instance, fun h ↦ ?_⟩
  let p₀ : PrimeSpectrum (AlgebraicClosure k ⊗[k] H) :=
    Bialgebra.augmentationPoint (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] H)
  refine @ConnectedSpace.mk _ _ ⟨?_⟩ ⟨p₀⟩
  convert isPreconnected_connectedComponent (x := p₀)
  ext x; simp only [Set.mem_univ, true_iff]
  rw [← ConnectedComponents.coe_eq_coe.mp (h.elim (ConnectedComponents.mk x)
    (ConnectedComponents.mk p₀))]
  exact mem_connectedComponent

/-- A finite-type affine `k`-group scheme is geometrically connected if and only if every geometric
connected component equals the identity component `1`. -/
theorem geometricallyConnected_iff_forall_geometricComponent_eq_one
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    geometricallyConnectedCommHopfAlgProperty k H.obj ↔
      ∀ c : geometricComponentGroup H, c = 1 :=
  (geometricallyConnected_iff_subsingleton_geometricComponentGroup H).trans
    ⟨fun h c ↦ h.elim c 1, fun h ↦ ⟨fun a b ↦ (h a).trans (h b).symm⟩⟩

end ComponentGroup

end TauCeti.FiniteTypeCommHopfAlgCat

namespace Bialgebra

section CotangentLie

open TauCeti

/-- **Cotangent-dual Lie differential**: a morphism `φ : A' →ₐc[R] A` of commutative `R`-bialgebras
induces a Lie algebra homomorphism `Lie(Spec A) →ₗ⁅R⁆ Lie(Spec A')` on dual augmentation cotangent
spaces, compatible with `Derivation.cotangentDualLieEquiv` and `derivationCompLieHom`. -/
noncomputable def dualCotangentLieHom {R A A' : Type*} [CommRing R]
    [CommRing A] [Bialgebra R A] [CommRing A'] [Bialgebra R A'] (φ : A' →ₐc[R] A) :
    Module.Dual R (Bialgebra.CotangentSpace R A) →ₗ⁅R⁆
      Module.Dual R (Bialgebra.CotangentSpace R A') :=
  (Derivation.cotangentDualLieEquiv (R := R) (H := A')).symm.toLieHom.comp
    ((derivationCompLieHom (R := R) (B := R) φ).comp
      (Derivation.cotangentDualLieEquiv (R := R) (H := A)).toLieHom)

@[simp, grind =]
theorem dualCotangentLieHom_apply {R A A' : Type*} [CommRing R]
    [CommRing A] [Bialgebra R A] [CommRing A'] [Bialgebra R A'] (φ : A' →ₐc[R] A)
    (f : Module.Dual R (Bialgebra.CotangentSpace R A)) :
    dualCotangentLieHom φ f = Derivation.dualCotangentMap φ f := by
  apply (Derivation.cotangentLinearEquiv (R := R) (A := A') (B := R)).injective
  simp [dualCotangentLieHom, Derivation.cotangentLinearEquiv_dualCotangentMap]

/-- `dualCotangentLieHom` intertwines `Derivation.cotangentDualLieEquiv` with
`derivationCompLieHom`. -/
theorem cotangentDualLieEquiv_dualCotangentLieHom {R A A' : Type*} [CommRing R]
    [CommRing A] [Bialgebra R A] [CommRing A'] [Bialgebra R A'] (φ : A' →ₐc[R] A)
    (f : Module.Dual R (Bialgebra.CotangentSpace R A)) :
    Derivation.cotangentDualLieEquiv (R := R) (H := A') (dualCotangentLieHom φ f) =
      derivationCompLieHom (R := R) (B := R) φ
        (Derivation.cotangentDualLieEquiv (R := R) (H := A) f) := by
  simp [dualCotangentLieHom]

end CotangentLie

end Bialgebra

/-! ### 2. Automorphism Equivariance of Jordan Decomposition and Imperfect Failure -/

namespace HopfAlgebra.Point

section AutomorphismEquivariance

open TauCeti TauCeti.HopfAlgebra.Point

universe u
variable {k H K : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H]
  [Field K] [Algebra k K] [PerfectField K]

/-- **Automorphism equivariance of multiplicative Jordan decomposition**: for a perfect extension
`K / k` and `σ : K ≃ₐ[k] K`, pushing a `K`-point `g ∈ G(K)` forward along `σ` preserves both its
semisimple and unipotent parts. -/
theorem jordanDecomposition_aut (σ : K ≃ₐ[k] K) (g : WithConv (H →ₐ[k] K)) :
    jordanDecomposition k H K (AlgHom.mapValue (H := H) σ.toAlgHom g) =
      (AlgHom.mapValue (H := H) σ.toAlgHom (semisimplePart k H K g),
        AlgHom.mapValue (H := H) σ.toAlgHom (unipotentPart k H K g)) :=
  jordanDecomposition_mapValue σ.toAlgHom g

/-- `semisimplePart` commutes with `k`-algebra automorphisms of a perfect value field `K`. -/
theorem semisimplePart_aut (σ : K ≃ₐ[k] K) (g : WithConv (H →ₐ[k] K)) :
    semisimplePart k H K (AlgHom.mapValue (H := H) σ.toAlgHom g) =
      AlgHom.mapValue (H := H) σ.toAlgHom (semisimplePart k H K g) :=
  semisimplePart_mapValue σ.toAlgHom g

/-- `unipotentPart` commutes with `k`-algebra automorphisms of a perfect value field `K`. -/
theorem unipotentPart_aut (σ : K ≃ₐ[k] K) (g : WithConv (H →ₐ[k] K)) :
    unipotentPart k H K (AlgHom.mapValue (H := H) σ.toAlgHom g) =
      AlgHom.mapValue (H := H) σ.toAlgHom (unipotentPart k H K g) :=
  unipotentPart_mapValue σ.toAlgHom g

private theorem exists_point_of_forall_aut_eq {L : Type u} [Field L] [Algebra k L] [IsGalois k L]
    (g : WithConv (H →ₐ[k] L)) :
    (∃ g₀ : WithConv (H →ₐ[k] k), AlgHom.mapValue (H := H) (Algebra.ofId k L) g₀ = g) ↔
      ∀ σ : L ≃ₐ[k] L, AlgHom.mapValue (H := H) σ.toAlgHom g = g := by
  refine ⟨fun ⟨g₀, hg₀⟩ σ ↦ by
      subst hg₀; apply ofConv_injective; ext x; simp [AlgHom.mapValue_apply],
    fun hfix ↦ ?_⟩
  have hmem (x : H) : g.ofConv x ∈ Set.range (algebraMap k L) :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ ↦ by
      simpa [AlgHom.mapValue_apply] using AlgHom.congr_fun (congrArg ofConv (hfix σ)) x
  choose f hf using hmem
  have hinj : Function.Injective (algebraMap k L) := (algebraMap k L).injective
  let g₀ : H →ₐ[k] k :=
    { toFun := f
      map_one' := hinj (by rw [hf, map_one, map_one])
      map_mul' := fun x y ↦ hinj (by rw [hf (x * y), map_mul, map_mul, hf x, hf y])
      map_zero' := hinj (by rw [hf, map_zero, map_zero])
      map_add' := fun x y ↦ hinj (by rw [hf (x + y), map_add, map_add, hf x, hf y])
      commutes' := fun c ↦ hinj (by rw [hf, AlgHom.commutes]; rfl) }
  exact ⟨toConv g₀, ofConv_injective <| AlgHom.ext fun x ↦ by
    simpa [AlgHom.mapValue_apply, g₀] using hf x⟩

/-- **Galois rationality of Jordan parts over a perfect base field**: when `k` is perfect, a
geometric point `g ∈ G(k̄)` descends to `G(k)` if and only if both `semisimplePart g` and
`unipotentPart g` descend to `G(k)`. -/
theorem mem_range_algebraicClosure_iff_semisimplePart_and_unipotentPart [PerfectField k]
    (g : WithConv (H →ₐ[k] AlgebraicClosure k)) :
    (∃ g₀ : WithConv (H →ₐ[k] k),
        AlgHom.mapValue (H := H) (Algebra.ofId k (AlgebraicClosure k)) g₀ = g) ↔
      (∃ s₀ : WithConv (H →ₐ[k] k),
          AlgHom.mapValue (H := H) (Algebra.ofId k (AlgebraicClosure k)) s₀ =
            semisimplePart k H (AlgebraicClosure k) g) ∧
        (∃ u₀ : WithConv (H →ₐ[k] k),
          AlgHom.mapValue (H := H) (Algebra.ofId k (AlgebraicClosure k)) u₀ =
            unipotentPart k H (AlgebraicClosure k) g) := by
  let _ : IsGalois k (AlgebraicClosure k) := inferInstance
  rw [exists_point_of_forall_aut_eq, exists_point_of_forall_aut_eq, exists_point_of_forall_aut_eq]
  refine ⟨fun hg ↦ ⟨fun σ ↦ by rw [← semisimplePart_aut, hg σ],
    fun σ ↦ by rw [← unipotentPart_aut, hg σ]⟩, fun ⟨hs, hu⟩ σ ↦ ?_⟩
  conv_lhs => rw [← semisimplePart_mul_unipotentPart k H (AlgebraicClosure k) g]
  rw [map_mul, hs σ, hu σ, semisimplePart_mul_unipotentPart]

end AutomorphismEquivariance

end HopfAlgebra.Point

namespace HopfAlgebra.ImperfectJordanWitness

open Polynomial

local instance instFactPrimeTwoImperfectJordan : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private instance instCharTwoRatFuncZMod2 : CharP (RatFunc (ZMod 2)) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective 2

/-- `t = RatFunc.X` in `𝔽₂(t)` is not a square because its rational-function `intDegree` is `1`. -/
theorem not_isSquare_X_ratFunc_zmod2 : ¬ IsSquare (RatFunc.X : RatFunc (ZMod 2)) := by
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := fun h ↦ RatFunc.X_ne_zero (by rw [hr, h, mul_zero])
  have hdeg := congrArg RatFunc.intDegree hr
  rw [RatFunc.intDegree_X, RatFunc.intDegree_mul hr0 hr0] at hdeg; omega

/-- The `2 × 2` matrix `[[0, t], [1, 0]]` over `𝔽₂(t)`. -/
@[expose] noncomputable def ratFuncSwapMatrix : Matrix (Fin 2) (Fin 2) (RatFunc (ZMod 2)) :=
  Matrix.of ![![0, RatFunc.X], ![1, 0]]

/-- Determinant of `ratFuncSwapMatrix` in characteristic `2` equals `t ≠ 0`, hence is a unit. -/
theorem det_ratFuncSwapMatrix : ratFuncSwapMatrix.det = RatFunc.X := by
  rw [Matrix.det_fin_two, ratFuncSwapMatrix]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, mul_one, zero_sub]
  exact CharTwo.neg_eq _

/-- `ratFuncSwapMatrix` packaged as an element of `GL (Fin 2) (RatFunc (ZMod 2))`. -/
@[expose] noncomputable def ratFuncSwapGL :
    Matrix.GeneralLinearGroup (Fin 2) (RatFunc (ZMod 2)) :=
  Matrix.GeneralLinearGroup.mk'' ratFuncSwapMatrix
    (by rw [det_ratFuncSwapMatrix]; exact (RatFunc.X_ne_zero (K := ZMod 2)).isUnit)

/-- **Imperfect failure of rational Jordan decomposition over `𝔽₂(t)`**: over
`K = AlgebraicClosure (RatFunc (ZMod 2))`, there exists `u ∈ Kˣ` with `u² = t` such that setting
`A_s = u • 1` (diagonal, hence semisimple) and `A_u = u⁻¹ • A_K` gives `A_s * A_u = A_K = A_u * A_s`
and `(A_u - 1)² = 0`, yet neither `A_s` nor `A_u` has entries in `𝔽₂(t)`. -/
theorem exists_imperfect_jordan_parts_not_rational :
    let k := RatFunc (ZMod 2)
    let K := AlgebraicClosure k
    let AK := ratFuncSwapMatrix.map (algebraMap k K)
    ∃ u : Kˣ, (u : K) ^ 2 = algebraMap k K RatFunc.X ∧
      (u : K) • (1 : Matrix (Fin 2) (Fin 2) K) = Matrix.diagonal (fun _ ↦ (u : K)) ∧
      ((u : K) • (1 : Matrix (Fin 2) (Fin 2) K)) * (((u⁻¹ : Kˣ) : K) • AK) = AK ∧
      (((u⁻¹ : Kˣ) : K) • AK) * ((u : K) • (1 : Matrix (Fin 2) (Fin 2) K)) = AK ∧
      ((((u⁻¹ : Kˣ) : K) • AK - 1) ^ 2 = 0) ∧
      (¬ ∃ M : Matrix (Fin 2) (Fin 2) k, M.map (algebraMap k K) =
          (u : K) • (1 : Matrix (Fin 2) (Fin 2) K)) ∧
      (¬ ∃ M : Matrix (Fin 2) (Fin 2) k, M.map (algebraMap k K) = ((u⁻¹ : Kˣ) : K) • AK) := by
  let k := RatFunc (ZMod 2); let K := AlgebraicClosure k
  let AK : Matrix (Fin 2) (Fin 2) K := ratFuncSwapMatrix.map (algebraMap k K)
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_root (X ^ 2 - C (algebraMap k K RatFunc.X) : K[X])
    (by rw [degree_X_pow_sub_C two_pos]; decide)
  have hu₀_sq : u₀ ^ 2 = algebraMap k K RatFunc.X := by
    rwa [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hu₀
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ RatFunc.X_ne_zero <| (algebraMap k K).injective <| by
    rw [← hu₀_sq, h, zero_pow two_ne_zero, map_zero]
  let u : Kˣ := Units.mk0 u₀ hu₀_ne
  have hu_sq : (u : K) ^ 2 = algebraMap k K RatFunc.X := hu₀_sq
  have hu_not_mem : (u : K) ∉ Set.range (algebraMap k K) := fun ⟨r, hr⟩ ↦
    not_isSquare_X_ratFunc_zmod2 ⟨r, (algebraMap k K).injective (by rw [map_mul, hr, ← sq, hu_sq])⟩
  let Au : Matrix (Fin 2) (Fin 2) K := ((u⁻¹ : Kˣ) : K) • AK
  have hcharK : CharP K 2 := charP_of_injective_algebraMap (algebraMap k K).injective 2
  have htwoK : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hAK_sq : AK ^ 2 = algebraMap k K RatFunc.X • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [AK, ratFuncSwapMatrix]
  refine ⟨u, hu_sq, by ext i j; by_cases hij : i = j <;> simp [hij],
    by simp [smul_smul], by simp [smul_smul], ?_, ?_, ?_⟩
  · change (Au - 1) ^ 2 = 0
    have hAu_sq : Au ^ 2 = 1 := by
      rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq AK, hAK_sq, smul_smul, ← hu_sq,
        sq, mul_assoc, ← mul_assoc ((u⁻¹ : Kˣ) : K) (u : K), Units.inv_mul, one_mul,
        Units.inv_mul, one_smul]
    have h2Au : Au + Au = 0 := by
      ext i j; simp only [Matrix.add_apply, Matrix.zero_apply, ← two_mul, htwoK, zero_mul]
    rw [sq, sub_mul, mul_sub, mul_one, one_mul, ← sq, hAu_sq, sub_sub, ← add_sub_assoc, h2Au,
      zero_sub, sub_neg_eq_add]
    ext i j; simp only [Matrix.add_apply, Matrix.zero_apply, ← two_mul, htwoK, zero_mul]
  · rintro ⟨M, hM⟩; exact hu_not_mem ⟨M 0 0, by simpa using congrFun (congrFun hM 0) 0⟩
  · rintro ⟨M, hM⟩
    have hinv : algebraMap k K (M 1 0) = ((u⁻¹ : Kˣ) : K) := by
      simpa [ratFuncSwapMatrix] using congrFun (congrFun hM 1) 0
    exact hu_not_mem ⟨(M 1 0)⁻¹, by rw [map_inv₀, hinv]; simp⟩

end HopfAlgebra.ImperfectJordanWitness

/-! ### 3. Perfect-Field Descent of the Unipotent Radical and the Imperfect Dichotomy -/

namespace TauCeti.FiniteTypeCommHopfAlgCat

section UnipotentRadicalPerfectDescent

open TauCeti

universe u

private theorem toAlgAut_inv_apply {k L H : Type u} [Field k] [Field L] [Algebra k L]
    [CommRing H] [_root_.HopfAlgebra k H] (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
    ScalarAut.toAlgAut (A := H) σ⁻¹ (ScalarAut.toAlgAut (A := H) σ x) = x :=
  AlgEquiv.symm_apply_apply (ScalarAut.toAlgAut (A := H) σ) x

private theorem toAlgAut_apply_inv {k L H : Type u} [Field k] [Field L] [Algebra k L]
    [CommRing H] [_root_.HopfAlgebra k H] (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
    ScalarAut.toAlgAut (A := H) σ (ScalarAut.toAlgAut (A := H) σ⁻¹ x) = x :=
  AlgEquiv.apply_symm_apply (ScalarAut.toAlgAut (A := H) σ) x

private noncomputable def tensorSquareSemilinearEquiv (k L H : Type u) [Field k] [Field L]
    [Algebra k L] [CommRing H] [_root_.HopfAlgebra k H] (σ : L ≃ₐ[k] L) :
    (L ⊗[k] H) ⊗[L] (L ⊗[k] H) ≃+* (L ⊗[k] H) ⊗[L] (L ⊗[k] H) :=
  ((TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv k L H H).symm.toRingEquiv.trans
    (ScalarAut.toAlgAut (A := H ⊗[k] H) σ).toRingEquiv).trans
    (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv k L H H).toRingEquiv

private theorem tensorSquareSemilinearEquiv_tmul {k L H : Type u} [Field k] [Field L]
    [Algebra k L] [CommRing H] [_root_.HopfAlgebra k H] (σ : L ≃ₐ[k] L) (u v : L ⊗[k] H) :
    tensorSquareSemilinearEquiv k L H σ (u ⊗ₜ[L] v) =
      ScalarAut.toAlgAut (A := H) σ u ⊗ₜ[L] ScalarAut.toAlgAut (A := H) σ v := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, TensorProduct.add_tmul, hx, hy]
  | tmul a₁ h₁ =>
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, TensorProduct.tmul_add, hx, hy]
    | tmul a₂ h₂ =>
      apply (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv k L H H).symm.injective
      change (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv k L H H).symm
          ((TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv k L H H)
            (ScalarAut.toAlgAut (A := H ⊗[k] H) σ
              ((TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv k L H H).symm
                ((a₁ ⊗ₜ[k] h₁) ⊗ₜ[L] (a₂ ⊗ₜ[k] h₂))))) =
        (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv k L H H).symm
          ((ScalarAut.toAlgAut (A := H) σ (a₁ ⊗ₜ[k] h₁)) ⊗ₜ[L]
            (ScalarAut.toAlgAut (A := H) σ (a₂ ⊗ₜ[k] h₂)))
      rw [AlgEquiv.symm_apply_apply,
        TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_symm_tmul,
        ScalarAut.toAlgAut_tmul, ScalarAut.toAlgAut_tmul, ScalarAut.toAlgAut_tmul,
        TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_symm_tmul, map_mul]

private theorem tensorSquareSemilinearEquiv_comul {k L H : Type u} [Field k] [Field L]
    [Algebra k L] [CommRing H] [_root_.HopfAlgebra k H] (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
    Coalgebra.comul (R := L) (ScalarAut.toAlgAut (A := H) σ x) =
      tensorSquareSemilinearEquiv k L H σ (Coalgebra.comul (R := L) x) := by
  have hsmul : ScalarAut.toAlgAut (A := H) σ x = σ • x := rfl
  rw [hsmul, ScalarAut.comul_smul]
  induction Coalgebra.comul (R := L) x using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | tmul u v =>
    rw [TensorProduct.map_tmul, tensorSquareSemilinearEquiv_tmul, ScalarAut.semilinearMap_apply,
      ScalarAut.semilinearMap_apply]; rfl

private theorem antipode_toAlgAut {k L H : Type u} [Field k] [Field L] [Algebra k L]
    [CommRing H] [_root_.HopfAlgebra k H] (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
    HopfAlgebraStruct.antipode L (ScalarAut.toAlgAut (A := H) σ x) =
      ScalarAut.toAlgAut (A := H) σ (HopfAlgebraStruct.antipode L x) := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  | tmul a h =>
    rw [ScalarAut.toAlgAut_tmul, TensorProduct.antipode_def]
    simp [ScalarAut.toAlgAut_tmul, TensorProduct.AlgebraTensorModule.map_tmul]

private noncomputable def semilinearHopfIdeal {k L : Type u} [Field k] [Field L] [Algebra k L]
    {H : Type u} [CommRing H] [_root_.HopfAlgebra k H] (σ : L ≃ₐ[k] L)
    (I : HopfIdeal L (L ⊗[k] H)) : HopfIdeal L (L ⊗[k] H) :=
  HopfIdeal.ofIdeal (Ideal.comap (ScalarAut.toAlgAut (A := H) σ⁻¹).toAlgHom.toRingHom I.toIdeal)
    (fun {x} hx ↦ by
      have hcx := I.comul_mem (HopfIdeal.mem_toIdeal.mp hx)
      have hkey : Coalgebra.comul (R := L) x =
          (tensorSquareSemilinearEquiv k L H σ).toRingHom
            (Coalgebra.comul (R := L) (ScalarAut.toAlgAut (A := H) σ⁻¹ x)) := by
        rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ← tensorSquareSemilinearEquiv_comul,
          toAlgAut_apply_inv]
      rw [hkey]
      have hmap : Ideal.map (tensorSquareSemilinearEquiv k L H σ).toRingHom
          (Ideal.leftTensorIdeal L (L ⊗[k] H) I.toIdeal ⊔
            Ideal.rightTensorIdeal L (L ⊗[k] H) I.toIdeal) ≤
          Ideal.leftTensorIdeal L (L ⊗[k] H)
              (Ideal.comap (ScalarAut.toAlgAut (A := H) σ⁻¹).toAlgHom.toRingHom I.toIdeal) ⊔
            Ideal.rightTensorIdeal L (L ⊗[k] H)
              (Ideal.comap (ScalarAut.toAlgAut (A := H) σ⁻¹).toAlgHom.toRingHom I.toIdeal) := by
        rw [Ideal.map_sup]; refine sup_le ?_ ?_
        · rw [Ideal.leftTensorIdeal_def, Ideal.map_map, Ideal.map_le_iff_le_comap]
          intro y hy; rw [Ideal.mem_comap, RingHom.comp_apply]
          change tensorSquareSemilinearEquiv k L H σ (y ⊗ₜ[L] 1) ∈ _
          rw [tensorSquareSemilinearEquiv_tmul, map_one]
          refine Ideal.mem_sup_left (Ideal.includeLeft_mem_leftTensorIdeal L (L ⊗[k] H) ?_)
          change ScalarAut.toAlgAut (A := H) σ⁻¹ (ScalarAut.toAlgAut (A := H) σ y) ∈ I.toIdeal
          rwa [toAlgAut_inv_apply]
        · rw [Ideal.rightTensorIdeal_def, Ideal.map_map, Ideal.map_le_iff_le_comap]
          intro y hy; rw [Ideal.mem_comap, RingHom.comp_apply]
          change tensorSquareSemilinearEquiv k L H σ (1 ⊗ₜ[L] y) ∈ _
          rw [tensorSquareSemilinearEquiv_tmul, map_one]
          refine Ideal.mem_sup_right (Ideal.includeRight_mem_rightTensorIdeal L (L ⊗[k] H) ?_)
          change ScalarAut.toAlgAut (A := H) σ⁻¹ (ScalarAut.toAlgAut (A := H) σ y) ∈ I.toIdeal
          rwa [toAlgAut_inv_apply]
      exact hmap (Ideal.mem_map_of_mem _ hcx))
    (fun {x} hx ↦ by
      have hc : Coalgebra.counit (R := L) (σ⁻¹ • x) = 0 :=
        I.counit_eq_zero (HopfIdeal.mem_toIdeal.mp hx)
      rw [ScalarAut.counit_smul] at hc
      exact σ⁻¹.injective (hc.trans (map_zero _).symm))
    (fun {x} hx ↦ by
      change ScalarAut.toAlgAut (A := H) σ⁻¹ (HopfAlgebraStruct.antipode L x) ∈ I.toIdeal
      rw [← antipode_toAlgAut]
      exact HopfIdeal.mem_toIdeal.mpr (I.antipode_mem (HopfIdeal.mem_toIdeal.mp hx)))

private theorem mem_semilinearHopfIdeal_iff {k L : Type u} [Field k] [Field L] [Algebra k L]
    {H : Type u} [CommRing H] [_root_.HopfAlgebra k H] (σ : L ≃ₐ[k] L)
    (I : HopfIdeal L (L ⊗[k] H)) (x : L ⊗[k] H) :
    x ∈ semilinearHopfIdeal σ I ↔ ScalarAut.toAlgAut (A := H) σ⁻¹ x ∈ I := Iff.rfl

private noncomputable def quotientSemilinearRingEquiv {k L : Type u} [Field k] [Field L]
    [Algebra k L] {H : Type u} [CommRing H] [_root_.HopfAlgebra k H] (σ : L ≃ₐ[k] L)
    (I : HopfIdeal L (L ⊗[k] H)) :
    ((L ⊗[k] H) ⧸ I.toIdeal) ≃+* ((L ⊗[k] H) ⧸ (semilinearHopfIdeal σ I).toIdeal) :=
  Ideal.quotientEquiv I.toIdeal (semilinearHopfIdeal σ I).toIdeal
    (ScalarAut.toAlgAut (A := H) σ).toRingEquiv
    (by
      ext x
      rw [Ideal.mem_map_iff_of_surjective
        ((ScalarAut.toAlgAut (A := H) σ).toRingEquiv : L ⊗[k] H →+* L ⊗[k] H)
        (ScalarAut.toAlgAut (A := H) σ).toRingEquiv.surjective]
      refine ⟨fun hx ↦ ⟨ScalarAut.toAlgAut (A := H) σ⁻¹ x, hx, toAlgAut_apply_inv σ x⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩
      change ScalarAut.toAlgAut (A := H) σ⁻¹ (ScalarAut.toAlgAut (A := H) σ y) ∈ I.toIdeal
      rwa [toAlgAut_inv_apply])

private theorem isNormal_semilinearHopfIdeal {k L : Type u} [Field k] [Field L] [Algebra k L]
    (H : _root_.CommHopfAlgCat.{u} k) (σ : L ≃ₐ[k] L)
    {I : HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H)} (hI : I.IsNormal) :
    (semilinearHopfIdeal σ I).IsNormal := by
  refine (CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal
    (CommHopfAlgCat.baseChange (K := L) H) (semilinearHopfIdeal σ I)).mpr fun A ↦ ?_
  let Aσ : CommAlgCat.{u} L := CommAlgCat.restrictScalarsObj σ.toRingHom A
  let ιA : (CommAlgCat.restrictScalarsObj (algebraMap k L) A : Type u) →ₐ[k]
      (CommAlgCat.restrictScalarsObj (algebraMap k L) Aσ : Type u) :=
    { toRingHom := RingHom.id A
      commutes' := fun c ↦ by
        change algebraMap L A (algebraMap k L c) = algebraMap L A (σ (algebraMap k L c))
        rw [σ.commutes] }
  let e₁ := CommHopfAlgCat.baseChangePointsMulEquiv (K := L) A H
  let e₂ := CommHopfAlgCat.baseChangePointsMulEquiv (K := L) Aσ H
  let Φ := e₂.symm.toMonoidHom.comp ((AlgHom.mapValue (H := H) ιA).comp e₁.toMonoidHom)
  have hΦ_apply
      (g : TauCeti.HopfAlgebra.points (R := L) (H := CommHopfAlgCat.baseChange (K := L) H) A)
      (y : L ⊗[k] H) : (Φ g).ofConv y = g.ofConv (ScalarAut.toAlgAut (A := H) σ y) := by
    induction y using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | tmul a h =>
      have ha : σ a ⊗ₜ[k] h = algebraMap L (L ⊗[k] H) (σ a) * (1 ⊗ₜ[k] h) := by
        simp [Algebra.TensorProduct.algebraMap_apply]
      rw [ScalarAut.toAlgAut_tmul, ha, map_mul, g.ofConv.commutes]
      change (e₂.symm (AlgHom.mapValue (H := H) ιA (e₁ g))).ofConv (a ⊗ₜ[k] h) = _
      rw [CommHopfAlgCat.baseChangePointsMulEquiv_symm_apply_tmul, Algebra.smul_def,
        AlgHom.mapValue_apply]
      change algebraMap L A (σ a) * ((e₁ g).ofConv h) = _
      rw [CommHopfAlgCat.baseChangePointsMulEquiv_apply_apply]
  have hsub : CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.baseChange (K := L) H)
      (semilinearHopfIdeal σ I) A =
      (CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.baseChange (K := L) H) I Aσ).comap
        Φ := by
    ext g; rw [Subgroup.mem_comap, CommHopfAlgCat.mem_quotientPointsSubgroup_iff,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    refine ⟨fun hg y hy ↦ ?_, fun hg x hx ↦ ?_⟩
    · rw [hΦ_apply]; refine hg _ ((mem_semilinearHopfIdeal_iff σ I _).mpr ?_)
      rwa [toAlgAut_inv_apply]
    · have h := hg (ScalarAut.toAlgAut (A := H) σ⁻¹ x) hx
      rwa [hΦ_apply, toAlgAut_apply_inv] at h
  rw [hsub]; exact (CommHopfAlgCat.quotientPointsSubgroup_normal _ I hI Aσ).comap Φ

private noncomputable def twistGeomPoint {k L : Type u} [Field k] [Field L] [Algebra k L]
    {H : Type u} [CommRing H] [_root_.HopfAlgebra k H] (σ : L ≃ₐ[k] L) :
    WithConv (L ⊗[k] H →ₐ[L] L) →* WithConv (L ⊗[k] H →ₐ[L] L) :=
  (AlgHom.baseChangePointsMulEquiv (k := k) (K := L) (A := H) (R := L)).toMonoidHom.comp
    ((AlgHom.mapValue (H := H) σ.toAlgHom).comp
      (AlgHom.baseChangePointsMulEquiv (k := k) (K := L) (A := H) (R := L)).symm.toMonoidHom)

private theorem twistGeomPoint_ofConv_apply {k L : Type u} [Field k] [Field L] [Algebra k L]
    {H : Type u} [CommRing H] [_root_.HopfAlgebra k H] (σ : L ≃ₐ[k] L)
    (g : WithConv (L ⊗[k] H →ₐ[L] L)) (x : L ⊗[k] H) :
    (twistGeomPoint σ g).ofConv x = σ (g.ofConv (ScalarAut.toAlgAut (A := H) σ⁻¹ x)) := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | tmul a h =>
    have ha : σ⁻¹ a ⊗ₜ[k] h = algebraMap L (L ⊗[k] H) (σ⁻¹ a) * (1 ⊗ₜ[k] h) := by
      simp [Algebra.TensorProduct.algebraMap_apply]
    have hσ : σ ((σ⁻¹ : L ≃ₐ[k] L) a) = a := by
      change (σ * σ⁻¹) a = a; rw [mul_inv_cancel, AlgEquiv.one_apply]
    rw [ScalarAut.toAlgAut_tmul, ha, map_mul, g.ofConv.commutes]
    change (twistGeomPoint σ g).ofConv (a ⊗ₜ[k] h) = σ (σ⁻¹ a * g.ofConv (1 ⊗ₜ[k] h))
    rw [map_mul, hσ]; simp [twistGeomPoint, AlgHom.mapValue_apply]

private theorem isNilpotent_sub_one_iff_toMatrix {R V ι : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Fintype ι] [DecidableEq ι] (v : Module.Basis ι R V) (T : Module.End R V) :
    _root_.IsNilpotent (T - 1) ↔ _root_.IsNilpotent (LinearMap.toMatrix v v T - 1) := by
  change _root_.IsNilpotent (T - 1) ↔ _root_.IsNilpotent (LinearMap.toMatrixAlgEquiv v T - 1)
  rw [← map_one (LinearMap.toMatrixAlgEquiv v), ← map_sub]
  exact (IsNilpotent.map_iff (LinearMap.toMatrixAlgEquiv v).injective).symm

private theorem isNilpotent_endOfPoint_baseChangePointsMulEquiv_iff {k L : Type u} [Field k]
    [Field L] [Algebra k L] {H M : Type u} [CommRing H] [_root_.HopfAlgebra k H]
    [AddCommGroup M] [Module k M] [Comodule k H M] {ι : Type*} [Finite ι]
    (b : Module.Basis ι k M) (f : WithConv (H →ₐ[k] L)) :
    (let _ := Comodule.baseChange (R := k) (H := H) (M := M) L
     _root_.IsNilpotent (Comodule.endOfPoint (L ⊗[k] M)
       (AlgHom.baseChangePointsMulEquiv (k := k) (K := L) (A := H) (R := L) f).ofConv - 1)) ↔
      _root_.IsNilpotent (Comodule.endOfPoint M f.ofConv - 1) := by
  cases nonempty_fintype ι
  classical
  dsimp only
  let _ := Comodule.baseChange (R := k) (H := H) (M := M) L
  let bL := b.baseChange L
  have hL := isNilpotent_sub_one_iff_toMatrix (bL.baseChange L) (Comodule.endOfPoint (L ⊗[k] M)
    (AlgHom.baseChangePointsMulEquiv (k := k) (K := L) (A := H) (R := L) f).ofConv)
  rw [hL, isNilpotent_sub_one_iff_toMatrix (b.baseChange L) (Comodule.endOfPoint M f.ofConv),
    Comodule.toMatrix_endOfPoint bL, Comodule.toMatrix_endOfPoint b,
    Comodule.coefficientMatrix_baseChange, Matrix.map_map]
  have hmat : (Comodule.coefficientMatrix (C := H) b).map
      (((AlgHom.baseChangePointsMulEquiv (k := k) (K := L) (A := H) (R := L) f).ofConv :
        L ⊗[k] H → L) ∘ TensorProduct.mk k L H 1) =
      (Comodule.coefficientMatrix (C := H) b).map f.ofConv := by ext i j; simp
  rw [hmat]

private theorem isUnipotentPoint_baseChangePointsMulEquiv_iff
    {k L : Type u} [Field k] [Field L] [Algebra k L] [PerfectField L]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) (f : WithConv (H →ₐ[k] L)) :
    TauCeti.HopfAlgebra.IsUnipotentPoint
        (AlgHom.baseChangePointsMulEquiv (k := k) (K := L) (A := H) (R := L) f) ↔
      TauCeti.HopfAlgebra.IsUnipotentPoint f := by
  classical
  constructor
  · intro hf
    rw [TauCeti.HopfAlgebra.isUnipotentPoint_iff_forall_isNilpotent_endOfPoint_sub_one] at hf ⊢
    intro M; let b := Module.Free.chooseBasis k M
    let _ := Comodule.baseChange (R := k) (H := H) (M := M) L
    exact (isNilpotent_endOfPoint_baseChangePointsMulEquiv_iff b f).mp
      (hf (FGComoduleCat.of (R := L) (C := L ⊗[k] H) (L ⊗[k] M)))
  · intro hf
    obtain ⟨M, d, b, hb⟩ := Comodule.exists_isClosedImmersion_coordinateGroupSchemeHom
      (k := k) (H := H)
    let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
    let _ : Module.Free k M := Module.Free.of_basis b
    let _ : Module.Finite k M := Module.Finite.of_basis b
    have hM : Comodule.IsFaithful (k := k) (H := H) (V := M) :=
      (Comodule.isFaithful_iff_isClosedImmersion_coordinateGroupSchemeHom b).2 hb
    let _ := Comodule.baseChange (R := k) (H := H) (M := M) L
    let ML : FGComoduleCat.{u, u, u} L (L ⊗[k] H) :=
      FGComoduleCat.of (R := L) (C := L ⊗[k] H) (L ⊗[k] M)
    rw [TauCeti.HopfAlgebra.isUnipotentPoint_iff_isUnipotent_pointsAction_of_isFaithful ML
        (Comodule.IsFaithful.baseChange (K := L) hM),
      LinearMap.GeneralLinearGroup.isUnipotent_ofLinearEquiv_iff,
      Comodule.pointsAction_toLinearMap]
    exact (isNilpotent_endOfPoint_baseChangePointsMulEquiv_iff b f).mpr
      ((TauCeti.HopfAlgebra.isUnipotentPoint_iff_forall_isNilpotent_endOfPoint_sub_one f).mp hf
        (FGComoduleCat.of (R := k) (C := H) M))

private theorem isUnipotentRadicalCandidate_semilinearHopfIdeal
    {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    {I : HopfIdeal (AlgebraicClosure k) (baseChange (K := AlgebraicClosure k) H)}
    (hI : HopfIdeal.IsUnipotentRadicalCandidate (baseChange (K := AlgebraicClosure k) H) I) :
    HopfIdeal.IsUnipotentRadicalCandidate (baseChange (K := AlgebraicClosure k) H)
      (semilinearHopfIdeal σ I) := by
  let L := AlgebraicClosure k; let HL := baseChange (K := L) H
  obtain ⟨hsmoothI, _⟩ :=
    (smoothUnipotentCommHopfAlgProperty_iff L (quotient HL I)).mp hI.smoothUnipotent
  let _ : _root_.Algebra.Smooth L (quotient HL I) := hsmoothI
  let _ : IsReduced ((L ⊗[k] H) ⧸ I.toIdeal) := isReduced_of_smooth L (quotient HL I)
  let _ : IsReduced ((L ⊗[k] H) ⧸ (semilinearHopfIdeal σ I).toIdeal) :=
    isReduced_of_injective (quotientSemilinearRingEquiv σ I).symm.toRingHom
      (quotientSemilinearRingEquiv σ I).symm.injective
  have hsmoothσ : _root_.Algebra.Smooth L (quotient HL (semilinearHopfIdeal σ I)) :=
    (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_of_isAlgClosed_of_isReduced L
        (quotient HL (semilinearHopfIdeal σ I)).obj)
  let _ : ConnectedSpace (PrimeSpectrum ((L ⊗[k] H) ⧸ I.toIdeal)) :=
    geometricallyConnectedCommHopfAlgProperty.connectedSpace hI.geometricallyConnected
  let _ : ConnectedSpace (PrimeSpectrum ((L ⊗[k] H) ⧸ (semilinearHopfIdeal σ I).toIdeal)) :=
    (PrimeSpectrum.homeomorphOfRingEquiv
      (quotientSemilinearRingEquiv σ I).symm).connectedSpace_iff.mpr inferInstance
  have hconnσ : geometricallyConnectedCommHopfAlgProperty L
      (quotient HL (semilinearHopfIdeal σ I)).obj :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace L _).mpr inferInstance
  have hunipσ : smoothUnipotentCommHopfAlgProperty L (quotient HL (semilinearHopfIdeal σ I)) := by
    rw [smoothUnipotentCommHopfAlgProperty.iff_smooth_and_forall_isUnipotentPoint L]
    refine ⟨hsmoothσ, fun q ↦ ?_⟩
    let q_amb : WithConv (L ⊗[k] H →ₐ[L] L) :=
      CommHopfAlgCat.quotientPointsHom HL.obj (semilinearHopfIdeal σ I) (CommAlgCat.of L L) q
    have hq_tw_mem : twistGeomPoint σ⁻¹ q_amb ∈
        CommHopfAlgCat.quotientPointsSubgroup HL.obj I (CommAlgCat.of L L) := by
      have hq := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff HL.obj
        (semilinearHopfIdeal σ I) (CommAlgCat.of L L) q_amb).mp
        (CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup HL.obj
          (semilinearHopfIdeal σ I) (CommAlgCat.of L L) q)
      rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]; intro y hy
      rw [twistGeomPoint_ofConv_apply, inv_inv]
      have hyσ : ScalarAut.toAlgAut (A := H) σ y ∈ semilinearHopfIdeal σ I := by
        rw [mem_semilinearHopfIdeal_iff, toAlgAut_inv_apply]; exact hy
      rw [hq _ hyσ, map_zero]
    let q_I := CommHopfAlgCat.liftQuotientPoint HL.obj I (CommAlgCat.of L L)
      (twistGeomPoint σ⁻¹ q_amb)
      ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff HL.obj I (CommAlgCat.of L L) _).mp
        hq_tw_mem)
    have hq_tw_unip : TauCeti.HopfAlgebra.IsUnipotentPoint (twistGeomPoint σ⁻¹ q_amb) := by
      rw [← CommHopfAlgCat.quotientPointsHom_liftQuotientPoint HL.obj I (CommAlgCat.of L L)
        (twistGeomPoint σ⁻¹ q_amb) _, CommHopfAlgCat.quotientPointsHom_apply,
        ← BialgHom.mapDomain_apply]
      exact (smoothUnipotentCommHopfAlgProperty.isUnipotentPoint hI.smoothUnipotent q_I).mapDomain
        (CommHopfAlgCat.mkQuotient HL.obj I).hom
    have hq_symm : twistGeomPoint σ (twistGeomPoint σ⁻¹ q_amb) = q_amb := by
      apply ofConv_injective; apply AlgHom.ext; intro x
      rw [twistGeomPoint_ofConv_apply, twistGeomPoint_ofConv_apply, inv_inv]
      change (σ * σ⁻¹) (q_amb.ofConv ((ScalarAut.toAlgAut (A := H) σ *
        ScalarAut.toAlgAut (A := H) σ⁻¹) x)) = q_amb.ofConv x
      rw [← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply, AlgEquiv.one_apply]
    let e := AlgHom.baseChangePointsMulEquiv (k := k) (K := L) (A := H) (R := L)
    have hq_amb_unip : TauCeti.HopfAlgebra.IsUnipotentPoint q_amb := by
      rw [← hq_symm]; change TauCeti.HopfAlgebra.IsUnipotentPoint
        (e (AlgHom.mapValue (H := H) σ.toAlgHom (e.symm (twistGeomPoint σ⁻¹ q_amb))))
      rw [isUnipotentPoint_baseChangePointsMulEquiv_iff H]
      exact ((isUnipotentPoint_baseChangePointsMulEquiv_iff H _).mp
        (by rwa [e.apply_symm_apply])).mapValue σ.toAlgHom
    have hq_dom : TauCeti.HopfAlgebra.IsUnipotentPoint
        (BialgHom.mapDomain
          (CommHopfAlgCat.mkQuotient HL.obj (semilinearHopfIdeal σ I)).hom q) := by
      rw [BialgHom.mapDomain_apply,
        ← CommHopfAlgCat.quotientPointsHom_apply HL.obj (semilinearHopfIdeal σ I)
          (CommAlgCat.of L L) q]
      exact hq_amb_unip
    rw [BialgHom.mapDomain_apply] at hq_dom
    exact (TauCeti.HopfAlgebra.isUnipotentPoint_mapDomain_iff_of_surjective
      (CommHopfAlgCat.mkQuotient HL.obj (semilinearHopfIdeal σ I)).hom
      (CommHopfAlgCat.mkQuotient_surjective HL.obj (semilinearHopfIdeal σ I)) q).mp hq_dom
  exact HopfIdeal.IsUnipotentRadicalCandidate.mk (isNormal_semilinearHopfIdeal H.obj σ hI.isNormal)
    hconnσ hunipσ

/-- Smooth geometric unipotence descends along any extension of fields `K / k`. -/
theorem smoothUnipotentCommHopfAlgProperty_of_baseChange {k K : Type u} [Field k] [Field K]
    [Algebra k K] (Q : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hQ : smoothUnipotentCommHopfAlgProperty K (baseChange (K := K) Q)) :
    smoothUnipotentCommHopfAlgProperty k Q := by
  classical
  have hQ' := (smoothUnipotentCommHopfAlgProperty_iff K _).mp hQ
  let _ : _root_.Algebra.Smooth K (K ⊗[k] Q) := hQ'.1
  let _ : _root_.Algebra.Smooth k Q :=
    _root_.Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat K
  let _ : IsReduced (K ⊗[k] Q) := isReduced_of_smooth K (K ⊗[k] Q)
  have hgeomK : geometricallyUnipotentPointsCommHopfAlgProperty K
      (CommHopfAlgCat.baseChange (K := K) Q.obj) :=
    (geometricallyUnipotentPointsCommHopfAlgProperty_iff K _).mpr hQ'.2
  refine (smoothUnipotentCommHopfAlgProperty_iff k Q).mpr ⟨inferInstance, fun g ↦ ?_⟩
  rw [TauCeti.HopfAlgebra.isUnipotentPoint_def]; intro M
  let b := Module.Free.chooseBasis k M
  let _ := Comodule.baseChange (R := k) (H := Q) (M := M) K
  let bK := b.baseChange K
  let _ : Module.Free K (K ⊗[k] M) := Module.Free.of_basis bK
  let _ : Module.Finite K (K ⊗[k] M) := Module.Finite.of_basis bK
  have hCK := geometricallyUnipotentPointsCommHopfAlgProperty.coefficientMatrix_charpoly_eq
    hgeomK (FGComoduleCat.of (R := K) (C := K ⊗[k] Q) (K ⊗[k] M)) bK
  rw [Comodule.coefficientMatrix_baseChange, Module.finrank_baseChange] at hCK
  let ι : Q →ₐ[k] K ⊗[k] Q := Algebra.TensorProduct.includeRight
  have hmap : (Comodule.coefficientMatrix (C := Q) b).map (TensorProduct.mk k K Q 1) =
      (Comodule.coefficientMatrix (C := Q) b).map ι.toRingHom := by ext i j; simp [ι]
  rw [hmap, Matrix.charpoly_map] at hCK
  have hC : (Comodule.coefficientMatrix (C := Q) b).charpoly =
      ((Polynomial.X - (1 : Polynomial k)) ^ Module.finrank k M).map (algebraMap k Q) := by
    apply Polynomial.map_injective ι.toRingHom
      (Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective)
    rw [hCK, Polynomial.map_map]
    simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
  exact Comodule.isUnipotent_pointsAction_of_coefficientMatrix_charpoly_eq g b hC

/-- **Perfect-field Galois descent of the unipotent radical**: over a perfect field `k`, the
base change of the `k`-unipotent radical defining ideal of any finite-type affine `k`-group scheme
`H` equals the geometric unipotent radical defining ideal over `AlgebraicClosure k`. -/
theorem baseChangeHopfIdeal_unipotentRadicalDefiningIdeal_linear_algebraic_groups
    {k : Type u} [Field k] [PerfectField k] (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k)
        (unipotentRadicalDefiningIdeal H) =
      unipotentRadicalDefiningIdeal (baseChange (K := AlgebraicClosure k) H) := by
  let L := AlgebraicClosure k; let _ : IsGalois k L := inferInstance
  let HL := baseChange (K := L) H; let I_geo := unipotentRadicalDefiningIdeal HL
  obtain ⟨I₀, hI₀, -⟩ :=
    (CommHopfAlgCat.existsUnique_baseChangeHopfIdeal_eq_iff (k := k) (L := L) (H := H.obj)
      I_geo).mpr fun σ x hx ↦ by
    have hmem := unipotentRadicalDefiningIdeal_le HL _
      (isUnipotentRadicalCandidate_semilinearHopfIdeal H σ⁻¹
        (isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal HL)) hx
    rwa [mem_semilinearHopfIdeal_iff, inv_inv] at hmem
  have hcand₀ : HopfIdeal.IsUnipotentRadicalCandidate H I₀ := by
    let qIso : _root_.CommHopfAlgCat.quotient HL.obj I_geo ≅
        CommHopfAlgCat.baseChange (K := L) (_root_.CommHopfAlgCat.quotient H.obj I₀) :=
      eqToIso (congrArg (_root_.CommHopfAlgCat.quotient HL.obj) hI₀.symm) ≪≫
        CommHopfAlgCat.quotientBaseChangeIso (K := L) I₀
    exact HopfIdeal.IsUnipotentRadicalCandidate.mk
      (CommHopfAlgCat.isNormal_of_baseChangeHopfIdeal (K := L)
        (hI₀.symm ▸ isNormal_unipotentRadicalDefiningIdeal HL))
      (geometricallyConnectedCommHopfAlgProperty.of_baseChange k L _
        ((geometricallyConnectedCommHopfAlgProperty L).prop_of_iso qIso
          (geometricallyConnected_unipotentRadical HL)))
      (smoothUnipotentCommHopfAlgProperty_of_baseChange _
        ((smoothUnipotentCommHopfAlgProperty L).prop_of_iso
          (ObjectProperty.isoMk (finiteTypeCommHopfAlgProperty L) qIso)
          (smoothUnipotent_unipotentRadical HL)))
  refine le_antisymm ?_ (unipotentRadicalDefiningIdeal_baseChange_le H)
  change CommHopfAlgCat.baseChangeHopfIdeal (K := L) (unipotentRadicalDefiningIdeal H) ≤ I_geo
  rw [← hI₀]
  exact CommHopfAlgCat.baseChangeHopfIdeal_mono (unipotentRadicalDefiningIdeal_le H I₀ hcand₀)

/-- **Equivalence of pseudo-reductivity and reductivity over perfect fields**: over
`[PerfectField k]`, a finite-type affine `k`-group scheme is pseudo-reductive if and only if it is
reductive. -/
theorem pseudoReductiveCommHopfAlgProperty_iff_reductive_of_perfectField
    {k : Type u} [Field k] [PerfectField k] (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    pseudoReductiveCommHopfAlgProperty k H ↔ reductiveCommHopfAlgProperty k H := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pseudoReductive⟩
  rw [pseudoReductiveCommHopfAlgProperty_iff] at h
  rcases h with ⟨hsmooth, hconn, hrad⟩
  rw [reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_baseChange_eq_augmentation]
  exact ⟨hsmooth, hconn, by
    rw [← baseChangeHopfIdeal_unipotentRadicalDefiningIdeal_linear_algebraic_groups H, hrad,
      CommHopfAlgCat.baseChangeHopfIdeal_augmentation]⟩

end UnipotentRadicalPerfectDescent

end TauCeti.FiniteTypeCommHopfAlgCat

namespace HopfAlgebra.ImperfectUnipotentRadicalWitness

open Polynomial TauCeti
open scoped LaurentPolynomial

local instance instFactPrimeTwoImperfectUnipotent : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private instance instCharTwoRatFunc : CharP (RatFunc (ZMod 2)) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective 2

/-- The polynomial `X² - t` over `𝔽₂(t)`. -/
@[expose] noncomputable def insepQuadPoly : (RatFunc (ZMod 2))[X] :=
  X ^ 2 - C (RatFunc.X : RatFunc (ZMod 2))

private theorem monic_insepQuadPoly : insepQuadPoly.Monic :=
  monic_X_pow_sub_C _ two_ne_zero

private theorem natDegree_insepQuadPoly : insepQuadPoly.natDegree = 2 := by
  rw [insepQuadPoly, natDegree_X_pow_sub_C]

/-- `X² - t` is irreducible over `𝔽₂(t)` because it has degree `2` and no root in `𝔽₂(t)`. -/
theorem irreducible_insepQuadPoly : Irreducible insepQuadPoly := by
  have hdeg := natDegree_insepQuadPoly; have hne0 := monic_insepQuadPoly.ne_zero
  refine ⟨fun hu ↦ by
    rw [Polynomial.eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu)] at hdeg
    simp at hdeg, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hne0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hne0 (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = 2 := by rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
  rcases (by omega : a.natDegree = 0 ∨ b.natDegree = 0 ∨ a.natDegree = 1) with ha | hb | ha1
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
    exact isUnit_C.mpr (IsUnit.mk0 _ fun h0 ↦ ha0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h0, map_zero]))
  · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
    exact isUnit_C.mpr (IsUnit.mk0 _ fun h0 ↦ hb0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h0, map_zero]))
  · exfalso
    have hc1 : a.coeff 1 ≠ 0 := by rw [← ha1]; exact leadingCoeff_ne_zero.mpr ha0
    let r : RatFunc (ZMod 2) := -(a.coeff 0 / a.coeff 1)
    have haroot : a.eval r = 0 := by
      rw [Polynomial.eq_X_add_C_of_natDegree_le_one ha1.le]; simp [r, mul_div_cancel₀ _ hc1]
    have hproot : insepQuadPoly.eval r = 0 := by rw [hab, eval_mul, haroot, zero_mul]
    rw [insepQuadPoly, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero, sq] at hproot
    exact HopfAlgebra.ImperfectJordanWitness.not_isSquare_X_ratFunc_zmod2 ⟨r, hproot.symm⟩

private instance instFactIrreducibleInsepQuadPoly : Fact (Irreducible insepQuadPoly) :=
  ⟨irreducible_insepQuadPoly⟩

/-- The purely inseparable quadratic field extension `k' = 𝔽₂(t)[u]/(u² - t)` of `k = 𝔽₂(t)`. -/
abbrev InsepQuadExt : Type := AdjoinRoot insepQuadPoly

/-- `InsepQuadExt` is finite-dimensional over `𝔽₂(t)`. -/
instance instFiniteDimensionalInsepQuadExt :
    FiniteDimensional (RatFunc (ZMod 2)) InsepQuadExt :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis monic_insepQuadPoly.ne_zero).basis

/-- `[k' : k] = 2` for `k' = 𝔽₂(t)[u]/(u² - t)` over `k = 𝔽₂(t)`. -/
theorem finrank_insepQuadExt : Module.finrank (RatFunc (ZMod 2)) InsepQuadExt = 2 := by
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis monic_insepQuadPoly.ne_zero),
    AdjoinRoot.powerBasis_dim, natDegree_insepQuadPoly]

/-- `k' = 𝔽₂(t)[u]/(u² - t)` is purely inseparable over `k = 𝔽₂(t)`. -/
instance instIsPurelyInseparableInsepQuadExt :
    IsPurelyInseparable (RatFunc (ZMod 2)) InsepQuadExt := by
  have : CharP InsepQuadExt 2 :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod 2)) InsepQuadExt).injective 2
  have : ExpChar (RatFunc (ZMod 2)) 2 := .prime Nat.prime_two
  rw [isPurelyInseparable_iff_pow_mem (RatFunc (ZMod 2)) 2]; intro x
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  refine ⟨1, ?_⟩; rw [pow_one]
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [map_add, map_add, ha, hb, add_pow_char]⟩
  | monomial n c =>
    refine ⟨c ^ 2 * (RatFunc.X : RatFunc (ZMod 2)) ^ n, ?_⟩
    have hroot_sq : (AdjoinRoot.root insepQuadPoly) ^ 2 =
        algebraMap (RatFunc (ZMod 2)) InsepQuadExt RatFunc.X := by
      have h0 := AdjoinRoot.eval₂_root insepQuadPoly
      rwa [insepQuadPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h0
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_pow, map_mul, map_pow,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, hroot_sq]; rfl

/-- Coordinate Hopf algebra of the Weil restriction `Res_{k'/k} 𝔾_m` over `k = 𝔽₂(t)` along the
quadratic purely inseparable extension `k' = 𝔽₂(t)[u]/(u² - t)`. -/
noncomputable abbrev insepWeilRestrictionGm : FiniteTypeCommHopfAlgCat.{0, 0} (RatFunc (ZMod 2)) :=
  FiniteTypeCommHopfAlgCat.of (RatFunc (ZMod 2))
    (Algebra.WeilRestriction (RatFunc (ZMod 2)) InsepQuadExt InsepQuadExt[T;T⁻¹])

/-- **Imperfect dichotomy witness (`Res_{k'/k} 𝔾_m` over `𝔽₂(t)`)**: the Weil restriction
`insepWeilRestrictionGm` is smooth, geometrically connected, cocommutative (hence commutative as a
group scheme), and pseudo-reductive over `𝔽₂(t)`, yet it is not reductive over `𝔽₂(t)`. -/
theorem smooth_connected_cocomm_pseudoReductive_and_not_reductive_insepWeilRestrictionGm :
    _root_.Algebra.Smooth (RatFunc (ZMod 2)) insepWeilRestrictionGm ∧
      geometricallyConnectedCommHopfAlgProperty (RatFunc (ZMod 2)) insepWeilRestrictionGm.obj ∧
      _root_.Coalgebra.IsCocomm (RatFunc (ZMod 2)) insepWeilRestrictionGm.obj ∧
      pseudoReductiveCommHopfAlgProperty (RatFunc (ZMod 2)) insepWeilRestrictionGm ∧
      ¬ reductiveCommHopfAlgProperty (RatFunc (ZMod 2)) insepWeilRestrictionGm := by
  refine ⟨inferInstance,
    Algebra.WeilRestriction.geometricallyConnectedCommHopfAlgProperty_multiplicativeGroup,
    inferInstance, Algebra.WeilRestriction.pseudoReductive_multiplicativeGroup 2,
    Algebra.WeilRestriction.not_reductive_multiplicativeGroup_of_isPurelyInseparable ?_⟩
  rw [finrank_insepQuadExt]; decide

end HopfAlgebra.ImperfectUnipotentRadicalWitness
