module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import PaperLib.Analysis.CStarAlgebra.Cuntz

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Representation.GNS
import TauCeti.Analysis.CStarAlgebra.State.Spectrum

/-!
# Completely Positive Maps, Nuclearity, and Exactness of C*-Algebras

This module develops completely positive and unital completely positive (UCP) maps between unital
C*-algebras via `CStarMatrix`, defines nuclear maps, nuclear C*-algebras, and exact C*-algebras
under standard Lean axioms, proves the Kadison--Schwarz contractivity bound for UCP maps, proves
that nuclear C*-algebras are exact and that exactness passes to C*-subalgebras along injective
unital `⋆`-homomorphisms, and establishes nuclearity and exactness of the Cuntz algebras `𝒪_n` for
`n ≥ 2`.

## Main definitions

* `PaperLib.CStarAlgebra.IsCStarNonneg`: positivity predicate `∃ r, x = r* r` in a C*-algebra.
* `PaperLib.CStarAlgebra.IsCompletelyPositive`: complete positivity of `φ : A →L[ℂ] B` across all
  matrix amplifications `CStarMatrix (Fin k) (Fin k) A`.
* `PaperLib.CStarAlgebra.IsUCPMap`: unital completely positive continuous linear maps.
* `PaperLib.CStarAlgebra.IsNuclearMap`: point-norm factorizability of `θ : A →L[ℂ] B` through
  finite-dimensional matrix algebras `CStarMatrix (Fin m) (Fin m) ℂ` via UCP maps (encoding unital
  nuclearity, which forces `θ 1 = 1`).
* `PaperLib.CStarAlgebra.IsNuclearCStarAlgebra`: unital C*-algebras whose identity map is nuclear.
* `PaperLib.CStarAlgebra.IsExactCStarAlgebra`: unital C*-algebras admitting a faithful nuclear
  unital Hilbert-space representation.

## Main results

* `PaperLib.CStarAlgebra.IsUCPMap.norm_apply_le`: every UCP map between unital C*-algebras is
  contractive (`‖φ a‖ ≤ ‖a‖`, via the `2 × 2` Kadison--Schwarz inequality).
* `PaperLib.CStarAlgebra.IsNuclearCStarAlgebra.isExactCStarAlgebra`: every nuclear unital
  C*-algebra is exact.
* `PaperLib.CStarAlgebra.IsExactCStarAlgebra.of_injective_starAlgHom` and
  `PaperLib.CStarAlgebra.IsExactCStarAlgebra.of_injective_starAlgHom_type0`: exactness passes to
  C*-subalgebras along injective unital `⋆`-homomorphisms (within the same universe, or from any
  universe into `Type`).
* `PaperLib.CStarAlgebra.isNuclearCStarAlgebra_cuntzAlgebra` and
  `PaperLib.CStarAlgebra.isExactCStarAlgebra_cuntzAlgebra`: `𝒪_n` is nuclear and exact for `n ≥ 2`.

## References

* N. P. Brown and N. Ozawa, *C*-Algebras and Finite-Dimensional Approximations*, Graduate Studies
  in Mathematics **88**, American Mathematical Society, 2008, Chapters 2--4,
  `ISBN 978-0-8218-4381-9`.
* E. Kirchberg, *On subalgebras of the CAR-algebra*, J. Funct. Anal. **129** (1995), 35--63,
  `doi:10.1006/jfan.1995.1041`.
-/

public section

namespace PaperLib.CStarAlgebra

open Matrix
open scoped ComplexOrder

universe u v

section CompletelyPositive

/-- An element `d` of a C*-algebra `D` is positive (`IsCStarNonneg d`) if `d = r* r` for some
`r : D`. -/
def IsCStarNonneg {D : Type*} [NonUnitalRing D] [StarRing D] (d : D) : Prop :=
  ∃ r : D, d = star r * r

/-- Equivalence between `IsCStarNonneg` and `0 ≤ d` in any star-ordered C*-algebra. -/
theorem isCStarNonneg_iff_nonneg {D : Type*} [NonUnitalCStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] (d : D) : IsCStarNonneg d ↔ 0 ≤ d :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.symm

/-- Every unital `⋆`-homomorphism between unital C*-algebras is contractive and therefore defines
a continuous linear map. -/
noncomputable def starAlgHomToCLM {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]
    (π : A →⋆ₐ[ℂ] B) : A →L[ℂ] B :=
  LinearMap.mkContinuous π.toLinearMap 1 fun a ↦ by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom a

@[simp]
theorem starAlgHomToCLM_apply {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]
    (π : A →⋆ₐ[ℂ] B) (a : A) : starAlgHomToCLM π a = π a := by
  unfold starAlgHomToCLM
  rfl

/-- A continuous linear map `φ : A →L[ℂ] B` between unital C*-algebras is completely positive if
for every `k : ℕ`, entrywise application `M ↦ M.map φ` preserves positivity on
`CStarMatrix (Fin k) (Fin k)`. -/
def IsCompletelyPositive {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →L[ℂ] B) : Prop :=
  ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A), IsCStarNonneg M → IsCStarNonneg (M.map φ)

/-- A continuous linear map `φ : A →L[ℂ] B` is a unital completely positive (UCP) map if it is
completely positive and satisfies `φ 1 = 1`. -/
def IsUCPMap {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →L[ℂ] B) : Prop :=
  IsCompletelyPositive φ ∧ φ 1 = 1

/-- Every unital `⋆`-homomorphism between unital C*-algebras is a UCP map. -/
theorem isUCPMap_starAlgHom {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]
    (π : A →⋆ₐ[ℂ] B) : IsUCPMap (starAlgHomToCLM π) := by
  refine ⟨fun k M ⟨R, hR⟩ ↦ ⟨R.map π, ?_⟩, π.map_one⟩
  ext i j
  rw [hR]
  simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum, map_mul, map_star]

/-- The identity continuous linear map on any unital C*-algebra is a UCP map. -/
theorem isUCPMap_id (A : Type u) [CStarAlgebra A] : IsUCPMap (ContinuousLinearMap.id ℂ A) := by
  refine ⟨fun k M ⟨R, hR⟩ ↦ ⟨R, ?_⟩, rfl⟩
  ext i j; simp [hR]

/-- Composition of completely positive maps is completely positive. -/
theorem IsCompletelyPositive.comp {A : Type*} {B : Type*} {C : Type*} [CStarAlgebra A]
    [CStarAlgebra B] [CStarAlgebra C] {ψ : B →L[ℂ] C} {φ : A →L[ℂ] B}
    (hψ : IsCompletelyPositive ψ) (hφ : IsCompletelyPositive φ) :
    IsCompletelyPositive (ψ.comp φ) := by
  intro k M hM
  have hmap : M.map (ψ.comp φ) = (M.map φ).map ψ := by ext i j; rfl
  rw [hmap]
  exact hψ k (M.map φ) (hφ k M hM)

/-- Composition of UCP maps is UCP. -/
theorem IsUCPMap.comp {A : Type*} {B : Type*} {C : Type*} [CStarAlgebra A]
    [CStarAlgebra B] [CStarAlgebra C] {ψ : B →L[ℂ] C} {φ : A →L[ℂ] B}
    (hψ : IsUCPMap ψ) (hφ : IsUCPMap φ) : IsUCPMap (ψ.comp φ) :=
  ⟨hψ.1.comp hφ.1, by simp [hφ.2, hψ.2]⟩

/-- Kadison--Schwarz contractivity: every UCP map `φ : A →L[ℂ] B` between unital C*-algebras
satisfies `‖φ a‖ ≤ ‖a‖`. -/
theorem IsUCPMap.norm_apply_le {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]
    {φ : A →L[ℂ] B} (hφ : IsUCPMap φ) (a : A) : ‖φ a‖ ≤ ‖a‖ := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  let _ := CStarAlgebra.spectralOrder B
  have _ := CStarAlgebra.spectralOrderedRing B
  -- Step 1: Apply `2`-positivity to `R* R` where row 0 of `R` is `(1, a)` and row 1 is `(0, 0)`.
  let R : CStarMatrix (Fin 2) (Fin 2) A :=
    CStarMatrix.ofMatrix (Matrix.of fun (i j : Fin 2) ↦
      if i = 0 then (if j = 0 then (1 : A) else a) else 0)
  have hpos : IsCStarNonneg ((star R * R).map φ) := hφ.1 2 (star R * R) ⟨R, rfl⟩
  have hnonneg : 0 ≤ (star R * R).map φ := (isCStarNonneg_iff_nonneg _).mp hpos
  -- Step 2: Evaluate quadratic form at `v = ![-φ a, 1]` to obtain `star (φ a) * φ a ≤ φ (a* a)`.
  let v : Fin 2 → B := fun i ↦ if i = 0 then -φ a else 1
  have hquad := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hnonneg v
  have hquad_eq :
      (∑ i : Fin 2, ∑ j : Fin 2, star (v i) * ((star R * R).map φ i j) * v j) =
        φ (star a * a) - star (φ a) * φ a := by
    have h00 : (star R * R).map φ 0 0 = 1 := by
      simp [R, CStarMatrix.mul_apply, CStarMatrix.star_apply, hφ.2]
    have h01 : (star R * R).map φ 0 1 = φ a := by
      simp [R, CStarMatrix.mul_apply, CStarMatrix.star_apply]
    have h10 : (star R * R).map φ 1 0 = star (φ a) := by
      have hstar_a : φ (star a) = star (φ a) := by
        -- From `IsSelfAdjoint ((star R * R).map φ)` since `0 ≤ (star R * R).map φ`:
        have hsa : IsSelfAdjoint ((star R * R).map φ) := IsSelfAdjoint.of_nonneg hnonneg
        have h10_raw : (star R * R).map φ 1 0 = φ (star a) := by
          simp [R, CStarMatrix.mul_apply, CStarMatrix.star_apply]
        have hentry : star ((star R * R).map φ) 1 0 = (star R * R).map φ 1 0 :=
          congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm hsa.star_eq) 1) 0
        rw [CStarMatrix.star_apply, h01, h10_raw] at hentry
        exact hentry.symm
      simp [R, CStarMatrix.mul_apply, CStarMatrix.star_apply, hstar_a]
    have h11 : (star R * R).map φ 1 1 = φ (star a * a) := by
      simp [R, CStarMatrix.mul_apply, CStarMatrix.star_apply]
    have hv0 : v 0 = -φ a := rfl
    have hv1 : v 1 = 1 := rfl
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hv0, hv1,
      h00, h01, h10, h11, star_neg, star_one]
    noncomm_ring
  rw [hquad_eq, sub_nonneg] at hquad
  -- Step 3: `φ` is `1`-positive, so `φ (star a * a) ≤ ‖a‖² • 1`, giving `‖φ a‖ ≤ ‖a‖`.
  have h1pos : ∀ {x : A}, 0 ≤ x → 0 ≤ φ x := by
    intro x hx
    obtain ⟨r, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    let M₁ : CStarMatrix (Fin 1) (Fin 1) A := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ star r * r)
    have hM₁ : IsCStarNonneg M₁ := by
      refine ⟨CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ r), ?_⟩
      ext i j; simp [M₁, CStarMatrix.mul_apply, CStarMatrix.star_apply]
    have hφM₁ : 0 ≤ M₁.map φ := (isCStarNonneg_iff_nonneg _).mp (hφ.1 1 M₁ hM₁)
    simpa [M₁] using CStarMatrix.diag_nonneg_of_nonneg hφM₁ 0
  have hle_norm : star a * a ≤ algebraMap ℝ A (‖a‖ ^ 2) :=
    CStarAlgebra.star_mul_le_algebraMap_norm_sq a
  have hφ_le : φ (star a * a) ≤ algebraMap ℝ B (‖a‖ ^ 2) := by
    have hsub := h1pos (sub_nonneg.mpr hle_norm)
    have hmap_alg : φ (algebraMap ℝ A (‖a‖ ^ 2)) = algebraMap ℝ B (‖a‖ ^ 2) := by
      have h1 : algebraMap ℝ A (‖a‖ ^ 2) = ((‖a‖ ^ 2 : ℝ) : ℂ) • (1 : A) := by
        rw [IsScalarTower.algebraMap_apply ℝ ℂ A, Algebra.algebraMap_eq_smul_one]
        rfl
      have h2 : algebraMap ℝ B (‖a‖ ^ 2) = ((‖a‖ ^ 2 : ℝ) : ℂ) • (1 : B) := by
        rw [IsScalarTower.algebraMap_apply ℝ ℂ B, Algebra.algebraMap_eq_smul_one]
        rfl
      rw [h1, h2, map_smul, hφ.2]
    rw [map_sub, hmap_alg, sub_nonneg] at hsub
    exact hsub
  have htot : star (φ a) * φ a ≤ algebraMap ℝ B (‖a‖ ^ 2) := hquad.trans hφ_le
  have hnorm_sq : ‖star (φ a) * φ a‖ ≤ ‖a‖ ^ 2 :=
    (CStarAlgebra.norm_le_iff_le_algebraMap (star (φ a) * φ a) (sq_nonneg ‖a‖)
      (star_mul_self_nonneg (φ a))).mpr htot
  rw [CStarRing.norm_star_mul_self, ← sq] at hnorm_sq
  nlinarith [norm_nonneg (φ a), norm_nonneg a]

end CompletelyPositive

section NuclearAndExact

/-- A continuous linear map `θ : A →L[ℂ] B` between unital C*-algebras is (unitally) nuclear if on
every finite subset `F ⊆ A` and tolerance `ε > 0`, it factors within `< ε` through some matrix
algebra `CStarMatrix (Fin m) (Fin m) ℂ` via UCP maps (in particular forcing `θ 1 = 1`). -/
def IsNuclearMap {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]
    (θ : A →L[ℂ] B) : Prop :=
  ∀ (F : Finset A) (ε : ℝ), 0 < ε →
    ∃ (m : ℕ) (ψ : A →L[ℂ] CStarMatrix (Fin m) (Fin m) ℂ)
      (η : CStarMatrix (Fin m) (Fin m) ℂ →L[ℂ] B),
      IsUCPMap ψ ∧ IsUCPMap η ∧ ∀ a ∈ F, ‖η (ψ a) - θ a‖ < ε

/-- A unital C*-algebra `A` is nuclear (`IsNuclearCStarAlgebra A`) if its identity map is
nuclear. -/
def IsNuclearCStarAlgebra (A : Type u) [CStarAlgebra A] : Prop :=
  IsNuclearMap (ContinuousLinearMap.id ℂ A)

/-- A unital C*-algebra `A` is exact (`IsExactCStarAlgebra A`) if it admits an injective nuclear
unital `⋆`-representation on a Hilbert space in the universe of `A`. -/
def IsExactCStarAlgebra (A : Type u) [CStarAlgebra A] : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
    Function.Injective π ∧ IsNuclearMap (starAlgHomToCLM π)

/-- Every nuclear unital C*-algebra is exact. -/
theorem IsNuclearCStarAlgebra.isExactCStarAlgebra {A : Type u} [CStarAlgebra A]
    (hA : IsNuclearCStarAlgebra A) : IsExactCStarAlgebra A := by
  obtain ⟨H, hN, hI, hC, π, hπ_inj⟩ := TauCeti.CStarAlgebra.exists_faithful_representation A
  refine ⟨H, hN, hI, hC, π, hπ_inj, fun F ε hε ↦ ?_⟩
  obtain ⟨m, ψ, η, hψ, hη, happrox⟩ := hA F ε hε
  refine ⟨m, ψ, (starAlgHomToCLM π).comp η, hψ, (isUCPMap_starAlgHom π).comp hη, fun a ha ↦ ?_⟩
  calc
    ‖((starAlgHomToCLM π).comp η) (ψ a) - starAlgHomToCLM π a‖
        = ‖π (η (ψ a) - a)‖ := by simp [map_sub]
    _ ≤ ‖η (ψ a) - a‖ := NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom _
    _ < ε := happrox a ha

-- Universe lift of a Hilbert space `H : Type` to `Type u`.
private structure ULiftHilbert (H : Type) : Type u where
  val : H

namespace ULiftHilbert

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private instance : AddCommGroup (ULiftHilbert.{u} H) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg mk (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := congrArg mk (zero_add x.val)
  add_zero x := congrArg mk (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg mk (succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg x y := congrArg mk (sub_eq_add_neg x.val y.val)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := congrArg mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg mk (neg_add_cancel x.val)
  add_comm x y := congrArg mk (add_comm x.val y.val)

private noncomputable instance : NormedAddCommGroup (ULiftHilbert.{u} H) where
  __ := (inferInstance : AddCommGroup (ULiftHilbert.{u} H))
  norm x := ‖x.val‖
  dist x y := dist x.val y.val
  edist x y := edist x.val y.val
  dist_self x := dist_self x.val
  dist_comm x y := dist_comm x.val y.val
  dist_triangle x y z := dist_triangle x.val y.val z.val
  edist_dist x y := edist_dist x.val y.val
  dist_eq x y := dist_eq_norm_neg_add x.val y.val
  eq_of_dist_eq_zero h := congrArg mk (eq_of_dist_eq_zero h)

private instance : Module ℂ (ULiftHilbert.{u} H) where
  smul c x := ⟨c • x.val⟩
  one_smul x := congrArg mk (one_smul ℂ x.val)
  mul_smul c d x := congrArg mk (mul_smul c d x.val)
  smul_zero c := congrArg mk (smul_zero c)
  smul_add c x y := congrArg mk (smul_add c x.val y.val)
  add_smul c d x := congrArg mk (add_smul c d x.val)
  zero_smul x := congrArg mk (zero_smul ℂ x.val)

private noncomputable instance : NormedSpace ℂ (ULiftHilbert.{u} H) where
  norm_smul_le c x := norm_smul_le c x.val

private noncomputable instance : InnerProductSpace ℂ (ULiftHilbert.{u} H) where
  inner x y := inner ℂ x.val y.val
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner x.val
  conj_inner_symm x y := inner_conj_symm x.val y.val
  add_left x y z := inner_add_left x.val y.val z.val
  smul_left x y c := inner_smul_left x.val y.val c

private noncomputable def isometryEquiv : ULiftHilbert.{u} H ≃ᵢ H where
  toFun := val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun _ _ := rfl

private instance [CompleteSpace H] : CompleteSpace (ULiftHilbert.{u} H) :=
  isometryEquiv.completeSpace

private noncomputable def liftOp [CompleteSpace H] :
    (H →L[ℂ] H) →⋆ₐ[ℂ] (ULiftHilbert.{u} H →L[ℂ] ULiftHilbert.{u} H) where
  toFun T := LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨T x.val⟩
      map_add' := fun x y ↦ congrArg mk (T.map_add x.val y.val)
      map_smul' := fun c x ↦ congrArg mk (T.map_smul c x.val) }
    ‖T‖ fun x ↦ T.le_opNorm x.val
  map_one' := by ext x; rfl
  map_mul' S T := by ext x; rfl
  map_zero' := by ext x; rfl
  map_add' S T := by ext x; rfl
  commutes' c := by ext x; rfl
  map_star' T := by
    ext x
    apply ext_inner_left ℂ
    intro y
    change inner ℂ y.val ((ContinuousLinearMap.adjoint T) x.val) =
      inner ℂ y ((ContinuousLinearMap.adjoint _) x)
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    rfl

private lemma liftOp_injective [CompleteSpace H] :
    Function.Injective (liftOp.{u} (H := H)) := fun S T h ↦ by
  ext ξ
  exact congrArg val (DFunLike.congr_fun h ⟨ξ⟩)

end ULiftHilbert

/-- Exactness passes to C*-subalgebras along any injective unital `⋆`-homomorphism `A →⋆ₐ[ℂ] B`
within the same universe. -/
theorem IsExactCStarAlgebra.of_injective_starAlgHom {A B : Type u} [CStarAlgebra A]
    [CStarAlgebra B] (hB : IsExactCStarAlgebra B) (ι : A →⋆ₐ[ℂ] B)
    (hι : Function.Injective ι) : IsExactCStarAlgebra A := by
  classical
  obtain ⟨H, hN, hI, hC, π, hπ_inj, hπ_nuc⟩ := hB
  refine ⟨H, hN, hI, hC, π.comp ι, hπ_inj.comp hι, fun F ε hε ↦ ?_⟩
  obtain ⟨m, ψ, η, hψ, hη, happrox⟩ := hπ_nuc (F.image ι) ε hε
  refine ⟨m, ψ.comp (starAlgHomToCLM ι), η, hψ.comp (isUCPMap_starAlgHom ι), hη, fun a ha ↦ ?_⟩
  simpa using happrox (ι a) (Finset.mem_image_of_mem ι ha)

/-- Exactness passes to any unital C*-algebra `A : Type u` admitting an injective unital
`⋆`-homomorphism into an exact C*-algebra `B : Type` (such as `CuntzAlgebra 2`). -/
theorem IsExactCStarAlgebra.of_injective_starAlgHom_type0 {A : Type u} {B : Type}
    [CStarAlgebra A] [CStarAlgebra B] (hB : IsExactCStarAlgebra B) (ι : A →⋆ₐ[ℂ] B)
    (hι : Function.Injective ι) : IsExactCStarAlgebra A := by
  classical
  obtain ⟨H₀, _, _, _, π₀, hπ₀_inj, hπ₀_nuc⟩ := hB
  let π : A →⋆ₐ[ℂ] (ULiftHilbert.{u} H₀ →L[ℂ] ULiftHilbert.{u} H₀) :=
    (ULiftHilbert.liftOp.{u}).comp (π₀.comp ι)
  refine ⟨ULiftHilbert.{u} H₀, inferInstance, inferInstance, inferInstance, π,
    ULiftHilbert.liftOp_injective.comp (hπ₀_inj.comp hι), fun F ε hε ↦ ?_⟩
  obtain ⟨m, ψ, η, hψ, hη, happrox⟩ := hπ₀_nuc (F.image ι) ε hε
  refine ⟨m, ψ.comp (starAlgHomToCLM ι), (starAlgHomToCLM ULiftHilbert.liftOp).comp η,
    hψ.comp (isUCPMap_starAlgHom ι), (isUCPMap_starAlgHom _).comp hη, fun a ha ↦ ?_⟩
  calc
    ‖((starAlgHomToCLM ULiftHilbert.liftOp.{u}).comp η) (ψ (ι a)) -
        starAlgHomToCLM π a‖
        = ‖ULiftHilbert.liftOp.{u} (η (ψ (ι a)) - π₀ (ι a))‖ := by
          simp [π, ← map_sub]
    _ ≤ ‖η (ψ (ι a)) - π₀ (ι a)‖ :=
      NonUnitalStarAlgHom.norm_apply_le (ULiftHilbert.liftOp.{u}).toNonUnitalStarAlgHom _
    _ < ε := happrox (ι a) (Finset.mem_image_of_mem ι ha)

end NuclearAndExact

section CuntzNuclearity

private def appendWordFn {n : ℕ} (μ : List (Fin n)) {k : ℕ} (hμ : μ.length ≤ k)
    (τ : Fin (k - μ.length) → Fin n) : Fin k → Fin n :=
  fun idx ↦
    if h : idx.val < μ.length then μ[idx.val]'h
    else τ ⟨idx.val - μ.length, by omega⟩

private lemma ofFn_appendWordFn {n : ℕ} (μ : List (Fin n)) {k : ℕ} (hμ : μ.length ≤ k)
    (τ : Fin (k - μ.length) → Fin n) :
    List.ofFn (appendWordFn μ hμ τ) = μ ++ List.ofFn τ := by
  apply List.ext_getElem
  · simp [hμ]
  · intro i h1 h2
    simp only [List.getElem_ofFn, appendWordFn]
    by_cases hi : i < μ.length
    · simp only [hi, ↓reduceDIte, List.getElem_append_left hi]
    · simp only [hi, ↓reduceDIte, List.getElem_append_right (Nat.le_of_not_lt hi)]
      simp

private lemma appendWordFn_injective {n : ℕ} (μ : List (Fin n)) {k : ℕ} (hμ : μ.length ≤ k) :
    Function.Injective (appendWordFn μ hμ) := fun τ₁ τ₂ h ↦ by
  have hlist : μ ++ List.ofFn τ₁ = μ ++ List.ofFn τ₂ := by
    rw [← ofFn_appendWordFn μ hμ τ₁, ← ofFn_appendWordFn μ hμ τ₂, h]
  exact List.ofFn_injective (List.append_cancel_left hlist)

private lemma eq_appendWordFn_of_take_eq {n : ℕ} (μ : List (Fin n)) {k : ℕ} (hμ : μ.length ≤ k)
    {f : Fin k → Fin n} (hf : (List.ofFn f).take μ.length = μ) :
    appendWordFn μ hμ (fun j ↦ f ⟨μ.length + j.val, by omega⟩) = f := by
  funext idx
  simp only [appendWordFn]
  by_cases h : idx.val < μ.length
  · simp only [h, ↓reduceDIte]
    have hget := congrArg (fun l ↦ l[idx.val]?) hf
    have hlt_take : idx.val < ((List.ofFn f).take μ.length).length := by simp [h, hμ]
    simp only [List.getElem?_eq_getElem hlt_take, List.getElem?_eq_getElem h,
      List.getElem_take, List.getElem_ofFn] at hget
    exact (Option.some.inj hget).symm
  · simp only [h, ↓reduceDIte]
    congr 1
    ext
    dsimp
    omega

private lemma star_wordIso_ofFn_mul_wordIso {n : ℕ} [DecidableEq (List (Fin n))]
    {k : ℕ} (f : Fin k → Fin n) {μ : List (Fin n)} (hμ : μ.length ≤ k) :
    star (CuntzAlgebra.wordIso n (List.ofFn f)) * CuntzAlgebra.wordIso n μ =
      if (List.ofFn f).take μ.length = μ then
        star (CuntzAlgebra.wordIso n ((List.ofFn f).drop μ.length))
      else 0 := by
  have hsplit : List.ofFn f = (List.ofFn f).take μ.length ++ (List.ofFn f).drop μ.length :=
    (List.take_append_drop _ _).symm
  have hlen : ((List.ofFn f).take μ.length).length = μ.length := by simp [hμ]
  have hw : CuntzAlgebra.wordIso n (List.ofFn f) =
      CuntzAlgebra.wordIso n ((List.ofFn f).take μ.length) *
        CuntzAlgebra.wordIso n ((List.ofFn f).drop μ.length) := by
    conv_lhs => rw [hsplit]
    exact CuntzAlgebra.wordIso_append _ _
  calc
    star (CuntzAlgebra.wordIso n (List.ofFn f)) * CuntzAlgebra.wordIso n μ
        = star (CuntzAlgebra.wordIso n ((List.ofFn f).drop μ.length)) *
            (star (CuntzAlgebra.wordIso n ((List.ofFn f).take μ.length)) *
              CuntzAlgebra.wordIso n μ) := by
          rw [hw, star_mul, mul_assoc]
    _ = if (List.ofFn f).take μ.length = μ then
          star (CuntzAlgebra.wordIso n ((List.ofFn f).drop μ.length))
        else 0 := by
        rw [CuntzAlgebra.star_wordIso_mul_wordIso_of_length_eq hlen]
        split_ifs <;> simp

private lemma star_wordIso_mul_wordIso_ofFn {n : ℕ} [DecidableEq (List (Fin n))]
    {k : ℕ} (f : Fin k → Fin n) {ν : List (Fin n)} (hν : ν.length ≤ k) :
    star (CuntzAlgebra.wordIso n ν) * CuntzAlgebra.wordIso n (List.ofFn f) =
      if (List.ofFn f).take ν.length = ν then
        CuntzAlgebra.wordIso n ((List.ofFn f).drop ν.length)
      else 0 := by
  have h := congrArg star (star_wordIso_ofFn_mul_wordIso f hν)
  simp only [star_mul, star_star] at h
  rw [h]
  split_ifs <;> simp

private noncomputable def conjCLM {A : Type*} [CStarAlgebra A] (x y : A) : A →L[ℂ] A :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ x * a * y
      map_add' := fun a b ↦ by noncomm_ring
      map_smul' := fun c a ↦ by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
    (‖x‖ * ‖y‖) fun a ↦ by
      calc
        ‖x * a * y‖ ≤ ‖x * a‖ * ‖y‖ := norm_mul_le _ _
        _ ≤ (‖x‖ * ‖a‖) * ‖y‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ = (‖x‖ * ‖y‖) * ‖a‖ := by ring

private lemma sum_comm_2_2 {ι₁ ι₂ ι₃ ι₄ M : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype ι₃] [Fintype ι₄] [AddCommMonoid M]
    (f : ι₁ → ι₂ → ι₃ → ι₄ → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
        = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private noncomputable def compressionCLM {A : Type*} [CStarAlgebra A] {m : ℕ}
    (v : Fin m → A) (ω : A →L[ℂ] ℂ) : A →L[ℂ] CStarMatrix (Fin m) (Fin m) ℂ :=
  CStarMatrix.ofMatrixL.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      ω.comp (conjCLM (star (v i)) (v j)))

private lemma compressionCLM_apply {A : Type*} [CStarAlgebra A] {m : ℕ}
    (v : Fin m → A) (ω : A →L[ℂ] ℂ) (a : A) (i j : Fin m) :
    compressionCLM v ω a i j = ω (star (v i) * a * v j) :=
  rfl

private lemma isUCPMap_compressionCLM {A : Type*} [CStarAlgebra A] {m : ℕ}
    (v : Fin m → A) (hv_orth : ∀ i j : Fin m, star (v i) * v j = if i = j then 1 else 0)
    (ω : A →L[ℂ] ℂ) (hω_nonneg : ∀ x : A, IsCStarNonneg x → 0 ≤ ω x) (hω1 : ω 1 = 1) :
    IsUCPMap (compressionCLM v ω) := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  let ψ := compressionCLM v ω
  refine ⟨fun k M ⟨R, hR⟩ ↦ ?_, ?_⟩
  · apply (isCStarNonneg_iff_nonneg _).mpr
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro X
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro z
    let c (α : Fin k) (p : Fin m) : ℂ := ∑ i : Fin m, X α p i * z i
    let ξ (α : Fin k) : A := ∑ p : Fin m, c α p • v p
    let y (γ : Fin k) : A := ∑ α : Fin k, R γ α * ξ α
    have hposA : 0 ≤ ∑ γ : Fin k, star (y γ) * y γ :=
      Finset.sum_nonneg fun γ _ ↦ star_mul_self_nonneg (y γ)
    have hω_pos : 0 ≤ ω (∑ γ : Fin k, star (y γ) * y γ) :=
      hω_nonneg _ ((isCStarNonneg_iff_nonneg _).mpr hposA)
    have heq_sum :
        ω (∑ γ : Fin k, star (y γ) * y γ) =
          ∑ i : Fin m, ∑ j : Fin m,
            star (z i) *
              ((∑ α : Fin k, ∑ β : Fin k, star (X α) * (M.map ψ α β) * X β) i j) *
              z j := by
      have hy_expand : (∑ γ : Fin k, star (y γ) * y γ) =
          ∑ α : Fin k, ∑ β : Fin k, star (ξ α) * M α β * ξ β := by
        rw [hR]
        simp only [y, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum,
          CStarMatrix.mul_apply, CStarMatrix.star_apply]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
          Finset.sum_congr rfl fun γ _ ↦ ?_
        simp [mul_assoc]
      rw [hy_expand, map_sum]
      have hξ_term : ∀ α β : Fin k,
          ω (star (ξ α) * M α β * ξ β) =
            ∑ i : Fin m, ∑ j : Fin m,
              star (z i) * ((star (X α) * (M.map ψ α β) * X β) i j) * z j := by
        intro α β
        have h1 : star (ξ α) * M α β * ξ β =
            ∑ p : Fin m, ∑ q : Fin m,
              (star (c α p) * c β q) • (star (v p) * M α β * v q) := by
          simp only [ξ, star_sum, star_smul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_assoc]
          rw [mul_comm (c β q)]
        have hentry_ij : ∀ i j : Fin m,
            ((star (X α) * (M.map ψ α β) * X β) i j) =
              ∑ p : Fin m, ∑ q : Fin m,
                star (X α p i) * ω (star (v p) * M α β * v q) * X β q j := fun i j ↦ by
          simp only [ψ, CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.map_apply,
            compressionCLM_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        have hc_ij : ∀ p q : Fin m,
            (star (c α p) * c β q) * ω (star (v p) * M α β * v q) =
              ∑ i : Fin m, ∑ j : Fin m,
                star (z i) * (star (X α p i) * ω (star (v p) * M α β * v q) * X β q j) * z j :=
          fun p q ↦ by
            simp only [c, star_sum, star_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        rw [h1, map_sum]
        simp only [map_sum, map_smul, smul_eq_mul]
        simp_rw [hc_ij, hentry_ij]
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact sum_comm_2_2 fun p q i j ↦
          star (z i) * (star (X α p i) * ω (star (v p) * M α β * v q) * X β q j) * z j
      rw [Finset.sum_congr rfl fun α _ ↦
        (map_sum ω _ _).trans (Finset.sum_congr rfl fun β _ ↦ hξ_term α β)]
      simp only [CStarMatrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
      exact sum_comm_2_2 fun α β i j ↦
        star (z i) * ((star (X α) * (M.map ψ α β) * X β) i j) * z j
    rw [← heq_sum]
    exact hω_pos
  · ext i j
    have h1_ij : (1 : CStarMatrix (Fin m) (Fin m) ℂ) i j = if i = j then 1 else 0 :=
      Matrix.one_apply
    rw [compressionCLM_apply, mul_one, hv_orth, h1_ij]
    split_ifs
    · simp [hω1]
    · simp

private noncomputable def matrixEntryCLM {m : ℕ} (i j : Fin m) :
    CStarMatrix (Fin m) (Fin m) ℂ →L[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := (continuous_apply j).comp ((continuous_apply i).comp
    CStarMatrix.ofMatrixL.symm.continuous)

private lemma matrixEntryCLM_apply {m : ℕ} (i j : Fin m) (M : CStarMatrix (Fin m) (Fin m) ℂ) :
    matrixEntryCLM i j M = M i j :=
  rfl

private noncomputable def reconstructionCLM {A : Type*} [CStarAlgebra A] {m : ℕ}
    (L_len : ℕ) (w : Fin m → A) : CStarMatrix (Fin m) (Fin m) ℂ →L[ℂ] A :=
  ((L_len : ℂ)⁻¹) • ∑ i : Fin m, ∑ j : Fin m,
    (matrixEntryCLM i j).smulRight (w i * star (w j))

private lemma reconstructionCLM_apply {A : Type*} [CStarAlgebra A] {m : ℕ}
    (L_len : ℕ) (w : Fin m → A) (M : CStarMatrix (Fin m) (Fin m) ℂ) :
    reconstructionCLM L_len w M =
      ((L_len : ℂ)⁻¹) • ∑ i : Fin m, ∑ j : Fin m, M i j • (w i * star (w j)) := by
  simp [reconstructionCLM, matrixEntryCLM_apply]

private lemma isUCPMap_reconstructionCLM {A : Type*} [CStarAlgebra A] {m L_len : ℕ}
    (hL_pos : 0 < L_len) (w : Fin m → A)
    (hw_sum : (∑ i : Fin m, w i * star (w i)) = (L_len : ℂ) • (1 : A)) :
    IsUCPMap (reconstructionCLM L_len w) := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have hL_real_pos : (0 : ℝ) < (L_len : ℝ) := Nat.cast_pos.mpr hL_pos
  have hL_ne : (L_len : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  refine ⟨fun k M ⟨R, hR⟩ ↦ ?_, ?_⟩
  · apply (isCStarNonneg_iff_nonneg _).mpr
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro x
    let cScale : ℂ := ((Real.sqrt (L_len : ℝ) : ℝ) : ℂ)⁻¹
    have hcScale : star cScale * cScale = (L_len : ℂ)⁻¹ := by
      have hself : Real.sqrt (L_len : ℝ) * Real.sqrt (L_len : ℝ) = (L_len : ℝ) :=
        Real.mul_self_sqrt hL_real_pos.le
      have hcast : ((Real.sqrt (L_len : ℝ) : ℝ) : ℂ) * ((Real.sqrt (L_len : ℝ) : ℝ) : ℂ) =
          (L_len : ℂ) := by exact_mod_cast hself
      simp only [cScale, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, hcast]
    let Z (γ : Fin k) (p : Fin m) : A :=
      cScale • ∑ β : Fin k, ∑ j : Fin m, (R γ β p j) • (star (w j) * x β)
    have hposZ : 0 ≤ ∑ γ : Fin k, ∑ p : Fin m, star (Z γ p) * Z γ p :=
      Finset.sum_nonneg fun γ _ ↦ Finset.sum_nonneg fun p _ ↦ star_mul_self_nonneg (Z γ p)
    have hZ_eq :
        (∑ γ : Fin k, ∑ p : Fin m, star (Z γ p) * Z γ p) =
          ∑ α : Fin k, ∑ β : Fin k, star (x α) * (M.map (reconstructionCLM L_len w) α β) * x β := by
      have hpair : ∀ γ : Fin k, ∀ p : Fin m,
          star (Z γ p) * Z γ p =
            ((L_len : ℂ)⁻¹) • ∑ α : Fin k, ∑ β : Fin k, ∑ i : Fin m, ∑ j : Fin m,
              (star (R γ α p i) * R γ β p j) • (star (x α) * (w i * star (w j)) * x β) := by
        intro γ p
        simp only [Z, star_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        rw [mul_comm cScale, hcScale]
        congr 1
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [star_smul, star_mul, star_star, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, smul_smul, mul_assoc]
        rw [mul_comm (R γ β p j)]
      have hR_entry : ∀ (α β : Fin k) (i j : Fin m),
          M α β i j = ∑ γ : Fin k, ∑ p : Fin m, star (R γ α p i) * R γ β p j := by
        intro α β i j
        rw [hR]
        simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.sum_apply]
      simp_rw [hpair, ← Finset.smul_sum]
      simp only [CStarMatrix.map_apply, reconstructionCLM_apply,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        Finset.mul_sum, Finset.sum_mul, ← Finset.smul_sum]
      congr 1
      trans (∑ α : Fin k, ∑ β : Fin k, ∑ i : Fin m, ∑ j : Fin m, ∑ γ : Fin k, ∑ p : Fin m,
          (star (R γ α p i) * R γ β p j) • (star (x α) * (w i * star (w j)) * x β))
      · calc
          (∑ γ : Fin k, ∑ p : Fin m, ∑ α : Fin k, ∑ β : Fin k, ∑ i : Fin m, ∑ j : Fin m,
              (star (R γ α p i) * R γ β p j) • (star (x α) * (w i * star (w j)) * x β))
              = ∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, ∑ p : Fin m, ∑ i : Fin m, ∑ j : Fin m,
                  (star (R γ α p i) * R γ β p j) • (star (x α) * (w i * star (w j)) * x β) :=
                sum_comm_2_2 fun γ p α β ↦ ∑ i, ∑ j,
                  (star (R γ α p i) * R γ β p j) • (star (x α) * (w i * star (w j)) * x β)
          _ = ∑ α : Fin k, ∑ β : Fin k, ∑ i : Fin m, ∑ j : Fin m, ∑ γ : Fin k, ∑ p : Fin m,
                (star (R γ α p i) * R γ β p j) • (star (x α) * (w i * star (w j)) * x β) :=
              Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
                sum_comm_2_2 fun γ p i j ↦
                  (star (R γ α p i) * R γ β p j) • (star (x α) * (w i * star (w j)) * x β)
      · refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hR_entry α β i j, Finset.sum_smul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul.symm
    rw [← hZ_eq]
    exact hposZ
  · rw [reconstructionCLM_apply]
    have h1_sum : (∑ i : Fin m, ∑ j : Fin m,
        (1 : CStarMatrix (Fin m) (Fin m) ℂ) i j • (w i * star (w j))) =
        ∑ i : Fin m, w i * star (w i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrow : ∀ j : Fin m,
          (1 : CStarMatrix (Fin m) (Fin m) ℂ) i j • (w i * star (w j)) =
            if j = i then w i * star (w i) else 0 := fun j ↦ by
        have h1_ij : (1 : CStarMatrix (Fin m) (Fin m) ℂ) i j = if i = j then 1 else 0 :=
          Matrix.one_apply
        rw [h1_ij]
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji]
      simp_rw [hrow]
      simp
    rw [h1_sum, hw_sum, smul_smul, inv_mul_cancel₀ hL_ne, one_smul]

/-- The Cuntz C*-algebra `𝒪_n` (`CuntzAlgebra n`) is nuclear whenever `2 ≤ n`. -/
theorem isNuclearCStarAlgebra_cuntzAlgebra {n : ℕ} (hn : 2 ≤ n) :
    IsNuclearCStarAlgebra (CuntzAlgebra n) := by
  classical
  let A := CuntzAlgebra n
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have _ : Nontrivial A := CuntzAlgebra.nontrivial_of_pos (by omega)
  intro F ε hε
  -- Step 1: Approximate every `a ∈ F` within `ε / 3` by a finite Cuntz word sum.
  have hex_L : ∀ a : A, ∃ L : List (ℂ × List (Fin n) × List (Fin n)),
      ‖a - CuntzAlgebra.evalCuntzTerms n L‖ < ε / 3 := fun a ↦ by
    obtain ⟨_, ⟨L, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp
      (CuntzAlgebra.denseRange_evalCuntzTerms n a) (ε / 3) (by positivity)
    exact ⟨L, by simpa [dist_eq_norm] using hd⟩
  let chooseL (a : A) : List (ℂ × List (Fin n) × List (Fin n)) := (hex_L a).choose
  have hchooseL (a : A) : ‖a - CuntzAlgebra.evalCuntzTerms n (chooseL a)‖ < ε / 3 :=
    (hex_L a).choose_spec
  let K : ℕ := F.sup fun a ↦ CuntzAlgebra.maxWordLen (chooseL a)
  have hK_len : ∀ {a : A}, a ∈ F → ∀ {t}, t ∈ chooseL a →
      t.2.1.length ≤ K ∧ t.2.2.length ≤ K := by
    intro a ha t ht
    obtain ⟨h1, h2⟩ := CuntzAlgebra.length_le_maxWordLen ht
    have hsup : CuntzAlgebra.maxWordLen (chooseL a) ≤ K :=
      Finset.le_sup (f := fun b ↦ CuntzAlgebra.maxWordLen (chooseL b)) ha
    exact ⟨h1.trans hsup, h2.trans hsup⟩
  let coeffSum (L : List (ℂ × List (Fin n) × List (Fin n))) : ℝ :=
    (L.map fun t ↦ ‖t.1‖).sum
  have hcoeffSum_nonneg : ∀ L, 0 ≤ coeffSum L := fun L ↦ by
    induction L with
    | nil => simp [coeffSum]
    | cons hd tl ih => simp only [coeffSum, List.map_cons, List.sum_cons]; positivity
  let B : ℝ := ∑ b ∈ F, coeffSum (chooseL b)
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun b _ ↦ hcoeffSum_nonneg _
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt ((3 * (K : ℝ) * (B + 1)) / ε)
  let L_len : ℕ := L₀ + 1
  have hL_pos : 0 < L_len := Nat.succ_pos L₀
  have hL_real_pos : (0 : ℝ) < (L_len : ℝ) := Nat.cast_pos.mpr hL_pos
  have hL_ne : (L_len : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  -- Step 2: Build the finite index set `I` of words of lengths `K, ..., K + L_len - 1`
  -- and pairwise orthogonal Cuntz isometries via an overlap-free suffix `u`.
  let I := Σ l : Fin L_len, (Fin (K + l.val) → Fin n)
  let m : ℕ := Fintype.card I
  let eI : Fin m ≃ I := (Fintype.equivFin I).symm
  let word (p : I) : List (Fin n) := List.ofFn p.2
  have hword_len : ∀ p : I, (word p).length = K + p.1.val := fun p ↦ by simp [word]
  have hword_inj : Function.Injective word := by
    rintro ⟨l₁, f₁⟩ ⟨l₂, f₂⟩ h
    have hlen := congrArg List.length h
    simp only [word, List.length_ofFn] at hlen
    have hl : l₁ = l₂ := Fin.ext (by omega)
    subst hl
    exact congrArg (Sigma.mk l₁) (List.ofFn_injective h)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let N_pad : ℕ := 2 * K + L_len
  let u : List (Fin n) := i₁ :: List.replicate N_pad i₀
  let w (i : Fin m) : A := CuntzAlgebra.wordIso n (word (eI i))
  let v (i : Fin m) : A := CuntzAlgebra.wordIso n (word (eI i) ++ u)
  have hv_orth : ∀ i j : Fin m, star (v i) * v j = if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      exact CuntzAlgebra.star_wordIso_mul_self _
    · rw [ite_eq_right hij]
      refine CuntzAlgebra.star_wordIso_append_overlapFree_eq_zero hne01 N_pad ?_ ?_ ?_
      · rw [hword_len]; have := (eI i).1.isLt; omega
      · rw [hword_len]; have := (eI j).1.isLt; omega
      · exact fun hw ↦ hij (eI.injective (hword_inj hw))
  -- Step 3: Construct UCP compression `ψ` and UCP reconstruction `η`.
  obtain ⟨ω, hω1, -, -⟩ :=
    TauCeti.CStarAlgebra.exists_positiveContinuousLinearMap_apply_eq_norm (zero_le_one : (0 : A) ≤
      1)
  let ψ : A →L[ℂ] CStarMatrix (Fin m) (Fin m) ℂ := compressionCLM v (ω : A →L[ℂ] ℂ)
  have hψ_apply : ∀ (a : A) (i j : Fin m), ψ a i j = ω (star (v i) * a * v j) :=
    fun _ _ _ ↦ rfl
  let η : CStarMatrix (Fin m) (Fin m) ℂ →L[ℂ] A := reconstructionCLM L_len w
  have hη_apply : ∀ M : CStarMatrix (Fin m) (Fin m) ℂ,
      η M = ((L_len : ℂ)⁻¹) • ∑ i : Fin m, ∑ j : Fin m, M i j • (w i * star (w j)) :=
    reconstructionCLM_apply L_len w
  have hψ_ucp : IsUCPMap ψ := isUCPMap_compressionCLM v hv_orth (ω : A →L[ℂ] ℂ)
    (fun x hx ↦ map_nonneg ω ((isCStarNonneg_iff_nonneg x).mp hx)) hω1
  have hw_sum : (∑ i : Fin m, w i * star (w i)) = (L_len : ℂ) • (1 : A) := by
    trans (∑ p : Σ l : Fin L_len, (Fin (K + l.val) → Fin n),
      CuntzAlgebra.wordIso n (List.ofFn p.2) *
        star (CuntzAlgebra.wordIso n (List.ofFn p.2)))
    · exact Fintype.sum_equiv eI _ _ fun _ ↦ rfl
    · rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
      have hinner : ∀ l : Fin L_len,
          (∑ f : Fin (K + l.val) → Fin n,
            CuntzAlgebra.wordIso n (List.ofFn f) *
              star (CuntzAlgebra.wordIso n (List.ofFn f))) = 1 :=
        fun l ↦ CuntzAlgebra.sum_wordIso_ofFn_mul_star n (K + l.val)
      simp_rw [hinner]
      simp [Nat.cast_smul_eq_nsmul]
  have hη_ucp : IsUCPMap η := isUCPMap_reconstructionCLM hL_pos w hw_sum
  -- Step 6: Compute `η (ψ (s_μ * star s_ν))` for `|μ|, |ν| ≤ K` and bound the error `< ε`.
  have hmonom : ∀ (μ ν : List (Fin n)), μ.length ≤ K → ν.length ≤ K →
      ‖η (ψ (CuntzAlgebra.wordIso n μ * star (CuntzAlgebra.wordIso n ν))) -
          CuntzAlgebra.wordIso n μ * star (CuntzAlgebra.wordIso n ν)‖ ≤
        (K : ℝ) / (L_len : ℝ) := by
    intro μ ν hμ hν
    let x₀ : A := CuntzAlgebra.wordIso n μ * star (CuntzAlgebra.wordIso n ν)
    rw [hη_apply]
    simp_rw [hψ_apply]
    -- Reindex the double sum over `(i, j) : Fin m × Fin m` to `(p, q) : I × I`.
    have hreindex :
        (∑ i : Fin m, ∑ j : Fin m,
          ω (star (v i) * x₀ * v j) • (w i * star (w j))) =
        ∑ l₁ : Fin L_len, ∑ l₂ : Fin L_len,
          ∑ f₁ : Fin (K + l₁.val) → Fin n, ∑ f₂ : Fin (K + l₂.val) → Fin n,
            ω (star (CuntzAlgebra.wordIso n (List.ofFn f₁ ++ u)) * x₀ *
                CuntzAlgebra.wordIso n (List.ofFn f₂ ++ u)) •
              (CuntzAlgebra.wordIso n (List.ofFn f₁) *
                star (CuntzAlgebra.wordIso n (List.ofFn f₂))) := by
      trans (∑ p : Σ l : Fin L_len, (Fin (K + l.val) → Fin n),
        ∑ q : Σ l : Fin L_len, (Fin (K + l.val) → Fin n),
        ω (star (CuntzAlgebra.wordIso n (List.ofFn p.2 ++ u)) * x₀ *
            CuntzAlgebra.wordIso n (List.ofFn q.2 ++ u)) •
          (CuntzAlgebra.wordIso n (List.ofFn p.2) *
            star (CuntzAlgebra.wordIso n (List.ofFn q.2))))
      · refine Fintype.sum_equiv eI _ _ fun i ↦ ?_
        exact Fintype.sum_equiv eI _ _ fun j ↦ rfl
      · rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
        refine (Finset.sum_congr rfl fun f₁ _ ↦ ?_).trans Finset.sum_comm
        rw [Finset.sum_sigma]
    rw [hreindex]
    -- Evaluate the inner sum over `(f₁, f₂)` for fixed `(l₁, l₂)`.
    have hblock : ∀ (l₁ l₂ : Fin L_len),
        (∑ f₁ : Fin (K + l₁.val) → Fin n, ∑ f₂ : Fin (K + l₂.val) → Fin n,
          ω (star (CuntzAlgebra.wordIso n (List.ofFn f₁ ++ u)) * x₀ *
              CuntzAlgebra.wordIso n (List.ofFn f₂ ++ u)) •
            (CuntzAlgebra.wordIso n (List.ofFn f₁) *
              star (CuntzAlgebra.wordIso n (List.ofFn f₂)))) =
          if l₁.val + ν.length = l₂.val + μ.length then x₀ else 0 := by
      intro l₁ l₂
      have hμ1 : μ.length ≤ K + l₁.val := by omega
      have hν2 : ν.length ≤ K + l₂.val := by omega
      have hentry : ∀ (f₁ : Fin (K + l₁.val) → Fin n) (f₂ : Fin (K + l₂.val) → Fin n),
          ω (star (CuntzAlgebra.wordIso n (List.ofFn f₁ ++ u)) * x₀ *
              CuntzAlgebra.wordIso n (List.ofFn f₂ ++ u)) =
            if (List.ofFn f₁).take μ.length = μ ∧ (List.ofFn f₂).take ν.length = ν ∧
                (List.ofFn f₁).drop μ.length = (List.ofFn f₂).drop ν.length then 1
            else 0 := by
        intro f₁ f₂
        have hprod :
            star (CuntzAlgebra.wordIso n (List.ofFn f₁ ++ u)) * x₀ *
                CuntzAlgebra.wordIso n (List.ofFn f₂ ++ u) =
              star (CuntzAlgebra.wordIso n u) *
                (star (CuntzAlgebra.wordIso n (List.ofFn f₁)) * CuntzAlgebra.wordIso n μ) *
                (star (CuntzAlgebra.wordIso n ν) * CuntzAlgebra.wordIso n (List.ofFn f₂)) *
                CuntzAlgebra.wordIso n u := by
          simp [x₀, CuntzAlgebra.wordIso_append, mul_assoc]
        rw [hprod, star_wordIso_ofFn_mul_wordIso f₁ hμ1, star_wordIso_mul_wordIso_ofFn f₂ hν2]
        by_cases h1 : (List.ofFn f₁).take μ.length = μ
        · by_cases h2 : (List.ofFn f₂).take ν.length = ν
          · rw [ite_eq_left h1, ite_eq_left h2]
            let τ₁ := (List.ofFn f₁).drop μ.length
            let τ₂ := (List.ofFn f₂).drop ν.length
            have hmerge :
                star (CuntzAlgebra.wordIso n u) * star (CuntzAlgebra.wordIso n τ₁) *
                    CuntzAlgebra.wordIso n τ₂ * CuntzAlgebra.wordIso n u =
                  star (CuntzAlgebra.wordIso n (τ₁ ++ u)) *
                    CuntzAlgebra.wordIso n (τ₂ ++ u) := by
              simp [CuntzAlgebra.wordIso_append, mul_assoc]
            change ω (star (CuntzAlgebra.wordIso n u) * star (CuntzAlgebra.wordIso n τ₁) *
              CuntzAlgebra.wordIso n τ₂ * CuntzAlgebra.wordIso n u) = _
            rw [hmerge]
            by_cases h3 : τ₁ = τ₂
            · have hcond : (List.ofFn f₁).take μ.length = μ ∧
                  (List.ofFn f₂).take ν.length = ν ∧ τ₁ = τ₂ := ⟨h1, h2, h3⟩
              rw [ite_eq_left hcond, h3, CuntzAlgebra.star_wordIso_mul_self, hω1]
            · have hcond : ¬ ((List.ofFn f₁).take μ.length = μ ∧
                  (List.ofFn f₂).take ν.length = ν ∧ τ₁ = τ₂) := fun hc ↦ h3 hc.2.2
              rw [ite_eq_right hcond]
              have hτ₁_le : τ₁.length ≤ N_pad := by
                simp only [τ₁, List.length_drop, List.length_ofFn]
                have := l₁.isLt; omega
              have hτ₂_le : τ₂.length ≤ N_pad := by
                simp only [τ₂, List.length_drop, List.length_ofFn]
                have := l₂.isLt; omega
              rw [CuntzAlgebra.star_wordIso_append_overlapFree_eq_zero hne01 N_pad
                hτ₁_le hτ₂_le h3, map_zero]
          · have hcond : ¬ ((List.ofFn f₁).take μ.length = μ ∧
                (List.ofFn f₂).take ν.length = ν ∧
                (List.ofFn f₁).drop μ.length = (List.ofFn f₂).drop ν.length) :=
              fun hc ↦ h2 hc.2.1
            rw [ite_eq_right h2, ite_eq_right hcond]
            simp
        · have hcond : ¬ ((List.ofFn f₁).take μ.length = μ ∧
              (List.ofFn f₂).take ν.length = ν ∧
              (List.ofFn f₁).drop μ.length = (List.ofFn f₂).drop ν.length) :=
            fun hc ↦ h1 hc.1
          rw [ite_eq_right h1, ite_eq_right hcond]
          simp
      simp_rw [hentry]
      by_cases hlen_eq : l₁.val + ν.length = l₂.val + μ.length
      · rw [ite_eq_left hlen_eq]
        have hr_eq : K + l₁.val - μ.length = K + l₂.val - ν.length := by omega
        -- Reindex `f₁` via `appendWordFn μ hμ1` over `τ : Fin (K + l₁.val - μ.length) → Fin n`.
        let r := K + l₁.val - μ.length
        have hsum_f₂ : ∀ f₁ : Fin (K + l₁.val) → Fin n,
            (∑ f₂ : Fin (K + l₂.val) → Fin n,
              (if (List.ofFn f₁).take μ.length = μ ∧ (List.ofFn f₂).take ν.length = ν ∧
                  (List.ofFn f₁).drop μ.length = (List.ofFn f₂).drop ν.length then (1 : ℂ)
               else 0) •
                (CuntzAlgebra.wordIso n (List.ofFn f₁) *
                  star (CuntzAlgebra.wordIso n (List.ofFn f₂)))) =
              if (List.ofFn f₁).take μ.length = μ then
                CuntzAlgebra.wordIso n (List.ofFn f₁) *
                  star (CuntzAlgebra.wordIso n (ν ++ (List.ofFn f₁).drop μ.length))
              else 0 := by
          intro f₁
          by_cases hf₁ : (List.ofFn f₁).take μ.length = μ
          · rw [ite_eq_left hf₁]
            let τ_list := (List.ofFn f₁).drop μ.length
            have hτ_len : τ_list.length = K + l₂.val - ν.length := by
              simp [τ_list]; omega
            let f₂₀ : Fin (K + l₂.val) → Fin n :=
              appendWordFn ν hν2 (fun j ↦ τ_list[j.val]'(by omega))
            have hf₂₀_list : List.ofFn f₂₀ = ν ++ τ_list := by
              rw [ofFn_appendWordFn]
              congr 1
              apply List.ext_getElem
              · simp [hτ_len]
              · intro j hj1 hj2; simp
            have huniq_f₂ : ∀ f₂ : Fin (K + l₂.val) → Fin n,
                ((List.ofFn f₁).take μ.length = μ ∧ (List.ofFn f₂).take ν.length = ν ∧
                    (List.ofFn f₁).drop μ.length = (List.ofFn f₂).drop ν.length) ↔
                  f₂ = f₂₀ := by
              intro f₂
              constructor
              · rintro ⟨_, htake, hdrop⟩
                apply List.ofFn_injective
                rw [hf₂₀_list, ← List.take_append_drop ν.length (List.ofFn f₂), htake, ← hdrop]
              · rintro rfl
                refine ⟨hf₁, ?_, ?_⟩
                · rw [hf₂₀_list, List.take_append_of_le_length (le_refl _), List.take_length]
                · rw [hf₂₀_list, List.drop_append_of_le_length (le_refl _), List.drop_length,
                    List.nil_append]
            simp_rw [huniq_f₂]
            have hite : ∀ f₂ : Fin (K + l₂.val) → Fin n,
                (if f₂ = f₂₀ then (1 : ℂ) else 0) •
                    (CuntzAlgebra.wordIso n (List.ofFn f₁) *
                      star (CuntzAlgebra.wordIso n (List.ofFn f₂))) =
                  if f₂ = f₂₀ then
                    CuntzAlgebra.wordIso n (List.ofFn f₁) *
                      star (CuntzAlgebra.wordIso n (List.ofFn f₂₀))
                  else 0 := fun f₂ ↦ by
              by_cases h : f₂ = f₂₀ <;> simp [h]
            simp_rw [hite]
            simp [hf₂₀_list, τ_list]
          · rw [ite_eq_right hf₁]
            refine Finset.sum_eq_zero fun f₂ _ ↦ ?_
            have hnot : ¬ ((List.ofFn f₁).take μ.length = μ ∧ (List.ofFn f₂).take ν.length = ν ∧
                (List.ofFn f₁).drop μ.length = (List.ofFn f₂).drop ν.length) :=
              fun hc ↦ hf₁ hc.1
            simp [hnot]
        simp_rw [hsum_f₂]
        -- Now sum over `f₁` with `(List.ofFn f₁).take μ.length = μ`, parameterized by
        -- `τ : Fin r → Fin n` via `appendWordFn μ hμ1`.
        let emb : (Fin r → Fin n) ↪ (Fin (K + l₁.val) → Fin n) :=
          ⟨appendWordFn μ hμ1, appendWordFn_injective μ hμ1⟩
        have hfilter_eq :
            (Finset.univ.filter fun f₁ : Fin (K + l₁.val) → Fin n ↦
              (List.ofFn f₁).take μ.length = μ) =
              Finset.univ.map emb := by
          ext f₁
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hf₁
            exact ⟨fun j ↦ f₁ ⟨μ.length + j.val, by omega⟩,
              eq_appendWordFn_of_take_eq μ hμ1 hf₁⟩
          · rintro ⟨τ, rfl⟩
            rw [ofFn_appendWordFn, List.take_append_of_le_length (le_refl _), List.take_length]
        rw [← Finset.sum_filter, hfilter_eq, Finset.sum_map]
        have hterm_τ : ∀ τ : Fin r → Fin n,
            CuntzAlgebra.wordIso n (List.ofFn (emb τ)) *
                star (CuntzAlgebra.wordIso n (ν ++ (List.ofFn (emb τ)).drop μ.length)) =
              CuntzAlgebra.wordIso n μ *
                (CuntzAlgebra.wordIso n (List.ofFn τ) *
                  star (CuntzAlgebra.wordIso n (List.ofFn τ))) *
                star (CuntzAlgebra.wordIso n ν) := by
          intro τ
          have hemb : List.ofFn (emb τ) = μ ++ List.ofFn τ := ofFn_appendWordFn μ hμ1 τ
          have hdrop : (μ ++ List.ofFn τ).drop μ.length = List.ofFn τ := by
            rw [List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append]
          rw [hemb, hdrop]
          simp [CuntzAlgebra.wordIso_append, mul_assoc]
        rw [Finset.sum_congr rfl fun τ _ ↦ hterm_τ τ, ← Finset.sum_mul, ← Finset.mul_sum,
          CuntzAlgebra.sum_wordIso_ofFn_mul_star n r, mul_one]
      · rw [ite_eq_right hlen_eq]
        refine Finset.sum_eq_zero fun f₁ _ ↦ Finset.sum_eq_zero fun f₂ _ ↦ ?_
        have hnot : ¬ ((List.ofFn f₁).take μ.length = μ ∧ (List.ofFn f₂).take ν.length = ν ∧
            (List.ofFn f₁).drop μ.length = (List.ofFn f₂).drop ν.length) := by
          rintro ⟨_, _, hdrop⟩
          have hlen_d := congrArg List.length hdrop
          simp only [List.length_drop, List.length_ofFn] at hlen_d
          omega
        simp [hnot]
    simp_rw [hblock]
    -- Count the pairs `(l₁, l₂) ∈ Fin L_len × Fin L_len` with `l₁ + |ν| = l₂ + |μ|`.
    let goodL₁ : Finset (Fin L_len) :=
      Finset.univ.filter fun l₁ : Fin L_len ↦
        ∃ l₂ : Fin L_len, l₁.val + ν.length = l₂.val + μ.length
    have hinner_l₂ : ∀ l₁ : Fin L_len,
        (∑ l₂ : Fin L_len, if l₁.val + ν.length = l₂.val + μ.length then x₀ else 0) =
          if l₁ ∈ goodL₁ then x₀ else 0 := by
      intro l₁
      by_cases hl₁ : l₁ ∈ goodL₁
      · rw [ite_eq_left hl₁]
        obtain ⟨l₂₀, hl₂₀⟩ := (Finset.mem_filter.mp hl₁).2
        have heq_iff : ∀ l₂ : Fin L_len,
            (l₁.val + ν.length = l₂.val + μ.length) ↔ l₂ = l₂₀ := fun l₂ ↦
          ⟨fun h ↦ Fin.ext (by omega), fun h ↦ h ▸ hl₂₀⟩
        simp_rw [heq_iff]
        simp
      · rw [ite_eq_right hl₁]
        refine Finset.sum_eq_zero fun l₂ _ ↦ ?_
        have hne : l₁.val + ν.length ≠ l₂.val + μ.length :=
          fun h ↦ hl₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l₂, h⟩)
        simp [hne]
    simp_rw [hinner_l₂, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const]
    have hnsmul : goodL₁.card • x₀ = (goodL₁.card : ℂ) • x₀ :=
      (Nat.cast_smul_eq_nsmul ℂ goodL₁.card x₀).symm
    -- Let's bound `L_len - goodL₁.card ≤ K`:
    have hbad_le : L_len - goodL₁.card ≤ K := by
      have hcard_compl : L_len - goodL₁.card = (Finset.univ \ goodL₁).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rw [hcard_compl]
      by_cases hcmp : μ.length ≤ ν.length
      · -- Every `l₁` with `l₁.val + (ν.length - μ.length) < L_len` is in `goodL₁`,
        -- so `univ \ goodL₁` has at most `ν.length - μ.length ≤ K` elements.
        let badBound : Finset (Fin L_len) :=
          Finset.univ.filter fun l₁ : Fin L_len ↦ L_len ≤ l₁.val + (ν.length - μ.length)
        have hsub : Finset.univ \ goodL₁ ⊆ badBound := by
          intro l₁ hl₁
          have hnot : l₁ ∉ goodL₁ := (Finset.mem_sdiff.mp hl₁).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hlt
          push Not at hlt
          exact hnot (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨l₁.val + (ν.length - μ.length), hlt⟩, by dsimp; omega⟩)
        have hcard_bad : badBound.card ≤ K := by
          let toFinK : {l₁ : Fin L_len // l₁ ∈ badBound} → Fin K := fun ⟨l₁, hl₁⟩ ↦
            ⟨L_len - 1 - l₁.val, by
              have h1 := (Finset.mem_filter.mp hl₁).2
              have h2 := l₁.isLt
              omega⟩
          have hinj : Function.Injective toFinK := by
            rintro ⟨a, _⟩ ⟨b, _⟩ h
            have hv : L₀ - a.val = L₀ - b.val := congrArg Fin.val h
            have ha_lt : a.val < L₀ + 1 := a.isLt
            have hb_lt : b.val < L₀ + 1 := b.isLt
            have hab : a.val = b.val := by omega
            exact Subtype.ext (Fin.ext hab)
          simpa using Fintype.card_le_of_injective toFinK hinj
        exact (Finset.card_le_card hsub).trans hcard_bad
      · -- `ν.length < μ.length`: every `l₁` with `μ.length - ν.length ≤ l₁.val` is in `goodL₁`.
        let badBound : Finset (Fin L_len) :=
          Finset.univ.filter fun l₁ : Fin L_len ↦ l₁.val < μ.length - ν.length
        have hsub : Finset.univ \ goodL₁ ⊆ badBound := by
          intro l₁ hl₁
          have hnot : l₁ ∉ goodL₁ := (Finset.mem_sdiff.mp hl₁).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hge
          push Not at hge
          exact hnot (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨l₁.val - (μ.length - ν.length), by have := l₁.isLt; omega⟩,
              by dsimp; omega⟩)
        have hcard_bad : badBound.card ≤ K := by
          let toFinK : {l₁ : Fin L_len // l₁ ∈ badBound} → Fin K := fun ⟨l₁, hl₁⟩ ↦
            ⟨l₁.val, by
              have h1 := (Finset.mem_filter.mp hl₁).2
              omega⟩
          have hinj : Function.Injective toFinK := by
            rintro ⟨a, ha⟩ ⟨b, hb⟩ h
            have hv : (toFinK ⟨a, ha⟩).val = (toFinK ⟨b, hb⟩).val := congrArg Fin.val h
            exact Subtype.ext (Fin.ext hv)
          simpa using Fintype.card_le_of_injective toFinK hinj
        exact (Finset.card_le_card hsub).trans hcard_bad
    have hcard_le : goodL₁.card ≤ L_len := by
      simpa using Finset.card_le_univ goodL₁
    have hx₀_norm : ‖x₀‖ ≤ 1 := by
      calc
        ‖CuntzAlgebra.wordIso n μ * star (CuntzAlgebra.wordIso n ν)‖
            ≤ ‖CuntzAlgebra.wordIso n μ‖ * ‖star (CuntzAlgebra.wordIso n ν)‖ := norm_mul_le _ _
        _ = ‖CuntzAlgebra.wordIso n μ‖ * ‖CuntzAlgebra.wordIso n ν‖ := by rw [norm_star]
        _ ≤ 1 * 1 := mul_le_mul (CuntzAlgebra.norm_wordIso_le_one μ)
            (CuntzAlgebra.norm_wordIso_le_one ν) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc
      ‖((L_len : ℂ)⁻¹) • (goodL₁.card • x₀) - x₀‖
          = ‖(((L_len : ℂ)⁻¹ * (goodL₁.card : ℂ) - 1) : ℂ) • x₀‖ := by
            rw [hnsmul, smul_smul, sub_smul, one_smul]
      _ = ‖((L_len : ℂ)⁻¹ * (goodL₁.card : ℂ) - 1 : ℂ)‖ * ‖x₀‖ := norm_smul _ _
      _ ≤ ‖((L_len : ℂ)⁻¹ * (goodL₁.card : ℂ) - 1 : ℂ)‖ * 1 :=
        mul_le_mul_of_nonneg_left hx₀_norm (norm_nonneg _)
      _ = ((L_len - goodL₁.card : ℕ) : ℝ) / (L_len : ℝ) := by
        rw [mul_one]
        have hsub_c : ((L_len : ℂ)⁻¹ * (goodL₁.card : ℂ) - 1 : ℂ) =
            -(((((L_len - goodL₁.card : ℕ) : ℝ) / (L_len : ℝ) : ℝ) : ℂ)) := by
          have hcast_sub : ((L_len - goodL₁.card : ℕ) : ℝ) = (L_len : ℝ) - (goodL₁.card : ℝ) :=
            Nat.cast_sub hcard_le
          rw [hcast_sub]
          push_cast
          field_simp [hL_ne]
          ring
        rw [hsub_c, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hL_real_pos.le)]
      _ ≤ (K : ℝ) / (L_len : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hbad_le) hL_real_pos.le
  -- Step 7: Combine monomial approximation, linearity, and UCP contractivity for every `a ∈ F`.
  refine ⟨m, ψ, η, hψ_ucp, hη_ucp, fun a ha ↦ ?_⟩
  let x := CuntzAlgebra.evalCuntzTerms n (chooseL a)
  have hlist_err : ∀ (L : List (ℂ × List (Fin n) × List (Fin n))),
      (∀ t ∈ L, t.2.1.length ≤ K ∧ t.2.2.length ≤ K) →
        ‖η (ψ (CuntzAlgebra.evalCuntzTerms n L)) - CuntzAlgebra.evalCuntzTerms n L‖ ≤
          ((K : ℝ) / (L_len : ℝ)) * coeffSum L := by
    intro L
    induction L with
    | nil =>
      intro _
      simp [coeffSum]
    | cons t tl ih =>
      intro hL
      have ht := hL t List.mem_cons_self
      have htl : ∀ s ∈ tl, s.2.1.length ≤ K ∧ s.2.2.length ≤ K :=
        fun s hs ↦ hL s (List.mem_cons_of_mem t hs)
      simp only [CuntzAlgebra.evalCuntzTerms_cons, map_add, coeffSum]
      have hsplit :
          (η (ψ (t.1 • (CuntzAlgebra.wordIso n t.2.1 * star (CuntzAlgebra.wordIso n t.2.2)))) +
              η (ψ (CuntzAlgebra.evalCuntzTerms n tl))) -
            (t.1 • (CuntzAlgebra.wordIso n t.2.1 * star (CuntzAlgebra.wordIso n t.2.2)) +
              CuntzAlgebra.evalCuntzTerms n tl) =
            t.1 • (η (ψ (CuntzAlgebra.wordIso n t.2.1 * star (CuntzAlgebra.wordIso n t.2.2))) -
              CuntzAlgebra.wordIso n t.2.1 * star (CuntzAlgebra.wordIso n t.2.2)) +
              (η (ψ (CuntzAlgebra.evalCuntzTerms n tl)) - CuntzAlgebra.evalCuntzTerms n tl) := by
        simp only [map_smul, smul_sub]
        abel
      rw [hsplit]
      calc
        ‖t.1 • (η (ψ (CuntzAlgebra.wordIso n t.2.1 * star (CuntzAlgebra.wordIso n t.2.2))) -
              CuntzAlgebra.wordIso n t.2.1 * star (CuntzAlgebra.wordIso n t.2.2)) +
            (η (ψ (CuntzAlgebra.evalCuntzTerms n tl)) - CuntzAlgebra.evalCuntzTerms n tl)‖
            ≤ ‖t.1‖ *
                ‖η (ψ (CuntzAlgebra.wordIso n t.2.1 * star (CuntzAlgebra.wordIso n t.2.2))) -
                  CuntzAlgebra.wordIso n t.2.1 * star (CuntzAlgebra.wordIso n t.2.2)‖ +
                ‖η (ψ (CuntzAlgebra.evalCuntzTerms n tl)) -
                  CuntzAlgebra.evalCuntzTerms n tl‖ := by
              rw [← norm_smul]
              exact norm_add_le _ _
        _ ≤ ‖t.1‖ * ((K : ℝ) / (L_len : ℝ)) +
              ((K : ℝ) / (L_len : ℝ)) * coeffSum tl :=
          add_le_add (mul_le_mul_of_nonneg_left (hmonom t.2.1 t.2.2 ht.1 ht.2) (norm_nonneg _))
            (ih htl)
        _ = ((K : ℝ) / (L_len : ℝ)) * (‖t.1‖ + coeffSum tl) := by ring
  have hx_err : ‖η (ψ x) - x‖ < ε / 3 := by
    have hle1 : ‖η (ψ x) - x‖ ≤ ((K : ℝ) / (L_len : ℝ)) * coeffSum (chooseL a) :=
      hlist_err (chooseL a) fun t ht ↦ hK_len ha ht
    have hcoeff_le_B : coeffSum (chooseL a) ≤ B :=
      Finset.single_le_sum (fun b _ ↦ hcoeffSum_nonneg (chooseL b)) ha
    have hle2 : ((K : ℝ) / (L_len : ℝ)) * coeffSum (chooseL a) ≤
        ((K : ℝ) / (L_len : ℝ)) * B :=
      mul_le_mul_of_nonneg_left hcoeff_le_B (div_nonneg (Nat.cast_nonneg K) hL_real_pos.le)
    have hlt3 : ((K : ℝ) / (L_len : ℝ)) * B < ε / 3 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hL_real_pos]
      have hL₀' : 3 * (K : ℝ) * (B + 1) < (L₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hL₀
      have hL_cast : (L_len : ℝ) = (L₀ : ℝ) + 1 := Nat.cast_succ L₀
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith
    exact (hle1.trans hle2).trans_lt hlt3
  have hcomp_ucp : IsUCPMap (η.comp ψ) := hη_ucp.comp hψ_ucp
  have hdiff_norm : ‖η (ψ (a - x))‖ ≤ ‖a - x‖ := hcomp_ucp.norm_apply_le (a - x)
  have hdecomp : η (ψ a) - a = η (ψ (a - x)) + (η (ψ x) - x) - (a - x) := by
    simp only [map_sub]
    abel
  change ‖η (ψ a) - a‖ < ε
  rw [hdecomp]
  calc
    ‖η (ψ (a - x)) + (η (ψ x) - x) - (a - x)‖
        ≤ ‖η (ψ (a - x)) + (η (ψ x) - x)‖ + ‖a - x‖ := norm_sub_le _ _
    _ ≤ ‖η (ψ (a - x))‖ + ‖η (ψ x) - x‖ + ‖a - x‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖a - x‖ + ‖η (ψ x) - x‖ + ‖a - x‖ :=
      add_le_add (add_le_add hdiff_norm le_rfl) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 :=
      add_lt_add (add_lt_add (hchooseL a) hx_err) (hchooseL a)
    _ = ε := by ring

/-- The Cuntz C*-algebra `𝒪_n` (`CuntzAlgebra n`) is exact whenever `2 ≤ n`. -/
theorem isExactCStarAlgebra_cuntzAlgebra {n : ℕ} (hn : 2 ≤ n) :
    IsExactCStarAlgebra (CuntzAlgebra n) :=
  (isNuclearCStarAlgebra_cuntzAlgebra hn).isExactCStarAlgebra

-- Non-degenerate witness verification on `CuntzAlgebra 2`.
private example : IsExactCStarAlgebra (CuntzAlgebra 2) :=
  isExactCStarAlgebra_cuntzAlgebra (by decide)

end CuntzNuclearity

end PaperLib.CStarAlgebra
