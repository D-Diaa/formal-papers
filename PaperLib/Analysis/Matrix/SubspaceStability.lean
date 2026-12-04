/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.Topology.Instances.Matrix

/-!
# Subspace Matrix Stability, Lyapunov Diagonal Stability, and D-Stability

This module develops reusable finite-dimensional matrix stability, Lyapunov diagonal stability, and
multiplicative `D`-stability theory on a linear subspace `S : Submodule ℝ (ι → ℝ)` for square real
matrices `A : Matrix ι ι ℝ`:

1. **Subspace range containment and restricted endomorphism**:
   `PaperLib.Matrix.MapsIntoSubspace` (`LinearMap.range A.mulVecLin ≤ S`), algebraic closure under
   right multiplication, scalar multiplication, and addition, the restricted linear endomorphism
   `PaperLib.Matrix.restrictToSubspace`, and the exact characteristic-polynomial factorization
   `A.charpoly = (restrictToSubspace hA).charpoly * X ^ (Fintype.card ι - Module.finrank ℝ S)`
   (`PaperLib.Matrix.charpoly_eq_restrictToSubspace_charpoly_mul_pow`) together with divisibility
   (`PaperLib.Matrix.restrictToSubspace_charpoly_dvd`).
2. **Subspace stability, semistability, and complex eigenpair characterizations**:
   `PaperLib.Matrix.IsStableOn` and `PaperLib.Matrix.IsSemistableOn`, specialization to `⊥`
   (`A = 0`) and `⊤` (`Matrix.IsHurwitzStable`), positive-scalar invariance, complexified subspace
   membership `PaperLib.Matrix.InComplexSubspace`, equivalence with complex eigenpairs lying in
   `S + i S` (`PaperLib.Matrix.isStableOn_iff_forall_eigenvector`,
   `PaperLib.Matrix.isSemistableOn_iff_forall_eigenvector`), equivalence of subspace semistability
   with full-matrix characteristic-polynomial root nonpositivity
   (`PaperLib.Matrix.isSemistableOn_iff_charpoly`), and nonzero kernel obstruction to subspace
   stability (`PaperLib.Matrix.not_isStableOn_of_exists_mem_ne_zero_mulVec_eq_zero`).
3. **Positive diagonal matrices, diagonal stability, and `D`-stability on `S`**:
   `PaperLib.Matrix.IsPosDiagMatrix`, `PaperLib.Matrix.IsDiagStableOn`,
   `PaperLib.Matrix.IsDiagSemistableOn`, `PaperLib.Matrix.IsWeakDiagSemistableOn`,
   `PaperLib.Matrix.IsDStableOn`, `PaperLib.Matrix.IsDSemistableOn`,
   `PaperLib.Matrix.IsDiagDStableOn`, `PaperLib.Matrix.IsDiagDSemistableOn`, and
   `PaperLib.Matrix.IsWeakDiagDSemistableOn`, together with unfolded `P * A * D + D * Aᵀ * P`
   characterizations (`PaperLib.Matrix.isDiagDStableOn_iff_forall_posDiag`,
   `PaperLib.Matrix.isDiagDSemistableOn_iff_forall_posDiag`).
4. **Lyapunov implications and limit closure theorems**:
   diagonal stability and semistability imply spectral stability and semistability on `S`
   (`PaperLib.Matrix.IsDiagStableOn.isStableOn`,
   `PaperLib.Matrix.IsDiagSemistableOn.isSemistableOn`, and their `D`-stability counterparts),
   sequential closure of semistability under matrix convergence via Hurwitz's theorem
   (`PaperLib.Matrix.isSemistableOn_of_tendsto`), and sequential degradation of diagonal
   stability to weak diagonal semistability via simplex compactness
   (`PaperLib.Matrix.isWeakDiagSemistableOn_of_tendsto_isDiagStableOn`).
5. **Concrete `2 × 2` witnesses**:
   diagonal `D`-stability and diagonal stability of `Matrix.of ![![-1, 1], ![0, -1]]`, and the
   nilpotent Jordan block `PaperLib.Matrix.jordanNilpotentTwo = Matrix.of ![![0, 1], ![0, 0]]` as a
   limit of diagonally stable matrices that is semistable and weakly diagonally semistable on `⊤`
   yet not diagonally semistable on `⊤`.

## Main definitions

* `PaperLib.Matrix.MapsIntoSubspace`: range containment `LinearMap.range A.mulVecLin ≤ S`.
* `PaperLib.Matrix.restrictToSubspace`: restricted endomorphism `S →ₗ[ℝ] S`.
* `PaperLib.Matrix.InComplexSubspace`: membership in the complexification `S + i S`.
* `PaperLib.Matrix.IsStableOn`, `PaperLib.Matrix.IsSemistableOn`: spectral stability and
  semistability on `S`.
* `PaperLib.Matrix.IsPosDiagMatrix`: positive diagonal matrices `Matrix.diagonal d` with `0 < d i`.
* `PaperLib.Matrix.IsDiagStableOn`, `PaperLib.Matrix.IsDiagSemistableOn`,
  `PaperLib.Matrix.IsWeakDiagSemistableOn`: Lyapunov diagonal stability, diagonal semistability,
  and weak diagonal semistability on `S`.
* `PaperLib.Matrix.IsDStableOn`, `PaperLib.Matrix.IsDSemistableOn`,
  `PaperLib.Matrix.IsDiagDStableOn`, `PaperLib.Matrix.IsDiagDSemistableOn`,
  `PaperLib.Matrix.IsWeakDiagDSemistableOn`: multiplicative `D`-stability classes on `S`.
* `PaperLib.Matrix.jordanNilpotentTwo`: the `2 × 2` nilpotent Jordan block
  `Matrix.of ![![0, 1], ![0, 0]]`.

## Main results

* `PaperLib.Matrix.charpoly_eq_restrictToSubspace_charpoly_mul_pow`,
  `PaperLib.Matrix.restrictToSubspace_charpoly_dvd`: exact characteristic-polynomial factorization
  on `S`.
* `PaperLib.Matrix.isStableOn_bot_iff`, `PaperLib.Matrix.isStableOn_top_iff_isHurwitzStable`,
  `PaperLib.Matrix.isStableOn_smul_iff`, `PaperLib.Matrix.isStableOn_iff_forall_eigenvector`,
  `PaperLib.Matrix.isSemistableOn_iff_forall_eigenvector`,
  `PaperLib.Matrix.isSemistableOn_iff_charpoly`,
  `PaperLib.Matrix.not_isStableOn_of_exists_mem_ne_zero_mulVec_eq_zero`: spectral criteria and
  kernel obstruction on `S`.
* `PaperLib.Matrix.isDiagDStableOn_iff_forall_posDiag`,
  `PaperLib.Matrix.isDiagDSemistableOn_iff_forall_posDiag`: unfolded `P * A * D + D * Aᵀ * P`
  characterizations.
* `PaperLib.Matrix.IsDiagStableOn.isStableOn`, `PaperLib.Matrix.IsDiagSemistableOn.isSemistableOn`,
  `PaperLib.Matrix.IsDiagDStableOn.isDStableOn`,
  `PaperLib.Matrix.IsDiagDSemistableOn.isDSemistableOn`,
  `PaperLib.Matrix.IsDiagSemistableOn.isWeakDiagSemistableOn`: Lyapunov implications on `S`.
* `PaperLib.Matrix.isSemistableOn_of_tendsto`,
  `PaperLib.Matrix.isWeakDiagSemistableOn_of_tendsto_isDiagStableOn`: limit closure and sequential
  degradation theorems.
* `PaperLib.Matrix.isDiagDStableOn_fin_two_upperTriangular`,
  `PaperLib.Matrix.isDiagStableOn_fin_two_upperTriangular`,
  `PaperLib.Matrix.isDiagStableOn_shiftedJordanTwo`,
  `PaperLib.Matrix.tendsto_shiftedJordanTwo_jordanNilpotentTwo`,
  `PaperLib.Matrix.isWeakDiagSemistableOn_jordanNilpotentTwo`,
  `PaperLib.Matrix.isSemistableOn_jordanNilpotentTwo`,
  `PaperLib.Matrix.not_isDiagSemistableOn_jordanNilpotentTwo`: concrete `Fin 2` witnesses.

## References

* G. P. Barker, A. Berman, and R. J. Plemmons, *Positive diagonal solutions to the Lyapunov
  equations*, Linear and Multilinear Algebra **5** (1978), no. 4, 249–256,
  `doi:10.1080/03081087808817203`.
* M. Feinberg, *Chemical reaction network structure and the stability of complex isothermal
  reactors - I. The deficiency zero and deficiency one theorems*, Chemical Engineering Science
  **42** (1987), no. 10, 2229–2268, `doi:10.1016/0009-2509(87)80099-4`.
* M. Feinberg, *Foundations of Chemical Reaction Network Theory*, Springer, 2019,
  `doi:10.1007/978-3-030-03858-8`.
* Å. Björck, *Numerical Methods for Least Squares Problems*, SIAM, Philadelphia, PA, 1996,
  `doi:10.1137/1.9781611971484`.
-/

public section

open Filter Polynomial
open _root_.Matrix (isHurwitzStable_iff)
open scoped Matrix Topology

namespace PaperLib.Matrix

/-! ### Subspace Range Containment and Restricted Endomorphism -/

section SubspaceRestriction

variable {ι : Type*} [Fintype ι]

/-- A real square matrix `A : Matrix ι ι ℝ` **maps into** a linear subspace
`S : Submodule ℝ (ι → ℝ)` if its column-space image `LinearMap.range A.mulVecLin` is contained in
`S`. -/
@[expose] def MapsIntoSubspace (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) : Prop :=
  LinearMap.range A.mulVecLin ≤ S

/-- Definitional unfolding of `PaperLib.Matrix.MapsIntoSubspace`. -/
theorem mapsIntoSubspace_def (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) :
    MapsIntoSubspace S A = (LinearMap.range A.mulVecLin ≤ S) := rfl

@[grind =]
theorem mapsIntoSubspace_iff {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ} :
    MapsIntoSubspace S A ↔ ∀ x : ι → ℝ, A *ᵥ x ∈ S :=
  ⟨fun h x ↦ h ⟨x, rfl⟩, fun h _ ⟨x, hx⟩ ↦ hx ▸ h x⟩

/-- Every matrix-vector product `A *ᵥ x` belongs to `S` when `MapsIntoSubspace S A`. -/
theorem MapsIntoSubspace.mulVec_mem {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ}
    (hA : MapsIntoSubspace S A) (x : ι → ℝ) : A *ᵥ x ∈ S :=
  mapsIntoSubspace_iff.1 hA x

/-- Right multiplication by any square matrix preserves `PaperLib.Matrix.MapsIntoSubspace`. -/
theorem MapsIntoSubspace.mul_right {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ}
    (hA : MapsIntoSubspace S A) (B : Matrix ι ι ℝ) : MapsIntoSubspace S (A * B) :=
  mapsIntoSubspace_iff.2 fun x ↦ by
    rw [← Matrix.mulVec_mulVec]
    exact hA.mulVec_mem (B *ᵥ x)

/-- Real scalar multiplication preserves `PaperLib.Matrix.MapsIntoSubspace`. -/
theorem MapsIntoSubspace.smul {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ}
    (hA : MapsIntoSubspace S A) (c : ℝ) : MapsIntoSubspace S (c • A) :=
  mapsIntoSubspace_iff.2 fun x ↦ by
    rw [Matrix.smul_mulVec]
    exact S.smul_mem c (hA.mulVec_mem x)

/-- Addition of matrices preserves `PaperLib.Matrix.MapsIntoSubspace`. -/
theorem MapsIntoSubspace.add {S : Submodule ℝ (ι → ℝ)} {A B : Matrix ι ι ℝ}
    (hA : MapsIntoSubspace S A) (hB : MapsIntoSubspace S B) : MapsIntoSubspace S (A + B) :=
  mapsIntoSubspace_iff.2 fun x ↦ by
    rw [Matrix.add_mulVec]
    exact S.add_mem (hA.mulVec_mem x) (hB.mulVec_mem x)

/-- The zero matrix maps into every submodule `S`. -/
theorem mapsIntoSubspace_zero (S : Submodule ℝ (ι → ℝ)) :
    MapsIntoSubspace S (0 : Matrix ι ι ℝ) :=
  mapsIntoSubspace_iff.2 fun _ ↦ by simp

/-- Every square matrix maps into the top submodule `⊤`. -/
theorem mapsIntoSubspace_top (A : Matrix ι ι ℝ) : MapsIntoSubspace ⊤ A :=
  le_top

/-- The `ℝ`-linear endomorphism of `S` induced by restricting `A.mulVecLin` when
`MapsIntoSubspace S A`. -/
@[expose] def restrictToSubspace {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ}
    (hA : MapsIntoSubspace S A) : S →ₗ[ℝ] S where
  toFun x := ⟨A *ᵥ x.1, hA (LinearMap.mem_range_self A.mulVecLin x.1)⟩
  map_add' x y := Subtype.ext (Matrix.mulVec_add A x.1 y.1)
  map_smul' c x := Subtype.ext (Matrix.mulVec_smul A c x.1)

/-- Definitional unfolding of `PaperLib.Matrix.restrictToSubspace`. -/
theorem restrictToSubspace_def {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ}
    (hA : MapsIntoSubspace S A) :
    restrictToSubspace hA =
      { toFun := fun x ↦ ⟨A *ᵥ x.1, hA (LinearMap.mem_range_self A.mulVecLin x.1)⟩
        map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add A x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (Matrix.mulVec_smul A c x.1) } := rfl

@[simp, grind =]
theorem coe_restrictToSubspace_apply {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ}
    (hA : MapsIntoSubspace S A) (x : S) :
    ((restrictToSubspace hA x : S) : ι → ℝ) = A *ᵥ (x : ι → ℝ) := rfl

end SubspaceRestriction

section SubspaceCharpoly

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma charpoly_mulVecLin_eq (A : Matrix ι ι ℝ) :
    A.mulVecLin.charpoly = A.charpoly := by
  let b := Pi.basisFun ℝ ι
  rw [← LinearMap.charpoly_toMatrix A.mulVecLin b]
  congr 1
  ext i j
  simp [b]

private lemma charpoly_zero_linearMap (V : Type*) [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] :
    (0 : V →ₗ[ℝ] V).charpoly = Polynomial.X ^ Module.finrank ℝ V := by
  let b := Module.finBasis ℝ V
  rw [← LinearMap.charpoly_toMatrix (0 : V →ₗ[ℝ] V) b, map_zero]
  simp [Matrix.charpoly, Matrix.det_diagonal]

/-- **Characteristic-polynomial factorization on a range-containing subspace.** When
`MapsIntoSubspace S A`, `A.charpoly` equals the characteristic polynomial of the restricted
endomorphism `restrictToSubspace hA : S →ₗ[ℝ] S` multiplied by
`X ^ (Fintype.card ι - Module.finrank ℝ S)`. -/
theorem charpoly_eq_restrictToSubspace_charpoly_mul_pow {S : Submodule ℝ (ι → ℝ)}
    {A : Matrix ι ι ℝ} (hA : MapsIntoSubspace S A) :
    A.charpoly =
      (restrictToSubspace hA).charpoly *
        Polynomial.X ^ (Fintype.card ι - Module.finrank ℝ S) := by
  have hf : S ≤ S.comap A.mulVecLin := fun x _ ↦ hA.mulVec_mem x
  have hrestr : A.mulVecLin.restrict hf = restrictToSubspace hA := by
    ext x
    rfl
  have hmapQ : S.mapQ S A.mulVecLin hf = 0 := by
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
    rw [S.mapQ_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact hA.mulVec_mem x
  have hdim : Module.finrank ℝ ((ι → ℝ) ⧸ S) = Fintype.card ι - Module.finrank ℝ S := by
    have hadd := Submodule.finrank_quotient_add_finrank S
    rw [Module.finrank_pi (R := ℝ)] at hadd
    omega
  rw [← charpoly_mulVecLin_eq A,
    LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ S A.mulVecLin hf,
    hrestr, hmapQ, charpoly_zero_linearMap, hdim]

/-- The characteristic polynomial of `restrictToSubspace hA` divides `A.charpoly`. -/
theorem restrictToSubspace_charpoly_dvd {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ}
    (hA : MapsIntoSubspace S A) :
    (restrictToSubspace hA).charpoly ∣ A.charpoly :=
  ⟨Polynomial.X ^ (Fintype.card ι - Module.finrank ℝ S),
    charpoly_eq_restrictToSubspace_charpoly_mul_pow hA⟩

end SubspaceCharpoly

/-! ### Subspace Stability, Semistability, and Complex Eigenpair Characterizations -/

section ComplexSubspace

variable {ι : Type*}

/-- A complex vector `v : ι → ℂ` lies in the complexification `S + i S` of a real submodule
`S : Submodule ℝ (ι → ℝ)` if both its real part and imaginary part belong to `S`. -/
@[expose] def InComplexSubspace (S : Submodule ℝ (ι → ℝ)) (v : ι → ℂ) : Prop :=
  (fun i ↦ (v i).re) ∈ S ∧ (fun i ↦ (v i).im) ∈ S

/-- Definitional unfolding of `PaperLib.Matrix.InComplexSubspace`. -/
theorem inComplexSubspace_def (S : Submodule ℝ (ι → ℝ)) (v : ι → ℂ) :
    InComplexSubspace S v = ((fun i ↦ (v i).re) ∈ S ∧ (fun i ↦ (v i).im) ∈ S) := rfl

@[grind =]
theorem inComplexSubspace_iff {S : Submodule ℝ (ι → ℝ)} {v : ι → ℂ} :
    InComplexSubspace S v ↔ (fun i ↦ (v i).re) ∈ S ∧ (fun i ↦ (v i).im) ∈ S := Iff.rfl

end ComplexSubspace

section SubspaceStability

variable {ι : Type*} [Fintype ι]

/-- A real square matrix `A : Matrix ι ι ℝ` is **stable on** a linear subspace
`S : Submodule ℝ (ι → ℝ)` if `A` maps into `S` and every complex root of the characteristic
polynomial of `restrictToSubspace hA` has strictly negative real part. -/
@[expose] def IsStableOn (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) : Prop :=
  ∃ hA : MapsIntoSubspace S A,
    ∀ z : ℂ, Polynomial.aeval z (restrictToSubspace hA).charpoly = 0 → z.re < 0

/-- A real square matrix `A : Matrix ι ι ℝ` is **semistable on** a linear subspace
`S : Submodule ℝ (ι → ℝ)` if `A` maps into `S` and every complex root of the characteristic
polynomial of `restrictToSubspace hA` has nonpositive real part. -/
@[expose] def IsSemistableOn (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) : Prop :=
  ∃ hA : MapsIntoSubspace S A,
    ∀ z : ℂ, Polynomial.aeval z (restrictToSubspace hA).charpoly = 0 → z.re ≤ 0

/-- Definitional unfolding of `PaperLib.Matrix.IsStableOn`. -/
theorem isStableOn_def (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) :
    IsStableOn S A =
      (∃ hA : MapsIntoSubspace S A,
        ∀ z : ℂ, Polynomial.aeval z (restrictToSubspace hA).charpoly = 0 → z.re < 0) := rfl

/-- Definitional unfolding of `PaperLib.Matrix.IsSemistableOn`. -/
theorem isSemistableOn_def (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) :
    IsSemistableOn S A =
      (∃ hA : MapsIntoSubspace S A,
        ∀ z : ℂ, Polynomial.aeval z (restrictToSubspace hA).charpoly = 0 → z.re ≤ 0) := rfl

@[grind =]
theorem isStableOn_iff {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ} :
    IsStableOn S A ↔
      ∃ hA : MapsIntoSubspace S A,
        ∀ z : ℂ, Polynomial.aeval z (restrictToSubspace hA).charpoly = 0 → z.re < 0 := Iff.rfl

@[grind =]
theorem isSemistableOn_iff {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ} :
    IsSemistableOn S A ↔
      ∃ hA : MapsIntoSubspace S A,
        ∀ z : ℂ, Polynomial.aeval z (restrictToSubspace hA).charpoly = 0 → z.re ≤ 0 := Iff.rfl

/-- Subspace stability implies `PaperLib.Matrix.MapsIntoSubspace`. -/
theorem IsStableOn.mapsIntoSubspace {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ}
    (h : IsStableOn S A) : MapsIntoSubspace S A :=
  h.1

/-- Subspace semistability implies `PaperLib.Matrix.MapsIntoSubspace`. -/
theorem IsSemistableOn.mapsIntoSubspace {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ}
    (h : IsSemistableOn S A) : MapsIntoSubspace S A :=
  h.1

/-- Every matrix stable on `S` is semistable on `S`. -/
theorem IsStableOn.isSemistableOn {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ}
    (h : IsStableOn S A) : IsSemistableOn S A :=
  ⟨h.1, fun z hz ↦ (h.2 z hz).le⟩

/-- A matrix is stable on the zero subspace `⊥` if and only if it is the zero matrix. -/
theorem isStableOn_bot_iff {A : Matrix ι ι ℝ} : IsStableOn ⊥ A ↔ A = 0 := by
  classical
  constructor
  · rintro ⟨hA, _⟩
    ext i j
    have hj : A *ᵥ Pi.single j (1 : ℝ) = 0 := (Submodule.mem_bot ℝ).1 (hA.mulVec_mem _)
    simpa using congrFun hj i
  · rintro rfl
    refine ⟨mapsIntoSubspace_zero ⊥, fun z hz ↦ ?_⟩
    let b := Module.finBasis ℝ (⊥ : Submodule ℝ (ι → ℝ))
    have hb_card : Module.finrank ℝ (⊥ : Submodule ℝ (ι → ℝ)) = 0 := finrank_bot ℝ (ι → ℝ)
    have hchar :
        (restrictToSubspace (A := (0 : Matrix ι ι ℝ)) (mapsIntoSubspace_zero ⊥)).charpoly = 1 := by
      rw [← LinearMap.charpoly_toMatrix _ b]
      have : IsEmpty (Fin (Module.finrank ℝ (⊥ : Submodule ℝ (ι → ℝ)))) := by
        rw [hb_card]
        infer_instance
      simp [Matrix.charpoly]
    rw [hchar, map_one] at hz
    exact absurd hz one_ne_zero

private lemma mulVec_map_complex_eq_smul_iff {m : Type*} [Fintype m] (M : Matrix m m ℝ)
    (z : ℂ) (w : m → ℂ) :
    (M.map (algebraMap ℝ ℂ)) *ᵥ w = z • w ↔
      M *ᵥ (fun i ↦ (w i).re) = z.re • (fun i ↦ (w i).re) - z.im • (fun i ↦ (w i).im) ∧
        M *ᵥ (fun i ↦ (w i).im) = z.im • (fun i ↦ (w i).re) + z.re • (fun i ↦ (w i).im) := by
  constructor
  · intro hw
    constructor <;> ext i
    · have hre := congrArg Complex.re (congrFun hw i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.smul_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Pi.sub_apply] at hre ⊢
      exact hre
    · have him := congrArg Complex.im (congrFun hw i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.smul_apply, smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Pi.add_apply] at him ⊢
      linarith
  · rintro ⟨hre, him⟩
    ext i
    apply Complex.ext
    · have hi := congrFun hre i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.smul_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Pi.sub_apply] at hi ⊢
      exact hi
    · have hi := congrFun him i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.smul_apply, smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Pi.add_apply] at hi ⊢
      linarith

private lemma aeval_restrictToSubspace_charpoly_eq_zero_iff {S : Submodule ℝ (ι → ℝ)}
    {A : Matrix ι ι ℝ} (hA : MapsIntoSubspace S A) (z : ℂ) :
    Polynomial.aeval z (restrictToSubspace hA).charpoly = 0 ↔
      ∃ v : ι → ℂ, v ≠ 0 ∧ InComplexSubspace S v ∧
        (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
  let b := Module.finBasis ℝ S
  let L := restrictToSubspace hA
  let B := LinearMap.toMatrix b b L
  have hB_char : Polynomial.aeval z L.charpoly = 0 ↔
      ∃ c : Fin (Module.finrank ℝ S) → ℂ, c ≠ 0 ∧ (B.map (algebraMap ℝ ℂ)) *ᵥ c = z • c := by
    rw [← LinearMap.charpoly_toMatrix L b]
    have haeval : Polynomial.aeval z B.charpoly = (B.map (algebraMap ℝ ℂ)).charpoly.eval z := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]
  have hB_equiv (x : S) : B *ᵥ b.equivFun x = b.equivFun (L x) :=
    LinearMap.toMatrix_mulVec_repr b b L x
  rw [hB_char]
  constructor
  · rintro ⟨c, hc0, hBc⟩
    let uS : S := b.equivFun.symm (fun j ↦ (c j).re)
    let wS : S := b.equivFun.symm (fun j ↦ (c j).im)
    have huS_eq : b.equivFun uS = fun j ↦ (c j).re := b.equivFun.apply_symm_apply _
    have hwS_eq : b.equivFun wS = fun j ↦ (c j).im := b.equivFun.apply_symm_apply _
    let v : ι → ℂ := fun i ↦ ((uS : ι → ℝ) i : ℂ) + ((wS : ι → ℝ) i : ℂ) * Complex.I
    have hv_re : (fun i ↦ (v i).re) = (uS : ι → ℝ) := by
      ext i
      simp [v]
    have hv_im : (fun i ↦ (v i).im) = (wS : ι → ℝ) := by
      ext i
      simp [v]
    refine ⟨v, ?_, ⟨hv_re ▸ uS.2, hv_im ▸ wS.2⟩, ?_⟩
    · intro hv0
      apply hc0
      have hu0 : uS = 0 := Subtype.ext (by rw [← hv_re, hv0]; rfl)
      have hw0 : wS = 0 := Subtype.ext (by rw [← hv_im, hv0]; rfl)
      have hcre : (fun j ↦ (c j).re) = 0 := by rw [← huS_eq, hu0, map_zero]
      have hcim : (fun j ↦ (c j).im) = 0 := by rw [← hwS_eq, hw0, map_zero]
      ext j
      exact Complex.ext (congrFun hcre j) (congrFun hcim j)
    · obtain ⟨hBre, hBim⟩ := (mulVec_map_complex_eq_smul_iff B z c).1 hBc
      rw [mulVec_map_complex_eq_smul_iff, hv_re, hv_im]
      have hLu : L uS = z.re • uS - z.im • wS := b.equivFun.injective (by
        rw [← hB_equiv uS, map_sub, map_smul, map_smul, huS_eq, hwS_eq]
        exact hBre)
      have hLw : L wS = z.im • uS + z.re • wS := b.equivFun.injective (by
        rw [← hB_equiv wS, map_add, map_smul, map_smul, huS_eq, hwS_eq]
        exact hBim)
      exact ⟨congrArg Subtype.val hLu, congrArg Subtype.val hLw⟩
  · rintro ⟨v, hv0, ⟨hu_mem, hw_mem⟩, hAv⟩
    let uS : S := ⟨fun i ↦ (v i).re, hu_mem⟩
    let wS : S := ⟨fun i ↦ (v i).im, hw_mem⟩
    let c : Fin (Module.finrank ℝ S) → ℂ :=
      fun j ↦ ((b.equivFun uS j : ℝ) : ℂ) + ((b.equivFun wS j : ℝ) : ℂ) * Complex.I
    have hc_re : (fun j ↦ (c j).re) = b.equivFun uS := by
      ext j
      simp [c]
    have hc_im : (fun j ↦ (c j).im) = b.equivFun wS := by
      ext j
      simp [c]
    refine ⟨c, ?_, ?_⟩
    · intro hc0
      apply hv0
      have hu0 : uS = 0 := b.equivFun.injective (by rw [← hc_re, hc0, map_zero]; rfl)
      have hw0 : wS = 0 := b.equivFun.injective (by rw [← hc_im, hc0, map_zero]; rfl)
      ext i
      exact Complex.ext (congrFun (congrArg Subtype.val hu0) i)
        (congrFun (congrArg Subtype.val hw0) i)
    · obtain ⟨hAre, hAim⟩ := (mulVec_map_complex_eq_smul_iff A z v).1 hAv
      rw [mulVec_map_complex_eq_smul_iff, hc_re, hc_im]
      have hLu : L uS = z.re • uS - z.im • wS := Subtype.ext hAre
      have hLw : L wS = z.im • uS + z.re • wS := Subtype.ext hAim
      constructor
      · calc
          B *ᵥ b.equivFun uS = b.equivFun (L uS) := hB_equiv uS
          _ = z.re • b.equivFun uS - z.im • b.equivFun wS := by
            rw [hLu, map_sub, map_smul, map_smul]
      · calc
          B *ᵥ b.equivFun wS = b.equivFun (L wS) := hB_equiv wS
          _ = z.im • b.equivFun uS + z.re • b.equivFun wS := by
            rw [hLw, map_add, map_smul, map_smul]

/-- **Complex eigenpair characterization of subspace stability.** A real square matrix `A` is
stable on `S` if and only if `MapsIntoSubspace S A` and every nonzero complex eigenvector `v` in
`S + i S` (`InComplexSubspace S v`) of `A.map (algebraMap ℝ ℂ)` has eigenvalue `z` with
`z.re < 0`. -/
theorem isStableOn_iff_forall_eigenvector {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ} :
    IsStableOn S A ↔
      MapsIntoSubspace S A ∧
        ∀ (z : ℂ) (v : ι → ℂ),
          v ≠ 0 → InComplexSubspace S v → (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v → z.re < 0 := by
  constructor
  · rintro ⟨hA, hchar⟩
    refine ⟨hA, fun z v hv0 hvS hAv ↦ hchar z ?_⟩
    exact (aeval_restrictToSubspace_charpoly_eq_zero_iff hA z).2 ⟨v, hv0, hvS, hAv⟩
  · rintro ⟨hA, heig⟩
    refine ⟨hA, fun z hz ↦ ?_⟩
    obtain ⟨v, hv0, hvS, hAv⟩ := (aeval_restrictToSubspace_charpoly_eq_zero_iff hA z).1 hz
    exact heig z v hv0 hvS hAv

/-- **Complex eigenpair characterization of subspace semistability.** A real square matrix `A` is
semistable on `S` if and only if `MapsIntoSubspace S A` and every nonzero complex eigenvector `v`
in `S + i S` (`InComplexSubspace S v`) of `A.map (algebraMap ℝ ℂ)` has eigenvalue `z` with
`z.re ≤ 0`. -/
theorem isSemistableOn_iff_forall_eigenvector {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ} :
    IsSemistableOn S A ↔
      MapsIntoSubspace S A ∧
        ∀ (z : ℂ) (v : ι → ℂ),
          v ≠ 0 → InComplexSubspace S v → (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v → z.re ≤ 0 := by
  constructor
  · rintro ⟨hA, hchar⟩
    refine ⟨hA, fun z v hv0 hvS hAv ↦ hchar z ?_⟩
    exact (aeval_restrictToSubspace_charpoly_eq_zero_iff hA z).2 ⟨v, hv0, hvS, hAv⟩
  · rintro ⟨hA, heig⟩
    refine ⟨hA, fun z hz ↦ ?_⟩
    obtain ⟨v, hv0, hvS, hAv⟩ := (aeval_restrictToSubspace_charpoly_eq_zero_iff hA z).1 hz
    exact heig z v hv0 hvS hAv

/-- Positive real scaling preserves subspace stability. -/
theorem isStableOn_smul_iff {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ} {c : ℝ}
    (hc : 0 < c) : IsStableOn S (c • A) ↔ IsStableOn S A := by
  rw [isStableOn_iff_forall_eigenvector, isStableOn_iff_forall_eigenvector]
  have hmap_iff : MapsIntoSubspace S (c • A) ↔ MapsIntoSubspace S A :=
    ⟨fun h ↦ by simpa [inv_smul_smul₀ hc.ne'] using h.smul c⁻¹, fun h ↦ h.smul c⟩
  have hc_map : (c • A).map (algebraMap ℝ ℂ) = (c : ℂ) • A.map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  refine and_congr hmap_iff ⟨fun h z v hv0 hvS hAv ↦ ?_, fun h z v hv0 hvS hAv ↦ ?_⟩
  · have hcAv : ((c • A).map (algebraMap ℝ ℂ)) *ᵥ v = ((c : ℂ) * z) • v := by
      rw [hc_map, Matrix.smul_mulVec, hAv, smul_smul]
    have hre := h ((c : ℂ) * z) v hv0 hvS hcAv
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    nlinarith
  · have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    have hAv' : (A.map (algebraMap ℝ ℂ)) *ᵥ v = ((c : ℂ)⁻¹ * z) • v := by
      rw [hc_map, Matrix.smul_mulVec] at hAv
      calc
        (A.map (algebraMap ℝ ℂ)) *ᵥ v = (c : ℂ)⁻¹ • ((c : ℂ) • ((A.map (algebraMap ℝ ℂ)) *ᵥ v)) :=
          (inv_smul_smul₀ hc0 _).symm
        _ = ((c : ℂ)⁻¹ * z) • v := by rw [hAv, smul_smul]
    have hre := h ((c : ℂ)⁻¹ * z) v hv0 hvS hAv'
    rw [← Complex.ofReal_inv] at hre
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    have hcinv : 0 < c⁻¹ := inv_pos.2 hc
    nlinarith

/-- A nonzero vector `v ∈ S` in the right kernel `A *ᵥ v = 0` obstructs stability of `A` on `S`. -/
theorem not_isStableOn_of_exists_mem_ne_zero_mulVec_eq_zero {S : Submodule ℝ (ι → ℝ)}
    {A : Matrix ι ι ℝ} {v : ι → ℝ} (hvS : v ∈ S) (hv0 : v ≠ 0) (hAv : A *ᵥ v = 0) :
    ¬ IsStableOn S A := by
  intro hstab
  obtain ⟨_, heig⟩ := isStableOn_iff_forall_eigenvector.1 hstab
  let w : ι → ℂ := fun i ↦ (v i : ℂ)
  have hw0 : w ≠ 0 := by
    intro hw
    apply hv0
    ext i
    exact Complex.ofReal_eq_zero.1 (congrFun hw i)
  have hwS : InComplexSubspace S w := by
    dsimp only [InComplexSubspace, w]
    refine ⟨?_, ?_⟩
    · simpa using hvS
    · change (0 : ι → ℝ) ∈ S
      exact S.zero_mem
  have hAw : (A.map (algebraMap ℝ ℂ)) *ᵥ w = (0 : ℂ) • w := by
    rw [mulVec_map_complex_eq_smul_iff]
    refine ⟨?_, ?_⟩
    · simpa [w] using hAv
    · dsimp only [w]
      simp only [Complex.ofReal_im, Complex.zero_re, Complex.zero_im, zero_smul, add_zero]
      exact Matrix.mulVec_zero A
  have hlt := heig 0 w hw0 hwS hAw
  simp at hlt

end SubspaceStability

section SubspaceStabilityCharpoly

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Stability on the full space `⊤` coincides with Hurwitz stability (`Matrix.IsHurwitzStable`). -/
theorem isStableOn_top_iff_isHurwitzStable {A : Matrix ι ι ℝ} :
    IsStableOn ⊤ A ↔ A.IsHurwitzStable := by
  rw [isHurwitzStable_iff]
  have htop : MapsIntoSubspace ⊤ A := mapsIntoSubspace_top A
  have hchar : A.charpoly = (restrictToSubspace htop).charpoly := by
    have hdim : Fintype.card ι - Module.finrank ℝ (⊤ : Submodule ℝ (ι → ℝ)) = 0 := by
      rw [finrank_top, Module.finrank_pi (R := ℝ), Nat.sub_self]
    simpa [hdim] using charpoly_eq_restrictToSubspace_charpoly_mul_pow htop
  rw [hchar]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨htop, h⟩⟩

/-- **Characteristic-polynomial criterion for subspace semistability.** When `MapsIntoSubspace S A`,
`A` is semistable on `S` if and only if every complex root of the ambient characteristic polynomial
`A.charpoly` has nonpositive real part. -/
theorem isSemistableOn_iff_charpoly {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ}
    (hA : MapsIntoSubspace S A) :
    IsSemistableOn S A ↔ ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z.re ≤ 0 := by
  have hfac := charpoly_eq_restrictToSubspace_charpoly_mul_pow hA
  constructor
  · rintro ⟨_, hS⟩ z hz
    rw [hfac, map_mul, map_pow, aeval_X, mul_eq_zero] at hz
    rcases hz with hzS | hz0
    · exact hS z hzS
    · rw [eq_zero_of_pow_eq_zero hz0]
      simp
  · intro hall
    refine ⟨hA, fun z hzS ↦ hall z ?_⟩
    rw [hfac, map_mul, hzS, zero_mul]

end SubspaceStabilityCharpoly

/-! ### Positive Diagonal Matrices, Diagonal Stability, and `D`-Stability on `S` -/

section PosDiagMatrix

variable {ι : Type*} [DecidableEq ι]

/-- A real square matrix `D : Matrix ι ι ℝ` is a **positive diagonal matrix** (`D ∈ 𝒟₊`) if it has
the form `Matrix.diagonal d` for strictly positive weights `d : ι → ℝ`. -/
@[expose] def IsPosDiagMatrix (D : Matrix ι ι ℝ) : Prop :=
  ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ D = Matrix.diagonal d

/-- Definitional unfolding of `PaperLib.Matrix.IsPosDiagMatrix`. -/
theorem isPosDiagMatrix_def (D : Matrix ι ι ℝ) :
    IsPosDiagMatrix D = (∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ D = Matrix.diagonal d) := rfl

@[grind =]
theorem isPosDiagMatrix_iff {D : Matrix ι ι ℝ} :
    IsPosDiagMatrix D ↔ ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ D = Matrix.diagonal d := Iff.rfl

@[grind =]
theorem isPosDiagMatrix_diagonal_iff {d : ι → ℝ} :
    IsPosDiagMatrix (Matrix.diagonal d) ↔ ∀ i, 0 < d i := by
  constructor
  · rintro ⟨d', hd', heq⟩ i
    have hdiag := congrArg Matrix.diag heq
    simp only [Matrix.diag_diagonal] at hdiag
    exact hdiag ▸ hd' i
  · exact fun hd ↦ ⟨d, hd, rfl⟩

/-- Every positive diagonal matrix is symmetric. -/
theorem IsPosDiagMatrix.isSymm {D : Matrix ι ι ℝ} (hD : IsPosDiagMatrix D) : D.IsSymm := by
  obtain ⟨d, _, rfl⟩ := hD
  exact Matrix.isSymm_diagonal d

/-- The transpose of a positive diagonal matrix equals itself. -/
theorem IsPosDiagMatrix.transpose_eq {D : Matrix ι ι ℝ} (hD : IsPosDiagMatrix D) : Dᵀ = D :=
  hD.isSymm.eq

/-- The identity matrix is a positive diagonal matrix. -/
theorem isPosDiagMatrix_one : IsPosDiagMatrix (1 : Matrix ι ι ℝ) :=
  ⟨fun _ ↦ 1, fun _ ↦ one_pos, Matrix.diagonal_one.symm⟩

end PosDiagMatrix

section DiagAndDStabilityDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `A` is **diagonally stable on** `S` if `MapsIntoSubspace S A` and there
exists a positive diagonal matrix `P` such that `x ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ x) < 0` for every
nonzero `x ∈ S`. -/
@[expose] def IsDiagStableOn (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) : Prop :=
  MapsIntoSubspace S A ∧
    ∃ P : Matrix ι ι ℝ, IsPosDiagMatrix P ∧
      ∀ x ∈ S, x ≠ 0 → x ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ x) < 0

/-- Definitional unfolding of `PaperLib.Matrix.IsDiagStableOn`. -/
theorem isDiagStableOn_def (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) :
    IsDiagStableOn S A =
      (MapsIntoSubspace S A ∧
        ∃ P : Matrix ι ι ℝ, IsPosDiagMatrix P ∧
          ∀ x ∈ S, x ≠ 0 → x ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ x) < 0) := rfl

@[grind =]
theorem isDiagStableOn_iff {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ} :
    IsDiagStableOn S A ↔
      MapsIntoSubspace S A ∧
        ∃ P : Matrix ι ι ℝ, IsPosDiagMatrix P ∧
          ∀ x ∈ S, x ≠ 0 → x ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ x) < 0 := Iff.rfl

/-- A real square matrix `A` is **diagonally semistable on** `S` if `MapsIntoSubspace S A` and
there exists a positive diagonal matrix `P` such that `x ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ x) ≤ 0` for all
`x ∈ S`. -/
@[expose] def IsDiagSemistableOn (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) : Prop :=
  MapsIntoSubspace S A ∧
    ∃ P : Matrix ι ι ℝ, IsPosDiagMatrix P ∧
      ∀ x ∈ S, x ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ x) ≤ 0

/-- Definitional unfolding of `PaperLib.Matrix.IsDiagSemistableOn`. -/
theorem isDiagSemistableOn_def (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) :
    IsDiagSemistableOn S A =
      (MapsIntoSubspace S A ∧
        ∃ P : Matrix ι ι ℝ, IsPosDiagMatrix P ∧
          ∀ x ∈ S, x ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ x) ≤ 0) := rfl

@[grind =]
theorem isDiagSemistableOn_iff {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ} :
    IsDiagSemistableOn S A ↔
      MapsIntoSubspace S A ∧
        ∃ P : Matrix ι ι ℝ, IsPosDiagMatrix P ∧
          ∀ x ∈ S, x ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ x) ≤ 0 := Iff.rfl

/-- A real square matrix `A` is **weakly diagonally semistable on** `S` if `MapsIntoSubspace S A`
and there exists a nonzero nonnegative weight vector `d : ι → ℝ` such that
`x ⬝ᵥ ((Matrix.diagonal d * A + Aᵀ * Matrix.diagonal d) *ᵥ x) ≤ 0` for all `x ∈ S`. -/
@[expose] def IsWeakDiagSemistableOn (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) : Prop :=
  MapsIntoSubspace S A ∧
    ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ (∃ i, 0 < d i) ∧
      ∀ x ∈ S, x ⬝ᵥ ((Matrix.diagonal d * A + Aᵀ * Matrix.diagonal d) *ᵥ x) ≤ 0

/-- Definitional unfolding of `PaperLib.Matrix.IsWeakDiagSemistableOn`. -/
theorem isWeakDiagSemistableOn_def (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) :
    IsWeakDiagSemistableOn S A =
      (MapsIntoSubspace S A ∧
        ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ (∃ i, 0 < d i) ∧
          ∀ x ∈ S, x ⬝ᵥ ((Matrix.diagonal d * A + Aᵀ * Matrix.diagonal d) *ᵥ x) ≤ 0) := rfl

@[grind =]
theorem isWeakDiagSemistableOn_iff {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ} :
    IsWeakDiagSemistableOn S A ↔
      MapsIntoSubspace S A ∧
        ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ (∃ i, 0 < d i) ∧
          ∀ x ∈ S, x ⬝ᵥ ((Matrix.diagonal d * A + Aᵀ * Matrix.diagonal d) *ᵥ x) ≤ 0 := Iff.rfl

/-- A real square matrix `A` is **`D`-stable on** `S` if `MapsIntoSubspace S A` and `A * D` is
stable on `S` for every positive diagonal matrix `D`. -/
@[expose] def IsDStableOn (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) : Prop :=
  MapsIntoSubspace S A ∧ ∀ D : Matrix ι ι ℝ, IsPosDiagMatrix D → IsStableOn S (A * D)

/-- Definitional unfolding of `PaperLib.Matrix.IsDStableOn`. -/
theorem isDStableOn_def (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) :
    IsDStableOn S A =
      (MapsIntoSubspace S A ∧ ∀ D : Matrix ι ι ℝ, IsPosDiagMatrix D → IsStableOn S (A * D)) := rfl

@[grind =]
theorem isDStableOn_iff {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ} :
    IsDStableOn S A ↔
      MapsIntoSubspace S A ∧ ∀ D : Matrix ι ι ℝ, IsPosDiagMatrix D → IsStableOn S (A * D) :=
  Iff.rfl

/-- A real square matrix `A` is **`D`-semistable on** `S` if `MapsIntoSubspace S A` and `A * D` is
semistable on `S` for every positive diagonal matrix `D`. -/
@[expose] def IsDSemistableOn (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) : Prop :=
  MapsIntoSubspace S A ∧ ∀ D : Matrix ι ι ℝ, IsPosDiagMatrix D → IsSemistableOn S (A * D)

/-- Definitional unfolding of `PaperLib.Matrix.IsDSemistableOn`. -/
theorem isDSemistableOn_def (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) :
    IsDSemistableOn S A =
      (MapsIntoSubspace S A ∧
        ∀ D : Matrix ι ι ℝ, IsPosDiagMatrix D → IsSemistableOn S (A * D)) := rfl

@[grind =]
theorem isDSemistableOn_iff {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ} :
    IsDSemistableOn S A ↔
      MapsIntoSubspace S A ∧ ∀ D : Matrix ι ι ℝ, IsPosDiagMatrix D → IsSemistableOn S (A * D) :=
  Iff.rfl

/-- A real square matrix `A` is **diagonally `D`-stable on** `S` if `MapsIntoSubspace S A` and
`A * D` is diagonally stable on `S` for every positive diagonal matrix `D`. -/
@[expose] def IsDiagDStableOn (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) : Prop :=
  MapsIntoSubspace S A ∧ ∀ D : Matrix ι ι ℝ, IsPosDiagMatrix D → IsDiagStableOn S (A * D)

/-- Definitional unfolding of `PaperLib.Matrix.IsDiagDStableOn`. -/
theorem isDiagDStableOn_def (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) :
    IsDiagDStableOn S A =
      (MapsIntoSubspace S A ∧
        ∀ D : Matrix ι ι ℝ, IsPosDiagMatrix D → IsDiagStableOn S (A * D)) := rfl

@[grind =]
theorem isDiagDStableOn_iff {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ} :
    IsDiagDStableOn S A ↔
      MapsIntoSubspace S A ∧ ∀ D : Matrix ι ι ℝ, IsPosDiagMatrix D → IsDiagStableOn S (A * D) :=
  Iff.rfl

/-- A real square matrix `A` is **diagonally `D`-semistable on** `S` if `MapsIntoSubspace S A` and
`A * D` is diagonally semistable on `S` for every positive diagonal matrix `D`. -/
@[expose] def IsDiagDSemistableOn (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) : Prop :=
  MapsIntoSubspace S A ∧ ∀ D : Matrix ι ι ℝ, IsPosDiagMatrix D → IsDiagSemistableOn S (A * D)

/-- Definitional unfolding of `PaperLib.Matrix.IsDiagDSemistableOn`. -/
theorem isDiagDSemistableOn_def (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) :
    IsDiagDSemistableOn S A =
      (MapsIntoSubspace S A ∧
        ∀ D : Matrix ι ι ℝ, IsPosDiagMatrix D → IsDiagSemistableOn S (A * D)) := rfl

@[grind =]
theorem isDiagDSemistableOn_iff {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ} :
    IsDiagDSemistableOn S A ↔
      MapsIntoSubspace S A ∧
        ∀ D : Matrix ι ι ℝ, IsPosDiagMatrix D → IsDiagSemistableOn S (A * D) :=
  Iff.rfl

/-- A real square matrix `A` is **weakly diagonally `D`-semistable on** `S` if
`MapsIntoSubspace S A` and `A * D` is weakly diagonally semistable on `S` for every positive
diagonal matrix `D`. -/
@[expose] def IsWeakDiagDSemistableOn (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) : Prop :=
  MapsIntoSubspace S A ∧ ∀ D : Matrix ι ι ℝ, IsPosDiagMatrix D → IsWeakDiagSemistableOn S (A * D)

/-- Definitional unfolding of `PaperLib.Matrix.IsWeakDiagDSemistableOn`. -/
theorem isWeakDiagDSemistableOn_def (S : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) :
    IsWeakDiagDSemistableOn S A =
      (MapsIntoSubspace S A ∧
        ∀ D : Matrix ι ι ℝ, IsPosDiagMatrix D → IsWeakDiagSemistableOn S (A * D)) := rfl

@[grind =]
theorem isWeakDiagDSemistableOn_iff {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ} :
    IsWeakDiagDSemistableOn S A ↔
      MapsIntoSubspace S A ∧
        ∀ D : Matrix ι ι ℝ, IsPosDiagMatrix D → IsWeakDiagSemistableOn S (A * D) :=
  Iff.rfl

/-- Positive real scaling preserves diagonal stability on `S`. -/
theorem isDiagStableOn_smul_iff {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ} {c : ℝ}
    (hc : 0 < c) : IsDiagStableOn S (c • A) ↔ IsDiagStableOn S A := by
  have hmap_iff : MapsIntoSubspace S (c • A) ↔ MapsIntoSubspace S A :=
    ⟨fun h ↦ by simpa [inv_smul_smul₀ hc.ne'] using h.smul c⁻¹, fun h ↦ h.smul c⟩
  have hquad_eq (P : Matrix ι ι ℝ) (x : ι → ℝ) :
      x ⬝ᵥ ((P * (c • A) + (c • A)ᵀ * P) *ᵥ x) =
        c * (x ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ x)) := by
    rw [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, ← smul_add,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine and_congr hmap_iff
    ⟨fun ⟨P, hP, hq⟩ ↦ ⟨P, hP, fun x hxS hx0 ↦ ?_⟩,
     fun ⟨P, hP, hq⟩ ↦ ⟨P, hP, fun x hxS hx0 ↦ ?_⟩⟩
  · have hcx := hq x hxS hx0
    rw [hquad_eq] at hcx
    nlinarith
  · rw [hquad_eq]
    exact mul_neg_of_pos_of_neg hc (hq x hxS hx0)

/-- Unfolded positive-diagonal characterization of `PaperLib.Matrix.IsDiagDStableOn` in terms of
`P * A * D + D * Aᵀ * P`. -/
theorem isDiagDStableOn_iff_forall_posDiag {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ} :
    IsDiagDStableOn S A ↔
      MapsIntoSubspace S A ∧
        ∀ D : Matrix ι ι ℝ, IsPosDiagMatrix D →
          ∃ P : Matrix ι ι ℝ, IsPosDiagMatrix P ∧
            ∀ x ∈ S, x ≠ 0 → x ⬝ᵥ ((P * A * D + D * Aᵀ * P) *ᵥ x) < 0 := by
  refine ⟨fun ⟨hA, hD⟩ ↦ ⟨hA, fun D hDpos ↦ ?_⟩, fun ⟨hA, hD⟩ ↦ ⟨hA, fun D hDpos ↦ ?_⟩⟩
  · obtain ⟨_, P, hP, hq⟩ := hD D hDpos
    refine ⟨P, hP, fun x hxS hx0 ↦ ?_⟩
    simpa [Matrix.mul_assoc, Matrix.transpose_mul, hDpos.transpose_eq] using hq x hxS hx0
  · obtain ⟨P, hP, hq⟩ := hD D hDpos
    refine ⟨hA.mul_right D, P, hP, fun x hxS hx0 ↦ ?_⟩
    simpa [Matrix.mul_assoc, Matrix.transpose_mul, hDpos.transpose_eq] using hq x hxS hx0

/-- Unfolded positive-diagonal characterization of `PaperLib.Matrix.IsDiagDSemistableOn` in terms of
`P * A * D + D * Aᵀ * P`. -/
theorem isDiagDSemistableOn_iff_forall_posDiag {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ} :
    IsDiagDSemistableOn S A ↔
      MapsIntoSubspace S A ∧
        ∀ D : Matrix ι ι ℝ, IsPosDiagMatrix D →
          ∃ P : Matrix ι ι ℝ, IsPosDiagMatrix P ∧
            ∀ x ∈ S, x ⬝ᵥ ((P * A * D + D * Aᵀ * P) *ᵥ x) ≤ 0 := by
  refine ⟨fun ⟨hA, hD⟩ ↦ ⟨hA, fun D hDpos ↦ ?_⟩, fun ⟨hA, hD⟩ ↦ ⟨hA, fun D hDpos ↦ ?_⟩⟩
  · obtain ⟨_, P, hP, hq⟩ := hD D hDpos
    refine ⟨P, hP, fun x hxS ↦ ?_⟩
    simpa [Matrix.mul_assoc, Matrix.transpose_mul, hDpos.transpose_eq] using hq x hxS
  · obtain ⟨P, hP, hq⟩ := hD D hDpos
    refine ⟨hA.mul_right D, P, hP, fun x hxS ↦ ?_⟩
    simpa [Matrix.mul_assoc, Matrix.transpose_mul, hDpos.transpose_eq] using hq x hxS

end DiagAndDStabilityDefs

/-! ### Lyapunov Subspace Implications and Limit Closure Theorems -/

section LyapunovHelpers

variable {ι : Type*} [Fintype ι]

private lemma dotProduct_lyapunovSymm_eq {P A : Matrix ι ι ℝ} (hP : Pᵀ = P) (x : ι → ℝ) :
    x ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ x) = 2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x))) := by
  rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have htr : x ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ x)) = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
    calc
      x ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ x)) = (x ᵥ* Aᵀ) ⬝ᵥ (P *ᵥ x) := Matrix.dotProduct_mulVec x Aᵀ (P *ᵥ x)
      _ = (A *ᵥ x) ⬝ᵥ (P *ᵥ x) := by rw [Matrix.vecMul_transpose]
      _ = (P *ᵥ x) ⬝ᵥ (A *ᵥ x) := dotProduct_comm _ _
      _ = (x ᵥ* Pᵀ) ⬝ᵥ (A *ᵥ x) := by rw [← Matrix.vecMul_transpose]
      _ = (x ᵥ* P) ⬝ᵥ (A *ᵥ x) := by rw [hP]
      _ = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) := (Matrix.dotProduct_mulVec x P (A *ᵥ x)).symm
  linarith

private lemma dotProduct_symm_comm {P : Matrix ι ι ℝ} (hP : Pᵀ = P) (u v : ι → ℝ) :
    u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ u) := by
  calc
    u ⬝ᵥ (P *ᵥ v) = (u ᵥ* P) ⬝ᵥ v := Matrix.dotProduct_mulVec u P v
    _ = (Pᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = (P *ᵥ u) ⬝ᵥ v := by rw [hP]
    _ = v ⬝ᵥ (P *ᵥ u) := dotProduct_comm _ _

private lemma eigenpair_lyapunov_sum_eq {P A : Matrix ι ι ℝ} (hP : Pᵀ = P) {z : ℂ} {w : ι → ℂ}
    (hAw : (A.map (algebraMap ℝ ℂ)) *ᵥ w = z • w) :
    (fun i ↦ (w i).re) ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ (fun i ↦ (w i).re)) +
        (fun i ↦ (w i).im) ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ (fun i ↦ (w i).im)) =
      2 * z.re *
        ((fun i ↦ (w i).re) ⬝ᵥ (P *ᵥ (fun i ↦ (w i).re)) +
          (fun i ↦ (w i).im) ⬝ᵥ (P *ᵥ (fun i ↦ (w i).im))) := by
  set u : ι → ℝ := fun i ↦ (w i).re
  set v : ι → ℝ := fun i ↦ (w i).im
  obtain ⟨hAre, hAim⟩ := (mulVec_map_complex_eq_smul_iff A z w).1 hAw
  rw [dotProduct_lyapunovSymm_eq hP u, dotProduct_lyapunovSymm_eq hP v, hAre, hAim,
    Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub, dotProduct_add, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, dotProduct_symm_comm hP u v]
  ring

end LyapunovHelpers

section LyapunovImplications

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma pos_energy_of_isPosDiagMatrix_eigenvec {P : Matrix ι ι ℝ} (hP : IsPosDiagMatrix P)
    {w : ι → ℂ} (hw : w ≠ 0) :
    0 < (fun i ↦ (w i).re) ⬝ᵥ (P *ᵥ (fun i ↦ (w i).re)) +
          (fun i ↦ (w i).im) ⬝ᵥ (P *ᵥ (fun i ↦ (w i).im)) := by
  obtain ⟨d, hd, rfl⟩ := hP
  have hne : ∃ i : ι, (w i).re ≠ 0 ∨ (w i).im ≠ 0 := by
    by_contra h
    push Not at h
    apply hw
    ext i
    exact Complex.ext (h i).1 (h i).2
  obtain ⟨i₀, hi₀⟩ := hne
  have hsum_eq (x : ι → ℝ) :
      x ⬝ᵥ (Matrix.diagonal d *ᵥ x) = ∑ i : ι, d i * x i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum_eq, hsum_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_pos'
    (fun i _ ↦ add_nonneg (mul_nonneg (hd i).le (sq_nonneg _))
      (mul_nonneg (hd i).le (sq_nonneg _)))
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  rcases hi₀ with hre | him
  · exact add_pos_of_pos_of_nonneg (mul_pos (hd i₀) (sq_pos_of_ne_zero hre))
      (mul_nonneg (hd i₀).le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (hd i₀).le (sq_nonneg _))
      (mul_pos (hd i₀) (sq_pos_of_ne_zero him))

/-- **Lyapunov diagonal stability implies subspace stability.** Every matrix diagonally stable on
`S` is spectrally stable on `S`. -/
theorem IsDiagStableOn.isStableOn {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ}
    (h : IsDiagStableOn S A) : IsStableOn S A := by
  obtain ⟨hA, P, hP, hquad⟩ := h
  rw [isStableOn_iff_forall_eigenvector]
  refine ⟨hA, fun z w hw0 ⟨huS, hvS⟩ hAw ↦ ?_⟩
  set u : ι → ℝ := fun i ↦ (w i).re
  set v : ι → ℝ := fun i ↦ (w i).im
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hw0
    ext i
    exact Complex.ext (congrFun h0.1 i) (congrFun h0.2 i)
  have hu_le : u ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ u) ≤ 0 := by
    by_cases hu0 : u = 0
    · simp [hu0]
    · exact (hquad u huS hu0).le
  have hv_le : v ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ v) ≤ 0 := by
    by_cases hv0 : v = 0
    · simp [hv0]
    · exact (hquad v hvS hv0).le
  have hsum_neg :
      u ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ u) + v ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ v) < 0 := by
    rcases huv_ne with hu0 | hv0
    · exact add_lt_of_lt_of_nonpos (hquad u huS hu0) hv_le
    · exact add_lt_of_nonpos_of_lt hu_le (hquad v hvS hv0)
  have hid := eigenpair_lyapunov_sum_eq hP.transpose_eq hAw
  have hE := pos_energy_of_isPosDiagMatrix_eigenvec hP hw0
  nlinarith

/-- **Lyapunov diagonal semistability implies subspace semistability.** Every matrix diagonally
semistable on `S` is spectrally semistable on `S`. -/
theorem IsDiagSemistableOn.isSemistableOn {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ}
    (h : IsDiagSemistableOn S A) : IsSemistableOn S A := by
  obtain ⟨hA, P, hP, hquad⟩ := h
  rw [isSemistableOn_iff_forall_eigenvector]
  refine ⟨hA, fun z w hw0 ⟨huS, hvS⟩ hAw ↦ ?_⟩
  have hle :
      (fun i ↦ (w i).re) ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ (fun i ↦ (w i).re)) +
        (fun i ↦ (w i).im) ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ (fun i ↦ (w i).im)) ≤ 0 :=
    add_nonpos (hquad _ huS) (hquad _ hvS)
  have hid := eigenpair_lyapunov_sum_eq hP.transpose_eq hAw
  have hE := pos_energy_of_isPosDiagMatrix_eigenvec hP hw0
  nlinarith

/-- Diagonal `D`-stability on `S` implies `D`-stability on `S`. -/
theorem IsDiagDStableOn.isDStableOn {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ}
    (h : IsDiagDStableOn S A) : IsDStableOn S A :=
  ⟨h.1, fun D hD ↦ (h.2 D hD).isStableOn⟩

/-- Diagonal `D`-semistability on `S` implies `D`-semistability on `S`. -/
theorem IsDiagDSemistableOn.isDSemistableOn {S : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ}
    (h : IsDiagDSemistableOn S A) : IsDSemistableOn S A :=
  ⟨h.1, fun D hD ↦ (h.2 D hD).isSemistableOn⟩

/-- On a nonempty index type `ι`, diagonal semistability on `S` implies weak diagonal semistability
on `S`. -/
theorem IsDiagSemistableOn.isWeakDiagSemistableOn [Nonempty ι] {S : Submodule ℝ (ι → ℝ)}
    {A : Matrix ι ι ℝ} (h : IsDiagSemistableOn S A) : IsWeakDiagSemistableOn S A := by
  obtain ⟨hA, P, ⟨d, hd, rfl⟩, hquad⟩ := h
  let ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨hA, d, fun i ↦ (hd i).le, ⟨i₀, hd i₀⟩, hquad⟩

end LyapunovImplications

section LimitClosure

/-- **Limit closure of subspace semistability.** If a sequence `M : ℕ → Matrix ι ι ℝ` of matrices
semistable on `S` converges entrywise to `A`, and `A` maps into `S₀`, then `A` is semistable on
`S₀`. -/
theorem isSemistableOn_of_tendsto {ι : Type*} [Fintype ι] {M : ℕ → Matrix ι ι ℝ}
    {A : Matrix ι ι ℝ} {S S₀ : Submodule ℝ (ι → ℝ)}
    (hlim : Filter.Tendsto M Filter.atTop (nhds A))
    (hM : ∀ n, IsSemistableOn S (M n)) (hA₀ : MapsIntoSubspace S₀ A) :
    IsSemistableOn S₀ A := by
  classical
  rw [isSemistableOn_iff_charpoly hA₀]
  intro z₀ hz₀
  by_contra! hz₀_pos
  have hMn_root : ∀ n (z : ℂ), Polynomial.aeval z (M n).charpoly = 0 → z.re ≤ 0 :=
    fun n ↦ (isSemistableOn_iff_charpoly (hM n).mapsIntoSubspace).1 (hM n)
  let Ω : Set ℂ := {z : ℂ | 0 < z.re}
  let F : ℕ → ℂ → ℂ := fun n z ↦ Polynomial.aeval z (M n).charpoly
  let g : ℂ → ℂ := fun z ↦ Polynomial.aeval z A.charpoly
  have hΩ : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected Ω := by
    have hconv_Ω : Convex ℝ Ω := by
      intro x hx y hy a b ha hb hab
      simp only [Ω, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
      rcases lt_or_eq_of_le ha with ha' | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
      · simp only [zero_add] at hab
        subst hab
        simpa using hy
    exact hconv_Ω.isPreconnected
  have hF_diff : ∀ᶠ n in Filter.atTop, DifferentiableOn ℂ (F n) Ω := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hFn_eq : F n = fun z ↦ ((M n).charpoly.map (algebraMap ℝ ℂ)).eval z := by
      ext z
      exact (Polynomial.eval_map_algebraMap (M n).charpoly z).symm
    rw [hFn_eq]
    exact ((M n).charpoly.map (algebraMap ℝ ℂ)).differentiable.differentiableOn
  have haeval_sum (B : Matrix ι ι ℝ) (z : ℂ) :
      Polynomial.aeval z B.charpoly =
        ∑ k ∈ Finset.range (Fintype.card ι + 1), ((B.charpoly.coeff k : ℝ) : ℂ) * z ^ k := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le B.charpoly_natDegree_eq_dim.le)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Algebra.smul_def]
  have hconv : TendstoLocallyUniformlyOn F g Filter.atTop Ω := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
    intro K _ hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
    let R : ℝ := max R₀ 1
    have hR1 : 1 ≤ R := le_max_right R₀ 1
    have hpow_le : ∀ z ∈ K, ∀ k ∈ Finset.range (Fintype.card ι + 1),
        ‖z ^ k‖ ≤ R ^ Fintype.card ι := by
      intro z hz k hk
      rw [norm_pow]
      have hzR : ‖z‖ ≤ R := (hR₀ z hz).trans (le_max_left R₀ 1)
      calc
        ‖z‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg z) hzR k
        _ ≤ R ^ Fintype.card ι :=
          pow_le_pow_right₀ hR1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    have hsum_lim : Filter.Tendsto
        (fun n ↦ ∑ k ∈ Finset.range (Fintype.card ι + 1),
          |(M n).charpoly.coeff k - A.charpoly.coeff k| * R ^ Fintype.card ι)
        Filter.atTop (nhds 0) := by
      have hzero :
          (∑ k ∈ Finset.range (Fintype.card ι + 1),
            |A.charpoly.coeff k - A.charpoly.coeff k| * R ^ Fintype.card ι) = 0 := by
        simp
      rw [← hzero]
      refine tendsto_finsetSum (Finset.range (Fintype.card ι + 1)) fun k _ ↦ ?_
      have hc : Filter.Tendsto (fun n ↦ (M n).charpoly.coeff k) Filter.atTop
          (nhds (A.charpoly.coeff k)) :=
        (Matrix.continuous_charpoly_coeff k).continuousAt.tendsto.comp hlim
      exact ((hc.sub_const (A.charpoly.coeff k)).abs).mul_const (R ^ Fintype.card ι)
    filter_upwards [(tendsto_order.1 hsum_lim).2 ε hε] with n hn z hz
    rw [dist_eq_norm, show g z - F n z =
        ∑ k ∈ Finset.range (Fintype.card ι + 1),
          (((A.charpoly.coeff k - (M n).charpoly.coeff k : ℝ) : ℂ) * z ^ k) by
      simp only [F, g, haeval_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring]
    calc
      ‖∑ k ∈ Finset.range (Fintype.card ι + 1),
          (((A.charpoly.coeff k - (M n).charpoly.coeff k : ℝ) : ℂ) * z ^ k)‖
        ≤ ∑ k ∈ Finset.range (Fintype.card ι + 1),
            ‖(((A.charpoly.coeff k - (M n).charpoly.coeff k : ℝ) : ℂ) * z ^ k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (Fintype.card ι + 1),
            |(M n).charpoly.coeff k - A.charpoly.coeff k| * R ^ Fintype.card ι := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (hpow_le z hz k hk) (abs_nonneg _)
      _ < ε := hn
  have hne : ∃ᶠ n in Filter.atTop, ∀ z ∈ Ω, F n z ≠ 0 :=
    (Filter.Eventually.of_forall fun n z hz hFnz ↦ (hMn_root n z hFnz).not_gt hz).frequently
  have hnc : ¬ ∀ z ∈ Ω, g z = 0 := by
    intro hg0
    let p : ℂ[X] := A.charpoly.map (algebraMap ℝ ℂ)
    have hp_monic : p.Monic := (Matrix.charpoly_monic A).map (algebraMap ℝ ℂ)
    let S_pts : Finset ℂ := (Finset.range (p.natDegree + 1)).image fun m : ℕ ↦ ((m : ℝ) + 1 : ℂ)
    have hinj : Function.Injective (fun m : ℕ ↦ ((m : ℝ) + 1 : ℂ)) := by
      intro a b hab
      have hre := congrArg Complex.re hab
      simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hre
      exact Nat.cast_injective (R := ℝ) (by linarith)
    have hcard : p.natDegree < S_pts.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      exact Nat.lt_succ_self _
    have heval : ∀ w ∈ S_pts, p.eval w = 0 := by
      intro w hw
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hw
      have hm_pos : (((m : ℝ) + 1 : ℂ)) ∈ Ω := by
        simp only [Ω, Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.one_re]
        positivity
      dsimp only [p]
      rw [Polynomial.eval_map_algebraMap]
      exact hg0 _ hm_pos
    exact hp_monic.ne_zero
      (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p S_pts heval hcard)
  exact TauCeti.hurwitz_forall_ne hΩ hconn hF_diff hconv hne hnc z₀ hz₀_pos hz₀

private lemma dotProduct_diagonal_lyapunov_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v x : ι → ℝ) (B : Matrix ι ι ℝ) :
    x ⬝ᵥ ((Matrix.diagonal v * B + Bᵀ * Matrix.diagonal v) *ᵥ x) =
      2 * ∑ i : ι, ∑ j : ι, x i * v i * B i j * x j := by
  rw [dotProduct_lyapunovSymm_eq (Matrix.isSymm_diagonal v).eq]
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Limit degradation of diagonal stability to weak diagonal semistability.** On a nonempty
finite index type `ι`, if `S₀ ≤ S`, `M : ℕ → Matrix ι ι ℝ` converges to `A`, each `M n` is
diagonally stable on `S`, and `A` maps into `S₀`, then `A` is weakly diagonally semistable on `S₀`.
-/
theorem isWeakDiagSemistableOn_of_tendsto_isDiagStableOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : ℕ → Matrix ι ι ℝ} {A : Matrix ι ι ℝ} {S S₀ : Submodule ℝ (ι → ℝ)}
    (hSub : S₀ ≤ S) (hlim : Filter.Tendsto M Filter.atTop (nhds A))
    (hM : ∀ n, IsDiagStableOn S (M n)) (hA₀ : MapsIntoSubspace S₀ A) :
    IsWeakDiagSemistableOn S₀ A := by
  obtain ⟨q, hq_nonneg, hq_le_one, hq_sum, hq_quad⟩ :
      ∃ q : ℕ → ι → ℝ,
        (∀ n i, 0 ≤ q n i) ∧
        (∀ n i, q n i ≤ 1) ∧
        (∀ n, ∑ i : ι, q n i = 1) ∧
        (∀ n, ∀ x ∈ S,
          x ⬝ᵥ ((Matrix.diagonal (q n) * M n + (M n)ᵀ * Matrix.diagonal (q n)) *ᵥ x) ≤ 0) := by
    choose P hPpos hPquad using fun n ↦ (hM n).2
    choose p hp hPeq using hPpos
    refine ⟨fun n i ↦ p n i / ∑ j : ι, p n j, ?_, ?_, ?_, ?_⟩
    · intro n i
      exact div_nonneg (hp n i).le
        (Finset.sum_pos (fun j _ ↦ hp n j) Finset.univ_nonempty).le
    · intro n i
      exact (div_le_one (Finset.sum_pos (fun j _ ↦ hp n j) Finset.univ_nonempty)).2
        (Finset.single_le_sum (fun j _ ↦ (hp n j).le) (Finset.mem_univ i))
    · intro n
      rw [← Finset.sum_div]
      exact div_self (Finset.sum_pos (fun j _ ↦ hp n j) Finset.univ_nonempty).ne'
    · intro n x hxS
      set s_n : ℝ := ∑ j : ι, p n j
      have hs_pos : 0 < s_n := Finset.sum_pos (fun j _ ↦ hp n j) Finset.univ_nonempty
      have hdiag : Matrix.diagonal (fun i ↦ p n i / s_n) = s_n⁻¹ • P n := by
        rw [hPeq n]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [div_eq_inv_mul]
        · simp [Matrix.diagonal_apply_ne _ hij]
      have hPn_le : x ⬝ᵥ ((P n * M n + (M n)ᵀ * P n) *ᵥ x) ≤ 0 := by
        by_cases hx0 : x = 0
        · simp [hx0]
        · exact (hPquad n x hxS hx0).le
      rw [hdiag, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hs_pos.le) hPn_le
  have hK : IsCompact (Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨d, hd_mem, φ, hφ_mono, hφ_lim⟩ :=
    hK.tendsto_subseq fun n i _ ↦ ⟨hq_nonneg n i, hq_le_one n i⟩
  have hqφ_i : ∀ i : ι, Filter.Tendsto (fun k ↦ q (φ k) i) Filter.atTop (nhds (d i)) :=
    fun i ↦ ((continuous_apply i).tendsto d).comp hφ_lim
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ (hd_mem i (Set.mem_univ i)).1
  have hd_sum : ∑ i : ι, d i = 1 := by
    have hlim_sum : Filter.Tendsto (fun k ↦ ∑ i : ι, q (φ k) i) Filter.atTop
        (nhds (∑ i : ι, d i)) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ hqφ_i i
    have hconst : (fun k ↦ ∑ i : ι, q (φ k) i) = fun _ ↦ (1 : ℝ) :=
      funext fun k ↦ hq_sum (φ k)
    rw [hconst] at hlim_sum
    exact tendsto_nhds_unique hlim_sum tendsto_const_nhds
  have hd_pos : ∃ i, 0 < d i := by
    by_contra! hall
    have hd0 : ∀ i, d i = 0 := fun i ↦ le_antisymm (hall i) (hd_nonneg i)
    simp [hd0] at hd_sum
  refine ⟨hA₀, d, hd_nonneg, hd_pos, fun x hxS₀ ↦ ?_⟩
  have hxS : x ∈ S := hSub hxS₀
  have hMφ_ij : ∀ i j : ι, Filter.Tendsto (fun k ↦ M (φ k) i j) Filter.atTop (nhds (A i j)) :=
    fun i j ↦ ((continuous_id.matrix_elem i j).tendsto A).comp (hlim.comp hφ_mono.tendsto_atTop)
  rw [dotProduct_diagonal_lyapunov_eq_sum]
  have hfφ : Filter.Tendsto
      (fun k ↦ 2 * ∑ i : ι, ∑ j : ι, x i * q (φ k) i * M (φ k) i j * x j)
      Filter.atTop
      (nhds (2 * ∑ i : ι, ∑ j : ι, x i * d i * A i j * x j)) :=
    Filter.Tendsto.const_mul 2 <|
      tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_finsetSum Finset.univ fun j _ ↦
          (((hqφ_i i).const_mul (x i)).mul (hMφ_ij i j)).mul_const (x j)
  refine le_of_tendsto' hfφ fun k ↦ ?_
  rw [← dotProduct_diagonal_lyapunov_eq_sum]
  exact hq_quad (φ k) x hxS

end LimitClosure

/-! ### Concrete `Fin 2` Witnesses -/

section Witnesses

/-- The upper-triangular matrix `Matrix.of ![![-1, 1], ![0, -1]]` is diagonally `D`-stable on `⊤`.
-/
theorem isDiagDStableOn_fin_two_upperTriangular :
    IsDiagDStableOn ⊤ (Matrix.of ![![(-1 : ℝ), 1], ![0, -1]]) := by
  refine ⟨mapsIntoSubspace_top _, ?_⟩
  rintro D ⟨d, hd, rfl⟩
  refine ⟨mapsIntoSubspace_top _, Matrix.diagonal d, isPosDiagMatrix_diagonal_iff.2 hd,
    fun x _ hx0 ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx0
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hid :
      x ⬝ᵥ ((Matrix.diagonal d * (Matrix.of ![![(-1 : ℝ), 1], ![0, -1]] * Matrix.diagonal d) +
          (Matrix.of ![![(-1 : ℝ), 1], ![0, -1]] * Matrix.diagonal d)ᵀ * Matrix.diagonal d) *ᵥ x) =
        -((d 0 * x 0 - d 1 * x 1) ^ 2 + (d 0 * x 0) ^ 2 + (d 1 * x 1) ^ 2) := by
    rw [dotProduct_diagonal_lyapunov_eq_sum]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.mul_diagonal, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hid]
  have hd0 : 0 < d 0 := hd 0
  have hd1 : 0 < d 1 := hd 1
  rcases hne with hx0' | hx1'
  · have hpos : 0 < (d 0 * x 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hd0.ne' hx0')
    nlinarith [sq_nonneg (d 0 * x 0 - d 1 * x 1), sq_nonneg (d 1 * x 1)]
  · have hpos : 0 < (d 1 * x 1) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hd1.ne' hx1')
    nlinarith [sq_nonneg (d 0 * x 0 - d 1 * x 1), sq_nonneg (d 0 * x 0)]

/-- The upper-triangular matrix `Matrix.of ![![-1, 1], ![0, -1]]` is diagonally stable on `⊤`. -/
theorem isDiagStableOn_fin_two_upperTriangular :
    IsDiagStableOn ⊤ (Matrix.of ![![(-1 : ℝ), 1], ![0, -1]]) := by
  simpa using isDiagDStableOn_fin_two_upperTriangular.2 1 isPosDiagMatrix_one

/-- The `2 × 2` nilpotent Jordan block `Matrix.of ![![0, 1], ![0, 0]]`. -/
@[expose] def jordanNilpotentTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), 1], ![0, 0]]

/-- Definitional unfolding of `PaperLib.Matrix.jordanNilpotentTwo`. -/
theorem jordanNilpotentTwo_def :
    jordanNilpotentTwo = Matrix.of ![![(0 : ℝ), 1], ![0, 0]] := rfl

@[simp, grind =]
theorem jordanNilpotentTwo_apply (i j : Fin 2) :
    jordanNilpotentTwo i j = ![![(0 : ℝ), 1], ![0, 0]] i j := rfl

/-- Each shifted Jordan matrix `Matrix.of ![![-(1 / (n + 1)), 1], ![0, -(1 / (n + 1))]]` is
diagonally stable on `⊤`. -/
theorem isDiagStableOn_shiftedJordanTwo (n : ℕ) :
    IsDiagStableOn ⊤ (Matrix.of ![![-(1 / ((n : ℝ) + 1)), 1], ![0, -(1 / ((n : ℝ) + 1))]]) := by
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε : 0 < ε := by positivity
  refine ⟨mapsIntoSubspace_top _, Matrix.diagonal ![ε ^ 2, 1], ?_, fun x _ hx0 ↦ ?_⟩
  · rw [isPosDiagMatrix_diagonal_iff]
    intro i
    fin_cases i <;> simp [hε]
  · have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx0
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    have hid :
        x ⬝ᵥ ((Matrix.diagonal ![ε ^ 2, 1] * Matrix.of ![![-ε, 1], ![0, -ε]] +
            (Matrix.of ![![-ε, 1], ![0, -ε]])ᵀ * Matrix.diagonal ![ε ^ 2, 1]) *ᵥ x) =
          -ε * ((ε * x 0 - x 1) ^ 2 + (ε * x 0) ^ 2 + x 1 ^ 2) := by
      rw [dotProduct_diagonal_lyapunov_eq_sum]
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [hid]
    rcases hne with hx0' | hx1'
    · have hpos : 0 < (ε * x 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hε.ne' hx0')
      nlinarith [sq_nonneg (ε * x 0 - x 1), sq_nonneg (x 1)]
    · have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1'
      nlinarith [sq_nonneg (ε * x 0 - x 1), sq_nonneg (ε * x 0)]

/-- The diagonally stable shifted Jordan matrices converge entrywise to
`PaperLib.Matrix.jordanNilpotentTwo`. -/
theorem tendsto_shiftedJordanTwo_jordanNilpotentTwo :
    Filter.Tendsto
      (fun n : ℕ ↦ Matrix.of ![![-(1 / ((n : ℝ) + 1)), 1], ![0, -(1 / ((n : ℝ) + 1))]])
      Filter.atTop (nhds jordanNilpotentTwo) := by
  have hneg : Filter.Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) Filter.atTop (nhds (0 : ℝ)) := by
    rw [← neg_zero]
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hfn : Filter.Tendsto
      (fun n : ℕ ↦ ![![-(1 / ((n : ℝ) + 1)), 1], ![0, -(1 / ((n : ℝ) + 1))]])
      Filter.atTop (nhds ![![(0 : ℝ), 1], ![0, 0]]) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    fin_cases i <;> fin_cases j
    · exact hneg
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact hneg
  exact (continuous_id.matrixOf.tendsto ![![(0 : ℝ), 1], ![0, 0]]).comp hfn

/-- `PaperLib.Matrix.jordanNilpotentTwo` is weakly diagonally semistable on `⊤`. -/
theorem isWeakDiagSemistableOn_jordanNilpotentTwo :
    IsWeakDiagSemistableOn ⊤ jordanNilpotentTwo :=
  isWeakDiagSemistableOn_of_tendsto_isDiagStableOn le_rfl
    tendsto_shiftedJordanTwo_jordanNilpotentTwo isDiagStableOn_shiftedJordanTwo
    (mapsIntoSubspace_top _)

/-- `PaperLib.Matrix.jordanNilpotentTwo` is semistable on `⊤`. -/
theorem isSemistableOn_jordanNilpotentTwo :
    IsSemistableOn ⊤ jordanNilpotentTwo :=
  isSemistableOn_of_tendsto tendsto_shiftedJordanTwo_jordanNilpotentTwo
    (fun n ↦ (isDiagStableOn_shiftedJordanTwo n).isStableOn.isSemistableOn)
    (mapsIntoSubspace_top _)

/-- `PaperLib.Matrix.jordanNilpotentTwo` is **not** diagonally semistable on `⊤`, demonstrating that
diagonal semistability is not closed under entrywise limits of diagonally stable matrices. -/
theorem not_isDiagSemistableOn_jordanNilpotentTwo :
    ¬ IsDiagSemistableOn ⊤ jordanNilpotentTwo := by
  rintro ⟨_, P, ⟨d, hd, rfl⟩, hquad⟩
  have h11 := hquad ![1, 1] trivial
  have hid :
      (![(1 : ℝ), 1] : Fin 2 → ℝ) ⬝ᵥ
          ((Matrix.diagonal d * jordanNilpotentTwo +
            jordanNilpotentTwoᵀ * Matrix.diagonal d) *ᵥ ![1, 1]) =
        2 * d 0 := by
    rw [dotProduct_diagonal_lyapunov_eq_sum, jordanNilpotentTwo_def]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  rw [hid] at h11
  linarith [hd 0]

end Witnesses

end PaperLib.Matrix
