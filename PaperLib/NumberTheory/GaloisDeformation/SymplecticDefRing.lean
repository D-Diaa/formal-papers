module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Symplectic Galois Deformation Algebras, Borel Filtrations, and Balanced Presentations

Linear-algebraic, Fontaine-Laffaille, archimedean, and `MvPowerSeries` foundations of symplectic
`GSp_4` and `sp_4` Galois deformation rings:
1. Block alternating matrix `stdSymplecticJ`, Lie algebras `sp4Submodule` (`finrank = 10`) and
   `gsp4Submodule` (`finrank = 11`), commutator closure, trace vanishing, and splitting.
2. Siegel Borel filtration (`finrank = 6`), opposite unipotent radical (`finrank = 4`), flag
   quotient (`10 - 6 = 4`), Cartan subalgebra (`finrank = 2`), and `ZMod p` root invertibility.
3. Odd complex conjugation `diag(1, 1, -1, -1)`, `+1`/`-1` eigenspaces (`4` and `6`), Euler
   balance `4 - 4 = 0`, and `TaylorWilesStep` presentations (`g = r`, framed `g + 10`).
4. `MvPowerSeries` deformation quotients, Zariski tangent bounds, ground specimens (`p = 11, 13`),
   and sharpness at `I_4`, `p = 5`, and `E_{0,0}`.

## References
* A. Genestier and J. Tilouine (2005), Astérisque **302**, pp. 177-290, §2.2 and Thm. 2.2.7.
* G. Boxer, F. Calegari, T. Gee, and V. Pilloni (2021), Publ. Math. IHÉS **134**, pp. 153-501, §7.2.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.SymplecticDefRing

open scoped Matrix

private theorem mul_fin4 {R : Type*} [CommRing R]
    (M N : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) :
    (M * N) i j = (M i 0) * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j + M i 3 * N 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]

private theorem trace_fin4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    Matrix.trace M = M 0 0 + M 1 1 + M 2 2 + M 3 3 := by
  simp only [Matrix.trace, Fin.sum_univ_four, Matrix.diag_apply]

/-! ### 1. Alternating matrix `J_4` and symplectic Lie algebras `sp_4(R)` and `gsp_4(R)` -/

/-- The standard `4 × 4` block alternating matrix `J_4 = [[0, I_2], [-I_2, 0]]` over `R`. -/
def stdSymplecticJ (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1
    else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then -1 else 0

/-- The standard alternating matrix `stdSymplecticJ R` is skew-symmetric: `J_4ᵀ = -J_4`. -/
@[scoped simp]
theorem transpose_stdSymplecticJ (R : Type*) [CommRing R] :
    (stdSymplecticJ R)ᵀ = -stdSymplecticJ R := by
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp [stdSymplecticJ]

/-- Multiplying `stdSymplecticJ R` by itself yields `-I_4`. -/
@[scoped simp]
theorem mul_stdSymplecticJ_self (R : Type*) [CommRing R] :
    stdSymplecticJ R * stdSymplecticJ R = -(1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals
    rw [mul_fin4]
    simp [stdSymplecticJ]

/-- The square of `stdSymplecticJ R` equals `-I_4` and its trace vanishes. -/
theorem sq_and_trace_stdSymplecticJ (R : Type*) [CommRing R] :
    stdSymplecticJ R ^ 2 = -(1 : Matrix (Fin 4) (Fin 4) R) ∧
      Matrix.trace (stdSymplecticJ R) = 0 := by
  refine ⟨by rw [sq, mul_stdSymplecticJ_self], ?_⟩
  rw [trace_fin4]
  simp [stdSymplecticJ]

/-- The determinant of `stdSymplecticJ R` equals `1`. -/
@[scoped simp]
theorem det_stdSymplecticJ (R : Type*) [CommRing R] :
    (stdSymplecticJ R).det = 1 := by
  rw [Matrix.det_fin_four]
  simp [stdSymplecticJ]

/-- Determinant unit certificate: `det (stdSymplecticJ R)` is a unit in `R`. -/
theorem isUnit_det_stdSymplecticJ (R : Type*) [CommRing R] :
    IsUnit (stdSymplecticJ R).det := by
  rw [det_stdSymplecticJ]
  exact isUnit_one

/-- The `R`-linear alternating relation map `X ↦ Xᵀ * J_4 + J_4 * X` on `4 × 4` matrices. -/
def symplecticRelMap (R : Type*) [CommRing R] :
    Matrix (Fin 4) (Fin 4) R →ₗ[R] Matrix (Fin 4) (Fin 4) R where
  toFun X := Xᵀ * stdSymplecticJ R + stdSymplecticJ R * X
  map_add' X Y := by rw [Matrix.transpose_add, add_mul, mul_add, add_add_add_comm]
  map_smul' r X := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add, RingHom.id_apply]

/-- The symplectic Lie algebra `sp_4(R)` realized as `ker (symplecticRelMap R) ≤ M_4(R)`. -/
def sp4Submodule (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 4) (Fin 4) R) :=
  LinearMap.ker (symplecticRelMap R)

/-- Membership in `sp4Submodule R` is equivalent to `Xᵀ * J_4 + J_4 * X = 0`. -/
@[scoped simp]
theorem mem_sp4Submodule_iff {R : Type*} [CommRing R] (X : Matrix (Fin 4) (Fin 4) R) :
    X ∈ sp4Submodule R ↔ Xᵀ * stdSymplecticJ R + stdSymplecticJ R * X = 0 :=
  LinearMap.mem_ker

private theorem sp4_entry_rels {R : Type*} [CommRing R] {X : Matrix (Fin 4) (Fin 4) R}
    (hX : X ∈ sp4Submodule R) :
    X 2 2 = -X 0 0 ∧ X 2 3 = -X 1 0 ∧ X 3 2 = -X 0 1 ∧ X 3 3 = -X 1 1 ∧
      X 0 3 = X 1 2 ∧ X 2 1 = X 3 0 := by
  rw [mem_sp4Submodule_iff] at hX
  have h02 := congrArg (fun M ↦ M 0 2) hX
  have h03 := congrArg (fun M ↦ M 0 3) hX
  have h12 := congrArg (fun M ↦ M 1 2) hX
  have h13 := congrArg (fun M ↦ M 1 3) hX
  have h23 := congrArg (fun M ↦ M 2 3) hX
  have h01 := congrArg (fun M ↦ M 0 1) hX
  simp only [Matrix.add_apply, mul_fin4, Matrix.transpose_apply, stdSymplecticJ, Matrix.of_apply,
    Matrix.zero_apply] at h02 h03 h12 h13 h23 h01
  norm_num at h02 h03 h12 h13 h23 h01
  refine ⟨by linear_combination h02, by linear_combination h03, by linear_combination h12,
    by linear_combination h13, by linear_combination -h23, by linear_combination h01⟩

/-- Matrix commutator `[X, Y] = X * Y - Y * X` on `Matrix (Fin 4) (Fin 4) R`. -/
def lieBracketMat {R : Type*} [CommRing R] (X Y : Matrix (Fin 4) (Fin 4) R) :
    Matrix (Fin 4) (Fin 4) R := X * Y - Y * X

/-- Every matrix in `sp4Submodule R` has trace zero over any commutative ring `R`. -/
theorem trace_eq_zero_of_mem_sp4 {R : Type*} [CommRing R]
    {X : Matrix (Fin 4) (Fin 4) R} (hX : X ∈ sp4Submodule R) : Matrix.trace X = 0 := by
  obtain ⟨h22, _, _, h33, _, _⟩ := sp4_entry_rels hX
  rw [trace_fin4, h22, h33]
  ring

/-- `10`-parameter linear map `(Fin 10 → R) →ₗ[R] M_4(R)` assembling `[[A, B], [C, -Aᵀ]]`. -/
def sp4MatrixMap (R : Type*) [CommRing R] : (Fin 10 → R) →ₗ[R] Matrix (Fin 4) (Fin 4) R where
  toFun v := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then v 0 else if i = 0 ∧ j = 1 then v 1
    else if i = 1 ∧ j = 0 then v 2 else if i = 1 ∧ j = 1 then v 3
    else if i = 0 ∧ j = 2 then v 4 else if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then v 5
    else if i = 1 ∧ j = 3 then v 6 else if i = 2 ∧ j = 0 then v 7
    else if (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) then v 8 else if i = 3 ∧ j = 1 then v 9
    else if i = 2 ∧ j = 2 then -v 0 else if i = 2 ∧ j = 3 then -v 2
    else if i = 3 ∧ j = 2 then -v 1 else -v 3
  map_add' u v := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp
    all_goals abel
  map_smul' r v := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [mul_neg]

/-- Every matrix parameterized by `sp4MatrixMap R` belongs to `sp4Submodule R`. -/
theorem sp4MatrixMap_mem_sp4 (R : Type*) [CommRing R] (v : Fin 10 → R) :
    sp4MatrixMap R v ∈ sp4Submodule R := by
  rw [mem_sp4Submodule_iff]
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals
    rw [Matrix.add_apply, mul_fin4, mul_fin4]
    simp [sp4MatrixMap, stdSymplecticJ]

/-- Explicit `R`-linear isomorphism `(Fin 10 → R) ≃ₗ[R] sp4Submodule R`. -/
def sp4CoordEquiv (R : Type*) [CommRing R] : (Fin 10 → R) ≃ₗ[R] sp4Submodule R where
  toFun v := ⟨sp4MatrixMap R v, sp4MatrixMap_mem_sp4 R v⟩
  map_add' u v := Subtype.ext ((sp4MatrixMap R).map_add u v)
  map_smul' r v := Subtype.ext ((sp4MatrixMap R).map_smul r v)
  invFun X k :=
    if k = 0 then X.1 0 0 else if k = 1 then X.1 0 1 else if k = 2 then X.1 1 0
    else if k = 3 then X.1 1 1 else if k = 4 then X.1 0 2 else if k = 5 then X.1 0 3
    else if k = 6 then X.1 1 3 else if k = 7 then X.1 2 0 else if k = 8 then X.1 2 1
    else X.1 3 1
  left_inv v := by
    funext k
    fin_cases k
    all_goals simp [sp4MatrixMap]
  right_inv X := by
    obtain ⟨h22, h23, h32, h33, h03, h21⟩ := sp4_entry_rels X.2
    apply Subtype.ext
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [sp4MatrixMap, h22, h23, h32, h33, h03, h21]

/-- The symplectic Lie algebra `sp4Submodule R` is a free `R`-module over every `CommRing R`. -/
theorem free_sp4Submodule (R : Type*) [CommRing R] : Module.Free R (sp4Submodule R) :=
  Module.Free.of_equiv (sp4CoordEquiv R)

/-- Over any nontrivial `CommRing R`, `sp4CoordEquiv R` realizes `sp4MatrixMap R` of rank `10`. -/
theorem finrank_sp4Submodule (R : Type*) [CommRing R] [Nontrivial R] :
    (∀ v : Fin 10 → R, (sp4CoordEquiv R v).1 = sp4MatrixMap R v) ∧
      Module.finrank R (sp4Submodule R) = 10 := by
  refine ⟨fun _ ↦ rfl, ?_⟩
  rw [(sp4CoordEquiv R).symm.finrank_eq, Module.finrank_fin_fun]

/-- The symplectic similitude Lie algebra `gsp_4(R)` cut out by `Xᵀ J_4 + J_4 X ∈ R · J_4`. -/
def gsp4Submodule (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 4) (Fin 4) R) :=
  (Submodule.span R {stdSymplecticJ R}).comap (symplecticRelMap R)

/-- Similitude characterization of membership in `gsp4Submodule R`. -/
theorem mem_gsp4Submodule_iff {R : Type*} [CommRing R] (X : Matrix (Fin 4) (Fin 4) R) :
    X ∈ gsp4Submodule R ↔
      ∃ μ : R, Xᵀ * stdSymplecticJ R + stdSymplecticJ R * X = μ • stdSymplecticJ R := by
  rw [gsp4Submodule, Submodule.mem_comap, Submodule.mem_span_singleton]
  exact ⟨fun ⟨μ, hμ⟩ ↦ ⟨μ, hμ.symm⟩, fun ⟨μ, hμ⟩ ↦ ⟨μ, hμ.symm⟩⟩

/-- Inclusion `sp4Submodule R ≤ gsp4Submodule R` corresponding to similitude multiplier `μ = 0`. -/
theorem sp4_le_gsp4Submodule (R : Type*) [CommRing R] : sp4Submodule R ≤ gsp4Submodule R := by
  intro X hX
  rw [mem_gsp4Submodule_iff]
  rw [mem_sp4Submodule_iff] at hX
  exact ⟨0, by rw [zero_smul, hX]⟩

/-- Commutator `[X, Y]` of any two elements of `gsp4Submodule R` lies in `sp4Submodule R`. -/
theorem lieBracketMat_mem_sp4_of_gsp4 {R : Type*} [CommRing R] {X Y : Matrix (Fin 4) (Fin 4) R}
    (hX : X ∈ gsp4Submodule R) (hY : Y ∈ gsp4Submodule R) : lieBracketMat X Y ∈ sp4Submodule R := by
  obtain ⟨μ, hμ⟩ := (mem_gsp4Submodule_iff X).mp hX
  obtain ⟨ν, hν⟩ := (mem_gsp4Submodule_iff Y).mp hY
  have hXT := eq_sub_of_add_eq hμ
  have hYT := eq_sub_of_add_eq hν
  rw [mem_sp4Submodule_iff, lieBracketMat, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul]
  calc
    (Yᵀ * Xᵀ - Xᵀ * Yᵀ) * stdSymplecticJ R + stdSymplecticJ R * (X * Y - Y * X) =
        Yᵀ * (Xᵀ * stdSymplecticJ R) - Xᵀ * (Yᵀ * stdSymplecticJ R) +
          (stdSymplecticJ R * X) * Y - (stdSymplecticJ R * Y) * X := by
      simp only [sub_mul, mul_sub, Matrix.mul_assoc]
      abel
    _ = Yᵀ * (μ • stdSymplecticJ R - stdSymplecticJ R * X) -
          Xᵀ * (ν • stdSymplecticJ R - stdSymplecticJ R * Y) +
          (μ • stdSymplecticJ R - Xᵀ * stdSymplecticJ R) * Y -
          (ν • stdSymplecticJ R - Yᵀ * stdSymplecticJ R) * X := by
      rw [hXT, hYT]
      simp only [sub_sub_cancel]
    _ = μ • (Yᵀ * stdSymplecticJ R + stdSymplecticJ R * Y) -
          ν • (Xᵀ * stdSymplecticJ R + stdSymplecticJ R * X) := by
      simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, Matrix.mul_assoc]
      abel
    _ = 0 := by rw [hν, hμ, smul_smul, smul_smul, mul_comm, sub_self]

/-- `sp4Submodule R` is closed under the matrix Lie bracket `[X, Y] = X * Y - Y * X`. -/
theorem lieBracketMat_mem_sp4 {R : Type*} [CommRing R] {X Y : Matrix (Fin 4) (Fin 4) R}
    (hX : X ∈ sp4Submodule R) (hY : Y ∈ sp4Submodule R) : lieBracketMat X Y ∈ sp4Submodule R :=
  lieBracketMat_mem_sp4_of_gsp4 (sp4_le_gsp4Submodule R hX) (sp4_le_gsp4Submodule R hY)

/-- Siegel similitude cocharacter generator `diag(1, 1, 0, 0) ∈ gsp_4(R)` with multiplier `1`. -/
def similitudeDiag (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0

/-- `similitudeDiag R` satisfies `symplecticRelMap R (similitudeDiag R) = stdSymplecticJ R`. -/
@[scoped simp]
theorem symplecticRelMap_similitudeDiag (R : Type*) [CommRing R] :
    symplecticRelMap R (similitudeDiag R) = stdSymplecticJ R := by
  ext i j
  change ((similitudeDiag R)ᵀ * stdSymplecticJ R + stdSymplecticJ R * similitudeDiag R) i j =
    stdSymplecticJ R i j
  fin_cases i
  all_goals fin_cases j
  all_goals
    rw [Matrix.add_apply, mul_fin4, mul_fin4]
    simp [similitudeDiag, stdSymplecticJ]

private theorem gsp4_sub_mem_sp4 {R : Type*} [CommRing R] {X : Matrix (Fin 4) (Fin 4) R}
    (hX : X ∈ gsp4Submodule R) : X - (X 0 0 + X 2 2) • similitudeDiag R ∈ sp4Submodule R := by
  obtain ⟨μ, hμ⟩ := (mem_gsp4Submodule_iff X).mp hX
  have h02 := congrArg (fun M ↦ M 0 2) hμ
  simp only [Matrix.add_apply, mul_fin4, Matrix.transpose_apply, stdSymplecticJ, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul] at h02
  norm_num at h02
  rw [sp4Submodule, LinearMap.mem_ker, map_sub, map_smul, symplecticRelMap_similitudeDiag]
  change Xᵀ * stdSymplecticJ R + stdSymplecticJ R * X - _ = 0
  rw [hμ, ← h02, sub_self]

/-- Explicit `R`-linear isomorphism `(Fin 11 → R) ≃ₗ[R] gsp4Submodule R`. -/
def gsp4CoordEquiv (R : Type*) [CommRing R] : (Fin 11 → R) ≃ₗ[R] gsp4Submodule R where
  toFun v := ⟨sp4MatrixMap R (fun k : Fin 10 ↦ v ⟨k.val, by omega⟩) + v 10 • similitudeDiag R, by
    rw [mem_gsp4Submodule_iff]
    refine ⟨v 10, ?_⟩
    change symplecticRelMap R _ = _
    rw [map_add, map_smul, symplecticRelMap_similitudeDiag]
    have h0 : symplecticRelMap R (sp4MatrixMap R (fun k : Fin 10 ↦ v ⟨k.val, by omega⟩)) = 0 :=
      sp4MatrixMap_mem_sp4 R _
    rw [h0, zero_add]⟩
  map_add' u v := by
    apply Subtype.ext
    rw [Submodule.coe_add]
    have hinit : (fun k : Fin 10 ↦ (u + v) ⟨k.val, by omega⟩) =
        (fun k : Fin 10 ↦ u ⟨k.val, by omega⟩) + (fun k : Fin 10 ↦ v ⟨k.val, by omega⟩) := rfl
    change sp4MatrixMap R (fun k : Fin 10 ↦ (u + v) ⟨k.val, by omega⟩) +
        (u + v) 10 • similitudeDiag R = _
    rw [hinit, map_add, Pi.add_apply, add_smul, add_add_add_comm]
  map_smul' r v := by
    apply Subtype.ext
    rw [RingHom.id_apply, SetLike.val_smul]
    have hinit : (fun k : Fin 10 ↦ (r • v) ⟨k.val, by omega⟩) =
        r • (fun k : Fin 10 ↦ v ⟨k.val, by omega⟩) := rfl
    change sp4MatrixMap R (fun k : Fin 10 ↦ (r • v) ⟨k.val, by omega⟩) +
        (r • v) 10 • similitudeDiag R = _
    rw [hinit, map_smul, Pi.smul_apply, smul_assoc, smul_add]
  invFun X k :=
    let μ := X.1 0 0 + X.1 2 2
    if k = 0 then X.1 0 0 - μ else if k = 1 then X.1 0 1 else if k = 2 then X.1 1 0
    else if k = 3 then X.1 1 1 - μ else if k = 4 then X.1 0 2 else if k = 5 then X.1 0 3
    else if k = 6 then X.1 1 3 else if k = 7 then X.1 2 0 else if k = 8 then X.1 2 1
    else if k = 9 then X.1 3 1 else μ
  left_inv v := by
    funext k
    fin_cases k
    all_goals simp [sp4MatrixMap, similitudeDiag]
  right_inv X := by
    have hY := gsp4_sub_mem_sp4 X.2
    obtain ⟨_, h23, h32, h33, h03, h21⟩ := sp4_entry_rels hY
    simp only [Matrix.sub_apply, Matrix.smul_apply, similitudeDiag, Matrix.of_apply,
      smul_eq_mul] at h23 h32 h33 h03 h21
    norm_num at h23 h32 h33 h03 h21
    apply Subtype.ext
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals
      simp only [Matrix.add_apply, Matrix.smul_apply, sp4MatrixMap, LinearMap.coe_mk,
        AddHom.coe_mk, similitudeDiag, Matrix.of_apply, smul_eq_mul]
      norm_num
    all_goals
      first
      | exact h03 | exact h21 | linear_combination -h23 | linear_combination -h32
      | linear_combination -h33

/-- `gsp4Submodule R` is a free `R`-module of rank `11` over every commutative ring `R`. -/
theorem free_gsp4Submodule (R : Type*) [CommRing R] : Module.Free R (gsp4Submodule R) :=
  Module.Free.of_equiv (gsp4CoordEquiv R)

/-- Over any nontrivial `CommRing R`, `gsp4CoordEquiv R` is bijective and `finrank = 11`. -/
theorem finrank_gsp4Submodule (R : Type*) [CommRing R] [Nontrivial R] :
    Function.Bijective (gsp4CoordEquiv R) ∧ Module.finrank R (gsp4Submodule R) = 11 := by
  refine ⟨(gsp4CoordEquiv R).bijective, ?_⟩
  rw [(gsp4CoordEquiv R).symm.finrank_eq, Module.finrank_fin_fun]

/-- Over a characteristic-zero field `K`, `gsp_4(K)` splits directly as `sp_4(K) ⊕ K · I_4`. -/
theorem gsp4_eq_sp4_sup_span_one (K : Type*) [Field K] [CharZero K] :
    sp4Submodule K ⊔ Submodule.span K {(1 : Matrix (Fin 4) (Fin 4) K)} = gsp4Submodule K ∧
      sp4Submodule K ⊓ Submodule.span K {(1 : Matrix (Fin 4) (Fin 4) K)} = ⊥ := by
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  have hone_mem : (1 : Matrix (Fin 4) (Fin 4) K) ∈ gsp4Submodule K :=
    (mem_gsp4Submodule_iff 1).mpr ⟨2, by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      two_smul]⟩
  refine ⟨le_antisymm (sup_le (sp4_le_gsp4Submodule K)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hone_mem))) ?_, eq_bot_iff.mpr ?_⟩
  · intro X hX
    obtain ⟨μ, hμ⟩ := (mem_gsp4Submodule_iff X).mp hX
    have hdiff : X - (μ / 2) • (1 : Matrix (Fin 4) (Fin 4) K) ∈ sp4Submodule K := by
      rw [sp4Submodule, LinearMap.mem_ker, map_sub, map_smul]
      change (Xᵀ * stdSymplecticJ K + stdSymplecticJ K * X) -
        (μ / 2) • ((1 : Matrix (Fin 4) (Fin 4) K)ᵀ * stdSymplecticJ K +
          stdSymplecticJ K * 1) = 0
      rw [hμ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
        ← two_smul K (stdSymplecticJ K), smul_smul, div_mul_cancel₀ μ htwo, sub_self]
    have hspan : (μ / 2) • (1 : Matrix (Fin 4) (Fin 4) K) ∈
        Submodule.span K {(1 : Matrix (Fin 4) (Fin 4) K)} :=
      Submodule.mem_span_singleton.mpr ⟨μ / 2, rfl⟩
    have hsum : X = (X - (μ / 2) • 1) + (μ / 2) • 1 := by abel
    exact hsum ▸ Submodule.add_mem_sup hdiff hspan
  · intro X ⟨hsp, hspan⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hspan
    have htr : Matrix.trace (c • (1 : Matrix (Fin 4) (Fin 4) K)) = 0 :=
      trace_eq_zero_of_mem_sp4 hsp
    rw [trace_fin4] at htr
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at htr
    have hc4 : (4 : K) * c = 0 := by linear_combination htr
    rw [(mul_eq_zero.mp hc4).resolve_left (by norm_num), zero_smul]
    exact Submodule.zero_mem ⊥

/-! ### 2. Siegel Borel filtration, flag quotient `10 - 6 = 4`, and Fontaine-Laffaille weights -/

/-- Strictly lower `4`-coordinate obstruction map `sp4Submodule R →ₗ[R] (Fin 4 → R)`. -/
def borelObstructionMap (R : Type*) [CommRing R] : sp4Submodule R →ₗ[R] (Fin 4 → R) :=
  LinearMap.pi fun k ↦
    (if k = 0 then LinearMap.proj (2 : Fin 10) else if k = 1 then LinearMap.proj 7
      else if k = 2 then LinearMap.proj 8 else LinearMap.proj 9).comp
      (sp4CoordEquiv R).symm.toLinearMap

/-- The Siegel Borel submodule `B_{sp_4}(R) ≤ sp_4(R)` cut out by `borelObstructionMap R`. -/
def borelSp4Submodule (R : Type*) [CommRing R] : Submodule R (sp4Submodule R) :=
  LinearMap.ker (borelObstructionMap R)

/-- Coordinate characterization of membership in `borelSp4Submodule R`. -/
@[scoped simp]
theorem mem_borelSp4Submodule_iff {R : Type*} [CommRing R] (X : sp4Submodule R) :
    X ∈ borelSp4Submodule R ↔
      X.1 1 0 = 0 ∧ X.1 2 0 = 0 ∧ X.1 2 1 = 0 ∧ X.1 3 1 = 0 := by
  rw [borelSp4Submodule, LinearMap.mem_ker]
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩, ?_⟩
  rintro ⟨h0, h1, h2, h3⟩
  funext k
  fin_cases k
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3

/-- Upper-Borel `6`-coordinate projection `sp4Submodule R →ₗ[R] (Fin 6 → R)`. -/
def borelProjMap (R : Type*) [CommRing R] : sp4Submodule R →ₗ[R] (Fin 6 → R) :=
  LinearMap.pi fun k ↦
    (if k = 0 then LinearMap.proj (0 : Fin 10) else if k = 1 then LinearMap.proj 1
      else if k = 2 then LinearMap.proj 3 else if k = 3 then LinearMap.proj 4
      else if k = 4 then LinearMap.proj 5 else LinearMap.proj 6).comp
      (sp4CoordEquiv R).symm.toLinearMap

/-- Explicit `R`-linear isomorphism `(Fin 6 → R) ≃ₗ[R] borelSp4Submodule R`. -/
def borelCoordEquiv (R : Type*) [CommRing R] : (Fin 6 → R) ≃ₗ[R] borelSp4Submodule R where
  toLinearMap :=
    (((sp4CoordEquiv R).toLinearMap.comp (LinearMap.pi fun k ↦
      if k = 0 then LinearMap.proj (0 : Fin 6) else if k = 1 then LinearMap.proj 1
      else if k = 3 then LinearMap.proj 2 else if k = 4 then LinearMap.proj 3
      else if k = 5 then LinearMap.proj 4 else if k = 6 then LinearMap.proj 5
      else 0)).codRestrict (borelSp4Submodule R) (fun v ↦ by
        rw [mem_borelSp4Submodule_iff]
        simp [sp4CoordEquiv, sp4MatrixMap]))
  invFun X := borelProjMap R X.1
  left_inv v := by
    funext k
    fin_cases k
    all_goals simp [borelProjMap]
  right_inv X := by
    apply Subtype.ext
    apply (sp4CoordEquiv R).symm.injective
    dsimp only [LinearMap.codRestrict, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [(sp4CoordEquiv R).symm_apply_apply]
    funext k
    fin_cases k
    all_goals
      first
      | rfl
      | exact (congrFun X.2 0).symm | exact (congrFun X.2 1).symm
      | exact (congrFun X.2 2).symm | exact (congrFun X.2 3).symm

/-- `borelSp4Submodule R` is free and over any nontrivial `CommRing R` has `finrank` `6`. -/
theorem finrank_borelSp4Submodule (R : Type*) [CommRing R] [Nontrivial R] :
    Module.Free R (borelSp4Submodule R) ∧
      (∀ v : Fin 6 → R, borelProjMap R (borelCoordEquiv R v).1 = v) ∧
      Module.finrank R (borelSp4Submodule R) = 6 := by
  refine ⟨Module.Free.of_equiv (borelCoordEquiv R),
    fun v ↦ (borelCoordEquiv R).symm_apply_apply v, ?_⟩
  rw [(borelCoordEquiv R).symm.finrank_eq, Module.finrank_fin_fun]

/-- Strictly lower unipotent complement `U^-_{sp_4}(R) = ker (borelProjMap R) ≤ sp_4(R)`. -/
def unipLowerSubmodule (R : Type*) [CommRing R] : Submodule R (sp4Submodule R) :=
  LinearMap.ker (borelProjMap R)

/-- Explicit `R`-linear isomorphism `(Fin 4 → R) ≃ₗ[R] unipLowerSubmodule R`. -/
def unipLowerEquiv (R : Type*) [CommRing R] : (Fin 4 → R) ≃ₗ[R] unipLowerSubmodule R where
  toLinearMap :=
    (((sp4CoordEquiv R).toLinearMap.comp (LinearMap.pi fun k ↦
      if k = 2 then LinearMap.proj (0 : Fin 4) else if k = 7 then LinearMap.proj 1
      else if k = 8 then LinearMap.proj 2 else if k = 9 then LinearMap.proj 3
      else 0)).codRestrict (unipLowerSubmodule R) (fun w ↦ by
        rw [unipLowerSubmodule, LinearMap.mem_ker]
        funext k
        fin_cases k
        all_goals simp [borelProjMap]))
  invFun X := borelObstructionMap R X.1
  left_inv w := by
    funext k
    fin_cases k
    all_goals simp [borelObstructionMap]
  right_inv X := by
    apply Subtype.ext
    apply (sp4CoordEquiv R).symm.injective
    dsimp only [LinearMap.codRestrict, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [(sp4CoordEquiv R).symm_apply_apply]
    funext k
    fin_cases k
    all_goals
      first
      | rfl
      | exact (congrFun X.2 0).symm | exact (congrFun X.2 1).symm | exact (congrFun X.2 2).symm
      | exact (congrFun X.2 3).symm | exact (congrFun X.2 4).symm | exact (congrFun X.2 5).symm

/-- `unipLowerSubmodule R` is free and over any nontrivial `CommRing R` has `finrank` `4`. -/
theorem finrank_unipLowerSubmodule (R : Type*) [CommRing R] [Nontrivial R] :
    Module.Free R (unipLowerSubmodule R) ∧
      (∀ w : Fin 4 → R, borelObstructionMap R (unipLowerEquiv R w).1 = w) ∧
      Module.finrank R (unipLowerSubmodule R) = 4 := by
  refine ⟨Module.Free.of_equiv (unipLowerEquiv R),
    fun w ↦ (unipLowerEquiv R).symm_apply_apply w, ?_⟩
  rw [(unipLowerEquiv R).symm.finrank_eq, Module.finrank_fin_fun]

/-- Direct-sum complementarity `borelSp4Submodule R ⊔ unipLowerSubmodule R = ⊤` and `⊓ = ⊥`. -/
theorem borelSp4_compl_unipLower (R : Type*) [CommRing R] :
    borelSp4Submodule R ⊔ unipLowerSubmodule R = ⊤ ∧
      borelSp4Submodule R ⊓ unipLowerSubmodule R = ⊥ ∧
      IsCompl (borelSp4Submodule R) (unipLowerSubmodule R) := by
  have hsup : borelSp4Submodule R ⊔ unipLowerSubmodule R = ⊤ := by
    rw [eq_top_iff]
    intro X _
    let XB := borelCoordEquiv R (borelProjMap R X)
    let XU := unipLowerEquiv R (borelObstructionMap R X)
    have hsum : X = XB.1 + XU.1 := by
      apply (sp4CoordEquiv R).symm.injective
      rw [map_add]
      dsimp only [XB, XU, borelCoordEquiv, unipLowerEquiv, LinearEquiv.coe_mk,
        LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [(sp4CoordEquiv R).symm_apply_apply, (sp4CoordEquiv R).symm_apply_apply]
      funext k
      fin_cases k
      all_goals simp [borelProjMap, borelObstructionMap]
    exact hsum ▸ Submodule.add_mem_sup XB.2 XU.2
  have hinf : borelSp4Submodule R ⊓ unipLowerSubmodule R = ⊥ := by
    rw [eq_bot_iff]
    intro X ⟨hB, hU⟩
    apply (sp4CoordEquiv R).symm.injective
    rw [map_zero]
    funext k
    fin_cases k
    all_goals
      first
      | exact congrFun hU 0 | exact congrFun hU 1 | exact congrFun hB 0
      | exact congrFun hU 2 | exact congrFun hU 3 | exact congrFun hU 4
      | exact congrFun hU 5 | exact congrFun hB 1 | exact congrFun hB 2 | exact congrFun hB 3
  exact ⟨hsup, hinf, IsCompl.of_eq hinf hsup⟩

/-- Flag tangent isomorphism `(sp4Submodule R ⧸ borelSp4Submodule R) ≃ₗ[R] (Fin 4 → R)`. -/
noncomputable def sp4FlagEquiv (R : Type*) [CommRing R] :
    (sp4Submodule R ⧸ borelSp4Submodule R) ≃ₗ[R] (Fin 4 → R) :=
  LinearMap.quotKerEquivOfSurjective (borelObstructionMap R) (fun w ↦
    ⟨(unipLowerEquiv R w).1, (unipLowerEquiv R).symm_apply_apply w⟩)

/-- The Siegel flag tangent quotient `sp4Submodule R ⧸ borelSp4Submodule R` has `finrank` `4`. -/
theorem finrank_sp4QuotBorel (R : Type*) [CommRing R] [Nontrivial R] :
    Function.Bijective (sp4FlagEquiv R) ∧
      Module.finrank R (sp4Submodule R ⧸ borelSp4Submodule R) = 4 ∧
      Module.finrank R (sp4Submodule R) - Module.finrank R (borelSp4Submodule R) = 4 := by
  refine ⟨(sp4FlagEquiv R).bijective, ?_, ?_⟩
  · rw [(sp4FlagEquiv R).finrank_eq, Module.finrank_fin_fun]
  · rw [(finrank_sp4Submodule R).2, (finrank_borelSp4Submodule R).2.2]

/-- Strictly lower obstruction projection `gsp4Submodule R →ₗ[R] (Fin 4 → R)` on `gsp_4(R)`. -/
def gsp4LowerMap (R : Type*) [CommRing R] : gsp4Submodule R →ₗ[R] (Fin 4 → R) :=
  LinearMap.pi fun k ↦
    (if k = 0 then LinearMap.proj (2 : Fin 11) else if k = 1 then LinearMap.proj 7
      else if k = 2 then LinearMap.proj 8 else LinearMap.proj 9).comp
      (gsp4CoordEquiv R).symm.toLinearMap

/-- The rank-`7` Siegel Borel submodule `B_{gsp_4}(R) = ker (gsp4LowerMap R) ≤ gsp_4(R)`. -/
def borelGsp4Submodule (R : Type*) [CommRing R] : Submodule R (gsp4Submodule R) :=
  LinearMap.ker (gsp4LowerMap R)

/-- Similitude flag tangent isomorphism `(gsp4Submodule R ⧸ borelGsp4Submodule R) ≃ₗ[R] (Fin 4 → R)`
matching relative dimension `11 - 7 = 4`. -/
noncomputable def gsp4FlagEquiv (R : Type*) [CommRing R] :
    (gsp4Submodule R ⧸ borelGsp4Submodule R) ≃ₗ[R] (Fin 4 → R) :=
  LinearMap.quotKerEquivOfSurjective (gsp4LowerMap R) (fun w ↦ by
    let U := (unipLowerEquiv R w).1
    refine ⟨⟨U.1, sp4_le_gsp4Submodule R U.2⟩, ?_⟩
    have hU : borelObstructionMap R U = w := (unipLowerEquiv R).symm_apply_apply w
    funext k
    fin_cases k
    · exact congrFun hU 0
    · exact congrFun hU 1
    · exact congrFun hU 2
    · exact congrFun hU 3)

/-- Relative flag dimension identity equating the `gsp_4` and `sp_4` Borel flag quotients. -/
theorem finrank_gsp4QuotBorel (R : Type*) [CommRing R] [Nontrivial R] :
    Function.Bijective (gsp4FlagEquiv R) ∧
      (∀ X : borelGsp4Submodule R, gsp4LowerMap R X.1 = 0) ∧
      Module.finrank R (gsp4Submodule R ⧸ borelGsp4Submodule R) = 4 ∧
      Module.finrank R (gsp4Submodule R ⧸ borelGsp4Submodule R) =
        Module.finrank R (sp4Submodule R ⧸ borelSp4Submodule R) := by
  refine ⟨(gsp4FlagEquiv R).bijective, fun X ↦ X.2, ?_, ?_⟩
  · rw [(gsp4FlagEquiv R).finrank_eq, Module.finrank_fin_fun]
  · rw [(gsp4FlagEquiv R).finrank_eq, (sp4FlagEquiv R).finrank_eq]

/-- Rank-`2` diagonal Cartan subalgebra `t_{sp_4}(R) = {diag(t_1, t_2, -t_1, -t_2)} ≤ sp_4(R)`. -/
def cartanSp4Submodule (R : Type*) [CommRing R] : Submodule R (sp4Submodule R) :=
  LinearMap.ker (LinearMap.pi fun k : Fin 8 ↦
    (if k = 0 then LinearMap.proj (1 : Fin 10) else if k = 1 then LinearMap.proj 2
      else if k = 2 then LinearMap.proj 4 else if k = 3 then LinearMap.proj 5
      else if k = 4 then LinearMap.proj 6 else if k = 5 then LinearMap.proj 7
      else if k = 6 then LinearMap.proj 8 else LinearMap.proj 9).comp
      (sp4CoordEquiv R).symm.toLinearMap)

/-- Explicit `R`-linear isomorphism `(Fin 2 → R) ≃ₗ[R] cartanSp4Submodule R`. -/
def cartanCoordEquiv (R : Type*) [CommRing R] : (Fin 2 → R) ≃ₗ[R] cartanSp4Submodule R where
  toLinearMap :=
    (((sp4CoordEquiv R).toLinearMap.comp (LinearMap.pi fun k ↦
      if k = 0 then LinearMap.proj (0 : Fin 2)
      else if k = 3 then LinearMap.proj 1 else 0)).codRestrict (cartanSp4Submodule R) (fun t ↦ by
        rw [cartanSp4Submodule, LinearMap.mem_ker]
        funext k
        fin_cases k
        all_goals simp))
  invFun X k := if k = 0 then X.1.1 0 0 else X.1.1 1 1
  left_inv t := by
    funext k
    fin_cases k
    all_goals simp [sp4CoordEquiv, sp4MatrixMap]
  right_inv X := by
    apply Subtype.ext
    apply (sp4CoordEquiv R).symm.injective
    dsimp only [LinearMap.codRestrict, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [(sp4CoordEquiv R).symm_apply_apply]
    funext k
    fin_cases k
    all_goals
      first
      | rfl
      | exact (congrFun X.2 0).symm | exact (congrFun X.2 1).symm | exact (congrFun X.2 2).symm
      | exact (congrFun X.2 3).symm | exact (congrFun X.2 4).symm | exact (congrFun X.2 5).symm
      | exact (congrFun X.2 6).symm | exact (congrFun X.2 7).symm

/-- Over any nontrivial `CommRing R`, `cartanCoordEquiv R` is bijective and `finrank = 2`. -/
theorem finrank_cartanSp4Submodule (R : Type*) [CommRing R] [Nontrivial R] :
    Function.Bijective (cartanCoordEquiv R) ∧
      Module.Free R (cartanSp4Submodule R) ∧
      Module.finrank R (cartanSp4Submodule R) = 2 := by
  refine ⟨(cartanCoordEquiv R).bijective, Module.Free.of_equiv (cartanCoordEquiv R), ?_⟩
  rw [(cartanCoordEquiv R).symm.finrank_eq, Module.finrank_fin_fun]

/-- Hodge-Tate weight quadruple `w = (w_0, w_1, w_2, w_3) ∈ ℤ^4` for a symplectic representation. -/
structure SymplecticHodgeQuad where
  /-- Largest Hodge-Tate weight `w_0`. -/
  w0 : ℤ
  /-- Second Hodge-Tate weight `w_1`. -/
  w1 : ℤ
  /-- Third Hodge-Tate weight `w_2`. -/
  w2 : ℤ
  /-- Smallest Hodge-Tate weight `w_3`. -/
  w3 : ℤ

/-- Extensionality for `SymplecticHodgeQuad`. -/
@[scoped ext]
theorem symplecticHodgeQuad_ext {u v : SymplecticHodgeQuad}
    (h0 : u.w0 = v.w0) (h1 : u.w1 = v.w1) (h2 : u.w2 = v.w2) (h3 : u.w3 = v.w3) : u = v := by
  cases u
  cases v
  subst h0 h1 h2 h3
  rfl

/-- Genus-`2` Siegel modular weight quadruple `(k_1 + k_2 - 3, k_1 - 1, k_2 - 2, 0)`. -/
def siegelWeightQuad (k1 k2 : ℤ) : SymplecticHodgeQuad := ⟨k1 + k2 - 3, k1 - 1, k2 - 2, 0⟩

/-- The four positive `C_2 = Sp_4` root weight differences of a Hodge-Tate quadruple `w`. -/
def posRootDiff (w : SymplecticHodgeQuad) (i : Fin 4) : ℤ :=
  if i = 0 then w.w0 - w.w1 else if i = 1 then w.w1 - w.w2
  else if i = 2 then w.w0 - w.w2 else w.w0 - w.w3

/-- Regularity and symplectic self-duality `w_3 < w_2 < w_1 < w_0` and `w_0 + w_3 = w_1 + w_2`. -/
def IsSymplecticQuad (w : SymplecticHodgeQuad) : Prop :=
  w.w3 < w.w2 ∧ w.w2 < w.w1 ∧ w.w1 < w.w0 ∧ w.w0 + w.w3 = w.w1 + w.w2

/-- Fontaine-Laffaille range at `p > 7`: `IsSymplecticQuad w` and `w_0 - w_3 ≤ p - 2`. -/
def IsCrystallineRange (p : ℕ) (w : SymplecticHodgeQuad) : Prop :=
  7 < p ∧ IsSymplecticQuad w ∧ w.w0 - w.w3 ≤ (p : ℤ) - 2

/-- `siegelWeightQuad k1 k2` is regular symplectic iff `3 ≤ k2` and `k2 ≤ k1`. -/
theorem isSymplecticQuad_siegel_iff (k1 k2 : ℤ) :
    IsSymplecticQuad (siegelWeightQuad k1 k2) ↔ 3 ≤ k2 ∧ k2 ≤ k1 := by
  simp only [IsSymplecticQuad, siegelWeightQuad]
  omega

/-- Positive `C_2` root differences of a regular symplectic quadruple lie in `[1, w_0 - w_3]`. -/
theorem posRootDiff_bounds {w : SymplecticHodgeQuad} (hw : IsSymplecticQuad w) (i : Fin 4) :
    1 ≤ posRootDiff w i ∧ posRootDiff w i ≤ w.w0 - w.w3 ∧ 3 ≤ w.w0 - w.w3 := by
  rcases hw with ⟨h32, h21, h10, hsum⟩
  fin_cases i
  all_goals
    simp only [posRootDiff]
    norm_num
    omega

/-- In the Fontaine-Laffaille range at `p > 7`, every `posRootDiff w i` is a unit in `ZMod p`. -/
theorem isUnit_posRootDiff_zmod {p : ℕ} [Fact p.Prime] {w : SymplecticHodgeQuad}
    (hFL : IsCrystallineRange p w) (i : Fin 4) :
    IsUnit ((posRootDiff w i : ℤ) : ZMod p) := by
  rcases hFL with ⟨hp7, hreg, hspan⟩
  obtain ⟨hlo, hhi, _⟩ := posRootDiff_bounds hreg i
  set d : ℕ := (posRootDiff w i).natAbs
  have hd_eq : (d : ℤ) = posRootDiff w i := Int.natAbs_of_nonneg (by omega)
  have hp : p.Prime := Fact.out
  have hcop : d.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  rw [← hd_eq, Int.cast_natCast, ZMod.isUnit_iff_coprime]
  exact hcop

/-! ### 3. Odd symplectic complex conjugation `diag(1, 1, -1, -1)` and Euler balance -/

/-- Odd symplectic complex conjugation matrix `c_odd = diag(1, 1, -1, -1)` over `R`. -/
def oddComplexConj (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1
    else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then -1 else 0

/-- `oddComplexConj R` is an involution (`c_odd ^ 2 = I_4`) with trace `0` and determinant `1`. -/
theorem oddComplexConj_involution (R : Type*) [CommRing R] :
    oddComplexConj R * oddComplexConj R = 1 ∧ oddComplexConj R ^ 2 = 1 ∧
      Matrix.trace (oddComplexConj R) = 0 ∧ (oddComplexConj R).det = 1 := by
  have hmul : oddComplexConj R * oddComplexConj R = 1 := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals
      rw [mul_fin4]
      simp [oddComplexConj]
  refine ⟨hmul, by rw [sq, hmul], ?_, ?_⟩
  · rw [trace_fin4]
    simp [oddComplexConj]
  · rw [Matrix.det_fin_four]
    simp [oddComplexConj]

/-- `oddComplexConj R` has symplectic multiplier `-1`: `c_oddᵀ * J_4 * c_odd = -J_4`. -/
@[scoped simp]
theorem oddComplexConj_similitude (R : Type*) [CommRing R] :
    (oddComplexConj R)ᵀ * stdSymplecticJ R * oddComplexConj R = -stdSymplecticJ R := by
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals
    rw [mul_fin4]
    simp only [mul_fin4, Matrix.transpose_apply, oddComplexConj, stdSymplecticJ, Matrix.of_apply,
      Matrix.neg_apply]
    norm_num

/-- Conjugation `X ↦ c_odd * X * c_odd` preserves `sp4Submodule R` over any `CommRing R`. -/
theorem oddComplexConj_mem_sp4 {R : Type*} [CommRing R] {X : Matrix (Fin 4) (Fin 4) R}
    (hX : X ∈ sp4Submodule R) : oddComplexConj R * X * oddComplexConj R ∈ sp4Submodule R := by
  obtain ⟨h22, h23, h32, h33, h03, h21⟩ := sp4_entry_rels hX
  rw [mem_sp4Submodule_iff]
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals
    rw [Matrix.add_apply, mul_fin4, mul_fin4]
    simp only [Matrix.transpose_apply, mul_fin4, oddComplexConj, stdSymplecticJ, Matrix.of_apply,
      Matrix.zero_apply]
    norm_num
    try rw [h22]
    try rw [h23]
    try rw [h32]
    try rw [h33]
    try rw [h03]
    try rw [h21]
  all_goals ring

/-- The `R`-linear adjoint involution `X ↦ c_odd * X * c_odd` on `sp4Submodule R`. -/
def adjointOddMap (R : Type*) [CommRing R] : sp4Submodule R →ₗ[R] sp4Submodule R where
  toFun X := ⟨oddComplexConj R * X.1 * oddComplexConj R, oddComplexConj_mem_sp4 X.2⟩
  map_add' X Y := Subtype.ext (by simp only [mul_add, add_mul, Submodule.coe_add])
  map_smul' r X := Subtype.ext (by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, SetLike.val_smul])

/-- `adjointOddMap R` is involutive on `sp4Submodule R`. -/
@[scoped simp]
theorem adjointOddMap_involutive (R : Type*) [CommRing R] (X : sp4Submodule R) :
    adjointOddMap R (adjointOddMap R X) = X := by
  have hinv : oddComplexConj R * oddComplexConj R = 1 := (oddComplexConj_involution R).1
  apply Subtype.ext
  change oddComplexConj R * (oddComplexConj R * X.1 * oddComplexConj R) * oddComplexConj R = X.1
  calc
    oddComplexConj R * (oddComplexConj R * X.1 * oddComplexConj R) * oddComplexConj R =
        (oddComplexConj R * oddComplexConj R) * X.1 * (oddComplexConj R * oddComplexConj R) := by
      simp only [Matrix.mul_assoc]
    _ = X.1 := by rw [hinv, Matrix.one_mul, Matrix.mul_one]

/-- Off-diagonal coordinate projection `sp4Submodule R →ₗ[R] (Fin 6 → R)` reading `(B, C)`. -/
def sp4OffProj (R : Type*) [CommRing R] : sp4Submodule R →ₗ[R] (Fin 6 → R) :=
  LinearMap.pi fun k ↦
    (if k = 0 then LinearMap.proj (4 : Fin 10) else if k = 1 then LinearMap.proj 5
      else if k = 2 then LinearMap.proj 6 else if k = 3 then LinearMap.proj 7
      else if k = 4 then LinearMap.proj 8 else LinearMap.proj 9).comp
      (sp4CoordEquiv R).symm.toLinearMap

/-- Diagonal-block coordinate projection `sp4Submodule R →ₗ[R] (Fin 4 → R)` reading `A`. -/
def sp4DiagProj (R : Type*) [CommRing R] : sp4Submodule R →ₗ[R] (Fin 4 → R) :=
  LinearMap.pi fun k ↦
    (if k = 0 then LinearMap.proj (0 : Fin 10) else if k = 1 then LinearMap.proj 1
      else if k = 2 then LinearMap.proj 2 else LinearMap.proj 3).comp
      (sp4CoordEquiv R).symm.toLinearMap

/-- Rank-`4` block-diagonal submodule `[[A, 0], [0, -Aᵀ]] ≤ sp4Submodule R`. -/
def sp4DiagSubmodule (R : Type*) [CommRing R] : Submodule R (sp4Submodule R) :=
  LinearMap.ker (sp4OffProj R)

/-- Rank-`6` off-diagonal submodule `[[0, B], [C, 0]] ≤ sp4Submodule R`. -/
def sp4AntiSubmodule (R : Type*) [CommRing R] : Submodule R (sp4Submodule R) :=
  LinearMap.ker (sp4DiagProj R)

/-- Explicit `R`-linear isomorphism `(Fin 4 → R) ≃ₗ[R] sp4DiagSubmodule R`. -/
def sp4DiagEquiv (R : Type*) [CommRing R] : (Fin 4 → R) ≃ₗ[R] sp4DiagSubmodule R where
  toLinearMap :=
    (((sp4CoordEquiv R).toLinearMap.comp (LinearMap.pi fun k ↦
      if k = 0 then LinearMap.proj (0 : Fin 4) else if k = 1 then LinearMap.proj 1
      else if k = 2 then LinearMap.proj 2 else if k = 3 then LinearMap.proj 3
      else 0)).codRestrict (sp4DiagSubmodule R) (fun a ↦ by
        rw [sp4DiagSubmodule, LinearMap.mem_ker]
        funext k
        fin_cases k
        all_goals simp [sp4OffProj]))
  invFun X := sp4DiagProj R X.1
  left_inv a := by
    funext k
    fin_cases k
    all_goals simp [sp4DiagProj]
  right_inv X := by
    apply Subtype.ext
    apply (sp4CoordEquiv R).symm.injective
    dsimp only [LinearMap.codRestrict, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [(sp4CoordEquiv R).symm_apply_apply]
    funext k
    fin_cases k
    all_goals
      first
      | rfl
      | exact (congrFun X.2 0).symm | exact (congrFun X.2 1).symm | exact (congrFun X.2 2).symm
      | exact (congrFun X.2 3).symm | exact (congrFun X.2 4).symm | exact (congrFun X.2 5).symm

/-- Explicit `R`-linear isomorphism `(Fin 6 → R) ≃ₗ[R] sp4AntiSubmodule R`. -/
def sp4AntiEquiv (R : Type*) [CommRing R] : (Fin 6 → R) ≃ₗ[R] sp4AntiSubmodule R where
  toLinearMap :=
    (((sp4CoordEquiv R).toLinearMap.comp (LinearMap.pi fun k ↦
      if k = 4 then LinearMap.proj (0 : Fin 6) else if k = 5 then LinearMap.proj 1
      else if k = 6 then LinearMap.proj 2 else if k = 7 then LinearMap.proj 3
      else if k = 8 then LinearMap.proj 4 else if k = 9 then LinearMap.proj 5
      else 0)).codRestrict (sp4AntiSubmodule R) (fun b ↦ by
        rw [sp4AntiSubmodule, LinearMap.mem_ker]
        funext k
        fin_cases k
        all_goals simp [sp4DiagProj]))
  invFun X := sp4OffProj R X.1
  left_inv b := by
    funext k
    fin_cases k
    all_goals simp [sp4OffProj]
  right_inv X := by
    apply Subtype.ext
    apply (sp4CoordEquiv R).symm.injective
    dsimp only [LinearMap.codRestrict, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [(sp4CoordEquiv R).symm_apply_apply]
    funext k
    fin_cases k
    all_goals
      first
      | rfl
      | exact (congrFun X.2 0).symm | exact (congrFun X.2 1).symm
      | exact (congrFun X.2 2).symm | exact (congrFun X.2 3).symm

/-- Direct-sum splitting `sp4DiagSubmodule R ⊔ sp4AntiSubmodule R = ⊤` with ranks `4` and `6`. -/
theorem sp4Diag_compl_anti (R : Type*) [CommRing R] [Nontrivial R] :
    sp4DiagSubmodule R ⊔ sp4AntiSubmodule R = ⊤ ∧ sp4DiagSubmodule R ⊓ sp4AntiSubmodule R = ⊥ ∧
      Module.finrank R (sp4DiagSubmodule R) = 4 ∧ Module.finrank R (sp4AntiSubmodule R) = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro X _
    let XD := sp4DiagEquiv R (sp4DiagProj R X)
    let XA := sp4AntiEquiv R (sp4OffProj R X)
    have hsum : X = XD.1 + XA.1 := by
      apply (sp4CoordEquiv R).symm.injective
      rw [map_add]
      dsimp only [XD, XA, sp4DiagEquiv, sp4AntiEquiv, LinearEquiv.coe_mk,
        LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [(sp4CoordEquiv R).symm_apply_apply, (sp4CoordEquiv R).symm_apply_apply]
      funext k
      fin_cases k
      all_goals simp [sp4DiagProj, sp4OffProj]
    exact hsum ▸ Submodule.add_mem_sup XD.2 XA.2
  · rw [eq_bot_iff]
    intro X ⟨hO, hD⟩
    apply (sp4CoordEquiv R).symm.injective
    rw [map_zero]
    funext k
    fin_cases k
    all_goals
      first
      | exact congrFun hD 0 | exact congrFun hD 1 | exact congrFun hD 2 | exact congrFun hD 3
      | exact congrFun hO 0 | exact congrFun hO 1 | exact congrFun hO 2 | exact congrFun hO 3
      | exact congrFun hO 4 | exact congrFun hO 5
  · rw [(sp4DiagEquiv R).symm.finrank_eq, Module.finrank_fin_fun]
  · rw [(sp4AntiEquiv R).symm.finrank_eq, Module.finrank_fin_fun]

/-- Oddness codimension quotient `(sp4Submodule R ⧸ sp4DiagSubmodule R) ≃ₗ[R] (Fin 6 → R)`. -/
noncomputable def oddQuotEquiv (R : Type*) [CommRing R] :
    (sp4Submodule R ⧸ sp4DiagSubmodule R) ≃ₗ[R] (Fin 6 → R) :=
  LinearMap.quotKerEquivOfSurjective (sp4OffProj R) (fun b ↦
    ⟨(sp4AntiEquiv R b).1, (sp4AntiEquiv R).symm_apply_apply b⟩)

/-- `oddQuotEquiv R` has `finrank` `6` and `sp4DiagEquiv`/`sp4AntiEquiv` split the projections. -/
theorem finrank_oddQuot (R : Type*) [CommRing R] [Nontrivial R] :
    Function.Bijective (oddQuotEquiv R) ∧
      Module.finrank R (sp4Submodule R ⧸ sp4DiagSubmodule R) = 6 ∧
      (∀ a : Fin 4 → R, sp4DiagProj R (sp4DiagEquiv R a).1 = a) ∧
      (∀ b : Fin 6 → R, sp4OffProj R (sp4AntiEquiv R b).1 = b) := by
  refine ⟨(oddQuotEquiv R).bijective, ?_, fun a ↦ (sp4DiagEquiv R).symm_apply_apply a,
    fun b ↦ (sp4AntiEquiv R).symm_apply_apply b⟩
  rw [(oddQuotEquiv R).finrank_eq, Module.finrank_fin_fun]

/-- The `+1`-eigenspace `{X ∈ sp_4(R) : Ad(c_odd)(X) = X}` of `adjointOddMap R`. -/
def sp4PlusSubmodule (R : Type*) [CommRing R] : Submodule R (sp4Submodule R) :=
  LinearMap.ker (adjointOddMap R - (1 : Module.End R (sp4Submodule R)))

/-- The `-1`-eigenspace `{X ∈ sp_4(R) : Ad(c_odd)(X) = -X}` of `adjointOddMap R`. -/
def sp4MinusSubmodule (R : Type*) [CommRing R] : Submodule R (sp4Submodule R) :=
  LinearMap.ker (adjointOddMap R + (1 : Module.End R (sp4Submodule R)))

private theorem adjointOdd_coords {R : Type*} [CommRing R] (v : Fin 10 → R) :
    (sp4CoordEquiv R).symm (adjointOddMap R (sp4CoordEquiv R v)) =
      fun k ↦ if k.val < 4 then v k else -v k := by
  funext k
  fin_cases k
  all_goals
    simp only [sp4CoordEquiv, LinearEquiv.coe_symm_mk, LinearEquiv.coe_mk, adjointOddMap,
      LinearMap.coe_mk, AddHom.coe_mk]
    norm_num
    rw [mul_fin4]
    simp [mul_fin4, oddComplexConj, sp4MatrixMap]

/-- Over a characteristic-zero field `K`, the `+1` and `-1` eigenspaces of `Ad(c_odd)` equal the
block-diagonal (`finrank = 4`) and off-diagonal (`finrank = 6`) submodules. -/
theorem sp4_odd_eigenspaces (K : Type*) [Field K] [CharZero K] :
    sp4PlusSubmodule K = sp4DiagSubmodule K ∧ sp4MinusSubmodule K = sp4AntiSubmodule K ∧
      Module.finrank K (sp4PlusSubmodule K) = 4 ∧ Module.finrank K (sp4MinusSubmodule K) = 6 := by
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  have hplus : sp4PlusSubmodule K = sp4DiagSubmodule K := by
    ext X
    rw [sp4PlusSubmodule, LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
    set v := (sp4CoordEquiv K).symm X
    have hv : X = sp4CoordEquiv K v := ((sp4CoordEquiv K).apply_symm_apply X).symm
    constructor
    · intro hfix
      have hc : (sp4CoordEquiv K).symm (adjointOddMap K (sp4CoordEquiv K v)) = v := by
        rw [← hv, hfix]
      rw [adjointOdd_coords] at hc
      have hv_late : ∀ k : Fin 10, ¬ k.val < 4 → v k = 0 := fun k hk ↦ by
        have hck := congrFun hc k
        simp only [hk, ↓reduceIte] at hck
        exact (mul_eq_zero.mp (show (2 : K) * v k = 0 by linear_combination -hck)).resolve_left htwo
      rw [sp4DiagSubmodule, LinearMap.mem_ker, hv]
      funext j
      fin_cases j
      all_goals
        simp only [sp4OffProj, LinearMap.pi_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, Pi.zero_apply]
        norm_num
        exact hv_late _ (by decide)
    · intro hD
      have hOff : sp4OffProj K (sp4CoordEquiv K v) = 0 := hv ▸ hD
      have h4 : v 4 = 0 := by simpa [sp4OffProj] using congrFun hOff 0
      have h5 : v 5 = 0 := by simpa [sp4OffProj] using congrFun hOff 1
      have h6 : v 6 = 0 := by simpa [sp4OffProj] using congrFun hOff 2
      have h7 : v 7 = 0 := by simpa [sp4OffProj] using congrFun hOff 3
      have h8 : v 8 = 0 := by simpa [sp4OffProj] using congrFun hOff 4
      have h9 : v 9 = 0 := by simpa [sp4OffProj] using congrFun hOff 5
      apply (sp4CoordEquiv K).symm.injective
      rw [hv, adjointOdd_coords, (sp4CoordEquiv K).symm_apply_apply]
      funext k
      fin_cases k
      all_goals simp [h4, h5, h6, h7, h8, h9]
  have hminus : sp4MinusSubmodule K = sp4AntiSubmodule K := by
    ext X
    rw [sp4MinusSubmodule, LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self,
      add_eq_zero_iff_eq_neg]
    set v := (sp4CoordEquiv K).symm X
    have hv : X = sp4CoordEquiv K v := ((sp4CoordEquiv K).apply_symm_apply X).symm
    constructor
    · intro hanti
      have hc : (sp4CoordEquiv K).symm (adjointOddMap K (sp4CoordEquiv K v)) = -v := by
        rw [← hv, hanti, map_neg]
      rw [adjointOdd_coords] at hc
      have hv_early : ∀ k : Fin 10, k.val < 4 → v k = 0 := fun k hk ↦ by
        have hck := congrFun hc k
        simp only [hk, ↓reduceIte, Pi.neg_apply] at hck
        exact (mul_eq_zero.mp (show (2 : K) * v k = 0 by linear_combination hck)).resolve_left htwo
      rw [sp4AntiSubmodule, LinearMap.mem_ker, hv]
      funext j
      fin_cases j
      all_goals
        simp only [sp4DiagProj, LinearMap.pi_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, Pi.zero_apply]
        norm_num
        exact hv_early _ (by decide)
    · intro hA
      have hDiag : sp4DiagProj K (sp4CoordEquiv K v) = 0 := hv ▸ hA
      have h0 : v 0 = 0 := by simpa [sp4DiagProj] using congrFun hDiag 0
      have h1 : v 1 = 0 := by simpa [sp4DiagProj] using congrFun hDiag 1
      have h2 : v 2 = 0 := by simpa [sp4DiagProj] using congrFun hDiag 2
      have h3 : v 3 = 0 := by simpa [sp4DiagProj] using congrFun hDiag 3
      apply (sp4CoordEquiv K).symm.injective
      rw [hv, adjointOdd_coords, map_neg, (sp4CoordEquiv K).symm_apply_apply]
      funext k
      fin_cases k
      all_goals simp [h0, h1, h2, h3]
  obtain ⟨_, _, hd4, ha6⟩ := sp4Diag_compl_anti K
  exact ⟨hplus, hminus, hplus.symm ▸ hd4, hminus.symm ▸ ha6⟩

/-- Local Fontaine-Laffaille crystalline tangent excess `finrank (sp_4 ⧸ B_{sp_4})` over `K`. -/
noncomputable def crystallineExcess (K : Type*) [Field K] : ℕ :=
  Module.finrank K (sp4Submodule K ⧸ borelSp4Submodule K)

/-- Archimedean real Galois invariant rank `finrank (sp_4^{Ad(c_odd) = +1})` over `K`. -/
noncomputable def oddFixedRank (K : Type*) [Field K] : ℕ :=
  Module.finrank K (sp4PlusSubmodule K)

/-- Local Taylor-Wiles tame inertia torus rank `finrank t_{sp_4}` over `K`. -/
noncomputable def diamondTorusRank (K : Type*) [Field K] : ℕ :=
  Module.finrank K (cartanSp4Submodule K)

/-- Global Greenberg-Wiles Euler balance at minimal level. -/
noncomputable def eulerBalance (K : Type*) [Field K] (h0Global h0Dual : ℕ) : ℤ :=
  (h0Global : ℤ) - (h0Dual : ℤ) + (crystallineExcess K : ℤ) - (oddFixedRank K : ℤ)

/-- Genestier-Tilouine / BCGP Section 7.2 minimal Euler balance `4 - 4 = 0`. -/
theorem eulerBalance_eq_zero (K : Type*) [Field K] [CharZero K] :
    crystallineExcess K = 4 ∧ oddFixedRank K = 4 ∧
      diamondTorusRank K = 2 ∧ eulerBalance K 0 0 = 0 := by
  have hc : crystallineExcess K = 4 := (finrank_sp4QuotBorel K).2.1
  have ho : oddFixedRank K = 4 := (sp4_odd_eigenspaces K).2.2.1
  have hd : diamondTorusRank K = 2 := (finrank_cartanSp4Submodule K).2.2
  refine ⟨hc, ho, hd, ?_⟩
  simp [eulerBalance, hc, ho]

/-- Auxiliary Taylor-Wiles step at residue prime `p`, congruence exponent `N ≥ 1`, prime count `q`,
residual dual-Selmer defect `d*`, Hodge-Tate quadruple `w`, and auxiliary prime tuple `Q_N`. -/
structure TaylorWilesStep where
  /-- Odd residue prime `p`. -/
  residuePrime : ℕ
  /-- Congruence exponent `N` in `q_v ≡ 1 (mod p^N)`. -/
  levelExp : ℕ
  /-- Number `q = |Q_N|` of auxiliary Taylor-Wiles primes. -/
  cardPrimes : ℕ
  /-- Residual relaxed dual-Selmer dimension `h^1_{S*_{Q_N}}`. -/
  dualSelmerDim : ℕ
  /-- Regular symplectic Hodge-Tate weight quadruple at `p`. -/
  hodge : SymplecticHodgeQuad
  /-- Distinct auxiliary primes `q_i` in `Q_N`. -/
  auxPrime : Fin cardPrimes → ℕ

/-- Extensionality for `TaylorWilesStep`. -/
@[scoped ext (iff := false)]
theorem taylorWilesStep_ext {S T : TaylorWilesStep}
    (hp : S.residuePrime = T.residuePrime) (hN : S.levelExp = T.levelExp)
    (hc : S.cardPrimes = T.cardPrimes) (hd : S.dualSelmerDim = T.dualSelmerDim)
    (hw : S.hodge = T.hodge)
    (hq : ∀ i : Fin S.cardPrimes, S.auxPrime i = T.auxPrime (Fin.cast hc i)) : S = T := by
  cases S
  cases T
  simp only at hp hN hc hd hw hq
  subst hp hN hc hd hw
  congr
  funext i
  exact hq i

/-- Arithmetic admissibility predicate for a symplectic `TaylorWilesStep`. -/
def IsSiegelStep (S : TaylorWilesStep) : Prop :=
  IsCrystallineRange S.residuePrime S.hodge ∧ 1 ≤ S.levelExp ∧ 1 ≤ S.cardPrimes ∧
    Function.Injective S.auxPrime ∧
    ∀ i : Fin S.cardPrimes,
      Nat.Prime (S.auxPrime i) ∧ S.auxPrime i % (S.residuePrime ^ S.levelExp) = 1

/-- Relaxed Greenberg-Wiles tangent generator count `g_{Q_N}` for a `TaylorWilesStep` `S`. -/
noncomputable def twGenCount (K : Type*) [Field K] (S : TaylorWilesStep) : ℕ :=
  S.dualSelmerDim + crystallineExcess K + diamondTorusRank K * S.cardPrimes - oddFixedRank K

/-- Augmented Taylor-Wiles relation count `r_{Q_N}` combining `d*` and `2 q` inertia relations. -/
noncomputable def twRelCount (K : Type*) [Field K] (S : TaylorWilesStep) : ℕ :=
  S.dualSelmerDim + diamondTorusRank K * S.cardPrimes

/-- Framed symplectic Taylor-Wiles generator count `g^□_{Q_N} = g_{Q_N} + finrank sp_4`. -/
noncomputable def twFramedCount (K : Type*) [Field K] (S : TaylorWilesStep) : ℕ :=
  twGenCount K S + Module.finrank K (sp4Submodule K)

/-- **Genestier-Tilouine Theorem 2.2.7 / BCGP Section 7.2 Balanced Presentation Theorem**:
`twGenCount K S = twRelCount K S = d* + 2 q`, with framed generator count `r_{Q_N} + 10`. -/
theorem balanced_tw_presentation (K : Type*) [Field K] [CharZero K] (S : TaylorWilesStep) :
    twGenCount K S = twRelCount K S ∧
      twRelCount K S = S.dualSelmerDim + 2 * S.cardPrimes ∧
      twFramedCount K S = twRelCount K S + 10 := by
  obtain ⟨hc, ho, hd, _⟩ := eulerBalance_eq_zero K
  have hsp : Module.finrank K (sp4Submodule K) = 10 := (finrank_sp4Submodule K).2
  refine ⟨?_, by simp only [twRelCount, hd], ?_⟩
  · simp only [twGenCount, twRelCount, hc, ho]
    omega
  · simp only [twFramedCount, twGenCount, twRelCount, hc, ho, hsp]
    omega

/-! ### 4. `MvPowerSeries` deformation quotients, ground specimens (`p = 11, 13`), & sharpness -/

/-- Augmentation ideal `ker constantCoeff` of `MvPowerSeries (Fin g) O`. -/
noncomputable def augSeriesIdeal (O : Type*) [CommRing O] (g : ℕ) :
    Ideal (MvPowerSeries (Fin g) O) :=
  RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin g) (R := O))

/-- Membership in `augSeriesIdeal O g` is vanishing of the constant coefficient. -/
@[scoped simp]
theorem mem_augSeriesIdeal_iff {O : Type*} [CommRing O] {g : ℕ}
    {f : MvPowerSeries (Fin g) O} :
    f ∈ augSeriesIdeal O g ↔ MvPowerSeries.constantCoeff f = 0 := Iff.rfl

/-- Ideal of formal power-series deformation relations generated by `rel`. -/
noncomputable def relSeriesIdeal {O : Type*} [CommRing O] {g r : ℕ}
    (rel : Fin r → MvPowerSeries (Fin g) O) : Ideal (MvPowerSeries (Fin g) O) :=
  Ideal.span (Set.range rel)

/-- Universal augmentation ring homomorphism `(MvPowerSeries (Fin g) O ⧸ relSeriesIdeal rel) →+* O`
for any relation family `rel` with zero constant terms. -/
noncomputable def defAugmentHom {O : Type*} [CommRing O] {g r : ℕ}
    (rel : Fin r → MvPowerSeries (Fin g) O) (hrel : ∀ j : Fin r, rel j ∈ augSeriesIdeal O g) :
    (MvPowerSeries (Fin g) O ⧸ relSeriesIdeal rel) →+* O :=
  Ideal.Quotient.lift (relSeriesIdeal rel) MvPowerSeries.constantCoeff (by
    have hle : relSeriesIdeal rel ≤ augSeriesIdeal O g := by
      rw [relSeriesIdeal, Ideal.span_le]
      rintro f ⟨j, rfl⟩
      exact hrel j
    exact fun _ hf ↦ hle hf)

/-- `defAugmentHom` sends `C a` to `a`, kills `X i`, is surjective, and `rel j ∈ relSeriesIdeal`. -/
theorem defAugmentHom_surjective {O : Type*} [CommRing O] {g r : ℕ}
    (rel : Fin r → MvPowerSeries (Fin g) O) (hrel : ∀ j : Fin r, rel j ∈ augSeriesIdeal O g) :
    (∀ a : O, defAugmentHom rel hrel (Ideal.Quotient.mk _ (MvPowerSeries.C a)) = a) ∧
      (∀ i : Fin g, defAugmentHom rel hrel (Ideal.Quotient.mk _ (MvPowerSeries.X i)) = 0) ∧
      Function.Surjective (defAugmentHom rel hrel) ∧
      (∀ j : Fin r, rel j ∈ relSeriesIdeal rel) := by
  refine ⟨fun a ↦ by simp [defAugmentHom], fun i ↦ by simp [defAugmentHom],
    fun a ↦ ⟨Ideal.Quotient.mk _ (MvPowerSeries.C a), by simp [defAugmentHom]⟩,
    fun j ↦ Ideal.subset_span ⟨j, rfl⟩⟩

/-- `O`-linear differential map extracting first-order coefficients `coeff (single i 1) f`. -/
noncomputable def seriesLinearPart (O : Type*) [CommRing O] (g : ℕ) :
    MvPowerSeries (Fin g) O →ₗ[O] (Fin g → O) where
  toFun f i := MvPowerSeries.coeff (Finsupp.single i 1) f
  map_add' f₁ f₂ := funext fun i ↦ map_add (MvPowerSeries.coeff (Finsupp.single i 1)) f₁ f₂
  map_smul' c f := funext fun i ↦ map_smul (MvPowerSeries.coeff (Finsupp.single i 1)) c f

/-- Coordinate variables `X i` lie in `augSeriesIdeal O g` and have unit `i`-th linear part. -/
theorem mvPowerSeries_X_mem_aug (O : Type*) [CommRing O] {g : ℕ} (i : Fin g) :
    MvPowerSeries.X i ∈ augSeriesIdeal O g ∧
      seriesLinearPart O g (MvPowerSeries.X i) i = 1 := by
  refine ⟨by simp, ?_⟩
  change MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.X i) = 1
  simp [MvPowerSeries.coeff_X]

/-- First-order linear part vanishes on any product `f₁ * f₂` of augmentation-ideal series. -/
theorem seriesLinearPart_mul_aug {O : Type*} [CommRing O] {g : ℕ}
    {f₁ f₂ : MvPowerSeries (Fin g) O}
    (hf₁ : f₁ ∈ augSeriesIdeal O g) (hf₂ : f₂ ∈ augSeriesIdeal O g) :
    seriesLinearPart O g (f₁ * f₂) = 0 := by
  funext i
  change MvPowerSeries.coeff (Finsupp.single i 1) (f₁ * f₂) = 0
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero ?_
  rintro ⟨a, b⟩ hab
  rw [Finset.mem_antidiagonal] at hab
  have hi : a i + b i = 1 := by simpa [Finsupp.single_eq_same] using DFunLike.congr_fun hab i
  rcases (show (a i = 0 ∧ b i = 1) ∨ (a i = 1 ∧ b i = 0) by omega) with ⟨ha0, _⟩ | ⟨_, hb0⟩
  · have ha : a = 0 := by
      ext j
      by_cases hij : j = i
      · exact hij ▸ ha0
      · have hj := DFunLike.congr_fun hab j
        simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, Finsupp.coe_zero,
          Pi.zero_apply] at hj ⊢
        omega
    rw [ha, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, mem_augSeriesIdeal_iff.mp hf₁,
      zero_mul]
  · have hb : b = 0 := by
      ext j
      by_cases hij : j = i
      · exact hij ▸ hb0
      · have hj := DFunLike.congr_fun hab j
        simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, Finsupp.coe_zero,
          Pi.zero_apply] at hj ⊢
        omega
    rw [hb, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, mem_augSeriesIdeal_iff.mp hf₂,
      mul_zero]

/-- Linearized Jacobian map `(Fin g → O) →ₗ[O] (Fin r → O)` of a relation family `rel`. -/
noncomputable def relJacobianMap {O : Type*} [CommRing O] {g r : ℕ}
    (rel : Fin r → MvPowerSeries (Fin g) O) : (Fin g → O) →ₗ[O] (Fin r → O) where
  toFun t j := ∑ i : Fin g, seriesLinearPart O g (rel j) i * t i
  map_add' t₁ t₂ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c t := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Reduced Zariski tangent subspace `ker (relJacobianMap rel) ≤ (Fin g → O)`. -/
noncomputable def zariskiTangent {O : Type*} [CommRing O] {g r : ℕ}
    (rel : Fin r → MvPowerSeries (Fin g) O) : Submodule O (Fin g → O) :=
  LinearMap.ker (relJacobianMap rel)

/-- Zariski tangent dimension bounds `(g : ℤ) - r ≤ finrank (zariskiTangent rel) ≤ g`. -/
theorem finrank_zariskiTangent_bounds {k : Type*} [Field k] {g r : ℕ}
    (rel : Fin r → MvPowerSeries (Fin g) k) :
    (g : ℤ) - (r : ℤ) ≤ (Module.finrank k (zariskiTangent rel) : ℤ) ∧
      Module.finrank k (zariskiTangent rel) ≤ g ∧
      (∀ j : Fin r, ∀ t : Fin g → k,
        relJacobianMap rel t j = ∑ i : Fin g, seriesLinearPart k g (rel j) i * t i) ∧
      ((∀ j : Fin r, seriesLinearPart k g (rel j) = 0) →
        Module.finrank k (zariskiTangent rel) = g) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (relJacobianMap rel)
  rw [Module.finrank_fin_fun] at hrn
  have hr_le : Module.finrank k (LinearMap.range (relJacobianMap rel)) ≤ r :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun (R := k) (n := r))
  rw [zariskiTangent]
  refine ⟨by omega, by omega, fun _ _ ↦ rfl, fun hquad ↦ ?_⟩
  have hker : LinearMap.ker (relJacobianMap rel) = ⊤ := by
    rw [eq_top_iff]
    intro t _
    rw [LinearMap.mem_ker]
    funext j
    simp [relJacobianMap, hquad j]
  rw [hker, finrank_top, Module.finrank_fin_fun]

/-- Ground symplectic Hodge-Tate quadruple `(3, 2, 1, 0)` of Siegel weight `(3, 3)` at `p = 11`. -/
def siegelQuadEleven : SymplecticHodgeQuad := siegelWeightQuad 3 3

/-- Ground symplectic Hodge-Tate quadruple `(5, 3, 2, 0)` of Siegel weight `(4, 4)` at `p = 13`. -/
def siegelQuadThirteen : SymplecticHodgeQuad := siegelWeightQuad 4 4

/-- Ground `TaylorWilesStep` at `p = 11`, `N = 1`, `q = 2` (`23, 67 ≡ 1 mod 11`), `d* = 0`. -/
def siegelStepEleven : TaylorWilesStep :=
  ⟨11, 1, 2, 0, siegelQuadEleven, fun i ↦ if i.val = 0 then 23 else 67⟩

/-- Ground `TaylorWilesStep` at `p = 13`, `N = 2`, `q = 3` (`677, 2029, 3719 ≡ 1 mod 169`). -/
def siegelStepThirteen : TaylorWilesStep :=
  ⟨13, 2, 3, 0, siegelQuadThirteen, fun i ↦ if i.val = 0 then 677 else if i.val = 1 then 2029
    else 3719⟩

/-- Complete field evaluation of `siegelQuadEleven` (`(3, 2, 1, 0)`). -/
theorem siegelQuadEleven_weights :
    siegelQuadEleven.w0 = 3 ∧ siegelQuadEleven.w1 = 2 ∧
      siegelQuadEleven.w2 = 1 ∧ siegelQuadEleven.w3 = 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- `siegelQuadEleven` equals `siegelWeightQuad 3 3` and satisfies `IsCrystallineRange 11`. -/
theorem isCrystallineRange_eleven :
    siegelQuadEleven = siegelWeightQuad 3 3 ∧
      IsSymplecticQuad siegelQuadEleven ∧ IsCrystallineRange 11 siegelQuadEleven := by
  have hsymp : IsSymplecticQuad siegelQuadEleven := by
    rw [siegelQuadEleven, isSymplecticQuad_siegel_iff]
    omega
  refine ⟨rfl, hsymp, ⟨by omega, hsymp, ?_⟩⟩
  simp [siegelQuadEleven, siegelWeightQuad]

/-- Scalar field evaluation of `siegelStepEleven` across all four numerical projections. -/
theorem siegelStepEleven_fields :
    siegelStepEleven.residuePrime = 11 ∧ siegelStepEleven.levelExp = 1 ∧
      siegelStepEleven.cardPrimes = 2 ∧ siegelStepEleven.dualSelmerDim = 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- Auxiliary prime evaluation `(23, 67)` and admissibility `IsSiegelStep siegelStepEleven`. -/
theorem siegelStepEleven_primes :
    siegelStepEleven.hodge = siegelQuadEleven ∧
      siegelStepEleven.auxPrime ⟨0, by decide⟩ = 23 ∧
      siegelStepEleven.auxPrime ⟨1, by decide⟩ = 67 ∧
      IsSiegelStep siegelStepEleven := by
  refine ⟨rfl, rfl, rfl, ⟨isCrystallineRange_eleven.2.2, by decide, by decide, ?_, ?_⟩⟩
  · intro i j hij
    fin_cases i
    all_goals fin_cases j
    all_goals simp [siegelStepEleven] at hij ⊢
  · intro i
    fin_cases i
    all_goals
      simp only [siegelStepEleven]
      norm_num

/-- Balanced presentation counts `(4, 4, 14)` for `siegelStepEleven` over `ℚ`. -/
theorem siegelStepEleven_balanced :
    twGenCount ℚ siegelStepEleven = 4 ∧ twRelCount ℚ siegelStepEleven = 4 ∧
      twFramedCount ℚ siegelStepEleven = 14 := by
  obtain ⟨hg, hr, hf⟩ := balanced_tw_presentation ℚ siegelStepEleven
  have hhr : twRelCount ℚ siegelStepEleven = 4 := hr.trans rfl
  exact ⟨hg.trans hhr, hhr, hf.trans (by rw [hhr])⟩

/-- Complete field evaluation of `siegelQuadThirteen` (`(5, 3, 2, 0)`). -/
theorem siegelQuadThirteen_weights :
    siegelQuadThirteen.w0 = 5 ∧ siegelQuadThirteen.w1 = 3 ∧
      siegelQuadThirteen.w2 = 2 ∧ siegelQuadThirteen.w3 = 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- `siegelQuadThirteen` satisfies `IsCrystallineRange 13` and differs from `siegelQuadEleven`. -/
theorem isCrystallineRange_thirteen :
    (siegelQuadEleven : SymplecticHodgeQuad) ≠ siegelQuadThirteen ∧
      IsSymplecticQuad siegelQuadThirteen ∧ IsCrystallineRange 13 siegelQuadThirteen := by
  have hne : (siegelQuadEleven : SymplecticHodgeQuad) ≠ siegelQuadThirteen := fun h ↦ by
    have hw0 := congrArg SymplecticHodgeQuad.w0 h
    simp [siegelQuadEleven, siegelQuadThirteen, siegelWeightQuad] at hw0
  have hsymp : IsSymplecticQuad siegelQuadThirteen := by
    rw [siegelQuadThirteen, isSymplecticQuad_siegel_iff]
    omega
  refine ⟨hne, hsymp, ⟨by omega, hsymp, ?_⟩⟩
  simp [siegelQuadThirteen, siegelWeightQuad]

/-- Scalar field evaluation of `siegelStepThirteen` across all four numerical projections. -/
theorem siegelStepThirteen_fields :
    siegelStepThirteen.residuePrime = 13 ∧ siegelStepThirteen.levelExp = 2 ∧
      siegelStepThirteen.cardPrimes = 3 ∧ siegelStepThirteen.dualSelmerDim = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Auxiliary prime evaluation `(677, 2029, 3719)` for `siegelStepThirteen`. -/
theorem siegelStepThirteen_primes :
    siegelStepThirteen.hodge = siegelQuadThirteen ∧
      siegelStepThirteen.auxPrime ⟨0, by decide⟩ = 677 ∧
      siegelStepThirteen.auxPrime ⟨1, by decide⟩ = 2029 ∧
      siegelStepThirteen.auxPrime ⟨2, by decide⟩ = 3719 := ⟨rfl, rfl, rfl, rfl⟩

/-- Admissibility, distinctness from `siegelStepEleven`, and balanced `(6, 16)` counts. -/
theorem siegelStepThirteen_balanced :
    (siegelStepEleven : TaylorWilesStep) ≠ siegelStepThirteen ∧ IsSiegelStep siegelStepThirteen ∧
      twGenCount ℚ siegelStepThirteen = 6 ∧ twFramedCount ℚ siegelStepThirteen = 16 := by
  have hne : (siegelStepEleven : TaylorWilesStep) ≠ siegelStepThirteen := fun h ↦ by
    have hp := congrArg TaylorWilesStep.residuePrime h
    simp [siegelStepEleven, siegelStepThirteen] at hp
  obtain ⟨hg, hr, hf⟩ := balanced_tw_presentation ℚ siegelStepThirteen
  have hhr : twRelCount ℚ siegelStepThirteen = 6 := hr.trans rfl
  refine ⟨hne, ⟨isCrystallineRange_thirteen.2.2, by decide, by decide, ?_, ?_⟩,
    hg.trans hhr, hf.trans (by rw [hhr])⟩
  · intro i j hij
    fin_cases i
    all_goals fin_cases j
    all_goals simp [siegelStepThirteen] at hij ⊢
  · intro i
    fin_cases i
    all_goals
      simp only [siegelStepThirteen]
      norm_num

/-- Even complex conjugation `I_4 ∈ Sp_4(R)` with multiplier `+1`. -/
def evenComplexConj (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R := 1

/-- Sharpness of oddness: `evenComplexConj K = I_4` has multiplier `+1`, trace `4 ≠ 0`, and
Greenberg-Wiles Euler imbalance `4 - 10 = -6 ≠ 0`. -/
theorem evenComplexConj_imbalance (K : Type*) [Field K] [CharZero K] :
    (evenComplexConj K)ᵀ * stdSymplecticJ K * evenComplexConj K = stdSymplecticJ K ∧
      Matrix.trace (evenComplexConj K) = 4 ∧
      Matrix.trace (evenComplexConj K) ≠ 0 ∧
      (crystallineExcess K : ℤ) - (Module.finrank K (sp4Submodule K) : ℤ) = -6 := by
  have hc : crystallineExcess K = 4 := (finrank_sp4QuotBorel K).2.1
  have hsp : Module.finrank K (sp4Submodule K) = 10 := (finrank_sp4Submodule K).2
  have htr : Matrix.trace (evenComplexConj K) = 4 := by
    rw [evenComplexConj, trace_fin4]
    simp only [Matrix.one_apply, ↓reduceIte]
    norm_num
  refine ⟨by simp [evenComplexConj], htr, ?_, ?_⟩
  · rw [htr]
    norm_num
  · rw [hc, hsp]
    norm_num

/-- Sharpness at small prime `p = 5`: `siegelQuadThirteen` fails `IsCrystallineRange 5` and its
highest root difference `5` vanishes and fails invertibility in `ZMod 5`. -/
theorem smallPrime_five_nonUnit :
    ¬ IsCrystallineRange 5 siegelQuadThirteen ∧
      ¬ (siegelQuadThirteen.w0 - siegelQuadThirteen.w3 ≤ (5 : ℤ) - 2) ∧
      ((posRootDiff siegelQuadThirteen 3 : ℤ) : ZMod 5) = 0 ∧
      ¬ IsUnit ((posRootDiff siegelQuadThirteen 3 : ℤ) : ZMod 5) := by
  have hdiff : posRootDiff siegelQuadThirteen 3 = (5 : ℕ) := rfl
  have hz : ((posRootDiff siegelQuadThirteen 3 : ℤ) : ZMod 5) = 0 := by
    rw [hdiff, Int.cast_natCast]
    exact ZMod.natCast_self 5
  refine ⟨?_, by simp [siegelQuadThirteen, siegelWeightQuad], hz, ?_⟩
  · rintro ⟨hp7, _, _⟩
    omega
  · rw [hz, isUnit_zero_iff]
    decide

/-- Elementary matrix `E_{0,0} ∈ M_4(ℤ)` with single nonzero entry `1` at `(0, 0)`. -/
def elemZeroMat : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Sharpness of the symplectic condition: `elemZeroMat ∉ sp_4(ℤ)`, `elemZeroMat ∉ gsp_4(ℤ)`,
and `sp4Submodule ℤ < ⊤`. -/
theorem elemZeroMat_not_mem_sp4 :
    elemZeroMatᵀ * stdSymplecticJ ℤ + stdSymplecticJ ℤ * elemZeroMat ≠ 0 ∧
      elemZeroMat ∉ sp4Submodule ℤ ∧ elemZeroMat ∉ gsp4Submodule ℤ ∧ sp4Submodule ℤ < ⊤ := by
  have hrel02 : (elemZeroMatᵀ * stdSymplecticJ ℤ + stdSymplecticJ ℤ * elemZeroMat) 0 2 = 1 := by
    rw [Matrix.add_apply, mul_fin4, mul_fin4]
    simp [elemZeroMat, stdSymplecticJ]
  have hrel13 : (elemZeroMatᵀ * stdSymplecticJ ℤ + stdSymplecticJ ℤ * elemZeroMat) 1 3 = 0 := by
    rw [Matrix.add_apply, mul_fin4, mul_fin4]
    simp [elemZeroMat, stdSymplecticJ]
  have hne : elemZeroMatᵀ * stdSymplecticJ ℤ + stdSymplecticJ ℤ * elemZeroMat ≠ 0 := fun h0 ↦ by
    have h1 : (0 : Matrix (Fin 4) (Fin 4) ℤ) 0 2 = 1 := h0 ▸ hrel02
    simp at h1
  have hnot_sp4 : elemZeroMat ∉ sp4Submodule ℤ := (mem_sp4Submodule_iff elemZeroMat).not.mpr hne
  have hnot_gsp4 : elemZeroMat ∉ gsp4Submodule ℤ := by
    rw [mem_gsp4Submodule_iff]
    rintro ⟨μ, hμ⟩
    have hm02 : (μ • stdSymplecticJ ℤ) 0 2 = 1 := hμ ▸ hrel02
    have hm13 : (μ • stdSymplecticJ ℤ) 1 3 = 0 := hμ ▸ hrel13
    simp only [Matrix.smul_apply, stdSymplecticJ, Matrix.of_apply, smul_eq_mul] at hm02 hm13
    norm_num at hm02 hm13
    omega
  exact ⟨hne, hnot_sp4, hnot_gsp4, lt_top_iff_ne_top.mpr fun htop ↦
    hnot_sp4 (htop ▸ Submodule.mem_top)⟩

end NumberTheory.GaloisDeformation.SymplecticDefRing
