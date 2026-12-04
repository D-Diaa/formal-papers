module

public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Tactic
/-!
# Symplectic Lie Algebras, Borel Flag Quotients, and Local Selmer Excess for $\mathrm{GSp}_4$

Concrete $4 \times 4$ matrix Lie algebra and Borel flag tangent dimensions for $\mathrm{Sp}_4$ and
$\mathrm{GSp}_4$, following Genestier–Tilouine (Astérisque **302**, 2005, Sec. 2.2.2, Prop. 2.2.4)
and Boxer–Calegari–Gee–Pilloni (Publ. Math. IHÉS **134**, 2021, Prop. 7.4.3): anti-diagonal $J_4$,
$\mathfrak{sp}_4(k)$ and $\mathfrak{gsp}_4(k)$, similitude derivative $d\nu$, parabolic `finrank`s,
Borel quotients $4, 4, 5$, regular Hodge filtrations, local excess $4 d_v, 5 d_v$, and sharpness.
-/

@[expose] public section

open scoped Matrix
namespace NumberTheory.GaloisDeformation.BorelQuotientGsp4
/-! ### 1. Anti-diagonal symplectic form and permutation conjugacy -/
private theorem mat4_eq {R : Type*} {X : Matrix (Fin 4) (Fin 4) R}
    {r00 r01 r02 r03 r10 r11 r12 r13 r20 r21 r22 r23 r30 r31 r32 r33 : R}
    (h00 : r00 = X 0 0) (h01 : r01 = X 0 1) (h02 : r02 = X 0 2) (h03 : r03 = X 0 3)
    (h10 : r10 = X 1 0) (h11 : r11 = X 1 1) (h12 : r12 = X 1 2) (h13 : r13 = X 1 3)
    (h20 : r20 = X 2 0) (h21 : r21 = X 2 1) (h22 : r22 = X 2 2) (h23 : r23 = X 2 3)
    (h30 : r30 = X 3 0) (h31 : r31 = X 3 1) (h32 : r32 = X 3 2) (h33 : r33 = X 3 3) :
    Matrix.of ![![r00, r01, r02, r03], ![r10, r11, r12, r13],
      ![r20, r21, r22, r23], ![r30, r31, r32, r33]] = X := by
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  exact ⟨⟨h00, h01, h02, h03⟩, ⟨h10, h11, h12, h13⟩, ⟨h20, h21, h22, h23⟩, ⟨h30, h31, h32, h33⟩⟩
/-- Anti-diagonal alternating symplectic matrix $J_4 \in M_4(R)$. -/
def antiDiagJ4 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]]
/-- Skew-symmetry $J_4^{\mathsf{T}} = -J_4$ of the anti-diagonal symplectic form. -/
@[scoped simp] theorem antiDiagJ4_transpose (R : Type*) [CommRing R] :
    (antiDiagJ4 R)ᵀ = -antiDiagJ4 R := by
  rw [← Matrix.ext_iff]
  simp [antiDiagJ4, Fin.forall_fin_succ]
/-- Complex-structure square identity $J_4^2 = -I_4$. -/
@[scoped simp] theorem antiDiagJ4_sq (R : Type*) [CommRing R] :
    antiDiagJ4 R * antiDiagJ4 R = -(1 : Matrix (Fin 4) (Fin 4) R) := by
  rw [← Matrix.ext_iff]
  simp [antiDiagJ4, Matrix.mul_apply, Fin.sum_univ_four, Fin.forall_fin_succ]
/-- The anti-diagonal alternating form $J_4$ has determinant $1$. -/
@[scoped simp] theorem det_antiDiagJ4 (R : Type*) [CommRing R] :
    (antiDiagJ4 R).det = 1 := by
  rw [antiDiagJ4, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h31 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have h32 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  simp [Matrix.det_fin_three, Matrix.submatrix, h31, h32]
  ring
/-- Invertibility of $\det J_4$ over every commutative ring $R$. -/
theorem isUnit_det_antiDiagJ4 (R : Type*) [CommRing R] : IsUnit (antiDiagJ4 R).det := by
  rw [det_antiDiagJ4]
  exact isUnit_one
/-- Standard $2 \times 2$ block alternating symplectic matrix $J_{\mathrm{std}} \in M_4(R)$. -/
def stdBlockJ4 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]]
/-- Transposition matrix swapping basis indices $2$ and $3$. -/
def antiDiagPerm4 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]]
/-- Involutivity $P^2 = I_4$ of `antiDiagPerm4`. -/
@[scoped simp] theorem antiDiagPerm4_mul_self (R : Type*) [CommRing R] :
    antiDiagPerm4 R * antiDiagPerm4 R = 1 := by
  rw [← Matrix.ext_iff]
  simp [antiDiagPerm4, Matrix.mul_apply, Fin.sum_univ_four, Fin.forall_fin_succ]
/-- The $(2, 3)$ permutation matrix packaged in $\mathrm{GL}_4(R)$. -/
def antiDiagPermGL4 (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 4) R :=
  ⟨antiDiagPerm4 R, antiDiagPerm4 R, antiDiagPerm4_mul_self R, antiDiagPerm4_mul_self R⟩
/-- Explicit congruence $P^{\mathsf{T}} J_4 P = J_{\mathrm{std}}$ via `antiDiagPermGL4`. -/
theorem conj_antiDiagJ4_eq_stdBlockJ4 (R : Type*) [CommRing R] :
    ((antiDiagPermGL4 R).val)ᵀ * antiDiagJ4 R * (antiDiagPermGL4 R).val = stdBlockJ4 R := by
  change (antiDiagPerm4 R)ᵀ * antiDiagJ4 R * antiDiagPerm4 R = stdBlockJ4 R
  rw [← Matrix.ext_iff]
  simp [antiDiagPerm4, antiDiagJ4, stdBlockJ4, Matrix.mul_apply, Fin.sum_univ_four,
    Fin.forall_fin_succ]
/-! ### 2. Symplectic and general symplectic matrix Lie submodules -/
/-- Symplectic matrix Lie algebra $\mathfrak{sp}_4(k) \le M_4(k)$ cut out by $X^{\mathsf{T}} J_4
+ J_4 X = 0$. -/
def sp4LieSubmodule (k : Type*) [Field k] : Submodule k (Matrix (Fin 4) (Fin 4) k) where
  carrier := {X | Xᵀ * antiDiagJ4 k + antiDiagJ4 k * X = 0}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ * antiDiagJ4 k + antiDiagJ4 k * (X + Y) = 0
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
      show Xᵀ * antiDiagJ4 k + Yᵀ * antiDiagJ4 k + (antiDiagJ4 k * X + antiDiagJ4 k * Y) =
        (Xᵀ * antiDiagJ4 k + antiDiagJ4 k * X) + (Yᵀ * antiDiagJ4 k + antiDiagJ4 k * Y) by abel,
      hX, hY, add_zero]
  smul_mem' c {X} hX := by
    change (c • X)ᵀ * antiDiagJ4 k + antiDiagJ4 k * (c • X) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]
/-- Defining equation for membership in `sp4LieSubmodule k`. -/
@[scoped simp] theorem mem_sp4LieSubmodule_iff {k : Type*} [Field k]
    {X : Matrix (Fin 4) (Fin 4) k} :
    X ∈ sp4LieSubmodule k ↔ Xᵀ * antiDiagJ4 k + antiDiagJ4 k * X = 0 := Iff.rfl
private theorem gsp4_eqs {k : Type*} [Field k] {X : Matrix (Fin 4) (Fin 4) k} {μ : k}
    (hX : Xᵀ * antiDiagJ4 k + antiDiagJ4 k * X = μ • antiDiagJ4 k) :
    (X 0 0 + X 3 3 = μ ∧ X 1 1 + X 2 2 = μ) ∧
      (X 1 3 = X 0 2 ∧ X 2 3 = -X 0 1 ∧ X 3 1 = X 2 0 ∧ X 3 2 = -X 1 0) := by
  let h (i j : Fin 4) : ∑ r, X r i * antiDiagJ4 k r j + ∑ r, antiDiagJ4 k i r * X r j =
      μ * antiDiagJ4 k i j := by
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply] using
      congrFun (congrFun hX i) j
  have h03 : X 0 0 + X 3 3 = μ := by simpa [Fin.sum_univ_four, antiDiagJ4] using h 0 3
  have h12 : X 1 1 + X 2 2 = μ := by simpa [Fin.sum_univ_four, antiDiagJ4] using h 1 2
  have h23 : X 0 2 + -X 1 3 = 0 := by simpa [Fin.sum_univ_four, antiDiagJ4] using h 2 3
  have h13 : X 0 1 + X 2 3 = 0 := by simpa [Fin.sum_univ_four, antiDiagJ4] using h 1 3
  have h01 : -X 2 0 + X 3 1 = 0 := by simpa [Fin.sum_univ_four, antiDiagJ4] using h 0 1
  have h02 : X 1 0 + X 3 2 = 0 := by simpa [Fin.sum_univ_four, antiDiagJ4] using h 0 2
  exact ⟨⟨h03, h12⟩, ⟨by linear_combination -h23, by linear_combination h13,
    by linear_combination h01, by linear_combination h02⟩⟩
private theorem sp4_eqs {k : Type*} [Field k] {X : Matrix (Fin 4) (Fin 4) k}
    (hX : X ∈ sp4LieSubmodule k) : (X 3 3 = -X 0 0 ∧ X 2 2 = -X 1 1) ∧
      (X 1 3 = X 0 2 ∧ X 2 3 = -X 0 1 ∧ X 3 1 = X 2 0 ∧ X 3 2 = -X 1 0) := by
  obtain ⟨⟨hd0, hd1⟩, hoff⟩ := gsp4_eqs (by simpa using hX :
    Xᵀ * antiDiagJ4 k + antiDiagJ4 k * X = (0 : k) • antiDiagJ4 k)
  exact ⟨⟨by linear_combination hd0, by linear_combination hd1⟩, hoff⟩
private theorem sp4_diag_sum {k : Type*} [Field k] {X : Matrix (Fin 4) (Fin 4) k}
    (hX : X ∈ sp4LieSubmodule k) : X 0 0 + X 3 3 = 0 := by
  rw [(sp4_eqs hX).1.1, add_neg_cancel]
/-- Every matrix in $\mathfrak{sp}_4(k)$ has trace zero. -/
theorem trace_eq_zero_of_mem_sp4 {k : Type*} [Field k] {X : Matrix (Fin 4) (Fin 4) k}
    (hX : X ∈ sp4LieSubmodule k) : Matrix.trace X = 0 := by
  obtain ⟨⟨hd0, hd1⟩, _⟩ := sp4_eqs hX
  rw [Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, hd0, hd1]
  ring
/-- General symplectic matrix Lie algebra $\mathfrak{gsp}_4(k) \le M_4(k)$. -/
def gsp4LieSubmodule (k : Type*) [Field k] : Submodule k (Matrix (Fin 4) (Fin 4) k) where
  carrier := {X | ∃ μ : k, Xᵀ * antiDiagJ4 k + antiDiagJ4 k * X = μ • antiDiagJ4 k}
  zero_mem' := ⟨0, by simp⟩
  add_mem' {X Y} := by
    rintro ⟨μ, hX⟩ ⟨η, hY⟩
    refine ⟨μ + η, ?_⟩
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
      show Xᵀ * antiDiagJ4 k + Yᵀ * antiDiagJ4 k + (antiDiagJ4 k * X + antiDiagJ4 k * Y) =
        (Xᵀ * antiDiagJ4 k + antiDiagJ4 k * X) + (Yᵀ * antiDiagJ4 k + antiDiagJ4 k * Y) by abel,
      hX, hY, add_smul]
  smul_mem' c {X} := by
    rintro ⟨μ, hX⟩
    exact ⟨c * μ, by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_smul]⟩
/-- Defining criterion for membership in `gsp4LieSubmodule k`. -/
theorem mem_gsp4LieSubmodule_iff {k : Type*} [Field k] {X : Matrix (Fin 4) (Fin 4) k} :
    X ∈ gsp4LieSubmodule k ↔
      ∃ μ : k, Xᵀ * antiDiagJ4 k + antiDiagJ4 k * X = μ • antiDiagJ4 k := Iff.rfl
/-- Inclusion $\mathfrak{sp}_4(k) \le \mathfrak{gsp}_4(k)$. -/
theorem sp4LieSubmodule_le_gsp4 (k : Type*) [Field k] :
    sp4LieSubmodule k ≤ gsp4LieSubmodule k := fun _ hX => ⟨0, by simpa using hX⟩
/-- Constructive $k$-linear similitude-derivative character $d\nu : \mathfrak{gsp}_4(k) \to_k k$. -/
def similitudeDeriv (k : Type*) [Field k] : gsp4LieSubmodule k →ₗ[k] k where
  toFun X := X.1 0 0 + X.1 3 3
  map_add' _ _ := by
    simp only [Submodule.coe_add, Matrix.add_apply]
    ring
  map_smul' _ _ := by
    simp only [Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- Explicit coordinate formula for `similitudeDeriv`. -/
@[scoped simp] theorem similitudeDeriv_apply {k : Type*} [Field k] (X : gsp4LieSubmodule k) :
    similitudeDeriv k X = X.1 0 0 + X.1 3 3 := rfl
/-- Every $X \in \mathfrak{gsp}_4(k)$ satisfies $X^{\mathsf{T}} J_4 + J_4 X = d\nu(X)\,J_4$. -/
theorem gsp4_rel_similitudeDeriv {k : Type*} [Field k] (X : gsp4LieSubmodule k) :
    (X.1)ᵀ * antiDiagJ4 k + antiDiagJ4 k * X.1 = (similitudeDeriv k X) • antiDiagJ4 k := by
  obtain ⟨μ, hμ⟩ := X.2
  rw [similitudeDeriv_apply, (gsp4_eqs hμ).1.1]
  exact hμ
/-- Trace identity $\mathrm{tr}(X) = 2\,d\nu(X)$ for all $X \in \mathfrak{gsp}_4(k)$. -/
theorem trace_eq_two_mul_similitudeDeriv {k : Type*} [Field k] (X : gsp4LieSubmodule k) :
    Matrix.trace X.1 = 2 * similitudeDeriv k X := by
  obtain ⟨⟨hd0, hd1⟩, _⟩ := gsp4_eqs (gsp4_rel_similitudeDeriv X)
  rw [Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply]
  linear_combination hd0 + hd1
/-- The kernel of $d\nu : \mathfrak{gsp}_4(k) \to_k k$ is $\mathfrak{sp}_4(k)$. -/
theorem ker_similitudeDeriv_eq_sp4 (k : Type*) [Field k] : LinearMap.ker (similitudeDeriv k) =
      (sp4LieSubmodule k).comap (gsp4LieSubmodule k).subtype := by
  ext X
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, mem_sp4LieSubmodule_iff]
  refine ⟨fun h0 => ?_, fun hsp => ?_⟩
  · have hrel := gsp4_rel_similitudeDeriv X
    rwa [h0, zero_smul] at hrel
  · have hrel := gsp4_rel_similitudeDeriv X
    rw [hsp] at hrel
    simpa [antiDiagJ4] using congrFun (congrFun hrel.symm 0) 3
private theorem mul_rel_gsp4 {k : Type*} [Field k] {X Y : Matrix (Fin 4) (Fin 4) k} {μ η : k}
    (hμ : Xᵀ * antiDiagJ4 k + antiDiagJ4 k * X = μ • antiDiagJ4 k)
    (hη : Yᵀ * antiDiagJ4 k + antiDiagJ4 k * Y = η • antiDiagJ4 k) :
    (X * Y)ᵀ * antiDiagJ4 k + antiDiagJ4 k * (X * Y) =
      (μ * η) • antiDiagJ4 k - (Yᵀ * antiDiagJ4 k * X + Xᵀ * antiDiagJ4 k * Y) := by
  have hXt : Xᵀ * antiDiagJ4 k = μ • antiDiagJ4 k - antiDiagJ4 k * X := eq_sub_of_add_eq hμ
  have hJX : antiDiagJ4 k * X = μ • antiDiagJ4 k - Xᵀ * antiDiagJ4 k := eq_sub_of_add_eq' hμ
  calc (X * Y)ᵀ * antiDiagJ4 k + antiDiagJ4 k * (X * Y)
      = Yᵀ * (Xᵀ * antiDiagJ4 k) + (antiDiagJ4 k * X) * Y := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = Yᵀ * (μ • antiDiagJ4 k - antiDiagJ4 k * X) +
          (μ • antiDiagJ4 k - Xᵀ * antiDiagJ4 k) * Y :=
          congrArg₂ (· + ·) (congrArg (Yᵀ * ·) hXt) (congrArg (· * Y) hJX)
    _ = μ • (Yᵀ * antiDiagJ4 k + antiDiagJ4 k * Y) -
          (Yᵀ * antiDiagJ4 k * X + Xᵀ * antiDiagJ4 k * Y) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            smul_add, Matrix.mul_assoc]
          abel
    _ = (μ * η) • antiDiagJ4 k - (Yᵀ * antiDiagJ4 k * X + Xᵀ * antiDiagJ4 k * Y) := by
          rw [hη, smul_smul]
/-- Derived Lie bracket closure $[X, Y] \in \mathfrak{sp}_4(k)$ for $X, Y \in
\mathfrak{gsp}_4(k)$. -/
theorem lieBracket_mem_sp4_of_mem_gsp4 {k : Type*} [Field k] {X Y : Matrix (Fin 4) (Fin 4) k}
    (hX : X ∈ gsp4LieSubmodule k) (hY : Y ∈ gsp4LieSubmodule k) :
    X * Y - Y * X ∈ sp4LieSubmodule k := by
  obtain ⟨μ, hμ⟩ := hX
  obtain ⟨η, hη⟩ := hY
  rw [mem_sp4LieSubmodule_iff, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
    show (X * Y)ᵀ * antiDiagJ4 k - (Y * X)ᵀ * antiDiagJ4 k +
      (antiDiagJ4 k * (X * Y) - antiDiagJ4 k * (Y * X)) =
      ((X * Y)ᵀ * antiDiagJ4 k + antiDiagJ4 k * (X * Y)) -
        ((Y * X)ᵀ * antiDiagJ4 k + antiDiagJ4 k * (Y * X)) by abel,
    mul_rel_gsp4 hμ hη, mul_rel_gsp4 hη hμ, mul_comm η μ]
  abel
/-- Closure of $\mathfrak{sp}_4(k)$ under $[X, Y] = X Y - Y X$. -/
theorem lieBracket_mem_sp4_of_mem_sp4 {k : Type*} [Field k] {X Y : Matrix (Fin 4) (Fin 4) k}
    (hX : X ∈ sp4LieSubmodule k) (hY : Y ∈ sp4LieSubmodule k) : X * Y - Y * X ∈ sp4LieSubmodule k :=
  lieBracket_mem_sp4_of_mem_gsp4 (sp4LieSubmodule_le_gsp4 k hX) (sp4LieSubmodule_le_gsp4 k hY)
/-- Closure of $\mathfrak{gsp}_4(k)$ under $[X, Y] = X Y - Y X$. -/
theorem lieBracket_mem_gsp4_of_mem_gsp4 {k : Type*} [Field k] {X Y : Matrix (Fin 4) (Fin 4) k}
    (hX : X ∈ gsp4LieSubmodule k) (hY : Y ∈ gsp4LieSubmodule k) :
    X * Y - Y * X ∈ gsp4LieSubmodule k :=
  sp4LieSubmodule_le_gsp4 k (lieBracket_mem_sp4_of_mem_gsp4 hX hY)
private theorem split_mem_sp4 {k : Type*} [Field k] [CharZero k] (X : gsp4LieSubmodule k) :
    X.1 - ((2 : k)⁻¹ * similitudeDeriv k X) • (1 : Matrix (Fin 4) (Fin 4) k) ∈
      sp4LieSubmodule k := by
  let c : k := (2 : k)⁻¹ * similitudeDeriv k X
  rw [mem_sp4LieSubmodule_iff, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one,
    show X.1ᵀ * antiDiagJ4 k - c • antiDiagJ4 k + (antiDiagJ4 k * X.1 - c • antiDiagJ4 k) =
      (X.1ᵀ * antiDiagJ4 k + antiDiagJ4 k * X.1) - ((2 : k) * c) • antiDiagJ4 k by
        rw [two_mul, add_smul]
        abel,
    gsp4_rel_similitudeDeriv X, show (2 : k) * c = similitudeDeriv k X by
      change (2 : k) * ((2 : k)⁻¹ * similitudeDeriv k X) = similitudeDeriv k X
      rw [← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul], sub_self]
/-- Direct-sum splitting $\mathfrak{gsp}_4(k) \simeq_k \mathfrak{sp}_4(k) \times k$ in
characteristic zero via $\mu \mapsto \frac{1}{2} \mu I_4$. -/
def gsp4SplitEquiv (k : Type*) [Field k] [CharZero k] :
    gsp4LieSubmodule k ≃ₗ[k] sp4LieSubmodule k × k where
  toFun X := (⟨X.1 - ((2 : k)⁻¹ * similitudeDeriv k X) • 1, by exact split_mem_sp4 X⟩,
    similitudeDeriv k X)
  map_add' X Y := by
    refine Prod.ext (Subtype.ext ?_) (map_add (similitudeDeriv k) X Y)
    simp only [Prod.fst_add, map_add, Submodule.coe_add, mul_add, add_smul]
    abel
  map_smul' c X := by
    refine Prod.ext (Subtype.ext ?_) (map_smul (similitudeDeriv k) c X)
    simp only [Prod.smul_fst, map_smul, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply]
    rw [smul_sub, smul_smul, show (2 : k)⁻¹ * (c * similitudeDeriv k X) =
      c * ((2 : k)⁻¹ * similitudeDeriv k X) by ring]
  invFun p := ⟨p.1.1 + ((2 : k)⁻¹ * p.2) • 1,
    (gsp4LieSubmodule k).add_mem (sp4LieSubmodule_le_gsp4 k p.1.2)
      ⟨2 * ((2 : k)⁻¹ * p.2), by
        rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
          Matrix.mul_smul, Matrix.mul_one, ← add_smul, two_mul]⟩⟩
  left_inv _ := Subtype.ext (sub_add_cancel _ _)
  right_inv p := by
    have hsim : (p.1.1 0 0 + (2 : k)⁻¹ * p.2) + (p.1.1 3 3 + (2 : k)⁻¹ * p.2) = p.2 := by
      rw [(sp4_eqs p.1.2).1.1, show (p.1.1 0 0 + (2 : k)⁻¹ * p.2) + (-p.1.1 0 0 + (2 : k)⁻¹ * p.2) =
        (2 : k) * ((2 : k)⁻¹ * p.2) by ring, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    refine Prod.ext (Subtype.ext ?_) (by simpa [similitudeDeriv_apply] using hsim)
    have hd : (p.1.1 + ((2 : k)⁻¹ * p.2) • (1 : Matrix (Fin 4) (Fin 4) k)) 0 0 +
        (p.1.1 + ((2 : k)⁻¹ * p.2) • (1 : Matrix (Fin 4) (Fin 4) k)) 3 3 = p.2 := by
      simpa using hsim
    change p.1.1 + ((2 : k)⁻¹ * p.2) • 1 - ((2 : k)⁻¹ * ((p.1.1 + ((2 : k)⁻¹ * p.2) • 1) 0 0 +
        (p.1.1 + ((2 : k)⁻¹ * p.2) • 1) 3 3)) • 1 = p.1.1
    rw [hd, add_sub_cancel_right]
/-- Second projection of `gsp4SplitEquiv` recovers `similitudeDeriv`. -/
@[scoped simp] theorem gsp4SplitEquiv_snd {k : Type*} [Field k] [CharZero k]
    (X : gsp4LieSubmodule k) : (gsp4SplitEquiv k X).2 = similitudeDeriv k X := rfl
/-! ### 3. Master $11$-parameter symplectic matrix builder and dimensions $10$ and $11$ -/
/-- Canonical $11$-parameter matrix in $\mathfrak{gsp}_4(k)$ in anti-diagonal coordinates. -/
def gsp4ParamMatrix (k : Type*) [Field k]
    (a0 a1 μ u0 u1 u2 u3 l0 l1 l2 l3 : k) : Matrix (Fin 4) (Fin 4) k :=
  Matrix.of ![![a0, u0, u1, u2], ![l0, a1, u3, u1], ![l1, l2, μ - a1, -u0], ![l3, l1, -l0, μ - a0]]
/-- Similitude equation $(M^{\mathsf{T}} J_4 + J_4 M) = \mu J_4$ for `gsp4ParamMatrix`. -/
theorem gsp4ParamMatrix_rel (k : Type*) [Field k] (a0 a1 μ u0 u1 u2 u3 l0 l1 l2 l3 : k) :
    (gsp4ParamMatrix k a0 a1 μ u0 u1 u2 u3 l0 l1 l2 l3)ᵀ * antiDiagJ4 k +
      antiDiagJ4 k * gsp4ParamMatrix k a0 a1 μ u0 u1 u2 u3 l0 l1 l2 l3 =
        μ • antiDiagJ4 k := by
  rw [← Matrix.ext_iff]
  simp [gsp4ParamMatrix, antiDiagJ4, Matrix.mul_apply, Fin.sum_univ_four, Fin.forall_fin_succ]
  ring_nf
  trivial
/-- Membership of `gsp4ParamMatrix` in `gsp4LieSubmodule k`. -/
theorem gsp4ParamMatrix_mem_gsp4 (k : Type*) [Field k] (a0 a1 μ u0 u1 u2 u3 l0 l1 l2 l3 : k) :
    gsp4ParamMatrix k a0 a1 μ u0 u1 u2 u3 l0 l1 l2 l3 ∈ gsp4LieSubmodule k :=
  ⟨μ, gsp4ParamMatrix_rel k a0 a1 μ u0 u1 u2 u3 l0 l1 l2 l3⟩
/-- Membership of `gsp4ParamMatrix` with $\mu = 0$ in `sp4LieSubmodule k`. -/
theorem gsp4ParamMatrix_zero_mem_sp4 (k : Type*) [Field k] (a0 a1 u0 u1 u2 u3 l0 l1 l2 l3 : k) :
    gsp4ParamMatrix k a0 a1 0 u0 u1 u2 u3 l0 l1 l2 l3 ∈ sp4LieSubmodule k := by
  rw [mem_sp4LieSubmodule_iff, gsp4ParamMatrix_rel, zero_smul]
private theorem param_add (k : Type*) [Field k]
    (a0 a1 μ u0 u1 u2 u3 l0 l1 l2 l3 b0 b1 η w0 w1 w2 w3 m0 m1 m2 m3 : k) :
    gsp4ParamMatrix k (a0 + b0) (a1 + b1) (μ + η) (u0 + w0) (u1 + w1) (u2 + w2) (u3 + w3)
        (l0 + m0) (l1 + m1) (l2 + m2) (l3 + m3) =
      gsp4ParamMatrix k a0 a1 μ u0 u1 u2 u3 l0 l1 l2 l3 +
        gsp4ParamMatrix k b0 b1 η w0 w1 w2 w3 m0 m1 m2 m3 := by
  rw [← Matrix.ext_iff]
  simp [gsp4ParamMatrix, Fin.forall_fin_succ]
  ring_nf
  trivial
private theorem param_smul (k : Type*) [Field k] (c a0 a1 μ u0 u1 u2 u3 l0 l1 l2 l3 : k) :
    gsp4ParamMatrix k (c * a0) (c * a1) (c * μ) (c * u0) (c * u1) (c * u2) (c * u3)
        (c * l0) (c * l1) (c * l2) (c * l3) =
      c • gsp4ParamMatrix k a0 a1 μ u0 u1 u2 u3 l0 l1 l2 l3 := by
  rw [← Matrix.ext_iff]
  simp [gsp4ParamMatrix, Fin.forall_fin_succ, mul_sub, mul_neg]
private theorem param_eq {k : Type*} [Field k] (X : gsp4LieSubmodule k) :
    gsp4ParamMatrix k (X.1 0 0) (X.1 1 1) (similitudeDeriv k X)
      (X.1 0 1) (X.1 0 2) (X.1 0 3) (X.1 1 2) (X.1 1 0) (X.1 2 0) (X.1 2 1) (X.1 3 0) = X.1 := by
  obtain ⟨⟨hd0, hd1⟩, ⟨e13, e23, e31, e32⟩⟩ := gsp4_eqs (gsp4_rel_similitudeDeriv X)
  exact mat4_eq rfl rfl rfl rfl rfl rfl rfl e13.symm rfl rfl (by linear_combination -hd1)
    e23.symm rfl e31.symm e32.symm (by linear_combination -hd0)
private theorem param_eq_sp4 {k : Type*} [Field k] {X : Matrix (Fin 4) (Fin 4) k}
    (hX : X ∈ sp4LieSubmodule k) :
    gsp4ParamMatrix k (X 0 0) (X 1 1) 0 (X 0 1) (X 0 2) (X 0 3) (X 1 2)
      (X 1 0) (X 2 0) (X 2 1) (X 3 0) = X := by
  have hrec := param_eq ⟨X, sp4LieSubmodule_le_gsp4 k hX⟩
  rwa [similitudeDeriv_apply, sp4_diag_sum hX] at hrec
/-- Explicit coordinate equivalence $(\mathrm{Fin}\,10 \to k) \simeq_k \mathfrak{sp}_4(k)$. -/
def sp4CoordEquiv (k : Type*) [Field k] : (Fin 10 → k) ≃ₗ[k] sp4LieSubmodule k where
  toFun v := ⟨gsp4ParamMatrix k (v 0) (v 1) 0 (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9),
    gsp4ParamMatrix_zero_mem_sp4 k (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)⟩
  map_add' u v := by
    apply Subtype.ext
    simpa [add_zero] using param_add k (u 0) (u 1) 0 (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8)
      (u 9) (v 0) (v 1) 0 (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
  map_smul' c v := by
    apply Subtype.ext
    simpa [mul_zero] using param_smul k c (v 0) (v 1) 0 (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
      (v 8) (v 9)
  invFun X := ![X.1 0 0, X.1 1 1, X.1 0 1, X.1 0 2, X.1 0 3,
                X.1 1 2, X.1 1 0, X.1 2 0, X.1 2 1, X.1 3 0]
  left_inv _ := by
    rw [funext_iff]
    simp [Fin.forall_fin_succ, gsp4ParamMatrix]
  right_inv X := by
    apply Subtype.ext
    exact param_eq_sp4 X.2
/-- Finite-dimensionality of $\mathfrak{sp}_4(k)$. -/
scoped instance instFiniteDimSp4 (k : Type*) [Field k] :
    FiniteDimensional k (sp4LieSubmodule k) := Module.Finite.equiv (sp4CoordEquiv k)
/-- Exact vector-space dimension $\dim_k \mathfrak{sp}_4(k) = 10$. -/
@[scoped simp] theorem finrank_sp4LieSubmodule (k : Type*) [Field k] :
    Module.finrank k (sp4LieSubmodule k) = 10 := by
  rw [(sp4CoordEquiv k).symm.finrank_eq, Module.finrank_fin_fun]
/-- Explicit coordinate equivalence $(\mathrm{Fin}\,11 \to k) \simeq_k \mathfrak{gsp}_4(k)$. -/
def gsp4CoordEquiv (k : Type*) [Field k] : (Fin 11 → k) ≃ₗ[k] gsp4LieSubmodule k where
  toFun v := ⟨gsp4ParamMatrix k (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10),
     gsp4ParamMatrix_mem_gsp4 k (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)⟩
  map_add' u v := by
    apply Subtype.ext
    exact param_add k (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (u 9) (u 10)
      (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)
  map_smul' c v := by
    apply Subtype.ext
    exact param_smul k c (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)
  invFun X := ![X.1 0 0, X.1 1 1, similitudeDeriv k X, X.1 0 1, X.1 0 2,
                X.1 0 3, X.1 1 2, X.1 1 0, X.1 2 0, X.1 2 1, X.1 3 0]
  left_inv _ := by
    rw [funext_iff]
    simp [Fin.forall_fin_succ, gsp4ParamMatrix, similitudeDeriv_apply]
  right_inv X := by
    apply Subtype.ext
    exact param_eq X
/-- Finite-dimensionality of $\mathfrak{gsp}_4(k)$. -/
scoped instance instFiniteDimGsp4 (k : Type*) [Field k] :
    FiniteDimensional k (gsp4LieSubmodule k) := Module.Finite.equiv (gsp4CoordEquiv k)
/-- Exact vector-space dimension $\dim_k \mathfrak{gsp}_4(k) = 11$. -/
@[scoped simp] theorem finrank_gsp4LieSubmodule (k : Type*) [Field k] :
    Module.finrank k (gsp4LieSubmodule k) = 11 := by
  rw [(gsp4CoordEquiv k).symm.finrank_eq, Module.finrank_fin_fun]
/-! ### 4. Borel, unipotent, Cartan torus, and Siegel and Klingen parabolic submodules -/
private def mask_vec {k : Type*} [Zero k] {n : ℕ} (m : Fin 11 → Option (Fin n))
    (v : Fin n → k) (j : Fin 11) : k :=
  match m j with | some r => v r | none => 0
private theorem forall_fin11 {P : Fin 11 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5)
    (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) : ∀ j : Fin 11, P j := by
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
private theorem finrank_sub_gsp4 {k : Type*} [Field k] {n : ℕ}
    {S : Submodule k (Matrix (Fin 4) (Fin 4) k)}
    (m : Fin 11 → Option (Fin n)) (r_idx : Fin n → Fin 11) (hm1 : ∀ r, m (r_idx r) = some r)
    (hm2 : ∀ j r, m j = some r → r_idx r = j) (hsub : S ≤ gsp4LieSubmodule k)
    (hf : ∀ v, (gsp4CoordEquiv k (mask_vec m v)).1 ∈ S) (hz : ∀ X ∈ S, ∀ j : Fin 11, m j = none →
      ![X 0 0, X 1 1, X 0 0 + X 3 3, X 0 1, X 0 2, X 0 3, X 1 2, X 1 0, X 2 0, X 2 1, X 3 0] j =
        0) : Module.finrank k S = n := by
  let e : (Fin n → k) ≃ₗ[k] S :=
    { toFun := fun v => ⟨(gsp4CoordEquiv k (mask_vec m v)).1, hf v⟩
      map_add' := fun u v => Subtype.ext (by
        change (gsp4CoordEquiv k (mask_vec m (u + v))).1 =
          (gsp4CoordEquiv k (mask_vec m u)).1 + (gsp4CoordEquiv k (mask_vec m v)).1
        have hmv : mask_vec m (u + v) = mask_vec m u + mask_vec m v := funext fun j => by
          dsimp only [mask_vec, Pi.add_apply]
          cases m j
          · exact (add_zero 0).symm
          · rfl
        rw [hmv, map_add, Submodule.coe_add])
      map_smul' := fun c v => Subtype.ext (by
        change (gsp4CoordEquiv k (mask_vec m (c • v))).1 = c • (gsp4CoordEquiv k (mask_vec m v)).1
        have hmv : mask_vec m (c • v) = c • mask_vec m v := funext fun j => by
          dsimp only [mask_vec, Pi.smul_apply, smul_eq_mul]
          cases m j
          · exact (mul_zero c).symm
          · rfl
        rw [hmv, map_smul, Submodule.coe_smul])
      invFun := fun X => (gsp4CoordEquiv k).symm ⟨X.1, hsub X.2⟩ ∘ r_idx
      left_inv := fun v => funext fun r => by
        have heq : (⟨(gsp4CoordEquiv k (mask_vec m v)).1, hsub (hf v)⟩ : gsp4LieSubmodule k) =
            gsp4CoordEquiv k (mask_vec m v) := rfl
        change ((gsp4CoordEquiv k).symm ⟨(gsp4CoordEquiv k (mask_vec m v)).1, hsub (hf v)⟩)
          (r_idx r) = v r
        rw [heq, LinearEquiv.symm_apply_apply]
        simp only [mask_vec, hm1 r]
      right_inv := fun X => Subtype.ext (by
        change (gsp4CoordEquiv k
          (mask_vec m ((gsp4CoordEquiv k).symm ⟨X.1, hsub X.2⟩ ∘ r_idx))).1 = X.1
        have hw : mask_vec m ((gsp4CoordEquiv k).symm ⟨X.1, hsub X.2⟩ ∘ r_idx) =
            (gsp4CoordEquiv k).symm ⟨X.1, hsub X.2⟩ := funext fun j => by
          dsimp only [mask_vec]
          cases hmj : m j with
          | none =>
            have hsymm : (gsp4CoordEquiv k).symm ⟨X.1, hsub X.2⟩ j =
                ![X.1 0 0, X.1 1 1, X.1 0 0 + X.1 3 3, X.1 0 1, X.1 0 2,
                  X.1 0 3, X.1 1 2, X.1 1 0, X.1 2 0, X.1 2 1, X.1 3 0] j := rfl
            rw [hsymm]
            exact (hz X.1 X.2 j hmj).symm
          | some r =>
            dsimp only [Function.comp_apply]
            rw [hm2 j r hmj]
        rw [hw, LinearEquiv.apply_symm_apply]) }
  rw [e.symm.finrank_eq, Module.finrank_fin_fun]
/-- Coordinate-support submodule of $M_4(k)$ cut out by $P(i, j) \implies X_{i,j} = 0$. -/
def entryZeroSubmodule (k : Type*) [Field k] (P : Fin 4 → Fin 4 → Prop) :
    Submodule k (Matrix (Fin 4) (Fin 4) k) where
  carrier := {X | ∀ i j : Fin 4, P i j → X i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {_ _} hX hY i j h := by simp only [Matrix.add_apply, hX i j h, hY i j h, add_zero]
  smul_mem' _ {_} hX i j h := by simp only [Matrix.smul_apply, hX i j h, smul_zero]
/-- Upper-triangular Borel submodule $\mathfrak{b}_{\mathfrak{gl}_4}(k) \le M_4(k)$. -/
def borelGl4Submodule (k : Type*) [Field k] : Submodule k (Matrix (Fin 4) (Fin 4) k) :=
  entryZeroSubmodule k fun i j => j < i
/-- Exact dimension $\dim_k \mathfrak{b}_{\mathfrak{gl}_4}(k) = 10$. -/
@[scoped simp] theorem finrank_borelGl4Submodule (k : Type*) [Field k] :
    Module.finrank k (borelGl4Submodule k) = 10 := by
  let e : (Fin 10 → k) ≃ₗ[k] borelGl4Submodule k :=
    { toFun := fun v => ⟨Matrix.of ![![v 0, v 4, v 5, v 6], ![0, v 1, v 7, v 8],
        ![0, 0, v 2, v 9], ![0, 0, 0, v 3]], by
        change ∀ i j : Fin 4, j < i → _ = 0
        simp [Fin.forall_fin_succ]⟩
      map_add' := fun _ _ => Subtype.ext (by
        rw [← Matrix.ext_iff]
        simp)
      map_smul' := fun _ _ => Subtype.ext (by
        rw [← Matrix.ext_iff]
        simp)
      invFun := fun X =>
        ![X.1 0 0, X.1 1 1, X.1 2 2, X.1 3 3, X.1 0 1, X.1 0 2, X.1 0 3, X.1 1 2, X.1 1 3, X.1 2 3]
      left_inv := fun _ => by
        rw [funext_iff]
        simp [Fin.forall_fin_succ]
      right_inv := fun X => Subtype.ext (mat4_eq rfl rfl rfl rfl (X.2 1 0 (by decide)).symm
        rfl rfl rfl (X.2 2 0 (by decide)).symm (X.2 2 1 (by decide)).symm rfl rfl
        (X.2 3 0 (by decide)).symm (X.2 3 1 (by decide)).symm (X.2 3 2 (by decide)).symm rfl) }
  rw [e.symm.finrank_eq, Module.finrank_fin_fun]
/-- Standard upper-triangular Borel subalgebra $\mathfrak{b}_{\mathfrak{sp}_4}(k)$. -/
def borelSp4Submodule (k : Type*) [Field k] : Submodule k (Matrix (Fin 4) (Fin 4) k) :=
  sp4LieSubmodule k ⊓ borelGl4Submodule k
/-- Coordinate equivalence $(\mathrm{Fin}\,6 \to k) \simeq_k \mathfrak{b}_{\mathfrak{sp}_4}(k)$. -/
def borelSp4CoordEquiv (k : Type*) [Field k] : (Fin 6 → k) ≃ₗ[k] borelSp4Submodule k where
  toFun v := ⟨gsp4ParamMatrix k (v 0) (v 1) 0 (v 2) (v 3) (v 4) (v 5) 0 0 0 0,
    ⟨gsp4ParamMatrix_zero_mem_sp4 k (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) 0 0 0 0, by
      change ∀ i j : Fin 4, j < i → _ = 0
      simp [Fin.forall_fin_succ, gsp4ParamMatrix]⟩⟩
  map_add' u v := Subtype.ext (by
    simpa [add_zero] using param_add k (u 0) (u 1) 0 (u 2) (u 3) (u 4) (u 5) 0 0 0 0
      (v 0) (v 1) 0 (v 2) (v 3) (v 4) (v 5) 0 0 0 0)
  map_smul' c v := Subtype.ext (by
    simpa [mul_zero] using param_smul k c (v 0) (v 1) 0 (v 2) (v 3) (v 4) (v 5) 0 0 0 0)
  invFun X := ![X.1 0 0, X.1 1 1, X.1 0 1, X.1 0 2, X.1 0 3, X.1 1 2]
  left_inv _ := by
    rw [funext_iff]
    simp [Fin.forall_fin_succ, gsp4ParamMatrix]
  right_inv X := Subtype.ext (by
    have hrec := param_eq_sp4 X.2.1
    rwa [X.2.2 1 0 (by decide), X.2.2 2 0 (by decide), X.2.2 2 1 (by decide),
      X.2.2 3 0 (by decide)] at hrec)
/-- Finite-dimensionality of $\mathfrak{b}_{\mathfrak{sp}_4}(k)$. -/
scoped instance instFiniteDimBorelSp4 (k : Type*) [Field k] :
    FiniteDimensional k (borelSp4Submodule k) := Module.Finite.equiv (borelSp4CoordEquiv k)
/-- Exact dimension $\dim_k \mathfrak{b}_{\mathfrak{sp}_4}(k) = 6$. -/
@[scoped simp] theorem finrank_borelSp4Submodule (k : Type*) [Field k] :
    Module.finrank k (borelSp4Submodule k) = 6 := by
  rw [(borelSp4CoordEquiv k).symm.finrank_eq, Module.finrank_fin_fun]
/-- Standard upper-triangular Borel subalgebra $\mathfrak{b}_{\mathfrak{gsp}_4}(k)$. -/
def borelGsp4Submodule (k : Type*) [Field k] : Submodule k (Matrix (Fin 4) (Fin 4) k) :=
  gsp4LieSubmodule k ⊓ borelGl4Submodule k
/-- Explicit coordinate equivalence $(\mathrm{Fin}\,7 \to k) \simeq_k
\mathfrak{b}_{\mathfrak{gsp}_4}(k)$. -/
def borelGsp4CoordEquiv (k : Type*) [Field k] : (Fin 7 → k) ≃ₗ[k] borelGsp4Submodule k where
  toFun v := ⟨gsp4ParamMatrix k (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) 0 0 0 0,
    ⟨gsp4ParamMatrix_mem_gsp4 k (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) 0 0 0 0, by
      change ∀ i j : Fin 4, j < i → _ = 0
      simp [Fin.forall_fin_succ, gsp4ParamMatrix]⟩⟩
  map_add' u v := by
    apply Subtype.ext
    simpa [add_zero] using param_add k (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) 0 0 0 0
      (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) 0 0 0 0
  map_smul' c v := by
    apply Subtype.ext
    simpa [mul_zero] using param_smul k c (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) 0 0 0 0
  invFun X := ![X.1 0 0, X.1 1 1, similitudeDeriv k ⟨X.1, X.2.1⟩,
                X.1 0 1, X.1 0 2, X.1 0 3, X.1 1 2]
  left_inv _ := by
    rw [funext_iff]
    simp [Fin.forall_fin_succ, gsp4ParamMatrix, similitudeDeriv_apply]
  right_inv X := by
    apply Subtype.ext
    have hrec := param_eq ⟨X.1, X.2.1⟩
    rwa [X.2.2 1 0 (by decide), X.2.2 2 0 (by decide), X.2.2 2 1 (by decide),
      X.2.2 3 0 (by decide)] at hrec
/-- Explicit matrix formulas for `sp4CoordEquiv`, `gsp4CoordEquiv`, `borelSp4CoordEquiv`, and
`borelGsp4CoordEquiv`. -/
theorem coordEquivs_coe {k : Type*} [Field k]
    (v10 : Fin 10 → k) (v11 : Fin 11 → k) (v6 : Fin 6 → k) (v7 : Fin 7 → k) :
    (sp4CoordEquiv k v10).1 = gsp4ParamMatrix k (v10 0) (v10 1) 0 (v10 2) (v10 3) (v10 4) (v10 5)
        (v10 6) (v10 7) (v10 8) (v10 9) ∧
      (gsp4CoordEquiv k v11).1 = gsp4ParamMatrix k (v11 0) (v11 1) (v11 2) (v11 3) (v11 4) (v11 5)
        (v11 6) (v11 7) (v11 8) (v11 9) (v11 10) ∧ (borelSp4CoordEquiv k v6).1 =
        gsp4ParamMatrix k (v6 0) (v6 1) 0 (v6 2) (v6 3) (v6 4) (v6 5) 0 0 0 0 ∧
      (borelGsp4CoordEquiv k v7).1 =
        gsp4ParamMatrix k (v7 0) (v7 1) (v7 2) (v7 3) (v7 4) (v7 5) (v7 6) 0 0 0 0 :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Finite-dimensionality of $\mathfrak{b}_{\mathfrak{gsp}_4}(k)$. -/
scoped instance instFiniteDimBorelGsp4 (k : Type*) [Field k] :
    FiniteDimensional k (borelGsp4Submodule k) := Module.Finite.equiv (borelGsp4CoordEquiv k)
/-- Exact dimension $\dim_k \mathfrak{b}_{\mathfrak{gsp}_4}(k) = 7$. -/
@[scoped simp] theorem finrank_borelGsp4Submodule (k : Type*) [Field k] :
    Module.finrank k (borelGsp4Submodule k) = 7 := by
  rw [(borelGsp4CoordEquiv k).symm.finrank_eq, Module.finrank_fin_fun]
/-- Strictly upper-triangular unipotent radical $\mathfrak{u}_{\mathfrak{sp}_4}(k)$. -/
def unipotentSp4Submodule (k : Type*) [Field k] : Submodule k (Matrix (Fin 4) (Fin 4) k) :=
  sp4LieSubmodule k ⊓ entryZeroSubmodule k fun i j => j ≤ i
/-- Exact dimension $\dim_k \mathfrak{u}_{\mathfrak{sp}_4}(k) = 4$. -/
@[scoped simp] theorem finrank_unipotentSp4Submodule (k : Type*) [Field k] :
    Module.finrank k (unipotentSp4Submodule k) = 4 :=
  finrank_sub_gsp4 ![none, none, none, some 0, some 1, some 2, some 3, none, none, none, none]
    ![3, 4, 5, 6] (by decide) (by decide) (fun _ h => sp4LieSubmodule_le_gsp4 k h.1)
    (fun v => ⟨gsp4ParamMatrix_zero_mem_sp4 k 0 0 (v 0) (v 1) (v 2) (v 3) 0 0 0 0, by
      change ∀ i j : Fin 4, j ≤ i → _ = 0
      simp [Fin.forall_fin_succ, gsp4CoordEquiv, gsp4ParamMatrix, mask_vec]⟩)
    (fun X hX => forall_fin11 (fun _ => hX.2 0 0 (le_refl _)) (fun _ => hX.2 1 1 (le_refl _))
      (fun _ => sp4_diag_sum hX.1) nofun nofun nofun nofun (fun _ => hX.2 1 0 (by decide))
      (fun _ => hX.2 2 0 (by decide)) (fun _ => hX.2 2 1 (by decide))
      (fun _ => hX.2 3 0 (by decide)))
/-- Solvability step $[\mathfrak{b}_{\mathfrak{gsp}_4}(k), \mathfrak{b}_{\mathfrak{gsp}_4}(k)]
\subseteq \mathfrak{u}_{\mathfrak{sp}_4}(k)$. -/
theorem lieBracket_borelGsp4_mem_unipotentSp4 {k : Type*} [Field k] {X Y : Matrix (Fin 4) (Fin 4) k}
    (hX : X ∈ borelGsp4Submodule k) (hY : Y ∈ borelGsp4Submodule k) :
    X * Y - Y * X ∈ unipotentSp4Submodule k := by
  refine ⟨lieBracket_mem_sp4_of_mem_gsp4 hX.1 hY.1, fun i j hij => ?_⟩
  simp only [Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hir : r < i
  · rw [hX.2 i r hir, hY.2 i r hir, zero_mul, zero_mul, sub_self]
  · by_cases hri : i = r
    · subst hri
      by_cases hji : j < i
      · rw [hX.2 i j hji, hY.2 i j hji, mul_zero, mul_zero, sub_self]
      · have heq : j = i := le_antisymm hij (not_lt.mp hji)
        subst heq
        ring
    · have hjr : j < r := lt_of_le_of_lt hij (lt_of_le_of_ne (not_lt.mp hir) hri)
      rw [hX.2 r j hjr, hY.2 r j hjr, mul_zero, mul_zero, sub_self]
/-- Diagonal Cartan torus subalgebra $\mathfrak{t}_{\mathfrak{sp}_4}(k)$ of rank $2$. -/
def torusSp4Submodule (k : Type*) [Field k] : Submodule k (Matrix (Fin 4) (Fin 4) k) :=
  sp4LieSubmodule k ⊓ entryZeroSubmodule k fun i j => i ≠ j
/-- Exact dimension $\dim_k \mathfrak{t}_{\mathfrak{sp}_4}(k) = 2$. -/
@[scoped simp] theorem finrank_torusSp4Submodule (k : Type*) [Field k] :
    Module.finrank k (torusSp4Submodule k) = 2 :=
  finrank_sub_gsp4 ![some 0, some 1, none, none, none, none, none, none, none, none, none]
    ![0, 1] (by decide) (by decide) (fun _ h => sp4LieSubmodule_le_gsp4 k h.1)
    (fun v => ⟨gsp4ParamMatrix_zero_mem_sp4 k (v 0) (v 1) 0 0 0 0 0 0 0 0, by
      change ∀ i j : Fin 4, i ≠ j → _ = 0
      simp [Fin.forall_fin_succ, gsp4CoordEquiv, gsp4ParamMatrix, mask_vec]⟩)
    (fun X hX => forall_fin11 nofun nofun (fun _ => sp4_diag_sum hX.1)
      (fun _ => hX.2 0 1 (by decide)) (fun _ => hX.2 0 2 (by decide))
      (fun _ => hX.2 0 3 (by decide)) (fun _ => hX.2 1 2 (by decide))
      (fun _ => hX.2 1 0 (by decide)) (fun _ => hX.2 2 0 (by decide))
      (fun _ => hX.2 2 1 (by decide)) (fun _ => hX.2 3 0 (by decide)))
/-- Diagonal Cartan torus subalgebra $\mathfrak{t}_{\mathfrak{gsp}_4}(k)$ of rank $3$. -/
def torusGsp4Submodule (k : Type*) [Field k] : Submodule k (Matrix (Fin 4) (Fin 4) k) :=
  gsp4LieSubmodule k ⊓ entryZeroSubmodule k fun i j => i ≠ j
/-- Exact dimension $\dim_k \mathfrak{t}_{\mathfrak{gsp}_4}(k) = 3$. -/
@[scoped simp] theorem finrank_torusGsp4Submodule (k : Type*) [Field k] :
    Module.finrank k (torusGsp4Submodule k) = 3 :=
  finrank_sub_gsp4 ![some 0, some 1, some 2, none, none, none, none, none, none, none, none]
    ![0, 1, 2] (by decide) (by decide) (fun _ h => h.1)
    (fun v => ⟨gsp4ParamMatrix_mem_gsp4 k (v 0) (v 1) (v 2) 0 0 0 0 0 0 0 0, by
      change ∀ i j : Fin 4, i ≠ j → _ = 0
      simp [Fin.forall_fin_succ, gsp4CoordEquiv, gsp4ParamMatrix, mask_vec]⟩)
    (fun X hX => forall_fin11 nofun nofun nofun
      (fun _ => hX.2 0 1 (by decide)) (fun _ => hX.2 0 2 (by decide))
      (fun _ => hX.2 0 3 (by decide)) (fun _ => hX.2 1 2 (by decide))
      (fun _ => hX.2 1 0 (by decide)) (fun _ => hX.2 2 0 (by decide))
      (fun _ => hX.2 2 1 (by decide)) (fun _ => hX.2 3 0 (by decide)))
/-- Standard Siegel parabolic subalgebra $\mathfrak{p}_{\mathrm{Siegel}}(\mathfrak{sp}_4(k))$. -/
def siegelParabolicSp4 (k : Type*) [Field k] : Submodule k (Matrix (Fin 4) (Fin 4) k) :=
  sp4LieSubmodule k ⊓ entryZeroSubmodule k fun i j => 2 ≤ i.val ∧ j.val < 2
/-- Exact dimension $\dim_k \mathfrak{p}_{\mathrm{Siegel}}(\mathfrak{sp}_4(k)) = 7$. -/
@[scoped simp] theorem finrank_siegelParabolicSp4 (k : Type*) [Field k] :
    Module.finrank k (siegelParabolicSp4 k) = 7 :=
  finrank_sub_gsp4 ![some 0, some 1, none, some 2, some 3, some 4, some 5, some 6, none, none, none]
    ![0, 1, 3, 4, 5, 6, 7] (by decide) (by decide) (fun _ h => sp4LieSubmodule_le_gsp4 k h.1)
    (fun v => ⟨gsp4ParamMatrix_zero_mem_sp4 k (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) 0 0 0, by
      change ∀ i j : Fin 4, 2 ≤ i.val ∧ j.val < 2 → _ = 0
      simp [Fin.forall_fin_succ, gsp4CoordEquiv, gsp4ParamMatrix, mask_vec]⟩)
    (fun X hX => forall_fin11 nofun nofun (fun _ => sp4_diag_sum hX.1) nofun nofun nofun nofun nofun
      (fun _ => hX.2 2 0 (by decide)) (fun _ => hX.2 2 1 (by decide))
      (fun _ => hX.2 3 0 (by decide)))
/-- Standard Siegel parabolic subalgebra $\mathfrak{p}_{\mathrm{Siegel}}(\mathfrak{gsp}_4(k))$. -/
def siegelParabolicGsp4 (k : Type*) [Field k] : Submodule k (Matrix (Fin 4) (Fin 4) k) :=
  gsp4LieSubmodule k ⊓ entryZeroSubmodule k fun i j => 2 ≤ i.val ∧ j.val < 2
/-- Exact dimension $\dim_k \mathfrak{p}_{\mathrm{Siegel}}(\mathfrak{gsp}_4(k)) = 8$. -/
@[scoped simp] theorem finrank_siegelParabolicGsp4 (k : Type*) [Field k] :
    Module.finrank k (siegelParabolicGsp4 k) = 8 :=
  finrank_sub_gsp4
    ![some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7, none, none, none]
    ![0, 1, 2, 3, 4, 5, 6, 7] (by decide) (by decide) (fun _ h => h.1)
    (fun v => ⟨gsp4ParamMatrix_mem_gsp4 k (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) 0 0 0, by
      change ∀ i j : Fin 4, 2 ≤ i.val ∧ j.val < 2 → _ = 0
      simp [Fin.forall_fin_succ, gsp4CoordEquiv, gsp4ParamMatrix, mask_vec]⟩)
    (fun X hX => forall_fin11 nofun nofun nofun nofun nofun nofun nofun nofun
      (fun _ => hX.2 2 0 (by decide)) (fun _ => hX.2 2 1 (by decide))
      (fun _ => hX.2 3 0 (by decide)))
/-- Standard Klingen parabolic subalgebra $\mathfrak{p}_{\mathrm{Klingen}}(\mathfrak{sp}_4(k))$. -/
def klingenParabolicSp4 (k : Type*) [Field k] : Submodule k (Matrix (Fin 4) (Fin 4) k) :=
  sp4LieSubmodule k ⊓ entryZeroSubmodule k fun i j => (0 < i.val ∧ j = 0) ∨ (i = 3 ∧ j.val < 3)
/-- Exact dimension $\dim_k \mathfrak{p}_{\mathrm{Klingen}}(\mathfrak{sp}_4(k)) = 7$. -/
@[scoped simp] theorem finrank_klingenParabolicSp4 (k : Type*) [Field k] :
    Module.finrank k (klingenParabolicSp4 k) = 7 :=
  finrank_sub_gsp4 ![some 0, some 1, none, some 2, some 3, some 4, some 5, none, none, some 6, none]
    ![0, 1, 3, 4, 5, 6, 9] (by decide) (by decide) (fun _ h => sp4LieSubmodule_le_gsp4 k h.1)
    (fun v => ⟨gsp4ParamMatrix_zero_mem_sp4 k (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) 0 0 (v 6) 0, by
      change ∀ i j : Fin 4, (0 < i.val ∧ j = 0) ∨ (i = 3 ∧ j.val < 3) → _ = 0
      simp [Fin.forall_fin_succ, gsp4CoordEquiv, gsp4ParamMatrix, mask_vec]⟩)
    (fun X hX => forall_fin11 nofun nofun (fun _ => sp4_diag_sum hX.1) nofun nofun nofun nofun
      (fun _ => hX.2 1 0 (by decide)) (fun _ => hX.2 2 0 (by decide)) nofun
      (fun _ => hX.2 3 0 (by decide)))
/-- Standard Klingen parabolic subalgebra $\mathfrak{p}_{\mathrm{Klingen}}(\mathfrak{gsp}_4(k))$. -/
def klingenParabolicGsp4 (k : Type*) [Field k] : Submodule k (Matrix (Fin 4) (Fin 4) k) :=
  gsp4LieSubmodule k ⊓ entryZeroSubmodule k fun i j => (0 < i.val ∧ j = 0) ∨ (i = 3 ∧ j.val < 3)
/-- Exact dimension $\dim_k \mathfrak{p}_{\mathrm{Klingen}}(\mathfrak{gsp}_4(k)) = 8$. -/
@[scoped simp] theorem finrank_klingenParabolicGsp4 (k : Type*) [Field k] :
    Module.finrank k (klingenParabolicGsp4 k) = 8 :=
  finrank_sub_gsp4
    ![some 0, some 1, some 2, some 3, some 4, some 5, some 6, none, none, some 7, none]
    ![0, 1, 2, 3, 4, 5, 6, 9] (by decide) (by decide) (fun _ h => h.1)
    (fun v => ⟨gsp4ParamMatrix_mem_gsp4 k (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) 0 0 (v 7) 0, by
      change ∀ i j : Fin 4, (0 < i.val ∧ j = 0) ∨ (i = 3 ∧ j.val < 3) → _ = 0
      simp [Fin.forall_fin_succ, gsp4CoordEquiv, gsp4ParamMatrix, mask_vec]⟩)
    (fun X hX => forall_fin11 nofun nofun nofun nofun nofun nofun nofun
      (fun _ => hX.2 1 0 (by decide)) (fun _ => hX.2 2 0 (by decide)) nofun
      (fun _ => hX.2 3 0 (by decide)))
/-- Intersection $\mathfrak{p}_{\mathrm{Siegel}} \sqcap \mathfrak{p}_{\mathrm{Klingen}} =
\mathfrak{b}_{\mathfrak{sp}_4}$. -/
theorem siegel_inf_klingen_eq_borelSp4 (k : Type*) [Field k] :
    siegelParabolicSp4 k ⊓ klingenParabolicSp4 k = borelSp4Submodule k := by
  ext X
  refine ⟨fun ⟨⟨hsp, hs⟩, ⟨_, hk⟩⟩ => ⟨hsp, fun i j hij => ?_⟩, fun ⟨hsp, hb⟩ =>
      ⟨⟨hsp, fun i j ⟨hi, hj⟩ => hb i j (Fin.lt_def.mpr (lt_of_lt_of_le hj hi))⟩,
       ⟨hsp, fun i j h => h.elim (fun ⟨hi, hj⟩ => hj ▸ hb i 0 hi)
         (fun ⟨hi, hj⟩ => hi ▸ hb 3 j hj)⟩⟩⟩
  fin_cases i
  · exact absurd hij (Nat.not_lt_zero j.val)
  · rw [show j = 0 from Fin.ext (Nat.lt_one_iff.mp hij)]
    exact hk 1 0 (Or.inl ⟨by decide, rfl⟩)
  · exact hs 2 j ⟨by decide, hij⟩
  · exact hk 3 j (Or.inr ⟨rfl, hij⟩)
/-! ### 5. Genestier–Tilouine Borel flag tangent quotient equivalences and dimensions -/
private theorem lower_add {k : Type*} [Field k] (X Y : Matrix (Fin 4) (Fin 4) k) :
    ![(X + Y) 1 0, (X + Y) 2 0, (X + Y) 2 1, (X + Y) 3 0] =
      ![X 1 0, X 2 0, X 2 1, X 3 0] + ![Y 1 0, Y 2 0, Y 2 1, Y 3 0] := by
  rw [funext_iff]
  simp [Fin.forall_fin_succ]
private theorem lower_smul {k : Type*} [Field k] (c : k) (X : Matrix (Fin 4) (Fin 4) k) :
    ![(c • X) 1 0, (c • X) 2 0, (c • X) 2 1, (c • X) 3 0] =
      c • ![X 1 0, X 2 0, X 2 1, X 3 0] := by
  rw [funext_iff]
  simp [Fin.forall_fin_succ]
private theorem lower_sub_borel {k : Type*} [Field k] (X : gsp4LieSubmodule k) :
    gsp4ParamMatrix k 0 0 0 0 0 0 0 (X.1 1 0) (X.1 2 0) (X.1 2 1) (X.1 3 0) - X.1 ∈
      borelGsp4Submodule k := by
  have hdiff : gsp4ParamMatrix k 0 0 0 0 0 0 0 (X.1 1 0) (X.1 2 0) (X.1 2 1) (X.1 3 0) - X.1 =
      gsp4ParamMatrix k (-X.1 0 0) (-X.1 1 1) (-similitudeDeriv k X)
        (-X.1 0 1) (-X.1 0 2) (-X.1 0 3) (-X.1 1 2) 0 0 0 0 := by
    conv_lhs => rw [(param_eq X).symm]
    rw [← Matrix.ext_iff]
    simp [gsp4ParamMatrix, Fin.forall_fin_succ]
    ring
  rw [hdiff]
  refine ⟨gsp4ParamMatrix_mem_gsp4 k _ _ _ _ _ _ _ _ _ _ _, ?_⟩
  change ∀ i j : Fin 4, j < i → _ = 0
  simp [Fin.forall_fin_succ, gsp4ParamMatrix]
/-- Explicit $k$-linear equivalence $\mathfrak{sp}_4(k) / \mathfrak{b}_{\mathfrak{sp}_4}(k)
\simeq_k (\mathrm{Fin}\,4 \to k)$. -/
def sp4QuotBorelEquiv (k : Type*) [Field k] :
    ((sp4LieSubmodule k) ⧸ (borelSp4Submodule k).comap (sp4LieSubmodule k).subtype) ≃ₗ[k]
      (Fin 4 → k) where
  toFun := Submodule.liftQ ((borelSp4Submodule k).comap (sp4LieSubmodule k).subtype)
    ({ toFun := fun X => ![X.1 1 0, X.1 2 0, X.1 2 1, X.1 3 0]
       map_add' := fun X Y => by exact lower_add X.1 Y.1
       map_smul' := fun c X => by exact lower_smul c X.1 } : sp4LieSubmodule k →ₗ[k] (Fin 4 → k))
    (fun X hX => by
      rw [LinearMap.mem_ker, funext_iff]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Fin.forall_fin_succ,
        Fin.isValue, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero, Matrix.cons_val_succ]
      exact ⟨hX.2 1 0 (by decide), hX.2 2 0 (by decide), hX.2 2 1 (by decide),
        hX.2 3 0 (by decide)⟩)
  map_add' x y := map_add _ x y
  map_smul' c x := map_smul _ c x
  invFun v := Submodule.Quotient.mk ⟨gsp4ParamMatrix k 0 0 0 0 0 0 0 (v 0) (v 1) (v 2) (v 3),
     gsp4ParamMatrix_zero_mem_sp4 k 0 0 0 0 0 0 (v 0) (v 1) (v 2) (v 3)⟩
  left_inv x := by
    refine Submodule.Quotient.induction_on _ x fun X => ?_
    rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
    exact ⟨(sp4LieSubmodule k).sub_mem (gsp4ParamMatrix_zero_mem_sp4 k _ _ _ _ _ _ _ _ _ _) X.2,
      by exact (lower_sub_borel ⟨X.1, sp4LieSubmodule_le_gsp4 k X.2⟩).2⟩
  right_inv _ := by
    rw [funext_iff]
    simp [Fin.forall_fin_succ, gsp4ParamMatrix]
/-- Exact Genestier–Tilouine symplectic Borel flag tangent dimension $4$. -/
@[scoped simp] theorem finrank_sp4_quot_borelSp4 (k : Type*) [Field k] : Module.finrank k
      ((sp4LieSubmodule k) ⧸ (borelSp4Submodule k).comap (sp4LieSubmodule k).subtype) = 4 := by
  rw [(sp4QuotBorelEquiv k).finrank_eq, Module.finrank_fin_fun]
/-- Explicit $k$-linear equivalence $\mathfrak{gsp}_4(k) / \mathfrak{b}_{\mathfrak{gsp}_4}(k)
\simeq_k (\mathrm{Fin}\,4 \to k)$. -/
def gsp4QuotBorelEquiv (k : Type*) [Field k] :
    ((gsp4LieSubmodule k) ⧸ (borelGsp4Submodule k).comap (gsp4LieSubmodule k).subtype) ≃ₗ[k]
      (Fin 4 → k) where
  toFun := Submodule.liftQ ((borelGsp4Submodule k).comap (gsp4LieSubmodule k).subtype)
    ({ toFun := fun X => ![X.1 1 0, X.1 2 0, X.1 2 1, X.1 3 0]
       map_add' := fun X Y => by exact lower_add X.1 Y.1
       map_smul' := fun c X => by exact lower_smul c X.1 } : gsp4LieSubmodule k →ₗ[k] (Fin 4 → k))
    (fun X hX => by
      rw [LinearMap.mem_ker, funext_iff]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Fin.forall_fin_succ,
        Fin.isValue, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero, Matrix.cons_val_succ]
      exact ⟨hX.2 1 0 (by decide), hX.2 2 0 (by decide), hX.2 2 1 (by decide),
        hX.2 3 0 (by decide)⟩)
  map_add' x y := map_add _ x y
  map_smul' c x := map_smul _ c x
  invFun v := Submodule.Quotient.mk ⟨gsp4ParamMatrix k 0 0 0 0 0 0 0 (v 0) (v 1) (v 2) (v 3),
     gsp4ParamMatrix_mem_gsp4 k 0 0 0 0 0 0 0 (v 0) (v 1) (v 2) (v 3)⟩
  left_inv x := by
    refine Submodule.Quotient.induction_on _ x fun X => ?_
    rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
    exact lower_sub_borel X
  right_inv _ := by
    rw [funext_iff]
    simp [Fin.forall_fin_succ, gsp4ParamMatrix]
/-- Exact Genestier–Tilouine general symplectic Borel flag tangent dimension $4$. -/
@[scoped simp] theorem finrank_gsp4_quot_borelGsp4 (k : Type*) [Field k] : Module.finrank k
      ((gsp4LieSubmodule k) ⧸ (borelGsp4Submodule k).comap (gsp4LieSubmodule k).subtype) = 4 := by
  rw [(gsp4QuotBorelEquiv k).finrank_eq, Module.finrank_fin_fun]
/-- Explicit $k$-linear equivalence $\mathfrak{gsp}_4(k) / \mathfrak{b}_{\mathfrak{sp}_4}(k)
\simeq_k (\mathrm{Fin}\,5 \to k)$. -/
def gsp4QuotSp4BorelEquiv (k : Type*) [Field k] :
    ((gsp4LieSubmodule k) ⧸ (borelSp4Submodule k).comap (gsp4LieSubmodule k).subtype) ≃ₗ[k]
      (Fin 5 → k) where
  toFun := Submodule.liftQ ((borelSp4Submodule k).comap (gsp4LieSubmodule k).subtype)
    ({ toFun := fun X => ![X.1 1 0, X.1 2 0, X.1 2 1, X.1 3 0, similitudeDeriv k X]
       map_add' := fun _ _ => by
         rw [funext_iff]
         simp [Fin.forall_fin_succ, similitudeDeriv_apply]
         ring
       map_smul' := fun _ _ => by
         rw [funext_iff]
         simp [Fin.forall_fin_succ, similitudeDeriv_apply, mul_add] } :
      gsp4LieSubmodule k →ₗ[k] (Fin 5 → k))
    (fun X hX => by
      rw [LinearMap.mem_ker, funext_iff]
      simp only [similitudeDeriv_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
        Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      exact ⟨hX.2 1 0 (by decide), hX.2 2 0 (by decide), hX.2 2 1 (by decide),
        hX.2 3 0 (by decide), sp4_diag_sum hX.1⟩)
  map_add' x y := map_add _ x y
  map_smul' c x := map_smul _ c x
  invFun v := Submodule.Quotient.mk ⟨gsp4ParamMatrix k 0 0 (v 4) 0 0 0 0 (v 0) (v 1) (v 2) (v 3),
     gsp4ParamMatrix_mem_gsp4 k 0 0 (v 4) 0 0 0 0 (v 0) (v 1) (v 2) (v 3)⟩
  left_inv x := by
    refine Submodule.Quotient.induction_on _ x fun X => ?_
    rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
    simp only [Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk]
    change gsp4ParamMatrix k 0 0 (similitudeDeriv k X) 0 0 0 0
      (X.1 1 0) (X.1 2 0) (X.1 2 1) (X.1 3 0) - X.1 ∈ borelSp4Submodule k
    have hdiff : gsp4ParamMatrix k 0 0 (similitudeDeriv k X) 0 0 0 0
          (X.1 1 0) (X.1 2 0) (X.1 2 1) (X.1 3 0) - X.1 =
        gsp4ParamMatrix k (-X.1 0 0) (-X.1 1 1) 0
          (-X.1 0 1) (-X.1 0 2) (-X.1 0 3) (-X.1 1 2) 0 0 0 0 := by
      conv_lhs => rw [(param_eq X).symm]
      rw [← Matrix.ext_iff]
      simp [gsp4ParamMatrix, Fin.forall_fin_succ]
    rw [hdiff]
    refine ⟨gsp4ParamMatrix_zero_mem_sp4 k _ _ _ _ _ _ _ _ _ _, ?_⟩
    change ∀ i j : Fin 4, j < i → _ = 0
    simp [Fin.forall_fin_succ, gsp4ParamMatrix]
  right_inv _ := by
    rw [funext_iff]
    simp [Fin.forall_fin_succ, gsp4ParamMatrix, similitudeDeriv_apply]
/-- Evaluation of `sp4QuotBorelEquiv`, `gsp4QuotBorelEquiv`, and `gsp4QuotSp4BorelEquiv` on
quotient classes. -/
theorem quotBorelEquivs_mk {k : Type*} [Field k] (X : sp4LieSubmodule k) (Y : gsp4LieSubmodule k) :
    sp4QuotBorelEquiv k (Submodule.Quotient.mk X) = ![X.1 1 0, X.1 2 0, X.1 2 1, X.1 3 0] ∧
      gsp4QuotBorelEquiv k (Submodule.Quotient.mk Y) = ![Y.1 1 0, Y.1 2 0, Y.1 2 1, Y.1 3 0] ∧
      gsp4QuotSp4BorelEquiv k (Submodule.Quotient.mk Y) =
        ![Y.1 1 0, Y.1 2 0, Y.1 2 1, Y.1 3 0, similitudeDeriv k Y] :=
  ⟨rfl, rfl, rfl⟩
/-- Exact Genestier–Tilouine unfixed-multiplier Borel quotient dimension $5$. -/
@[scoped simp] theorem finrank_gsp4_quot_borelSp4 (k : Type*) [Field k] : Module.finrank k
      ((gsp4LieSubmodule k) ⧸ (borelSp4Submodule k).comap (gsp4LieSubmodule k).subtype) = 5 := by
  rw [(gsp4QuotSp4BorelEquiv k).finrank_eq, Module.finrank_fin_fun]
/-- Decomposition $5 = 4 + 1$ comparing $\mathfrak{gsp}_4 / \mathfrak{b}_{\mathfrak{sp}_4}$
against $\mathfrak{sp}_4 / \mathfrak{b}_{\mathfrak{sp}_4}$. -/
theorem finrank_gsp4_quot_borelSp4_decomp (k : Type*) [Field k] : Module.finrank k
        ((gsp4LieSubmodule k) ⧸ (borelSp4Submodule k).comap (gsp4LieSubmodule k).subtype) =
      Module.finrank k
        ((sp4LieSubmodule k) ⧸ (borelSp4Submodule k).comap (sp4LieSubmodule k).subtype) + 1 := by
  rw [finrank_gsp4_quot_borelSp4, finrank_sp4_quot_borelSp4]
/-! ### 6. Symplectic Hodge–Tate weight gradings and induced step-$0$ Hodge filtrations -/
/-- Pure-data $4$-tuple $(w_0, w_1, w_2, w_3) \in \mathbb{Z}^4$ of Hodge–Tate weights. -/
structure Gsp4HodgeGrading where
  /-- Highest coordinate Hodge–Tate weight $w_0$. -/
  w0 : ℤ
  /-- Second coordinate Hodge–Tate weight $w_1$. -/
  w1 : ℤ
  /-- Third coordinate Hodge–Tate weight $w_2$. -/
  w2 : ℤ
  /-- Lowest coordinate Hodge–Tate weight $w_3$. -/
  w3 : ℤ
/-- Extensionality for `Gsp4HodgeGrading`. -/
@[scoped ext] theorem gsp4HodgeGrading_ext {p q : Gsp4HodgeGrading}
    (h0 : p.w0 = q.w0) (h1 : p.w1 = q.w1) (h2 : p.w2 = q.w2) (h3 : p.w3 = q.w3) : p = q := by
  cases p
  cases q
  congr
/-- Evaluation of a `Gsp4HodgeGrading` on a basis index $i \in \mathrm{Fin}\,4$. -/
def hodgeWeightAt (w : Gsp4HodgeGrading) (i : Fin 4) : ℤ :=
  match i with | ⟨0, _⟩ => w.w0 | ⟨1, _⟩ => w.w1 | ⟨2, _⟩ => w.w2 | ⟨3, _⟩ => w.w3
/-- Coordinate projections of `hodgeWeightAt` across $\mathrm{Fin}\,4$. -/
theorem hodgeWeightAt_eval (w : Gsp4HodgeGrading) :
    hodgeWeightAt w 0 = w.w0 ∧ hodgeWeightAt w 1 = w.w1 ∧
      hodgeWeightAt w 2 = w.w2 ∧ hodgeWeightAt w 3 = w.w3 := ⟨rfl, rfl, rfl, rfl⟩
/-- Similitude Hodge–Tate weight $w_0 + w_3$ of a `Gsp4HodgeGrading`. -/
def hodgeSimilitudeWeight (w : Gsp4HodgeGrading) : ℤ := w.w0 + w.w3
/-- Symplectic self-duality condition $w_0 + w_3 = w_1 + w_2$. -/
def IsSymplecticSelfDualHodge (w : Gsp4HodgeGrading) : Prop := w.w0 + w.w3 = w.w1 + w.w2
/-- Regular symplectic Hodge–Tate condition: $w_3 < w_2 < w_1 < w_0$ and $w_0 + w_3 = w_1 + w_2$. -/
def IsRegularSymplecticHodge (w : Gsp4HodgeGrading) : Prop :=
  w.w3 < w.w2 ∧ w.w2 < w.w1 ∧ w.w1 < w.w0 ∧ w.w0 + w.w3 = w.w1 + w.w2
/-- Every regular symplectic Hodge grading satisfies symplectic self-duality. -/
theorem isSymplecticSelfDual_of_regular {w : Gsp4HodgeGrading}
    (hw : IsRegularSymplecticHodge w) : IsSymplecticSelfDualHodge w := hw.2.2.2
/-- Step-$0$ Hodge filtration submodule $\mathrm{Fil}^0_w(\mathfrak{gl}_4(k))$. -/
def hodgeFil0Gl4 (k : Type*) [Field k] (w : Gsp4HodgeGrading) :
    Submodule k (Matrix (Fin 4) (Fin 4) k) where
  carrier := {X | ∀ i j : Fin 4, X i j ≠ 0 → hodgeWeightAt w j ≤ hodgeWeightAt w i}
  zero_mem' _ _ h := absurd rfl h
  add_mem' {X Y} hX hY i j hij := by
    by_cases hXi : X i j = 0
    · exact hY i j fun hY0 => hij (by simp only [Matrix.add_apply, hXi, hY0, add_zero])
    · exact hX i j hXi
  smul_mem' _ {X} hX i j hij :=
    hX i j fun hX0 => hij (by simp only [Matrix.smul_apply, hX0, smul_zero])
/-- Step-$0$ Hodge filtration submodule $\mathrm{Fil}^0_w(\mathfrak{sp}_4(k))$. -/
def hodgeFil0Sp4 (k : Type*) [Field k] (w : Gsp4HodgeGrading) :
    Submodule k (Matrix (Fin 4) (Fin 4) k) := sp4LieSubmodule k ⊓ hodgeFil0Gl4 k w
/-- Step-$0$ Hodge filtration submodule $\mathrm{Fil}^0_w(\mathfrak{gsp}_4(k))$. -/
def hodgeFil0Gsp4 (k : Type*) [Field k] (w : Gsp4HodgeGrading) :
    Submodule k (Matrix (Fin 4) (Fin 4) k) := gsp4LieSubmodule k ⊓ hodgeFil0Gl4 k w
private theorem hodge_le_iff {w : Gsp4HodgeGrading}
    (h32 : w.w3 < w.w2) (h21 : w.w2 < w.w1) (h10 : w.w1 < w.w0) :
    ∀ i j : Fin 4, (hodgeWeightAt w j ≤ hodgeWeightAt w i ↔ i ≤ j) := by
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true, hodgeWeightAt]
  exact ⟨⟨iff_of_true (le_refl _) (le_refl _), ⟨fun _ => Fin.zero_le _, fun _ => le_of_lt h10⟩,
      ⟨fun _ => Fin.zero_le _, fun _ => le_of_lt (lt_trans h21 h10)⟩,
      ⟨fun _ => Fin.zero_le _, fun _ => le_of_lt (lt_trans h32 (lt_trans h21 h10))⟩⟩,
    ⟨⟨fun h => absurd h (not_le_of_gt h10), fun h => absurd h (by decide)⟩,
      iff_of_true (le_refl _) (le_refl _), ⟨fun _ => by decide, fun _ => le_of_lt h21⟩,
      ⟨fun _ => by decide, fun _ => le_of_lt (lt_trans h32 h21)⟩⟩,
    ⟨⟨fun h => absurd h (not_le_of_gt (lt_trans h21 h10)), fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (not_le_of_gt h21), fun h => absurd h (by decide)⟩,
      iff_of_true (le_refl _) (le_refl _), ⟨fun _ => by decide, fun _ => le_of_lt h32⟩⟩,
    ⟨⟨fun h => absurd h (not_le_of_gt (lt_trans h32 (lt_trans h21 h10))),
        fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (not_le_of_gt (lt_trans h32 h21)), fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (not_le_of_gt h32), fun h => absurd h (by decide)⟩,
      iff_of_true (le_refl _) (le_refl _)⟩⟩
/-- Regular ambient Hodge filtration identity $\mathrm{Fil}^0_w(\mathfrak{gl}_4(k)) =
\mathfrak{b}_{\mathfrak{gl}_4}(k)$. -/
theorem hodgeFil0Gl4_eq_borelGl4_of_regular (k : Type*) [Field k] {w : Gsp4HodgeGrading}
    (hw : IsRegularSymplecticHodge w) : hodgeFil0Gl4 k w = borelGl4Submodule k := by
  ext X
  refine ⟨fun hX i j hij => ?_, fun hX i j hne => ?_⟩
  · by_contra hne
    exact not_lt_of_ge ((hodge_le_iff hw.1 hw.2.1 hw.2.2.1 i j).mp (hX i j hne)) hij
  · rw [hodge_le_iff hw.1 hw.2.1 hw.2.2.1 i j]
    by_contra hnot
    exact hne (hX i j (lt_of_not_ge hnot))
/-- Regular Hodge filtration identity $\mathrm{Fil}^0_w(\mathfrak{sp}_4(k)) =
\mathfrak{b}_{\mathfrak{sp}_4}(k)$. -/
theorem hodgeFil0Sp4_eq_borelSp4_of_regular (k : Type*) [Field k] {w : Gsp4HodgeGrading}
    (hw : IsRegularSymplecticHodge w) : hodgeFil0Sp4 k w = borelSp4Submodule k := by
  change sp4LieSubmodule k ⊓ hodgeFil0Gl4 k w = sp4LieSubmodule k ⊓ borelGl4Submodule k
  rw [hodgeFil0Gl4_eq_borelGl4_of_regular k hw]
/-- Regular step-$0$ symplectic Hodge filtration dimension $6$. -/
theorem finrank_hodgeFil0Sp4_of_regular (k : Type*) [Field k] {w : Gsp4HodgeGrading}
    (hw : IsRegularSymplecticHodge w) : Module.finrank k (hodgeFil0Sp4 k w) = 6 := by
  rw [hodgeFil0Sp4_eq_borelSp4_of_regular k hw, finrank_borelSp4Submodule]
/-- Regular Hodge filtration identity $\mathrm{Fil}^0_w(\mathfrak{gsp}_4(k)) =
\mathfrak{b}_{\mathfrak{gsp}_4}(k)$. -/
theorem hodgeFil0Gsp4_eq_borelGsp4_of_regular (k : Type*) [Field k] {w : Gsp4HodgeGrading}
    (hw : IsRegularSymplecticHodge w) : hodgeFil0Gsp4 k w = borelGsp4Submodule k := by
  change gsp4LieSubmodule k ⊓ hodgeFil0Gl4 k w = gsp4LieSubmodule k ⊓ borelGl4Submodule k
  rw [hodgeFil0Gl4_eq_borelGl4_of_regular k hw]
/-- Regular step-$0$ general symplectic Hodge filtration dimension $7$. -/
theorem finrank_hodgeFil0Gsp4_of_regular (k : Type*) [Field k] {w : Gsp4HodgeGrading}
    (hw : IsRegularSymplecticHodge w) : Module.finrank k (hodgeFil0Gsp4 k w) = 7 := by
  rw [hodgeFil0Gsp4_eq_borelGsp4_of_regular k hw, finrank_borelGsp4Submodule]
/-- Regular symplectic Hodge tangent quotient dimension $4$. -/
theorem finrank_sp4_quot_hodgeFil0_of_regular (k : Type*) [Field k] {w : Gsp4HodgeGrading}
    (hw : IsRegularSymplecticHodge w) : Module.finrank k
      ((sp4LieSubmodule k) ⧸ (hodgeFil0Sp4 k w).comap (sp4LieSubmodule k).subtype) = 4 := by
  rw [hodgeFil0Sp4_eq_borelSp4_of_regular k hw, finrank_sp4_quot_borelSp4]
/-- Regular general symplectic Hodge tangent quotient dimension $4$. -/
theorem finrank_gsp4_quot_hodgeFil0_of_regular (k : Type*) [Field k] {w : Gsp4HodgeGrading}
    (hw : IsRegularSymplecticHodge w) : Module.finrank k
      ((gsp4LieSubmodule k) ⧸ (hodgeFil0Gsp4 k w).comap (gsp4LieSubmodule k).subtype) = 4 := by
  rw [hodgeFil0Gsp4_eq_borelGsp4_of_regular k hw, finrank_gsp4_quot_borelGsp4]
/-! ### 7. Genestier–Tilouine and BCGP local ordinary / Fontaine–Laffaille tangent balance -/
/-- Pure-data local $p$-adic configuration pairing local degree $d_v$ with a Hodge grading $w$. -/
structure Gsp4LocalConfig where
  /-- Local extension degree $d_v = [F_v : \mathbb{Q}_p]$. -/
  localDegree : ℕ
  /-- Symplectic Hodge–Tate weight grading $w \in \mathbb{Z}^4$. -/
  hodge : Gsp4HodgeGrading
/-- Extensionality for `Gsp4LocalConfig`. -/
@[scoped ext] theorem gsp4LocalConfig_ext {c1 c2 : Gsp4LocalConfig}
    (hd : c1.localDegree = c2.localDegree) (hw : c1.hodge = c2.hodge) : c1 = c2 := by
  cases c1
  cases c2
  congr
private theorem finrank_comap_sp4 (k : Type*) [Field k]
    (S : Submodule k (Matrix (Fin 4) (Fin 4) k)) (hS : S ≤ sp4LieSubmodule k) :
    Module.finrank k (S.comap (sp4LieSubmodule k).subtype) = Module.finrank k S := by
  have hS' : S ≤ LinearMap.range (sp4LieSubmodule k).subtype := by rwa [Submodule.range_subtype]
  have e := Submodule.equivMapOfInjective (sp4LieSubmodule k).subtype Subtype.val_injective
    (S.comap (sp4LieSubmodule k).subtype)
  rw [e.finrank_eq, Submodule.map_comap_eq_of_le hS']
private theorem finrank_fin_pi (k : Type*) [Field k] (M : Type*) [AddCommGroup M]
    [Module k M] [Module.Finite k M] (d : ℕ) :
    Module.finrank k (Fin d → M) = d * Module.finrank k M := by
  have : ∀ _ : Fin d, Module.Free k M := fun _ => inferInstance
  rw [Module.finrank_pi_fintype]
  simp [Finset.sum_const]
/-- General rank-nullity Hodge tangent-excess law for any $k$-linear coboundary map $\delta :
\mathfrak{sp}_4(k) \to_k Z^1_v$ into a framed local cocycle module. -/
theorem localSp4_selmer_excess_general (k : Type*) [Field k] (cfg : Gsp4LocalConfig)
    {Z1 : Type*} [AddCommGroup Z1] [Module k Z1] (δ : sp4LieSubmodule k →ₗ[k] Z1)
    (e : Z1 ≃ₗ[k] sp4LieSubmodule k × (Fin cfg.localDegree →
        ((sp4LieSubmodule k) ⧸ (hodgeFil0Sp4 k cfg.hodge).comap (sp4LieSubmodule k).subtype))) :
    Module.finrank k (hodgeFil0Sp4 k cfg.hodge) ≤ Module.finrank k (sp4LieSubmodule k) ∧
      Module.finrank k (LinearMap.ker δ) ≤ Module.finrank k (Z1 ⧸ LinearMap.range δ) ∧
      Module.finrank k (Z1 ⧸ LinearMap.range δ) - Module.finrank k (LinearMap.ker δ) =
        cfg.localDegree *
          (Module.finrank k (sp4LieSubmodule k) - Module.finrank k (hodgeFil0Sp4 k cfg.hodge)) := by
  have : Module.Finite k Z1 := Module.Finite.equiv e.symm
  have hq_add := Submodule.finrank_quotient_add_finrank
    ((hodgeFil0Sp4 k cfg.hodge).comap (sp4LieSubmodule k).subtype)
  rw [finrank_comap_sp4 k (hodgeFil0Sp4 k cfg.hodge) (fun _ h => h.1)] at hq_add
  have hq_eq : Module.finrank k
      ((sp4LieSubmodule k) ⧸ (hodgeFil0Sp4 k cfg.hodge).comap (sp4LieSubmodule k).subtype) =
      Module.finrank k (sp4LieSubmodule k) - Module.finrank k (hodgeFil0Sp4 k cfg.hodge) := by
    omega
  have hZ1 : Module.finrank k Z1 = Module.finrank k (sp4LieSubmodule k) +
      cfg.localDegree * (Module.finrank k (sp4LieSubmodule k) -
        Module.finrank k (hodgeFil0Sp4 k cfg.hodge)) := by
    rw [e.finrank_eq, Module.finrank_prod, finrank_fin_pi, hq_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker δ
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range δ)
  exact ⟨by omega, by omega, by omega⟩
/-- Genestier–Tilouine and BCGP Proposition 7.4.3 fixed-multiplier local Selmer tangent-excess
and framed dimension law ($10 + 4 d_v$ and $4 d_v$) for regular symplectic Hodge gradings. -/
theorem localSp4_selmer_excess_regular (k : Type*) [Field k] (cfg : Gsp4LocalConfig)
    (hw : IsRegularSymplecticHodge cfg.hodge) {Z1 : Type*} [AddCommGroup Z1] [Module k Z1]
    (δ : sp4LieSubmodule k →ₗ[k] Z1) (e : Z1 ≃ₗ[k] sp4LieSubmodule k × (Fin cfg.localDegree →
        ((sp4LieSubmodule k) ⧸ (hodgeFil0Sp4 k cfg.hodge).comap (sp4LieSubmodule k).subtype))) :
    Module.finrank k Z1 = 10 + 4 * cfg.localDegree ∧
      Module.finrank k (LinearMap.ker δ) ≤ Module.finrank k (Z1 ⧸ LinearMap.range δ) ∧
      Module.finrank k (Z1 ⧸ LinearMap.range δ) - Module.finrank k (LinearMap.ker δ) =
        cfg.localDegree *
          (Module.finrank k (sp4LieSubmodule k) - Module.finrank k (hodgeFil0Sp4 k cfg.hodge)) ∧
      Module.finrank k (Z1 ⧸ LinearMap.range δ) - Module.finrank k (LinearMap.ker δ) =
        4 * cfg.localDegree := by
  obtain ⟨_, hker_le, hex⟩ := localSp4_selmer_excess_general k cfg δ e
  have hZ1 : Module.finrank k Z1 = 10 + 4 * cfg.localDegree := by
    rw [e.finrank_eq, Module.finrank_prod, finrank_fin_pi, finrank_sp4LieSubmodule,
      finrank_sp4_quot_hodgeFil0_of_regular k hw]
    ring
  have hex4 : Module.finrank k (Z1 ⧸ LinearMap.range δ) - Module.finrank k (LinearMap.ker δ) =
      4 * cfg.localDegree := by
    rw [hex, finrank_sp4LieSubmodule, finrank_hodgeFil0Sp4_of_regular k hw]
    ring
  exact ⟨hZ1, hker_le, hex, hex4⟩
/-- Genestier–Tilouine Section 2.2.2 unfixed-multiplier local Selmer tangent-excess law for
$\mathfrak{gsp}_4$ modulo $\mathrm{Fil}^0_w(\mathfrak{sp}_4(k))$: excess $5 d_v = (4 + 1) d_v$. -/
theorem localGsp4_unfixed_excess_regular (k : Type*) [Field k] (cfg : Gsp4LocalConfig)
    (hw : IsRegularSymplecticHodge cfg.hodge) {Z1 : Type*} [AddCommGroup Z1] [Module k Z1]
    (δ : gsp4LieSubmodule k →ₗ[k] Z1) (e : Z1 ≃ₗ[k] gsp4LieSubmodule k × (Fin cfg.localDegree →
        ((gsp4LieSubmodule k) ⧸ (hodgeFil0Sp4 k cfg.hodge).comap (gsp4LieSubmodule k).subtype))) :
    Module.finrank k Z1 = 11 + 5 * cfg.localDegree ∧
      Module.finrank k (LinearMap.ker δ) ≤ Module.finrank k (Z1 ⧸ LinearMap.range δ) ∧
      Module.finrank k (Z1 ⧸ LinearMap.range δ) - Module.finrank k (LinearMap.ker δ) =
        5 * cfg.localDegree ∧
      Module.finrank k (Z1 ⧸ LinearMap.range δ) - Module.finrank k (LinearMap.ker δ) =
        (4 + 1) * cfg.localDegree := by
  have : Module.Finite k Z1 := Module.Finite.equiv e.symm
  have hZ1 : Module.finrank k Z1 = 11 + 5 * cfg.localDegree := by
    rw [e.finrank_eq, Module.finrank_prod, finrank_fin_pi, finrank_gsp4LieSubmodule,
      hodgeFil0Sp4_eq_borelSp4_of_regular k hw, finrank_gsp4_quot_borelSp4]
    ring
  have hrn := LinearMap.finrank_range_add_finrank_ker δ
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range δ)
  rw [finrank_gsp4LieSubmodule] at hrn
  exact ⟨hZ1, by omega, by omega, by omega⟩
/-- Concrete Lie adjoint endomorphism $\mathrm{ad}(A)(X) = A X - X A$ on $\mathfrak{sp}_4(k)$. -/
def sp4AdjointLinearMap (k : Type*) [Field k] (A : sp4LieSubmodule k) :
    sp4LieSubmodule k →ₗ[k] sp4LieSubmodule k where
  toFun X := ⟨A.1 * X.1 - X.1 * A.1, lieBracket_mem_sp4_of_mem_sp4 A.2 X.2⟩
  map_add' _ _ := Subtype.ext (by
    simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]
    abel)
  map_smul' _ _ := Subtype.ext (by
    simp only [Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply])
/-- Concrete framed local coboundary map $X \mapsto (\mathrm{ad}(A)(X), 0)$ for
$\mathfrak{sp}_4(k)$. -/
def sp4FramedCoboundary (k : Type*) [Field k] (cfg : Gsp4LocalConfig) (A : sp4LieSubmodule k) :
    sp4LieSubmodule k →ₗ[k] sp4LieSubmodule k × (Fin cfg.localDegree →
        ((sp4LieSubmodule k) ⧸ (hodgeFil0Sp4 k cfg.hodge).comap (sp4LieSubmodule k).subtype)) :=
  LinearMap.inl k (sp4LieSubmodule k) _ ∘ₗ sp4AdjointLinearMap k A
/-- Concrete Lie adjoint map $\mathrm{ad}(A)(X) = A X - X A$ on $\mathfrak{gsp}_4(k)$. -/
def gsp4AdjointLinearMap (k : Type*) [Field k] (A : sp4LieSubmodule k) :
    gsp4LieSubmodule k →ₗ[k] gsp4LieSubmodule k where
  toFun X := ⟨A.1 * X.1 - X.1 * A.1,
    lieBracket_mem_gsp4_of_mem_gsp4 (sp4LieSubmodule_le_gsp4 k A.2) X.2⟩
  map_add' _ _ := Subtype.ext (by
    simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]
    abel)
  map_smul' _ _ := Subtype.ext (by
    simp only [Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply])
/-- Evaluation of `gsp4AdjointLinearMap`. -/
@[scoped simp] theorem gsp4AdjointLinearMap_coe {k : Type*} [Field k]
    (A : sp4LieSubmodule k) (X : gsp4LieSubmodule k) :
    (gsp4AdjointLinearMap k A X).1 = A.1 * X.1 - X.1 * A.1 := rfl
/-- Concrete framed local coboundary map $X \mapsto (\mathrm{ad}(A)(X), 0)$ for
$\mathfrak{gsp}_4(k)$ modulo $\mathrm{Fil}^0_w(\mathfrak{sp}_4(k))$. -/
def gsp4FramedCoboundary (k : Type*) [Field k] (cfg : Gsp4LocalConfig) (A : sp4LieSubmodule k) :
    gsp4LieSubmodule k →ₗ[k] gsp4LieSubmodule k × (Fin cfg.localDegree → ((gsp4LieSubmodule k) ⧸
          (hodgeFil0Sp4 k cfg.hodge).comap (gsp4LieSubmodule k).subtype)) :=
  LinearMap.inl k (gsp4LieSubmodule k) _ ∘ₗ gsp4AdjointLinearMap k A
/-! ### 8. Closed ground realizations over $\mathbb{Q}$ and sharpness counterexamples -/
/-- Canonical regular Siegel modular Hodge–Tate weight grading $(3, 2, 1, 0)$. -/
def siegelRegularGrading : Gsp4HodgeGrading := ⟨3, 2, 1, 0⟩
/-- Higher regular Siegel modular Hodge–Tate weight grading $(5, 3, 1, -1)$. -/
def higherSiegelGrading : Gsp4HodgeGrading := ⟨5, 3, 1, -1⟩
/-- Irregular abelian-surface Hodge–Tate weight grading $(1, 1, 0, 0)$ (Siegel limit). -/
def abelianSurfaceGrading : Gsp4HodgeGrading := ⟨1, 1, 0, 0⟩
/-- Irregular Klingen-limit Hodge–Tate weight grading $(2, 1, 1, 0)$. -/
def klingenIrregularGrading : Gsp4HodgeGrading := ⟨2, 1, 1, 0⟩
/-- Ground regularity witness for the canonical Siegel grading $(3, 2, 1, 0)$. -/
theorem isRegularSymplecticHodge_siegelRegular :
    IsRegularSymplecticHodge siegelRegularGrading := by
  unfold IsRegularSymplecticHodge siegelRegularGrading
  decide
/-- Ground regularity and similitude weights for $(3, 2, 1, 0)$ and $(5, 3, 1, -1)$. -/
theorem regular_siegel_gradings_props : IsRegularSymplecticHodge higherSiegelGrading ∧
      hodgeSimilitudeWeight siegelRegularGrading = 3 ∧
      hodgeSimilitudeWeight higherSiegelGrading = 4 := by
  refine ⟨?_, rfl, rfl⟩
  unfold IsRegularSymplecticHodge higherSiegelGrading
  decide
/-- Closed field-projection and non-regularity verification on ground Hodge gradings. -/
theorem hodge_grading_fields_eval : (siegelRegularGrading.w0 = 3 ∧ siegelRegularGrading.w1 = 2 ∧
      siegelRegularGrading.w2 = 1 ∧ siegelRegularGrading.w3 = 0) ∧
    (IsSymplecticSelfDualHodge abelianSurfaceGrading ∧
      ¬ IsRegularSymplecticHodge abelianSurfaceGrading ∧
      ¬ IsRegularSymplecticHodge klingenIrregularGrading) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, ?_, ?_⟩⟩
  · unfold IsRegularSymplecticHodge abelianSurfaceGrading
    decide
  · unfold IsRegularSymplecticHodge klingenIrregularGrading
    decide
/-- Local configuration at $d_v = 1$ ($\mathbb{Q}_p$) with regular Siegel weight $(3, 2, 1, 0)$. -/
def rationalSiegelConfig : Gsp4LocalConfig := ⟨1, siegelRegularGrading⟩
/-- Local configuration at $d_v = 2$ with regular Siegel weight $(3, 2, 1, 0)$. -/
def quadraticSiegelConfig : Gsp4LocalConfig := ⟨2, siegelRegularGrading⟩
/-- Local configuration at $d_v = 3$ with regular higher Siegel weight $(5, 3, 1, -1)$. -/
def cubicHigherSiegelConfig : Gsp4LocalConfig := ⟨3, higherSiegelGrading⟩
/-- Local configuration at $d_v = 1$ with irregular abelian-surface weight $(1, 1, 0, 0)$. -/
def abelianSurfaceConfig : Gsp4LocalConfig := ⟨1, abelianSurfaceGrading⟩
/-- Closed field verification for the four ground `Gsp4LocalConfig` configurations. -/
theorem local_configs_fields_eval :
    rationalSiegelConfig.localDegree = 1 ∧ quadraticSiegelConfig.localDegree = 2 ∧
      cubicHigherSiegelConfig.localDegree = 3 ∧
      abelianSurfaceConfig.hodge = abelianSurfaceGrading := ⟨rfl, rfl, rfl, rfl⟩
/-- Explicit regular semisimple diagonal matrix $\mathrm{diag}(2, 1, -1, -2) \in
\mathfrak{t}_{\mathfrak{sp}_4}(\mathbb{Q})$. -/
def regularTorusMatrixRat : Matrix (Fin 4) (Fin 4) ℚ :=
  gsp4ParamMatrix ℚ 2 1 0 0 0 0 0 0 0 0 0
/-- Explicit strictly upper-triangular unipotent matrix in
$\mathfrak{u}_{\mathfrak{sp}_4}(\mathbb{Q})$. -/
def borelUnipotentMatrixRat : Matrix (Fin 4) (Fin 4) ℚ :=
  gsp4ParamMatrix ℚ 0 0 0 1 2 3 4 0 0 0 0
/-- Explicit strictly lower-triangular Borel tangent representative in
$\mathfrak{sp}_4(\mathbb{Q}) \setminus \mathfrak{b}_{\mathfrak{sp}_4}(\mathbb{Q})$. -/
def lowerTangentMatrixRat : Matrix (Fin 4) (Fin 4) ℚ :=
  gsp4ParamMatrix ℚ 0 0 0 0 0 0 0 1 0 0 2
/-- Explicit upper-triangular similitude matrix $\mathrm{diag}(3, 2, 1, 0) \in
\mathfrak{b}_{\mathfrak{gsp}_4}(\mathbb{Q}) \setminus \mathfrak{sp}_4(\mathbb{Q})$. -/
def strictSimilitudeMatrixRat : Matrix (Fin 4) (Fin 4) ℚ :=
  gsp4ParamMatrix ℚ 3 2 3 0 0 0 0 0 0 0 0
/-- Ground membership and separation properties of the four explicit $\mathbb{Q}$-matrices. -/
theorem ground_matrices_membership_rat : regularTorusMatrixRat ∈ torusSp4Submodule ℚ ∧
      borelUnipotentMatrixRat ∈ unipotentSp4Submodule ℚ ∧
      (lowerTangentMatrixRat ∈ sp4LieSubmodule ℚ ∧ lowerTangentMatrixRat ∉ borelSp4Submodule ℚ) ∧
      (strictSimilitudeMatrixRat ∈ borelGsp4Submodule ℚ ∧
        strictSimilitudeMatrixRat ∉ sp4LieSubmodule ℚ) := by
  refine ⟨⟨gsp4ParamMatrix_zero_mem_sp4 ℚ 2 1 0 0 0 0 0 0 0 0, ?_⟩,
    ⟨gsp4ParamMatrix_zero_mem_sp4 ℚ 0 0 1 2 3 4 0 0 0 0, ?_⟩,
    ⟨gsp4ParamMatrix_zero_mem_sp4 ℚ 0 0 0 0 0 0 1 0 0 2, fun hb => ?_⟩,
    ⟨⟨gsp4ParamMatrix_mem_gsp4 ℚ 3 2 3 0 0 0 0 0 0 0 0, ?_⟩, fun hsp => ?_⟩⟩
  · change ∀ i j : Fin 4, i ≠ j → _ = 0
    simp [Fin.forall_fin_succ, regularTorusMatrixRat, gsp4ParamMatrix]
  · change ∀ i j : Fin 4, j ≤ i → _ = 0
    simp [Fin.forall_fin_succ, borelUnipotentMatrixRat, gsp4ParamMatrix]
  · have h10 := hb.2 1 0 (by decide)
    norm_num [lowerTangentMatrixRat, gsp4ParamMatrix] at h10
  · change ∀ i j : Fin 4, j < i → _ = 0
    simp [Fin.forall_fin_succ, strictSimilitudeMatrixRat, gsp4ParamMatrix]
  · have htr := trace_eq_zero_of_mem_sp4 hsp
    rw [Matrix.trace, Fin.sum_univ_four] at htr
    norm_num [strictSimilitudeMatrixRat, gsp4ParamMatrix] at htr
/-- Ground membership witness for `entryZeroSubmodule` on `regularTorusMatrixRat`. -/
theorem regularTorus_mem_entryZeroSubmodule :
    regularTorusMatrixRat ∈ entryZeroSubmodule ℚ (fun i j => i ≠ j) :=
  ground_matrices_membership_rat.1.2
/-- The centralizer $\ker(\mathrm{ad}(\mathrm{diag}(2, 1, -1, -2)))$ in
$\mathfrak{sp}_4(\mathbb{Q})$ is $\mathfrak{t}_{\mathfrak{sp}_4}(\mathbb{Q})$. -/
theorem ker_sp4Adjoint_regularTorus_eq_torus : LinearMap.ker
      (sp4AdjointLinearMap ℚ ⟨regularTorusMatrixRat, ground_matrices_membership_rat.1.1⟩) =
        (torusSp4Submodule ℚ).comap (sp4LieSubmodule ℚ).subtype := by
  ext X
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
  have hXeq := (param_eq_sp4 X.2).symm
  refine ⟨fun hker => ⟨X.2, ?_⟩, fun htor => ?_⟩
  · have hmat : regularTorusMatrixRat * X.1 - X.1 * regularTorusMatrixRat = 0 :=
      congrArg Subtype.val hker
    rw [hXeq] at hmat ⊢
    have e01 := congrFun (congrFun hmat 0) 1
    have e02 := congrFun (congrFun hmat 0) 2
    have e03 := congrFun (congrFun hmat 0) 3
    have e12 := congrFun (congrFun hmat 1) 2
    have e10 := congrFun (congrFun hmat 1) 0
    have e20 := congrFun (congrFun hmat 2) 0
    have e21 := congrFun (congrFun hmat 2) 1
    have e30 := congrFun (congrFun hmat 3) 0
    simp [regularTorusMatrixRat, gsp4ParamMatrix] at e01 e02 e03 e12 e10 e20 e21 e30
    rw [show X.1 0 1 = 0 by linarith, show X.1 0 2 = 0 by linarith,
      show X.1 0 3 = 0 by linarith, show X.1 1 2 = 0 by linarith,
      show X.1 1 0 = 0 by linarith, show X.1 2 0 = 0 by linarith,
      show X.1 2 1 = 0 by linarith, show X.1 3 0 = 0 by linarith]
    change ∀ i j : Fin 4, i ≠ j → _ = 0
    simp [Fin.forall_fin_succ, gsp4ParamMatrix]
  · apply Subtype.ext
    change regularTorusMatrixRat * X.1 - X.1 * regularTorusMatrixRat = 0
    rw [htor.2 0 1 (by decide), htor.2 0 2 (by decide), htor.2 0 3 (by decide),
      htor.2 1 2 (by decide), htor.2 1 0 (by decide), htor.2 2 0 (by decide),
      htor.2 2 1 (by decide), htor.2 3 0 (by decide)] at hXeq
    rw [hXeq, ← Matrix.ext_iff]
    simp [regularTorusMatrixRat, gsp4ParamMatrix, Fin.forall_fin_succ]
    ring
/-- Closed ground realization of the local Selmer tangent dimensions $(6, 10, 14)$ over
$\mathbb{Q}$ at $d_v = 1, 2, 3$ with Cartan centralizer $h^0 = 2$ (Selmer excesses $4, 8, 12$). -/
theorem ground_localSp4_selmer_dims_rat :
    let A : sp4LieSubmodule ℚ := ⟨regularTorusMatrixRat, ground_matrices_membership_rat.1.1⟩
    let δ1 := sp4FramedCoboundary ℚ rationalSiegelConfig A
    let δ2 := sp4FramedCoboundary ℚ quadraticSiegelConfig A
    let δ3 := sp4FramedCoboundary ℚ cubicHigherSiegelConfig A
    Module.finrank ℚ (LinearMap.ker δ1) = 2 ∧
      Module.finrank ℚ (_ ⧸ LinearMap.range δ1) = 6 ∧
      Module.finrank ℚ (_ ⧸ LinearMap.range δ2) = 10 ∧
      Module.finrank ℚ (_ ⧸ LinearMap.range δ3) = 14 := by
  intro A δ1 δ2 δ3
  have hker_dim : ∀ cfg : Gsp4LocalConfig,
      Module.finrank ℚ (LinearMap.ker (sp4FramedCoboundary ℚ cfg A)) = 2 := fun cfg => by
    have hker_eq : LinearMap.ker (sp4FramedCoboundary ℚ cfg A) =
        LinearMap.ker (sp4AdjointLinearMap ℚ A) := by
      ext X
      simp [sp4FramedCoboundary]
    rw [hker_eq, ker_sp4Adjoint_regularTorus_eq_torus,
      finrank_comap_sp4 ℚ (torusSp4Submodule ℚ) (fun _ h => h.1), finrank_torusSp4Submodule]
  obtain ⟨_, hle1, _, hex1⟩ := localSp4_selmer_excess_regular ℚ rationalSiegelConfig
    isRegularSymplecticHodge_siegelRegular δ1 (LinearEquiv.refl ℚ _)
  obtain ⟨_, hle2, _, hex2⟩ := localSp4_selmer_excess_regular ℚ quadraticSiegelConfig
    isRegularSymplecticHodge_siegelRegular δ2 (LinearEquiv.refl ℚ _)
  obtain ⟨_, hle3, _, hex3⟩ := localSp4_selmer_excess_regular ℚ cubicHigherSiegelConfig
    regular_siegel_gradings_props.1 δ3 (LinearEquiv.refl ℚ _)
  have hk1 := hker_dim rationalSiegelConfig
  rw [hk1] at hle1 hex1
  rw [hker_dim quadraticSiegelConfig] at hle2 hex2
  rw [hker_dim cubicHigherSiegelConfig] at hle3 hex3
  change _ - 2 = 4 at hex1
  change _ - 2 = 8 at hex2
  change _ - 2 = 12 at hex3
  exact ⟨hk1, by omega, by omega, by omega⟩
/-- Closed ground realization of the $\mathfrak{gsp}_4$ unfixed-multiplier tangent-excess law $5,
10, 15$ over $\mathbb{Q}$ at $d_v = 1, 2, 3$. -/
theorem ground_localGsp4_unfixed_excess_rat :
    let A : sp4LieSubmodule ℚ := ⟨regularTorusMatrixRat, ground_matrices_membership_rat.1.1⟩
    let δg1 := gsp4FramedCoboundary ℚ rationalSiegelConfig A
    let δg2 := gsp4FramedCoboundary ℚ quadraticSiegelConfig A
    let δg3 := gsp4FramedCoboundary ℚ cubicHigherSiegelConfig A
    Module.finrank ℚ (_ ⧸ LinearMap.range δg1) - Module.finrank ℚ (LinearMap.ker δg1) = 5 ∧
      Module.finrank ℚ (_ ⧸ LinearMap.range δg2) - Module.finrank ℚ (LinearMap.ker δg2) = 10 ∧
      Module.finrank ℚ (_ ⧸ LinearMap.range δg3) - Module.finrank ℚ (LinearMap.ker δg3) = 15 := by
  intro A δg1 δg2 δg3
  obtain ⟨_, _, hex1, _⟩ := localGsp4_unfixed_excess_regular ℚ rationalSiegelConfig
    isRegularSymplecticHodge_siegelRegular δg1 (LinearEquiv.refl ℚ _)
  obtain ⟨_, _, hex2, _⟩ := localGsp4_unfixed_excess_regular ℚ quadraticSiegelConfig
    isRegularSymplecticHodge_siegelRegular δg2 (LinearEquiv.refl ℚ _)
  obtain ⟨_, _, hex3, _⟩ := localGsp4_unfixed_excess_regular ℚ cubicHigherSiegelConfig
    regular_siegel_gradings_props.1 δg3 (LinearEquiv.refl ℚ _)
  exact ⟨hex1, hex2, hex3⟩
private theorem parabolic_degen (P : Submodule ℚ (Matrix (Fin 4) (Fin 4) ℚ))
    (hle : borelSp4Submodule ℚ ≤ P) (hP : P ≤ sp4LieSubmodule ℚ) (hdim : Module.finrank ℚ P = 7) :
    borelSp4Submodule ℚ < P ∧
      Module.finrank ℚ ((sp4LieSubmodule ℚ) ⧸ P.comap (sp4LieSubmodule ℚ).subtype) = 3 := by
  refine ⟨lt_of_le_of_ne hle fun hEq => ?_, ?_⟩
  · have h := congrArg (fun S : Submodule ℚ (Matrix (Fin 4) (Fin 4) ℚ) => Module.finrank ℚ S) hEq
    rw [finrank_borelSp4Submodule, hdim] at h
    omega
  · have hadd := Submodule.finrank_quotient_add_finrank (P.comap (sp4LieSubmodule ℚ).subtype)
    rw [finrank_comap_sp4 ℚ P hP, hdim, finrank_sp4LieSubmodule] at hadd
    omega
/-- Sharpness Counterexample (i-a) — Siegel / Abelian Surface Irregular Weight Degeneration: at
$(1, 1, 0, 0)$, $\mathrm{Fil}^0_w(\mathfrak{sp}_4(\mathbb{Q})) =
\mathfrak{p}_{\mathrm{Siegel}}(\mathfrak{sp}_4(\mathbb{Q}))$ of dimension $7 > 6$, dropping the
tangent quotient from $4$ to $3 \ne 4$ and `abelianSurfaceConfig` Selmer excess to $3$. -/
theorem irregular_siegel_weight_degeneration :
    hodgeFil0Sp4 ℚ abelianSurfaceGrading = siegelParabolicSp4 ℚ ∧
      borelSp4Submodule ℚ < hodgeFil0Sp4 ℚ abelianSurfaceGrading ∧ Module.finrank ℚ
        ((sp4LieSubmodule ℚ) ⧸
          (hodgeFil0Sp4 ℚ abelianSurfaceGrading).comap (sp4LieSubmodule ℚ).subtype) = 3 ∧
      (let A : sp4LieSubmodule ℚ := ⟨regularTorusMatrixRat, ground_matrices_membership_rat.1.1⟩
       let δ := sp4FramedCoboundary ℚ abelianSurfaceConfig A
       Module.finrank ℚ (_ ⧸ LinearMap.range δ) - Module.finrank ℚ (LinearMap.ker δ) = 3 ∧
         (3 : ℕ) ≠ 4) := by
  have heq : hodgeFil0Sp4 ℚ abelianSurfaceGrading = siegelParabolicSp4 ℚ := by
    ext X
    change (X ∈ sp4LieSubmodule ℚ ∧ ∀ i j : Fin 4, X i j ≠ 0 →
          hodgeWeightAt abelianSurfaceGrading j ≤ hodgeWeightAt abelianSurfaceGrading i) ↔
      (X ∈ sp4LieSubmodule ℚ ∧ ∀ i j : Fin 4, 2 ≤ i.val ∧ j.val < 2 → X i j = 0)
    simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true, hodgeWeightAt,
      abelianSurfaceGrading]
    norm_num
  obtain ⟨hlt, hq⟩ := parabolic_degen (siegelParabolicSp4 ℚ)
    (fun _ hX => ⟨hX.1, fun i j ⟨hi, hj⟩ => hX.2 i j (Fin.lt_def.mpr (lt_of_lt_of_le hj hi))⟩)
    (fun _ h => h.1) (finrank_siegelParabolicSp4 ℚ)
  rw [← heq] at hlt hq
  refine ⟨heq, hlt, hq, ?_⟩
  dsimp only
  let δ := sp4FramedCoboundary ℚ abelianSurfaceConfig
    ⟨regularTorusMatrixRat, ground_matrices_membership_rat.1.1⟩
  obtain ⟨_, _, hex⟩ := localSp4_selmer_excess_general ℚ abelianSurfaceConfig δ
    (LinearEquiv.refl ℚ _)
  change _ = 1 * (Module.finrank ℚ (sp4LieSubmodule ℚ) -
    Module.finrank ℚ (hodgeFil0Sp4 ℚ abelianSurfaceGrading)) at hex
  rw [heq, finrank_sp4LieSubmodule, finrank_siegelParabolicSp4] at hex
  exact ⟨by omega, by decide⟩
/-- Sharpness Counterexample (i-b) — Klingen Irregular Weight Degeneration: at $(2, 1, 1, 0)$,
$\mathrm{Fil}^0_w(\mathfrak{sp}_4(\mathbb{Q})) =
\mathfrak{p}_{\mathrm{Klingen}}(\mathfrak{sp}_4(\mathbb{Q}))$ of dimension $7 > 6$, dropping the
tangent quotient strictly from $4$ to $10 - 7 = 3 \ne 4$. -/
theorem irregular_klingen_weight_degeneration :
    hodgeFil0Sp4 ℚ klingenIrregularGrading = klingenParabolicSp4 ℚ ∧
      borelSp4Submodule ℚ < hodgeFil0Sp4 ℚ klingenIrregularGrading ∧ Module.finrank ℚ
        ((sp4LieSubmodule ℚ) ⧸
          (hodgeFil0Sp4 ℚ klingenIrregularGrading).comap (sp4LieSubmodule ℚ).subtype) = 3 ∧
      (3 : ℕ) ≠ 4 := by
  have heq : hodgeFil0Sp4 ℚ klingenIrregularGrading = klingenParabolicSp4 ℚ := by
    ext X
    change (X ∈ sp4LieSubmodule ℚ ∧ ∀ i j : Fin 4, X i j ≠ 0 →
          hodgeWeightAt klingenIrregularGrading j ≤ hodgeWeightAt klingenIrregularGrading i) ↔
      (X ∈ sp4LieSubmodule ℚ ∧
        ∀ i j : Fin 4, (0 < i.val ∧ j = 0) ∨ (i = 3 ∧ j.val < 3) → X i j = 0)
    simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true, hodgeWeightAt,
      klingenIrregularGrading]
    norm_num
  obtain ⟨hlt, hq⟩ := parabolic_degen (klingenParabolicSp4 ℚ)
    (fun _ hX => ⟨hX.1, fun i j h => h.elim (fun ⟨hi, hj⟩ => hj ▸ hX.2 i 0 hi)
      (fun ⟨hi, hj⟩ => hi ▸ hX.2 3 j hj)⟩)
    (fun _ h => h.1) (finrank_klingenParabolicSp4 ℚ)
  rw [← heq] at hlt hq
  exact ⟨heq, hlt, hq, by decide⟩
/-- Sharpness Counterexample (ii) — Unpolarized $\mathfrak{gl}_4 /
\mathfrak{b}_{\mathfrak{gl}_4}$ Failure: $\dim_{\mathbb{Q}} \mathfrak{gl}_4(\mathbb{Q}) -
\dim_{\mathbb{Q}} \mathfrak{b}_{\mathfrak{gl}_4}(\mathbb{Q}) = 16 - 10 = 6 \ne 4$. -/
theorem unpolarized_gl4_quot_borel_obstruction :
    Module.finrank ℚ (borelGl4Submodule ℚ) ≤ Module.finrank ℚ (Matrix (Fin 4) (Fin 4) ℚ) ∧
      Module.finrank ℚ (Matrix (Fin 4) (Fin 4) ℚ) - Module.finrank ℚ (borelGl4Submodule ℚ) = 6 ∧
      Module.finrank ℚ (Matrix (Fin 4) (Fin 4) ℚ ⧸ borelGl4Submodule ℚ) = 6 ∧
      Module.finrank ℚ (Matrix (Fin 4) (Fin 4) ℚ ⧸ borelGl4Submodule ℚ) ≠ Module.finrank ℚ
          ((sp4LieSubmodule ℚ) ⧸ (borelSp4Submodule ℚ).comap (sp4LieSubmodule ℚ).subtype) := by
  have hgl4 : Module.finrank ℚ (Matrix (Fin 4) (Fin 4) ℚ) = 16 := by
    rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin]
  have hadd := Submodule.finrank_quotient_add_finrank (borelGl4Submodule ℚ)
  rw [hgl4, finrank_borelGl4Submodule] at hadd ⊢
  rw [finrank_sp4_quot_borelSp4]
  omega
/-- Explicit upper-triangular matrix $\mathrm{diag}(2, 1, 1, 1) \in
\mathfrak{b}_{\mathfrak{gl}_4}(\mathbb{Q})$ violating symplectic self-duality. -/
def nonSymplecticUpperDiagRat : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of ![![2, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
/-- Sharpness Counterexample (iii) — Non-Symplectic Upper-Triangular Obstruction:
$\mathrm{diag}(2, 1, 1, 1) \in \mathfrak{b}_{\mathfrak{gl}_4}(\mathbb{Q})$ violates
$X^{\mathsf{T}} J_4 + J_4 X = \mu J_4$ for every $\mu \in \mathbb{Q}$. -/
theorem nonSymplectic_upper_diag_obstruction : nonSymplecticUpperDiagRat ∈ borelGl4Submodule ℚ ∧
      (∀ μ : ℚ, (nonSymplecticUpperDiagRat)ᵀ * antiDiagJ4 ℚ +
          antiDiagJ4 ℚ * nonSymplecticUpperDiagRat ≠ μ • antiDiagJ4 ℚ) ∧
      nonSymplecticUpperDiagRat ∉ gsp4LieSubmodule ℚ := by
  have hmem : nonSymplecticUpperDiagRat ∈ borelGl4Submodule ℚ := by
    change ∀ i j : Fin 4, j < i → _ = 0
    simp [Fin.forall_fin_succ, nonSymplecticUpperDiagRat]
  have hno : ∀ μ : ℚ, (nonSymplecticUpperDiagRat)ᵀ * antiDiagJ4 ℚ +
        antiDiagJ4 ℚ * nonSymplecticUpperDiagRat ≠ μ • antiDiagJ4 ℚ := by
    intro μ hμ
    obtain ⟨⟨hd0, hd1⟩, _⟩ := gsp4_eqs hμ
    norm_num [nonSymplecticUpperDiagRat] at hd0 hd1
    linarith
  exact ⟨hmem, hno, fun ⟨μ, hμ⟩ => hno μ hμ⟩

end NumberTheory.GaloisDeformation.BorelQuotientGsp4
