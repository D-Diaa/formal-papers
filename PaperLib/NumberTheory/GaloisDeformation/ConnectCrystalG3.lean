module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Potential Diagonalizability of Ordinary and Fontaine–Laffaille $\mathrm{GL}_3$ Representations

Algebraic, filtered $\varphi$-module, and deformation-path foundations for potential
diagonalizability of three-dimensional ordinary and Fontaine–Laffaille representations:
1. Borel subgroup $B_3(R)$, unipotent radical $U_3(R)$, Heisenberg commutator, and Levi quotient.
2. Regular cocharacter contraction `borelContract` and formal power-series lifts (`LeviLiftPath`).
3. Regular Hodge–Tate weights $\lambda_1 > \lambda_2 > \lambda_3$, flag dimension $\binom{3}{2}=3$,
   framed crystalline dimension $9 + 3 [K : \mathbb{Q}_\ell]$, and `FilteredPhiModule`.
4. Tame and wild inertia annihilation over $\mathbb{Z}/\ell\mathbb{Z}$, ordinary Borel
   representations (`BorelRep3`), $\mathbb{A}^1$-connectivity (`SameCrystalComp`), and `PotDiagRep`.
5. Obstructions: repeated weights $\lambda_1 = \lambda_2$, $\ell = 3$ and boundary $\ell - 1$,
   non-abelian $U_3$ versus abelian $U_2$, and ramified Steinberg monodromy $N \neq 0$.

## References
* T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor, *Publ. Math. IHÉS* 119 (2014), 1–169.
* D. Geraghty, *Math. Ann.* 373 (2019), 1341–1427, Sections 3–4.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.ConnectCrystalG3

/-! ### 1. Borel subgroup $B_3(R)$, unipotent radical $U_3(R)$, and Heisenberg calculus -/

section BorelAndUnipotent

variable {R : Type*} [CommRing R]

private theorem vec3_0 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private theorem vec3_1 {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private theorem vec3_2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

private theorem mat3_eq_iff {α : Type*} (A B : Matrix (Fin 3) (Fin 3) α) :
    A = B ↔
      A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2 ∧
      A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧ A 1 2 = B 1 2 ∧
      A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2 := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  ext ⟨i, hi⟩ ⟨j, hj⟩
  match i, j with
  | 0, 0 => exact h00
  | 0, 1 => exact h01
  | 0, 2 => exact h02
  | 1, 0 => exact h10
  | 1, 1 => exact h11
  | 1, 2 => exact h12
  | 2, 0 => exact h20
  | 2, 1 => exact h21
  | 2, 2 => exact h22
  | _ + 3, _ => exact absurd hi (by omega)
  | _, _ + 3 => exact absurd hj (by omega)

/-- Upper-triangular $3 \times 3$ matrix predicate defining the Borel subalgebra of $M_3(R)$. -/
def IsBorelMat (M : Matrix (Fin 3) (Fin 3) R) : Prop :=
  ∀ i j : Fin 3, j < i → M i j = 0

/-- Upper-triangular unipotent $3 \times 3$ matrix predicate with unit diagonal entries. -/
def IsUnipMat (M : Matrix (Fin 3) (Fin 3) R) : Prop :=
  IsBorelMat M ∧ ∀ i : Fin 3, M i i = 1

/-- Strictly upper-triangular $3 \times 3$ matrix predicate for the nilradical $\mathfrak{u}_3$. -/
def IsStrictUpper (N : Matrix (Fin 3) (Fin 3) R) : Prop :=
  ∀ i j : Fin 3, j ≤ i → N i j = 0

private theorem isBorelMat_iff_subdiag (M : Matrix (Fin 3) (Fin 3) R) :
    IsBorelMat M ↔ M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 := by
  refine ⟨fun h ↦ ⟨h 1 0 (by decide), h 2 0 (by decide), h 2 1 (by decide)⟩, ?_⟩
  rintro ⟨h10, h20, h21⟩ ⟨i, hi⟩ ⟨j, _⟩ hij
  change j < i at hij
  match i, j with
  | 1, 0 => exact h10
  | 2, 0 => exact h20
  | 2, 1 => exact h21
  | 0, _ | 1, _ + 1 | 2, _ + 2 => exact absurd hij (by omega)
  | _ + 3, _ => exact absurd hi (by omega)

/-- The $3 \times 3$ identity matrix is upper-triangular. -/
theorem isBorelMat_one : IsBorelMat (1 : Matrix (Fin 3) (Fin 3) R) :=
  (isBorelMat_iff_subdiag 1).mpr ⟨rfl, rfl, rfl⟩

/-- Diagonal $3 \times 3$ matrices are upper-triangular. -/
theorem isBorelMat_diagonal (d : Fin 3 → R) : IsBorelMat (Matrix.diagonal d) :=
  fun _ _ hij ↦ Matrix.diagonal_apply_ne d (ne_of_gt hij)

/-- Upper-triangular $3 \times 3$ matrices are closed under multiplication. -/
theorem isBorelMat_mul {A B : Matrix (Fin 3) (Fin 3) R}
    (hA : IsBorelMat A) (hB : IsBorelMat B) : IsBorelMat (A * B) := by
  rw [isBorelMat_iff_subdiag] at hA hB ⊢
  rcases hA with ⟨a10, a20, a21⟩
  rcases hB with ⟨b10, b20, b21⟩
  simp [Matrix.mul_apply, Fin.sum_univ_three, a10, a20, a21, b10, b20, b21]

/-- Diagonal entries of a product of upper-triangular $3 \times 3$ matrices multiply pointwise. -/
theorem borel_mul_diag {A B : Matrix (Fin 3) (Fin 3) R}
    (hA : IsBorelMat A) (hB : IsBorelMat B) (i : Fin 3) :
    (A * B) i i = A i i * B i i := by
  rcases (isBorelMat_iff_subdiag A).mp hA with ⟨a10, a20, a21⟩
  rcases (isBorelMat_iff_subdiag B).mp hB with ⟨b10, b20, b21⟩
  fin_cases i
  · simp [Matrix.mul_apply, Fin.sum_univ_three, b10, b20]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, a10, b21]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, a20, a21]

/-- Powers of an upper-triangular matrix remain upper-triangular with power diagonal. -/
theorem isBorelMat_pow_and_diag {A : Matrix (Fin 3) (Fin 3) R} (hA : IsBorelMat A) (n : ℕ) :
    IsBorelMat (A ^ n) ∧ ∀ i : Fin 3, (A ^ n) i i = A i i ^ n := by
  induction n with
  | zero =>
    refine ⟨?_, fun i ↦ by simp⟩
    simpa using isBorelMat_one (R := R)
  | succ k ih =>
    rw [pow_succ]
    exact ⟨isBorelMat_mul ih.1 hA, fun i ↦ by rw [borel_mul_diag ih.1 hA i, ih.2 i, pow_succ]⟩

/-- The determinant of an upper-triangular $3 \times 3$ matrix is the product of its diagonal. -/
theorem det_eq_prod_diag_of_borel {A : Matrix (Fin 3) (Fin 3) R} (hA : IsBorelMat A) :
    A.det = A 0 0 * A 1 1 * A 2 2 := by
  rcases (isBorelMat_iff_subdiag A).mp hA with ⟨a10, a20, a21⟩
  rw [Matrix.det_fin_three]
  simp [a10, a20, a21]

/-- Any right inverse of an upper-triangular $3 \times 3$ matrix is itself upper-triangular. -/
theorem isBorelMat_of_mul_eq_one {A B : Matrix (Fin 3) (Fin 3) R}
    (hA : IsBorelMat A) (hAB : A * B = 1) : IsBorelMat B := by
  have hdetA : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  rw [det_eq_prod_diag_of_borel hA] at hdetA
  rw [isBorelMat_iff_subdiag] at hA ⊢
  rcases hA with ⟨a10, a20, a21⟩
  have cancel (x u v : R) (huv : u * v = 1) (hux : u * x = 0) : x = 0 := by
    rw [← mul_one x, ← huv, show x * (u * v) = (u * x) * v by ring, hux, zero_mul]
  have r20 : (A * B) 2 0 = 0 := congrFun (congrFun hAB 2) 0
  have r21 : (A * B) 2 1 = 0 := congrFun (congrFun hAB 2) 1
  have r10 : (A * B) 1 0 = 0 := congrFun (congrFun hAB 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_three, a10, a20, a21, zero_mul, zero_add]
    at r20 r21 r10
  have hb20 := cancel (B 2 0) (A 2 2) (A 0 0 * A 1 1 * B.det) (by linear_combination hdetA) r20
  have hb21 := cancel (B 2 1) (A 2 2) (A 0 0 * A 1 1 * B.det) (by linear_combination hdetA) r21
  rw [hb20, mul_zero, add_zero] at r10
  exact ⟨cancel (B 1 0) (A 1 1) (A 0 0 * A 2 2 * B.det) (by linear_combination hdetA) r10,
    hb20, hb21⟩

/-- Strictly upper-triangular $3 \times 3$ matrices have cube equal to zero. -/
theorem strictUpper_pow_three {N : Matrix (Fin 3) (Fin 3) R} (hN : IsStrictUpper N) :
    N ^ 3 = 0 := by
  have h3 : N ^ 3 = N * N * N := by rw [pow_succ, sq]
  rw [h3, mat3_eq_iff]
  simp [Matrix.mul_apply, Fin.sum_univ_three, hN 0 0 (by decide), hN 1 0 (by decide),
    hN 1 1 (by decide), hN 2 0 (by decide), hN 2 1 (by decide), hN 2 2 (by decide)]

/-- If $U$ is unipotent upper-triangular, then $U - I_3$ is strictly upper-triangular. -/
theorem isStrictUpper_sub_one_of_unip {U : Matrix (Fin 3) (Fin 3) R} (hU : IsUnipMat U) :
    IsStrictUpper (U - 1) := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hlt | rfl
  · simp [hU.1 i j hlt, Matrix.one_apply_ne (ne_of_gt hlt)]
  · simp [hU.2 j]

/-- Three-coordinate unipotent matrix $I_3 + x_{12} E_{01} + x_{23} E_{12} + x_{13} E_{02}$. -/
def unipMat (x12 x23 x13 : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![1, x12, x13], ![0, 1, x23], ![0, 0, 1]]

/-- At zero off-diagonal coordinates, `unipMat` is the $3 \times 3$ identity matrix. -/
@[scoped simp]
theorem unipMat_zero : unipMat (0 : R) 0 0 = 1 :=
  (mat3_eq_iff _ _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every coordinate matrix `unipMat x12 x23 x13` satisfies `IsUnipMat`. -/
theorem isUnipMat_unipMat (x12 x23 x13 : R) : IsUnipMat (unipMat x12 x23 x13) := by
  refine ⟨(isBorelMat_iff_subdiag _).mpr ⟨rfl, rfl, rfl⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  match i with
  | 0 | 1 | 2 => rfl
  | _ + 3 => exact absurd hi (by omega)

/-- Non-abelian Heisenberg multiplication law on `unipMat`. -/
theorem unipMat_mul (x12 x23 x13 y12 y23 y13 : R) :
    unipMat x12 x23 x13 * unipMat y12 y23 y13 =
      unipMat (x12 + y12) (x23 + y23) (x13 + y13 + x12 * y23) := by
  rw [mat3_eq_iff]
  simp only [unipMat, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three, vec3_0, vec3_1, vec3_2]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private theorem eq_unipMat_of_isUnipMat {M : Matrix (Fin 3) (Fin 3) R} (hM : IsUnipMat M) :
    M = unipMat (M 0 1) (M 1 2) (M 0 2) := by
  rcases (isBorelMat_iff_subdiag M).mp hM.1 with ⟨h10, h20, h21⟩
  exact (mat3_eq_iff _ _).mpr ⟨hM.2 0, rfl, rfl, h10, hM.2 1, rfl, h20, h21, hM.2 2⟩

/-- Computable $\mathrm{GL}_3(R)$ unit for unipotent coordinates $(x_{12}, x_{23}, x_{13})$. -/
def unipUnit (x12 x23 x13 : R) : Matrix.GeneralLinearGroup (Fin 3) R where
  val := unipMat x12 x23 x13
  inv := unipMat (-x12) (-x23) (x12 * x23 - x13)
  val_inv := by
    rw [unipMat_mul, show x12 + -x12 = 0 by ring, show x23 + -x23 = 0 by ring,
      show x13 + (x12 * x23 - x13) + x12 * -x23 = 0 by ring, unipMat_zero]
  inv_val := by
    rw [unipMat_mul, show -x12 + x12 = 0 by ring, show -x23 + x23 = 0 by ring,
      show x12 * x23 - x13 + x13 + -x12 * x23 = 0 by ring, unipMat_zero]

private theorem unipUnit_zero : unipUnit (0 : R) 0 0 = 1 := Units.ext unipMat_zero

private theorem unipUnit_congr {a1 b1 c1 a2 b2 c2 : R}
    (h1 : a1 = a2) (h2 : b1 = b2) (h3 : c1 = c2) :
    unipUnit a1 b1 c1 = unipUnit a2 b2 c2 :=
  h1 ▸ h2 ▸ h3 ▸ rfl

/-- Group multiplication law of `unipUnit` inside $\mathrm{GL}_3(R)$. -/
theorem unipUnit_mul (x12 x23 x13 y12 y23 y13 : R) :
    unipUnit x12 x23 x13 * unipUnit y12 y23 y13 =
      unipUnit (x12 + y12) (x23 + y23) (x13 + y13 + x12 * y23) :=
  Units.ext (unipMat_mul x12 x23 x13 y12 y23 y13)

/-- Injectivity of the affine-space parametrization $R^3 \to \mathrm{GL}_3(R)$ of $U_3(R)$. -/
theorem unipUnit_injective {x12 x23 x13 y12 y23 y13 : R}
    (h : unipUnit x12 x23 x13 = unipUnit y12 y23 y13) :
    x12 = y12 ∧ x23 = y23 ∧ x13 = y13 := by
  have hm : unipMat x12 x23 x13 = unipMat y12 y23 y13 :=
    congrArg (fun g : Matrix.GeneralLinearGroup (Fin 3) R ↦ g.val) h
  exact ⟨congrFun (congrFun hm 0) 1, congrFun (congrFun hm 1) 2, congrFun (congrFun hm 0) 2⟩

end BorelAndUnipotent

/-- Upper-triangular Borel subgroup $B_3(R) \le \mathrm{GL}_3(R)$. -/
def borelSubgroup (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 3) R) where
  carrier := {g | IsBorelMat g.val}
  one_mem' := isBorelMat_one
  mul_mem' ha hb := isBorelMat_mul ha hb
  inv_mem' {g} hg := isBorelMat_of_mul_eq_one hg g.val_inv

/-- Upper-triangular unipotent radical $U_3(R) \le \mathrm{GL}_3(R)$. -/
def unipotentSubgroup (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 3) R) where
  carrier := {g | IsUnipMat g.val}
  one_mem' := ⟨isBorelMat_one, fun i ↦ Matrix.one_apply_eq i⟩
  mul_mem' {a b} ha hb :=
    ⟨isBorelMat_mul ha.1 hb.1, fun i ↦ by
      change (a.val * b.val) i i = 1
      rw [borel_mul_diag ha.1 hb.1 i, ha.2 i, hb.2 i, mul_one]⟩
  inv_mem' {g} hg := by
    have hinvB := isBorelMat_of_mul_eq_one hg.1 g.val_inv
    refine ⟨hinvB, fun i ↦ ?_⟩
    have hdiag : (g.val * g.inv) i i = 1 := by
      rw [g.val_inv]
      exact Matrix.one_apply_eq i
    rw [borel_mul_diag hg.1 hinvB i, hg.2 i, one_mul] at hdiag
    exact hdiag

section BorelRoots

variable {R : Type*} [CommRing R]

/-- Every `unipUnit x12 x23 x13` lies in `unipotentSubgroup R`. -/
theorem unipUnit_mem_unipotent (x12 x23 x13 : R) :
    unipUnit x12 x23 x13 ∈ unipotentSubgroup R :=
  isUnipMat_unipMat x12 x23 x13

/-- Inclusion of the unipotent radical $U_3(R) \le B_3(R)$. -/
theorem unipotentSubgroup_le_borel : unipotentSubgroup R ≤ borelSubgroup R :=
  fun _ hg ↦ hg.1

/-- Simple positive root unipotent subgroup element $I_3 + x E_{01} \in U_3(R)$. -/
def rootE12 (x : R) : Matrix.GeneralLinearGroup (Fin 3) R := unipUnit x 0 0

/-- Simple positive root unipotent subgroup element $I_3 + y E_{12} \in U_3(R)$. -/
def rootE23 (y : R) : Matrix.GeneralLinearGroup (Fin 3) R := unipUnit 0 y 0

/-- Highest root central unipotent subgroup element $I_3 + z E_{02} \in Z(U_3(R))$. -/
def rootE13 (z : R) : Matrix.GeneralLinearGroup (Fin 3) R := unipUnit 0 0 z

/-- Group commutator $[I_3 + x E_{01}, I_3 + y E_{12}]$ in $U_3(R)$. -/
def heisenbergComm (x y : R) : Matrix.GeneralLinearGroup (Fin 3) R :=
  rootE12 x * rootE23 y * rootE12 (-x) * rootE23 (-y)

/-- Exact Heisenberg commutator identity $[I_3 + x E_{01}, I_3 + y E_{12}] = I_3 + x y E_{02}$. -/
@[scoped simp]
theorem heisenbergComm_eq_rootE13 (x y : R) :
    heisenbergComm x y = rootE13 (x * y) := by
  simp only [heisenbergComm, rootE12, rootE23, rootE13, unipUnit_mul]
  exact unipUnit_congr (by ring) (by ring) (by ring)

/-- Root multiplication and centrality laws on `rootE12`, `rootE23`, and `rootE13`. -/
theorem heisenberg_root_laws (x y z : R) :
    rootE12 x * rootE23 y = unipUnit x y (x * y) ∧
      rootE23 y * rootE12 x = unipUnit x y 0 ∧
      unipUnit x y z * rootE13 z = rootE13 z * unipUnit x y z := by
  simp only [rootE12, rootE23, rootE13, unipUnit_mul]
  exact ⟨unipUnit_congr (by ring) (by ring) (by ring),
    unipUnit_congr (by ring) (by ring) (by ring),
    unipUnit_congr (by ring) (by ring) (by ring)⟩

/-- Diagonal torus embedding $(R^\times)^3 \to \mathrm{GL}_3(R)$ without symbolic inversion. -/
def diagUnit (d : Fin 3 → Rˣ) : Matrix.GeneralLinearGroup (Fin 3) R where
  val := Matrix.diagonal (fun i ↦ (d i).val)
  inv := Matrix.diagonal (fun i ↦ (d i).inv)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin 3) (α := R) with i
    exact (d i).val_inv
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin 3) (α := R) with i
    exact (d i).inv_val

/-- `diagUnit` sends `1` to `1`. -/
@[scoped simp]
theorem diagUnit_one : diagUnit (1 : Fin 3 → Rˣ) = 1 := Units.ext Matrix.diagonal_one

private theorem diagUnit_mul (d₁ d₂ : Fin 3 → Rˣ) :
    diagUnit (d₁ * d₂) = diagUnit d₁ * diagUnit d₂ :=
  Units.ext (Matrix.diagonal_mul_diagonal _ _).symm

/-- Every diagonal torus element belongs to `borelSubgroup R`. -/
theorem diagUnit_mem_borel (d : Fin 3 → Rˣ) : diagUnit d ∈ borelSubgroup R :=
  isBorelMat_diagonal (fun i ↦ (d i).val)

end BorelRoots

/-- Levi quotient group homomorphism $B_3(R) \to (R^\times)^3$ reading the three diagonal units. -/
def leviQuotHom (R : Type*) [CommRing R] :
    borelSubgroup R →* (Fin 3 → Rˣ) where
  toFun b i :=
    { val := b.1.val i i
      inv := b.1.inv i i
      val_inv := by
        have h := borel_mul_diag b.2 (isBorelMat_of_mul_eq_one b.2 b.1.val_inv) i
        rw [b.1.val_inv] at h
        simpa using h.symm
      inv_val := by
        have h := borel_mul_diag (isBorelMat_of_mul_eq_one b.2 b.1.val_inv) b.2 i
        rw [b.1.inv_val] at h
        simpa using h.symm }
  map_one' := funext fun i ↦ Units.ext (Matrix.one_apply_eq i)
  map_mul' a b := funext fun i ↦ Units.ext (borel_mul_diag a.2 b.2 i)

section BorelAndUnipotent

variable {R : Type*} [CommRing R]

/-- `leviQuotHom` splits via `diagUnit` on $(R^\times)^3$. -/
@[scoped simp]
theorem leviQuotHom_diagUnit (d : Fin 3 → Rˣ) :
    leviQuotHom R ⟨diagUnit d, diagUnit_mem_borel d⟩ = d :=
  funext fun i ↦ Units.ext (Matrix.diagonal_apply_eq _ i)

/-- Kernel characterization of `leviQuotHom` as `unipotentSubgroup R`. -/
theorem leviQuotHom_eq_one_iff (b : borelSubgroup R) :
    leviQuotHom R b = 1 ↔ b.1 ∈ unipotentSubgroup R := by
  change leviQuotHom R b = 1 ↔ IsUnipMat b.1.val
  exact ⟨fun h ↦ ⟨b.2, fun i ↦ congrArg Units.val (congrFun h i)⟩,
    fun hu ↦ funext fun i ↦ Units.ext (hu.2 i)⟩

/-- Every element $b \in B_3(R)$ factors as its diagonal Levi image times an element of $U_3(R)$. -/
theorem borel_eq_diagUnit_mul_unip (b : borelSubgroup R) :
    ∃ x12 x23 x13 : R,
      b.1 = diagUnit (leviQuotHom R b) * unipUnit x12 x23 x13 := by
  let d := leviQuotHom R b
  let dInv : Fin 3 → Rˣ := fun i ↦ ⟨(d i).inv, (d i).val, (d i).inv_val, (d i).val_inv⟩
  have hd_mul : d * dInv = 1 := funext fun i ↦ Units.ext (d i).val_inv
  let u : Matrix.GeneralLinearGroup (Fin 3) R := diagUnit dInv * b.1
  have hdB : IsBorelMat (diagUnit dInv).val := isBorelMat_diagonal (fun i ↦ (dInv i).val)
  have huU : IsUnipMat u.val := by
    refine ⟨isBorelMat_mul hdB b.2, fun i ↦ ?_⟩
    change ((diagUnit dInv).val * b.1.val) i i = 1
    rw [borel_mul_diag hdB b.2 i, show (diagUnit dInv).val i i = (d i).inv from
      Matrix.diagonal_apply_eq _ i]
    exact (d i).inv_val
  have hu_eq : u = unipUnit (u.val 0 1) (u.val 1 2) (u.val 0 2) :=
    Units.ext (eq_unipMat_of_isUnipMat huU)
  refine ⟨u.val 0 1, u.val 1 2, u.val 0 2, ?_⟩
  rw [← hu_eq]
  change b.1 = diagUnit d * (diagUnit dInv * b.1)
  rw [← mul_assoc, ← diagUnit_mul, hd_mul, diagUnit_one, one_mul]

end BorelAndUnipotent

/-! ### 2. Regular cocharacter contraction and formal power-series Levi lifts -/

section CocharacterAndPowerSeries

variable {R : Type*} [CommRing R]

/-- Regular dominant cocharacter $\mathrm{diag}(t^2, t, 1) \in \mathrm{GL}_3(R)$. -/
def cocharUnit (t : Rˣ) : Matrix.GeneralLinearGroup (Fin 3) R where
  val := Matrix.diagonal ![t.val ^ 2, t.val, 1]
  inv := Matrix.diagonal ![t.inv ^ 2, t.inv, 1]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin 3) (α := R) with i
    fin_cases i
    · simp [← mul_pow]
    · exact t.val_inv
    · exact mul_one 1
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin 3) (α := R) with i
    fin_cases i
    · simp [← mul_pow]
    · exact t.inv_val
    · exact mul_one 1

/-- At $t = 1$, `cocharUnit` is the identity element of $\mathrm{GL}_3(R)$. -/
@[scoped simp]
theorem cocharUnit_one : cocharUnit (1 : Rˣ) = 1 := by
  apply Units.ext
  rw [mat3_eq_iff]
  simp [cocharUnit]

/-- Polynomial extension across $s = 0$ of conjugation by $\mathrm{diag}(s^2, s, 1)$ on $B_3(R)$. -/
def borelContract (s : R) (M : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![M 0 0, s * M 0 1, s ^ 2 * M 0 2], ![0, M 1 1, s * M 1 2], ![0, 0, M 2 2]]

/-- `borelContract s M` is always upper-triangular. -/
theorem isBorelMat_borelContract (s : R) (M : Matrix (Fin 3) (Fin 3) R) :
    IsBorelMat (borelContract s M) :=
  (isBorelMat_iff_subdiag _).mpr ⟨rfl, rfl, rfl⟩

private theorem borelContract_diag (s : R) (M : Matrix (Fin 3) (Fin 3) R) :
    ∀ i : Fin 3, borelContract s M i i = M i i
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  | ⟨_ + 3, hi⟩ => absurd hi (by omega)

private theorem borelContract_one_mat (s : R) :
    borelContract s (1 : Matrix (Fin 3) (Fin 3) R) = 1 :=
  (mat3_eq_iff _ _).mpr (by simp [borelContract])

/-- At $s = 1$, `borelContract 1 M` equals `M` for every upper-triangular matrix `M`. -/
theorem borelContract_one {M : Matrix (Fin 3) (Fin 3) R} (hM : IsBorelMat M) :
    borelContract 1 M = M := by
  rcases (isBorelMat_iff_subdiag M).mp hM with ⟨h10, h20, h21⟩
  rw [mat3_eq_iff]
  simp [borelContract, h10, h20, h21]

/-- At $s = 0$, `borelContract 0 M` contracts `M` onto its diagonal Levi projection. -/
@[scoped simp]
theorem borelContract_zero (M : Matrix (Fin 3) (Fin 3) R) :
    borelContract 0 M = Matrix.diagonal (fun i ↦ M i i) := by
  rw [mat3_eq_iff]
  simp [borelContract]

/-- Multiplicativity of `borelContract s` on upper-triangular $3 \times 3$ matrices for all $s$. -/
theorem borelContract_mul {A B : Matrix (Fin 3) (Fin 3) R}
    (s : R) (hA : IsBorelMat A) (hB : IsBorelMat B) :
    borelContract s (A * B) = borelContract s A * borelContract s B := by
  rcases (isBorelMat_iff_subdiag A).mp hA with ⟨a10, a20, a21⟩
  rcases (isBorelMat_iff_subdiag B).mp hB with ⟨b10, b20, b21⟩
  rw [mat3_eq_iff]
  simp only [borelContract, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three,
    vec3_0, vec3_1, vec3_2, a10, a20, a21, b10, b20, b21]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Agreement of `borelContract t.val M` with conjugation by `cocharUnit t` on $B_3(R)$. -/
theorem borelContract_eq_cochar_conj (t : Rˣ) {M : Matrix (Fin 3) (Fin 3) R}
    (hM : IsBorelMat M) :
    borelContract t.val M = (cocharUnit t).val * M * (cocharUnit t).inv := by
  rcases (isBorelMat_iff_subdiag M).mp hM with ⟨h10, h20, h21⟩
  rw [mat3_eq_iff]
  simp only [borelContract, cocharUnit, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    vec3_0, vec3_1, vec3_2, h10, h20, h21]
  refine ⟨?_, ?_, by ring, by ring, ?_, by ring, by ring, by ring, by ring⟩
  · linear_combination (t.val * t.inv + 1) * M 0 0 * t.val_inv.symm
  · linear_combination t.val * M 0 1 * t.val_inv.symm
  · linear_combination M 1 1 * t.val_inv.symm

end CocharacterAndPowerSeries

/-- Formal power-series contraction triple over $R[[X]]$ pairing a diagonal Levi point, three
unipotent power-series coordinates in $U_3(R[[X]])$, and a monodromy matrix in $M_3(R)$. -/
structure LeviLiftPath (R : Type*) [CommRing R] where
  /-- Ordered diagonal Levi eigenvalues $(d_0, d_1, d_2) \in (R^\times)^3$. -/
  leviDiag : Fin 3 → Rˣ
  /-- Three formal power-series coordinates parametrizing the unipotent radical $U_3(R[[X]])$. -/
  unipSeries : Fin 3 → PowerSeries R
  /-- Nilpotent Weil–Deligne monodromy operator $N \in M_3(R)$ ($N = 0$ on crystalline paths). -/
  monodromyMat : Matrix (Fin 3) (Fin 3) R

section CocharacterAndPowerSeries

variable {R : Type*} [CommRing R]

/-- Regular crystalline Levi path predicate: vanishing monodromy and distinct diagonal units. -/
def IsRegularPath (P : LeviLiftPath R) : Prop :=
  P.monodromyMat = 0 ∧ Function.Injective P.leviDiag

/-- Power-series Borel lift in $\mathrm{GL}_3(R[[X]])$ contracting at $X = 0$ to `leviDiag`. -/
noncomputable def pathSeriesUnit (P : LeviLiftPath R) :
    Matrix.GeneralLinearGroup (Fin 3) (PowerSeries R) :=
  diagUnit (fun i ↦ Units.map PowerSeries.C.toMonoidHom (P.leviDiag i)) *
    unipUnit (PowerSeries.X * P.unipSeries 0)
      (PowerSeries.X * P.unipSeries 1) (PowerSeries.X ^ 2 * P.unipSeries 2)

/-- Every `pathSeriesUnit P` lies in `borelSubgroup (PowerSeries R)` and specializes at $X = 0$
via `PowerSeries.constantCoeff` to `diagUnit P.leviDiag`. -/
theorem constantCoeff_pathSeriesUnit (P : LeviLiftPath R) :
    pathSeriesUnit P ∈ borelSubgroup (PowerSeries R) ∧
      Matrix.GeneralLinearGroup.map PowerSeries.constantCoeff (pathSeriesUnit P) =
        diagUnit P.leviDiag := by
  refine ⟨(borelSubgroup (PowerSeries R)).mul_mem (diagUnit_mem_borel _)
    (unipotentSubgroup_le_borel (unipUnit_mem_unipotent _ _ _)), ?_⟩
  simp only [pathSeriesUnit, map_mul]
  have h3 : PowerSeries.constantCoeff (PowerSeries.X ^ 2 * P.unipSeries 2) = 0 := by
    rw [sq, mul_assoc, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have hunip :
      Matrix.GeneralLinearGroup.map PowerSeries.constantCoeff
        (unipUnit (PowerSeries.X * P.unipSeries 0)
          (PowerSeries.X * P.unipSeries 1) (PowerSeries.X ^ 2 * P.unipSeries 2)) = 1 := by
    apply Units.ext
    change (PowerSeries.constantCoeff).mapMatrix _ = 1
    rw [mat3_eq_iff]
    simp [unipUnit, unipMat, h3]
  rw [hunip, mul_one]
  apply Units.ext
  change (PowerSeries.constantCoeff).mapMatrix _ = _
  rw [mat3_eq_iff]
  simp [diagUnit]

/-- Closed non-degenerate mod-$5$ formal power-series crystalline Levi lift realization. -/
noncomputable def liftPathFive : LeviLiftPath (ZMod 5) where
  leviDiag := ![⟨2, 3, by decide, by decide⟩, ⟨3, 2, by decide, by decide⟩,
    ⟨4, 4, by decide, by decide⟩]
  unipSeries := ![PowerSeries.C 1 + PowerSeries.X, PowerSeries.C 2 + PowerSeries.X ^ 2,
    PowerSeries.C 3 + PowerSeries.C 4 * PowerSeries.X]
  monodromyMat := 0

/-- Closed non-degenerate rational formal power-series crystalline Levi lift realization. -/
noncomputable def liftPathRat : LeviLiftPath ℚ where
  leviDiag :=
    ![(⟨2, mkRat 1 2, by norm_num [Rat.mkRat_eq_div], by norm_num [Rat.mkRat_eq_div]⟩ : ℚˣ),
      ⟨3, mkRat 1 3, by norm_num [Rat.mkRat_eq_div], by norm_num [Rat.mkRat_eq_div]⟩,
      ⟨5, mkRat 1 5, by norm_num [Rat.mkRat_eq_div], by norm_num [Rat.mkRat_eq_div]⟩]
  unipSeries := ![PowerSeries.C 2 + PowerSeries.X, PowerSeries.C 3 + PowerSeries.X ^ 2,
    PowerSeries.C 5 + PowerSeries.C 7 * PowerSeries.X]
  monodromyMat := 0

/-- Closed non-crystalline rational Steinberg path carrying nonzero monodromy $E_{01} \neq 0$. -/
noncomputable def steinbergPathRat : LeviLiftPath ℚ where
  leviDiag :=
    ![(⟨2, mkRat 1 2, by norm_num [Rat.mkRat_eq_div], by norm_num [Rat.mkRat_eq_div]⟩ : ℚˣ),
      ⟨4, mkRat 1 4, by norm_num [Rat.mkRat_eq_div], by norm_num [Rat.mkRat_eq_div]⟩,
      ⟨8, mkRat 1 8, by norm_num [Rat.mkRat_eq_div], by norm_num [Rat.mkRat_eq_div]⟩]
  unipSeries := ![PowerSeries.C 1, PowerSeries.X, PowerSeries.C 2 + PowerSeries.X]
  monodromyMat := Matrix.single (0 : Fin 3) (1 : Fin 3) 1

/-- Default non-degenerate `Inhabited` instance on `LeviLiftPath (ZMod 5)`. -/
noncomputable scoped instance instInhabitedPath : Inhabited (LeviLiftPath (ZMod 5)) where
  default := liftPathFive

private theorem fin3_units_inj {α : Type*} [Monoid α] {f : Fin 3 → αˣ}
    (h01 : (f 0).val ≠ (f 1).val) (h02 : (f 0).val ≠ (f 2).val) (h12 : (f 1).val ≠ (f 2).val) :
    Function.Injective f := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hv : (f ⟨i, hi⟩).val = (f ⟨j, hj⟩).val := congrArg Units.val hij
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 => rfl
  | 0, 1 => exact absurd hv h01
  | 0, 2 => exact absurd hv h02
  | 1, 0 => exact absurd hv.symm h01
  | 1, 2 => exact absurd hv h12
  | 2, 0 => exact absurd hv.symm h02
  | 2, 1 => exact absurd hv.symm h12
  | _ + 3, _ => exact absurd hi (by omega)
  | _, _ + 3 => exact absurd hj (by omega)

/-- `liftPathFive` is a regular crystalline Levi path with distinct mod-$5$ eigenvalues. -/
theorem isRegularPath_liftPathFive : IsRegularPath liftPathFive :=
  ⟨rfl, fin3_units_inj (by decide) (by decide) (by decide)⟩

/-- Ground verification of `liftPathFive`, `liftPathRat`, and `steinbergPathRat` on all fields. -/
theorem liftPath_ground_eval :
    IsRegularPath liftPathRat ∧
      PowerSeries.constantCoeff (liftPathFive.unipSeries 2) = 3 ∧
      PowerSeries.constantCoeff (liftPathRat.unipSeries 2) = 5 ∧
      pathSeriesUnit steinbergPathRat ∈ borelSubgroup (PowerSeries ℚ) := by
  refine ⟨⟨rfl, fin3_units_inj ?_ ?_ ?_⟩, by simp [liftPathFive], by simp [liftPathRat],
    (constantCoeff_pathSeriesUnit steinbergPathRat).1⟩
  · decide
  · decide
  · decide

end CocharacterAndPowerSeries

/-! ### 3. Regular Hodge–Tate weights, crystalline dimension, and Fontaine–Laffaille modules -/

section FontaineLaffaille

/-- Strictly decreasing regular Hodge–Tate weight condition $\lambda_1 > \lambda_2 > \lambda_3$. -/
def IsRegularWeight (w : Fin 3 → ℤ) : Prop :=
  w 0 > w 1 ∧ w 1 > w 2

/-- Root-inversion count measuring the dimension of the Hodge flag variety $\mathrm{GL}_3 / P_w$. -/
def inversionsCount (w : Fin 3 → ℤ) : ℕ :=
  ((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2 ∧ w p.1 > w p.2)).card

/-- Relative dimension $9 + d \cdot \dim(\mathrm{GL}_3 / P_w)$ of the local framed crystalline
deformation ring for $[K : \mathbb{Q}_\ell] = d$. -/
def framedCryDim (d : ℕ) (w : Fin 3 → ℤ) : ℕ :=
  9 + d * inversionsCount w

/-- For regular weights $\lambda_1 > \lambda_2 > \lambda_3$, `inversionsCount` equals $3$. -/
theorem inversionsCount_regular {w : Fin 3 → ℤ} (hw : IsRegularWeight w) :
    inversionsCount w = 3 := by
  have hset :
      (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2 ∧ w p.1 > w p.2) =
        {(0, 1), (0, 2), (1, 2)} := by
    ext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
    match i, j with
    | 0, 1 => exact iff_of_true ⟨Nat.zero_lt_one, hw.1⟩ (Or.inl ⟨rfl, rfl⟩)
    | 0, 2 =>
      exact iff_of_true ⟨Nat.zero_lt_succ 1, lt_trans hw.2 hw.1⟩ (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | 1, 2 => exact iff_of_true ⟨Nat.lt_succ_self 1, hw.2⟩ (Or.inr (Or.inr ⟨rfl, rfl⟩))
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => simp
    | _ + 3, _ => exact absurd hi (by omega)
    | _, _ + 3 => exact absurd hj (by omega)
  rw [inversionsCount, hset]
  decide

/-- For regular Hodge–Tate weights and $[K : \mathbb{Q}_\ell] = d$, `framedCryDim` is $9 + 3 d$. -/
theorem framedCryDim_regular (d : ℕ) {w : Fin 3 → ℤ} (hw : IsRegularWeight w) :
    framedCryDim d w = 9 + 3 * d := by
  rw [framedCryDim, inversionsCount_regular hw]
  ring

/-- Uniqueness of the ordinary Borel filtration flag for pairwise distinct eigenvalues over an
integral domain. -/
theorem unique_borel_flag_of_distinct_diag {R : Type*} [CommRing R] [IsDomain R]
    (d : Fin 3 → Rˣ) (h01 : (d 0).val ≠ (d 1).val) (h12 : (d 1).val ≠ (d 2).val)
    (h02 : (d 0).val ≠ (d 2).val) (P : Matrix.GeneralLinearGroup (Fin 3) R)
    {B : Matrix (Fin 3) (Fin 3) R} (hB : IsBorelMat B)
    (hdiag : ∀ i : Fin 3, B i i = (d i).val)
    (hconj : P.val * (diagUnit d).val = B * P.val) :
    P ∈ borelSubgroup R := by
  change IsBorelMat P.val
  rw [isBorelMat_iff_subdiag]
  rcases (isBorelMat_iff_subdiag B).mp hB with ⟨b10, b20, b21⟩
  have e20 : (P.val * Matrix.diagonal (fun i ↦ (d i).val)) 2 0 = (B * P.val) 2 0 :=
    congrFun (congrFun hconj 2) 0
  rw [Matrix.mul_diagonal] at e20
  simp only [Matrix.mul_apply, Fin.sum_univ_three, b20, b21, hdiag 2, zero_mul, zero_add] at e20
  have p20 : P.val 2 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination e20 : P.val 2 0 * ((d 0).val - (d 2).val) = 0)
      ).resolve_right (sub_ne_zero.mpr h02)
  have e21 : (P.val * Matrix.diagonal (fun i ↦ (d i).val)) 2 1 = (B * P.val) 2 1 :=
    congrFun (congrFun hconj 2) 1
  rw [Matrix.mul_diagonal] at e21
  simp only [Matrix.mul_apply, Fin.sum_univ_three, b20, b21, hdiag 2, zero_mul, zero_add] at e21
  have p21 : P.val 2 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination e21 : P.val 2 1 * ((d 1).val - (d 2).val) = 0)
      ).resolve_right (sub_ne_zero.mpr h12)
  have e10 : (P.val * Matrix.diagonal (fun i ↦ (d i).val)) 1 0 = (B * P.val) 1 0 :=
    congrFun (congrFun hconj 1) 0
  rw [Matrix.mul_diagonal] at e10
  simp only [Matrix.mul_apply, Fin.sum_univ_three, b10, p20, hdiag 1, zero_mul, mul_zero,
    zero_add, add_zero] at e10
  exact ⟨(mul_eq_zero.mp (by linear_combination e10 : P.val 1 0 * ((d 0).val - (d 1).val) = 0)
    ).resolve_right (sub_ne_zero.mpr h01), p20, p21⟩

/-- Regular Fontaine–Laffaille weight range $\ell \ge 5$, $\lambda_1 > \lambda_2 > \lambda_3$, and
$\lambda_1 - \lambda_3 \le \ell - 2$. -/
def IsFontaineRange (ℓ : ℕ) (w : Fin 3 → ℤ) : Prop :=
  5 ≤ ℓ ∧ IsRegularWeight w ∧ w 0 - w 2 ≤ (ℓ : ℤ) - 2

/-- Rank-$3$ adapted filtered $\varphi$-module over $R$. -/
structure FilteredPhiModule (R : Type*) [CommRing R] where
  /-- Three Hodge–Tate filtration jumps $(\lambda_1, \lambda_2, \lambda_3) \in \mathbb{Z}^3$. -/
  hodgeWeights : Fin 3 → ℤ
  /-- Divided Frobenius operator matrix $\tilde{\Phi} \in M_3(R)$ in the adapted flag basis. -/
  frobMat : Matrix (Fin 3) (Fin 3) R
  /-- Unit certificate witnessing strong divisibility $\det(\tilde{\Phi}) \in R^\times$. -/
  frobInvDet : Rˣ

/-- Strongly divisible ordinary rank-$3$ Fontaine–Laffaille module predicate at prime $\ell$. -/
def IsStronglyDivisible {R : Type*} [CommRing R] (ℓ : ℕ) (M : FilteredPhiModule R) : Prop :=
  IsFontaineRange ℓ M.hodgeWeights ∧
    IsBorelMat M.frobMat ∧
    M.frobMat.det * M.frobInvDet.val = 1

/-- Associated graded diagonal Levi filtered $\varphi$-module. -/
def flLeviDiag {R : Type*} [CommRing R] (M : FilteredPhiModule R) : FilteredPhiModule R where
  hodgeWeights := M.hodgeWeights
  frobMat := Matrix.diagonal (fun i ↦ M.frobMat i i)
  frobInvDet := M.frobInvDet

/-- One-parameter cocharacter contraction family between `flDeform 1 M = M` and `flLeviDiag M`. -/
def flDeform {R : Type*} [CommRing R] (s : R) (M : FilteredPhiModule R) :
    FilteredPhiModule R where
  hodgeWeights := M.hodgeWeights
  frobMat := borelContract s M.frobMat
  frobInvDet := M.frobInvDet

/-- At $s = 0$, `flDeform 0 M` equals the diagonal Levi sum `flLeviDiag M`. -/
@[scoped simp]
theorem flDeform_zero {R : Type*} [CommRing R] (M : FilteredPhiModule R) :
    flDeform 0 M = flLeviDiag M := by
  simp [flDeform, flLeviDiag]

/-- At $s = 1$, `flDeform 1 M` recovers `M` whenever `M.frobMat` is upper-triangular. -/
theorem flDeform_one {R : Type*} [CommRing R] {M : FilteredPhiModule R}
    (hB : IsBorelMat M.frobMat) : flDeform 1 M = M := by
  cases M
  simp [flDeform, borelContract_one hB]

/-- Fontaine–Laffaille contraction theorem: `flDeform s M` preserves `IsStronglyDivisible` for all
$s \in R$, and `flLeviDiag M` is strongly divisible. -/
theorem isStronglyDivisible_flDeform {R : Type*} [CommRing R] {ℓ : ℕ}
    {M : FilteredPhiModule R} (hM : IsStronglyDivisible ℓ M) (s : R) :
    IsStronglyDivisible ℓ (flDeform s M) ∧ IsStronglyDivisible ℓ (flLeviDiag M) := by
  have step : ∀ r : R, IsStronglyDivisible ℓ (flDeform r M) := fun r ↦ by
    rcases hM with ⟨hw, hB, hdet⟩
    have hBr := isBorelMat_borelContract r M.frobMat
    refine ⟨hw, hBr, ?_⟩
    change (borelContract r M.frobMat).det * M.frobInvDet.val = 1
    rw [det_eq_prod_diag_of_borel hBr, borelContract_diag, borelContract_diag, borelContract_diag,
      ← det_eq_prod_diag_of_borel hB]
    exact hdet
  refine ⟨step s, ?_⟩
  rw [← flDeform_zero]
  exact step 0

/-- Closed non-degenerate mod-$5$ Fontaine–Laffaille module in weight $(3, 2, 0)$ ($\ell = 5$). -/
def phiModFive : FilteredPhiModule (ZMod 5) where
  hodgeWeights := ![3, 2, 0]
  frobMat := Matrix.of ![![2, 1, 3], ![0, 3, 2], ![0, 0, 4]]
  frobInvDet := ⟨4, 4, by decide, by decide⟩

/-- Closed non-degenerate mod-$7$ Fontaine–Laffaille module in weight $(5, 3, 1)$ ($\ell = 7$). -/
def phiModSeven : FilteredPhiModule (ZMod 7) where
  hodgeWeights := ![5, 3, 1]
  frobMat := Matrix.of ![![2, 1, 2], ![0, 3, 4], ![0, 0, 5]]
  frobInvDet := ⟨4, 2, by decide, by decide⟩

/-- Default non-degenerate `Inhabited` instance on `FilteredPhiModule (ZMod 5)`. -/
scoped instance instInhabitedPhi : Inhabited (FilteredPhiModule (ZMod 5)) where
  default := phiModFive

/-- `phiModFive` carries strictly decreasing regular Hodge–Tate weights $(3, 2, 0)$. -/
theorem isRegularWeight_phiModFive : IsRegularWeight phiModFive.hodgeWeights :=
  ⟨by decide, by decide⟩

/-- `phiModFive` lies in the $\ell = 5$ Fontaine–Laffaille range $3 - 0 \le 5 - 2$. -/
theorem isFontaineRange_phiModFive : IsFontaineRange 5 phiModFive.hodgeWeights :=
  ⟨by decide, isRegularWeight_phiModFive, by decide⟩

/-- `phiModFive` is a strongly divisible rank-$3$ Fontaine–Laffaille module at $\ell = 5$. -/
theorem isStronglyDivisible_phiModFive : IsStronglyDivisible 5 phiModFive :=
  ⟨isFontaineRange_phiModFive, (isBorelMat_iff_subdiag _).mpr ⟨rfl, rfl, rfl⟩, by decide⟩

/-- Ground verification of `phiModFive` and `phiModSeven`, exercising fields and `flLeviDiag`. -/
theorem phiMod_ground_eval :
    IsStronglyDivisible 7 phiModSeven ∧
      phiModFive.frobMat ≠ (flLeviDiag phiModFive).frobMat ∧
      phiModSeven.hodgeWeights 0 - phiModSeven.hodgeWeights 2 = 4 ∧
      phiModSeven.frobInvDet.val = 4 := by
  refine ⟨⟨⟨by decide, ⟨by decide, by decide⟩, by decide⟩,
    (isBorelMat_iff_subdiag _).mpr ⟨rfl, rfl, rfl⟩, by decide⟩, ?_, by decide, rfl⟩
  intro h
  exact absurd (congrFun (congrFun h 0) 1 : (1 : ZMod 5) = 0) (by decide)

end FontaineLaffaille

/-! ### 4. Tame and wild inertia exponent annihilation and ordinary Borel representations -/

section InertiaAndOrdinaryReps

private theorem matrix_natCast_eq_zero_of_dvd (ℓ m : ℕ) (hdvd : ℓ ∣ m) :
    ((m : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod ℓ)) = 0 := by
  rw [mat3_eq_iff]
  simp [Matrix.natCast_apply, (ZMod.natCast_eq_zero_iff m ℓ).mpr hdvd]

/-- For prime $\ell \ge 5$, every $u \in U_3(\mathbb{Z}/\ell\mathbb{Z})$ satisfies $u^\ell = 1$. -/
theorem unipotent_zmod_pow_prime_eq_one (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (hℓ : 5 ≤ ℓ)
    {u : Matrix.GeneralLinearGroup (Fin 3) (ZMod ℓ)}
    (hu : u ∈ unipotentSubgroup (ZMod ℓ)) : u ^ ℓ = 1 := by
  change IsUnipMat u.val at hu
  let N : Matrix (Fin 3) (Fin 3) (ZMod ℓ) := u.val - 1
  have hN3 : N ^ 3 = 0 := strictUpper_pow_three (isStrictUpper_sub_one_of_unip hu)
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, show u.val = N + 1 by simp [N],
    (Commute.one_right N).add_pow]
  simp only [one_pow, mul_one]
  have hsplit : Finset.range (ℓ + 1) =
      insert 0 (insert 1 (insert 2 (Finset.Ico 3 (ℓ + 1)))) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have htail :
      ∑ m ∈ Finset.Ico 3 (ℓ + 1),
        N ^ m * (ℓ.choose m : Matrix (Fin 3) (Fin 3) (ZMod ℓ)) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hm).1
    rw [pow_add, hN3, zero_mul, zero_mul]
  have hp : Nat.Prime ℓ := Fact.out
  rw [htail, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
    matrix_natCast_eq_zero_of_dvd ℓ (ℓ.choose 1) (hp.dvd_choose_self (by decide) (by omega)),
    matrix_natCast_eq_zero_of_dvd ℓ (ℓ.choose 2) (hp.dvd_choose_self (by decide) (by omega)),
    mul_zero, mul_zero, add_zero, add_zero, add_zero]

/-- Tame and wild Borel exponent annihilation over $\mathbb{Z}/\ell\mathbb{Z}$ ($\ell \ge 5$ prime):
if $t + 1 = \ell$, then $b^t \in U_3(\mathbb{Z}/\ell\mathbb{Z})$ and $b^{\ell t} = 1$. -/
theorem borel_zmod_tame_wild_kill (ℓ t : ℕ) [Fact (Nat.Prime ℓ)] (hℓ : 5 ≤ ℓ) (ht : t + 1 = ℓ)
    {b : Matrix.GeneralLinearGroup (Fin 3) (ZMod ℓ)}
    (hb : b ∈ borelSubgroup (ZMod ℓ)) :
    b ^ t ∈ unipotentSubgroup (ZMod ℓ) ∧ b ^ (t * ℓ) = 1 := by
  have hbt_unip : b ^ t ∈ unipotentSubgroup (ZMod ℓ) := by
    refine ⟨(borelSubgroup (ZMod ℓ)).pow_mem hb t, fun i ↦ ?_⟩
    change (b.val ^ t) i i = 1
    rw [(isBorelMat_pow_and_diag hb t).2 i]
    let di : (ZMod ℓ)ˣ := leviQuotHom (ZMod ℓ) ⟨b, hb⟩ i
    have h1ℓ : 1 ≤ ℓ := by omega
    have hcard : t = ℓ - 1 := by omega
    rw [hcard]
    have _ := h1ℓ
    exact ZMod.pow_card_sub_one_eq_one di.ne_zero
  refine ⟨hbt_unip, ?_⟩
  rw [pow_mul]
  exact unipotent_zmod_pow_prime_eq_one ℓ hℓ hbt_unip

/-- Direct sum of three characters $\chi_0 \oplus \chi_1 \oplus \chi_2 : G \to \mathrm{GL}_3(R)$. -/
def torusRep {G R : Type*} [Monoid G] [CommRing R] (χ : Fin 3 → (G →* Rˣ)) :
    G →* Matrix.GeneralLinearGroup (Fin 3) R where
  toFun g := diagUnit (fun i ↦ χ i g)
  map_one' := by
    rw [show (fun i ↦ χ i (1 : G)) = 1 from funext fun i ↦ (χ i).map_one, diagUnit_one]
  map_mul' g₁ g₂ := by
    rw [← diagUnit_mul]
    exact congrArg diagUnit (funext fun i ↦ (χ i).map_mul g₁ g₂)

/-- Residual kernel $H = \ker(\bar{\rho})$ over a finite ring $A$ has finite index and restricts
$\bar{\rho}|_H$ to `torusRep 1`. -/
theorem finiteIndex_ker_residual {G A : Type*} [Group G] [CommRing A] [Finite A]
    (ρbar : G →* Matrix.GeneralLinearGroup (Fin 3) A) :
    ρbar.ker.FiniteIndex ∧ ρbar.comp ρbar.ker.subtype = torusRep 1 := by
  have hfinQuot : Finite (G ⧸ ρbar.ker) :=
    Finite.of_equiv ρbar.range (QuotientGroup.quotientKerEquivRange ρbar).toEquiv.symm
  exact ⟨Subgroup.finiteIndex_of_finite_quotient,
    MonoidHom.ext fun ⟨g, hg⟩ ↦ (hg : ρbar g = 1).trans (diagUnit_one (R := A)).symm⟩

/-- Conjugation of $\rho : G \to \mathrm{GL}_3(R)$ by $P \in \mathrm{GL}_3(R)$. -/
def conjRep {G R : Type*} [Monoid G] [CommRing R]
    (P : Matrix.GeneralLinearGroup (Fin 3) R)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 3) R) :
    G →* Matrix.GeneralLinearGroup (Fin 3) R where
  toFun g :=
    have cancel {A B : Matrix (Fin 3) (Fin 3) R} (hAB : A * B = 1) :
        P.val * A * P.inv * (P.val * B * P.inv) = 1 := by
      rw [show P.val * A * P.inv * (P.val * B * P.inv) =
        P.val * (A * ((P.inv * P.val) * B)) * P.inv by simp only [mul_assoc],
        P.inv_val, one_mul, hAB, mul_one, P.val_inv]
    ⟨P.val * (ρ g).val * P.inv, P.val * (ρ g).inv * P.inv,
      cancel (ρ g).val_inv, cancel (ρ g).inv_val⟩
  map_one' := Units.ext (by
    change P.val * (ρ 1).val * P.inv = 1
    rw [ρ.map_one, Units.val_one, mul_one, P.val_inv])
  map_mul' g₁ g₂ := Units.ext (by
    change P.val * (ρ (g₁ * g₂)).val * P.inv =
      P.val * (ρ g₁).val * P.inv * (P.val * (ρ g₂).val * P.inv)
    rw [ρ.map_mul, Units.val_mul,
      show (ρ g₁).val * (ρ g₂).val = (ρ g₁).val * (P.inv * P.val) * (ρ g₂).val by
        rw [P.inv_val, mul_one]]
    simp only [mul_assoc])

/-- Normality of $U_3(R)$ under Borel conjugation `conjRep b (MonoidHom.id _) u`. -/
theorem borel_conj_mem_unipotent {R : Type*} [CommRing R]
    {b u : Matrix.GeneralLinearGroup (Fin 3) R}
    (hb : b ∈ borelSubgroup R) (hu : u ∈ unipotentSubgroup R) :
    conjRep b (MonoidHom.id _) u ∈ unipotentSubgroup R := by
  have hbinv := isBorelMat_of_mul_eq_one hb b.val_inv
  have hbu := isBorelMat_mul hb hu.1
  refine ⟨isBorelMat_mul hbu hbinv, fun i ↦ ?_⟩
  change (b.val * u.val * b.inv) i i = 1
  rw [borel_mul_diag hbu hbinv i, borel_mul_diag hb hu.1 i, hu.2 i, mul_one,
    ← borel_mul_diag hb hbinv i, b.val_inv]
  exact Matrix.one_apply_eq i

/-- Conjugation by `1 : GL (Fin 3) R` is the identity on representations. -/
@[scoped simp]
theorem conjRep_one {G R : Type*} [Monoid G] [CommRing R]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 3) R) : conjRep 1 ρ = ρ :=
  MonoidHom.ext fun g ↦ Units.ext (by
    change (1 : Matrix (Fin 3) (Fin 3) R) * (ρ g).val * 1 = (ρ g).val
    rw [one_mul, mul_one])

private theorem conjRep_mul_right {G R : Type*} [Monoid G] [CommRing R]
    (P : Matrix.GeneralLinearGroup (Fin 3) R)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 3) R) (g : G) :
    (conjRep P ρ g).val * P.val = P.val * (ρ g).val := by
  change P.val * (ρ g).val * P.inv * P.val = P.val * (ρ g).val
  rw [mul_assoc, P.inv_val, mul_one]

/-- Three-dimensional Borel representation pairing diagonal characters with $\rho$. -/
structure BorelRep3 (G R : Type*) [Monoid G] [CommRing R] where
  /-- Ordered diagonal torus characters $(\chi_0, \chi_1, \chi_2)$. -/
  diagChar : Fin 3 → (G →* Rˣ)
  /-- Underlying representation $\rho : G \to \mathrm{GL}_3(R)$. -/
  rep : G →* Matrix.GeneralLinearGroup (Fin 3) R

/-- Scoped coercion evaluating a `BorelRep3 G R` directly on elements of `G`. -/
scoped instance instCoeBorel {G R : Type*} [Monoid G] [CommRing R] :
    CoeFun (BorelRep3 G R) (fun _ ↦ G → Matrix.GeneralLinearGroup (Fin 3) R) where
  coe B := B.rep

/-- Ordinary upper-triangular representation predicate with ordered diagonal `diagChar`. -/
def IsOrdinaryRep {G R : Type*} [Monoid G] [CommRing R] (B : BorelRep3 G R) : Prop :=
  ∀ g : G, IsBorelMat (B.rep g).val ∧ ∀ i : Fin 3, (B.rep g).val i i = (B.diagChar i g).val

/-- Associated diagonal Levi semisimplification $\chi_0 \oplus \chi_1 \oplus \chi_2$. -/
def leviSemisimp {G R : Type*} [Monoid G] [CommRing R] (B : BorelRep3 G R) : BorelRep3 G R where
  diagChar := B.diagChar
  rep := torusRep B.diagChar

/-- `leviSemisimp B` always satisfies `IsOrdinaryRep`. -/
theorem isOrdinaryRep_leviSemisimp {G R : Type*} [Monoid G] [CommRing R] (B : BorelRep3 G R) :
    IsOrdinaryRep (leviSemisimp B) :=
  fun g ↦ ⟨isBorelMat_diagonal (fun i ↦ (B.diagChar i g).val),
    fun i ↦ by simp [leviSemisimp, torusRep, diagUnit]⟩

private theorem isOrdinaryRep_powers {R : Type*} [CommRing R] (d : Fin 3 → Rˣ) (x y z : R) :
    IsOrdinaryRep
      { diagChar := fun i ↦ powersHom Rˣ (d i)
        rep := powersHom (Matrix.GeneralLinearGroup (Fin 3) R)
          (diagUnit d * unipUnit x y z) } := by
  intro g
  have hdB : IsBorelMat (diagUnit d).val := isBorelMat_diagonal (fun i ↦ (d i).val)
  have huU := isUnipMat_unipMat x y z
  have hpow := isBorelMat_pow_and_diag (isBorelMat_mul hdB huU.1) (Multiplicative.toAdd g)
  refine ⟨hpow.1, fun i ↦ ?_⟩
  change (((diagUnit d).val * unipMat x y z) ^ Multiplicative.toAdd g) i i = _
  rw [hpow.2 i, borel_mul_diag hdB huU.1 i, huU.2 i, mul_one]
  simp [diagUnit, powersHom]

/-- Closed non-degenerate mod-$5$ ordinary upper-triangular Borel representation. -/
def borelZmodFive : BorelRep3 (Multiplicative ℕ) (ZMod 5) where
  diagChar i := powersHom (ZMod 5)ˣ
    (![⟨2, 3, by decide, by decide⟩, ⟨3, 2, by decide, by decide⟩,
      ⟨4, 4, by decide, by decide⟩] i)
  rep := powersHom (Matrix.GeneralLinearGroup (Fin 3) (ZMod 5))
    (diagUnit ![⟨2, 3, by decide, by decide⟩, ⟨3, 2, by decide, by decide⟩,
      ⟨4, 4, by decide, by decide⟩] * unipUnit 1 2 3)

/-- Closed non-degenerate mod-$7$ ordinary upper-triangular Borel representation. -/
def borelZmodSeven : BorelRep3 (Multiplicative ℕ) (ZMod 7) where
  diagChar i := powersHom (ZMod 7)ˣ
    (![⟨2, 4, by decide, by decide⟩, ⟨3, 5, by decide, by decide⟩,
      ⟨5, 3, by decide, by decide⟩] i)
  rep := powersHom (Matrix.GeneralLinearGroup (Fin 3) (ZMod 7))
    (diagUnit ![⟨2, 4, by decide, by decide⟩, ⟨3, 5, by decide, by decide⟩,
      ⟨5, 3, by decide, by decide⟩] * unipUnit 1 3 2)

/-- `borelZmodFive` is a genuine non-diagonal ordinary upper-triangular representation. -/
theorem isOrdinaryRep_borelZmodFive : IsOrdinaryRep borelZmodFive :=
  isOrdinaryRep_powers _ 1 2 3

/-- Ground verification of `borelZmodFive` and `borelZmodSeven`, exercising `instCoeBorel`. -/
theorem borelRep_ground_eval :
    IsOrdinaryRep borelZmodSeven ∧
      (borelZmodFive (Multiplicative.ofAdd 1)).val 0 1 = 2 ∧
      (borelZmodSeven.diagChar 2 (Multiplicative.ofAdd 1)).val = 5 ∧
      borelZmodFive.rep ≠ (leviSemisimp borelZmodFive).rep := by
  refine ⟨isOrdinaryRep_powers _ 1 3 2, by decide, rfl, ?_⟩
  intro h
  have hm := congrArg (fun x : Matrix.GeneralLinearGroup (Fin 3) (ZMod 5) ↦ x.val)
    (DFunLike.congr_fun h (Multiplicative.ofAdd 1))
  exact absurd (congrFun (congrFun hm 0) 1 : (2 : ZMod 5) = 0) (by decide)

end InertiaAndOrdinaryReps

/-! ### 5. Component connectivity and potential diagonalizability -/

section ComponentConnectivityAndPotDiag

/-- Single-step algebraic $\mathbb{A}^1$-family connectivity over $R[X]$. -/
def DirectCrystalLink {G R : Type*} [Monoid G] [CommRing R]
    (ρ₀ ρ₁ : G →* Matrix.GeneralLinearGroup (Fin 3) R) : Prop :=
  ∃ Φ : G →* Matrix.GeneralLinearGroup (Fin 3) (Polynomial R),
    (Matrix.GeneralLinearGroup.map (Polynomial.eval₂RingHom (RingHom.id R) 0)).comp Φ = ρ₀ ∧
      (Matrix.GeneralLinearGroup.map (Polynomial.eval₂RingHom (RingHom.id R) 1)).comp Φ = ρ₁

/-- Component connectivity relation ($\sim$) generated by chains of $\mathbb{A}^1$ families. -/
def SameCrystalComp {G R : Type*} [Monoid G] [CommRing R]
    (ρ₀ ρ₁ : G →* Matrix.GeneralLinearGroup (Fin 3) R) : Prop :=
  Relation.ReflTransGen DirectCrystalLink ρ₀ ρ₁

/-- Crystalline component connectivity to a conjugate of $\chi_0 \oplus \chi_1 \oplus \chi_2$. -/
def IsDiagConnected {G R : Type*} [Monoid G] [CommRing R]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 3) R) : Prop :=
  ∃ P : Matrix.GeneralLinearGroup (Fin 3) R,
    ∃ χ : Fin 3 → (G →* Rˣ),
      SameCrystalComp ρ (conjRep P (torusRep χ))

/-- Potential crystalline diagonalizability of $(N, \rho)$ over a finite-index subgroup. -/
def PotDiagRep {G R : Type*} [Group G] [CommRing R]
    (N : Matrix (Fin 3) (Fin 3) R)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 3) R) : Prop :=
  ∃ H : Subgroup G,
    H.FiniteIndex ∧ (H.index : R) • N = 0 ∧ IsDiagConnected (ρ.comp H.subtype)

/-- Reflexivity of `DirectCrystalLink` via the constant $R[X]$-family. -/
theorem directCrystalLink_refl {G R : Type*} [Monoid G] [CommRing R]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 3) R) : DirectCrystalLink ρ ρ :=
  ⟨(Matrix.GeneralLinearGroup.map Polynomial.C).comp ρ,
    MonoidHom.ext fun _ ↦ Units.ext (Matrix.ext fun _ _ ↦ by simp),
    MonoidHom.ext fun _ ↦ Units.ext (Matrix.ext fun _ _ ↦ by simp)⟩

private theorem directCrystalLink_symm {G R : Type*} [Monoid G] [CommRing R]
    {ρ₀ ρ₁ : G →* Matrix.GeneralLinearGroup (Fin 3) R}
    (h : DirectCrystalLink ρ₀ ρ₁) : DirectCrystalLink ρ₁ ρ₀ := by
  rcases h with ⟨Φ, h0, h1⟩
  let flip : Polynomial R →+* Polynomial R :=
    Polynomial.eval₂RingHom Polynomial.C (1 - Polynomial.X)
  have hev : ∀ b : R, (Polynomial.eval₂RingHom (RingHom.id R) b).comp flip =
      Polynomial.eval₂RingHom (RingHom.id R) (1 - b) := fun b ↦
    Polynomial.ringHom_ext (fun r ↦ by simp [flip]) (by simp [flip])
  refine ⟨(Matrix.GeneralLinearGroup.map flip).comp Φ, ?_, ?_⟩
  · rw [← MonoidHom.comp_assoc, ← Matrix.GeneralLinearGroup.map_comp, hev 0, sub_zero]
    exact h1
  · rw [← MonoidHom.comp_assoc, ← Matrix.GeneralLinearGroup.map_comp, hev 1, sub_self]
    exact h0

private theorem sameCrystalComp_symm {G R : Type*} [Monoid G] [CommRing R]
    {ρ₀ ρ₁ : G →* Matrix.GeneralLinearGroup (Fin 3) R}
    (h : SameCrystalComp ρ₀ ρ₁) : SameCrystalComp ρ₁ ρ₀ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact (Relation.ReflTransGen.single (directCrystalLink_symm hstep)).trans ih

/-- Restriction along any monoid homomorphism $f : H \to G$ preserves `SameCrystalComp`. -/
theorem sameCrystalComp_comp {H G R : Type*} [Monoid H] [Monoid G] [CommRing R]
    (f : H →* G) {ρ₀ ρ₁ : G →* Matrix.GeneralLinearGroup (Fin 3) R}
    (h : SameCrystalComp ρ₀ ρ₁) : SameCrystalComp (ρ₀.comp f) (ρ₁.comp f) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨Φ, h0, h1⟩
    exact ih.tail ⟨Φ.comp f, (MonoidHom.comp_assoc _ _ _).symm.trans (congrArg (·.comp f) h0),
      (MonoidHom.comp_assoc _ _ _).symm.trans (congrArg (·.comp f) h1)⟩

private theorem eval_conjRep_poly {G R : Type*} [Monoid G] [CommRing R]
    (s : R) (P : Matrix.GeneralLinearGroup (Fin 3) R)
    (Φ : G →* Matrix.GeneralLinearGroup (Fin 3) (Polynomial R))
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 3) R)
    (h : (Matrix.GeneralLinearGroup.map (Polynomial.eval₂RingHom (RingHom.id R) s)).comp Φ = ρ) :
    (Matrix.GeneralLinearGroup.map (Polynomial.eval₂RingHom (RingHom.id R) s)).comp
        (conjRep (Matrix.GeneralLinearGroup.map Polynomial.C P) Φ) = conjRep P ρ := by
  let ev := Polynomial.eval₂RingHom (RingHom.id R) s
  let PC := Matrix.GeneralLinearGroup.map Polynomial.C P
  refine MonoidHom.ext fun g ↦ Units.ext ?_
  change ev.mapMatrix (PC.val * (Φ g).val * PC.inv) = P.val * (ρ g).val * P.inv
  rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
  have hval : PC.val.map ev = P.val := Matrix.ext fun _ _ ↦ by simp [PC, ev]
  have hmul1 : P.val * PC.inv.map ev = 1 := by
    rw [← hval, ← Matrix.map_mul, PC.val_inv, mat3_eq_iff]
    simp
  have hinv : PC.inv.map ev = P.inv := by
    rw [show PC.inv.map ev = (P.inv * P.val) * PC.inv.map ev by rw [P.inv_val, one_mul],
      mul_assoc, hmul1, mul_one]
  have hphi : (Φ g).val.map ev = (ρ g).val :=
    congrArg (fun x : Matrix.GeneralLinearGroup (Fin 3) R ↦ x.val) (DFunLike.congr_fun h g)
  rw [hval, hphi, hinv]

/-- Conjugation by any $P \in \mathrm{GL}_3(R)$ preserves `SameCrystalComp`. -/
theorem sameCrystalComp_conj {G R : Type*} [Monoid G] [CommRing R]
    (P : Matrix.GeneralLinearGroup (Fin 3) R)
    {ρ₀ ρ₁ : G →* Matrix.GeneralLinearGroup (Fin 3) R}
    (h : SameCrystalComp ρ₀ ρ₁) :
    SameCrystalComp (conjRep P ρ₀) (conjRep P ρ₁) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨Φ, h0, h1⟩
    exact Relation.ReflTransGen.tail ih
      ⟨conjRep (Matrix.GeneralLinearGroup.map Polynomial.C P) Φ,
        eval_conjRep_poly 0 P Φ _ h0, eval_conjRep_poly 1 P Φ _ h1⟩

private theorem isBorelMat_map_poly {R : Type*} [CommRing R] {M : Matrix (Fin 3) (Fin 3) R}
    (hM : IsBorelMat M) : IsBorelMat (M.map Polynomial.C) :=
  fun i j hij ↦ by simp [hM i j hij]

private theorem map_one_poly_C (R : Type*) [CommRing R] :
    (1 : Matrix (Fin 3) (Fin 3) R).map Polynomial.C = 1 :=
  (mat3_eq_iff _ _).mpr (by simp)

/-- Barnet-Lamb–Gee–Geraghty–Taylor Lemma 1.4.3 contraction: every ordinary upper-triangular
representation `B` connects in one $\mathbb{A}^1$-step to `torusRep B.diagChar`. -/
theorem directCrystalLink_of_ordinary {G R : Type*} [Monoid G] [CommRing R]
    {B : BorelRep3 G R} (hB : IsOrdinaryRep B) :
    DirectCrystalLink (torusRep B.diagChar) B.rep := by
  let Φ : G →* Matrix.GeneralLinearGroup (Fin 3) (Polynomial R) :=
    { toFun := fun g ↦
        have h1 := isBorelMat_map_poly (hB g).1
        have h2 := isBorelMat_map_poly (isBorelMat_of_mul_eq_one (hB g).1 (B.rep g).val_inv)
        { val := borelContract Polynomial.X ((B.rep g).val.map Polynomial.C)
          inv := borelContract Polynomial.X ((B.rep g).inv.map Polynomial.C)
          val_inv := by
            rw [← borelContract_mul Polynomial.X h1 h2, ← Matrix.map_mul, (B.rep g).val_inv,
              map_one_poly_C, borelContract_one_mat]
          inv_val := by
            rw [← borelContract_mul Polynomial.X h2 h1, ← Matrix.map_mul, (B.rep g).inv_val,
              map_one_poly_C, borelContract_one_mat] }
      map_one' := Units.ext (by
        change borelContract Polynomial.X ((B.rep 1).val.map Polynomial.C) = 1
        rw [B.rep.map_one, Units.val_one, map_one_poly_C, borelContract_one_mat])
      map_mul' := fun g₁ g₂ ↦ Units.ext (by
        change borelContract Polynomial.X ((B.rep (g₁ * g₂)).val.map Polynomial.C) = _
        rw [B.rep.map_mul, Units.val_mul, Matrix.map_mul]
        exact borelContract_mul Polynomial.X
          (isBorelMat_map_poly (hB g₁).1) (isBorelMat_map_poly (hB g₂).1)) }
  refine ⟨Φ, MonoidHom.ext fun g ↦ Units.ext ?_, MonoidHom.ext fun g ↦ Units.ext ?_⟩
  · have hd := (hB g).2
    change (Polynomial.eval₂RingHom (RingHom.id R) 0).mapMatrix (Φ g).val = _
    rw [mat3_eq_iff]
    simp [Φ, borelContract, torusRep, diagUnit, hd 0, hd 1, hd 2]
  · rcases (isBorelMat_iff_subdiag (B.rep g).val).mp (hB g).1 with ⟨h10, h20, h21⟩
    change (Polynomial.eval₂RingHom (RingHom.id R) 1).mapMatrix (Φ g).val = _
    rw [mat3_eq_iff]
    simp [Φ, borelContract, h10, h20, h21]

/-- Every ordinary Borel representation lies on the same component as `torusRep B.diagChar`. -/
theorem sameCrystalComp_of_ordinary {G R : Type*} [Monoid G] [CommRing R]
    {B : BorelRep3 G R} (hB : IsOrdinaryRep B) :
    SameCrystalComp B.rep (torusRep B.diagChar) :=
  Relation.ReflTransGen.single (directCrystalLink_symm (directCrystalLink_of_ordinary hB))

/-- Every conjugate of an ordinary Borel representation satisfies `IsDiagConnected`. -/
theorem isDiagConnected_of_conj_ordinary {G R : Type*} [Monoid G] [CommRing R]
    (P : Matrix.GeneralLinearGroup (Fin 3) R) {B : BorelRep3 G R} (hB : IsOrdinaryRep B) :
    IsDiagConnected (conjRep P B.rep) :=
  ⟨P, B.diagChar, sameCrystalComp_conj P (sameCrystalComp_of_ordinary hB)⟩

/-- Component connectivity preserves `IsDiagConnected`. -/
theorem isDiagConnected_of_sameCrystalComp {G R : Type*} [Monoid G] [CommRing R]
    {ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin 3) R}
    (hcomp : SameCrystalComp ρ₁ ρ₂) (h1 : IsDiagConnected ρ₁) :
    IsDiagConnected ρ₂ := by
  rcases h1 with ⟨P, χ, hlink⟩
  exact ⟨P, χ, Relation.ReflTransGen.trans (sameCrystalComp_symm hcomp) hlink⟩

/-- Restricting along any homomorphism $f : H \to G$ preserves `IsDiagConnected`. -/
theorem isDiagConnected_comp {H G R : Type*} [Monoid H] [Monoid G] [CommRing R]
    (f : H →* G) {ρ : G →* Matrix.GeneralLinearGroup (Fin 3) R}
    (h : IsDiagConnected ρ) : IsDiagConnected (ρ.comp f) := by
  rcases h with ⟨P, χ, hlink⟩
  exact ⟨P, fun i ↦ (χ i).comp f, sameCrystalComp_comp f hlink⟩

/-- Every crystalline ($N = 0$) ordinary Borel representation satisfies `PotDiagRep 0 B.rep`. -/
theorem potDiagRep_of_ordinary {G R : Type*} [Group G] [CommRing R]
    {B : BorelRep3 G R} (hB : IsOrdinaryRep B) : PotDiagRep 0 B.rep := by
  refine ⟨⊤, inferInstance, smul_zero _, ?_⟩
  rw [show B.rep = conjRep 1 B.rep from (conjRep_one B.rep).symm]
  exact isDiagConnected_comp (⊤ : Subgroup G).subtype (isDiagConnected_of_conj_ordinary 1 hB)

/-- Any crystalline ($N = 0$) representation becoming conjugate to an ordinary Borel representation
over a finite-index subgroup $H \le G$ satisfies `PotDiagRep 0 ρ`. -/
theorem potDiagRep_of_finiteIndex_ordinary {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 3) R) (H : Subgroup G) [H.FiniteIndex]
    (P : Matrix.GeneralLinearGroup (Fin 3) R) (B : BorelRep3 H R) (hB : IsOrdinaryRep B)
    (hres : ρ.comp H.subtype = conjRep P B.rep) : PotDiagRep 0 ρ :=
  ⟨H, inferInstance, smul_zero _, hres ▸ isDiagConnected_of_conj_ordinary P hB⟩

/-- Component connectivity invariance of `PotDiagRep`. -/
theorem potDiagRep_of_sameCrystalComp {G R : Type*} [Group G] [CommRing R]
    {N : Matrix (Fin 3) (Fin 3) R} {ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin 3) R}
    (hcomp : SameCrystalComp ρ₁ ρ₂) (h1 : PotDiagRep N ρ₁) :
    PotDiagRep N ρ₂ := by
  rcases h1 with ⟨H, hfin, hN, hdiag⟩
  exact ⟨H, hfin, hN,
    isDiagConnected_of_sameCrystalComp (sameCrystalComp_comp H.subtype hcomp) hdiag⟩

/-- Tower transitivity of `PotDiagRep` across any finite-index subgroup $K \le G$. -/
theorem potDiagRep_subgroup_iff {G R : Type*} [Group G] [CommRing R]
    (K : Subgroup G) [K.FiniteIndex] (N : Matrix (Fin 3) (Fin 3) R)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 3) R) :
    PotDiagRep N ρ ↔ PotDiagRep ((K.index : R) • N) (ρ.comp K.subtype) := by
  constructor
  · rintro ⟨H, _, hHN, hHdiag⟩
    let L : Subgroup K := H.subgroupOf K
    have hLK_dvd : H.index ∣ L.index * K.index := by
      have hrel : L.index * K.index = (H ⊓ K).index := by
        change H.relIndex K * K.index = (H ⊓ K).index
        rw [← Subgroup.inf_relIndex_right H K]
        exact Subgroup.relIndex_mul_index inf_le_right
      rw [hrel]
      exact Subgroup.index_dvd_of_le inf_le_left
    have hLN : (L.index : R) • ((K.index : R) • N) = 0 := by
      rw [smul_smul, ← Nat.cast_mul]
      rcases hLK_dvd with ⟨q, hq⟩
      rw [hq, Nat.cast_mul, mul_comm, ← smul_smul, hHN, smul_zero]
    let incl : L →* H := ⟨⟨fun x ↦ ⟨x.1.1, Subgroup.mem_subgroupOf.mp x.2⟩, rfl⟩, fun _ _ ↦ rfl⟩
    exact ⟨L, inferInstance, hLN, isDiagConnected_comp incl hHdiag⟩
  · rintro ⟨L, hLfin, hLN, hLdiag⟩
    let H : Subgroup G := L.map K.subtype
    have hHK_le : H ≤ K := Subgroup.map_subtype_le L
    have hsub : H.subgroupOf K = L :=
      Subgroup.comap_map_eq_self_of_injective K.subtype_injective L
    have hmul_idx : L.index * K.index = H.index :=
      (congrArg (· * K.index) (congrArg Subgroup.index hsub.symm)).trans
        (Subgroup.relIndex_mul_index hHK_le)
    have hHfin : H.FiniteIndex :=
      Subgroup.finiteIndex_iff.mpr (hmul_idx ▸ mul_ne_zero hLfin.index_ne_zero K.index_ne_zero)
    have hHN : (H.index : R) • N = 0 := by
      rw [← hmul_idx, Nat.cast_mul, ← smul_smul]
      exact hLN
    let e : H →* L := ⟨⟨fun x ↦ ⟨⟨x.1, hHK_le x.2⟩, hsub ▸ x.2⟩, rfl⟩, fun _ _ ↦ rfl⟩
    exact ⟨H, hHfin, hHN, isDiagConnected_comp e hLdiag⟩

end ComponentConnectivityAndPotDiag

/-! ### 6. Sharpness and obstruction theorems -/

section SharpnessAndObstructions

/-- Non-Borel lower-unipotent root element $I_3 + E_{10} \in \mathrm{GL}_3(\mathbb{Q})$. -/
def irregularSubdiag : Matrix.GeneralLinearGroup (Fin 3) ℚ where
  val := Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]]
  inv := Matrix.of ![![1, 0, 0], ![-1, 1, 0], ![0, 0, 1]]
  val_inv := by
    rw [mat3_eq_iff]
    norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by
    rw [mat3_eq_iff]
    norm_num [Matrix.mul_apply, Fin.sum_univ_three]

/-- **Obstruction 1 (Irregular repeated Hodge–Tate weights $\lambda_1 = \lambda_2$)**:
repeating weights drops flag dimension from $3$ to $2$, strictly drops `framedCryDim` for all
$d \ge 1$, and breaks Borel flag uniqueness via `irregularSubdiag`. -/
theorem obstruction_irregular_repeated_weights :
    inversionsCount (![2, 2, 0] : Fin 3 → ℤ) = 2 ∧
      (∀ d : ℕ, 1 ≤ d →
        framedCryDim d (![2, 2, 0] : Fin 3 → ℤ) < framedCryDim d (![3, 2, 0] : Fin 3 → ℤ)) ∧
      irregularSubdiag ∉ borelSubgroup ℚ ∧
      irregularSubdiag.val * Matrix.diagonal (![(2 : ℚ), 2, 3]) =
        Matrix.diagonal (![(2 : ℚ), 2, 3]) * irregularSubdiag.val := by
  have hinv2 : inversionsCount (![2, 2, 0] : Fin 3 → ℤ) = 2 := by decide
  have hreg320 : IsRegularWeight (![3, 2, 0] : Fin 3 → ℤ) := ⟨by decide, by decide⟩
  refine ⟨hinv2, fun d hd ↦ ?_, fun hb ↦ ?_,
    (mat3_eq_iff _ _).mpr (by norm_num [irregularSubdiag, Matrix.mul_apply, Fin.sum_univ_three])⟩
  · rw [framedCryDim_regular d hreg320, framedCryDim, hinv2]
    omega
  · have hbad : (1 : ℚ) = 0 := ((isBorelMat_iff_subdiag irregularSubdiag.val).mp hb).1
    norm_num at hbad

/-- **Obstruction 2 (Fontaine–Laffaille bound failure at $\ell = 3$ and boundary $\ell - 1$)**:
no regular weight triple satisfies $\lambda_1 - \lambda_3 \le 3 - 2$ at $\ell = 3$, and $(4, 2, 0)$
of spread $5 - 1 = 4$ violates `IsFontaineRange 5`. -/
theorem obstruction_fontaine_bound_sharp :
    (∀ w : Fin 3 → ℤ, IsRegularWeight w → ¬ (w 0 - w 2 ≤ (3 : ℤ) - 2)) ∧
      ((![2, 1, 0] : Fin 3 → ℤ) 0 - (![2, 1, 0] : Fin 3 → ℤ) 2 = (3 : ℤ) - 1) ∧
      IsRegularWeight (![4, 2, 0] : Fin 3 → ℤ) ∧
      ¬ IsFontaineRange 5 (![4, 2, 0] : Fin 3 → ℤ) := by
  refine ⟨fun w hw hle ↦ ?_, by decide, ⟨by decide, by decide⟩, fun h5 ↦ ?_⟩
  · have h01 : w 1 < w 0 := hw.1
    have h12 : w 2 < w 1 := hw.2
    omega
  · have hbad : (4 : ℤ) - 0 ≤ (5 : ℤ) - 2 := h5.2.2
    omega

/-- **Obstruction 3 (Non-abelian $U_3$ Heisenberg commutator vs abelian $U_2$ and linear scaling
failure)**: rank-$2$ unipotents commute, whereas $[E_{01}, E_{12}] = E_{02} \neq 0$,
`unipotentSubgroup R` is non-abelian, and uniform linear scaling fails mod $5$. -/
theorem obstruction_heisenberg_nonabelian {R : Type*} [CommRing R] [Nontrivial R] :
    (∀ x y : R,
      (1 + Matrix.single (0 : Fin 2) (1 : Fin 2) x) *
          (1 + Matrix.single (0 : Fin 2) (1 : Fin 2) y) =
        (1 + Matrix.single (0 : Fin 2) (1 : Fin 2) y) *
          (1 + Matrix.single (0 : Fin 2) (1 : Fin 2) x)) ∧
      Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : R) *
          Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : R) -
        Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : R) *
          Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : R) =
          Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : R) ∧
      (∃ u v : unipotentSubgroup R, u * v ≠ v * u) ∧
      unipMat (2 * (1 : ZMod 5)) (2 * 1) (2 * 0) * unipMat (2 * 1) (2 * 1) (2 * 0) ≠
        unipMat (2 * (1 + 1)) (2 * (1 + 1)) (2 * (0 + 0 + 1 * 1)) := by
  refine ⟨fun x y ↦ ?_, (mat3_eq_iff _ _).mpr (by simp), ?_,
    fun hbad ↦ absurd (congrFun (congrFun hbad 0) 2) (by decide)⟩
  · ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨⟨rootE12 1, unipUnit_mem_unipotent 1 0 0⟩,
      ⟨rootE23 1, unipUnit_mem_unipotent 0 1 0⟩, fun hcomm ↦ ?_⟩
    have hval : (rootE12 (1 : R) * rootE23 1).val = (rootE23 (1 : R) * rootE12 1).val :=
      congrArg (fun x : unipotentSubgroup R ↦ x.1.val) hcomm
    have h02 := congrFun (congrFun hval 0) 2
    simp [rootE12, rootE23, unipUnit, unipMat, Matrix.mul_apply, Fin.sum_univ_three] at h02

/-- Ramified Steinberg unipotent inertia representation $n \mapsto I_3 + n E_{01}$. -/
def steinbergRepRat : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 3) ℚ where
  toFun n := unipUnit (Int.cast (Multiplicative.toAdd n)) 0 0
  map_one' := by
    change unipUnit (Int.cast 0) 0 0 = 1
    rw [Int.cast_zero, unipUnit_zero]
  map_mul' a b := by
    change unipUnit (Int.cast (Multiplicative.toAdd a + Multiplicative.toAdd b)) 0 0 = _
    rw [Int.cast_add, unipUnit_mul]
    exact unipUnit_congr rfl (by ring) (by ring)

/-- Ground evaluation of `steinbergRepRat` and `steinbergPathRat` on unipotent shifts and series. -/
theorem steinberg_ground_eval :
    (steinbergRepRat (Multiplicative.ofAdd 2)).val 0 1 = 2 ∧
      (steinbergRepRat (Multiplicative.ofAdd 3)).val 0 1 = 3 ∧
      PowerSeries.constantCoeff (steinbergPathRat.unipSeries 2) = 2 :=
  ⟨by norm_num [steinbergRepRat, unipUnit, unipMat],
    by norm_num [steinbergRepRat, unipUnit, unipMat], by simp [steinbergPathRat]⟩

/-- **Obstruction 4a**: any representation over $\mathbb{Q}$ with nonzero monodromy $N \neq 0$
fails `PotDiagRep N ρ` across every finite-index subgroup. -/
theorem not_potDiagRep_of_nonzero_monodromy {G : Type*} [Group G]
    {N : Matrix (Fin 3) (Fin 3) ℚ} (hN : N ≠ 0)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 3) ℚ) :
    ¬ PotDiagRep N ρ := by
  rintro ⟨H, hHfin, hHN, _⟩
  exact hN ((smul_eq_zero.mp hHN).resolve_left (Nat.cast_ne_zero.mpr hHfin.index_ne_zero))

/-- **Obstruction 4b (Ramified Steinberg representation fails diagonalizability over every
finite-index subgroup)**: `steinbergPathRat` is non-regular, `PotDiagRep` fails, and
`steinbergRepRat|_H` never diagonalizes over any finite-index subgroup $H \le \mathbb{Z}$. -/
theorem obstruction_steinberg_never_diagonalizes :
    ¬ IsRegularPath steinbergPathRat ∧
      ¬ PotDiagRep steinbergPathRat.monodromyMat steinbergRepRat ∧
      (∀ (H : Subgroup (Multiplicative ℤ)), H.FiniteIndex →
        ∀ (P : Matrix.GeneralLinearGroup (Fin 3) ℚ) (χ : Fin 3 → (H →* ℚˣ)),
          steinbergRepRat.comp H.subtype ≠ conjRep P (torusRep χ)) := by
  have hpow_eq : ∀ m : ℕ, (Multiplicative.ofAdd (1 : ℤ)) ^ m = Multiplicative.ofAdd (m : ℤ) := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih => simp [pow_succ, ih, ← ofAdd_add]
  refine ⟨?_, not_potDiagRep_of_nonzero_monodromy ?_ steinbergRepRat, ?_⟩
  · intro hreg
    have h01 : (1 : ℚ) = 0 := by simpa [steinbergPathRat] using congrFun (congrFun hreg.1 0) 1
    norm_num at h01
  · intro h0
    have h01 : (1 : ℚ) = 0 := by simpa [steinbergPathRat] using congrFun (congrFun h0 0) 1
    norm_num at h01
  · intro H hHfin P χ heq
    obtain ⟨n, hn_pos, _, hn_mem⟩ :=
      Subgroup.exists_pow_mem_of_index_ne_zero hHfin.index_ne_zero (Multiplicative.ofAdd (1 : ℤ))
    rw [hpow_eq n] at hn_mem
    let h : H := ⟨Multiplicative.ofAdd (n : ℤ), hn_mem⟩
    have hint : (steinbergRepRat h.1).val * P.val = P.val * (torusRep χ h).val := by
      have hm := conjRep_mul_right P (torusRep χ) h
      rw [← DFunLike.congr_fun heq h] at hm
      exact hm
    let S : Matrix (Fin 3) (Fin 3) ℚ := (steinbergRepRat h.1).val - 1
    let D : Matrix (Fin 3) (Fin 3) ℚ := (torusRep χ h).val - 1
    have hSP : S * P.val = P.val * D := by
      rw [show S * P.val = (steinbergRepRat h.1).val * P.val - P.val by rw [sub_mul, one_mul],
        hint, mul_sub, mul_one]
    have hS2 : S * S = 0 := (mat3_eq_iff _ _).mpr
      (by simp [S, steinbergRepRat, unipUnit, unipMat, Matrix.mul_apply, Fin.sum_univ_three])
    have hPD2 : P.val * (D * D) = 0 := by
      rw [← mul_assoc, ← hSP, mul_assoc, ← hSP, ← mul_assoc, hS2, zero_mul]
    have hD2 : D * D = 0 := by
      rw [← one_mul (D * D), ← P.inv_val, mul_assoc, hPD2, mul_zero]
    have hD_zero : D = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hdiag2 := congrFun (congrFun hD2 i) i
        have hsq : D i i * D i i = 0 := by
          rcases i with ⟨k, hk⟩
          match k with
          | 0 | 1 | 2 => simpa [D, torusRep, diagUnit, Matrix.mul_apply, Fin.sum_univ_three]
              using hdiag2
          | _ + 3 => exact absurd hk (by omega)
        exact mul_self_eq_zero.mp hsq
      · simp [D, torusRep, diagUnit, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hS_zero : S = 0 := by
      rw [show S = (S * P.val) * P.inv by rw [mul_assoc, P.val_inv, mul_one],
        hSP, hD_zero, mul_zero, zero_mul]
    have hn_zero : (n : ℚ) = 0 := by
      simpa [S, steinbergRepRat, h, unipUnit, unipMat] using congrFun (congrFun hS_zero 0) 1
    exact (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn_pos)) hn_zero

end SharpnessAndObstructions

end NumberTheory.GaloisDeformation.ConnectCrystalG3

end
