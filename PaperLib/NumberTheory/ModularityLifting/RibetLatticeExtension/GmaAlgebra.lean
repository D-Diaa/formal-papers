module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Generalized Matrix Algebras, Cayley–Hamilton Identities, and Pseudorepresentations

Under standard Lean axioms, this module develops the foundational ring and algebra structure of
two-block and multi-block generalized matrix algebras (GMAs) together with their characteristic-free
two-dimensional pseudorepresentations following Bellaïche and Chenevier (*Astérisque* 324, Ch. 1,
§1.2–1.3):

1. **Two-Block Generalized Matrix Algebras (`GmaPairing`, `GmaTwoBlock`)**:
   Over a commutative ring $R$ and $R$-modules $B, C$, `GmaPairing R B C` bundles an $R$-bilinear
   pairing `mulBC : B →ₗ[R] C →ₗ[R] R` satisfying mixed associativity on $B$ and on $C$
   (`assoc_B`, `assoc_C`). We prove cross-symmetry `GmaPairing.mulBC_mul_swap`, construct `Ring`
   and `Algebra R` instances on `GmaTwoBlock P`, establish the $R$-algebra isomorphism
   `GmaTwoBlock.standardAlgEquiv` with $M_2(R)$, and define orthogonal idempotents and elementary
   upper/lower GMA units (`GmaTwoBlock.upperUnit`, `GmaTwoBlock.lowerUnit`) with exact conjugation
   formulas (`conj_upperUnit_b`, `conj_lowerUnit_c_of_b_zero`).
2. **Trace, Determinant, Cayley–Hamilton, and 2D Pseudorepresentations (`PseudoRepTwoDim`)**:
   We define `gmaTrace`, `gmaDet`, and `gmaAdjugate`, prove `gmaTrace_mul_comm`, `gmaDet_mul`,
   `isUnit_iff_isUnit_gmaDet`, the Cayley–Hamilton theorem `gma_cayley_hamilton`, the polarization
   identity `gmaDet_add_polar`, and the three-variable characteristic-free Cayley–Hamilton trace
   identity `gmaTrace_cayley_hamilton_three`, packaging them into `PseudoRepTwoDim` on both
   `GmaTwoBlock P` and the split diagonal algebra $R \times R$.
3. **Multi-Block Generalized Matrix Algebras (`MultiBlockGmaPairing`, `MultiBlockGma`)**:
   We formalize $r$-block GMAs (`Fin r`) of type $(1, \dots, 1)$ with `Ring` and `Algebra R`
   structures, complete systems of orthogonal idempotents (`MultiBlockGma.idem`), central trace
   `multiGmaTrace`, off-diagonal multiplication expansion `multiGma_mul_entry_offDiag`, standard
   $r \times r$ and upper-triangular Heisenberg multi-block GMA realizations, and concrete
   polarization and non-commutativity witnesses over $\mathbb{Q}$.

## References

* J. Bellaïche and G. Chenevier (2009), *Families of Galois representations and Selmer groups*,
  Astérisque 324, Chapter 1 (§1.2–1.3, Definition 1.3.1, Proposition 1.3.2, Lemma 1.3.3).
* E. Urban (2001), *Selmer groups and the Eisenstein–Klingen ideal*, Duke Math. J. 106, 485–525.
* K. A. Ribet (1976), *A modular construction of unramified $p$-extensions of
  $\mathbb{Q}(\mu_p)$*, Invent. Math. 34, 151–162.
-/

@[expose] public section

namespace ModularityLifting.RibetLattice.GmaAlgebra

/-! ### 1. Two-block generalized matrix algebras -/

/-- A two-block generalized matrix algebra pairing over $R$ between off-diagonal $R$-modules $B$
and $C$ (Bellaïche–Chenevier, *Astérisque* 324, §1.3.1), consisting of an $R$-bilinear map
$B \times C \to R$ satisfying mixed associativity on $B$ and on $C$. -/
structure GmaPairing (R B C : Type*) [CommRing R] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] where
  /-- The off-diagonal $R$-bilinear multiplication pairing $B \to C \to R$. -/
  mulBC : B →ₗ[R] C →ₗ[R] R
  /-- Mixed associativity $(b_1 c) \cdot b_2 = (b_2 c) \cdot b_1$ in $B$. -/
  assoc_B : ∀ (b₁ b₂ : B) (c : C), (mulBC b₁ c) • b₂ = (mulBC b₂ c) • b₁
  /-- Mixed associativity $(b c_1) \cdot c_2 = (b c_2) \cdot c_1$ in $C$. -/
  assoc_C : ∀ (b : B) (c₁ c₂ : C), (mulBC b c₁) • c₂ = (mulBC b c₂) • c₁

/-- The standard $2 \times 2$ matrix pairing with $B = R$, $C = R$, and ring multiplication. -/
def GmaPairing.standard (R : Type*) [CommRing R] : GmaPairing R R R where
  mulBC := LinearMap.mul R R
  assoc_B b₁ b₂ c := by
    simp only [LinearMap.mul_apply', smul_eq_mul]
    ring
  assoc_C b c₁ c₂ := by
    simp only [LinearMap.mul_apply', smul_eq_mul]
    ring

/-- The split zero GMA pairing on arbitrary $R$-modules $B$ and $C$ with vanishing pairing. -/
def GmaPairing.zero (R B C : Type*) [CommRing R] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] : GmaPairing R B C where
  mulBC := 0
  assoc_B _ _ _ := by simp
  assoc_C _ _ _ := by simp

section TwoBlockGma

variable {R B C : Type*} [CommRing R] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- Bellaïche–Chenevier cross-symmetry (*Astérisque* 324, Lemma 1.3.3): products of paired elements
commute under swapping the $C$-arguments. -/
theorem GmaPairing.mulBC_mul_swap (P : GmaPairing R B C) (b₁ b₂ : B) (c₁ c₂ : C) :
    P.mulBC b₁ c₂ * P.mulBC b₂ c₁ = P.mulBC b₁ c₁ * P.mulBC b₂ c₂ := by
  calc
    P.mulBC b₁ c₂ * P.mulBC b₂ c₁
      = P.mulBC ((P.mulBC b₁ c₂) • b₂) c₁ := by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = P.mulBC ((P.mulBC b₂ c₂) • b₁) c₁ := by
          rw [P.assoc_B b₁ b₂ c₂]
    _ = P.mulBC b₂ c₂ * P.mulBC b₁ c₁ := by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = P.mulBC b₁ c₁ * P.mulBC b₂ c₂ := mul_comm _ _

@[simp]
theorem GmaPairing.standard_mulBC_apply (r s : R) :
    (GmaPairing.standard R).mulBC r s = r * s := rfl

@[simp]
theorem GmaPairing.zero_mulBC_apply (b : B) (c : C) :
    (GmaPairing.zero R B C).mulBC b c = 0 := rfl

/-- Carrier of the two-block generalized matrix algebra $\bigl(\begin{smallmatrix} R & B \\ C & R
\end{smallmatrix}\bigr)$ attached to `P : GmaPairing R B C`. -/
@[ext]
structure GmaTwoBlock (P : GmaPairing R B C) where
  /-- Upper-left $(1,1)$ entry in $R$. -/
  a : R
  /-- Upper-right $(1,2)$ entry in $B$. -/
  b : B
  /-- Lower-left $(2,1)$ entry in $C$. -/
  c : C
  /-- Lower-right $(2,2)$ entry in $R$. -/
  d : R

namespace GmaTwoBlock

variable {P : GmaPairing R B C}

instance : Zero (GmaTwoBlock P) := ⟨⟨0, 0, 0, 0⟩⟩

instance : One (GmaTwoBlock P) := ⟨⟨1, 0, 0, 1⟩⟩

instance : Add (GmaTwoBlock P) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩

instance : Neg (GmaTwoBlock P) := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩

instance : Sub (GmaTwoBlock P) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩

instance : SMul ℕ (GmaTwoBlock P) := ⟨fun n x => ⟨n • x.a, n • x.b, n • x.c, n • x.d⟩⟩

instance : SMul ℤ (GmaTwoBlock P) := ⟨fun z x => ⟨z • x.a, z • x.b, z • x.c, z • x.d⟩⟩

instance : SMul R (GmaTwoBlock P) := ⟨fun r x => ⟨r * x.a, r • x.b, r • x.c, r * x.d⟩⟩

instance : Mul (GmaTwoBlock P) :=
  ⟨fun x y =>
    { a := x.a * y.a + P.mulBC x.b y.c
      b := x.a • y.b + y.d • x.b
      c := y.a • x.c + x.d • y.c
      d := P.mulBC y.b x.c + x.d * y.d }⟩

@[simp] theorem zero_a : (0 : GmaTwoBlock P).a = 0 := rfl

@[simp] theorem zero_b : (0 : GmaTwoBlock P).b = 0 := rfl

@[simp] theorem zero_c : (0 : GmaTwoBlock P).c = 0 := rfl

@[simp] theorem zero_d : (0 : GmaTwoBlock P).d = 0 := rfl

@[simp] theorem one_a : (1 : GmaTwoBlock P).a = 1 := rfl

@[simp] theorem one_b : (1 : GmaTwoBlock P).b = 0 := rfl

@[simp] theorem one_c : (1 : GmaTwoBlock P).c = 0 := rfl

@[simp] theorem one_d : (1 : GmaTwoBlock P).d = 1 := rfl

@[simp] theorem add_a (x y : GmaTwoBlock P) : (x + y).a = x.a + y.a := rfl

@[simp] theorem add_b (x y : GmaTwoBlock P) : (x + y).b = x.b + y.b := rfl

@[simp] theorem add_c (x y : GmaTwoBlock P) : (x + y).c = x.c + y.c := rfl

@[simp] theorem add_d (x y : GmaTwoBlock P) : (x + y).d = x.d + y.d := rfl

@[simp] theorem neg_a (x : GmaTwoBlock P) : (-x).a = -x.a := rfl

@[simp] theorem neg_b (x : GmaTwoBlock P) : (-x).b = -x.b := rfl

@[simp] theorem neg_c (x : GmaTwoBlock P) : (-x).c = -x.c := rfl

@[simp] theorem neg_d (x : GmaTwoBlock P) : (-x).d = -x.d := rfl

@[simp] theorem sub_a (x y : GmaTwoBlock P) : (x - y).a = x.a - y.a := rfl

@[simp] theorem sub_b (x y : GmaTwoBlock P) : (x - y).b = x.b - y.b := rfl

@[simp] theorem sub_c (x y : GmaTwoBlock P) : (x - y).c = x.c - y.c := rfl

@[simp] theorem sub_d (x y : GmaTwoBlock P) : (x - y).d = x.d - y.d := rfl

@[simp] theorem smul_a (r : R) (x : GmaTwoBlock P) : (r • x).a = r * x.a := rfl

@[simp] theorem smul_b (r : R) (x : GmaTwoBlock P) : (r • x).b = r • x.b := rfl

@[simp] theorem smul_c (r : R) (x : GmaTwoBlock P) : (r • x).c = r • x.c := rfl

@[simp] theorem smul_d (r : R) (x : GmaTwoBlock P) : (r • x).d = r * x.d := rfl

@[simp] theorem mul_a (x y : GmaTwoBlock P) : (x * y).a = x.a * y.a + P.mulBC x.b y.c := rfl

@[simp] theorem mul_b (x y : GmaTwoBlock P) : (x * y).b = x.a • y.b + y.d • x.b := rfl

@[simp] theorem mul_c (x y : GmaTwoBlock P) : (x * y).c = y.a • x.c + x.d • y.c := rfl

@[simp] theorem mul_d (x y : GmaTwoBlock P) : (x * y).d = P.mulBC y.b x.c + x.d * y.d := rfl

instance : AddCommGroup (GmaTwoBlock P) :=
  Function.Injective.addCommGroup
    (fun x : GmaTwoBlock P => (x.a, x.b, x.c, x.d))
    (by
      rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
      simp only [Prod.mk.injEq] at h
      rw [h.1, h.2.1, h.2.2.1, h.2.2.2])
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Ring (GmaTwoBlock P) where
  left_distrib x y z := by
    refine GmaTwoBlock.ext ?_ ?_ ?_ ?_
    · simp only [mul_a, add_a, add_c, map_add]
      ring
    · simp only [mul_b, add_b, add_d, smul_add, add_smul]
      abel
    · simp only [mul_c, add_a, add_c, add_smul, smul_add]
      abel
    · simp only [mul_d, add_b, add_d, map_add, LinearMap.add_apply]
      ring
  right_distrib x y z := by
    refine GmaTwoBlock.ext ?_ ?_ ?_ ?_
    · simp only [mul_a, add_a, add_b, map_add, LinearMap.add_apply]
      ring
    · simp only [mul_b, add_a, add_b, add_smul, smul_add]
      abel
    · simp only [mul_c, add_c, add_d, smul_add, add_smul]
      abel
    · simp only [mul_d, add_c, add_d, map_add]
      ring
  zero_mul _ := GmaTwoBlock.ext (by simp) (by simp) (by simp) (by simp)
  mul_zero _ := GmaTwoBlock.ext (by simp) (by simp) (by simp) (by simp)
  mul_assoc x y z := by
    refine GmaTwoBlock.ext ?_ ?_ ?_ ?_
    · simp only [mul_a, mul_b, mul_c, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      ring
    · simp only [mul_b, mul_a, mul_d, add_smul, smul_add, smul_smul]
      rw [P.assoc_B x.b z.b y.c, mul_comm z.d x.a, mul_comm z.d y.d]
      abel
    · simp only [mul_c, mul_a, mul_d, add_smul, smul_add, smul_smul]
      rw [P.assoc_C y.b x.c z.c, mul_comm z.a y.a, mul_comm z.a x.d]
      abel
    · simp only [mul_d, mul_b, mul_c, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      ring
  one_mul _ := GmaTwoBlock.ext (by simp) (by simp) (by simp) (by simp)
  mul_one _ := GmaTwoBlock.ext (by simp) (by simp) (by simp) (by simp)

instance : Algebra R (GmaTwoBlock P) where
  algebraMap :=
    { toFun := fun r => ⟨r, 0, 0, r⟩
      map_one' := rfl
      map_mul' := fun _ _ => GmaTwoBlock.ext (by simp) (by simp) (by simp) (by simp)
      map_zero' := rfl
      map_add' := fun _ _ => GmaTwoBlock.ext rfl (by simp) (by simp) rfl }
  commutes' _ _ := GmaTwoBlock.ext (by simp [mul_comm]) (by simp) (by simp) (by simp [mul_comm])
  smul_def' _ _ := GmaTwoBlock.ext (by simp) (by simp) (by simp) (by simp)

@[simp] theorem algebraMap_a (r : R) : (algebraMap R (GmaTwoBlock P) r).a = r := rfl

@[simp] theorem algebraMap_b (r : R) : (algebraMap R (GmaTwoBlock P) r).b = 0 := rfl

@[simp] theorem algebraMap_c (r : R) : (algebraMap R (GmaTwoBlock P) r).c = 0 := rfl

@[simp] theorem algebraMap_d (r : R) : (algebraMap R (GmaTwoBlock P) r).d = r := rfl

/-- First diagonal idempotent $e_1 = (1, 0, 0, 0)$ in `GmaTwoBlock P`. -/
def idemFirst (P : GmaPairing R B C) : GmaTwoBlock P := ⟨1, 0, 0, 0⟩

/-- Second diagonal idempotent $e_2 = (0, 0, 0, 1)$ in `GmaTwoBlock P`. -/
def idemSecond (P : GmaPairing R B C) : GmaTwoBlock P := ⟨0, 0, 0, 1⟩

/-- Diagonal element $(a, 0, 0, d)$ in `GmaTwoBlock P`. -/
def diagonal (P : GmaPairing R B C) (a d : R) : GmaTwoBlock P := ⟨a, 0, 0, d⟩

@[simp] theorem idemFirst_a (P : GmaPairing R B C) : (idemFirst P).a = 1 := rfl

@[simp] theorem idemFirst_b (P : GmaPairing R B C) : (idemFirst P).b = 0 := rfl

@[simp] theorem idemFirst_c (P : GmaPairing R B C) : (idemFirst P).c = 0 := rfl

@[simp] theorem idemFirst_d (P : GmaPairing R B C) : (idemFirst P).d = 0 := rfl

@[simp] theorem idemSecond_a (P : GmaPairing R B C) : (idemSecond P).a = 0 := rfl

@[simp] theorem idemSecond_b (P : GmaPairing R B C) : (idemSecond P).b = 0 := rfl

@[simp] theorem idemSecond_c (P : GmaPairing R B C) : (idemSecond P).c = 0 := rfl

@[simp] theorem idemSecond_d (P : GmaPairing R B C) : (idemSecond P).d = 1 := rfl

@[simp]
theorem idemFirst_mul_self (P : GmaPairing R B C) :
    idemFirst P * idemFirst P = idemFirst P :=
  GmaTwoBlock.ext (by simp) (by simp) (by simp) (by simp)

@[simp]
theorem idemSecond_mul_self (P : GmaPairing R B C) :
    idemSecond P * idemSecond P = idemSecond P :=
  GmaTwoBlock.ext (by simp) (by simp) (by simp) (by simp)

@[simp]
theorem idemFirst_mul_idemSecond (P : GmaPairing R B C) :
    idemFirst P * idemSecond P = 0 :=
  GmaTwoBlock.ext (by simp) (by simp) (by simp) (by simp)

@[simp]
theorem idemFirst_add_idemSecond (P : GmaPairing R B C) :
    idemFirst P + idemSecond P = 1 :=
  GmaTwoBlock.ext (by simp) (by simp) (by simp) (by simp)

@[simp]
theorem diagonal_mul_diagonal (P : GmaPairing R B C) (a₁ d₁ a₂ d₂ : R) :
    diagonal P a₁ d₁ * diagonal P a₂ d₂ = diagonal P (a₁ * a₂) (d₁ * d₂) :=
  GmaTwoBlock.ext (by simp [diagonal]) (by simp [diagonal])
    (by simp [diagonal]) (by simp [diagonal])

/-- Elementary upper-triangular unit $(1, x, 0, 1)$ in `(GmaTwoBlock P)ˣ`. -/
def upperUnit (P : GmaPairing R B C) (x : B) : (GmaTwoBlock P)ˣ where
  val := ⟨1, x, 0, 1⟩
  inv := ⟨1, -x, 0, 1⟩
  val_inv := GmaTwoBlock.ext (by simp) (by simp) (by simp) (by simp)
  inv_val := GmaTwoBlock.ext (by simp) (by simp) (by simp) (by simp)

/-- Elementary lower-triangular unit $(1, 0, y, 1)$ in `(GmaTwoBlock P)ˣ`. -/
def lowerUnit (P : GmaPairing R B C) (y : C) : (GmaTwoBlock P)ˣ where
  val := ⟨1, 0, y, 1⟩
  inv := ⟨1, 0, -y, 1⟩
  val_inv := GmaTwoBlock.ext (by simp) (by simp) (by simp) (by simp)
  inv_val := GmaTwoBlock.ext (by simp) (by simp) (by simp) (by simp)

@[simp] theorem coe_upperUnit_a (P : GmaPairing R B C) (x : B) :
    (upperUnit P x : GmaTwoBlock P).a = 1 := rfl

@[simp] theorem coe_upperUnit_b (P : GmaPairing R B C) (x : B) :
    (upperUnit P x : GmaTwoBlock P).b = x := rfl

@[simp] theorem coe_upperUnit_c (P : GmaPairing R B C) (x : B) :
    (upperUnit P x : GmaTwoBlock P).c = 0 := rfl

@[simp] theorem coe_upperUnit_d (P : GmaPairing R B C) (x : B) :
    (upperUnit P x : GmaTwoBlock P).d = 1 := rfl

@[simp] theorem coe_lowerUnit_a (P : GmaPairing R B C) (y : C) :
    (lowerUnit P y : GmaTwoBlock P).a = 1 := rfl

@[simp] theorem coe_lowerUnit_b (P : GmaPairing R B C) (y : C) :
    (lowerUnit P y : GmaTwoBlock P).b = 0 := rfl

@[simp] theorem coe_lowerUnit_c (P : GmaPairing R B C) (y : C) :
    (lowerUnit P y : GmaTwoBlock P).c = y := rfl

@[simp] theorem coe_lowerUnit_d (P : GmaPairing R B C) (y : C) :
    (lowerUnit P y : GmaTwoBlock P).d = 1 := rfl

/-- Canonical $R$-algebra isomorphism identifying `GmaTwoBlock (GmaPairing.standard R)` with the
full matrix algebra `Matrix (Fin 2) (Fin 2) R`. -/
def standardAlgEquiv (R' : Type*) [CommRing R'] :
    GmaTwoBlock (GmaPairing.standard R') ≃ₐ[R'] Matrix (Fin 2) (Fin 2) R' where
  toFun x := Matrix.of fun i j =>
    if i = 0 then (if j = 0 then x.a else x.b) else (if j = 0 then x.c else x.d)
  invFun M := ⟨M 0 0, M 0 1, M 1 0, M 1 1⟩
  left_inv _ := GmaTwoBlock.ext rfl rfl rfl rfl
  right_inv M := by
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl
  map_mul' x y := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  map_add' x y := by
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl
  commutes' r := by
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl

@[simp]
theorem standardAlgEquiv_apply_00 (x : GmaTwoBlock (GmaPairing.standard R)) :
    standardAlgEquiv R x 0 0 = x.a := rfl

end GmaTwoBlock

/-- Conjugation of a GMA unit representation `ρ` by an element `w : (GmaTwoBlock P)ˣ`. -/
def conjGmaRep {P : GmaPairing R B C} {G : Type*} [Group G]
    (ρ : G →* (GmaTwoBlock P)ˣ) (w : (GmaTwoBlock P)ˣ) : G →* (GmaTwoBlock P)ˣ where
  toFun g := w * ρ g * w⁻¹
  map_one' := by simp
  map_mul' g h := by
    calc
      w * ρ (g * h) * w⁻¹ = w * (ρ g * ρ h) * w⁻¹ := by rw [map_mul]
      _ = w * ρ g * (w⁻¹ * w) * ρ h * w⁻¹ := by simp [mul_assoc]
      _ = (w * ρ g * w⁻¹) * (w * ρ h * w⁻¹) := by simp [mul_assoc]

@[simp]
theorem conjGmaRep_apply_val {P : GmaPairing R B C} {G : Type*} [Group G]
    (ρ : G →* (GmaTwoBlock P)ˣ) (w : (GmaTwoBlock P)ˣ) (g : G) :
    (conjGmaRep ρ w g).1 = (w : GmaTwoBlock P) * (ρ g).1 * ↑w⁻¹ := rfl

/-- Exact $(1,1)$ coordinate formula under conjugation by `GmaTwoBlock.upperUnit P x`. -/
theorem conj_upperUnit_a (P : GmaPairing R B C) (x : B) (m : GmaTwoBlock P) :
    ((GmaTwoBlock.upperUnit P x : GmaTwoBlock P) * m *
      ↑(GmaTwoBlock.upperUnit P x)⁻¹).a = m.a + P.mulBC x m.c := by
  simp [GmaTwoBlock.upperUnit, Units.inv_mk]

/-- Exact $(1,2)$ coordinate formula under conjugation by `GmaTwoBlock.upperUnit P x`. -/
theorem conj_upperUnit_b (P : GmaPairing R B C) (x : B) (m : GmaTwoBlock P) :
    ((GmaTwoBlock.upperUnit P x : GmaTwoBlock P) * m *
      ↑(GmaTwoBlock.upperUnit P x)⁻¹).b =
      m.b - (m.a - m.d + P.mulBC x m.c) • x := by
  simp only [GmaTwoBlock.upperUnit, Units.inv_mk, GmaTwoBlock.mul_a, GmaTwoBlock.mul_b, one_mul,
    one_smul, smul_neg, add_smul, sub_smul]
  abel

/-- Exact $(2,2)$ coordinate formula under conjugation by `GmaTwoBlock.upperUnit P x`. -/
theorem conj_upperUnit_d (P : GmaPairing R B C) (x : B) (m : GmaTwoBlock P) :
    ((GmaTwoBlock.upperUnit P x : GmaTwoBlock P) * m *
      ↑(GmaTwoBlock.upperUnit P x)⁻¹).d = m.d - P.mulBC x m.c := by
  simp [GmaTwoBlock.upperUnit, Units.inv_mk, sub_eq_add_neg, add_comm]

/-- Exact $(1,2)$ coordinate formula under conjugation by `GmaTwoBlock.lowerUnit P y`. -/
theorem conj_lowerUnit_b (P : GmaPairing R B C) (y : C) (m : GmaTwoBlock P) :
    ((GmaTwoBlock.lowerUnit P y : GmaTwoBlock P) * m *
      ↑(GmaTwoBlock.lowerUnit P y)⁻¹).b = m.b := by
  simp [GmaTwoBlock.lowerUnit, Units.inv_mk]

/-- Exact $(2,1)$ coordinate formula under conjugation by `GmaTwoBlock.lowerUnit P y` when
`m.b = 0`. -/
theorem conj_lowerUnit_c_of_b_zero (P : GmaPairing R B C) (y : C) (m : GmaTwoBlock P)
    (hb : m.b = 0) :
    ((GmaTwoBlock.lowerUnit P y : GmaTwoBlock P) * m *
      ↑(GmaTwoBlock.lowerUnit P y)⁻¹).c =
      m.c + (m.a - m.d) • y := by
  simp only [GmaTwoBlock.lowerUnit, Units.inv_mk, GmaTwoBlock.mul_c, GmaTwoBlock.mul_d, hb,
    map_zero, LinearMap.zero_apply, zero_add, one_mul, one_smul, smul_neg, sub_smul]
  abel

/-! ### 2. GMA trace, determinant, Cayley–Hamilton, and 2D pseudorepresentations -/

/-- $R$-linear trace functional $T(x) = a + d$ on `GmaTwoBlock P`
(Bellaïche–Chenevier, *Astérisque* 324, Proposition 1.3.2). -/
def gmaTrace (P : GmaPairing R B C) : GmaTwoBlock P →ₗ[R] R where
  toFun x := x.a + x.d
  map_add' x y := by
    simp only [GmaTwoBlock.add_a, GmaTwoBlock.add_d]
    ring
  map_smul' r x := by
    simp only [GmaTwoBlock.smul_a, GmaTwoBlock.smul_d, RingHom.id_apply, smul_eq_mul]
    ring

@[simp]
theorem gmaTrace_apply (P : GmaPairing R B C) (x : GmaTwoBlock P) :
    gmaTrace P x = x.a + x.d := rfl

theorem gmaTrace_one (P : GmaPairing R B C) : gmaTrace P 1 = 2 := by
  simp [one_add_one_eq_two]

/-- Symmetry (central trace property) of `gmaTrace`: $T(xy) = T(yx)$. -/
theorem gmaTrace_mul_comm (P : GmaPairing R B C) (x y : GmaTwoBlock P) :
    gmaTrace P (x * y) = gmaTrace P (y * x) := by
  simp only [gmaTrace_apply, GmaTwoBlock.mul_a, GmaTwoBlock.mul_d]
  ring

/-- Determinant $D(x) = ad - \langle b, c \rangle$ on `GmaTwoBlock P`. -/
def gmaDet (P : GmaPairing R B C) (x : GmaTwoBlock P) : R :=
  x.a * x.d - P.mulBC x.b x.c

@[simp]
theorem gmaDet_apply (P : GmaPairing R B C) (x : GmaTwoBlock P) :
    gmaDet P x = x.a * x.d - P.mulBC x.b x.c := rfl

theorem gmaDet_one (P : GmaPairing R B C) : gmaDet P 1 = 1 := by
  simp

theorem gmaDet_smul (P : GmaPairing R B C) (r : R) (x : GmaTwoBlock P) :
    gmaDet P (r • x) = r ^ 2 * gmaDet P x := by
  simp only [gmaDet_apply, GmaTwoBlock.smul_a, GmaTwoBlock.smul_b, GmaTwoBlock.smul_c,
    GmaTwoBlock.smul_d, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Multiplicativity of the GMA determinant: $D(xy) = D(x) D(y)$, proved via
`GmaPairing.mulBC_mul_swap` (*Astérisque* 324, Lemma 1.3.3). -/
theorem gmaDet_mul (P : GmaPairing R B C) (x y : GmaTwoBlock P) :
    gmaDet P (x * y) = gmaDet P x * gmaDet P y := by
  simp only [gmaDet_apply, GmaTwoBlock.mul_a, GmaTwoBlock.mul_b, GmaTwoBlock.mul_c,
    GmaTwoBlock.mul_d, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [← sub_eq_zero]
  calc
    _ = P.mulBC x.b y.c * P.mulBC y.b x.c - P.mulBC x.b x.c * P.mulBC y.b y.c := by ring
    _ = 0 := sub_eq_zero.mpr (P.mulBC_mul_swap x.b y.b x.c y.c)

/-- $R$-linear adjugate involution $x^* = (d, -b, -c, a)$ on `GmaTwoBlock P`. -/
def gmaAdjugate (P : GmaPairing R B C) : GmaTwoBlock P →ₗ[R] GmaTwoBlock P where
  toFun x := ⟨x.d, -x.b, -x.c, x.a⟩
  map_add' _ _ := GmaTwoBlock.ext rfl (neg_add _ _) (neg_add _ _) rfl
  map_smul' _ _ := GmaTwoBlock.ext rfl (by simp) (by simp) rfl

@[simp]
theorem mul_gmaAdjugate (P : GmaPairing R B C) (x : GmaTwoBlock P) :
    x * gmaAdjugate P x = algebraMap R (GmaTwoBlock P) (gmaDet P x) := by
  refine GmaTwoBlock.ext ?_ ?_ ?_ ?_
  · simp [gmaAdjugate, gmaDet, sub_eq_add_neg]
  · simp [gmaAdjugate, add_comm]
  · simp [gmaAdjugate]
  · simp only [gmaAdjugate, GmaTwoBlock.mul_d, LinearMap.coe_mk, AddHom.coe_mk, map_neg,
      LinearMap.neg_apply, GmaTwoBlock.algebraMap_d, gmaDet_apply]
    ring

@[simp]
theorem gmaAdjugate_mul (P : GmaPairing R B C) (x : GmaTwoBlock P) :
    gmaAdjugate P x * x = algebraMap R (GmaTwoBlock P) (gmaDet P x) := by
  refine GmaTwoBlock.ext ?_ ?_ ?_ ?_
  · simp only [gmaAdjugate, GmaTwoBlock.mul_a, LinearMap.coe_mk, AddHom.coe_mk, map_neg,
      LinearMap.neg_apply, GmaTwoBlock.algebraMap_a, gmaDet_apply]
    ring
  · simp [gmaAdjugate]
  · simp [gmaAdjugate]
  · simp only [gmaAdjugate, GmaTwoBlock.mul_d, LinearMap.coe_mk, AddHom.coe_mk, map_neg,
      GmaTwoBlock.algebraMap_d, gmaDet_apply]
    ring

/-- An element of `GmaTwoBlock P` is a unit if and only if its GMA determinant is a unit in $R$. -/
theorem isUnit_iff_isUnit_gmaDet (P : GmaPairing R B C) (x : GmaTwoBlock P) :
    IsUnit x ↔ IsUnit (gmaDet P x) := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨gmaDet P u.val, gmaDet P u.inv, ?_, ?_⟩, rfl⟩
    · rw [← gmaDet_mul, u.val_inv, gmaDet_one]
    · rw [← gmaDet_mul, u.inv_val, gmaDet_one]
  · rintro ⟨u, hu⟩
    refine ⟨⟨x, (↑u⁻¹ : R) • gmaAdjugate P x, ?_, ?_⟩, rfl⟩
    · rw [Algebra.mul_smul_comm, mul_gmaAdjugate, ← hu, Algebra.smul_def, ← map_mul,
        Units.inv_mul, map_one]
    · rw [Algebra.smul_mul_assoc, gmaAdjugate_mul, ← hu, Algebra.smul_def, ← map_mul,
        Units.inv_mul, map_one]

/-- Cayley–Hamilton theorem for `GmaTwoBlock P` (*Astérisque* 324, Proposition 1.3.2):
$x^2 - T(x) x + D(x) = 0$. -/
theorem gma_cayley_hamilton (P : GmaPairing R B C) (x : GmaTwoBlock P) :
    x * x - algebraMap R (GmaTwoBlock P) (gmaTrace P x) * x +
      algebraMap R (GmaTwoBlock P) (gmaDet P x) = 0 := by
  refine GmaTwoBlock.ext ?_ ?_ ?_ ?_
  · simp only [GmaTwoBlock.add_a, GmaTwoBlock.sub_a, GmaTwoBlock.mul_a, GmaTwoBlock.algebraMap_a,
      GmaTwoBlock.algebraMap_b, map_zero, LinearMap.zero_apply, gmaTrace_apply, gmaDet_apply,
      GmaTwoBlock.zero_a]
    ring
  · simp only [GmaTwoBlock.add_b, GmaTwoBlock.sub_b, GmaTwoBlock.mul_b, GmaTwoBlock.algebraMap_a,
      GmaTwoBlock.algebraMap_b, smul_zero, add_zero, gmaTrace_apply, add_smul, GmaTwoBlock.zero_b]
    abel
  · simp only [GmaTwoBlock.add_c, GmaTwoBlock.sub_c, GmaTwoBlock.mul_c, GmaTwoBlock.algebraMap_c,
      GmaTwoBlock.algebraMap_d, smul_zero, zero_add, add_zero, gmaTrace_apply, add_smul,
      GmaTwoBlock.zero_c]
    abel
  · simp only [GmaTwoBlock.add_d, GmaTwoBlock.sub_d, GmaTwoBlock.mul_d, GmaTwoBlock.algebraMap_c,
      GmaTwoBlock.algebraMap_d, map_zero, zero_add, gmaTrace_apply, gmaDet_apply,
      GmaTwoBlock.zero_d]
    ring

/-- Characteristic-free polarization identity $D(x + y) - D(x) - D(y) = T(x) T(y) - T(xy)$. -/
theorem gmaDet_add_polar (P : GmaPairing R B C) (x y : GmaTwoBlock P) :
    gmaDet P (x + y) - gmaDet P x - gmaDet P y =
      gmaTrace P x * gmaTrace P y - gmaTrace P (x * y) := by
  simp only [gmaDet_apply, gmaTrace_apply, GmaTwoBlock.add_a, GmaTwoBlock.add_b, GmaTwoBlock.add_c,
    GmaTwoBlock.add_d, GmaTwoBlock.mul_a, GmaTwoBlock.mul_d, map_add, LinearMap.add_apply]
  ring

/-- Quadratic trace-determinant relation $2 D(x) = T(x)^2 - T(x^2)$. -/
theorem gma_two_mul_det (P : GmaPairing R B C) (x : GmaTwoBlock P) :
    2 * gmaDet P x = gmaTrace P x ^ 2 - gmaTrace P (x * x) := by
  simp only [gmaDet_apply, gmaTrace_apply, GmaTwoBlock.mul_a, GmaTwoBlock.mul_d]
  ring

/-- Three-variable Cayley–Hamilton trace identity for `GmaTwoBlock P` over arbitrary commutative
rings $R$ (*Astérisque* 324, §1.2.1):
$T(xyz) + T(xzy) - T(x)T(yz) - T(y)T(xz) - T(z)T(xy) + T(x)T(y)T(z) = 0$. -/
theorem gmaTrace_cayley_hamilton_three (P : GmaPairing R B C) (x y z : GmaTwoBlock P) :
    gmaTrace P (x * y * z) + gmaTrace P (x * z * y) -
      gmaTrace P x * gmaTrace P (y * z) - gmaTrace P y * gmaTrace P (x * z) -
      gmaTrace P z * gmaTrace P (x * y) +
      gmaTrace P x * gmaTrace P y * gmaTrace P z = 0 := by
  have hlin : y * z + z * y - gmaTrace P y • z - gmaTrace P z • y +
      (gmaTrace P y * gmaTrace P z - gmaTrace P (y * z)) • (1 : GmaTwoBlock P) = 0 := by
    refine GmaTwoBlock.ext ?_ ?_ ?_ ?_
    · simp only [GmaTwoBlock.add_a, GmaTwoBlock.sub_a, GmaTwoBlock.mul_a, GmaTwoBlock.mul_d,
        GmaTwoBlock.smul_a, GmaTwoBlock.one_a, gmaTrace_apply, GmaTwoBlock.zero_a]
      ring
    · simp only [GmaTwoBlock.add_b, GmaTwoBlock.sub_b, GmaTwoBlock.mul_b, GmaTwoBlock.smul_b,
        GmaTwoBlock.one_b, smul_zero, gmaTrace_apply, add_zero, add_smul, GmaTwoBlock.zero_b]
      abel
    · simp only [GmaTwoBlock.add_c, GmaTwoBlock.sub_c, GmaTwoBlock.mul_c, GmaTwoBlock.smul_c,
        GmaTwoBlock.one_c, smul_zero, gmaTrace_apply, add_zero, add_smul, GmaTwoBlock.zero_c]
      abel
    · simp only [GmaTwoBlock.add_d, GmaTwoBlock.sub_d, GmaTwoBlock.mul_a, GmaTwoBlock.mul_d,
        GmaTwoBlock.smul_d, GmaTwoBlock.one_d, gmaTrace_apply, GmaTwoBlock.zero_d]
      ring
  have hmul : gmaTrace P (x * (y * z + z * y - gmaTrace P y • z - gmaTrace P z • y +
      (gmaTrace P y * gmaTrace P z - gmaTrace P (y * z)) • (1 : GmaTwoBlock P))) = 0 := by
    rw [hlin, mul_zero, map_zero]
  simp only [mul_add, mul_sub, Algebra.mul_smul_comm, mul_one, ← mul_assoc, map_add, map_sub,
    map_smul, smul_eq_mul] at hmul
  calc
    gmaTrace P (x * y * z) + gmaTrace P (x * z * y) -
        gmaTrace P x * gmaTrace P (y * z) - gmaTrace P y * gmaTrace P (x * z) -
        gmaTrace P z * gmaTrace P (x * y) +
        gmaTrace P x * gmaTrace P y * gmaTrace P z
      = gmaTrace P (x * y * z) + gmaTrace P (x * z * y) -
          gmaTrace P y * gmaTrace P (x * z) - gmaTrace P z * gmaTrace P (x * y) +
          (gmaTrace P y * gmaTrace P z - gmaTrace P (y * z)) * gmaTrace P x := by ring
    _ = 0 := hmul

end TwoBlockGma

/-- A characteristic-free two-dimensional pseudorepresentation $(T, D)$ on an $R$-algebra $A$
(Chenevier / Bellaïche–Chenevier, *Astérisque* 324, §1.2). -/
structure PseudoRepTwoDim (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  /-- $R$-linear trace map $T : A \to R$. -/
  trace : A →ₗ[R] R
  /-- Homogeneous degree-$2$ determinant map $D : A \to R$. -/
  det : A → R
  /-- Normalization $T(1) = 2$. -/
  trace_one : trace 1 = 2
  /-- Centrality $T(xy) = T(yx)$. -/
  trace_mul_comm : ∀ x y : A, trace (x * y) = trace (y * x)
  /-- Normalization $D(1) = 1$. -/
  det_one : det 1 = 1
  /-- Multiplicativity $D(xy) = D(x) D(y)$. -/
  det_mul : ∀ x y : A, det (x * y) = det x * det y
  /-- Quadratic homogeneity $D(r \cdot x) = r^2 D(x)$. -/
  det_smul : ∀ (r : R) (x : A), det (r • x) = r ^ 2 * det x
  /-- Polarization $D(x + y) - D(x) - D(y) = T(x) T(y) - T(xy)$. -/
  det_add_polar : ∀ x y : A, det (x + y) - det x - det y = trace x * trace y - trace (x * y)
  /-- Three-variable Cayley–Hamilton trace identity. -/
  cayley_hamilton_trace : ∀ x y z : A,
    trace (x * y * z) + trace (x * z * y) - trace x * trace (y * z) -
      trace y * trace (x * z) - trace z * trace (x * y) +
      trace x * trace y * trace z = 0

/-- Canonical two-dimensional pseudorepresentation on any two-block GMA `GmaTwoBlock P`. -/
def GmaTwoBlock.pseudoRepTwoDim {R B C : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (P : GmaPairing R B C) :
    PseudoRepTwoDim R (GmaTwoBlock P) where
  trace := gmaTrace P
  det := gmaDet P
  trace_one := gmaTrace_one P
  trace_mul_comm := gmaTrace_mul_comm P
  det_one := gmaDet_one P
  det_mul := gmaDet_mul P
  det_smul := gmaDet_smul P
  det_add_polar := gmaDet_add_polar P
  cayley_hamilton_trace := gmaTrace_cayley_hamilton_three P

/-- Split diagonal two-dimensional pseudorepresentation on the commutative product algebra
$R \times R$, sending $(a, d)$ to $T(a, d) = a + d$ and $D(a, d) = ad$. -/
def prodPseudoRepTwoDim (R : Type*) [CommRing R] : PseudoRepTwoDim R (R × R) where
  trace := LinearMap.fst R R R + LinearMap.snd R R R
  det x := x.1 * x.2
  trace_one := by simp [one_add_one_eq_two]
  trace_mul_comm x y := by
    simp only [LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, Prod.fst_mul,
      Prod.snd_mul]
    ring
  det_one := mul_one 1
  det_mul x y := by
    simp only [Prod.fst_mul, Prod.snd_mul]
    ring
  det_smul r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  det_add_polar x y := by
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Prod.fst_mul, Prod.snd_mul]
    ring
  cayley_hamilton_trace x y z := by
    simp only [LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, Prod.fst_mul,
      Prod.snd_mul]
    ring

@[simp]
theorem prodPseudoRepTwoDim_det_apply {R : Type*} [CommRing R] (x : R × R) :
    (prodPseudoRepTwoDim R).det x = x.1 * x.2 := rfl

/-! ### 3. Multi-block generalized matrix algebras -/

/-- An $r$-block generalized matrix algebra pairing of type $(1, \dots, 1)$ over $R$
(Bellaïche–Chenevier, *Astérisque* 324, Definition 1.3.1), equipping a family `M i j` of
$R$-modules with diagonal $R$-identifications `diagEquiv i : M i i ≃ₗ[R] R` and associative,
scalar-compatible, trace-symmetric bilinear maps `mulBlock i j m`. -/
structure MultiBlockGmaPairing (R : Type*) [CommRing R] (r : ℕ)
    (M : Fin r → Fin r → Type*) [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)] where
  /-- Identification of each diagonal block $M_{i,i}$ with $R$. -/
  diagEquiv : ∀ i : Fin r, M i i ≃ₗ[R] R
  /-- Block multiplication bilinear maps $\varphi_{i,j,m} : M_{i,j} \times M_{j,m} \to M_{i,m}$. -/
  mulBlock : ∀ i j m : Fin r, M i j →ₗ[R] M j m →ₗ[R] M i m
  /-- Block associativity $\varphi(\varphi(u, v), w) = \varphi(u, \varphi(v, w))$. -/
  mulBlock_assoc : ∀ (i j m l : Fin r) (u : M i j) (v : M j m) (w : M m l),
    mulBlock i m l (mulBlock i j m u v) w = mulBlock i j l u (mulBlock j m l v w)
  /-- Left diagonal scalar compatibility. -/
  mulBlock_diag_left : ∀ (i m : Fin r) (s : R) (x : M i m),
    mulBlock i i m ((diagEquiv i).symm s) x = s • x
  /-- Right diagonal scalar compatibility. -/
  mulBlock_diag_right : ∀ (i m : Fin r) (x : M i m) (s : R),
    mulBlock i m m x ((diagEquiv m).symm s) = s • x
  /-- Trace symmetry on diagonal return products (*Astérisque* 324, Definition 1.3.1(iii)). -/
  mulBlock_diag_comm : ∀ (i j : Fin r) (u : M i j) (v : M j i),
    diagEquiv i (mulBlock i j i u v) = diagEquiv j (mulBlock j i j v u)

section MultiBlockGma

variable {R : Type*} [CommRing R] {r : ℕ}
variable {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]

theorem MultiBlockGmaPairing.diagEquiv_mulBlock_diag (P : MultiBlockGmaPairing R r M)
    (i : Fin r) (u v : M i i) :
    P.diagEquiv i (P.mulBlock i i i u v) = P.diagEquiv i u * P.diagEquiv i v := by
  conv_lhs => rw [← (P.diagEquiv i).symm_apply_apply u]
  rw [P.mulBlock_diag_left, map_smul, smul_eq_mul]

/-- Carrier of the $r$-block generalized matrix algebra attached to `P : MultiBlockGmaPairing`. -/
@[ext]
structure MultiBlockGma (P : MultiBlockGmaPairing R r M) where
  /-- Matrix block $(i, j)$ entry in $M_{i,j}$. -/
  entry : ∀ i j : Fin r, M i j

namespace MultiBlockGma

variable {P : MultiBlockGmaPairing R r M}

/-- Diagonal multi-block GMA element associated to a tuple `d : Fin r → R`. -/
def diagElem (P : MultiBlockGmaPairing R r M) (d : Fin r → R) : MultiBlockGma P :=
  ⟨fun i j => if h : i = j then h ▸ (P.diagEquiv i).symm (d i) else 0⟩

@[simp]
theorem diagElem_entry_self (P : MultiBlockGmaPairing R r M) (d : Fin r → R) (i : Fin r) :
    (diagElem P d).entry i i = (P.diagEquiv i).symm (d i) := by
  simp [diagElem]

theorem diagElem_entry_of_ne (P : MultiBlockGmaPairing R r M) (d : Fin r → R) {i j : Fin r}
    (hij : i ≠ j) : (diagElem P d).entry i j = 0 := by
  simp [diagElem, hij]

instance : Zero (MultiBlockGma P) := ⟨⟨fun _ _ => 0⟩⟩

instance : One (MultiBlockGma P) := ⟨diagElem P (fun _ => 1)⟩

instance : Add (MultiBlockGma P) := ⟨fun x y => ⟨fun i j => x.entry i j + y.entry i j⟩⟩

instance : Neg (MultiBlockGma P) := ⟨fun x => ⟨fun i j => -x.entry i j⟩⟩

instance : Sub (MultiBlockGma P) := ⟨fun x y => ⟨fun i j => x.entry i j - y.entry i j⟩⟩

instance : SMul ℕ (MultiBlockGma P) := ⟨fun n x => ⟨fun i j => n • x.entry i j⟩⟩

instance : SMul ℤ (MultiBlockGma P) := ⟨fun z x => ⟨fun i j => z • x.entry i j⟩⟩

instance : SMul R (MultiBlockGma P) := ⟨fun s x => ⟨fun i j => s • x.entry i j⟩⟩

instance : Mul (MultiBlockGma P) :=
  ⟨fun x y => ⟨fun i m => ∑ j : Fin r, P.mulBlock i j m (x.entry i j) (y.entry j m)⟩⟩

@[simp] theorem zero_entry (i j : Fin r) : (0 : MultiBlockGma P).entry i j = 0 := rfl

@[simp] theorem one_entry_self (i : Fin r) :
    (1 : MultiBlockGma P).entry i i = (P.diagEquiv i).symm 1 := by
  change (diagElem P (fun _ => 1)).entry i i = _
  simp

@[simp] theorem add_entry (x y : MultiBlockGma P) (i j : Fin r) :
    (x + y).entry i j = x.entry i j + y.entry i j := rfl

@[simp] theorem neg_entry (x : MultiBlockGma P) (i j : Fin r) :
    (-x).entry i j = -x.entry i j := rfl

@[simp] theorem sub_entry (x y : MultiBlockGma P) (i j : Fin r) :
    (x - y).entry i j = x.entry i j - y.entry i j := rfl

@[simp] theorem smul_entry (s : R) (x : MultiBlockGma P) (i j : Fin r) :
    (s • x).entry i j = s • x.entry i j := rfl

@[simp] theorem mul_entry (x y : MultiBlockGma P) (i m : Fin r) :
    (x * y).entry i m = ∑ j : Fin r, P.mulBlock i j m (x.entry i j) (y.entry j m) := rfl

theorem diagElem_mul_entry (P : MultiBlockGmaPairing R r M) (d : Fin r → R)
    (x : MultiBlockGma P) (i m : Fin r) :
    (diagElem P d * x).entry i m = d i • x.entry i m := by
  rw [mul_entry, Finset.sum_eq_single i]
  · rw [diagElem_entry_self, P.mulBlock_diag_left]
  · intro j _ hji
    rw [diagElem_entry_of_ne P d hji.symm, map_zero, LinearMap.zero_apply]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

theorem mul_diagElem_entry (P : MultiBlockGmaPairing R r M) (x : MultiBlockGma P)
    (d : Fin r → R) (i m : Fin r) :
    (x * diagElem P d).entry i m = d m • x.entry i m := by
  rw [mul_entry, Finset.sum_eq_single m]
  · rw [diagElem_entry_self, P.mulBlock_diag_right]
  · intro j _ hjm
    rw [diagElem_entry_of_ne P d hjm, map_zero]
  · intro hm
    exact False.elim (hm (Finset.mem_univ m))

@[simp]
theorem diagElem_mul_diagElem (P : MultiBlockGmaPairing R r M) (d₁ d₂ : Fin r → R) :
    diagElem P d₁ * diagElem P d₂ = diagElem P (fun i => d₁ i * d₂ i) := by
  ext i j
  rw [diagElem_mul_entry]
  by_cases hij : i = j
  · subst hij
    rw [diagElem_entry_self, diagElem_entry_self, ← map_smul, smul_eq_mul]
  · rw [diagElem_entry_of_ne P _ hij, diagElem_entry_of_ne P _ hij, smul_zero]

instance : AddCommGroup (MultiBlockGma P) :=
  Function.Injective.addCommGroup
    (MultiBlockGma.entry (P := P))
    (fun _ _ h => MultiBlockGma.ext h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Ring (MultiBlockGma P) where
  left_distrib x y z := by
    ext i m
    simp only [mul_entry, add_entry, map_add, Finset.sum_add_distrib]
  right_distrib x y z := by
    ext i m
    simp only [mul_entry, add_entry, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  zero_mul _ := by
    ext i m
    simp
  mul_zero _ := by
    ext i m
    simp
  mul_assoc x y z := by
    ext i l
    simp only [mul_entry, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    exact P.mulBlock_assoc i j m l (x.entry i j) (y.entry j m) (z.entry m l)
  one_mul x := by
    ext i m
    change (diagElem P (fun _ => 1) * x).entry i m = x.entry i m
    rw [diagElem_mul_entry, one_smul]
  mul_one x := by
    ext i m
    change (x * diagElem P (fun _ => 1)).entry i m = x.entry i m
    rw [mul_diagElem_entry, one_smul]

instance : Algebra R (MultiBlockGma P) where
  algebraMap :=
    { toFun := fun s => diagElem P (fun _ => s)
      map_one' := rfl
      map_mul' := fun _ _ => (diagElem_mul_diagElem P _ _).symm
      map_zero' := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp
        · exact diagElem_entry_of_ne P _ hij
      map_add' := fun _ _ => by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [map_add]
        · simp [diagElem_entry_of_ne P _ hij] }
  commutes' s x := by
    ext i m
    change (diagElem P (fun _ => s) * x).entry i m = (x * diagElem P (fun _ => s)).entry i m
    rw [diagElem_mul_entry, mul_diagElem_entry]
  smul_def' s x := by
    ext i m
    change s • x.entry i m = (diagElem P (fun _ => s) * x).entry i m
    rw [diagElem_mul_entry]

@[simp]
theorem algebraMap_entry_self (P : MultiBlockGmaPairing R r M) (s : R) (i : Fin r) :
    (algebraMap R (MultiBlockGma P) s).entry i i = (P.diagEquiv i).symm s := by
  change (diagElem P (fun _ => s)).entry i i = _
  simp

/-- The $i$-th canonical diagonal idempotent $e_i \in \mathrm{MultiBlockGma}(P)$. -/
def idem (P : MultiBlockGmaPairing R r M) (i : Fin r) : MultiBlockGma P :=
  diagElem P (fun j => if j = i then 1 else 0)

@[simp]
theorem idem_mul_self (P : MultiBlockGmaPairing R r M) (i : Fin r) :
    idem P i * idem P i = idem P i := by
  rw [idem, diagElem_mul_diagElem]
  congr 1
  ext j
  by_cases hji : j = i
  · simp [hji]
  · simp [hji]

theorem idem_mul_of_ne (P : MultiBlockGmaPairing R r M) {i j : Fin r} (hij : i ≠ j) :
    idem P i * idem P j = 0 := by
  rw [idem, idem, diagElem_mul_diagElem]
  ext a b
  by_cases hab : a = b
  · subst hab
    rw [diagElem_entry_self, zero_entry]
    by_cases hai : a = i
    · subst hai
      simp [hij]
    · simp [hai]
  · rw [diagElem_entry_of_ne P _ hab, zero_entry]

theorem sum_idem_eq_one (P : MultiBlockGmaPairing R r M) :
    ∑ i : Fin r, idem P i = 1 := by
  ext a b
  have hsum_entry : ∀ (s : Finset (Fin r)) (f : Fin r → MultiBlockGma P),
      (∑ i ∈ s, f i).entry a b = ∑ i ∈ s, (f i).entry a b := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons c s _ ih => rw [Finset.sum_cons, Finset.sum_cons, add_entry, ih]
  rw [hsum_entry]
  by_cases hab : a = b
  · subst hab
    change (∑ i : Fin r, (idem P i).entry a a) = (diagElem P (fun _ => 1)).entry a a
    rw [diagElem_entry_self, Finset.sum_eq_single a]
    · simp [idem]
    · intro i _ hia
      simp [idem, hia.symm]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  · change (∑ i : Fin r, (idem P i).entry a b) = (diagElem P (fun _ => 1)).entry a b
    rw [diagElem_entry_of_ne P _ hab]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact diagElem_entry_of_ne P _ hab

end MultiBlockGma

/-- $R$-linear trace $T(x) = \sum_{i=1}^r \mathrm{diagEquiv}_i(x_{i,i})$ on `MultiBlockGma P`
(*Astérisque* 324, Proposition 1.3.2). -/
def multiGmaTrace (P : MultiBlockGmaPairing R r M) : MultiBlockGma P →ₗ[R] R where
  toFun x := ∑ i : Fin r, P.diagEquiv i (x.entry i i)
  map_add' _ _ := by simp only [MultiBlockGma.add_entry, map_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [MultiBlockGma.smul_entry, map_smul, RingHom.id_apply, Finset.smul_sum]

@[simp]
theorem multiGmaTrace_apply (P : MultiBlockGmaPairing R r M) (x : MultiBlockGma P) :
    multiGmaTrace P x = ∑ i : Fin r, P.diagEquiv i (x.entry i i) := rfl

theorem multiGmaTrace_one (P : MultiBlockGmaPairing R r M) :
    multiGmaTrace P 1 = (r : R) := by
  simp [multiGmaTrace_apply]

/-- Centrality of the multi-block GMA trace: $T(xy) = T(yx)$. -/
theorem multiGmaTrace_mul_comm (P : MultiBlockGmaPairing R r M) (x y : MultiBlockGma P) :
    multiGmaTrace P (x * y) = multiGmaTrace P (y * x) := by
  simp only [multiGmaTrace_apply, MultiBlockGma.mul_entry, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  exact P.mulBlock_diag_comm i j (x.entry i j) (y.entry j i)

/-- Exact decomposition of an off-diagonal entry `(x * y).entry i j` ($i \ne j$) into its two
diagonal scalar terms plus the intermediate off-diagonal sum over $m \ne i, j$. -/
theorem multiGma_mul_entry_offDiag (P : MultiBlockGmaPairing R r M)
    {i j : Fin r} (hij : i ≠ j) (x y : MultiBlockGma P) :
    (x * y).entry i j =
      P.diagEquiv i (x.entry i i) • y.entry i j +
      P.diagEquiv j (y.entry j j) • x.entry i j +
      ∑ m ∈ (Finset.univ.erase i).erase j, P.mulBlock i m j (x.entry i m) (y.entry m j) := by
  rw [MultiBlockGma.mul_entry]
  have hi_mem : i ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ i
  rw [← Finset.add_sum_erase _ _ hi_mem]
  have hj_mem : j ∈ (Finset.univ.erase i : Finset (Fin r)) :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hj_mem]
  have h_ii : P.mulBlock i i j (x.entry i i) (y.entry i j) =
      P.diagEquiv i (x.entry i i) • y.entry i j := by
    conv_lhs => rw [← (P.diagEquiv i).symm_apply_apply (x.entry i i)]
    exact P.mulBlock_diag_left i j _ _
  have h_jj : P.mulBlock i j j (x.entry i j) (y.entry j j) =
      P.diagEquiv j (y.entry j j) • x.entry i j := by
    conv_lhs => rw [← (P.diagEquiv j).symm_apply_apply (y.entry j j)]
    exact P.mulBlock_diag_right i j _ _
  rw [h_ii, h_jj, add_assoc]

end MultiBlockGma

/-! ### 4. Concrete multi-block GMA realizations and non-commutativity / polarization witnesses -/

section ConcreteRealizations

/-- Standard $r$-block matrix algebra pairing ($M_{i,j} = R$ for all $i, j$). -/
def MultiBlockGmaPairing.standard (R : Type*) [CommRing R] (r : ℕ) :
    MultiBlockGmaPairing R r (fun _ _ => R) where
  diagEquiv _ := LinearEquiv.refl R R
  mulBlock _ _ _ := LinearMap.mul R R
  mulBlock_assoc _ _ _ _ u v w := mul_assoc u v w
  mulBlock_diag_left _ _ _ _ := rfl
  mulBlock_diag_right _ _ x s := mul_comm x s
  mulBlock_diag_comm _ _ u v := mul_comm u v

@[simp]
theorem MultiBlockGmaPairing.standard_diagEquiv_apply (R : Type*) [CommRing R] (r : ℕ)
    (i : Fin r) (x : R) :
    (MultiBlockGmaPairing.standard R r).diagEquiv i x = x := rfl

@[simp]
theorem MultiBlockGmaPairing.standard_mulBlock_apply (R : Type*) [CommRing R] (r : ℕ)
    (i j m : Fin r) (u v : R) :
    (MultiBlockGmaPairing.standard R r).mulBlock i j m u v = u * v := rfl

/-- $R$-linear evaluation of an upper-triangular entry `PLift (i ≤ j) → R`, zero when `i > j`. -/
def evalUpper (R : Type*) [CommRing R] {r : ℕ} (i j : Fin r) :
    (PLift (i ≤ j) → R) →ₗ[R] R where
  toFun u := if h : i ≤ j then u ⟨h⟩ else 0
  map_add' u₁ u₂ := by
    by_cases h : i ≤ j
    · simp [h]
    · simp [h]
  map_smul' s u := by
    by_cases h : i ≤ j
    · simp [h]
    · simp [h]

@[simp]
theorem evalUpper_apply_of_le (R : Type*) [CommRing R] {r : ℕ} {i j : Fin r} (hij : i ≤ j)
    (u : PLift (i ≤ j) → R) :
    evalUpper R i j u = u ⟨hij⟩ := by
  simp [evalUpper, hij]

theorem evalUpper_apply_of_not_le (R : Type*) [CommRing R] {r : ℕ} {i j : Fin r} (hij : ¬ i ≤ j)
    (u : PLift (i ≤ j) → R) :
    evalUpper R i j u = 0 := by
  simp [evalUpper, hij]

@[simp]
theorem evalUpper_const_zero (R : Type*) [CommRing R] {r : ℕ} (i j : Fin r) :
    evalUpper R i j (fun _ => 0) = 0 := by
  by_cases h : i ≤ j
  · simp [h]
  · exact evalUpper_apply_of_not_le R h _

/-- The $r$-block upper-triangular GMA pairing over $R$, with $M_{i,j} = (\mathrm{PLift}(i \le j)
\to R)$. -/
def upperTriMultiGmaPairing (R : Type*) [CommRing R] (r : ℕ) :
    MultiBlockGmaPairing R r (fun i j : Fin r => PLift (i ≤ j) → R) where
  diagEquiv _ :=
    { toFun := fun f => f ⟨le_rfl⟩
      invFun := fun s _ => s
      left_inv := fun _ => funext fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  mulBlock i j m :=
    { toFun := fun u =>
        { toFun := fun v _ =>
            if i ≤ j ∧ j ≤ m then evalUpper R i j u * evalUpper R j m v else 0
          map_add' := fun v₁ v₂ => by
            funext _
            by_cases h : i ≤ j ∧ j ≤ m
            · simp [h, mul_add]
            · simp [h]
          map_smul' := fun s v => by
            funext _
            by_cases h : i ≤ j ∧ j ≤ m
            · simp [h, mul_left_comm]
            · simp [h] }
      map_add' := fun u₁ u₂ => by
        ext v _
        by_cases h : i ≤ j ∧ j ≤ m
        · simp [h, add_mul]
        · simp [h]
      map_smul' := fun s u => by
        ext v _
        by_cases h : i ≤ j ∧ j ≤ m
        · simp [h, mul_assoc]
        · simp [h] }
  mulBlock_assoc i j m l u v w := by
    funext _
    by_cases h₁ : i ≤ j
    · by_cases h₂ : j ≤ m
      · by_cases h₃ : m ≤ l
        · have hijl : i ≤ j ∧ j ≤ l := ⟨h₁, le_trans h₂ h₃⟩
          have himl : i ≤ m ∧ m ≤ l := ⟨le_trans h₁ h₂, h₃⟩
          simp [h₁, h₂, h₃, hijl, himl, mul_assoc]
        · simp [h₁, h₂, h₃]
      · by_cases h₃ : m ≤ l
        · by_cases hijl : i ≤ j ∧ j ≤ l
          · simp [h₁, h₂, h₃, hijl.2]
          · simp [h₂, hijl]
        · simp [h₂, h₃]
    · by_cases himl : i ≤ m ∧ m ≤ l
      · simp [h₁, himl.1, himl.2]
      · simp [h₁, himl]
  mulBlock_diag_left i m s x := by
    funext ⟨him⟩
    simp [him]
  mulBlock_diag_right i m x s := by
    funext ⟨him⟩
    simp [him, mul_comm]
  mulBlock_diag_comm i j u v := by
    by_cases hij : i = j
    · subst hij
      simp [mul_comm]
    · have hn₁ : ¬ (i ≤ j ∧ j ≤ i) := fun h => hij (le_antisymm h.1 h.2)
      have hn₂ : ¬ (j ≤ i ∧ i ≤ j) := fun h => hij (le_antisymm h.2 h.1)
      simp [hn₁, hn₂]

@[simp]
theorem upperTriMultiGmaPairing_diagEquiv_apply (R : Type*) [CommRing R] (r : ℕ)
    (i : Fin r) (u : PLift (i ≤ i) → R) :
    (upperTriMultiGmaPairing R r).diagEquiv i u = u ⟨le_rfl⟩ := rfl

theorem upperTriMultiGmaPairing_mulBlock_apply_of_le (R : Type*) [CommRing R] (r : ℕ)
    {i j m : Fin r} (hij : i ≤ j) (hjm : j ≤ m)
    (u : PLift (i ≤ j) → R) (v : PLift (j ≤ m) → R) (him : PLift (i ≤ m)) :
    (upperTriMultiGmaPairing R r).mulBlock i j m u v him = u ⟨hij⟩ * v ⟨hjm⟩ := by
  simp [upperTriMultiGmaPairing, hij, hjm]

theorem upperTriMultiGmaPairing_mulBlock_diag_of_ne (R : Type*) [CommRing R] (r : ℕ)
    {i j : Fin r} (hij : i ≠ j) (u : PLift (i ≤ j) → R) (v : PLift (j ≤ i) → R) :
    (upperTriMultiGmaPairing R r).diagEquiv i
      ((upperTriMultiGmaPairing R r).mulBlock i j i u v) = 0 := by
  have hn : ¬ (i ≤ j ∧ j ≤ i) := fun h => hij (le_antisymm h.1 h.2)
  simp [upperTriMultiGmaPairing, hn]

/-- Product identity $(I + x E_{i_0, j_0})(I - x E_{i_0, j_0}) = I$ for $i_0 < j_0$. -/
theorem upperTriElem_mul_neg (R : Type*) [CommRing R] (r : ℕ) {i₀ j₀ : Fin r}
    (hlt : i₀ < j₀) (x : R) :
    (⟨fun i j _ => if i = i₀ ∧ j = j₀ then x else if i = j then 1 else 0⟩ :
        MultiBlockGma (upperTriMultiGmaPairing R r)) *
      ⟨fun i j _ => if i = i₀ ∧ j = j₀ then -x else if i = j then 1 else 0⟩ = 1 := by
  ext i m ⟨him⟩
  change (∑ j : Fin r, (upperTriMultiGmaPairing R r).mulBlock i j m
      (fun _ => if i = i₀ ∧ j = j₀ then x else if i = j then 1 else 0)
      (fun _ => if j = i₀ ∧ m = j₀ then -x else if j = m then 1 else 0)) ⟨him⟩ =
    (MultiBlockGma.diagElem (upperTriMultiGmaPairing R r) (fun _ => 1)).entry i m ⟨him⟩
  by_cases him_eq : i = m
  · subst m
    rw [MultiBlockGma.diagElem_entry_self, Finset.sum_eq_single i]
    · have hne : ¬ (i = i₀ ∧ i = j₀) := fun h => hlt.ne (h.1.symm.trans h.2)
      simp [upperTriMultiGmaPairing, hne]
    · intro j _ hji
      funext _
      have hn : ¬ (i ≤ j ∧ j ≤ i) := fun h => hji (le_antisymm h.2 h.1)
      simp [upperTriMultiGmaPairing, hn]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · rw [MultiBlockGma.diagElem_entry_of_ne _ _ him_eq, Pi.zero_apply]
    have hfn : ∀ (s : Finset (Fin r)) (f : Fin r → PLift (i ≤ m) → R),
        (∑ j ∈ s, f j) ⟨him⟩ = ∑ j ∈ s, f j ⟨him⟩ := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons c s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Pi.add_apply, ih]
    rw [hfn]
    by_cases hpair : i = i₀ ∧ m = j₀
    · obtain ⟨hi_eq, hm_eq⟩ := hpair
      subst i
      subst m
      have hi₀ : i₀ ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ i₀
      rw [← Finset.add_sum_erase _ _ hi₀]
      have hj₀ : j₀ ∈ (Finset.univ.erase i₀ : Finset (Fin r)) :=
        Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_univ j₀⟩
      rw [← Finset.add_sum_erase _ _ hj₀]
      have hrest : ∑ j ∈ (Finset.univ.erase i₀).erase j₀,
          (upperTriMultiGmaPairing R r).mulBlock i₀ j j₀
            (fun _ => if i₀ = i₀ ∧ j = j₀ then x else if i₀ = j then 1 else 0)
            (fun _ => if j = i₀ ∧ j₀ = j₀ then -x else if j = j₀ then 1 else 0) ⟨him⟩ = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjj₀ : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        have hji₀ : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        by_cases hij : i₀ ≤ j ∧ j ≤ j₀
        · simp [upperTriMultiGmaPairing, hij.1, hij.2, hjj₀, hji₀, hji₀.symm]
        · simp [upperTriMultiGmaPairing, hij]
      rw [hrest, add_zero]
      simp [upperTriMultiGmaPairing, hlt.ne, hlt.ne', hlt.le, add_comm]
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hijm : i ≤ j ∧ j ≤ m
      · by_cases hji : j = i
        · subst j
          have hne_ii : ¬ (i = i₀ ∧ i = j₀) := fun h => hlt.ne (h.1.symm.trans h.2)
          simp [upperTriMultiGmaPairing, hijm.2, hne_ii, hpair, him_eq]
        · by_cases hjm : j = m
          · subst j
            have hne_mm : ¬ (m = i₀ ∧ m = j₀) := fun h => hlt.ne (h.1.symm.trans h.2)
            simp [upperTriMultiGmaPairing, hijm.1, hne_mm, hpair, him_eq]
          · have h₁ : ¬ (i = i₀ ∧ j = j₀) ∨ ¬ (j = i₀ ∧ m = j₀) := by
              by_contra hboth
              have hb₁ : i = i₀ ∧ j = j₀ := Classical.not_not.mp fun hn => hboth (Or.inl hn)
              have hb₂ : j = i₀ ∧ m = j₀ := Classical.not_not.mp fun hn => hboth (Or.inr hn)
              exact hlt.ne (hb₂.1.symm.trans hb₁.2)
            rcases h₁ with hn₁ | hn₂
            · simp [upperTriMultiGmaPairing, hijm.1, hijm.2, hn₁, Ne.symm hji]
            · simp [upperTriMultiGmaPairing, hijm.1, hijm.2, hn₂, hjm]
      · simp [upperTriMultiGmaPairing, hijm]

/-- Elementary off-diagonal upper-triangular unit $I + x E_{i_0, j_0}$ for $i_0 < j_0$ in
`MultiBlockGma (upperTriMultiGmaPairing R r)`. -/
def upperTriElemUnit (R : Type*) [CommRing R] (r : ℕ) {i₀ j₀ : Fin r} (hlt : i₀ < j₀)
    (x : R) : (MultiBlockGma (upperTriMultiGmaPairing R r))ˣ where
  val := ⟨fun i j _ => if i = i₀ ∧ j = j₀ then x else if i = j then 1 else 0⟩
  inv := ⟨fun i j _ => if i = i₀ ∧ j = j₀ then -x else if i = j then 1 else 0⟩
  val_inv := upperTriElem_mul_neg R r hlt x
  inv_val := by simpa only [neg_neg] using upperTriElem_mul_neg R r hlt (-x)

/-- Elementary Heisenberg unipotent unit $I + E_{0,1}$ in the $3$-block upper-triangular GMA. -/
def heisenbergUnit01 (R : Type*) [CommRing R] :
    (MultiBlockGma (upperTriMultiGmaPairing R 3))ˣ :=
  upperTriElemUnit R 3 (i₀ := 0) (j₀ := 1) (by decide) 1

/-- Elementary Heisenberg unipotent unit $I + E_{1,2}$ in the $3$-block upper-triangular GMA. -/
def heisenbergUnit12 (R : Type*) [CommRing R] :
    (MultiBlockGma (upperTriMultiGmaPairing R 3))ˣ :=
  upperTriElemUnit R 3 (i₀ := 1) (j₀ := 2) (by decide) 1

@[simp]
theorem heisenbergUnit01_entry_01 (R : Type*) [CommRing R] (h : PLift ((0 : Fin 3) ≤ 1)) :
    (heisenbergUnit01 R).1.entry 0 1 h = 1 := rfl

@[simp]
theorem heisenbergUnit01_entry_02 (R : Type*) [CommRing R] (h : PLift ((0 : Fin 3) ≤ 2)) :
    (heisenbergUnit01 R).1.entry 0 2 h = 0 := rfl

@[simp]
theorem heisenbergUnit12_entry_12 (R : Type*) [CommRing R] (h : PLift ((1 : Fin 3) ≤ 2)) :
    (heisenbergUnit12 R).1.entry 1 2 h = 1 := rfl

@[simp]
theorem heisenbergUnit12_entry_02 (R : Type*) [CommRing R] (h : PLift ((0 : Fin 3) ≤ 2)) :
    (heisenbergUnit12 R).1.entry 0 2 h = 0 := rfl

@[simp]
theorem heisenbergUnit12_entry_01 (R : Type*) [CommRing R] (h : PLift ((0 : Fin 3) ≤ 1)) :
    (heisenbergUnit12 R).1.entry 0 1 h = 0 := rfl

@[simp]
theorem heisenbergUnit01_entry_12 (R : Type*) [CommRing R] (h : PLift ((1 : Fin 3) ≤ 2)) :
    (heisenbergUnit01 R).1.entry 1 2 h = 0 := rfl

/-- Exact $3$-block Heisenberg $(0,2)$ multiplication defect formula. -/
theorem heisenberg_entry02_cocycle_defect (R : Type*) [CommRing R]
    (g h : MultiBlockGma (upperTriMultiGmaPairing R 3)) :
    (g * h).entry (0 : Fin 3) (2 : Fin 3) ⟨by decide⟩ -
      (g.entry (0 : Fin 3) (0 : Fin 3) ⟨le_rfl⟩ *
          h.entry (0 : Fin 3) (2 : Fin 3) ⟨by decide⟩ +
        h.entry (2 : Fin 3) (2 : Fin 3) ⟨le_rfl⟩ *
          g.entry (0 : Fin 3) (2 : Fin 3) ⟨by decide⟩) =
      g.entry (0 : Fin 3) (1 : Fin 3) ⟨by decide⟩ *
        h.entry (1 : Fin 3) (2 : Fin 3) ⟨by decide⟩ := by
  have hmul := multiGma_mul_entry_offDiag (upperTriMultiGmaPairing R 3)
    (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide) g h
  have herase : ((Finset.univ : Finset (Fin 3)).erase 0).erase 2 = {1} := by decide
  rw [herase, Finset.sum_singleton] at hmul
  have heval := congr_fun hmul ⟨(by decide : (0 : Fin 3) ≤ 2)⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    upperTriMultiGmaPairing_diagEquiv_apply,
    upperTriMultiGmaPairing_mulBlock_apply_of_le R 3 (by decide : (0 : Fin 3) ≤ 1)
      (by decide : (1 : Fin 3) ≤ 2)] at heval
  rw [heval]
  ring

/-- Sharpness witness for `gmaDet_add_polar`: `gmaDet` is genuinely non-additive on
`GmaTwoBlock (GmaPairing.standard ℚ)`, whereas `gmaTrace` is linear. -/
theorem gmaDet_not_additive_standard_rat :
    ∃ x y : GmaTwoBlock (GmaPairing.standard ℚ),
      gmaDet (GmaPairing.standard ℚ) (x + y) ≠
        gmaDet (GmaPairing.standard ℚ) x + gmaDet (GmaPairing.standard ℚ) y := by
  refine ⟨GmaTwoBlock.idemFirst (GmaPairing.standard ℚ),
    GmaTwoBlock.idemSecond (GmaPairing.standard ℚ), ?_⟩
  rw [GmaTwoBlock.idemFirst_add_idemSecond, gmaDet_one]
  simp

/-- Non-commutativity witness for the $3$-block Heisenberg GMA over $\mathbb{Q}$:
`heisenbergUnit01 ℚ` and `heisenbergUnit12 ℚ` do not commute, even though their products share the
same `multiGmaTrace`. -/
theorem heisenbergUnits_mul_ne_comm_rat :
    (heisenbergUnit01 ℚ : MultiBlockGma (upperTriMultiGmaPairing ℚ 3)) *
      (heisenbergUnit12 ℚ : MultiBlockGma (upperTriMultiGmaPairing ℚ 3)) ≠
    (heisenbergUnit12 ℚ : MultiBlockGma (upperTriMultiGmaPairing ℚ 3)) *
      (heisenbergUnit01 ℚ : MultiBlockGma (upperTriMultiGmaPairing ℚ 3)) := by
  intro heq
  have hd₁ := heisenberg_entry02_cocycle_defect ℚ (heisenbergUnit01 ℚ).1 (heisenbergUnit12 ℚ).1
  have hd₂ := heisenberg_entry02_cocycle_defect ℚ (heisenbergUnit12 ℚ).1 (heisenbergUnit01 ℚ).1
  simp only [heisenbergUnit01_entry_02, heisenbergUnit12_entry_02, heisenbergUnit01_entry_01,
    heisenbergUnit12_entry_12, heisenbergUnit12_entry_01, heisenbergUnit01_entry_12,
    mul_zero, add_zero, sub_zero, mul_one] at hd₁ hd₂
  rw [heq, hd₂] at hd₁
  exact zero_ne_one hd₁

end ConcreteRealizations

end ModularityLifting.RibetLattice.GmaAlgebra
