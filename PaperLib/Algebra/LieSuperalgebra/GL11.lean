module

public import PaperLib.Algebra.Superalgebra.CategoricalSupergeometry.Berezinian
public import PaperLib.Algebra.LieSuperalgebra.Homological

/-!
# The Lie Superalgebra $\mathfrak{gl}(1|1)$, Its $2$-Dimensional Representations, and Its Casimir

This module formalizes the four-dimensional Lie superalgebra $\mathfrak{gl}(1|1)$ over an arbitrary
commutative ring `R`, its canonical basis $(N, H, Q^+, Q^-)$, its $2$-dimensional parametric
supermatrix representations $\rho_{a,e}$ on $R^{1|1}$ (including the standard symmetric choice
$a = 1/2$ with Pauli generator $\sigma_z/2$), its invariant supertrace bilinear form, and the
quadratic Casimir identity $C = NH - Q^+ Q^- = [Q^+, N Q^-]_s$.

## Main declarations

- `LieSuperalgebra.GL11`: four-component coordinate type $(n, h, q^+, q^-)$ for $\mathfrak{gl}(1|1)$
  over any commutative ring `R`, with generators `N`, `H`, `QPlus`, `QMinus`.
- `LieSuperalgebra.GL11.grading`, `LieSuperalgebra.GL11.instDecompositionGrading`,
  `LieSuperalgebra.GL11.instLieSuperalgebra`: $\mathbb{Z}/2\mathbb{Z}$-grading and Lie superalgebra
  structure on `GL11 R`.
- `LieSuperalgebra.GL11.isHomologicalOdd_QPlus`, `LieSuperalgebra.GL11.isHomologicalOdd_QMinus`,
  `LieSuperalgebra.GL11.mem_centerSubmodule_iff`, `LieSuperalgebra.GL11.mem_derivedSubmodule_iff`:
  homological charges, center $R \cdot H$, and derived ideal.
- `LieSuperalgebra.GL11.repMatrix`, `LieSuperalgebra.GL11.repLinear`,
  `LieSuperalgebra.GL11.repHalf`: two-parameter family $\rho_{a,e}$ of $2 \times 2$ $(1|1)$-block
  supermatrix representations and the $a = 1/2$ specialization.
- `LieSuperalgebra.GL11.tau`, `LieSuperalgebra.GL11.tauHalf`,
  `LieSuperalgebra.GL11.tau_bracket_left`: invariant supertrace bilinear pairing and exact
  matrix evaluation.
- `LieSuperalgebra.GL11.casimir`, `LieSuperalgebra.GL11.casimir_eq_supercommutator`,
  `LieSuperalgebra.GL11.casimir_repMatrix`: quadratic Casimir $N H - Q^+ Q^- = [Q^+, N Q^-]_s$,
  centrality in any associative graded representation, and scalar value $(a - 1)e I_2$ on $R^{1|1}$.
- `LieSuperalgebra.GL11.rat_witness`: faithfulness, nondegenerate invariant pairing, and nonzero
  Casimir witness over `ℚ`.
-/

@[expose] public section

namespace LieSuperalgebra

open Superalgebra PaperLib.Superalgebra

/-! ### Carrier, grading, generators, and Lie superalgebra structure of $\mathfrak{gl}(1|1)$ -/

/-- The four-dimensional Lie superalgebra $\mathfrak{gl}(1|1)$ over `R` in coordinates
`(n, h, qPlus, qMinus)`, where `n, h` are even and `qPlus, qMinus` are odd. -/
@[ext]
structure GL11 (R : Type*) where
  /-- Coordinate along the even grading / fermion-number generator `N`. -/
  n : R
  /-- Coordinate along the even central generator `H`. -/
  h : R
  /-- Coordinate along the odd raising supercharge `Q^+`. -/
  qPlus : R
  /-- Coordinate along the odd lowering supercharge `Q^-`. -/
  qMinus : R

namespace GL11

section ModuleStructure
variable {R : Type*}

instance instZero [Zero R] : Zero (GL11 R) := ⟨⟨0, 0, 0, 0⟩⟩

instance instAdd [Add R] : Add (GL11 R) :=
  ⟨fun x y ↦ ⟨x.n + y.n, x.h + y.h, x.qPlus + y.qPlus, x.qMinus + y.qMinus⟩⟩

instance instNeg [Neg R] : Neg (GL11 R) :=
  ⟨fun x ↦ ⟨-x.n, -x.h, -x.qPlus, -x.qMinus⟩⟩

instance instSub [Sub R] : Sub (GL11 R) :=
  ⟨fun x y ↦ ⟨x.n - y.n, x.h - y.h, x.qPlus - y.qPlus, x.qMinus - y.qMinus⟩⟩

instance instSMul {S : Type*} [SMul S R] : SMul S (GL11 R) :=
  ⟨fun c x ↦ ⟨c • x.n, c • x.h, c • x.qPlus, c • x.qMinus⟩⟩

@[simp, grind =] theorem zero_n [Zero R] : (0 : GL11 R).n = 0 := rfl

@[simp, grind =] theorem zero_h [Zero R] : (0 : GL11 R).h = 0 := rfl

@[simp, grind =] theorem zero_qPlus [Zero R] : (0 : GL11 R).qPlus = 0 := rfl

@[simp, grind =] theorem zero_qMinus [Zero R] : (0 : GL11 R).qMinus = 0 := rfl

@[simp, grind =] theorem add_n [Add R] (x y : GL11 R) : (x + y).n = x.n + y.n := rfl

@[simp, grind =] theorem add_h [Add R] (x y : GL11 R) : (x + y).h = x.h + y.h := rfl

@[simp, grind =] theorem add_qPlus [Add R] (x y : GL11 R) :
    (x + y).qPlus = x.qPlus + y.qPlus := rfl

@[simp, grind =] theorem add_qMinus [Add R] (x y : GL11 R) :
    (x + y).qMinus = x.qMinus + y.qMinus := rfl

@[simp, grind =] theorem neg_n [Neg R] (x : GL11 R) : (-x).n = -x.n := rfl

@[simp, grind =] theorem neg_h [Neg R] (x : GL11 R) : (-x).h = -x.h := rfl

@[simp, grind =] theorem neg_qPlus [Neg R] (x : GL11 R) : (-x).qPlus = -x.qPlus := rfl

@[simp, grind =] theorem neg_qMinus [Neg R] (x : GL11 R) : (-x).qMinus = -x.qMinus := rfl

@[simp, grind =] theorem sub_n [Sub R] (x y : GL11 R) : (x - y).n = x.n - y.n := rfl

@[simp, grind =] theorem sub_h [Sub R] (x y : GL11 R) : (x - y).h = x.h - y.h := rfl

@[simp, grind =] theorem sub_qPlus [Sub R] (x y : GL11 R) :
    (x - y).qPlus = x.qPlus - y.qPlus := rfl

@[simp, grind =] theorem sub_qMinus [Sub R] (x y : GL11 R) :
    (x - y).qMinus = x.qMinus - y.qMinus := rfl

@[simp, grind =] theorem smul_n {S : Type*} [SMul S R] (c : S) (x : GL11 R) :
    (c • x).n = c • x.n := rfl

@[simp, grind =] theorem smul_h {S : Type*} [SMul S R] (c : S) (x : GL11 R) :
    (c • x).h = c • x.h := rfl

@[simp, grind =] theorem smul_qPlus {S : Type*} [SMul S R] (c : S) (x : GL11 R) :
    (c • x).qPlus = c • x.qPlus := rfl

@[simp, grind =] theorem smul_qMinus {S : Type*} [SMul S R] (c : S) (x : GL11 R) :
    (c • x).qMinus = c • x.qMinus := rfl

instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (GL11 R) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := nsmulRec
  add_comm a b := by ext <;> exact add_comm _ _

instance instAddCommGroup [AddCommGroup R] : AddCommGroup (GL11 R) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _

instance instModule [Semiring R] : Module R (GL11 R) where
  one_smul a := by ext <;> exact one_smul _ _
  mul_smul c d a := by ext <;> exact mul_smul _ _ _
  smul_zero c := by ext <;> exact smul_zero _
  smul_add c a b := by ext <;> exact smul_add _ _ _
  add_smul c d a := by ext <;> exact add_smul _ _ _
  zero_smul a := by ext <;> exact zero_smul _ _

instance instNontrivial [Nontrivial R] : Nontrivial (GL11 R) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne R
  exact ⟨⟨⟨a, a, a, a⟩, ⟨b, a, a, a⟩, fun h ↦ hab (congrArg GL11.n h)⟩⟩

end ModuleStructure

section Generators
variable (R : Type*) [Semiring R]

/-- The even grading generator `N` with `[N, Q^±] = ±Q^±`. -/
def N : GL11 R := ⟨1, 0, 0, 0⟩

/-- The even central generator `H = [Q^+, Q^-]_+`. -/
def H : GL11 R := ⟨0, 1, 0, 0⟩

/-- The odd raising generator `Q^+`. -/
def QPlus : GL11 R := ⟨0, 0, 1, 0⟩

/-- The odd lowering generator `Q^-`. -/
def QMinus : GL11 R := ⟨0, 0, 0, 1⟩

@[simp, grind =] theorem N_n : (N R).n = 1 := rfl

@[simp, grind =] theorem N_h : (N R).h = 0 := rfl

@[simp, grind =] theorem N_qPlus : (N R).qPlus = 0 := rfl

@[simp, grind =] theorem N_qMinus : (N R).qMinus = 0 := rfl

@[simp, grind =] theorem H_n : (H R).n = 0 := rfl

@[simp, grind =] theorem H_h : (H R).h = 1 := rfl

@[simp, grind =] theorem H_qPlus : (H R).qPlus = 0 := rfl

@[simp, grind =] theorem H_qMinus : (H R).qMinus = 0 := rfl

@[simp, grind =] theorem QPlus_n : (QPlus R).n = 0 := rfl

@[simp, grind =] theorem QPlus_h : (QPlus R).h = 0 := rfl

@[simp, grind =] theorem QPlus_qPlus : (QPlus R).qPlus = 1 := rfl

@[simp, grind =] theorem QPlus_qMinus : (QPlus R).qMinus = 0 := rfl

@[simp, grind =] theorem QMinus_n : (QMinus R).n = 0 := rfl

@[simp, grind =] theorem QMinus_h : (QMinus R).h = 0 := rfl

@[simp, grind =] theorem QMinus_qPlus : (QMinus R).qPlus = 0 := rfl

@[simp, grind =] theorem QMinus_qMinus : (QMinus R).qMinus = 1 := rfl

/-- Canonical basis decomposition of any `x : GL11 R`. -/
theorem basis_decomp (x : GL11 R) :
    x = x.n • N R + x.h • H R + x.qPlus • QPlus R + x.qMinus • QMinus R := by
  ext <;> simp

end Generators

section Grading

/-- The `ZMod 2`-grading on `GL11 R`: even elements have `qPlus = 0, qMinus = 0` and odd
elements have `n = 0, h = 0`. -/
def grading (R : Type*) [CommRing R] (d : ZMod 2) : Submodule R (GL11 R) :=
  if d = 0 then
    { carrier := {x | x.qPlus = 0 ∧ x.qMinus = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦ ⟨by simp [ha1, hb1], by simp [ha2, hb2]⟩
      smul_mem' := fun c _ ⟨ha1, ha2⟩ ↦ ⟨by simp [ha1], by simp [ha2]⟩ }
  else
    { carrier := {x | x.n = 0 ∧ x.h = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦ ⟨by simp [ha1, hb1], by simp [ha2, hb2]⟩
      smul_mem' := fun c _ ⟨ha1, ha2⟩ ↦ ⟨by simp [ha1], by simp [ha2]⟩ }

theorem grading_def (R : Type*) [CommRing R] (d : ZMod 2) :
    grading R d =
      if d = 0 then
        { carrier := {x | x.qPlus = 0 ∧ x.qMinus = 0}
          zero_mem' := ⟨rfl, rfl⟩
          add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦ ⟨by simp [ha1, hb1], by simp [ha2, hb2]⟩
          smul_mem' := fun c _ ⟨ha1, ha2⟩ ↦ ⟨by simp [ha1], by simp [ha2]⟩ }
      else
        { carrier := {x | x.n = 0 ∧ x.h = 0}
          zero_mem' := ⟨rfl, rfl⟩
          add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦ ⟨by simp [ha1, hb1], by simp [ha2, hb2]⟩
          smul_mem' := fun c _ ⟨ha1, ha2⟩ ↦ ⟨by simp [ha1], by simp [ha2]⟩ } := rfl

@[simp, grind =] theorem mem_grading_zero_iff (R : Type*) [CommRing R] {x : GL11 R} :
    x ∈ grading R 0 ↔ x.qPlus = 0 ∧ x.qMinus = 0 := by simp [grading_def]

@[simp, grind =] theorem mem_grading_one_iff (R : Type*) [CommRing R] {x : GL11 R} :
    x ∈ grading R 1 ↔ x.n = 0 ∧ x.h = 0 := by simp [grading_def]

theorem N_mem_zero (R : Type*) [CommRing R] : N R ∈ grading R 0 := by simp

theorem H_mem_zero (R : Type*) [CommRing R] : H R ∈ grading R 0 := by simp

theorem QPlus_mem_one (R : Type*) [CommRing R] : QPlus R ∈ grading R 1 := by simp

theorem QMinus_mem_one (R : Type*) [CommRing R] : QMinus R ∈ grading R 1 := by simp

/-- Computable `DirectSum.Decomposition` for `GL11.grading R`. -/
instance instDecompositionGrading (R : Type*) [CommRing R] :
    DirectSum.Decomposition (grading R) :=
  let evenProj : GL11 R →ₗ[R] ↥(grading R 0) :=
    { toFun := fun x ↦ ⟨⟨x.n, x.h, 0, 0⟩, by simp⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by ext <;> simp
      map_smul' := fun _ _ ↦ Subtype.ext <| by ext <;> simp }
  let oddProj : GL11 R →ₗ[R] ↥(grading R 1) :=
    { toFun := fun x ↦ ⟨⟨0, 0, x.qPlus, x.qMinus⟩, by simp⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by ext <;> simp
      map_smul' := fun _ _ ↦ Subtype.ext <| by ext <;> simp }
  DirectSum.Decomposition.ofLinearMap (grading R)
    ((DirectSum.lof R (ZMod 2) (fun d ↦ ↥(grading R d)) 0).comp evenProj +
      (DirectSum.lof R (ZMod 2) (fun d ↦ ↥(grading R d)) 1).comp oddProj)
    (LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply]
      ext <;> simp [evenProj, oddProj])
    (DirectSum.linearMap_ext R fun d ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one d with rfl | rfl
      · have hy : (y : GL11 R).qPlus = 0 ∧ (y : GL11 R).qMinus = 0 :=
          (mem_grading_zero_iff R).mp y.2
        have he : evenProj (y : GL11 R) = y := Subtype.ext <| by ext <;> simp [evenProj, hy.1, hy.2]
        have ho : oddProj (y : GL11 R) = 0 := Subtype.ext <| by ext <;> simp [oddProj, hy.1, hy.2]
        rw [he, ho, map_zero, add_zero]
      · have hy : (y : GL11 R).n = 0 ∧ (y : GL11 R).h = 0 :=
          (mem_grading_one_iff R).mp y.2
        have he : evenProj (y : GL11 R) = 0 := Subtype.ext <| by ext <;> simp [evenProj, hy.1, hy.2]
        have ho : oddProj (y : GL11 R) = y := Subtype.ext <| by ext <;> simp [oddProj, hy.1, hy.2]
        rw [he, ho, map_zero, zero_add])

end Grading

section LieSuperalgebraInst
variable (R : Type*) [CommRing R]

/-- Canonical `LieSuperalgebra` structure on `(GL11 R, GL11.grading R)` over any commutative ring
`R`, realizing `[N, Q^±] = ±Q^±`, `[Q^+, Q^-] = H`, and `[H, ·] = 0`. -/
instance instLieSuperalgebra : LieSuperalgebra R (grading R) :=
  let bracketFun (x y : GL11 R) : GL11 R :=
    ⟨0,
     x.qPlus * y.qMinus + x.qMinus * y.qPlus,
     x.n * y.qPlus - y.n * x.qPlus,
     -(x.n * y.qMinus - y.n * x.qMinus)⟩
  let bracketBilin : GL11 R →ₗ[R] GL11 R →ₗ[R] GL11 R :=
    LinearMap.mk₂ R bracketFun
      (fun a b c ↦ by ext <;> simp [bracketFun] <;> ring)
      (fun r a b ↦ by ext <;> simp [bracketFun] <;> ring)
      (fun a b c ↦ by ext <;> simp [bracketFun] <;> ring)
      (fun r a b ↦ by ext <;> simp [bracketFun] <;> ring)
  { bracket := bracketBilin
    bracket_mem_grading := fun {i j x y} hx hy ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · have hx0 := (mem_grading_zero_iff R).mp hx; have hy0 := (mem_grading_zero_iff R).mp hy
        simp [bracketBilin, bracketFun, hx0.1, hx0.2, hy0.1, hy0.2]
      · have hx0 := (mem_grading_zero_iff R).mp hx; have hy1 := (mem_grading_one_iff R).mp hy
        simp [bracketBilin, bracketFun, hx0.1, hx0.2, hy1.1]
      · have hx1 := (mem_grading_one_iff R).mp hx; have hy0 := (mem_grading_zero_iff R).mp hy
        simp [bracketBilin, bracketFun, hx1.1, hy0.1, hy0.2]
      · have hx1 := (mem_grading_one_iff R).mp hx; have hy1 := (mem_grading_one_iff R).mp hy
        rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_grading_zero_iff]
        simp [bracketBilin, bracketFun, hx1.1, hy1.1]
    bracket_skew := fun {i j x y} hx hy ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · have hx0 := (mem_grading_zero_iff R).mp hx; have hy0 := (mem_grading_zero_iff R).mp hy
        ext <;> simp [bracketBilin, bracketFun, hx0.1, hx0.2, hy0.1, hy0.2]
      · have hx0 := (mem_grading_zero_iff R).mp hx; have hy1 := (mem_grading_one_iff R).mp hy
        ext <;> simp [bracketBilin, bracketFun, hx0.1, hx0.2, hy1.1]
      · have hx1 := (mem_grading_one_iff R).mp hx; have hy0 := (mem_grading_zero_iff R).mp hy
        ext <;> simp [bracketBilin, bracketFun, hx1.1, hy0.1, hy0.2]
      · have hx1 := (mem_grading_one_iff R).mp hx; have hy1 := (mem_grading_one_iff R).mp hy
        ext <;> simp [bracketBilin, bracketFun, hx1.1, hy1.1]; ring
    bracket_jacobi := fun {i j x y} z hx hy ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · have hx0 := (mem_grading_zero_iff R).mp hx; have hy0 := (mem_grading_zero_iff R).mp hy
        ext <;> simp [bracketBilin, bracketFun, hx0.1, hx0.2, hy0.1, hy0.2] <;> ring
      · have hx0 := (mem_grading_zero_iff R).mp hx; have hy1 := (mem_grading_one_iff R).mp hy
        ext <;> simp [bracketBilin, bracketFun, hx0.1, hx0.2, hy1.1] <;> ring
      · have hx1 := (mem_grading_one_iff R).mp hx; have hy0 := (mem_grading_zero_iff R).mp hy
        ext <;> simp [bracketBilin, bracketFun, hx1.1, hy0.1, hy0.2] <;> ring
      · have hx1 := (mem_grading_one_iff R).mp hx; have hy1 := (mem_grading_one_iff R).mp hy
        ext <;> simp [bracketBilin, bracketFun, hx1.1, hy1.1]; ring }

@[simp, grind =] theorem bracket_n (x y : GL11 R) :
    (bracket (grading R) x y).n = 0 := rfl

@[simp, grind =] theorem bracket_h (x y : GL11 R) :
    (bracket (grading R) x y).h = x.qPlus * y.qMinus + x.qMinus * y.qPlus := rfl

@[simp, grind =] theorem bracket_qPlus (x y : GL11 R) :
    (bracket (grading R) x y).qPlus = x.n * y.qPlus - y.n * x.qPlus := rfl

@[simp, grind =] theorem bracket_qMinus (x y : GL11 R) :
    (bracket (grading R) x y).qMinus = -(x.n * y.qMinus - y.n * x.qMinus) := rfl

@[simp] theorem bracket_N_QPlus : bracket (grading R) (N R) (QPlus R) = QPlus R := by
  ext <;> simp

@[simp] theorem bracket_N_QMinus : bracket (grading R) (N R) (QMinus R) = -QMinus R := by
  ext <;> simp

@[simp] theorem bracket_QPlus_QMinus : bracket (grading R) (QPlus R) (QMinus R) = H R := by
  ext <;> simp

@[simp] theorem bracket_QMinus_QPlus : bracket (grading R) (QMinus R) (QPlus R) = H R := by
  ext <;> simp

@[simp] theorem bracket_H_left (y : GL11 R) : bracket (grading R) (H R) y = 0 := by
  ext <;> simp

@[simp] theorem bracket_H_right (x : GL11 R) : bracket (grading R) x (H R) = 0 := by
  ext <;> simp

@[simp] theorem bracket_QPlus_self : bracket (grading R) (QPlus R) (QPlus R) = 0 := by
  ext <;> simp

@[simp] theorem bracket_QMinus_self : bracket (grading R) (QMinus R) (QMinus R) = 0 := by
  ext <;> simp

/-- `QPlus R` is a homological odd element of `GL11 R` over any commutative ring `R`. -/
theorem isHomologicalOdd_QPlus : IsHomologicalOdd (grading R) (QPlus R) :=
  ⟨QPlus_mem_one R, bracket_QPlus_self R, fun z ↦ by ext <;> simp⟩

/-- `QMinus R` is a homological odd element of `GL11 R` over any commutative ring `R`. -/
theorem isHomologicalOdd_QMinus : IsHomologicalOdd (grading R) (QMinus R) :=
  ⟨QMinus_mem_one R, bracket_QMinus_self R, fun z ↦ by ext <;> simp⟩

/-- The center of `GL11 R` consists precisely of scalar multiples of `H`. -/
@[grind =] theorem mem_centerSubmodule_iff {x : GL11 R} :
    x ∈ centerSubmodule (grading R) ↔ x.n = 0 ∧ x.qPlus = 0 ∧ x.qMinus = 0 := by
  rw [LieSuperalgebra.mem_centerSubmodule_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hn, hp, hm⟩ y ↦ by ext <;> simp [hn, hp, hm]⟩
  have hN := h (N R)
  have hQ := h (QPlus R)
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrArg GL11.qPlus hQ
  · simpa using congrArg GL11.qPlus hN
  · simpa using congrArg GL11.qMinus hN

/-- An element belongs to the derived submodule `[gl(1|1), gl(1|1)]` iff its `N`-coordinate
vanishes. -/
@[simp, grind =] theorem mem_derivedSubmodule_iff {x : GL11 R} :
    x ∈ derivedSubmodule (grading R) ↔ x.n = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hle : derivedSubmodule (grading R) ≤
        { carrier := {z : GL11 R | z.n = 0}
          zero_mem' := rfl
          add_mem' := fun {a b} ha hb ↦ by
            change a.n + b.n = 0
            rw [show a.n = 0 from ha, show b.n = 0 from hb, add_zero]
          smul_mem' := fun c {a} ha ↦ by
            change c * a.n = 0
            rw [show a.n = 0 from ha, mul_zero] } :=
      (derivedSubmodule_le_iff (grading R)).mpr fun a b ↦ rfl
    exact hle hx
  · rw [basis_decomp R x, hx, zero_smul, zero_add]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.smul_mem _ _
        (bracket_QPlus_QMinus R ▸ bracket_mem_derivedSubmodule (grading R) (QPlus R) (QMinus R))
    · exact Submodule.smul_mem _ _
        (bracket_N_QPlus R ▸ bracket_mem_derivedSubmodule (grading R) (N R) (QPlus R))
    · have hmq : QMinus R = -bracket (grading R) (N R) (QMinus R) := by simp
      rw [hmq]
      exact Submodule.smul_mem _ _
        (neg_mem (bracket_mem_derivedSubmodule (grading R) (N R) (QMinus R)))

end LieSuperalgebraInst

/-! ### Two-dimensional supermatrix representations and invariant supertrace form -/

section Representation
variable {R : Type*}

/-- Index parity `(0, 1)` on `Fin 1 ⊕ Fin 1` for `(1|1)`-block supermatrices. -/
def block11Parity : Fin 1 ⊕ Fin 1 → ZMod 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

@[simp, grind =] theorem block11Parity_inl (i : Fin 1) : block11Parity (Sum.inl i) = 0 := rfl

@[simp, grind =] theorem block11Parity_inr (i : Fin 1) : block11Parity (Sum.inr i) = 1 := rfl

section RepMatrix
variable [CommRing R]

/-- The $2$-dimensional $(1|1)$-block supermatrix representation $\rho_{a,e}$ of `GL11 R`:
`repMatrix a e (n, h, q^+, q^-) = [[a n + e h, q^+], [e q^-, (a - 1) n + e h]]`. -/
def repMatrix (a e : R) (x : GL11 R) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ ↦ a * x.n + e * x.h)
    (Matrix.of fun _ _ ↦ x.qPlus)
    (Matrix.of fun _ _ ↦ e * x.qMinus)
    (Matrix.of fun _ _ ↦ (a - 1) * x.n + e * x.h)

theorem repMatrix_def (a e : R) (x : GL11 R) :
    repMatrix a e x =
      Matrix.fromBlocks
        (Matrix.of fun _ _ ↦ a * x.n + e * x.h)
        (Matrix.of fun _ _ ↦ x.qPlus)
        (Matrix.of fun _ _ ↦ e * x.qMinus)
        (Matrix.of fun _ _ ↦ (a - 1) * x.n + e * x.h) := rfl

@[simp, grind =] theorem repMatrix_inl_inl (a e : R) (x : GL11 R) (i j : Fin 1) :
    repMatrix a e x (Sum.inl i) (Sum.inl j) = a * x.n + e * x.h := rfl

@[simp, grind =] theorem repMatrix_inl_inr (a e : R) (x : GL11 R) (i j : Fin 1) :
    repMatrix a e x (Sum.inl i) (Sum.inr j) = x.qPlus := rfl

@[simp, grind =] theorem repMatrix_inr_inl (a e : R) (x : GL11 R) (i j : Fin 1) :
    repMatrix a e x (Sum.inr i) (Sum.inl j) = e * x.qMinus := rfl

@[simp, grind =] theorem repMatrix_inr_inr (a e : R) (x : GL11 R) (i j : Fin 1) :
    repMatrix a e x (Sum.inr i) (Sum.inr j) = (a - 1) * x.n + e * x.h := rfl

/-- Bundled `R`-linear map $\rho_{a,e} : \mathfrak{gl}(1|1) \to_{\mathrm{R}} M_{1|1}(R)$. -/
def repLinear (a e : R) : GL11 R →ₗ[R] Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R where
  toFun := repMatrix a e
  map_add' x y := by
    ext (i | i) (j | j) <;> simp <;> ring
  map_smul' c x := by
    ext (i | i) (j | j) <;> simp <;> ring

@[simp, grind =] theorem repLinear_apply (a e : R) (x : GL11 R) :
    repLinear a e x = repMatrix a e x := rfl

/-- `repMatrix a e` maps homogeneous elements of parity `i` into `matrixParityGrading R
block11Parity i`. -/
theorem repMatrix_mem_grading (a e : R) {i : ZMod 2} {x : GL11 R} (hx : x ∈ grading R i) :
    repMatrix a e x ∈ matrixParityGrading R block11Parity i := by
  intro r s hrs
  rcases eq_zero_or_eq_one i with rfl | rfl
  · have hx0 := (mem_grading_zero_iff R).mp hx
    rcases r with r | r <;> rcases s with s | s
    · exfalso; exact hrs (by simp)
    · simp [hx0.1]
    · simp [hx0.2]
    · exfalso; exact hrs (by simp only [block11Parity_inr]; decide)
  · have hx1 := (mem_grading_one_iff R).mp hx
    rcases r with r | r <;> rcases s with s | s
    · simp [hx1.1, hx1.2]
    · exfalso; exact hrs (by simp)
    · exfalso; exact hrs (by simp)
    · simp [hx1.1, hx1.2]

/-- `repMatrix a e` is a Lie superalgebra representation into `ofGradedAlgebra
(matrixParityGrading R block11Parity)`. -/
theorem repMatrix_bracket (a e : R) (x y : GL11 R) :
    repMatrix a e (bracket (grading R) x y) =
      (ofGradedAlgebra (matrixParityGrading R block11Parity)).bracket
        (repMatrix a e x) (repMatrix a e y) := by
  let ℳ := matrixParityGrading R block11Parity
  have hadd : ∀ u v : GL11 R, repMatrix a e (u + v) = repMatrix a e u + repMatrix a e v :=
    (repLinear a e).map_add
  have hhom : ∀ {i j : ZMod 2} {u v : GL11 R}, u ∈ grading R i → v ∈ grading R j →
      repMatrix a e (bracket (grading R) u v) =
        (ofGradedAlgebra ℳ).bracket (repMatrix a e u) (repMatrix a e v) :=
    fun {i j u v} hu hv ↦ by
      rw [ofGradedAlgebra_bracket_apply_of_mem ℳ (repMatrix_mem_grading a e hu)
        (repMatrix_mem_grading a e hv), supercommutator_def, koszulSign_smul_eq_ite]
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · have hu0 := (mem_grading_zero_iff R).mp hu; have hv0 := (mem_grading_zero_iff R).mp hv
        ext (r | r) (s | s) <;>
          simp [Matrix.mul_apply, Fintype.sum_sum_type, hu0.1, hu0.2, hv0.1, hv0.2] <;> ring
      · have hu0 := (mem_grading_zero_iff R).mp hu; have hv1 := (mem_grading_one_iff R).mp hv
        ext (r | r) (s | s) <;>
          simp [Matrix.mul_apply, Fintype.sum_sum_type, hu0.1, hu0.2, hv1.1, hv1.2] <;> ring
      · have hu1 := (mem_grading_one_iff R).mp hu; have hv0 := (mem_grading_zero_iff R).mp hv
        ext (r | r) (s | s) <;>
          simp [Matrix.mul_apply, Fintype.sum_sum_type, hu1.1, hu1.2, hv0.1, hv0.2] <;> ring
      · have hu1 := (mem_grading_one_iff R).mp hu; have hv1 := (mem_grading_one_iff R).mp hv
        ext (r | r) (s | s) <;>
          simp [Matrix.mul_apply, Fintype.sum_sum_type, hu1.1, hu1.2, hv1.1, hv1.2] <;> ring
  have hx0 := proj_zero_add_proj_one (grading R) x
  have hy0 := proj_zero_add_proj_one (grading R) y
  have hL : repMatrix a e (bracket (grading R) x y) =
      repMatrix a e (bracket (grading R) (proj (grading R) 0 x) (proj (grading R) 0 y)) +
        repMatrix a e (bracket (grading R) (proj (grading R) 1 x) (proj (grading R) 0 y)) +
        (repMatrix a e (bracket (grading R) (proj (grading R) 0 x) (proj (grading R) 1 y)) +
          repMatrix a e (bracket (grading R) (proj (grading R) 1 x) (proj (grading R) 1 y))) := by
    conv_lhs => rw [← hx0, ← hy0]
    simp only [map_add, LinearMap.add_apply, hadd]
  have hR : (ofGradedAlgebra ℳ).bracket (repMatrix a e x) (repMatrix a e y) =
      (ofGradedAlgebra ℳ).bracket (repMatrix a e (proj (grading R) 0 x))
          (repMatrix a e (proj (grading R) 0 y)) +
        (ofGradedAlgebra ℳ).bracket (repMatrix a e (proj (grading R) 1 x))
          (repMatrix a e (proj (grading R) 0 y)) +
        ((ofGradedAlgebra ℳ).bracket (repMatrix a e (proj (grading R) 0 x))
            (repMatrix a e (proj (grading R) 1 y)) +
          (ofGradedAlgebra ℳ).bracket (repMatrix a e (proj (grading R) 1 x))
            (repMatrix a e (proj (grading R) 1 y))) := by
    conv_lhs => rw [← hx0, ← hy0]
    simp only [map_add, LinearMap.add_apply, hadd]
  rw [hL, hR, hhom (proj_mem _ 0 x) (proj_mem _ 0 y), hhom (proj_mem _ 0 x) (proj_mem _ 1 y),
    hhom (proj_mem _ 1 x) (proj_mem _ 0 y), hhom (proj_mem _ 1 x) (proj_mem _ 1 y)]

/-- Matrix supertrace of `repMatrix a e x` equals `x.n` identically in `a` and `e`. -/
@[simp, grind =] theorem matrixSupertrace_repMatrix (a e : R) (x : GL11 R) :
    matrixSupertrace (repMatrix a e x) = x.n := by
  rw [repMatrix_def, matrixSupertrace_fromBlocks]
  simp [Matrix.trace]
  ring

/-- When `2` is invertible in `R`, the canonical symmetric representation
$\rho_e = \rho_{1/2, e}$ sending `N` to $\sigma_z / 2$. -/
def repHalf (e : R) [Invertible (2 : R)] :
    GL11 R →ₗ[R] Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R :=
  repLinear (⅟(2 : R)) e

theorem repHalf_def (e : R) [Invertible (2 : R)] :
    repHalf e = repLinear (⅟(2 : R)) e := rfl

@[simp, grind =] theorem repHalf_apply (e : R) [Invertible (2 : R)] (x : GL11 R) :
    repHalf e x = repMatrix (⅟(2 : R)) e x := rfl

theorem matrixSupertrace_repHalf_H (e : R) [Invertible (2 : R)] :
    matrixSupertrace (repHalf e (H R)) = 0 := by simp

theorem matrixSupertrace_repHalf_QPlus (e : R) [Invertible (2 : R)] :
    matrixSupertrace (repHalf e (QPlus R)) = 0 := by simp

theorem matrixSupertrace_repHalf_QMinus (e : R) [Invertible (2 : R)] :
    matrixSupertrace (repHalf e (QMinus R)) = 0 := by simp

/-- The invariant supertrace bilinear pairing `τ(x, y) := sTr(ρ_{a,e}(x) ρ_{a,e}(y))` on
`GL11 R`. -/
def tau (a e : R) (x y : GL11 R) : R :=
  matrixSupertrace (repMatrix a e x * repMatrix a e y)

theorem tau_def (a e : R) (x y : GL11 R) :
    tau a e x y = matrixSupertrace (repMatrix a e x * repMatrix a e y) := rfl

/-- Explicit closed-form formula for the invariant supertrace bilinear form `tau a e x y`. -/
@[simp, grind =] theorem tau_eq (a e : R) (x y : GL11 R) :
    tau a e x y =
      (2 * a - 1) * x.n * y.n + e * (x.n * y.h + x.h * y.n) +
        e * (x.qPlus * y.qMinus - x.qMinus * y.qPlus) := by
  simp only [tau_def, matrixSupertrace_def, Matrix.trace, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂,
    Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, repMatrix_inl_inl, repMatrix_inl_inr,
    repMatrix_inr_inl, repMatrix_inr_inr, Matrix.diag_apply, Matrix.of_apply]
  ring

/-- In the canonical $a = 1/2$ representation `repHalf e`, the diagonal `(N, N)` entry vanishes
and `tauHalf e x y = e * (x.n * y.h + x.h * y.n + x.qPlus * y.qMinus - x.qMinus * y.qPlus)`. -/
def tauHalf (e : R) [Invertible (2 : R)] (x y : GL11 R) : R :=
  tau (⅟(2 : R)) e x y

@[simp, grind =] theorem tauHalf_eq (e : R) [Invertible (2 : R)] (x y : GL11 R) :
    tauHalf e x y = e * (x.n * y.h + x.h * y.n + x.qPlus * y.qMinus - x.qMinus * y.qPlus) := by
  rw [tauHalf, tau_eq, mul_invOf_self]; ring

theorem tauHalf_N_N (e : R) [Invertible (2 : R)] : tauHalf e (N R) (N R) = 0 := by simp

theorem tauHalf_N_H (e : R) [Invertible (2 : R)] : tauHalf e (N R) (H R) = e := by simp

theorem tauHalf_H_N (e : R) [Invertible (2 : R)] : tauHalf e (H R) (N R) = e := by simp

theorem tauHalf_H_H (e : R) [Invertible (2 : R)] : tauHalf e (H R) (H R) = 0 := by simp

theorem tauHalf_QPlus_QMinus (e : R) [Invertible (2 : R)] :
    tauHalf e (QPlus R) (QMinus R) = e := by simp

theorem tauHalf_QMinus_QPlus (e : R) [Invertible (2 : R)] :
    tauHalf e (QMinus R) (QPlus R) = -e := by simp

/-- Associative-invariant property `τ([x, y], z) = τ(x, [y, z])` for all `x, y, z : GL11 R`. -/
theorem tau_bracket_left (a e : R) (x y z : GL11 R) :
    tau a e (bracket (grading R) x y) z = tau a e x (bracket (grading R) y z) := by
  simp only [tau_eq, bracket_n, bracket_h, bracket_qPlus, bracket_qMinus]
  ring

/-- Graded symmetry `τ(x, y) = (-1)^(i * j) τ(y, x)` for homogeneous `x ∈ 𝔤_i`, `y ∈ 𝔤_j`. -/
theorem tau_symm_of_mem (a e : R) {i j : ZMod 2} {x y : GL11 R}
    (hx : x ∈ grading R i) (hy : y ∈ grading R j) :
    tau a e x y = koszulSign i j • tau a e y x := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · have hx0 := (mem_grading_zero_iff R).mp hx; have hy0 := (mem_grading_zero_iff R).mp hy
    simp [hx0.1, hx0.2, hy0.1, hy0.2]; ring
  · have hx0 := (mem_grading_zero_iff R).mp hx; have hy1 := (mem_grading_one_iff R).mp hy
    simp [hx0.1, hx0.2, hy1.1, hy1.2]
  · have hx1 := (mem_grading_one_iff R).mp hx; have hy0 := (mem_grading_zero_iff R).mp hy
    simp [hx1.1, hx1.2, hy0.1, hy0.2]
  · have hx1 := (mem_grading_one_iff R).mp hx; have hy1 := (mem_grading_one_iff R).mp hy
    simp [hx1.1, hx1.2, hy1.1, hy1.2]; ring

end RepMatrix
end Representation

/-! ### Quadratic Casimir element $C = N H - Q^+ Q^- = [Q^+, N Q^-]_s$ -/

section Casimir
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The quadratic Casimir expression `n * h - qPlus * qMinus` in any associative representation
of `gl(1|1)`. -/
def casimir (n h qPlus qMinus : A) : A := n * h - qPlus * qMinus

theorem casimir_def (n h qPlus qMinus : A) :
    casimir n h qPlus qMinus = n * h - qPlus * qMinus := rfl

/-- If `n, h ∈ 𝒜 0` and `qPlus, qMinus ∈ 𝒜 1`, then `casimir n h qPlus qMinus ∈ 𝒜 0`. -/
theorem casimir_mem_zero {𝒜 : ZMod 2 → Submodule R A} [SetLike.GradedMul 𝒜]
    {n h qPlus qMinus : A} (hn : n ∈ 𝒜 0) (hh : h ∈ 𝒜 0)
    (hp : qPlus ∈ 𝒜 1) (hm : qMinus ∈ 𝒜 1) :
    casimir n h qPlus qMinus ∈ 𝒜 0 := by
  have hp1 : qPlus * qMinus ∈ 𝒜 0 := by
    simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using SetLike.mul_mem_graded hp hm
  exact sub_mem (SetLike.mul_mem_graded hn hh) hp1

/-- **Topological $Q$-exactness of the $\mathfrak{gl}(1|1)$ Casimir**: whenever `[n, q^+] = q^+`
and `q^+ q^- + q^- q^+ = h`, `casimir n h qPlus qMinus = [q^+, n * q^-]_s`. -/
theorem casimir_eq_supercommutator {n h qPlus qMinus : A}
    (hnq : supercommutator 0 1 n qPlus = qPlus)
    (hqp : supercommutator 1 1 qPlus qMinus = h) :
    casimir n h qPlus qMinus = supercommutator 1 1 qPlus (n * qMinus) := by
  rw [supercommutator_zero_left] at hnq
  rw [supercommutator_one_one] at hqp
  rw [supercommutator_one_one, casimir_def]
  have hqn : qPlus * n = n * qPlus - qPlus := by
    calc qPlus * n = n * qPlus - (n * qPlus - qPlus * n) := by abel
      _ = n * qPlus - qPlus := by rw [hnq]
  have hmq : qMinus * qPlus = h - qPlus * qMinus :=
    eq_sub_of_add_eq' hqp
  calc
    n * h - qPlus * qMinus
        = (n * qPlus - qPlus) * qMinus + n * (h - qPlus * qMinus) := by
          simp only [sub_mul, mul_sub, mul_assoc]; abel
    _ = (qPlus * n) * qMinus + n * (qMinus * qPlus) := by rw [← hqn, ← hmq]
    _ = qPlus * (n * qMinus) + (n * qMinus) * qPlus := by simp only [mul_assoc]

/-- Centrality of `casimir n h qPlus qMinus` with respect to all four `gl(1|1)` generators. -/
theorem casimir_commute_generators {n h qPlus qMinus : A}
    (hnqPlus : supercommutator 0 1 n qPlus = qPlus)
    (hnqMinus : supercommutator 0 1 n qMinus = -qMinus)
    (hqp : supercommutator 1 1 qPlus qMinus = h)
    (hqPlus_sq : qPlus * qPlus = 0) (hqMinus_sq : qMinus * qMinus = 0)
    (hnh : Commute n h) (hhp : Commute h qPlus) (hhm : Commute h qMinus) :
    Commute (casimir n h qPlus qMinus) n ∧
      Commute (casimir n h qPlus qMinus) h ∧
      Commute (casimir n h qPlus qMinus) qPlus ∧
      Commute (casimir n h qPlus qMinus) qMinus := by
  rw [supercommutator_zero_left] at hnqPlus hnqMinus
  rw [supercommutator_one_one] at hqp
  have hqn : qPlus * n = n * qPlus - qPlus := by
    calc qPlus * n = n * qPlus - (n * qPlus - qPlus * n) := by abel
      _ = n * qPlus - qPlus := by rw [hnqPlus]
  have hmn : qMinus * n = n * qMinus + qMinus := by
    calc qMinus * n = n * qMinus - (n * qMinus - qMinus * n) := by abel
      _ = n * qMinus - (-qMinus) := by rw [hnqMinus]
      _ = n * qMinus + qMinus := sub_neg_eq_add _ _
  have hmq : qMinus * qPlus = h - qPlus * qMinus := eq_sub_of_add_eq' hqp
  refine ⟨?_, ?_, ?_, ?_⟩
  · change casimir n h qPlus qMinus * n = n * casimir n h qPlus qMinus
    calc
      (n * h - qPlus * qMinus) * n = n * (h * n) - qPlus * (qMinus * n) := by
        simp only [sub_mul, mul_assoc]
      _ = n * (n * h) - qPlus * (n * qMinus + qMinus) := by rw [hnh.symm.eq, hmn]
      _ = n * (n * h) - (qPlus * n) * qMinus - qPlus * qMinus := by
        simp only [mul_add, mul_assoc]; abel
      _ = n * (n * h) - (n * qPlus - qPlus) * qMinus - qPlus * qMinus := by rw [hqn]
      _ = n * (n * h - qPlus * qMinus) := by
        simp only [sub_mul, mul_sub, mul_assoc]; abel
  · change casimir n h qPlus qMinus * h = h * casimir n h qPlus qMinus
    have hpm_h : qPlus * qMinus * h = h * (qPlus * qMinus) := by
      calc qPlus * qMinus * h = qPlus * (qMinus * h) := mul_assoc _ _ _
        _ = qPlus * (h * qMinus) := by rw [hhm.symm.eq]
        _ = (qPlus * h) * qMinus := (mul_assoc _ _ _).symm
        _ = (h * qPlus) * qMinus := by rw [hhp.symm.eq]
        _ = h * (qPlus * qMinus) := mul_assoc _ _ _
    calc (n * h - qPlus * qMinus) * h = n * h * h - qPlus * qMinus * h := sub_mul _ _ _
      _ = h * n * h - h * (qPlus * qMinus) := by rw [hnh.eq, hpm_h]
      _ = h * (n * h - qPlus * qMinus) := by simp only [mul_sub, mul_assoc]
  · change casimir n h qPlus qMinus * qPlus = qPlus * casimir n h qPlus qMinus
    have h1 : qPlus * qMinus * qPlus = qPlus * (h - qPlus * qMinus) := by
      rw [mul_assoc, hmq]
    have h2 : qPlus * (qPlus * qMinus) = 0 := by rw [← mul_assoc, hqPlus_sq, zero_mul]
    calc
      (n * h - qPlus * qMinus) * qPlus = n * (h * qPlus) - qPlus * qMinus * qPlus := by
        simp only [sub_mul, mul_assoc]
      _ = n * (qPlus * h) - qPlus * (h - qPlus * qMinus) := by rw [hhp.symm.eq, h1]
      _ = (n * qPlus - qPlus) * h + qPlus * (qPlus * qMinus) := by
        simp only [sub_mul, mul_sub, mul_assoc]; abel
      _ = (qPlus * n) * h + 0 := by rw [hqn, h2]
      _ = qPlus * (n * h - qPlus * qMinus) := by
        rw [add_zero, mul_sub, mul_assoc, h2, sub_zero]
  · change casimir n h qPlus qMinus * qMinus = qMinus * casimir n h qPlus qMinus
    have h1 : qPlus * qMinus * qMinus = 0 := by rw [mul_assoc, hqMinus_sq, mul_zero]
    have h2 : qMinus * qPlus * qMinus = (h - qPlus * qMinus) * qMinus := by rw [hmq]
    have hnm : n * qMinus = qMinus * n - qMinus := by rw [hmn]; abel
    calc
      (n * h - qPlus * qMinus) * qMinus = n * (h * qMinus) - 0 := by rw [sub_mul, mul_assoc, h1]
      _ = (n * qMinus) * h := by rw [sub_zero, hhm.eq, mul_assoc]
      _ = (qMinus * n - qMinus) * h := by rw [hnm]
      _ = qMinus * (n * h) - qMinus * h := by simp only [sub_mul, mul_assoc]
      _ = qMinus * (n * h) - (qMinus * qPlus * qMinus + qPlus * qMinus * qMinus) := by
        rw [h2, sub_mul, h1, sub_zero, add_zero, hhm.eq]
      _ = qMinus * (n * h - qPlus * qMinus) := by
        rw [h1, add_zero, mul_sub, mul_assoc]

/-- In the 2D representation `repMatrix a e`, the Casimir acts as scalar `(a - 1) * e • 1`. -/
theorem casimir_repMatrix (a e : R) :
    casimir (repMatrix a e (N R)) (repMatrix a e (H R))
      (repMatrix a e (QPlus R)) (repMatrix a e (QMinus R)) =
      ((a - 1) * e) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) := by
  rw [casimir_def]
  ext (i | i) (j | j)
  · simp [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fintype.sum_sum_type]; ring
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fintype.sum_sum_type]

/-- In the canonical $a = 1/2$ representation `repHalf e`, the Casimir acts as scalar
`-(⅟(2 : R) * e) • 1`. -/
theorem casimir_repHalf (e : R) [Invertible (2 : R)] :
    casimir (repHalf e (N R)) (repHalf e (H R))
      (repHalf e (QPlus R)) (repHalf e (QMinus R)) =
      (-(⅟(2 : R) * e)) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) := by
  simp only [repHalf_apply, casimir_repMatrix]
  congr 1
  calc (⅟(2 : R) - 1) * e = (⅟(2 : R) - (2 : R) * ⅟(2 : R)) * e := by rw [mul_invOf_self]
    _ = -(⅟(2 : R) * e) := by ring

end Casimir

/-! ### Non-vacuity and faithfulness witness over $\mathbb{Q}$ -/

section Witness

/-- Over `ℚ`, `repHalf 1` is injective on `GL11 ℚ`, `tauHalf 1` is nondegenerate on `(N, H)` and
`(Q^+, Q^-)` while vanishing on `(N, N)` and `(H, H)`, and the Casimir equals `(-1/2) • 1 ≠ 0`. -/
theorem rat_witness :
    let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
    Function.Injective (repHalf (R := ℚ) 1) ∧
      tauHalf (R := ℚ) 1 (N ℚ) (H ℚ) = 1 ∧
      tauHalf (R := ℚ) 1 (QPlus ℚ) (QMinus ℚ) = 1 ∧
      tauHalf (R := ℚ) 1 (N ℚ) (N ℚ) = 0 ∧
      casimir (repHalf (R := ℚ) 1 (N ℚ)) (repHalf (R := ℚ) 1 (H ℚ))
        (repHalf (R := ℚ) 1 (QPlus ℚ)) (repHalf (R := ℚ) 1 (QMinus ℚ)) ≠ 0 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  refine ⟨fun x y hxy ↦ ?_, by simp, by simp, by simp, ?_⟩
  · have h00 := congrFun (congrFun hxy (Sum.inl 0)) (Sum.inl 0)
    have h01 := congrFun (congrFun hxy (Sum.inl 0)) (Sum.inr 0)
    have h10 := congrFun (congrFun hxy (Sum.inr 0)) (Sum.inl 0)
    have h11 := congrFun (congrFun hxy (Sum.inr 0)) (Sum.inr 0)
    simp only [repHalf_apply, repMatrix_inl_inl, repMatrix_inl_inr, repMatrix_inr_inl,
      repMatrix_inr_inr, one_mul, invOf_eq_inv] at h00 h01 h10 h11
    have hn : x.n = y.n := by linarith
    have hh : x.h = y.h := by linarith
    exact GL11.ext hn hh h01 h10
  · rw [casimir_repHalf (R := ℚ) 1]
    intro h0
    have h00 := congrFun (congrFun h0 (Sum.inl 0)) (Sum.inl 0)
    simp at h00

end Witness

end GL11

end LieSuperalgebra
