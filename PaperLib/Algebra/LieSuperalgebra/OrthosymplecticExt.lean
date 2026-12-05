module

public import PaperLib.Algebra.LieSuperalgebra.Homological
public import PaperLib.Algebra.Superalgebra.CategoricalSupergeometry.Berezinian
public import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# The Orthosymplectic Lie Superalgebra `osp(1|2)`

Rank-`1` orthosymplectic Lie superalgebra `osp(1|2)` over `[CommRing R] [Invertible (2 : R)]`:
carrier `Osp12`, `ZMod 2`-grading `Osp12.grading`, basis `Osp12.basis`, superbracket
`Osp12.bracket`, `LieSuperalgebra` instance, `(2|1)` supermatrix embedding `Osp12.toMatrix`,
even `sl₂` isomorphism `Osp12.sl2ToEvenLieEquiv`, and `ad`-invariant nondegenerate form
`Osp12.supertraceForm`.

## Main declarations

- `LieSuperalgebra.Osp12`, `Osp12.toProdLinearEquiv`, `Osp12.grading`, `Osp12.basis`,
  `Osp12.eq_sum_gens`, `Osp12.bracket`, `Osp12.instLieSuperalgebra`.
- `Osp12.parity`, `Osp12.toMatrix`, `Osp12.toMatrix_mem_grading`, `Osp12.toMatrix_injective`,
  `Osp12.toMatrix_bracket`, `Osp12.EvenLieSubalgebra`, `Osp12.sl2ToOsp12`, `Osp12.sl2ToEven`,
  `Osp12.sl2ToEvenLieEquiv`, `Osp12.isSl2Triple_even`.
- `Osp12.supertraceForm`, `Osp12.supertraceForm_symm`, `Osp12.supertraceForm_bracket_left`,
  `Osp12.supertraceForm_nondegenerate`.
-/

public section
namespace LieSuperalgebra
open Superalgebra

/-! ### 1. Carrier, module structure, `ZMod 2`-grading, and standard generators -/

/-- Elements of `osp(1|2)` over `R`, with even coordinates `(lNeg, lZero, lPos)` along
`(L_{-1}, L_0, L_1)` and odd coordinates `(gNeg, gPos)` along `(G_{-1/2}, G_{1/2})`. -/
@[ext]
structure Osp12 (R : Type*) where
  /-- Coefficient of the even negative root vector `L_{-1}`. -/
  lNeg : R
  /-- Coefficient of the even Cartan element `L_0`. -/
  lZero : R
  /-- Coefficient of the even positive root vector `L_1`. -/
  lPos : R
  /-- Coefficient of the odd negative root vector `G_{-1/2}`. -/
  gNeg : R
  /-- Coefficient of the odd positive root vector `G_{1/2}`. -/
  gPos : R

namespace Osp12

section Zero
variable {R : Type*} [Zero R]
instance instZero : Zero (Osp12 R) := ⟨⟨0, 0, 0, 0, 0⟩⟩

instance instInhabited : Inhabited (Osp12 R) := ⟨0⟩

@[simp] theorem lNeg_zero : (0 : Osp12 R).lNeg = 0 := by rfl

@[simp] theorem lZero_zero : (0 : Osp12 R).lZero = 0 := by rfl

@[simp] theorem lPos_zero : (0 : Osp12 R).lPos = 0 := by rfl

@[simp] theorem gNeg_zero : (0 : Osp12 R).gNeg = 0 := by rfl

@[simp] theorem gPos_zero : (0 : Osp12 R).gPos = 0 := by rfl
end Zero

section AddCommGroup
variable {R : Type*} [AddCommGroup R]
instance instAdd : Add (Osp12 R) := ⟨fun x y ↦
  ⟨x.lNeg + y.lNeg, x.lZero + y.lZero, x.lPos + y.lPos, x.gNeg + y.gNeg, x.gPos + y.gPos⟩⟩

instance instNeg : Neg (Osp12 R) := ⟨fun x ↦ ⟨-x.lNeg, -x.lZero, -x.lPos, -x.gNeg, -x.gPos⟩⟩

instance instSub : Sub (Osp12 R) := ⟨fun x y ↦
  ⟨x.lNeg - y.lNeg, x.lZero - y.lZero, x.lPos - y.lPos, x.gNeg - y.gNeg, x.gPos - y.gPos⟩⟩

@[simp] theorem lNeg_add (x y : Osp12 R) : (x + y).lNeg = x.lNeg + y.lNeg := by rfl

@[simp] theorem lZero_add (x y : Osp12 R) : (x + y).lZero = x.lZero + y.lZero := by rfl

@[simp] theorem lPos_add (x y : Osp12 R) : (x + y).lPos = x.lPos + y.lPos := by rfl

@[simp] theorem gNeg_add (x y : Osp12 R) : (x + y).gNeg = x.gNeg + y.gNeg := by rfl

@[simp] theorem gPos_add (x y : Osp12 R) : (x + y).gPos = x.gPos + y.gPos := by rfl

@[simp] theorem lNeg_neg (x : Osp12 R) : (-x).lNeg = -x.lNeg := by rfl

@[simp] theorem lZero_neg (x : Osp12 R) : (-x).lZero = -x.lZero := by rfl

@[simp] theorem lPos_neg (x : Osp12 R) : (-x).lPos = -x.lPos := by rfl

@[simp] theorem gNeg_neg (x : Osp12 R) : (-x).gNeg = -x.gNeg := by rfl

@[simp] theorem gPos_neg (x : Osp12 R) : (-x).gPos = -x.gPos := by rfl

@[simp] theorem lNeg_sub (x y : Osp12 R) : (x - y).lNeg = x.lNeg - y.lNeg := by rfl

@[simp] theorem lZero_sub (x y : Osp12 R) : (x - y).lZero = x.lZero - y.lZero := by rfl

@[simp] theorem lPos_sub (x y : Osp12 R) : (x - y).lPos = x.lPos - y.lPos := by rfl

@[simp] theorem gNeg_sub (x y : Osp12 R) : (x - y).gNeg = x.gNeg - y.gNeg := by rfl

@[simp] theorem gPos_sub (x y : Osp12 R) : (x - y).gPos = x.gPos - y.gPos := by rfl

/-- Componentwise `AddCommGroup` structure on `Osp12 R`. -/
instance instAddCommGroup : AddCommGroup (Osp12 R) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
end AddCommGroup

section ModuleAndGrading
section SMulLemmas
variable {R : Type*} [Ring R]
instance instSMul : SMul R (Osp12 R) :=
  ⟨fun r x ↦ ⟨r * x.lNeg, r * x.lZero, r * x.lPos, r * x.gNeg, r * x.gPos⟩⟩

@[simp] theorem lNeg_smul (r : R) (x : Osp12 R) : (r • x).lNeg = r * x.lNeg := by rfl

@[simp] theorem lZero_smul (r : R) (x : Osp12 R) : (r • x).lZero = r * x.lZero := by rfl

@[simp] theorem lPos_smul (r : R) (x : Osp12 R) : (r • x).lPos = r * x.lPos := by rfl

@[simp] theorem gNeg_smul (r : R) (x : Osp12 R) : (r • x).gNeg = r * x.gNeg := by rfl

@[simp] theorem gPos_smul (r : R) (x : Osp12 R) : (r • x).gPos = r * x.gPos := by rfl

/-- Componentwise `Module R` structure on `Osp12 R`. -/
instance instModule : Module R (Osp12 R) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp
end SMulLemmas

section GradingDefs
variable (R : Type*) [Ring R]
/-- Canonical `R`-linear isomorphism `Osp12 R ≃ₗ[R] (Fin 3 → R) × (Fin 2 → R)` separating the
even coordinates `(L_{-1}, L_0, L_1)` and odd coordinates `(G_{-1/2}, G_{1/2})`. -/
def toProdLinearEquiv : Osp12 R ≃ₗ[R] (Fin 3 → R) × (Fin 2 → R) where
  toFun x := (![x.lNeg, x.lZero, x.lPos], ![x.gNeg, x.gPos])
  map_add' _ _ := Prod.ext (by ext k; fin_cases k <;> rfl) (by ext k; fin_cases k <;> rfl)
  map_smul' _ _ := Prod.ext (by ext k; fin_cases k <;> rfl) (by ext k; fin_cases k <;> rfl)
  invFun p := ⟨p.1 0, p.1 1, p.1 2, p.2 0, p.2 1⟩
  left_inv _ := rfl
  right_inv _ := Prod.ext (by ext k; fin_cases k <;> rfl) (by ext k; fin_cases k <;> rfl)

/-- Canonical `ZMod 2`-superspace grading on `Osp12 R` with `(L_{-1}, L_0, L_1)` even and
`(G_{-1/2}, G_{1/2})` odd. -/
def grading : ZMod 2 → Submodule R (Osp12 R) :=
  Superalgebra.comapGrading (Superalgebra.prodGrading R (Fin 3 → R) (Fin 2 → R))
    (toProdLinearEquiv R)

theorem grading_def : grading R = Superalgebra.comapGrading
    (Superalgebra.prodGrading R (Fin 3 → R) (Fin 2 → R)) (toProdLinearEquiv R) := by rfl

instance instDecompositionGrading : DirectSum.Decomposition (grading R) :=
  grading_def R ▸ Superalgebra.instDecompositionComapGrading
    (Superalgebra.prodGrading R (Fin 3 → R) (Fin 2 → R)) (toProdLinearEquiv R)
end GradingDefs

section GradingLemmas
variable {R : Type*} [Ring R]
@[simp, grind =] theorem toProdLinearEquiv_apply (x : Osp12 R) :
    toProdLinearEquiv R x = (![x.lNeg, x.lZero, x.lPos], ![x.gNeg, x.gPos]) := by rfl

@[simp, grind =] theorem toProdLinearEquiv_symm_apply (p : (Fin 3 → R) × (Fin 2 → R)) :
    (toProdLinearEquiv R).symm p = ⟨p.1 0, p.1 1, p.1 2, p.2 0, p.2 1⟩ := by rfl

@[simp, grind =] theorem mem_grading_zero_iff {x : Osp12 R} :
    x ∈ grading R 0 ↔ x.gNeg = 0 ∧ x.gPos = 0 := by
  rw [grading_def, Superalgebra.mem_comapGrading_iff, Superalgebra.mem_prodGrading_zero_iff,
    toProdLinearEquiv_apply]; simp [funext_iff, Fin.forall_fin_two]

@[simp, grind =] theorem mem_grading_one_iff {x : Osp12 R} :
    x ∈ grading R 1 ↔ x.lNeg = 0 ∧ x.lZero = 0 ∧ x.lPos = 0 := by
  rw [grading_def, Superalgebra.mem_comapGrading_iff, Superalgebra.mem_prodGrading_one_iff,
    toProdLinearEquiv_apply]; simp [funext_iff, Fin.forall_fin_succ]

private lemma eq_even_add_odd (x : Osp12 R) :
    x = (⟨x.lNeg, x.lZero, x.lPos, 0, 0⟩ : Osp12 R) + ⟨0, 0, 0, x.gNeg, x.gPos⟩ := by ext <;> simp

@[simp, grind =] theorem proj_grading_zero (x : Osp12 R) :
    Superalgebra.proj (grading R) 0 x = ⟨x.lNeg, x.lZero, x.lPos, 0, 0⟩ := by
  nth_rw 1 [eq_even_add_odd x]
  rw [map_add, Superalgebra.proj_of_mem_same _ (by simp), Superalgebra.proj_of_mem_ne _
    (by simp : (⟨0, 0, 0, x.gNeg, x.gPos⟩ : Osp12 R) ∈ grading R 1) (by decide), add_zero]

@[simp, grind =] theorem proj_grading_one (x : Osp12 R) :
    Superalgebra.proj (grading R) 1 x = ⟨0, 0, 0, x.gNeg, x.gPos⟩ := by
  nth_rw 1 [eq_even_add_odd x]
  rw [map_add, Superalgebra.proj_of_mem_ne _ (by simp : (⟨x.lNeg, x.lZero, x.lPos, 0, 0⟩ :
    Osp12 R) ∈ grading R 0) (by decide), Superalgebra.proj_of_mem_same _ (by simp), zero_add]
end GradingLemmas
end ModuleAndGrading

section GeneratorsAndBasis
variable (R : Type*) [Zero R] [One R]
/-- Standard even generator `L_{-1}` of `Osp12 R`. -/
def lNegGen : Osp12 R := ⟨1, 0, 0, 0, 0⟩

/-- Standard even Cartan generator `L_0` of `Osp12 R`. -/
def lZeroGen : Osp12 R := ⟨0, 1, 0, 0, 0⟩

/-- Standard even generator `L_1` of `Osp12 R`. -/
def lPosGen : Osp12 R := ⟨0, 0, 1, 0, 0⟩

/-- Standard odd generator `G_{-1/2}` of `Osp12 R`. -/
def gNegGen : Osp12 R := ⟨0, 0, 0, 1, 0⟩

/-- Standard odd generator `G_{1/2}` of `Osp12 R`. -/
def gPosGen : Osp12 R := ⟨0, 0, 0, 0, 1⟩

theorem lNegGen_def : lNegGen R = ⟨1, 0, 0, 0, 0⟩ := by rfl

theorem lZeroGen_def : lZeroGen R = ⟨0, 1, 0, 0, 0⟩ := by rfl

theorem lPosGen_def : lPosGen R = ⟨0, 0, 1, 0, 0⟩ := by rfl

theorem gNegGen_def : gNegGen R = ⟨0, 0, 0, 1, 0⟩ := by rfl

theorem gPosGen_def : gPosGen R = ⟨0, 0, 0, 0, 1⟩ := by rfl
end GeneratorsAndBasis

section Basis
section BasisDefs
variable (R : Type*) [Ring R]
theorem lNegGen_mem_zero : lNegGen R ∈ grading R 0 := by rw [lNegGen_def]; simp

theorem lZeroGen_mem_zero : lZeroGen R ∈ grading R 0 := by rw [lZeroGen_def]; simp

theorem lPosGen_mem_zero : lPosGen R ∈ grading R 0 := by rw [lPosGen_def]; simp

theorem gNegGen_mem_one : gNegGen R ∈ grading R 1 := by rw [gNegGen_def]; simp

theorem gPosGen_mem_one : gPosGen R ∈ grading R 1 := by rw [gPosGen_def]; simp

/-- Standard ordered `R`-basis `(L_{-1}, L_0, L_1, G_{-1/2}, G_{1/2})` of `Osp12 R`. -/
noncomputable def basis : Module.Basis (Fin 5) R (Osp12 R) :=
  Module.Basis.ofEquivFun
    { toFun := fun x ↦ ![x.lNeg, x.lZero, x.lPos, x.gNeg, x.gPos]
      map_add' := fun _ _ ↦ by ext k; fin_cases k <;> rfl
      map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> rfl
      invFun := fun v ↦ ⟨v 0, v 1, v 2, v 3, v 4⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by ext k; fin_cases k <;> rfl }

theorem basis_apply (k : Fin 5) :
    basis R k = ![lNegGen R, lZeroGen R, lPosGen R, gNegGen R, gPosGen R] k := by
  rw [basis, Module.Basis.coe_ofEquivFun, lNegGen_def, lZeroGen_def, lPosGen_def, gNegGen_def,
    gPosGen_def]
  fin_cases k <;> exact Osp12.ext (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
    (by simp; rfl)

@[simp] theorem basis_zero : basis R 0 = lNegGen R := basis_apply R 0

@[simp] theorem basis_one : basis R 1 = lZeroGen R := basis_apply R 1

@[simp] theorem basis_two : basis R 2 = lPosGen R := basis_apply R 2

@[simp] theorem basis_three : basis R 3 = gNegGen R := basis_apply R 3

@[simp] theorem basis_four : basis R 4 = gPosGen R := basis_apply R 4
end BasisDefs
section BasisLemmas
variable {R : Type*} [Ring R]
@[simp, grind =] theorem basis_repr_apply (x : Osp12 R) (k : Fin 5) :
    (basis R).repr x k = ![x.lNeg, x.lZero, x.lPos, x.gNeg, x.gPos] k := by rfl

/-- Expansion of any element of `Osp12 R` in terms of the five standard generators. -/
theorem eq_sum_gens (x : Osp12 R) :
    x = x.lNeg • lNegGen R + x.lZero • lZeroGen R + x.lPos • lPosGen R +
      x.gNeg • gNegGen R + x.gPos • gPosGen R := by
  rw [lNegGen_def, lZeroGen_def, lPosGen_def, gNegGen_def, gPosGen_def]; ext <;> simp
end BasisLemmas
end Basis

/-! ### 2. Superbracket, 3x3 supermatrix representation, and Lie superalgebra axioms -/

section BracketAndMatrix
variable {R : Type*} [CommRing R] [Invertible (2 : R)]
private lemma two_mul_invOf_two : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2

/-- `R`-bilinear superbracket on `Osp12 R` satisfying `[L_m, L_n] = (m - n) L_{m+n}`,
`[L_m, G_p] = (m/2 - p) G_{m+p}`, and `[G_p, G_q] = -2 L_{p+q}`. -/
def bracket : Osp12 R →ₗ[R] Osp12 R →ₗ[R] Osp12 R :=
  LinearMap.mk₂ R (fun x y ↦
    { lNeg := x.lZero * y.lNeg - x.lNeg * y.lZero - (2 : R) * (x.gNeg * y.gNeg)
      lZero := (2 : R) * (x.lPos * y.lNeg - x.lNeg * y.lPos - x.gPos * y.gNeg - x.gNeg * y.gPos)
      lPos := x.lPos * y.lZero - x.lZero * y.lPos - (2 : R) * (x.gPos * y.gPos)
      gNeg := ⅟(2 : R) * (x.lZero * y.gNeg - x.gNeg * y.lZero) +
        (x.gPos * y.lNeg - x.lNeg * y.gPos)
      gPos := ⅟(2 : R) * (x.gPos * y.lZero - x.lZero * y.gPos) +
        (x.lPos * y.gNeg - x.gNeg * y.lPos) })
    (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)

@[simp] theorem lNeg_bracket (x y : Osp12 R) : (bracket x y).lNeg =
    x.lZero * y.lNeg - x.lNeg * y.lZero - (2 : R) * (x.gNeg * y.gNeg) := by rfl

@[simp] theorem lZero_bracket (x y : Osp12 R) : (bracket x y).lZero =
    (2 : R) * (x.lPos * y.lNeg - x.lNeg * y.lPos - x.gPos * y.gNeg - x.gNeg * y.gPos) := by rfl

@[simp] theorem lPos_bracket (x y : Osp12 R) : (bracket x y).lPos =
    x.lPos * y.lZero - x.lZero * y.lPos - (2 : R) * (x.gPos * y.gPos) := by rfl

@[simp] theorem gNeg_bracket (x y : Osp12 R) : (bracket x y).gNeg = ⅟(2 : R) *
    (x.lZero * y.gNeg - x.gNeg * y.lZero) + (x.gPos * y.lNeg - x.lNeg * y.gPos) := by rfl

@[simp] theorem gPos_bracket (x y : Osp12 R) : (bracket x y).gPos = ⅟(2 : R) *
    (x.gPos * y.lZero - x.lZero * y.gPos) + (x.lPos * y.gNeg - x.gNeg * y.lPos) := by rfl

@[simp] theorem bracket_lPosGen_lZeroGen : bracket (lPosGen R) (lZeroGen R) = lPosGen R := by
  rw [lPosGen_def, lZeroGen_def]; ext <;> simp

@[simp] theorem bracket_lNegGen_lZeroGen : bracket (lNegGen R) (lZeroGen R) = -lNegGen R := by
  rw [lNegGen_def, lZeroGen_def]; ext <;> simp

@[simp] theorem bracket_lPosGen_lNegGen :
    bracket (lPosGen R) (lNegGen R) = (2 : R) • lZeroGen R := by
  rw [lPosGen_def, lNegGen_def, lZeroGen_def]; ext <;> simp

@[simp] theorem bracket_lPosGen_gPosGen : bracket (lPosGen R) (gPosGen R) = 0 := by
  rw [lPosGen_def, gPosGen_def]; ext <;> simp

@[simp] theorem bracket_lPosGen_gNegGen : bracket (lPosGen R) (gNegGen R) = gPosGen R := by
  rw [lPosGen_def, gNegGen_def, gPosGen_def]; ext <;> simp

@[simp] theorem bracket_lZeroGen_gPosGen :
    bracket (lZeroGen R) (gPosGen R) = -(⅟(2 : R) • gPosGen R) := by
  rw [lZeroGen_def, gPosGen_def]; ext <;> simp

@[simp] theorem bracket_lZeroGen_gNegGen :
    bracket (lZeroGen R) (gNegGen R) = ⅟(2 : R) • gNegGen R := by
  rw [lZeroGen_def, gNegGen_def]; ext <;> simp

@[simp] theorem bracket_lNegGen_gPosGen : bracket (lNegGen R) (gPosGen R) = -gNegGen R := by
  rw [lNegGen_def, gPosGen_def, gNegGen_def]; ext <;> simp

@[simp] theorem bracket_lNegGen_gNegGen : bracket (lNegGen R) (gNegGen R) = 0 := by
  rw [lNegGen_def, gNegGen_def]; ext <;> simp

@[simp] theorem bracket_gPosGen_gPosGen :
    bracket (gPosGen R) (gPosGen R) = -((2 : R) • lPosGen R) := by
  rw [gPosGen_def, lPosGen_def]; ext <;> simp

@[simp] theorem bracket_gNegGen_gNegGen :
    bracket (gNegGen R) (gNegGen R) = -((2 : R) • lNegGen R) := by
  rw [gNegGen_def, lNegGen_def]; ext <;> simp

@[simp] theorem bracket_gPosGen_gNegGen :
    bracket (gPosGen R) (gNegGen R) = -((2 : R) • lZeroGen R) := by
  rw [gPosGen_def, gNegGen_def, lZeroGen_def]; ext <;> simp

@[simp] theorem bracket_gNegGen_gPosGen :
    bracket (gNegGen R) (gPosGen R) = -((2 : R) • lZeroGen R) := by
  rw [gNegGen_def, gPosGen_def, lZeroGen_def]; ext <;> simp

/-- The `(2|1)` block parity map `Fin 2 ⊕ Unit → ZMod 2` sending `Sum.inl _` to `0` and
`Sum.inr ()` to `1`. -/
def parity : Fin 2 ⊕ Unit → ZMod 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

theorem parity_def : parity = Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) := by rfl

@[simp, grind =] theorem parity_inl (i : Fin 2) : parity (Sum.inl i) = 0 := by rfl

@[simp, grind =] theorem parity_inr (u : Unit) : parity (Sum.inr u) = 1 := by rfl

/-- Faithful `(2|1)` supermatrix representation `Osp12 R →ₗ[R] Matrix (Fin 2 ⊕ Unit) ... R`. -/
def toMatrix : Osp12 R →ₗ[R] Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) R where
  toFun x := Matrix.fromBlocks
    (Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then ⅟(2 : R) * x.lZero else -x.lNeg)
      else (if j = 0 then x.lPos else -(⅟(2 : R) * x.lZero)))
    (Matrix.of fun i _ ↦ if i = 0 then x.gNeg else x.gPos)
    (Matrix.of fun _ j ↦ if j = 0 then -x.gPos else x.gNeg) 0
  map_add' _ _ := by ext a b; fin_cases a <;> fin_cases b <;> simp [mul_add, add_comm]
  map_smul' _ _ := by ext a b; fin_cases a <;> fin_cases b <;> simp [mul_left_comm]

@[simp] theorem toMatrix_inl_inl (x : Osp12 R) (i j : Fin 2) :
    toMatrix x (Sum.inl i) (Sum.inl j) =
      if i = 0 then (if j = 0 then ⅟(2 : R) * x.lZero else -x.lNeg)
      else (if j = 0 then x.lPos else -(⅟(2 : R) * x.lZero)) := by rfl

@[simp] theorem toMatrix_inl_inr (x : Osp12 R) (i : Fin 2) (u : Unit) :
    toMatrix x (Sum.inl i) (Sum.inr u) = if i = 0 then x.gNeg else x.gPos := by rfl

@[simp] theorem toMatrix_inr_inl (x : Osp12 R) (u : Unit) (j : Fin 2) :
    toMatrix x (Sum.inr u) (Sum.inl j) = if j = 0 then -x.gPos else x.gNeg := by rfl

@[simp] theorem toMatrix_inr_inr (x : Osp12 R) (u v : Unit) :
    toMatrix x (Sum.inr u) (Sum.inr v) = 0 := by rfl

theorem toMatrix_lPosGen :
    toMatrix (lPosGen R) = Matrix.single (Sum.inl 1) (Sum.inl 0) (1 : R) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [lPosGen_def, Matrix.single]

theorem toMatrix_lNegGen :
    toMatrix (lNegGen R) = -Matrix.single (Sum.inl 0) (Sum.inl 1) (1 : R) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [lNegGen_def, Matrix.single]

theorem toMatrix_lZeroGen : toMatrix (lZeroGen R) = Matrix.single (Sum.inl 0) (Sum.inl 0)
    (⅟(2 : R)) - Matrix.single (Sum.inl 1) (Sum.inl 1) (⅟(2 : R)) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [lZeroGen_def, Matrix.single]

theorem toMatrix_gPosGen : toMatrix (gPosGen R) = Matrix.single (Sum.inl 1) (Sum.inr ())
    (1 : R) - Matrix.single (Sum.inr ()) (Sum.inl 0) (1 : R) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [gPosGen_def, Matrix.single]

theorem toMatrix_gNegGen : toMatrix (gNegGen R) = Matrix.single (Sum.inl 0) (Sum.inr ())
    (1 : R) + Matrix.single (Sum.inr ()) (Sum.inl 1) (1 : R) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [gNegGen_def, Matrix.single]

/-- `toMatrix` maps homogeneous elements of `Osp12 R` into `matrixParityGrading R parity`. -/
theorem toMatrix_mem_grading {i : ZMod 2} {x : Osp12 R} (hx : x ∈ grading R i) :
    toMatrix x ∈ matrixParityGrading R parity i := by
  rw [mem_matrixParityGrading_iff]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [mem_grading_zero_iff] at hx; intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  · rw [mem_grading_one_iff] at hx; intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

/-- `toMatrix` is injective over any commutative ring `R` in which `2` is invertible. -/
theorem toMatrix_injective : Function.Injective (toMatrix (R := R)) := fun x y hxy ↦ by
  have e (p q) := congrArg (fun M : Matrix _ _ R ↦ M p q) hxy
  have h1 := e (Sum.inl 0) (Sum.inl 1); have h0 := e (Sum.inl 0) (Sum.inl 0)
  have h2 := e (Sum.inl 1) (Sum.inl 0); have h3 := e (Sum.inl 0) (Sum.inr ())
  have h4 := e (Sum.inl 1) (Sum.inr ())
  simp only [toMatrix_inl_inl, toMatrix_inl_inr, ↓reduceIte, one_ne_zero, neg_inj]
    at h1 h0 h2 h3 h4
  have h0' : x.lZero = y.lZero := by
    simpa [← mul_assoc, two_mul_invOf_two] using congrArg ((2 : R) * ·) h0
  exact Osp12.ext h1 h0' h2 h3 h4

private lemma toMatrix_bracket_mem {i j : ZMod 2} {x y : Osp12 R}
    (hx : x ∈ grading R i) (hy : y ∈ grading R j) :
    toMatrix (bracket x y) =
      (ofGradedAlgebra (matrixParityGrading R parity)).bracket (toMatrix x) (toMatrix y) := by
  rw [ofGradedAlgebra_bracket_apply_of_mem _ (toMatrix_mem_grading hx) (toMatrix_mem_grading hy),
    supercommutator_def]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  on_goal 1 => rw [mem_grading_zero_iff] at hx hy; simp only [koszulSign_zero_left, one_smul]
  on_goal 2 =>
    rw [mem_grading_zero_iff] at hx; rw [mem_grading_one_iff] at hy
    simp only [koszulSign_zero_left, one_smul]
  on_goal 3 =>
    rw [mem_grading_one_iff] at hx; rw [mem_grading_zero_iff] at hy
    simp only [koszulSign_zero_right, one_smul]
  on_goal 4 =>
    rw [mem_grading_one_iff] at hx hy
    rw [koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add]
  all_goals
    ext a b; fin_cases a <;> fin_cases b <;>
      simp_all [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;>
      ring_nf <;> simp [mul_assoc]

/-- `toMatrix` preserves the superbracket into
`ofGradedAlgebra (matrixParityGrading R parity)`. -/
theorem toMatrix_bracket (x y : Osp12 R) :
    toMatrix (bracket x y) =
      (ofGradedAlgebra (matrixParityGrading R parity)).bracket (toMatrix x) (toMatrix y) := by
  have h : LinearMap.compr₂ bracket toMatrix = LinearMap.compl₂
      ((ofGradedAlgebra (matrixParityGrading R parity)).bracket.comp toMatrix) toMatrix :=
    Superalgebra.linearMap_ext_of_mem (grading R) fun _ _ hx ↦
      Superalgebra.linearMap_ext_of_mem (grading R) fun _ _ hy ↦ toMatrix_bracket_mem hx hy
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- The superbracket preserves the `ZMod 2`-grading `Osp12.grading R`. -/
theorem bracket_mem_grading {i j : ZMod 2} {x y : Osp12 R}
    (hx : x ∈ grading R i) (hy : y ∈ grading R j) : bracket x y ∈ grading R (i + j) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    simp_all

private lemma map_units_smul_osp (u : ℤˣ) (x : Osp12 R) : toMatrix (u • x) = u • toMatrix x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Canonical `LieSuperalgebra R (grading R)` instance on `Osp12 R`. -/
instance instLieSuperalgebra : LieSuperalgebra R (grading R) where
  bracket := bracket
  bracket_mem_grading := fun {_ _ _ _} hx hy ↦ bracket_mem_grading hx hy
  bracket_skew := fun {i j x y} hx hy ↦ toMatrix_injective <| by
    rw [toMatrix_bracket, map_neg, map_units_smul_osp, toMatrix_bracket]
    exact (ofGradedAlgebra (matrixParityGrading R parity)).bracket_skew
      (toMatrix_mem_grading hx) (toMatrix_mem_grading hy)
  bracket_jacobi := fun {i j x y} z hx hy ↦ toMatrix_injective <| by
    simp only [map_add, map_units_smul_osp, toMatrix_bracket]
    exact (ofGradedAlgebra (matrixParityGrading R parity)).bracket_jacobi (toMatrix z)
      (toMatrix_mem_grading hx) (toMatrix_mem_grading hy)

@[simp, grind =] theorem lieSuperalgebra_bracket_eq : LieSuperalgebra.bracket (grading R) =
    (bracket : Osp12 R →ₗ[R] Osp12 R →ₗ[R] Osp12 R) := by rfl
end BracketAndMatrix

/-! ### 3. Even `sl_2` Lie subalgebra isomorphism -/

section EvenSl2
/-- Bundled even Lie subalgebra `grading R 0` of `Osp12 R`, avoiding orphan global instances on
`↥(grading R 0)`. -/
@[ext]
structure EvenLieSubalgebra (R : Type*) [Ring R] where
  /-- Underlying element of `Osp12 R`. -/
  val : Osp12 R
  /-- Proof that `val` belongs to the even piece `grading R 0`. -/
  mem_zero : val ∈ grading R 0

namespace EvenLieSubalgebra
section EvenLinear
variable {R : Type*} [Ring R]
instance instZero : Zero (EvenLieSubalgebra R) := ⟨⟨0, zero_mem _⟩⟩

instance instInhabited : Inhabited (EvenLieSubalgebra R) := ⟨0⟩

instance instAdd : Add (EvenLieSubalgebra R) :=
  ⟨fun x y ↦ ⟨x.val + y.val, add_mem x.mem_zero y.mem_zero⟩⟩

instance instNeg : Neg (EvenLieSubalgebra R) := ⟨fun x ↦ ⟨-x.val, neg_mem x.mem_zero⟩⟩

instance instSub : Sub (EvenLieSubalgebra R) :=
  ⟨fun x y ↦ ⟨x.val - y.val, sub_mem x.mem_zero y.mem_zero⟩⟩

instance instSMul : SMul R (EvenLieSubalgebra R) :=
  ⟨fun r x ↦ ⟨r • x.val, Submodule.smul_mem _ r x.mem_zero⟩⟩

@[simp] theorem val_zero : (0 : EvenLieSubalgebra R).val = 0 := by rfl

@[simp] theorem val_add (x y : EvenLieSubalgebra R) : (x + y).val = x.val + y.val := by rfl

@[simp] theorem val_neg (x : EvenLieSubalgebra R) : (-x).val = -x.val := by rfl

@[simp] theorem val_sub (x y : EvenLieSubalgebra R) : (x - y).val = x.val - y.val := by rfl

@[simp] theorem val_smul (r : R) (x : EvenLieSubalgebra R) : (r • x).val = r • x.val := by rfl

instance instAddCommGroup : AddCommGroup (EvenLieSubalgebra R) where
  add_assoc _ _ _ := EvenLieSubalgebra.ext (add_assoc _ _ _)
  zero_add _ := EvenLieSubalgebra.ext (zero_add _)
  add_zero _ := EvenLieSubalgebra.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := EvenLieSubalgebra.ext (neg_add_cancel _)
  add_comm _ _ := EvenLieSubalgebra.ext (add_comm _ _)
  sub_eq_add_neg _ _ := EvenLieSubalgebra.ext (sub_eq_add_neg _ _)

instance instModule : Module R (EvenLieSubalgebra R) where
  one_smul _ := EvenLieSubalgebra.ext (one_smul _ _)
  mul_smul _ _ _ := EvenLieSubalgebra.ext (mul_smul _ _ _)
  smul_zero _ := EvenLieSubalgebra.ext (smul_zero _)
  smul_add _ _ _ := EvenLieSubalgebra.ext (smul_add _ _ _)
  add_smul _ _ _ := EvenLieSubalgebra.ext (add_smul _ _ _)
  zero_smul _ := EvenLieSubalgebra.ext (zero_smul _ _)
end EvenLinear
end EvenLieSubalgebra

section EvenLieMap
variable {R : Type*} [CommRing R]
/-- Canonical `R`-linear embedding of `sl (Fin 2) R` into `Osp12 R`, mapping `(E, F, H)` to
`(-L_{-1}, L_1, 2 L_0)`. -/
def sl2ToOsp12 : LieAlgebra.SpecialLinear.sl (Fin 2) R →ₗ[R] Osp12 R where
  toFun A := ⟨-A.val 0 1, (2 : R) * A.val 0 0, A.val 1 0, 0, 0⟩
  map_add' _ _ := by ext <;> simp [mul_add, add_comm]
  map_smul' _ _ := by ext <;> simp [mul_left_comm]

@[simp, grind =] theorem sl2ToOsp12_apply (A : LieAlgebra.SpecialLinear.sl (Fin 2) R) :
    sl2ToOsp12 A = ⟨-A.val 0 1, (2 : R) * A.val 0 0, A.val 1 0, 0, 0⟩ := by rfl

theorem sl2ToOsp12_mem_zero (A : LieAlgebra.SpecialLinear.sl (Fin 2) R) :
    sl2ToOsp12 A ∈ grading R 0 := by simp

theorem sl2ToOsp12_slFinTwoBasis_zero : sl2ToOsp12 (TauCeti.slFinTwoBasis R 0) = -lNegGen R := by
  rw [lNegGen_def]; ext <;> simp [TauCeti.slFinTwoBasis_zero]

theorem sl2ToOsp12_slFinTwoBasis_one : sl2ToOsp12 (TauCeti.slFinTwoBasis R 1) = lPosGen R := by
  rw [lPosGen_def]; ext <;> simp [TauCeti.slFinTwoBasis_one]

theorem sl2ToOsp12_slFinTwoBasis_two :
    sl2ToOsp12 (TauCeti.slFinTwoBasis R 2) = (2 : R) • lZeroGen R := by
  rw [lZeroGen_def]; ext <;> simp [TauCeti.slFinTwoBasis_two]

/-- Canonical `R`-linear isomorphism `sl (Fin 2) R →ₗ[R] ↥(grading R 0)`. -/
def sl2ToEven : LieAlgebra.SpecialLinear.sl (Fin 2) R →ₗ[R] ↥(grading R 0) :=
  (sl2ToOsp12 (R := R)).codRestrict (grading R 0) sl2ToOsp12_mem_zero

@[simp, grind =] theorem coe_sl2ToEven_apply (A : LieAlgebra.SpecialLinear.sl (Fin 2) R) :
    (sl2ToEven A : Osp12 R) = sl2ToOsp12 A := by rfl
end EvenLieMap

section EvenInstances
variable {R : Type*} [CommRing R] [Invertible (2 : R)]
instance EvenLieSubalgebra.instBracket : Bracket (EvenLieSubalgebra R) (EvenLieSubalgebra R) :=
  ⟨fun x y ↦ ⟨bracket x.val y.val, by
    simpa only [zero_add] using bracket_mem_grading x.mem_zero y.mem_zero⟩⟩

@[simp] theorem EvenLieSubalgebra.val_lie (x y : EvenLieSubalgebra R) :
    ⁅x, y⁆.val = bracket x.val y.val := by rfl

instance EvenLieSubalgebra.instLieRing : LieRing (EvenLieSubalgebra R) where
  add_lie _ _ _ := EvenLieSubalgebra.ext (by simp)
  lie_add _ _ _ := EvenLieSubalgebra.ext (by simp)
  lie_self x := EvenLieSubalgebra.ext (by
    simpa using LieSuperalgebra.bracket_self_eq_zero_of_mem_zero (grading R) x.mem_zero)
  leibniz_lie x y z := EvenLieSubalgebra.ext <| by
    have h := LieSuperalgebra.bracket_jacobi (ℒ := grading R) z.val x.mem_zero y.mem_zero
    simp only [lieSuperalgebra_bracket_eq, koszulSign_zero_left, one_smul] at h
    simpa [sub_eq_add_neg] using h

instance EvenLieSubalgebra.instLieAlgebra : LieAlgebra R (EvenLieSubalgebra R) where
  lie_smul _ _ _ := EvenLieSubalgebra.ext (by simp)

theorem toMatrix_sl2ToOsp12 (A : LieAlgebra.SpecialLinear.sl (Fin 2) R) :
    toMatrix (sl2ToOsp12 A) = Matrix.fromBlocks A.val 0 0 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [← mul_assoc]

theorem sl2ToOsp12_bracket (A B : LieAlgebra.SpecialLinear.sl (Fin 2) R) :
    sl2ToOsp12 ⁅A, B⁆ = bracket (sl2ToOsp12 A) (sl2ToOsp12 B) := toMatrix_injective <| by
  rw [toMatrix_sl2ToOsp12, toMatrix_bracket,
    ofGradedAlgebra_bracket_apply_of_mem _ (toMatrix_mem_grading (sl2ToOsp12_mem_zero A))
      (toMatrix_mem_grading (sl2ToOsp12_mem_zero B)),
    supercommutator_def, koszulSign_zero_left, one_smul, toMatrix_sl2ToOsp12,
    toMatrix_sl2ToOsp12, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Ring.lie_def]

private def osp12ToSl2 (x : Osp12 R) : LieAlgebra.SpecialLinear.sl (Fin 2) R :=
  ⟨Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then ⅟(2 : R) * x.lZero else -x.lNeg)
      else (if j = 0 then x.lPos else -(⅟(2 : R) * x.lZero)),
    by simp [Matrix.trace_fin_two]⟩

/-- Lie algebra isomorphism `sl (Fin 2) R ≃ₗ⁅R⁆ EvenLieSubalgebra R` onto the even part of
`Osp12 R`. -/
def sl2ToEvenLieEquiv : LieAlgebra.SpecialLinear.sl (Fin 2) R ≃ₗ⁅R⁆ EvenLieSubalgebra R where
  toFun A := ⟨sl2ToOsp12 A, sl2ToOsp12_mem_zero A⟩
  map_add' A B := EvenLieSubalgebra.ext (sl2ToOsp12.map_add A B)
  map_smul' r A := EvenLieSubalgebra.ext (sl2ToOsp12.map_smul r A)
  map_lie' {A B} := EvenLieSubalgebra.ext (sl2ToOsp12_bracket A B)
  invFun x := osp12ToSl2 x.val
  left_inv A := Subtype.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [osp12ToSl2, ← mul_assoc]
  right_inv x := EvenLieSubalgebra.ext <| by
    have hx := (mem_grading_zero_iff).mp x.mem_zero
    ext <;> simp [osp12ToSl2, hx.1, hx.2, ← mul_assoc]

@[simp, grind =] theorem sl2ToEvenLieEquiv_apply (A : LieAlgebra.SpecialLinear.sl (Fin 2) R) :
    (sl2ToEvenLieEquiv A).val = sl2ToOsp12 A := by rfl

theorem sl2ToEven_bijective : Function.Bijective (sl2ToEven (R := R)) :=
  ⟨fun _ _ h ↦ sl2ToEvenLieEquiv.injective (EvenLieSubalgebra.ext (congrArg Subtype.val h)),
   fun y ↦ ⟨osp12ToSl2 y.1, Subtype.ext <| congrArg EvenLieSubalgebra.val
     (sl2ToEvenLieEquiv.right_inv ⟨y.1, y.2⟩)⟩⟩

/-- Over any nontrivial commutative ring `R` with `2` invertible, `(2 L_0, -L_{-1}, L_1)` forms
an `sl₂` triple in `EvenLieSubalgebra R`. -/
theorem isSl2Triple_even [Nontrivial R] :
    IsSl2Triple
      (⟨(2 : R) • lZeroGen R, Submodule.smul_mem _ _ (lZeroGen_mem_zero R)⟩ :
        EvenLieSubalgebra R)
      ⟨-lNegGen R, neg_mem (lNegGen_mem_zero R)⟩ ⟨lPosGen R, lPosGen_mem_zero R⟩ where
  h_ne_zero h := by
    have hl := congrArg (fun z : EvenLieSubalgebra R ↦ z.val.lZero) h
    simp only [EvenLieSubalgebra.val_zero, lZero_zero, lZero_smul, lZeroGen_def] at hl
    have h1 := congrArg (⅟(2 : R) * ·) (by simpa using hl : (2 : R) = 0)
    rw [invOf_mul_self, mul_zero] at h1; exact one_ne_zero h1
  lie_e_f := EvenLieSubalgebra.ext <| by
    simp only [EvenLieSubalgebra.val_lie]; rw [lNegGen_def, lPosGen_def, lZeroGen_def]
    ext <;> simp
  lie_h_e_nsmul := EvenLieSubalgebra.ext <| by
    simp only [EvenLieSubalgebra.val_lie, two_smul, EvenLieSubalgebra.val_add]
    rw [lZeroGen_def, lNegGen_def]; ext <;> simp
  lie_h_f_nsmul := EvenLieSubalgebra.ext <| by
    simp only [EvenLieSubalgebra.val_lie, two_smul, EvenLieSubalgebra.val_neg,
      EvenLieSubalgebra.val_add]; rw [lZeroGen_def, lPosGen_def]; ext <;> simp
end EvenInstances
end EvenSl2

/-! ### 4. Supertrace invariant bilinear form -/

section SupertraceForm
variable {R : Type*} [CommRing R]
private lemma matrixSupertrace_add (A B : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) R) :
    PaperLib.Superalgebra.matrixSupertrace (A + B) =
      PaperLib.Superalgebra.matrixSupertrace A + PaperLib.Superalgebra.matrixSupertrace B := by
  simp only [PaperLib.Superalgebra.matrixSupertrace_def]
  change (A.toBlocks₁₁ + B.toBlocks₁₁).trace - (A.toBlocks₂₂ + B.toBlocks₂₂).trace = _
  rw [Matrix.trace_add, Matrix.trace_add]; ring

private lemma matrixSupertrace_smul (r : R) (A : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) R) :
    PaperLib.Superalgebra.matrixSupertrace (r • A) =
      r * PaperLib.Superalgebra.matrixSupertrace A := by
  simp only [PaperLib.Superalgebra.matrixSupertrace_def]
  change (r • A.toBlocks₁₁).trace - (r • A.toBlocks₂₂).trace = _
  rw [Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; ring

variable [Invertible (2 : R)]
/-- The supertrace invariant bilinear form `(x, y) ↦ str(toMatrix x * toMatrix y)` on
`Osp12 R`. -/
def supertraceForm : Osp12 R →ₗ[R] Osp12 R →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y ↦ PaperLib.Superalgebra.matrixSupertrace (toMatrix x * toMatrix y))
    (fun _ _ _ ↦ by simp [Matrix.add_mul, matrixSupertrace_add])
    (fun _ _ _ ↦ by simp [matrixSupertrace_smul])
    (fun _ _ _ ↦ by simp [Matrix.mul_add, matrixSupertrace_add])
    (fun _ _ _ ↦ by simp [matrixSupertrace_smul])

@[simp, grind =] theorem supertraceForm_apply (x y : Osp12 R) :
    supertraceForm x y = PaperLib.Superalgebra.matrixSupertrace (toMatrix x * toMatrix y) := by rfl

/-- Explicit coordinate formula for `supertraceForm x y`. -/
theorem supertraceForm_eq (x y : Osp12 R) :
    supertraceForm x y = -(x.lPos * y.lNeg + x.lNeg * y.lPos) +
      ⅟(2 : R) * (x.lZero * y.lZero) + (2 : R) * (x.gPos * y.gNeg - x.gNeg * y.gPos) := by
  rw [supertraceForm_apply, PaperLib.Superalgebra.matrixSupertrace_def,
    Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
    Fintype.sum_unique, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply,
    toMatrix_inl_inl, toMatrix_inl_inr, toMatrix_inr_inl, toMatrix_inr_inr, ↓reduceIte,
    one_ne_zero]
  ring_nf
  linear_combination (x.lZero * y.lZero) * (by rw [sq, mul_assoc, invOf_mul_self, mul_one] :
    ⅟(2 : R) ^ 2 * (2 : R) = ⅟(2 : R))

theorem supertraceForm_lPosGen_lNegGen : supertraceForm (lPosGen R) (lNegGen R) = -1 := by
  rw [supertraceForm_eq, lPosGen_def, lNegGen_def]; simp

theorem supertraceForm_lNegGen_lPosGen : supertraceForm (lNegGen R) (lPosGen R) = -1 := by
  rw [supertraceForm_eq, lNegGen_def, lPosGen_def]; simp

theorem supertraceForm_lZeroGen_lZeroGen :
    supertraceForm (lZeroGen R) (lZeroGen R) = ⅟(2 : R) := by
  rw [supertraceForm_eq, lZeroGen_def]; simp

theorem supertraceForm_gPosGen_gNegGen : supertraceForm (gPosGen R) (gNegGen R) = 2 := by
  rw [supertraceForm_eq, gPosGen_def, gNegGen_def]; simp

theorem supertraceForm_gNegGen_gPosGen : supertraceForm (gNegGen R) (gPosGen R) = -2 := by
  rw [supertraceForm_eq, gNegGen_def, gPosGen_def]; simp

/-- Orthogonality of the even and odd subspaces under `supertraceForm`. -/
theorem supertraceForm_eq_zero_of_ne {i j : ZMod 2} {x y : Osp12 R}
    (hx : x ∈ grading R i) (hy : y ∈ grading R j) (hij : i ≠ j) : supertraceForm x y = 0 := by
  rw [supertraceForm_eq]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  on_goal 2 => rw [mem_grading_zero_iff] at hx; rw [mem_grading_one_iff] at hy
  on_goal 3 => rw [mem_grading_one_iff] at hx; rw [mem_grading_zero_iff] at hy
  all_goals first | exact absurd rfl hij | simp_all

/-- Full generator pairing table for `supertraceForm` on `Osp12 R`. -/
theorem supertraceForm_basis (i j : Fin 5) :
    supertraceForm (basis R i) (basis R j) =
      if i = 0 ∧ j = 2 then -1 else if i = 2 ∧ j = 0 then -1
      else if i = 1 ∧ j = 1 then ⅟(2 : R) else if i = 4 ∧ j = 3 then 2
      else if i = 3 ∧ j = 4 then -2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp only [basis_apply] <;> rw [supertraceForm_eq] <;>
    simp [lNegGen_def, lZeroGen_def, lPosGen_def, gNegGen_def, gPosGen_def]

/-- Koszul graded symmetry `supertraceForm x y = koszulSign i j • supertraceForm y x` on
homogeneous elements `x ∈ grading R i` and `y ∈ grading R j`. -/
theorem supertraceForm_symm {i j : ZMod 2} {x y : Osp12 R}
    (hx : x ∈ grading R i) (hy : y ∈ grading R j) :
    supertraceForm x y = Superalgebra.koszulSign i j • supertraceForm y x := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [koszulSign_zero_left, one_smul, supertraceForm_eq, supertraceForm_eq]
    rw [mem_grading_zero_iff] at hx hy; simp [hx.1, hx.2, hy.1, hy.2]; ring
  · simp [supertraceForm_eq_zero_of_ne hx hy (by decide),
      supertraceForm_eq_zero_of_ne hy hx (by decide)]
  · simp [supertraceForm_eq_zero_of_ne hx hy (by decide),
      supertraceForm_eq_zero_of_ne hy hx (by decide)]
  · rw [koszulSign_one_one, Units.neg_smul, one_smul, supertraceForm_eq, supertraceForm_eq]
    rw [mem_grading_one_iff] at hx hy; simp [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]; ring

/-- Associativity (`ad`-invariance)
`supertraceForm (bracket x y) z = supertraceForm x (bracket y z)` for all `x, y, z : Osp12 R`. -/
theorem supertraceForm_bracket_left (x y z : Osp12 R) :
    supertraceForm (bracket x y) z = supertraceForm x (bracket y z) := by
  rw [supertraceForm_eq, supertraceForm_eq]
  simp only [lNeg_bracket, lZero_bracket, lPos_bracket, gNeg_bracket, gPos_bracket]
  linear_combination (x.lPos * y.lNeg * z.lZero - y.lPos * x.lNeg * z.lZero -
    x.lZero * y.lPos * z.lNeg + x.lZero * y.lNeg * z.lPos) * invOf_mul_self (2 : R)

/-- Nondegeneracy of `supertraceForm` over any commutative ring `R` with `2` invertible. -/
theorem supertraceForm_nondegenerate {x : Osp12 R}
    (hx : ∀ y : Osp12 R, supertraceForm x y = 0) : x = 0 := by
  have hx' (y) := (supertraceForm_eq x y).symm.trans (hx y)
  have hinv {a : R} (ha : (2 : R) * a = 0) : a = 0 := by
    simpa [← mul_assoc, invOf_mul_self] using congrArg (⅟(2 : R) * ·) ha
  have h1 : x.lNeg = 0 := by simpa [lPosGen_def] using hx' (lPosGen R)
  have h2 : x.lPos = 0 := by simpa [lNegGen_def] using hx' (lNegGen R)
  have h0' : ⅟(2 : R) * x.lZero = 0 := by simpa [lZeroGen_def] using hx' (lZeroGen R)
  have h0 : x.lZero = 0 := by
    simpa [← mul_assoc, two_mul_invOf_two] using congrArg ((2 : R) * ·) h0'
  have h3 : x.gNeg = 0 := hinv (by simpa [gPosGen_def] using hx' (gPosGen R))
  have h4 : x.gPos = 0 := hinv (neg_eq_zero.mp <| by simpa [gNegGen_def] using hx' (gNegGen R))
  exact Osp12.ext h1 h0 h2 h3 h4

end SupertraceForm
end Osp12
end LieSuperalgebra
