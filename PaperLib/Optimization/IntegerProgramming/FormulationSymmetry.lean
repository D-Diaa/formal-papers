module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.UnaryThreshold

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Mixed-Integer Linear Programs and Formulation Symmetries

Permutation symmetry groups of mixed-integer linear programs (`LinearMIP`), semantic MIP
symmetries (`LinearMIP.IsSymmetry`) and syntactic formulation symmetries
(`LinearMIP.IsFormulationSymmetry`) under standard Lean axioms, subgroup inclusion
`formulationSymmetrySubgroup ≤ symmetrySubgroup`, and sharpness counterexamples showing strict
inclusion under row scaling and the necessity of integrality-set invariance.

## Main declarations

- **Linear MIPs and MIP symmetries**: `Optimization.LinearMIP`, `Optimization.LinearMIP.Feasible`,
  `Optimization.LinearMIP.feasibleSet`, `Optimization.LinearMIP.feasibleSet_eq_inter`,
  `Optimization.LinearMIP.feasible_iff_mem_inter`, `Optimization.LinearMIP.IsSymmetry`,
  `Optimization.LinearMIP.isSymmetry_one`, `Optimization.LinearMIP.IsSymmetry.mul`,
  `Optimization.LinearMIP.IsSymmetry.inv`, `Optimization.LinearMIP.symmetrySubgroup`,
  `Optimization.LinearMIP.IsSymmetry.vecPerm_inv_c`,
  `Optimization.LinearMIP.IsSymmetry.vecPerm_c`.
- **Formulation symmetries and soundness**: `Optimization.LinearMIP.IsFormulationSymmetry`,
  `Optimization.LinearMIP.isFormulationSymmetry_one`,
  `Optimization.LinearMIP.IsFormulationSymmetry.mul`,
  `Optimization.LinearMIP.IsFormulationSymmetry.inv`,
  `Optimization.LinearMIP.formulationSymmetrySubgroup`,
  `Optimization.LinearMIP.IsFormulationSymmetry.isSymmetry`,
  `Optimization.LinearMIP.formulationSymmetrySubgroup_le_symmetrySubgroup`.
- **Sharpness counterexamples**: `Optimization.exists_isSymmetry_not_isFormulationSymmetry`,
  `Optimization.exists_matrix_perm_not_isSymmetry_without_intVars`.
-/

@[expose] public section

namespace Optimization

open scoped Matrix

/-! ### Linear mixed-integer programs and MIP symmetries -/

/-- A mixed-integer linear program $\min \{c^\top x : A x \le b,\ x_j \in \mathbb{Z}
(\forall j \in I)\}$ with row index type `m` and variable index type `n`. -/
@[ext]
structure LinearMIP (m n : Type*) where
  /-- Linear objective coefficient vector `c : n → ℝ`. -/
  c : n → ℝ
  /-- Constraint matrix `A : Matrix m n ℝ` defining `A *ᵥ x ≤ b`. -/
  A : Matrix m n ℝ
  /-- Right-hand side vector `b : m → ℝ`. -/
  b : m → ℝ
  /-- Set of variable indices constrained to take integer values. -/
  intVars : Set n

namespace LinearMIP

section FeasibilityAndSymmetry

variable {m n : Type*} [Fintype n]

/-- Feasibility of `x : n → ℝ` for `P`: `P.A *ᵥ x ≤ P.b` and `x ∈ mixedIntPoints P.intVars`. -/
def Feasible (P : LinearMIP m n) (x : n → ℝ) : Prop :=
  P.A *ᵥ x ≤ P.b ∧ x ∈ mixedIntPoints P.intVars

lemma feasible_def (P : LinearMIP m n) (x : n → ℝ) :
    P.Feasible x = (P.A *ᵥ x ≤ P.b ∧ x ∈ mixedIntPoints P.intVars) := rfl

@[simp, grind =] lemma feasible_iff {P : LinearMIP m n} {x : n → ℝ} :
    P.Feasible x ↔ P.A *ᵥ x ≤ P.b ∧ x ∈ mixedIntPoints P.intVars := Iff.rfl

/-- The feasible set `{x : n → ℝ | P.Feasible x}` of `P`. -/
def feasibleSet (P : LinearMIP m n) : Set (n → ℝ) := {x | P.Feasible x}

lemma feasibleSet_def (P : LinearMIP m n) : P.feasibleSet = {x | P.Feasible x} := rfl

@[simp, grind =] lemma mem_feasibleSet_iff {P : LinearMIP m n} {x : n → ℝ} :
    x ∈ P.feasibleSet ↔ P.Feasible x := Iff.rfl

/-- `P.feasibleSet` is the intersection of the half-space polyhedron `{x | P.A *ᵥ x ≤ P.b}`
with `mixedIntPoints P.intVars`. -/
theorem feasibleSet_eq_inter (P : LinearMIP m n) :
    P.feasibleSet = P.A.halfspacePolyhedron P.b ∩ mixedIntPoints P.intVars := by
  ext x; simp [Matrix.mem_halfspacePolyhedron_iff]

/-- Feasibility expressed as membership in
`P.A.halfspacePolyhedron P.b ∩ mixedIntPoints P.intVars`. -/
theorem feasible_iff_mem_inter {P : LinearMIP m n} {x : n → ℝ} :
    P.Feasible x ↔ x ∈ P.A.halfspacePolyhedron P.b ∩ mixedIntPoints P.intVars := by
  simp [Matrix.mem_halfspacePolyhedron_iff]

/-- A variable permutation `π : Equiv.Perm n` is a MIP symmetry of `P` if `vecPerm π` preserves the
linear objective `x ↦ P.c ⬝ᵥ x` everywhere on `n → ℝ` and stabilizes `P.Feasible`. -/
def IsSymmetry (P : LinearMIP m n) (π : Equiv.Perm n) : Prop :=
  (∀ x : n → ℝ, P.c ⬝ᵥ x = P.c ⬝ᵥ vecPerm π x) ∧
    (∀ x : n → ℝ, P.Feasible x ↔ P.Feasible (vecPerm π x))

lemma isSymmetry_def (P : LinearMIP m n) (π : Equiv.Perm n) :
    P.IsSymmetry π =
      ((∀ x : n → ℝ, P.c ⬝ᵥ x = P.c ⬝ᵥ vecPerm π x) ∧
        (∀ x : n → ℝ, P.Feasible x ↔ P.Feasible (vecPerm π x))) := rfl

@[simp, grind =] lemma isSymmetry_iff {P : LinearMIP m n} {π : Equiv.Perm n} :
    P.IsSymmetry π ↔
      (∀ x : n → ℝ, P.c ⬝ᵥ x = P.c ⬝ᵥ vecPerm π x) ∧
        (∀ x : n → ℝ, P.Feasible x ↔ P.Feasible (vecPerm π x)) := Iff.rfl

/-- The identity permutation is a MIP symmetry of `P`. -/
theorem isSymmetry_one (P : LinearMIP m n) : P.IsSymmetry (1 : Equiv.Perm n) :=
  isSymmetry_iff.mpr ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Product of two MIP symmetries of `P` is a MIP symmetry of `P`. -/
theorem IsSymmetry.mul {P : LinearMIP m n} {π₁ π₂ : Equiv.Perm n}
    (h₁ : P.IsSymmetry π₁) (h₂ : P.IsSymmetry π₂) : P.IsSymmetry (π₁ * π₂) := by
  rcases isSymmetry_iff.mp h₁ with ⟨ho₁, hf₁⟩
  rcases isSymmetry_iff.mp h₂ with ⟨ho₂, hf₂⟩
  refine isSymmetry_iff.mpr ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [vecPerm_mul]; exact (ho₂ x).trans (ho₁ (vecPerm π₂ x))
  · rw [vecPerm_mul]; exact (hf₂ x).trans (hf₁ (vecPerm π₂ x))

/-- Inverse of a MIP symmetry of `P` is a MIP symmetry of `P`. -/
theorem IsSymmetry.inv {P : LinearMIP m n} {π : Equiv.Perm n}
    (h : P.IsSymmetry π) : P.IsSymmetry π⁻¹ := by
  rcases isSymmetry_iff.mp h with ⟨ho, hf⟩
  refine isSymmetry_iff.mpr ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have hx := ho (vecPerm π⁻¹ x); rw [vecPerm_self_inv] at hx; exact hx.symm
  · have hx := hf (vecPerm π⁻¹ x); rw [vecPerm_self_inv] at hx; exact hx.symm

/-- The subgroup of `Equiv.Perm n` consisting of all MIP symmetries of `P`. -/
def symmetrySubgroup (P : LinearMIP m n) : Subgroup (Equiv.Perm n) where
  carrier := {π | P.IsSymmetry π}
  one_mem' := P.isSymmetry_one
  mul_mem' h₁ h₂ := h₁.mul h₂
  inv_mem' h := h.inv

lemma symmetrySubgroup_def (P : LinearMIP m n) :
    (P.symmetrySubgroup : Set (Equiv.Perm n)) = {π | P.IsSymmetry π} := rfl

@[simp, grind =] lemma mem_symmetrySubgroup_iff {P : LinearMIP m n} {π : Equiv.Perm n} :
    π ∈ P.symmetrySubgroup ↔ P.IsSymmetry π := Iff.rfl

/-- Objective invariance in `P.IsSymmetry π` forces `vecPerm π⁻¹ P.c = P.c`. -/
theorem IsSymmetry.vecPerm_inv_c {P : LinearMIP m n} {π : Equiv.Perm n}
    (h : P.IsSymmetry π) : vecPerm π⁻¹ P.c = P.c :=
  dotProduct_eq_forall_iff.mp (isSymmetry_iff.mp h).1

/-- Objective invariance in `P.IsSymmetry π` forces `vecPerm π P.c = P.c`. -/
theorem IsSymmetry.vecPerm_c {P : LinearMIP m n} {π : Equiv.Perm n}
    (h : P.IsSymmetry π) : vecPerm π P.c = P.c :=
  vecPerm_inv_eq_self_iff.mp h.vecPerm_inv_c

end FeasibilityAndSymmetry

/-! ### Formulation symmetries -/

section FormulationSymmetry

variable {m n : Type*}

/-- A variable permutation `π : Equiv.Perm n` is a formulation symmetry of `P` if it preserves
integrality (`j ∈ P.intVars ↔ π j ∈ P.intVars`) and admits a row permutation `ρ : Equiv.Perm m`
satisfying `vecPerm π⁻¹ P.c = P.c`, `vecPerm ρ P.b = P.b`, and
`∀ i j, P.A (ρ i) (π.symm j) = P.A i j`. -/
def IsFormulationSymmetry (P : LinearMIP m n) (π : Equiv.Perm n) : Prop :=
  (∀ j : n, j ∈ P.intVars ↔ π j ∈ P.intVars) ∧
    ∃ ρ : Equiv.Perm m, vecPerm π⁻¹ P.c = P.c ∧ vecPerm ρ P.b = P.b ∧
      ∀ (i : m) (j : n), P.A (ρ i) (π.symm j) = P.A i j

lemma isFormulationSymmetry_def (P : LinearMIP m n) (π : Equiv.Perm n) :
    P.IsFormulationSymmetry π =
      ((∀ j : n, j ∈ P.intVars ↔ π j ∈ P.intVars) ∧
        ∃ ρ : Equiv.Perm m, vecPerm π⁻¹ P.c = P.c ∧ vecPerm ρ P.b = P.b ∧
          ∀ (i : m) (j : n), P.A (ρ i) (π.symm j) = P.A i j) := rfl

@[simp, grind =] lemma isFormulationSymmetry_iff {P : LinearMIP m n} {π : Equiv.Perm n} :
    P.IsFormulationSymmetry π ↔
      (∀ j : n, j ∈ P.intVars ↔ π j ∈ P.intVars) ∧
        ∃ ρ : Equiv.Perm m, vecPerm π⁻¹ P.c = P.c ∧ vecPerm ρ P.b = P.b ∧
          ∀ (i : m) (j : n), P.A (ρ i) (π.symm j) = P.A i j := Iff.rfl

/-- The identity permutation is a formulation symmetry of `P`. -/
theorem isFormulationSymmetry_one (P : LinearMIP m n) :
    P.IsFormulationSymmetry (1 : Equiv.Perm n) :=
  isFormulationSymmetry_iff.mpr
    ⟨fun _ ↦ Iff.rfl, 1, vecPerm_one P.c, vecPerm_one P.b, fun _ _ ↦ rfl⟩

/-- Product of two formulation symmetries of `P` is a formulation symmetry of `P`. -/
theorem IsFormulationSymmetry.mul {P : LinearMIP m n} {π₁ π₂ : Equiv.Perm n}
    (h₁ : P.IsFormulationSymmetry π₁) (h₂ : P.IsFormulationSymmetry π₂) :
    P.IsFormulationSymmetry (π₁ * π₂) := by
  rcases isFormulationSymmetry_iff.mp h₁ with ⟨hInt₁, ρ₁, hc₁, hb₁, hA₁⟩
  rcases isFormulationSymmetry_iff.mp h₂ with ⟨hInt₂, ρ₂, hc₂, hb₂, hA₂⟩
  refine isFormulationSymmetry_iff.mpr
    ⟨fun j ↦ (hInt₂ j).trans (hInt₁ (π₂ j)), ρ₂ * ρ₁, ?_, ?_, fun i j ↦ ?_⟩
  · rw [mul_inv_rev, vecPerm_mul, hc₁, hc₂]
  · rw [vecPerm_mul, hb₁, hb₂]
  · exact (hA₂ (ρ₁ i) (π₁.symm j)).trans (hA₁ i j)

/-- Inverse of a formulation symmetry of `P` is a formulation symmetry of `P`. -/
theorem IsFormulationSymmetry.inv {P : LinearMIP m n} {π : Equiv.Perm n}
    (h : P.IsFormulationSymmetry π) : P.IsFormulationSymmetry π⁻¹ := by
  rcases isFormulationSymmetry_iff.mp h with ⟨hInt, ρ, hc, hb, hA⟩
  refine isFormulationSymmetry_iff.mpr ⟨fun j ↦ ?_, ρ⁻¹, ?_, ?_, fun i j ↦ ?_⟩
  · simpa using (hInt (π⁻¹ j)).symm
  · exact vecPerm_inv_eq_self_iff.mp hc
  · exact vecPerm_inv_eq_self_iff.mpr hb
  · simpa [Equiv.Perm.inv_def] using (hA (ρ.symm i) (π j)).symm

/-- The subgroup of `Equiv.Perm n` consisting of all formulation symmetries of `P`. -/
def formulationSymmetrySubgroup (P : LinearMIP m n) : Subgroup (Equiv.Perm n) where
  carrier := {π | P.IsFormulationSymmetry π}
  one_mem' := P.isFormulationSymmetry_one
  mul_mem' h₁ h₂ := h₁.mul h₂
  inv_mem' h := h.inv

lemma formulationSymmetrySubgroup_def (P : LinearMIP m n) :
    (P.formulationSymmetrySubgroup : Set (Equiv.Perm n)) =
      {π | P.IsFormulationSymmetry π} := rfl

@[simp, grind =] lemma mem_formulationSymmetrySubgroup_iff {P : LinearMIP m n} {π : Equiv.Perm n} :
    π ∈ P.formulationSymmetrySubgroup ↔ P.IsFormulationSymmetry π := Iff.rfl

/-- Every formulation symmetry of `P` is a MIP symmetry of `P`. -/
theorem IsFormulationSymmetry.isSymmetry [Fintype n] {P : LinearMIP m n} {π : Equiv.Perm n}
    (h : P.IsFormulationSymmetry π) : P.IsSymmetry π := by
  rcases isFormulationSymmetry_iff.mp h with ⟨hInt, ρ, hc, hb, hA⟩
  refine isSymmetry_iff.mpr ⟨dotProduct_eq_forall_iff.mpr hc, fun x ↦ ?_⟩
  have hMul (i : m) : (P.A *ᵥ vecPerm π x) i = (P.A *ᵥ x) (ρ i) := by
    simp only [Matrix.mulVec, dotProduct, vecPerm_apply]
    calc
      ∑ j : n, P.A i j * x (π.symm j)
          = ∑ j : n, P.A (ρ i) (π.symm j) * x (π.symm j) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hA i j]
      _ = ∑ k : n, P.A (ρ i) k * x k := π.symm.sum_comp (fun k ↦ P.A (ρ i) k * x k)
  have hB (i : m) : P.b (ρ i) = P.b i := by
    have hbi := congrFun hb (ρ i)
    rw [vecPerm_apply, Equiv.symm_apply_apply] at hbi
    exact hbi.symm
  have hIneq : P.A *ᵥ vecPerm π x ≤ P.b ↔ P.A *ᵥ x ≤ P.b := by
    simp only [Pi.le_def, hMul]
    constructor
    · intro hle r
      have hr := hle (ρ.symm r)
      have hbr := hB (ρ.symm r)
      rw [Equiv.apply_symm_apply] at hbr
      rw [Equiv.apply_symm_apply, ← hbr] at hr
      exact hr
    · intro hle i
      exact (hle (ρ i)).trans_eq (hB i)
  have hMixed : vecPerm π x ∈ mixedIntPoints P.intVars ↔ x ∈ mixedIntPoints P.intVars := by
    simp only [mem_mixedIntPoints_iff, vecPerm_apply]
    constructor
    · intro hx k hk
      have hpk := hx (π k) ((hInt k).mp hk)
      simpa using hpk
    · intro hx j hj
      exact hx (π.symm j) ((hInt (π.symm j)).mpr (by simpa using hj))
  simp only [feasible_iff, hIneq, hMixed]

/-- The formulation symmetry group is a subgroup of the MIP symmetry group. -/
theorem formulationSymmetrySubgroup_le_symmetrySubgroup [Fintype n] (P : LinearMIP m n) :
    P.formulationSymmetrySubgroup ≤ P.symmetrySubgroup :=
  fun _ h ↦ (mem_formulationSymmetrySubgroup_iff.mp h).isSymmetry

end FormulationSymmetry

end LinearMIP

/-! ### Sharpness counterexamples for formulation and integrality symmetries -/

section FormulationSharpness

/-- A MIP symmetry need not be a formulation symmetry: adding a redundant scaling on one row gives
a `LinearMIP (Fin 2) (Fin 2)` (`2 x₀ ≤ 0`, `x₁ ≤ 0`) for which `Equiv.swap 0 1` is a MIP symmetry
yet not a formulation symmetry. -/
theorem exists_isSymmetry_not_isFormulationSymmetry :
    ∃ (P : LinearMIP (Fin 2) (Fin 2)) (π : Equiv.Perm (Fin 2)),
      P.IsSymmetry π ∧ ¬ P.IsFormulationSymmetry π := by
  let P : LinearMIP (Fin 2) (Fin 2) :=
    ⟨0, Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0,
      0, ∅⟩
  refine ⟨P, Equiv.swap 0 1, ?_, ?_⟩
  · rw [LinearMIP.isSymmetry_iff]
    refine ⟨fun x ↦ by simp [P], fun x ↦ ?_⟩
    have hFeas (y : Fin 2 → ℝ) : P.Feasible y ↔ y 0 ≤ 0 ∧ y 1 ≤ 0 := by
      simp only [LinearMIP.feasible_iff, Pi.le_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, mem_mixedIntPoints_iff]
      simp only [P, Matrix.of_apply, Pi.zero_apply]
      constructor
      · intro h
        have h0 := h.1 0; have h1 := h.1 1
        norm_num at h0 h1
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hy0, hy1⟩
        refine ⟨fun i ↦ ?_, fun _ h ↦ h.elim⟩
        fin_cases i <;> norm_num <;> linarith
    rw [hFeas, hFeas]
    simp [vecPerm_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, and_comm]
  · rw [LinearMIP.isFormulationSymmetry_iff]
    rintro ⟨_, ρ, _, _, hA⟩
    have h0 := hA 0 0
    simp only [P, Matrix.of_apply, Equiv.symm_swap, Equiv.swap_apply_left] at h0
    match hρ : ρ 0 with
    | ⟨0, _⟩ => simp [hρ] at h0
    | ⟨1, _⟩ => simp [hρ] at h0

/-- Without integrality-set invariance, matrix/objective/RHS permutation invariance does not imply
`IsSymmetry`: on `m = Fin 1`, `n = Fin 2` with `intVars = {0}` and `c = 0, A = 0, b = 0`,
`π = Equiv.swap 0 1` satisfies every matrix condition with `ρ = 1` yet fails `P.IsSymmetry π`. -/
theorem exists_matrix_perm_not_isSymmetry_without_intVars :
    ∃ (P : LinearMIP (Fin 1) (Fin 2)) (π : Equiv.Perm (Fin 2)) (ρ : Equiv.Perm (Fin 1)),
      vecPerm π⁻¹ P.c = P.c ∧ vecPerm ρ P.b = P.b ∧
        (∀ (i : Fin 1) (j : Fin 2), P.A (ρ i) (π.symm j) = P.A i j) ∧
        ¬ P.IsSymmetry π := by
  let P : LinearMIP (Fin 1) (Fin 2) := ⟨0, 0, 0, {0}⟩
  refine ⟨P, Equiv.swap 0 1, 1, by ext; rfl, vecPerm_one _, fun _ _ ↦ rfl, ?_⟩
  intro hSym
  let x : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1 / 2
  have hxFeas : P.Feasible x := by
    rw [LinearMIP.feasible_iff]
    refine ⟨fun _ ↦ by simp [P, Matrix.mulVec], ?_⟩
    rw [mem_mixedIntPoints_iff]
    intro j hj
    have hj0 : j = 0 := Set.mem_singleton_iff.mp hj
    subst hj0
    exact ⟨0, by simp [x]⟩
  have hPermFeas : P.Feasible (vecPerm (Equiv.swap 0 1) x) :=
    ((LinearMIP.isSymmetry_iff.mp hSym).2 x).mp hxFeas
  obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp (LinearMIP.feasible_iff.mp hPermFeas).2 0
    (Set.mem_singleton 0)
  have hval : vecPerm (Equiv.swap 0 1) x 0 = 1 / 2 := by
    simp [x, vecPerm_apply, Equiv.swap_apply_left]
  rw [hval] at hz
  have hlt0 : z < 1 := by exact_mod_cast (by rw [hz]; norm_num : (z : ℝ) < (1 : ℤ))
  have hgt0 : 0 < z := by exact_mod_cast (by rw [hz]; norm_num : ((0 : ℤ) : ℝ) < (z : ℝ))
  omega

end FormulationSharpness

end Optimization
