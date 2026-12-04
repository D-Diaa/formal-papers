module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases

/-!
# Twisted Loop Groups of Special Linear Groups

This module develops finite-order automorphisms of `SL(n, ℂ)` and `sl(n, ℂ)`, their
`ZMod r`-graded Lie-algebra eigenspace decompositions, twisted holomorphic loop groups on
the unit circle together with their unitary, positive, based-positive, and punctured
subgroups, and the canonical order-six outer automorphism of `SL(3, ℂ)` together with its
conjugated form, explicit eigenspace descriptions, and Borel subgroup intersection.

All results are proved under standard Lean axioms.
-/

public section

namespace TwistedLoop

open Matrix
open scoped Matrix.Norms.Elementwise

/-! ### Primitive roots of unity on the unit circle -/

/-- The canonical primitive `r`-th root of unity `exp(2πi / r)` in `ℂ`. -/
noncomputable def primitiveRoot (r : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))

/-- Definitional unfolding of `primitiveRoot`. -/
theorem primitiveRoot_def (r : ℕ) :
    primitiveRoot r = Complex.exp (2 * Real.pi * Complex.I / (r : ℂ)) := by
  rfl

/-- The canonical primitive cube root of unity `exp(2πi / 3)`. -/
noncomputable abbrev primitiveRootThree : ℂ := primitiveRoot 3

/-- The canonical primitive sixth root of unity `exp(2πi / 6)`. -/
noncomputable abbrev primitiveRootSix : ℂ := primitiveRoot 6

/-- Every canonical root `primitiveRoot r` lies on the unit circle. -/
theorem norm_primitiveRoot (r : ℕ) : ‖primitiveRoot r‖ = 1 := by
  rw [primitiveRoot_def]
  have harg : (2 * (Real.pi : ℂ) * Complex.I / (r : ℂ)) =
      ((2 * Real.pi / (r : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi / (r : ℝ))

/-- Every canonical root `primitiveRoot r` is nonzero. -/
theorem primitiveRoot_ne_zero (r : ℕ) : primitiveRoot r ≠ 0 := by
  rw [primitiveRoot_def]
  exact Complex.exp_ne_zero _

/-- Raising `primitiveRoot r` to the `r`-th power yields `1` for `0 < r`. -/
theorem primitiveRoot_pow_eq_one {r : ℕ} (hr : 0 < r) : primitiveRoot r ^ r = 1 := by
  rw [primitiveRoot_def, ← Complex.exp_nat_mul]
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have harg : (r : ℂ) * (2 * Real.pi * Complex.I / (r : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hr0]
  rw [harg, Complex.exp_two_pi_mul_I]

/-- Powers of `primitiveRoot r` depend only on the exponent modulo `r`. -/
theorem primitiveRoot_pow_mod {r : ℕ} (hr : 0 < r) (k : ℕ) :
    primitiveRoot r ^ (k % r) = primitiveRoot r ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k r]
  rw [pow_add, pow_mul, primitiveRoot_pow_eq_one hr, one_pow, one_mul]

/-- The complex conjugate of `primitiveRoot r` equals its inverse. -/
theorem conj_primitiveRoot (r : ℕ) :
    starRingEnd ℂ (primitiveRoot r) = (primitiveRoot r)⁻¹ := by
  have h1 : primitiveRoot r * starRingEnd ℂ (primitiveRoot r) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_primitiveRoot]
    norm_num
  exact eq_inv_of_mul_eq_one_right h1

/-- Explicit Cartesian form of `primitiveRoot 6 = 1/2 + (√3/2) i`. -/
theorem primitiveRootSix_eq :
    primitiveRoot 6 = (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [primitiveRoot_def]
  have harg : (2 * (Real.pi : ℂ) * Complex.I / (6 : ℕ)) =
      ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  norm_cast
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

/-- The square of the primitive sixth root of unity is the primitive cube root of unity. -/
theorem primitiveRootSix_sq : primitiveRootSix ^ 2 = primitiveRootThree := by
  change primitiveRoot 6 ^ 2 = primitiveRoot 3
  rw [primitiveRoot_def, primitiveRoot_def, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- The cube of the primitive sixth root of unity is `-1`. -/
theorem primitiveRootSix_cube : primitiveRootSix ^ 3 = -1 := by
  change primitiveRoot 6 ^ 3 = -1
  rw [primitiveRoot_def, ← Complex.exp_nat_mul]
  have harg : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (6 : ℕ)) = Real.pi * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

/-- Explicit Cartesian form of `primitiveRoot 3 = -1/2 + (√3/2) i`. -/
theorem primitiveRootThree_eq :
    primitiveRoot 3 = (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have hsq : primitiveRoot 6 ^ 2 = primitiveRoot 3 := primitiveRootSix_sq
  rw [← hsq, primitiveRootSix_eq]
  apply Complex.ext
  · simp [pow_two]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [pow_two]; ring

/-- The primitive cube root of unity satisfies `ζ^2 + ζ + 1 = 0`. -/
theorem primitiveRootThree_sq_add_add_one :
    primitiveRoot 3 ^ 2 + primitiveRoot 3 + 1 = 0 := by
  rw [primitiveRootThree_eq]
  apply Complex.ext
  · simp [pow_two]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [pow_two]; ring

/-- The canonical primitive `r`-th root of unity viewed as an element of `Circle`. -/
noncomputable def primitiveRootCircle (r : ℕ) : Circle :=
  ⟨primitiveRoot r, Metric.mem_sphere.mpr (by simp [norm_primitiveRoot])⟩

/-- Coercion of `primitiveRootCircle r` to `ℂ`. -/
@[simp]
theorem coe_primitiveRootCircle (r : ℕ) :
    (primitiveRootCircle r : ℂ) = primitiveRoot r := by
  rfl

/-- The `r`-th power of `primitiveRootCircle r` is `1` for `0 < r`. -/
theorem primitiveRootCircle_pow_eq_one {r : ℕ} (hr : 0 < r) :
    primitiveRootCircle r ^ r = 1 := by
  ext
  simp [primitiveRoot_pow_eq_one hr]

/-! ### Finite-order automorphisms and eigenspace grading -/

/-- A finite-order automorphism of `SL(n, ℂ)` paired with its compatible Lie-algebra
automorphism on `sl(n, ℂ)` preserving the compact real form `SU(n)`. -/
structure TwistedAut (n r : ℕ) where
  /-- Positivity of the order `r`. -/
  pos : 0 < r
  /-- Group automorphism of `SL(n, ℂ)`. -/
  groupAut : Matrix.SpecialLinearGroup (Fin n) ℂ ≃* Matrix.SpecialLinearGroup (Fin n) ℂ
  /-- Linear automorphism of `M_n(ℂ)` restricting to an automorphism of `sl(n, ℂ)`. -/
  lieAut : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ
  /-- The group automorphism has order dividing `r`. -/
  groupAut_iter : (groupAut : Matrix.SpecialLinearGroup (Fin n) ℂ →
      Matrix.SpecialLinearGroup (Fin n) ℂ)^[r] = id
  /-- The Lie-algebra automorphism has order dividing `r`. -/
  lieAut_iter : (lieAut : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)^[r] = id
  /-- The Lie-algebra automorphism preserves traceless matrices. -/
  lieAut_trace : ∀ A, A.trace = 0 → (lieAut A).trace = 0
  /-- The Lie-algebra automorphism preserves the matrix commutator. -/
  lieAut_bracket : ∀ A B, lieAut (A * B - B * A) = lieAut A * lieAut B - lieAut B * lieAut A
  /-- The Lie-algebra automorphism commutes with conjugate transpose. -/
  lieAut_conjTranspose : ∀ A, lieAut Aᴴ = (lieAut A)ᴴ
  /-- The group automorphism preserves `SU(n)`. -/
  groupAut_unitary : ∀ g : Matrix.SpecialLinearGroup (Fin n) ℂ,
    (g : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ →
    (groupAut g : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ

/-- The `k`-th eigenspace in `sl(n, ℂ)` of `τ.lieAut` with eigenvalue `primitiveRoot r ^ k.val`. -/
noncomputable def eigenspace {n r : ℕ} (τ : TwistedAut n r) (k : ZMod r) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | A.trace = 0 ∧ τ.lieAut A = (primitiveRoot r ^ k.val) • A}
  add_mem' := by
    rintro A B ⟨hAt, hAe⟩ ⟨hBt, hBe⟩
    exact ⟨by simp [Matrix.trace_add, hAt, hBt], by rw [map_add, hAe, hBe, smul_add]⟩
  zero_mem' := ⟨Matrix.trace_zero _ _, by simp⟩
  smul_mem' := by
    rintro c A ⟨hAt, hAe⟩
    exact ⟨by simp [Matrix.trace_smul, hAt], by rw [map_smul, hAe, smul_comm]⟩

/-- Membership characterization of `eigenspace τ k`. -/
@[simp]
theorem mem_eigenspace_iff {n r : ℕ} (τ : TwistedAut n r) (k : ZMod r)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    A ∈ eigenspace τ k ↔ A.trace = 0 ∧ τ.lieAut A = (primitiveRoot r ^ k.val) • A := by
  rfl

/-- The eigenspaces of `τ.lieAut` form a `ZMod r`-grading of the Lie algebra `sl(n, ℂ)`. -/
theorem commutator_mem_eigenspace {n r : ℕ} (τ : TwistedAut n r) {j l : ZMod r}
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A ∈ eigenspace τ j) (hB : B ∈ eigenspace τ l) :
    A * B - B * A ∈ eigenspace τ (j + l) := by
  have : NeZero r := ⟨τ.pos.ne'⟩
  rw [mem_eigenspace_iff] at hA hB ⊢
  refine ⟨by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self], ?_⟩
  rw [τ.lieAut_bracket, hA.2, hB.2, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    mul_comm (primitiveRoot r ^ l.val), ← smul_sub, ← pow_add, ZMod.val_add,
    primitiveRoot_pow_mod τ.pos]

/-- Conjugate transpose maps the `k`-th eigenspace into the `(-k)`-th eigenspace. -/
theorem conjTranspose_mem_eigenspace {n r : ℕ} (τ : TwistedAut n r) {k : ZMod r}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ eigenspace τ k) :
    Aᴴ ∈ eigenspace τ (-k) := by
  have : NeZero r := ⟨τ.pos.ne'⟩
  rw [mem_eigenspace_iff] at hA ⊢
  refine ⟨by rw [Matrix.trace_conjTranspose, hA.1, star_zero], ?_⟩
  rw [τ.lieAut_conjTranspose, hA.2, Matrix.conjTranspose_smul, RCLike.star_def, map_pow,
    conj_primitiveRoot]
  have hmul : primitiveRoot r ^ k.val * primitiveRoot r ^ (-k).val = 1 := by
    rw [← pow_add, ← primitiveRoot_pow_mod τ.pos, ← ZMod.val_add, add_neg_cancel,
      ZMod.val_zero, pow_zero]
  rw [inv_pow, ← eq_inv_of_mul_eq_one_right hmul]

private theorem specialUnitaryGroup_inv_mem {n : ℕ} {g : Matrix.SpecialLinearGroup (Fin n) ℂ}
    (hg : (g : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ) :
    ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin n) ℂ := by
  let gm : Matrix (Fin n) (Fin n) ℂ := g
  let ginv : Matrix (Fin n) (Fin n) ℂ := (g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ)
  have hstar : star gm * gm = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup hg)
  have hg_mul : gm * ginv = 1 := by
    dsimp only [gm, ginv]
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hinv : ginv = star gm := by
    calc ginv = (star gm * gm) * ginv := by rw [hstar, Matrix.one_mul]
      _ = star gm * (gm * ginv) := Matrix.mul_assoc _ _ _
      _ = star gm := by rw [hg_mul, Matrix.mul_one]
  change ginv ∈ Matrix.specialUnitaryGroup (Fin n) ℂ
  rw [hinv]
  exact (star (⟨gm, hg⟩ : Matrix.specialUnitaryGroup (Fin n) ℂ)).property

/-- The fixed-point subgroup of `τ.groupAut` in `SL(n, ℂ)`. -/
def fixedSubgroup {n r : ℕ} (τ : TwistedAut n r) :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) ℂ) where
  carrier := {g | τ.groupAut g = g}
  mul_mem' ha hb := by change τ.groupAut (_ * _) = _; rw [map_mul, ha, hb]
  one_mem' := map_one _
  inv_mem' ha := by change τ.groupAut _⁻¹ = _; rw [map_inv, ha]

/-- Membership characterization of `fixedSubgroup τ`. -/
@[simp]
theorem mem_fixedSubgroup_iff {n r : ℕ} (τ : TwistedAut n r)
    (g : Matrix.SpecialLinearGroup (Fin n) ℂ) :
    g ∈ fixedSubgroup τ ↔ τ.groupAut g = g := by
  rfl

/-- The fixed-point subgroup of `τ.groupAut` inside `SU(n) ⊆ SL(n, ℂ)`. -/
def fixedUnitarySubgroup {n r : ℕ} (τ : TwistedAut n r) :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) ℂ) where
  carrier := {g | τ.groupAut g = g ∧
    (g : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ}
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨by rw [map_mul, ha1, hb1], by
      simpa [Matrix.SpecialLinearGroup.coe_mul] using
        (Matrix.specialUnitaryGroup (Fin n) ℂ).mul_mem ha2 hb2⟩
  one_mem' := ⟨map_one _, (Matrix.specialUnitaryGroup (Fin n) ℂ).one_mem⟩
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    exact ⟨by rw [map_inv, ha1], specialUnitaryGroup_inv_mem ha2⟩

/-- Membership characterization of `fixedUnitarySubgroup τ`. -/
@[simp]
theorem mem_fixedUnitarySubgroup_iff {n r : ℕ} (τ : TwistedAut n r)
    (g : Matrix.SpecialLinearGroup (Fin n) ℂ) :
    g ∈ fixedUnitarySubgroup τ ↔
      τ.groupAut g = g ∧
      (g : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  rfl

/-! ### Differentiability helpers and twisted loop groups -/

/-- A matrix-valued map `ℂ → Matrix (Fin n) (Fin n) ℂ` is differentiable on `s` (under the
elementwise norm) if and only if every entry function is differentiable on `s`. -/
theorem differentiableOn_matrix_iff {n : ℕ} {G : ℂ → Matrix (Fin n) (Fin n) ℂ} {s : Set ℂ} :
    DifferentiableOn ℂ G s ↔ ∀ i j, DifferentiableOn ℂ (fun z ↦ G z i j) s := by
  constructor
  · intro hG i j; exact (differentiableOn_pi.mp ((differentiableOn_pi.mp hG) i)) j
  · intro h; exact differentiableOn_pi.mpr fun i ↦ differentiableOn_pi.mpr fun j ↦ h i j

private theorem differentiableOn_matrix_mul {n : ℕ} {G₁ G₂ : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {s : Set ℂ} (h₁ : DifferentiableOn ℂ G₁ s) (h₂ : DifferentiableOn ℂ G₂ s) :
    DifferentiableOn ℂ (fun z ↦ G₁ z * G₂ z) s := by
  rw [differentiableOn_matrix_iff] at h₁ h₂ ⊢
  intro i j
  have hsum : (fun z ↦ (G₁ z * G₂ z) i j) = fun z ↦ ∑ k : Fin n, G₁ z i k * G₂ z k j := by
    funext z; simp [Matrix.mul_apply]
  rw [hsum]
  exact DifferentiableOn.fun_sum fun k _ ↦ (h₁ i k).mul (h₂ k j)

private theorem differentiableOn_finset_prod {ι : Type*} (t : Finset ι)
    (f : ι → ℂ → ℂ) {s : Set ℂ} (hf : ∀ i ∈ t, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ t, f i z) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hmul : (fun z ↦ ∏ i ∈ insert a t, f i z) = fun z ↦ f a z * ∏ i ∈ t, f i z := by
      funext z; exact Finset.prod_insert ha
    rw [hmul]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem differentiableOn_matrix_det {n : ℕ} {G : ℂ → Matrix (Fin n) (Fin n) ℂ} {s : Set ℂ}
    (hG : DifferentiableOn ℂ G s) :
    DifferentiableOn ℂ (fun z ↦ (G z).det) s := by
  rw [differentiableOn_matrix_iff] at hG
  have hdet : (fun z ↦ (G z).det) =
      fun z ↦ ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, G z (σ i) i := by
    funext z; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact DifferentiableOn.fun_sum fun σ _ ↦
    (differentiableOn_const _).mul (differentiableOn_finset_prod Finset.univ _ fun i _ ↦ hG (σ i) i)

private theorem differentiableOn_matrix_adjugate {n : ℕ} {G : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {s : Set ℂ} (hG : DifferentiableOn ℂ G s) :
    DifferentiableOn ℂ (fun z ↦ (G z).adjugate) s := by
  rw [differentiableOn_matrix_iff] at hG ⊢
  intro i j
  have hadj : (fun z ↦ (G z).adjugate i j) =
      fun z ↦ ((G z).updateRow j (Pi.single i 1)).det := by
    funext z; exact Matrix.adjugate_apply (G z) i j
  rw [hadj]
  apply differentiableOn_matrix_det
  rw [differentiableOn_matrix_iff]
  intro r c
  by_cases hr : r = j
  · subst hr; simp [Matrix.updateRow_self]
  · simpa [Matrix.updateRow_ne hr] using hG r c

private theorem det_adjugate_of_det_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.det = 1) : A.adjugate.det = 1 := by
  have hmul : A * A.adjugate = 1 := by rw [Matrix.mul_adjugate, hA, one_smul]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hA, one_mul, Matrix.det_one] at hdet
  exact hdet

/-- A loop `Circle → SL(n, ℂ)` extends holomorphically to an open annulus `{z | r₀⁻¹ < ‖z‖ < r₀}`
around the unit circle with determinant identically `1`. -/
def IsAnnulusHolomorphic {n : ℕ} (g : Circle → Matrix.SpecialLinearGroup (Fin n) ℂ) : Prop :=
  ∃ r₀ : ℝ, 1 < r₀ ∧ ∃ G : ℂ → Matrix (Fin n) (Fin n) ℂ,
    DifferentiableOn ℂ G {z : ℂ | r₀⁻¹ < ‖z‖ ∧ ‖z‖ < r₀} ∧
    (∀ z ∈ {z : ℂ | r₀⁻¹ < ‖z‖ ∧ ‖z‖ < r₀}, (G z).det = 1) ∧
    ∀ z : Circle, G z = (g z : Matrix (Fin n) (Fin n) ℂ)

/-- Definitional unfolding of `IsAnnulusHolomorphic`. -/
theorem isAnnulusHolomorphic_def {n : ℕ} (g : Circle → Matrix.SpecialLinearGroup (Fin n) ℂ) :
    IsAnnulusHolomorphic g ↔
      ∃ r₀ : ℝ, 1 < r₀ ∧ ∃ G : ℂ → Matrix (Fin n) (Fin n) ℂ,
        DifferentiableOn ℂ G {z : ℂ | r₀⁻¹ < ‖z‖ ∧ ‖z‖ < r₀} ∧
        (∀ z ∈ {z : ℂ | r₀⁻¹ < ‖z‖ ∧ ‖z‖ < r₀}, (G z).det = 1) ∧
        ∀ z : Circle, G z = (g z : Matrix (Fin n) (Fin n) ℂ) := by
  rfl

/-- Entrywise differentiability characterization of `IsAnnulusHolomorphic`. -/
theorem isAnnulusHolomorphic_iff_entrywise {n : ℕ}
    (g : Circle → Matrix.SpecialLinearGroup (Fin n) ℂ) :
    IsAnnulusHolomorphic g ↔
      ∃ r₀ : ℝ, 1 < r₀ ∧ ∃ G : ℂ → Matrix (Fin n) (Fin n) ℂ,
        (∀ i j, DifferentiableOn ℂ (fun z ↦ G z i j) {z : ℂ | r₀⁻¹ < ‖z‖ ∧ ‖z‖ < r₀}) ∧
        (∀ z ∈ {z : ℂ | r₀⁻¹ < ‖z‖ ∧ ‖z‖ < r₀}, (G z).det = 1) ∧
        ∀ z : Circle, G z = (g z : Matrix (Fin n) (Fin n) ℂ) := by
  simp only [isAnnulusHolomorphic_def, differentiableOn_matrix_iff]

/-- A loop `g : Circle → SL(n, ℂ)` is `τ`-twisted if it is annulus-holomorphic and equivariant
under rotation by `primitiveRootCircle r`. -/
def IsTwistedLoop {n r : ℕ} (τ : TwistedAut n r)
    (g : Circle → Matrix.SpecialLinearGroup (Fin n) ℂ) : Prop :=
  IsAnnulusHolomorphic g ∧ ∀ z : Circle, τ.groupAut (g z) = g (primitiveRootCircle r * z)

/-- Definitional unfolding of `IsTwistedLoop`. -/
theorem isTwistedLoop_def {n r : ℕ} (τ : TwistedAut n r)
    (g : Circle → Matrix.SpecialLinearGroup (Fin n) ℂ) :
    IsTwistedLoop τ g ↔
      IsAnnulusHolomorphic g ∧ ∀ z : Circle, τ.groupAut (g z) = g (primitiveRootCircle r * z) := by
  rfl

/-- The twisted holomorphic loop group `SL^τ(S¹)` as a subgroup of `Circle → SL(n, ℂ)`. -/
def TwistedLoopGroup {n r : ℕ} (τ : TwistedAut n r) :
    Subgroup (Circle → Matrix.SpecialLinearGroup (Fin n) ℂ) where
  carrier := {g | IsTwistedLoop τ g}
  one_mem' :=
    ⟨⟨2, by norm_num, fun _ ↦ 1, differentiableOn_const _, fun _ _ ↦ Matrix.det_one,
      fun _ ↦ rfl⟩, fun _ ↦ map_one _⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨⟨r₁, hr₁, G₁, hG₁, hdet₁, heq₁⟩, htw₁⟩
      ⟨⟨r₂, hr₂, G₂, hG₂, hdet₂, heq₂⟩, htw₂⟩
    have hminpos : 0 < min r₁ r₂ := lt_trans zero_lt_one (lt_min hr₁ hr₂)
    have hsub₁ : {z : ℂ | (min r₁ r₂)⁻¹ < ‖z‖ ∧ ‖z‖ < min r₁ r₂} ⊆
        {z : ℂ | r₁⁻¹ < ‖z‖ ∧ ‖z‖ < r₁} := fun z ⟨h1, h2⟩ ↦
      ⟨lt_of_le_of_lt (inv_anti₀ hminpos (min_le_left r₁ r₂)) h1,
        lt_of_lt_of_le h2 (min_le_left r₁ r₂)⟩
    have hsub₂ : {z : ℂ | (min r₁ r₂)⁻¹ < ‖z‖ ∧ ‖z‖ < min r₁ r₂} ⊆
        {z : ℂ | r₂⁻¹ < ‖z‖ ∧ ‖z‖ < r₂} := fun z ⟨h1, h2⟩ ↦
      ⟨lt_of_le_of_lt (inv_anti₀ hminpos (min_le_right r₁ r₂)) h1,
        lt_of_lt_of_le h2 (min_le_right r₁ r₂)⟩
    exact ⟨⟨min r₁ r₂, lt_min hr₁ hr₂, fun z ↦ G₁ z * G₂ z,
      differentiableOn_matrix_mul (hG₁.mono hsub₁) (hG₂.mono hsub₂),
      fun z hz ↦ by rw [Matrix.det_mul, hdet₁ z (hsub₁ hz), hdet₂ z (hsub₂ hz), mul_one],
      fun z ↦ by simp [heq₁ z, heq₂ z, Matrix.SpecialLinearGroup.coe_mul]⟩,
      fun z ↦ by simp [map_mul, htw₁ z, htw₂ z]⟩
  inv_mem' := by
    rintro g ⟨⟨r₀, hr₀, G, hG, hdet, heq⟩, htw⟩
    exact ⟨⟨r₀, hr₀, fun z ↦ (G z).adjugate, differentiableOn_matrix_adjugate hG,
      fun z hz ↦ det_adjugate_of_det_eq_one (hdet z hz),
      fun z ↦ by change (G z).adjugate = _; rw [heq z]; rfl⟩,
      fun z ↦ by simp [map_inv, htw z]⟩

/-- Membership characterization of `TwistedLoopGroup τ`. -/
@[simp]
theorem mem_twistedLoopGroup_iff {n r : ℕ} (τ : TwistedAut n r)
    (g : Circle → Matrix.SpecialLinearGroup (Fin n) ℂ) :
    g ∈ TwistedLoopGroup τ ↔ IsTwistedLoop τ g := by
  rfl

private def mkHolomorphicSubgroup {n r : ℕ} (τ : TwistedAut n r) (D : ℝ → Set ℂ)
    (hD : ∀ ⦃a b : ℝ⦄, 1 < a → a ≤ b → D a ⊆ D b) : Subgroup (TwistedLoopGroup τ) where
  carrier := {g | ∃ r₀ : ℝ, 1 < r₀ ∧ ∃ G : ℂ → Matrix (Fin n) (Fin n) ℂ,
    DifferentiableOn ℂ G (D r₀) ∧ (∀ z ∈ D r₀, (G z).det = 1) ∧
    ∀ z : Circle, G z = (g.1 z : Matrix (Fin n) (Fin n) ℂ)}
  one_mem' := ⟨2, by norm_num, fun _ ↦ 1, differentiableOn_const _, fun _ _ ↦ Matrix.det_one,
    fun _ ↦ rfl⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨r₁, hr₁, G₁, hG₁, hdet₁, heq₁⟩ ⟨r₂, hr₂, G₂, hG₂, hdet₂, heq₂⟩
    have hm : 1 < min r₁ r₂ := lt_min hr₁ hr₂
    have h1 : D (min r₁ r₂) ⊆ D r₁ := hD hm (min_le_left r₁ r₂)
    have h2 : D (min r₁ r₂) ⊆ D r₂ := hD hm (min_le_right r₁ r₂)
    exact ⟨min r₁ r₂, hm, fun z ↦ G₁ z * G₂ z,
      differentiableOn_matrix_mul (hG₁.mono h1) (hG₂.mono h2),
      fun z hz ↦ by rw [Matrix.det_mul, hdet₁ z (h1 hz), hdet₂ z (h2 hz), mul_one],
      fun z ↦ by simp [heq₁ z, heq₂ z, Matrix.SpecialLinearGroup.coe_mul]⟩
  inv_mem' := by
    rintro g ⟨r₀, hr₀, G, hG, hdet, heq⟩
    exact ⟨r₀, hr₀, fun z ↦ (G z).adjugate, differentiableOn_matrix_adjugate hG,
      fun z hz ↦ det_adjugate_of_det_eq_one (hdet z hz),
      fun z ↦ by change (G z).adjugate = _; rw [heq z]; rfl⟩

/-- The twisted unitary loop subgroup `SU^τ(S¹)` of `TwistedLoopGroup τ`. -/
def unitaryLoopSubgroup {n r : ℕ} (τ : TwistedAut n r) :
    Subgroup (TwistedLoopGroup τ) where
  carrier := {g | ∀ z : Circle,
    (g.1 z : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ}
  one_mem' _ := (Matrix.specialUnitaryGroup (Fin n) ℂ).one_mem
  mul_mem' ha hb z := by
    simpa [Matrix.SpecialLinearGroup.coe_mul] using
      (Matrix.specialUnitaryGroup (Fin n) ℂ).mul_mem (ha z) (hb z)
  inv_mem' ha z := specialUnitaryGroup_inv_mem (ha z)

/-- Membership characterization of `unitaryLoopSubgroup τ`. -/
@[simp]
theorem mem_unitaryLoopSubgroup_iff {n r : ℕ} (τ : TwistedAut n r) (g : TwistedLoopGroup τ) :
    g ∈ unitaryLoopSubgroup τ ↔
      ∀ z : Circle, (g.1 z : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  rfl

/-- The positive twisted loop subgroup `SL^τ(D)` consisting of loops extending holomorphically
with determinant `1` to an open disk `{z | ‖z‖ < r₀}` with `1 < r₀`. -/
def positiveLoopSubgroup {n r : ℕ} (τ : TwistedAut n r) : Subgroup (TwistedLoopGroup τ) :=
  mkHolomorphicSubgroup τ (fun r₀ ↦ {z : ℂ | ‖z‖ < r₀})
    fun _ _ _ hab _ hz ↦ lt_of_lt_of_le hz hab

/-- Membership characterization of `positiveLoopSubgroup τ`. -/
@[simp]
theorem mem_positiveLoopSubgroup_iff {n r : ℕ} (τ : TwistedAut n r) (g : TwistedLoopGroup τ) :
    g ∈ positiveLoopSubgroup τ ↔
      ∃ r₀ : ℝ, 1 < r₀ ∧ ∃ G : ℂ → Matrix (Fin n) (Fin n) ℂ,
        DifferentiableOn ℂ G {z : ℂ | ‖z‖ < r₀} ∧
        (∀ z ∈ {z : ℂ | ‖z‖ < r₀}, (G z).det = 1) ∧
        ∀ z : Circle, G z = (g.1 z : Matrix (Fin n) (Fin n) ℂ) := by
  rfl

/-- Entrywise differentiability characterization of `positiveLoopSubgroup τ`. -/
theorem mem_positiveLoopSubgroup_iff_entrywise {n r : ℕ} (τ : TwistedAut n r)
    (g : TwistedLoopGroup τ) :
    g ∈ positiveLoopSubgroup τ ↔
      ∃ r₀ : ℝ, 1 < r₀ ∧ ∃ G : ℂ → Matrix (Fin n) (Fin n) ℂ,
        (∀ i j, DifferentiableOn ℂ (fun z ↦ G z i j) {z : ℂ | ‖z‖ < r₀}) ∧
        (∀ z ∈ {z : ℂ | ‖z‖ < r₀}, (G z).det = 1) ∧
        ∀ z : Circle, G z = (g.1 z : Matrix (Fin n) (Fin n) ℂ) := by
  simp only [mem_positiveLoopSubgroup_iff, differentiableOn_matrix_iff]

/-- The based positive loop subgroup `SL^τ_B(D)` consisting of positive loops whose holomorphic
extension evaluates at `0` into the subgroup `B ≤ SL(n, ℂ)`. -/
def basedPositiveLoopSubgroup {n r : ℕ} (τ : TwistedAut n r)
    (B : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℂ)) :
    Subgroup (TwistedLoopGroup τ) where
  carrier := {g | ∃ r₀ : ℝ, ∃ hr₀ : 1 < r₀, ∃ G : ℂ → Matrix (Fin n) (Fin n) ℂ,
    DifferentiableOn ℂ G {z : ℂ | ‖z‖ < r₀} ∧
    ∃ hdet : ∀ z ∈ {z : ℂ | ‖z‖ < r₀}, (G z).det = 1,
      (∀ z : Circle, G z = (g.1 z : Matrix (Fin n) (Fin n) ℂ)) ∧
      (⟨G 0, hdet 0 (by simp [lt_trans zero_lt_one hr₀])⟩ :
        Matrix.SpecialLinearGroup (Fin n) ℂ) ∈ B}
  one_mem' := ⟨2, by norm_num, fun _ ↦ 1, differentiableOn_const _, fun _ _ ↦ Matrix.det_one,
    fun _ ↦ rfl, B.one_mem⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨r₁, hr₁, G₁, hG₁, hdet₁, heq₁, hB₁⟩ ⟨r₂, hr₂, G₂, hG₂, hdet₂, heq₂, hB₂⟩
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z ↦ G₁ z * G₂ z,
      differentiableOn_matrix_mul
        (hG₁.mono fun _ hz ↦ lt_of_lt_of_le hz (min_le_left r₁ r₂))
        (hG₂.mono fun _ hz ↦ lt_of_lt_of_le hz (min_le_right r₁ r₂)),
      fun z hz ↦ by
        rw [Matrix.det_mul, hdet₁ z (lt_of_lt_of_le hz (min_le_left r₁ r₂)),
          hdet₂ z (lt_of_lt_of_le hz (min_le_right r₁ r₂)), mul_one],
      fun z ↦ by simp [heq₁ z, heq₂ z, Matrix.SpecialLinearGroup.coe_mul],
      B.mul_mem hB₁ hB₂⟩
  inv_mem' := by
    rintro g ⟨r₀, hr₀, G, hG, hdet, heq, hB⟩
    exact ⟨r₀, hr₀, fun z ↦ (G z).adjugate, differentiableOn_matrix_adjugate hG,
      fun z hz ↦ det_adjugate_of_det_eq_one (hdet z hz),
      fun z ↦ by change (G z).adjugate = _; rw [heq z]; rfl,
      B.inv_mem hB⟩

/-- Membership characterization of `basedPositiveLoopSubgroup τ B`. -/
@[simp]
theorem mem_basedPositiveLoopSubgroup_iff {n r : ℕ} (τ : TwistedAut n r)
    (B : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℂ)) (g : TwistedLoopGroup τ) :
    g ∈ basedPositiveLoopSubgroup τ B ↔
      ∃ r₀ : ℝ, ∃ hr₀ : 1 < r₀, ∃ G : ℂ → Matrix (Fin n) (Fin n) ℂ,
        DifferentiableOn ℂ G {z : ℂ | ‖z‖ < r₀} ∧
        ∃ hdet : ∀ z ∈ {z : ℂ | ‖z‖ < r₀}, (G z).det = 1,
          (∀ z : Circle, G z = (g.1 z : Matrix (Fin n) (Fin n) ℂ)) ∧
          (⟨G 0, hdet 0 (by simp [lt_trans zero_lt_one hr₀])⟩ :
            Matrix.SpecialLinearGroup (Fin n) ℂ) ∈ B := by
  rfl

/-- Every based positive loop is a positive loop. -/
theorem basedPositiveLoopSubgroup_le_positiveLoopSubgroup {n r : ℕ} (τ : TwistedAut n r)
    (B : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℂ)) :
    basedPositiveLoopSubgroup τ B ≤ positiveLoopSubgroup τ := by
  rintro g ⟨r₀, hr₀, G, hG, hdet, heq, _⟩
  exact ⟨r₀, hr₀, G, hG, hdet, heq⟩

/-- The punctured-disk twisted loop subgroup `SL^τ(D×)` consisting of loops extending
holomorphically with determinant `1` to `{z | 0 < ‖z‖ < r₀}` for some `1 < r₀`. -/
def puncturedLoopSubgroup {n r : ℕ} (τ : TwistedAut n r) : Subgroup (TwistedLoopGroup τ) :=
  mkHolomorphicSubgroup τ (fun r₀ ↦ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < r₀})
    fun _ _ _ hab _ ⟨h0, hz⟩ ↦ ⟨h0, lt_of_lt_of_le hz hab⟩

/-- Membership characterization of `puncturedLoopSubgroup τ`. -/
@[simp]
theorem mem_puncturedLoopSubgroup_iff {n r : ℕ} (τ : TwistedAut n r) (g : TwistedLoopGroup τ) :
    g ∈ puncturedLoopSubgroup τ ↔
      ∃ r₀ : ℝ, 1 < r₀ ∧ ∃ G : ℂ → Matrix (Fin n) (Fin n) ℂ,
        DifferentiableOn ℂ G {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < r₀} ∧
        (∀ z ∈ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < r₀}, (G z).det = 1) ∧
        ∀ z : Circle, G z = (g.1 z : Matrix (Fin n) (Fin n) ℂ) := by
  rfl

/-- Every positive loop lies in the punctured-disk loop subgroup. -/
theorem positiveLoopSubgroup_le_puncturedLoopSubgroup {n r : ℕ} (τ : TwistedAut n r) :
    positiveLoopSubgroup τ ≤ puncturedLoopSubgroup τ := by
  rintro g ⟨r₀, hr₀, G, hG, hdet, heq⟩
  exact ⟨r₀, hr₀, G, hG.mono fun _ h ↦ h.2, fun z h ↦ hdet z h.2, heq⟩

/-! ### Canonical order-six outer automorphism of `SL(3, ℂ)` -/

/-- The unitary involution `a = ![![0, 0, ζ²], ![0, 1, 0], ![ζ, 0, 0]]` defining the standard
order-six outer automorphism of `SL(3, ℂ)`. -/
noncomputable def orderSixMat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, 0, primitiveRoot 3 ^ 2], ![0, 1, 0], ![primitiveRoot 3, 0, 0]]

/-- Definitional unfolding of `orderSixMat`. -/
theorem orderSixMat_def :
    orderSixMat =
      Matrix.of ![![0, 0, primitiveRoot 3 ^ 2], ![0, 1, 0], ![primitiveRoot 3, 0, 0]] := by
  rfl

private theorem zeta_cube : primitiveRoot 3 ^ 3 = 1 :=
  primitiveRoot_pow_eq_one (by norm_num)

private theorem conj_zeta : starRingEnd ℂ (primitiveRoot 3) = primitiveRoot 3 ^ 2 := by
  rw [conj_primitiveRoot]
  exact (eq_inv_of_mul_eq_one_right
    (show primitiveRoot 3 * primitiveRoot 3 ^ 2 = 1 by rw [← pow_succ', zeta_cube])).symm

private theorem conj_zeta_sq : starRingEnd ℂ (primitiveRoot 3 ^ 2) = primitiveRoot 3 := by
  rw [map_pow, conj_zeta]
  calc (primitiveRoot 3 ^ 2) ^ 2 = primitiveRoot 3 ^ 3 * primitiveRoot 3 := by ring
    _ = primitiveRoot 3 := by rw [zeta_cube, one_mul]

/-- `orderSixMat` is involutive: `orderSixMat * orderSixMat = 1`. -/
theorem orderSixMat_sq : orderSixMat * orderSixMat = 1 := by
  ext i j
  rw [orderSixMat_def, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [← pow_succ, ← pow_succ', zeta_cube]

/-- `orderSixMat` is Hermitian: `orderSixMatᴴ = orderSixMat`. -/
theorem orderSixMat_conjTranspose : orderSixMatᴴ = orderSixMat := by
  ext i j
  rw [orderSixMat_def, Matrix.conjTranspose_apply, RCLike.star_def]
  fin_cases i <;> fin_cases j <;> simp [conj_zeta, conj_zeta_sq]

/-- The inverse of `orderSixMat` is itself. -/
theorem orderSixMat_inv : orderSixMat⁻¹ = orderSixMat :=
  Matrix.inv_eq_right_inv orderSixMat_sq

/-- `orderSixMat` has determinant `-1`. -/
theorem orderSixMat_det : orderSixMat.det = -1 := by
  rw [orderSixMat_def, Matrix.det_fin_three]
  simp [← pow_succ, zeta_cube]

private theorem inv_transpose_mem_su {n : ℕ} {g : Matrix.SpecialLinearGroup (Fin n) ℂ}
    (hg : (g : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ) :
    ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ ∈
      Matrix.specialUnitaryGroup (Fin n) ℂ := by
  have hinv := specialUnitaryGroup_inv_mem hg
  rw [Matrix.mem_specialUnitaryGroup_iff] at hinv ⊢
  refine ⟨?_, by rw [Matrix.det_transpose, hinv.2]⟩
  rw [Matrix.mem_unitaryGroup_iff]
  have h2 := Matrix.mem_unitaryGroup_iff'.mp hinv.1
  have hstar : star (((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ)ᵀ) =
      (star ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))ᵀ := by
    ext i j; simp [Matrix.star_eq_conjTranspose]
  rw [hstar, ← Matrix.transpose_mul, h2, Matrix.transpose_one]

private noncomputable def orderSixGroupFun (g : Matrix.SpecialLinearGroup (Fin 3) ℂ) :
    Matrix.SpecialLinearGroup (Fin 3) ℂ :=
  ⟨orderSixMat * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)ᵀ *
      orderSixMat, by
    rw [Matrix.det_mul, Matrix.det_mul, orderSixMat_det, Matrix.det_transpose, (g⁻¹).prop]; ring⟩

private theorem orderSixGroupFun_mul (g h : Matrix.SpecialLinearGroup (Fin 3) ℂ) :
    orderSixGroupFun (g * h) = orderSixGroupFun g * orderSixGroupFun h := by
  ext i j
  have hmat :
      orderSixMat * (((g * h)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix _ _ ℂ)ᵀ *
        orderSixMat =
      (orderSixMat * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix _ _ ℂ)ᵀ * orderSixMat) *
      (orderSixMat * ((h⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix _ _ ℂ)ᵀ *
        orderSixMat) := by
    rw [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    have hsq : orderSixMat * (orderSixMat *
        (((h⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix _ _ ℂ)ᵀ * orderSixMat)) =
        ((h⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix _ _ ℂ)ᵀ * orderSixMat := by
      rw [← Matrix.mul_assoc, orderSixMat_sq, Matrix.one_mul]
    rw [hsq]
  exact congrFun (congrFun hmat i) j

private theorem orderSixDiag_cube : (orderSixMat * orderSixMatᵀ) ^ 3 = 1 := by
  have h4 : primitiveRoot 3 * primitiveRoot 3 * (primitiveRoot 3 * primitiveRoot 3) =
      primitiveRoot 3 := by
    calc _ = primitiveRoot 3 ^ 3 * primitiveRoot 3 := by ring
      _ = primitiveRoot 3 := by rw [zeta_cube, one_mul]
  have h3 : primitiveRoot 3 * primitiveRoot 3 * primitiveRoot 3 = 1 := by
    calc _ = primitiveRoot 3 ^ 3 := by ring
      _ = 1 := zeta_cube
  have h6 : primitiveRoot 3 ^ 2 * primitiveRoot 3 ^ 2 * primitiveRoot 3 ^ 2 = 1 := by
    calc _ = (primitiveRoot 3 ^ 3) ^ 2 := by ring
      _ = 1 := by rw [zeta_cube, one_pow]
  have hD : orderSixMat * orderSixMatᵀ =
      Matrix.of ![![primitiveRoot 3, 0, 0], ![0, 1, 0], ![0, 0, primitiveRoot 3 ^ 2]] := by
    ext i j; rw [orderSixMat_def, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [pow_two, h4]
  rw [hD, pow_succ, pow_two]; ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [h3, h6]

private theorem orderSixGroupFun_sq (g : Matrix.SpecialLinearGroup (Fin 3) ℂ) :
    (orderSixGroupFun (orderSixGroupFun g) : Matrix (Fin 3) (Fin 3) ℂ) =
      (orderSixMat * orderSixMatᵀ) * (g : Matrix (Fin 3) (Fin 3) ℂ) *
      (orderSixMatᵀ * orderSixMat) := by
  have hinv : ((orderSixGroupFun g)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) =
      ⟨orderSixMat * (g : Matrix (Fin 3) (Fin 3) ℂ)ᵀ * orderSixMat, by
        rw [Matrix.det_mul, Matrix.det_mul, orderSixMat_det, Matrix.det_transpose, g.prop]
        ring⟩ := by
    apply inv_eq_of_mul_eq_one_right; ext i j
    have hg : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)ᵀ *
        (g : Matrix (Fin 3) (Fin 3) ℂ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one]
    have h1 : (orderSixMat * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) :
          Matrix (Fin 3) (Fin 3) ℂ)ᵀ * orderSixMat) *
        (orderSixMat * (g : Matrix (Fin 3) (Fin 3) ℂ)ᵀ * orderSixMat) = 1 := by
      calc _ = orderSixMat * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) :
              Matrix (Fin 3) (Fin 3) ℂ)ᵀ * (orderSixMat * orderSixMat) *
              (g : Matrix (Fin 3) (Fin 3) ℂ)ᵀ * orderSixMat := by
            simp [Matrix.mul_assoc]
        _ = orderSixMat * (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) :
              Matrix (Fin 3) (Fin 3) ℂ)ᵀ * (g : Matrix (Fin 3) (Fin 3) ℂ)ᵀ) * orderSixMat := by
            rw [orderSixMat_sq]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hg, mul_one, orderSixMat_sq]
    exact congrFun (congrFun h1 i) j
  change orderSixMat * (((orderSixGroupFun g)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) :
      Matrix (Fin 3) (Fin 3) ℂ)ᵀ * orderSixMat = _
  rw [hinv]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private theorem orderSix_conj_cube (X : Matrix (Fin 3) (Fin 3) ℂ) :
    (orderSixMat * orderSixMatᵀ) *
      ((orderSixMat * orderSixMatᵀ) *
        ((orderSixMat * orderSixMatᵀ) * X * (orderSixMatᵀ * orderSixMat)) *
        (orderSixMatᵀ * orderSixMat)) *
      (orderSixMatᵀ * orderSixMat) = X := by
  let D : Matrix (Fin 3) (Fin 3) ℂ := orderSixMat * orderSixMatᵀ
  let E : Matrix (Fin 3) (Fin 3) ℂ := orderSixMatᵀ * orderSixMat
  have hD3 : D * D * D = 1 := by simpa [D, pow_succ, pow_two] using orderSixDiag_cube
  have hDE : D * E = 1 := by
    have hTsq : orderSixMatᵀ * orderSixMatᵀ = 1 := by
      rw [← Matrix.transpose_mul, orderSixMat_sq, Matrix.transpose_one]
    calc D * E = orderSixMat * (orderSixMatᵀ * orderSixMatᵀ) * orderSixMat := by
            simp [D, E, Matrix.mul_assoc]
      _ = 1 := by rw [hTsq, Matrix.mul_one, orderSixMat_sq]
  have hE3 : E * E * E = 1 := by
    have hD2E2 : D * D * (E * E) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc D E E, hDE, Matrix.one_mul, hDE]
    calc E * E * E = (D * D * D) * (E * E * E) := by rw [hD3, Matrix.one_mul]
      _ = D * D * (D * E) * (E * E) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hDE, Matrix.mul_one, hD2E2]
  change D * (D * (D * X * E) * E) * E = X
  calc D * (D * (D * X * E) * E) * E = (D * D * D) * X * (E * E * E) := by simp [Matrix.mul_assoc]
    _ = X := by rw [hD3, hE3, Matrix.one_mul, Matrix.mul_one]

private theorem orderSixGroupFun_iter6 (g : Matrix.SpecialLinearGroup (Fin 3) ℂ) :
    orderSixGroupFun^[6] g = g := by
  ext i j
  have hfinal : (orderSixGroupFun^[6] g : Matrix (Fin 3) (Fin 3) ℂ) =
      (g : Matrix (Fin 3) (Fin 3) ℂ) := by
    change (orderSixGroupFun (orderSixGroupFun (orderSixGroupFun (orderSixGroupFun
      (orderSixGroupFun (orderSixGroupFun g))))) : Matrix (Fin 3) (Fin 3) ℂ) = _
    rw [orderSixGroupFun_sq, orderSixGroupFun_sq, orderSixGroupFun_sq]; exact orderSix_conj_cube _
  exact congrFun (congrFun hfinal i) j

private noncomputable def orderSixLieLin :
    Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ where
  toFun A := -(orderSixMat * Aᵀ * orderSixMat)
  map_add' A B := by simp [Matrix.transpose_add, mul_add, add_mul, add_comm]
  map_smul' c A := by simp [Matrix.transpose_smul]

/-- The canonical order-six outer automorphism of `SL(3, ℂ)` given by
`τ(g) = a⁻¹ (g⁻¹)ᵀ a` and `τ_lie(A) = -a⁻¹ Aᵀ a` with `a = orderSixMat`. -/
noncomputable def orderSixAut : TwistedAut 3 6 where
  pos := by norm_num
  groupAut :=
    { toFun := orderSixGroupFun
      invFun := orderSixGroupFun^[5]
      left_inv := fun g ↦ by simpa [Function.iterate_succ_apply] using orderSixGroupFun_iter6 g
      right_inv := fun g ↦ by simpa [Function.iterate_succ_apply'] using orderSixGroupFun_iter6 g
      map_mul' := orderSixGroupFun_mul }
  lieAut := orderSixLieLin
  groupAut_iter := funext orderSixGroupFun_iter6
  lieAut_iter := by
    funext A
    have h2 : ∀ X : Matrix (Fin 3) (Fin 3) ℂ,
        orderSixLieLin (orderSixLieLin X) =
          (orderSixMat * orderSixMatᵀ) * X * (orderSixMatᵀ * orderSixMat) := fun X ↦ by
      simp [orderSixLieLin, Matrix.transpose_mul, Matrix.mul_assoc]
    change orderSixLieLin (orderSixLieLin (orderSixLieLin (orderSixLieLin
      (orderSixLieLin (orderSixLieLin A))))) = A
    rw [h2, h2, h2]; exact orderSix_conj_cube A
  lieAut_trace := fun A hA ↦ by
    change (-(orderSixMat * Aᵀ * orderSixMat)).trace = 0
    rw [Matrix.trace_neg, Matrix.trace_mul_cycle, orderSixMat_sq, one_mul,
      Matrix.trace_transpose, hA, neg_zero]
  lieAut_bracket := fun A B ↦ by
    change -(orderSixMat * (A * B - B * A)ᵀ * orderSixMat) =
      (-(orderSixMat * Aᵀ * orderSixMat)) * (-(orderSixMat * Bᵀ * orderSixMat)) -
      (-(orderSixMat * Bᵀ * orderSixMat)) * (-(orderSixMat * Aᵀ * orderSixMat))
    have hmul : ∀ X Y : Matrix (Fin 3) (Fin 3) ℂ,
        (orderSixMat * X * orderSixMat) * (orderSixMat * Y * orderSixMat) =
          orderSixMat * (X * Y) * orderSixMat := fun X Y ↦ by
      calc _ = orderSixMat * X * (orderSixMat * orderSixMat) * Y * orderSixMat := by
            simp [Matrix.mul_assoc]
        _ = orderSixMat * (X * Y) * orderSixMat := by rw [orderSixMat_sq]; simp [Matrix.mul_assoc]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      mul_sub, sub_mul, neg_sub, neg_mul_neg, neg_mul_neg, hmul, hmul]
  lieAut_conjTranspose := fun A ↦ by
    change -(orderSixMat * Aᴴᵀ * orderSixMat) = (-(orderSixMat * Aᵀ * orderSixMat))ᴴ
    rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      orderSixMat_conjTranspose, Matrix.mul_assoc]
    have hT : Aᴴᵀ = Aᵀᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [hT]
  groupAut_unitary := fun g hg ↦ by
    have hinvT := inv_transpose_mem_su hg
    rw [Matrix.mem_specialUnitaryGroup_iff] at hinvT ⊢
    refine ⟨?_, by
      change (orderSixMat * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix _ _ ℂ)ᵀ *
        orderSixMat).det = 1
      rw [Matrix.det_mul, Matrix.det_mul, orderSixMat_det, hinvT.2]; ring⟩
    have haU : orderSixMat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        orderSixMat_conjTranspose, orderSixMat_sq]
    exact (Matrix.unitaryGroup (Fin 3) ℂ).mul_mem
      ((Matrix.unitaryGroup (Fin 3) ℂ).mul_mem haU hinvT.1) haU

/-- Matrix action of `orderSixAut.groupAut`. -/
@[simp]
theorem orderSixAut_groupAut_coe (g : Matrix.SpecialLinearGroup (Fin 3) ℂ) :
    (orderSixAut.groupAut g : Matrix (Fin 3) (Fin 3) ℂ) =
      orderSixMat⁻¹ *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)ᵀ *
        orderSixMat := by
  rw [orderSixMat_inv]; rfl

/-- Matrix action of `orderSixAut.lieAut`. -/
@[simp]
theorem orderSixAut_lieAut_apply (A : Matrix (Fin 3) (Fin 3) ℂ) :
    orderSixAut.lieAut A = -(orderSixMat⁻¹ * Aᵀ * orderSixMat) := by
  rw [orderSixMat_inv]; rfl

/-! ### Unitary conjugation and the conjugated order-six automorphism -/

private def conjTwistedAut {n r : ℕ} (τ : TwistedAut n r)
    (c : Matrix.SpecialLinearGroup (Fin n) ℂ)
    (hc : (c : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ) :
    TwistedAut n r := by
  let cm : Matrix (Fin n) (Fin n) ℂ := c
  have hcU : cm * cmᴴ = 1 := by
    simpa [cm, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup hc)
  have hcU' : cmᴴ * cm = 1 := by
    simpa [cm, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup hc)
  have hcm1 : ∀ X : Matrix (Fin n) (Fin n) ℂ, cm * (cmᴴ * X * cm) * cmᴴ = X := fun X ↦ by
    calc _ = (cm * cmᴴ) * X * (cm * cmᴴ) := by simp [Matrix.mul_assoc]
      _ = X := by rw [hcU, Matrix.one_mul, Matrix.mul_one]
  have hcm2 : ∀ X : Matrix (Fin n) (Fin n) ℂ, cmᴴ * (cm * X * cmᴴ) * cm = X := fun X ↦ by
    calc _ = (cmᴴ * cm) * X * (cmᴴ * cm) := by simp [Matrix.mul_assoc]
      _ = X := by rw [hcU', Matrix.one_mul, Matrix.mul_one]
  let fg : Matrix.SpecialLinearGroup (Fin n) ℂ → Matrix.SpecialLinearGroup (Fin n) ℂ :=
    fun g ↦ c⁻¹ * τ.groupAut (c * g * c⁻¹) * c
  let fl : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun A ↦ cmᴴ * τ.lieAut (cm * A * cmᴴ) * cm
  refine
    { pos := τ.pos
      groupAut :=
        { toFun := fg, invFun := fun g ↦ c⁻¹ * τ.groupAut.symm (c * g * c⁻¹) * c
          left_inv := fun g ↦ by simp [fg, mul_assoc]
          right_inv := fun g ↦ by simp [fg, mul_assoc]
          map_mul' := fun g h ↦ by
            have h1 : c * (g * h) * c⁻¹ = (c * g * c⁻¹) * (c * h * c⁻¹) := by simp [mul_assoc]
            dsimp only [fg]; rw [h1, map_mul]; simp [mul_assoc] }
      lieAut :=
        { toFun := fl, map_add' := fun _ _ ↦ by simp [fl, mul_add, add_mul, map_add]
          map_smul' := fun _ _ ↦ by simp [fl] }
      groupAut_iter := funext fun g ↦ by
        have hiter : ∀ k : ℕ, fg^[k] g = c⁻¹ * ((τ.groupAut : _ → _)^[k] (c * g * c⁻¹)) * c := by
          intro k; induction k with
          | zero => simp [mul_assoc]
          | succ k ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
            dsimp only [fg]; simp [mul_assoc]
        change fg^[r] g = g; rw [hiter r, τ.groupAut_iter]; simp [mul_assoc]
      lieAut_iter := funext fun A ↦ by
        have hiter : ∀ k : ℕ, fl^[k] A = cmᴴ * ((τ.lieAut : _ → _)^[k] (cm * A * cmᴴ)) * cm := by
          intro k; induction k with
          | zero => exact (hcm2 A).symm
          | succ k ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
            dsimp only [fl]; rw [hcm1]
        change fl^[r] A = A; rw [hiter r, τ.lieAut_iter]; exact hcm2 A
      lieAut_trace := fun A hA ↦ by
        change (cmᴴ * τ.lieAut (cm * A * cmᴴ) * cm).trace = 0
        rw [Matrix.trace_mul_cycle, hcU, Matrix.one_mul]
        exact τ.lieAut_trace _ (by rw [Matrix.trace_mul_cycle, hcU', Matrix.one_mul, hA])
      lieAut_bracket := fun A B ↦ by
        change cmᴴ * τ.lieAut (cm * (A * B - B * A) * cmᴴ) * cm =
          (cmᴴ * τ.lieAut (cm * A * cmᴴ) * cm) * (cmᴴ * τ.lieAut (cm * B * cmᴴ) * cm) -
          (cmᴴ * τ.lieAut (cm * B * cmᴴ) * cm) * (cmᴴ * τ.lieAut (cm * A * cmᴴ) * cm)
        have hm₁ : ∀ X Y, (cm * X * cmᴴ) * (cm * Y * cmᴴ) = cm * (X * Y) * cmᴴ := fun X Y ↦ by
          calc _ = cm * X * (cmᴴ * cm) * Y * cmᴴ := by simp [Matrix.mul_assoc]
            _ = _ := by rw [hcU']; simp [Matrix.mul_assoc]
        have hm₂ : ∀ X Y, (cmᴴ * X * cm) * (cmᴴ * Y * cm) = cmᴴ * (X * Y) * cm := fun X Y ↦ by
          calc _ = cmᴴ * X * (cm * cmᴴ) * Y * cm := by simp [Matrix.mul_assoc]
            _ = _ := by rw [hcU]; simp [Matrix.mul_assoc]
        have h1 : cm * (A * B - B * A) * cmᴴ =
            (cm * A * cmᴴ) * (cm * B * cmᴴ) - (cm * B * cmᴴ) * (cm * A * cmᴴ) := by
          rw [hm₁, hm₁, mul_sub, sub_mul]
        rw [h1, τ.lieAut_bracket, mul_sub, sub_mul, hm₂, hm₂]
      lieAut_conjTranspose := fun A ↦ by
        change cmᴴ * τ.lieAut (cm * Aᴴ * cmᴴ) * cm = (cmᴴ * τ.lieAut (cm * A * cmᴴ) * cm)ᴴ
        have h1 : cm * Aᴴ * cmᴴ = (cm * A * cmᴴ)ᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [h1, τ.lieAut_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      groupAut_unitary := fun g hg ↦ by
        have hcInv := specialUnitaryGroup_inv_mem hc
        have hinner : ((c * g * c⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix _ _ ℂ) ∈
            Matrix.specialUnitaryGroup (Fin n) ℂ := by
          simpa [Matrix.SpecialLinearGroup.coe_mul] using
            (Matrix.specialUnitaryGroup (Fin n) ℂ).mul_mem
              ((Matrix.specialUnitaryGroup (Fin n) ℂ).mul_mem hc hg) hcInv
        simpa [fg, Matrix.SpecialLinearGroup.coe_mul] using
          (Matrix.specialUnitaryGroup (Fin n) ℂ).mul_mem
            ((Matrix.specialUnitaryGroup (Fin n) ℂ).mul_mem hcInv (τ.groupAut_unitary _ hinner))
            hc }

/-- The unitary change-of-basis matrix `c = ![![0, i, 0], ![i, 0, 0], ![0, 0, 1]] ∈ SU(3)`
conjugating `orderSixAut` into `conjOrderSixAut`. -/
def conjOrderSixChange : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, Complex.I, 0], ![Complex.I, 0, 0], ![0, 0, 1]]

/-- Definitional unfolding of `conjOrderSixChange`. -/
theorem conjOrderSixChange_def :
    conjOrderSixChange = Matrix.of ![![0, Complex.I, 0], ![Complex.I, 0, 0], ![0, 0, 1]] := by
  rfl

/-- `conjOrderSixChange` has determinant `1`. -/
theorem conjOrderSixChange_det : conjOrderSixChange.det = 1 := by
  rw [conjOrderSixChange_def, Matrix.det_fin_three]; simp

/-- `conjOrderSixChange` belongs to `SU(3)`. -/
theorem conjOrderSixChange_mem_su3 :
    conjOrderSixChange ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, conjOrderSixChange_det⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [conjOrderSixChange_def, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp

/-- `conjOrderSixChange` viewed as an element of `SL(3, ℂ)`. -/
def conjOrderSixChangeSL : Matrix.SpecialLinearGroup (Fin 3) ℂ :=
  ⟨conjOrderSixChange, conjOrderSixChange_det⟩

/-- Coercion of `conjOrderSixChangeSL` to a matrix. -/
@[simp]
theorem coe_conjOrderSixChangeSL :
    (conjOrderSixChangeSL : Matrix (Fin 3) (Fin 3) ℂ) = conjOrderSixChange := by
  rfl

/-- Inverse of `conjOrderSixChange` equals its conjugate transpose. -/
theorem conjOrderSixChange_inv : conjOrderSixChange⁻¹ = conjOrderSixChangeᴴ := by
  apply Matrix.inv_eq_right_inv
  simpa [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff.mp
      (Matrix.specialUnitaryGroup_le_unitaryGroup conjOrderSixChange_mem_su3)

/-- The conjugated matrix `â = ![![-1, 0, 0], ![0, 0, i ζ²], ![0, i ζ, 0]]`. -/
noncomputable def conjOrderSixMat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![-1, 0, 0], ![0, 0, Complex.I * primitiveRoot 3 ^ 2],
    ![0, Complex.I * primitiveRoot 3, 0]]

/-- Definitional unfolding of `conjOrderSixMat`. -/
theorem conjOrderSixMat_def :
    conjOrderSixMat =
      Matrix.of ![![-1, 0, 0], ![0, 0, Complex.I * primitiveRoot 3 ^ 2],
        ![0, Complex.I * primitiveRoot 3, 0]] := by
  rfl

/-- `conjOrderSixMat = cᵀ a c`. -/
theorem conjOrderSixMat_eq :
    conjOrderSixMat = conjOrderSixChangeᵀ * orderSixMat * conjOrderSixChange := by
  ext i j
  rw [conjOrderSixMat_def, conjOrderSixChange_def, orderSixMat_def]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, mul_comm]

/-- `conjOrderSixMat * conjOrderSixMatᴴ = 1`. -/
theorem conjOrderSixMat_mul_conjTranspose : conjOrderSixMat * conjOrderSixMatᴴ = 1 := by
  have h1 : -(Complex.I * primitiveRoot 3 ^ 2 * (Complex.I * (primitiveRoot 3 ^ 2) ^ 2)) = 1 := by
    calc _ = -(Complex.I ^ 2) * (primitiveRoot 3 ^ 3) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq, zeta_cube]; ring
  have h2 : -(Complex.I * primitiveRoot 3 * (Complex.I * primitiveRoot 3 ^ 2)) = 1 := by
    calc _ = -(Complex.I ^ 2) * primitiveRoot 3 ^ 3 := by ring
      _ = 1 := by rw [Complex.I_sq, zeta_cube]; ring
  ext i j
  rw [conjOrderSixMat_def, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, RCLike.star_def, conj_zeta, h1, h2]

/-- The inverse of `conjOrderSixMat` equals its conjugate transpose. -/
theorem conjOrderSixMat_inv : conjOrderSixMat⁻¹ = conjOrderSixMatᴴ :=
  Matrix.inv_eq_right_inv conjOrderSixMat_mul_conjTranspose

/-- The conjugated order-six outer automorphism `τ̂(g) = â⁻¹ (g⁻¹)ᵀ â` of `SL(3, ℂ)`. -/
noncomputable def conjOrderSixAut : TwistedAut 3 6 :=
  conjTwistedAut orderSixAut conjOrderSixChangeSL conjOrderSixChange_mem_su3

/-- Conjugation relation `τ̂(g) = c⁻¹ τ(c g c⁻¹) c` in `SL(3, ℂ)`. -/
theorem conjOrderSixAut_eq_conj (g : Matrix.SpecialLinearGroup (Fin 3) ℂ) :
    conjOrderSixAut.groupAut g =
      conjOrderSixChangeSL⁻¹ *
        orderSixAut.groupAut (conjOrderSixChangeSL * g * conjOrderSixChangeSL⁻¹) *
        conjOrderSixChangeSL := by
  rfl

/-- Conjugation relation for the Lie-algebra automorphism `τ̂_lie`. -/
theorem conjOrderSixAut_lieAut_eq_conj (A : Matrix (Fin 3) (Fin 3) ℂ) :
    conjOrderSixAut.lieAut A =
      conjOrderSixChange⁻¹ *
        orderSixAut.lieAut (conjOrderSixChange * A * conjOrderSixChange⁻¹) *
        conjOrderSixChange := by
  rw [conjOrderSixChange_inv]; rfl

private theorem conjOrderSixChange_transpose : conjOrderSixChangeᵀ = conjOrderSixChange := by
  ext i j; rw [conjOrderSixChange_def]; fin_cases i <;> fin_cases j <;> simp

private theorem conjOrderSixChange_conjTranspose_transpose :
    conjOrderSixChangeᴴᵀ = conjOrderSixChangeᴴ := by
  ext i j; rw [conjOrderSixChange_def]
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

private theorem conjOrderSixChangeSL_inv_coe :
    ((conjOrderSixChangeSL⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) =
      conjOrderSixChangeᴴ := by
  have hcU' : conjOrderSixChangeᴴ * conjOrderSixChange = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp
        (Matrix.specialUnitaryGroup_le_unitaryGroup conjOrderSixChange_mem_su3)
  have hmul : conjOrderSixChange *
      ((conjOrderSixChangeSL⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix _ _ ℂ) = 1 := by
    rw [← coe_conjOrderSixChangeSL, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one]
  calc _ = (conjOrderSixChangeᴴ * conjOrderSixChange) *
          ((conjOrderSixChangeSL⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix _ _ ℂ) := by
          rw [hcU', Matrix.one_mul]
    _ = conjOrderSixChangeᴴ * (conjOrderSixChange *
          ((conjOrderSixChangeSL⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix _ _ ℂ)) :=
          Matrix.mul_assoc _ _ _
    _ = conjOrderSixChangeᴴ := by rw [hmul, Matrix.mul_one]

/-- Matrix formula for `conjOrderSixAut.groupAut`: `τ̂(g) = â⁻¹ (g⁻¹)ᵀ â`. -/
@[simp]
theorem conjOrderSixAut_groupAut_coe (g : Matrix.SpecialLinearGroup (Fin 3) ℂ) :
    (conjOrderSixAut.groupAut g : Matrix (Fin 3) (Fin 3) ℂ) =
      conjOrderSixMat⁻¹ *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)ᵀ *
        conjOrderSixMat := by
  have hconjT : conjOrderSixMatᴴ = conjOrderSixChangeᴴ * orderSixMat * conjOrderSixChangeᴴ := by
    rw [conjOrderSixMat_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      orderSixMat_conjTranspose, conjOrderSixChange_transpose, Matrix.mul_assoc]
  rw [conjOrderSixAut_eq_conj, conjOrderSixMat_inv, hconjT, conjOrderSixMat_eq,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    orderSixAut_groupAut_coe, orderSixMat_inv, conjOrderSixChangeSL_inv_coe,
    coe_conjOrderSixChangeSL]
  have hginv : ((conjOrderSixChangeSL * g * conjOrderSixChangeSL⁻¹)⁻¹ :
      Matrix.SpecialLinearGroup (Fin 3) ℂ) =
      conjOrderSixChangeSL * g⁻¹ * conjOrderSixChangeSL⁻¹ := by simp [mul_assoc]
  rw [hginv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    conjOrderSixChangeSL_inv_coe, coe_conjOrderSixChangeSL,
    Matrix.transpose_mul, Matrix.transpose_mul, conjOrderSixChange_transpose,
    conjOrderSixChange_conjTranspose_transpose]
  simp only [Matrix.mul_assoc]

/-- Matrix formula for `conjOrderSixAut.lieAut`: `τ̂_lie(A) = -â⁻¹ Aᵀ â`. -/
@[simp]
theorem conjOrderSixAut_lieAut_apply (A : Matrix (Fin 3) (Fin 3) ℂ) :
    conjOrderSixAut.lieAut A = -(conjOrderSixMat⁻¹ * Aᵀ * conjOrderSixMat) := by
  have hconjT : conjOrderSixMatᴴ = conjOrderSixChangeᴴ * orderSixMat * conjOrderSixChangeᴴ := by
    rw [conjOrderSixMat_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      orderSixMat_conjTranspose, conjOrderSixChange_transpose, Matrix.mul_assoc]
  rw [conjOrderSixAut_lieAut_eq_conj, orderSixAut_lieAut_apply, orderSixMat_inv,
    conjOrderSixChange_inv, conjOrderSixMat_inv, hconjT, conjOrderSixMat_eq,
    Matrix.transpose_mul, Matrix.transpose_mul, conjOrderSixChange_transpose,
    conjOrderSixChange_conjTranspose_transpose]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-! ### Explicit descriptions of all six eigenspaces of `conjOrderSixAut` -/

private theorem conjOrderSix_lieAut_entries (A : Matrix (Fin 3) (Fin 3) ℂ) :
    conjOrderSixAut.lieAut A =
      Matrix.of ![![-A 0 0, Complex.I * primitiveRoot 3 * A 2 0,
            Complex.I * primitiveRoot 3 ^ 2 * A 1 0],
        ![-(Complex.I * primitiveRoot 3 ^ 2 * A 0 2), -A 2 2,
            -(primitiveRoot 3 * A 1 2)],
        ![-(Complex.I * primitiveRoot 3 * A 0 1), -(primitiveRoot 3 ^ 2 * A 2 1),
            -A 1 1]] := by
  rw [conjOrderSixAut_lieAut_apply, conjOrderSixMat_inv, conjOrderSixMat_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.neg_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.star_def, map_mul, Complex.conj_I, conj_zeta, conj_zeta_sq, map_zero, map_neg,
      map_one]
  · ring
  · ring
  · ring
  · ring
  · calc _ = Complex.I ^ 2 * primitiveRoot 3 ^ 3 * A 2 2 := by ring
      _ = -A 2 2 := by rw [Complex.I_sq, zeta_cube]; ring
  · calc _ = Complex.I ^ 2 * (primitiveRoot 3 ^ 3 * primitiveRoot 3) * A 1 2 := by ring
      _ = -(primitiveRoot 3 * A 1 2) := by rw [Complex.I_sq, zeta_cube]; ring
  · ring
  · calc _ = Complex.I ^ 2 * primitiveRoot 3 ^ 2 * A 2 1 := by ring
      _ = -(primitiveRoot 3 ^ 2 * A 2 1) := by rw [Complex.I_sq]; ring
  · calc _ = Complex.I ^ 2 * primitiveRoot 3 ^ 3 * A 1 1 := by ring
      _ = -A 1 1 := by rw [Complex.I_sq, zeta_cube]; ring

private theorem xi_pow_four : primitiveRoot 6 ^ 4 = primitiveRoot 3 ^ 2 := by
  calc primitiveRoot 6 ^ 4 = (primitiveRoot 6 ^ 2) ^ 2 := by ring
    _ = primitiveRoot 3 ^ 2 := by rw [primitiveRootSix_sq]

private theorem xi_pow_one : primitiveRoot 6 ^ 1 = -primitiveRoot 3 ^ 2 := by
  calc primitiveRoot 6 ^ 1 = -(primitiveRoot 6 ^ 3 * primitiveRoot 6) := by
        rw [primitiveRootSix_cube]; ring
    _ = -primitiveRoot 3 ^ 2 := by rw [← xi_pow_four]; ring

private theorem xi_pow_five : primitiveRoot 6 ^ 5 = -primitiveRoot 3 := by
  calc primitiveRoot 6 ^ 5 = primitiveRoot 6 ^ 3 * primitiveRoot 6 ^ 2 := by ring
    _ = -primitiveRoot 3 := by rw [primitiveRootSix_cube, primitiveRootSix_sq]; ring

private theorem zeta_ne_zero : primitiveRoot 3 ≠ 0 := primitiveRoot_ne_zero 3

private theorem zeta_im_pos : 0 < (primitiveRoot 3).im := by
  rw [primitiveRootThree_eq]; simp

private theorem zeta_ne_one : primitiveRoot 3 ≠ 1 := fun h ↦ by
  have h1 : (primitiveRoot 3).im = 0 := by simpa using congrArg Complex.im h
  linarith [zeta_im_pos]

private theorem zeta_ne_neg_one : primitiveRoot 3 ≠ -1 := fun h ↦ by
  have h1 : (primitiveRoot 3).im = 0 := by simpa using congrArg Complex.im h
  linarith [zeta_im_pos]

private theorem zeta_sq_ne_one : primitiveRoot 3 ^ 2 ≠ 1 := fun h ↦
  zeta_ne_one (by
    calc primitiveRoot 3 = primitiveRoot 3 * primitiveRoot 3 ^ 2 := by rw [h, mul_one]
      _ = 1 := by rw [← pow_succ', zeta_cube])

private theorem zeta_sq_ne_neg_one : primitiveRoot 3 ^ 2 ≠ -1 := fun h ↦
  zeta_ne_neg_one (by
    calc primitiveRoot 3 = -(primitiveRoot 3 * primitiveRoot 3 ^ 2) := by rw [h]; ring
      _ = -1 := by rw [← pow_succ', zeta_cube])

private theorem zeta_ne_zeta_sq : primitiveRoot 3 ≠ primitiveRoot 3 ^ 2 := fun h ↦
  zeta_ne_one (sub_eq_zero.mp ((mul_eq_zero.mp
    (show primitiveRoot 3 * (1 - primitiveRoot 3) = 0 by linear_combination h)).resolve_left
      zeta_ne_zero)).symm

private theorem zeta_ne_neg_zeta_sq : primitiveRoot 3 ≠ -primitiveRoot 3 ^ 2 := fun h ↦
  zeta_ne_neg_one (eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp
    (show primitiveRoot 3 * (1 + primitiveRoot 3) = 0 by linear_combination h)).resolve_left
      zeta_ne_zero))

private theorem zeta_pow_four : primitiveRoot 3 ^ 4 = primitiveRoot 3 := by
  calc primitiveRoot 3 ^ 4 = primitiveRoot 3 ^ 3 * primitiveRoot 3 := by ring
    _ = primitiveRoot 3 := by rw [zeta_cube, one_mul]

private theorem diag_zero_of_ne {lam x y z : ℂ} (hne1 : lam ≠ 1) (hne2 : lam ≠ -1)
    (htr : x + y + z = 0) (h0 : -x = lam * x) (h1 : -z = lam * y) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx : x = 0 := (mul_eq_zero.mp
    (show (lam + 1) * x = 0 by linear_combination -h0)).resolve_left
      fun h ↦ hne2 (eq_neg_of_add_eq_zero_left h)
  have hy : y = 0 := (mul_eq_zero.mp
    (show (lam - 1) * y = 0 by linear_combination -h1 - htr + hx)).resolve_left
      (sub_ne_zero.mpr hne1)
  exact ⟨hx, hy, by linear_combination htr - hx - hy⟩

private theorem pair_zero {c lam x y : ℂ} (hne : lam ^ 2 ≠ c ^ 2)
    (h1 : Complex.I * c * y = lam * x) (h2 : -(Complex.I * c * x) = lam * y) :
    x = 0 ∧ y = 0 :=
  ⟨(mul_eq_zero.mp (show (lam ^ 2 - c ^ 2) * x = 0 by
      linear_combination -lam * h1 - Complex.I * c * h2 - c ^ 2 * x * Complex.I_sq)).resolve_left
      (sub_ne_zero.mpr hne),
    (mul_eq_zero.mp (show (lam ^ 2 - c ^ 2) * y = 0 by
      linear_combination -lam * h2 + Complex.I * c * h1 - c ^ 2 * y * Complex.I_sq)).resolve_left
      (sub_ne_zero.mpr hne)⟩

private theorem eigenspace_conjOrderSix_entries {k : ZMod 6} {lam : ℂ}
    (hlam : primitiveRoot 6 ^ k.val = lam) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A ∈ eigenspace conjOrderSixAut k ↔
      A 0 0 + A 1 1 + A 2 2 = 0 ∧
      (-A 0 0 = lam * A 0 0) ∧
      (Complex.I * primitiveRoot 3 * A 2 0 = lam * A 0 1) ∧
      (Complex.I * primitiveRoot 3 ^ 2 * A 1 0 = lam * A 0 2) ∧
      (-(Complex.I * primitiveRoot 3 ^ 2 * A 0 2) = lam * A 1 0) ∧
      (-A 2 2 = lam * A 1 1) ∧
      (-(primitiveRoot 3 * A 1 2) = lam * A 1 2) ∧
      (-(Complex.I * primitiveRoot 3 * A 0 1) = lam * A 2 0) ∧
      (-(primitiveRoot 3 ^ 2 * A 2 1) = lam * A 2 1) ∧
      (-A 1 1 = lam * A 2 2) := by
  rw [mem_eigenspace_iff, conjOrderSix_lieAut_entries, hlam]
  constructor
  · rintro ⟨htr, heq⟩
    refine ⟨by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using htr,
      by simpa using congrFun (congrFun heq 0) 0, by simpa using congrFun (congrFun heq 0) 1,
      by simpa using congrFun (congrFun heq 0) 2, by simpa using congrFun (congrFun heq 1) 0,
      by simpa using congrFun (congrFun heq 1) 1, by simpa using congrFun (congrFun heq 1) 2,
      by simpa using congrFun (congrFun heq 2) 0, by simpa using congrFun (congrFun heq 2) 1,
      by simpa using congrFun (congrFun heq 2) 2⟩
  · rintro ⟨htr, h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
    refine ⟨by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using htr, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]

private theorem zeta_sq_sq : (primitiveRoot 3 ^ 2) ^ 2 = primitiveRoot 3 := by
  rw [show (primitiveRoot 3 ^ 2) ^ 2 = primitiveRoot 3 ^ 4 by ring, zeta_pow_four]

/-- Explicit characterization of the `(-1)`-eigenspace of `conjOrderSixAut`. -/
theorem mem_conjOrderSix_eigenspace_neg_one_iff (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A ∈ eigenspace conjOrderSixAut (-1) ↔
      ∃ a b : ℂ, A = Matrix.of ![![0, a, 0], ![0, 0, b], ![Complex.I * a, 0, 0]] := by
  rw [eigenspace_conjOrderSix_entries (lam := -primitiveRoot 3)
    (by rw [show ((-1 : ZMod 6).val) = 5 by decide, xi_pow_five])]
  constructor
  · rintro ⟨htr, h00, h01, h02, h10, h11, _, _, h21, _⟩
    obtain ⟨ha00, ha11, ha22⟩ := diag_zero_of_ne
      (fun h ↦ zeta_ne_neg_one (by linear_combination -h))
      (fun h ↦ zeta_ne_one (by linear_combination -h)) htr h00 h11
    obtain ⟨ha02, ha10⟩ := pair_zero
      (by rw [neg_sq, zeta_sq_sq]; exact zeta_ne_zeta_sq.symm) h02 h10
    have ha21 : A 2 1 = 0 := (mul_eq_zero.mp
      (show (primitiveRoot 3 - primitiveRoot 3 ^ 2) * A 2 1 = 0 by
        linear_combination h21)).resolve_left (sub_ne_zero.mpr zeta_ne_zeta_sq)
    have ha20 : A 2 0 = Complex.I * A 0 1 := sub_eq_zero.mp ((mul_eq_zero.mp
      (show primitiveRoot 3 * (A 2 0 - Complex.I * A 0 1) = 0 by
        linear_combination -Complex.I * h01 + A 2 0 * primitiveRoot 3 * Complex.I_sq)).resolve_left
        zeta_ne_zero)
    exact ⟨A 0 1, A 1 2, by ext i j; fin_cases i <;> fin_cases j <;>
      simp [ha00, ha11, ha22, ha21, ha02, ha10, ha20]⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨by simp, by simp, ?_, by simp, by simp, by simp, by simp, ?_, by simp, by simp⟩
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination a * primitiveRoot 3 * Complex.I_sq
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Explicit characterization of the `0`-eigenspace of `conjOrderSixAut`. -/
theorem mem_conjOrderSix_eigenspace_zero_iff (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A ∈ eigenspace conjOrderSixAut 0 ↔
      ∃ a : ℂ, A = Matrix.of ![![0, 0, 0], ![0, a, 0], ![0, 0, -a]] := by
  rw [eigenspace_conjOrderSix_entries (lam := 1)
    (by rw [show ((0 : ZMod 6).val) = 0 by decide, pow_zero])]
  constructor
  · rintro ⟨_, h00, h01, h02, h10, h11, h12, h20, h21, _⟩
    have ha00 : A 0 0 = 0 := (mul_eq_zero.mp
      (show (2 : ℂ) * A 0 0 = 0 by linear_combination -h00)).resolve_left (by norm_num)
    have ha22 : A 2 2 = -A 1 1 := by linear_combination -h11
    have ha12 : A 1 2 = 0 := (mul_eq_zero.mp
      (show (1 + primitiveRoot 3) * A 1 2 = 0 by linear_combination -h12)).resolve_left
        fun h ↦ zeta_ne_neg_one (eq_neg_of_add_eq_zero_right h)
    have ha21 : A 2 1 = 0 := (mul_eq_zero.mp
      (show (1 + primitiveRoot 3 ^ 2) * A 2 1 = 0 by linear_combination -h21)).resolve_left
        fun h ↦ zeta_sq_ne_neg_one (eq_neg_of_add_eq_zero_right h)
    obtain ⟨ha01, ha20⟩ := pair_zero (by simpa using zeta_sq_ne_one.symm) h01 h20
    obtain ⟨ha02, ha10⟩ := pair_zero (by rw [one_pow, zeta_sq_sq]; exact zeta_ne_one.symm) h02 h10
    exact ⟨A 1 1, by ext i j; fin_cases i <;> fin_cases j <;>
      simp [ha00, ha01, ha02, ha10, ha12, ha20, ha21, ha22]⟩
  · rintro ⟨a, rfl⟩; simp

/-- Explicit characterization of the `1`-eigenspace of `conjOrderSixAut`. -/
theorem mem_conjOrderSix_eigenspace_one_iff (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A ∈ eigenspace conjOrderSixAut 1 ↔
      ∃ a b : ℂ, A = Matrix.of ![![0, 0, Complex.I * a], ![-a, 0, 0], ![0, b, 0]] := by
  rw [eigenspace_conjOrderSix_entries (lam := -primitiveRoot 3 ^ 2)
    (by rw [show ((1 : ZMod 6).val) = 1 by decide, xi_pow_one])]
  constructor
  · rintro ⟨htr, h00, h01, h02, _, h11, h12, h20, _, _⟩
    obtain ⟨ha00, ha11, ha22⟩ := diag_zero_of_ne
      (fun h ↦ zeta_sq_ne_neg_one (by linear_combination -h))
      (fun h ↦ zeta_sq_ne_one (by linear_combination -h)) htr h00 h11
    obtain ⟨ha01, ha20⟩ := pair_zero (by rw [neg_sq, zeta_sq_sq]; exact zeta_ne_zeta_sq) h01 h20
    have ha12 : A 1 2 = 0 := (mul_eq_zero.mp
      (show (primitiveRoot 3 ^ 2 - primitiveRoot 3) * A 1 2 = 0 by
        linear_combination h12)).resolve_left (sub_ne_zero.mpr zeta_ne_zeta_sq.symm)
    have ha02 : A 0 2 = Complex.I * (-A 1 0) := sub_eq_zero.mp ((mul_eq_zero.mp
      (show primitiveRoot 3 ^ 2 * (A 0 2 - Complex.I * (-A 1 0)) = 0 by
        linear_combination h02)).resolve_left (pow_ne_zero 2 zeta_ne_zero))
    exact ⟨-A 1 0, A 2 1, by ext i j; fin_cases i <;> fin_cases j <;>
      simp [ha00, ha01, ha02, ha11, ha12, ha20, ha22]⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨by simp, by simp, by simp, ?_, ?_, by simp, by simp, by simp, by simp, by simp⟩
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -a * primitiveRoot 3 ^ 2 * Complex.I_sq

/-- Explicit characterization of the `2`-eigenspace of `conjOrderSixAut`. -/
theorem mem_conjOrderSix_eigenspace_two_iff (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A ∈ eigenspace conjOrderSixAut 2 ↔
      ∃ a : ℂ, A = Matrix.of ![![0, a, 0], ![0, 0, 0], ![-Complex.I * a, 0, 0]] := by
  rw [eigenspace_conjOrderSix_entries (lam := primitiveRoot 3)
    (by rw [show ((2 : ZMod 6).val) = 2 by decide]; exact primitiveRootSix_sq)]
  constructor
  · rintro ⟨htr, h00, h01, h02, h10, h11, h12, _, h21, _⟩
    obtain ⟨ha00, ha11, ha22⟩ := diag_zero_of_ne zeta_ne_one zeta_ne_neg_one htr h00 h11
    obtain ⟨ha02, ha10⟩ := pair_zero (by rw [zeta_sq_sq]; exact zeta_ne_zeta_sq.symm) h02 h10
    have ha12 : A 1 2 = 0 := (mul_eq_zero.mp
      (show (2 * primitiveRoot 3) * A 1 2 = 0 by linear_combination -h12)).resolve_left
        (mul_ne_zero (by norm_num) zeta_ne_zero)
    have ha21 : A 2 1 = 0 := (mul_eq_zero.mp
      (show (primitiveRoot 3 + primitiveRoot 3 ^ 2) * A 2 1 = 0 by
        linear_combination -h21)).resolve_left
        fun h ↦ zeta_ne_neg_zeta_sq (eq_neg_of_add_eq_zero_left h)
    have ha20 : A 2 0 = -Complex.I * A 0 1 := sub_eq_zero.mp ((mul_eq_zero.mp
      (show primitiveRoot 3 * (A 2 0 - (-Complex.I * A 0 1)) = 0 by
        linear_combination -Complex.I * h01 + A 2 0 * primitiveRoot 3 * Complex.I_sq)).resolve_left
        zeta_ne_zero)
    exact ⟨A 0 1, by ext i j; fin_cases i <;> fin_cases j <;>
      simp [ha00, ha02, ha10, ha11, ha12, ha20, ha21, ha22]⟩
  · rintro ⟨a, rfl⟩
    refine ⟨by simp, by simp, ?_, by simp, by simp, by simp, by simp, ?_, by simp, by simp⟩
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -a * primitiveRoot 3 * Complex.I_sq
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Explicit characterization of the `3`-eigenspace of `conjOrderSixAut`. -/
theorem mem_conjOrderSix_eigenspace_three_iff (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A ∈ eigenspace conjOrderSixAut 3 ↔
      ∃ a : ℂ, A = Matrix.of ![![-2 * a, 0, 0], ![0, a, 0], ![0, 0, a]] := by
  rw [eigenspace_conjOrderSix_entries (lam := -1)
    (by rw [show ((3 : ZMod 6).val) = 3 by decide]; exact primitiveRootSix_cube)]
  constructor
  · rintro ⟨htr, _, h01, h02, h10, h11, h12, h20, h21, _⟩
    have ha22 : A 2 2 = A 1 1 := by linear_combination -h11
    have ha00 : A 0 0 = -2 * A 1 1 := by linear_combination htr - ha22
    have ha12 : A 1 2 = 0 := (mul_eq_zero.mp
      (show (primitiveRoot 3 - 1) * A 1 2 = 0 by linear_combination -h12)).resolve_left
        (sub_ne_zero.mpr zeta_ne_one)
    have ha21 : A 2 1 = 0 := (mul_eq_zero.mp
      (show (primitiveRoot 3 ^ 2 - 1) * A 2 1 = 0 by linear_combination -h21)).resolve_left
        (sub_ne_zero.mpr zeta_sq_ne_one)
    obtain ⟨ha01, ha20⟩ := pair_zero (by simpa using zeta_sq_ne_one.symm) h01 h20
    obtain ⟨ha02, ha10⟩ := pair_zero (by rw [neg_sq, one_pow, zeta_sq_sq]; exact zeta_ne_one.symm)
      h02 h10
    exact ⟨A 1 1, by ext i j; fin_cases i <;> fin_cases j <;>
      simp [ha00, ha01, ha02, ha10, ha12, ha20, ha21, ha22]⟩
  · rintro ⟨a, rfl⟩
    refine ⟨by simp; ring, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp⟩

/-- Explicit characterization of the `4`-eigenspace of `conjOrderSixAut`. -/
theorem mem_conjOrderSix_eigenspace_four_iff (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A ∈ eigenspace conjOrderSixAut 4 ↔
      ∃ a : ℂ, A = Matrix.of ![![0, 0, a], ![-Complex.I * a, 0, 0], ![0, 0, 0]] := by
  rw [eigenspace_conjOrderSix_entries (lam := primitiveRoot 3 ^ 2)
    (by rw [show ((4 : ZMod 6).val) = 4 by decide, xi_pow_four])]
  constructor
  · rintro ⟨htr, h00, h01, _, h10, h11, h12, h20, h21, _⟩
    obtain ⟨ha00, ha11, ha22⟩ := diag_zero_of_ne zeta_sq_ne_one zeta_sq_ne_neg_one htr h00 h11
    obtain ⟨ha01, ha20⟩ := pair_zero (by rw [zeta_sq_sq]; exact zeta_ne_zeta_sq) h01 h20
    have ha12 : A 1 2 = 0 := (mul_eq_zero.mp
      (show (primitiveRoot 3 ^ 2 + primitiveRoot 3) * A 1 2 = 0 by
        linear_combination -h12)).resolve_left
        fun h ↦ zeta_ne_neg_zeta_sq (eq_neg_of_add_eq_zero_right h)
    have ha21 : A 2 1 = 0 := (mul_eq_zero.mp
      (show (2 * primitiveRoot 3 ^ 2) * A 2 1 = 0 by linear_combination -h21)).resolve_left
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 zeta_ne_zero))
    have ha10 : A 1 0 = -Complex.I * A 0 2 := sub_eq_zero.mp ((mul_eq_zero.mp
      (show primitiveRoot 3 ^ 2 * (A 1 0 - (-Complex.I * A 0 2)) = 0 by
        linear_combination -h10)).resolve_left (pow_ne_zero 2 zeta_ne_zero))
    exact ⟨A 0 2, by ext i j; fin_cases i <;> fin_cases j <;>
      simp [ha00, ha01, ha10, ha11, ha12, ha20, ha21, ha22]⟩
  · rintro ⟨a, rfl⟩
    refine ⟨by simp, by simp, by simp, ?_, ?_, by simp, by simp, by simp, by simp, by simp⟩
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -a * primitiveRoot 3 ^ 2 * Complex.I_sq
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-! ### Upper-triangular positive Borel subgroup of `SL(3, ℂ)` -/

/-- The Borel subgroup of upper-triangular matrices in `SL(3, ℂ)` with positive real diagonal
entries. -/
def upperPosBorel : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℂ) where
  carrier := {g | (∀ i j : Fin 3, j < i → (g : Matrix (Fin 3) (Fin 3) ℂ) i j = 0) ∧
    (∀ i : Fin 3, ((g : Matrix (Fin 3) (Fin 3) ℂ) i i).im = 0 ∧
      0 < ((g : Matrix (Fin 3) (Fin 3) ℂ) i i).re)}
  one_mem' := ⟨fun _ _ h ↦ by simp [ne_of_gt h], fun _ ↦ by simp⟩
  mul_mem' := by
    rintro a b ⟨haU, haD⟩ ⟨hbU, hbD⟩
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> simp [haU, hbU]
    · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i
      · exact ⟨by simp [hbU 1 0 (by decide), hbU 2 0 (by decide), (haD 0).1, (hbD 0).1],
          by simpa [hbU 1 0 (by decide), hbU 2 0 (by decide), (haD 0).1, (hbD 0).1] using
            mul_pos (haD 0).2 (hbD 0).2⟩
      · exact ⟨by simp [haU 1 0 (by decide), hbU 2 1 (by decide), (haD 1).1, (hbD 1).1],
          by simpa [haU 1 0 (by decide), hbU 2 1 (by decide), (haD 1).1, (hbD 1).1] using
            mul_pos (haD 1).2 (hbD 1).2⟩
      · exact ⟨by simp [haU 2 0 (by decide), haU 2 1 (by decide), (haD 2).1, (hbD 2).1],
          by simpa [haU 2 0 (by decide), haU 2 1 (by decide), (haD 2).1, (hbD 2).1] using
            mul_pos (haD 2).2 (hbD 2).2⟩
  inv_mem' := by
    rintro a ⟨haU, haD⟩
    let B : Matrix (Fin 3) (Fin 3) ℂ :=
      ((a⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)
    have hmul : (a : Matrix (Fin 3) (Fin 3) ℂ) * B = 1 := by
      dsimp only [B]
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hne : ∀ i : Fin 3, (a : Matrix (Fin 3) (Fin 3) ℂ) i i ≠ 0 := fun i h ↦
      ne_of_gt (haD i).2 (by simp [h])
    have hb20 : B 2 0 = 0 := (mul_eq_zero.mp (by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, haU 2 0 (by decide), haU 2 1 (by decide)] using
        congrFun (congrFun hmul 2) 0)).resolve_left (hne 2)
    have hb21 : B 2 1 = 0 := (mul_eq_zero.mp (by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, haU 2 0 (by decide), haU 2 1 (by decide)] using
        congrFun (congrFun hmul 2) 1)).resolve_left (hne 2)
    have hb10 : B 1 0 = 0 := (mul_eq_zero.mp (by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, haU 1 0 (by decide), hb20] using
        congrFun (congrFun hmul 1) 0)).resolve_left (hne 1)
    have hdiag : ∀ i : Fin 3, B i i = ((a : Matrix (Fin 3) (Fin 3) ℂ) i i)⁻¹ := fun i ↦ by
      fin_cases i
      · exact eq_inv_of_mul_eq_one_right (by
          simpa [Matrix.mul_apply, Fin.sum_univ_three, hb10, hb20] using
            congrFun (congrFun hmul 0) 0)
      · exact eq_inv_of_mul_eq_one_right (by
          simpa [Matrix.mul_apply, Fin.sum_univ_three, haU 1 0 (by decide), hb21] using
            congrFun (congrFun hmul 1) 1)
      · exact eq_inv_of_mul_eq_one_right (by
          simpa [Matrix.mul_apply, Fin.sum_univ_three, haU 2 0 (by decide), haU 2 1 (by decide)]
            using congrFun (congrFun hmul 2) 2)
    refine ⟨fun i j hij ↦ by
      change B i j = 0
      fin_cases i <;> fin_cases j <;> simp [hb10, hb20, hb21] at hij ⊢, fun i ↦ ?_⟩
    change (B i i).im = 0 ∧ 0 < (B i i).re; rw [hdiag i]
    have hreal : (a : Matrix (Fin 3) (Fin 3) ℂ) i i =
        (((a : Matrix (Fin 3) (Fin 3) ℂ) i i).re : ℂ) := by apply Complex.ext <;> simp [(haD i).1]
    rw [hreal, ← Complex.ofReal_inv]; exact ⟨Complex.ofReal_im _, inv_pos.mpr (haD i).2⟩

/-- Membership characterization of `upperPosBorel`. -/
@[simp]
theorem mem_upperPosBorel_iff (g : Matrix.SpecialLinearGroup (Fin 3) ℂ) :
    g ∈ upperPosBorel ↔
      (∀ i j : Fin 3, j < i → (g : Matrix (Fin 3) (Fin 3) ℂ) i j = 0) ∧
      (∀ i : Fin 3, ((g : Matrix (Fin 3) (Fin 3) ℂ) i i).im = 0 ∧
        0 < ((g : Matrix (Fin 3) (Fin 3) ℂ) i i).re) := by
  rfl

/-- The standard order-six outer automorphism preserves `upperPosBorel`. -/
theorem orderSixAut_maps_upperPosBorel {g : Matrix.SpecialLinearGroup (Fin 3) ℂ}
    (hg : g ∈ upperPosBorel) :
    orderSixAut.groupAut g ∈ upperPosBorel := by
  have hginv : g⁻¹ ∈ upperPosBorel := upperPosBorel.inv_mem hg
  rw [mem_upperPosBorel_iff] at hginv ⊢
  rcases hginv with ⟨hU, hD⟩
  let B : Matrix (Fin 3) (Fin 3) ℂ :=
    ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)
  have h10 : B 1 0 = 0 := hU 1 0 (by decide)
  have h20 : B 2 0 = 0 := hU 2 0 (by decide)
  have h21 : B 2 1 = 0 := hU 2 1 (by decide)
  let M : Matrix (Fin 3) (Fin 3) ℂ := orderSixMat * Bᵀ * orderSixMat
  have hM : (orderSixAut.groupAut g : Matrix (Fin 3) (Fin 3) ℂ) = M := by
    rw [orderSixAut_groupAut_coe, orderSixMat_inv]
  rw [hM]
  have hdiag : M 0 0 = B 2 2 ∧ M 1 1 = B 1 1 ∧ M 2 2 = B 0 0 := by
    simp only [M, orderSixMat_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, by ring, ?_⟩
    · calc _ = primitiveRoot 3 ^ 3 * B 2 2 := by ring
        _ = B 2 2 := by rw [zeta_cube, one_mul]
    · calc _ = primitiveRoot 3 ^ 3 * B 0 0 := by ring
        _ = B 0 0 := by rw [zeta_cube, one_mul]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      simp only [M, orderSixMat_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, h10, h20, h21] <;> ring
  · fin_cases i
    · change (M 0 0).im = 0 ∧ 0 < (M 0 0).re; rw [hdiag.1]; exact hD 2
    · change (M 1 1).im = 0 ∧ 0 < (M 1 1).re; rw [hdiag.2.1]; exact hD 1
    · change (M 2 2).im = 0 ∧ 0 < (M 2 2).re; rw [hdiag.2.2]; exact hD 0

/-- The intersection `SU(3) ∩ upperPosBorel` is trivial. -/
theorem eq_one_of_mem_su3_of_mem_upperPosBorel {g : Matrix.SpecialLinearGroup (Fin 3) ℂ}
    (hU : (g : Matrix (Fin 3) (Fin 3) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hB : g ∈ upperPosBorel) :
    g = 1 := by
  rw [mem_upperPosBorel_iff] at hB; rcases hB with ⟨hTri, hDiag⟩
  let G : Matrix (Fin 3) (Fin 3) ℂ := g
  have h10 : G 1 0 = 0 := hTri 1 0 (by decide)
  have h20 : G 2 0 = 0 := hTri 2 0 (by decide)
  have h21 : G 2 1 = 0 := hTri 2 1 (by decide)
  have hstar : Gᴴ * G = 1 := by
    simpa [G, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup hU)
  have hreal_sq : ∀ z : ℂ, z.im = 0 → 0 < z.re → starRingEnd ℂ z * z = 1 → z = 1 :=
    fun z hi hr hs ↦ by
      have hre_sq : z.re * z.re = 1 := by simpa [hi] using congrArg Complex.re hs
      apply Complex.ext <;> simp [hi]; nlinarith
  have g00 : G 0 0 = 1 := hreal_sq _ (hDiag 0).1 (hDiag 0).2 (by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, h10, h20,
      RCLike.star_def] using congrFun (congrFun hstar 0) 0)
  have g01 : G 0 1 = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, h10, h20, g00,
      RCLike.star_def] using congrFun (congrFun hstar 0) 1
  have g02 : G 0 2 = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, h10, h20, g00,
      RCLike.star_def] using congrFun (congrFun hstar 0) 2
  have g11 : G 1 1 = 1 := hreal_sq _ (hDiag 1).1 (hDiag 1).2 (by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, g01, h21,
      RCLike.star_def] using congrFun (congrFun hstar 1) 1)
  have g12 : G 1 2 = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, g01, g02, g11, h21,
      RCLike.star_def] using congrFun (congrFun hstar 1) 2
  have g22 : G 2 2 = 1 := hreal_sq _ (hDiag 2).1 (hDiag 2).2 (by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, g02, g12,
      RCLike.star_def] using congrFun (congrFun hstar 2) 2)
  ext i j; change G i j = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
  fin_cases i <;> fin_cases j <;> simp [g00, g11, g22, h10, h20, h21, g01, g02, g12]

end TwistedLoop
