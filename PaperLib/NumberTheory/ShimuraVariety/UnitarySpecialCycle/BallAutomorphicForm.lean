/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitaryBallPolydisc
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BergmanReproducingKernel
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SpecialDivisorGreen
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Holomorphic Automorphic Forms on the Complex Unit Ball and Bergman-Space Embeddings

Develops concrete holomorphic automorphic forms of weight `k` on the positive-dimensional complex
unit ball `B_d = {z ∈ ℂ^d : ‖z‖^2 < 1}` under unitary fractional-linear automorphisms of `U(d, 1)`,
connecting directly to `UnitaryPEL.Uniformisation.BallModel`, `UnitaryBallPolydisc`,
`BergmanReproducingKernel`, and `SpecialDivisorGreen`, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`U(d, 1)` Group Inverses, Holomorphicity, Exact Complex/Real Jacobian, and PEL Ball Model**:
   defines `unitaryBall d`, the algebraic inverse `unitarySigInv d g = J gᴴ J`, and the canonical
   chart equivalence `unitaryBallChartEquiv d` identifying `unitaryBall d` with `positiveBall`
   from `UnitaryPEL.Uniformisation.BallModel` together with exact `U(d, 1)`-equivariance of
   `formReflection`; proves `‖det g‖ = 1`, bijectivity and complex differentiability of
   `unitaryAutomorphyFactor g` and `unitaryBallAct g`, computes the exact complex and real Jacobian
   determinants, and proves exact `U(d, 1)`-invariance of `bergmanInvariantWeight d z`.
2. **Weight-`k` Slash Operator, Holomorphic Automorphic Forms, and PEL Family Pullback**:
   defines `ballSlash k g f`, proves the exact right cocycle law `ballSlash_mul`, holomorphicity
   preservation, pointwise Petersson density transport, `ballAutomorphicSpace d k Γ`, graded
   multiplication, conjugation, scalar-center vanishing, finite-subgroup Poincaré averaging, and
   pullback onto `UnitaryPEL` `AnalyticFamily` domains.
3. **Concrete Bergman-Space Embeddings**:
   proves weighted Petersson `L^2` integrability and explicit integral bounds for bounded-Petersson
   forms, bounded holomorphic functions, truncated Taylor jets `weightedJetEval d K c` (`1 ≤ k`,
   arbitrary `ν : ℕ`), and Bergman kernel sections `ballBergmanKernel k · w` (`w ∈ B_d`,
   arbitrary `k, ν : ℕ`).

## References

* W. Rudin, *Function Theory in the Unit Ball of $\mathbb{C}^n$*, Grundlehren Math. Wiss. **241**,
  Springer, 1980, Ch. 2.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, GSM **34**, AMS, 2001.
* S. S. Kudla and J. J. Millson, *Intersection numbers of cycles on locally symmetric spaces and
  Fourier coefficients of holomorphic modular forms in several complex variables*, Publ. Math.
  IHÉS **71** (1990), 121–172.
* K. Zhu, *Operator Theory in Function Spaces*, AMS, 2007.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421**, SMF, 2020.
-/

public noncomputable section

open Finset MeasureTheory Matrix
open PaperLib.SpecialDivisorGreen PaperLib.UnitaryBallPolydisc PaperLib.BergmanReproducingKernel
open scoped BigOperators Matrix Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BallAutomorphicForm

/-! ### Section 1: `U(d, 1)` Group Inverses, Holomorphicity, and Exact Complex/Real Jacobian -/

section UnitaryGroupAndJacobian

/-- Open complex unit ball `B_d = {z : Fin d → ℂ | ∑ i, ‖z i‖^2 < 1}` as a subset of `ℂ^d`. -/
@[expose] def unitaryBall (d : ℕ) : Set (Fin d → ℂ) :=
  {z | InUnitBall z}

/-- Membership characterization of `unitaryBall d`. -/
theorem mem_unitaryBall_iff {d : ℕ} {z : Fin d → ℂ} :
    z ∈ unitaryBall d ↔ InUnitBall z :=
  Iff.rfl

/-- The origin belongs to `unitaryBall d`. -/
theorem zero_mem_unitaryBall (d : ℕ) : (0 : Fin d → ℂ) ∈ unitaryBall d :=
  inUnitBall_zero d

/-- Continuity of `ballNormSq` on `Fin d → ℂ`. -/
theorem continuous_ballNormSq (d : ℕ) : Continuous (ballNormSq (d := d)) := by
  have hfun : (ballNormSq (d := d)) = fun z ↦ ∑ i : Fin d, ‖z i‖ ^ 2 := funext fun z ↦
    ballNormSq_def z
  rw [hfun]
  have hsum : ∀ s : Finset (Fin d), Continuous (fun z : Fin d → ℂ ↦ ∑ i ∈ s, ‖z i‖ ^ 2) := by
    intro s
    classical
    refine Finset.induction_on s (by simpa using continuous_const) fun a t hat ih ↦ ?_
    have h1 : Continuous (fun z : Fin d → ℂ ↦ ‖z a‖ ^ 2) := (continuous_apply a).norm.pow 2
    have heq : (fun z : Fin d → ℂ ↦ ∑ i ∈ insert a t, ‖z i‖ ^ 2) =
        (fun z ↦ ‖z a‖ ^ 2) + (fun z ↦ ∑ i ∈ t, ‖z i‖ ^ 2) := by
      ext z; exact Finset.sum_insert hat
    rw [heq]
    exact h1.add ih
  exact hsum Finset.univ

/-- Openness of the complex unit ball `unitaryBall d` in `Fin d → ℂ`. -/
theorem isOpen_unitaryBall (d : ℕ) : IsOpen (unitaryBall d) := by
  have heq : unitaryBall d = (ballNormSq (d := d)) ⁻¹' Set.Iio (1 : ℝ) := rfl
  rw [heq]
  exact isOpen_Iio.preimage (continuous_ballNormSq d)

/-- Measurability of `unitaryBall d`. -/
theorem measurableSet_unitaryBall (d : ℕ) : MeasurableSet (unitaryBall d) :=
  (isOpen_unitaryBall d).measurableSet

/-- Inclusion `unitaryBall d ⊆ Metric.closedBall 0 1` in the `sup` norm on `Fin d → ℂ`, whence
`volume (unitaryBall d) < ⊤`. -/
theorem unitaryBall_subset_closedBall_and_measure_lt_top (d : ℕ) :
    unitaryBall d ⊆ Metric.closedBall (0 : Fin d → ℂ) 1 ∧
      volume (unitaryBall d) < ⊤ := by
  have hsub : unitaryBall d ⊆ Metric.closedBall (0 : Fin d → ℂ) 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hsq : ‖z i‖ ^ 2 ≤ 1 := (norm_sq_le_ballNormSq z i).trans (le_of_lt hz)
    nlinarith [norm_nonneg (z i)]
  refine ⟨hsub, lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top⟩

/-- Explicit algebraic inverse `sigMatrix d * gᴴ * sigMatrix d` of a matrix `g ∈ U(d, 1)`. -/
@[expose] def unitarySigInv (d : ℕ) (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  sigMatrix d * gᴴ * sigMatrix d

private lemma sigMatrix_eq_diag (d : ℕ) :
    sigMatrix d =
      Matrix.diagonal (fun i : Fin (d + 1) ↦ if i = Fin.last d then (-1 : ℂ) else 1) :=
  rfl

private lemma ballLift_castSucc {d : ℕ} (z : Fin d → ℂ) (i : Fin d) :
    ballLift z i.castSucc = z i :=
  Fin.snoc_castSucc (α := fun _ ↦ ℂ) (1 : ℂ) z i

private lemma ballLift_last {d : ℕ} (z : Fin d → ℂ) :
    ballLift z (Fin.last d) = 1 :=
  Fin.snoc_last (α := fun _ ↦ ℂ) (1 : ℂ) z

private lemma ballProj_apply {d : ℕ} (v : Fin (d + 1) → ℂ) (i : Fin d) :
    ballProj v i = v i.castSucc / v (Fin.last d) :=
  rfl

private lemma sigMatrix_mul_self (d : ℕ) : sigMatrix d * sigMatrix d = 1 := by
  ext i j
  rw [sigMatrix_eq_diag, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    split_ifs <;> norm_num
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private lemma sigMatrix_conjTranspose (d : ℕ) : (sigMatrix d)ᴴ = sigMatrix d := by
  ext i j
  rw [Matrix.conjTranspose_apply, sigMatrix_eq_diag]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [Matrix.diagonal_apply_ne _ (Ne.symm hij), Matrix.diagonal_apply_ne _ hij]

/-- Basic algebraic identities of `unitarySigInv`: identity, involution, and anti-multiplicativity.
-/
theorem unitarySigInv_basic (d : ℕ) (g₁ g₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    unitarySigInv d 1 = 1 ∧
      unitarySigInv d (unitarySigInv d g₁) = g₁ ∧
      unitarySigInv d (g₁ * g₂) = unitarySigInv d g₂ * unitarySigInv d g₁ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [unitarySigInv, Matrix.conjTranspose_one, Matrix.mul_one, sigMatrix_mul_self]
  · rw [unitarySigInv, unitarySigInv, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, sigMatrix_conjTranspose]
    calc sigMatrix d * (sigMatrix d * (g₁ * sigMatrix d)) * sigMatrix d
        = (sigMatrix d * sigMatrix d) * g₁ * (sigMatrix d * sigMatrix d) := by
            simp only [Matrix.mul_assoc]
      _ = g₁ := by rw [sigMatrix_mul_self, Matrix.one_mul, Matrix.mul_one]
  · rw [unitarySigInv, unitarySigInv, unitarySigInv, Matrix.conjTranspose_mul]
    calc sigMatrix d * (g₂ᴴ * g₁ᴴ) * sigMatrix d
        = sigMatrix d * g₂ᴴ * (sigMatrix d * sigMatrix d) * g₁ᴴ * sigMatrix d := by
            rw [sigMatrix_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (sigMatrix d * g₂ᴴ * sigMatrix d) * (sigMatrix d * g₁ᴴ * sigMatrix d) := by
            simp only [Matrix.mul_assoc]

/-- `unitarySigInv` fixes the identity matrix. -/
@[simp] theorem unitarySigInv_one (d : ℕ) : unitarySigInv d 1 = 1 :=
  (unitarySigInv_basic d 1 1).1

/-- `unitarySigInv` is an involution on `(d + 1) × (d + 1)` complex matrices. -/
@[simp] theorem unitarySigInv_inv (d : ℕ) (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    unitarySigInv d (unitarySigInv d g) = g :=
  (unitarySigInv_basic d g g).2.1

/-- Left and right inverse laws and group closure for `g ∈ U(d, 1)`:
`unitarySigInv d g * g = 1`, `g * unitarySigInv d g = 1`, and `IsUnitarySig d (unitarySigInv d g)`.
-/
theorem unitarySigInv_mul_and_isUnitarySig {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) :
    unitarySigInv d g * g = 1 ∧
      g * unitarySigInv d g = 1 ∧
      IsUnitarySig d (unitarySigInv d g) := by
  have hl : unitarySigInv d g * g = 1 := by
    rw [unitarySigInv]
    calc sigMatrix d * gᴴ * sigMatrix d * g
        = sigMatrix d * (gᴴ * sigMatrix d * g) := by simp only [Matrix.mul_assoc]
      _ = sigMatrix d * sigMatrix d := by rw [hg]
      _ = 1 := sigMatrix_mul_self d
  have hr : g * unitarySigInv d g = 1 := mul_eq_one_comm.mp hl
  have hinv : IsUnitarySig d (unitarySigInv d g) := by
    change (unitarySigInv d g)ᴴ * sigMatrix d * unitarySigInv d g = sigMatrix d
    have hconj : (unitarySigInv d g)ᴴ = sigMatrix d * g * sigMatrix d := by
      rw [unitarySigInv, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, sigMatrix_conjTranspose, Matrix.mul_assoc]
    rw [hconj]
    calc (sigMatrix d * g * sigMatrix d) * sigMatrix d * unitarySigInv d g
        = sigMatrix d * g * (sigMatrix d * sigMatrix d) * unitarySigInv d g := by
            simp only [Matrix.mul_assoc]
      _ = sigMatrix d * (g * unitarySigInv d g) := by
            rw [sigMatrix_mul_self, Matrix.mul_one, Matrix.mul_assoc]
      _ = sigMatrix d := by rw [hr, Matrix.mul_one]
  exact ⟨hl, hr, hinv⟩

/-- Every matrix `g ∈ U(d, 1)` has unit-modulus determinant `‖g.det‖ = 1` (and `g.det ≠ 0`). -/
theorem norm_det_of_isUnitarySig {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) :
    ‖g.det‖ = 1 ∧ g.det ≠ 0 := by
  have hdet_J : (sigMatrix d).det = -1 := by
    rw [sigMatrix_eq_diag, Matrix.det_diagonal, Fin.prod_univ_castSucc]
    simp
  have hmul : (gᴴ * sigMatrix d * g).det = (sigMatrix d).det := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hdet_J] at hmul
  have hsq : ‖g.det‖ ^ 2 = 1 := by
    have h1 : (starRingEnd ℂ g.det * g.det : ℂ) = 1 := by
      have h2 : starRingEnd ℂ g.det * -1 * g.det = -1 := hmul
      linear_combination -h2
    have h2 : (Complex.normSq g.det : ℂ) = 1 := by
      rwa [mul_comm, Complex.mul_conj] at h1
    have h3 : Complex.normSq g.det = 1 := Complex.ofReal_injective h2
    rwa [Complex.normSq_eq_norm_sq] at h3
  have hnorm : ‖g.det‖ = 1 := by nlinarith [norm_nonneg g.det]
  exact ⟨hnorm, norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)⟩

/-- Bijectivity of `unitaryBallAct g` on `B_d` and inverse cocycle identity for `g ∈ U(d, 1)`. -/
theorem unitaryBallAct_and_automorphyFactor_inv {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    {z : Fin d → ℂ} (hz : InUnitBall z) :
    unitaryBallAct (unitarySigInv d g) (unitaryBallAct g z) = z ∧
      unitaryBallAct g (unitaryBallAct (unitarySigInv d g) z) = z ∧
      unitaryAutomorphyFactor (unitarySigInv d g) (unitaryBallAct g z) =
        (unitaryAutomorphyFactor g z)⁻¹ := by
  obtain ⟨hl, hr, hinv⟩ := unitarySigInv_mul_and_isUnitarySig hg
  have h1 : unitaryBallAct (unitarySigInv d g) (unitaryBallAct g z) = z := by
    rw [← unitaryBallAct_mul hg hz, hl, unitaryBallAct_one]
  have h2 : unitaryBallAct g (unitaryBallAct (unitarySigInv d g) z) = z := by
    rw [← unitaryBallAct_mul hinv hz, hr, unitaryBallAct_one]
  have hcoc : unitaryAutomorphyFactor (unitarySigInv d g * g) z =
      unitaryAutomorphyFactor (unitarySigInv d g) (unitaryBallAct g z) *
        unitaryAutomorphyFactor g z :=
    unitaryAutomorphyFactor_cocycle hg hz
  rw [hl, unitaryAutomorphyFactor_one] at hcoc
  have h3 : unitaryAutomorphyFactor (unitarySigInv d g) (unitaryBallAct g z) =
      (unitaryAutomorphyFactor g z)⁻¹ :=
    eq_inv_of_mul_eq_one_left hcoc.symm
  exact ⟨h1, h2, h3⟩

/-- Injectivity of `unitaryBallAct g` on `unitaryBall d`, and image identity
`unitaryBallAct g '' unitaryBall d = unitaryBall d` for every `g ∈ U(d, 1)`. -/
theorem injOn_and_image_unitaryBallAct {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g) :
    Set.InjOn (unitaryBallAct g) (unitaryBall d) ∧
      unitaryBallAct g '' unitaryBall d = unitaryBall d := by
  have hinj : Set.InjOn (unitaryBallAct g) (unitaryBall d) := fun z₁ hz₁ z₂ hz₂ hEq ↦ by
    have h1 := (unitaryBallAct_and_automorphyFactor_inv hg hz₁).1
    have h2 := (unitaryBallAct_and_automorphyFactor_inv hg hz₂).1
    rw [← h1, hEq, h2]
  have himg : unitaryBallAct g '' unitaryBall d = unitaryBall d := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact unitaryBallAct_mem_unitBall hg hz
    · intro hw
      have hinv := (unitarySigInv_mul_and_isUnitarySig hg).2.2
      exact ⟨unitaryBallAct (unitarySigInv d g) w, unitaryBallAct_mem_unitBall hinv hw,
        (unitaryBallAct_and_automorphyFactor_inv hg hw).2.1⟩
  exact ⟨hinj, himg⟩

/-- Explicit complex Jacobian matrix `D_ℂ(g · z) ∈ M_{d × d}(ℂ)` of the fractional-linear
automorphism `unitaryBallAct g` at `z`:
`J_{ij}(g, z) = j(g, z)⁻¹ * (g_{i, j} - (g · z)_i * g_{d, j})`. -/
@[expose] def ballActJacobianMatrix {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (z : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j ↦ (unitaryAutomorphyFactor g z)⁻¹ *
    (g i.castSucc j.castSucc - unitaryBallAct g z i * g (Fin.last d) j.castSucc)

/-- Complex Fréchet derivative `ballActFDeriv g z : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)` of
`unitaryBallAct g` at `z`. -/
@[expose] def ballActFDeriv {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (z : Fin d → ℂ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  (Matrix.toLin' (ballActJacobianMatrix g z)).toContinuousLinearMap

private lemma mulVec_ballLift_apply {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (r : Fin (d + 1)) (z : Fin d → ℂ) :
    (g *ᵥ ballLift z) r = (∑ j : Fin d, g r j.castSucc * z j) + g r (Fin.last d) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp [ballLift_castSucc, ballLift_last]

private lemma hasFDerivAt_mulVec_ballLift_coord {d : ℕ}
    (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (r : Fin (d + 1)) (z : Fin d → ℂ) :
    HasFDerivAt (fun w : Fin d → ℂ ↦ (g *ᵥ ballLift w) r)
      (∑ j : Fin d, g r j.castSucc •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j) z := by
  have hfun : (fun w : Fin d → ℂ ↦ (g *ᵥ ballLift w) r) =
      fun w ↦ (∑ j : Fin d, g r j.castSucc * w j) + g r (Fin.last d) :=
    funext fun w ↦ mulVec_ballLift_apply g r w
  rw [hfun]
  have hsum : HasFDerivAt (fun w : Fin d → ℂ ↦ ∑ j : Fin d, g r j.castSucc * w j)
      (∑ j : Fin d, g r j.castSucc •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j) z := by
    simpa [Finset.sum_apply] using
      (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d)))
        (A := fun j w ↦ g r j.castSucc * w j)
        (A' := fun j ↦ g r j.castSucc •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j)
        fun j _ ↦
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j).hasFDerivAt.const_mul
            (g r j.castSucc)))
  simpa using hsum.add_const (g r (Fin.last d))

/-- **Exact Complex Fréchet Derivative and Holomorphicity** of `unitaryAutomorphyFactor g` and
`unitaryBallAct g` on `B_d`: for every `g ∈ U(d, 1)` and `z ∈ B_d`,
`HasFDerivAt (unitaryBallAct g) (ballActFDeriv g z) z`, and both `unitaryAutomorphyFactor g`
and `unitaryBallAct g` are `DifferentiableOn ℂ` on `unitaryBall d`. -/
theorem hasFDerivAt_and_differentiableOn_unitaryBallAct {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g) :
    (∀ z ∈ unitaryBall d, HasFDerivAt (unitaryBallAct g) (ballActFDeriv g z) z) ∧
      DifferentiableOn ℂ (unitaryAutomorphyFactor g) (unitaryBall d) ∧
      DifferentiableOn ℂ (unitaryBallAct g) (unitaryBall d) := by
  have hderiv : ∀ z ∈ unitaryBall d, HasFDerivAt (unitaryBallAct g) (ballActFDeriv g z) z := by
    intro z hz
    have hj_ne : unitaryAutomorphyFactor g z ≠ 0 := unitaryAutomorphyFactor_ne_zero hg hz
    have hpi : ballActFDeriv g z = ContinuousLinearMap.pi (fun i ↦
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i).comp
          (ballActFDeriv g z)) := by
      ext v i; rfl
    rw [hpi, hasFDerivAt_pi]
    intro i
    have hcoord : (fun w : Fin d → ℂ ↦ unitaryBallAct g w i) =
        (fun w ↦ (g *ᵥ ballLift w) i.castSucc) * ((fun x : ℂ ↦ x⁻¹) ∘ unitaryAutomorphyFactor g) :=
      funext fun w ↦ div_eq_mul_inv _ _
    rw [hcoord]
    have hnum := hasFDerivAt_mulVec_ballLift_coord g i.castSucc z
    have hden := hasFDerivAt_mulVec_ballLift_coord g (Fin.last d) z
    have hinv_den := (hasFDerivAt_inv hj_ne).comp z hden
    have hdiv := hnum.mul hinv_den
    convert hdiv using 1
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ballActFDeriv, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, ballActJacobianMatrix,
      ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply,
      add_apply, smul_apply, sum_apply, smul_eq_mul]
    have hN : (∑ x : Fin (d + 1), g i.castSucc x * ballLift z x) =
        unitaryBallAct g z i * unitaryAutomorphyFactor g z := by
      change (g *ᵥ ballLift z) i.castSucc =
        ((g *ᵥ ballLift z) i.castSucc / unitaryAutomorphyFactor g z) * unitaryAutomorphyFactor g z
      rw [div_mul_cancel₀ _ hj_ne]
    rw [hN, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hj_ne]
    ring
  have hdiff_j : DifferentiableOn ℂ (unitaryAutomorphyFactor g) (unitaryBall d) :=
    fun z _ ↦ (hasFDerivAt_mulVec_ballLift_coord g (Fin.last d) z).differentiableAt
      |>.differentiableWithinAt
  have hdiff_act : DifferentiableOn ℂ (unitaryBallAct g) (unitaryBall d) :=
    fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt
  exact ⟨hderiv, hdiff_j, hdiff_act⟩

private lemma det_upperShear_last {d : ℕ} (v : Fin d → ℂ) :
    (Matrix.of fun r c : Fin (d + 1) ↦
      if r = c then (1 : ℂ) else if c = Fin.last d then
        if h : r.val < d then v ⟨r.val, h⟩ else 0 else 0).det = 1 := by
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
    Matrix.of fun r c ↦
      if r = c then (1 : ℂ) else if c = Fin.last d then
        if h : r.val < d then v ⟨r.val, h⟩ else 0 else 0
  have htri : M.BlockTriangular id := by
    intro r c hrc
    have hne : r ≠ c := ne_of_gt hrc
    have hcn : c ≠ Fin.last d := fun h ↦ by
      have : c.val < r.val := hrc
      rw [h, Fin.val_last] at this
      omega
    simp [M, hne, hcn]
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : ∀ r : Fin (d + 1), M r r = 1 := fun r ↦ by simp [M]
  simp [hdiag]

/-- **Exact Complex Jacobian Determinant Identity on `B_d`**: for every `g ∈ U(d, 1)` and `z ∈ B_d`,
`det (ballActJacobianMatrix g z) = g.det * (j(g, z) ^ (d + 1))⁻¹`. -/
theorem det_ballActJacobianMatrix {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) {z : Fin d → ℂ} (hz : InUnitBall z) :
    (ballActJacobianMatrix g z).det =
      g.det * (unitaryAutomorphyFactor g z ^ (d + 1))⁻¹ := by
  have hj_ne : unitaryAutomorphyFactor g z ≠ 0 := unitaryAutomorphyFactor_ne_zero hg hz
  let F : Fin d → ℂ := unitaryBallAct g z
  let L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
    Matrix.of fun r c ↦
      if r = c then (1 : ℂ) else if c = Fin.last d then
        if h : r.val < d then -F ⟨r.val, h⟩ else 0 else 0
  let R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
    Matrix.of fun r c ↦
      if r = c then (1 : ℂ) else if c = Fin.last d then
        if h : r.val < d then z ⟨r.val, h⟩ else 0 else 0
  have hdetL : L.det = 1 := det_upperShear_last (-F)
  have hdetR : R.det = 1 := det_upperShear_last z
  let P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := L * g * R
  have hdetP : P.det = g.det := by
    simp [P, Matrix.det_mul, hdetL, hdetR]
  have hL_row_cast : ∀ (i : Fin d) (c : Fin (d + 1)),
      (L * g) i.castSucc c = g i.castSucc c - F i * g (Fin.last d) c := by
    intro i c
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hsum : ∑ k : Fin d, L i.castSucc k.castSucc * g k.castSucc c = g i.castSucc c := by
      rw [Finset.sum_eq_single i]
      · simp [L]
      · intro k _ hki
        have hne : i.castSucc ≠ k.castSucc := fun h ↦ hki (Fin.castSucc_inj.mp h).symm
        simp [L, hne, Fin.castSucc_ne_last]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hlast : L i.castSucc (Fin.last d) = -F i := by
      simp [L, Fin.castSucc_ne_last, i.isLt]
    rw [hsum, hlast]
    ring
  have hL_row_last : ∀ c : Fin (d + 1), (L * g) (Fin.last d) c = g (Fin.last d) c := by
    intro c
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hsum : ∑ k : Fin d, L (Fin.last d) k.castSucc * g k.castSucc c = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [L, (Fin.castSucc_ne_last k).symm, Fin.castSucc_ne_last]
    have hlast : L (Fin.last d) (Fin.last d) = 1 := by simp [L]
    rw [hsum, hlast, zero_add, one_mul]
  have hP_col_cast : ∀ (r : Fin (d + 1)) (j : Fin d), P r j.castSucc = (L * g) r j.castSucc := by
    intro r j
    change ((L * g) * R) r j.castSucc = (L * g) r j.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hsum : ∑ k : Fin d, (L * g) r k.castSucc * R k.castSucc j.castSucc =
        (L * g) r j.castSucc := by
      rw [Finset.sum_eq_single j]
      · simp [R]
      · intro k _ hkj
        have hne : k.castSucc ≠ j.castSucc := fun h ↦ hkj (Fin.castSucc_inj.mp h)
        simp [R, hne, Fin.castSucc_ne_last]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hlast : R (Fin.last d) j.castSucc = 0 := by
      simp [R, (Fin.castSucc_ne_last j).symm, Fin.castSucc_ne_last]
    rw [hsum, hlast, mul_zero, add_zero]
  have hP_col_last : ∀ r : Fin (d + 1), P r (Fin.last d) = ((L * g) *ᵥ ballLift z) r := by
    intro r
    change ((L * g) * R) r (Fin.last d) = ((L * g) *ᵥ ballLift z) r
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hRk : R k.castSucc (Fin.last d) = z k := by
        simp [R, Fin.castSucc_ne_last, k.isLt]
      rw [hRk, ballLift_castSucc]
    · have hRl : R (Fin.last d) (Fin.last d) = 1 := by simp [R]
      rw [hRl, ballLift_last]
  have hP_last_cast : ∀ i : Fin d, P i.castSucc (Fin.last d) = 0 := by
    intro i
    rw [hP_col_last, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp_rw [hL_row_cast]
    have h1 : (∑ k : Fin d, (g i.castSucc k.castSucc - F i * g (Fin.last d) k.castSucc) *
        ballLift z k.castSucc) +
        (g i.castSucc (Fin.last d) - F i * g (Fin.last d) (Fin.last d)) *
          ballLift z (Fin.last d) =
        (g *ᵥ ballLift z) i.castSucc - F i * (g *ᵥ ballLift z) (Fin.last d) := by
      rw [mulVec_ballLift_apply, mulVec_ballLift_apply]
      simp only [ballLift_castSucc, ballLift_last, mul_one, sub_mul,
        Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      ring
    rw [h1]
    have hF : F i = (g *ᵥ ballLift z) i.castSucc / unitaryAutomorphyFactor g z := rfl
    change (g *ᵥ ballLift z) i.castSucc - F i * unitaryAutomorphyFactor g z = 0
    rw [hF, div_mul_cancel₀ _ hj_ne, sub_self]
  have hP_last_last : P (Fin.last d) (Fin.last d) = unitaryAutomorphyFactor g z := by
    rw [hP_col_last, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp_rw [hL_row_last]
    rw [unitaryAutomorphyFactor_def, mulVec_ballLift_apply]
    simp [ballLift_castSucc, ballLift_last]
  have hP_sub : P.submatrix Fin.castSucc Fin.castSucc =
      unitaryAutomorphyFactor g z • ballActJacobianMatrix g z := by
    ext i j
    rw [Matrix.submatrix_apply, hP_col_cast, hL_row_cast, Matrix.smul_apply, smul_eq_mul,
      ballActJacobianMatrix, mul_inv_cancel_left₀ hj_ne]
  have hdet_exp : P.det =
      unitaryAutomorphyFactor g z * (P.submatrix Fin.castSucc Fin.castSucc).det := by
    rw [Matrix.det_succ_column P (Fin.last d), Fin.sum_univ_castSucc]
    have hzero : ∑ i : Fin d, (-1 : ℂ) ^ (i.castSucc.val + (Fin.last d).val) *
        P i.castSucc (Fin.last d) * (P.submatrix i.castSucc.succAbove (Fin.last d).succAbove).det =
        0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hP_last_cast i, mul_zero, zero_mul]
    rw [hzero, zero_add, hP_last_last]
    have hsign : (-1 : ℂ) ^ ((Fin.last d).val + (Fin.last d).val) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hsign, one_mul]
    congr 2
    ext i j
    simp [Fin.succAbove_last]
  rw [hdetP, hP_sub, Matrix.det_smul, Fintype.card_fin] at hdet_exp
  have hpow : g.det =
      unitaryAutomorphyFactor g z ^ (d + 1) * (ballActJacobianMatrix g z).det := by
    rw [pow_succ', mul_assoc]
    exact hdet_exp
  have hpow_ne : unitaryAutomorphyFactor g z ^ (d + 1) ≠ 0 := pow_ne_zero (d + 1) hj_ne
  calc (ballActJacobianMatrix g z).det
      = (unitaryAutomorphyFactor g z ^ (d + 1))⁻¹ *
          (unitaryAutomorphyFactor g z ^ (d + 1) * (ballActJacobianMatrix g z).det) := by
          rw [inv_mul_cancel_left₀ hpow_ne]
    _ = g.det * (unitaryAutomorphyFactor g z ^ (d + 1))⁻¹ := by
          rw [← hpow, mul_comm]


/-- Invariant Bergman volume weight `(1 - ‖z‖^2)^{-(d + 1)}` on `B_d`. -/
@[expose] def bergmanInvariantWeight (d : ℕ) (z : Fin d → ℂ) : ℝ :=
  ((1 - ballNormSq z) ^ (d + 1))⁻¹

/-- Value of the invariant Bergman volume weight at the origin `0 ∈ B_d`. -/
@[simp] theorem bergmanInvariantWeight_zero (d : ℕ) : bergmanInvariantWeight d 0 = 1 := by
  simp [bergmanInvariantWeight, ballNormSq_zero]

/-- Positivity `0 < bergmanInvariantWeight d z` and lower bound `1 ≤ bergmanInvariantWeight d z`
for `z ∈ B_d`. -/
theorem one_le_bergmanInvariantWeight {d : ℕ} {z : Fin d → ℂ} (hz : InUnitBall z) :
    1 ≤ bergmanInvariantWeight d z ∧ 0 < bergmanInvariantWeight d z := by
  have hpos : 0 < 1 - ballNormSq z := one_sub_ballNormSq_pos hz
  have hle1 : 1 - ballNormSq z ≤ 1 := by linarith [ballNormSq_nonneg z]
  have hpow_le : (1 - ballNormSq z) ^ (d + 1) ≤ 1 := pow_le_one₀ hpos.le hle1
  have hpow_pos : 0 < (1 - ballNormSq z) ^ (d + 1) := pow_pos hpos (d + 1)
  rw [bergmanInvariantWeight]
  exact ⟨one_le_inv₀ hpow_pos |>.mpr hpow_le, inv_pos.mpr hpow_pos⟩

/-- Weight cancellation `(1 - ‖z‖^2)^k * w_{Berg, d}(z) = (1 - ‖z‖^2)^(k - (d + 1))` for
`d + 1 ≤ k` and `z ∈ B_d`. -/
theorem one_sub_ballNormSq_pow_mul_bergmanInvariantWeight {d k : ℕ} (hk : d + 1 ≤ k)
    {z : Fin d → ℂ} (hz : InUnitBall z) :
    (1 - ballNormSq z) ^ k * bergmanInvariantWeight d z =
      (1 - ballNormSq z) ^ (k - (d + 1)) := by
  have h1m_pos : 0 < 1 - ballNormSq z := one_sub_ballNormSq_pos hz
  rw [bergmanInvariantWeight]
  conv_lhs => rw [(Nat.sub_add_cancel hk).symm, pow_add]
  rw [mul_assoc, mul_inv_cancel₀ (pow_pos h1m_pos (d + 1)).ne', mul_one]

/-- Monotone upper bound on `bergmanInvariantWeight d z` from a positive lower bound
`δ ≤ 1 - ballNormSq z`. -/
theorem bergmanInvariantWeight_le_of_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {z : Fin d → ℂ} (h : δ ≤ 1 - ballNormSq z) :
    bergmanInvariantWeight d z ≤ (δ ^ (d + 1))⁻¹ := by
  rw [bergmanInvariantWeight]
  exact inv_anti₀ (pow_pos hδ (d + 1)) (pow_le_pow_left₀ hδ.le h (d + 1))


end UnitaryGroupAndJacobian

/-! ### Section 2: Weight-`k` Slash Operator and Holomorphic Automorphic Forms on `B_d` -/

section SlashAndAutomorphicForms

/-- Weight-`k` `U(d, 1)` slash operator on functions `f : (Fin d → ℂ) → ℂ`:
`(f |_k g)(z) = j(g, z)^{-k} * f(g · z)`. -/
@[expose] def ballSlash (k : ℕ) {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (f : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) : ℂ :=
  (unitaryAutomorphyFactor g z ^ k)⁻¹ * f (unitaryBallAct g z)

/-- Identity action `f |_k 1 = f` and algebraic linearity/grading of `ballSlash`. -/
theorem ballSlash_basic (k k₁ k₂ : ℕ) {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (f f₁ f₂ : (Fin d → ℂ) → ℂ) (c : ℂ) (z : Fin d → ℂ) :
    ballSlash k 1 f z = f z ∧
      ballSlash k g 0 z = 0 ∧
      ballSlash k g (f₁ + f₂) z = ballSlash k g f₁ z + ballSlash k g f₂ z ∧
      ballSlash k g (c • f) z = c * ballSlash k g f z ∧
      ballSlash (k₁ + k₂) g (f₁ * f₂) z = ballSlash k₁ g f₁ z * ballSlash k₂ g f₂ z := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [ballSlash]
  · simp [ballSlash]
  · simp only [ballSlash, Pi.add_apply, mul_add]
  · simp only [ballSlash, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [ballSlash, Pi.mul_apply, pow_add, mul_inv]; ring

/-- Identity action `f |_k 1 = f` for the weight-`k` ball slash operator. -/
@[simp] theorem ballSlash_one (k : ℕ) {d : ℕ} (f : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    ballSlash k (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) f z = f z :=
  (ballSlash_basic k 0 0 1 f f f 0 z).1

/-- Zero preservation `0 |_k g = 0` for the weight-`k` ball slash operator. -/
@[simp] theorem ballSlash_zero (k : ℕ) {d : ℕ}
    (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (z : Fin d → ℂ) :
    ballSlash k g 0 z = 0 :=
  (ballSlash_basic k 0 0 g 0 0 0 0 z).2.1

/-- Simplification of `ballSlash k g f z` when the automorphy factor equals `1`. -/
theorem ballSlash_eq_of_automorphyFactor_eq_one (k : ℕ) {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (f : (Fin d → ℂ) → ℂ) {z : Fin d → ℂ}
    (hj : unitaryAutomorphyFactor g z = 1) :
    ballSlash k g f z = f (unitaryBallAct g z) := by
  rw [ballSlash, hj, one_pow, inv_one, one_mul]

/-- Hermitian product identity under `ballSlash`:
`(f₁ |_k g)(z) * conj ((f₂ |_k g)(z)) = ‖j(g, z)‖^{-2k} * (f₁ (g · z) * conj (f₂ (g · z)))`. -/
theorem ballSlash_mul_conj (k : ℕ) {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (f₁ f₂ : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    ballSlash k g f₁ z * starRingEnd ℂ (ballSlash k g f₂ z) =
      (((‖unitaryAutomorphyFactor g z‖ ^ (2 * k))⁻¹ : ℝ) : ℂ) *
        (f₁ (unitaryBallAct g z) * starRingEnd ℂ (f₂ (unitaryBallAct g z))) := by
  have hconj_mul : (unitaryAutomorphyFactor g z ^ k)⁻¹ *
      starRingEnd ℂ ((unitaryAutomorphyFactor g z ^ k)⁻¹) =
      (((‖unitaryAutomorphyFactor g z‖ ^ (2 * k))⁻¹ : ℝ) : ℂ) := by
    rw [map_inv₀, map_pow, ← mul_inv, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_inv, Complex.ofReal_pow, ← pow_mul, Complex.ofReal_pow]
  rw [ballSlash, ballSlash, map_mul, ← hconj_mul]
  ring

/-- **Exact Right Group-Action Cocycle Law for `ballSlash`**: for `g₁, g₂ ∈ U(d, 1)` and `z ∈ B_d`,
`(f |_k (g₁ * g₂))(z) = ((f |_k g₁) |_k g₂)(z)`. -/
theorem ballSlash_mul (k : ℕ) {d : ℕ} {g₁ g₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg₂ : IsUnitarySig d g₂) (f : (Fin d → ℂ) → ℂ) {z : Fin d → ℂ} (hz : InUnitBall z) :
    ballSlash k (g₁ * g₂) f z = ballSlash k g₂ (ballSlash k g₁ f) z := by
  rw [ballSlash, ballSlash, ballSlash, unitaryBallAct_mul hg₂ hz,
    unitaryAutomorphyFactor_cocycle hg₂ hz, mul_pow, mul_inv]
  ring

/-- **Holomorphicity Preservation under `ballSlash`**: if `g ∈ U(d, 1)` and `f` is holomorphic on
`B_d`, then `ballSlash k g f` is holomorphic on `B_d`. -/
theorem differentiableOn_ballSlash (k : ℕ) {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    {f : (Fin d → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitaryBall d)) :
    DifferentiableOn ℂ (ballSlash k g f) (unitaryBall d) := by
  obtain ⟨_, hdiff_j, hdiff_act⟩ := hasFDerivAt_and_differentiableOn_unitaryBallAct hg
  have hpow : DifferentiableOn ℂ (fun z ↦ unitaryAutomorphyFactor g z ^ k) (unitaryBall d) :=
    hdiff_j.pow k
  have hinv : DifferentiableOn ℂ (fun z ↦ (unitaryAutomorphyFactor g z ^ k)⁻¹) (unitaryBall d) :=
    hpow.inv fun z hz ↦ pow_ne_zero k (unitaryAutomorphyFactor_ne_zero hg hz)
  have hcomp : DifferentiableOn ℂ (fun z ↦ f (unitaryBallAct g z)) (unitaryBall d) :=
    hf.comp hdiff_act fun z hz ↦ unitaryBallAct_mem_unitBall hg hz
  exact hinv.mul hcomp

/-- **Exact Pointwise Petersson Density Transport under `ballSlash`**: for `g ∈ U(d, 1)` and
`z ∈ B_d`, `peterssonPointNormSq k (ballSlash k g f) z = peterssonPointNormSq k f (g · z)`. -/
theorem peterssonPointNormSq_ballSlash (k : ℕ) {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    (f : (Fin d → ℂ) → ℂ) {z : Fin d → ℂ} (hz : InUnitBall z) :
    peterssonPointNormSq k (ballSlash k g f) z = peterssonPointNormSq k f (unitaryBallAct g z) := by
  have hj_ne : ‖unitaryAutomorphyFactor g z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (unitaryAutomorphyFactor_ne_zero hg hz)
  rw [peterssonPointNormSq_def, peterssonPointNormSq_def, ballSlash,
    one_sub_ballNormSq_unitaryBallAct hg hz, norm_mul, norm_inv, norm_pow, mul_pow, inv_pow,
    div_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  field_simp [hj_ne]

/-- Weight-`k` holomorphic automorphic form predicate on `B_d` for `Γ ⊆ U(d, 1)`. -/
@[expose] def IsBallAutomorphicForm (d k : ℕ)
    (Γ : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) (f : (Fin d → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ f (unitaryBall d) ∧
    ∀ γ ∈ Γ, ∀ z ∈ unitaryBall d, ballSlash k γ f z = f z

/-- Equivalence between `IsBallAutomorphicForm` and the classical automorphy relation
`f (γ · z) = j(γ, z)^k * f z` on `B_d`. -/
theorem isBallAutomorphicForm_iff_automorphy {d k : ℕ}
    {Γ : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)} (hΓ : ∀ γ ∈ Γ, IsUnitarySig d γ)
    {f : (Fin d → ℂ) → ℂ} :
    IsBallAutomorphicForm d k Γ f ↔
      DifferentiableOn ℂ f (unitaryBall d) ∧
        ∀ γ ∈ Γ, ∀ z ∈ unitaryBall d,
          f (unitaryBallAct γ z) = unitaryAutomorphyFactor γ z ^ k * f z := by
  refine and_congr_right fun _ ↦ forall₂_congr fun γ hγ ↦ forall₂_congr fun z hz ↦ ?_
  have hj_ne : unitaryAutomorphyFactor γ z ^ k ≠ 0 :=
    pow_ne_zero k (unitaryAutomorphyFactor_ne_zero (hΓ γ hγ) hz)
  rw [ballSlash]
  constructor
  · intro h
    calc f (unitaryBallAct γ z)
        = unitaryAutomorphyFactor γ z ^ k *
            ((unitaryAutomorphyFactor γ z ^ k)⁻¹ * f (unitaryBallAct γ z)) := by
            rw [mul_inv_cancel_left₀ hj_ne]
      _ = unitaryAutomorphyFactor γ z ^ k * f z := by rw [h]
  · intro h
    rw [h, inv_mul_cancel_left₀ hj_ne]

/-- The `ℂ`-vector space `M_k(Γ, B_d)` of weight-`k` holomorphic automorphic forms on `B_d`. -/
@[expose] def ballAutomorphicSpace (d k : ℕ)
    (Γ : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) : Submodule ℂ ((Fin d → ℂ) → ℂ) where
  carrier := {f | IsBallAutomorphicForm d k Γ f}
  zero_mem' := ⟨differentiableOn_const 0, fun γ _ z _ ↦ (ballSlash_basic k 0 0 γ 0 0 0 0 z).2.1⟩
  add_mem' := fun {f₁ f₂} h₁ h₂ ↦
    ⟨h₁.1.add h₂.1, fun γ hγ z hz ↦ by
      rw [(ballSlash_basic k 0 0 γ f₁ f₁ f₂ 0 z).2.2.1, h₁.2 γ hγ z hz, h₂.2 γ hγ z hz]; rfl⟩
  smul_mem' := fun c {f} hf ↦
    ⟨hf.1.const_smul c, fun γ hγ z hz ↦ by
      rw [(ballSlash_basic k 0 0 γ f f f c z).2.2.2.1, hf.2 γ hγ z hz]; rfl⟩

/-- Graded algebra product of holomorphic automorphic forms: `M_{k₁}(Γ) · M_{k₂}(Γ) ⊆ M_{k₁+k₂}(Γ)`.
-/
theorem isBallAutomorphicForm_mul {d k₁ k₂ : ℕ}
    {Γ : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)} {f₁ f₂ : (Fin d → ℂ) → ℂ}
    (h₁ : IsBallAutomorphicForm d k₁ Γ f₁) (h₂ : IsBallAutomorphicForm d k₂ Γ f₂) :
    IsBallAutomorphicForm d (k₁ + k₂) Γ (f₁ * f₂) :=
  ⟨h₁.1.mul h₂.1, fun γ hγ z hz ↦ by
    rw [(ballSlash_basic 0 k₁ k₂ γ f₁ f₁ f₂ 0 z).2.2.2.2, h₁.2 γ hγ z hz, h₂.2 γ hγ z hz]; rfl⟩

/-- **Conjugation Covariance under `U(d, 1)`**: if `f ∈ M_k(Γ, B_d)` and `g ∈ U(d, 1)`, then
`ballSlash k g f` is a weight-`k` holomorphic automorphic form for the conjugate subgroup
`g⁻¹ Γ g := (fun γ ↦ unitarySigInv d g * γ * g) '' Γ`. -/
theorem isBallAutomorphicForm_ballSlash_conj {d k : ℕ}
    {Γ : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)} (hΓ : ∀ γ ∈ Γ, IsUnitarySig d γ)
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    {f : (Fin d → ℂ) → ℂ} (hf : IsBallAutomorphicForm d k Γ f) :
    IsBallAutomorphicForm d k ((fun γ ↦ unitarySigInv d g * γ * g) '' Γ) (ballSlash k g f) := by
  refine ⟨differentiableOn_ballSlash k hg hf.1, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩ z hz
  obtain ⟨_, hr, hinv⟩ := unitarySigInv_mul_and_isUnitarySig hg
  have hconj_u : IsUnitarySig d (unitarySigInv d g * γ * g) :=
    isUnitarySig_mul (isUnitarySig_mul hinv (hΓ γ hγ)) hg
  rw [← ballSlash_mul k hconj_u f hz]
  have hprod : g * (unitarySigInv d g * γ * g) = γ * g := by
    calc g * (unitarySigInv d g * γ * g)
        = (g * unitarySigInv d g) * γ * g := by simp only [Matrix.mul_assoc]
      _ = γ * g := by rw [hr, Matrix.one_mul]
  rw [hprod, ballSlash_mul k hg f hz, ballSlash,
    hf.2 γ hγ (unitaryBallAct g z) (unitaryBallAct_mem_unitBall hg hz)]
  rfl

/-- **`Γ`-Invariance of Pointwise Petersson Density** for weight-`k` holomorphic automorphic forms.
-/
theorem peterssonPointNormSq_eq_of_isBallAutomorphicForm {d k : ℕ}
    {Γ : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)} (hΓ : ∀ γ ∈ Γ, IsUnitarySig d γ)
    {f : (Fin d → ℂ) → ℂ} (hf : IsBallAutomorphicForm d k Γ f)
    {γ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hγ : γ ∈ Γ) {z : Fin d → ℂ} (hz : InUnitBall z) :
    peterssonPointNormSq k f (unitaryBallAct γ z) = peterssonPointNormSq k f z := by
  rw [← peterssonPointNormSq_ballSlash k (hΓ γ hγ) f hz,
    peterssonPointNormSq_def, peterssonPointNormSq_def, hf.2 γ hγ z hz]

/-- **Scalar-Center Vanishing / Weight Parity Selection**: if a scalar matrix `ζ • 1` lies in `Γ`
with `ζ ^ k ≠ 1`, then every weight-`k` automorphic form for `Γ` vanishes identically on `B_d`. -/
theorem eq_zero_of_scalar_mem_automorphic {d k : ℕ}
    {Γ : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)} {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζk : ζ ^ k ≠ 1)
    (hmem : ζ • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) ∈ Γ)
    {f : (Fin d → ℂ) → ℂ} (hf : IsBallAutomorphicForm d k Γ f)
    {z : Fin d → ℂ} (hz : InUnitBall z) :
    f z = 0 := by
  have hj : unitaryAutomorphyFactor (ζ • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) z = ζ := by
    rw [unitaryAutomorphyFactor_def, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul, ballLift_last, mul_one]
  have hact : unitaryBallAct (ζ • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) z = z := by
    ext i
    rw [unitaryBallAct_def, Matrix.smul_mulVec, Matrix.one_mulVec]
    change (ζ * ballLift z i.castSucc) / (ζ * ballLift z (Fin.last d)) = z i
    rw [mul_div_mul_left _ _ hζ0, ballLift_castSucc, ballLift_last, div_one]
  have hrel := hf.2 (ζ • 1) hmem z hz
  rw [ballSlash, hj, hact] at hrel
  have hmul : (ζ ^ k - 1) * f z = 0 := by
    have h1 : f z = ζ ^ k * f z := by
      calc f z = ζ ^ k * ((ζ ^ k)⁻¹ * f z) := by rw [mul_inv_cancel_left₀ (pow_ne_zero k hζ0)]
        _ = ζ ^ k * f z := by rw [hrel]
    linear_combination -h1
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζk)

/-- Finite weight-`k` slash sum (Poincaré average / finite-coset Hecke operator)
`P_{k, S}(h)(z) = ∑_{γ ∈ S} (h |_k γ)(z)`. -/
@[expose] def poincareFiniteAvg (k : ℕ) {d : ℕ}
    (S : Finset (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ))
    (h : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) : ℂ :=
  ∑ γ ∈ S, ballSlash k γ h z

/-- Empty-set vanishing `P_{k, ∅}(h) = 0` for `poincareFiniteAvg`. -/
@[simp] theorem poincareFiniteAvg_empty (k : ℕ) {d : ℕ}
    (h : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    poincareFiniteAvg k (∅ : Finset (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) h z = 0 := by
  simp [poincareFiniteAvg]

/-- Insertion recursion `P_{k, insert γ S}(h) = (h |_k γ) + P_{k, S}(h)` when `γ ∉ S`. -/
@[simp] theorem poincareFiniteAvg_insert (k : ℕ) {d : ℕ}
    [DecidableEq (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)]
    {γ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    {S : Finset (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)} (hγ : γ ∉ S)
    (h : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    poincareFiniteAvg k (insert γ S) h z = ballSlash k γ h z + poincareFiniteAvg k S h z := by
  simp [poincareFiniteAvg, Finset.sum_insert hγ]

/-- Linearity and holomorphicity preservation of `poincareFiniteAvg` on `B_d`. -/
theorem poincareFiniteAvg_linear_and_holomorphic (k : ℕ) {d : ℕ}
    (S : Finset (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) (hSu : ∀ γ ∈ S, IsUnitarySig d γ)
    {f f₁ f₂ : (Fin d → ℂ) → ℂ} (c : ℂ) (hf : DifferentiableOn ℂ f (unitaryBall d)) :
    (∀ z, poincareFiniteAvg k S (f₁ + f₂) z =
        poincareFiniteAvg k S f₁ z + poincareFiniteAvg k S f₂ z) ∧
      (∀ z, poincareFiniteAvg k S (c • f₁) z = c * poincareFiniteAvg k S f₁ z) ∧
      DifferentiableOn ℂ (poincareFiniteAvg k S f) (unitaryBall d) := by
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, ?_⟩
  · simp only [poincareFiniteAvg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ ↦ (ballSlash_basic k 0 0 γ f₁ f₁ f₂ 0 z).2.2.1
  · simp only [poincareFiniteAvg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ ↦ (ballSlash_basic k 0 0 γ f₁ f₁ f₁ c z).2.2.2.1
  · have hfun : poincareFiniteAvg k S f = fun z ↦ ∑ γ ∈ S, ballSlash k γ f z := rfl
    rw [hfun]
    exact DifferentiableOn.fun_sum fun γ hγ ↦ differentiableOn_ballSlash k (hSu γ hγ) hf

/-- Right slash action distributes over `poincareFiniteAvg`:
`(P_{k, S}(h) |_k δ)(z) = ∑_{γ ∈ S} (h |_k (γ * δ))(z)` for `δ ∈ U(d, 1)` and `z ∈ B_d`. -/
theorem ballSlash_poincareFiniteAvg (k : ℕ) {d : ℕ}
    (S : Finset (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ))
    {δ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hδ : IsUnitarySig d δ)
    (h : (Fin d → ℂ) → ℂ) {z : Fin d → ℂ} (hz : InUnitBall z) :
    ballSlash k δ (poincareFiniteAvg k S h) z = ∑ γ ∈ S, ballSlash k (γ * δ) h z := by
  rw [ballSlash, poincareFiniteAvg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [ballSlash_mul k hδ h hz]
  rfl

/-- For an inversion-symmetric finite set `S` (`γ ∈ S → unitarySigInv d γ ∈ S`), the
`unitarySigInv`-reindexed slash sum equals `poincareFiniteAvg k S h`. -/
theorem sum_ballSlash_unitarySigInv_eq_poincareFiniteAvg (k : ℕ) {d : ℕ}
    (S : Finset (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ))
    (hSsym : ∀ γ ∈ S, unitarySigInv d γ ∈ S) (h : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    ∑ γ ∈ S, ballSlash k (unitarySigInv d γ) h z = poincareFiniteAvg k S h z := by
  rw [poincareFiniteAvg]
  refine Finset.sum_bij (fun γ _ ↦ unitarySigInv d γ) (fun γ hγ ↦ hSsym γ hγ)
    (fun γ₁ _ γ₂ _ hEq ↦ by rw [← unitarySigInv_inv d γ₁, hEq, unitarySigInv_inv d γ₂])
    (fun η hη ↦ ⟨unitarySigInv d η, hSsym η hη, unitarySigInv_inv d η⟩) (fun _ _ ↦ rfl)

/-- **Finite-Subgroup Poincaré Averaging Produces Holomorphic Automorphic Forms**:
for any finite subset `S ⊆ U(d, 1)` closed under multiplication and inversion and any
holomorphic seed `h` on `B_d`, `poincareFiniteAvg k S h` is a genuine weight-`k` holomorphic
automorphic form for `(S : Set _)`. -/
theorem isBallAutomorphicForm_poincareFiniteAvg (k : ℕ) {d : ℕ}
    (S : Finset (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ))
    (hSu : ∀ γ ∈ S, IsUnitarySig d γ)
    (hSmul : ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ * γ₂ ∈ S)
    (hSinv : ∀ γ ∈ S, unitarySigInv d γ ∈ S)
    {h : (Fin d → ℂ) → ℂ} (hh : DifferentiableOn ℂ h (unitaryBall d)) :
    IsBallAutomorphicForm d k (S : Set _) (poincareFiniteAvg k S h) := by
  refine ⟨(poincareFiniteAvg_linear_and_holomorphic k S hSu (f₁ := h) (f₂ := h) 0 hh).2.2, ?_⟩
  intro δ hδ z hz
  rw [Finset.mem_coe] at hδ
  rw [ballSlash_poincareFiniteAvg k S (hSu δ hδ) h hz, poincareFiniteAvg]
  refine Finset.sum_bij (fun γ _ ↦ γ * δ) (fun γ hγ ↦ hSmul γ hγ δ hδ) ?_ ?_ (fun _ _ ↦ rfl)
  · intro γ₁ _ γ₂ _ hEq
    have hr := (unitarySigInv_mul_and_isUnitarySig (hSu δ hδ)).2.1
    calc γ₁ = γ₁ * (δ * unitarySigInv d δ) := by rw [hr, Matrix.mul_one]
      _ = (γ₁ * δ) * unitarySigInv d δ := by rw [Matrix.mul_assoc]
      _ = (γ₂ * δ) * unitarySigInv d δ := by rw [hEq]
      _ = γ₂ * (δ * unitarySigInv d δ) := by rw [Matrix.mul_assoc]
      _ = γ₂ := by rw [hr, Matrix.mul_one]
  · intro η hη
    refine ⟨η * unitarySigInv d δ, hSmul η hη _ (hSinv δ hδ), ?_⟩
    rw [Matrix.mul_assoc, (unitarySigInv_mul_and_isUnitarySig (hSu δ hδ)).1, Matrix.mul_one]


end SlashAndAutomorphicForms

/-! ### Section 3: Concrete Bergman-Space Embeddings on `B_d` -/

section BergmanSpaceEmbedding

/-- Bounded pointwise Petersson norm predicate (Bloch / cusp-form space `A^∞_k(B_d)`):
`f` is holomorphic on `B_d` and `(1 - ‖z‖^2)^k * ‖f z‖^2 ≤ M` for all `z ∈ B_d`. -/
@[expose] def IsBoundedPeterssonForm (d k : ℕ) (f : (Fin d → ℂ) → ℂ) (M : ℝ) : Prop :=
  DifferentiableOn ℂ f (unitaryBall d) ∧ ∀ z ∈ unitaryBall d, peterssonPointNormSq k f z ≤ M

/-- **Bergman-Space `L^2` Embedding of Bounded-Petersson Forms on Finite-Volume Domains**:
if `f` satisfies `IsBoundedPeterssonForm d k f M` (`0 ≤ M`) and `F ⊆ unitaryBall d` is a measurable
domain of finite invariant Bergman volume (`IntegrableOn (bergmanInvariantWeight d) F volume`),
then `z ↦ peterssonPointNormSq k f z * bergmanInvariantWeight d z` is Lebesgue-integrable on `F`
with explicit `L^2` bound `≤ M * ∫ z in F, bergmanInvariantWeight d z`. -/
theorem integrableOn_petersson_of_boundedPetersson {d k : ℕ} {f : (Fin d → ℂ) → ℂ} {M : ℝ}
    (hf : IsBoundedPeterssonForm d k f M) {F : Set (Fin d → ℂ)}
    (hF_meas : MeasurableSet F) (hF_sub : F ⊆ unitaryBall d)
    (hvol : IntegrableOn (bergmanInvariantWeight d) F volume) :
    IntegrableOn (fun z ↦ peterssonPointNormSq k f z * bergmanInvariantWeight d z) F volume ∧
      ∫ z in F, peterssonPointNormSq k f z * bergmanInvariantWeight d z ≤
        M * ∫ z in F, bergmanInvariantWeight d z := by
  have hcont_f : ContinuousOn f F := hf.1.continuousOn.mono hF_sub
  have hcont_w : ContinuousOn (bergmanInvariantWeight d) F := by
    have h1 : ContinuousOn (fun z : Fin d → ℂ ↦ (1 - ballNormSq z) ^ (d + 1)) F :=
      ((continuous_const.sub (continuous_ballNormSq d)).pow (d + 1)).continuousOn
    exact h1.inv₀ fun z hz ↦ (pow_pos (one_sub_ballNormSq_pos (hF_sub hz)) (d + 1)).ne'
  have hcont_p : ContinuousOn (peterssonPointNormSq k f) F := by
    have h1 : ContinuousOn (fun z : Fin d → ℂ ↦ (1 - ballNormSq z) ^ k) F :=
      ((continuous_const.sub (continuous_ballNormSq d)).pow k).continuousOn
    exact h1.mul (hcont_f.norm.pow 2)
  have hmeas : AEStronglyMeasurable
      (fun z ↦ peterssonPointNormSq k f z * bergmanInvariantWeight d z) (volume.restrict F) :=
    (hcont_p.mul hcont_w).aestronglyMeasurable hF_meas
  have hdom : IntegrableOn (fun z ↦ M * bergmanInvariantWeight d z) F volume := hvol.const_mul M
  have hle : ∀ z ∈ F,
      ‖peterssonPointNormSq k f z * bergmanInvariantWeight d z‖ ≤
        M * bergmanInvariantWeight d z := by
    intro z hz
    have h1m : 0 < 1 - ballNormSq z := one_sub_ballNormSq_pos (hF_sub hz)
    have hp_nn : 0 ≤ peterssonPointNormSq k f z :=
      mul_nonneg (pow_nonneg h1m.le k) (sq_nonneg _)
    have hw_pos : 0 < bergmanInvariantWeight d z := (one_le_bergmanInvariantWeight (hF_sub hz)).2
    rw [Real.norm_of_nonneg (mul_nonneg hp_nn hw_pos.le)]
    exact mul_le_mul_of_nonneg_right (hf.2 z (hF_sub hz)) hw_pos.le
  have hint : IntegrableOn (fun z ↦ peterssonPointNormSq k f z * bergmanInvariantWeight d z)
      F volume :=
    hdom.mono' hmeas ((ae_restrict_iff' hF_meas).mpr (Filter.Eventually.of_forall hle))
  have hbound : ∫ z in F, peterssonPointNormSq k f z * bergmanInvariantWeight d z ≤
      M * ∫ z in F, bergmanInvariantWeight d z := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on hint hdom hF_meas fun z hz ↦ ?_
    have hw_pos : 0 < bergmanInvariantWeight d z := (one_le_bergmanInvariantWeight (hF_sub hz)).2
    exact mul_le_mul_of_nonneg_right (hf.2 z (hF_sub hz)) hw_pos.le
  exact ⟨hint, hbound⟩

/-- **Weighted Bergman `A^2_ν(B_d)` Embedding of Bounded Holomorphic Functions**:
every holomorphic function `f` on `B_d` with `‖f z‖ ≤ B` on `B_d` embeds into the weighted
Lebesgue Bergman space `∫_{B_d} (1 - ‖z‖^2)^ν ‖f z‖^2 dV(z) ≤ B^2 * volume.real (B_d)`. -/
theorem integrableOn_bergmanWeight_of_bounded {d ν : ℕ} {f : (Fin d → ℂ) → ℂ} {B : ℝ}
    (hf : DifferentiableOn ℂ f (unitaryBall d))
    (hbdd : ∀ z ∈ unitaryBall d, ‖f z‖ ≤ B) :
    IntegrableOn (fun z ↦ (1 - ballNormSq z) ^ ν * ‖f z‖ ^ 2) (unitaryBall d) volume ∧
      ∫ z in unitaryBall d, (1 - ballNormSq z) ^ ν * ‖f z‖ ^ 2 ≤
        B ^ 2 * volume.real (unitaryBall d) := by
  have hmeas_set : MeasurableSet (unitaryBall d) := measurableSet_unitaryBall d
  have hvol_lt : volume (unitaryBall d) < ⊤ :=
    (unitaryBall_subset_closedBall_and_measure_lt_top d).2
  have hcont : ContinuousOn (fun z ↦ (1 - ballNormSq z) ^ ν * ‖f z‖ ^ 2) (unitaryBall d) :=
    (((continuous_const.sub (continuous_ballNormSq d)).pow ν).continuousOn).mul
      (hf.continuousOn.norm.pow 2)
  have hconst_int : IntegrableOn (fun _ : Fin d → ℂ ↦ B ^ 2) (unitaryBall d) volume :=
    integrableOn_const hvol_lt.ne
  have hle : ∀ z ∈ unitaryBall d, ‖(1 - ballNormSq z) ^ ν * ‖f z‖ ^ 2‖ ≤ B ^ 2 := by
    intro z hz
    have h1m_pos : 0 < 1 - ballNormSq z := one_sub_ballNormSq_pos hz
    have h1m_le : 1 - ballNormSq z ≤ 1 := by linarith [ballNormSq_nonneg z]
    have hpow_le : (1 - ballNormSq z) ^ ν ≤ 1 := pow_le_one₀ h1m_pos.le h1m_le
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg h1m_pos.le ν) (sq_nonneg _))]
    calc (1 - ballNormSq z) ^ ν * ‖f z‖ ^ 2
        ≤ 1 * ‖f z‖ ^ 2 := mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
      _ = ‖f z‖ ^ 2 := one_mul _
      _ ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbdd z hz) 2
  have hint : IntegrableOn (fun z ↦ (1 - ballNormSq z) ^ ν * ‖f z‖ ^ 2) (unitaryBall d) volume :=
    hconst_int.mono' (hcont.aestronglyMeasurable hmeas_set)
      ((ae_restrict_iff' hmeas_set).mpr (Filter.Eventually.of_forall hle))
  have hbound : ∫ z in unitaryBall d, (1 - ballNormSq z) ^ ν * ‖f z‖ ^ 2 ≤
      B ^ 2 * volume.real (unitaryBall d) := by
    have hmono := setIntegral_mono_on hint hconst_int hmeas_set fun z hz ↦ by
      have h1 := hle z hz
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (one_sub_ballNormSq_pos hz).le ν)
        (sq_nonneg _))] at h1
      exact h1
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hmono
  exact ⟨hint, hbound⟩

/-- **Holomorphicity and Bergman-Space Embedding of Truncated Taylor Jets on `B_d`**:
every truncated Taylor jet `weightedJetEval d K c` is entire (`Differentiable ℂ`), satisfies the
uniform `IsBoundedPeterssonForm` bound with constant `peterssonNormSq d k K c` (`1 ≤ k`), and
embeds into every weighted Bergman space `A^2_ν(B_d)` (`ν : ℕ`) with explicit integral bound
`≤ taylorJetSupBound d K (fun _ ↦ 1) c ^ 2 * volume.real (unitaryBall d)`. -/
theorem weightedJetEval_holomorphic_and_bergman_embed {d k : ℕ} (hk : 1 ≤ k) (K ν : ℕ)
    (c : (Fin d → ℕ) → ℂ) :
    Differentiable ℂ (weightedJetEval d K c) ∧
      IsBoundedPeterssonForm d k (weightedJetEval d K c) (peterssonNormSq d k K c) ∧
      IntegrableOn (fun z ↦ (1 - ballNormSq z) ^ ν * ‖weightedJetEval d K c z‖ ^ 2)
        (unitaryBall d) volume ∧
      ∫ z in unitaryBall d, (1 - ballNormSq z) ^ ν * ‖weightedJetEval d K c z‖ ^ 2 ≤
        taylorJetSupBound d K (fun _ ↦ 1) c ^ 2 * volume.real (unitaryBall d) := by
  have hprod_diff : ∀ (α : Fin d → ℕ) (s : Finset (Fin d)),
      Differentiable ℂ (fun z : Fin d → ℂ ↦ ∏ i ∈ s, z i ^ α i) := by
    intro α s
    classical
    refine Finset.induction_on s (by simp) fun a t hat ih ↦ ?_
    have h1 : Differentiable ℂ (fun z : Fin d → ℂ ↦ z a ^ α a) := (differentiable_apply a).pow (α a)
    have heq : (fun z : Fin d → ℂ ↦ ∏ i ∈ insert a t, z i ^ α i) =
        (fun z ↦ z a ^ α a) * (fun z ↦ ∏ i ∈ t, z i ^ α i) := by
      ext z; exact Finset.prod_insert hat
    rw [heq]
    exact h1.mul ih
  have hentire : Differentiable ℂ (weightedJetEval d K c) := by
    have hfun : weightedJetEval d K c =
        fun z ↦ ∑ α ∈ ballMultiIndices d K, c α * ∏ i : Fin d, z i ^ α i :=
      funext fun z ↦ weightedJetEval_def d K c z
    rw [hfun]
    exact Differentiable.fun_sum fun α _ ↦
      (differentiable_const (c α)).mul (hprod_diff α Finset.univ)
  have hpet : IsBoundedPeterssonForm d k (weightedJetEval d K c) (peterssonNormSq d k K c) :=
    ⟨hentire.differentiableOn, fun z hz ↦ peterssonPointNormSq_weightedJetEval_le hk K c hz⟩
  have hbdd : ∀ z ∈ unitaryBall d,
      ‖weightedJetEval d K c z‖ ≤ taylorJetSupBound d K (fun _ ↦ 1) c := fun z hz ↦ by
    refine norm_weightedJetEval_le_supBound d K (fun i ↦ ?_) c
    have hsq : ‖z i‖ ^ 2 ≤ 1 := (norm_sq_le_ballNormSq z i).trans (le_of_lt hz)
    nlinarith [norm_nonneg (z i)]
  obtain ⟨hint, hbound⟩ :=
    integrableOn_bergmanWeight_of_bounded (ν := ν) hentire.differentiableOn hbdd
  exact ⟨hentire, hpet, hint, hbound⟩

/-- **Holomorphicity and Bergman-Space Embedding of Bergman Reproducing Kernel Sections**:
for every fixed interior point `w ∈ B_d` and weights `k, ν : ℕ`, the kernel section
`z ↦ ballBergmanKernel k z w = (1 - ⟨z, w⟩)^{-k}` is holomorphic on `B_d`, bounded by
`(1 - √(ballNormSq w))^{-k}`, and Lebesgue-integrable against `(1 - ballNormSq z)^ν` on `B_d`
with explicit integral bound `≤ ((1 - √(ballNormSq w)) ^ (2 * k))⁻¹ * volume.real (unitaryBall d)`.
-/
theorem ballBergmanKernel_holomorphic_and_bergman_embed (k ν : ℕ) {d : ℕ}
    {w : Fin d → ℂ} (hw : InUnitBall w) :
    DifferentiableOn ℂ (fun z ↦ ballBergmanKernel k z w) (unitaryBall d) ∧
      (∀ z ∈ unitaryBall d,
        ‖ballBergmanKernel k z w‖ ≤ ((1 - Real.sqrt (ballNormSq w)) ^ k)⁻¹) ∧
      IntegrableOn (fun z ↦ (1 - ballNormSq z) ^ ν * ‖ballBergmanKernel k z w‖ ^ 2)
        (unitaryBall d) volume ∧
      ∫ z in unitaryBall d, (1 - ballNormSq z) ^ ν * ‖ballBergmanKernel k z w‖ ^ 2 ≤
        ((1 - Real.sqrt (ballNormSq w)) ^ (2 * k))⁻¹ * volume.real (unitaryBall d) := by
  have hdiff_in : Differentiable ℂ (fun z : Fin d → ℂ ↦ 1 - ballInner z w) := by
    have hfun : (fun z : Fin d → ℂ ↦ 1 - ballInner z w) =
        fun z ↦ 1 - ∑ i : Fin d, z i * starRingEnd ℂ (w i) :=
      funext fun z ↦ by rw [ballInner_def]
    rw [hfun]
    exact (differentiable_const 1).sub
      (Differentiable.fun_sum fun i _ ↦ (differentiable_apply i).mul (differentiable_const _))
  have hdiff : DifferentiableOn ℂ (fun z ↦ ballBergmanKernel k z w) (unitaryBall d) := by
    have hfun : (fun z ↦ ballBergmanKernel k z w) = fun z ↦ ((1 - ballInner z w) ^ k)⁻¹ :=
      funext fun z ↦ ballBergmanKernel_def k z w
    rw [hfun]
    exact (hdiff_in.pow k).differentiableOn.inv fun z hz ↦
      pow_ne_zero k (one_sub_ballInner_ne_zero hz hw)
  have hsw_lt : Real.sqrt (ballNormSq w) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    exact hw
  have h1mw_pos : 0 < 1 - Real.sqrt (ballNormSq w) := sub_pos.mpr hsw_lt
  have hbdd : ∀ z ∈ unitaryBall d,
      ‖ballBergmanKernel k z w‖ ≤ ((1 - Real.sqrt (ballNormSq w)) ^ k)⁻¹ := by
    intro z hz
    have hcs : ‖ballInner z w‖ ^ 2 ≤ ballNormSq z * ballNormSq w := norm_ballInner_sq_le z w
    have hinner_le : ‖ballInner z w‖ ≤ Real.sqrt (ballNormSq w) := by
      have hsq : ‖ballInner z w‖ ^ 2 ≤ ballNormSq w :=
        hcs.trans (mul_le_of_le_one_left (ballNormSq_nonneg w) (le_of_lt hz))
      calc ‖ballInner z w‖ = Real.sqrt (‖ballInner z w‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (ballNormSq w) := Real.sqrt_le_sqrt hsq
    have hlow : 1 - Real.sqrt (ballNormSq w) ≤ ‖1 - ballInner z w‖ := by
      have htri : 1 - ‖ballInner z w‖ ≤ ‖(1 : ℂ) - ballInner z w‖ := by
        simpa [norm_one] using norm_sub_norm_le (1 : ℂ) (ballInner z w)
      linarith
    rw [ballBergmanKernel_def, norm_inv, norm_pow]
    exact inv_anti₀ (pow_pos h1mw_pos k) (pow_le_pow_left₀ h1mw_pos.le hlow k)
  obtain ⟨hint, hbound⟩ := integrableOn_bergmanWeight_of_bounded (ν := ν) hdiff hbdd
  rw [inv_pow, ← pow_mul, mul_comm k 2] at hbound
  exact ⟨hdiff, hbdd, hint, hbound⟩

end BergmanSpaceEmbedding

/-! ### Section 4: Closed `0`-Binder Concrete Non-Vacuity Witness on `B_2 ⊂ ℂ^2` -/

section ConcreteWitness

private def witnessBoostU21 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(5 / 3 : ℂ), 0, (4 / 3 : ℂ); 0, 1, 0; (4 / 3 : ℂ), 0, (5 / 3 : ℂ)]

private def witnessFlipU21 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(-1 : ℂ), 0, 0; 0, (-1 : ℂ), 0; 0, 0, 1]

private lemma witnessBoostU21_isUnitarySig : IsUnitarySig 2 witnessBoostU21 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessBoostU21, sigMatrix_eq_diag, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat] <;>
    norm_num

private lemma witnessFlipU21_isUnitarySig : IsUnitarySig 2 witnessFlipU21 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessFlipU21, sigMatrix_eq_diag, Matrix.mul_apply, Fin.sum_univ_three]

private lemma witnessBoostU21_act_zero :
    unitaryBallAct witnessBoostU21 (0 : Fin 2 → ℂ) = ![(4 / 5 : ℂ), 0] := by
  have hsn2 : ballLift (0 : Fin 2 → ℂ) 2 = 1 := ballLift_last (0 : Fin 2 → ℂ)
  have hsn1 : ballLift (0 : Fin 2 → ℂ) 1 = 0 := ballLift_castSucc (0 : Fin 2 → ℂ) 1
  have hsn0 : ballLift (0 : Fin 2 → ℂ) 0 = 0 := ballLift_castSucc (0 : Fin 2 → ℂ) 0
  ext i
  fin_cases i
  · simp [unitaryBallAct_def, ballProj_apply, witnessBoostU21, dotProduct,
      Fin.sum_univ_three, hsn0, hsn1, hsn2]
    norm_num
  · simp [unitaryBallAct_def, ballProj_apply, witnessBoostU21, dotProduct,
      Fin.sum_univ_three, hsn0, hsn1, hsn2]

private lemma witnessBoostU21_automorphy_zero :
    unitaryAutomorphyFactor witnessBoostU21 (0 : Fin 2 → ℂ) = (5 / 3 : ℂ) := by
  have hsn2 : ballLift (0 : Fin 2 → ℂ) 2 = 1 :=
    Fin.snoc_last (α := fun _ ↦ ℂ) (1 : ℂ) (0 : Fin 2 → ℂ)
  have hsn0 : ballLift (0 : Fin 2 → ℂ) 0 = 0 :=
    Fin.snoc_castSucc (α := fun _ ↦ ℂ) (1 : ℂ) (0 : Fin 2 → ℂ) 0
  simp [unitaryAutomorphyFactor_def, witnessBoostU21, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, hsn0, hsn2]

private lemma witnessBoostU21_det : witnessBoostU21.det = 1 := by
  rw [Matrix.det_fin_three]
  simp [witnessBoostU21]
  norm_num


end ConcreteWitness

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BallAutomorphicForm
