module

public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.StrongDual
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Compactness.Compact

/-!
# Control-Affine Minimum-Time Singularities on the Unit Euclidean Disk

This module develops the foundational symplectic, geometric, and local switching theory for
control-affine minimum-time systems
$$\dot{x} = F_0(x) + u_1 F_1(x) + u_2 F_2(x), \quad
  u = (u_1, u_2) \in D := \{u_1^2 + u_2^2 \le 1\},$$
on a finite-dimensional real normed state space `E` (with cotangent space `E × StrongDual ℝ E`
equipped with `TauCeti.strongDualCotangentSymplecticForm`), together with the four-dimensional
nondegeneracy hypothesis `(A1)`.

## Main declarations

- `Dynamics.unitDisk2D`, `Dynamics.diskMaximizer`, `Dynamics.isMaxOn_linear_pair_unitDisk2D`,
  `Dynamics.eq_diskMaximizer_of_linear_pair_eq_sqrt`: unit Euclidean 2-disk geometry and exact
  Cauchy–Schwarz maximization with uniqueness away from `(0, 0)`.
- `Dynamics.linearHamiltonian`, `Dynamics.hasFDerivAt_linearHamiltonian`,
  `Dynamics.hamiltonianVectorField_linearHamiltonian`, `Dynamics.poissonBracket_linearHamiltonian`:
  fiber-linear lift `H_F(x, p) = p(F(x))`, its Hamiltonian vector field
  `X_{H_F}(x, p) = (F(x), -(p ∘ DF(x)))`, and the Lie–Poisson bracket identity
  `{H_F, H_G} = -H_{[F, G]}` against `VectorField.lieBracket ℝ F G`.
- `Dynamics.diskControlHamiltonian`, `Dynamics.diskMaxHamiltonian`, `Dynamics.diskSingularLocus`,
  `Dynamics.diskExtremalField`, `Dynamics.hamiltonianVectorField_diskMaxHamiltonian_of_notMem`,
  `Dynamics.not_differentiableAt_diskMaxHamiltonian_of_mem`,
  `Dynamics.not_tendsto_hamiltonianVectorField_diskMaxHamiltonian_of_mem`:
  maximized Hamiltonian, smoothness and explicit Hamiltonian field away from the codimension-2
  singular locus `Σ`, and failure of differentiability and continuous field extension on `Σ`.
- `Dynamics.diskHyperbolicLocus`, `Dynamics.diskEllipticLocus`, `Dynamics.diskParabolicLocus`,
  `Dynamics.diskSingularLocus_eq_union`, `Dynamics.DiskControlNondeg`,
  `Dynamics.diskControlNondeg_iff_linearIndependent`:
  three-way partition `Σ = Σ₋ ⊔ Σ₊ ⊔ Σ₀` and the four-dimensional nondegeneracy condition `(A1)`.
- `Dynamics.diskIncomingControl`, `Dynamics.diskOutgoingControl`,
  `Dynamics.hasDerivAt_linearHamiltonian_along_diskExtremal`,
  `Dynamics.exists_nhds_diskHyperbolicLocus_strictMonotone`,
  `Dynamics.atMostOneSwitch_of_mem_diskHyperbolicLocus`:
  globally smooth incoming/outgoing limit controls `u_-, u_+ ∈ S¹` on the hyperbolic region,
  directional switching monotonicity near `Σ₋`, and the at-most-one-switch theorem.
-/

@[expose] public section

open Filter Set TauCeti
open scoped Topology ContDiff

noncomputable section

namespace Dynamics

/-! ### Unit Euclidean 2-disk and Cauchy–Schwarz maximization -/

section UnitDisk

/-- The closed unit Euclidean disk `{(u₁, u₂) ∈ ℝ² | u₁² + u₂² ≤ 1}`. -/
def unitDisk2D : Set (ℝ × ℝ) := {u | u.1 ^ 2 + u.2 ^ 2 ≤ 1}

theorem unitDisk2D_def : unitDisk2D = {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 ≤ 1} := rfl

@[simp, grind =]
theorem mem_unitDisk2D_iff (u : ℝ × ℝ) : u ∈ unitDisk2D ↔ u.1 ^ 2 + u.2 ^ 2 ≤ 1 := Iff.rfl

theorem zero_mem_unitDisk2D : ((0 : ℝ), (0 : ℝ)) ∈ unitDisk2D := by simp [unitDisk2D]

theorem unitDisk2D_nonempty : unitDisk2D.Nonempty := ⟨(0, 0), zero_mem_unitDisk2D⟩

theorem cos_sin_mem_unitDisk2D (θ : ℝ) : (Real.cos θ, Real.sin θ) ∈ unitDisk2D := by
  rw [mem_unitDisk2D_iff, Real.cos_sq_add_sin_sq]

theorem abs_fst_le_one_of_mem_unitDisk2D {u : ℝ × ℝ} (hu : u ∈ unitDisk2D) : |u.1| ≤ 1 := by
  rw [mem_unitDisk2D_iff] at hu
  rw [abs_le]
  exact ⟨by nlinarith [sq_nonneg u.2], by nlinarith [sq_nonneg u.2]⟩

theorem abs_snd_le_one_of_mem_unitDisk2D {u : ℝ × ℝ} (hu : u ∈ unitDisk2D) : |u.2| ≤ 1 := by
  rw [mem_unitDisk2D_iff] at hu
  rw [abs_le]
  exact ⟨by nlinarith [sq_nonneg u.1], by nlinarith [sq_nonneg u.1]⟩

/-- The closed unit Euclidean disk is compact. -/
theorem isCompact_unitDisk2D : IsCompact unitDisk2D := by
  have hclosed : IsClosed unitDisk2D :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed fun u hu ↦
    ⟨abs_le.mp (abs_fst_le_one_of_mem_unitDisk2D hu),
      abs_le.mp (abs_snd_le_one_of_mem_unitDisk2D hu)⟩

/-- The closed unit Euclidean disk is convex. -/
theorem convex_unitDisk2D : Convex ℝ unitDisk2D := by
  intro u hu v hv a b ha hb hab
  rw [mem_unitDisk2D_iff] at hu hv ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  have hdiff :
      a * (u.1 ^ 2 + u.2 ^ 2) + b * (v.1 ^ 2 + v.2 ^ 2) -
        ((a * u.1 + b * v.1) ^ 2 + (a * u.2 + b * v.2) ^ 2) =
      a * b * ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) := by
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    ring
  have hnn : 0 ≤ a * b * ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) := by positivity
  nlinarith

/-- The normalized radial maximizer `(a / √(a² + b²), b / √(a² + b²))` on the unit disk. -/
def diskMaximizer (a b : ℝ) : ℝ × ℝ :=
  (a / Real.sqrt (a ^ 2 + b ^ 2), b / Real.sqrt (a ^ 2 + b ^ 2))

theorem diskMaximizer_def (a b : ℝ) :
    diskMaximizer a b = (a / Real.sqrt (a ^ 2 + b ^ 2), b / Real.sqrt (a ^ 2 + b ^ 2)) := rfl

@[simp, grind =]
theorem diskMaximizer_fst (a b : ℝ) :
    (diskMaximizer a b).1 = a / Real.sqrt (a ^ 2 + b ^ 2) := rfl

@[simp, grind =]
theorem diskMaximizer_snd (a b : ℝ) :
    (diskMaximizer a b).2 = b / Real.sqrt (a ^ 2 + b ^ 2) := rfl

/-- Away from `(0, 0)`, `diskMaximizer a b` lies on the unit circle `S¹`. -/
theorem diskMaximizer_norm_sq_eq_one {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    (diskMaximizer a b).1 ^ 2 + (diskMaximizer a b).2 ^ 2 = 1 := by
  have hpos : 0 < a ^ 2 + b ^ 2 := by rcases hab with ha | hb <;> positivity
  simp only [diskMaximizer_fst, diskMaximizer_snd, div_pow, ← add_div]
  rw [Real.sq_sqrt hpos.le, div_self hpos.ne']

/-- For all `(a, b)`, `diskMaximizer a b` belongs to `unitDisk2D`. -/
theorem diskMaximizer_mem_unitDisk2D (a b : ℝ) : diskMaximizer a b ∈ unitDisk2D := by
  by_cases hab : a ≠ 0 ∨ b ≠ 0
  · rw [mem_unitDisk2D_iff, diskMaximizer_norm_sq_eq_one hab]
  · push Not at hab
    rcases hab with ⟨rfl, rfl⟩
    simp [unitDisk2D, diskMaximizer]

/-- Cauchy–Schwarz upper bound `a u₁ + b u₂ ≤ √(a² + b²)` on the unit disk. -/
theorem linear_pair_le_sqrt_of_mem_unitDisk2D (a b : ℝ) {u : ℝ × ℝ} (hu : u ∈ unitDisk2D) :
    a * u.1 + b * u.2 ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [mem_unitDisk2D_iff] at hu
  have hcs : (a * u.1 + b * u.2) ^ 2 ≤ (a ^ 2 + b ^ 2) * (u.1 ^ 2 + u.2 ^ 2) := by
    nlinarith [sq_nonneg (a * u.2 - b * u.1)]
  have hle : (a * u.1 + b * u.2) ^ 2 ≤ a ^ 2 + b ^ 2 :=
    hcs.trans (mul_le_of_le_one_right (by positivity) hu)
  exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle)

/-- `diskMaximizer a b` achieves the exact value `√(a² + b²)`. -/
theorem linear_pair_diskMaximizer (a b : ℝ) :
    a * (diskMaximizer a b).1 + b * (diskMaximizer a b).2 = Real.sqrt (a ^ 2 + b ^ 2) := by
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [ha, hb, diskMaximizer]
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
    have hrt : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [diskMaximizer_fst, diskMaximizer_snd]
    field_simp [hrt]
    rw [Real.sq_sqrt hpos.le]

/-- `diskMaximizer a b` maximizes the linear functional `u ↦ a u₁ + b u₂` on `unitDisk2D`. -/
theorem isMaxOn_linear_pair_unitDisk2D (a b : ℝ) :
    IsMaxOn (fun u : ℝ × ℝ ↦ a * u.1 + b * u.2) unitDisk2D (diskMaximizer a b) := by
  intro u hu
  change a * u.1 + b * u.2 ≤ a * (diskMaximizer a b).1 + b * (diskMaximizer a b).2
  rw [linear_pair_diskMaximizer]
  exact linear_pair_le_sqrt_of_mem_unitDisk2D a b hu

/-- Away from `(0, 0)`, `diskMaximizer a b` is the unique maximizer of `u ↦ a u₁ + b u₂` on
`unitDisk2D`. -/
theorem eq_diskMaximizer_of_linear_pair_eq_sqrt {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    {u : ℝ × ℝ} (hu : u ∈ unitDisk2D)
    (heq : a * u.1 + b * u.2 = Real.sqrt (a ^ 2 + b ^ 2)) :
    u = diskMaximizer a b := by
  rw [mem_unitDisk2D_iff] at hu
  have hpos : 0 < a ^ 2 + b ^ 2 := by rcases hab with ha | hb <;> positivity
  set r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  have hsum_sq : (u.1 - a / r) ^ 2 + (u.2 - b / r) ^ 2 ≤ 0 := by
    have hcalc : (u.1 - a / r) ^ 2 + (u.2 - b / r) ^ 2 =
        (u.1 ^ 2 + u.2 ^ 2) - 2 * ((a * u.1 + b * u.2) / r) + (a ^ 2 + b ^ 2) / r ^ 2 := by
      field_simp [hr.ne']; ring
    rw [hcalc, heq, hr2, div_self hr.ne', div_self hpos.ne']
    linarith
  have h1 : u.1 - a / r = 0 := by nlinarith [sq_nonneg (u.1 - a / r), sq_nonneg (u.2 - b / r)]
  have h2 : u.2 - b / r = 0 := by nlinarith [sq_nonneg (u.1 - a / r), sq_nonneg (u.2 - b / r)]
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

end UnitDisk

/-! ### Linear Hamiltonians and the Lie–Poisson bracket identity -/

section LinearHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fiber-linear Hamiltonian lift `H_F(x, p) = p(F(x))` of a vector field `F : E → E` to the
continuous-dual cotangent space `E × StrongDual ℝ E`. -/
def linearHamiltonian (F : E → E) (z : E × StrongDual ℝ E) : ℝ := z.2 (F z.1)

theorem linearHamiltonian_def (F : E → E) (z : E × StrongDual ℝ E) :
    linearHamiltonian F z = z.2 (F z.1) := rfl

@[simp, grind =]
theorem linearHamiltonian_apply (F : E → E) (x : E) (p : StrongDual ℝ E) :
    linearHamiltonian F (x, p) = p (F x) := rfl

@[simp]
theorem linearHamiltonian_zero (z : E × StrongDual ℝ E) :
    linearHamiltonian (fun _ : E ↦ (0 : E)) z = 0 := by simp [linearHamiltonian]

theorem linearHamiltonian_add (F G : E → E) (z : E × StrongDual ℝ E) :
    linearHamiltonian (fun x ↦ F x + G x) z = linearHamiltonian F z + linearHamiltonian G z := by
  simp [linearHamiltonian]

theorem linearHamiltonian_sub (F G : E → E) (z : E × StrongDual ℝ E) :
    linearHamiltonian (fun x ↦ F x - G x) z = linearHamiltonian F z - linearHamiltonian G z := by
  simp [linearHamiltonian]

theorem linearHamiltonian_smul (c : ℝ) (F : E → E) (z : E × StrongDual ℝ E) :
    linearHamiltonian (fun x ↦ c • F x) z = c * linearHamiltonian F z := by
  simp [linearHamiltonian]

theorem linearHamiltonian_neg (F : E → E) (z : E × StrongDual ℝ E) :
    linearHamiltonian (fun x ↦ -F x) z = -linearHamiltonian F z := by
  simp [linearHamiltonian]

/-- Exact Fréchet derivative of `linearHamiltonian F` at `z = (x, p)`:
`dH_F(x, p)(w, β) = β(F(x)) + p(DF(x) w)`. -/
theorem hasFDerivAt_linearHamiltonian {F : E → E} {F' : E →L[ℝ] E} {z : E × StrongDual ℝ E}
    (hF : HasFDerivAt F F' z.1) :
    HasFDerivAt (linearHamiltonian F)
      ((ContinuousLinearMap.apply ℝ ℝ (F z.1)).comp
          (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)) +
        (z.2.comp F').comp (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E))) z := by
  have heval := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).hasFDerivAt (z.2, F z.1)
  have hcomp : HasFDerivAt (fun w : E × StrongDual ℝ E ↦ (w.2, F w.1))
      ((ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).prod
        (F'.comp (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)))) z :=
    hasFDerivAt_snd.prodMk (hF.comp z hasFDerivAt_fst)
  refine (heval.comp z hcomp).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨w, β⟩
  simp [add_comm]

theorem differentiableAt_linearHamiltonian {F : E → E} {z : E × StrongDual ℝ E}
    (hF : DifferentiableAt ℝ F z.1) :
    DifferentiableAt ℝ (linearHamiltonian F) z :=
  (hasFDerivAt_linearHamiltonian hF.hasFDerivAt).differentiableAt

theorem contDiffAt_linearHamiltonian {n : WithTop ℕ∞} {F : E → E} {z : E × StrongDual ℝ E}
    (hF : ContDiffAt ℝ n F z.1) :
    ContDiffAt ℝ n (linearHamiltonian F) z := by
  have heval : ContDiff ℝ n (fun q : StrongDual ℝ E × E ↦ q.1 q.2) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).contDiff
  exact heval.contDiffAt.comp z (contDiffAt_snd.prodMk (hF.comp z contDiffAt_fst))

theorem contDiff_linearHamiltonian {n : WithTop ℕ∞} {F : E → E} (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (linearHamiltonian F) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_linearHamiltonian hF.contDiffAt

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The Hamiltonian vector field of a fiber-linear Hamiltonian `H_F(x, p) = p(F(x))` with respect to
`TauCeti.strongDualCotangentSymplecticForm` is `X_{H_F}(x, p) = (F(x), -(p ∘ DF(x)))`. -/
theorem hamiltonianVectorField_linearHamiltonian {F : E → E} {z : E × StrongDual ℝ E}
    (hF : DifferentiableAt ℝ F z.1) :
    strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F) z =
      (F z.1, -(z.2.comp (fderiv ℝ F z.1))) := by
  symm
  rw [SymplecticForm.eq_hamiltonianVectorField_iff]
  intro ⟨w, β⟩
  rw [(hasFDerivAt_linearHamiltonian hF.hasFDerivAt).fderiv]
  simp

/-- **Lie–Poisson bracket identity.** For differentiable vector fields `F, G : E → E`, the
canonical Poisson bracket of their fiber-linear Hamiltonians satisfies
`{H_F, H_G}(z) = -H_{[F, G]}(z)` where `[F, G] = VectorField.lieBracket ℝ F G`. -/
theorem poissonBracket_linearHamiltonian {F G : E → E} {z : E × StrongDual ℝ E}
    (hF : DifferentiableAt ℝ F z.1) (hG : DifferentiableAt ℝ G z.1) :
    strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F) (linearHamiltonian G) z =
      -linearHamiltonian (VectorField.lieBracket ℝ F G) z := by
  rw [SymplecticForm.poissonBracket_def, hamiltonianVectorField_linearHamiltonian hF,
    hamiltonianVectorField_linearHamiltonian hG, strongDualCotangentSymplecticForm_apply]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, linearHamiltonian,
    VectorField.lieBracket, map_sub]
  ring

theorem contDiffAt_poissonBracket_linearHamiltonian {n : ℕ∞} {F G : E → E}
    {z : E × StrongDual ℝ E} (hF : ContDiffAt ℝ (n + 1) F z.1) (hG : ContDiffAt ℝ (n + 1) G z.1) :
    ContDiffAt ℝ n (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F) (linearHamiltonian G)) z := by
  have hev : (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F) (linearHamiltonian G)) =ᶠ[𝓝 z]
      fun w ↦ -linearHamiltonian (VectorField.lieBracket ℝ F G) w := by
    have hF1 : ∀ᶠ x in 𝓝 z.1, DifferentiableAt ℝ F x :=
      ((hF.of_le (by simp : (1 : WithTop ℕ∞) ≤ n + 1)).eventually (by simp)).mono
        fun _ hx ↦ hx.differentiableAt one_ne_zero
    have hG1 : ∀ᶠ x in 𝓝 z.1, DifferentiableAt ℝ G x :=
      ((hG.of_le (by simp : (1 : WithTop ℕ∞) ≤ n + 1)).eventually (by simp)).mono
        fun _ hx ↦ hx.differentiableAt one_ne_zero
    filter_upwards [continuousAt_fst.eventually (hF1.and hG1)] with w hw
    exact poissonBracket_linearHamiltonian hw.1 hw.2
  have hbr : ContDiffAt ℝ n (VectorField.lieBracket ℝ F G) z.1 :=
    ((hG.fderiv_right le_rfl).clm_apply (hF.of_le (by simp))).sub
      ((hF.fderiv_right le_rfl).clm_apply (hG.of_le (by simp)))
  exact (contDiffAt_linearHamiltonian hbr).neg.congr_of_eventuallyEq hev

theorem contDiff_poissonBracket_linearHamiltonian {n : ℕ∞} {F G : E → E}
    (hF : ContDiff ℝ (n + 1) F) (hG : ContDiff ℝ (n + 1) G) :
    ContDiff ℝ n (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F) (linearHamiltonian G)) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_poissonBracket_linearHamiltonian hF.contDiffAt hG.contDiffAt

end FiniteDimensional

end LinearHamiltonian

/-! ### Disk control Hamiltonian, maximized Hamiltonian, and singular locus -/

section DiskHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The control-affine pseudo-Hamiltonian
`H(z, u) = H_0(z) + u₁ H_1(z) + u₂ H_2(z) + p⁰` for control `u = (u₁, u₂)`. -/
def diskControlHamiltonian (F₀ F₁ F₂ : E → E) (p0 : ℝ) (z : E × StrongDual ℝ E)
    (u : ℝ × ℝ) : ℝ :=
  linearHamiltonian F₀ z + u.1 * linearHamiltonian F₁ z + u.2 * linearHamiltonian F₂ z + p0

theorem diskControlHamiltonian_def (F₀ F₁ F₂ : E → E) (p0 : ℝ) (z : E × StrongDual ℝ E)
    (u : ℝ × ℝ) :
    diskControlHamiltonian F₀ F₁ F₂ p0 z u =
      linearHamiltonian F₀ z + u.1 * linearHamiltonian F₁ z + u.2 * linearHamiltonian F₂ z + p0 :=
  rfl

@[simp, grind =]
theorem diskControlHamiltonian_apply (F₀ F₁ F₂ : E → E) (p0 : ℝ) (z : E × StrongDual ℝ E)
    (u₁ u₂ : ℝ) :
    diskControlHamiltonian F₀ F₁ F₂ p0 z (u₁, u₂) =
      linearHamiltonian F₀ z + u₁ * linearHamiltonian F₁ z + u₂ * linearHamiltonian F₂ z + p0 :=
  rfl

/-- The maximized Hamiltonian over the unit Euclidean 2-disk:
`H^{max}(z) = H_0(z) + √(H_1(z)² + H_2(z)²) + p⁰`. -/
def diskMaxHamiltonian (F₀ F₁ F₂ : E → E) (p0 : ℝ) (z : E × StrongDual ℝ E) : ℝ :=
  linearHamiltonian F₀ z +
    Real.sqrt ((linearHamiltonian F₁ z) ^ 2 + (linearHamiltonian F₂ z) ^ 2) + p0

theorem diskMaxHamiltonian_def (F₀ F₁ F₂ : E → E) (p0 : ℝ) (z : E × StrongDual ℝ E) :
    diskMaxHamiltonian F₀ F₁ F₂ p0 z =
      linearHamiltonian F₀ z +
        Real.sqrt ((linearHamiltonian F₁ z) ^ 2 + (linearHamiltonian F₂ z) ^ 2) + p0 :=
  rfl

/-- The singular (switching) locus `Σ = {z | H₁(z) = 0 ∧ H₂(z) = 0}` where the disk switching
function vanishes. -/
def diskSingularLocus (F₁ F₂ : E → E) : Set (E × StrongDual ℝ E) :=
  {z | linearHamiltonian F₁ z = 0 ∧ linearHamiltonian F₂ z = 0}

theorem diskSingularLocus_def (F₁ F₂ : E → E) :
    diskSingularLocus F₁ F₂ = {z | linearHamiltonian F₁ z = 0 ∧ linearHamiltonian F₂ z = 0} := rfl

@[simp, grind =]
theorem mem_diskSingularLocus_iff (F₁ F₂ : E → E) (z : E × StrongDual ℝ E) :
    z ∈ diskSingularLocus F₁ F₂ ↔ linearHamiltonian F₁ z = 0 ∧ linearHamiltonian F₂ z = 0 :=
  Iff.rfl

theorem isClosed_diskSingularLocus {F₁ F₂ : E → E} (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) :
    IsClosed (diskSingularLocus F₁ F₂) := by
  have hc₁ := (contDiff_linearHamiltonian (n := 0) (contDiff_zero.mpr hF₁)).continuous
  have hc₂ := (contDiff_linearHamiltonian (n := 0) (contDiff_zero.mpr hF₂)).continuous
  exact (isClosed_eq hc₁ continuous_const).inter (isClosed_eq hc₂ continuous_const)

theorem isOpen_compl_diskSingularLocus {F₁ F₂ : E → E} (hF₁ : Continuous F₁)
    (hF₂ : Continuous F₂) :
    IsOpen (diskSingularLocus F₁ F₂)ᶜ :=
  (isClosed_diskSingularLocus hF₁ hF₂).isOpen_compl

/-- Upper bound `H(z, u) ≤ H^{max}(z)` for every control `u ∈ unitDisk2D`. -/
theorem diskControlHamiltonian_le_diskMaxHamiltonian (F₀ F₁ F₂ : E → E) (p0 : ℝ)
    (z : E × StrongDual ℝ E) {u : ℝ × ℝ} (hu : u ∈ unitDisk2D) :
    diskControlHamiltonian F₀ F₁ F₂ p0 z u ≤ diskMaxHamiltonian F₀ F₁ F₂ p0 z := by
  have h := linear_pair_le_sqrt_of_mem_unitDisk2D
    (linearHamiltonian F₁ z) (linearHamiltonian F₂ z) hu
  simp only [diskControlHamiltonian_def, diskMaxHamiltonian_def]
  linarith

/-- The maximizer `diskMaximizer (H₁ z) (H₂ z)` achieves `H^{max}(z)`. -/
theorem diskControlHamiltonian_diskMaximizer (F₀ F₁ F₂ : E → E) (p0 : ℝ)
    (z : E × StrongDual ℝ E) :
    diskControlHamiltonian F₀ F₁ F₂ p0 z
        (diskMaximizer (linearHamiltonian F₁ z) (linearHamiltonian F₂ z)) =
      diskMaxHamiltonian F₀ F₁ F₂ p0 z := by
  have h := linear_pair_diskMaximizer (linearHamiltonian F₁ z) (linearHamiltonian F₂ z)
  simp only [diskControlHamiltonian_def, diskMaxHamiltonian_def]
  linarith

/-- `diskMaximizer (H₁ z) (H₂ z)` maximizes `u ↦ H(z, u)` over `unitDisk2D`. -/
theorem isMaxOn_diskControlHamiltonian_unitDisk2D (F₀ F₁ F₂ : E → E) (p0 : ℝ)
    (z : E × StrongDual ℝ E) :
    IsMaxOn (diskControlHamiltonian F₀ F₁ F₂ p0 z) unitDisk2D
      (diskMaximizer (linearHamiltonian F₁ z) (linearHamiltonian F₂ z)) := by
  intro u hu
  change diskControlHamiltonian F₀ F₁ F₂ p0 z u ≤
    diskControlHamiltonian F₀ F₁ F₂ p0 z
      (diskMaximizer (linearHamiltonian F₁ z) (linearHamiltonian F₂ z))
  rw [diskControlHamiltonian_diskMaximizer]
  exact diskControlHamiltonian_le_diskMaxHamiltonian F₀ F₁ F₂ p0 z hu

/-- Away from the singular locus `Σ`, `H(z, u) = H^{max}(z)` for `u ∈ unitDisk2D` if and only if
`u = diskMaximizer (H₁ z) (H₂ z)`. -/
theorem diskControlHamiltonian_eq_diskMaxHamiltonian_iff {F₀ F₁ F₂ : E → E} {p0 : ℝ}
    {z : E × StrongDual ℝ E} (hz : z ∉ diskSingularLocus F₁ F₂)
    {u : ℝ × ℝ} (hu : u ∈ unitDisk2D) :
    diskControlHamiltonian F₀ F₁ F₂ p0 z u = diskMaxHamiltonian F₀ F₁ F₂ p0 z ↔
      u = diskMaximizer (linearHamiltonian F₁ z) (linearHamiltonian F₂ z) := by
  constructor
  · intro heq
    have hab : linearHamiltonian F₁ z ≠ 0 ∨ linearHamiltonian F₂ z ≠ 0 := by
      rw [mem_diskSingularLocus_iff] at hz; tauto
    refine eq_diskMaximizer_of_linear_pair_eq_sqrt hab hu ?_
    simp only [diskControlHamiltonian_def, diskMaxHamiltonian_def] at heq
    linarith
  · rintro rfl
    exact diskControlHamiltonian_diskMaximizer F₀ F₁ F₂ p0 z

/-- Away from `Σ`, the maximized Hamiltonian `H^{max}` is `C^n` whenever `F₀, F₁, F₂` are `C^n`. -/
theorem contDiffAt_diskMaxHamiltonian_of_notMem {n : WithTop ℕ∞} {F₀ F₁ F₂ : E → E} {p0 : ℝ}
    {z : E × StrongDual ℝ E} (hz : z ∉ diskSingularLocus F₁ F₂)
    (hF₀ : ContDiffAt ℝ n F₀ z.1) (hF₁ : ContDiffAt ℝ n F₁ z.1) (hF₂ : ContDiffAt ℝ n F₂ z.1) :
    ContDiffAt ℝ n (diskMaxHamiltonian F₀ F₁ F₂ p0) z := by
  have hpos : (linearHamiltonian F₁ z) ^ 2 + (linearHamiltonian F₂ z) ^ 2 ≠ 0 := fun h0 ↦
    hz ⟨by nlinarith [sq_nonneg (linearHamiltonian F₁ z), sq_nonneg (linearHamiltonian F₂ z)],
      by nlinarith [sq_nonneg (linearHamiltonian F₁ z), sq_nonneg (linearHamiltonian F₂ z)]⟩
  have hsq : ContDiffAt ℝ n
      (fun w ↦ (linearHamiltonian F₁ w) ^ 2 + (linearHamiltonian F₂ w) ^ 2) z :=
    ((contDiffAt_linearHamiltonian hF₁).pow 2).add ((contDiffAt_linearHamiltonian hF₂).pow 2)
  exact ((contDiffAt_linearHamiltonian hF₀).add (hsq.sqrt hpos)).add contDiffAt_const

theorem differentiableAt_diskMaxHamiltonian_of_notMem {F₀ F₁ F₂ : E → E} {p0 : ℝ}
    {z : E × StrongDual ℝ E} (hz : z ∉ diskSingularLocus F₁ F₂)
    (hF₀ : DifferentiableAt ℝ F₀ z.1) (hF₁ : DifferentiableAt ℝ F₁ z.1)
    (hF₂ : DifferentiableAt ℝ F₂ z.1) :
    DifferentiableAt ℝ (diskMaxHamiltonian F₀ F₁ F₂ p0) z := by
  have hpos : (linearHamiltonian F₁ z) ^ 2 + (linearHamiltonian F₂ z) ^ 2 ≠ 0 := fun h0 ↦
    hz ⟨by nlinarith [sq_nonneg (linearHamiltonian F₁ z), sq_nonneg (linearHamiltonian F₂ z)],
      by nlinarith [sq_nonneg (linearHamiltonian F₁ z), sq_nonneg (linearHamiltonian F₂ z)]⟩
  have hsq : DifferentiableAt ℝ
      (fun w ↦ (linearHamiltonian F₁ w) ^ 2 + (linearHamiltonian F₂ w) ^ 2) z :=
    ((differentiableAt_linearHamiltonian hF₁).pow 2).add
      ((differentiableAt_linearHamiltonian hF₂).pow 2)
  exact ((differentiableAt_linearHamiltonian hF₀).add (hsq.sqrt hpos)).add
    (differentiableAt_const p0)

/-- Exact Fréchet derivative of `diskMaxHamiltonian` away from the singular locus `Σ`. -/
theorem hasFDerivAt_diskMaxHamiltonian_of_notMem {F₀ F₁ F₂ : E → E} {p0 : ℝ}
    {z : E × StrongDual ℝ E} (hz : z ∉ diskSingularLocus F₁ F₂)
    (hF₀ : DifferentiableAt ℝ F₀ z.1) (hF₁ : DifferentiableAt ℝ F₁ z.1)
    (hF₂ : DifferentiableAt ℝ F₂ z.1) :
    HasFDerivAt (diskMaxHamiltonian F₀ F₁ F₂ p0)
      (fderiv ℝ (linearHamiltonian F₀) z +
        (diskMaximizer (linearHamiltonian F₁ z) (linearHamiltonian F₂ z)).1 •
          fderiv ℝ (linearHamiltonian F₁) z +
        (diskMaximizer (linearHamiltonian F₁ z) (linearHamiltonian F₂ z)).2 •
          fderiv ℝ (linearHamiltonian F₂) z) z := by
  have hpos : 0 < (linearHamiltonian F₁ z) ^ 2 + (linearHamiltonian F₂ z) ^ 2 := by
    have hab : linearHamiltonian F₁ z ≠ 0 ∨ linearHamiltonian F₂ z ≠ 0 := by
      rw [mem_diskSingularLocus_iff] at hz; tauto
    rcases hab with h1 | h2 <;> positivity
  set r := Real.sqrt ((linearHamiltonian F₁ z) ^ 2 + (linearHamiltonian F₂ z) ^ 2)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hd0 := (differentiableAt_linearHamiltonian hF₀).hasFDerivAt
  have hd1 := (differentiableAt_linearHamiltonian hF₁).hasFDerivAt
  have hd2 := (differentiableAt_linearHamiltonian hF₂).hasFDerivAt
  have hsq : HasFDerivAt
      (fun w ↦ (linearHamiltonian F₁ w) ^ 2 + (linearHamiltonian F₂ w) ^ 2)
      ((2 * linearHamiltonian F₁ z) • fderiv ℝ (linearHamiltonian F₁) z +
        (2 * linearHamiltonian F₂ z) • fderiv ℝ (linearHamiltonian F₂) z) z := by
    refine ((hd1.pow 2).add (hd2.pow 2)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hsqrt : HasFDerivAt
      (fun w ↦ Real.sqrt ((linearHamiltonian F₁ w) ^ 2 + (linearHamiltonian F₂ w) ^ 2))
      ((1 / (2 * r)) •
        ((2 * linearHamiltonian F₁ z) • fderiv ℝ (linearHamiltonian F₁) z +
          (2 * linearHamiltonian F₂ z) • fderiv ℝ (linearHamiltonian F₂) z)) z := by
    simpa [r, one_div] using hsq.sqrt hpos.ne'
  have htot : HasFDerivAt (diskMaxHamiltonian F₀ F₁ F₂ p0) _ z :=
    (hd0.add hsqrt).add (hasFDerivAt_const p0 z)
  refine htot.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, smul_apply, smul_eq_mul, add_zero, diskMaximizer_fst, diskMaximizer_snd]
  field_simp [hr]
  ring

private lemma not_differentiableAt_abs_zero_aux : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
  intro hd
  have hpos : HasDerivWithinAt (fun t : ℝ ↦ |t|) 1 (Set.Ioi 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun _ ht ↦ abs_of_pos ht) (by simp)
  have hneg : HasDerivWithinAt (fun t : ℝ ↦ |t|) (-1) (Set.Iio 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt.congr (fun _ ht ↦ abs_of_neg ht) (by simp)
  have h1 := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hpos
  have h2 := (uniqueDiffWithinAt_Iio (0 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hneg
  linarith

/-- **Nondifferentiability on `Σ`.** At any point `z ∈ Σ` where `F₁(z.1) ≠ 0` or `F₂(z.1) ≠ 0`,
the maximized Hamiltonian `H^{max}` is not Fréchet differentiable. -/
theorem not_differentiableAt_diskMaxHamiltonian_of_mem {F₀ F₁ F₂ : E → E} {p0 : ℝ}
    {z : E × StrongDual ℝ E} (hz : z ∈ diskSingularLocus F₁ F₂)
    (hF₀ : DifferentiableAt ℝ F₀ z.1)
    (hne : F₁ z.1 ≠ 0 ∨ F₂ z.1 ≠ 0) :
    ¬ DifferentiableAt ℝ (diskMaxHamiltonian F₀ F₁ F₂ p0) z := by
  intro hdiff
  have hz1 : z.2 (F₁ z.1) = 0 := hz.1
  have hz2 : z.2 (F₂ z.1) = 0 := hz.2
  have hg_diff : DifferentiableAt ℝ
      (fun w : E × StrongDual ℝ E ↦
        Real.sqrt ((linearHamiltonian F₁ w) ^ 2 + (linearHamiltonian F₂ w) ^ 2)) z := by
    have hsub : DifferentiableAt ℝ
        (fun w ↦ diskMaxHamiltonian F₀ F₁ F₂ p0 w - linearHamiltonian F₀ w - p0) z :=
      (hdiff.sub (differentiableAt_linearHamiltonian hF₀)).sub (differentiableAt_const p0)
    refine hsub.congr_of_eventuallyEq (.of_forall fun w ↦ ?_)
    dsimp only [diskMaxHamiltonian]
    ring
  obtain ⟨β, hβ⟩ : ∃ β : StrongDual ℝ E, β (F₁ z.1) ≠ 0 ∨ β (F₂ z.1) ≠ 0 := by
    rcases hne with h1 | h2
    · obtain ⟨β, hβ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) h1
      exact ⟨β, Or.inl hβ⟩
    · obtain ⟨β, hβ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) h2
      exact ⟨β, Or.inr hβ⟩
  set c := Real.sqrt (β (F₁ z.1) ^ 2 + β (F₂ z.1) ^ 2)
  have hc : 0 < c := by
    apply Real.sqrt_pos.mpr
    rcases hβ with h1 | h2 <;> positivity
  let γ : ℝ → E × StrongDual ℝ E := fun t ↦ (z.1, z.2 + t • β)
  have hγ0 : γ 0 = z := by simp [γ]
  have hγ : DifferentiableAt ℝ γ 0 :=
    (differentiableAt_const z.1).prodMk
      ((differentiableAt_const z.2).add (differentiableAt_id.smul_const β))
  have hcomp : DifferentiableAt ℝ
      ((fun w : E × StrongDual ℝ E ↦
        Real.sqrt ((linearHamiltonian F₁ w) ^ 2 + (linearHamiltonian F₂ w) ^ 2)) ∘ γ) 0 :=
    DifferentiableAt.comp (0 : ℝ) (hγ0.symm ▸ hg_diff) hγ
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ c * |t|) 0 := by
    refine hcomp.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_apply, γ]
    have h1 : linearHamiltonian F₁ (z.1, z.2 + t • β) = t * β (F₁ z.1) := by
      simp [linearHamiltonian, hz1]
    have h2 : linearHamiltonian F₂ (z.1, z.2 + t • β) = t * β (F₂ z.1) := by
      simp [linearHamiltonian, hz2]
    rw [h1, h2]
    have hfac : (t * β (F₁ z.1)) ^ 2 + (t * β (F₂ z.1)) ^ 2 =
        t ^ 2 * (β (F₁ z.1) ^ 2 + β (F₂ z.1) ^ 2) := by ring
    rw [hfac, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, mul_comm]
  have habs : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
    refine (hline.const_mul c⁻¹).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  exact not_differentiableAt_abs_zero_aux habs

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The controlled extremal Hamiltonian vector field
`X_{H_0}(z) + u₁ X_{H_1}(z) + u₂ X_{H_2}(z)` for control `u = (u₁, u₂)`. -/
def diskExtremalField (F₀ F₁ F₂ : E → E) (z : E × StrongDual ℝ E) (u : ℝ × ℝ) :
    E × StrongDual ℝ E :=
  strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₀) z +
    u.1 • strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₁) z +
    u.2 • strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₂) z

theorem diskExtremalField_def (F₀ F₁ F₂ : E → E) (z : E × StrongDual ℝ E) (u : ℝ × ℝ) :
    diskExtremalField F₀ F₁ F₂ z u =
      strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₀) z +
        u.1 • strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₁) z +
        u.2 • strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₂) z :=
  rfl

@[simp, grind =]
theorem diskExtremalField_apply (F₀ F₁ F₂ : E → E) (z : E × StrongDual ℝ E) (u₁ u₂ : ℝ) :
    diskExtremalField F₀ F₁ F₂ z (u₁, u₂) =
      strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₀) z +
        u₁ • strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₁) z +
        u₂ • strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₂) z :=
  rfl

/-- Away from the singular locus `Σ`, the Hamiltonian vector field of `diskMaxHamiltonian`
equals `X_{H_0}(z) + (H₁(z)/r) • X_{H_1}(z) + (H₂(z)/r) • X_{H_2}(z)`. -/
theorem hamiltonianVectorField_diskMaxHamiltonian_of_notMem {F₀ F₁ F₂ : E → E} {p0 : ℝ}
    {z : E × StrongDual ℝ E} (hz : z ∉ diskSingularLocus F₁ F₂)
    (hF₀ : DifferentiableAt ℝ F₀ z.1) (hF₁ : DifferentiableAt ℝ F₁ z.1)
    (hF₂ : DifferentiableAt ℝ F₂ z.1) :
    strongDualCotangentSymplecticForm.hamiltonianVectorField (diskMaxHamiltonian F₀ F₁ F₂ p0) z =
      diskExtremalField F₀ F₁ F₂ z
        (diskMaximizer (linearHamiltonian F₁ z) (linearHamiltonian F₂ z)) := by
  symm
  rw [SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  rw [(hasFDerivAt_diskMaxHamiltonian_of_notMem hz hF₀ hF₁ hF₂).fderiv]
  simp only [diskExtremalField_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    SymplecticForm.apply_hamiltonianVectorField, add_apply, smul_apply]

/-- **No continuous extension of `X_{H^{max}}` across `Σ`.** At any point `z ∈ Σ` where
`F₁(z.1) ≠ 0` or `F₂(z.1) ≠ 0` and `F₀, F₁, F₂` are `C¹` near `z.1`, the Hamiltonian vector
field of `diskMaxHamiltonian` has no limit along `𝓝[Σᶜ] z`. -/
theorem not_tendsto_hamiltonianVectorField_diskMaxHamiltonian_of_mem {F₀ F₁ F₂ : E → E} {p0 : ℝ}
    {z : E × StrongDual ℝ E} (hz : z ∈ diskSingularLocus F₁ F₂)
    (hF₀ : ContDiffAt ℝ 1 F₀ z.1) (hF₁ : ContDiffAt ℝ 1 F₁ z.1) (hF₂ : ContDiffAt ℝ 1 F₂ z.1)
    (hne : F₁ z.1 ≠ 0 ∨ F₂ z.1 ≠ 0) (L : E × StrongDual ℝ E) :
    ¬ Tendsto
        (strongDualCotangentSymplecticForm.hamiltonianVectorField (diskMaxHamiltonian F₀ F₁ F₂ p0))
        (𝓝[(diskSingularLocus F₁ F₂)ᶜ] z) (𝓝 L) := by
  intro hL
  obtain ⟨β, hβ⟩ : ∃ β : StrongDual ℝ E, β (F₁ z.1) ≠ 0 ∨ β (F₂ z.1) ≠ 0 := by
    rcases hne with h1 | h2
    · obtain ⟨β, hβ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) h1
      exact ⟨β, Or.inl hβ⟩
    · obtain ⟨β, hβ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) h2
      exact ⟨β, Or.inr hβ⟩
  set a := β (F₁ z.1)
  set b := β (F₂ z.1)
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2) := by
    apply Real.sqrt_pos.mpr
    rcases hβ with h1 | h2 <;> positivity
  have hdiff₀ : DifferentiableAt ℝ F₀ z.1 := hF₀.differentiableAt one_ne_zero
  have hdiff₁ : DifferentiableAt ℝ F₁ z.1 := hF₁.differentiableAt one_ne_zero
  have hdiff₂ : DifferentiableAt ℝ F₂ z.1 := hF₂.differentiableAt one_ne_zero
  have hz1 : z.2 (F₁ z.1) = 0 := hz.1
  have hz2 : z.2 (F₂ z.1) = 0 := hz.2
  let γ : ℝ → E × StrongDual ℝ E := fun t ↦ (z.1, z.2 + t • β)
  have hγ0 : γ 0 = z := by simp [γ]
  have hγ_cont : Continuous γ :=
    continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
  let u_neg : ℝ × ℝ := (-(diskMaximizer a b).1, -(diskMaximizer a b).2)
  have hval : ∀ t : ℝ, t ≠ 0 →
      γ t ∉ diskSingularLocus F₁ F₂ ∧
      strongDualCotangentSymplecticForm.hamiltonianVectorField (diskMaxHamiltonian F₀ F₁ F₂ p0)
        (γ t) =
        diskExtremalField F₀ F₁ F₂ (γ t) (if 0 < t then diskMaximizer a b else u_neg) := by
    intro t ht
    have h1 : linearHamiltonian F₁ (γ t) = t * a := by simp [γ, linearHamiltonian, hz1, a]
    have h2 : linearHamiltonian F₂ (γ t) = t * b := by simp [γ, linearHamiltonian, hz2, b]
    have hnot : γ t ∉ diskSingularLocus F₁ F₂ := by
      rw [mem_diskSingularLocus_iff, h1, h2]
      rintro ⟨ha0, hb0⟩
      rcases hβ with h1' | h2'
      · exact h1' ((mul_eq_zero.mp ha0).resolve_left ht)
      · exact h2' ((mul_eq_zero.mp hb0).resolve_left ht)
    refine ⟨hnot, ?_⟩
    rw [hamiltonianVectorField_diskMaxHamiltonian_of_notMem hnot hdiff₀ hdiff₁ hdiff₂]
    congr 1
    rw [h1, h2]
    have hfac : (t * a) ^ 2 + (t * b) ^ 2 = t ^ 2 * (a ^ 2 + b ^ 2) := by ring
    have hsqrt : Real.sqrt ((t * a) ^ 2 + (t * b) ^ 2) = |t| * Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [hfac, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
    split_ifs with hpos
    · ext <;> simp [diskMaximizer, hsqrt, abs_of_pos hpos, mul_div_mul_left _ _ hpos.ne']
    · have hneg : t < 0 := lt_of_le_of_ne (not_lt.mp hpos) ht
      ext <;> simp [u_neg, diskMaximizer, hsqrt, abs_of_neg hneg, neg_mul, div_neg,
        mul_div_mul_left _ _ hneg.ne]
  have hcont_field : ∀ u : ℝ × ℝ, Continuous (fun t : ℝ ↦ diskExtremalField F₀ F₁ F₂ (γ t) u) := by
    intro u
    have hX : ∀ F : E → E, DifferentiableAt ℝ F z.1 →
        Continuous (fun t : ℝ ↦
          strongDualCotangentSymplecticForm.hamiltonianVectorField
            (linearHamiltonian F) (γ t)) := by
      intro F hF
      have heq : (fun t : ℝ ↦
            strongDualCotangentSymplecticForm.hamiltonianVectorField
              (linearHamiltonian F) (γ t)) =
          fun t : ℝ ↦ (F z.1, -((z.2 + t • β).comp (fderiv ℝ F z.1))) := by
        funext t; exact hamiltonianVectorField_linearHamiltonian hF
      rw [heq]
      have hcomp : Continuous (fun p : StrongDual ℝ E ↦ -(p.comp (fderiv ℝ F z.1))) :=
        ((ContinuousLinearMap.compL ℝ E E ℝ).flip (fderiv ℝ F z.1)).continuous.neg
      exact continuous_const.prodMk
        (hcomp.comp (continuous_const.add (continuous_id.smul continuous_const)))
    change Continuous (fun t ↦
      strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₀) (γ t) +
        u.1 • strongDualCotangentSymplecticForm.hamiltonianVectorField
          (linearHamiltonian F₁) (γ t) +
        u.2 • strongDualCotangentSymplecticForm.hamiltonianVectorField
          (linearHamiltonian F₂) (γ t))
    exact ((hX F₀ hdiff₀).add ((hX F₁ hdiff₁).const_smul u.1)).add
      ((hX F₂ hdiff₂).const_smul u.2)
  have hpos_tend : Tendsto γ (𝓝[>] 0) (𝓝[(diskSingularLocus F₁ F₂)ᶜ] z) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [← hγ0]; exact (hγ_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht; exact (hval t (ne_of_gt ht)).1
  have hneg_tend : Tendsto γ (𝓝[<] 0) (𝓝[(diskSingularLocus F₁ F₂)ᶜ] z) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [← hγ0]; exact (hγ_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht; exact (hval t (ne_of_lt ht)).1
  have hL_pos : L = diskExtremalField F₀ F₁ F₂ z (diskMaximizer a b) := by
    have h2 : Tendsto (fun t ↦ diskExtremalField F₀ F₁ F₂ (γ t) (diskMaximizer a b)) (𝓝[>] 0)
        (𝓝 (diskExtremalField F₀ F₁ F₂ z (diskMaximizer a b))) := by
      rw [← hγ0]
      exact ((hcont_field (diskMaximizer a b)).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have h1' : Tendsto (fun t ↦ diskExtremalField F₀ F₁ F₂ (γ t) (diskMaximizer a b))
        (𝓝[>] 0) (𝓝 L) := by
      refine (hL.comp hpos_tend).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      change strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ t) = _
      rw [(hval t ht.ne').2]
      simp [ht]
    exact tendsto_nhds_unique h1' h2
  have hL_neg : L = diskExtremalField F₀ F₁ F₂ z u_neg := by
    have h2 : Tendsto (fun t ↦ diskExtremalField F₀ F₁ F₂ (γ t) u_neg) (𝓝[<] 0)
        (𝓝 (diskExtremalField F₀ F₁ F₂ z u_neg)) := by
      rw [← hγ0]
      exact ((hcont_field u_neg).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have h1' : Tendsto (fun t ↦ diskExtremalField F₀ F₁ F₂ (γ t) u_neg) (𝓝[<] 0) (𝓝 L) := by
      refine (hL.comp hneg_tend).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      change strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ t) = _
      rw [(hval t ht.ne).2]
      simp [not_lt.mpr ht.le]
    exact tendsto_nhds_unique h1' h2
  have heq : (diskExtremalField F₀ F₁ F₂ z (diskMaximizer a b)).1 =
      (diskExtremalField F₀ F₁ F₂ z u_neg).1 :=
    congrArg Prod.fst (hL_pos.symm.trans hL_neg)
  simp only [diskExtremalField_def, Prod.fst_add, Prod.smul_fst,
    hamiltonianVectorField_linearHamiltonian hdiff₀,
    hamiltonianVectorField_linearHamiltonian hdiff₁,
    hamiltonianVectorField_linearHamiltonian hdiff₂, u_neg] at heq
  have hβeq := congrArg (fun v : E ↦ β v) heq
  simp only [map_add, map_smul, smul_eq_mul, neg_mul] at hβeq
  have hlin := linear_pair_diskMaximizer a b
  linarith

/-! ### Three-way partition of the singular locus `Σ = Σ₋ ⊔ Σ₊ ⊔ Σ₀` -/

/-- The hyperbolic singular stratum `Σ₋ = {z ∈ Σ | H₁₂(z)² < H₀₁(z)² + H₀₂(z)²}`. -/
def diskHyperbolicLocus (F₀ F₁ F₂ : E → E) : Set (E × StrongDual ℝ E) :=
  {z | z ∈ diskSingularLocus F₁ F₂ ∧
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2 <
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2}

/-- The elliptic singular stratum `Σ₊ = {z ∈ Σ | H₁₂(z)² > H₀₁(z)² + H₀₂(z)²}`. -/
def diskEllipticLocus (F₀ F₁ F₂ : E → E) : Set (E × StrongDual ℝ E) :=
  {z | z ∈ diskSingularLocus F₁ F₂ ∧
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2 <
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2}

/-- The parabolic singular stratum `Σ₀ = {z ∈ Σ | H₁₂(z)² = H₀₁(z)² + H₀₂(z)²}`. -/
def diskParabolicLocus (F₀ F₁ F₂ : E → E) : Set (E × StrongDual ℝ E) :=
  {z | z ∈ diskSingularLocus F₁ F₂ ∧
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2 =
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2}

@[simp, grind =]
theorem mem_diskHyperbolicLocus_iff (F₀ F₁ F₂ : E → E) (z : E × StrongDual ℝ E) :
    z ∈ diskHyperbolicLocus F₀ F₁ F₂ ↔
      z ∈ diskSingularLocus F₁ F₂ ∧
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2 <
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2 :=
  Iff.rfl

@[simp, grind =]
theorem mem_diskEllipticLocus_iff (F₀ F₁ F₂ : E → E) (z : E × StrongDual ℝ E) :
    z ∈ diskEllipticLocus F₀ F₁ F₂ ↔
      z ∈ diskSingularLocus F₁ F₂ ∧
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2 <
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2 :=
  Iff.rfl

@[simp, grind =]
theorem mem_diskParabolicLocus_iff (F₀ F₁ F₂ : E → E) (z : E × StrongDual ℝ E) :
    z ∈ diskParabolicLocus F₀ F₁ F₂ ↔
      z ∈ diskSingularLocus F₁ F₂ ∧
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2 =
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2 :=
  Iff.rfl

theorem disjoint_diskHyperbolicLocus_diskEllipticLocus (F₀ F₁ F₂ : E → E) :
    Disjoint (diskHyperbolicLocus F₀ F₁ F₂) (diskEllipticLocus F₀ F₁ F₂) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.2

theorem disjoint_diskHyperbolicLocus_diskParabolicLocus (F₀ F₁ F₂ : E → E) :
    Disjoint (diskHyperbolicLocus F₀ F₁ F₂) (diskParabolicLocus F₀ F₁ F₂) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ ne_of_lt h1.2 h2.2

theorem disjoint_diskEllipticLocus_diskParabolicLocus (F₀ F₁ F₂ : E → E) :
    Disjoint (diskEllipticLocus F₀ F₁ F₂) (diskParabolicLocus F₀ F₁ F₂) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ ne_of_gt h1.2 h2.2

/-- The singular locus partitions into the disjoint union `Σ = Σ₋ ∪ Σ₊ ∪ Σ₀`. -/
theorem diskSingularLocus_eq_union (F₀ F₁ F₂ : E → E) :
    diskSingularLocus F₁ F₂ =
      diskHyperbolicLocus F₀ F₁ F₂ ∪ diskEllipticLocus F₀ F₁ F₂ ∪ diskParabolicLocus F₀ F₁ F₂ := by
  ext z
  simp only [Set.mem_union, mem_diskHyperbolicLocus_iff, mem_diskEllipticLocus_iff,
    mem_diskParabolicLocus_iff]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · rcases lt_trichotomy
      ((strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2)
      ((strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
       (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2) with h | h | h
    · exact Or.inl (Or.inl ⟨hz, h⟩)
    · exact Or.inr ⟨hz, h⟩
    · exact Or.inl (Or.inr ⟨hz, h⟩)
  · rintro ((h | h) | h) <;> exact h.1

/-! ### Incoming and outgoing switching controls on the hyperbolic region -/

/-- Signed limit control formula `(s a c - b h, s b c + a h) / (a² + b²)` with
`c = √(a² + b² - h²)` used for incoming (`s = 1`) and outgoing (`s = -1`) trajectories at `Σ₋`. -/
def diskLimitControl (s a b h : ℝ) : ℝ × ℝ :=
  let c := Real.sqrt (a ^ 2 + b ^ 2 - h ^ 2)
  ((s * a * c - b * h) / (a ^ 2 + b ^ 2), (s * b * c + a * h) / (a ^ 2 + b ^ 2))

private lemma diskLimitControl_spec {s a b h : ℝ} (hs : s ^ 2 = 1) (hhyp : h ^ 2 < a ^ 2 + b ^ 2) :
    let u := diskLimitControl s a b h
    u.1 ^ 2 + u.2 ^ 2 = 1 ∧
      a * u.2 - b * u.1 = h ∧
      -(a * u.1 + b * u.2) = -s * Real.sqrt (a ^ 2 + b ^ 2 - h ^ 2) := by
  dsimp only [diskLimitControl]
  set c := Real.sqrt (a ^ 2 + b ^ 2 - h ^ 2)
  have hden : a ^ 2 + b ^ 2 ≠ 0 := (lt_of_le_of_lt (sq_nonneg h) hhyp).ne'
  have hc2 : c ^ 2 = a ^ 2 + b ^ 2 - h ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hden]
    calc (s * a * c - b * h) ^ 2 + (s * c * b + a * h) ^ 2
        = (a ^ 2 + b ^ 2) * (s ^ 2 * c ^ 2 + h ^ 2) := by ring
      _ = (a ^ 2 + b ^ 2) ^ 2 := by rw [hs, hc2]; ring
  · field_simp [hden]; ring
  · field_simp [hden]; ring

private lemma contDiffAt_diskLimitControl {n : ℕ∞} {F₀ F₁ F₂ : E → E} {z : E × StrongDual ℝ E}
    (s : ℝ) (hF₀ : ContDiffAt ℝ (n + 1) F₀ z.1) (hF₁ : ContDiffAt ℝ (n + 1) F₁ z.1)
    (hF₂ : ContDiffAt ℝ (n + 1) F₂ z.1)
    (hhyp : (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2 <
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2) :
    ContDiffAt ℝ n (fun w ↦ diskLimitControl s
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) w)
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) w)
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) w)) z := by
  have ha := contDiffAt_poissonBracket_linearHamiltonian hF₀ hF₁
  have hb := contDiffAt_poissonBracket_linearHamiltonian hF₀ hF₂
  have hh := contDiffAt_poissonBracket_linearHamiltonian hF₁ hF₂
  have hden : (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2 ≠ 0 :=
    (lt_of_le_of_lt (sq_nonneg _) hhyp).ne'
  have hrad : (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2 -
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2 ≠ 0 := by linarith
  have hc := ContDiffAt.sqrt (((ha.pow 2).add (hb.pow 2)).sub (hh.pow 2)) hrad
  have hsum := (ha.pow 2).add (hb.pow 2)
  exact ((((contDiffAt_const.mul ha).mul hc).sub (hb.mul hh)).div hsum hden).prodMk
    ((((contDiffAt_const.mul hb).mul hc).add (ha.mul hh)).div hsum hden)

/-- The incoming limit control `u_-(z) ∈ S¹` on the hyperbolic region `H₁₂² < H₀₁² + H₀₂²`:
`u_- = ((a c - b h) / (a² + b²), (b c + a h) / (a² + b²))`, where `a = H₀₁(z)`, `b = H₀₂(z)`,
`h = H₁₂(z)`, and `c = √(a² + b² - h²)`. -/
def diskIncomingControl (F₀ F₁ F₂ : E → E) (z : E × StrongDual ℝ E) : ℝ × ℝ :=
  diskLimitControl 1
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₁) z)
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₂) z)
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₁) (linearHamiltonian F₂) z)

/-- The outgoing limit control `u_+(z) ∈ S¹` on the hyperbolic region `H₁₂² < H₀₁² + H₀₂²`:
`u_+ = (-(a c + b h) / (a² + b²), (-b c + a h) / (a² + b²))`, where `a = H₀₁(z)`, `b = H₀₂(z)`,
`h = H₁₂(z)`, and `c = √(a² + b² - h²)`. -/
def diskOutgoingControl (F₀ F₁ F₂ : E → E) (z : E × StrongDual ℝ E) : ℝ × ℝ :=
  diskLimitControl (-1)
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₁) z)
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₂) z)
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₁) (linearHamiltonian F₂) z)

theorem diskIncomingControl_def (F₀ F₁ F₂ : E → E) (z : E × StrongDual ℝ E) :
    diskIncomingControl F₀ F₁ F₂ z =
      diskLimitControl 1
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₁) z)
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₂) z)
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₁) (linearHamiltonian F₂) z) :=
  rfl

theorem diskOutgoingControl_def (F₀ F₁ F₂ : E → E) (z : E × StrongDual ℝ E) :
    diskOutgoingControl F₀ F₁ F₂ z =
      diskLimitControl (-1)
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₁) z)
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₂) z)
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₁) (linearHamiltonian F₂) z) :=
  rfl

private lemma hyperbolic_denom_pos {a b h : ℝ} (hhyp : h ^ 2 < a ^ 2 + b ^ 2) :
    0 < a ^ 2 + b ^ 2 :=
  lt_of_le_of_lt (sq_nonneg h) hhyp

/-- Algebraic identities for `diskIncomingControl` on the hyperbolic region `H₁₂² < H₀₁² + H₀₂²`:
unit norm, angular equilibrium `H₀₁ u₂ - H₀₂ u₁ = H₁₂`, and negative radial velocity
`-(H₀₁ u₁ + H₀₂ u₂) = -√(H₀₁² + H₀₂² - H₁₂²) < 0`. -/
theorem diskIncomingControl_spec {F₀ F₁ F₂ : E → E} {z : E × StrongDual ℝ E}
    (hhyp : (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2 <
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2) :
    let u := diskIncomingControl F₀ F₁ F₂ z
    let a := strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₁) z
    let b := strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₂) z
    let h := strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₁) (linearHamiltonian F₂) z
    u.1 ^ 2 + u.2 ^ 2 = 1 ∧
      a * u.2 - b * u.1 = h ∧
      -(a * u.1 + b * u.2) = -Real.sqrt (a ^ 2 + b ^ 2 - h ^ 2) := by
  simpa [diskIncomingControl] using diskLimitControl_spec (s := 1) (by norm_num) hhyp

/-- Algebraic identities for `diskOutgoingControl` on the hyperbolic region `H₁₂² < H₀₁² + H₀₂²`:
unit norm, angular equilibrium `H₀₁ u₂ - H₀₂ u₁ = H₁₂`, and positive radial velocity
`-(H₀₁ u₁ + H₀₂ u₂) = √(H₀₁² + H₀₂² - H₁₂²) > 0`. -/
theorem diskOutgoingControl_spec {F₀ F₁ F₂ : E → E} {z : E × StrongDual ℝ E}
    (hhyp : (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2 <
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2) :
    let u := diskOutgoingControl F₀ F₁ F₂ z
    let a := strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₁) z
    let b := strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₂) z
    let h := strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₁) (linearHamiltonian F₂) z
    u.1 ^ 2 + u.2 ^ 2 = 1 ∧
      a * u.2 - b * u.1 = h ∧
      -(a * u.1 + b * u.2) = Real.sqrt (a ^ 2 + b ^ 2 - h ^ 2) := by
  simpa [diskOutgoingControl] using diskLimitControl_spec (s := -1) (by norm_num) hhyp

/-- The incoming and outgoing switching controls are always distinct on the hyperbolic region. -/
theorem diskIncomingControl_ne_diskOutgoingControl {F₀ F₁ F₂ : E → E} {z : E × StrongDual ℝ E}
    (hhyp : (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2 <
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2) :
    diskIncomingControl F₀ F₁ F₂ z ≠ diskOutgoingControl F₀ F₁ F₂ z := by
  intro heq
  have hin := (diskIncomingControl_spec hhyp).2.2
  have hout := (diskOutgoingControl_spec hhyp).2.2
  rw [heq] at hin
  have hc : 0 < Real.sqrt (
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2 -
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2) :=
    Real.sqrt_pos.mpr (by linarith)
  linarith

/-- When `H₁₂(z) = 0` (for example in mechanical systems with `[F₁, F₂] = 0`), the incoming and
outgoing switching controls are exact antipodes: `u_+(z) = -u_-(z)`. -/
theorem diskOutgoingControl_eq_neg_diskIncomingControl_of_zero {F₀ F₁ F₂ : E → E}
    {z : E × StrongDual ℝ E}
    (h12 : strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₁) (linearHamiltonian F₂) z = 0) :
    diskOutgoingControl F₀ F₁ F₂ z =
      (-(diskIncomingControl F₀ F₁ F₂ z).1, -(diskIncomingControl F₀ F₁ F₂ z).2) := by
  simp only [diskOutgoingControl, diskIncomingControl, diskLimitControl, h12, mul_zero,
    add_zero, sub_zero, neg_mul, one_mul, neg_div]

/-- Smoothness of `diskIncomingControl` at every point of the open hyperbolic region. -/
theorem contDiffAt_diskIncomingControl {n : ℕ∞} {F₀ F₁ F₂ : E → E} {z : E × StrongDual ℝ E}
    (hF₀ : ContDiffAt ℝ (n + 1) F₀ z.1) (hF₁ : ContDiffAt ℝ (n + 1) F₁ z.1)
    (hF₂ : ContDiffAt ℝ (n + 1) F₂ z.1)
    (hhyp : (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2 <
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2) :
    ContDiffAt ℝ n (diskIncomingControl F₀ F₁ F₂) z :=
  contDiffAt_diskLimitControl 1 hF₀ hF₁ hF₂ hhyp

/-- Smoothness of `diskOutgoingControl` at every point of the open hyperbolic region. -/
theorem contDiffAt_diskOutgoingControl {n : ℕ∞} {F₀ F₁ F₂ : E → E} {z : E × StrongDual ℝ E}
    (hF₀ : ContDiffAt ℝ (n + 1) F₀ z.1) (hF₁ : ContDiffAt ℝ (n + 1) F₁ z.1)
    (hF₂ : ContDiffAt ℝ (n + 1) F₂ z.1)
    (hhyp : (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2 <
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
      (strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2) :
    ContDiffAt ℝ n (diskOutgoingControl F₀ F₁ F₂) z :=
  contDiffAt_diskLimitControl (-1) hF₀ hF₁ hF₂ hhyp

/-! ### Directional switching monotonicity and the at-most-one-switch theorem near `Σ₋` -/

/-- Exact evolution of the switching functions `H₁, H₂` along any trajectory of the controlled
extremal field `X_{H_0} + u₁ X_{H_1} + u₂ X_{H_2}`:
`(H₁ ∘ γ)' = -H₀₁ + u₂ H₁₂` and `(H₂ ∘ γ)' = -H₀₂ - u₁ H₁₂`. -/
theorem hasDerivAt_linearHamiltonian_along_diskExtremal {F₀ F₁ F₂ : E → E}
    {γ : ℝ → E × StrongDual ℝ E} {u : ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (diskExtremalField F₀ F₁ F₂ (γ t) u) t)
    (hF₁ : DifferentiableAt ℝ F₁ (γ t).1) (hF₂ : DifferentiableAt ℝ F₂ (γ t).1) :
    HasDerivAt (fun s ↦ linearHamiltonian F₁ (γ s))
      (-strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₁) (γ t) +
        u.2 * strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₁) (linearHamiltonian F₂) (γ t)) t ∧
    HasDerivAt (fun s ↦ linearHamiltonian F₂ (γ s))
      (-strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₂) (γ t) -
        u.1 * strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₁) (linearHamiltonian F₂) (γ t)) t := by
  have hd1 := (differentiableAt_linearHamiltonian hF₁).hasFDerivAt.comp_hasDerivAt t hγ
  have hd2 := (differentiableAt_linearHamiltonian hF₂).hasFDerivAt.comp_hasDerivAt t hγ
  constructor
  · refine hd1.congr_deriv ?_
    simp only [diskExtremalField_def, map_add, map_smul, smul_eq_mul,
      ← SymplecticForm.poissonBracket_eq_fderiv, SymplecticForm.poissonBracket_self, mul_zero,
      add_zero]
    rw [← SymplecticForm.neg_poissonBracket strongDualCotangentSymplecticForm
      (linearHamiltonian F₀) (linearHamiltonian F₁)]
    ring
  · refine hd2.congr_deriv ?_
    simp only [diskExtremalField_def, map_add, map_smul, smul_eq_mul,
      ← SymplecticForm.poissonBracket_eq_fderiv, SymplecticForm.poissonBracket_self, mul_zero,
      add_zero]
    rw [← SymplecticForm.neg_poissonBracket strongDualCotangentSymplecticForm
      (linearHamiltonian F₀) (linearHamiltonian F₂),
      ← SymplecticForm.neg_poissonBracket strongDualCotangentSymplecticForm
      (linearHamiltonian F₁) (linearHamiltonian F₂)]
    ring

private lemma directional_switching_fderiv_le {F₀ F₁ F₂ : E → E}
    {z : E × StrongDual ℝ E} {ν1 ν2 c : ℝ} (hν : ν1 ^ 2 + ν2 ^ 2 = 1)
    (hdF₁ : DifferentiableAt ℝ F₁ z.1) (hdF₂ : DifferentiableAt ℝ F₂ z.1)
    (hg : -(ν1 * strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₁) z +
        ν2 * strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₂) z) +
      |strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) z| < -c)
    {u : ℝ × ℝ} (hu : u ∈ unitDisk2D) :
    fderiv ℝ (fun w ↦ ν1 * linearHamiltonian F₁ w + ν2 * linearHamiltonian F₂ w) z
      (diskExtremalField F₀ F₁ F₂ z u) ≤ -c := by
  rw [mem_unitDisk2D_iff] at hu
  have hd1 := differentiableAt_linearHamiltonian hdF₁
  have hd2 := differentiableAt_linearHamiltonian hdF₂
  rw [fderiv_fun_add (hd1.const_mul ν1) (hd2.const_mul ν2),
    fderiv_const_mul hd1, fderiv_const_mul hd2]
  simp only [add_apply, smul_apply, smul_eq_mul, diskExtremalField_def, map_add, map_smul,
    ← SymplecticForm.poissonBracket_eq_fderiv, SymplecticForm.poissonBracket_self, mul_zero,
    add_zero]
  have hp01 :
      strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₁) (linearHamiltonian F₀) z =
        -strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₁) z := by
    rw [← SymplecticForm.neg_poissonBracket strongDualCotangentSymplecticForm
      (linearHamiltonian F₀) (linearHamiltonian F₁), neg_neg]
  have hp02 :
      strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₂) (linearHamiltonian F₀) z =
        -strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₂) z := by
    rw [← SymplecticForm.neg_poissonBracket strongDualCotangentSymplecticForm
      (linearHamiltonian F₀) (linearHamiltonian F₂), neg_neg]
  have hp12 :
      strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₂) (linearHamiltonian F₁) z =
        -strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₁) (linearHamiltonian F₂) z := by
    rw [← SymplecticForm.neg_poissonBracket strongDualCotangentSymplecticForm
      (linearHamiltonian F₁) (linearHamiltonian F₂), neg_neg]
  rw [hp01, hp02, hp12]
  have hcs : |ν1 * u.2 - ν2 * u.1| ≤ 1 := by
    have hsq : (ν1 * u.2 - ν2 * u.1) ^ 2 ≤ 1 := by
      have h1 : (ν1 * u.2 - ν2 * u.1) ^ 2 ≤ (ν1 ^ 2 + ν2 ^ 2) * (u.1 ^ 2 + u.2 ^ 2) := by
        nlinarith [sq_nonneg (ν1 * u.1 + ν2 * u.2)]
      nlinarith [hν]
    rw [abs_le]
    exact ⟨by nlinarith, by nlinarith⟩
  have hmul : (ν1 * u.2 - ν2 * u.1) *
      strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) z ≤
      |strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) z| := by
    calc (ν1 * u.2 - ν2 * u.1) * _
        ≤ |(ν1 * u.2 - ν2 * u.1) * _| := le_abs_self _
      _ = |ν1 * u.2 - ν2 * u.1| * |_| := abs_mul _ _
      _ ≤ 1 * |_| := mul_le_mul_of_nonneg_right hcs (abs_nonneg _)
      _ = |_| := one_mul _
  linarith

/-- **Strict monotonicity near `Σ₋`.** Around any point `z₀ ∈ Σ₋`, there exist an open
neighborhood `O`, a smooth directional switching function `L` vanishing on `Σ`, and a uniform
rate `c > 0` such that along every curve `γ` in `O` driven by `diskExtremalField` with controls in
`unitDisk2D`, the derivative of `L ∘ γ` is at most `-c`. -/
theorem exists_nhds_diskHyperbolicLocus_strictMonotone {F₀ F₁ F₂ : E → E}
    {z₀ : E × StrongDual ℝ E} (hz₀ : z₀ ∈ diskHyperbolicLocus F₀ F₁ F₂)
    (hF₀ : ContDiffAt ℝ 1 F₀ z₀.1) (hF₁ : ContDiffAt ℝ 1 F₁ z₀.1) (hF₂ : ContDiffAt ℝ 1 F₂ z₀.1) :
    ∃ (O : Set (E × StrongDual ℝ E)) (L : E × StrongDual ℝ E → ℝ) (c : ℝ),
      IsOpen O ∧ z₀ ∈ O ∧ 0 < c ∧
      (∀ z ∈ diskSingularLocus F₁ F₂, L z = 0) ∧
      (∀ z ∈ O, ∀ u ∈ unitDisk2D,
        fderiv ℝ L z (diskExtremalField F₀ F₁ F₂ z u) ≤ -c) ∧
      (∀ z ∈ O, DifferentiableAt ℝ L z) ∧
      (∀ {a b : ℝ} {γ : ℝ → E × StrongDual ℝ E} {u : ℝ → ℝ × ℝ},
        a ≤ b →
        (∀ t ∈ Set.Icc a b, γ t ∈ O) →
        (∀ t ∈ Set.Icc a b, u t ∈ unitDisk2D) →
        (∀ t ∈ Set.Icc a b, HasDerivAt γ (diskExtremalField F₀ F₁ F₂ (γ t) (u t)) t) →
        L (γ b) - L (γ a) ≤ -c * (b - a)) := by
  set a0 := strongDualCotangentSymplecticForm.poissonBracket
    (linearHamiltonian F₀) (linearHamiltonian F₁) z₀
  set b0 := strongDualCotangentSymplecticForm.poissonBracket
    (linearHamiltonian F₀) (linearHamiltonian F₂) z₀
  set h0 := strongDualCotangentSymplecticForm.poissonBracket
    (linearHamiltonian F₁) (linearHamiltonian F₂) z₀
  have hR2 : 0 < a0 ^ 2 + b0 ^ 2 := hyperbolic_denom_pos hz₀.2
  set R := Real.sqrt (a0 ^ 2 + b0 ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr hR2
  have hgap : 0 < R - |h0| := by
    have hlt : |h0| < R := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg h0) hz₀.2
    linarith
  set ν1 := a0 / R
  set ν2 := b0 / R
  have hν_norm : ν1 ^ 2 + ν2 ^ 2 = 1 := by
    simp only [ν1, ν2, div_pow, ← add_div]
    rw [Real.sq_sqrt hR2.le, div_self hR2.ne']
  set c := (R - |h0|) / 2
  have hc : 0 < c := by positivity
  let L : E × StrongDual ℝ E → ℝ :=
    fun z ↦ ν1 * linearHamiltonian F₁ z + ν2 * linearHamiltonian F₂ z
  let g : E × StrongDual ℝ E → ℝ := fun z ↦
    -(ν1 * strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₁) z +
      ν2 * strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₀) (linearHamiltonian F₂) z) +
    |strongDualCotangentSymplecticForm.poissonBracket
        (linearHamiltonian F₁) (linearHamiltonian F₂) z|
  have hcg : ContinuousAt g z₀ :=
    (((continuousAt_const.mul
        (contDiffAt_poissonBracket_linearHamiltonian (n := 0) hF₀ hF₁).continuousAt).add
      (continuousAt_const.mul
        (contDiffAt_poissonBracket_linearHamiltonian (n := 0) hF₀ hF₂).continuousAt)).neg).add
      (contDiffAt_poissonBracket_linearHamiltonian (n := 0) hF₁ hF₂).continuousAt.abs
  have hgz₀ : g z₀ < -c := by
    have hval : ν1 * a0 + ν2 * b0 = R := by
      simp only [ν1, ν2]; field_simp [hR.ne']; rw [Real.sq_sqrt hR2.le]
    change -(ν1 * a0 + ν2 * b0) + |h0| < -c
    rw [hval]
    have hc_def : c = (R - |h0|) / 2 := rfl
    linarith
  have hF₁_ev : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ F₁ z.1 :=
    continuousAt_fst.eventually
      ((hF₁.eventually (by simp)).mono fun _ h ↦ h.differentiableAt one_ne_zero)
  have hF₂_ev : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ F₂ z.1 :=
    continuousAt_fst.eventually
      ((hF₂.eventually (by simp)).mono fun _ h ↦ h.differentiableAt one_ne_zero)
  obtain ⟨O, hOsub, hOopen, hz₀O⟩ :=
    mem_nhds_iff.mp ((hcg.eventually (Iio_mem_nhds hgz₀)).and (hF₁_ev.and hF₂_ev))
  have hLdiff : ∀ z ∈ O, DifferentiableAt ℝ L z := fun z hz ↦
    (((differentiableAt_linearHamiltonian (hOsub hz).2.1).const_mul ν1).add
      ((differentiableAt_linearHamiltonian (hOsub hz).2.2).const_mul ν2))
  have hLbound : ∀ z ∈ O, ∀ u ∈ unitDisk2D,
      fderiv ℝ L z (diskExtremalField F₀ F₁ F₂ z u) ≤ -c := fun z hz _ hu ↦
    directional_switching_fderiv_le hν_norm (hOsub hz).2.1 (hOsub hz).2.2 (hOsub hz).1 hu
  refine ⟨O, L, c, hOopen, hz₀O, hc, fun z hz ↦ by simp [L, hz.1, hz.2], hLbound, hLdiff, ?_⟩
  intro a b γ u hab hγO hu hγd
  let φ : ℝ → ℝ := fun t ↦ L (γ t) + c * t
  have hφ_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt φ (fderiv ℝ L (γ t) (diskExtremalField F₀ F₁ F₂ (γ t) (u t)) + c) t :=
    fun t ht ↦ HasDerivAt.add
      ((hLdiff (γ t) (hγO t ht)).hasFDerivAt.comp_hasDerivAt t (hγd t ht))
      (by simpa using (hasDerivAt_id t).const_mul c)
  have hanti : AntitoneOn φ (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hφ_deriv t (interior_subset ht)).deriv]
        linarith [hLbound (γ t) (hγO t (interior_subset ht)) (u t) (hu t (interior_subset ht))])
  have hle := hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  simp only [φ] at hle
  linarith

/-- **At-most-one-switch theorem near `Σ₋`.** Every controlled extremal trajectory staying in
the hyperbolic neighborhood `O` intersects the singular locus `Σ` at most once. -/
theorem atMostOneSwitch_of_mem_diskHyperbolicLocus {F₀ F₁ F₂ : E → E}
    {z₀ : E × StrongDual ℝ E} (hz₀ : z₀ ∈ diskHyperbolicLocus F₀ F₁ F₂)
    (hF₀ : ContDiffAt ℝ 1 F₀ z₀.1) (hF₁ : ContDiffAt ℝ 1 F₁ z₀.1) (hF₂ : ContDiffAt ℝ 1 F₂ z₀.1) :
    ∃ O : Set (E × StrongDual ℝ E), IsOpen O ∧ z₀ ∈ O ∧
      ∀ {a b : ℝ} {γ : ℝ → E × StrongDual ℝ E} {u : ℝ → ℝ × ℝ},
        (∀ t ∈ Set.Icc a b, γ t ∈ O) →
        (∀ t ∈ Set.Icc a b, u t ∈ unitDisk2D) →
        (∀ t ∈ Set.Icc a b, HasDerivAt γ (diskExtremalField F₀ F₁ F₂ (γ t) (u t)) t) →
        ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b,
          γ t₁ ∈ diskSingularLocus F₁ F₂ → γ t₂ ∈ diskSingularLocus F₁ F₂ → t₁ = t₂ := by
  obtain ⟨O, L, c, hOopen, hz₀O, hc, hL0, _, _, hmono⟩ :=
    exists_nhds_diskHyperbolicLocus_strictMonotone hz₀ hF₀ hF₁ hF₂
  refine ⟨O, hOopen, hz₀O, fun hγO hu hγd t₁ ht₁ t₂ ht₂ h1 h2 ↦ ?_⟩
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · have hsub := Set.Icc_subset_Icc ht₁.1 ht₂.2
    have hdec := hmono hlt.le (fun t ht ↦ hγO t (hsub ht)) (fun t ht ↦ hu t (hsub ht))
      (fun t ht ↦ hγd t (hsub ht))
    rw [hL0 _ h1, hL0 _ h2, sub_self] at hdec; nlinarith
  · exact heq
  · have hsub := Set.Icc_subset_Icc ht₂.1 ht₁.2
    have hdec := hmono hgt.le (fun t ht ↦ hγO t (hsub ht)) (fun t ht ↦ hu t (hsub ht))
      (fun t ht ↦ hγd t (hsub ht))
    rw [hL0 _ h1, hL0 _ h2, sub_self] at hdec; nlinarith

end FiniteDimensional

end DiskHamiltonian

/-! ### Four-dimensional nondegeneracy `(A1)` -/

section FourDimensional

/-- The 4×4 matrix with rows `F₁(x), F₂(x), [F₀, F₁](x), [F₀, F₂](x)` on
`EuclideanSpace ℝ (Fin 4)`. -/
def diskControlNondegMatrix
    (F₀ F₁ F₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    (![F₁ x, F₂ x, VectorField.lieBracket ℝ F₀ F₁ x, VectorField.lieBracket ℝ F₀ F₂ x] i) j

theorem diskControlNondegMatrix_def
    (F₀ F₁ F₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) :
    diskControlNondegMatrix F₀ F₁ F₂ x =
      Matrix.of fun i j ↦
        (![F₁ x, F₂ x, VectorField.lieBracket ℝ F₀ F₁ x, VectorField.lieBracket ℝ F₀ F₂ x] i) j :=
  rfl

@[simp, grind =]
theorem diskControlNondegMatrix_apply
    (F₀ F₁ F₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) :
    diskControlNondegMatrix F₀ F₁ F₂ x i j =
      (![F₁ x, F₂ x, VectorField.lieBracket ℝ F₀ F₁ x, VectorField.lieBracket ℝ F₀ F₂ x] i) j :=
  rfl

/-- The four-dimensional nondegeneracy assumption `(A1)`:
`det(F₁(x), F₂(x), [F₀, F₁](x), [F₀, F₂](x)) ≠ 0`. -/
def DiskControlNondeg
    (F₀ F₁ F₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  (diskControlNondegMatrix F₀ F₁ F₂ x).det ≠ 0

theorem diskControlNondeg_def
    (F₀ F₁ F₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) :
    DiskControlNondeg F₀ F₁ F₂ x ↔ (diskControlNondegMatrix F₀ F₁ F₂ x).det ≠ 0 :=
  Iff.rfl

/-- `(A1)` holds at `x` if and only if the four vectors `F₁(x), F₂(x), [F₀, F₁](x), [F₀, F₂](x)`
are linearly independent over `ℝ`. -/
theorem diskControlNondeg_iff_linearIndependent
    (F₀ F₁ F₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) :
    DiskControlNondeg F₀ F₁ F₂ x ↔
      LinearIndependent ℝ
        ![F₁ x, F₂ x, VectorField.lieBracket ℝ F₀ F₁ x, VectorField.lieBracket ℝ F₀ F₂ x] := by
  let e : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] (Fin 4 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)
  let M := Matrix.of (fun i : Fin 4 ↦
    e (![F₁ x, F₂ x, VectorField.lieBracket ℝ F₀ F₁ x, VectorField.lieBracket ℝ F₀ F₂ x] i))
  have hmat : diskControlNondegMatrix F₀ F₁ F₂ x = M := by ext i j; rfl
  rw [diskControlNondeg_def, hmat, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_row_iff_isUnit]
  have hrow : M.row = e ∘
      ![F₁ x, F₂ x, VectorField.lieBracket ℝ F₀ F₁ x, VectorField.lieBracket ℝ F₀ F₂ x] := by
    ext i j; rfl
  rw [hrow]
  exact LinearMap.linearIndependent_iff e.toLinearMap (LinearEquiv.ker e)

/-- `(A1)` implies `F₁(x)` and `F₂(x)` are linearly independent. -/
theorem linearIndependent_pair_of_diskControlNondeg
    {F₀ F₁ F₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} (hA1 : DiskControlNondeg F₀ F₁ F₂ x) :
    LinearIndependent ℝ ![F₁ x, F₂ x] := by
  have h4 := (diskControlNondeg_iff_linearIndependent F₀ F₁ F₂ x).mp hA1
  let ι : Fin 2 → Fin 4 := fun i ↦ ⟨i.1, by omega⟩
  have hinj : Function.Injective ι := fun _ _ hij ↦ Fin.ext (Fin.mk.inj hij)
  have hcomp : ![F₁ x, F₂ x] =
      (![F₁ x, F₂ x, VectorField.lieBracket ℝ F₀ F₁ x, VectorField.lieBracket ℝ F₀ F₂ x]) ∘ ι := by
    ext i; fin_cases i <;> rfl
  rw [hcomp]
  exact h4.comp ι hinj

/-- Negative witness for `(A1)`: whenever the two control vectors coincide (`F₁ x = F₂ x`),
`DiskControlNondeg F₀ F₁ F₂ x` fails. -/
theorem not_diskControlNondeg_of_eq
    {F₀ F₁ F₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} (heq : F₁ x = F₂ x) :
    ¬ DiskControlNondeg F₀ F₁ F₂ x := fun hA1 ↦ by
  have hli := (linearIndependent_pair_of_diskControlNondeg hA1).injective
  have h01 : (0 : Fin 2) = 1 := hli (by simp [heq])
  exact Fin.zero_ne_one h01

/-- Under `(A1)`, if `[F₁, F₂](x) = 0` (as in mechanical systems) and `z = (x, p) ∈ Σ` has nonzero
covector `p ≠ 0`, then `z` automatically lies in the hyperbolic stratum `Σ₋`. -/
theorem mem_diskHyperbolicLocus_of_diskControlNondeg_of_lieBracket_eq_zero
    {F₀ F₁ F₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {z : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    (hA1 : DiskControlNondeg F₀ F₁ F₂ z.1)
    (hF₀ : DifferentiableAt ℝ F₀ z.1) (hF₁ : DifferentiableAt ℝ F₁ z.1)
    (hF₂ : DifferentiableAt ℝ F₂ z.1)
    (h12 : VectorField.lieBracket ℝ F₁ F₂ z.1 = 0)
    (hz : z ∈ diskSingularLocus F₁ F₂) (hp : z.2 ≠ 0) :
    z ∈ diskHyperbolicLocus F₀ F₁ F₂ := by
  refine ⟨hz, ?_⟩
  rw [poissonBracket_linearHamiltonian hF₁ hF₂, linearHamiltonian_def, h12, map_zero, neg_zero,
    zero_pow two_ne_zero, poissonBracket_linearHamiltonian hF₀ hF₁,
    poissonBracket_linearHamiltonian hF₀ hF₂]
  have h4 := (diskControlNondeg_iff_linearIndependent F₀ F₁ F₂ z.1).mp hA1
  have hspan : Submodule.span ℝ (Set.range
      ![F₁ z.1, F₂ z.1, VectorField.lieBracket ℝ F₀ F₁ z.1,
        VectorField.lieBracket ℝ F₀ F₂ z.1]) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card h4, Fintype.card_fin, finrank_euclideanSpace_fin]
  by_contra hle
  push Not at hle
  simp only [linearHamiltonian_def, neg_sq] at hle
  have h01 : z.2 (VectorField.lieBracket ℝ F₀ F₁ z.1) = 0 := by
    nlinarith [sq_nonneg (z.2 (VectorField.lieBracket ℝ F₀ F₁ z.1)),
      sq_nonneg (z.2 (VectorField.lieBracket ℝ F₀ F₂ z.1))]
  have h02 : z.2 (VectorField.lieBracket ℝ F₀ F₂ z.1) = 0 := by
    nlinarith [sq_nonneg (z.2 (VectorField.lieBracket ℝ F₀ F₁ z.1)),
      sq_nonneg (z.2 (VectorField.lieBracket ℝ F₀ F₂ z.1))]
  apply hp
  ext v
  have hv : v ∈ Submodule.span ℝ (Set.range
      ![F₁ z.1, F₂ z.1, VectorField.lieBracket ℝ F₀ F₁ z.1,
        VectorField.lieBracket ℝ F₀ F₂ z.1]) := hspan ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
    (fun r x _ hx ↦ by simp [hx]) hv
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hz.1
  · exact hz.2
  · exact h01
  · exact h02

/-- Under `(A1)` at `z.1`, the pair of switching Hamiltonians `(H₁, H₂)` has surjective Fréchet
derivative at `z` (hence `Σ = (H₁, H₂)⁻¹(0)` is locally a smooth codimension-2 submanifold). -/
theorem surjective_fderiv_switchingPair_of_diskControlNondeg
    {F₀ F₁ F₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {z : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    (hA1 : DiskControlNondeg F₀ F₁ F₂ z.1)
    (hF₁ : DifferentiableAt ℝ F₁ z.1) (hF₂ : DifferentiableAt ℝ F₂ z.1) :
    Function.Surjective
      (fderiv ℝ (fun w ↦ (linearHamiltonian F₁ w, linearHamiltonian F₂ w)) z) := by
  intro ⟨r1, r2⟩
  set M := diskControlNondegMatrix F₀ F₁ F₂ z.1
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hA1
  set v : Fin 4 → ℝ := M⁻¹.mulVec ![r1, r2, 0, 0]
  let β : StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) :=
    (LinearMap.toContinuousLinearMap
      { toFun := fun x : EuclideanSpace ℝ (Fin 4) ↦ ∑ j : Fin 4, x j * v j
        map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [mul_assoc, Finset.mul_sum] })
  have hmul : M.mulVec v = ![r1, r2, 0, 0] := by
    simp [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit]
  have hβ0 : β (F₁ z.1) = r1 := by
    have h0 := congrFun hmul 0
    simpa [β, M, diskControlNondegMatrix, Matrix.mulVec, dotProduct] using h0
  have hβ1 : β (F₂ z.1) = r2 := by
    have h1 := congrFun hmul 1
    simpa [β, M, diskControlNondegMatrix, Matrix.mulVec, dotProduct] using h1
  refine ⟨(0, β), ?_⟩
  have hd := (hasFDerivAt_linearHamiltonian hF₁.hasFDerivAt).prodMk
    (hasFDerivAt_linearHamiltonian hF₂.hasFDerivAt)
  rw [hd.fderiv]
  ext
  · simp [hβ0]
  · simp [hβ1]

end FourDimensional

end Dynamics

end
