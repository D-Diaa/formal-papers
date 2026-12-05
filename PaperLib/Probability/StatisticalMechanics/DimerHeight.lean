module

public import PaperLib.Probability.StatisticalMechanics.KasteleynKernel
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Dimer Height Functions, Zipper Cochains, and Height Moment Generating Functions

Combinatorial dimer flows, integer-valued zipper cochains, relative height differences, coboundary
(gauge) invariance, scalar abelian zipper twists of Kasteleyn matrices, exact determinant-ratio
identities for the height moment generating function, $U(1)$ modulus and gauge invariance, and a
concrete $2 \times 2$ bipartite example on `Fin 2`.
-/

public section

open Finset Matrix
open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Dimer flow and divergence-free property -/

section DimerFlow

variable {ι : Type*} [DecidableEq ι]

/-- Signed edge flow `σ - σ₀` on a balanced finite bipartite graph, orienting edges of `σ` from
black to white (`+1`) and edges of the reference matching `σ₀` from white to black (`-1`). -/
def dimerFlow (σ σ₀ : Equiv.Perm ι) (b w : ι) : ℤ :=
  (if σ b = w then 1 else 0) - (if σ₀ b = w then 1 else 0)

/-- Definitional unfolding of `dimerFlow`. -/
theorem dimerFlow_def (σ σ₀ : Equiv.Perm ι) (b w : ι) :
    dimerFlow σ σ₀ b w = (if σ b = w then 1 else 0) - (if σ₀ b = w then 1 else 0) := by rfl

/-- The dimer flow of a matching relative to itself vanishes identically. -/
@[simp] theorem dimerFlow_self (σ : Equiv.Perm ι) (b w : ι) :
    dimerFlow σ σ b w = 0 := by rw [dimerFlow_def, sub_self]

/-- Reversing the matching and reference matching negates the dimer flow. -/
theorem dimerFlow_antisymm (σ σ₀ : Equiv.Perm ι) (b w : ι) :
    dimerFlow σ₀ σ b w = -dimerFlow σ σ₀ b w := by rw [dimerFlow_def, dimerFlow_def, neg_sub]

/-- Dimer flows compose additively across an intermediate matching. -/
theorem dimerFlow_trans (σ₁ σ₂ σ₃ : Equiv.Perm ι) (b w : ι) :
    dimerFlow σ₁ σ₂ b w + dimerFlow σ₂ σ₃ b w = dimerFlow σ₁ σ₃ b w := by
  rw [dimerFlow_def, dimerFlow_def, dimerFlow_def]; ring

/-- **Divergence-free property at black vertices**: for every black vertex `b`, the net outgoing
dimer flow across all white vertices `w` vanishes. -/
theorem sum_dimerFlow_white [Fintype ι] (σ σ₀ : Equiv.Perm ι) (b : ι) :
    ∑ w : ι, dimerFlow σ σ₀ b w = 0 := by
  simp [dimerFlow_def, Finset.sum_sub_distrib]

/-- **Divergence-free property at white vertices**: for every white vertex `w`, the net incoming
dimer flow across all black vertices `b` vanishes. -/
theorem sum_dimerFlow_black [Fintype ι] (σ σ₀ : Equiv.Perm ι) (w : ι) :
    ∑ b : ι, dimerFlow σ σ₀ b w = 0 := by
  have h1 : ∑ b : ι, (if σ b = w then (1 : ℤ) else 0) = 1 := by simp [← Equiv.eq_symm_apply]
  have h2 : ∑ b : ι, (if σ₀ b = w then (1 : ℤ) else 0) = 1 := by simp [← Equiv.eq_symm_apply]
  simp_rw [dimerFlow_def]
  rw [Finset.sum_sub_distrib, h1, h2, sub_self]

end DimerFlow

/-! ### 2. Zipper cochains, relative height difference, and coboundary invariance -/

section DimerZipper

/-- An integer-valued edge 1-cochain (zipper) on a balanced bipartite graph, assigning a signed
crossing multiplicity `crossing b w ∈ ℤ` to each black-white edge `(b, w)`. -/
@[ext]
structure DimerZipper (ι : Type*) where
  /-- Signed crossing multiplicity of the zipper across the edge `(b, w)`. -/
  crossing : ι → ι → ℤ

variable {ι : Type*} [Fintype ι]

/-- Total signed crossing flux of a matching `σ` across the zipper `Z`. -/
def zipperFlux (Z : DimerZipper ι) (σ : Equiv.Perm ι) : ℤ :=
  ∑ b : ι, Z.crossing b (σ b)

/-- Definitional unfolding of `zipperFlux`. -/
theorem zipperFlux_def (Z : DimerZipper ι) (σ : Equiv.Perm ι) :
    zipperFlux Z σ = ∑ b : ι, Z.crossing b (σ b) := by rfl

/-- Relative dimer height difference between matching `σ` and reference matching `σ₀` across the
zipper `Z`. -/
def dimerHeightDiff (Z : DimerZipper ι) (σ σ₀ : Equiv.Perm ι) : ℤ :=
  zipperFlux Z σ - zipperFlux Z σ₀

/-- Definitional unfolding of `dimerHeightDiff`. -/
theorem dimerHeightDiff_def (Z : DimerZipper ι) (σ σ₀ : Equiv.Perm ι) :
    dimerHeightDiff Z σ σ₀ = zipperFlux Z σ - zipperFlux Z σ₀ := by rfl

/-- Constant reference offset `-zipperFlux Z σ₀` relating `zipperFlux Z σ` to
`dimerHeightDiff Z σ σ₀`. -/
def zipperOffset (Z : DimerZipper ι) (σ₀ : Equiv.Perm ι) : ℤ :=
  -zipperFlux Z σ₀

/-- Definitional unfolding of `zipperOffset`. -/
theorem zipperOffset_def (Z : DimerZipper ι) (σ₀ : Equiv.Perm ι) :
    zipperOffset Z σ₀ = -zipperFlux Z σ₀ := by rfl

/-- The relative height difference across `Z` equals the pairing of `Z.crossing` with the
divergence-free dimer flow `dimerFlow σ σ₀`. -/
theorem dimerHeightDiff_eq_sum_dimerFlow [DecidableEq ι]
    (Z : DimerZipper ι) (σ σ₀ : Equiv.Perm ι) :
    dimerHeightDiff Z σ σ₀ = ∑ b : ι, ∑ w : ι, Z.crossing b w * dimerFlow σ σ₀ b w := by
  have hinner : ∀ b : ι,
      ∑ w : ι, Z.crossing b w * dimerFlow σ σ₀ b w =
        Z.crossing b (σ b) - Z.crossing b (σ₀ b) := fun b ↦ by
    simp_rw [dimerFlow_def, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]; simp
  simp_rw [hinner, Finset.sum_sub_distrib, dimerHeightDiff_def, zipperFlux_def]

/-- Relation between total zipper flux, relative height difference, and the reference offset. -/
theorem zipperFlux_eq_heightDiff_sub_offset (Z : DimerZipper ι) (σ σ₀ : Equiv.Perm ι) :
    zipperFlux Z σ = dimerHeightDiff Z σ σ₀ - zipperOffset Z σ₀ := by
  rw [dimerHeightDiff_def, zipperOffset_def]; ring

/-- The relative height difference of a matching with itself is `0`. -/
@[simp] theorem dimerHeightDiff_self (Z : DimerZipper ι) (σ : Equiv.Perm ι) :
    dimerHeightDiff Z σ σ = 0 := by rw [dimerHeightDiff_def, sub_self]

/-- Swapping the matching and reference matching negates the relative height difference. -/
theorem dimerHeightDiff_antisymm (Z : DimerZipper ι) (σ σ₀ : Equiv.Perm ι) :
    dimerHeightDiff Z σ₀ σ = -dimerHeightDiff Z σ σ₀ := by
  rw [dimerHeightDiff_def, dimerHeightDiff_def, neg_sub]

/-- Relative height differences compose additively across an intermediate matching. -/
theorem dimerHeightDiff_trans (Z : DimerZipper ι) (σ₁ σ₂ σ₃ : Equiv.Perm ι) :
    dimerHeightDiff Z σ₁ σ₂ + dimerHeightDiff Z σ₂ σ₃ = dimerHeightDiff Z σ₁ σ₃ := by
  rw [dimerHeightDiff_def, dimerHeightDiff_def, dimerHeightDiff_def]; ring

/-- Adding a vertex coboundary `φB b - φW w` shifts `zipperFlux Z σ` by a constant independent
of the matching `σ`. -/
theorem zipperFlux_add_coboundary (Z Z' : DimerZipper ι) (φB φW : ι → ℤ)
    (hZ : ∀ b w, Z'.crossing b w = Z.crossing b w + (φB b - φW w)) (σ : Equiv.Perm ι) :
    zipperFlux Z' σ = zipperFlux Z σ + (∑ b : ι, φB b - ∑ w : ι, φW w) := by
  simp_rw [zipperFlux_def, hZ, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp σ φW]

/-- Adding a vertex coboundary `φB b - φW w` shifts `zipperOffset Z σ₀` by the constant
`∑ w, φW w - ∑ b, φB b`. -/
theorem zipperOffset_add_coboundary (Z Z' : DimerZipper ι) (φB φW : ι → ℤ)
    (hZ : ∀ b w, Z'.crossing b w = Z.crossing b w + (φB b - φW w)) (σ₀ : Equiv.Perm ι) :
    zipperOffset Z' σ₀ = zipperOffset Z σ₀ + (∑ w : ι, φW w - ∑ b : ι, φB b) := by
  rw [zipperOffset_def, zipperOffset_def, zipperFlux_add_coboundary Z Z' φB φW hZ σ₀]; ring

/-- **Coboundary (gauge) invariance of dimer height difference**: modifying a zipper by a vertex
coboundary `φB b - φW w` leaves `dimerHeightDiff Z σ σ₀` invariant for all matchings `σ, σ₀`. -/
theorem dimerHeightDiff_add_coboundary (Z Z' : DimerZipper ι) (φB φW : ι → ℤ)
    (hZ : ∀ b w, Z'.crossing b w = Z.crossing b w + (φB b - φW w)) (σ σ₀ : Equiv.Perm ι) :
    dimerHeightDiff Z' σ σ₀ = dimerHeightDiff Z σ σ₀ := by
  rw [dimerHeightDiff_def, dimerHeightDiff_def,
    zipperFlux_add_coboundary Z Z' φB φW hZ σ,
    zipperFlux_add_coboundary Z Z' φB φW hZ σ₀]
  ring

end DimerZipper

/-! ### 3. Scalar abelian zipper twist, height MGF, and $U(1)$ gauge invariance -/

section ZipperTwist

/-- Entrywise scalar twist of a bipartite Kasteleyn matrix `K` by edge weights `u : ι → ι → ℂ`. -/
def scalarTwistedKasteleynBW {ι : Type*} (K : Matrix ι ι ℂ) (u : ι → ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun b w ↦ K b w * u b w

/-- Definitional unfolding of `scalarTwistedKasteleynBW`. -/
theorem scalarTwistedKasteleynBW_def {ι : Type*} (K : Matrix ι ι ℂ) (u : ι → ι → ℂ) :
    scalarTwistedKasteleynBW K u = Matrix.of fun b w ↦ K b w * u b w := by rfl

/-- Entrywise evaluation of `scalarTwistedKasteleynBW`. -/
@[simp] theorem scalarTwistedKasteleynBW_apply {ι : Type*} (K : Matrix ι ι ℂ) (u : ι → ι → ℂ)
    (b w : ι) : scalarTwistedKasteleynBW K u b w = K b w * u b w := by rfl

/-- Abelian edge twist `exp (I * α * Z.crossing b w)` associated to a zipper `Z` and parameter
`α : ℂ`. -/
noncomputable def zipperWeight {ι : Type*} (Z : DimerZipper ι) (α : ℂ) : ι → ι → ℂ :=
  fun b w ↦ Complex.exp (Complex.I * α * (Z.crossing b w : ℂ))

/-- Definitional unfolding of `zipperWeight`. -/
theorem zipperWeight_def {ι : Type*} (Z : DimerZipper ι) (α : ℂ) :
    zipperWeight Z α = fun b w ↦ Complex.exp (Complex.I * α * (Z.crossing b w : ℂ)) := by rfl

/-- Entrywise evaluation of `zipperWeight`. -/
@[simp] theorem zipperWeight_apply {ι : Type*} (Z : DimerZipper ι) (α : ℂ) (b w : ι) :
    zipperWeight Z α b w = Complex.exp (Complex.I * α * (Z.crossing b w : ℂ)) := by rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Characteristic function / moment generating function
$\mathbb{E}_\nu[\exp(i \alpha \Delta h_Z(\sigma, \sigma_0))]$ of the relative height difference
across `Z` with reference matching `σ₀`. -/
noncomputable def dimerHeightMGF (ν : ι → ι → ℝ) (Z : DimerZipper ι) (σ₀ : Equiv.Perm ι)
    (α : ℂ) : ℂ :=
  ∑ σ : Equiv.Perm ι,
    (dimerMatchingProb ν σ : ℂ) * Complex.exp (Complex.I * α * (dimerHeightDiff Z σ σ₀ : ℂ))

/-- Definitional unfolding of `dimerHeightMGF`. -/
theorem dimerHeightMGF_def (ν : ι → ι → ℝ) (Z : DimerZipper ι) (σ₀ : Equiv.Perm ι) (α : ℂ) :
    dimerHeightMGF ν Z σ₀ α =
      ∑ σ : Equiv.Perm ι,
        (dimerMatchingProb ν σ : ℂ) *
          Complex.exp (Complex.I * α * (dimerHeightDiff Z σ σ₀ : ℂ)) := by rfl

/-- Evaluating the height MGF at `α = 0` gives `1` whenever the partition function is nonzero. -/
theorem dimerHeightMGF_zero {ν : ι → ι → ℝ} (hZ : dimerPartitionFunction ν ≠ 0)
    (Z : DimerZipper ι) (σ₀ : Equiv.Perm ι) : dimerHeightMGF ν Z σ₀ 0 = 1 := by
  rw [dimerHeightMGF_def]
  simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_sum,
    sum_dimerMatchingProb_eq_one hZ, Complex.ofReal_one]

/-- The height MGF is invariant under shifting the zipper `Z` by a vertex coboundary. -/
theorem dimerHeightMGF_add_coboundary (ν : ι → ι → ℝ) (Z Z' : DimerZipper ι) (φB φW : ι → ℤ)
    (hZ : ∀ b w, Z'.crossing b w = Z.crossing b w + (φB b - φW w))
    (σ₀ : Equiv.Perm ι) (α : ℂ) :
    dimerHeightMGF ν Z' σ₀ α = dimerHeightMGF ν Z σ₀ α := by
  rw [dimerHeightMGF_def, dimerHeightMGF_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [dimerHeightDiff_add_coboundary Z Z' φB φW hZ σ σ₀]

/-- Changing the reference matching from `σ₀` to `σ₁` multiplies `dimerHeightMGF` by the phase
`exp (I * α * dimerHeightDiff Z σ₀ σ₁)`. -/
theorem dimerHeightMGF_change_ref (ν : ι → ι → ℝ) (Z : DimerZipper ι) (σ₀ σ₁ : Equiv.Perm ι)
    (α : ℂ) :
    dimerHeightMGF ν Z σ₁ α =
      Complex.exp (Complex.I * α * (dimerHeightDiff Z σ₀ σ₁ : ℂ)) * dimerHeightMGF ν Z σ₀ α := by
  rw [dimerHeightMGF_def, dimerHeightMGF_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← dimerHeightDiff_trans Z σ σ₀ σ₁, Int.cast_add, mul_add, Complex.exp_add]; ring

private theorem norm_exp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r

/-- For real `α : ℝ`, the modulus `‖dimerHeightMGF ν Z σ₀ α‖` is independent of the choice of
reference matching `σ₀`. -/
theorem norm_dimerHeightMGF_change_ref (ν : ι → ι → ℝ) (Z : DimerZipper ι) (σ₀ σ₁ : Equiv.Perm ι)
    (α : ℝ) : ‖dimerHeightMGF ν Z σ₁ (α : ℂ)‖ = ‖dimerHeightMGF ν Z σ₀ (α : ℂ)‖ := by
  rw [dimerHeightMGF_change_ref ν Z σ₀ σ₁ (α : ℂ), norm_mul]
  have hphase : Complex.I * (α : ℂ) * (dimerHeightDiff Z σ₀ σ₁ : ℂ) =
      Complex.I * ((α * (dimerHeightDiff Z σ₀ σ₁ : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [hphase, norm_exp_I_mul_real, one_mul]

/-- **Twisted Kasteleyn determinant formula**: under `HasKasteleynPhase`, twisting `K` entrywise
by `u` yields `exp (I * Φ₀)` times the `u`-weighted sum over all perfect matchings. -/
theorem det_scalarTwistedKasteleynBW {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ}
    (hK : HasKasteleynPhase ν K Φ₀) (u : ι → ι → ℂ) :
    (scalarTwistedKasteleynBW K u).det =
      Complex.exp (Complex.I * Φ₀) *
        ∑ σ : Equiv.Perm ι, (dimerMatchingWeight ν σ : ℂ) * ∏ b : ι, u b (σ b) := by
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm ι,
      Equiv.Perm.sign σ • ∏ b : ι, scalarTwistedKasteleynBW K u (σ b) b =
        Complex.exp (Complex.I * Φ₀) *
          ((dimerMatchingWeight ν σ⁻¹ : ℂ) * ∏ b : ι, u b (σ⁻¹ b)) := fun σ ↦ by
    rw [Units.smul_def, zsmul_eq_mul, ← Equiv.Perm.sign_inv σ,
      Fintype.prod_equiv σ
        (fun b ↦ scalarTwistedKasteleynBW K u (σ b) b)
        (fun b ↦ scalarTwistedKasteleynBW K u b (σ⁻¹ b))
        fun b ↦ by rw [show σ⁻¹ (σ b) = b from σ.symm_apply_apply b]]
    simp_rw [scalarTwistedKasteleynBW_apply, Finset.prod_mul_distrib]
    rw [← mul_assoc, hasKasteleynPhase_iff.mp hK σ⁻¹]; ring
  simp_rw [hterm]; rw [← Finset.mul_sum]
  exact congrArg _ (Fintype.sum_equiv (Equiv.inv (Equiv.Perm ι)) _ _ fun _ ↦ rfl)

/-- **Exact zipper determinant formula**: under `HasKasteleynPhase`, twisting `K` by
`zipperWeight Z α` yields `exp (I * Φ₀)` times the `zipperFlux`-weighted partition sum. -/
theorem det_scalarTwistedKasteleynBW_zipperWeight {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ}
    (hK : HasKasteleynPhase ν K Φ₀) (Z : DimerZipper ι) (α : ℂ) :
    (scalarTwistedKasteleynBW K (zipperWeight Z α)).det =
      Complex.exp (Complex.I * Φ₀) *
        ∑ σ : Equiv.Perm ι,
          (dimerMatchingWeight ν σ : ℂ) * Complex.exp (Complex.I * α * (zipperFlux Z σ : ℂ)) := by
  rw [det_scalarTwistedKasteleynBW hK]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ congrArg _ ?_)
  simp_rw [zipperWeight_apply]
  rw [← Complex.exp_sum, ← Finset.mul_sum, zipperFlux_def, Int.cast_sum]

/-- **Determinant ratio equals phase times height MGF**: under `HasKasteleynPhase` and
`0 < dimerPartitionFunction ν`, the ratio of the zipper-twisted determinant to `K.det` equals
`exp (-I * α * zipperOffset Z σ₀)` times `dimerHeightMGF ν Z σ₀ α`. -/
theorem det_ratio_zipperWeight_eq_mgf {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ}
    (hK : HasKasteleynPhase ν K Φ₀) (hZ : 0 < dimerPartitionFunction ν)
    (Z : DimerZipper ι) (σ₀ : Equiv.Perm ι) (α : ℂ) :
    (scalarTwistedKasteleynBW K (zipperWeight Z α)).det / K.det =
      Complex.exp (-Complex.I * α * (zipperOffset Z σ₀ : ℂ)) * dimerHeightMGF ν Z σ₀ α := by
  rw [div_eq_iff (hK.det_ne_zero hZ), det_scalarTwistedKasteleynBW_zipperWeight hK, hK.det_eq,
    dimerHeightMGF_def, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hZc : (dimerPartitionFunction ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  rw [zipperFlux_eq_heightDiff_sub_offset Z σ σ₀, Int.cast_sub, mul_sub, sub_eq_add_neg,
    Complex.exp_add, dimerMatchingProb_def, Complex.ofReal_div]
  have hneg : -(Complex.I * α * (zipperOffset Z σ₀ : ℂ)) =
      -Complex.I * α * (zipperOffset Z σ₀ : ℂ) := by ring
  rw [hneg]; field_simp [hZc]

/-- **Modulus invariance for real `α : ℝ`**: for a $U(1)$ zipper parameter `α : ℝ`, the modulus
of the twisted determinant ratio equals `‖dimerHeightMGF ν Z σ₀ α‖`, independently of the offset
and reference matching `σ₀`. -/
theorem norm_det_ratio_zipperWeight_eq_norm_mgf {ν : ι → ι → ℝ} {K : Matrix ι ι ℂ} {Φ₀ : ℝ}
    (hK : HasKasteleynPhase ν K Φ₀) (hZ : 0 < dimerPartitionFunction ν)
    (Z : DimerZipper ι) (σ₀ : Equiv.Perm ι) (α : ℝ) :
    ‖(scalarTwistedKasteleynBW K (zipperWeight Z (α : ℂ))).det / K.det‖ =
      ‖dimerHeightMGF ν Z σ₀ (α : ℂ)‖ := by
  rw [det_ratio_zipperWeight_eq_mgf hK hZ Z σ₀ (α : ℂ), norm_mul]
  have hphase : -Complex.I * (α : ℂ) * (zipperOffset Z σ₀ : ℂ) =
      Complex.I * ((-(α * (zipperOffset Z σ₀ : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  rw [hphase, norm_exp_I_mul_real, one_mul]

/-- **Scalar $U(1)$ gauge transformation of the twisted determinant**: multiplying edge weights
`u b w` by `exp (I * (θB b - θW w))` multiplies `det (scalarTwistedKasteleynBW K u)` by the global
phase `exp (I * (∑ b, θB b - ∑ w, θW w))`. -/
theorem det_scalarTwistedKasteleynBW_gauge (K : Matrix ι ι ℂ) (u : ι → ι → ℂ) (θB θW : ι → ℝ) :
    (scalarTwistedKasteleynBW K
        (fun b w ↦ u b w * Complex.exp (Complex.I * ((θB b : ℂ) - (θW w : ℂ))))).det =
      Complex.exp (Complex.I * (((∑ b : ι, θB b) - (∑ w : ι, θW w) : ℝ) : ℂ)) *
        (scalarTwistedKasteleynBW K u).det := by
  let dB : ι → ℂ := fun b ↦ Complex.exp (Complex.I * (θB b : ℂ))
  let dW : ι → ℂ := fun w ↦ Complex.exp (-(Complex.I * (θW w : ℂ)))
  have hfac : scalarTwistedKasteleynBW K
        (fun b w ↦ u b w * Complex.exp (Complex.I * ((θB b : ℂ) - (θW w : ℂ)))) =
      Matrix.diagonal dB * scalarTwistedKasteleynBW K u * Matrix.diagonal dW := by
    ext b w
    simp only [scalarTwistedKasteleynBW_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, dB, dW]
    rw [mul_sub, sub_eq_add_neg, Complex.exp_add]; ring
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  simp only [dB, dW]
  rw [← Complex.exp_sum, ← Complex.exp_sum, mul_right_comm, ← Complex.exp_add]
  congr 2
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Complex.ofReal_sub, Complex.ofReal_sum]
  ring

/-- **Scalar $U(1)$ gauge invariance of `‖det‖`**: multiplying edge weights `u b w` by a vertex
phase coboundary `exp (I * (θB b - θW w))` preserves `‖(scalarTwistedKasteleynBW K u).det‖`. -/
theorem norm_det_scalarTwistedKasteleynBW_gauge (K : Matrix ι ι ℂ) (u : ι → ι → ℂ)
    (θB θW : ι → ℝ) :
    ‖(scalarTwistedKasteleynBW K
        (fun b w ↦ u b w * Complex.exp (Complex.I * ((θB b : ℂ) - (θW w : ℂ))))).det‖ =
      ‖(scalarTwistedKasteleynBW K u).det‖ := by
  rw [det_scalarTwistedKasteleynBW_gauge, norm_mul, norm_exp_I_mul_real, one_mul]

/-- For real `α : ℝ`, modifying a zipper by a vertex coboundary preserves
`‖(scalarTwistedKasteleynBW K (zipperWeight Z α)).det‖`. -/
theorem norm_det_scalarTwistedKasteleynBW_zipperWeight_add_coboundary (K : Matrix ι ι ℂ)
    (Z Z' : DimerZipper ι) (φB φW : ι → ℤ)
    (hZ : ∀ b w, Z'.crossing b w = Z.crossing b w + (φB b - φW w)) (α : ℝ) :
    ‖(scalarTwistedKasteleynBW K (zipperWeight Z' (α : ℂ))).det‖ =
      ‖(scalarTwistedKasteleynBW K (zipperWeight Z (α : ℂ))).det‖ := by
  have hwt : zipperWeight Z' (α : ℂ) =
      fun b w ↦ zipperWeight Z (α : ℂ) b w *
        Complex.exp (Complex.I * (((α * (φB b : ℝ) : ℝ) : ℂ) - ((α * (φW w : ℝ) : ℝ) : ℂ))) := by
    ext b w
    simp only [zipperWeight_apply, hZ b w, Int.cast_add, Int.cast_sub, Complex.ofReal_mul,
      Complex.ofReal_intCast]
    rw [← Complex.exp_add]; congr 1; ring
  rw [hwt]
  exact norm_det_scalarTwistedKasteleynBW_gauge K (zipperWeight Z (α : ℂ))
    (fun b ↦ α * (φB b : ℝ)) (fun w ↦ α * (φW w : ℝ))

/-- For real `α : ℝ`, modifying a zipper by a vertex coboundary preserves the modulus of the
twisted determinant ratio `‖(scalarTwistedKasteleynBW K (zipperWeight Z α)).det / K.det‖`. -/
theorem norm_det_ratio_zipperWeight_add_coboundary (K : Matrix ι ι ℂ)
    (Z Z' : DimerZipper ι) (φB φW : ι → ℤ)
    (hZ : ∀ b w, Z'.crossing b w = Z.crossing b w + (φB b - φW w)) (α : ℝ) :
    ‖(scalarTwistedKasteleynBW K (zipperWeight Z' (α : ℂ))).det / K.det‖ =
      ‖(scalarTwistedKasteleynBW K (zipperWeight Z (α : ℂ))).det / K.det‖ := by
  rw [norm_div, norm_div,
    norm_det_scalarTwistedKasteleynBW_zipperWeight_add_coboundary K Z Z' φB φW hZ α]

end ZipperTwist

/-! ### 4. Concrete $2 \times 2$ bipartite example on `kasteleynFinTwo` -/

section ExampleFinTwo

/-- Elementary zipper on `Fin 2` crossing only the edge `(0, 0)` with multiplicity `+1`. -/
def finTwoZipper : DimerZipper (Fin 2) :=
  ⟨fun b w ↦ if b = 0 ∧ w = 0 then 1 else 0⟩

/-- Definitional unfolding of `finTwoZipper`. -/
theorem finTwoZipper_def :
    finTwoZipper = ⟨fun b w ↦ if b = 0 ∧ w = 0 then 1 else 0⟩ := by rfl

/-- Entrywise crossing multiplicity of `finTwoZipper`. -/
@[simp] theorem finTwoZipper_crossing (b w : Fin 2) :
    finTwoZipper.crossing b w = if b = 0 ∧ w = 0 then 1 else 0 := by rfl

/-- The identity matching on `Fin 2` has zipper flux `1` across `finTwoZipper`. -/
theorem zipperFlux_finTwoZipper_one : zipperFlux finTwoZipper 1 = 1 := by
  rw [zipperFlux_def, Fin.sum_univ_two]; simp

/-- The swap matching on `Fin 2` has zipper flux `0` across `finTwoZipper`. -/
theorem zipperFlux_finTwoZipper_swap :
    zipperFlux finTwoZipper (Equiv.swap (0 : Fin 2) 1) = 0 := by
  rw [zipperFlux_def, Fin.sum_univ_two]; simp

/-- Relative to the identity matching, the swap matching on `Fin 2` has height difference `-1`. -/
theorem dimerHeightDiff_finTwoZipper_swap :
    dimerHeightDiff finTwoZipper (Equiv.swap (0 : Fin 2) 1) 1 = -1 := by
  rw [dimerHeightDiff_def, zipperFlux_finTwoZipper_swap, zipperFlux_finTwoZipper_one]; norm_num

/-- The reference offset of `finTwoZipper` with respect to the identity matching is `-1`. -/
theorem zipperOffset_finTwoZipper_one : zipperOffset finTwoZipper 1 = -1 := by
  rw [zipperOffset_def, zipperFlux_finTwoZipper_one]

/-- Exact zipper determinant ratio on `kasteleynFinTwo`: twisting edge `(0, 0)` by `exp (I * α)`
gives determinant ratio `(exp (I * α) + 1) / 2`. -/
theorem det_ratio_kasteleynFinTwo_zipperWeight (α : ℝ) :
    (scalarTwistedKasteleynBW kasteleynFinTwo (zipperWeight finTwoZipper (α : ℂ))).det /
        kasteleynFinTwo.det =
      (Complex.exp (Complex.I * (α : ℂ)) + 1) / 2 := by
  have hdetK : kasteleynFinTwo.det = 2 := by
    rw [kasteleynFinTwo_def, Matrix.det_fin_two]; norm_num
  have hmat : scalarTwistedKasteleynBW kasteleynFinTwo (zipperWeight finTwoZipper (α : ℂ)) =
      !![Complex.exp (Complex.I * (α : ℂ)), (1 : ℂ); -1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [kasteleynFinTwo_apply]
  rw [hdetK, hmat, Matrix.det_fin_two]; simp

/-- Exact modulus of the zipper determinant ratio on `kasteleynFinTwo` equals
`|Real.cos (α / 2)|`. -/
theorem norm_det_ratio_kasteleynFinTwo_zipperWeight (α : ℝ) :
    ‖(scalarTwistedKasteleynBW kasteleynFinTwo (zipperWeight finTwoZipper (α : ℂ))).det /
        kasteleynFinTwo.det‖ = |Real.cos (α / 2)| := by
  rw [det_ratio_kasteleynFinTwo_zipperWeight]
  have hfac : (Complex.exp (Complex.I * (α : ℂ)) + 1) / 2 =
      Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) * (Real.cos (α / 2) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, Complex.ofReal_div, Complex.ofReal_ofNat]
    have h1 : Complex.exp (Complex.I * ((α : ℂ) / 2)) *
          Complex.exp (((α : ℂ) / 2) * Complex.I) = Complex.exp (Complex.I * (α : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (Complex.I * ((α : ℂ) / 2)) *
          Complex.exp (-((α : ℂ) / 2) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero; ring
    rw [← h1, ← h2]; ring
  rw [hfac, norm_mul, norm_exp_I_mul_real, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Evaluation of `norm_det_ratio_zipperWeight_eq_norm_mgf` on the unit-weight `2 × 2` bipartite
square: `‖dimerHeightMGF (fun _ _ ↦ 1) finTwoZipper 1 α‖ = |Real.cos (α / 2)|`. -/
theorem norm_dimerHeightMGF_kasteleynFinTwo_zipperWeight (α : ℝ) :
    ‖dimerHeightMGF (fun _ _ : Fin 2 ↦ (1 : ℝ)) finTwoZipper 1 (α : ℂ)‖ =
      |Real.cos (α / 2)| := by
  have hZ : 0 < dimerPartitionFunction (fun _ _ : Fin 2 ↦ (1 : ℝ)) := by
    rw [dimerPartitionFunction_unit_finTwo]; norm_num
  rw [← norm_det_ratio_zipperWeight_eq_norm_mgf hasKasteleynPhase_kasteleynFinTwo hZ
    finTwoZipper 1 α]
  exact norm_det_ratio_kasteleynFinTwo_zipperWeight α

end ExampleFinTwo

end ProbabilityTheory
