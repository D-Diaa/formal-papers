module

public import PaperLib.Analysis.EllipticBoundarySystems.DirichletNeumann
public import PaperLib.Analysis.RotationalWaterWaves.StreamFormulation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Layer Fluid Domains, Straightening Pullbacks, and Strip Bilinear Forms

Domain geometry, straightening diffeomorphisms, $\mu$-scaled pullback elliptic matrices,
$2 \times 2$ coercivity bounds, strip $L^2$ bilinear forms, and Bochner-to-strip $L^2$ isometries
for planar two-layer fluid domains.

## Main declarations

* `WaterWave.TwoLayer.lowerStrip`, `WaterWave.TwoLayer.upperStrip`,
  `WaterWave.TwoLayer.lowerFluidDomain`, `WaterWave.TwoLayer.upperFluidDomain`: strips & domains.
* `WaterWave.TwoLayer.lowerStraighten`, `WaterWave.TwoLayer.lowerStraightenInv`,
  `WaterWave.TwoLayer.upperStraighten`, `WaterWave.TwoLayer.upperStraightenInv`,
  `WaterWave.TwoLayer.lowerJacobianMatrix`, `WaterWave.TwoLayer.upperJacobianMatrix`:
  straightening maps, Jacobians, and $C^n$ regularity.
* `WaterWave.TwoLayer.lowerMetricMatrix`, `WaterWave.TwoLayer.upperMetricMatrix`,
  `WaterWave.TwoLayer.symmTwoByTwo_quadForm_lower_bound`,
  `WaterWave.TwoLayer.symmTwoByTwo_quadForm_upper_bound`: pullback matrices and coercivity.
* `WaterWave.TwoLayer.twoByTwoQuadBilin`, `WaterWave.TwoLayer.stripEllipticForm`,
  `WaterWave.TwoLayer.isCoercive_stripEllipticForm`: bounded coercive $L^2$ strip bilinear forms.
* `WaterWave.TwoLayer.bochnerL2ToStripL2`, `WaterWave.TwoLayer.inner_bochnerL2ToStripL2`:
  isometry $L^2(I; L^2(\mathbb{R}; F)) \hookrightarrow L^2(\mathbb{R} \times I; F)$.
-/

public section
noncomputable section
namespace WaterWave.TwoLayer
open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

section Domains
/-- Lower reference flat strip $\mathcal{S}_- = \{(x, z) \in \mathbb{R}^2 : -1 < z < 0\}$. -/
@[expose] def lowerStrip : Set (ℝ × ℝ) := {q | -1 < q.2 ∧ q.2 < 0}

/-- Definitional formula for `lowerStrip`. -/
theorem lowerStrip_def : lowerStrip = {q : ℝ × ℝ | -1 < q.2 ∧ q.2 < 0} := rfl

/-- Membership characterization of `lowerStrip`. -/
@[simp, grind =] theorem mem_lowerStrip {q : ℝ × ℝ} : q ∈ lowerStrip ↔ -1 < q.2 ∧ q.2 < 0 := Iff.rfl

/-- Product-set identity `lowerStrip = Set.univ ×ˢ Set.Ioo (-1) 0`. -/
theorem lowerStrip_eq_univ_prod : lowerStrip = Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0 := by ext q; simp

/-- `lowerStrip` is open in $\mathbb{R}^2$. -/
theorem isOpen_lowerStrip : IsOpen lowerStrip :=
  (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)

/-- `lowerStrip` is Borel measurable in $\mathbb{R}^2$. -/
theorem measurableSet_lowerStrip : MeasurableSet lowerStrip := isOpen_lowerStrip.measurableSet

/-- Upper reference half-plane strip $\mathcal{S}_+ = \{(x, z) \in \mathbb{R}^2 : z > 0\}$. -/
@[expose] def upperStrip : Set (ℝ × ℝ) := {q | 0 < q.2}

/-- Definitional formula for `upperStrip`. -/
theorem upperStrip_def : upperStrip = {q : ℝ × ℝ | 0 < q.2} := rfl

/-- Membership characterization of `upperStrip`. -/
@[simp, grind =] theorem mem_upperStrip {q : ℝ × ℝ} : q ∈ upperStrip ↔ 0 < q.2 := Iff.rfl

/-- Product-set identity `upperStrip = Set.univ ×ˢ Set.Ioi 0`. -/
theorem upperStrip_eq_univ_prod : upperStrip = Set.univ ×ˢ Set.Ioi (0 : ℝ) := by ext q; simp

/-- `upperStrip` is open in $\mathbb{R}^2$. -/
theorem isOpen_upperStrip : IsOpen upperStrip := isOpen_lt continuous_const continuous_snd

/-- `upperStrip` is Borel measurable in $\mathbb{R}^2$. -/
theorem measurableSet_upperStrip : MeasurableSet upperStrip := isOpen_upperStrip.measurableSet

/-- Lower fluid domain $\Omega_-(\eta) = \{(x, y) \in \mathbb{R}^2 : -1 < y < \eta(x)\}$. -/
@[expose] def lowerFluidDomain (η : ℝ → ℝ) : Set (ℝ × ℝ) := WaterWave.fluidDomain 1 η

/-- Definitional formula for `lowerFluidDomain`. -/
theorem lowerFluidDomain_def (η : ℝ → ℝ) : lowerFluidDomain η = WaterWave.fluidDomain 1 η := rfl

/-- Membership characterization of `lowerFluidDomain`. -/
@[simp, grind =] theorem mem_lowerFluidDomain {η : ℝ → ℝ} {q : ℝ × ℝ} :
    q ∈ lowerFluidDomain η ↔ -1 < q.2 ∧ q.2 < η q.1 := Iff.rfl

/-- Openness of `lowerFluidDomain η` for continuous $\eta$. -/
theorem isOpen_lowerFluidDomain {η : ℝ → ℝ} (hη : Continuous η) : IsOpen (lowerFluidDomain η) :=
  WaterWave.isOpen_fluidDomain hη

/-- Measurability of `lowerFluidDomain η` for measurable $\eta$. -/
theorem measurableSet_lowerFluidDomain {η : ℝ → ℝ} (hη : Measurable η) :
    MeasurableSet (lowerFluidDomain η) :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (hη.comp measurable_fst))

/-- Upper fluid domain $\Omega_+(\eta) = \{(x, y) \in \mathbb{R}^2 : \eta(x) < y\}$. -/
@[expose] def upperFluidDomain (η : ℝ → ℝ) : Set (ℝ × ℝ) := {q | η q.1 < q.2}

/-- Definitional formula for `upperFluidDomain`. -/
theorem upperFluidDomain_def (η : ℝ → ℝ) : upperFluidDomain η = {q : ℝ × ℝ | η q.1 < q.2} := rfl

/-- Membership characterization of `upperFluidDomain`. -/
@[simp, grind =] theorem mem_upperFluidDomain {η : ℝ → ℝ} {q : ℝ × ℝ} :
    q ∈ upperFluidDomain η ↔ η q.1 < q.2 := Iff.rfl

/-- Openness of `upperFluidDomain η` for continuous $\eta$. -/
theorem isOpen_upperFluidDomain {η : ℝ → ℝ} (hη : Continuous η) : IsOpen (upperFluidDomain η) :=
  isOpen_lt (hη.comp continuous_fst) continuous_snd

/-- Measurability of `upperFluidDomain η` for measurable $\eta$. -/
theorem measurableSet_upperFluidDomain {η : ℝ → ℝ} (hη : Measurable η) :
    MeasurableSet (upperFluidDomain η) :=
  measurableSet_lt (hη.comp measurable_fst) measurable_snd
end Domains

section Straightening
/-- Lower straightening map $\Sigma_-(x, z) = (x, z(1 + \eta(x)) + \eta(x))$. -/
@[expose] def lowerStraighten (η : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1, q.2 * (1 + η q.1) + η q.1)

/-- Definitional formula for `lowerStraighten`. -/
theorem lowerStraighten_def (η : ℝ → ℝ) :
    lowerStraighten η = fun q ↦ (q.1, q.2 * (1 + η q.1) + η q.1) := rfl

/-- Pointwise evaluation of `lowerStraighten`. -/
@[simp, grind =] theorem lowerStraighten_apply (η : ℝ → ℝ) (q : ℝ × ℝ) :
    lowerStraighten η q = (q.1, q.2 * (1 + η q.1) + η q.1) := rfl

/-- Inverse lower straightening map $\Sigma_-^{-1}(x, y) = (x, (y - \eta(x)) / (1 + \eta(x)))$. -/
@[expose] def lowerStraightenInv (η : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, (p.2 - η p.1) / (1 + η p.1))

/-- Definitional formula for `lowerStraightenInv`. -/
theorem lowerStraightenInv_def (η : ℝ → ℝ) :
    lowerStraightenInv η = fun p ↦ (p.1, (p.2 - η p.1) / (1 + η p.1)) := rfl

/-- Pointwise evaluation of `lowerStraightenInv`. -/
@[simp, grind =] theorem lowerStraightenInv_apply (η : ℝ → ℝ) (p : ℝ × ℝ) :
    lowerStraightenInv η p = (p.1, (p.2 - η p.1) / (1 + η p.1)) := rfl

/-- Upper straightening map $\Sigma_+(x, z) = (x, z + \eta(x))$. -/
@[expose] def upperStraighten (η : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1, q.2 + η q.1)

/-- Definitional formula for `upperStraighten`. -/
theorem upperStraighten_def (η : ℝ → ℝ) : upperStraighten η = fun q ↦ (q.1, q.2 + η q.1) := rfl

/-- Pointwise evaluation of `upperStraighten`. -/
@[simp, grind =] theorem upperStraighten_apply (η : ℝ → ℝ) (q : ℝ × ℝ) :
    upperStraighten η q = (q.1, q.2 + η q.1) := rfl

/-- Inverse upper straightening map $\Sigma_+^{-1}(x, y) = (x, y - \eta(x))$. -/
@[expose] def upperStraightenInv (η : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 - η p.1)

/-- Definitional formula for `upperStraightenInv`. -/
theorem upperStraightenInv_def (η : ℝ → ℝ) :
    upperStraightenInv η = fun p ↦ (p.1, p.2 - η p.1) := rfl

/-- Pointwise evaluation of `upperStraightenInv`. -/
@[simp, grind =] theorem upperStraightenInv_apply (η : ℝ → ℝ) (p : ℝ × ℝ) :
    upperStraightenInv η p = (p.1, p.2 - η p.1) := rfl

/-- Under $\eta > -1$, `lowerStraighten η` maps `lowerStrip` into `lowerFluidDomain η`. -/
theorem mapsTo_lowerStraighten {η : ℝ → ℝ} (hη : ∀ x, -1 < η x) :
    MapsTo (lowerStraighten η) lowerStrip (lowerFluidDomain η) := by
  rintro ⟨x, z⟩ ⟨hz₁, hz₂⟩
  have hp : 0 < 1 + η x := by linarith [hη x]
  have h1 : 0 < (z + 1) * (1 + η x) := mul_pos (by linarith) hp
  have h2 : z * (1 + η x) < 0 := mul_neg_of_neg_of_pos hz₂ hp
  exact ⟨by dsimp; linarith, by dsimp; linarith⟩

/-- `lowerStraightenInv η` maps `lowerFluidDomain η` into `lowerStrip`. -/
theorem mapsTo_lowerStraightenInv (η : ℝ → ℝ) :
    MapsTo (lowerStraightenInv η) (lowerFluidDomain η) lowerStrip := by
  rintro ⟨x, y⟩ ⟨hy₁, hy₂⟩; have hp : 0 < 1 + η x := by linarith
  exact ⟨by dsimp; rw [lt_div_iff₀ hp]; linarith, by dsimp; rw [div_lt_iff₀ hp]; linarith⟩

/-- Global left-inverse property for `lowerStraightenInv η` when $1 + \eta \neq 0$. -/
theorem lowerStraightenInv_lowerStraighten {η : ℝ → ℝ} (hη : ∀ x, 1 + η x ≠ 0) (q : ℝ × ℝ) :
    lowerStraightenInv η (lowerStraighten η q) = q := by ext <;> simp [hη q.1]

/-- Global right-inverse property for `lowerStraightenInv η` when $1 + \eta \neq 0$. -/
theorem lowerStraighten_lowerStraightenInv {η : ℝ → ℝ} (hη : ∀ x, 1 + η x ≠ 0) (p : ℝ × ℝ) :
    lowerStraighten η (lowerStraightenInv η p) = p := by
  ext <;> simp [div_mul_cancel₀ _ (hη p.1)]

/-- `upperStraighten η` maps `upperStrip` into `upperFluidDomain η`. -/
theorem mapsTo_upperStraighten (η : ℝ → ℝ) :
    MapsTo (upperStraighten η) upperStrip (upperFluidDomain η) := fun ⟨_, _⟩ hz ↦ by simpa using hz

/-- `upperStraightenInv η` maps `upperFluidDomain η` into `upperStrip`. -/
theorem mapsTo_upperStraightenInv (η : ℝ → ℝ) :
    MapsTo (upperStraightenInv η) (upperFluidDomain η) upperStrip :=
  fun ⟨_, _⟩ hy ↦ by simpa [sub_pos] using hy

/-- Global left-inverse property for `upperStraightenInv η`. -/
theorem upperStraightenInv_upperStraighten (η : ℝ → ℝ) (q : ℝ × ℝ) :
    upperStraightenInv η (upperStraighten η q) = q := by ext <;> simp

/-- Global right-inverse property for `upperStraightenInv η`. -/
theorem upperStraighten_upperStraightenInv (η : ℝ → ℝ) (p : ℝ × ℝ) :
    upperStraighten η (upperStraightenInv η p) = p := by ext <;> simp

/-- Continuous linear map $\mathbb{R}^2 \to \mathbb{R}^2$ associated to a $2 \times 2$ matrix. -/
@[expose] def prodLinearOfMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (M 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (M 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Definitional formula for `prodLinearOfMatrix`. -/
theorem prodLinearOfMatrix_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    prodLinearOfMatrix M =
      (M 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (M 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl

/-- Pointwise action of `prodLinearOfMatrix M`. -/
@[simp, grind =] theorem prodLinearOfMatrix_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    prodLinearOfMatrix M v = (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2) := by
  simp [prodLinearOfMatrix_def, smul_eq_mul]

/-- Jacobian matrix $D\Sigma_-(q)$ of `lowerStraighten`. -/
@[expose] def lowerJacobianMatrix (η η' : ℝ → ℝ) (q : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else (if j = 0 then (q.2 + 1) * η' q.1 else 1 + η q.1)

/-- Definitional formula for `lowerJacobianMatrix`. -/
theorem lowerJacobianMatrix_def (η η' : ℝ → ℝ) (q : ℝ × ℝ) :
    lowerJacobianMatrix η η' q = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 0)
      else (if j = 0 then (q.2 + 1) * η' q.1 else 1 + η q.1) := rfl

/-- Entry evaluation of `lowerJacobianMatrix`. -/
@[simp, grind =] theorem lowerJacobianMatrix_apply (η η' : ℝ → ℝ) (q : ℝ × ℝ) (i j : Fin 2) :
    lowerJacobianMatrix η η' q i j = if i = 0 then (if j = 0 then 1 else 0)
      else (if j = 0 then (q.2 + 1) * η' q.1 else 1 + η q.1) := rfl

/-- Jacobian matrix $D\Sigma_+(q)$ of `upperStraighten`. -/
@[expose] def upperJacobianMatrix (η' : ℝ → ℝ) (q : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then η' q.1 else 1)

/-- Definitional formula for `upperJacobianMatrix`. -/
theorem upperJacobianMatrix_def (η' : ℝ → ℝ) (q : ℝ × ℝ) :
    upperJacobianMatrix η' q = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then η' q.1 else 1) := rfl

/-- Entry evaluation of `upperJacobianMatrix`. -/
@[simp, grind =] theorem upperJacobianMatrix_apply (η' : ℝ → ℝ) (q : ℝ × ℝ) (i j : Fin 2) :
    upperJacobianMatrix η' q i j =
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then η' q.1 else 1) := rfl

/-- Fréchet derivative of `lowerStraighten η` at `q`. -/
theorem hasFDerivAt_lowerStraighten {η η' : ℝ → ℝ} {q : ℝ × ℝ} (hη : HasDerivAt η (η' q.1) q.1) :
    HasFDerivAt (lowerStraighten η) (prodLinearOfMatrix (lowerJacobianMatrix η η' q)) q := by
  have hη_p := hη.hasFDerivAt.comp q hasFDerivAt_fst
  have h2 := (hasFDerivAt_snd.mul ((hasFDerivAt_const (1 : ℝ) q).add hη_p)).add hη_p
  refine (hasFDerivAt_fst.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  ext <;> [simp; (simp [smul_eq_mul]; ring)]

/-- Fréchet derivative of `upperStraighten η` at `q`. -/
theorem hasFDerivAt_upperStraighten {η η' : ℝ → ℝ} {q : ℝ × ℝ} (hη : HasDerivAt η (η' q.1) q.1) :
    HasFDerivAt (upperStraighten η) (prodLinearOfMatrix (upperJacobianMatrix η' q)) q := by
  have h2 := hasFDerivAt_snd.add (hη.hasFDerivAt.comp q hasFDerivAt_fst)
  refine (hasFDerivAt_fst.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  ext <;> simp [add_comm, mul_comm]

/-- $C^n$ regularity of `lowerStraighten η` when $\eta$ is $C^n$. -/
theorem contDiff_lowerStraighten {n : WithTop ℕ∞} {η : ℝ → ℝ} (hη : ContDiff ℝ n η) :
    ContDiff ℝ n (lowerStraighten η) :=
  let hc : ContDiff ℝ n (fun q : ℝ × ℝ ↦ η q.1) := hη.comp contDiff_fst
  contDiff_fst.prodMk ((contDiff_snd.mul (contDiff_const.add hc)).add hc)

/-- $C^n$ regularity of `upperStraighten η` when $\eta$ is $C^n$. -/
theorem contDiff_upperStraighten {n : WithTop ℕ∞} {η : ℝ → ℝ} (hη : ContDiff ℝ n η) :
    ContDiff ℝ n (upperStraighten η) :=
  contDiff_fst.prodMk (contDiff_snd.add (hη.comp contDiff_fst))

/-- Determinant of `lowerJacobianMatrix η η' q` is $1 + \eta(q_1)$. -/
@[simp] theorem det_lowerJacobianMatrix (η η' : ℝ → ℝ) (q : ℝ × ℝ) :
    (lowerJacobianMatrix η η' q).det = 1 + η q.1 := by rw [Matrix.det_fin_two]; simp

/-- Determinant of `upperJacobianMatrix η' q` is $1$. -/
@[simp] theorem det_upperJacobianMatrix (η' : ℝ → ℝ) (q : ℝ × ℝ) :
    (upperJacobianMatrix η' q).det = 1 := by rw [Matrix.det_fin_two]; simp
end Straightening

section MetricMatrices
/-- $\mu$-scaled pullback elliptic matrix in `lowerStrip`. -/
@[expose] def lowerMetricMatrix (μ : ℝ) (η η' : ℝ → ℝ) (q : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 + η q.1 else -(Real.sqrt μ * (q.2 + 1) * η' q.1))
    else (if j = 0 then -(Real.sqrt μ * (q.2 + 1) * η' q.1)
      else (1 + μ * (q.2 + 1) ^ 2 * (η' q.1) ^ 2) / (1 + η q.1))

/-- Definitional formula for `lowerMetricMatrix`. -/
theorem lowerMetricMatrix_def (μ : ℝ) (η η' : ℝ → ℝ) (q : ℝ × ℝ) :
    lowerMetricMatrix μ η η' q = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 + η q.1 else -(Real.sqrt μ * (q.2 + 1) * η' q.1))
      else (if j = 0 then -(Real.sqrt μ * (q.2 + 1) * η' q.1)
        else (1 + μ * (q.2 + 1) ^ 2 * (η' q.1) ^ 2) / (1 + η q.1)) := rfl

/-- Entry evaluation of `lowerMetricMatrix`. -/
@[simp, grind =] theorem lowerMetricMatrix_apply (μ : ℝ) (η η' : ℝ → ℝ) (q : ℝ × ℝ) (i j : Fin 2) :
    lowerMetricMatrix μ η η' q i j =
      if i = 0 then (if j = 0 then 1 + η q.1 else -(Real.sqrt μ * (q.2 + 1) * η' q.1))
      else (if j = 0 then -(Real.sqrt μ * (q.2 + 1) * η' q.1)
        else (1 + μ * (q.2 + 1) ^ 2 * (η' q.1) ^ 2) / (1 + η q.1)) := rfl

/-- $\mu$-scaled pullback elliptic matrix in `upperStrip`. -/
@[expose] def upperMetricMatrix (μ : ℝ) (η' : ℝ → ℝ) (q : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else -(Real.sqrt μ * η' q.1))
    else (if j = 0 then -(Real.sqrt μ * η' q.1) else 1 + μ * (η' q.1) ^ 2)

/-- Definitional formula for `upperMetricMatrix`. -/
theorem upperMetricMatrix_def (μ : ℝ) (η' : ℝ → ℝ) (q : ℝ × ℝ) :
    upperMetricMatrix μ η' q = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else -(Real.sqrt μ * η' q.1))
      else (if j = 0 then -(Real.sqrt μ * η' q.1) else 1 + μ * (η' q.1) ^ 2) := rfl

/-- Entry evaluation of `upperMetricMatrix`. -/
@[simp, grind =] theorem upperMetricMatrix_apply (μ : ℝ) (η' : ℝ → ℝ) (q : ℝ × ℝ) (i j : Fin 2) :
    upperMetricMatrix μ η' q i j = if i = 0 then (if j = 0 then 1 else -(Real.sqrt μ * η' q.1))
      else (if j = 0 then -(Real.sqrt μ * η' q.1) else 1 + μ * (η' q.1) ^ 2) := rfl

/-- Symmetry of `lowerMetricMatrix`. -/
theorem isSymm_lowerMetricMatrix (μ : ℝ) (η η' : ℝ → ℝ) (q : ℝ × ℝ) :
    (lowerMetricMatrix μ η η' q).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Symmetry of `upperMetricMatrix`. -/
theorem isSymm_upperMetricMatrix (μ : ℝ) (η' : ℝ → ℝ) (q : ℝ × ℝ) :
    (upperMetricMatrix μ η' q).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Determinant of `lowerMetricMatrix` is $1$ when $\mu \ge 0$ and $1 + \eta(q_1) \neq 0$. -/
theorem det_lowerMetricMatrix {μ : ℝ} (hμ : 0 ≤ μ) {η η' : ℝ → ℝ} {q : ℝ × ℝ}
    (hη : 1 + η q.1 ≠ 0) : (lowerMetricMatrix μ η η' q).det = 1 := by
  rw [Matrix.det_fin_two]; simp [mul_div_cancel₀ _ hη]
  linear_combination -((q.2 + 1) ^ 2 * η' q.1 ^ 2) * Real.mul_self_sqrt hμ

/-- Determinant of `upperMetricMatrix` is $1$ when $\mu \ge 0$. -/
theorem det_upperMetricMatrix {μ : ℝ} (hμ : 0 ≤ μ) (η' : ℝ → ℝ) (q : ℝ × ℝ) :
    (upperMetricMatrix μ η' q).det = 1 := by
  rw [Matrix.det_fin_two]; simp
  linear_combination -(η' q.1 ^ 2) * Real.mul_self_sqrt hμ

/-- Trace of `lowerMetricMatrix`. -/
theorem trace_lowerMetricMatrix (μ : ℝ) (η η' : ℝ → ℝ) (q : ℝ × ℝ) :
    (lowerMetricMatrix μ η η' q).trace =
      (1 + η q.1) + (1 + μ * (q.2 + 1) ^ 2 * (η' q.1) ^ 2) / (1 + η q.1) := by
  rw [Matrix.trace_fin_two]; simp

/-- Trace of `upperMetricMatrix`. -/
theorem trace_upperMetricMatrix (μ : ℝ) (η' : ℝ → ℝ) (q : ℝ × ℝ) :
    (upperMetricMatrix μ η' q).trace = 2 + μ * (η' q.1) ^ 2 := by
  rw [Matrix.trace_fin_two]; simp; ring

/-- At $\eta = 0$, $\eta' = 0$, `lowerMetricMatrix` equals $1$. -/
@[simp] theorem lowerMetricMatrix_zero (μ : ℝ) (q : ℝ × ℝ) : lowerMetricMatrix μ 0 0 q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- At $\eta' = 0$, `upperMetricMatrix` equals $1$. -/
@[simp] theorem upperMetricMatrix_zero (μ : ℝ) (q : ℝ × ℝ) : upperMetricMatrix μ 0 q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Lower quadratic-form bound for a symmetric $2 \times 2$ matrix with positive trace. -/
theorem symmTwoByTwo_quadForm_lower_bound (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hSym : A 0 1 = A 1 0) (hT : 0 < A.trace) (v : ℝ × ℝ) :
    (A.det / A.trace) * (v.1 ^ 2 + v.2 ^ 2) ≤
      A 0 0 * v.1 ^ 2 + 2 * A 0 1 * v.1 * v.2 + A 1 1 * v.2 ^ 2 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hT, Matrix.trace_fin_two, Matrix.det_fin_two]
  have hid : (A 0 0 * v.1 ^ 2 + 2 * A 0 1 * v.1 * v.2 + A 1 1 * v.2 ^ 2) * (A 0 0 + A 1 1) -
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (v.1 ^ 2 + v.2 ^ 2) =
      (A 0 0 * v.1 + A 0 1 * v.2) ^ 2 + (A 1 0 * v.1 + A 1 1 * v.2) ^ 2 := by rw [hSym]; ring
  nlinarith [sq_nonneg (A 0 0 * v.1 + A 0 1 * v.2), sq_nonneg (A 1 0 * v.1 + A 1 1 * v.2)]

/-- Upper quadratic bound for a symmetric $2 \times 2$ matrix ($A_{00} > 0$, $\det A \ge 0$). -/
theorem symmTwoByTwo_quadForm_upper_bound (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hSym : A 0 1 = A 1 0) (h00 : 0 < A 0 0) (hDet : 0 ≤ A.det) (v : ℝ × ℝ) :
    A 0 0 * v.1 ^ 2 + 2 * A 0 1 * v.1 * v.2 + A 1 1 * v.2 ^ 2 ≤
      A.trace * (v.1 ^ 2 + v.2 ^ 2) := by
  rw [Matrix.trace_fin_two]; rw [Matrix.det_fin_two, hSym] at hDet
  have hid : A 0 0 * ((A 0 0 + A 1 1) * (v.1 ^ 2 + v.2 ^ 2) -
      (A 0 0 * v.1 ^ 2 + 2 * A 0 1 * v.1 * v.2 + A 1 1 * v.2 ^ 2)) =
      (A 0 0 * v.2 - A 0 1 * v.1) ^ 2 + (A 0 0 * A 1 1 - A 1 0 * A 1 0) * v.1 ^ 2 := by
    rw [hSym]; ring
  nlinarith [sq_nonneg (A 0 0 * v.2 - A 0 1 * v.1), mul_nonneg hDet (sq_nonneg v.1)]

/-- Lower quadratic-form bound for a symmetric $2 \times 2$ matrix (`Matrix.IsSymm`) with
positive trace. -/
theorem symmTwoByTwo_quadForm_lower_bound_of_isSymm {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hSym : A.IsSymm) (hT : 0 < A.trace) (v : ℝ × ℝ) :
    (A.det / A.trace) * (v.1 ^ 2 + v.2 ^ 2) ≤
      A 0 0 * v.1 ^ 2 + 2 * A 0 1 * v.1 * v.2 + A 1 1 * v.2 ^ 2 :=
  symmTwoByTwo_quadForm_lower_bound A (hSym.apply 1 0) hT v

/-- Upper quadratic-form bound for a symmetric $2 \times 2$ matrix (`Matrix.IsSymm`,
$A_{00} > 0$, $\det A \ge 0$). -/
theorem symmTwoByTwo_quadForm_upper_bound_of_isSymm {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hSym : A.IsSymm) (h00 : 0 < A 0 0) (hDet : 0 ≤ A.det) (v : ℝ × ℝ) :
    A 0 0 * v.1 ^ 2 + 2 * A 0 1 * v.1 * v.2 + A 1 1 * v.2 ^ 2 ≤
      A.trace * (v.1 ^ 2 + v.2 ^ 2) :=
  symmTwoByTwo_quadForm_upper_bound A (hSym.apply 1 0) h00 hDet v

private lemma lowerMetricMatrix_trace_bounds {μ hmin M₀ M₁ : ℝ} (hμ : 0 ≤ μ)
    (hmin_pos : 0 < hmin) {η η' : ℝ → ℝ} (hη_min : ∀ x, hmin ≤ 1 + η x)
    (hη_ub : ∀ x, |η x| ≤ M₀) (hη'_ub : ∀ x, |η' x| ≤ M₁) {q : ℝ × ℝ} (hq : q ∈ lowerStrip) :
    0 < (lowerMetricMatrix μ η η' q).trace ∧
      (lowerMetricMatrix μ η η' q).trace ≤ (1 + M₀) + (1 + μ * M₁ ^ 2) / hmin := by
  have hη_pos : 0 < 1 + η q.1 := hmin_pos.trans_le (hη_min q.1)
  have hq2_sq : (q.2 + 1) ^ 2 ≤ 1 := by rcases hq with ⟨_, _⟩; nlinarith
  have hη'_sq : (η' q.1) ^ 2 ≤ M₁ ^ 2 := by have := abs_le.mp (hη'_ub q.1); nlinarith
  have hnum : 1 + μ * (q.2 + 1) ^ 2 * (η' q.1) ^ 2 ≤ 1 + μ * M₁ ^ 2 := by
    nlinarith [mul_le_mul hq2_sq hη'_sq (sq_nonneg _) zero_le_one]
  rw [trace_lowerMetricMatrix]
  exact ⟨by positivity, add_le_add (by linarith [(abs_le.mp (hη_ub q.1)).2])
    (div_le_div₀ (by positivity) hnum hmin_pos (hη_min q.1))⟩

/-- Uniform lower coercivity of `lowerMetricMatrix` on `lowerStrip`. -/
theorem lowerMetricMatrix_quadForm_lower_bound {μ hmin M₀ M₁ : ℝ} (hμ : 0 ≤ μ)
    (hmin_pos : 0 < hmin) {η η' : ℝ → ℝ} (hη_min : ∀ x, hmin ≤ 1 + η x)
    (hη_ub : ∀ x, |η x| ≤ M₀) (hη'_ub : ∀ x, |η' x| ≤ M₁) {q : ℝ × ℝ} (hq : q ∈ lowerStrip)
    (v : ℝ × ℝ) :
    (1 / ((1 + M₀) + (1 + μ * M₁ ^ 2) / hmin)) * (v.1 ^ 2 + v.2 ^ 2) ≤
      lowerMetricMatrix μ η η' q 0 0 * v.1 ^ 2 + 2 * lowerMetricMatrix μ η η' q 0 1 * v.1 * v.2 +
        lowerMetricMatrix μ η η' q 1 1 * v.2 ^ 2 := by
  obtain ⟨hT_pos, hT_ub⟩ := lowerMetricMatrix_trace_bounds hμ hmin_pos hη_min hη_ub hη'_ub hq
  have hb := symmTwoByTwo_quadForm_lower_bound_of_isSymm
    (isSymm_lowerMetricMatrix μ η η' q) hT_pos v
  rw [det_lowerMetricMatrix hμ (hmin_pos.trans_le (hη_min q.1)).ne'] at hb
  exact (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hT_pos hT_ub)
    (by positivity)).trans hb

/-- Uniform upper quadratic-form bound for `lowerMetricMatrix` on `lowerStrip`. -/
theorem lowerMetricMatrix_quadForm_upper_bound {μ hmin M₀ M₁ : ℝ} (hμ : 0 ≤ μ)
    (hmin_pos : 0 < hmin) {η η' : ℝ → ℝ} (hη_min : ∀ x, hmin ≤ 1 + η x)
    (hη_ub : ∀ x, |η x| ≤ M₀) (hη'_ub : ∀ x, |η' x| ≤ M₁) {q : ℝ × ℝ} (hq : q ∈ lowerStrip)
    (v : ℝ × ℝ) :
    lowerMetricMatrix μ η η' q 0 0 * v.1 ^ 2 + 2 * lowerMetricMatrix μ η η' q 0 1 * v.1 * v.2 +
        lowerMetricMatrix μ η η' q 1 1 * v.2 ^ 2 ≤
      ((1 + M₀) + (1 + μ * M₁ ^ 2) / hmin) * (v.1 ^ 2 + v.2 ^ 2) := by
  obtain ⟨_, hT_ub⟩ := lowerMetricMatrix_trace_bounds hμ hmin_pos hη_min hη_ub hη'_ub hq
  have hη_pos : 0 < 1 + η q.1 := hmin_pos.trans_le (hη_min q.1)
  have hdet : 0 ≤ (lowerMetricMatrix μ η η' q).det := by
    rw [det_lowerMetricMatrix hμ hη_pos.ne']; exact zero_le_one
  exact (symmTwoByTwo_quadForm_upper_bound_of_isSymm
    (isSymm_lowerMetricMatrix μ η η' q) (by simpa using hη_pos) hdet v).trans
    (mul_le_mul_of_nonneg_right hT_ub (by positivity))

/-- Uniform entrywise bound for `lowerMetricMatrix` on `lowerStrip`. -/
theorem lowerMetricMatrix_entry_abs_le {μ hmin M₀ M₁ : ℝ} (hμ : 0 ≤ μ) (hmin_pos : 0 < hmin)
    {η η' : ℝ → ℝ} (hη_min : ∀ x, hmin ≤ 1 + η x) (hη_ub : ∀ x, |η x| ≤ M₀)
    (hη'_ub : ∀ x, |η' x| ≤ M₁) {q : ℝ × ℝ} (hq : q ∈ lowerStrip) (i j : Fin 2) :
    |lowerMetricMatrix μ η η' q i j| ≤
      max (1 + M₀) (max (Real.sqrt μ * M₁) ((1 + μ * M₁ ^ 2) / hmin)) := by
  have hη_pos : 0 < 1 + η q.1 := hmin_pos.trans_le (hη_min q.1)
  have hq2_abs : |q.2 + 1| ≤ 1 := abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hq2_sq : (q.2 + 1) ^ 2 ≤ 1 := by rcases hq with ⟨_, _⟩; nlinarith
  have hη'_sq : (η' q.1) ^ 2 ≤ M₁ ^ 2 := by have := abs_le.mp (hη'_ub q.1); nlinarith
  have hM₁ : 0 ≤ M₁ := (abs_nonneg (η' q.1)).trans (hη'_ub q.1)
  have hoff : Real.sqrt μ * |q.2 + 1| * |η' q.1| ≤ Real.sqrt μ * M₁ := by
    have h1 : Real.sqrt μ * |q.2 + 1| ≤ Real.sqrt μ := by
      simpa using mul_le_mul_of_nonneg_left hq2_abs (Real.sqrt_nonneg μ)
    exact (mul_le_mul_of_nonneg_left (hη'_ub q.1) (by positivity)).trans
      (mul_le_mul_of_nonneg_right h1 hM₁)
  fin_cases i <;> fin_cases j <;>
    simp only [lowerMetricMatrix_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, abs_neg, abs_mul]
  · rw [abs_of_pos hη_pos]
    exact le_trans (by linarith [(abs_le.mp (hη_ub q.1)).2]) (le_max_left _ _)
  · rw [abs_of_nonneg (Real.sqrt_nonneg μ)]
    exact hoff.trans (le_max_of_le_right (le_max_left _ _))
  · rw [abs_of_nonneg (Real.sqrt_nonneg μ)]
    exact hoff.trans (le_max_of_le_right (le_max_left _ _))
  · rw [abs_of_nonneg (div_nonneg (by positivity) hη_pos.le)]
    refine (div_le_div₀ (by positivity) ?_ hmin_pos (hη_min q.1)).trans
      (le_max_of_le_right (le_max_right _ _))
    nlinarith [mul_le_mul hq2_sq hη'_sq (sq_nonneg _) zero_le_one]

/-- Uniform lower coercivity of `upperMetricMatrix` on $\mathbb{R}^2$. -/
theorem upperMetricMatrix_quadForm_lower_bound {μ M₁ : ℝ} (hμ : 0 ≤ μ) {η' : ℝ → ℝ}
    (hη'_ub : ∀ x, |η' x| ≤ M₁) (q : ℝ × ℝ) (v : ℝ × ℝ) :
    (1 / (2 + μ * M₁ ^ 2)) * (v.1 ^ 2 + v.2 ^ 2) ≤
      upperMetricMatrix μ η' q 0 0 * v.1 ^ 2 + 2 * upperMetricMatrix μ η' q 0 1 * v.1 * v.2 +
        upperMetricMatrix μ η' q 1 1 * v.2 ^ 2 := by
  have hT_pos : 0 < (upperMetricMatrix μ η' q).trace := by rw [trace_upperMetricMatrix]; positivity
  have hη'_sq : (η' q.1) ^ 2 ≤ M₁ ^ 2 := by have := abs_le.mp (hη'_ub q.1); nlinarith
  have hT_ub : (upperMetricMatrix μ η' q).trace ≤ 2 + μ * M₁ ^ 2 := by
    rw [trace_upperMetricMatrix]; nlinarith
  have hb := symmTwoByTwo_quadForm_lower_bound_of_isSymm
    (isSymm_upperMetricMatrix μ η' q) hT_pos v
  rw [det_upperMetricMatrix hμ η' q] at hb
  exact (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hT_pos hT_ub)
    (by positivity)).trans hb

/-- Uniform upper quadratic-form bound for `upperMetricMatrix`. -/
theorem upperMetricMatrix_quadForm_upper_bound {μ M₁ : ℝ} (hμ : 0 ≤ μ) {η' : ℝ → ℝ}
    (hη'_ub : ∀ x, |η' x| ≤ M₁) (q : ℝ × ℝ) (v : ℝ × ℝ) :
    upperMetricMatrix μ η' q 0 0 * v.1 ^ 2 + 2 * upperMetricMatrix μ η' q 0 1 * v.1 * v.2 +
        upperMetricMatrix μ η' q 1 1 * v.2 ^ 2 ≤
      (2 + μ * M₁ ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
  have hη'_sq : (η' q.1) ^ 2 ≤ M₁ ^ 2 := by have := abs_le.mp (hη'_ub q.1); nlinarith
  have hT_ub : (upperMetricMatrix μ η' q).trace ≤ 2 + μ * M₁ ^ 2 := by
    rw [trace_upperMetricMatrix]; nlinarith
  have hdet : 0 ≤ (upperMetricMatrix μ η' q).det := by
    rw [det_upperMetricMatrix hμ η' q]; exact zero_le_one
  exact (symmTwoByTwo_quadForm_upper_bound_of_isSymm
    (isSymm_upperMetricMatrix μ η' q) (by simp) hdet v).trans
    (mul_le_mul_of_nonneg_right hT_ub (by positivity))

/-- Uniform entrywise bound for `upperMetricMatrix`. -/
theorem upperMetricMatrix_entry_abs_le {μ M₁ : ℝ} (hμ : 0 ≤ μ) {η' : ℝ → ℝ}
    (hη'_ub : ∀ x, |η' x| ≤ M₁) (q : ℝ × ℝ) (i j : Fin 2) :
    |upperMetricMatrix μ η' q i j| ≤ max (Real.sqrt μ * M₁) (1 + μ * M₁ ^ 2) := by
  have hη'_sq : (η' q.1) ^ 2 ≤ M₁ ^ 2 := by have := abs_le.mp (hη'_ub q.1); nlinarith
  fin_cases i <;> fin_cases j <;>
    simp only [upperMetricMatrix_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, abs_one, abs_neg, abs_mul]
  · exact le_trans (by linarith [mul_nonneg hμ (sq_nonneg M₁)]) (le_max_right _ _)
  · rw [abs_of_nonneg (Real.sqrt_nonneg μ)]
    exact (mul_le_mul_of_nonneg_left (hη'_ub q.1) (Real.sqrt_nonneg μ)).trans (le_max_left _ _)
  · rw [abs_of_nonneg (Real.sqrt_nonneg μ)]
    exact (mul_le_mul_of_nonneg_left (hη'_ub q.1) (Real.sqrt_nonneg μ)).trans (le_max_left _ _)
  · rw [abs_of_nonneg (by positivity)]
    exact (by nlinarith : 1 + μ * (η' q.1) ^ 2 ≤ 1 + μ * M₁ ^ 2).trans (le_max_right _ _)
end MetricMatrices

section StripEllipticForm
/-- Pointwise $2 \times 2$ bilinear form $\sum_{i, j} A_{ij} u_j v_i$ on `WithLp 2 (ℝ × ℝ)`. -/
@[expose] def twoByTwoQuadBilin (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : WithLp 2 (ℝ × ℝ)) : ℝ :=
  A 0 0 * u.fst * v.fst + A 0 1 * u.snd * v.fst + A 1 0 * u.fst * v.snd + A 1 1 * u.snd * v.snd

/-- Definitional formula for `twoByTwoQuadBilin`. -/
theorem twoByTwoQuadBilin_def (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : WithLp 2 (ℝ × ℝ)) :
    twoByTwoQuadBilin A u v = A 0 0 * u.fst * v.fst + A 0 1 * u.snd * v.fst +
      A 1 0 * u.fst * v.snd + A 1 1 * u.snd * v.snd := rfl

/-- Pointwise evaluation of `twoByTwoQuadBilin`. -/
@[simp, grind =] theorem twoByTwoQuadBilin_apply (A : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : WithLp 2 (ℝ × ℝ)) : twoByTwoQuadBilin A u v = A 0 0 * u.fst * v.fst +
      A 0 1 * u.snd * v.fst + A 1 0 * u.fst * v.snd + A 1 1 * u.snd * v.snd := rfl

/-- Diagonal evaluation of `twoByTwoQuadBilin` for a symmetric matrix. -/
theorem twoByTwoQuadBilin_self_of_isSymm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (v : WithLp 2 (ℝ × ℝ)) : twoByTwoQuadBilin A v v =
      A 0 0 * v.fst ^ 2 + 2 * A 0 1 * v.fst * v.snd + A 1 1 * v.snd ^ 2 := by
  have h10 : A 1 0 = A 0 1 := hA.apply 0 1; simp only [twoByTwoQuadBilin_apply, h10]; ring

private lemma abs_coord_le_norm (u : WithLp 2 (ℝ × ℝ)) : |u.fst| ≤ ‖u‖ ∧ |u.snd| ≤ ‖u‖ := by
  have hsq : u.fst ^ 2 + u.snd ^ 2 = ‖u‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (WithLp.prod_norm_sq_eq_of_L2 u).symm
  refine ⟨?_, ?_⟩ <;> rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, ← hsq] <;>
    linarith [sq_nonneg u.fst, sq_nonneg u.snd]

private lemma abs_twoByTwoQuadBilin_le {A : Matrix (Fin 2) (Fin 2) ℝ} {M : ℝ}
    (hM : ∀ i j, |A i j| ≤ M) (u v : WithLp 2 (ℝ × ℝ)) :
    |twoByTwoQuadBilin A u v| ≤ 4 * max M 0 * ‖u‖ * ‖v‖ := by
  obtain ⟨hu1, hu2⟩ := abs_coord_le_norm u; obtain ⟨hv1, hv2⟩ := abs_coord_le_norm v
  have hb (i j : Fin 2) : |A i j| ≤ max M 0 := (hM i j).trans (le_max_left _ _)
  have hm0 : 0 ≤ max M 0 := le_max_right _ _
  calc |twoByTwoQuadBilin A u v|
      ≤ |A 0 0 * u.fst * v.fst| + |A 0 1 * u.snd * v.fst| +
          |A 1 0 * u.fst * v.snd| + |A 1 1 * u.snd * v.snd| := by
        grw [twoByTwoQuadBilin_apply, abs_add_le, abs_add_le, abs_add_le]
    _ = |A 0 0| * |u.fst| * |v.fst| + |A 0 1| * |u.snd| * |v.fst| +
          |A 1 0| * |u.fst| * |v.snd| + |A 1 1| * |u.snd| * |v.snd| := by simp only [abs_mul]
    _ ≤ 4 * max M 0 * ‖u‖ * ‖v‖ := by
      have h00 : |A 0 0| * |u.fst| * |v.fst| ≤ max M 0 * ‖u‖ * ‖v‖ := by
        gcongr; exact hb 0 0
      have h01 : |A 0 1| * |u.snd| * |v.fst| ≤ max M 0 * ‖u‖ * ‖v‖ := by
        gcongr; exact hb 0 1
      have h10 : |A 1 0| * |u.fst| * |v.snd| ≤ max M 0 * ‖u‖ * ‖v‖ := by
        gcongr; exact hb 1 0
      have h11 : |A 1 1| * |u.snd| * |v.snd| ≤ max M 0 * ‖u‖ * ‖v‖ := by
        gcongr; exact hb 1 1
      linarith

private lemma aEStronglyMeasurable_twoByTwoQuadBilin {S : Set (ℝ × ℝ)}
    {P : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hP_meas : ∀ i j, AEStronglyMeasurable (fun q ↦ P q i j) (volume.restrict S))
    (g₁ g₂ : Lp (WithLp 2 (ℝ × ℝ)) 2 (volume.restrict S)) :
    AEStronglyMeasurable (fun q ↦ twoByTwoQuadBilin (P q) (g₁ q) (g₂ q))
      (volume.restrict S) := by
  have hf1 :=
    (WithLp.fstL 2 ℝ ℝ ℝ).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g₁)
  have hs1 :=
    (WithLp.sndL 2 ℝ ℝ ℝ).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g₁)
  have hf2 :=
    (WithLp.fstL 2 ℝ ℝ ℝ).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g₂)
  have hs2 :=
    (WithLp.sndL 2 ℝ ℝ ℝ).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g₂)
  have hsum := ((((hP_meas 0 0).mul hf1).mul hf2).add (((hP_meas 0 1).mul hs1).mul hf2)).add
    ((((hP_meas 1 0).mul hf1).mul hs2).add (((hP_meas 1 1).mul hs1).mul hs2))
  exact hsum.congr
    (Filter.Eventually.of_forall fun q ↦ by simp [twoByTwoQuadBilin_apply, add_assoc])

private lemma norm_mul_norm_integrable_and_le {S : Set (ℝ × ℝ)}
    (g₁ g₂ : Lp (WithLp 2 (ℝ × ℝ)) 2 (volume.restrict S)) :
    Integrable (fun q ↦ ‖g₁ q‖ * ‖g₂ q‖) (volume.restrict S) ∧
      ∫ q in S, ‖g₁ q‖ * ‖g₂ q‖ ≤ ‖g₁‖ * ‖g₂‖ := by
  let n₁ := (Lp.memLp g₁).norm.toLp (fun q ↦ ‖g₁ q‖)
  let n₂ := (Lp.memLp g₂).norm.toLp (fun q ↦ ‖g₂ q‖)
  have h1 := (Lp.memLp g₁).norm.coeFn_toLp; have h2 := (Lp.memLp g₂).norm.coeFn_toLp
  have hn1 : ‖n₁‖ = ‖g₁‖ := by
    rw [Lp.norm_toLp _ (Lp.memLp g₁).norm, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable g₁)]
  have hn2 : ‖n₂‖ = ‖g₂‖ := by
    rw [Lp.norm_toLp _ (Lp.memLp g₂).norm, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable g₂)]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) n₁ n₂).congr ?_, ?_⟩
  · filter_upwards [h1, h2] with q hq1 hq2; simp [n₁, n₂, hq1, hq2, RCLike.inner_apply, mul_comm]
  · have heq : ∫ q in S, ‖g₁ q‖ * ‖g₂ q‖ = ⟪n₁, n₂⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [h1, h2] with q hq1 hq2; simp [n₁, n₂, hq1, hq2, RCLike.inner_apply, mul_comm]
    rw [heq, ← hn1, ← hn2]; exact real_inner_le_norm n₁ n₂

private lemma integrable_twoByTwoQuadBilin {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {P : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hP_meas : ∀ i j, AEStronglyMeasurable (fun q ↦ P q i j) (volume.restrict S))
    {M : ℝ} (hP_bdd : ∀ q ∈ S, ∀ i j, |P q i j| ≤ M)
    (g₁ g₂ : Lp (WithLp 2 (ℝ × ℝ)) 2 (volume.restrict S)) :
    Integrable (fun q ↦ twoByTwoQuadBilin (P q) (g₁ q) (g₂ q)) (volume.restrict S) := by
  refine (((norm_mul_norm_integrable_and_le g₁ g₂).1).const_mul (4 * max M 0)).mono'
    (aEStronglyMeasurable_twoByTwoQuadBilin hP_meas g₁ g₂) ?_
  filter_upwards [ae_restrict_mem hS] with q hq
  simpa [Real.norm_eq_abs, mul_assoc] using abs_twoByTwoQuadBilin_le (hP_bdd q hq) (g₁ q) (g₂ q)

/-- Continuous bilinear form on `L²(S; WithLp 2 (ℝ × ℝ))` induced by a measurable uniformly
bounded $2 \times 2$ matrix field $P$. -/
def stripEllipticForm {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (P : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hP_meas : ∀ i j, AEStronglyMeasurable (fun q ↦ P q i j) (volume.restrict S))
    {M : ℝ} (hP_bdd : ∀ q ∈ S, ∀ i j, |P q i j| ≤ M) :
    Lp (WithLp 2 (ℝ × ℝ)) 2 (volume.restrict S) →L[ℝ]
      Lp (WithLp 2 (ℝ × ℝ)) 2 (volume.restrict S) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun g₁ ↦
        { toFun := fun g₂ ↦ ∫ q in S, twoByTwoQuadBilin (P q) (g₁ q) (g₂ q)
          map_add' := fun g₂ g₂' ↦ by
            rw [← integral_add (integrable_twoByTwoQuadBilin hS hP_meas hP_bdd g₁ g₂)
              (integrable_twoByTwoQuadBilin hS hP_meas hP_bdd g₁ g₂')]
            refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add g₂ g₂'] with q hq
            simp only [twoByTwoQuadBilin_apply, hq, Pi.add_apply, WithLp.add_fst, WithLp.add_snd]
            ring
          map_smul' := fun c g₂ ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
            refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_smul c g₂] with q hq
            simp only [twoByTwoQuadBilin_apply, hq, Pi.smul_apply, WithLp.smul_fst,
              WithLp.smul_snd, smul_eq_mul]; ring }
      map_add' := fun g₁ g₁' ↦ by
        ext g₂; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← integral_add (integrable_twoByTwoQuadBilin hS hP_meas hP_bdd g₁ g₂)
          (integrable_twoByTwoQuadBilin hS hP_meas hP_bdd g₁' g₂)]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add g₁ g₁'] with q hq
        simp only [twoByTwoQuadBilin_apply, hq, Pi.add_apply, WithLp.add_fst, WithLp.add_snd]; ring
      map_smul' := fun c g₁ ↦ by
        ext g₂; simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_smul c g₁] with q hq
        simp only [twoByTwoQuadBilin_apply, hq, Pi.smul_apply, WithLp.smul_fst,
          WithLp.smul_snd, smul_eq_mul]; ring }
    (4 * max M 0) fun g₁ g₂ ↦ by
      change ‖∫ q in S, twoByTwoQuadBilin (P q) (g₁ q) (g₂ q)‖ ≤ 4 * max M 0 * ‖g₁‖ * ‖g₂‖
      have hm : 0 ≤ 4 * max M 0 := by positivity
      calc ‖∫ q in S, twoByTwoQuadBilin (P q) (g₁ q) (g₂ q)‖
          ≤ ∫ q in S, ‖twoByTwoQuadBilin (P q) (g₁ q) (g₂ q)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ q in S, 4 * max M 0 * (‖g₁ q‖ * ‖g₂ q‖) := by
          refine integral_mono_ae (integrable_twoByTwoQuadBilin hS hP_meas hP_bdd g₁ g₂).norm
            (((norm_mul_norm_integrable_and_le g₁ g₂).1).const_mul (4 * max M 0)) ?_
          filter_upwards [ae_restrict_mem hS] with q hq
          simpa [Real.norm_eq_abs, mul_assoc] using
            abs_twoByTwoQuadBilin_le (hP_bdd q hq) (g₁ q) (g₂ q)
        _ = 4 * max M 0 * ∫ q in S, ‖g₁ q‖ * ‖g₂ q‖ := integral_const_mul _ _
        _ ≤ 4 * max M 0 * (‖g₁‖ * ‖g₂‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_norm_integrable_and_le g₁ g₂).2 hm
        _ = 4 * max M 0 * ‖g₁‖ * ‖g₂‖ := by ring

/-- Pointwise integral formula for `stripEllipticForm`. -/
@[simp, grind =] theorem stripEllipticForm_apply {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {P : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {hP_meas : ∀ i j, AEStronglyMeasurable (fun q ↦ P q i j) (volume.restrict S)}
    {M : ℝ} {hP_bdd : ∀ q ∈ S, ∀ i j, |P q i j| ≤ M}
    (g₁ g₂ : Lp (WithLp 2 (ℝ × ℝ)) 2 (volume.restrict S)) :
    stripEllipticForm hS P hP_meas hP_bdd g₁ g₂ =
      ∫ q in S, twoByTwoQuadBilin (P q) (g₁ q) (g₂ q) := by
  rw [stripEllipticForm, LinearMap.mkContinuous₂_apply]; rfl

/-- Symmetry of `stripEllipticForm` when `P q` is symmetric on `S`. -/
theorem stripEllipticForm_symm {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {P : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {hP_meas : ∀ i j, AEStronglyMeasurable (fun q ↦ P q i j) (volume.restrict S)}
    {M : ℝ} {hP_bdd : ∀ q ∈ S, ∀ i j, |P q i j| ≤ M}
    (hSym : ∀ q ∈ S, (P q).IsSymm) (g₁ g₂ : Lp (WithLp 2 (ℝ × ℝ)) 2 (volume.restrict S)) :
    stripEllipticForm hS P hP_meas hP_bdd g₁ g₂ = stripEllipticForm hS P hP_meas hP_bdd g₂ g₁ := by
  simp only [stripEllipticForm_apply]; refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hS] with q hq
  have h10 : P q 1 0 = P q 0 1 := (hSym q hq).apply 0 1
  simp only [twoByTwoQuadBilin_apply, h10]; ring

/-- Uniform pointwise coercivity implies coercivity of `stripEllipticForm`. -/
theorem isCoercive_stripEllipticForm {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {P : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {hP_meas : ∀ i j, AEStronglyMeasurable (fun q ↦ P q i j) (volume.restrict S)}
    {M c₀ : ℝ} {hP_bdd : ∀ q ∈ S, ∀ i j, |P q i j| ≤ M} (hc₀ : 0 < c₀)
    (hcoer : ∀ q ∈ S, ∀ v : WithLp 2 (ℝ × ℝ), c₀ * ‖v‖ ^ 2 ≤ twoByTwoQuadBilin (P q) v v) :
    IsCoercive (stripEllipticForm hS P hP_meas hP_bdd) := by
  refine ⟨c₀, hc₀, fun g ↦ ?_⟩; rw [stripEllipticForm_apply]
  have hnorm : ‖g‖ ^ 2 = ∫ q in S, ‖g q‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ real_inner_self_eq_norm_sq _)
  have hint : Integrable (fun q ↦ c₀ * ‖g q‖ ^ 2) (volume.restrict S) :=
    ((L2.integrable_inner (𝕜 := ℝ) g g).congr
      (Filter.Eventually.of_forall fun q ↦ real_inner_self_eq_norm_sq _)).const_mul c₀
  have hle : ∫ q in S, c₀ * ‖g q‖ ^ 2 ≤ ∫ q in S, twoByTwoQuadBilin (P q) (g q) (g q) := by
    refine integral_mono_ae hint (integrable_twoByTwoQuadBilin hS hP_meas hP_bdd g g) ?_
    filter_upwards [ae_restrict_mem hS] with q hq; exact hcoer q hq (g q)
  rw [integral_const_mul, ← hnorm, sq, ← mul_assoc] at hle; exact hle
end StripEllipticForm

section BochnerToStrip
private def simpleFuncSubmodule (𝕜 F : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (I : Set ℝ) :
    Submodule 𝕜 (Lp (Lp F 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict I)) where
  carrier := (Lp.simpleFunc (Lp F 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict I) :
    Set _)
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' c _ := by
    rintro ⟨s, hs⟩; refine ⟨c • s, ?_⟩
    change AEEqFun.mk ⇑(c • s) _ = c • _; rw [← hs]; exact (AEEqFun.smul_mk c s _).symm

private def toSF {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {I : Set ℝ} (f : simpleFuncSubmodule 𝕜 F I) :
    Lp.simpleFunc (Lp F 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict I) := ⟨f.1, f.2⟩

private lemma denseRange_simpleFuncSubmodule (𝕜 F : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (I : Set ℝ) :
    DenseRange (simpleFuncSubmodule 𝕜 F I).subtype := by
  have hrange : Set.range (simpleFuncSubmodule 𝕜 F I).subtype =
      (Lp.simpleFunc (Lp F 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict I) :
        Set _) :=
    Set.ext fun x ↦ ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  rw [DenseRange, hrange]
  exact Lp.simpleFunc.dense (E := Lp F 2 (volume : Measure ℝ)) (p := (2 : ℝ≥0∞))
    (μ := (volume : Measure ℝ).restrict I) (by norm_num)

private def simpleFuncEval {F : Type*} [NormedAddCommGroup F]
    (s : SimpleFunc ℝ (Lp F 2 (volume : Measure ℝ))) (p : ℝ × ℝ) : F := (s p.2 : ℝ → F) p.1

private lemma stronglyMeasurable_simpleFuncEval {F : Type*} [NormedAddCommGroup F]
    (s : SimpleFunc ℝ (Lp F 2 (volume : Measure ℝ))) : StronglyMeasurable (simpleFuncEval s) := by
  have heq : simpleFuncEval s = fun p : ℝ × ℝ ↦
      ∑ c ∈ s.range, (Set.univ ×ˢ (s ⁻¹' {c})).indicator
        (fun q : ℝ × ℝ ↦ (c : ℝ → F) q.1) p := by
    ext ⟨x, z⟩
    classical
    simp [simpleFuncEval, Set.indicator_apply, s.mem_range_self z, eq_comm]
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum s.range fun c _ ↦
    ((Lp.stronglyMeasurable c).comp_measurable measurable_fst).indicator
      (MeasurableSet.univ.prod (s.measurableSet_fiber c))

private lemma volume_restrict_univ_prod (I : Set ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ I) =
      (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict I) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private lemma ae_prod_of_ae_snd_ae_fst {F : Type*} [NormedAddCommGroup F] {I : Set ℝ}
    {u v : ℝ × ℝ → F} (hu : StronglyMeasurable u) (hv : StronglyMeasurable v)
    (h : ∀ᵐ z ∂((volume : Measure ℝ).restrict I),
      (fun x ↦ u (x, z)) =ᵐ[volume] (fun x ↦ v (x, z))) :
    u =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ I)] v := by
  rw [volume_restrict_univ_prod]
  have hswap : MeasurableSet {q : ℝ × ℝ | u q.swap = v q.swap} :=
    (hu.measurableSet_eq_fun hv).preimage measurable_swap
  exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ).restrict I)).quasiMeasurePreserving.ae
    ((Measure.ae_prod_iff_ae_ae hswap).mpr h)

private lemma eLpNorm_simpleFuncEval {F : Type*} [NormedAddCommGroup F] (I : Set ℝ)
    (s : SimpleFunc ℝ (Lp F 2 (volume : Measure ℝ))) :
    eLpNorm (simpleFuncEval s) 2 ((volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ I)) =
      eLpNorm (⇑s) 2 ((volume : Measure ℝ).restrict I) := by
  have hsm := stronglyMeasurable_simpleFuncEval s
  rw [volume_restrict_univ_prod,
    eLpNorm_eq_eLpNorm' two_ne_zero (by norm_num) hsm.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' two_ne_zero (by norm_num) s.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
  congr 1; simp only [ENNReal.toReal_ofNat]
  rw [MeasureTheory.lintegral_prod_symm _ (hsm.eNorm.aemeasurable.pow_const 2)]
  refine lintegral_congr fun z ↦ ?_
  rw [MeasureTheory.Lp.eNorm_def (s z),
    eLpNorm_eq_eLpNorm' two_ne_zero (by norm_num) (Lp.aestronglyMeasurable (s z)),
    eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat]; rw [← ENNReal.rpow_mul]; norm_num; simp [simpleFuncEval]

private lemma memLp_simpleFuncEval {F : Type*} [NormedAddCommGroup F] {I : Set ℝ}
    (f : Lp.simpleFunc (Lp F 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict I)) :
    MemLp (simpleFuncEval (Lp.simpleFunc.toSimpleFunc f)) 2
      ((volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ I)) := by
  rw [MemLp, eLpNorm_simpleFuncEval, eLpNorm_congr_ae (Lp.simpleFunc.toSimpleFunc_eq_toFun f)]
  exact Lp.eLpNorm_lt_top (f : Lp (Lp F 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict I))

private def simpleFuncToStripLinearMap (𝕜 F : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (I : Set ℝ) :
    simpleFuncSubmodule 𝕜 F I →ₗ[𝕜]
      Lp F 2 ((volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ I)) where
  toFun f := (memLp_simpleFuncEval (toSF f)).toLp
    (simpleFuncEval (Lp.simpleFunc.toSimpleFunc (toSF f)))
  map_add' f g := by
    apply Lp.ext
    have hfg : toSF (f + g) = toSF f + toSF g := rfl
    have hae : simpleFuncEval (Lp.simpleFunc.toSimpleFunc (toSF (f + g))) =ᵐ[
        (volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ I)]
        fun p ↦ simpleFuncEval (Lp.simpleFunc.toSimpleFunc (toSF f)) p +
          simpleFuncEval (Lp.simpleFunc.toSimpleFunc (toSF g)) p := by
      refine ae_prod_of_ae_snd_ae_fst (stronglyMeasurable_simpleFuncEval _)
        ((stronglyMeasurable_simpleFuncEval _).add (stronglyMeasurable_simpleFuncEval _)) ?_
      filter_upwards [Lp.simpleFunc.add_toSimpleFunc (toSF f) (toSF g)] with z hz
      change (⇑(Lp.simpleFunc.toSimpleFunc (toSF (f + g)) z) : ℝ → F) =ᵐ[volume]
        fun x ↦ (Lp.simpleFunc.toSimpleFunc (toSF f) z) x +
          (Lp.simpleFunc.toSimpleFunc (toSF g) z) x
      rw [hfg, hz, Pi.add_apply]; exact Lp.coeFn_add _ _
    filter_upwards [(memLp_simpleFuncEval (toSF (f + g))).coeFn_toLp,
      Lp.coeFn_add ((memLp_simpleFuncEval (toSF f)).toLp _)
        ((memLp_simpleFuncEval (toSF g)).toLp _),
      (memLp_simpleFuncEval (toSF f)).coeFn_toLp,
      (memLp_simpleFuncEval (toSF g)).coeFn_toLp, hae] with p h1 h2 h3 h4 h5
    simp only [h1, h2, Pi.add_apply, h3, h4, h5]
  map_smul' c f := by
    apply Lp.ext
    have hs : Lp.simpleFunc.toSimpleFunc (toSF (c • f)) =ᵐ[(volume : Measure ℝ).restrict I]
        fun z ↦ c • Lp.simpleFunc.toSimpleFunc (toSF f) z := by
      filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun (toSF (c • f)),
        Lp.simpleFunc.toSimpleFunc_eq_toFun (toSF f), Lp.coeFn_smul c f.1] with z h1 h2 h3
      rw [h1, h2]
      change (↑(c • f.1) : ℝ → Lp F 2 (volume : Measure ℝ)) z = c • (f.1 : ℝ → _) z
      rw [h3, Pi.smul_apply]
    have hae : simpleFuncEval (Lp.simpleFunc.toSimpleFunc (toSF (c • f))) =ᵐ[
        (volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ I)]
        fun p ↦ c • simpleFuncEval (Lp.simpleFunc.toSimpleFunc (toSF f)) p := by
      refine ae_prod_of_ae_snd_ae_fst (stronglyMeasurable_simpleFuncEval _)
        ((stronglyMeasurable_simpleFuncEval _).const_smul c) ?_
      filter_upwards [hs] with z hz
      change (⇑(Lp.simpleFunc.toSimpleFunc (toSF (c • f)) z) : ℝ → F) =ᵐ[volume]
        fun x ↦ c • (Lp.simpleFunc.toSimpleFunc (toSF f) z) x
      rw [hz]; exact Lp.coeFn_smul c _
    filter_upwards [(memLp_simpleFuncEval (toSF (c • f))).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_simpleFuncEval (toSF f)).toLp _),
      (memLp_simpleFuncEval (toSF f)).coeFn_toLp, hae] with p h1 h2 h3 h4
    simp only [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4]

private lemma norm_simpleFuncToStripLinearMap (𝕜 F : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (I : Set ℝ) (f : simpleFuncSubmodule 𝕜 F I) :
    ‖simpleFuncToStripLinearMap 𝕜 F I f‖ = ‖(simpleFuncSubmodule 𝕜 F I).subtype f‖ := by
  simp only [simpleFuncToStripLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_subtype]
  rw [Lp.norm_toLp _ (memLp_simpleFuncEval (toSF f)), eLpNorm_simpleFuncEval, Lp.norm_def]
  congr 1; exact eLpNorm_congr_ae (Lp.simpleFunc.toSimpleFunc_eq_toFun (toSF f))

/-- Isometric embedding $L^2(I; L^2(\mathbb{R}; F)) \hookrightarrow L^2(\mathbb{R} \times I; F)$. -/
def bochnerL2ToStripL2 (𝕜 F : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (I : Set ℝ) :
    Lp (Lp F 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict I) →ₗᵢ[𝕜]
      Lp F 2 ((volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ I)) :=
  (simpleFuncToStripLinearMap 𝕜 F I).extendOfIsometry
    (denseRange_simpleFuncSubmodule 𝕜 F I) (norm_simpleFuncToStripLinearMap 𝕜 F I)

/-- Norm preservation for `bochnerL2ToStripL2`. -/
theorem norm_bochnerL2ToStripL2 {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {I : Set ℝ}
    (f : Lp (Lp F 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict I)) :
    ‖bochnerL2ToStripL2 𝕜 F I f‖ = ‖f‖ := (bochnerL2ToStripL2 𝕜 F I).norm_map f

/-- Inner-product preservation for `bochnerL2ToStripL2`. -/
theorem inner_bochnerL2ToStripL2 {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] {I : Set ℝ}
    (f g : Lp (Lp F 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict I)) :
    ⟪bochnerL2ToStripL2 𝕜 F I f, bochnerL2ToStripL2 𝕜 F I g⟫_𝕜 = ∫ z in I, ⟪f z, g z⟫_𝕜 := by
  rw [(bochnerL2ToStripL2 𝕜 F I).inner_map_map f g, L2.inner_def]

/-- Pointwise a.e. action of `bochnerL2ToStripL2` on an `Lp` simple function slice family. -/
theorem bochnerL2ToStripL2_simpleFunc {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {I : Set ℝ}
    (s : Lp.simpleFunc (Lp F 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict I)) :
    (bochnerL2ToStripL2 𝕜 F I (s : Lp (Lp F 2 (volume : Measure ℝ)) 2
        ((volume : Measure ℝ).restrict I)) : ℝ × ℝ → F) =ᵐ[
        (volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ I)]
      fun p ↦ (Lp.simpleFunc.toSimpleFunc s p.2 : ℝ → F) p.1 := by
  let x : simpleFuncSubmodule 𝕜 F I := ⟨s.1, s.2⟩
  have hx : (simpleFuncSubmodule 𝕜 F I).subtype x = (s : Lp _ 2 _) := rfl
  have heq : bochnerL2ToStripL2 𝕜 F I (s : Lp _ 2 _) = simpleFuncToStripLinearMap 𝕜 F I x := by
    rw [← hx]; exact LinearMap.extendOfIsometry_eq (simpleFuncToStripLinearMap 𝕜 F I)
      (denseRange_simpleFuncSubmodule 𝕜 F I) (norm_simpleFuncToStripLinearMap 𝕜 F I) x
  rw [heq]; exact (memLp_simpleFuncEval s).coeFn_toLp

/-- Exact `MemLp.toLp` unfolding of `bochnerL2ToStripL2` on an `Lp` simple function slice
family. -/
theorem bochnerL2ToStripL2_simpleFunc_eq_toLp {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {I : Set ℝ}
    (s : Lp.simpleFunc (Lp F 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict I))
    (hmem : MemLp (fun p : ℝ × ℝ ↦ (Lp.simpleFunc.toSimpleFunc s p.2 : ℝ → F) p.1) 2
      ((volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ I))) :
    bochnerL2ToStripL2 𝕜 F I (s : Lp (Lp F 2 (volume : Measure ℝ)) 2
        ((volume : Measure ℝ).restrict I)) =
      hmem.toLp _ :=
  Lp.ext ((bochnerL2ToStripL2_simpleFunc s).trans hmem.coeFn_toLp.symm)

/-- Unfolding uniqueness characterization of `bochnerL2ToStripL2`:
`(bochnerL2ToStripL2 𝕜 F I).toContinuousLinearMap` is the unique continuous `𝕜`-linear map
mapping every `Lp` simple function `s` to the `L²` equivalence class of `(x, z) ↦ s(z)(x)`. -/
theorem bochnerL2ToStripL2_def {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (I : Set ℝ)
    (T : Lp (Lp F 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict I) →L[𝕜]
      Lp F 2 ((volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ I)))
    (hT : ∀ s : Lp.simpleFunc (Lp F 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict I),
      (T (s : Lp (Lp F 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict I)) :
          ℝ × ℝ → F) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ I)]
        fun p ↦ (Lp.simpleFunc.toSimpleFunc s p.2 : ℝ → F) p.1) :
    (bochnerL2ToStripL2 𝕜 F I).toContinuousLinearMap = T := by
  ext1 f
  refine (denseRange_simpleFuncSubmodule 𝕜 F I).induction_on f
    (isClosed_eq (bochnerL2ToStripL2 𝕜 F I).continuous T.continuous) fun x ↦ ?_
  exact Lp.ext ((bochnerL2ToStripL2_simpleFunc (toSF x)).trans (hT (toSF x)).symm)

/-- Sequential `Lp`-simple approximation unfolding equivalence for `bochnerL2ToStripL2`. -/
theorem bochnerL2ToStripL2_eq_iff {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {I : Set ℝ}
    (f : Lp (Lp F 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict I))
    (g : Lp F 2 ((volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ I))) :
    bochnerL2ToStripL2 𝕜 F I f = g ↔
      ∀ (s : ℕ → Lp.simpleFunc (Lp F 2 (volume : Measure ℝ)) 2
          ((volume : Measure ℝ).restrict I))
        (hmem : ∀ n, MemLp
          (fun p : ℝ × ℝ ↦ (Lp.simpleFunc.toSimpleFunc (s n) p.2 : ℝ → F) p.1) 2
          ((volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ I))),
        Filter.Tendsto (fun n ↦ (s n : Lp (Lp F 2 (volume : Measure ℝ)) 2
          ((volume : Measure ℝ).restrict I))) Filter.atTop (nhds f) →
        Filter.Tendsto (fun n ↦ (hmem n).toLp _) Filter.atTop (nhds g) := by
  constructor
  · rintro rfl s hmem hs
    have hcont := (bochnerL2ToStripL2 𝕜 F I).continuous.tendsto f
    refine (hcont.comp hs).congr fun n ↦ ?_
    exact bochnerL2ToStripL2_simpleFunc_eq_toLp (s n) (hmem n)
  · intro hlim
    obtain ⟨u, hu_mem, hu_tend⟩ :=
      mem_closure_iff_seq_limit.1 (denseRange_simpleFuncSubmodule 𝕜 F I f)
    choose v hv using hu_mem
    let s : ℕ → Lp.simpleFunc (Lp F 2 (volume : Measure ℝ)) 2
        ((volume : Measure ℝ).restrict I) := fun n ↦ toSF (v n)
    have hs_tend : Filter.Tendsto (fun n ↦ (s n : Lp (Lp F 2 (volume : Measure ℝ)) 2
        ((volume : Measure ℝ).restrict I))) Filter.atTop (nhds f) := by
      refine hu_tend.congr fun n ↦ ?_
      exact (hv n).symm
    have hmem : ∀ n, MemLp
        (fun p : ℝ × ℝ ↦ (Lp.simpleFunc.toSimpleFunc (s n) p.2 : ℝ → F) p.1) 2
        ((volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ I)) :=
      fun n ↦ memLp_simpleFuncEval (s n)
    have h1 : Filter.Tendsto (fun n ↦ (hmem n).toLp _) Filter.atTop
        (nhds (bochnerL2ToStripL2 𝕜 F I f)) := by
      have hcont := (bochnerL2ToStripL2 𝕜 F I).continuous.tendsto f
      refine (hcont.comp hs_tend).congr fun n ↦ ?_
      exact bochnerL2ToStripL2_simpleFunc_eq_toLp (s n) (hmem n)
    exact tendsto_nhds_unique h1 (hlim s hmem hs_tend)

/-- Pointwise a.e. action of `bochnerL2ToStripL2` on an indicator slice `indicatorConstLp`. -/
theorem bochnerL2ToStripL2_indicatorConstLp {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {I t : Set ℝ}
    (ht : MeasurableSet t) (hμt : ((volume : Measure ℝ).restrict I) t ≠ (⊤ : ℝ≥0∞))
    (u : Lp F 2 (volume : Measure ℝ)) :
    (bochnerL2ToStripL2 𝕜 F I (indicatorConstLp 2 ht hμt u) : ℝ × ℝ → F) =ᵐ[
        (volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ I)]
      fun p ↦ t.indicator (fun _ ↦ u p.1) p.2 := by
  classical
  let s := Lp.simpleFunc.indicatorConst 2 ht hμt u
  have hs_coe : (s : Lp (Lp F 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict I)) =
      indicatorConstLp 2 ht hμt u := rfl
  have heq_ind : (fun p : ℝ × ℝ ↦ t.indicator (fun _ ↦ u p.1) p.2) =
      (Set.univ ×ˢ t).indicator (fun p : ℝ × ℝ ↦ u p.1) := by
    ext ⟨x, z⟩; by_cases hz : z ∈ t <;> simp [hz]
  have hs_ae : (fun p : ℝ × ℝ ↦ (Lp.simpleFunc.toSimpleFunc s p.2 : ℝ → F) p.1) =ᵐ[
      (volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ I)]
      fun p ↦ t.indicator (fun _ ↦ u p.1) p.2 := by
    have hsm_rhs : StronglyMeasurable (fun p : ℝ × ℝ ↦ t.indicator (fun _ ↦ u p.1) p.2) := by
      rw [heq_ind]
      exact ((Lp.stronglyMeasurable u).comp_measurable measurable_fst).indicator
        (MeasurableSet.univ.prod ht)
    refine ae_prod_of_ae_snd_ae_fst (stronglyMeasurable_simpleFuncEval _) hsm_rhs ?_
    filter_upwards [Lp.simpleFunc.toSimpleFunc_indicatorConst ht hμt u] with z hz
    rw [hz]; by_cases hzt : z ∈ t <;> simp [hzt]
  exact (hs_coe ▸ bochnerL2ToStripL2_simpleFunc s).trans hs_ae
end BochnerToStrip

end WaterWave.TwoLayer
end
