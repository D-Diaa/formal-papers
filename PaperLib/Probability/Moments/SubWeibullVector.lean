module

public import PaperLib.Probability.Moments.OrliczPsiNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Sub-Weibull Random Vectors and Isotropic Random Vectors

Theory of the directional exponential Orlicz quasi-norm
$\|X\|_{\psi_\theta} = \sup_{\|a\| = 1} \|\langle X, a\rangle\|_{\psi_\theta}$ for random vectors
taking values in a real inner product space, together with isotropic random vectors satisfying
$\mathbb{E}[\langle Y, a\rangle^2] = \|a\|^2$ for all $a \in E$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace ProbabilityTheory

/-! ### Directional $\psi_\theta$ Orlicz quasi-norm for random vectors -/

section VecOrliczPsiNorm

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The extended directional $\psi_\theta$ Orlicz quasi-norm of a random vector $X : \Omega \to E$
under $\mu$, defined as $\sup_{\|a\| = 1} \|\langle X, a\rangle\|_{\psi_\theta}$. -/
def eVecOrliczPsiNorm (θ : ℝ) (X : Ω → E) (μ : Measure Ω) : ℝ≥0∞ :=
  ⨆ (a : E) (_ : ‖a‖ = 1), eOrliczPsiNorm θ (fun ω ↦ ⟪X ω, a⟫_ℝ) μ

/-- Definitional expansion of `ProbabilityTheory.eVecOrliczPsiNorm`. -/
lemma eVecOrliczPsiNorm_def (θ : ℝ) (X : Ω → E) (μ : Measure Ω) : eVecOrliczPsiNorm θ X μ =
    ⨆ (a : E) (_ : ‖a‖ = 1), eOrliczPsiNorm θ (fun ω ↦ ⟪X ω, a⟫_ℝ) μ := by rfl

/-- The real-valued directional $\psi_\theta$ Orlicz quasi-norm of a random vector $X$ under
$\mu$. -/
def vecOrliczPsiNorm (θ : ℝ) (X : Ω → E) (μ : Measure Ω) : ℝ :=
  (eVecOrliczPsiNorm θ X μ).toReal

/-- Definitional expansion of `ProbabilityTheory.vecOrliczPsiNorm`. -/
lemma vecOrliczPsiNorm_def (θ : ℝ) (X : Ω → E) (μ : Measure Ω) :
    vecOrliczPsiNorm θ X μ = (eVecOrliczPsiNorm θ X μ).toReal := by rfl

/-- Membership of a random vector $X$ in the directional sub-Weibull Orlicz class of order
$\theta$, meaning `eVecOrliczPsiNorm θ X μ ≠ ⊤`. -/
def MemVecOrliczPsi (θ : ℝ) (X : Ω → E) (μ : Measure Ω) : Prop :=
  eVecOrliczPsiNorm θ X μ ≠ ⊤

/-- Definitional expansion of `ProbabilityTheory.MemVecOrliczPsi`. -/
lemma memVecOrliczPsi_def (θ : ℝ) (X : Ω → E) (μ : Measure Ω) :
    MemVecOrliczPsi θ X μ = (eVecOrliczPsiNorm θ X μ ≠ ⊤) := by rfl

/-- Simp and grind characterization of `ProbabilityTheory.MemVecOrliczPsi`. -/
@[simp, grind =] theorem memVecOrliczPsi_iff {θ : ℝ} {X : Ω → E} {μ : Measure Ω} :
    MemVecOrliczPsi θ X μ ↔ eVecOrliczPsiNorm θ X μ ≠ ⊤ := by rfl

/-- `MemVecOrliczPsi` is equivalent to `eVecOrliczPsiNorm θ X μ < ⊤`. -/
theorem memVecOrliczPsi_iff_lt_top {θ : ℝ} {X : Ω → E} {μ : Measure Ω} :
    MemVecOrliczPsi θ X μ ↔ eVecOrliczPsiNorm θ X μ < ⊤ := by
  rw [memVecOrliczPsi_iff, lt_top_iff_ne_top]

/-- Nonnegativity of `vecOrliczPsiNorm`. -/
theorem vecOrliczPsiNorm_nonneg (θ : ℝ) (X : Ω → E) (μ : Measure Ω) :
    0 ≤ vecOrliczPsiNorm θ X μ := by
  rw [vecOrliczPsiNorm_def]
  exact ENNReal.toReal_nonneg

/-- Every unit direction projection is bounded by the extended vector $\psi_\theta$ quasi-norm. -/
theorem eOrliczPsiNorm_inner_le_eVecOrliczPsiNorm {θ : ℝ} {X : Ω → E} {μ : Measure Ω}
    {a : E} (ha : ‖a‖ = 1) :
    eOrliczPsiNorm θ (fun ω ↦ ⟪X ω, a⟫_ℝ) μ ≤ eVecOrliczPsiNorm θ X μ := by
  rw [eVecOrliczPsiNorm_def]
  exact le_iSup₂ (f := fun (b : E) (_ : ‖b‖ = 1) ↦ eOrliczPsiNorm θ (fun ω ↦ ⟪X ω, b⟫_ℝ) μ) a ha

/-- Every unit direction projection is bounded by the real vector $\psi_\theta$ quasi-norm when
`MemVecOrliczPsi θ X μ` holds. -/
theorem psiOrliczNorm_inner_le_vecOrliczPsiNorm {θ : ℝ} {X : Ω → E} {μ : Measure Ω}
    (hX : MemVecOrliczPsi θ X μ) {a : E} (ha : ‖a‖ = 1) :
    psiOrliczNorm θ (fun ω ↦ ⟪X ω, a⟫_ℝ) μ ≤ vecOrliczPsiNorm θ X μ := by
  rw [psiOrliczNorm_def, vecOrliczPsiNorm_def]
  exact ENNReal.toReal_mono (memVecOrliczPsi_iff.mp hX)
    (eOrliczPsiNorm_inner_le_eVecOrliczPsiNorm ha)

/-- For $\theta > 0$ and any direction $a \in E$, the extended $\psi_\theta$ quasi-norm of
$\langle X, a\rangle$ is bounded by $\|a\|_e \cdot \|X\|_{\psi_\theta}$. -/
theorem eOrliczPsiNorm_inner_le_norm_mul {θ : ℝ} (hθ : 0 < θ) {X : Ω → E} {μ : Measure Ω}
    (a : E) :
    eOrliczPsiNorm θ (fun ω ↦ ⟪X ω, a⟫_ℝ) μ ≤ ‖a‖ₑ * eVecOrliczPsiNorm θ X μ := by
  by_cases ha : a = 0
  · subst ha
    have hzero : (fun ω ↦ ⟪X ω, (0 : E)⟫_ℝ) = (0 : Ω → ℝ) := by
      ext ω
      simp
    rw [hzero, eOrliczPsiNorm_zero hθ μ]
    exact zero_le
  · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    set u : E := ‖a‖⁻¹ • a
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hscale : (fun ω ↦ ⟪X ω, a⟫_ℝ) = fun ω ↦ ‖a‖ * ⟪X ω, u⟫_ℝ := by
      ext ω
      simp [u, inner_smul_right, mul_inv_cancel_left₀ hpos.ne']
    rw [hscale, eOrliczPsiNorm_const_mul hθ ‖a‖ (fun ω ↦ ⟪X ω, u⟫_ℝ) μ, abs_norm,
      ofReal_norm]
    exact mul_le_mul_right (eOrliczPsiNorm_inner_le_eVecOrliczPsiNorm hu) ‖a‖ₑ

/-- A vector with finite directional $\psi_\theta$ quasi-norm ($\theta > 0$) has finite scalar
$\psi_\theta$ quasi-norm along every direction $a \in E$. -/
theorem MemVecOrliczPsi.memOrliczPsi_inner {θ : ℝ} (hθ : 0 < θ) {X : Ω → E} {μ : Measure Ω}
    (hX : MemVecOrliczPsi θ X μ) (a : E) :
    MemOrliczPsi θ (fun ω ↦ ⟪X ω, a⟫_ℝ) μ := by
  rw [memOrliczPsi_iff_lt_top]
  exact (eOrliczPsiNorm_inner_le_norm_mul hθ a).trans_lt
    (ENNReal.mul_lt_top eNorm_lt_top (memVecOrliczPsi_iff_lt_top.mp hX))

/-- For $\theta > 0$ and `MemVecOrliczPsi θ X μ`, the real scalar $\psi_\theta$ quasi-norm along
any direction $a \in E$ satisfies $\|\langle X, a\rangle\|_{\psi_\theta} \le
\|a\| \cdot \|X\|_{\psi_\theta}$. -/
theorem psiOrliczNorm_inner_le_norm_mul {θ : ℝ} (hθ : 0 < θ) {X : Ω → E} {μ : Measure Ω}
    (hX : MemVecOrliczPsi θ X μ) (a : E) :
    psiOrliczNorm θ (fun ω ↦ ⟪X ω, a⟫_ℝ) μ ≤ ‖a‖ * vecOrliczPsiNorm θ X μ := by
  have htop : ‖a‖ₑ * eVecOrliczPsiNorm θ X μ ≠ ⊤ :=
    ENNReal.mul_ne_top eNorm_ne_top (memVecOrliczPsi_iff.mp hX)
  calc
    psiOrliczNorm θ (fun ω ↦ ⟪X ω, a⟫_ℝ) μ = (eOrliczPsiNorm θ (fun ω ↦ ⟪X ω, a⟫_ℝ) μ).toReal :=
      psiOrliczNorm_def _ _ _
    _ ≤ (‖a‖ₑ * eVecOrliczPsiNorm θ X μ).toReal :=
      ENNReal.toReal_mono htop (eOrliczPsiNorm_inner_le_norm_mul hθ a)
    _ = ‖a‖ * vecOrliczPsiNorm θ X μ := by
      rw [ENNReal.toReal_mul, toReal_eNorm, vecOrliczPsiNorm_def]

/-- The extended directional $\psi_\theta$ quasi-norm of the zero random vector vanishes for
$\theta > 0$. -/
theorem eVecOrliczPsiNorm_zero {θ : ℝ} (hθ : 0 < θ) (μ : Measure Ω) :
    eVecOrliczPsiNorm θ (0 : Ω → E) μ = 0 := by
  rw [eVecOrliczPsiNorm_def]
  have hzero : ∀ a : E, eOrliczPsiNorm θ (fun ω ↦ ⟪(0 : Ω → E) ω, a⟫_ℝ) μ = 0 := by
    intro a
    have hfun : (fun ω ↦ ⟪(0 : Ω → E) ω, a⟫_ℝ) = (0 : Ω → ℝ) := by
      ext ω
      simp
    rw [hfun, eOrliczPsiNorm_zero hθ μ]
  simp_rw [hzero]
  simp

/-- The real directional $\psi_\theta$ quasi-norm of the zero random vector vanishes for
$\theta > 0$. -/
theorem vecOrliczPsiNorm_zero {θ : ℝ} (hθ : 0 < θ) (μ : Measure Ω) :
    vecOrliczPsiNorm θ (0 : Ω → E) μ = 0 := by
  rw [vecOrliczPsiNorm_def, eVecOrliczPsiNorm_zero hθ μ, ENNReal.toReal_zero]

/-- Negation invariance of the extended directional $\psi_\theta$ quasi-norm. -/
theorem eVecOrliczPsiNorm_neg (θ : ℝ) (X : Ω → E) (μ : Measure Ω) :
    eVecOrliczPsiNorm θ (-X) μ = eVecOrliczPsiNorm θ X μ := by
  rw [eVecOrliczPsiNorm_def, eVecOrliczPsiNorm_def]
  refine iSup_congr fun a ↦ iSup_congr fun _ ↦ ?_
  have hneg : (fun ω ↦ ⟪(-X) ω, a⟫_ℝ) = -(fun ω ↦ ⟪X ω, a⟫_ℝ) := by
    ext ω
    simp
  rw [hneg, eOrliczPsiNorm_neg]

/-- Negation invariance of the real directional $\psi_\theta$ quasi-norm. -/
theorem vecOrliczPsiNorm_neg (θ : ℝ) (X : Ω → E) (μ : Measure Ω) :
    vecOrliczPsiNorm θ (-X) μ = vecOrliczPsiNorm θ X μ := by
  rw [vecOrliczPsiNorm_def, vecOrliczPsiNorm_def, eVecOrliczPsiNorm_neg]

/-- Positive homogeneity of the extended directional $\psi_\theta$ quasi-norm under scalar
multiplication for $\theta > 0$. -/
theorem eVecOrliczPsiNorm_const_smul {θ : ℝ} (hθ : 0 < θ) (c : ℝ) (X : Ω → E) (μ : Measure Ω) :
    eVecOrliczPsiNorm θ (fun ω ↦ c • X ω) μ = ENNReal.ofReal |c| * eVecOrliczPsiNorm θ X μ := by
  rw [eVecOrliczPsiNorm_def, eVecOrliczPsiNorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun a ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  have hsmul : (fun ω ↦ ⟪c • X ω, a⟫_ℝ) = fun ω ↦ c * ⟪X ω, a⟫_ℝ := by
    ext ω
    exact real_inner_smul_left (X ω) a c
  rw [hsmul, eOrliczPsiNorm_const_mul hθ c (fun ω ↦ ⟪X ω, a⟫_ℝ) μ]

/-- Positive homogeneity of the real directional $\psi_\theta$ quasi-norm under scalar
multiplication for $\theta > 0$. -/
theorem vecOrliczPsiNorm_const_smul {θ : ℝ} (hθ : 0 < θ) (c : ℝ) (X : Ω → E) (μ : Measure Ω) :
    vecOrliczPsiNorm θ (fun ω ↦ c • X ω) μ = |c| * vecOrliczPsiNorm θ X μ := by
  rw [vecOrliczPsiNorm_def, eVecOrliczPsiNorm_const_smul hθ c X μ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), vecOrliczPsiNorm_def]

/-- Almost-everywhere equality preserves the extended directional $\psi_\theta$ quasi-norm. -/
theorem eVecOrliczPsiNorm_congr_ae {θ : ℝ} {X Y : Ω → E} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    eVecOrliczPsiNorm θ X μ = eVecOrliczPsiNorm θ Y μ := by
  rw [eVecOrliczPsiNorm_def, eVecOrliczPsiNorm_def]
  refine iSup_congr fun a ↦ iSup_congr fun _ ↦ ?_
  exact eOrliczPsiNorm_congr_ae (hXY.mono fun ω hω ↦ by simp [hω])

/-- Almost-everywhere equality preserves the real directional $\psi_\theta$ quasi-norm. -/
theorem vecOrliczPsiNorm_congr_ae {θ : ℝ} {X Y : Ω → E} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    vecOrliczPsiNorm θ X μ = vecOrliczPsiNorm θ Y μ := by
  rw [vecOrliczPsiNorm_def, vecOrliczPsiNorm_def, eVecOrliczPsiNorm_congr_ae hXY]

end VecOrliczPsiNorm

/-! ### Isotropic random vectors -/

section IsotropicVec

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A random vector $Y : \Omega \to E$ is *isotropic* under $\mu$ if every linear projection
$\langle Y, a\rangle$ belongs to $L^2(\mu)$ and satisfies
$\mathbb{E}[\langle Y, a\rangle^2] = \|a\|^2$. -/
def IsIsotropicVec (Y : Ω → E) (μ : Measure Ω) : Prop :=
  (∀ a : E, MemLp (fun ω ↦ ⟪Y ω, a⟫_ℝ) 2 μ) ∧ ∀ a : E, ∫ ω, ⟪Y ω, a⟫_ℝ ^ 2 ∂μ = ‖a‖ ^ 2

/-- Definitional expansion of `ProbabilityTheory.IsIsotropicVec`. -/
lemma isIsotropicVec_def (Y : Ω → E) (μ : Measure Ω) : IsIsotropicVec Y μ =
    ((∀ a : E, MemLp (fun ω ↦ ⟪Y ω, a⟫_ℝ) 2 μ) ∧
      ∀ a : E, ∫ ω, ⟪Y ω, a⟫_ℝ ^ 2 ∂μ = ‖a‖ ^ 2) := by rfl

/-- Characterization of `ProbabilityTheory.IsIsotropicVec`. -/
theorem isIsotropicVec_iff {Y : Ω → E} {μ : Measure Ω} :
    IsIsotropicVec Y μ ↔
      (∀ a : E, MemLp (fun ω ↦ ⟪Y ω, a⟫_ℝ) 2 μ) ∧
        ∀ a : E, ∫ ω, ⟪Y ω, a⟫_ℝ ^ 2 ∂μ = ‖a‖ ^ 2 := by rfl

/-- Every one-dimensional projection of an isotropic random vector belongs to $L^2(\mu)$. -/
theorem IsIsotropicVec.memLp_inner {Y : Ω → E} {μ : Measure Ω} (hY : IsIsotropicVec Y μ) (a : E) :
    MemLp (fun ω ↦ ⟪Y ω, a⟫_ℝ) 2 μ :=
  (isIsotropicVec_iff.mp hY).1 a

/-- Second-moment identity for projections of an isotropic random vector. -/
theorem IsIsotropicVec.integral_inner_sq {Y : Ω → E} {μ : Measure Ω}
    (hY : IsIsotropicVec Y μ) (a : E) :
    ∫ ω, ⟪Y ω, a⟫_ℝ ^ 2 ∂μ = ‖a‖ ^ 2 :=
  (isIsotropicVec_iff.mp hY).2 a

/-- Polarization identity for an isotropic random vector:
$\mathbb{E}[\langle Y, a\rangle \langle Y, b\rangle] = \langle a, b\rangle$. -/
theorem IsIsotropicVec.integral_inner_mul_inner {Y : Ω → E} {μ : Measure Ω}
    (hY : IsIsotropicVec Y μ) (a b : E) :
    ∫ ω, ⟪Y ω, a⟫_ℝ * ⟪Y ω, b⟫_ℝ ∂μ = ⟪a, b⟫_ℝ := by
  have hint_add : Integrable (fun ω ↦ ⟪Y ω, a + b⟫_ℝ ^ 2) μ :=
    (hY.memLp_inner (a + b)).integrable_sq
  have hint_sub : Integrable (fun ω ↦ ⟪Y ω, a - b⟫_ℝ ^ 2) μ :=
    (hY.memLp_inner (a - b)).integrable_sq
  have hpoint : ∀ ω : Ω,
      ⟪Y ω, a + b⟫_ℝ ^ 2 - ⟪Y ω, a - b⟫_ℝ ^ 2 = 4 * (⟪Y ω, a⟫_ℝ * ⟪Y ω, b⟫_ℝ) := by
    intro ω
    rw [inner_add_right, inner_sub_right]
    ring
  have hint_eq : ∫ ω, (⟪Y ω, a + b⟫_ℝ ^ 2 - ⟪Y ω, a - b⟫_ℝ ^ 2) ∂μ =
      4 * ∫ ω, ⟪Y ω, a⟫_ℝ * ⟪Y ω, b⟫_ℝ ∂μ := by
    calc
      ∫ ω, (⟪Y ω, a + b⟫_ℝ ^ 2 - ⟪Y ω, a - b⟫_ℝ ^ 2) ∂μ
          = ∫ ω, 4 * (⟪Y ω, a⟫_ℝ * ⟪Y ω, b⟫_ℝ) ∂μ := by simp_rw [hpoint]
      _ = 4 * ∫ ω, ⟪Y ω, a⟫_ℝ * ⟪Y ω, b⟫_ℝ ∂μ := integral_const_mul 4 _
  rw [integral_sub hint_add hint_sub, hY.integral_inner_sq (a + b),
    hY.integral_inner_sq (a - b), norm_add_sq_real, norm_sub_sq_real] at hint_eq
  linarith

/-- Almost-everywhere equality preserves isotropy of a random vector. -/
theorem IsIsotropicVec.congr_ae {X Y : Ω → E} {μ : Measure Ω}
    (hX : IsIsotropicVec X μ) (hXY : X =ᵐ[μ] Y) : IsIsotropicVec Y μ := by
  rw [isIsotropicVec_iff]
  refine ⟨fun a ↦ (hX.memLp_inner a).ae_eq (hXY.mono fun ω hω ↦ by simp [hω]), fun a ↦ ?_⟩
  rw [← hX.integral_inner_sq a]
  exact integral_congr_ae (hXY.mono fun ω hω ↦ by simp [hω])

end IsotropicVec

/-! ### Non-degenerate Rademacher random vector witness -/

section RademacherWitness

private abbrev rademacherPi (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure

private lemma ae_abs_eq_one_rademacherPi (d : ℕ) :
    ∀ᵐ ω ∂(rademacherPi d), ∀ i : Fin d, |ω i| = 1 := by
  rw [ae_all_iff]
  intro i
  have hmap : (rademacherPi d).map (fun ω : Fin d → ℝ ↦ ω i) =
      TauCeti.Probability.rademacherMeasure :=
    MeasureTheory.measurePreserving_eval
      (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) i |>.map_eq
  have hpm := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap
  filter_upwards [hpm] with ω hω
  rcases hω with hω | hω <;> simp [hω]

private lemma integrable_coord_mul_rademacherPi {d : ℕ} (i j : Fin d) :
    Integrable (fun ω : Fin d → ℝ ↦ ω i * ω j) (rademacherPi d) := by
  have hmeas : Measurable (fun ω : Fin d → ℝ ↦ ω i * ω j) :=
    (measurable_pi_apply i).mul (measurable_pi_apply j)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards [ae_abs_eq_one_rademacherPi d] with ω hω
  simp [Real.norm_eq_abs, hω i, hω j]

private lemma integral_coord_mul_rademacherPi {d : ℕ} (i j : Fin d) :
    ∫ ω : Fin d → ℝ, ω i * ω j ∂(rademacherPi d) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    have hmap : (rademacherPi d).map (Function.eval i) =
        TauCeti.Probability.rademacherMeasure :=
      MeasureTheory.measurePreserving_eval
        (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) i |>.map_eq
    have hint : ∫ x : ℝ, x ^ 2 ∂((rademacherPi d).map (Function.eval i)) =
        ∫ ω : Fin d → ℝ, (ω i) ^ 2 ∂(rademacherPi d) :=
      MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable
    have hsq : (fun ω : Fin d → ℝ ↦ ω i * ω i) = fun ω ↦ (ω i) ^ 2 := by
      ext ω
      ring
    rw [hsq, ← hint, hmap, TauCeti.Probability.integral_pow_rademacherMeasure 2]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    let f : Fin d → ℝ → ℝ := fun k x ↦ if k = i ∨ k = j then x else 1
    have hprod : (fun ω : Fin d → ℝ ↦ ω i * ω j) = fun ω ↦ ∏ k : Fin d, f k (ω k) := by
      ext ω
      rw [Finset.prod_eq_mul i j hij
        (fun k _ ⟨hki, hkj⟩ ↦ by simp [f, hki, hkj])
        (fun h ↦ absurd (Finset.mem_univ i) h) (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp [f]
    rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) f]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [f, TauCeti.Probability.integral_id_rademacherMeasure]

/-- The canonical $d$-dimensional Rademacher random vector
$\omega \mapsto \mathrm{toLp}_2(\omega)$ in `EuclideanSpace ℝ (Fin d)` is isotropic under the
product Rademacher measure. -/
theorem isIsotropicVec_rademacherVec (d : ℕ) :
    IsIsotropicVec (fun ω : Fin d → ℝ ↦ WithLp.toLp 2 ω)
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) := by
  rw [isIsotropicVec_iff]
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · have hformula : (fun ω : Fin d → ℝ ↦ ⟪WithLp.toLp 2 ω, a⟫_ℝ) =
        fun ω ↦ ∑ i : Fin d, a i * ω i := by
      ext ω
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp
    have hcont : Continuous (fun ω : Fin d → ℝ ↦ ⟪WithLp.toLp 2 ω, a⟫_ℝ) := by
      rw [hformula]
      fun_prop
    refine MemLp.of_bound hcont.aestronglyMeasurable (√(d : ℝ) * ‖a‖) ?_
    filter_upwards [ae_abs_eq_one_rademacherPi d] with ω hω
    have hnorm : ‖WithLp.toLp 2 ω‖ = √(d : ℝ) := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      simp [hω]
    calc
      ‖⟪WithLp.toLp 2 ω, a⟫_ℝ‖ ≤ ‖WithLp.toLp 2 ω‖ * ‖a‖ := abs_real_inner_le_norm _ _
      _ = √(d : ℝ) * ‖a‖ := by rw [hnorm]
  · have hinner : ∀ ω : Fin d → ℝ, ⟪WithLp.toLp 2 ω, a⟫_ℝ ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, (a i * a j) * (ω i * ω j) := by
      intro ω
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hinner]
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (integrable_coord_mul_rademacherPi i j).const_mul _]
    calc
      ∑ i : Fin d, ∫ ω, ∑ j : Fin d, (a i * a j) * (ω i * ω j) ∂(rademacherPi d)
          = ∑ i : Fin d, ∑ j : Fin d, (a i * a j) *
              ∫ ω, ω i * ω j ∂(rademacherPi d) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ (integrable_coord_mul_rademacherPi i j).const_mul _]
        refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      _ = ∑ i : Fin d, a i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [integral_coord_mul_rademacherPi, sq]
      _ = ‖a‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]

/-- For every $d \in \mathbb{N}$ and $\theta > 0$, the $d$-dimensional Rademacher random vector
belongs to the directional $\psi_\theta$ Orlicz class under the product Rademacher measure. -/
theorem memVecOrliczPsi_rademacherVec (d : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    MemVecOrliczPsi θ (fun ω : Fin d → ℝ ↦ WithLp.toLp 2 ω)
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) := by
  rw [memVecOrliczPsi_iff_lt_top, eVecOrliczPsiNorm_def]
  have hle : (⨆ (a : EuclideanSpace ℝ (Fin d)) (_ : ‖a‖ = 1),
      eOrliczPsiNorm θ (fun ω ↦ ⟪WithLp.toLp 2 ω, a⟫_ℝ) (rademacherPi d)) ≤
      ENNReal.ofReal (√(d : ℝ) / (Real.log 2) ^ (1 / θ)) := by
    refine iSup₂_le fun a ha ↦ ?_
    have hae : ∀ᵐ ω ∂(rademacherPi d), |⟪WithLp.toLp 2 ω, a⟫_ℝ| ≤ |√(d : ℝ)| := by
      filter_upwards [ae_abs_eq_one_rademacherPi d] with ω hω
      have hnorm : ‖WithLp.toLp 2 ω‖ = √(d : ℝ) := by
        rw [EuclideanSpace.norm_eq]
        congr 1
        simp [hω]
      calc
        |⟪WithLp.toLp 2 ω, a⟫_ℝ| ≤ ‖WithLp.toLp 2 ω‖ * ‖a‖ := abs_real_inner_le_norm _ _
        _ = √(d : ℝ) := by rw [hnorm, ha, mul_one]
        _ = |√(d : ℝ)| := (abs_of_nonneg (Real.sqrt_nonneg _)).symm
    calc
      eOrliczPsiNorm θ (fun ω ↦ ⟪WithLp.toLp 2 ω, a⟫_ℝ) (rademacherPi d)
          ≤ eOrliczPsiNorm θ (fun _ : Fin d → ℝ ↦ √(d : ℝ)) (rademacherPi d) :=
        eOrliczPsiNorm_mono_ae hθ hae
      _ = ENNReal.ofReal (|√(d : ℝ)| / (Real.log 2) ^ (1 / θ)) :=
        eOrliczPsiNorm_const hθ (√(d : ℝ)) (rademacherPi d)
      _ = ENNReal.ofReal (√(d : ℝ) / (Real.log 2) ^ (1 / θ)) := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- For $d \ge 1$ and $\theta > 0$, the $d$-dimensional Rademacher random vector has strictly
positive directional $\psi_\theta$ quasi-norm. -/
theorem vecOrliczPsiNorm_rademacherVec_pos {d : ℕ} (hd : 0 < d) {θ : ℝ} (hθ : 0 < θ) :
    0 < vecOrliczPsiNorm θ (fun ω : Fin d → ℝ ↦ WithLp.toLp 2 ω)
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) := by
  let i0 : Fin d := ⟨0, hd⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by
    simp [e0]
  have hinner : (fun ω : Fin d → ℝ ↦ ⟪WithLp.toLp 2 ω, e0⟫_ℝ) = fun ω ↦ ω i0 := by
    ext ω
    simp [e0, EuclideanSpace.inner_single_right]
  have hpos_coord : 0 < psiOrliczNorm θ (fun ω : Fin d → ℝ ↦ ω i0) (rademacherPi d) := by
    have hae : ∀ᵐ ω ∂(rademacherPi d), |ω i0| = |(1 : ℝ)| := by
      filter_upwards [ae_abs_eq_one_rademacherPi d] with ω hω
      simp [hω i0]
    have heq : eOrliczPsiNorm θ (fun ω : Fin d → ℝ ↦ ω i0) (rademacherPi d) =
        eOrliczPsiNorm θ (fun _ : Fin d → ℝ ↦ (1 : ℝ)) (rademacherPi d) :=
      le_antisymm (eOrliczPsiNorm_mono_ae hθ (hae.mono fun _ h ↦ h.le))
        (eOrliczPsiNorm_mono_ae hθ (hae.mono fun _ h ↦ h.ge))
    rw [psiOrliczNorm_def, heq, eOrliczPsiNorm_const hθ 1 (rademacherPi d),
      ENNReal.toReal_ofReal (by positivity)]
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  calc
    0 < psiOrliczNorm θ (fun ω : Fin d → ℝ ↦ ω i0) (rademacherPi d) := hpos_coord
    _ = psiOrliczNorm θ (fun ω : Fin d → ℝ ↦ ⟪WithLp.toLp 2 ω, e0⟫_ℝ) (rademacherPi d) := by
      rw [hinner]
    _ ≤ vecOrliczPsiNorm θ (fun ω : Fin d → ℝ ↦ WithLp.toLp 2 ω) (rademacherPi d) :=
      psiOrliczNorm_inner_le_vecOrliczPsiNorm (memVecOrliczPsi_rademacherVec d hθ) he0

/-- Non-degenerate 2-dimensional witness: the Rademacher random vector on
`EuclideanSpace ℝ (Fin 2)` under the product Rademacher probability measure is isotropic and
belongs to `MemVecOrliczPsi θ` with strictly positive directional $\psi_\theta$ quasi-norm for
every $\theta > 0$. -/
theorem exists_nontrivial_isIsotropicVec_memVecOrliczPsi :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Y : Ω → EuclideanSpace ℝ (Fin 2)),
      IsIsotropicVec Y μ ∧ ∀ θ : ℝ, 0 < θ →
        MemVecOrliczPsi θ Y μ ∧ 0 < vecOrliczPsiNorm θ Y μ :=
  ⟨Fin 2 → ℝ, inferInstance, rademacherPi 2, inferInstance, fun ω ↦ WithLp.toLp 2 ω,
    isIsotropicVec_rademacherVec 2,
    fun _ hθ ↦ ⟨memVecOrliczPsi_rademacherVec 2 hθ,
      vecOrliczPsiNorm_rademacherVec_pos (by decide) hθ⟩⟩

end RademacherWitness

end ProbabilityTheory
