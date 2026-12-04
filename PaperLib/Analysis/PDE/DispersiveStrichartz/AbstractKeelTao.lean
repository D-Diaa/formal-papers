module

public import PaperLib.Analysis.ScatteringDispersionEstimates.Strichartz
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.PDE.Schrodinger.Basic
public import TauCeti.Analysis.PDE.Schrodinger.Dispersive

import PaperLib.Analysis.Interpolation.MixedLp
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Fourier.PhaseGroup
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis
import TauCeti.MeasureTheory.Integral.RieszPotential
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Abstract Keel–Tao Strichartz Estimates

This module formalizes the non-endpoint abstract Keel–Tao Strichartz machinery for dispersive
propagator families `U(t) : L²(X, μ) →L[ℂ] L²(X, μ)` and instantiates it for the free Schrödinger
propagator on finite-dimensional Euclidean spaces, extending the canonical carriers
`TauCeti.IsStrichartzAdmissible` and `TauCeti.HasDispersiveDecay`.

## Main Declarations

* `PDE.DispersiveStrichartz.IsSchrodingerAdmissible`, `PDE.DispersiveStrichartz.IsWaveAdmissible`,
  and real-exponent scaling identities for `TauCeti.IsStrichartzAdmissible`.
* `PDE.DispersiveStrichartz.DispersivePropagator` and
  `PDE.DispersiveStrichartz.DispersivePropagator.dispersiveDecay_interpolated`: strongly measurable
  dispersive propagators bundling `TauCeti.HasDispersiveDecay` and Riesz–Thorin `L^{r'} → L^r`
  decay estimates.
* `PDE.DispersiveStrichartz.mixedTimeSpace_ttStar_duality`: three-way equivalence between the
  homogeneous `L² → L^q_t L^r_x`, dual `L^{q'}_t L^{r'}_x → L²`, and bilinear `T T*` estimates.
* `PDE.DispersiveStrichartz.nonEndpoint_dual_strichartz` and
  `PDE.DispersiveStrichartz.nonEndpoint_homogeneous_strichartz`: non-endpoint Strichartz estimates
  for abstract dispersive propagators via 1D Hardy–Littlewood–Sobolev and `T T*` duality.
* `PDE.DispersiveStrichartz.schrodingerDispersivePropagator`,
  `PDE.DispersiveStrichartz.schrodinger_freePropagator_dispersiveDecay`, and
  `PDE.DispersiveStrichartz.schrodinger_strichartz_witness_3d`: instantiation for the free
  Schrödinger group `exp(itΔ)` and a concrete 3D Strichartz witness on a nonzero Gaussian datum.

## References

* M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math. **120** (1998), 955–980.
-/

public section

noncomputable section

open MeasureTheory Filter Complex TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology SchwartzMap

universe u

namespace PDE.DispersiveStrichartz

/-! ### 1. Strichartz, Schrödinger, and Wave Admissibility -/

/-- Real-valued characterization of `TauCeti.IsStrichartzAdmissible` in terms of `q.toReal⁻¹` and
`r.toReal⁻¹`: `2 / q + 2 σ / r = σ`. -/
theorem isStrichartzAdmissible_toReal_iff {σ : ℝ} {q r : ℝ≥0∞} :
    TauCeti.IsStrichartzAdmissible σ q r ↔
      0 < σ ∧ 2 ≤ q ∧ 2 ≤ r ∧ 2 * q.toReal⁻¹ + 2 * σ * r.toReal⁻¹ = σ ∧
        ¬ (σ = 1 ∧ q = 2 ∧ r = ∞) := by
  rw [TauCeti.isStrichartzAdmissible_iff]
  constructor
  · rintro ⟨hσ, hq2, hr2, hscale, hnot⟩
    refine ⟨hσ, hq2, hr2, ?_, hnot⟩
    have hq0 : q ≠ 0 := (zero_lt_two.trans_le hq2).ne'
    have hr0 : r ≠ 0 := (zero_lt_two.trans_le hr2).ne'
    have hq_inv : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hq0
    have hr_inv : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hr0
    have hmul_ne : ENNReal.ofReal σ * r⁻¹ ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr_inv
    have hreal := congrArg ENNReal.toReal hscale
    rw [ENNReal.toReal_add hq_inv hmul_ne, ENNReal.toReal_mul, ENNReal.toReal_ofReal hσ.le,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_inv, ENNReal.toReal_inv] at hreal
    linarith
  · rintro ⟨hσ, hq2, hr2, hscale, hnot⟩
    refine ⟨hσ, hq2, hr2, ?_, hnot⟩
    have hq0 : q ≠ 0 := (zero_lt_two.trans_le hq2).ne'
    have hr0 : r ≠ 0 := (zero_lt_two.trans_le hr2).ne'
    have hq_inv : q⁻¹ = ENNReal.ofReal q.toReal⁻¹ := by
      rw [← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hq0)]
    have hr_inv : r⁻¹ = ENNReal.ofReal r.toReal⁻¹ := by
      rw [← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hr0)]
    rw [hq_inv, hr_inv, ← ENNReal.ofReal_mul hσ.le,
      ← ENNReal.ofReal_add (inv_nonneg.2 ENNReal.toReal_nonneg)
        (mul_nonneg hσ.le (inv_nonneg.2 ENNReal.toReal_nonneg))]
    congr 1; linarith

/-- A pair `(q, r)` is **Schrödinger admissible** in spatial dimension `d` if it is Strichartz
admissible with dispersive exponent `σ = d / 2`. -/
def IsSchrodingerAdmissible (d : ℕ) (q r : ℝ≥0∞) : Prop :=
  TauCeti.IsStrichartzAdmissible ((d : ℝ) / 2) q r

/-- Definitional characterization of `IsSchrodingerAdmissible`. -/
theorem isSchrodingerAdmissible_def (d : ℕ) (q r : ℝ≥0∞) :
    IsSchrodingerAdmissible d q r ↔ TauCeti.IsStrichartzAdmissible ((d : ℝ) / 2) q r := Iff.rfl

/-- Simplified characterization of `IsSchrodingerAdmissible`. -/
@[simp]
theorem isSchrodingerAdmissible_iff (d : ℕ) (q r : ℝ≥0∞) :
    IsSchrodingerAdmissible d q r ↔
      0 < d ∧ 2 ≤ q ∧ 2 ≤ r ∧ 2 * q.toReal⁻¹ + (d : ℝ) * r.toReal⁻¹ = (d : ℝ) / 2 ∧
        ¬ (d = 2 ∧ q = 2 ∧ r = ∞) := by
  rw [isSchrodingerAdmissible_def, isStrichartzAdmissible_toReal_iff]
  have hd0 : (0 : ℝ) < (d : ℝ) / 2 ↔ 0 < d := by rw [div_pos_iff_of_pos_right two_pos, Nat.cast_pos]
  have hd1 : ((d : ℝ) / 2 = 1) ↔ d = 2 := by
    exact_mod_cast (show ((d : ℝ) / 2 = 1) ↔ (d : ℝ) = (2 : ℕ) by
      norm_num; constructor <;> intro h <;> linarith)
  rw [hd0, hd1, show 2 * ((d : ℝ) / 2) * r.toReal⁻¹ = (d : ℝ) * r.toReal⁻¹ by ring]

/-- A pair `(q, r)` is **wave admissible** in spatial dimension `d` if it is Strichartz
admissible with dispersive exponent `σ = (d - 1) / 2`. -/
def IsWaveAdmissible (d : ℕ) (q r : ℝ≥0∞) : Prop :=
  TauCeti.IsStrichartzAdmissible (((d : ℝ) - 1) / 2) q r

/-- Definitional characterization of `IsWaveAdmissible`. -/
theorem isWaveAdmissible_def (d : ℕ) (q r : ℝ≥0∞) :
    IsWaveAdmissible d q r ↔ TauCeti.IsStrichartzAdmissible (((d : ℝ) - 1) / 2) q r := Iff.rfl

/-- Simplified characterization of `IsWaveAdmissible`. -/
@[simp]
theorem isWaveAdmissible_iff (d : ℕ) (q r : ℝ≥0∞) :
    IsWaveAdmissible d q r ↔
      1 < d ∧ 2 ≤ q ∧ 2 ≤ r ∧
        2 * q.toReal⁻¹ + ((d : ℝ) - 1) * r.toReal⁻¹ = ((d : ℝ) - 1) / 2 ∧
        ¬ (d = 3 ∧ q = 2 ∧ r = ∞) := by
  rw [isWaveAdmissible_def, isStrichartzAdmissible_toReal_iff]
  have hd1 : (0 : ℝ) < ((d : ℝ) - 1) / 2 ↔ 1 < d := by
    rw [div_pos_iff_of_pos_right two_pos, sub_pos, Nat.one_lt_cast]
  have hd3 : (((d : ℝ) - 1) / 2 = 1) ↔ d = 3 := by
    exact_mod_cast (show (((d : ℝ) - 1) / 2 = 1) ↔ (d : ℝ) = (3 : ℕ) by
      norm_num; constructor <;> intro h <;> linarith)
  rw [hd1, hd3, show 2 * (((d : ℝ) - 1) / 2) * r.toReal⁻¹ = ((d : ℝ) - 1) * r.toReal⁻¹ by ring]

/-- If `2 < r`, then `q ≠ ∞` for any Strichartz admissible pair `(q, r)`. -/
theorem q_ne_top_of_isStrichartzAdmissible_two_lt_r {σ : ℝ} {q r : ℝ≥0∞}
    (h : TauCeti.IsStrichartzAdmissible σ q r) (hr : 2 < r) : q ≠ ∞ := by
  rintro rfl
  exact hr.ne' (TauCeti.isStrichartzAdmissible_top_left_iff.1 h).2

/-- If `q = 2` is Strichartz admissible with exponent `σ`, then strictly `1 < σ` (since `(2, ∞)` is
excluded at `σ = 1`). -/
theorem sigma_gt_one_of_isStrichartzAdmissible_two {σ : ℝ} {r : ℝ≥0∞}
    (h : TauCeti.IsStrichartzAdmissible σ 2 r) : 1 < σ := by
  rw [isStrichartzAdmissible_toReal_iff] at h
  rcases h with ⟨_, _, hr2, hscale, hnot⟩
  have h2 : (2 : ℝ≥0∞).toReal⁻¹ = 2⁻¹ := by norm_num
  rw [h2] at hscale
  have hnonneg : 0 ≤ 2 * σ * r.toReal⁻¹ := by positivity
  rcases (by linarith : 1 ≤ σ).eq_or_lt with rfl | hlt
  · exfalso; apply hnot; refine ⟨rfl, rfl, ?_⟩
    rcases (ENNReal.toReal_eq_zero_iff (x := r)).1
      (by simpa using inv_eq_zero.2 (by linarith : r.toReal⁻¹ = 0)) with rfl | rfl
    · norm_num at hr2
    · rfl
  · exact hlt

/-- Scaling decay identity: `σ (1 - 2 / r) = 2 / q`. -/
theorem isStrichartzAdmissible_scaling_decay_eq {σ : ℝ} {q r : ℝ≥0∞}
    (h : TauCeti.IsStrichartzAdmissible σ q r) :
    σ * (1 - 2 * (r⁻¹).toReal) = 2 * (q⁻¹).toReal := by
  rw [isStrichartzAdmissible_toReal_iff] at h
  simp only [ENNReal.toReal_inv]; linarith

private lemma two_mul_inv_toReal_lt_one {q : ℝ≥0∞} (hq : 2 < q) : 2 * (q⁻¹).toReal < 1 := by
  rw [ENNReal.toReal_inv]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · norm_num
  · have hq2 : (2 : ℝ) < q.toReal := by simpa using ENNReal.toReal_strict_mono hqtop hq
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]; exact hq2

/-- Diagonal admissibility: `(q, q)` is Strichartz admissible with `q = 2(σ + 1)/σ`. -/
theorem isStrichartzAdmissible_diag_eq {σ : ℝ} {q : ℝ≥0∞}
    (h : TauCeti.IsStrichartzAdmissible σ q q) :
    q = ENNReal.ofReal (2 * (σ + 1) / σ) := by
  rw [isStrichartzAdmissible_toReal_iff] at h
  rcases h with ⟨hσ, _, _, hscale, _⟩
  have htoReal : q.toReal = 2 * (σ + 1) / σ := by
    rw [← inv_inv q.toReal,
      (eq_div_iff (by positivity : 2 * (σ + 1) ≠ 0)).2 (by linarith : q.toReal⁻¹ * _ = σ), inv_div]
  have hqtop : q ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.toReal_top] at htoReal
    have : (0 : ℝ) < 2 * (σ + 1) / σ := by positivity
    linarith
  exact (ENNReal.ofReal_toReal hqtop).symm.trans (congrArg ENNReal.ofReal htoReal)

/-- 3D Schrödinger admissibility witness `(q, r) = (4, 3)`. -/
theorem isSchrodingerAdmissible_three_four_three : IsSchrodingerAdmissible 3 4 3 := by
  rw [isSchrodingerAdmissible_iff]; norm_num

/-- 3D Schrödinger endpoint admissibility witness `(q, r) = (2, 6)`. -/
theorem isSchrodingerAdmissible_three_two_six : IsSchrodingerAdmissible 3 2 6 := by
  rw [isSchrodingerAdmissible_iff]; norm_num

/-- 2D Schrödinger diagonal admissibility witness `(q, r) = (4, 4)`. -/
theorem isSchrodingerAdmissible_two_four_four : IsSchrodingerAdmissible 2 4 4 := by
  rw [isSchrodingerAdmissible_iff]; norm_num

/-- Failure of the forbidden 2D Schrödinger endpoint `(q, r) = (2, ∞)`. -/
theorem not_isSchrodingerAdmissible_two_two_top : ¬ IsSchrodingerAdmissible 2 2 ∞ := by
  rw [isSchrodingerAdmissible_iff]; simp

/-- 3D Wave diagonal admissibility witness `(q, r) = (4, 4)`. -/
theorem isWaveAdmissible_three_four_four : IsWaveAdmissible 3 4 4 := by
  rw [isWaveAdmissible_iff]; norm_num

/-- Failure of the forbidden 3D Wave endpoint `(q, r) = (2, ∞)`. -/
theorem not_isWaveAdmissible_three_two_top : ¬ IsWaveAdmissible 3 2 ∞ := by
  rw [isWaveAdmissible_iff]; simp

/-! ### 2. Abstract Dispersive Propagators -/

/-- An abstract **dispersive propagator** with dispersive decay exponent `σ > 0` on `L²(X, μ)`
bundles a strongly measurable operator family `op(t) : L²(X, μ) →L[ℂ] L²(X, μ)` together with the
canonical `TauCeti.HasDispersiveDecay` package (`‖op(t)‖ ≤ M` and off-diagonal `L¹ → L^∞` decay
`‖op(t) op(s)* g‖_∞ ≤ D |t - s|^{-σ} ‖g‖₁`). -/
structure DispersivePropagator {X : Type u} [MeasurableSpace X] (μ : Measure X) (σ : ℝ) where
  /-- Time-evolution operator `U(t)` on `L²(X, μ)`. -/
  op : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ
  /-- Uniform `L²` operator-norm bound `M`. -/
  energyConst : ℝ≥0
  /-- Dispersive `L¹ → L^∞` decay constant `D`. -/
  dispersiveConst : ℝ≥0
  /-- Strong measurability of time orbits `t ↦ U(t) f`. -/
  stronglyMeasurable_apply : ∀ f : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ op t f) volume
  /-- Canonical `L²` energy bound and `L¹ → L^∞` dispersive decay property. -/
  hasDispersiveDecay : TauCeti.HasDispersiveDecay μ σ dispersiveConst energyConst op

namespace DispersivePropagator

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} {σ : ℝ}

/-- Positivity of the dispersive decay exponent `σ`. -/
theorem sigma_pos (P : DispersivePropagator μ σ) : 0 < σ :=
  P.hasDispersiveDecay.sigma_pos

/-- Uniform `L²` energy bound `‖U(t)‖ ≤ M`. -/
theorem energy_bound (P : DispersivePropagator μ σ) (t : ℝ) : ‖P.op t‖ ≤ P.energyConst :=
  P.hasDispersiveDecay.norm_le t

/-- Off-diagonal dispersive decay `‖U(t) U(s)* g‖_∞ ≤ D |t - s|^{-σ} ‖g‖₁`. -/
theorem dispersive_bound (P : DispersivePropagator μ σ) {t s : ℝ} (hts : t ≠ s)
    (g : Lp ℂ 2 μ) (hg : Integrable g μ) :
    eLpNorm ((P.op t ∘L (P.op s).adjoint) g) ∞ μ ≤
      ENNReal.ofReal ((P.dispersiveConst : ℝ) * |t - s| ^ (-σ)) * eLpNorm g 1 μ := by
  refine (P.hasDispersiveDecay.eLpNorm_top_le hts g hg).trans_eq ?_
  rw [ENNReal.ofReal_mul P.dispersiveConst.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_pos (abs_pos.2 (sub_ne_zero.2 hts))]

/-- Pointwise `L²` energy bound `‖U(t) f‖ ≤ M ‖f‖`. -/
theorem energy_bound_apply (P : DispersivePropagator μ σ) (t : ℝ) (f : Lp ℂ 2 μ) :
    ‖P.op t f‖ ≤ P.energyConst * ‖f‖ :=
  (P.op t).le_of_opNorm_le (P.energy_bound t) f

/-- Extended `L²` norm bound `‖U(t) f‖ₑ ≤ M ‖f‖ₑ`. -/
theorem enorm_op_apply_le (P : DispersivePropagator μ σ) (t : ℝ) (f : Lp ℂ 2 μ) :
    ‖P.op t f‖ₑ ≤ P.energyConst * ‖f‖ₑ :=
  ENNReal.coe_le_coe.2 (P.energy_bound_apply t f)

/-- Operator-norm bound `‖U(t) U(s)*‖ ≤ M²` on `L²(X, μ)`. -/
theorem norm_comp_adjoint_le (P : DispersivePropagator μ σ) (t s : ℝ) :
    ‖P.op t ∘L (P.op s).adjoint‖ ≤ P.energyConst ^ 2 := by
  calc ‖P.op t ∘L (P.op s).adjoint‖
      ≤ ‖P.op t‖ * ‖(P.op s).adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖P.op t‖ * ‖P.op s‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ P.energyConst * P.energyConst :=
        mul_le_mul (P.energy_bound t) (P.energy_bound s) (norm_nonneg _) P.energyConst.coe_nonneg
    _ = P.energyConst ^ 2 := (sq _).symm

/-- Interpolated `L^{r'} → L^r` dispersive decay for `U(t) U(s)*` (`t ≠ s`, `2 ≤ r ≤ ∞`),
obtained by Riesz–Thorin interpolation between `L¹ → L^∞` decay and the `L² → L²` energy bound. -/
theorem dispersiveDecay_interpolated (P : DispersivePropagator μ σ)
    {r r' : ℝ≥0∞} [r'.HolderConjugate r] (hr : 2 ≤ r) {t s : ℝ} (hts : t ≠ s)
    {g : Lp ℂ 2 μ} (hg : MemLp g r' μ) :
    eLpNorm ((P.op t ∘L (P.op s).adjoint) g) r μ ≤
      ↑(P.dispersiveConst ^ (1 - 2 * (r⁻¹).toReal) *
        P.energyConst ^ (4 * (r⁻¹).toReal)) *
        ENNReal.ofReal (|t - s| ^ (-σ * (1 - 2 * (r⁻¹).toReal))) * eLpNorm g r' μ := by
  set c : ℝ := |t - s| ^ (-σ) with hc_def
  have hc_nonneg : 0 ≤ c := by positivity
  set M₀ : ℝ≥0 := P.dispersiveConst * c.toNNReal
  set M₁ : ℝ≥0 := P.energyConst ^ 2
  have hM₀ : ∀ h : Lp ℂ 2 μ, Integrable h μ →
      eLpNorm ((P.op t ∘L (P.op s).adjoint) h) ∞ μ ≤ M₀ * eLpNorm h 1 μ := by
    intro h hh
    refine (P.dispersive_bound hts h hh).trans_eq ?_
    rw [ENNReal.ofReal_mul P.dispersiveConst.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    change ↑P.dispersiveConst * (c.toNNReal : ℝ≥0∞) * eLpNorm h 1 μ = _
    rw [← ENNReal.coe_mul]
  have hinterp := (P.op t ∘L (P.op s).adjoint).eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm
    (M₀ := M₀) (M₁ := M₁) hM₀ (P.norm_comp_adjoint_le t s) hr g hg
  refine hinterp.trans_eq ?_
  set θ : ℝ := 2 * (r⁻¹).toReal
  have hM₀_rpow : (↑(M₀ ^ (1 - θ)) : ℝ≥0∞) =
      ↑(P.dispersiveConst ^ (1 - θ)) * ENNReal.ofReal (|t - s| ^ (-σ * (1 - θ))) := by
    rw [NNReal.mul_rpow, ENNReal.coe_mul, ← Real.toNNReal_rpow_of_nonneg hc_nonneg, hc_def,
      ← Real.rpow_mul (abs_nonneg _)]
    rfl
  have hM₁_rpow : (M₁ ^ θ : ℝ≥0) = P.energyConst ^ ((r⁻¹).toReal * 4) := by
    simp only [M₁, ← NNReal.rpow_natCast, ← NNReal.rpow_mul, θ]; congr 1; ring
  rw [ENNReal.coe_mul, hM₀_rpow, hM₁_rpow, ENNReal.coe_mul]
  ac_rfl

end DispersivePropagator

/-! ### 3. Mixed-Norm `T ↔ T* ↔ T T*` Duality -/

private theorem lp_eLpNorm_eq_enorm {X : Type u} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 2 μ) : eLpNorm f 2 μ = ‖f‖ₑ := by
  rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top f).ne]

private theorem eLpNorm_enorm_le {α ε : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace ε] [ContinuousENorm ε] (w : α → ε) (s : ℝ≥0∞) :
    eLpNorm (fun x ↦ ‖w x‖ₑ) s μ ≤ eLpNorm w s μ := by
  by_cases h : AEStronglyMeasurable w μ
  · exact (eLpNorm_eNorm w h).le
  · simp [eLpNorm_of_not_aestronglyMeasurable h]

private theorem lintegral_enorm_mul_le_eLpNorm_mul {α ε₁ ε₂ : Type*} [MeasurableSpace α]
    {μ : Measure α} [TopologicalSpace ε₁] [ContinuousENorm ε₁]
    [TopologicalSpace ε₂] [ContinuousENorm ε₂] {p p' : ℝ≥0∞} [p.HolderConjugate p']
    (u : α → ε₁) (v : α → ε₂) :
    ∫⁻ x, ‖u x‖ₑ * ‖v x‖ₑ ∂μ ≤ eLpNorm u p μ * eLpNorm v p' μ :=
  calc ∫⁻ x, ‖u x‖ₑ * ‖v x‖ₑ ∂μ
      ≤ eLpNorm ((fun x ↦ ‖u x‖ₑ) * fun x ↦ ‖v x‖ₑ) 1 μ := by
        simpa only [Pi.mul_apply, eNorm_eq_self] using
          lintegral_eNorm_le_eLpNorm_one (f := (fun x ↦ ‖u x‖ₑ) * fun x ↦ ‖v x‖ₑ) (μ := μ)
    _ ≤ eLpNorm (fun x ↦ ‖u x‖ₑ) p μ * eLpNorm (fun x ↦ ‖v x‖ₑ) p' μ :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos one_pos
    _ ≤ eLpNorm u p μ * eLpNorm v p' μ :=
        mul_le_mul' (eLpNorm_enorm_le u p) (eLpNorm_enorm_le v p')

private theorem lintegral_enorm_mul_le_eLpNorm_mul_symm {α ε₁ ε₂ : Type*} [MeasurableSpace α]
    {μ : Measure α} [TopologicalSpace ε₁] [ContinuousENorm ε₁]
    [TopologicalSpace ε₂] [ContinuousENorm ε₂] {q q' : ℝ≥0∞} [hqq : q.HolderConjugate q']
    (u : α → ε₁) (v : α → ε₂) :
    ∫⁻ x, ‖u x‖ₑ * ‖v x‖ₑ ∂μ ≤ eLpNorm u q' μ * eLpNorm v q μ :=
  @lintegral_enorm_mul_le_eLpNorm_mul α ε₁ ε₂ _ μ _ _ _ _ q' q hqq.symm u v

private theorem enorm_integral_inner_le_symm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r r' : ℝ≥0∞} [hrr : r.HolderConjugate r'] (u v : α → ℂ) :
    ‖∫ x, ⟪u x, v x⟫_ℂ ∂μ‖ₑ ≤ eLpNorm u r' μ * eLpNorm v r μ := by
  let _ : r'.HolderConjugate r := hrr.symm
  exact TauCeti.enorm_integral_inner_le

private theorem enorm_inner_self_eq_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : H) : ‖⟪v, v⟫_ℂ‖ₑ = ‖v‖ₑ ^ 2 := by
  rw [← ofReal_norm, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg v), ENNReal.ofReal_pow (norm_nonneg v), ofReal_norm]

private theorem lp_coeFn_finset_sum {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) (f : ι → Lp E p μ) :
    (⇑(∑ i ∈ s, f i) : α → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero E p μ] with x hx; simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private theorem setLIntegral_enorm_le_rpow_mul_enorm {X : Type u} [MeasurableSpace X]
    {μ : Measure X} (f : Lp ℂ 2 μ) (B : Set X) :
    ∫⁻ x in B, ‖(f : X → ℂ) x‖ₑ ∂μ ≤ μ B ^ (1 / 2 : ℝ) * ‖f‖ₑ := by
  have h12 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict B) one_le_two
    (Lp.aestronglyMeasurable f).restrict
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f).restrict,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h12
  refine h12.trans ?_
  have hpow : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [hpow, mul_comm]; gcongr
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq (lp_eLpNorm_eq_enorm f)

private theorem map_indicator_finset_sum {α M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {m : ℕ} {A : Fin m → Set α} (hA : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (v : Fin m → M) (L : α → M → N) (hL0 : ∀ x, L x 0 = 0) (x : α) :
    L x (∑ i : Fin m, (A i).indicator (fun _ ↦ v i) x) =
      ∑ i : Fin m, (A i).indicator (fun x ↦ L x (v i)) x := by
  by_cases hx : ∃ i₀, x ∈ A i₀
  · obtain ⟨i₀, hi₀⟩ := hx
    have h1 : (∑ i : Fin m, (A i).indicator (fun _ ↦ v i) x) = v i₀ := by
      rw [Finset.sum_eq_single i₀
        (fun i _ hii₀ ↦ Set.indicator_of_notMem (Set.disjoint_right.1 (hA hii₀) hi₀) _)
        (fun hi ↦ absurd (Finset.mem_univ i₀) hi), Set.indicator_of_mem hi₀]
    have h2 : (∑ i : Fin m, (A i).indicator (fun x ↦ L x (v i)) x) = L x (v i₀) := by
      rw [Finset.sum_eq_single i₀
        (fun i _ hii₀ ↦ Set.indicator_of_notMem (Set.disjoint_right.1 (hA hii₀) hi₀) _)
        (fun hi ↦ absurd (Finset.mem_univ i₀) hi), Set.indicator_of_mem hi₀]
    rw [h1, h2]
  · push Not at hx
    rw [Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hx i) _,
      Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hx i) _, hL0]

/-- Fast-converging subsequence of simple-function approximations to a strongly measurable curve. -/
private theorem exists_fast_approx_subseq {X : Type u} [MeasurableSpace X]
    (μ : Measure X) (u₀ : ℝ → Lp ℂ 2 μ) (hu₀_sm : StronglyMeasurable u₀) :
    ∃ n : ℕ → ℕ, ∀ᵐ t ∂volume,
      ∃ C : ℝ, ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖hu₀_sm.approx (n k) t - u₀ t‖ ≤ C := by
  set s := hu₀_sm.approx
  let I : ℕ → Set ℝ := fun k ↦ Set.Icc (-(k : ℝ)) (k : ℝ)
  let φ : ℕ → ℝ → ℝ := fun n t ↦ min ‖s n t - u₀ t‖ 1
  have hφ_sm : ∀ n, StronglyMeasurable (φ n) := fun n ↦
    (continuous_id.min continuous_const).comp_stronglyMeasurable
      ((s n).stronglyMeasurable.sub hu₀_sm).norm
  have hφ_bd : ∀ n t, ‖φ n t‖ ≤ 1 := fun n t ↦ by
    rw [Real.norm_of_nonneg (le_min (norm_nonneg _) zero_le_one)]; exact min_le_right _ _
  have hsub : ∀ k : ℕ, ∃ nk : ℕ, ∫ t in I k, φ nk t ∂volume < (1 / 2 : ℝ) ^ k := by
    intro k
    have hdom : Tendsto (fun n ↦ ∫ t in I k, φ n t ∂volume) atTop
        (𝓝 (∫ _ in I k, (0 : ℝ) ∂volume)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (hφ_sm n).aestronglyMeasurable.restrict)
        (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
        (fun n ↦ ae_of_all _ (hφ_bd n))
        (ae_of_all _ fun t ↦ by
          simpa [φ] using (tendsto_iff_norm_sub_tendsto_zero.1
            (hu₀_sm.tendsto_approx t)).min (tendsto_const_nhds (x := (1 : ℝ))))
    rw [integral_zero] at hdom
    obtain ⟨nk, hnk⟩ := Metric.tendsto_atTop.1 hdom ((1 / 2 : ℝ) ^ k) (by positivity)
    have hnn : 0 ≤ ∫ t in I k, φ nk t ∂volume :=
      integral_nonneg fun _ ↦ le_min (norm_nonneg _) zero_le_one
    exact ⟨nk, by simpa [Real.dist_eq, abs_of_nonneg hnn] using hnk nk le_rfl⟩
  choose n hn using hsub
  refine ⟨n, ?_⟩
  let ψ : ℕ → ℝ → ℝ≥0∞ := fun k t ↦ (I k).indicator (fun t ↦ ENNReal.ofReal (φ (n k) t)) t
  have hψ_meas : ∀ k, Measurable (ψ k) := fun k ↦
    (hφ_sm (n k)).measurable.ennreal_ofReal.indicator measurableSet_Icc
  let F_sup : ℝ → ℝ≥0∞ := fun t ↦ ⨆ N : ℕ, ∑ k ∈ Finset.range N, ψ k t
  have hF_meas : Measurable F_sup :=
    Measurable.iSup fun N ↦ Finset.measurable_sum _ fun k _ ↦ hψ_meas k
  have hmono : Monotone (fun N t ↦ ∑ k ∈ Finset.range N, ψ k t) := fun a b hab t ↦
    Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  have hlint : ∫⁻ t, F_sup t ∂volume ≤ 2 := by
    rw [lintegral_iSup (fun N ↦ Finset.measurable_sum _ fun k _ ↦ hψ_meas k) hmono]
    refine iSup_le fun N ↦ ?_
    rw [lintegral_finsetSum _ fun k _ ↦ hψ_meas k]
    calc ∑ k ∈ Finset.range N, ∫⁻ t, ψ k t ∂volume
        = ∑ k ∈ Finset.range N, ENNReal.ofReal (∫ t in I k, φ (n k) t ∂volume) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [lintegral_indicator measurableSet_Icc,
            ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ ↦
              le_min (norm_nonneg _) zero_le_one)]
          exact IntegrableOn.of_bound isCompact_Icc.measure_lt_top
            (hφ_sm (n k)).aestronglyMeasurable.restrict 1 (ae_of_all _ (hφ_bd (n k)))
      _ ≤ ∑ k ∈ Finset.range N, ((2⁻¹ : ℝ≥0∞) ^ k) := by
          refine Finset.sum_le_sum fun k _ ↦ (ENNReal.ofReal_le_ofReal (hn k).le).trans_eq ?_
          rw [ENNReal.ofReal_pow (by positivity), one_div, ENNReal.ofReal_inv_of_pos two_pos,
            ENNReal.ofReal_ofNat]
      _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := sum_le_tsum _
      _ = 2 := ENNReal.tsum_geometric_two
  filter_upwards [ae_lt_top hF_meas (hlint.trans_lt (by norm_num)).ne] with t ht
  have hbd_real : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (I k).indicator (fun t ↦ φ (n k) t) t ≤ (F_sup t).toReal := by
    intro N
    have hle_N : ∑ k ∈ Finset.range N, ψ k t ≤ F_sup t :=
      le_iSup (fun N ↦ ∑ k ∈ Finset.range N, ψ k t) N
    have h_eq : ENNReal.ofReal (∑ k ∈ Finset.range N, (I k).indicator (fun t ↦ φ (n k) t) t) =
        ∑ k ∈ Finset.range N, ψ k t := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Set.indicator_nonneg
        (fun _ _ ↦ le_min (norm_nonneg _) zero_le_one) t]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [ψ]
      by_cases hk : t ∈ I k
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
      · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, ENNReal.ofReal_zero]
    rw [← h_eq] at hle_N
    exact (ENNReal.ofReal_le_iff_le_toReal ht.ne).1 hle_N
  have htend_psi : Tendsto (fun k ↦ ψ k t) atTop (𝓝 0) := by
    have hsum_real : Summable fun k ↦ (I k).indicator (fun t ↦ φ (n k) t) t :=
      summable_of_sum_range_le (fun k ↦ Set.indicator_nonneg
        (fun _ _ ↦ le_min (norm_nonneg _) zero_le_one) t) hbd_real
    have ht0 : Tendsto (fun k ↦ ENNReal.ofReal ((I k).indicator (fun t ↦ φ (n k) t) t)) atTop
        (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hsum_real.tendsto_atTop_zero
    refine ht0.congr fun k ↦ ?_; dsimp only [ψ]
    by_cases hk : t ∈ I k
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
    · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, ENNReal.ofReal_zero]
  rw [ENNReal.tendsto_nhds_zero] at htend_psi
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 (htend_psi (2⁻¹ : ℝ≥0∞) (by norm_num))
  set K := max K₀ (Nat.ceil |t|)
  have hle_tail : ∀ k : ℕ, ‖s (n (k + K)) t - u₀ t‖ ≤
      (I (k + K)).indicator (fun t ↦ φ (n (k + K)) t) t := by
    intro k
    have hkI : t ∈ I (k + K) := by
      have hle_abs : |t| ≤ ((k + K : ℕ) : ℝ) :=
        (Nat.le_ceil |t|).trans (Nat.cast_le.2 ((le_max_right K₀ (Nat.ceil |t|)).trans le_add_self))
      exact abs_le.1 hle_abs
    have hphi_lt : φ (n (k + K)) t < 1 := by
      have h1 := hK₀ (k + K) ((le_max_left K₀ (Nat.ceil |t|)).trans le_add_self)
      dsimp only [ψ] at h1; rw [Set.indicator_of_mem hkI] at h1
      have h2 : ENNReal.ofReal (φ (n (k + K)) t) ≤ ENNReal.ofReal (1 / 2) := by
        simpa [one_div] using h1
      linarith [(ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h2]
    have hnorm_lt : ‖s (n (k + K)) t - u₀ t‖ < 1 := by
      by_contra hnot; have : φ (n (k + K)) t = 1 := min_eq_right (not_lt.1 hnot); linarith
    rw [Set.indicator_of_mem hkI]
    exact (min_eq_left hnorm_lt.le).symm.le
  refine ⟨(∑ k ∈ Finset.range K, ‖s (n k) t - u₀ t‖) + (F_sup t).toReal, fun N ↦ ?_⟩
  rcases le_or_gt N K with hNK | hKN
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNK)
      fun _ _ _ ↦ norm_nonneg _).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_lt hKN
    rw [add_assoc K M 1, Finset.sum_range_add]
    gcongr
    have h1 : ∑ k ∈ Finset.range (M + 1), ‖s (n (K + k)) t - u₀ t‖ ≤
        ∑ k ∈ Finset.range (M + 1), (I (K + k)).indicator (fun t ↦ φ (n (K + k)) t) t :=
      Finset.sum_le_sum fun k _ ↦ by simpa [add_comm K k] using hle_tail k
    have h2 : ∑ k ∈ Finset.range (M + 1), (I (K + k)).indicator (fun t ↦ φ (n (K + k)) t) t ≤
        ∑ k ∈ Finset.range (K + (M + 1)), (I k).indicator (fun t ↦ φ (n k) t) t := by
      rw [Finset.sum_range_add (fun k ↦ (I k).indicator (fun t ↦ φ (n k) t) t) K (M + 1)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
        Set.indicator_nonneg (fun _ _ ↦ le_min (norm_nonneg _) zero_le_one) t)
    exact (h1.trans h2).trans (hbd_real (K + (M + 1)))

/-- Any `AEStronglyMeasurable` curve `u : ℝ → L²(X, μ)` with a uniform `L²` norm bound admits a
jointly `AEStronglyMeasurable` representative `W : ℝ × X → ℂ` that is integrable on all
finite-measure rectangles `A ×ˢ B` and satisfies `W(t, ·) =ᵐ[μ] u(t)` for a.e. `t`. -/
private theorem exists_jointlyMeasurable_rep {X : Type u} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (u : ℝ → Lp ℂ 2 μ)
    (hu_meas : AEStronglyMeasurable u volume) (hu_bd : ∃ M : ℝ, ∀ t, ‖u t‖ ≤ M) :
    ∃ W : ℝ × X → ℂ,
      AEStronglyMeasurable W (volume.prod μ) ∧
      (∀ A B, MeasurableSet A → volume A < ∞ → MeasurableSet B → μ B < ∞ →
        IntegrableOn W (A ×ˢ B) (volume.prod μ)) ∧
      (∀ᵐ t ∂volume, (fun x ↦ W (t, x)) =ᵐ[μ] u t) := by
  classical
  obtain ⟨M, hM⟩ := hu_bd
  set u₀ := hu_meas.mk u
  have hu₀_sm : StronglyMeasurable u₀ := hu_meas.stronglyMeasurable_mk
  set s : ℕ → SimpleFunc ℝ (Lp ℂ 2 μ) := hu₀_sm.approx
  let S : ℕ → ℝ × X → ℂ := fun n z ↦
    ∑ v ∈ (s n).range,
      (((s n) ⁻¹' {v}).preimage Prod.fst).indicator
        (fun z ↦ (Lp.aestronglyMeasurable v).mk v z.2) z
  have hS_sm : ∀ n, StronglyMeasurable (S n) := fun n ↦
    Finset.stronglyMeasurable_fun_sum _ fun v _ ↦
      ((Lp.aestronglyMeasurable v).stronglyMeasurable_mk.comp_measurable measurable_snd).indicator
        (((s n).measurableSet_fiber v).preimage measurable_fst)
  have hS_ae : ∀ n t, (fun x ↦ S n (t, x)) =ᵐ[μ] s n t := fun n t ↦ by
    have hpt : (fun x ↦ S n (t, x)) = (Lp.aestronglyMeasurable (s n t)).mk (s n t) := by
      ext x; dsimp only [S]
      rw [Finset.sum_eq_single (s n t)
        (fun v _ hv ↦ Set.indicator_of_notMem (by simp [Ne.symm hv]) _)
        (fun h ↦ absurd ((s n).mem_range_self t) h),
        Set.indicator_of_mem rfl]
    rw [hpt]; exact (Lp.aestronglyMeasurable (s n t)).ae_eq_mk.symm
  obtain ⟨n, hsumm_ae⟩ := exists_fast_approx_subseq μ u₀ hu₀_sm
  let W : ℝ × X → ℂ := fun z ↦ limUnder atTop (fun k ↦ S (n k) z)
  have hW_sm : StronglyMeasurable W := StronglyMeasurable.limUnder fun k ↦ hS_sm (n k)
  have hW_meas : AEStronglyMeasurable W (volume.prod μ) := hW_sm.aestronglyMeasurable
  have hW_ae : ∀ᵐ t ∂volume, (fun x ↦ W (t, x)) =ᵐ[μ] u t := by
    filter_upwards [hu_meas.ae_eq_mk, hsumm_ae] with t hut ⟨C_t, hC_t⟩
    rw [hut]
    let B := spanningSets μ
    let u_mk : X → ℂ := (Lp.aestronglyMeasurable (u₀ t)).mk (u₀ t)
    have hae_x : ∀ᵐ x ∂μ, Tendsto (fun k ↦ S (n k) (t, x)) atTop (𝓝 (u_mk x)) := by
      have hae_union : ∀ᵐ x ∂(μ.restrict (⋃ m, B m)),
          Tendsto (fun k ↦ S (n k) (t, x)) atTop (𝓝 (u_mk x)) := by
        rw [ae_restrict_iUnion_iff]
        intro m
        let G_sup : X → ℝ≥0∞ := fun x ↦
          ⨆ N : ℕ, ∑ k ∈ Finset.range N, ‖S (n k) (t, x) - u_mk x‖ₑ
        have hterm_meas : ∀ k, Measurable fun x ↦ ‖S (n k) (t, x) - u_mk x‖ₑ := fun k ↦
          ((hS_sm (n k)).measurable.comp (measurable_const.prodMk measurable_id) |>.sub
            (Lp.aestronglyMeasurable (u₀ t)).measurable_mk).eNorm
        have hg_meas : Measurable G_sup :=
          Measurable.iSup fun N ↦ Finset.measurable_sum _ fun k _ ↦ hterm_meas k
        have hmono_x : Monotone (fun N x ↦
            ∑ k ∈ Finset.range N, ‖S (n k) (t, x) - u_mk x‖ₑ) := fun a b hab x ↦
          Finset.sum_le_sum_of_subset (Finset.range_mono hab)
        have hlint_m : ∫⁻ x in B m, G_sup x ∂μ < ∞ := by
          rw [lintegral_iSup (fun N ↦ Finset.measurable_sum _ fun k _ ↦ hterm_meas k) hmono_x]
          refine iSup_lt_iff.2 ⟨μ (B m) ^ (1 / 2 : ℝ) * ENNReal.ofReal (max C_t 0), ?_, fun N ↦ ?_⟩
          · exact ENNReal.mul_lt_top
              (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_spanningSets_lt_top μ m).ne)
              ENNReal.ofReal_lt_top
          · rw [lintegral_finsetSum _ fun k _ ↦ hterm_meas k]
            calc ∑ k ∈ Finset.range N, ∫⁻ x in B m, ‖S (n k) (t, x) - u_mk x‖ₑ ∂μ
                ≤ ∑ k ∈ Finset.range N, μ (B m) ^ (1 / 2 : ℝ) * ‖s (n k) t - u₀ t‖ₑ := by
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  have hae_k : (fun x ↦ ‖S (n k) (t, x) - u_mk x‖ₑ) =ᵐ[μ.restrict (B m)]
                      fun x ↦ ‖(s (n k) t - u₀ t : Lp ℂ 2 μ) x‖ₑ := ae_restrict_of_ae <| by
                    filter_upwards [hS_ae (n k) t, Lp.coeFn_sub (s (n k) t) (u₀ t),
                      (Lp.aestronglyMeasurable (u₀ t)).ae_eq_mk] with x hx1 hx2 hx3
                    rw [hx1, hx2, Pi.sub_apply, hx3]
                  rw [lintegral_congr_ae hae_k]
                  exact setLIntegral_enorm_le_rpow_mul_enorm (s (n k) t - u₀ t) (B m)
              _ = μ (B m) ^ (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, ‖s (n k) t - u₀ t‖ₑ :=
                  (Finset.mul_sum _ _ _).symm
              _ ≤ μ (B m) ^ (1 / 2 : ℝ) * ENNReal.ofReal (max C_t 0) := by
                  gcongr
                  simp_rw [← ofReal_norm]
                  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
                  exact ENNReal.ofReal_le_ofReal ((hC_t N).trans (le_max_left C_t 0))
        filter_upwards [ae_lt_top hg_meas hlint_m.ne] with x hx_lt
        have hsumm_x : Summable fun k ↦ ‖S (n k) (t, x) - u_mk x‖ := by
          refine summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (c := (G_sup x).toReal) fun N ↦ ?_
          have hle_N : ∑ k ∈ Finset.range N, ‖S (n k) (t, x) - u_mk x‖ₑ ≤ G_sup x :=
            le_iSup (fun N ↦ ∑ k ∈ Finset.range N, ‖S (n k) (t, x) - u_mk x‖ₑ) N
          simp_rw [← ofReal_norm] at hle_N
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _] at hle_N
          exact (ENNReal.ofReal_le_iff_le_toReal hx_lt.ne).1 hle_N
        exact tendsto_sub_nhds_zero_iff.1
          (tendsto_zero_iff_norm_tendsto_zero.2 hsumm_x.tendsto_atTop_zero)
      rwa [iUnion_spanningSets μ, Measure.restrict_univ] at hae_union
    filter_upwards [hae_x, (Lp.aestronglyMeasurable (u₀ t)).ae_eq_mk] with x hx hx_mk
    rw [hx_mk]; exact hx.limUnder_eq
  refine ⟨W, hW_meas, fun A B hAm hAfin hBm hBfin ↦ ⟨hW_meas.restrict, ?_⟩, hW_ae⟩
  rw [hasFiniteIntegral_iff_eNorm, ← Measure.prod_restrict,
    lintegral_prod _ hW_sm.eNorm.aemeasurable]
  have hinner : ∀ᵐ t ∂(volume.restrict A),
      ∫⁻ x in B, ‖W (t, x)‖ₑ ∂μ ≤ μ B ^ (1 / 2 : ℝ) * ENNReal.ofReal (max M 0) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hW_ae] with t ht
    rw [lintegral_congr_ae (ae_restrict_of_ae (ht.mono fun x hx ↦ congrArg (‖·‖ₑ) hx))]
    refine (setLIntegral_enorm_le_rpow_mul_enorm (u t) B).trans
      (mul_le_mul_of_nonneg_left ?_ zero_le)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hM t).trans (le_max_left M 0))
  calc ∫⁻ t in A, ∫⁻ x in B, ‖W (t, x)‖ₑ ∂μ ∂volume
      ≤ ∫⁻ _ in A, μ B ^ (1 / 2 : ℝ) * ENNReal.ofReal (max M 0) ∂volume :=
        lintegral_mono_ae hinner
    _ = (μ B ^ (1 / 2 : ℝ) * ENNReal.ofReal (max M 0)) * volume A := by rw [setLIntegral_const]
    _ < ∞ := ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hBfin.ne)
          ENNReal.ofReal_lt_top) hAfin

/-- Inner product identity for `T T*`:
`∫ t, ∫ s, ⟪F t, (U t ∘L U s†) (F s)⟫_ℂ = ⟪∫ s, U s† (F s), ∫ s, U s† (F s)⟫_ℂ`. -/
private theorem ttStar_inner_identity {X : Type u} [MeasurableSpace X] (μ : Measure X)
    (U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (F : ℝ → Lp ℂ 2 μ)
    (hF_int : Integrable (fun s ↦ (U s).adjoint (F s)) volume) :
    ∫ t, (∫ s, ⟪F t, (U t ∘L (U s).adjoint) (F s)⟫_ℂ ∂volume) ∂volume =
      ⟪∫ s, (U s).adjoint (F s) ∂volume, ∫ s, (U s).adjoint (F s) ∂volume⟫_ℂ := by
  set G : ℝ → Lp ℂ 2 μ := fun s ↦ (U s).adjoint (F s)
  set v : Lp ℂ 2 μ := ∫ s, G s ∂volume
  have hinner : ∀ t : ℝ,
      (∫ s, ⟪F t, (U t ∘L (U s).adjoint) (F s)⟫_ℂ ∂volume) = ⟪G t, v⟫_ℂ := fun t ↦ by
    have hpt : (fun s ↦ ⟪F t, (U t ∘L (U s).adjoint) (F s)⟫_ℂ) = fun s ↦ ⟪G t, G s⟫_ℂ := by
      ext s; simp only [ContinuousLinearMap.comp_apply]
      exact (ContinuousLinearMap.adjoint_inner_left (U t) (G s) (F t)).symm
    rw [hpt, integral_inner hF_int (G t)]
  simp_rw [hinner]
  have hconj : (fun t ↦ ⟪G t, v⟫_ℂ) = fun t ↦ starRingEnd ℂ ⟪v, G t⟫_ℂ :=
    funext fun t ↦ (inner_conj_symm (G t) v).symm
  rw [hconj, integral_conj, integral_inner hF_int v, inner_conj_symm]

/-- **Duality `T → T*`**: the homogeneous `L² → L^q_t L^r_x` estimate implies the dual
`L^{q'}_t L^{r'}_x → L²` estimate with the same constant `C`. -/
theorem dual_of_homogeneous {X : Type u} [MeasurableSpace X] (μ : Measure X)
    (U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    {q q' r r' : ℝ≥0∞} [q.HolderConjugate q'] [r.HolderConjugate r'] (C : ℝ≥0∞)
    (hT : ∀ f : Lp ℂ 2 μ, eLpNorm (fun t ↦ eLpNorm (U t f) r μ) q volume ≤ C * ‖f‖ₑ) :
    ∀ F : ℝ → Lp ℂ 2 μ, Integrable (fun s ↦ (U s).adjoint (F s)) volume →
      (∀ s, MemLp (F s) r' μ) →
      ‖∫ s, (U s).adjoint (F s)‖ₑ ≤ C * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) q' volume := by
  intro F hF_int _
  set v : Lp ℂ 2 μ := ∫ s, (U s).adjoint (F s)
  rcases eq_or_ne v 0 with hv0 | hv0
  · simp [hv0]
  have hv_pos : 0 < ‖v‖ₑ := eNorm_pos.2 hv0
  have hsq : ‖v‖ₑ ^ 2 ≤ C * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) q' volume * ‖v‖ₑ := by
    calc ‖v‖ₑ ^ 2
        = ‖⟪v, v⟫_ℂ‖ₑ := (enorm_inner_self_eq_sq v).symm
      _ = ‖∫ s, ⟪(U s).adjoint (F s), v⟫_ℂ‖ₑ := by
          have hconj : (fun s ↦ ⟪(U s).adjoint (F s), v⟫_ℂ) =
              fun s ↦ starRingEnd ℂ ⟪v, (U s).adjoint (F s)⟫_ℂ := funext fun s ↦
            (inner_conj_symm ((U s).adjoint (F s)) v).symm
          rw [hconj, integral_conj, integral_inner hF_int v, inner_conj_symm]
      _ ≤ ∫⁻ s, ‖⟪(U s).adjoint (F s), v⟫_ℂ‖ₑ ∂volume := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ s, ‖⟪F s, U s v⟫_ℂ‖ₑ ∂volume := by
          congr 1; ext s; rw [ContinuousLinearMap.adjoint_inner_left]
      _ ≤ ∫⁻ s, eLpNorm (F s) r' μ * eLpNorm (U s v) r μ ∂volume := by
          refine lintegral_mono fun s ↦ ?_
          rw [L2.inner_def]; exact enorm_integral_inner_le_symm (F s) (U s v)
      _ ≤ eLpNorm (fun s ↦ eLpNorm (F s) r' μ) q' volume *
            eLpNorm (fun s ↦ eLpNorm (U s v) r μ) q volume := by
          simpa only [eNorm_eq_self] using
            lintegral_enorm_mul_le_eLpNorm_mul_symm
              (fun s ↦ eLpNorm (F s) r' μ) (fun s ↦ eLpNorm (U s v) r μ)
      _ ≤ eLpNorm (fun s ↦ eLpNorm (F s) r' μ) q' volume * (C * ‖v‖ₑ) := by
          gcongr; exact hT v
      _ = C * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) q' volume * ‖v‖ₑ := by ring
  rw [sq] at hsq
  exact (ENNReal.mul_le_mul_iff_left hv_pos.ne' eNorm_ne_top).1 hsq

/-- **Duality `T* → T T*`**: the dual `L^{q'}_t L^{r'}_x → L²` estimate with constant `C` implies
the bilinear `T T*` estimate with constant `C²`. -/
theorem ttStar_bilinear_of_dual {X : Type u} [MeasurableSpace X] (μ : Measure X)
    (U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    {q' r' : ℝ≥0∞} (C : ℝ≥0∞)
    (hTstar : ∀ F : ℝ → Lp ℂ 2 μ, Integrable (fun s ↦ (U s).adjoint (F s)) volume →
      (∀ s, MemLp (F s) r' μ) →
      ‖∫ s, (U s).adjoint (F s)‖ₑ ≤ C * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) q' volume) :
    ∀ F : ℝ → Lp ℂ 2 μ, Integrable (fun s ↦ (U s).adjoint (F s)) volume →
      (∀ s, MemLp (F s) r' μ) →
      ‖∫ t, ∫ s, ⟪F t, (U t ∘L (U s).adjoint) (F s)⟫_ℂ‖ₑ ≤
        C ^ 2 * (eLpNorm (fun s ↦ eLpNorm (F s) r' μ) q' volume) ^ 2 := by
  intro F hF_int hF_mem
  rw [ttStar_inner_identity μ U F hF_int, enorm_inner_self_eq_sq, ← mul_pow]
  exact pow_le_pow_left' (hTstar F hF_int hF_mem) 2

/-- **Duality `T T* → T*`**: the bilinear `T T*` estimate with constant `C²` implies the dual
`L^{q'}_t L^{r'}_x → L²` estimate with constant `C`. -/
theorem dual_of_ttStar_bilinear {X : Type u} [MeasurableSpace X] (μ : Measure X)
    (U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    {q' r' : ℝ≥0∞} (C : ℝ≥0∞)
    (hTTstar : ∀ F : ℝ → Lp ℂ 2 μ, Integrable (fun s ↦ (U s).adjoint (F s)) volume →
      (∀ s, MemLp (F s) r' μ) →
      ‖∫ t, ∫ s, ⟪F t, (U t ∘L (U s).adjoint) (F s)⟫_ℂ‖ₑ ≤
        C ^ 2 * (eLpNorm (fun s ↦ eLpNorm (F s) r' μ) q' volume) ^ 2) :
    ∀ F : ℝ → Lp ℂ 2 μ, Integrable (fun s ↦ (U s).adjoint (F s)) volume →
      (∀ s, MemLp (F s) r' μ) →
      ‖∫ s, (U s).adjoint (F s)‖ₑ ≤ C * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) q' volume := by
  intro F hF_int hF_mem
  have hle : ‖∫ s, (U s).adjoint (F s)‖ₑ ^ 2 ≤
      (C * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) q' volume) ^ 2 := by
    rw [← enorm_inner_self_eq_sq, ← ttStar_inner_identity μ U F hF_int, mul_pow]
    exact hTTstar F hF_int hF_mem
  exact (ENNReal.pow_le_pow_left_iff (by norm_num : 2 ≠ 0)).1 hle

private theorem simple_indicator_sum_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (r' : ℝ≥0∞) {m : ℕ} {A : Fin m → Set ℝ}
    (hAdisj : Pairwise fun i j ↦ Disjoint (A i) (A j)) (v : Fin m → Lp ℂ 2 μ) (s : ℝ) :
    eLpNorm ((∑ i : Fin m, (A i).indicator (fun _ ↦ v i) s : Lp ℂ 2 μ) : X → ℂ) r' μ =
      eLpNorm (∑ i : Fin m, (A i).indicator (fun _ ↦ (v i : X → ℂ)) s) r' μ := by
  refine eLpNorm_congr_ae ?_
  by_cases hs : ∃ i₀, s ∈ A i₀
  · obtain ⟨i₀, hi₀⟩ := hs
    have hFs : (∑ i : Fin m, (A i).indicator (fun _ ↦ v i) s) = v i₀ := by
      rw [Finset.sum_eq_single i₀
        (fun i _ hii₀ ↦ Set.indicator_of_notMem (Set.disjoint_right.1 (hAdisj hii₀) hi₀) _)
        (fun hi₀' ↦ absurd (Finset.mem_univ i₀) hi₀'), Set.indicator_of_mem hi₀]
    have hsum_v : (∑ i : Fin m, (A i).indicator (fun _ ↦ (v i : X → ℂ)) s) = (v i₀ : X → ℂ) := by
      rw [Finset.sum_eq_single i₀
        (fun i _ hii₀ ↦ Set.indicator_of_notMem (Set.disjoint_right.1 (hAdisj hii₀) hi₀) _)
        (fun hi₀' ↦ absurd (Finset.mem_univ i₀) hi₀'), Set.indicator_of_mem hi₀]
    rw [hFs, hsum_v]
  · push Not at hs
    rw [Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hs i) _,
      Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hs i) _]
    exact Lp.coeFn_zero ℂ 2 μ

/-- Shared Riesz-representation core passing from bilinear bounds on time-simple `L^{r'}` step
functions to the homogeneous `L² → L^q_t L^r_x` estimate, without requiring adjoint strong
measurability. -/
private theorem eProdLpNorm_le_of_bilinear_simple {X : Type u} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hU_meas : ∀ f : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ U t f) volume)
    (hU_bd : ∃ M : ℝ, ∀ t : ℝ, ‖U t‖ ≤ M)
    {q q' r r' : ℝ≥0∞} [q.HolderConjugate q'] [r.HolderConjugate r'] (C : ℝ≥0∞)
    (hbilin : ∀ (m : ℕ) (A : Fin m → Set ℝ) (v : Fin m → Lp ℂ 2 μ),
      (∀ i, MeasurableSet (A i)) → (∀ i, volume (A i) < ∞) →
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) → (∀ i, MemLp (v i) r' μ) →
      ‖∑ i : Fin m, ∫ t in A i,
        (∑ j : Fin m, ∫ s in A j, ⟪v i, (U t ∘L (U s).adjoint) (v j)⟫_ℂ ∂volume) ∂volume‖ₑ ≤
        C ^ 2 * (eLpNorm (fun s ↦
          eLpNorm (∑ i : Fin m, (A i).indicator (fun _ ↦ v i) s) r' μ) q' volume) ^ 2) :
    ∀ f : Lp ℂ 2 μ, eLpNorm (fun t ↦ eLpNorm (U t f) r μ) q volume ≤ C * ‖f‖ₑ := by
  obtain ⟨M, hM⟩ := hU_bd
  intro f
  obtain ⟨W, hW_meas, hW_loc, hW_ae⟩ :=
    exists_jointlyMeasurable_rep μ (fun t ↦ U t f) (hU_meas f) ⟨M * ‖f‖, fun t ↦
      (U t).le_of_opNorm_le (hM t) f⟩
  have hcongr : eLpNorm (fun t ↦ eLpNorm (U t f) r μ) q volume =
      eProdLpNorm W q r volume μ := by
    rw [eProdLpNorm_def]
    exact eLpNorm_congr_ae (hW_ae.mono fun t ht ↦ (eLpNorm_congr_ae ht).symm)
  rw [hcongr]
  refine eProdLpNorm_le_of_forall_isProductSimpleFunc_integral_mul_le (q' := q') (r' := r')
    hW_meas hW_loc ?_
  intro g hg_ps hg_norm
  obtain ⟨m, n, A, B, c, hAm, hAfin, hAdisj, hBm, hBfin, _, hg_eq⟩ := hg_ps
  let ψ : Fin n → Lp ℂ 2 μ := fun j ↦ indicatorConstLp 2 (hBm j) (hBfin j).ne (1 : ℂ)
  let v : Fin m → Lp ℂ 2 μ := fun i ↦ ∑ j : Fin n, starRingEnd ℂ (c i j) • ψ j
  have hv_ae : ∀ i, (v i : X → ℂ) =ᵐ[μ]
      fun x ↦ ∑ j : Fin n, starRingEnd ℂ (c i j) • (B j).indicator (fun _ ↦ (1 : ℂ)) x := by
    intro i
    have hsmul : ∀ j : Fin n,
        (⇑(starRingEnd ℂ (c i j) • ψ j) : X → ℂ) =ᵐ[μ]
          fun x ↦ starRingEnd ℂ (c i j) • (B j).indicator (fun _ ↦ (1 : ℂ)) x := fun j ↦ by
      filter_upwards [Lp.coeFn_smul (starRingEnd ℂ (c i j)) (ψ j),
        indicatorConstLp_coeFn (p := 2) (hs := hBm j) (hμs := (hBfin j).ne) (c := (1 : ℂ))] with
        x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2]
    filter_upwards [lp_coeFn_finset_sum Finset.univ fun j ↦ starRingEnd ℂ (c i j) • ψ j,
      ae_all_iff.2 hsmul] with x hx1 hx2
    rw [hx1]; exact Finset.sum_congr rfl fun j _ ↦ hx2 j
  have hv_mem : ∀ i, MemLp (v i) r' μ := fun i ↦
    (memLp_finsetSum Finset.univ fun j _ ↦
      (memLp_indicator_const r' (hBm j).nullMeasurableSet (1 : ℂ)
        (Or.inr (hBfin j).ne)).const_smul (starRingEnd ℂ (c i j))).ae_eq (hv_ae i).symm
  let F : ℝ → Lp ℂ 2 μ := fun s ↦ ∑ i : Fin m, (A i).indicator (fun _ ↦ v i) s
  have hF_norm : eLpNorm (fun s ↦ eLpNorm (F s) r' μ) q' volume ≤ 1 := by
    have hsm_g : StronglyMeasurable g := by
      rw [show g = fun z ↦ ∑ i : Fin m, ∑ j : Fin n,
          (A i ×ˢ B j).indicator (fun _ ↦ c i j) z from funext hg_eq]
      exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
        Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
          stronglyMeasurable_const.indicator ((hAm i).prod (hBm j))
    have hslice : ∀ s : ℝ, eLpNorm (F s) r' μ = eLpNorm (fun x ↦ g (s, x)) r' μ := by
      intro s
      have hae_s : (F s : X → ℂ) =ᵐ[μ] fun x ↦ starRingEnd ℂ (g (s, x)) := by
        by_cases hs : ∃ i₀, s ∈ A i₀
        · obtain ⟨i₀, hi₀⟩ := hs
          have hFs : F s = v i₀ := by
            dsimp only [F]
            rw [Finset.sum_eq_single i₀
              (fun i _ hii₀ ↦ Set.indicator_of_notMem (Set.disjoint_right.1 (hAdisj hii₀) hi₀) _)
              (fun hi₀' ↦ absurd (Finset.mem_univ i₀) hi₀'), Set.indicator_of_mem hi₀]
          rw [hFs]
          filter_upwards [hv_ae i₀] with x hx
          have hg_s : g (s, x) =
            ∑ j : Fin n, ((A i₀ ×ˢ B j).indicator (fun _ ↦ c i₀ j)) (s, x) := by
            rw [hg_eq (s, x)]
            refine Finset.sum_eq_single i₀ (fun i _ hii₀ ↦ Finset.sum_eq_zero fun j _ ↦
              Set.indicator_of_notMem (fun (hm : (s, x) ∈ A i ×ˢ B j) ↦
                Set.disjoint_right.1 (hAdisj hii₀) hi₀ hm.1) _)
              (fun hi₀' ↦ absurd (Finset.mem_univ i₀) hi₀')
          rw [hx, hg_s, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by by_cases hxB : x ∈ B j <;> simp [hi₀, hxB]
        · push Not at hs
          rw [show F s = 0 from Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hs i) _]
          filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
          rw [hx, Pi.zero_apply, hg_eq (s, x), Finset.sum_eq_zero fun i _ ↦
            Finset.sum_eq_zero fun j _ ↦
              Set.indicator_of_notMem (fun (hm : (s, x) ∈ A i ×ˢ B j) ↦ hs i hm.1) _, map_zero]
      have hgm : AEStronglyMeasurable (fun x ↦ g (s, x)) μ :=
        (hsm_g.comp_measurable measurable_prodMk_left).aestronglyMeasurable
      calc eLpNorm (F s) r' μ
          = eLpNorm (fun x ↦ starRingEnd ℂ (g (s, x))) r' μ := eLpNorm_congr_ae hae_s
        _ = eLpNorm (fun x ↦ ‖starRingEnd ℂ (g (s, x))‖ₑ) r' μ := (eLpNorm_eNorm _ hgm.star).symm
        _ = eLpNorm (fun x ↦ ‖g (s, x)‖ₑ) r' μ := by simp only [RCLike.eNorm_conj]
        _ = eLpNorm (fun x ↦ g (s, x)) r' μ := eLpNorm_eNorm _ hgm
    simp_rw [hslice]
    simpa only [eProdLpNorm_def] using hg_norm
  have hint_inner : ∀ (w h : Lp ℂ 2 μ) {A : Set ℝ}, volume A < ∞ →
      IntegrableOn (fun t ↦ ⟪w, U t h⟫_ℂ) A volume := fun w h {A} hAfin ↦ by
    refine IntegrableOn.of_bound hAfin ((hU_meas h).const_inner (c := w)).restrict
      (‖w‖ * max M 0 * ‖h‖) (ae_of_all _ fun t ↦ ?_)
    refine (norm_inner_le_norm _ _).trans ?_; rw [mul_assoc]; gcongr
    exact ((U t).le_of_opNorm_le (hM t) h).trans
      (mul_le_mul_of_nonneg_right (le_max_left M 0) (norm_nonneg h))
  have hint_eq : ∫ z, W z * g z ∂(volume.prod μ) =
      ∑ i : Fin m, ∫ t in A i, ⟪v i, U t f⟫_ℂ ∂volume := by
    have hpt : (fun z ↦ W z * g z) =
        fun z ↦ ∑ i : Fin m, ∑ j : Fin n, (A i ×ˢ B j).indicator (fun z ↦ W z * c i j) z := by
      ext z; rw [hg_eq z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hz : z ∈ A i ×ˢ B j <;> simp [hz]
    have hint_ij : ∀ i j,
        Integrable ((A i ×ˢ B j).indicator (fun z ↦ W z * c i j)) (volume.prod μ) := fun i j ↦
      (integrable_indicator_iff ((hAm i).prod (hBm j))).2
        ((hW_loc (A i) (B j) (hAm i) (hAfin i) (hBm j) (hBfin j)).mul_const (c i j))
    rw [hpt, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
    have hinner_j : ∀ j : Fin n,
        ∫ z, (A i ×ˢ B j).indicator (fun z ↦ W z * c i j) z ∂(volume.prod μ) =
          ∫ t in A i, ⟪starRingEnd ℂ (c i j) • ψ j, U t f⟫_ℂ ∂volume := fun j ↦ by
      rw [integral_indicator ((hAm i).prod (hBm j)),
        setIntegral_prod _ ((hW_loc (A i) (B j) (hAm i) (hAfin i) (hBm j) (hBfin j)).mul_const _)]
      refine setIntegral_congr_ae (hAm i) ?_
      filter_upwards [hW_ae] with t ht _
      have hset_eq : ∫ x in B j, W (t, x) * c i j ∂μ =
          c i j * ∫ x in B j, (U t f : X → ℂ) x ∂μ := by
        rw [← integral_const_mul]
        exact setIntegral_congr_ae (hBm j) (ht.mono fun x hx _ ↦ by dsimp only at hx; rw [hx,
          mul_comm])
      have hinner_psi : (⟪ψ j, U t f⟫_ℂ : ℂ) = ∫ x in B j, (U t f : X → ℂ) x ∂μ := by
        simpa using L2.inner_indicatorConstLp_eq_setIntegral_inner ℂ (U t f) (hBm j) 1 (hBfin j).ne
      rw [hset_eq, ← hinner_psi, inner_smul_left, starRingEnd_self_apply]
    simp_rw [hinner_j]
    rw [← integral_finsetSum _ fun j _ ↦ hint_inner (starRingEnd ℂ (c i j) • ψ j) f (hAfin i)]
    exact setIntegral_congr_ae (hAm i) (ae_of_all _ fun t _ ↦ by simp only [v, sum_inner])
  let Λ : Fin m → Lp ℂ 2 μ →L[ℂ] ℂ := fun i ↦
    LinearMap.mkContinuous
      { toFun := fun h ↦ ∫ t in A i, ⟪v i, U t h⟫_ℂ ∂volume
        map_add' := fun h₁ h₂ ↦ by
          simp only [map_add, inner_add_right]
          exact integral_add (hint_inner (v i) h₁ (hAfin i)) (hint_inner (v i) h₂ (hAfin i))
        map_smul' := fun a h ↦ by
          simp only [map_smul, inner_smul_right, RingHom.id_apply]; exact integral_smul a _ }
      (‖v i‖ * max M 0 * volume.real (A i)) fun h ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        refine (norm_setIntegral_le_of_norm_le_const (C := ‖v i‖ * max M 0 * ‖h‖)
          (hAfin i) fun t _ ↦ ?_).trans_eq (by ring)
        refine (norm_inner_le_norm _ _).trans ?_; rw [mul_assoc]; gcongr
        exact ((U t).le_of_opNorm_le (hM t) h).trans
          (mul_le_mul_of_nonneg_right (le_max_left M 0) (norm_nonneg h))
  let w : Lp ℂ 2 μ := ∑ i : Fin m, (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm (Λ i)
  have hw_apply : ∀ h : Lp ℂ 2 μ,
      ⟪w, h⟫_ℂ = ∑ i : Fin m, ∫ t in A i, ⟪v i, U t h⟫_ℂ ∂volume := fun h ↦ by
    simp only [w, sum_inner, InnerProductSpace.toDual_symm_apply]; rfl
  have hw_sq : ‖w‖ₑ ^ 2 ≤ C ^ 2 := by
    have hww : ⟪w, w⟫_ℂ = ∑ i : Fin m, ∫ t in A i,
        (∑ j : Fin m, ∫ s in A j, ⟪v i, (U t ∘L (U s).adjoint) (v j)⟫_ℂ ∂volume) ∂volume := by
      rw [hw_apply w]
      refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_ae (hAm i) (ae_of_all _ fun t _ ↦ ?_)
      rw [← ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm ((U t).adjoint (v i)) w,
        hw_apply ((U t).adjoint (v i)), map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_conj]
      refine setIntegral_congr_ae (hAm j) (ae_of_all _ fun s _ ↦ ?_)
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_left]; rfl
    calc ‖w‖ₑ ^ 2
        = ‖⟪w, w⟫_ℂ‖ₑ := (@enorm_inner_self_eq_sq (Lp ℂ 2 μ) _ _ w).symm
      _ = ‖∑ i : Fin m, ∫ t in A i,
            (∑ j : Fin m, ∫ s in A j, ⟪v i, (U t ∘L (U s).adjoint) (v j)⟫_ℂ ∂volume) ∂volume‖ₑ := by
          rw [hww]
      _ ≤ C ^ 2 * (eLpNorm (fun s ↦ eLpNorm (F s) r' μ) q' volume) ^ 2 := by
          have hF_eq : (fun s ↦ eLpNorm (F s) r' μ) =
              fun s ↦ eLpNorm (∑ i : Fin m, (A i).indicator (fun _ ↦ (v i : X → ℂ)) s) r' μ :=
            funext fun s ↦ simple_indicator_sum_eq μ r' hAdisj v s
          rw [hF_eq]; exact hbilin m A v hAm hAfin hAdisj hv_mem
      _ ≤ C ^ 2 * 1 ^ 2 := by gcongr
      _ = C ^ 2 := by simp
  have hw_le : ‖w‖ₑ ≤ C := (ENNReal.pow_le_pow_left_iff (by norm_num : 2 ≠ 0)).1 hw_sq
  calc ‖∫ z, W z * g z ∂(volume.prod μ)‖ₑ
      = ‖⟪w, f⟫_ℂ‖ₑ := by rw [hint_eq, hw_apply f]
    _ ≤ ‖w‖ₑ * ‖f‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg w)]
        exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm w f)
    _ ≤ C * ‖f‖ₑ := by gcongr

/-- **Duality `T* → T`**: assuming adjoint strong measurability `s ↦ U(s)* v`, the dual
`L^{q'}_t L^{r'}_x → L²` estimate implies the homogeneous `L² → L^q_t L^r_x` estimate with the
same constant `C`. -/
theorem homogeneous_of_dual {X : Type u} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hU_meas : ∀ f : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ U t f) volume)
    (hU_adj : ∀ v : Lp ℂ 2 μ, AEStronglyMeasurable (fun s ↦ (U s).adjoint v) volume)
    (hU_bd : ∃ M : ℝ, ∀ t : ℝ, ‖U t‖ ≤ M)
    {q q' r r' : ℝ≥0∞} [q.HolderConjugate q'] [r.HolderConjugate r'] (C : ℝ≥0∞)
    (hTstar : ∀ F : ℝ → Lp ℂ 2 μ, Integrable (fun s ↦ (U s).adjoint (F s)) volume →
      (∀ s, MemLp (F s) r' μ) →
      ‖∫ s, (U s).adjoint (F s)‖ₑ ≤ C * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) q' volume) :
    ∀ f : Lp ℂ 2 μ, eLpNorm (fun t ↦ eLpNorm (U t f) r μ) q volume ≤ C * ‖f‖ₑ := by
  obtain ⟨M, hM⟩ := hU_bd
  have hadj_bd : ∀ s, ‖(U s).adjoint‖ ≤ max M 0 := fun s ↦ by
    rw [LinearIsometryEquiv.norm_map]; exact (hM s).trans (le_max_left M 0)
  refine eProdLpNorm_le_of_bilinear_simple (q := q) (q' := q') (r := r) (r' := r')
    μ U hU_meas ⟨M, hM⟩ C ?_
  intro m A v hAm hAfin hAdisj hv_mem
  let F : ℝ → Lp ℂ 2 μ := fun s ↦ ∑ i : Fin m, (A i).indicator (fun _ ↦ v i) s
  have hF_mem : ∀ s, MemLp (F s) r' μ := fun s ↦ by
    by_cases hs : ∃ i₀, s ∈ A i₀
    · obtain ⟨i₀, hi₀⟩ := hs
      rw [show F s = v i₀ by
        dsimp only [F]
        rw [Finset.sum_eq_single i₀
          (fun i _ hii₀ ↦ Set.indicator_of_notMem (Set.disjoint_right.1 (hAdisj hii₀) hi₀) _)
          (fun hi₀' ↦ absurd (Finset.mem_univ i₀) hi₀'), Set.indicator_of_mem hi₀]]
      exact hv_mem i₀
    · push Not at hs
      rw [show F s = 0 from Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hs i) _]
      exact (MemLp.zero : MemLp (0 : X → ℂ) r' μ).ae_eq (Lp.coeFn_zero ℂ 2 μ).symm
  have hF_int : Integrable (fun s ↦ (U s).adjoint (F s)) volume := by
    have hpt : (fun s ↦ (U s).adjoint (F s)) =
        fun s ↦ ∑ i : Fin m, (A i).indicator (fun s ↦ (U s).adjoint (v i)) s := funext fun s ↦
      map_indicator_finset_sum hAdisj v (fun s u ↦ (U s).adjoint u) (fun s ↦ map_zero _) s
    rw [hpt]
    refine integrable_finsetSum Finset.univ fun i _ ↦ (integrable_indicator_iff (hAm i)).2 ?_
    exact IntegrableOn.of_bound (hAfin i) (hU_adj (v i)).restrict (max M 0 * ‖v i‖)
      (ae_of_all _ fun s ↦ (U s).adjoint.le_of_opNorm_le (hadj_bd s) (v i))
  have hF_norm_eq : (fun s ↦ eLpNorm (F s) r' μ) =
      fun s ↦ eLpNorm (∑ i : Fin m, (A i).indicator (fun _ ↦ (v i : X → ℂ)) s) r' μ :=
    funext fun s ↦ simple_indicator_sum_eq μ r' hAdisj v s
  have hint_s : ∀ (i j : Fin m) (t : ℝ),
      IntegrableOn (fun s ↦ ⟪v i, (U t ∘L (U s).adjoint) (v j)⟫_ℂ) (A j) volume := fun i j t ↦ by
    have hmeas' : AEStronglyMeasurable
        (fun s ↦ ⟪v i, (U t ∘L (U s).adjoint) (v j)⟫_ℂ) volume := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left] using
        (hU_adj (v j)).const_inner (𝕜 := ℂ) (c := (U t).adjoint (v i))
    refine IntegrableOn.of_bound (hAfin j) hmeas'.restrict
      (‖v i‖ * max M 0 * max M 0 * ‖v j‖) (ae_of_all _ fun s ↦ ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 : ‖(U t ∘L (U s).adjoint) (v j)‖ ≤ max M 0 * (max M 0 * ‖v j‖) :=
      ((U t).le_of_opNorm_le ((hM t).trans (le_max_left M 0)) _).trans
        (mul_le_mul_of_nonneg_left ((U s).adjoint.le_of_opNorm_le (hadj_bd s) (v j))
          (le_max_right M 0))
    exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring)
  have hinner_t : ∀ (i : Fin m) (t : ℝ),
      (∑ j : Fin m, ∫ s in A j, ⟪v i, (U t ∘L (U s).adjoint) (v j)⟫_ℂ ∂volume) =
        ∫ s, ⟪v i, (U t ∘L (U s).adjoint) (F s)⟫_ℂ ∂volume := fun i t ↦ by
    have hpt_s : (fun s ↦ ⟪v i, (U t ∘L (U s).adjoint) (F s)⟫_ℂ) =
        fun s ↦ ∑ j : Fin m, (A j).indicator
          (fun s ↦ ⟪v i, (U t ∘L (U s).adjoint) (v j)⟫_ℂ) s := funext fun s ↦
      map_indicator_finset_sum hAdisj v (fun s u ↦ ⟪v i, (U t ∘L (U s).adjoint) u⟫_ℂ)
        (fun _ ↦ by simp) s
    rw [hpt_s, integral_finsetSum _ fun j _ ↦ (integrable_indicator_iff (hAm j)).2 (hint_s i j t)]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_indicator (hAm j)).symm
  have hint_t : ∀ i : Fin m,
      IntegrableOn (fun t ↦ ∫ s, ⟪v i, (U t ∘L (U s).adjoint) (F s)⟫_ℂ ∂volume) (A i) volume := by
    intro i
    have hpt_int : (fun t ↦ ∫ s, ⟪v i, (U t ∘L (U s).adjoint) (F s)⟫_ℂ ∂volume) =
        fun t ↦ ⟪(U t).adjoint (v i), ∫ s, (U s).adjoint (F s) ∂volume⟫_ℂ := funext fun t ↦ by
      have h1 : (fun s ↦ ⟪v i, (U t ∘L (U s).adjoint) (F s)⟫_ℂ) =
          fun s ↦ ⟪(U t).adjoint (v i), (U s).adjoint (F s)⟫_ℂ := funext fun s ↦ by
        simp only [ContinuousLinearMap.comp_apply]
        exact (ContinuousLinearMap.adjoint_inner_left (U t) ((U s).adjoint (F s)) (v i)).symm
      rw [h1, integral_inner hF_int ((U t).adjoint (v i))]
    rw [hpt_int]
    refine IntegrableOn.of_bound (hAfin i) ((hU_adj (v i)).inner_const).restrict
      (max M 0 * ‖v i‖ * ‖∫ s, (U s).adjoint (F s) ∂volume‖) (ae_of_all _ fun t ↦ ?_)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((U t).adjoint.le_of_opNorm_le (hadj_bd t) (v i)) (norm_nonneg _))
  have hsum_eq : (∑ i : Fin m, ∫ t in A i,
      (∑ j : Fin m, ∫ s in A j, ⟪v i, (U t ∘L (U s).adjoint) (v j)⟫_ℂ ∂volume) ∂volume) =
      ∫ t, ∫ s, ⟪F t, (U t ∘L (U s).adjoint) (F s)⟫_ℂ ∂volume ∂volume := by
    simp_rw [hinner_t]
    have hpt_t : (fun t ↦ ∫ s, ⟪F t, (U t ∘L (U s).adjoint) (F s)⟫_ℂ ∂volume) =
        fun t ↦ ∑ i : Fin m, (A i).indicator
          (fun t ↦ ∫ s, ⟪v i, (U t ∘L (U s).adjoint) (F s)⟫_ℂ ∂volume) t := funext fun t ↦
      map_indicator_finset_sum hAdisj v
        (fun t u ↦ ∫ s, ⟪u, (U t ∘L (U s).adjoint) (F s)⟫_ℂ ∂volume) (fun _ ↦ by simp) t
    rw [hpt_t, integral_finsetSum _ fun i _ ↦ (integrable_indicator_iff (hAm i)).2 (hint_t i)]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_indicator (hAm i)).symm
  rw [hsum_eq]
  exact (ttStar_bilinear_of_dual (q' := q') (r' := r')
    μ U C hTstar F hF_int hF_mem).trans_eq (by rw [hF_norm_eq])

/-- In a separable `L²(X, μ)` space, strong measurability of `t ↦ U(t) f` automatically implies
strong measurability of `s ↦ U(s)* v` via Pettis's measurability theorem. -/
theorem aestronglyMeasurable_adjoint_of_separableSpace {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [SeparableSpace (Lp ℂ 2 μ)] (U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hU : ∀ f : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ U t f) volume) (v : Lp ℂ 2 μ) :
    AEStronglyMeasurable (fun s ↦ (U s).adjoint v) volume := by
  rw [TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℂ)]
  intro f
  have hadj' : (fun s ↦ ⟪f, (U s).adjoint v⟫_ℂ) = fun s ↦ ⟪U s f, v⟫_ℂ := funext fun s ↦
    ContinuousLinearMap.adjoint_inner_right (U s) f v
  rw [hadj']; exact (hU f).inner_const

/-- **Three-way `T ↔ T* ↔ T T*` mixed-norm duality** for a strongly measurable, uniformly
bounded operator family `U(t)` on `L²(X, μ)`. -/
theorem mixedTimeSpace_ttStar_duality {X : Type u} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hU_meas : ∀ f : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ U t f) volume)
    (hU_adj : ∀ v : Lp ℂ 2 μ, AEStronglyMeasurable (fun s ↦ (U s).adjoint v) volume)
    (hU_bd : ∃ M : ℝ, ∀ t : ℝ, ‖U t‖ ≤ M)
    {q q' r r' : ℝ≥0∞} [q.HolderConjugate q'] [r.HolderConjugate r'] (C : ℝ≥0∞) :
    ((∀ f : Lp ℂ 2 μ, eLpNorm (fun t ↦ eLpNorm (U t f) r μ) q volume ≤ C * ‖f‖ₑ) ↔
      (∀ F : ℝ → Lp ℂ 2 μ, Integrable (fun s ↦ (U s).adjoint (F s)) volume →
        (∀ s, MemLp (F s) r' μ) →
        ‖∫ s, (U s).adjoint (F s)‖ₑ ≤ C * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) q' volume)) ∧
    ((∀ F : ℝ → Lp ℂ 2 μ, Integrable (fun s ↦ (U s).adjoint (F s)) volume →
        (∀ s, MemLp (F s) r' μ) →
        ‖∫ s, (U s).adjoint (F s)‖ₑ ≤ C * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) q' volume) ↔
      (∀ F : ℝ → Lp ℂ 2 μ, Integrable (fun s ↦ (U s).adjoint (F s)) volume →
        (∀ s, MemLp (F s) r' μ) →
        ‖∫ t, ∫ s, ⟪F t, (U t ∘L (U s).adjoint) (F s)⟫_ℂ‖ₑ ≤
          C ^ 2 * (eLpNorm (fun s ↦ eLpNorm (F s) r' μ) q' volume) ^ 2)) :=
  ⟨⟨dual_of_homogeneous (q := q) (q' := q') (r := r) (r' := r') μ U C,
      homogeneous_of_dual μ U hU_meas hU_adj hU_bd C⟩,
   ⟨ttStar_bilinear_of_dual (q' := q') (r' := r') μ U C,
      dual_of_ttStar_bilinear (q' := q') (r' := r') μ U C⟩⟩

/-! ### 4. Non-Endpoint Abstract Keel–Tao Strichartz Estimates -/

/-- Combines Riesz–Thorin `L^{r'} → L^r` dispersive decay, 1D Hardy–Littlewood–Sobolev, and 1D
Hölder inequality for non-endpoint Strichartz pairs with `2 < q < ∞`. -/
private theorem rieszPotential_pairing_le {X : Type u} [MeasurableSpace X]
    {μ : Measure X} {σ : ℝ} (P : DispersivePropagator μ σ)
    {q q' r : ℝ≥0∞} (r' : ℝ≥0∞) (hadm : TauCeti.IsStrichartzAdmissible σ q r) (hq : 2 < q)
    (hqtop : q ≠ ∞) [q'.HolderConjugate q] [r'.HolderConjugate r] :
    ∃ C_P C_HLS C : ℝ≥0,
      (C : ℝ≥0∞) ^ 2 = C_P * C_HLS ∧
      (∀ (v₁ v₂ : Lp ℂ 2 μ) (t s : ℝ), t ≠ s → MemLp v₂ r' μ →
        ‖⟪v₁, (P.op t ∘L (P.op s).adjoint) v₂⟫_ℂ‖ₑ ≤
          C_P * (eLpNorm v₁ r' μ *
            (‖t - s‖ₑ ^ ((1 - 2 * (q⁻¹).toReal) - Module.finrank ℝ ℝ) *
              eLpNorm v₂ r' μ))) ∧
      (∀ φ : ℝ → ℝ≥0∞,
        ∫⁻ t, φ t * TauCeti.rieszPotential volume (1 - 2 * (q⁻¹).toReal) φ t ∂volume ≤
          C_HLS * (eLpNorm φ q' volume) ^ 2) := by
  have hqq' : q'.HolderConjugate q := inferInstance
  have hr2 : 2 ≤ r := hadm.two_le_space
  set α : ℝ := 1 - 2 * (q⁻¹).toReal
  have hα : 0 < α := sub_pos.2 (two_mul_inv_toReal_lt_one hq)
  have hq0 : q ≠ 0 := (two_pos.trans hq).ne'
  have hq'0 : q' ≠ 0 := hqq'.ne_zero
  have hq'top : q' ≠ ∞ := by
    rintro rfl
    have hq1 : q = 1 := ENNReal.HolderTriple.unique_of_ne_zero ∞ q 1 one_ne_zero
    subst hq1; norm_num at hq
  have hinv_sum : (q'⁻¹).toReal + (q⁻¹).toReal = 1 := by
    rw [← ENNReal.toReal_add (ENNReal.inv_ne_top.2 hq'0) (ENNReal.inv_ne_top.2 hq0),
      hqq'.inv_add_inv_eq_one, ENNReal.toReal_one]
  have hq_pos : 0 < (q⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hqtop) (ENNReal.inv_ne_top.2 hq0)
  have h1_lt_q' : (1 : ℝ≥0∞) < q' := by
    rw [← ENNReal.inv_lt_inv, inv_one, ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hq'0)]
    exact ENNReal.ofReal_lt_one.2 (by linarith)
  set p₀ : ℝ≥0 := q'.toNNReal
  set q₀ : ℝ≥0 := q.toNNReal
  have hp₀_coe : (p₀ : ℝ≥0∞) = q' := ENNReal.coe_toNNReal hq'top
  have hq₀_coe : (q₀ : ℝ≥0∞) = q := ENNReal.coe_toNNReal hqtop
  have hp₀ : 1 < p₀ := ENNReal.coe_lt_coe.1 (by simpa [hp₀_coe] using h1_lt_q')
  have hp₀q₀ : (q₀ : ℝ)⁻¹ = (p₀ : ℝ)⁻¹ - α / Module.finrank ℝ ℝ := by
    rw [Module.finrank_self, Nat.cast_one, div_one]
    have hp₀_real : (p₀ : ℝ) = q'.toReal := rfl
    have hq₀_real : (q₀ : ℝ) = q.toReal := rfl
    rw [hp₀_real, hq₀_real, ← ENNReal.toReal_inv, ← ENNReal.toReal_inv]; linarith
  obtain ⟨C_HLS, hHLS⟩ :=
    TauCeti.exists_eLpNorm_rieszPotential_le (E := ℝ) (F := ℝ≥0∞) volume hα hp₀ hp₀q₀
  set C_P : ℝ≥0 :=
    P.dispersiveConst ^ (1 - 2 * (r⁻¹).toReal) * P.energyConst ^ (4 * (r⁻¹).toReal)
  set C : ℝ≥0 := (Real.sqrt ((C_P : ℝ) * C_HLS)).toNNReal
  refine ⟨C_P, C_HLS, C, ?_, ?_, ?_⟩
  · have hnonneg : 0 ≤ (C_P : ℝ) * C_HLS := by positivity
    rw [← ENNReal.coe_pow, ← ENNReal.coe_mul, ENNReal.coe_inj, ← NNReal.coe_inj,
      NNReal.coe_pow, NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
      Real.sq_sqrt hnonneg]
  · intro v₁ v₂ t s hts hv₂
    have hinner : ‖⟪v₁, (P.op t ∘L (P.op s).adjoint) v₂⟫_ℂ‖ₑ ≤
        eLpNorm v₁ r' μ * eLpNorm ((P.op t ∘L (P.op s).adjoint) v₂) r μ := by
      rw [L2.inner_def]
      exact enorm_integral_inner_le_symm v₁ ((P.op t ∘L (P.op s).adjoint) v₂)
    have hdec := P.dispersiveDecay_interpolated hr2 hts hv₂
    have hexp : -σ * (1 - 2 * (r⁻¹).toReal) = α - Module.finrank ℝ ℝ := by
      rw [Module.finrank_self, Nat.cast_one]
      linarith [isStrichartzAdmissible_scaling_decay_eq hadm]
    have hker : ENNReal.ofReal (|t - s| ^ (-σ * (1 - 2 * (r⁻¹).toReal))) =
        ‖t - s‖ₑ ^ (α - Module.finrank ℝ ℝ) := by
      rw [hexp, ← Real.norm_eq_abs, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hts))]
    refine hinner.trans ?_
    rw [hker] at hdec
    calc eLpNorm v₁ r' μ * eLpNorm ((P.op t ∘L (P.op s).adjoint) v₂) r μ
        ≤ eLpNorm v₁ r' μ * (↑C_P * ‖t - s‖ₑ ^ (α - Module.finrank ℝ ℝ) * eLpNorm v₂ r' μ) := by
          gcongr
      _ = ↑C_P * (eLpNorm v₁ r' μ *
            (‖t - s‖ₑ ^ (α - Module.finrank ℝ ℝ) * eLpNorm v₂ r' μ)) := by ring
  · intro φ
    calc ∫⁻ t, φ t * TauCeti.rieszPotential volume α φ t ∂volume
        ≤ eLpNorm φ q' volume * eLpNorm (TauCeti.rieszPotential volume α φ) q volume := by
          simpa only [eNorm_eq_self] using
            lintegral_enorm_mul_le_eLpNorm_mul_symm φ (TauCeti.rieszPotential volume α φ)
      _ ≤ eLpNorm φ q' volume * (↑C_HLS * eLpNorm φ q' volume) := by
          have hφ := hHLS φ; rw [hp₀_coe, hq₀_coe] at hφ; gcongr
      _ = ↑C_HLS * (eLpNorm φ q' volume) ^ 2 := by ring

/-- **Non-endpoint Dual Strichartz Estimate (`T*`)**: for any dispersive propagator `P` with
decay exponent `σ > 0` and any non-endpoint Strichartz admissible pair `(q, r)` with `2 < q`,
`‖∫ s, P.op(s)* (F s)‖_{L²} ≤ C ‖F‖_{L^{q'}_t L^{r'}_x}`. -/
theorem nonEndpoint_dual_strichartz {X : Type u} [MeasurableSpace X]
    {μ : Measure X} {σ : ℝ} (P : DispersivePropagator μ σ)
    {q q' r r' : ℝ≥0∞} (hadm : TauCeti.IsStrichartzAdmissible σ q r) (hq : 2 < q)
    [q'.HolderConjugate q] [r'.HolderConjugate r] :
    ∃ C : ℝ≥0, ∀ F : ℝ → Lp ℂ 2 μ,
      Integrable (fun s ↦ (P.op s).adjoint (F s)) volume →
      (∀ s, MemLp (F s) r' μ) →
      ‖∫ s, (P.op s).adjoint (F s)‖ₑ ≤ C * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) q' volume := by
  rcases eq_or_ne q ∞ with rfl | hqtop
  · obtain rfl : r = 2 := (TauCeti.isStrichartzAdmissible_top_left_iff.1 hadm).2
    obtain rfl : q' = 1 := ENNReal.HolderTriple.unique_of_ne_zero ∞ q' 1 one_ne_zero
    obtain rfl : r' = 2 := ENNReal.HolderTriple.unique_of_ne_zero 2 r' 2 one_ne_zero
    refine ⟨P.energyConst, fun F _ _ ↦ ?_⟩
    calc ‖∫ s, (P.op s).adjoint (F s)‖ₑ
        ≤ ∫⁻ s, ‖(P.op s).adjoint (F s)‖ₑ ∂volume := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ s, ↑P.energyConst * eLpNorm (F s) 2 μ ∂volume := by
          refine lintegral_mono fun s ↦ ?_
          rw [lp_eLpNorm_eq_enorm (F s)]
          have hnorm : ‖(P.op s).adjoint‖ ≤ P.energyConst := by
            rw [LinearIsometryEquiv.norm_map]; exact P.energy_bound s
          exact ENNReal.coe_le_coe.2 ((P.op s).adjoint.le_of_opNorm_le hnorm (F s))
      _ = ↑P.energyConst * ∫⁻ s, eLpNorm (F s) 2 μ ∂volume :=
          lintegral_const_mul' _ _ ENNReal.coe_ne_top
      _ ≤ ↑P.energyConst * eLpNorm (fun s ↦ eLpNorm (F s) 2 μ) 1 volume := by
          gcongr
          simpa only [eNorm_eq_self] using
            lintegral_eNorm_le_eLpNorm_one (f := fun s ↦ eLpNorm (F s) 2 μ) (μ := volume)
  · obtain ⟨C_P, C_HLS, C, hC_sq, hpair, hrp⟩ :=
      rieszPotential_pairing_le (q' := q') P r' hadm hq hqtop
    refine ⟨C, fun F hF_int hF_mem ↦ ?_⟩
    set φ : ℝ → ℝ≥0∞ := fun s ↦ eLpNorm (F s) r' μ
    set v : Lp ℂ 2 μ := ∫ s, (P.op s).adjoint (F s)
    have hsq : ‖v‖ₑ ^ 2 ≤ (↑C * eLpNorm φ q' volume) ^ 2 := by
      calc ‖v‖ₑ ^ 2
          = ‖∫ t, ∫ s, ⟪F t, (P.op t ∘L (P.op s).adjoint) (F s)⟫_ℂ ∂volume ∂volume‖ₑ := by
            rw [ttStar_inner_identity μ P.op F hF_int, enorm_inner_self_eq_sq]
        _ ≤ ∫⁻ t, ‖∫ s, ⟪F t, (P.op t ∘L (P.op s).adjoint) (F s)⟫_ℂ ∂volume‖ₑ ∂volume :=
            eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ t, ∫⁻ s, ‖⟪F t, (P.op t ∘L (P.op s).adjoint) (F s)⟫_ℂ‖ₑ ∂volume ∂volume :=
            lintegral_mono fun t ↦ eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ t, ↑C_P * (φ t * TauCeti.rieszPotential volume (1 -
          2 * (q⁻¹).toReal) φ t) ∂volume := by
            refine lintegral_mono fun t ↦ ?_
            rw [TauCeti.rieszPotential_def, ← lintegral_const_mul' _ _ (hF_mem t).eLpNorm_ne_top,
              ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
            refine lintegral_mono_ae ?_
            have hae : ∀ᵐ s ∂volume, t ≠ s := by
              rw [ae_iff, show {s : ℝ | ¬ t ≠ s} = {t} by ext s; simp [eq_comm], measure_singleton]
            filter_upwards [hae] with s hts
            simpa only [eNorm_eq_self, φ] using hpair (F t) (F s) t s hts (hF_mem s)
        _ = ↑C_P * ∫⁻ t, φ t * TauCeti.rieszPotential volume (1 - 2 * (q⁻¹).toReal) φ t ∂volume :=
            lintegral_const_mul' _ _ ENNReal.coe_ne_top
        _ ≤ ↑C_P * (↑C_HLS * (eLpNorm φ q' volume) ^ 2) := by gcongr; exact hrp φ
        _ = (↑C * eLpNorm φ q' volume) ^ 2 := by rw [mul_pow, hC_sq, mul_assoc]
    exact (ENNReal.pow_le_pow_left_iff (by norm_num : 2 ≠ 0)).1 hsq

/-- **Non-endpoint Homogeneous Strichartz Estimate (`T`)**: for any dispersive propagator `P` with
decay exponent `σ > 0` and any non-endpoint Strichartz admissible pair `(q, r)` with `2 < q`,
`‖P.op(·) f‖_{L^q_t L^r_x} ≤ C ‖f‖_{L²}`. -/
theorem nonEndpoint_homogeneous_strichartz {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {σ : ℝ} (P : DispersivePropagator μ σ)
    {q q' r r' : ℝ≥0∞} (hadm : TauCeti.IsStrichartzAdmissible σ q r) (hq : 2 < q)
    [q'.HolderConjugate q] [r'.HolderConjugate r] :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 μ,
      eLpNorm (fun t ↦ eLpNorm (P.op t f) r μ) q volume ≤ C * ‖f‖ₑ := by
  rcases eq_or_ne q ∞ with rfl | hqtop
  · obtain rfl : r = 2 := (TauCeti.isStrichartzAdmissible_top_left_iff.1 hadm).2
    refine ⟨P.energyConst, fun f ↦ ?_⟩
    have hpt : (fun t ↦ eLpNorm (P.op t f) 2 μ) = fun t ↦ ‖P.op t f‖ₑ :=
      funext fun t ↦ lp_eLpNorm_eq_enorm (P.op t f)
    rw [hpt, eLpNorm_eNorm _ (P.stronglyMeasurable_apply f)]
    simpa using eLpNorm_le_of_ae_eNorm_bound (p := ∞) (P.stronglyMeasurable_apply f)
      (ae_of_all _ fun t ↦ P.enorm_op_apply_le t f)
  · obtain ⟨C_P, C_HLS, C, hC_sq, hpair, hrp⟩ :=
      rieszPotential_pairing_le (q' := q') P r' hadm hq hqtop
    refine ⟨C, eProdLpNorm_le_of_bilinear_simple (q := q) (q' := q') (r := r) (r' := r')
      μ P.op P.stronglyMeasurable_apply ⟨P.energyConst, P.energy_bound⟩ C ?_⟩
    intro m A v hAm _ hAdisj hv_mem
    set F : ℝ → Lp ℂ 2 μ := fun s ↦ ∑ i : Fin m, (A i).indicator (fun _ ↦ v i) s
    set φ : ℝ → ℝ≥0∞ := fun s ↦ ∑ i : Fin m, (A i).indicator (fun _ ↦ eLpNorm (v i) r' μ) s
    have hφ_meas : Measurable φ :=
      Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hAm i)
    have hφ_eq : ∀ s : ℝ, eLpNorm (F s) r' μ = φ s := fun s ↦
      map_indicator_finset_sum hAdisj v (fun _ (u : Lp ℂ 2 μ) ↦ eLpNorm u r' μ)
        (fun _ ↦ (eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 μ)).trans eLpNorm_zero) s
    have hinner_t : ∀ (i : Fin m) (t : ℝ),
        ‖∑ j : Fin m, ∫ s in A j, ⟪v i, (P.op t ∘L (P.op s).adjoint) (v j)⟫_ℂ ∂volume‖ₑ ≤
          ↑C_P * (eLpNorm (v i) r' μ *
            TauCeti.rieszPotential volume (1 - 2 * (q⁻¹).toReal) φ t) := by
      intro i t
      calc ‖∑ j : Fin m, ∫ s in A j, ⟪v i, (P.op t ∘L (P.op s).adjoint) (v j)⟫_ℂ ∂volume‖ₑ
          ≤ ∑ j : Fin m, ‖∫ s in A j, ⟪v i, (P.op t ∘L (P.op s).adjoint) (v j)⟫_ℂ ∂volume‖ₑ :=
            eNorm_sum_le _ _
        _ ≤ ∑ j : Fin m, ∫⁻ s in A j,
              ‖⟪v i, (P.op t ∘L (P.op s).adjoint) (v j)⟫_ℂ‖ₑ ∂volume :=
            Finset.sum_le_sum fun j _ ↦ eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∑ j : Fin m, ∫⁻ s in A j,
              ↑C_P * (eLpNorm (v i) r' μ *
                (‖t - s‖ₑ ^ ((1 - 2 * (q⁻¹).toReal) - Module.finrank ℝ ℝ) *
                  eLpNorm (v j) r' μ)) ∂volume := by
            refine Finset.sum_le_sum fun j _ ↦ lintegral_mono_ae (ae_restrict_of_ae ?_)
            have hae : ∀ᵐ s ∂volume, t ≠ s := by
              rw [ae_iff, show {s : ℝ | ¬ t ≠ s} = {t} by ext s; simp [eq_comm], measure_singleton]
            filter_upwards [hae] with s hts
            exact hpair (v i) (v j) t s hts (hv_mem j)
        _ = ↑C_P * (eLpNorm (v i) r' μ *
              ∑ j : Fin m, ∫⁻ s in A j,
                ‖t - s‖ₑ ^ ((1 - 2 * (q⁻¹).toReal) - Module.finrank ℝ ℝ) *
                  eLpNorm (v j) r' μ ∂volume) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← lintegral_const_mul' _ _ (hv_mem i).eLpNorm_ne_top,
              ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        _ = ↑C_P * (eLpNorm (v i) r' μ *
              TauCeti.rieszPotential volume (1 - 2 * (q⁻¹).toReal) φ t) := by
            congr 2; rw [TauCeti.rieszPotential_def]
            have hpt : (fun s ↦ ‖t - s‖ₑ ^ ((1 - 2 * (q⁻¹).toReal) - Module.finrank ℝ ℝ) *
                ‖φ s‖ₑ) =
                fun s ↦ ∑ j : Fin m, (A j).indicator
                  (fun s ↦ ‖t - s‖ₑ ^ ((1 - 2 * (q⁻¹).toReal) - Module.finrank ℝ ℝ) *
                    eLpNorm (v j) r' μ) s := funext fun s ↦ by
              rw [eNorm_eq_self]
              exact map_indicator_finset_sum hAdisj (fun j ↦ eLpNorm (v j) r' μ)
                (fun s a ↦ ‖t - s‖ₑ ^ ((1 - 2 * (q⁻¹).toReal) - Module.finrank ℝ ℝ) * a)
                (fun _ ↦ mul_zero _) s
            have hmeas_j : ∀ j : Fin m, Measurable ((A j).indicator
                (fun s ↦ ‖t - s‖ₑ ^ ((1 - 2 * (q⁻¹).toReal) - Module.finrank ℝ ℝ) *
                  eLpNorm (v j) r' μ)) := fun j ↦
              (((measurable_const.sub measurable_id).eNorm.pow_const _).mul_const _).indicator
                (hAm j)
            rw [hpt, lintegral_finsetSum _ fun j _ ↦ hmeas_j j]
            exact Finset.sum_congr rfl fun j _ ↦ (lintegral_indicator (hAm j) _).symm
    calc ‖∑ i : Fin m, ∫ t in A i,
          (∑ j : Fin m, ∫ s in A j, ⟪v i, (P.op t ∘L (P.op s).adjoint) (v j)⟫_ℂ ∂volume) ∂volume‖ₑ
        ≤ ∑ i : Fin m, ‖∫ t in A i,
            (∑ j : Fin m, ∫ s in A j, ⟪v i,
              (P.op t ∘L (P.op s).adjoint) (v j)⟫_ℂ ∂volume) ∂volume‖ₑ :=
          eNorm_sum_le _ _
      _ ≤ ∑ i : Fin m, ∫⁻ t in A i,
            ‖∑ j : Fin m, ∫ s in A j, ⟪v i,
              (P.op t ∘L (P.op s).adjoint) (v j)⟫_ℂ ∂volume‖ₑ ∂volume :=
          Finset.sum_le_sum fun i _ ↦ eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∑ i : Fin m, ∫⁻ t in A i,
            ↑C_P * (eLpNorm (v i) r' μ *
              TauCeti.rieszPotential volume (1 - 2 * (q⁻¹).toReal) φ t) ∂volume :=
          Finset.sum_le_sum fun i _ ↦ lintegral_mono fun t ↦ hinner_t i t
      _ = ↑C_P * ∫⁻ t,
            φ t * TauCeti.rieszPotential volume (1 - 2 * (q⁻¹).toReal) φ t ∂volume := by
          rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
          set rp : ℝ → ℝ≥0∞ := TauCeti.rieszPotential volume (1 - 2 * (q⁻¹).toReal) φ
          have hae_rp : AEMeasurable rp volume :=
            TauCeti.aemeasurable_rieszPotential (μ := volume) hφ_meas.eNorm.aemeasurable
          set rp_mk : ℝ → ℝ≥0∞ := hae_rp.mk rp
          have hcongr_rp : ∀ i : Fin m,
              (∫⁻ t in A i, ↑C_P * (eLpNorm (v i) r' μ * rp t) ∂volume) =
                ∫⁻ t in A i, ↑C_P * (eLpNorm (v i) r' μ * rp_mk t) ∂volume := fun i ↦
            lintegral_congr_ae (ae_restrict_of_ae
              (hae_rp.ae_eq_mk.mono fun t ht ↦ by dsimp only; rw [ht]))
          have hcongr_lhs : (∫⁻ t, ↑C_P * (φ t * rp t) ∂volume) =
              ∫⁻ t, ↑C_P * (φ t * rp_mk t) ∂volume :=
            lintegral_congr_ae (hae_rp.ae_eq_mk.mono fun t ht ↦ by dsimp only; rw [ht])
          simp_rw [hcongr_rp]; rw [hcongr_lhs]
          have hpt : (fun t ↦ ↑C_P * (φ t * rp_mk t)) =
              fun t ↦ ∑ i : Fin m, (A i).indicator
                (fun t ↦ ↑C_P * (eLpNorm (v i) r' μ * rp_mk t)) t := funext fun t ↦
            map_indicator_finset_sum hAdisj (fun i ↦ eLpNorm (v i) r' μ)
              (fun t a ↦ ↑C_P * (a * rp_mk t)) (fun _ ↦ by simp) t
          have hmeas_i : ∀ i : Fin m, Measurable ((A i).indicator
              (fun t ↦ ↑C_P * (eLpNorm (v i) r' μ * rp_mk t))) := fun i ↦
            (measurable_const.mul (measurable_const.mul hae_rp.measurable_mk)).indicator (hAm i)
          rw [hpt, lintegral_finsetSum _ fun i _ ↦ hmeas_i i]
          exact Finset.sum_congr rfl fun i _ ↦ (lintegral_indicator (hAm i) _).symm
      _ ≤ ↑C_P * (↑C_HLS * (eLpNorm φ q' volume) ^ 2) := by gcongr; exact hrp φ
      _ = C ^ 2 * (eLpNorm (fun s ↦ eLpNorm (∑ i : Fin m, (A i).indicator (fun _ ↦ (v i : X → ℂ)) s)
            r' μ) q' volume) ^ 2 := by
          rw [← funext hφ_eq, hC_sq, mul_assoc,
            show (fun s ↦ eLpNorm (F s) r' μ) = _ from
              funext fun s ↦ simple_indicator_sum_eq μ r' hAdisj v s]

/-! ### 5. Free Schrödinger Dispersive Propagator and Concrete 3D Witness -/

/-- The **free Schrödinger dispersive propagator** `S(t) = exp(itΔ)` on `L²(E, volume)` for any
nontrivial finite-dimensional real inner product space `E`, with dispersive decay exponent
`σ = dim(E) / 2`, energy bound `M = 1`, and dispersive constant `D = (4π)^{-dim(E)/2}`. -/
@[expose]
def schrodingerDispersivePropagator (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    DispersivePropagator (volume : Measure E) ((Module.finrank ℝ E : ℝ) / 2) where
  op := TauCeti.schrodingerPropagator ℂ
  energyConst := 1
  dispersiveConst := ((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)).toNNReal
  stronglyMeasurable_apply := fun f ↦
    (TauCeti.continuous_phasePropagator_apply (E := E) (F := ℂ)
      TauCeti.laplacianSymbol f).aestronglyMeasurable
  hasDispersiveDecay := TauCeti.hasDispersiveDecay_schrodingerPropagator

/-- The underlying operator family of `schrodingerDispersivePropagator` is the free Schrödinger
propagator `TauCeti.schrodingerPropagator ℂ`. -/
@[simp]
theorem schrodingerDispersivePropagator_op (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (t : ℝ) :
    (schrodingerDispersivePropagator E).op t = TauCeti.schrodingerPropagator ℂ t := rfl

/-- The uniform `L²` energy constant of `schrodingerDispersivePropagator` is `1`. -/
@[simp]
theorem schrodingerDispersivePropagator_energyConst (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] :
    (schrodingerDispersivePropagator E).energyConst = 1 := rfl

/-- The dispersive constant of `schrodingerDispersivePropagator` is `(4π)^{-dim(E)/2}`. -/
@[simp]
theorem schrodingerDispersivePropagator_dispersiveConst (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] :
    (schrodingerDispersivePropagator E).dispersiveConst =
      ((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)).toNNReal := rfl

/-- Kernel representation, kernel modulus, and `L¹ → L^∞` dispersive bound for the free
Schrödinger propagator `S(t) = exp(itΔ)`. -/
theorem schrodinger_freePropagator_kernel_dispersive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {t : ℝ} (ht : t ≠ 0)
    (f : Lp ℂ 2 (volume : Measure E)) (hf : Integrable f volume) :
    (TauCeti.schrodingerPropagator ℂ t f =ᵐ[volume]
      fun x ↦ ∫ y, TauCeti.schrodingerKernel t (x - y) • f y) ∧
    (∀ x : E, ‖TauCeti.schrodingerKernel t x‖ =
      (4 * Real.pi * |t|) ^ (-(Module.finrank ℝ E : ℝ) / 2)) ∧
    eLpNorm (TauCeti.schrodingerPropagator ℂ t f) ∞ volume ≤
      ENNReal.ofReal ((4 * Real.pi * |t|) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        eLpNorm f 1 volume :=
  ⟨TauCeti.schrodingerPropagator_ae_eq_integral ht f hf, TauCeti.norm_schrodingerKernel t,
   TauCeti.eLpNorm_schrodingerPropagator_le ht f hf⟩

/-- Interpolated `L^{r'} → L^r` dispersive decay `(4π|t|)^{-d(1/2 - 1/r)}` for the free
Schrödinger propagator `S(t) = exp(itΔ)`, derived from
`DispersivePropagator.dispersiveDecay_interpolated`. -/
theorem schrodinger_freePropagator_dispersiveDecay
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {t : ℝ} (ht : t ≠ 0) {r' r : ℝ≥0∞} [r'.HolderConjugate r] (hr : 2 ≤ r)
    (g : Lp ℂ 2 (volume : Measure E)) (hg : MemLp g r' volume) :
    eLpNorm (TauCeti.schrodingerPropagator ℂ t g) r volume ≤
      ENNReal.ofReal ((4 * Real.pi * |t|) ^
        (-(Module.finrank ℝ E : ℝ) * (1 / 2 - (r⁻¹).toReal))) * eLpNorm g r' volume := by
  have hcomp : ((schrodingerDispersivePropagator E).op t ∘L
      ((schrodingerDispersivePropagator E).op 0).adjoint) g =
      TauCeti.schrodingerPropagator ℂ t g := by
    change (TauCeti.schrodingerPropagator (E := E) ℂ t ∘L
        (TauCeti.schrodingerPropagator (E := E) ℂ 0).adjoint) g = _
    rw [TauCeti.schrodingerPropagator_def, TauCeti.schrodingerPropagator_def,
      TauCeti.adjoint_phasePropagator, neg_zero, ← TauCeti.phasePropagator_add, add_zero]
  have hdec := (schrodingerDispersivePropagator E).dispersiveDecay_interpolated hr ht hg
  rw [hcomp] at hdec; refine hdec.trans_eq ?_; congr 1
  simp only [schrodingerDispersivePropagator_dispersiveConst,
    schrodingerDispersivePropagator_energyConst, NNReal.one_rpow, mul_one, sub_zero]
  set θ : ℝ := 1 - 2 * (r⁻¹).toReal
  have h4pi : 0 ≤ (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by positivity
  rw [← Real.toNNReal_rpow_of_nonneg h4pi, ← Real.rpow_mul (by positivity),
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity), neg_div,
    ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (abs_nonneg _)]
  congr 2; simp only [θ]; ring

/-- The standard Gaussian `g(x) = exp(-π ‖x‖²)` defines a nonzero element of `L²(E, volume)`. -/
theorem gaussian_toLp_ne_zero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ((SchwartzMap.gaussian (b := Real.pi) (by simpa using Real.pi_pos) : 𝓢(E, ℂ)).toLp 2 :
      Lp ℂ 2 (volume : Measure E)) ≠ 0 := by
  set g₀ : 𝓢(E, ℂ) := SchwartzMap.gaussian (b := Real.pi) (by simpa using Real.pi_pos)
  intro hzero
  have hae0 : (g₀ : E → ℂ) =ᵐ[volume] (0 : E → ℂ) :=
    (g₀.coeFn_toLp 2 volume).symm.trans (hzero ▸ Lp.coeFn_zero ℂ 2 volume)
  have h0 : g₀ 0 = 0 := congrFun ((g₀.continuous.ae_eq_iff_eq volume continuous_zero).1 hae0) 0
  simp [g₀, SchwartzMap.gaussian_apply] at h0

/-- Concrete non-degenerate 3D Strichartz witness: on `EuclideanSpace ℝ (Fin 3)`, the pair
`(q, r) = (4, 3)` is Schrödinger admissible (`σ = 3/2`), the Gaussian datum `f₀` is nonzero in
`L²`, and `‖e^{itΔ} f₀‖_{L⁴_t L³_x} ≤ C ‖f₀‖_{L²}`. -/
theorem schrodinger_strichartz_witness_3d :
    ∃ (f₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (C : ℝ≥0),
      f₀ ≠ 0 ∧ IsSchrodingerAdmissible 3 4 3 ∧
      eLpNorm (fun t ↦ eLpNorm (TauCeti.schrodingerPropagator ℂ t f₀) 3 volume) 4 volume ≤
        C * ‖f₀‖ₑ := by
  set E := EuclideanSpace ℝ (Fin 3); set P := schrodingerDispersivePropagator E
  have hadm : TauCeti.IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) 4 3 := by
    rw [finrank_euclideanSpace_fin]; exact isSchrodingerAdmissible_three_four_three
  have hconj_q : (4 : ℝ≥0∞).conjExponent.HolderConjugate 4 :=
    (ENNReal.HolderConjugate.conjExponent (by norm_num : (1 : ℝ≥0∞) ≤ 4)).symm
  have hconj_r : (3 : ℝ≥0∞).conjExponent.HolderConjugate 3 :=
    (ENNReal.HolderConjugate.conjExponent (by norm_num : (1 : ℝ≥0∞) ≤ 3)).symm
  obtain ⟨C, hC⟩ := nonEndpoint_homogeneous_strichartz
    (q' := (4 : ℝ≥0∞).conjExponent) (r' := (3 : ℝ≥0∞).conjExponent) P hadm (by norm_num)
  exact ⟨(SchwartzMap.gaussian (b := Real.pi) (by simpa using Real.pi_pos) : 𝓢(E, ℂ)).toLp 2, C,
    gaussian_toLp_ne_zero E, isSchrodingerAdmissible_three_four_three, hC _⟩

end PDE.DispersiveStrichartz
