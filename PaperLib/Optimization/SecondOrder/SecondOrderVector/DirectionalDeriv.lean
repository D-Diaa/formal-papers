module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Demyanov–Pevnyi and Hadamard Second-Order Directional Derivatives

This module develops the Demyanov–Pevnyi and Hadamard second-order directional derivatives for
real-valued functions on real normed and Hilbert spaces under standard Lean axioms, together with
gradient calmness (stability), the Bouligand tangent cone to the unit sphere of an inner product
space, and positive and separating witnesses.

## Main definitions

- `PaperLib.Optimization.demyanovPevnyiQuotient`, `PaperLib.Optimization.HasDemyanovPevnyiDeriv`,
  `PaperLib.Optimization.SecondOrderDirDiffAt`, `PaperLib.Optimization.demyanovPevnyiDeriv`: the
  Demyanov–Pevnyi second-order difference quotient, directional derivative relation,
  differentiability predicate, and limit value.
- `PaperLib.Optimization.hadamardSecondQuotient`, `PaperLib.Optimization.HasHadamardSecondDeriv`,
  `PaperLib.Optimization.HadamardSecondDirDiffAt`, `PaperLib.Optimization.hadamardSecondDeriv`:
  the two-variable Hadamard second-order difference quotient, directional derivative relation,
  differentiability predicate, and limit value.
- `PaperLib.Optimization.HasCalmFDerivAt`: pointwise calmness (stability) of the Fréchet
  derivative `fderiv ℝ φ` at a point `x`.

## Main results

- `PaperLib.Optimization.demyanovPevnyiQuotient_eq_gradient`,
  `PaperLib.Optimization.hasDemyanovPevnyiDeriv_iff_gradient`,
  `PaperLib.Optimization.hadamardSecondQuotient_eq_gradient`,
  `PaperLib.Optimization.hasHadamardSecondDeriv_iff_gradient`,
  `PaperLib.Optimization.hasCalmFDerivAt_iff_gradient`: real Hilbert space gradient formulations.
- `PaperLib.Optimization.hasDemyanovPevnyiDeriv_zero_right`,
  `PaperLib.Optimization.demyanovPevnyiDeriv_zero_right`,
  `PaperLib.Optimization.HasDemyanovPevnyiDeriv.smul_dir_pos`,
  `PaperLib.Optimization.HasDemyanovPevnyiDeriv.add`,
  `PaperLib.Optimization.HasDemyanovPevnyiDeriv.const_mul`,
  `PaperLib.Optimization.HasDemyanovPevnyiDeriv.finset_sum`,
  `PaperLib.Optimization.HasDemyanovPevnyiDeriv.nonpos_of_eventually_le`: basic calculus,
  degree-2 positive homogeneity, linearity, and sign preservation.
- `PaperLib.Optimization.hasDemyanovPevnyiDeriv_iff_isLittleO`,
  `PaperLib.Optimization.SecondOrderDirDiffAt.isLittleO_taylor`,
  `PaperLib.Optimization.SecondOrderDirDiffAt.isLittleO_taylor_gradient`,
  `PaperLib.Optimization.ContDiffAt.hasDemyanovPevnyiDeriv_two`: Peano Taylor expansion
  characterizations and $C^2$ consistency.
- `PaperLib.Optimization.HasHadamardSecondDeriv.hasDemyanovPevnyiDeriv`,
  `PaperLib.Optimization.HasDemyanovPevnyiDeriv.hasHadamardSecondDeriv_of_calm`: Hadamard
  implies Demyanov–Pevnyi differentiability, with converse under local differentiability and
  gradient calmness.
- `PaperLib.Optimization.posTangentConeAt_sphere_one`: the Bouligand tangent cone to the unit
  sphere `Metric.sphere (0 : E) 1` at `x` equals `{u : E | ⟪x, u⟫_ℝ = 0}`.
- `PaperLib.Optimization.hasDemyanovPevnyiDeriv_mul_abs_zero`,
  `PaperLib.Optimization.exists_demyanovPevnyi_not_hadamard_fin_two`: non-quadratic $C^{1,1}$
  witness `x ↦ x * |x|` at `0` and $C^1(\mathbb{R}^2)$ separating witness `|x 1| ^ (5 / 3)` at
  `0` in direction `(1, 0)`.

## References

- A. Ben-Tal and J. Zowe, *Directional derivatives in nonsmooth optimization*, J. Optim. Theory
  Appl. (1985), `doi:10.1007/bf00942193`.
- X. Q. Yang and V. Jeyakumar, *Generalized second-order directional derivatives and optimization
  with $C^{1,1}$ functions*, Optimization (1992), `doi:10.1080/02331939208843851`.
- J. F. Bonnans and A. Shapiro, *Perturbation Analysis of Optimization Problems*, Springer (2000),
  `doi:10.1007/978-1-4612-1394-9`.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer (1998),
  `doi:10.1007/978-3-642-02431-3`.
-/

public section

namespace PaperLib.Optimization

open Filter Topology
open scoped InnerProductSpace

/-! ### Demyanov–Pevnyi second-order directional derivative -/

section DemyanovPevnyi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Demyanov–Pevnyi second-order difference quotient of `φ : E → ℝ` at `x` in direction `d`
for step `t : ℝ`. -/
@[expose]
noncomputable def demyanovPevnyiQuotient (φ : E → ℝ) (x d : E) (t : ℝ) : ℝ :=
  2 / t ^ 2 * (φ (x + t • d) - φ x - t * fderiv ℝ φ x d)

/-- Definitional equality for `PaperLib.Optimization.demyanovPevnyiQuotient`. -/
theorem demyanovPevnyiQuotient_def (φ : E → ℝ) (x d : E) (t : ℝ) :
    demyanovPevnyiQuotient φ x d t =
      2 / t ^ 2 * (φ (x + t • d) - φ x - t * fderiv ℝ φ x d) := rfl

/-- Evaluation formula for `PaperLib.Optimization.demyanovPevnyiQuotient`. -/
@[grind =]
theorem demyanovPevnyiQuotient_apply (φ : E → ℝ) (x d : E) (t : ℝ) :
    demyanovPevnyiQuotient φ x d t =
      2 / t ^ 2 * (φ (x + t • d) - φ x - t * fderiv ℝ φ x d) := rfl

/-- `φ` has Demyanov–Pevnyi second-order directional derivative `L` at `x` in direction `d` if the
Demyanov–Pevnyi quotient tends to `L` as `t ↘ 0`. -/
@[expose]
def HasDemyanovPevnyiDeriv (φ : E → ℝ) (L : ℝ) (x d : E) : Prop :=
  Tendsto (demyanovPevnyiQuotient φ x d) (𝓝[>] 0) (𝓝 L)

/-- Definitional equality for `PaperLib.Optimization.HasDemyanovPevnyiDeriv`. -/
theorem hasDemyanovPevnyiDeriv_def (φ : E → ℝ) (L : ℝ) (x d : E) :
    HasDemyanovPevnyiDeriv φ L x d =
      Tendsto (demyanovPevnyiQuotient φ x d) (𝓝[>] 0) (𝓝 L) := rfl

/-- Filter-limit characterization of `PaperLib.Optimization.HasDemyanovPevnyiDeriv`. -/
@[simp, grind =]
theorem hasDemyanovPevnyiDeriv_iff {φ : E → ℝ} {L : ℝ} {x d : E} :
    HasDemyanovPevnyiDeriv φ L x d ↔
      Tendsto (demyanovPevnyiQuotient φ x d) (𝓝[>] 0) (𝓝 L) := Iff.rfl

/-- `φ` is second-order directionally differentiable (in the sense of Demyanov–Pevnyi) at `x` in
direction `d` if `demyanovPevnyiQuotient φ x d` has a finite right-hand limit at `0`. -/
@[expose]
def SecondOrderDirDiffAt (φ : E → ℝ) (x d : E) : Prop :=
  ∃ L, HasDemyanovPevnyiDeriv φ L x d

/-- Definitional equality for `PaperLib.Optimization.SecondOrderDirDiffAt`. -/
theorem secondOrderDirDiffAt_def (φ : E → ℝ) (x d : E) :
    SecondOrderDirDiffAt φ x d = ∃ L, HasDemyanovPevnyiDeriv φ L x d := rfl

/-- Existential characterization of `PaperLib.Optimization.SecondOrderDirDiffAt`. -/
@[grind =]
theorem secondOrderDirDiffAt_iff {φ : E → ℝ} {x d : E} :
    SecondOrderDirDiffAt φ x d ↔ ∃ L, HasDemyanovPevnyiDeriv φ L x d := Iff.rfl

/-- The Demyanov–Pevnyi second-order directional derivative of `φ` at `x` in direction `d`, defined
as the limit of `demyanovPevnyiQuotient φ x d` along `𝓝[>] (0 : ℝ)` (taking the junk value of
`limUnder` if the limit does not exist). -/
@[expose]
noncomputable def demyanovPevnyiDeriv (φ : E → ℝ) (x d : E) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (demyanovPevnyiQuotient φ x d)

/-- Definitional equality for `PaperLib.Optimization.demyanovPevnyiDeriv`. -/
theorem demyanovPevnyiDeriv_def (φ : E → ℝ) (x d : E) :
    demyanovPevnyiDeriv φ x d =
      limUnder (𝓝[>] (0 : ℝ)) (demyanovPevnyiQuotient φ x d) := rfl

/-- Existence of a Demyanov–Pevnyi derivative `L` implies second-order directional
differentiability. -/
theorem HasDemyanovPevnyiDeriv.secondOrderDirDiffAt {φ : E → ℝ} {L : ℝ} {x d : E}
    (h : HasDemyanovPevnyiDeriv φ L x d) : SecondOrderDirDiffAt φ x d :=
  ⟨L, h⟩

/-- Uniqueness of the Demyanov–Pevnyi second-order directional derivative. -/
theorem HasDemyanovPevnyiDeriv.unique {φ : E → ℝ} {L₁ L₂ : ℝ} {x d : E}
    (h₁ : HasDemyanovPevnyiDeriv φ L₁ x d) (h₂ : HasDemyanovPevnyiDeriv φ L₂ x d) :
    L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- If `φ` has Demyanov–Pevnyi derivative `L` at `x` in direction `d`, then
`demyanovPevnyiDeriv φ x d = L`. -/
theorem HasDemyanovPevnyiDeriv.demyanovPevnyiDeriv_eq {φ : E → ℝ} {L : ℝ} {x d : E}
    (h : HasDemyanovPevnyiDeriv φ L x d) : demyanovPevnyiDeriv φ x d = L :=
  h.limUnder_eq

/-- If `φ` is second-order directionally differentiable at `x` in direction `d`, then
`demyanovPevnyiDeriv φ x d` is its Demyanov–Pevnyi second-order directional derivative. -/
theorem SecondOrderDirDiffAt.hasDemyanovPevnyiDeriv {φ : E → ℝ} {x d : E}
    (h : SecondOrderDirDiffAt φ x d) :
    HasDemyanovPevnyiDeriv φ (demyanovPevnyiDeriv φ x d) x d := by
  obtain ⟨L, hL⟩ := h
  rwa [hL.demyanovPevnyiDeriv_eq]

/-- `HasDemyanovPevnyiDeriv φ L x d` holds if and only if `φ` is second-order directionally
differentiable at `x` in direction `d` with derivative value `L`. -/
theorem hasDemyanovPevnyiDeriv_iff_secondOrderDirDiffAt {φ : E → ℝ} {L : ℝ} {x d : E} :
    HasDemyanovPevnyiDeriv φ L x d ↔
      SecondOrderDirDiffAt φ x d ∧ demyanovPevnyiDeriv φ x d = L :=
  ⟨fun h ↦ ⟨h.secondOrderDirDiffAt, h.demyanovPevnyiDeriv_eq⟩,
    fun ⟨hdiff, heq⟩ ↦ heq ▸ hdiff.hasDemyanovPevnyiDeriv⟩

end DemyanovPevnyi

section DemyanovPevnyiGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a real inner product space, when `φ` has a gradient at `x` (in particular on any real
Hilbert space when `φ` is differentiable at `x`), the Demyanov–Pevnyi quotient is expressed via
`gradient φ x`. -/
theorem demyanovPevnyiQuotient_eq_gradient [CompleteSpace E] {φ : E → ℝ} {x d : E}
    (hφ : DifferentiableAt ℝ φ x) (t : ℝ) :
    demyanovPevnyiQuotient φ x d t =
      2 / t ^ 2 * (φ (x + t • d) - φ x - t * ⟪gradient φ x, d⟫_ℝ) := by
  rw [demyanovPevnyiQuotient_apply, hφ.hasGradientAt.fderiv_apply]

/-- On a real Hilbert space, when `φ` is differentiable at `x`, `HasDemyanovPevnyiDeriv φ L x d`
is equivalent to convergence of the gradient form of the Demyanov–Pevnyi quotient. -/
theorem hasDemyanovPevnyiDeriv_iff_gradient [CompleteSpace E] {φ : E → ℝ} {L : ℝ} {x d : E}
    (hφ : DifferentiableAt ℝ φ x) :
    HasDemyanovPevnyiDeriv φ L x d ↔
      Tendsto (fun t : ℝ ↦ 2 / t ^ 2 * (φ (x + t • d) - φ x - t * ⟪gradient φ x, d⟫_ℝ))
        (𝓝[>] 0) (𝓝 L) := by
  have hfun : demyanovPevnyiQuotient φ x d =
      fun t : ℝ ↦ 2 / t ^ 2 * (φ (x + t • d) - φ x - t * ⟪gradient φ x, d⟫_ℝ) :=
    funext (demyanovPevnyiQuotient_eq_gradient hφ)
  rw [hasDemyanovPevnyiDeriv_iff, hfun]

end DemyanovPevnyiGradient

/-! ### Basic calculus, Peano Taylor expansion, and $C^2$ consistency -/

section DemyanovPevnyiCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In the zero direction, every function has Demyanov–Pevnyi derivative `0`. -/
theorem hasDemyanovPevnyiDeriv_zero_right (φ : E → ℝ) (x : E) :
    HasDemyanovPevnyiDeriv φ 0 x 0 := by
  have hq : demyanovPevnyiQuotient φ x 0 = fun _ ↦ 0 := by
    ext t
    simp [demyanovPevnyiQuotient_apply]
  rw [hasDemyanovPevnyiDeriv_iff, hq]
  exact tendsto_const_nhds

/-- Every function is second-order directionally differentiable in direction `0`. -/
theorem secondOrderDirDiffAt_zero_right (φ : E → ℝ) (x : E) :
    SecondOrderDirDiffAt φ x 0 :=
  (hasDemyanovPevnyiDeriv_zero_right φ x).secondOrderDirDiffAt

/-- The Demyanov–Pevnyi second-order directional derivative in direction `0` is `0`. -/
@[simp]
theorem demyanovPevnyiDeriv_zero_right (φ : E → ℝ) (x : E) :
    demyanovPevnyiDeriv φ x 0 = 0 :=
  (hasDemyanovPevnyiDeriv_zero_right φ x).demyanovPevnyiDeriv_eq

/-- Every constant function has Demyanov–Pevnyi second-order directional derivative `0`. -/
theorem hasDemyanovPevnyiDeriv_const (c : ℝ) (x d : E) :
    HasDemyanovPevnyiDeriv (fun _ : E ↦ c) 0 x d := by
  have hq : demyanovPevnyiQuotient (fun _ : E ↦ c) x d = fun _ ↦ 0 := by
    ext t
    simp [demyanovPevnyiQuotient_apply]
  rw [hasDemyanovPevnyiDeriv_iff, hq]
  exact tendsto_const_nhds

/-- Every continuous linear functional has Demyanov–Pevnyi second-order directional derivative
`0`. -/
theorem ContinuousLinearMap.hasDemyanovPevnyiDeriv (A : E →L[ℝ] ℝ) (x d : E) :
    HasDemyanovPevnyiDeriv A 0 x d := by
  have hq : demyanovPevnyiQuotient A x d = fun _ ↦ 0 := by
    ext t
    simp [demyanovPevnyiQuotient_apply, ContinuousLinearMap.fderiv]
  rw [hasDemyanovPevnyiDeriv_iff, hq]
  exact tendsto_const_nhds

/-- Positive homogeneity of degree 2 for `HasDemyanovPevnyiDeriv`. -/
theorem HasDemyanovPevnyiDeriv.smul_dir_pos {φ : E → ℝ} {L c : ℝ} {x d : E}
    (h : HasDemyanovPevnyiDeriv φ L x d) (hc : 0 < c) :
    HasDemyanovPevnyiDeriv φ (c ^ 2 * L) x (c • d) := by
  have hmul : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝 (c * 0)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul c
      simpa only [mul_zero] using h0
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos hc ht
  have hlim : Tendsto (fun t : ℝ ↦ c ^ 2 * demyanovPevnyiQuotient φ x d (c * t))
      (𝓝[>] 0) (𝓝 (c ^ 2 * L)) :=
    (h.comp hmul).const_mul (c ^ 2)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [demyanovPevnyiQuotient_apply, map_smul, smul_eq_mul, smul_smul]
  have hcne : c ≠ 0 := hc.ne'
  have htne : t ≠ 0 := ht.ne'
  rw [mul_comm t c]
  field_simp [hcne, htne]

/-- Nonnegative scaling of the direction preserves `SecondOrderDirDiffAt`. -/
theorem SecondOrderDirDiffAt.smul_dir_nonneg {φ : E → ℝ} {c : ℝ} {x d : E}
    (h : SecondOrderDirDiffAt φ x d) (hc : 0 ≤ c) :
    SecondOrderDirDiffAt φ x (c • d) := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simpa only [zero_smul] using secondOrderDirDiffAt_zero_right φ x
  · obtain ⟨L, hL⟩ := h
    exact (hL.smul_dir_pos hpos).secondOrderDirDiffAt

/-- Positive homogeneity of degree 2 for `demyanovPevnyiDeriv`. -/
theorem demyanovPevnyiDeriv_smul_dir_pos {φ : E → ℝ} {c : ℝ} {x d : E}
    (hc : 0 < c) (h : SecondOrderDirDiffAt φ x d) :
    demyanovPevnyiDeriv φ x (c • d) = c ^ 2 * demyanovPevnyiDeriv φ x d :=
  (h.hasDemyanovPevnyiDeriv.smul_dir_pos hc).demyanovPevnyiDeriv_eq

/-- Additivity of `HasDemyanovPevnyiDeriv` for functions differentiable at `x`. -/
theorem HasDemyanovPevnyiDeriv.add {φ ψ : E → ℝ} {Lφ Lψ : ℝ} {x d : E}
    (hφ_diff : DifferentiableAt ℝ φ x) (hψ_diff : DifferentiableAt ℝ ψ x)
    (hφ : HasDemyanovPevnyiDeriv φ Lφ x d) (hψ : HasDemyanovPevnyiDeriv ψ Lψ x d) :
    HasDemyanovPevnyiDeriv (fun y ↦ φ y + ψ y) (Lφ + Lψ) x d := by
  have hq : demyanovPevnyiQuotient (fun y ↦ φ y + ψ y) x d =
      fun t ↦ demyanovPevnyiQuotient φ x d t + demyanovPevnyiQuotient ψ x d t := by
    ext t
    simp only [demyanovPevnyiQuotient_apply, fderiv_fun_add hφ_diff hψ_diff,
      FunLike.coe_add, Pi.add_apply]
    ring
  rw [hasDemyanovPevnyiDeriv_iff, hq]
  exact Tendsto.add hφ hψ

/-- Negation rule for `HasDemyanovPevnyiDeriv`. -/
theorem HasDemyanovPevnyiDeriv.neg {φ : E → ℝ} {L : ℝ} {x d : E}
    (hφ : HasDemyanovPevnyiDeriv φ L x d) :
    HasDemyanovPevnyiDeriv (fun y ↦ -φ y) (-L) x d := by
  have hq : demyanovPevnyiQuotient (fun y ↦ -φ y) x d =
      fun t ↦ -demyanovPevnyiQuotient φ x d t := by
    ext t
    simp only [demyanovPevnyiQuotient_apply, fderiv_fun_neg,
      FunLike.coe_neg, Pi.neg_apply]
    ring
  rw [hasDemyanovPevnyiDeriv_iff, hq]
  exact Tendsto.neg hφ

/-- Subtraction rule for `HasDemyanovPevnyiDeriv` for functions differentiable at `x`. -/
theorem HasDemyanovPevnyiDeriv.sub {φ ψ : E → ℝ} {Lφ Lψ : ℝ} {x d : E}
    (hφ_diff : DifferentiableAt ℝ φ x) (hψ_diff : DifferentiableAt ℝ ψ x)
    (hφ : HasDemyanovPevnyiDeriv φ Lφ x d) (hψ : HasDemyanovPevnyiDeriv ψ Lψ x d) :
    HasDemyanovPevnyiDeriv (fun y ↦ φ y - ψ y) (Lφ - Lψ) x d := by
  have hq : demyanovPevnyiQuotient (fun y ↦ φ y - ψ y) x d =
      fun t ↦ demyanovPevnyiQuotient φ x d t - demyanovPevnyiQuotient ψ x d t := by
    ext t
    simp only [demyanovPevnyiQuotient_apply, fderiv_fun_sub hφ_diff hψ_diff,
      FunLike.coe_sub, Pi.sub_apply]
    ring
  rw [hasDemyanovPevnyiDeriv_iff, hq]
  exact Tendsto.sub hφ hψ

/-- Constant-multiple rule for `HasDemyanovPevnyiDeriv` at a differentiable point. -/
theorem HasDemyanovPevnyiDeriv.const_mul {φ : E → ℝ} {L : ℝ} {x d : E} (a : ℝ)
    (hφ_diff : DifferentiableAt ℝ φ x) (hφ : HasDemyanovPevnyiDeriv φ L x d) :
    HasDemyanovPevnyiDeriv (fun y ↦ a * φ y) (a * L) x d := by
  have hq : demyanovPevnyiQuotient (fun y ↦ a * φ y) x d =
      fun t ↦ a * demyanovPevnyiQuotient φ x d t := by
    ext t
    simp only [demyanovPevnyiQuotient_apply, fderiv_const_mul hφ_diff,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hasDemyanovPevnyiDeriv_iff, hq]
  exact Tendsto.const_mul a hφ

/-- Finite-sum rule for `HasDemyanovPevnyiDeriv`. -/
theorem HasDemyanovPevnyiDeriv.finset_sum {ι : Type*} (s : Finset ι)
    {φ : ι → E → ℝ} {L : ι → ℝ} {x d : E}
    (hdiff : ∀ i ∈ s, DifferentiableAt ℝ (φ i) x)
    (h : ∀ i ∈ s, HasDemyanovPevnyiDeriv (φ i) (L i) x d) :
    HasDemyanovPevnyiDeriv (fun y ↦ ∑ i ∈ s, φ i y) (∑ i ∈ s, L i) x d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using hasDemyanovPevnyiDeriv_const (0 : ℝ) x d
  | @insert a s ha ih =>
    have hdiff_a : DifferentiableAt ℝ (φ a) x := hdiff a (Finset.mem_insert_self a s)
    have hdiff_s : ∀ i ∈ s, DifferentiableAt ℝ (φ i) x :=
      fun i hi ↦ hdiff i (Finset.mem_insert_of_mem hi)
    have hdiff_sum : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, φ i y) x :=
      DifferentiableAt.fun_sum hdiff_s
    have h_a : HasDemyanovPevnyiDeriv (φ a) (L a) x d := h a (Finset.mem_insert_self a s)
    have h_s : HasDemyanovPevnyiDeriv (fun y ↦ ∑ i ∈ s, φ i y) (∑ i ∈ s, L i) x d :=
      ih hdiff_s (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    have hfun : (fun y ↦ ∑ i ∈ insert a s, φ i y) =
        fun y ↦ φ a y + ∑ i ∈ s, φ i y := by
      ext y
      exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact h_a.add hdiff_a hdiff_sum h_s

/-- Additivity of `SecondOrderDirDiffAt` for functions differentiable at `x`. -/
theorem SecondOrderDirDiffAt.add {φ ψ : E → ℝ} {x d : E}
    (hφ_diff : DifferentiableAt ℝ φ x) (hψ_diff : DifferentiableAt ℝ ψ x)
    (hφ : SecondOrderDirDiffAt φ x d) (hψ : SecondOrderDirDiffAt ψ x d) :
    SecondOrderDirDiffAt (fun y ↦ φ y + ψ y) x d :=
  (hφ.hasDemyanovPevnyiDeriv.add hφ_diff hψ_diff hψ.hasDemyanovPevnyiDeriv).secondOrderDirDiffAt

/-- Constant-multiple preservation of `SecondOrderDirDiffAt` at a differentiable point. -/
theorem SecondOrderDirDiffAt.const_mul {φ : E → ℝ} {x d : E} (a : ℝ)
    (hφ_diff : DifferentiableAt ℝ φ x) (hφ : SecondOrderDirDiffAt φ x d) :
    SecondOrderDirDiffAt (fun y ↦ a * φ y) x d :=
  (hφ.hasDemyanovPevnyiDeriv.const_mul a hφ_diff).secondOrderDirDiffAt

/-- Additivity of `demyanovPevnyiDeriv` for functions differentiable at `x`. -/
theorem demyanovPevnyiDeriv_add {φ ψ : E → ℝ} {x d : E}
    (hφ_diff : DifferentiableAt ℝ φ x) (hψ_diff : DifferentiableAt ℝ ψ x)
    (hφ : SecondOrderDirDiffAt φ x d) (hψ : SecondOrderDirDiffAt ψ x d) :
    demyanovPevnyiDeriv (fun y ↦ φ y + ψ y) x d =
      demyanovPevnyiDeriv φ x d + demyanovPevnyiDeriv ψ x d :=
  (hφ.hasDemyanovPevnyiDeriv.add hφ_diff hψ_diff hψ.hasDemyanovPevnyiDeriv).demyanovPevnyiDeriv_eq

/-- Constant-multiple rule for `demyanovPevnyiDeriv` at a differentiable point. -/
theorem demyanovPevnyiDeriv_const_mul {φ : E → ℝ} {x d : E} (a : ℝ)
    (hφ_diff : DifferentiableAt ℝ φ x) (hφ : SecondOrderDirDiffAt φ x d) :
    demyanovPevnyiDeriv (fun y ↦ a * φ y) x d = a * demyanovPevnyiDeriv φ x d :=
  (hφ.hasDemyanovPevnyiDeriv.const_mul a hφ_diff).demyanovPevnyiDeriv_eq

/-- If the first-order remainder `φ (x + t • d) - φ x - t * fderiv ℝ φ x d` is eventually
nonpositive as `t ↘ 0`, then any Demyanov–Pevnyi derivative `L` satisfies `L ≤ 0`. -/
theorem HasDemyanovPevnyiDeriv.nonpos_of_eventually_le {φ : E → ℝ} {L : ℝ} {x d : E}
    (h : HasDemyanovPevnyiDeriv φ L x d)
    (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ (x + t • d) - φ x - t * fderiv ℝ φ x d ≤ 0) :
    L ≤ 0 := by
  refine le_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin, hle] with t (ht : 0 < t) hle_t
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle_t

/-- Value form of `HasDemyanovPevnyiDeriv.nonpos_of_eventually_le`. -/
theorem SecondOrderDirDiffAt.demyanovPevnyiDeriv_nonpos_of_eventually_le {φ : E → ℝ} {x d : E}
    (h : SecondOrderDirDiffAt φ x d)
    (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ (x + t • d) - φ x - t * fderiv ℝ φ x d ≤ 0) :
    demyanovPevnyiDeriv φ x d ≤ 0 :=
  h.hasDemyanovPevnyiDeriv.nonpos_of_eventually_le hle

/-- **Peano Taylor expansion characterization**: `φ` has Demyanov–Pevnyi second-order directional
derivative `L` at `x` in direction `d` if and only if
`φ (x + t • d) - φ x - t * fderiv ℝ φ x d - (1 / 2) * t ^ 2 * L = o(t ^ 2)` as `t ↘ 0`. -/
theorem hasDemyanovPevnyiDeriv_iff_isLittleO {φ : E → ℝ} {L : ℝ} {x d : E} :
    HasDemyanovPevnyiDeriv φ L x d ↔
      (fun t : ℝ ↦ φ (x + t • d) - φ x - t * fderiv ℝ φ x d - 1 / 2 * t ^ 2 * L)
        =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ 2) := by
  rw [hasDemyanovPevnyiDeriv_iff, Asymptotics.isLittleO_iff_tendsto']
  · have heq : (fun t : ℝ ↦
        (φ (x + t • d) - φ x - t * fderiv ℝ φ x d - 1 / 2 * t ^ 2 * L) / t ^ 2)
        =ᶠ[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ (1 / 2 : ℝ) * (demyanovPevnyiQuotient φ x d t - L)) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [demyanovPevnyiQuotient_apply]
      field_simp [ht.ne']
    rw [tendsto_congr' heq]
    constructor
    · intro h
      have hsub : Tendsto (fun t : ℝ ↦ demyanovPevnyiQuotient φ x d t - L) (𝓝[>] 0) (𝓝 0) := by
        simpa only [sub_self] using h.sub (tendsto_const_nhds (x := L))
      simpa only [mul_zero] using hsub.const_mul (1 / 2 : ℝ)
    · intro h
      have hmul : Tendsto (fun t : ℝ ↦ (2 : ℝ) * ((1 / 2 : ℝ) *
          (demyanovPevnyiQuotient φ x d t - L)) + L) (𝓝[>] 0) (𝓝 (2 * 0 + L)) :=
        (h.const_mul 2).add tendsto_const_nhds
      have hsimp : (fun t : ℝ ↦ (2 : ℝ) * ((1 / 2 : ℝ) *
          (demyanovPevnyiQuotient φ x d t - L)) + L) = demyanovPevnyiQuotient φ x d := by
        ext t; ring
      rw [hsimp] at hmul
      simpa only [mul_zero, zero_add] using hmul
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) hsq
    exact absurd hsq (sq_pos_of_pos ht).ne'

/-- Peano Taylor expansion for a second-order directionally differentiable function. -/
theorem SecondOrderDirDiffAt.isLittleO_taylor {φ : E → ℝ} {x d : E}
    (h : SecondOrderDirDiffAt φ x d) :
    (fun t : ℝ ↦ φ (x + t • d) - φ x - t * fderiv ℝ φ x d -
      1 / 2 * t ^ 2 * demyanovPevnyiDeriv φ x d) =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ 2) :=
  hasDemyanovPevnyiDeriv_iff_isLittleO.mp h.hasDemyanovPevnyiDeriv

/-- **$C^2$ consistency**: if `φ` is twice continuously Fréchet differentiable at `x`, then `φ` has
Demyanov–Pevnyi second-order directional derivative `fderiv ℝ (fderiv ℝ φ) x d d` at `x` in every
direction `d`. -/
theorem ContDiffAt.hasDemyanovPevnyiDeriv_two {φ : E → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) (d : E) :
    HasDemyanovPevnyiDeriv φ (fderiv ℝ (fderiv ℝ φ) x d d) x d := by
  let g : ℝ → E := fun t ↦ x + t • d
  have hg_cont : ContDiff ℝ 2 g :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg_zero : g 0 = x := by simp [g]
  have hcomp : ContDiffAt ℝ 2 (φ ∘ g) 0 := by
    have hφ' : ContDiffAt ℝ 2 φ (g 0) := by rwa [hg_zero]
    exact hφ'.comp 0 hg_cont.contDiffAt
  have hφ_fderiv_c1 : ContDiffAt ℝ 1 (fderiv ℝ φ) x := by
    have h2 : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ (2 : WithTop ℕ∞) := by norm_num
    exact hφ.fderiv_right h2
  have hφ_diff_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by decide : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))).mono fun y hy ↦
      hy.differentiableAt (by norm_num)
  have hg_tendsto : Tendsto g (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa only [hg_zero] using hg_cont.continuous.tendsto 0
  have hderiv_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (φ ∘ g) (fderiv ℝ φ (g t) d) t := by
    filter_upwards [hg_tendsto.eventually hφ_diff_ev] with t ht
    have hgt : HasDerivAt g d t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • d) ((1 : ℝ) • d) t :=
        (hasDerivAt_id t).smul_const d
      simpa only [g, one_smul] using h1.const_add x
    exact ht.hasFDerivAt.comp_hasDerivAt t hgt
  have hderiv_zero : HasDerivAt (fun t ↦ fderiv ℝ φ (g t) d)
      (fderiv ℝ (fderiv ℝ φ) x d d) 0 := by
    have hf' : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
      (hφ_fderiv_c1.differentiableAt (by norm_num)).hasFDerivAt
    have hg0 : HasDerivAt g d 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • d) ((1 : ℝ) • d) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const d
      simpa only [g, one_smul] using h1.const_add x
    have hclm : HasFDerivAt (fun L : E →L[ℝ] ℝ ↦ L d)
        (ContinuousLinearMap.apply ℝ ℝ d) (fderiv ℝ φ x) :=
      (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt
    have h1 : HasFDerivAt (fun y ↦ fderiv ℝ φ y d)
        ((ContinuousLinearMap.apply ℝ ℝ d).comp (fderiv ℝ (fderiv ℝ φ) x)) (g 0) := by
      rw [hg_zero]
      exact hclm.comp x hf'
    have h2 := h1.comp_hasDerivAt (0 : ℝ) hg0
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      Function.comp_def] using h2
  have hnum_deriv_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ φ (g s) - φ x - s * fderiv ℝ φ x d)
        (fderiv ℝ φ (g t) d - fderiv ℝ φ x d) t := by
    filter_upwards [hderiv_ev] with t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ φ x d) (fderiv ℝ φ x d) t := by
      simpa only [id, one_mul] using (hasDerivAt_id t).mul_const (fderiv ℝ φ x d)
    exact (ht.sub_const (φ x)).sub hlin
  have hden_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
    intro t
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hasDerivAt_pow 2 t
    simpa only [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hsq.div_const 2
  have hratio_lim : Tendsto (fun t : ℝ ↦ (fderiv ℝ φ (g t) d - fderiv ℝ φ x d) / t)
      (𝓝[>] 0) (𝓝 (fderiv ℝ (fderiv ℝ φ) x d d)) := by
    have hslope := hderiv_zero.tendsto_slope_zero_right
    simpa only [zero_add, hg_zero, smul_eq_mul, inv_mul_eq_div] using hslope
  have hnum0 : Tendsto (fun s : ℝ ↦ φ (g s) - φ x - s * fderiv ℝ φ x d) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ ↦ φ (g s) - φ x - s * fderiv ℝ φ x d) 0 :=
      (((hcomp.continuousAt).sub continuousAt_const).sub (continuousAt_id.mul continuousAt_const))
    have hval : φ (g 0) - φ x - 0 * fderiv ℝ φ x d = 0 := by simp [hg_zero]
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hval])
  have hden0 : Tendsto (fun s : ℝ ↦ s ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ ↦ s ^ 2 / 2) := (continuous_pow 2).div_const 2
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnum_deriv_ev
  have hlhop : Tendsto (fun s : ℝ ↦ (φ (g s) - φ x - s * fderiv ℝ φ x d) / (s ^ 2 / 2))
      (𝓝[>] 0) (𝓝 (fderiv ℝ (fderiv ℝ φ) x d d)) := by
    refine HasDerivAt.lhopital_zero_right_on_Ioo hr ?_ ?_ ?_ hnum0 hden0 hratio_lim
    · intro t ht
      have hdist : dist t 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2
      exact hball hdist
    · intro t _
      exact hden_deriv t
    · intro t ht
      exact ht.1.ne'
  rw [hasDemyanovPevnyiDeriv_iff]
  refine hlhop.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [demyanovPevnyiQuotient_apply, g]
  field_simp [ht.ne']

/-- Every $C^2$ function at `x` is second-order directionally differentiable at `x` in every
direction `d`. -/
theorem ContDiffAt.secondOrderDirDiffAt_two {φ : E → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) (d : E) : SecondOrderDirDiffAt φ x d :=
  (ContDiffAt.hasDemyanovPevnyiDeriv_two hφ d).secondOrderDirDiffAt

end DemyanovPevnyiCalculus

section PeanoTaylorGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient form of the Peano Taylor expansion on a real Hilbert space. -/
theorem SecondOrderDirDiffAt.isLittleO_taylor_gradient {φ : E → ℝ} {x d : E}
    (hφ : DifferentiableAt ℝ φ x) (h : SecondOrderDirDiffAt φ x d) :
    (fun t : ℝ ↦ φ (x + t • d) - φ x - t * ⟪gradient φ x, d⟫_ℝ -
      1 / 2 * t ^ 2 * demyanovPevnyiDeriv φ x d) =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ 2) := by
  simpa only [← hφ.hasGradientAt.fderiv_apply] using h.isLittleO_taylor

end PeanoTaylorGradient

/-! ### Hadamard second-order directional derivative and gradient calmness -/

section HadamardSecondDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two-variable Hadamard second-order difference quotient of `φ : E → ℝ` at `x` evaluated at
`(t, u) : ℝ × E`. -/
@[expose]
noncomputable def hadamardSecondQuotient (φ : E → ℝ) (x : E) (p : ℝ × E) : ℝ :=
  2 / p.1 ^ 2 * (φ (x + p.1 • p.2) - φ x - p.1 * fderiv ℝ φ x p.2)

/-- Definitional equality for `PaperLib.Optimization.hadamardSecondQuotient`. -/
theorem hadamardSecondQuotient_def (φ : E → ℝ) (x : E) (p : ℝ × E) :
    hadamardSecondQuotient φ x p =
      2 / p.1 ^ 2 * (φ (x + p.1 • p.2) - φ x - p.1 * fderiv ℝ φ x p.2) := rfl

/-- Evaluation formula for `PaperLib.Optimization.hadamardSecondQuotient`. -/
@[grind =]
theorem hadamardSecondQuotient_apply (φ : E → ℝ) (x : E) (p : ℝ × E) :
    hadamardSecondQuotient φ x p =
      2 / p.1 ^ 2 * (φ (x + p.1 • p.2) - φ x - p.1 * fderiv ℝ φ x p.2) := rfl

/-- `φ` has Hadamard second-order directional derivative `L` at `x` in direction `d` if
`hadamardSecondQuotient φ x (t, u) → L` as `(t, u) → (0⁺, d)`. -/
@[expose]
def HasHadamardSecondDeriv (φ : E → ℝ) (L : ℝ) (x d : E) : Prop :=
  Tendsto (hadamardSecondQuotient φ x) (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 L)

/-- Definitional equality for `PaperLib.Optimization.HasHadamardSecondDeriv`. -/
theorem hasHadamardSecondDeriv_def (φ : E → ℝ) (L : ℝ) (x d : E) :
    HasHadamardSecondDeriv φ L x d =
      Tendsto (hadamardSecondQuotient φ x) (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 L) := rfl

/-- Filter-limit characterization of `PaperLib.Optimization.HasHadamardSecondDeriv`. -/
@[simp, grind =]
theorem hasHadamardSecondDeriv_iff {φ : E → ℝ} {L : ℝ} {x d : E} :
    HasHadamardSecondDeriv φ L x d ↔
      Tendsto (hadamardSecondQuotient φ x) (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 L) := Iff.rfl

/-- `φ` is Hadamard second-order directionally differentiable at `x` in direction `d` if the
Hadamard second-order difference quotient has a finite limit along `𝓝[>] 0 ×ˢ 𝓝 d`. -/
@[expose]
def HadamardSecondDirDiffAt (φ : E → ℝ) (x d : E) : Prop :=
  ∃ L, HasHadamardSecondDeriv φ L x d

/-- Definitional equality for `PaperLib.Optimization.HadamardSecondDirDiffAt`. -/
theorem hadamardSecondDirDiffAt_def (φ : E → ℝ) (x d : E) :
    HadamardSecondDirDiffAt φ x d = ∃ L, HasHadamardSecondDeriv φ L x d := rfl

/-- Existential characterization of `PaperLib.Optimization.HadamardSecondDirDiffAt`. -/
@[grind =]
theorem hadamardSecondDirDiffAt_iff {φ : E → ℝ} {x d : E} :
    HadamardSecondDirDiffAt φ x d ↔ ∃ L, HasHadamardSecondDeriv φ L x d := Iff.rfl

/-- The Hadamard second-order directional derivative of `φ` at `x` in direction `d`, defined as
the limit of `hadamardSecondQuotient φ x` along `𝓝[>] (0 : ℝ) ×ˢ 𝓝 d`. -/
@[expose]
noncomputable def hadamardSecondDeriv (φ : E → ℝ) (x d : E) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (hadamardSecondQuotient φ x)

/-- Definitional equality for `PaperLib.Optimization.hadamardSecondDeriv`. -/
theorem hadamardSecondDeriv_def (φ : E → ℝ) (x d : E) :
    hadamardSecondDeriv φ x d =
      limUnder (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (hadamardSecondQuotient φ x) := rfl

/-- Uniqueness of the Hadamard second-order directional derivative. -/
theorem HasHadamardSecondDeriv.unique {φ : E → ℝ} {L₁ L₂ : ℝ} {x d : E}
    (h₁ : HasHadamardSecondDeriv φ L₁ x d) (h₂ : HasHadamardSecondDeriv φ L₂ x d) :
    L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- If `φ` has Hadamard second-order directional derivative `L` at `x` in direction `d`, then
`hadamardSecondDeriv φ x d = L`. -/
theorem HasHadamardSecondDeriv.hadamardSecondDeriv_eq {φ : E → ℝ} {L : ℝ} {x d : E}
    (h : HasHadamardSecondDeriv φ L x d) : hadamardSecondDeriv φ x d = L :=
  h.limUnder_eq

/-- If `φ` is Hadamard second-order directionally differentiable at `x` in direction `d`, then
`hadamardSecondDeriv φ x d` is its Hadamard second-order directional derivative. -/
theorem HadamardSecondDirDiffAt.hasHadamardSecondDeriv {φ : E → ℝ} {x d : E}
    (h : HadamardSecondDirDiffAt φ x d) :
    HasHadamardSecondDeriv φ (hadamardSecondDeriv φ x d) x d := by
  obtain ⟨L, hL⟩ := h
  rwa [hL.hadamardSecondDeriv_eq]

/-- `fderiv ℝ φ` is calm (stable) at `x` if there exist `K ≥ 0` and `δ > 0` such that
`‖fderiv ℝ φ y - fderiv ℝ φ x‖ ≤ K * ‖y - x‖` for all `y ∈ Metric.ball x δ`. -/
@[expose]
def HasCalmFDerivAt (φ : E → ℝ) (x : E) : Prop :=
  ∃ K ≥ 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ‖fderiv ℝ φ y - fderiv ℝ φ x‖ ≤ K * ‖y - x‖

/-- Definitional equality for `PaperLib.Optimization.HasCalmFDerivAt`. -/
theorem hasCalmFDerivAt_def (φ : E → ℝ) (x : E) :
    HasCalmFDerivAt φ x =
      (∃ K ≥ 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ,
        ‖fderiv ℝ φ y - fderiv ℝ φ x‖ ≤ K * ‖y - x‖) := rfl

/-- Explicit metric-ball characterization of `PaperLib.Optimization.HasCalmFDerivAt`. -/
@[grind =]
theorem hasCalmFDerivAt_iff {φ : E → ℝ} {x : E} :
    HasCalmFDerivAt φ x ↔
      ∃ K ≥ 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ,
        ‖fderiv ℝ φ y - fderiv ℝ φ x‖ ≤ K * ‖y - x‖ := Iff.rfl

/-- Every Hadamard second-order directional derivative is a Demyanov–Pevnyi second-order
directional derivative with the same value. -/
theorem HasHadamardSecondDeriv.hasDemyanovPevnyiDeriv {φ : E → ℝ} {L : ℝ} {x d : E}
    (h : HasHadamardSecondDeriv φ L x d) : HasDemyanovPevnyiDeriv φ L x d := by
  have hpair : Tendsto (fun t : ℝ ↦ (t, d)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 d) :=
    tendsto_id.prodMk tendsto_const_nhds
  have hcomp : Tendsto (hadamardSecondQuotient φ x ∘ fun t : ℝ ↦ (t, d)) (𝓝[>] 0) (𝓝 L) :=
    h.comp hpair
  have heq : (hadamardSecondQuotient φ x ∘ fun t : ℝ ↦ (t, d)) =
      demyanovPevnyiQuotient φ x d := rfl
  rwa [hasDemyanovPevnyiDeriv_iff, ← heq]

/-- Hadamard second-order directional differentiability implies Demyanov–Pevnyi second-order
directional differentiability. -/
theorem HadamardSecondDirDiffAt.secondOrderDirDiffAt {φ : E → ℝ} {x d : E}
    (h : HadamardSecondDirDiffAt φ x d) : SecondOrderDirDiffAt φ x d :=
  h.hasHadamardSecondDeriv.hasDemyanovPevnyiDeriv.secondOrderDirDiffAt

/-- When `φ` is Hadamard second-order directionally differentiable at `x` in direction `d`, the
Hadamard and Demyanov–Pevnyi second-order directional derivatives agree. -/
theorem HadamardSecondDirDiffAt.hadamardSecondDeriv_eq_demyanovPevnyiDeriv
    {φ : E → ℝ} {x d : E} (h : HadamardSecondDirDiffAt φ x d) :
    hadamardSecondDeriv φ x d = demyanovPevnyiDeriv φ x d :=
  (h.hasHadamardSecondDeriv.hasDemyanovPevnyiDeriv.demyanovPevnyiDeriv_eq).symm

/-- **Converse under local differentiability and gradient calmness**: if `φ` is differentiable in
a neighborhood of `x`, `fderiv ℝ φ` is calm at `x`, and `φ` has Demyanov–Pevnyi second-order
directional derivative `L` at `x` in direction `d`, then `φ` has Hadamard second-order directional
derivative `L` at `x` in direction `d`. -/
theorem HasDemyanovPevnyiDeriv.hasHadamardSecondDeriv_of_calm {φ : E → ℝ} {L : ℝ} {x d : E}
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y) (hcalm : HasCalmFDerivAt φ x)
    (h : HasDemyanovPevnyiDeriv φ L x d) : HasHadamardSecondDeriv φ L x d := by
  obtain ⟨K, hK, δ₁, hδ₁, hbound⟩ := hcalm
  obtain ⟨δ₂, hδ₂, hdiff_ball⟩ := Metric.eventually_nhds_iff_ball.mp hdiff
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hfst : Tendsto (fun p : ℝ × E ↦ demyanovPevnyiQuotient φ x d p.1)
      (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 L) := h.comp tendsto_fst
  have hdiff_lim : Tendsto
      (fun p : ℝ × E ↦ hadamardSecondQuotient φ x p - demyanovPevnyiQuotient φ x d p.1)
      (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom_lim : Tendsto
        (fun p : ℝ × E ↦ 2 * K * (‖d‖ + ‖p.2 - d‖) * ‖p.2 - d‖)
        (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 0) := by
      have hsub0 : Tendsto (fun p : ℝ × E ↦ ‖p.2 - d‖) (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp
          ((tendsto_snd.sub tendsto_const_nhds).trans (by simp))
      have hsum : Tendsto (fun p : ℝ × E ↦ 2 * K * (‖d‖ + ‖p.2 - d‖) * ‖p.2 - d‖)
          (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 (2 * K * (‖d‖ + 0) * 0)) :=
        ((tendsto_const_nhds.add hsub0).const_mul (2 * K)).mul hsub0
      simpa only [mul_zero] using hsum
    have ht_small : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t * (‖d‖ + 1) < δ := by
      have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ / (‖d‖ + 1) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
          (Iio_mem_nhds (div_pos hδ (by positivity)))
      filter_upwards [self_mem_nhdsWithin, hlt] with t (ht : 0 < t) hlt_t
      refine ⟨ht, ?_⟩
      have hpos : 0 < ‖d‖ + 1 := by positivity
      exact (lt_div_iff₀ hpos).mp hlt_t
    have hu_small : ∀ᶠ u in 𝓝 d, ‖u - d‖ < 1 := by
      have hmem : Metric.ball d 1 ∈ 𝓝 d := Metric.ball_mem_nhds d zero_lt_one
      filter_upwards [hmem] with u hu
      rwa [Metric.mem_ball, dist_eq_norm] at hu
    have hev_le : ∀ᶠ p : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 d,
        ‖hadamardSecondQuotient φ x p - demyanovPevnyiQuotient φ x d p.1‖ ≤
          2 * K * (‖d‖ + ‖p.2 - d‖) * ‖p.2 - d‖ := by
      filter_upwards [ht_small.prod_mk hu_small] with p ⟨⟨ht_pos, ht_bd⟩, hu_bd⟩
      rcases p with ⟨t, u⟩
      let γ : ℝ → E := fun s ↦ x + t • d + (s * t) • (u - d)
      let ψ : ℝ → ℝ := fun s ↦ φ (γ s) - (s * t) * fderiv ℝ φ x (u - d)
      have hγ_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Metric.ball x δ := by
        intro s hs
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : γ s - x = t • (d + s • (u - d)) := by
          simp only [γ, smul_add, smul_smul, mul_comm s t]
          abel
        rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hnorm_le : ‖d + s • (u - d)‖ ≤ ‖d‖ + ‖u - d‖ := by
          calc ‖d + s • (u - d)‖ ≤ ‖d‖ + ‖s • (u - d)‖ := norm_add_le _ _
            _ = ‖d‖ + s * ‖u - d‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
            _ ≤ ‖d‖ + 1 * ‖u - d‖ := by gcongr; exact hs.2
            _ = ‖d‖ + ‖u - d‖ := by rw [one_mul]
        calc t * ‖d + s • (u - d)‖ ≤ t * (‖d‖ + ‖u - d‖) := by gcongr
          _ < t * (‖d‖ + 1) := by gcongr
          _ < δ := ht_bd
      have hψ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt ψ (t * (fderiv ℝ φ (γ s) (u - d) - fderiv ℝ φ x (u - d))) s := by
        intro s hs
        have hball_s : γ s ∈ Metric.ball x δ := hγ_ball s hs
        have hdiff_s : DifferentiableAt ℝ φ (γ s) :=
          hdiff_ball (γ s) (Metric.ball_subset_ball (min_le_right _ _) hball_s)
        have hγ_d : HasDerivAt γ (t • (u - d)) s := by
          have h1 : HasDerivAt (fun r : ℝ ↦ r * t) (1 * t) s := (hasDerivAt_id s).mul_const t
          have h2 : HasDerivAt (fun r : ℝ ↦ (r * t) • (u - d)) ((1 * t) • (u - d)) s :=
            h1.smul_const (u - d)
          simpa only [γ, one_mul] using h2.const_add (x + t • d)
        have hφγ : HasDerivAt (fun r : ℝ ↦ φ (γ r)) (t * fderiv ℝ φ (γ s) (u - d)) s := by
          have hcomp := hdiff_s.hasFDerivAt.comp_hasDerivAt s hγ_d
          simpa only [Function.comp_def, map_smul, smul_eq_mul] using hcomp
        have hlin : HasDerivAt (fun r : ℝ ↦ (r * t) * fderiv ℝ φ x (u - d))
            (t * fderiv ℝ φ x (u - d)) s := by
          have h1 : HasDerivAt (fun r : ℝ ↦ r * t) (1 * t) s := (hasDerivAt_id s).mul_const t
          simpa only [one_mul] using h1.mul_const (fderiv ℝ φ x (u - d))
        exact (hφγ.sub hlin).congr_deriv (by ring)
      have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) :=
        fun s hs ↦ (hψ_deriv s hs).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
        (fun s ↦ t * (fderiv ℝ φ (γ s) (u - d) - fderiv ℝ φ x (u - d))) zero_lt_one hψ_cont
        (fun s hs ↦ hψ_deriv s (Set.Ioo_subset_Icc_self hs))
      have hψ10 : ψ 1 - ψ 0 =
          φ (x + t • u) - φ (x + t • d) - t * fderiv ℝ φ x (u - d) := by
        have hγ1 : γ 1 = x + t • u := by
          simp only [γ, one_mul, smul_sub]
          abel
        have hγ0 : γ 0 = x + t • d := by simp [γ]
        simp only [ψ, hγ1, hγ0, one_mul, zero_mul, sub_zero]
        ring
      have hdiff_eq : φ (x + t • u) - φ (x + t • d) - t * fderiv ℝ φ x (u - d) =
          t * (fderiv ℝ φ (γ c) (u - d) - fderiv ℝ φ x (u - d)) := by
        rw [← hψ10]
        have h1 : (ψ 1 - ψ 0) / (1 - 0) = ψ 1 - ψ 0 := by ring
        linarith [hslope, h1]
      have hhc : c ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hc
      have hγc_ball₁ : γ c ∈ Metric.ball x δ₁ :=
        Metric.ball_subset_ball (min_le_left _ _) (hγ_ball c hhc)
      have hγc_norm : ‖γ c - x‖ ≤ t * (‖d‖ + ‖u - d‖) := by
        have hsub : γ c - x = t • (d + c • (u - d)) := by
          simp only [γ, smul_add, smul_smul, mul_comm c t]
          abel
        rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have h1 : ‖d + c • (u - d)‖ ≤ ‖d‖ + ‖u - d‖ := by
          calc ‖d + c • (u - d)‖ ≤ ‖d‖ + ‖c • (u - d)‖ := norm_add_le _ _
            _ = ‖d‖ + c * ‖u - d‖ := by rw [norm_smul, Real.norm_of_nonneg hhc.1]
            _ ≤ ‖d‖ + 1 * ‖u - d‖ := by gcongr; exact hhc.2
            _ = ‖d‖ + ‖u - d‖ := by rw [one_mul]
        gcongr
      have hnum_bound :
          ‖φ (x + t • u) - φ (x + t • d) - t * fderiv ℝ φ x (u - d)‖ ≤
            K * t ^ 2 * (‖d‖ + ‖u - d‖) * ‖u - d‖ := by
        rw [hdiff_eq, norm_mul, Real.norm_of_nonneg ht_pos.le]
        have hlin_sub : fderiv ℝ φ (γ c) (u - d) - fderiv ℝ φ x (u - d) =
            (fderiv ℝ φ (γ c) - fderiv ℝ φ x) (u - d) := rfl
        rw [hlin_sub]
        have hop : ‖(fderiv ℝ φ (γ c) - fderiv ℝ φ x) (u - d)‖ ≤
            ‖fderiv ℝ φ (γ c) - fderiv ℝ φ x‖ * ‖u - d‖ :=
          ContinuousLinearMap.le_opNorm _ _
        have hcalm_c := hbound (γ c) hγc_ball₁
        calc t * ‖(fderiv ℝ φ (γ c) - fderiv ℝ φ x) (u - d)‖
            ≤ t * (‖fderiv ℝ φ (γ c) - fderiv ℝ φ x‖ * ‖u - d‖) := by gcongr
          _ ≤ t * (K * ‖γ c - x‖ * ‖u - d‖) := by gcongr
          _ ≤ t * (K * (t * (‖d‖ + ‖u - d‖)) * ‖u - d‖) := by gcongr
          _ = K * t ^ 2 * (‖d‖ + ‖u - d‖) * ‖u - d‖ := by ring
      have hq_diff : hadamardSecondQuotient φ x (t, u) - demyanovPevnyiQuotient φ x d t =
          (2 / t ^ 2) * (φ (x + t • u) - φ (x + t • d) - t * fderiv ℝ φ x (u - d)) := by
        simp only [hadamardSecondQuotient_apply, demyanovPevnyiQuotient_apply, map_sub]
        ring
      rw [hq_diff, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / t ^ 2)]
      calc (2 / t ^ 2) * ‖φ (x + t • u) - φ (x + t • d) - t * fderiv ℝ φ x (u - d)‖
          ≤ (2 / t ^ 2) * (K * t ^ 2 * (‖d‖ + ‖u - d‖) * ‖u - d‖) := by gcongr
        _ = 2 * K * (‖d‖ + ‖u - d‖) * ‖u - d‖ := by field_simp [ht_pos.ne']
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_le hdom_lim
  have hsum := hfst.add hdiff_lim
  rw [hasHadamardSecondDeriv_iff]
  simpa only [add_zero, add_sub_cancel] using hsum

end HadamardSecondDeriv

section HadamardGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a real Hilbert space, when `φ` is differentiable at `x`, the Hadamard second-order
difference quotient is expressed via `gradient φ x`. -/
theorem hadamardSecondQuotient_eq_gradient {φ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (p : ℝ × E) :
    hadamardSecondQuotient φ x p =
      2 / p.1 ^ 2 * (φ (x + p.1 • p.2) - φ x - p.1 * ⟪gradient φ x, p.2⟫_ℝ) := by
  rw [hadamardSecondQuotient_apply, hφ.hasGradientAt.fderiv_apply]

/-- On a real Hilbert space, when `φ` is differentiable at `x`, `HasHadamardSecondDeriv φ L x d`
is equivalent to convergence of the gradient form of the Hadamard quotient. -/
theorem hasHadamardSecondDeriv_iff_gradient {φ : E → ℝ} {L : ℝ} {x d : E}
    (hφ : DifferentiableAt ℝ φ x) :
    HasHadamardSecondDeriv φ L x d ↔
      Tendsto (fun p : ℝ × E ↦
          2 / p.1 ^ 2 * (φ (x + p.1 • p.2) - φ x - p.1 * ⟪gradient φ x, p.2⟫_ℝ))
        (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 L) := by
  have hfun : hadamardSecondQuotient φ x =
      fun p : ℝ × E ↦
        2 / p.1 ^ 2 * (φ (x + p.1 • p.2) - φ x - p.1 * ⟪gradient φ x, p.2⟫_ℝ) :=
    funext (hadamardSecondQuotient_eq_gradient hφ)
  rw [hasHadamardSecondDeriv_iff, hfun]

/-- On a real Hilbert space, when `φ` is differentiable in a neighborhood of `x`, calmness of
`fderiv ℝ φ` at `x` is equivalent to calmness of `gradient φ` at `x`. -/
theorem hasCalmFDerivAt_iff_gradient {φ : E → ℝ} {x : E}
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y) :
    HasCalmFDerivAt φ x ↔
      ∃ K ≥ 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ‖gradient φ y - gradient φ x‖ ≤ K * ‖y - x‖ := by
  obtain ⟨δ₀, hδ₀, hball_diff⟩ := Metric.eventually_nhds_iff_ball.mp hdiff
  have hx_diff : DifferentiableAt ℝ φ x := hball_diff x (Metric.mem_ball_self hδ₀)
  have hnorm_on_ball : ∀ y ∈ Metric.ball x δ₀,
      ‖gradient φ y - gradient φ x‖ = ‖fderiv ℝ φ y - fderiv ℝ φ x‖ := by
    intro y hy
    have hy_f : fderiv ℝ φ y = InnerProductSpace.toDual ℝ E (gradient φ y) :=
      (hball_diff y hy).hasGradientAt.hasFDerivAt.fderiv
    have hx_f : fderiv ℝ φ x = InnerProductSpace.toDual ℝ E (gradient φ x) :=
      hx_diff.hasGradientAt.hasFDerivAt.fderiv
    rw [hy_f, hx_f, ← map_sub, LinearIsometryEquiv.norm_map]
  constructor
  · rintro ⟨K, hK, δ, hδ, hbd⟩
    refine ⟨K, hK, min δ δ₀, lt_min hδ hδ₀, fun y hy ↦ ?_⟩
    rw [hnorm_on_ball y (Metric.ball_subset_ball (min_le_right _ _) hy)]
    exact hbd y (Metric.ball_subset_ball (min_le_left _ _) hy)
  · rintro ⟨K, hK, δ, hδ, hbd⟩
    refine ⟨K, hK, min δ δ₀, lt_min hδ hδ₀, fun y hy ↦ ?_⟩
    rw [← hnorm_on_ball y (Metric.ball_subset_ball (min_le_right _ _) hy)]
    exact hbd y (Metric.ball_subset_ball (min_le_left _ _) hy)

end HadamardGradient

/-! ### Bouligand tangent cone to the unit sphere -/

section UnitSphereTangentCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Bouligand tangent cone to the unit sphere**: in any real inner product space `E`, for every
unit vector `x ∈ Metric.sphere (0 : E) 1`, the positive (Bouligand) tangent cone
`posTangentConeAt (Metric.sphere (0 : E) 1) x` equals the orthogonal hyperplane
`{u : E | ⟪x, u⟫_ℝ = 0}`. -/
theorem posTangentConeAt_sphere_one {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    posTangentConeAt (Metric.sphere (0 : E) 1) x = {u : E | ⟪x, u⟫_ℝ = 0} := by
  have hx_norm : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
  ext u
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hu
    obtain ⟨t, h, ht_pos, ht0, hh_lim, hmem⟩ :=
      VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos_eventually.mp hu
    have hinner_ev : ∀ᶠ k in atTop, ⟪x, h k⟫_ℝ = -(1 / 2 : ℝ) * t k * ‖h k‖ ^ 2 := by
      filter_upwards [hmem] with k hk
      have hnorm_k : ‖x + t k • h k‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using hk
      have hsq : ‖x + t k • h k‖ ^ 2 = 1 := by rw [hnorm_k, one_pow]
      rw [norm_add_sq_real, hx_norm, one_pow, inner_smul_right, norm_smul,
        Real.norm_of_nonneg (ht_pos k).le] at hsq
      have htk_ne : t k ≠ 0 := (ht_pos k).ne'
      have h2 : t k * (2 * ⟪x, h k⟫_ℝ + t k * ‖h k‖ ^ 2) = 0 := by nlinarith
      have h3 : 2 * ⟪x, h k⟫_ℝ + t k * ‖h k‖ ^ 2 = 0 := (mul_eq_zero.mp h2).resolve_left htk_ne
      linarith
    have hlhs : Tendsto (fun k ↦ ⟪x, h k⟫_ℝ) atTop (𝓝 ⟪x, u⟫_ℝ) :=
      tendsto_const_nhds.inner hh_lim
    have hrhs : Tendsto (fun k ↦ -(1 / 2 : ℝ) * t k * ‖h k‖ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ -(1 / 2 : ℝ) * t k * ‖h k‖ ^ 2) atTop
          (𝓝 (-(1 / 2 : ℝ) * 0 * ‖u‖ ^ 2)) :=
        (ht0.const_mul (-(1 / 2 : ℝ))).mul ((hh_lim.norm).pow 2)
      simpa only [mul_zero, zero_mul] using h1
    exact tendsto_nhds_unique hlhs (hrhs.congr' (hinner_ev.mono fun _ hk ↦ hk.symm))
  · intro hxu
    let γ : ℝ → E := fun t ↦ (‖x + t • u‖)⁻¹ • (x + t • u)
    have hnorm_sq : ∀ t : ℝ, ‖x + t • u‖ ^ 2 = 1 + t ^ 2 * ‖u‖ ^ 2 := by
      intro t
      rw [norm_add_sq_real, hx_norm, one_pow, inner_smul_right, hxu, mul_zero, mul_zero,
        add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm_ge_one : ∀ t : ℝ, 1 ≤ ‖x + t • u‖ := by
      intro t
      have h1 : (1 : ℝ) ≤ ‖x + t • u‖ ^ 2 := by
        rw [hnorm_sq t]
        nlinarith [sq_nonneg t, sq_nonneg ‖u‖]
      nlinarith [norm_nonneg (x + t • u)]
    have hnorm_pos : ∀ t : ℝ, 0 < ‖x + t • u‖ :=
      fun t ↦ lt_of_lt_of_le zero_lt_one (hnorm_ge_one t)
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ Metric.sphere (0 : E) 1 := by
      refine Eventually.of_forall fun t ↦ ?_
      rw [Metric.mem_sphere, dist_zero_right]
      simp only [γ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hnorm_pos t).le),
        inv_mul_cancel₀ (hnorm_pos t).ne']
    have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖x + t • u‖) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ ↦ ‖x + t • u‖) :=
        (continuous_const.add (continuous_id.smul continuous_const)).norm
      have h0 : ‖x + (0 : ℝ) • u‖ = 1 := by simp [hx_norm]
      simpa only [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsec_lim : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - x)) (𝓝[>] 0) (𝓝 u) := by
      have hcoef1 : Tendsto (fun t : ℝ ↦ (‖x + t • u‖)⁻¹) (𝓝[>] 0) (𝓝 1) := by
        simpa only [inv_one] using hnorm_lim.inv₀ one_ne_zero
      have hcoef2 : Tendsto
          (fun t : ℝ ↦ -(t * ‖u‖ ^ 2) / (‖x + t • u‖ * (1 + ‖x + t • u‖)))
          (𝓝[>] 0) (𝓝 0) := by
        have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        have hnum : Tendsto (fun t : ℝ ↦ -(t * ‖u‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
          simpa only [zero_mul, neg_zero] using (ht0.mul_const (‖u‖ ^ 2)).neg
        have hden : Tendsto (fun t : ℝ ↦ ‖x + t • u‖ * (1 + ‖x + t • u‖))
            (𝓝[>] 0) (𝓝 2) := by
          have h := hnorm_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hnorm_lim)
          simpa only [show (1 : ℝ) * (1 + 1) = 2 by norm_num] using h
        have hdiv : Tendsto (fun t : ℝ ↦ -(t * ‖u‖ ^ 2) / (‖x + t • u‖ * (1 + ‖x + t • u‖)))
            (𝓝[>] 0) (𝓝 (0 / 2)) := hnum.div hden two_ne_zero
        simpa only [zero_div] using hdiv
      have hcomb : Tendsto
          (fun t : ℝ ↦ (‖x + t • u‖)⁻¹ • u +
            (-(t * ‖u‖ ^ 2) / (‖x + t • u‖ * (1 + ‖x + t • u‖))) • x)
          (𝓝[>] 0) (𝓝 u) := by
        simpa only [one_smul, zero_smul, add_zero] using
          (hcoef1.smul_const u).add (hcoef2.smul_const x)
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hn_pos : 0 < ‖x + t • u‖ := hnorm_pos t
      have h1_pos : 0 < 1 + ‖x + t • u‖ := by linarith
      have hscalar : t⁻¹ * ((‖x + t • u‖)⁻¹ - 1) =
          -(t * ‖u‖ ^ 2) / (‖x + t • u‖ * (1 + ‖x + t • u‖)) := by
        have hdiff_sq : 1 - ‖x + t • u‖ ^ 2 = -(t ^ 2 * ‖u‖ ^ 2) := by
          linarith [hnorm_sq t]
        have hfactor : (1 - ‖x + t • u‖) * (1 + ‖x + t • u‖) = -(t ^ 2 * ‖u‖ ^ 2) := by
          linarith [hdiff_sq]
        field_simp [ht.ne', hn_pos.ne', h1_pos.ne']
        nlinarith [hfactor]
      have hγ_sub : γ t - x = ((‖x + t • u‖)⁻¹ - 1) • x + ((‖x + t • u‖)⁻¹ * t) • u := by
        simp only [γ, smul_add, sub_smul, one_smul, smul_smul]
        abel
      rw [hγ_sub, smul_add, smul_smul, smul_smul, hscalar]
      have ht_cancel : t⁻¹ * ((‖x + t • u‖)⁻¹ * t) = (‖x + t • u‖)⁻¹ := by
        field_simp [ht.ne', hn_pos.ne']
      rw [ht_cancel, add_comm]
    exact VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi hmem hsec_lim

end UnitSphereTangentCone

/-! ### Positive and separating witnesses -/

section Witnesses

/-- Positive non-quadratic $C^{1,1}$ witness: `x ↦ x * |x|` has Demyanov–Pevnyi second-order
directional derivative `2 * d * |d|` at `0` in every direction `d : ℝ` (illustrating a
positively homogeneous degree-2, non-quadratic second-order directional derivative). -/
theorem hasDemyanovPevnyiDeriv_mul_abs_zero (d : ℝ) :
    HasDemyanovPevnyiDeriv (fun x : ℝ ↦ x * |x|) (2 * d * |d|) 0 d := by
  have hderiv0 : HasDerivAt (fun x : ℝ ↦ x * |x|) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [zero_add, zero_mul, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ ht]
  have hfderiv0 : fderiv ℝ (fun x : ℝ ↦ x * |x|) 0 = 0 := by
    have hf := hderiv0.hasFDerivAt
    rw [hf.fderiv]
    ext
    simp
  have hq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      demyanovPevnyiQuotient (fun x : ℝ ↦ x * |x|) 0 d t = 2 * d * |d| := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h0 : (0 : ℝ →L[ℝ] ℝ) d = 0 := rfl
    simp only [demyanovPevnyiQuotient_apply, hfderiv0, h0, zero_add, smul_eq_mul, zero_mul,
      mul_zero, sub_zero, abs_mul, abs_of_pos ht]
    field_simp [ht.ne']
  exact tendsto_const_nhds.congr' (hq.mono fun _ ht ↦ ht.symm)

private noncomputable def absPowFiveThirds (s : ℝ) : ℝ :=
  |s| ^ ((5 : ℝ) / 3)

private lemma hasDerivAt_absPowFiveThirds (s : ℝ) :
    HasDerivAt absPowFiveThirds
      ((5 / 3 : ℝ) * (if 0 ≤ s then (1 : ℝ) else -1) * |s| ^ ((2 : ℝ) / 3)) s := by
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · have h_ev : absPowFiveThirds =ᶠ[𝓝 s] fun r : ℝ ↦ (-r) ^ ((5 : ℝ) / 3) := by
      filter_upwards [Iio_mem_nhds hneg] with r (hr : r < 0)
      simp only [absPowFiveThirds, abs_of_neg hr]
    have hneg_ne : -s ≠ 0 := neg_ne_zero.mpr hneg.ne
    have h1 : HasDerivAt (fun r : ℝ ↦ (-r) ^ ((5 : ℝ) / 3))
        (((5 : ℝ) / 3 * (-s) ^ ((5 : ℝ) / 3 - 1)) * (-1)) s :=
      (Real.hasDerivAt_rpow_const (Or.inl hneg_ne)).comp s (hasDerivAt_id s).neg
    have hif : ¬ (0 ≤ s) := not_le.mpr hneg
    have hexp : (5 : ℝ) / 3 - 1 = (2 : ℝ) / 3 := by norm_num
    refine (h1.congr_of_eventuallyEq h_ev).congr_deriv ?_
    simp only [hif, ↓reduceIte, abs_of_neg hneg, hexp]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [absPowFiveThirds, zero_add, abs_zero,
      Real.zero_rpow (by norm_num : ((5 : ℝ) / 3) ≠ 0), sub_zero, smul_eq_mul,
      Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0), mul_zero]
    have hnorm0 : Tendsto (fun t : ℝ ↦ |t| ^ ((2 : ℝ) / 3)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ |t| ^ ((2 : ℝ) / 3)) :=
        continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num))
      simpa only [abs_zero, Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)] using
        (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm0
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have htabs : 0 < |t| := abs_pos.mpr ht
    rw [Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_nonneg (Real.rpow_nonneg htabs.le _)]
    have hpow : |t|⁻¹ * |t| ^ ((5 : ℝ) / 3) = |t| ^ ((2 : ℝ) / 3) := by
      calc |t|⁻¹ * |t| ^ ((5 : ℝ) / 3)
          = |t| ^ ((-1 : ℝ)) * |t| ^ ((5 : ℝ) / 3) := by rw [Real.rpow_neg_one]
        _ = |t| ^ ((-1 : ℝ) + (5 : ℝ) / 3) := (Real.rpow_add htabs _ _).symm
        _ = |t| ^ ((2 : ℝ) / 3) := by norm_num
    exact hpow.le
  · have h_ev : absPowFiveThirds =ᶠ[𝓝 s] fun r : ℝ ↦ r ^ ((5 : ℝ) / 3) := by
      filter_upwards [Ioi_mem_nhds hpos] with r (hr : 0 < r)
      simp only [absPowFiveThirds, abs_of_pos hr]
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ ((5 : ℝ) / 3))
        ((5 : ℝ) / 3 * s ^ ((5 : ℝ) / 3 - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
    have hexp : (5 : ℝ) / 3 - 1 = (2 : ℝ) / 3 := by norm_num
    refine (h1.congr_of_eventuallyEq h_ev).congr_deriv ?_
    simp only [hpos.le, ↓reduceIte, abs_of_pos hpos, hexp]
    ring

private lemma contDiff_absPowFiveThirds : ContDiff ℝ 1 absPowFiveThirds := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_absPowFiveThirds s).differentiableAt, ?_⟩
  have hderiv : deriv absPowFiveThirds =
      fun s ↦ (5 / 3 : ℝ) * (if 0 ≤ s then (1 : ℝ) else -1) * |s| ^ ((2 : ℝ) / 3) :=
    funext fun s ↦ (hasDerivAt_absPowFiveThirds s).deriv
  rw [hderiv]
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · have h_ev : (fun r : ℝ ↦ (5 / 3 : ℝ) * (if 0 ≤ r then (1 : ℝ) else -1) *
        |r| ^ ((2 : ℝ) / 3)) =ᶠ[𝓝 s]
        fun r : ℝ ↦ -(5 / 3 : ℝ) * |r| ^ ((2 : ℝ) / 3) := by
      filter_upwards [Iio_mem_nhds hneg] with r (hr : r < 0)
      simp only [not_le.mpr hr, ↓reduceIte]
      ring
    have hc : ContinuousAt (fun r : ℝ ↦ -(5 / 3 : ℝ) * |r| ^ ((2 : ℝ) / 3)) s :=
      continuousAt_const.mul
        ((continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num))).continuousAt)
    exact hc.congr h_ev.symm
  · rw [ContinuousAt]
    simp only [abs_zero, Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0), mul_zero]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun r : ℝ ↦ (5 / 3 : ℝ) * |r| ^ ((2 : ℝ) / 3)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ (5 / 3 : ℝ) * |r| ^ ((2 : ℝ) / 3)) :=
        continuous_const.mul (continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num)))
      simpa only [abs_zero, Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0), mul_zero] using
        hc.tendsto (0 : ℝ)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hdom
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 3),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg r) _)]
    have hif_abs : |if 0 ≤ r then (1 : ℝ) else -1| = 1 := by
      split_ifs <;> norm_num
    rw [hif_abs, mul_one]
  · have h_ev : (fun r : ℝ ↦ (5 / 3 : ℝ) * (if 0 ≤ r then (1 : ℝ) else -1) *
        |r| ^ ((2 : ℝ) / 3)) =ᶠ[𝓝 s]
        fun r : ℝ ↦ (5 / 3 : ℝ) * |r| ^ ((2 : ℝ) / 3) := by
      filter_upwards [Ioi_mem_nhds hpos] with r (hr : 0 < r)
      simp only [hr.le, ↓reduceIte]
      ring
    have hc : ContinuousAt (fun r : ℝ ↦ (5 / 3 : ℝ) * |r| ^ ((2 : ℝ) / 3)) s :=
      continuousAt_const.mul
        ((continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num))).continuousAt)
    exact hc.congr h_ev.symm

/-- **Separating $C^1(\mathbb{R}^2)$ witness** between Demyanov–Pevnyi and Hadamard second-order
directional derivatives: `φ(x) = |x 1| ^ (5 / 3)` on `EuclideanSpace ℝ (Fin 2)` is `C^1` and has
Demyanov–Pevnyi second-order directional derivative `0` at `0` in direction `d = (1, 0)`, yet
`fderiv ℝ φ` is not calm at `0` and `φ` has no Hadamard second-order directional derivative at `0`
in direction `d`. -/
theorem exists_demyanovPevnyi_not_hadamard_fin_two :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 1| ^ ((5 : ℝ) / 3)
    let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    ContDiff ℝ 1 φ ∧
      HasDemyanovPevnyiDeriv φ 0 0 d ∧
      ¬ HasCalmFDerivAt φ 0 ∧
      ¬ HadamardSecondDirDiffAt φ 0 d := by
  dsimp only
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 1| ^ ((5 : ℝ) / 3)
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hφ_eq : φ = absPowFiveThirds ∘ proj₁ := rfl
  have hφ_c1 : ContDiff ℝ 1 φ := by
    rw [hφ_eq]
    exact contDiff_absPowFiveThirds.comp proj₁.contDiff
  have hφ_fderiv : ∀ y : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ φ y =
        ((5 / 3 : ℝ) * (if 0 ≤ y 1 then (1 : ℝ) else -1) * |y 1| ^ ((2 : ℝ) / 3)) • proj₁ := by
    intro y
    have hcomp : HasFDerivAt (absPowFiveThirds ∘ proj₁)
        (((5 / 3 : ℝ) * (if 0 ≤ y 1 then (1 : ℝ) else -1) * |y 1| ^ ((2 : ℝ) / 3)) • proj₁) y :=
      (hasDerivAt_absPowFiveThirds (proj₁ y)).comp_hasFDerivAt y proj₁.hasFDerivAt
    exact hcomp.fderiv
  have hφ_fderiv_zero : fderiv ℝ φ 0 = 0 := by
    rw [hφ_fderiv 0]
    simp [Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)]
  refine ⟨hφ_c1, ?_, ?_, ?_⟩
  · have hq : demyanovPevnyiQuotient φ 0 d = fun _ ↦ 0 := by
      ext t
      have hcoord : (0 + t • d) (1 : Fin 2) = 0 := by simp [d]
      have hφt : φ (0 + t • d) = 0 := by
        simp only [φ, hcoord, abs_zero, Real.zero_rpow (by norm_num : ((5 : ℝ) / 3) ≠ 0)]
      have hφ0 : φ 0 = 0 := by
        simp only [φ, PiLp.zero_apply, abs_zero,
          Real.zero_rpow (by norm_num : ((5 : ℝ) / 3) ≠ 0)]
      have h0d : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) d = 0 := rfl
      simp only [demyanovPevnyiQuotient_apply, hφt, hφ0, hφ_fderiv_zero, h0d, sub_zero, mul_zero]
    rw [hasDemyanovPevnyiDeriv_iff, hq]
    exact tendsto_const_nhds
  · rintro ⟨K, hK, δ, hδ, hbd⟩
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e₁, Fin.sum_univ_two]
    have hproj₁_e₁ : proj₁ e₁ = 1 := by simp [proj₁, e₁]
    let s : ℝ := min (δ / 2) ((1 / (K + 1)) ^ 3)
    have hs_pos : 0 < s := by
      apply lt_min
      · linarith
      · positivity
    have hs_lt_δ : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hs_le_cube : s ≤ (1 / (K + 1)) ^ 3 := min_le_right _ _
    let y : EuclideanSpace ℝ (Fin 2) := s • e₁
    have hy_norm : ‖y‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le, he₁_norm, mul_one]
    have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
      rw [Metric.mem_ball, dist_zero_right, hy_norm]
      exact hs_lt_δ
    have hy1 : y 1 = s := by simp [y, e₁]
    have hbd_y := hbd y hy_ball
    rw [hφ_fderiv_zero, sub_zero, sub_zero, hy_norm] at hbd_y
    have hnorm_ge : (5 / 3 : ℝ) * s ^ ((2 : ℝ) / 3) ≤ ‖fderiv ℝ φ y‖ := by
      have hop := ContinuousLinearMap.le_opNorm (fderiv ℝ φ y) e₁
      have heval : fderiv ℝ φ y e₁ = (5 / 3 : ℝ) * s ^ ((2 : ℝ) / 3) := by
        rw [hφ_fderiv y, FunLike.coe_smul, Pi.smul_apply, hproj₁_e₁, smul_eq_mul, mul_one, hy1]
        simp only [hs_pos.le, ↓reduceIte, abs_of_pos hs_pos, mul_one]
      rw [he₁_norm, mul_one, heval,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (5 / 3 : ℝ) * s ^ ((2 : ℝ) / 3))] at hop
      exact hop
    have hineq : (5 / 3 : ℝ) * s ^ ((2 : ℝ) / 3) ≤ K * s := hnorm_ge.trans hbd_y
    have hs_third : s ^ ((1 : ℝ) / 3) ≤ 1 / (K + 1) := by
      have h1 : s ^ ((1 : ℝ) / 3) ≤ ((1 / (K + 1)) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow hs_pos.le hs_le_cube (by norm_num)
      have h2 : ((1 / (K + 1)) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 1 / (K + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (K + 1))]
        norm_num
      rwa [h2] at h1
    have hs_factor : s = s ^ ((2 : ℝ) / 3) * s ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hs_pos]
      norm_num
    have hs_two_pos : 0 < s ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hs_pos _
    have h53 : (5 / 3 : ℝ) ≤ K * s ^ ((1 : ℝ) / 3) := by
      rw [hs_factor] at hineq
      nlinarith
    have hK_lt_one : K * s ^ ((1 : ℝ) / 3) < 1 := by
      calc K * s ^ ((1 : ℝ) / 3) ≤ K * (1 / (K + 1)) := by gcongr
        _ < (K + 1) * (1 / (K + 1)) := by
          have hpos : (0 : ℝ) < 1 / (K + 1) := by positivity
          linarith
        _ = 1 := by field_simp [show K + 1 ≠ 0 by linarith]
    linarith
  · rintro ⟨L, hL⟩
    let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ (-(8 : ℝ))
    let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![1, ((k : ℝ) + 1)⁻¹]
    have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ Real.rpow_pos_of_pos (by positivity) _
    have ht_lim : Tendsto t atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall ht_pos⟩
      have h1 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ (8 : ℕ)) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 8
      refine h1.congr fun k ↦ ?_
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      calc (1 / ((k : ℝ) + 1)) ^ (8 : ℕ) = (((k : ℝ) + 1) ^ (8 : ℕ))⁻¹ := by
            rw [one_div, inv_pow]
        _ = (((k : ℝ) + 1) ^ ((8 : ℕ) : ℝ))⁻¹ := by rw [Real.rpow_natCast]
        _ = t k := by
            simp only [t, Nat.cast_ofNat, Real.rpow_neg hk.le]
    have hu_lim : Tendsto u atTop (𝓝 d) := by
      have hpi : Tendsto (fun k : ℕ ↦ (![1, ((k : ℝ) + 1)⁻¹] : Fin 2 → ℝ)) atTop
          (𝓝 (![1, 0] : Fin 2 → ℝ)) := by
        rw [tendsto_pi_nhds]
        intro j
        fin_cases j
        · exact tendsto_const_nhds
        · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).tendsto _).comp hpi
    have hq_lim : Tendsto (fun k : ℕ ↦ hadamardSecondQuotient φ 0 (t k, u k)) atTop (𝓝 L) :=
      hL.comp (ht_lim.prodMk hu_lim)
    have hq_eq : ∀ k : ℕ, hadamardSecondQuotient φ 0 (t k, u k) = 2 * ((k : ℝ) + 1) := by
      intro k
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hu1 : u k (1 : Fin 2) = ((k : ℝ) + 1)⁻¹ := by simp [u]
      have hcoord : (0 + t k • u k) (1 : Fin 2) = ((k : ℝ) + 1) ^ (-(9 : ℝ)) := by
        rw [zero_add, PiLp.smul_apply, smul_eq_mul, hu1]
        dsimp only [t]
        rw [← Real.rpow_neg_one, ← Real.rpow_add hk]
        norm_num
      have hφ0 : φ 0 = 0 := by
        simp only [φ, PiLp.zero_apply, abs_zero,
          Real.zero_rpow (by norm_num : ((5 : ℝ) / 3) ≠ 0)]
      have hφk : φ (0 + t k • u k) = ((k : ℝ) + 1) ^ (-(15 : ℝ)) := by
        simp only [φ, hcoord, abs_of_pos (Real.rpow_pos_of_pos hk _), ← Real.rpow_mul hk.le]
        norm_num
      have h0u : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (u k) = 0 := rfl
      simp only [hadamardSecondQuotient_apply, hφk, hφ0, hφ_fderiv_zero, h0u, sub_zero, mul_zero]
      have htk_sq : (t k) ^ 2 = ((k : ℝ) + 1) ^ (-(16 : ℝ)) := by
        simp only [t, ← Real.rpow_natCast (((k : ℝ) + 1) ^ (-(8 : ℝ))) 2, ← Real.rpow_mul hk.le]
        norm_num
      rw [htk_sq, div_mul_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hk.le, mul_assoc,
        ← Real.rpow_add hk]
      norm_num
    have hdiv : Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) + 1)) atTop (𝓝 L) :=
      hq_lim.congr hq_eq
    have hbound_L : ∀ᶠ k : ℕ in atTop, 2 * ((k : ℝ) + 1) < L + 1 :=
      hdiv.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hbound_L
    obtain ⟨M, hM⟩ := exists_nat_gt (|L| + 1)
    let k := max N M
    have hkN := hN k (le_max_left N M)
    have hkM : (M : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right N M)
    have hL_le : L ≤ |L| := le_abs_self L
    linarith

end Witnesses

end PaperLib.Optimization
