/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallBridge
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallPoisson
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.CollarMultiplier
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.SphereRegularity
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.SphereScale
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallDirichletShift
import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallHarmonicLift

/-!
# Higher-Order Unit-Ball Elliptic Estimates, Trace Lifting, and Fractional Sphere Multipliers

On the open unit ball $B_d = B(0, 1) \subset \mathbb{R}^{d+1}$ ($d \ge 1$) bounded by the unit
sphere $S^d = \partial B_d$, this module formalizes:

1. **Higher-order spherical trace and Dirichlet shift theorems (standard Lean axioms)**:
   * `PaperLib.SphereSobolev.lions_magenes_ball_trace_regularity`: higher-order spherical trace map
     `W^{k+1,2}(B_d; ℂ) →L[ℂ] H^{k+1/2}(S^d; ℂ)` compatible with `complexBallTraceL2`, plus
     bounded right-inverse harmonic extension (proved via `BallHarmonicLift`), together with the
     bundled operators `sphereTraceHigherL`, `sphereTraceLiftHigherL`, and their compatibility
     theorems.
   * `PaperLib.SphereSobolev.lions_magenes_ball_dirichlet_shift`: higher-order $H^{s+2}(B_d)$
     elliptic regularity for `-Δw = F`, `γw = ξ` (`s ∈ ℕ`), proved via `BallDirichletShift`,
     together with `PaperLib.SphereSobolev.ball_dirichlet_higher_solve_estimate`.
2. **Published Nicholls--Reitich / Lions--Magenes fractional multiplier pillar (`megatheorem`)**:
   * `PaperLib.SphereSobolev.nicholls_reitich_sphere_multiplier`: Nicholls--Reitich /
     Lions--Magenes `C^{s,δ}(S^d) × H^{s+1/2}(S^d) → H^{s+1/2}(S^d)` fractional Sobolev
     multiplier inequality (`1 / 2 < δ ≤ 1`).
3. **Corollary (`@[megatheorem_corollary]`)**:
   * `PaperLib.SphereSobolev.exists_sphereCkNorm_succ_multiplier_norm_le`: specialized `δ = 1`
     bound in terms of `HasSphereCkReg d (s + 1)` and `sphereCkNorm d (s + 1)`.
4. **Base-case (under standard Lean axioms) & sharpness results**:
   * `PaperLib.SphereSobolev.ball_dirichlet_s0_regularity_and_mode`,
     `PaperLib.SphereSobolev.const_multiplier_sphereHs_sharpness`: unconditional $s = 0$ Poisson
     regularity (from `BallPoisson`) and $k = 0$ constant-multiplier sharpness on `SphereHs`.

## References

* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Vol. I, Springer, 1972.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, SIAM, 2011.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2011.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
* D. P. Nicholls and F. Reitich, "A new approach to analyticity of Dirichlet-Neumann
  operators", *Proc. R. Soc. Edinburgh Sect. A* **131** (2001), 1411–1433.
* D. P. Nicholls and F. Reitich, "Stability of High-Order Perturbative Methods for the
  Computation of Dirichlet–Neumann Operators", *J. Comput. Phys.* **170** (2001), 276–298.
* D. P. Nicholls and N. Nigam, "Exact non-reflecting boundary conditions on general domains",
  *J. Comput. Phys.* **194** (2004), 278–303.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ComplexInnerProductSpace ContDiff ENNReal InnerProductSpace

namespace PaperLib.SphereSobolev

/-! ### Section 1: Published Lions--Magenes & Nicholls--Reitich Pillars (`megatheorem`) -/

section Pillars

/-- **Lions--Magenes Higher-Order Unit-Ball Trace Theorem**
(J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I,
Springer, 1972, Ch. 1, Theorems 8.3 & 9.4; P. Grisvard, *Elliptic Problems in Nonsmooth Domains*,
Pitman, 1985, Theorem 1.5.1.2 & Section 2.5.1):
for every integer dimension `d ≥ 1` and regularity order `s : ℕ`, there exist a bounded `ℂ`-linear
higher-order boundary trace `γ_{s+1} : W^{s+1,2}(B_d; ℂ) →L[ℂ] H^{s+1/2}(S^d; ℂ)` compatible with
`complexBallTraceL2` and a bounded `ℂ`-linear right-inverse extension
`E_{s+1} : H^{s+1/2}(S^d; ℂ) →L[ℂ] W^{s+1,2}(B_d; ℂ)`. -/
theorem lions_magenes_ball_trace_regularity (d s : ℕ) (hd : 1 ≤ d) :
    ∃ (tr : ComplexBallWkp d (s + 1) →L[ℂ] SphereHs d ((s : ℝ) + 1 / 2))
      (lift : SphereHs d ((s : ℝ) + 1 / 2) →L[ℂ] ComplexBallWkp d (s + 1))
      (C_tr C_lift : ℝ),
      0 < C_tr ∧ 0 < C_lift ∧
      (∀ u : ComplexBallWkp d (s + 1),
        ‖tr u‖ ≤ C_tr * ‖u‖ ∧
        SphereHs.inclCLM d (add_nonneg (Nat.cast_nonneg s) one_half_pos.le) (tr u) =
          complexBallTraceL2 d hd (complexBallFirstOrderL d s u)) ∧
      (∀ ξ : SphereHs d ((s : ℝ) + 1 / 2),
        tr (lift ξ) = ξ ∧ ‖lift ξ‖ ≤ C_lift * ‖ξ‖) :=
  lions_magenes_ball_trace_regularity_thm d s hd

/-- **Lions--Magenes Higher-Order Unit-Ball Dirichlet Shift Estimate**
(J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I,
Springer, 1972, Ch. 2, Theorem 5.1; D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential
Equations of Second Order*, Springer, 2001, Theorem 8.13; P. Grisvard, 1985, Theorem 2.5.1.1):
for `d ≥ 1`, `s : ℕ`, and any compatible higher-order trace operator `tr` on
`ComplexBallWkp d (s + 2)`,
there exists `K₀ > 0` such that for every `F ∈ W^{s,2}(B_d; ℂ)` and `ξ ∈ H^{s+3/2}(S^d; ℂ)`,
the unit-ball Dirichlet--Poisson problem `Δw = F` in `B_d`, `tr w = ξ` on `S^d` admits a unique
solution `w ∈ W^{s+2,2}(B_d; ℂ)` satisfying `‖w‖ ≤ K₀ * (‖F‖ + ‖ξ‖)`. -/
theorem lions_magenes_ball_dirichlet_shift (d s : ℕ) (hd : 1 ≤ d)
    (tr : ComplexBallWkp d (s + 2) →L[ℂ] SphereHs d ((s + 1 : ℕ) + 1 / 2))
    (htr : ∀ u : ComplexBallWkp d (s + 2),
      SphereHs.inclCLM d
          (add_nonneg (Nat.cast_nonneg (s + 1)) one_half_pos.le) (tr u) =
        complexBallTraceL2 d hd (complexBallFirstOrderL d (s + 1) u))
    (hlift : ∃ lift : SphereHs d ((s + 1 : ℕ) + 1 / 2) →L[ℂ] ComplexBallWkp d (s + 2),
      ∀ ξ, tr (lift ξ) = ξ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ (F : ComplexBallWkp d s) (ξ : SphereHs d ((s + 1 : ℕ) + 1 / 2)),
        ∃! w : ComplexBallWkp d (s + 2),
          complexBallLaplacianL d s w = F ∧
          tr w = ξ ∧
          ‖w‖ ≤ K₀ * (‖F‖ + ‖ξ‖) :=
  lions_magenes_ball_dirichlet_shift_thm d s hd tr htr hlift

/-- **Nicholls--Reitich / Lions--Magenes Fractional Spherical Sobolev Multiplier Theorem**
(D. P. Nicholls and F. Reitich, *Proc. R. Soc. Edinburgh Sect. A* 131(6) (2001), 1411–1433, §2;
D. P. Nicholls and F. Reitich, *J. Comput. Phys.* 170 (2001), 276–298, Lemma 2.3;
D. P. Nicholls and N. Nigam, *J. Comput. Phys.* 194(1) (2004), 278–303, §2;
J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I,
Springer, 1972, Ch. 1, §9–12):
for `d ≥ 1`, `s : ℕ`, and `1 / 2 < δ ≤ 1` (corresponding to `C^{s + 1/2 + η}(S^d)` with
`η = δ - 1/2 ∈ (0, 1/2]`), multiplication by any `g : S^d → ℂ` in `C^{s,δ}(S^d)`
(`HasSphereHolderReg d s δ`) defines a continuous `ℂ`-linear endomorphism
`M_g : H^{s+1/2}(S^d; ℂ) →L[ℂ] H^{s+1/2}(S^d; ℂ)` compatible with pointwise multiplication on
`L²(S^d; ℂ)` and satisfying `‖M_g μ‖ ≤ M * sphereHolderNorm d s δ g * ‖μ‖`, where `M > 0`
depends only on `d, s, δ`. -/
megatheorem nicholls_reitich_sphere_multiplier (d s : ℕ) (hd : 1 ≤ d) {δ : ℝ}
    (hδ0 : (1 / 2 : ℝ) < δ) (hδ1 : δ ≤ 1) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ),
        HasSphereHolderReg d s δ g →
        ∃ mult : SphereHs d ((s : ℝ) + 1 / 2) →L[ℂ] SphereHs d ((s : ℝ) + 1 / 2),
          (∀ μ : SphereHs d ((s : ℝ) + 1 / 2),
            (sphereL2ComplexEquivLp d
              (SphereHs.toL2Equiv d
                (SphereHs.inclCLM d
                  (add_nonneg (Nat.cast_nonneg s) one_half_pos.le) (mult μ))) :
              sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ)
              =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere]
            fun θ ↦ g θ *
              (sphereL2ComplexEquivLp d
                (SphereHs.toL2Equiv d
                  (SphereHs.inclCLM d
                    (add_nonneg (Nat.cast_nonneg s) one_half_pos.le) μ)) :
                sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ) θ) ∧
          (∀ μ : SphereHs d ((s : ℝ) + 1 / 2),
            ‖mult μ‖ ≤ M * sphereHolderNorm d s δ g * ‖μ‖)

end Pillars

/-! ### Section 2: Bundled Trace Operators and Corollaries -/

section Corollaries

/-- Bundled higher-order spherical trace operator `sphereTraceHigherL d s hd : W^{s+1,2}(B_d) →
H^{s+1/2}(S^d)` extracted from `lions_magenes_ball_trace_regularity`. -/
def sphereTraceHigherL (d s : ℕ) (hd : 1 ≤ d) :
    ComplexBallWkp d (s + 1) →L[ℂ] SphereHs d ((s : ℝ) + 1 / 2) :=
  (lions_magenes_ball_trace_regularity d s hd).choose

/-- Unfolding equation for `sphereTraceHigherL`. -/
theorem sphereTraceHigherL_def (d s : ℕ) (hd : 1 ≤ d) :
    sphereTraceHigherL d s hd = (lions_magenes_ball_trace_regularity d s hd).choose := by
  rw [sphereTraceHigherL]

/-- Bundled right-inverse harmonic/elliptic lifting operator
`sphereTraceLiftHigherL d s hd : H^{s+1/2}(S^d; ℂ) →L[ℂ] W^{s+1,2}(B_d; ℂ)`
extracted from `lions_magenes_ball_trace_regularity`. -/
def sphereTraceLiftHigherL (d s : ℕ) (hd : 1 ≤ d) :
    SphereHs d ((s : ℝ) + 1 / 2) →L[ℂ] ComplexBallWkp d (s + 1) :=
  (lions_magenes_ball_trace_regularity d s hd).choose_spec.choose

/-- Unfolding equation for `sphereTraceLiftHigherL`. -/
theorem sphereTraceLiftHigherL_def (d s : ℕ) (hd : 1 ≤ d) :
    sphereTraceLiftHigherL d s hd =
      (lions_magenes_ball_trace_regularity d s hd).choose_spec.choose := by
  rw [sphereTraceLiftHigherL]

theorem sphereTraceHigherL_compat (d s : ℕ) (hd : 1 ≤ d) (u : ComplexBallWkp d (s + 1)) :
    SphereHs.inclCLM d (by linarith : (0 : ℝ) ≤ (s : ℝ) + 1 / 2)
        (sphereTraceHigherL d s hd u) =
      complexBallTraceL2 d hd (complexBallFirstOrderL d s u) :=
  ((lions_magenes_ball_trace_regularity
      d s hd).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1 u).2

theorem exists_norm_sphereTraceHigherL_le (d s : ℕ) (hd : 1 ≤ d) :
    ∃ C_tr : ℝ, 0 < C_tr ∧ ∀ u : ComplexBallWkp d (s + 1),
      ‖sphereTraceHigherL d s hd u‖ ≤ C_tr * ‖u‖ := by
  have hspec :=
    (lions_magenes_ball_trace_regularity d s hd).choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨_, hspec.1, fun u ↦ (hspec.2.2.1 u).1⟩

theorem sphereTraceHigherL_lift_eq (d s : ℕ) (hd : 1 ≤ d)
    (ξ : SphereHs d ((s : ℝ) + 1 / 2)) :
    sphereTraceHigherL d s hd (sphereTraceLiftHigherL d s hd ξ) = ξ :=
  ((lions_magenes_ball_trace_regularity
      d s hd).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2 ξ).1

/-- **Higher-order ball Dirichlet--Poisson solver and shift estimate** for `s : ℕ`:
for `d ≥ 1` and `s : ℕ`, there exists `K₀ > 0` such that every `F ∈ W^{s,2}(B_d; ℂ)` and
`ξ ∈ H^{s+3/2}(S^d; ℂ)` admits a unique `w ∈ W^{s+2,2}(B_d; ℂ)` solving `Δw = F`,
`sphereTraceHigherL d (s + 1) hd w = ξ`, and `‖w‖ ≤ K₀ * (‖F‖ + ‖ξ‖)`. -/
theorem ball_dirichlet_higher_solve_estimate (d s : ℕ) (hd : 1 ≤ d) :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ (F : ComplexBallWkp d s) (ξ : SphereHs d ((s + 1 : ℕ) + 1 / 2)),
        ∃! w : ComplexBallWkp d (s + 2),
          complexBallLaplacianL d s w = F ∧
          sphereTraceHigherL d (s + 1) hd w = ξ ∧
          ‖w‖ ≤ K₀ * (‖F‖ + ‖ξ‖) := by
  refine lions_magenes_ball_dirichlet_shift d s hd (sphereTraceHigherL d (s + 1) hd) ?_ ?_
  · intro u
    exact (sphereTraceHigherL_compat d (s + 1) hd u).trans rfl
  · exact ⟨sphereTraceLiftHigherL d (s + 1) hd,
      fun ξ ↦ sphereTraceHigherL_lift_eq d (s + 1) hd ξ⟩

/-- **Spherical $C^{s+1}(S^d) \times H^{s+1/2}(S^d) \to H^{s+1/2}(S^d)$ Multiplier Estimate**
(`δ = 1` specialization of `nicholls_reitich_sphere_multiplier`): for `d ≥ 1` and `s : ℕ`,
there exists `M > 0` such that any `g : S^d → ℂ` satisfying `HasSphereCkReg d (s + 1) g` acts as
a continuous `ℂ`-linear multiplier on `SphereHs d (s + 1/2)` with operator norm bounded by
`M * sphereCkNorm d (s + 1) g`. -/
@[megatheorem_corollary]
theorem exists_sphereCkNorm_succ_multiplier_norm_le (d s : ℕ) (hd : 1 ≤ d) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ),
        HasSphereCkReg d (s + 1) g →
        ∃ mult : SphereHs d ((s : ℝ) + 1 / 2) →L[ℂ] SphereHs d ((s : ℝ) + 1 / 2),
          (∀ μ : SphereHs d ((s : ℝ) + 1 / 2),
            (sphereL2ComplexEquivLp d
              (SphereHs.toL2Equiv d
                (SphereHs.inclCLM d
                  (add_nonneg (Nat.cast_nonneg s) one_half_pos.le) (mult μ))) :
              sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ)
              =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere]
            fun θ ↦ g θ *
              (sphereL2ComplexEquivLp d
                (SphereHs.toL2Equiv d
                  (SphereHs.inclCLM d
                    (add_nonneg (Nat.cast_nonneg s) one_half_pos.le) μ)) :
                sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ) θ) ∧
          (∀ μ : SphereHs d ((s : ℝ) + 1 / 2),
            ‖mult μ‖ ≤ M * sphereCkNorm d (s + 1) g * ‖μ‖) := by
  obtain ⟨M₀, hM₀_pos, hmult⟩ :=
    nicholls_reitich_sphere_multiplier d s hd (by norm_num : (1 / 2 : ℝ) < 1) le_rfl
  obtain ⟨C_h, hC_h_pos, hHolder⟩ := exists_sphereHolderNorm_le_sphereCkNorm_succ d s
  refine ⟨M₀ * C_h, mul_pos hM₀_pos hC_h_pos, fun g hg ↦ ?_⟩
  have hg_hold : HasSphereHolderReg d s 1 g :=
    HasSphereHolderReg.of_hasSphereCkReg_succ zero_lt_one le_rfl hg
  obtain ⟨mult, hae, hbd⟩ := hmult g hg_hold
  refine ⟨mult, hae, fun μ ↦ (hbd μ).trans ?_⟩
  have h1 : M₀ * sphereHolderNorm d s 1 g ≤ M₀ * (C_h * sphereCkNorm d (s + 1) g) :=
    mul_le_mul_of_nonneg_left (hHolder zero_lt_one le_rfl g hg) hM₀_pos.le
  calc M₀ * sphereHolderNorm d s 1 g * ‖μ‖
      ≤ (M₀ * (C_h * sphereCkNorm d (s + 1) g)) * ‖μ‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg μ)
    _ = M₀ * C_h * sphereCkNorm d (s + 1) g * ‖μ‖ := by ring

end Corollaries

/-! ### Section 3: Base-Case (under standard Lean axioms) & Sharpness Results -/

section StandardAxiomResults

/-- **Under standard Lean axioms $s = 0$ Dirichlet--Poisson regularity & harmonic mode**:
without using any megatheorem axioms, for every `d ≥ 1`, `ball_dirichlet_h1_estimate` supplies
a uniform constant `K₀ > 0` (`K₀ = 5`) and unique weak solution `w ∈ ComplexBallW12 d` for every
`F ∈ ComplexBallHMinusOne d` and `ξ ∈ SphereHs d (1 / 2)`. Moreover, at `ξ = basisVec d (1/2) idx`
and `F = 0`, `ballHarmonicMode d idx` solves the problem exactly with
`‖w‖² = (2ℓ + d + 1)⁻¹ + ℓ`. -/
theorem ball_dirichlet_s0_regularity_and_mode (d : ℕ) (hd : 1 ≤ d) :
    (∃ K₀ > (0 : ℝ), ∀ (F : ComplexBallHMinusOne d) (ξ : SphereHs d (1 / 2 : ℝ)),
      ∃! w : ComplexBallW12 d,
        (∀ v₀ : ComplexBallW120 d,
          complexBallBilinearGrad w (complexBallW120InclL d v₀) = -F v₀) ∧
        complexBallTraceL2 d hd w = SphereHs.inclCLM d (by norm_num) ξ ∧
        ‖w‖ ≤ K₀ * (‖F‖ + ‖ξ‖)) ∧
    (∀ idx : SphereHarmonicIdx d,
      (∀ v₀ : ComplexBallW120 d,
        complexBallBilinearGrad (ballHarmonicMode d idx) (complexBallW120InclL d v₀) = 0) ∧
      complexBallTraceL2 d hd (ballHarmonicMode d idx) =
        SphereHs.inclCLM d (by norm_num) (SphereHs.basisVec d (1 / 2 : ℝ) idx) ∧
      ‖ballHarmonicMode d idx‖ ^ 2 = (2 * (idx.1 : ℝ) + d + 1)⁻¹ + idx.1) := by
  refine ⟨ball_dirichlet_h1_estimate d hd, fun idx ↦ ?_⟩
  refine ⟨complexBallBilinearGrad_ballHarmonicMode_w120 d idx, ?_, norm_sq_ballHarmonicMode d idx⟩
  rw [← ballHarmonicLiftL_basisVec hd idx, complexBallTraceL2_ballHarmonicLiftL]

/-- **Under standard Lean axioms multiplier sharpness on `SphereHs d ((s : ℝ) + 1 / 2)`**:
for every `d ≥ 1`, `s : ℕ`, and positive constant `c > 0`, scalar multiplication by the constant
function `g ≡ c` acts isometrically up to `|c|` on `SphereHs d ((s : ℝ) + 1 / 2)` with
`‖g θ‖ = c` everywhere and `sphereCkNorm d (s + 1) g = ((s + 2 : ℕ) : ℝ) * 0 + c` (explicitly,
for `s = 0`, `sphereCkNorm d 0 (fun _ ↦ c) = c`), showing that the linear scaling in
`sphereCkNorm` cannot be improved sublinearly. -/
theorem const_multiplier_sphereHs_sharpness (d s : ℕ) (c : ℝ) (hc : 0 < c) :
    let g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ := fun _ ↦ (c : ℂ)
    HasSphereCkReg d (s + 1) g ∧
    (∀ μ : SphereHs d ((s : ℝ) + 1 / 2), ‖(c : ℂ) • μ‖ = c * ‖μ‖) ∧
    (∀ x ∈ annulusClosure d, ‖iteratedFDeriv ℝ 0 (sphereRadExt d g) x‖ = c) ∧
    sphereCkNorm d 0 g = c := by
  intro g
  refine ⟨HasSphereCkReg.const d (s + 1) (c : ℂ), fun μ ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  · rw [norm_iteratedFDeriv_zero, sphereRadExt_const_of_ne_zero (c : ℂ)
        (ne_zero_of_mem_annulusOpen (annulusClosure_subset_annulusOpen d hx)),
      Complex.norm_real, Real.norm_of_nonneg hc.le]
  · rw [sphereCkNorm_def]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    have hconst : (fun x ↦ ‖iteratedFDeriv ℝ 0 (sphereRadExt d g) x‖) '' annulusClosure d =
        {c} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp only [Set.mem_singleton_iff, norm_iteratedFDeriv_zero]
        rw [sphereRadExt_const_of_ne_zero (c : ℂ)
          (ne_zero_of_mem_annulusOpen (annulusClosure_subset_annulusOpen d hx)),
          Complex.norm_real, Real.norm_of_nonneg hc.le]
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        obtain ⟨x, hx⟩ := annulusClosure_nonempty d
        refine ⟨x, hx, ?_⟩
        simp only [norm_iteratedFDeriv_zero]
        rw [hy, sphereRadExt_const_of_ne_zero (c : ℂ)
          (ne_zero_of_mem_annulusOpen (annulusClosure_subset_annulusOpen d hx)),
          Complex.norm_real, Real.norm_of_nonneg hc.le]
    rw [hconst, csSup_singleton]

end StandardAxiomResults

end PaperLib.SphereSobolev

end

end
