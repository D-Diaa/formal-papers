/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Ermakov
public import PaperLib.Analysis.ODE.PainleveEquations
public import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Painlevé XXXIV Equation, Gambier–Miura Transformation, and Airy–Riccati Reductions

Local and global $C^2$ solution predicates and analytic theory for the classical thirty-fourth
Painlevé equation ($P_{\mathrm{XXXIV}}(c_2, c_3, \sigma)$) on open subsets $s \subseteq \mathbb{R}$
and on $\mathbb{R}$:
$$\rho''(\tau) = \frac{(\rho'(\tau))^2}{2 \rho(\tau)} - 2 c_3 \rho(\tau)^2
  - 2 c_2 \tau \rho(\tau) + \frac{2 \sigma}{\rho(\tau)} \qquad (\rho(\tau) > 0).$$

The module establishes:
- Local and global solution predicates `ODE.IsPainleveXXXIVOn` and `ODE.IsPainleveXXXIV` with
  restriction, congruence, and derivative APIs.
- The Gambier–Miura differential transformation `ODE.painleveXXXIVOfPII` mapping positive local
  solutions of $P_{\mathrm{II}}(\alpha)$ to $P_{\mathrm{XXXIV}}(\frac{1}{2}, -1,
  -\frac{1}{4}(\alpha + \frac{1}{2})^2)$ (`ODE.IsPainleveIIOn.isPainleveXXXIVOn`).
- The Airy–Riccati reduction `ODE.isPainleveIIOn_neg_deriv_div_of_isHillLinearSolOn` from
  nonvanishing solutions of $\Phi''(z) + \frac{z}{2} \Phi(z) = 0$ to $P_{\mathrm{II}}(1/2)$,
  together with the scaled Airy basis `ODE.airyErmakovComb` and its local and global Wronskian
  uniqueness theorems.
- Positivity of the decaying Airy mode `ODE.airyErmakovComb 1 0` and its $P_{\mathrm{XXXIV}}$
  density on $(-\infty, 0]$, extension to an open domain
  (`ODE.exists_pos_airyErmakovComb_one_zero_domain`), and explicit positive and negative algebraic
  witnesses under standard Lean axioms.
-/

public section

namespace ODE

open PaperLib.ODE
open Filter Set
open scoped ContDiff Topology

/-! ### 1. The Painlevé XXXIV Equation -/

section PainleveXXXIV

/-- Predicate asserting that `ρ : ℝ → ℝ` is a strictly positive classical $C^2$ solution of
Painlevé XXXIV with parameters `(c₂, c₃, σ)` on an open set `s ⊆ ℝ`:
$$\rho''(\tau) = \frac{(\rho'(\tau))^2}{2 \rho(\tau)} - 2 c_3 \rho(\tau)^2
  - 2 c_2 \tau \rho(\tau) + \frac{2 \sigma}{\rho(\tau)}.$$ -/
def IsPainleveXXXIVOn (c₂ c₃ σ : ℝ) (ρ : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 ρ s ∧ (∀ τ ∈ s, 0 < ρ τ) ∧
    ∀ τ ∈ s,
      deriv (deriv ρ) τ =
        (deriv ρ τ) ^ 2 / (2 * ρ τ) - 2 * c₃ * (ρ τ) ^ 2 - 2 * c₂ * τ * ρ τ +
          2 * σ / ρ τ

/-- Definitional unfolding of `ODE.IsPainleveXXXIVOn`. -/
theorem isPainleveXXXIVOn_def (c₂ c₃ σ : ℝ) (ρ : ℝ → ℝ) (s : Set ℝ) :
    IsPainleveXXXIVOn c₂ c₃ σ ρ s =
      (IsOpen s ∧ ContDiffOn ℝ 2 ρ s ∧ (∀ τ ∈ s, 0 < ρ τ) ∧
        ∀ τ ∈ s,
          deriv (deriv ρ) τ =
            (deriv ρ τ) ^ 2 / (2 * ρ τ) - 2 * c₃ * (ρ τ) ^ 2 - 2 * c₂ * τ * ρ τ +
              2 * σ / ρ τ) := by
  rfl

/-- Pointwise characterization of `ODE.IsPainleveXXXIVOn`. -/
@[simp, grind =]
theorem isPainleveXXXIVOn_iff {c₂ c₃ σ : ℝ} {ρ : ℝ → ℝ} {s : Set ℝ} :
    IsPainleveXXXIVOn c₂ c₃ σ ρ s ↔
      IsOpen s ∧ ContDiffOn ℝ 2 ρ s ∧ (∀ τ ∈ s, 0 < ρ τ) ∧
        ∀ τ ∈ s,
          deriv (deriv ρ) τ =
            (deriv ρ τ) ^ 2 / (2 * ρ τ) - 2 * c₃ * (ρ τ) ^ 2 - 2 * c₂ * τ * ρ τ +
              2 * σ / ρ τ :=
  Iff.rfl

/-- Openness of the domain of a local Painlevé XXXIV solution. -/
theorem IsPainleveXXXIVOn.isOpen {c₂ c₃ σ : ℝ} {ρ : ℝ → ℝ} {s : Set ℝ}
    (hρ : IsPainleveXXXIVOn c₂ c₃ σ ρ s) : IsOpen s := hρ.1

/-- $C^2$ regularity of a local Painlevé XXXIV solution on `s`. -/
theorem IsPainleveXXXIVOn.contDiffOn {c₂ c₃ σ : ℝ} {ρ : ℝ → ℝ} {s : Set ℝ}
    (hρ : IsPainleveXXXIVOn c₂ c₃ σ ρ s) : ContDiffOn ℝ 2 ρ s := hρ.2.1

/-- Strict positivity of a local Painlevé XXXIV solution on `s`. -/
theorem IsPainleveXXXIVOn.pos {c₂ c₃ σ : ℝ} {ρ : ℝ → ℝ} {s : Set ℝ}
    (hρ : IsPainleveXXXIVOn c₂ c₃ σ ρ s) {τ : ℝ} (hτ : τ ∈ s) : 0 < ρ τ :=
  hρ.2.2.1 τ hτ

/-- Nonvanishing of a local Painlevé XXXIV solution on `s`. -/
theorem IsPainleveXXXIVOn.ne_zero {c₂ c₃ σ : ℝ} {ρ : ℝ → ℝ} {s : Set ℝ}
    (hρ : IsPainleveXXXIVOn c₂ c₃ σ ρ s) {τ : ℝ} (hτ : τ ∈ s) : ρ τ ≠ 0 :=
  (hρ.pos hτ).ne'

/-- Pointwise differential equation satisfied by a local Painlevé XXXIV solution at `τ ∈ s`. -/
theorem IsPainleveXXXIVOn.eq {c₂ c₃ σ : ℝ} {ρ : ℝ → ℝ} {s : Set ℝ}
    (hρ : IsPainleveXXXIVOn c₂ c₃ σ ρ s) {τ : ℝ} (hτ : τ ∈ s) :
    deriv (deriv ρ) τ =
      (deriv ρ τ) ^ 2 / (2 * ρ τ) - 2 * c₃ * (ρ τ) ^ 2 - 2 * c₂ * τ * ρ τ +
        2 * σ / ρ τ :=
  hρ.2.2.2 τ hτ

/-- Continuity of a local Painlevé XXXIV solution on `s`. -/
theorem IsPainleveXXXIVOn.continuousOn {c₂ c₃ σ : ℝ} {ρ : ℝ → ℝ} {s : Set ℝ}
    (hρ : IsPainleveXXXIVOn c₂ c₃ σ ρ s) : ContinuousOn ρ s :=
  hρ.contDiffOn.continuousOn

/-- Pointwise differentiability of a local Painlevé XXXIV solution at every point of `s`. -/
theorem IsPainleveXXXIVOn.differentiableAt {c₂ c₃ σ : ℝ} {ρ : ℝ → ℝ} {s : Set ℝ}
    (hρ : IsPainleveXXXIVOn c₂ c₃ σ ρ s) {τ : ℝ} (hτ : τ ∈ s) :
    DifferentiableAt ℝ ρ τ :=
  (hρ.contDiffOn.contDiffAt (hρ.isOpen.mem_nhds hτ)).differentiableAt (by norm_num)

/-- Pointwise differentiability of `deriv ρ` at every point of `s` for a local Painlevé XXXIV
solution. -/
theorem IsPainleveXXXIVOn.differentiableAt_deriv {c₂ c₃ σ : ℝ} {ρ : ℝ → ℝ} {s : Set ℝ}
    (hρ : IsPainleveXXXIVOn c₂ c₃ σ ρ s) {τ : ℝ} (hτ : τ ∈ s) :
    DifferentiableAt ℝ (deriv ρ) τ :=
  ((hρ.contDiffOn.deriv_of_isOpen hρ.isOpen (by norm_num)).contDiffAt
    (hρ.isOpen.mem_nhds hτ)).differentiableAt one_ne_zero

/-- Restriction of a local Painlevé XXXIV solution to an open subset `s ⊆ t`. -/
theorem IsPainleveXXXIVOn.mono {c₂ c₃ σ : ℝ} {ρ : ℝ → ℝ} {s t : Set ℝ}
    (hρ : IsPainleveXXXIVOn c₂ c₃ σ ρ t) (hst : s ⊆ t) (hs : IsOpen s) :
    IsPainleveXXXIVOn c₂ c₃ σ ρ s :=
  ⟨hs, hρ.contDiffOn.mono hst, fun _ hτ ↦ hρ.pos (hst hτ), fun _ hτ ↦ hρ.eq (hst hτ)⟩

/-- Congruence of `ODE.IsPainleveXXXIVOn` under pointwise equality on `s`. -/
theorem IsPainleveXXXIVOn.congr {c₂ c₃ σ : ℝ} {ρ₁ ρ₂ : ℝ → ℝ} {s : Set ℝ}
    (hρ : IsPainleveXXXIVOn c₂ c₃ σ ρ₁ s) (heq : EqOn ρ₁ ρ₂ s) :
    IsPainleveXXXIVOn c₂ c₃ σ ρ₂ s := by
  refine ⟨hρ.isOpen, hρ.contDiffOn.congr heq.symm,
    fun τ hτ ↦ heq hτ ▸ hρ.pos hτ, fun τ hτ ↦ ?_⟩
  have hnhds : ρ₁ =ᶠ[𝓝 τ] ρ₂ :=
    eventuallyEq_iff_exists_mem.mpr ⟨s, hρ.isOpen.mem_nhds hτ, heq⟩
  rw [← hnhds.deriv.deriv_eq, ← hnhds.deriv_eq, ← heq hτ]
  exact hρ.eq hτ

/-- Predicate asserting that `ρ : ℝ → ℝ` is a strictly positive global $C^2$ solution of
Painlevé XXXIV with parameters `(c₂, c₃, σ)` on $\mathbb{R}$. -/
def IsPainleveXXXIV (c₂ c₃ σ : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 ρ ∧ (∀ τ : ℝ, 0 < ρ τ) ∧
    ∀ τ : ℝ,
      deriv (deriv ρ) τ =
        (deriv ρ τ) ^ 2 / (2 * ρ τ) - 2 * c₃ * (ρ τ) ^ 2 - 2 * c₂ * τ * ρ τ +
          2 * σ / ρ τ

/-- Definitional unfolding of `ODE.IsPainleveXXXIV`. -/
theorem isPainleveXXXIV_def (c₂ c₃ σ : ℝ) (ρ : ℝ → ℝ) :
    IsPainleveXXXIV c₂ c₃ σ ρ =
      (ContDiff ℝ 2 ρ ∧ (∀ τ : ℝ, 0 < ρ τ) ∧
        ∀ τ : ℝ,
          deriv (deriv ρ) τ =
            (deriv ρ τ) ^ 2 / (2 * ρ τ) - 2 * c₃ * (ρ τ) ^ 2 - 2 * c₂ * τ * ρ τ +
              2 * σ / ρ τ) := by
  rfl

/-- Pointwise characterization of `ODE.IsPainleveXXXIV`. -/
@[simp, grind =]
theorem isPainleveXXXIV_iff {c₂ c₃ σ : ℝ} {ρ : ℝ → ℝ} :
    IsPainleveXXXIV c₂ c₃ σ ρ ↔
      ContDiff ℝ 2 ρ ∧ (∀ τ : ℝ, 0 < ρ τ) ∧
        ∀ τ : ℝ,
          deriv (deriv ρ) τ =
            (deriv ρ τ) ^ 2 / (2 * ρ τ) - 2 * c₃ * (ρ τ) ^ 2 - 2 * c₂ * τ * ρ τ +
              2 * σ / ρ τ :=
  Iff.rfl

/-- Equivalence between global Painlevé XXXIV solutions on $\mathbb{R}$ and `IsPainleveXXXIVOn`
on `Set.univ`. -/
theorem isPainleveXXXIV_iff_isPainleveXXXIVOn_univ {c₂ c₃ σ : ℝ} {ρ : ℝ → ℝ} :
    IsPainleveXXXIV c₂ c₃ σ ρ ↔ IsPainleveXXXIVOn c₂ c₃ σ ρ univ := by
  simp [contDiffOn_univ]

/-- Restriction of a global Painlevé XXXIV solution to any open subset `s ⊆ ℝ`. -/
theorem IsPainleveXXXIV.on {c₂ c₃ σ : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsPainleveXXXIV c₂ c₃ σ ρ) {s : Set ℝ} (hs : IsOpen s) :
    IsPainleveXXXIVOn c₂ c₃ σ ρ s :=
  (isPainleveXXXIV_iff_isPainleveXXXIVOn_univ.mp hρ).mono (subset_univ _) hs

end PainleveXXXIV

/-! ### 2. Gambier–Miura Transformation from Painlevé II to Painlevé XXXIV -/

section MiuraTransformation

/-- The Gambier–Miura differential transformation mapping a differentiable profile `w : ℝ → ℝ`
to `z ↦ deriv w z + (w z) ^ 2 + (1 / 2) * z`. -/
noncomputable def painleveXXXIVOfPII (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv w z + (w z) ^ 2 + (1 / 2) * z

/-- Function-level unfolding of `ODE.painleveXXXIVOfPII`. -/
theorem painleveXXXIVOfPII_def (w : ℝ → ℝ) :
    painleveXXXIVOfPII w = fun z ↦ deriv w z + (w z) ^ 2 + (1 / 2) * z := by
  rfl

/-- Pointwise evaluation of `ODE.painleveXXXIVOfPII`. -/
@[simp, grind =]
theorem painleveXXXIVOfPII_apply (w : ℝ → ℝ) (z : ℝ) :
    painleveXXXIVOfPII w z = deriv w z + (w z) ^ 2 + (1 / 2) * z := by
  rfl

/-- **Gambier–Miura theorem ($P_{\mathrm{II}}(\alpha) \to P_{\mathrm{XXXIV}}$).** If `w` is a
local solution of Painlevé II with parameter `α` on an open set `s ⊆ ℝ` and
`0 < painleveXXXIVOfPII w z` for all `z ∈ s`, then `painleveXXXIVOfPII w` solves
$P_{\mathrm{XXXIV}}(\frac{1}{2}, -1, -\frac{1}{4}(\alpha + \frac{1}{2})^2)$ on `s`. -/
theorem IsPainleveIIOn.isPainleveXXXIVOn {w : ℝ → ℝ} {α : ℝ} {s : Set ℝ}
    (hw : IsPainleveIIOn w α s) (hpos : ∀ z ∈ s, 0 < painleveXXXIVOfPII w z) :
    IsPainleveXXXIVOn (1 / 2) (-1) (-(1 / 4) * (α + 1 / 2) ^ 2)
      (painleveXXXIVOfPII w) s := by
  let ρ := painleveXXXIVOfPII w
  have hw3 : ContDiffOn ℝ (3 : ℕ) w s := hw.contDiffOn_nat 3
  have hdw : ContDiffOn ℝ 2 (deriv w) s := hw3.deriv_of_isOpen hw.isOpen (by norm_num)
  have hcd : ContDiffOn ℝ 2 ρ s := by
    dsimp only [ρ]
    rw [painleveXXXIVOfPII_def]
    exact (hdw.add (hw.contDiffOn.pow 2)).add (contDiffOn_const.mul contDiffOn_id)
  refine ⟨hw.isOpen, hcd, hpos, fun z hz ↦ ?_⟩
  have hρ1 : ∀ x ∈ s, HasDerivAt ρ (2 * w x * ρ x + (α + 1 / 2)) x := by
    intro x hx
    have hdx : HasDerivAt w (deriv w x) x := (hw.differentiableAt hx).hasDerivAt
    have hd2x : HasDerivAt (deriv w) (deriv (deriv w) x) x :=
      (hw.differentiableAt_deriv hx).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t) (1 / 2) x := by
      simpa using (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
    refine ((hd2x.add (hdx.pow 2)).add hlin).congr_deriv ?_
    dsimp only [ρ]
    rw [hw.deriv_deriv_eq hx, painleveXXXIVOfPII_apply]
    ring
  have hev : deriv ρ =ᶠ[𝓝 z] fun x ↦ 2 * w x * ρ x + (α + 1 / 2) := by
    filter_upwards [hw.isOpen.mem_nhds hz] with x hx
    exact (hρ1 x hx).deriv
  have hρ_diff : DifferentiableAt ℝ ρ z := (hρ1 z hz).differentiableAt
  have hρ2 : HasDerivAt (deriv ρ) (2 * deriv w z * ρ z + 2 * w z * deriv ρ z) z := by
    have hprod := (((hw.differentiableAt hz).hasDerivAt.const_mul 2).mul
      hρ_diff.hasDerivAt).add_const (α + 1 / 2)
    refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
    ring
  have hρ_ne : ρ z ≠ 0 := (hpos z hz).ne'
  have h1 : deriv ρ z = 2 * w z * ρ z + (α + 1 / 2) := (hρ1 z hz).deriv
  have hdw_eq : deriv w z = ρ z - w z ^ 2 - (1 / 2) * z := by
    linarith [painleveXXXIVOfPII_apply w z]
  have hw_eq : 2 * w z * ρ z = deriv ρ z - (α + 1 / 2) := by linarith
  have hpoly : 2 * ρ z * deriv (deriv ρ) z =
      deriv ρ z ^ 2 + 4 * ρ z ^ 3 - 2 * z * ρ z ^ 2 - (α + 1 / 2) ^ 2 := by
    rw [hρ2.deriv, hdw_eq]
    calc 2 * ρ z * (2 * (ρ z - w z ^ 2 - 1 / 2 * z) * ρ z + 2 * w z * deriv ρ z)
        = 4 * ρ z ^ 3 - 2 * z * ρ z ^ 2 - (2 * w z * ρ z) ^ 2 +
            2 * (2 * w z * ρ z) * deriv ρ z := by ring
      _ = 4 * ρ z ^ 3 - 2 * z * ρ z ^ 2 - (deriv ρ z - (α + 1 / 2)) ^ 2 +
            2 * (deriv ρ z - (α + 1 / 2)) * deriv ρ z := by rw [hw_eq]
      _ = deriv ρ z ^ 2 + 4 * ρ z ^ 3 - 2 * z * ρ z ^ 2 - (α + 1 / 2) ^ 2 := by ring
  have h2ρ_ne : 2 * ρ z ≠ 0 := mul_ne_zero two_ne_zero hρ_ne
  calc deriv (deriv ρ) z
      = (2 * ρ z * deriv (deriv ρ) z) / (2 * ρ z) :=
        (mul_div_cancel_left₀ _ h2ρ_ne).symm
    _ = (deriv ρ z ^ 2 + 4 * ρ z ^ 3 - 2 * z * ρ z ^ 2 - (α + 1 / 2) ^ 2) / (2 * ρ z) := by
        rw [hpoly]
    _ = (deriv ρ z) ^ 2 / (2 * ρ z) - 2 * (-1) * (ρ z) ^ 2 - 2 * (1 / 2) * z * ρ z +
          2 * (-(1 / 4) * (α + 1 / 2) ^ 2) / ρ z := by
        field_simp [hρ_ne]
        ring

end MiuraTransformation

/-! ### 3. Airy–Riccati Reduction to Painlevé II and Scaled Airy Solution Basis -/

section AiryRiccatiBasis

private lemma contDiffOn_three_of_isHillLinearSolOn_half {s : Set ℝ} {Φ : ℝ → ℝ}
    (hs : IsOpen s) (hΦ : IsHillLinearSolOn (fun z ↦ z / 2) Φ s) :
    ContDiffOn ℝ 3 Φ s := by
  have hdΦ : DifferentiableOn ℝ Φ s := fun z hz ↦ (hΦ z hz).1.differentiableWithinAt
  have hdΦ' : DifferentiableOn ℝ (deriv Φ) s :=
    fun z hz ↦ (hΦ z hz).2.1.differentiableWithinAt
  have hc0' : ContDiffOn ℝ 0 (deriv Φ) s := contDiffOn_zero.mpr hdΦ'.continuousOn
  have hc1 : ContDiffOn ℝ 1 Φ s :=
    (contDiffOn_succ_iff_deriv_of_isOpen hs).mpr ⟨hdΦ, by simp, hc0'⟩
  have hc1'' : ContDiffOn ℝ 1 (deriv (deriv Φ)) s :=
    (((contDiffOn_id.div_const 2).neg).mul hc1).congr fun z hz ↦ hΦ.deriv_deriv_eq hz
  have hc2' : ContDiffOn ℝ 2 (deriv Φ) s :=
    (contDiffOn_succ_iff_deriv_of_isOpen hs).mpr ⟨hdΦ', by simp, hc1''⟩
  exact (contDiffOn_succ_iff_deriv_of_isOpen hs).mpr ⟨hdΦ, by simp, hc2'⟩

/-- **Logarithmic-derivative Airy–Riccati reduction to Painlevé II.** If `Φ` is a nonvanishing
solution of the scaled Airy equation $\Phi''(z) + \frac{z}{2} \Phi(z) = 0$ on an open set
`s ⊆ ℝ`, then $w(z) = -\Phi'(z) / \Phi(z)$ solves $P_{\mathrm{II}}(\frac{1}{2})$ on `s` and its
Gambier–Miura image is `painleveXXXIVOfPII w z = 2 * (deriv Φ z / Φ z) ^ 2 + z`. -/
theorem isPainleveIIOn_neg_deriv_div_of_isHillLinearSolOn {s : Set ℝ} {Φ : ℝ → ℝ}
    (hs : IsOpen s) (hΦ : IsHillLinearSolOn (fun z ↦ z / 2) Φ s)
    (hne : ∀ z ∈ s, Φ z ≠ 0) :
    IsPainleveIIOn (fun z ↦ -(deriv Φ z / Φ z)) (1 / 2) s ∧
      ∀ z ∈ s,
        painleveXXXIVOfPII (fun z ↦ -(deriv Φ z / Φ z)) z =
          2 * (deriv Φ z / Φ z) ^ 2 + z := by
  let w : ℝ → ℝ := fun z ↦ -(deriv Φ z / Φ z)
  have hc3 : ContDiffOn ℝ 3 Φ s := contDiffOn_three_of_isHillLinearSolOn_half hs hΦ
  have hc2 : ContDiffOn ℝ 2 Φ s := hc3.of_le (by norm_num)
  have hc2' : ContDiffOn ℝ 2 (deriv Φ) s := hc3.deriv_of_isOpen hs (by norm_num)
  have hcd_w : ContDiffOn ℝ 2 w s := (hc2'.div hc2 hne).neg
  have hw1 : ∀ x ∈ s, HasDerivAt w ((w x) ^ 2 + (1 / 2) * x) x := by
    intro x hx
    have hdiv := ((hΦ x hx).2.1.hasDerivAt.div (hΦ x hx).1.hasDerivAt (hne x hx)).neg
    refine hdiv.congr_deriv ?_
    rw [hΦ.deriv_deriv_eq hx]
    dsimp only [w]
    field_simp [hne x hx]
    ring
  have hmiura : ∀ z ∈ s, painleveXXXIVOfPII w z = 2 * (deriv Φ z / Φ z) ^ 2 + z := by
    intro z hz
    rw [painleveXXXIVOfPII_apply, (hw1 z hz).deriv]
    dsimp only [w]
    ring
  refine ⟨isPainleveIIOn_iff.mpr ⟨hs, hcd_w, fun z hz ↦ ?_⟩, hmiura⟩
  have hev : deriv w =ᶠ[𝓝 z] fun x ↦ (w x) ^ 2 + (1 / 2) * x := by
    filter_upwards [hs.mem_nhds hz] with x hx
    exact (hw1 x hx).deriv
  have hdw_at : HasDerivAt w ((w z) ^ 2 + (1 / 2) * z) z := hw1 z hz
  have hlin : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x) (1 / 2) z := by
    simpa using (hasDerivAt_id z).const_mul (1 / 2 : ℝ)
  have hw2 : HasDerivAt (deriv w) (2 * w z * ((w z) ^ 2 + (1 / 2) * z) + 1 / 2) z := by
    refine (((hdw_at.pow 2).add hlin).congr_of_eventuallyEq hev).congr_deriv ?_
    ring
  rw [hw2.deriv]
  ring

private lemma isHillLinearSol_airyHalfAi :
    IsHillLinearSol (fun z ↦ z / 2) (airyErmakovAi (1 / 2) 0) := by
  simpa [add_zero, div_eq_mul_inv, mul_comm] using
    isHillLinearSol_airyErmakovAi (by norm_num : (1 / 2 : ℝ) ≠ 0) 0

private lemma isHillLinearSol_airyHalfBi :
    IsHillLinearSol (fun z ↦ z / 2) (airyErmakovBi (1 / 2) 0) := by
  simpa [add_zero, div_eq_mul_inv, mul_comm] using
    isHillLinearSol_airyErmakovBi (by norm_num : (1 / 2 : ℝ) ≠ 0) 0

/-- General real linear combination
`z ↦ a * airyErmakovAi (1 / 2) 0 z + b * airyErmakovBi (1 / 2) 0 z` of the scaled Airy basis
functions for `Ω''(z) + (z / 2) * Ω(z) = 0`. -/
noncomputable def airyErmakovComb (a b z : ℝ) : ℝ :=
  a * airyErmakovAi (1 / 2) 0 z + b * airyErmakovBi (1 / 2) 0 z

/-- Function-level unfolding of `ODE.airyErmakovComb`. -/
theorem airyErmakovComb_def (a b : ℝ) :
    airyErmakovComb a b =
      fun z ↦ a * airyErmakovAi (1 / 2) 0 z + b * airyErmakovBi (1 / 2) 0 z := by rfl

/-- Pointwise evaluation of `ODE.airyErmakovComb`. -/
@[simp, grind =]
theorem airyErmakovComb_apply (a b z : ℝ) :
    airyErmakovComb a b z =
      a * airyErmakovAi (1 / 2) 0 z + b * airyErmakovBi (1 / 2) 0 z := by rfl

/-- Pointwise derivative of `ODE.airyErmakovComb a b` at `z`. -/
theorem hasDerivAt_airyErmakovComb (a b z : ℝ) :
    HasDerivAt (airyErmakovComb a b)
      (a * deriv (airyErmakovAi (1 / 2) 0) z + b * deriv (airyErmakovBi (1 / 2) 0) z) z := by
  rw [airyErmakovComb_def]
  exact ((differentiable_airyErmakovAi (1 / 2) 0 z).hasDerivAt.const_mul a).add
    ((differentiable_airyErmakovBi (1 / 2) 0 z).hasDerivAt.const_mul b)

/-- Explicit `deriv` formula for `ODE.airyErmakovComb a b`. -/
theorem deriv_airyErmakovComb (a b z : ℝ) :
    deriv (airyErmakovComb a b) z =
      a * deriv (airyErmakovAi (1 / 2) 0) z + b * deriv (airyErmakovBi (1 / 2) 0) z :=
  (hasDerivAt_airyErmakovComb a b z).deriv

/-- Every scaled Airy combination `ODE.airyErmakovComb a b` solves `Ω''(z) + (z / 2) * Ω(z) = 0`
globally on `ℝ`. -/
theorem isHillLinearSol_airyErmakovComb (a b : ℝ) :
    IsHillLinearSol (fun z ↦ z / 2) (airyErmakovComb a b) := by
  rw [airyErmakovComb_def]
  exact isHillLinearSol_airyHalfAi.linear_combination isHillLinearSol_airyHalfBi a b

/-- **Local Airy–Ermakov basis uniqueness theorem.** On any open connected nonempty subset
`s ⊆ ℝ`, every solution `Φ` of `IsHillLinearSolOn (fun z ↦ z / 2) Φ s` agrees on `s` with a
unique linear combination `airyErmakovComb a b`. -/
theorem existsUnique_airyErmakovComb_of_isHillLinearSolOn {s : Set ℝ} {Φ : ℝ → ℝ}
    (hs_open : IsOpen s) (hs_conn : IsConnected s)
    (hΦ : IsHillLinearSolOn (fun z ↦ z / 2) Φ s) :
    ∃! c : ℝ × ℝ, ∀ z ∈ s, Φ z = airyErmakovComb c.1 c.2 z := by
  obtain ⟨z₀, hz₀⟩ := hs_conn.nonempty
  set Ai := airyErmakovAi (1 / 2) 0
  set Bi := airyErmakovBi (1 / 2) 0
  set W : ℝ := Ai z₀ * deriv Bi z₀ - deriv Ai z₀ * Bi z₀
  have hW_ne : W ≠ 0 := wronskian_airyErmakovAi_airyErmakovBi_ne_zero (by norm_num) 0 z₀
  set a : ℝ := (Φ z₀ * deriv Bi z₀ - deriv Φ z₀ * Bi z₀) / W
  set b : ℝ := (Ai z₀ * deriv Φ z₀ - deriv Ai z₀ * Φ z₀) / W
  refine ⟨(a, b), fun z hz ↦ ?_, ?_⟩
  · have hW_z : Ai z * deriv Bi z - deriv Ai z * Bi z = W :=
      (wronskian_airyErmakovAi_airyErmakovBi (1 / 2) 0 z).trans
        (wronskian_airyErmakovAi_airyErmakovBi (1 / 2) 0 z₀).symm
    have hW_ΦBi : Φ z * deriv Bi z - deriv Φ z * Bi z = a * W := by
      rw [wronskian_eq_of_isHillLinearSolOn hs_conn.isPreconnected.ordConnected
        hΦ (isHillLinearSol_airyHalfBi.isHillLinearSolOn s) hz hz₀]
      dsimp only [a]
      exact (div_mul_cancel₀ _ hW_ne).symm
    have hW_AiΦ : Ai z * deriv Φ z - deriv Ai z * Φ z = b * W := by
      rw [wronskian_eq_of_isHillLinearSolOn hs_conn.isPreconnected.ordConnected
        (isHillLinearSol_airyHalfAi.isHillLinearSolOn s) hΦ hz hz₀]
      dsimp only [b]
      exact (div_mul_cancel₀ _ hW_ne).symm
    apply mul_left_cancel₀ hW_ne
    rw [airyErmakovComb_apply]
    change W * Φ z = W * (a * Ai z + b * Bi z)
    calc W * Φ z
        = (Ai z * deriv Bi z - deriv Ai z * Bi z) * Φ z := by rw [hW_z]
      _ = Ai z * (Φ z * deriv Bi z - deriv Φ z * Bi z) +
            Bi z * (Ai z * deriv Φ z - deriv Ai z * Φ z) := by ring
      _ = Ai z * (a * W) + Bi z * (b * W) := by rw [hW_ΦBi, hW_AiΦ]
      _ = W * (a * Ai z + b * Bi z) := by ring
  · rintro ⟨a', b'⟩ h'
    have hev : Φ =ᶠ[𝓝 z₀] airyErmakovComb a' b' :=
      eventuallyEq_iff_exists_mem.mpr ⟨s, hs_open.mem_nhds hz₀, h'⟩
    have hval0 : Φ z₀ = a' * Ai z₀ + b' * Bi z₀ := by
      simpa [airyErmakovComb_apply, Ai, Bi] using h' z₀ hz₀
    have hder0 : deriv Φ z₀ = a' * deriv Ai z₀ + b' * deriv Bi z₀ := by
      rw [hev.deriv_eq, deriv_airyErmakovComb]
    have ha_eq : a' = a := by
      apply mul_left_cancel₀ hW_ne
      calc W * a'
          = (a' * Ai z₀ + b' * Bi z₀) * deriv Bi z₀ -
              (a' * deriv Ai z₀ + b' * deriv Bi z₀) * Bi z₀ := by
                dsimp only [W]; ring
        _ = Φ z₀ * deriv Bi z₀ - deriv Φ z₀ * Bi z₀ := by rw [← hval0, ← hder0]
        _ = W * a := by dsimp only [a]; exact (mul_div_cancel₀ _ hW_ne).symm
    have hb_eq : b' = b := by
      apply mul_left_cancel₀ hW_ne
      calc W * b'
          = Ai z₀ * (a' * deriv Ai z₀ + b' * deriv Bi z₀) -
              deriv Ai z₀ * (a' * Ai z₀ + b' * Bi z₀) := by
                dsimp only [W]; ring
        _ = Ai z₀ * deriv Φ z₀ - deriv Ai z₀ * Φ z₀ := by rw [← hval0, ← hder0]
        _ = W * b := by dsimp only [b]; exact (mul_div_cancel₀ _ hW_ne).symm
    exact Prod.ext ha_eq hb_eq

/-- **Global Airy–Ermakov basis uniqueness theorem.** Every global solution `Φ` of
`IsHillLinearSol (fun z ↦ z / 2) Φ` on `ℝ` agrees everywhere with a unique linear combination
`airyErmakovComb a b`. -/
theorem existsUnique_airyErmakovComb_of_isHillLinearSol {Φ : ℝ → ℝ}
    (hΦ : IsHillLinearSol (fun z ↦ z / 2) Φ) :
    ∃! c : ℝ × ℝ, ∀ z : ℝ, Φ z = airyErmakovComb c.1 c.2 z := by
  simpa using existsUnique_airyErmakovComb_of_isHillLinearSolOn
    isOpen_univ isConnected_univ (hΦ.isHillLinearSolOn Set.univ)

end AiryRiccatiBasis

/-! ### 4. Positivity of the Decaying Airy Mode and Painlevé XXXIV Witnesses -/

section PositivityAndWitnesses

/-- Strict positivity of `airyErmakovAi (1 / 2) 0` on `(-∞, 0]`:
`0 < airyErmakovAi (1 / 2) 0 z` for `z ≤ 0`. -/
theorem airyErmakovAi_pos_of_nonneg {z : ℝ} (hz : z ≤ 0) :
    0 < airyErmakovAi (1 / 2) 0 z := by
  rw [airyErmakovAi_apply, zero_div, add_zero]
  exact Real.airyAi_pos_of_nonneg
    (mul_nonneg_of_nonpos_of_nonpos (airyErmakovScale_neg (by norm_num)).le hz)

private lemma deriv_airyAi_sq_sub_mul_airyAi_sq_pos {x : ℝ} (hx : 0 ≤ x) :
    0 < (deriv Real.airyAi x) ^ 2 - x * (Real.airyAi x) ^ 2 := by
  obtain ⟨_, hAi'⟩ := contDiff_infty_iff_deriv.mp Real.contDiff_airyAi
  have hdAi' : Differentiable ℝ (deriv Real.airyAi) := (contDiff_infty_iff_deriv.mp hAi').1
  let F : ℝ → ℝ := fun t ↦ (deriv Real.airyAi t) ^ 2 - t * (Real.airyAi t) ^ 2
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (-(Real.airyAi t) ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun u ↦ (deriv Real.airyAi u) ^ 2)
        (2 * deriv Real.airyAi t * (t * Real.airyAi t)) t := by
      refine ((hdAi' t).hasDerivAt.pow 2).congr_deriv ?_
      rw [Real.deriv_deriv_airyAi t]
      ring
    have h2 : HasDerivAt (fun u ↦ u * (Real.airyAi u) ^ 2)
        ((Real.airyAi t) ^ 2 + t * (2 * Real.airyAi t * deriv Real.airyAi t)) t := by
      refine ((hasDerivAt_id t).mul ((Real.differentiable_airyAi t).hasDerivAt.pow 2)).congr_deriv
        ?_
      simp only [Nat.add_one_sub_one, pow_one, id_eq, Pi.pow_apply]
      ring
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hF_diff : Differentiable ℝ F := fun t ↦ (hF_deriv t).differentiableAt
  have hF_anti : StrictAntiOn F (Set.Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) hF_diff.continuous.continuousOn fun t ht ↦ by
      rw [interior_Ici] at ht
      rw [(hF_deriv t).deriv]
      exact neg_lt_zero.mpr (sq_pos_of_pos (Real.airyAi_pos_of_nonneg ht.le))
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    obtain ⟨C, _, hC⟩ := Real.exists_abs_airyAi_le_exp_neg 1 zero_lt_one
    have hterm2_lim : Tendsto (fun t : ℝ ↦ C ^ 2 * (t ^ 1 * Real.exp (-t))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (C ^ 2)
    have hterm2 : Tendsto (fun t : ℝ ↦ t * (Real.airyAi t) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hterm2_lim
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hAi_bound : |Real.airyAi t| ≤ C * Real.exp (-t) := by
        simpa using hC t ht
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht, abs_pow]
      calc t * |Real.airyAi t| ^ 2
          ≤ t * (C * Real.exp (-t)) ^ 2 :=
            mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [abs_nonneg (Real.airyAi t)])
              hAi_bound) ht
        _ = C ^ 2 * (t ^ 1 * Real.exp (-t)) * Real.exp (-t) := by ring
        _ ≤ C ^ 2 * (t ^ 1 * Real.exp (-t)) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = C ^ 2 * (t ^ 1 * Real.exp (-t)) := by ring
    simpa using (Real.tendsto_deriv_airyAi_atTop.pow 2).sub hterm2
  have hlt : F (x + 1) < F x :=
    hF_anti (mem_Ici.mpr hx) (mem_Ici.mpr (by linarith)) (by linarith)
  have hle : 0 ≤ F (x + 1) := by
    refine le_of_tendsto hF_tendsto ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with t ht
    exact hF_anti.antitoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) ht
  exact hle.trans_lt hlt

/-- Strict positivity of the Painlevé XXXIV density
`2 * (deriv (airyErmakovComb 1 0) z / airyErmakovComb 1 0 z) ^ 2 + z` on `(-∞, 0]`. -/
theorem airyErmakovComb_one_zero_rho_pos_of_nonpos {z : ℝ} (hz : z ≤ 0) :
    0 < 2 * (deriv (airyErmakovComb 1 0) z / airyErmakovComb 1 0 z) ^ 2 + z := by
  have hAi_pos : 0 < airyErmakovAi (1 / 2) 0 z := airyErmakovAi_pos_of_nonneg hz
  have hcomb : airyErmakovComb 1 0 z = airyErmakovAi (1 / 2) 0 z := by simp
  have hdcomb : deriv (airyErmakovComb 1 0) z =
      airyErmakovScale (1 / 2) * deriv Real.airyAi (airyErmakovScale (1 / 2) * z) := by
    rw [deriv_airyErmakovComb, one_mul, zero_mul, add_zero, deriv_airyErmakovAi]
    simp
  rw [hcomb, hdcomb, airyErmakovAi_apply, zero_div, add_zero]
  set x : ℝ := airyErmakovScale (1 / 2) * z
  have hx : 0 ≤ x := mul_nonneg_of_nonpos_of_nonpos (airyErmakovScale_neg (by norm_num)).le hz
  have hF : 0 < (deriv Real.airyAi x) ^ 2 - x * (Real.airyAi x) ^ 2 :=
    deriv_airyAi_sq_sub_mul_airyAi_sq_pos hx
  have hAi_ne : Real.airyAi x ≠ 0 := by
    simpa [airyErmakovAi_apply, x] using hAi_pos.ne'
  have hs3 : airyErmakovScale (1 / 2) ^ 3 = -1 / 2 := by simp [neg_div]
  have hid : 2 * (airyErmakovScale (1 / 2) * deriv Real.airyAi x / Real.airyAi x) ^ 2 + z =
      2 * airyErmakovScale (1 / 2) ^ 2 * ((deriv Real.airyAi x) ^ 2 - x * (Real.airyAi x) ^ 2) /
        (Real.airyAi x) ^ 2 := by
    have hzx : -2 * airyErmakovScale (1 / 2) ^ 2 * x = z := by
      calc -2 * airyErmakovScale (1 / 2) ^ 2 * (airyErmakovScale (1 / 2) * z)
          = -2 * airyErmakovScale (1 / 2) ^ 3 * z := by ring
        _ = z := by rw [hs3]; ring
    field_simp [hAi_ne]
    linear_combination (Real.airyAi x) ^ 2 * hzx.symm
  rw [hid]
  have hs_pos : 0 < airyErmakovScale (1 / 2) ^ 2 :=
    sq_pos_of_ne_zero (airyErmakovScale_ne_zero (by norm_num))
  positivity

/-- **Open-domain Airy–Riccati witness for Painlevé II and Painlevé XXXIV.** There exists an
open subset `s ⊆ ℝ` containing `(-∞, 0]` on which `Φ = airyErmakovComb 1 0` is strictly positive,
`w = -Φ' / Φ` solves `IsPainleveIIOn w (1 / 2) s`, and `painleveXXXIVOfPII w` is strictly
positive and solves `IsPainleveXXXIVOn (1 / 2) (-1) (-(1 / 4))` on `s`. -/
theorem exists_pos_airyErmakovComb_one_zero_domain :
    ∃ s : Set ℝ, IsOpen s ∧ Set.Iic 0 ⊆ s ∧
      (∀ z ∈ s, 0 < airyErmakovComb 1 0 z) ∧
      (∀ z ∈ s,
        0 < 2 * (deriv (airyErmakovComb 1 0) z / airyErmakovComb 1 0 z) ^ 2 + z) ∧
      IsPainleveIIOn
        (fun z ↦ -(deriv (airyErmakovComb 1 0) z / airyErmakovComb 1 0 z)) (1 / 2) s ∧
      IsPainleveXXXIVOn (1 / 2) (-1) (-(1 / 4))
        (painleveXXXIVOfPII
          (fun z ↦ -(deriv (airyErmakovComb 1 0) z / airyErmakovComb 1 0 z))) s := by
  let Φ : ℝ → ℝ := airyErmakovComb 1 0
  have hΦ_cont : Continuous Φ := by
    have heq : Φ = airyErmakovAi (1 / 2) 0 := by ext z; simp [Φ]
    rw [heq]
    exact (contDiff_airyErmakovAi (n := 0) (1 / 2) 0).continuous
  have hdΦ_cont : Continuous (deriv Φ) := by
    have heq : deriv Φ = fun z ↦
        airyErmakovScale (1 / 2) * deriv Real.airyAi (airyErmakovScale (1 / 2) * z) := by
      ext z
      rw [deriv_airyErmakovComb, one_mul, zero_mul, add_zero, deriv_airyErmakovAi]
      simp
    rw [heq]
    obtain ⟨_, hAi'⟩ := contDiff_infty_iff_deriv.mp Real.contDiff_airyAi
    exact continuous_const.mul (hAi'.continuous.comp (continuous_const.mul continuous_id))
  have hΦ0 : 0 < Φ 0 := by simpa [Φ] using airyErmakovAi_pos_of_nonneg le_rfl
  have hρ0 : 0 < 2 * (deriv Φ 0 / Φ 0) ^ 2 + 0 :=
    airyErmakovComb_one_zero_rho_pos_of_nonpos le_rfl
  have hΦ_nhds : ∀ᶠ z in 𝓝 (0 : ℝ), 0 < Φ z :=
    hΦ_cont.continuousAt.eventually (lt_mem_nhds hΦ0)
  have hρ_cont : ContinuousAt (fun z ↦ 2 * (deriv Φ z / Φ z) ^ 2 + z) 0 :=
    ((continuousAt_const.mul ((hdΦ_cont.continuousAt.div hΦ_cont.continuousAt
      hΦ0.ne').pow 2)).add continuousAt_id)
  have hρ_nhds : ∀ᶠ z in 𝓝 (0 : ℝ), 0 < 2 * (deriv Φ z / Φ z) ^ 2 + z :=
    hρ_cont.eventually (lt_mem_nhds hρ0)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hΦ_nhds.and hρ_nhds)
  have hΦ_pos : ∀ z ∈ Set.Iio δ, 0 < Φ z := by
    intro z (hz : z < δ)
    rcases le_or_gt z 0 with hz0 | hz0
    · simpa [Φ] using airyErmakovAi_pos_of_nonneg hz0
    · exact (hδ (by simpa [Real.dist_eq, abs_of_pos hz0] using hz)).1
  have hρ_pos : ∀ z ∈ Set.Iio δ, 0 < 2 * (deriv Φ z / Φ z) ^ 2 + z := by
    intro z (hz : z < δ)
    rcases le_or_gt z 0 with hz0 | hz0
    · exact airyErmakovComb_one_zero_rho_pos_of_nonpos hz0
    · exact (hδ (by simpa [Real.dist_eq, abs_of_pos hz0] using hz)).2
  obtain ⟨hPII, hmiura⟩ := isPainleveIIOn_neg_deriv_div_of_isHillLinearSolOn isOpen_Iio
    ((isHillLinearSol_airyErmakovComb 1 0).isHillLinearSolOn (Set.Iio δ))
    fun z hz ↦ (hΦ_pos z hz).ne'
  have hmiura_pos : ∀ z ∈ Set.Iio δ,
      0 < painleveXXXIVOfPII (fun z ↦ -(deriv Φ z / Φ z)) z := fun z hz ↦ by
    rw [hmiura z hz]
    exact hρ_pos z hz
  have hPXXXIV := hPII.isPainleveXXXIVOn hmiura_pos
  rw [show -(1 / 4 : ℝ) * (1 / 2 + 1 / 2) ^ 2 = -(1 / 4) by norm_num] at hPXXXIV
  exact ⟨Set.Iio δ, isOpen_Iio, fun z (hz : z ≤ 0) ↦ hz.trans_lt hδ_pos,
    hΦ_pos, hρ_pos, hPII, hPXXXIV⟩

private lemma deriv_half_id : deriv (fun z : ℝ ↦ z / 2) = fun _ ↦ (1 / 2 : ℝ) := by
  ext z
  simp

/-- **Positive algebraic witness for Painlevé XXXIV:** $\rho(z) = z / 2$ solves
$P_{\mathrm{XXXIV}}(\frac{1}{2}, -1, -\frac{1}{16})$ on $(0, \infty)$. -/
theorem isPainleveXXXIVOn_half_id_Ioi :
    IsPainleveXXXIVOn (1 / 2) (-1) (-(1 / 16)) (fun z ↦ z / 2) (Set.Ioi 0) := by
  refine ⟨isOpen_Ioi, (contDiff_id.div_const 2).contDiffOn,
    fun z (hz : 0 < z) ↦ half_pos hz, fun z (hz : 0 < z) ↦ ?_⟩
  rw [deriv_half_id, deriv_const']
  field_simp [hz.ne']
  ring

/-- **Negative algebraic witness for Painlevé XXXIV:** $\rho(z) = z / 2$ fails
$P_{\mathrm{XXXIV}}(-\frac{1}{2}, -1, \sigma)$ on $(0, \infty)$ for every $\sigma \in \mathbb{R}$.
-/
theorem not_isPainleveXXXIVOn_neg_half_half_id_Ioi :
    ∀ σ : ℝ, ¬ IsPainleveXXXIVOn (-1 / 2) (-1) σ (fun z ↦ z / 2) (Set.Ioi 0) := by
  intro σ h
  have h1 := h.eq (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
  have h2 := h.eq (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
  rw [deriv_half_id, deriv_const'] at h1 h2
  norm_num at h1 h2
  linarith

end PositivityAndWitnesses

end ODE
