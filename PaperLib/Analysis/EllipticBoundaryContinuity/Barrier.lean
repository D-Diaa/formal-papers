module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import TauCeti.Analysis.PDE.Perron.Regular

import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Elliptic Barriers, Harmonic Bridges, and Zaremba's Punctured-Ball Dichotomy

This module develops classical differential barriers (`TauCeti.PDE.IsEllipticBarrier`) and strong
differential barriers (`TauCeti.PDE.IsStrongEllipticBarrier`) for second-order linear operators in
non-divergence form `ℒ_{a,b,0}` on `ℝⁿ`, establishes their domain monotonicity, conic combination
stability, and concave increasing post-composition stability, connects Laplacian differential
barriers to continuous superharmonic Perron barriers (`TauCeti.IsBarrier`), constructs the explicit
smooth quadratic ball barrier (`TauCeti.PDE.ballQuadraticBarrier`), and proves Zaremba's sharp
dimensional dichotomy characterizing boundary regularity of the punctured ball
`B_R(x₀) \ {x₀}` at `x₀` by `n ≤ 1`.

## Main declarations

* `TauCeti.PDE.IsEllipticBarrier`: classical `C²(Ω) ∩ C⁰(closure Ω)` differential barrier at `ξ`
  relative to `Ω` satisfying `w(ξ) = 0`, `w > 0` on `closure Ω \ {ξ}`, and `ℒ_{a,b,0} w ≤ 0` on
  `Ω`.
* `TauCeti.PDE.IsStrongEllipticBarrier`: strong differential barrier satisfying the uniform strict
  supersolution bound `ℒ_{a,b,0} w ≤ -1` on `Ω`.
* `TauCeti.PDE.IsEllipticBarrier.smul_add_smul`,
  `TauCeti.PDE.IsStrongEllipticBarrier.smul_add_smul_of_isEllipticBarrier`,
  `TauCeti.PDE.isStrongEllipticBarrier_inv_smul_of_le_neg`: conic stability and strong
  normalization of elliptic barriers.
* `TauCeti.PDE.IsEllipticBarrier.comp_of_concave`: concave increasing `C²((0, ∞)) ∩ C⁰([0, ∞))`
  post-composition stability of elliptic barriers under nonnegative principal quadratic form.
* `TauCeti.PDE.IsEllipticBarrier.isBarrier`: every classical Laplacian barrier on an open set `Ω`
  is a continuous superharmonic Perron barrier (`TauCeti.IsBarrier Ω ξ w`).
* `TauCeti.PDE.ballQuadraticBarrier`, `TauCeti.PDE.isStrongEllipticBarrier_ballQuadraticBarrier`:
  explicit quadratic polynomial strong barrier on `Metric.ball x₀ R` at `ξ ∈ Metric.sphere x₀ R`
  with exact Laplacian `-1` and quadratic lower bound `(2 n)⁻¹ ‖x - ξ‖²` on
  `Metric.closedBall x₀ R`.
* `TauCeti.PDE.exists_isBarrier_punctured_ball_iff`,
  `TauCeti.PDE.not_exists_harmonicOnNhd_punctured_ball_eqOn_dist`: Zaremba's punctured-ball
  regularity dichotomy (`∃ w, IsBarrier (B_R(x₀) \ {x₀}) x₀ w ↔ n ≤ 1`) and non-existence of a
  classical harmonic Dirichlet solution for boundary datum `dist · x₀` when `2 ≤ n`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian Matrix Metric Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### Classical elliptic and strong elliptic barriers -/

section Definitions

variable {n : ℕ}

/-- A function `w : ℝⁿ → ℝ` is an **elliptic barrier** at `ξ` relative to `Ω` for `(a, b)` if `w`
is `C²` on `Ω`, continuous on `closure Ω`, vanishes at `ξ`, is strictly positive on
`closure Ω \ {ξ}`, and satisfies `nonDivergenceOp a b 0 w x ≤ 0` on `Ω`. -/
def IsEllipticBarrier (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 w Ω ∧ ContinuousOn w (closure Ω) ∧ w ξ = 0 ∧
    (∀ x ∈ closure Ω, x ≠ ξ → 0 < w x) ∧ ∀ x ∈ Ω, nonDivergenceOp a b 0 w x ≤ 0

/-- A function `w : ℝⁿ → ℝ` is a **strong elliptic barrier** at `ξ` relative to `Ω` for `(a, b)`
if `w` is `C²` on `Ω`, continuous on `closure Ω`, vanishes at `ξ`, is strictly positive on
`closure Ω \ {ξ}`, and satisfies `nonDivergenceOp a b 0 w x ≤ -1` on `Ω`. -/
def IsStrongEllipticBarrier (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 w Ω ∧ ContinuousOn w (closure Ω) ∧ w ξ = 0 ∧
    (∀ x ∈ closure Ω, x ≠ ξ → 0 < w x) ∧ ∀ x ∈ Ω, nonDivergenceOp a b 0 w x ≤ -1

/-- Unfolding equation for `TauCeti.PDE.IsEllipticBarrier`. -/
theorem isEllipticBarrier_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsEllipticBarrier Ω a b ξ w =
      (ContDiffOn ℝ 2 w Ω ∧ ContinuousOn w (closure Ω) ∧ w ξ = 0 ∧
        (∀ x ∈ closure Ω, x ≠ ξ → 0 < w x) ∧ ∀ x ∈ Ω, nonDivergenceOp a b 0 w x ≤ 0) := by
  rfl

/-- Unfolding equation for `TauCeti.PDE.IsStrongEllipticBarrier`. -/
theorem isStrongEllipticBarrier_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStrongEllipticBarrier Ω a b ξ w =
      (ContDiffOn ℝ 2 w Ω ∧ ContinuousOn w (closure Ω) ∧ w ξ = 0 ∧
        (∀ x ∈ closure Ω, x ≠ ξ → 0 < w x) ∧ ∀ x ∈ Ω, nonDivergenceOp a b 0 w x ≤ -1) := by
  rfl

/-- Characterization of `TauCeti.PDE.IsEllipticBarrier` as a conjunction of regularity,
positivity, and supersolution conditions. -/
@[simp, grind =]
theorem isEllipticBarrier_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ξ : EuclideanSpace ℝ (Fin n)} {w : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsEllipticBarrier Ω a b ξ w ↔
      ContDiffOn ℝ 2 w Ω ∧ ContinuousOn w (closure Ω) ∧ w ξ = 0 ∧
        (∀ x ∈ closure Ω, x ≠ ξ → 0 < w x) ∧ ∀ x ∈ Ω, nonDivergenceOp a b 0 w x ≤ 0 :=
  Iff.rfl

/-- Characterization of `TauCeti.PDE.IsStrongEllipticBarrier` as a conjunction of regularity,
positivity, and uniform strict supersolution conditions. -/
@[simp, grind =]
theorem isStrongEllipticBarrier_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ξ : EuclideanSpace ℝ (Fin n)} {w : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStrongEllipticBarrier Ω a b ξ w ↔
      ContDiffOn ℝ 2 w Ω ∧ ContinuousOn w (closure Ω) ∧ w ξ = 0 ∧
        (∀ x ∈ closure Ω, x ≠ ξ → 0 < w x) ∧ ∀ x ∈ Ω, nonDivergenceOp a b 0 w x ≤ -1 :=
  Iff.rfl

end Definitions

/-! ### Projections, monotonicity, conic stability, and strong normalization -/

section BarrierAlgebra

variable {n : ℕ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))}
  {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {ξ : EuclideanSpace ℝ (Fin n)} {w w₁ w₂ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- An elliptic barrier on `Ω` is `C²` on `Ω`. -/
theorem IsEllipticBarrier.contDiffOn (hw : IsEllipticBarrier Ω a b ξ w) :
    ContDiffOn ℝ 2 w Ω :=
  hw.1

/-- An elliptic barrier on `Ω` is continuous on `closure Ω`. -/
theorem IsEllipticBarrier.continuousOn (hw : IsEllipticBarrier Ω a b ξ w) :
    ContinuousOn w (closure Ω) :=
  hw.2.1

/-- An elliptic barrier vanishes at its base point `ξ`. -/
theorem IsEllipticBarrier.apply_self (hw : IsEllipticBarrier Ω a b ξ w) :
    w ξ = 0 :=
  hw.2.2.1

/-- An elliptic barrier is strictly positive on `closure Ω` away from `ξ`. -/
theorem IsEllipticBarrier.pos (hw : IsEllipticBarrier Ω a b ξ w) :
    ∀ x ∈ closure Ω, x ≠ ξ → 0 < w x :=
  hw.2.2.2.1

/-- An elliptic barrier is nonnegative throughout `closure Ω`. -/
theorem IsEllipticBarrier.nonneg (hw : IsEllipticBarrier Ω a b ξ w) :
    ∀ x ∈ closure Ω, 0 ≤ w x := fun x hx ↦ by
  rcases eq_or_ne x ξ with rfl | hne
  · exact hw.apply_self.ge
  · exact (hw.pos x hx hne).le

/-- An elliptic barrier is a classical supersolution `ℒ_{a,b,0} w ≤ 0` on `Ω`. -/
theorem IsEllipticBarrier.nonDivergenceOp_nonpos (hw : IsEllipticBarrier Ω a b ξ w) :
    ∀ x ∈ Ω, nonDivergenceOp a b 0 w x ≤ 0 :=
  hw.2.2.2.2

/-- Every strong elliptic barrier is an elliptic barrier. -/
theorem IsStrongEllipticBarrier.isEllipticBarrier (hw : IsStrongEllipticBarrier Ω a b ξ w) :
    IsEllipticBarrier Ω a b ξ w :=
  ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, fun x hx ↦ (hw.2.2.2.2 x hx).trans (by norm_num)⟩

/-- A strong elliptic barrier on `Ω` is `C²` on `Ω`. -/
theorem IsStrongEllipticBarrier.contDiffOn (hw : IsStrongEllipticBarrier Ω a b ξ w) :
    ContDiffOn ℝ 2 w Ω :=
  hw.1

/-- A strong elliptic barrier on `Ω` is continuous on `closure Ω`. -/
theorem IsStrongEllipticBarrier.continuousOn (hw : IsStrongEllipticBarrier Ω a b ξ w) :
    ContinuousOn w (closure Ω) :=
  hw.2.1

/-- A strong elliptic barrier vanishes at its base point `ξ`. -/
theorem IsStrongEllipticBarrier.apply_self (hw : IsStrongEllipticBarrier Ω a b ξ w) :
    w ξ = 0 :=
  hw.2.2.1

/-- A strong elliptic barrier is strictly positive on `closure Ω` away from `ξ`. -/
theorem IsStrongEllipticBarrier.pos (hw : IsStrongEllipticBarrier Ω a b ξ w) :
    ∀ x ∈ closure Ω, x ≠ ξ → 0 < w x :=
  hw.2.2.2.1

/-- A strong elliptic barrier is nonnegative throughout `closure Ω`. -/
theorem IsStrongEllipticBarrier.nonneg (hw : IsStrongEllipticBarrier Ω a b ξ w) :
    ∀ x ∈ closure Ω, 0 ≤ w x :=
  hw.isEllipticBarrier.nonneg

/-- A strong elliptic barrier satisfies `ℒ_{a,b,0} w ≤ -1` on `Ω`. -/
theorem IsStrongEllipticBarrier.nonDivergenceOp_le_neg_one
    (hw : IsStrongEllipticBarrier Ω a b ξ w) :
    ∀ x ∈ Ω, nonDivergenceOp a b 0 w x ≤ -1 :=
  hw.2.2.2.2

/-- Restriction of an elliptic barrier to a smaller domain `Ω' ⊆ Ω`. -/
theorem IsEllipticBarrier.mono (hw : IsEllipticBarrier Ω a b ξ w) (hsub : Ω' ⊆ Ω) :
    IsEllipticBarrier Ω' a b ξ w :=
  ⟨hw.contDiffOn.mono hsub, hw.continuousOn.mono (closure_mono hsub), hw.apply_self,
    fun x hx ↦ hw.pos x (closure_mono hsub hx),
    fun x hx ↦ hw.nonDivergenceOp_nonpos x (hsub hx)⟩

/-- Restriction of a strong elliptic barrier to a smaller domain `Ω' ⊆ Ω`. -/
theorem IsStrongEllipticBarrier.mono (hw : IsStrongEllipticBarrier Ω a b ξ w) (hsub : Ω' ⊆ Ω) :
    IsStrongEllipticBarrier Ω' a b ξ w :=
  ⟨hw.contDiffOn.mono hsub, hw.continuousOn.mono (closure_mono hsub), hw.apply_self,
    fun x hx ↦ hw.pos x (closure_mono hsub hx),
    fun x hx ↦ hw.nonDivergenceOp_le_neg_one x (hsub hx)⟩

/-- Positive scalar multiples preserve elliptic barriers. -/
theorem IsEllipticBarrier.const_smul (hw : IsEllipticBarrier Ω a b ξ w) {r : ℝ} (hr : 0 < r) :
    IsEllipticBarrier Ω a b ξ (r • w) := by
  refine ⟨hw.contDiffOn.const_smul r, hw.continuousOn.const_smul r, ?_, fun x hx hne ↦ ?_,
    fun x hx ↦ ?_⟩
  · simp [hw.apply_self]
  · exact mul_pos hr (hw.pos x hx hne)
  · rw [nonDivergenceOp_smul]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (hw.nonDivergenceOp_nonpos x hx)

/-- Scalar multiples with factor `1 ≤ r` preserve strong elliptic barriers. -/
theorem IsStrongEllipticBarrier.const_smul (hw : IsStrongEllipticBarrier Ω a b ξ w) {r : ℝ}
    (hr : 1 ≤ r) : IsStrongEllipticBarrier Ω a b ξ (r • w) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  refine ⟨hw.contDiffOn.const_smul r, hw.continuousOn.const_smul r, ?_, fun x hx hne ↦ ?_,
    fun x hx ↦ ?_⟩
  · simp [hw.apply_self]
  · exact mul_pos hr0 (hw.pos x hx hne)
  · rw [nonDivergenceOp_smul]
    have hle := hw.nonDivergenceOp_le_neg_one x hx
    nlinarith

/-- Strong normalization: if `w ∈ C²(Ω) ∩ C⁰(closure Ω)` vanishes at `ξ`, is strictly positive on
`closure Ω \ {ξ}`, and satisfies `ℒ_{a,b,0} w ≤ -η` on `Ω` for `η > 0`, then `η⁻¹ • w` is a
strong elliptic barrier. -/
theorem isStrongEllipticBarrier_inv_smul_of_le_neg {η : ℝ} (hη : 0 < η)
    (hw_c2 : ContDiffOn ℝ 2 w Ω) (hw_cont : ContinuousOn w (closure Ω))
    (hw_self : w ξ = 0) (hw_pos : ∀ x ∈ closure Ω, x ≠ ξ → 0 < w x)
    (hw_op : ∀ x ∈ Ω, nonDivergenceOp a b 0 w x ≤ -η) :
    IsStrongEllipticBarrier Ω a b ξ (η⁻¹ • w) := by
  have hinv : 0 < η⁻¹ := inv_pos.mpr hη
  refine ⟨hw_c2.const_smul η⁻¹, hw_cont.const_smul η⁻¹, ?_, fun x hx hne ↦ ?_, fun x hx ↦ ?_⟩
  · simp [hw_self]
  · exact mul_pos hinv (hw_pos x hx hne)
  · rw [nonDivergenceOp_smul]
    calc η⁻¹ * nonDivergenceOp a b 0 w x ≤ η⁻¹ * (-η) :=
          mul_le_mul_of_nonneg_left (hw_op x hx) hinv.le
      _ = -1 := by rw [mul_neg, inv_mul_cancel₀ hη.ne']

/-- Conic combination stability of elliptic barriers on an open set `Ω`. -/
theorem IsEllipticBarrier.smul_add_smul (hΩ : IsOpen Ω)
    (hw₁ : IsEllipticBarrier Ω a b ξ w₁) (hw₂ : IsEllipticBarrier Ω a b ξ w₂)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β) :
    IsEllipticBarrier Ω a b ξ (α • w₁ + β • w₂) := by
  refine ⟨(hw₁.contDiffOn.const_smul α).add (hw₂.contDiffOn.const_smul β),
    (hw₁.continuousOn.const_smul α).add (hw₂.continuousOn.const_smul β), ?_,
    fun x hx hne ↦ ?_, fun x hx ↦ ?_⟩
  · simp [hw₁.apply_self, hw₂.apply_self]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hp₁ := hw₁.pos x hx hne
    have hp₂ := hw₂.pos x hx hne
    rcases hα.eq_or_lt with rfl | hα_pos
    · rw [zero_add] at hαβ
      linarith [mul_pos hαβ hp₂]
    · exact add_pos_of_pos_of_nonneg (mul_pos hα_pos hp₁) (mul_nonneg hβ hp₂.le)
  · have hc₁ : ContDiffAt ℝ 2 (α • w₁) x :=
      (hw₁.contDiffOn.const_smul α).contDiffAt (hΩ.mem_nhds hx)
    have hc₂ : ContDiffAt ℝ 2 (β • w₂) x :=
      (hw₂.contDiffOn.const_smul β).contDiffAt (hΩ.mem_nhds hx)
    rw [nonDivergenceOp_add a b 0 hc₁ hc₂, nonDivergenceOp_smul, nonDivergenceOp_smul]
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hα (hw₁.nonDivergenceOp_nonpos x hx))
      (mul_nonpos_of_nonneg_of_nonpos hβ (hw₂.nonDivergenceOp_nonpos x hx))

/-- Adding a nonnegative multiple of an elliptic barrier to a `≥ 1` multiple of a strong elliptic
barrier on an open set `Ω` yields a strong elliptic barrier. -/
theorem IsStrongEllipticBarrier.smul_add_smul_of_isEllipticBarrier (hΩ : IsOpen Ω)
    (hw₁ : IsStrongEllipticBarrier Ω a b ξ w₁) (hw₂ : IsEllipticBarrier Ω a b ξ w₂)
    {α β : ℝ} (hα : 1 ≤ α) (hβ : 0 ≤ β) :
    IsStrongEllipticBarrier Ω a b ξ (α • w₁ + β • w₂) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have he := hw₁.isEllipticBarrier.smul_add_smul hΩ hw₂ hα0.le hβ (by linarith)
  refine ⟨he.contDiffOn, he.continuousOn, he.apply_self, he.pos, fun x hx ↦ ?_⟩
  have hc₁ : ContDiffAt ℝ 2 (α • w₁) x :=
    (hw₁.contDiffOn.const_smul α).contDiffAt (hΩ.mem_nhds hx)
  have hc₂ : ContDiffAt ℝ 2 (β • w₂) x :=
    (hw₂.contDiffOn.const_smul β).contDiffAt (hΩ.mem_nhds hx)
  rw [nonDivergenceOp_add a b 0 hc₁ hc₂, nonDivergenceOp_smul, nonDivergenceOp_smul]
  have h₁ : α * nonDivergenceOp a b 0 w₁ x ≤ -1 := by
    have := hw₁.nonDivergenceOp_le_neg_one x hx
    nlinarith
  have h₂ : β * nonDivergenceOp a b 0 w₂ x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hβ (hw₂.nonDivergenceOp_nonpos x hx)
  linarith

/-! ### Concave increasing post-composition of elliptic barriers -/

/-- Post-composing an elliptic barrier `w` on an open set `Ω` (`ξ ∉ Ω`) with a concave increasing
profile `φ ∈ C⁰([0, ∞)) ∩ C²((0, ∞))` satisfying `φ(0) = 0` and `φ > 0` on `(0, ∞)` preserves the
elliptic barrier property whenever `a` has nonnegative quadratic form on `Ω`. -/
theorem IsEllipticBarrier.comp_of_concave (hΩ : IsOpen Ω) (hξ : ξ ∉ Ω)
    (ha : ∀ x ∈ Ω, ∀ η, 0 ≤ (a x).toQuadraticForm' η)
    (hw : IsEllipticBarrier Ω a b ξ w) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Ici 0)) (hφ_c2 : ContDiffOn ℝ 2 φ (Ioi 0))
    (hφ0 : φ 0 = 0) (hφ_pos : ∀ t > 0, 0 < φ t)
    (hφ_d1 : ∀ t > 0, 0 ≤ deriv φ t) (hφ_d2 : ∀ t > 0, deriv (deriv φ) t ≤ 0) :
    IsEllipticBarrier Ω a b ξ (φ ∘ w) := by
  have hw_maps_Ω : MapsTo w Ω (Ioi 0) := fun x hx ↦
    hw.pos x (subset_closure hx) (fun h ↦ hξ (h ▸ hx))
  have hw_maps_cl : MapsTo w (closure Ω) (Ici 0) := fun x hx ↦ hw.nonneg x hx
  refine ⟨hφ_c2.comp hw.contDiffOn hw_maps_Ω, hφ_cont.comp hw.continuousOn hw_maps_cl, ?_,
    fun x hx hne ↦ hφ_pos (w x) (hw.pos x hx hne), fun x hx ↦ ?_⟩
  · simp [hw.apply_self, hφ0]
  · have hwx_pos : 0 < w x := hw_maps_Ω hx
    have hφ_at : ContDiffAt ℝ 2 φ (w x) := hφ_c2.contDiffAt (isOpen_Ioi.mem_nhds hwx_pos)
    have hw_at : ContDiffAt ℝ 2 w x := hw.contDiffOn.contDiffAt (hΩ.mem_nhds hx)
    have hf1 : fderiv ℝ (φ ∘ w) x (b x) = deriv φ (w x) * fderiv ℝ w x (b x) := by
      rw [((hφ_at.differentiableAt two_ne_zero).hasDerivAt.comp_hasFDerivAt x
        (hw_at.differentiableAt two_ne_zero).hasFDerivAt).fderiv]
      simp
    let g : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i ↦ fderiv ℝ w x (EuclideanSpace.single i 1)
    have hquad : ∑ i, ∑ j, a x i j *
        (fderiv ℝ w x (EuclideanSpace.single i 1) * fderiv ℝ w x (EuclideanSpace.single j 1)) =
        (a x).toQuadraticForm' g := by
      rw [Matrix.toQuadraticForm'_apply]
      simp only [dotProduct, mulVec, g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum : ∑ i, ∑ j, a x i j *
        fderiv ℝ (fderiv ℝ (φ ∘ w)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        deriv (deriv φ) (w x) * (a x).toQuadraticForm' g +
          deriv φ (w x) * ∑ i, ∑ j, a x i j *
            fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      rw [← hquad, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TauCeti.fderiv_fderiv_scalar_comp_apply hφ_at hw_at,
        iteratedDeriv_succ, iteratedDeriv_one, smul_eq_mul, smul_eq_mul]
      ring
    have hchain : nonDivergenceOp a b 0 (φ ∘ w) x =
        deriv (deriv φ) (w x) * (a x).toQuadraticForm' g +
          deriv φ (w x) * nonDivergenceOp a b 0 w x := by
      rw [nonDivergenceOp_apply, nonDivergenceOp_apply, hf1, hsum]
      simp only [Pi.zero_apply, zero_mul, add_zero]
      ring
    rw [hchain]
    exact add_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (hφ_d2 (w x) hwx_pos) (ha x hx g))
      (mul_nonpos_of_nonneg_of_nonpos (hφ_d1 (w x) hwx_pos) (hw.nonDivergenceOp_nonpos x hx))

end BarrierAlgebra

/-! ### Harmonic Perron bridge and explicit quadratic ball barrier -/

section HarmonicBridge

variable {n : ℕ}

/-- Every classical elliptic barrier for the Laplacian `(a = 1, b = 0)` on an open set `Ω ⊆ ℝⁿ` is
a continuous superharmonic Perron barrier (`TauCeti.IsBarrier Ω ξ w`). -/
theorem IsEllipticBarrier.isBarrier {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {ξ : EuclideanSpace ℝ (Fin n)} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsEllipticBarrier Ω (fun _ ↦ 1) 0 ξ w) :
    TauCeti.IsBarrier Ω ξ w := by
  refine ⟨⟨hw.contDiffOn.continuousOn.neg, fun x hx ↦ ?_⟩, hw.continuousOn, hw.apply_self, hw.pos⟩
  obtain ⟨ε, hε, hεΩ⟩ := nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hrΩ : closedBall x r ⊆ Ω := (closedBall_subset_closedBall hr.2.le).trans hεΩ
  have hbrΩ : ball x r ⊆ Ω := ball_subset_closedBall.trans hrΩ
  exact TauCeti.le_setAverage_ball_of_laplacian_nonneg
    ((hw.contDiffOn.mono hbrΩ).neg)
    ((hw.continuousOn.mono (hrΩ.trans subset_closure)).neg)
    (fun y hy ↦ by
      rw [laplacian_neg, Pi.neg_apply, neg_nonneg, ← nonDivergenceOp_one_zero_zero_eq_laplacian]
      exact hw.nonDivergenceOp_nonpos y (hbrΩ hy))
    hr.1

/-- Explicit quadratic strong barrier at a boundary point `ξ` of `Metric.ball x₀ R` for the
Laplacian on `ℝⁿ`:
`ballQuadraticBarrier x₀ ξ x = n⁻¹ * (2 ⟪x₀ - ξ, x - ξ⟫ - (1 / 2) ‖x - ξ‖²)`. -/
def ballQuadraticBarrier (x₀ ξ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (n : ℝ)⁻¹ * (2 * ⟪x₀ - ξ, x - ξ⟫_ℝ - (1 / 2 : ℝ) * ‖x - ξ‖ ^ 2)

/-- Function-level unfolding equation for `TauCeti.PDE.ballQuadraticBarrier`. -/
theorem ballQuadraticBarrier_def (x₀ ξ : EuclideanSpace ℝ (Fin n)) :
    ballQuadraticBarrier x₀ ξ =
      fun x ↦ (n : ℝ)⁻¹ * (2 * ⟪x₀ - ξ, x - ξ⟫_ℝ - (1 / 2 : ℝ) * ‖x - ξ‖ ^ 2) := by
  rfl

/-- Pointwise evaluation of `TauCeti.PDE.ballQuadraticBarrier`. -/
@[simp, grind =]
theorem ballQuadraticBarrier_apply (x₀ ξ x : EuclideanSpace ℝ (Fin n)) :
    ballQuadraticBarrier x₀ ξ x =
      (n : ℝ)⁻¹ * (2 * ⟪x₀ - ξ, x - ξ⟫_ℝ - (1 / 2 : ℝ) * ‖x - ξ‖ ^ 2) := by
  rfl

/-- Evaluating `ballQuadraticBarrier x₀ ξ` at its base point `ξ` yields zero. -/
theorem ballQuadraticBarrier_self (x₀ ξ : EuclideanSpace ℝ (Fin n)) :
    ballQuadraticBarrier x₀ ξ ξ = 0 := by
  simp

/-- The quadratic polynomial `ballQuadraticBarrier x₀ ξ` is smooth (`C^∞`) on `ℝⁿ`. -/
theorem contDiff_ballQuadraticBarrier (x₀ ξ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ∞ (ballQuadraticBarrier x₀ ξ) := by
  have hlin : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ 2 * ⟪x₀ - ξ, x - ξ⟫_ℝ) :=
    contDiff_const.mul ((toDual ℝ (EuclideanSpace ℝ (Fin n)) (x₀ - ξ)).contDiff.comp
      (contDiff_id.sub contDiff_const))
  have hquad : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x - ξ‖ ^ 2) :=
    contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  exact contDiff_const.mul (hlin.sub hquad)

/-- On `Metric.closedBall x₀ R` with `ξ ∈ Metric.sphere x₀ R` and `0 < n`,
`ballQuadraticBarrier x₀ ξ x` dominates `(2 n)⁻¹ ‖x - ξ‖²`. -/
theorem le_ballQuadraticBarrier_of_mem_closedBall (hn : 0 < n)
    {x₀ ξ x : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hξ : ξ ∈ sphere x₀ R) (hx : x ∈ closedBall x₀ R) :
    (2 * (n : ℝ))⁻¹ * ‖x - ξ‖ ^ 2 ≤ ballQuadraticBarrier x₀ ξ x := by
  have hnℝ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR : ‖ξ - x₀‖ = R := by simpa [dist_eq_norm] using mem_sphere.mp hξ
  have hxR : ‖x - x₀‖ ≤ R := by simpa [dist_eq_norm] using mem_closedBall.mp hx
  have hsq : ‖x - x₀‖ ^ 2 ≤ ‖ξ - x₀‖ ^ 2 := by
    rw [hR]
    exact sq_le_sq.mpr (by
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg ((norm_nonneg _).trans_eq hR)])
  have hexp : ‖x - x₀‖ ^ 2 = ‖x - ξ‖ ^ 2 - 2 * ⟪x₀ - ξ, x - ξ⟫_ℝ + ‖ξ - x₀‖ ^ 2 := by
    have hsplit : x - x₀ = (x - ξ) - (x₀ - ξ) := by abel
    have hsub := norm_sub_sq_real (x - ξ) (x₀ - ξ)
    rw [hsplit, hsub, norm_sub_rev x₀ ξ, real_inner_comm]
  have hinner : ‖x - ξ‖ ^ 2 ≤ 2 * ⟪x₀ - ξ, x - ξ⟫_ℝ := by linarith
  rw [ballQuadraticBarrier_apply]
  have hrew : (2 * (n : ℝ))⁻¹ * ‖x - ξ‖ ^ 2 = (n : ℝ)⁻¹ * ((1 / 2 : ℝ) * ‖x - ξ‖ ^ 2) := by
    rw [_root_.mul_inv_rev]
    ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hnℝ.le)

/-- In positive dimension `0 < n`, `ballQuadraticBarrier x₀ ξ` has exact Laplacian `-1` everywhere
on `ℝⁿ`. -/
theorem nonDivergenceOp_one_zero_zero_ballQuadraticBarrier (hn : 0 < n)
    (x₀ ξ x : EuclideanSpace ℝ (Fin n)) :
    nonDivergenceOp (fun _ ↦ 1) 0 0 (ballQuadraticBarrier x₀ ξ) x = -1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let L := toDual ℝ (EuclideanSpace ℝ (Fin n)) (x₀ - ξ)
  have h1 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ 2 * ⟪x₀ - ξ, y - ξ⟫_ℝ) x :=
    (contDiff_const.mul (L.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y - ξ‖ ^ 2) x :=
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).contDiffAt
  have heq : ballQuadraticBarrier x₀ ξ = (n : ℝ)⁻¹ •
      ((fun y : EuclideanSpace ℝ (Fin n) ↦ 2 * ⟪x₀ - ξ, y - ξ⟫_ℝ) -
        fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y - ξ‖ ^ 2) := rfl
  rw [heq, nonDivergenceOp_smul, nonDivergenceOp_sub _ _ _ h1 h2]
  have hlin : nonDivergenceOp (fun _ ↦ 1) 0 0
      (fun y : EuclideanSpace ℝ (Fin n) ↦ 2 * ⟪x₀ - ξ, y - ξ⟫_ℝ) x = 0 := by
    rw [nonDivergenceOp_one_zero_zero_eq_laplacian]
    have hsplit : (fun y : EuclideanSpace ℝ (Fin n) ↦ 2 * ⟪x₀ - ξ, y - ξ⟫_ℝ) =
        (fun y : EuclideanSpace ℝ (Fin n) ↦ 2 * L y) - fun _ ↦ 2 * L ξ := by
      ext y
      simp only [Pi.sub_apply, L, toDual_apply_apply]
      rw [inner_sub_right]
      ring
    rw [hsplit, (contDiff_const.mul L.contDiff).contDiffAt.laplacian_sub contDiffAt_const]
    have hl0 : Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ 2 * L y) x = 0 := by
      rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ _)) x]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hdf : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ 2 * L y) = fun _ ↦ (2 : ℝ) • L :=
        funext fun y ↦ (L.hasFDerivAt.const_mul 2).fderiv
      rw [iteratedFDeriv_two_apply, hdf]
      simp
    have hc0 : Δ (fun _ : EuclideanSpace ℝ (Fin n) ↦ 2 * L ξ) x = 0 := by
      rw [← nonDivergenceOp_one_zero_zero_eq_laplacian, nonDivergenceOp_const, Pi.zero_apply,
        zero_mul]
    simp [hl0, hc0]
  have hq : nonDivergenceOp (fun _ ↦ 1) 0 0
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y - ξ‖ ^ 2) x = n := by
    rw [nonDivergenceOp_one_zero_zero_eq_laplacian]
    have hshift : (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y - ξ‖ ^ 2) =
        fun y ↦ (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (y + -ξ) := by
      ext y
      simp [sub_eq_add_neg]
    rw [hshift, congrFun (TauCeti.laplacian_comp_add_right
      (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (-ξ)) x,
      ← nonDivergenceOp_one_zero_zero_eq_laplacian,
      nonDivergenceOp_one_zero_zero_half_norm_sq]
  rw [hlin, hq, zero_sub, mul_neg, inv_mul_cancel₀ hn0]

/-- For `0 < n`, `0 < R`, and `ξ ∈ Metric.sphere x₀ R`, `ballQuadraticBarrier x₀ ξ` is a strong
elliptic barrier at `ξ` relative to `Metric.ball x₀ R` for the Laplacian `(a = 1, b = 0)`. -/
theorem isStrongEllipticBarrier_ballQuadraticBarrier (hn : 0 < n)
    {x₀ ξ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R) (hξ : ξ ∈ sphere x₀ R) :
    IsStrongEllipticBarrier (ball x₀ R) (fun _ ↦ 1) 0 ξ (ballQuadraticBarrier x₀ ξ) := by
  have hc := contDiff_ballQuadraticBarrier x₀ ξ
  refine ⟨(hc.of_le (by simp)).contDiffOn, hc.continuous.continuousOn,
    ballQuadraticBarrier_self x₀ ξ, fun x hx hne ↦ ?_, fun x _ ↦ ?_⟩
  · have hx_cb : x ∈ closedBall x₀ R := by rwa [closure_ball x₀ hR.ne'] at hx
    have hnℝ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpos : 0 < (2 * (n : ℝ))⁻¹ * ‖x - ξ‖ ^ 2 :=
      mul_pos (inv_pos.mpr (mul_pos two_pos hnℝ))
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    exact hpos.trans_le (le_ballQuadraticBarrier_of_mem_closedBall hn hξ hx_cb)
  · rw [nonDivergenceOp_one_zero_zero_ballQuadraticBarrier hn]

/-- Non-vacuity positive witness: on `EuclideanSpace ℝ (Fin 2)` (a `[Nontrivial]` space), the unit
ball `Metric.ball 0 1` admits a strong elliptic barrier at `e₀ ∈ Metric.sphere 0 1`. -/
theorem exists_isEllipticBarrier_ball :
    ∃ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsStrongEllipticBarrier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ 1) 0
        (EuclideanSpace.single 0 1) w :=
  ⟨ballQuadraticBarrier 0 (EuclideanSpace.single 0 1),
    isStrongEllipticBarrier_ballQuadraticBarrier (by decide) zero_lt_one (by simp)⟩

/-- Non-tautology negative witness: on the `[Nontrivial]` space `EuclideanSpace ℝ (Fin 2)`, the
zero function is not an elliptic barrier on `Metric.ball 0 1` at `e₀`, since the origin lies in
`closure (Metric.ball 0 1)` and is distinct from `e₀`. -/
theorem exists_not_isEllipticBarrier_ball :
    ∃ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      ¬ IsEllipticBarrier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ 1) 0
        (EuclideanSpace.single 0 1) w := by
  refine ⟨0, fun hw ↦ ?_⟩
  have h0_cl : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure (ball 0 1) :=
    subset_closure (mem_ball_self zero_lt_one)
  have h0_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ EuclideanSpace.single 0 1 := by
    intro h
    have := congrArg norm h
    simp at this
  exact lt_irrefl (0 : ℝ) (hw.pos 0 h0_cl h0_ne)

end HarmonicBridge

/-! ### Zaremba's punctured-ball regularity dichotomy -/

section ZarembaDichotomy

/-- When `n ≤ 1`, the Euclidean distance `x ↦ ‖x - x₀‖` is an elliptic barrier for the Laplacian at
`x₀` relative to the punctured ball `Metric.ball x₀ R \ {x₀}` for every radius `R : ℝ` (including
nonpositive radii, where the punctured ball is empty). -/
theorem isEllipticBarrier_norm_sub_punctured_ball {n : ℕ} (hn : n ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    IsEllipticBarrier (ball x₀ R \ {x₀}) (fun _ ↦ 1) 0 x₀ (fun x ↦ ‖x - x₀‖) := by
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖)
      (closure (ball x₀ R \ {x₀})) :=
    (continuous_id.sub continuous_const).norm.continuousOn
  have hc2 : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖) (ball x₀ R \ {x₀}) :=
    fun x hx ↦ ((contDiffAt_norm ℝ (sub_ne_zero.mpr hx.2)).comp x
      (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt
  refine ⟨hc2, hcont, by simp, fun x _ hne ↦ norm_pos_iff.mpr (sub_ne_zero.mpr hne), fun x hx ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact False.elim (hx.2 (Subsingleton.elim x x₀))
  · have hn1 : (n : ℝ) = 1 := by exact_mod_cast le_antisymm hn hn_pos
    rw [nonDivergenceOp_one_zero_zero_eq_laplacian]
    have hshift : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖) =
        fun y ↦ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (1 : ℝ)) (y + -x₀) := by
      ext y
      simp [sub_eq_add_neg]
    rw [hshift, congrFun (TauCeti.laplacian_comp_add_right
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (1 : ℝ)) (-x₀)) x]
    have hne : x + -x₀ ≠ 0 := by simpa [← sub_eq_add_neg, sub_ne_zero] using hx.2
    rw [TauCeti.laplacian_norm_rpow_of_ne 1 hne, finrank_euclideanSpace_fin, hn1]
    norm_num

/-- When `n ≤ 1`, `x ↦ ‖x - x₀‖` is a superharmonic Perron barrier at `x₀` relative to the
punctured ball `Metric.ball x₀ R \ {x₀}` for every radius `R : ℝ`. -/
theorem isBarrier_norm_sub_punctured_ball {n : ℕ} (hn : n ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    TauCeti.IsBarrier (ball x₀ R \ {x₀}) x₀ (fun x ↦ ‖x - x₀‖) :=
  (isEllipticBarrier_norm_sub_punctured_ball hn x₀ R).isBarrier
    (isOpen_ball.sdiff isClosed_singleton)

/-- In dimension `1 ≤ n` with `0 < R`, the center `x₀` lies in the frontier of the punctured ball
`Metric.ball x₀ R \ {x₀}`. -/
private lemma mem_frontier_punctured_ball {n : ℕ} (hn : 1 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    x₀ ∈ frontier (ball x₀ R \ {x₀}) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hopen : IsOpen (ball x₀ R \ {x₀}) := isOpen_ball.sdiff isClosed_singleton
  rw [hopen.frontier_eq]
  refine ⟨mem_closure_iff.mpr fun U hU hx₀U ↦ ?_, fun hx ↦ hx.2 rfl⟩
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  set t := min δ R / 2
  have ht0 : 0 < t := half_pos (lt_min hδ hR)
  have htδ : t < δ := (half_lt_self (lt_min hδ hR)).trans_le (min_le_left _ _)
  have htR : t < R := (half_lt_self (lt_min hδ hR)).trans_le (min_le_right _ _)
  refine ⟨x₀ + t • e₀, hδU ?_, ?_, ?_⟩
  · rw [mem_ball, dist_self_add_left, norm_smul, he₀, mul_one, Real.norm_of_nonneg ht0.le]
    exact htδ
  · rw [mem_ball, dist_self_add_left, norm_smul, he₀, mul_one, Real.norm_of_nonneg ht0.le]
    exact htR
  · rw [mem_singleton_iff, add_eq_left]
    exact smul_ne_zero ht0.ne' (norm_ne_zero_iff.mp (by rw [he₀]; exact one_ne_zero))

/-- Annular singular-profile obstruction: if `1 ≤ n`, `0 < R`, and `{x₀}ᶜ` carries a harmonic
profile `ψ` vanishing on `Metric.sphere x₀ (R / 2)`, strictly positive inside
`Metric.ball x₀ (R / 2) \ {x₀}`, and tending to `+∞` at `x₀`, then no superharmonic Perron barrier
can exist at `x₀` relative to `Metric.ball x₀ R \ {x₀}`. -/
private lemma not_exists_isBarrier_punctured_ball_of_profile {n : ℕ} (hn : 1 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ_harm : HarmonicOnNhd ψ ({x₀}ᶜ))
    (hψ_sphere : ∀ z ∈ sphere x₀ (R / 2), ψ z = 0)
    (hψ_pos : ∀ y ∈ ball x₀ (R / 2) \ {x₀}, 0 < ψ y)
    (hψ_tendsto : Tendsto ψ (𝓝[≠] x₀) atTop) :
    ¬ ∃ w, TauCeti.IsBarrier (ball x₀ R \ {x₀}) x₀ w := by
  rintro ⟨w, hw⟩
  set Ω : Set (EuclideanSpace ℝ (Fin n)) := ball x₀ R \ {x₀}
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨0, e₀, fun h ↦ by simpa [he₀] using congrArg norm h⟩
  have hx₀_cl : x₀ ∈ closure Ω := frontier_subset_closure (mem_frontier_punctured_ball hn x₀ hR)
  set r₀ := R / 2
  have hr₀ : 0 < r₀ := half_pos hR
  have hr₀R : r₀ < R := half_lt_self hR
  have hS_nonempty : (sphere x₀ r₀).Nonempty :=
    ⟨x₀ + r₀ • e₀, by
      rw [mem_sphere, dist_self_add_left, norm_smul, he₀, mul_one, Real.norm_of_nonneg hr₀.le]⟩
  have hS_sub_Ω : sphere x₀ r₀ ⊆ Ω := fun z hz ↦
    ⟨by rw [mem_ball, mem_sphere.mp hz]; exact hr₀R,
     fun h ↦ hr₀.ne' (by simpa [mem_singleton_iff.mp h] using (mem_sphere.mp hz).symm)⟩
  have hS_sub_cl : sphere x₀ r₀ ⊆ closure Ω := hS_sub_Ω.trans subset_closure
  obtain ⟨m, hm, hmw⟩ := (isCompact_sphere x₀ r₀).exists_forall_le'
    (hw.continuousOn.mono hS_sub_cl)
    fun z hz ↦ hw.pos z (hS_sub_cl hz) (hS_sub_Ω hz).2
  have hwy : ∀ y ∈ ball x₀ r₀ \ {x₀}, m ≤ w y := by
    intro y hy
    suffices hδ_all : ∀ δ : ℝ, 0 < δ → m - δ * ψ y ≤ w y by
      by_contra! hlt
      have hψy : 0 < ψ y := hψ_pos y hy
      have hδ : 0 < (m - w y) / (2 * ψ y) := div_pos (sub_pos.mpr hlt) (by positivity)
      have h1 := hδ_all _ hδ
      have h2 : (m - w y) / (2 * ψ y) * ψ y = (m - w y) / 2 := by
        have : ψ y ≠ 0 := hψy.ne'
        field_simp
      linarith
    intro δ hδ
    have ht_atTop : Tendsto (fun z ↦ δ * ψ z) (𝓝[≠] x₀) atTop :=
      Tendsto.const_mul_atTop hδ hψ_tendsto
    obtain ⟨ρ₁, hρ₁, hρ₁_ge⟩ := Metric.mem_nhdsWithin_iff.mp (ht_atTop.eventually_ge_atTop m)
    have hy_pos : 0 < dist y x₀ := dist_pos.mpr hy.2
    set ε := min (ρ₁ / 2) (dist y x₀ / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hρ₁) (half_pos hy_pos)
    have hε_lt_y : ε < dist y x₀ := (min_le_right _ _).trans_lt (half_lt_self hy_pos)
    have hε_lt_ρ₁ : ε < ρ₁ := (min_le_left _ _).trans_lt (half_lt_self hρ₁)
    set A := ball x₀ r₀ \ closedBall x₀ ε
    have hA_open : IsOpen A := isOpen_ball.sdiff isClosed_closedBall
    have hA_bdd : Bornology.IsBounded A := isBounded_ball.subset sdiff_subset
    have hA_sub_Ω : A ⊆ Ω := fun z hz ↦
      ⟨ball_subset_ball hr₀R.le hz.1,
       fun hzx ↦ hz.2 (by rw [mem_singleton_iff.mp hzx]; exact mem_closedBall_self hε_pos.le)⟩
    have hA_cl_sub_Ω : closure A ⊆ closure Ω := closure_mono hA_sub_Ω
    have hA_cl_ann : closure A ⊆ closedBall x₀ r₀ \ ball x₀ ε :=
      closure_minimal (fun z hz ↦
        And.intro (ball_subset_closedBall hz.1) (fun hzb ↦ hz.2 (ball_subset_closedBall hzb)))
        (isClosed_closedBall.sdiff isOpen_ball)
    have hA_cl_ne : closure A ⊆ {x₀}ᶜ := fun z hz hzx ↦
      (hA_cl_ann hz).2 (by rw [mem_singleton_iff.mp hzx]; exact mem_ball_self hε_pos)
    have hh_harm : HarmonicOnNhd (fun z ↦ m - δ * ψ z) (closure A) := fun z hz ↦
      (harmonicAt_const (x := z) (c := m)).sub ((hψ_harm z (hA_cl_ne hz)).const_smul (c := δ))
    have hfr : ∀ z ∈ frontier A, m - δ * ψ z ≤ w z := by
      intro z hz
      have hz_cl : z ∈ closure A := frontier_subset_closure hz
      have hz_not_A : z ∉ A := (hA_open.frontier_eq ▸ hz).2
      have hz_sub : z ∈ closedBall x₀ r₀ \ ball x₀ ε := hA_cl_ann hz_cl
      by_cases hzr : dist z x₀ = r₀
      · rw [hψ_sphere z (mem_sphere.mpr hzr), mul_zero, sub_zero]
        exact hmw z (mem_sphere.mpr hzr)
      · have hz_lt_r₀ : dist z x₀ < r₀ := lt_of_le_of_ne (mem_closedBall.mp hz_sub.1) hzr
        have hz_le_ε : dist z x₀ ≤ ε := by
          by_contra! hgt
          exact hz_not_A ⟨mem_ball.mpr hz_lt_r₀, fun hc ↦ (mem_closedBall.mp hc).not_gt hgt⟩
        have hz_eq_ε : dist z x₀ = ε := le_antisymm hz_le_ε (not_lt.mp (hz_sub.2 ∘ mem_ball.mpr))
        have hz_mem_ρ₁ : z ∈ ball x₀ ρ₁ ∩ {x₀}ᶜ :=
          ⟨mem_ball.mpr (hz_eq_ε.trans_lt hε_lt_ρ₁), hA_cl_ne hz_cl⟩
        have hδψ : m ≤ δ * ψ z := hρ₁_ge hz_mem_ρ₁
        have hw_nonneg : 0 ≤ w z := (hw.pos z (hA_cl_sub_Ω hz_cl) (hA_cl_ne hz_cl)).le
        linarith
    exact (hh_harm.mono subset_closure).subharmonicOn.le_of_le_frontier_of_subharmonicOn_neg
      hA_open hA_bdd hh_harm.continuousOn (hw.subharmonicOn_neg.mono hA_sub_Ω)
      (hw.continuousOn.mono hA_cl_sub_Ω) hfr y
      (subset_closure ⟨hy.1, fun hc ↦ (mem_closedBall.mp hc).not_gt hε_lt_y⟩)
  let seq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x₀ + (r₀ / (k + 2 : ℝ)) • e₀
  have hseq_mem : ∀ k, seq k ∈ ball x₀ r₀ \ {x₀} := fun k ↦ by
    have hk_pos : 0 < r₀ / (k + 2 : ℝ) := div_pos hr₀ (by positivity)
    have hk_lt : r₀ / (k + 2 : ℝ) < r₀ :=
      div_lt_self hr₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_self_add_left, norm_smul, he₀, mul_one, Real.norm_of_nonneg hk_pos.le]
      exact hk_lt
    · rw [mem_singleton_iff, add_eq_left]
      exact smul_ne_zero hk_pos.ne' (norm_ne_zero_iff.mp (by rw [he₀]; exact one_ne_zero))
  have hseq_cl : ∀ k, seq k ∈ closure Ω := fun k ↦
    subset_closure ⟨ball_subset_ball hr₀R.le (hseq_mem k).1, (hseq_mem k).2⟩
  have hseq_tendsto : Tendsto seq atTop (𝓝[closure Ω] x₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hseq_cl⟩
    have ht0 : Tendsto (fun k : ℕ ↦ r₀ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.add (ht0.smul_const e₀)
  have hw_tendsto : Tendsto (w ∘ seq) atTop (𝓝 0) := by
    rw [← hw.apply_self]
    exact (hw.continuousOn x₀ hx₀_cl).tendsto.comp hseq_tendsto
  have hm_le : m ≤ 0 :=
    ge_of_tendsto hw_tendsto (Eventually.of_forall fun k ↦ hwy (seq k) (hseq_mem k))
  linarith

/-- **Zaremba's isolated-point barrier obstruction.** In dimension `2 ≤ n`, for every `x₀ ∈ ℝⁿ` and
`0 < R`, no superharmonic Perron barrier exists at `x₀` relative to the punctured ball
`Metric.ball x₀ R \ {x₀}`. -/
theorem not_exists_isBarrier_punctured_ball {n : ℕ} (hn : 2 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    ¬ ∃ w, TauCeti.IsBarrier (ball x₀ R \ {x₀}) x₀ w := by
  have hn1 : 1 ≤ n := by omega
  have htnorm : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖) (𝓝[≠] x₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun x hx ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr (mem_compl_singleton_iff.mp hx))⟩
    have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖ :=
      (continuous_id.sub continuous_const).norm
    simpa using (hc0.continuousAt (x := x₀)).tendsto.mono_left nhdsWithin_le_nhds
  rcases eq_or_ne n 2 with rfl | hn2
  · refine not_exists_isBarrier_punctured_ball_of_profile hn1 x₀ hR
      (fun x ↦ Real.log (R / 2) - Real.log ‖x - x₀‖)
      (fun x hx ↦ (harmonicAt_const _).sub
        (TauCeti.harmonicAt_log_norm_sub_of_finrank_eq_two finrank_euclideanSpace_fin hx))
      (fun z hz ↦ by
        have hnorm : ‖z - x₀‖ = R / 2 := by simpa [dist_eq_norm] using mem_sphere.mp hz
        simp [hnorm])
      (fun y hy ↦ sub_pos.mpr (Real.log_lt_log (norm_pos_iff.mpr (sub_ne_zero.mpr hy.2))
        (by simpa [dist_eq_norm] using mem_ball.mp hy.1)))
      ?_
    have hlog : Tendsto (fun x ↦ -Real.log ‖x - x₀‖) (𝓝[≠] x₀) atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp htnorm)
    simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atTop hlog
  · have hn3 : 3 ≤ n := by omega
    have hexp : 2 - (n : ℝ) < 0 := by
      have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3
      linarith
    refine not_exists_isBarrier_punctured_ball_of_profile hn1 x₀ hR
      (fun x ↦ ‖x - x₀‖ ^ (2 - (n : ℝ)) - (R / 2) ^ (2 - (n : ℝ)))
      (fun x hx ↦ ?_)
      (fun z hz ↦ by
        have hnorm : ‖z - x₀‖ = R / 2 := by simpa [dist_eq_norm] using mem_sphere.mp hz
        simp [hnorm])
      (fun y hy ↦ sub_pos.mpr (Real.rpow_lt_rpow_of_neg
        (norm_pos_iff.mpr (sub_ne_zero.mpr hy.2))
        (by simpa [dist_eq_norm] using mem_ball.mp hy.1) hexp))
      ?_
    · have h1 := TauCeti.harmonicAt_norm_rpow_two_sub_finrank (E := EuclideanSpace ℝ (Fin n))
        (x := x + -x₀) (by
          simpa [← sub_eq_add_neg, sub_ne_zero] using mem_compl_singleton_iff.mp hx)
      rw [finrank_euclideanSpace_fin] at h1
      have hsub : HarmonicAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ (2 - (n : ℝ))) x := by
        simpa [sub_eq_add_neg] using
          (harmonicAt_comp_add_right_iff
            (f := fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 - (n : ℝ))) (x := x) (a := -x₀)).2 h1
      exact hsub.sub (harmonicAt_const _)
    · have hrpow : Tendsto (fun x ↦ ‖x - x₀‖ ^ (2 - (n : ℝ))) (𝓝[≠] x₀) atTop :=
        (tendsto_rpow_neg_nhdsGT_zero hexp).comp htnorm
      simpa [sub_eq_add_neg] using hrpow.atTop_add tendsto_const_nhds

/-- In dimension `2 ≤ n`, for every `x₀ ∈ ℝⁿ` and `0 < R`, no classical elliptic barrier for the
Laplacian exists at `x₀` relative to the punctured ball `Metric.ball x₀ R \ {x₀}`. -/
theorem not_exists_isEllipticBarrier_punctured_ball {n : ℕ} (hn : 2 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    ¬ ∃ w, IsEllipticBarrier (ball x₀ R \ {x₀}) (fun _ ↦ 1) 0 x₀ w := by
  rintro ⟨w, hw⟩
  exact not_exists_isBarrier_punctured_ball hn x₀ hR
    ⟨w, hw.isBarrier (isOpen_ball.sdiff isClosed_singleton)⟩

/-- **Zaremba's punctured-ball regularity dichotomy.** For `0 < R`, the punctured ball
`Metric.ball x₀ R \ {x₀}` in `ℝⁿ` admits a superharmonic Perron barrier at `x₀` if and only if
`n ≤ 1`. -/
theorem exists_isBarrier_punctured_ball_iff {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) :
    (∃ w, TauCeti.IsBarrier (ball x₀ R \ {x₀}) x₀ w) ↔ n ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ ⟨_, isBarrier_norm_sub_punctured_ball hn x₀ R⟩⟩
  by_contra! hn
  exact not_exists_isBarrier_punctured_ball hn x₀ hR h

/-- **Zaremba's non-solvability corollary.** In dimension `2 ≤ n`, for every `x₀ ∈ ℝⁿ` and `0 < R`,
there exists no function `u` harmonic on `Metric.ball x₀ R \ {x₀}`, continuous on its closure, and
equal to `x ↦ dist x x₀` on `frontier (Metric.ball x₀ R \ {x₀})`. -/
theorem not_exists_harmonicOnNhd_punctured_ball_eqOn_dist {n : ℕ} (hn : 2 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    ¬ ∃ u, HarmonicOnNhd u (ball x₀ R \ {x₀}) ∧
      ContinuousOn u (closure (ball x₀ R \ {x₀})) ∧
      EqOn u (fun x ↦ dist x x₀) (frontier (ball x₀ R \ {x₀})) := by
  rintro ⟨u, hu, huc, hug⟩
  have hopen : IsOpen (ball x₀ R \ {x₀}) := isOpen_ball.sdiff isClosed_singleton
  have hbdd : Bornology.IsBounded (ball x₀ R \ {x₀}) := isBounded_ball.subset sdiff_subset
  have hx₀ : x₀ ∈ frontier (ball x₀ R \ {x₀}) := mem_frontier_punctured_ball (by omega) x₀ hR
  exact not_exists_isBarrier_punctured_ball hn x₀ hR ⟨u, hu.isBarrier hopen hbdd huc hx₀ hug⟩

end ZarembaDichotomy

end TauCeti.PDE
