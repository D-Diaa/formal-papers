/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.GhostSeriesPillars
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trianguline and Crystabelline Local Galois Deformation Loci

Working directly on canonical local Galois representations
`rBar : Field.absoluteGaloisGroup ℚ_[p] →* Matrix.GeneralLinearGroup (Fin 2) k`, smooth inertial
character pairs `ℤ_[p]ˣ →* ℂ_[p]ˣ`, and crystalline Frobenius matrices
`Φ : Matrix.GeneralLinearGroup (Fin 2) ℂ_[p]`, this module formalizes residual generic reducibility,
conductor levels, weakly admissible Frobenius triples, ultrametric Frobenius trace-to-eigenvalue
identities, and stretched positive ghost-slope predicates with explicit Bergdall–Pollack ghost
Fredholm family witnesses (all proved under standard Lean axioms):

1. **Canonical predicates on `G_{ℚ_p}`-representations, inertial characters, and Frobenius**
   (`PaperLib.GaloisRepresentation.Trianguline.IsResidualGenericRep`,
   `PaperLib.GaloisRepresentation.Trianguline.splitResidualGenericRep`,
   `PaperLib.GaloisRepresentation.Trianguline.conductorLevel`,
   `PaperLib.GaloisRepresentation.Trianguline.IsWeaklyAdmissibleFrobenius`,
   `PaperLib.GaloisRepresentation.Trianguline.HasStretchedPositiveGhostSlopes`,
   `PaperLib.GaloisRepresentation.Trianguline.ghostFredholmFamily`).
2. **Unmarked theorems under standard Lean axioms**
   (`PaperLib.GaloisRepresentation.Trianguline.isResidualGenericRep_splitResidualGenericRep`,
   `PaperLib.GaloisRepresentation.Trianguline.conductorLevel_self`,
   `PaperLib.GaloisRepresentation.Trianguline.conductorLevel_unique`,
   `PaperLib.GaloisRepresentation.Trianguline.inv_eigenvalue_sum_eq_trace_div_det`,
   `PaperLib.GaloisRepresentation.Trianguline.trace_ne_zero_and_valuation_eq_of_slope_bound`,
   `PaperLib.GaloisRepresentation.Trianguline`
     `.exists_weaklyAdmissibleFrobenius_trace_zero_at_equal_slopes`):
   proves exact ultrametric non-cancellation `k - 1 + v_p(tr Φ) = min(-v_p(α₁), -v_p(α₂)) ≤ B`
   whenever `B < (k - 1) / 2`, together with an explicit sharpness counterexample at `B = (k - 1)/2`
   (`k = 3`, `α₁ = p⁻¹`, `α₂ = -p⁻¹`) where `tr Φ = 0`.
3. **Ghost Fredholm family construction and `purePositive` sharpness**
   (`PaperLib.GaloisRepresentation.Trianguline.ghostFredholmFamily`,
   `PaperLib.GaloisRepresentation.Trianguline.hasStretchedPositiveGhostSlopes_false_seven_two_zero`,
   `PaperLib.GaloisRepresentation.Trianguline`
     `.not_hasStretchedPositiveGhostSlopes_true_seven_two_zero`,
   `PaperLib.GaloisRepresentation.Trianguline.hasStretchedPositiveGhostSlopes_true_seven_two_four`):
   constructs the genuine entire Fredholm family `G_{a, s}(w_⋆, t)` on `{‖w_⋆‖ < 1}` for all
   `p ≥ 5`, `a : ℕ`, and `s < p - 1`, verifies `HasStretchedPositiveGhostSlopes` with
   `purePositive = false` at `(7, 2, 0)` and `purePositive = true` at `(7, 2, 4)`, and refutes
   `purePositive = true` at `(7, 2, 0)` (where `g_1 = 1` creates a slope-`0` segment).

## Main definitions

* `PaperLib.GaloisRepresentation.Trianguline.IsResidualGenericRep`
* `PaperLib.GaloisRepresentation.Trianguline.splitResidualGenericRep`
* `PaperLib.GaloisRepresentation.Trianguline.conductorLevel`
* `PaperLib.GaloisRepresentation.Trianguline.IsWeaklyAdmissibleFrobenius`
* `PaperLib.GaloisRepresentation.Trianguline.HasStretchedPositiveGhostSlopes`
* `PaperLib.GaloisRepresentation.Trianguline.ghostFredholmFamily`

## Main results

* `PaperLib.GaloisRepresentation.Trianguline.isResidualGenericRep_iff`
* `PaperLib.GaloisRepresentation.Trianguline.isResidualGenericRep_splitResidualGenericRep`
* `PaperLib.GaloisRepresentation.Trianguline.conductorLevel_iff`
* `PaperLib.GaloisRepresentation.Trianguline.conductorLevel_self`
* `PaperLib.GaloisRepresentation.Trianguline.conductorLevel_unique`
* `PaperLib.GaloisRepresentation.Trianguline.isWeaklyAdmissibleFrobenius_iff`
* `PaperLib.GaloisRepresentation.Trianguline.inv_eigenvalue_sum_eq_trace_div_det`
* `PaperLib.GaloisRepresentation.Trianguline.trace_ne_zero_and_valuation_eq_of_slope_bound`
* `PaperLib.GaloisRepresentation.Trianguline`
  `.exists_weaklyAdmissibleFrobenius_trace_zero_at_equal_slopes`
* `PaperLib.GaloisRepresentation.Trianguline.hasStretchedPositiveGhostSlopes_iff`
* `PaperLib.GaloisRepresentation.Trianguline.ghostFredholmFamily_series`
* `PaperLib.GaloisRepresentation.Trianguline.hasStretchedPositiveGhostSlopes_false_seven_two_zero`
* `PaperLib.GaloisRepresentation.Trianguline`
  `.not_hasStretchedPositiveGhostSlopes_true_seven_two_zero`
* `PaperLib.GaloisRepresentation.Trianguline.hasStretchedPositiveGhostSlopes_true_seven_two_four`

## References

* M. Kisin, "Overconvergent modular forms and the Fontaine-Mazur conjecture", *Invent. Math.*
  **153** (2003), 373–454.
* P. Colmez, "Représentations triangulines de dimension 2", *Astérisque* **319** (2008), 213–258.
* J. Bellaïche and G. Chenevier, "Families of Galois representations and Selmer groups",
  *Astérisque* **324** (2009).
* J. Bergdall and R. Pollack, "Slopes of modular forms and the ghost conjecture, II",
  *Trans. Amer. Math. Soc.* **372** (2019), 357–388.
-/

public section

open ModularForm.GhostSeries PaperLib.ModularForm.GhostSeries
open scoped BigOperators

namespace PaperLib.GaloisRepresentation.Trianguline

/-! ### 1. Residual generic `G_{ℚ_p}`-representations and concrete witnesses -/

/-- Canonical predicate stating that a residual local Galois representation
`rBar : Field.absoluteGaloisGroup ℚ_[p] →* GL_2(k)` over a field `k` of characteristic `p`
is reducible and generic with Serre weight parameters `(a, b)` (`1 ≤ a ≤ p - 4`,
`0 ≤ b < p - 1`), unramified diagonal twists `μ₁, μ₂` (trivial on
`TauCeti.inertiaSubgroup ℚ_[p]`), and splitness flag `isSplit`. -/
def IsResidualGenericRep (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    (a b : ℕ) (isSplit : Bool)
    (rBar : Field.absoluteGaloisGroup ℚ_[p] →* Matrix.GeneralLinearGroup (Fin 2) k) : Prop :=
  1 ≤ a ∧ a ≤ p - 4 ∧ b < p - 1 ∧
    ∃ μ₁ μ₂ : Field.absoluteGaloisGroup ℚ_[p] →* kˣ,
      (∀ g ∈ TauCeti.inertiaSubgroup ℚ_[p], μ₁ g = 1 ∧ μ₂ g = 1) ∧
      (∀ σ : Field.absoluteGaloisGroup ℚ_[p],
        (rBar σ : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 ∧
          (rBar σ : Matrix (Fin 2) (Fin 2) k) 0 0 =
            (μ₁ σ : k) *
              (ZMod.castHom dvd_rfl k
                (PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] σ : ℤ_[p]))) ^
                (a + b + 1) ∧
          (rBar σ : Matrix (Fin 2) (Fin 2) k) 1 1 =
            (μ₂ σ : k) *
              (ZMod.castHom dvd_rfl k
                (PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] σ : ℤ_[p]))) ^ b) ∧
      (isSplit = true ↔ ∀ σ : Field.absoluteGaloisGroup ℚ_[p],
        (rBar σ : Matrix (Fin 2) (Fin 2) k) 0 1 = 0)

/-- Equivalence characterizing `IsResidualGenericRep p a b isSplit rBar`. -/
theorem isResidualGenericRep_iff (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    (a b : ℕ) (isSplit : Bool)
    (rBar : Field.absoluteGaloisGroup ℚ_[p] →* Matrix.GeneralLinearGroup (Fin 2) k) :
    IsResidualGenericRep p a b isSplit rBar ↔
      1 ≤ a ∧ a ≤ p - 4 ∧ b < p - 1 ∧
        ∃ μ₁ μ₂ : Field.absoluteGaloisGroup ℚ_[p] →* kˣ,
          (∀ g ∈ TauCeti.inertiaSubgroup ℚ_[p], μ₁ g = 1 ∧ μ₂ g = 1) ∧
          (∀ σ : Field.absoluteGaloisGroup ℚ_[p],
            (rBar σ : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 ∧
              (rBar σ : Matrix (Fin 2) (Fin 2) k) 0 0 =
                (μ₁ σ : k) *
                  (ZMod.castHom dvd_rfl k
                    (PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] σ : ℤ_[p]))) ^
                    (a + b + 1) ∧
              (rBar σ : Matrix (Fin 2) (Fin 2) k) 1 1 =
                (μ₂ σ : k) *
                  (ZMod.castHom dvd_rfl k
                    (PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] σ : ℤ_[p]))) ^ b) ∧
          (isSplit = true ↔ ∀ σ : Field.absoluteGaloisGroup ℚ_[p],
            (rBar σ : Matrix (Fin 2) (Fin 2) k) 0 1 = 0) :=
  Iff.rfl

private noncomputable def resCycUnit (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] :
    Field.absoluteGaloisGroup ℚ_[p] →* kˣ :=
  (Units.map ((ZMod.castHom dvd_rfl k).toMonoidHom.comp PadicInt.toZMod.toMonoidHom)).comp
    (TauCeti.localCyclotomicCharacter p ℚ_[p])

private noncomputable def diagGL2 {R : Type*} [CommRing R] (u₁ u₂ : Rˣ) :
    Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.diagonal ![(u₁ : R), (u₂ : R)]
  inv := Matrix.diagonal ![((u₁⁻¹ : Rˣ) : R), ((u₂⁻¹ : Rˣ) : R)]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal]

/-- Explicit split generic residual representation `diag(χ̄_cyc^{a+1}, 1) : G_{ℚ_p} →* GL_2(k)`. -/
noncomputable def splitResidualGenericRep (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (a : ℕ) : Field.absoluteGaloisGroup ℚ_[p] →* Matrix.GeneralLinearGroup (Fin 2) k where
  toFun σ := diagGL2 (resCycUnit p k σ ^ (a + 1)) 1
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagGL2, Matrix.diagonal]
  map_mul' σ τ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagGL2, Matrix.mul_apply, Matrix.diagonal, mul_pow]

/-- Non-vacuity theorem (proved under standard Lean axioms): for `1 ≤ a ≤ p - 4` (so `p ≥ 5`),
`splitResidualGenericRep p k a` satisfies `IsResidualGenericRep p a 0 true`. -/
theorem isResidualGenericRep_splitResidualGenericRep {p : ℕ} [Fact p.Prime] (k : Type*) [Field k]
    [CharP k p] {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) :
    IsResidualGenericRep p a 0 true (splitResidualGenericRep p k a) := by
  refine ⟨ha1, ha2, by omega, 1, 1, fun _ _ ↦ ⟨rfl, rfl⟩, fun σ ↦ ⟨rfl, ?_, ?_⟩, ?_⟩
  · simp [splitResidualGenericRep, diagGL2, resCycUnit]
  · simp [splitResidualGenericRep, diagGL2]
  · simp [splitResidualGenericRep, diagGL2]

/-! ### 2. Conductor levels of smooth `ℤ_[p]ˣ`-character pairs -/

/-- Minimal positive conductor level `m ≥ 1` such that `ψ₁` and `ψ₂` agree on `1 + p^m ℤ_[p]`
(characterized via `‖u - 1‖ ≤ p^{-m}`). -/
def conductorLevel (p : ℕ) [Fact p.Prime] (ψ₁ ψ₂ : ℤ_[p]ˣ →* ℂ_[p]ˣ) (m : ℕ) : Prop :=
  1 ≤ m ∧
    (∀ u : ℤ_[p]ˣ, ‖((u : ℤ_[p]) - 1 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℝ)) → ψ₁ u = ψ₂ u) ∧
    ∀ m' : ℕ, 1 ≤ m' → m' < m →
      ∃ u : ℤ_[p]ˣ, ‖((u : ℤ_[p]) - 1 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(m' : ℝ)) ∧ ψ₁ u ≠ ψ₂ u

/-- Equivalence characterizing `conductorLevel p ψ₁ ψ₂ m`. -/
theorem conductorLevel_iff (p : ℕ) [Fact p.Prime] (ψ₁ ψ₂ : ℤ_[p]ˣ →* ℂ_[p]ˣ) (m : ℕ) :
    conductorLevel p ψ₁ ψ₂ m ↔
      1 ≤ m ∧
        (∀ u : ℤ_[p]ˣ, ‖((u : ℤ_[p]) - 1 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℝ)) → ψ₁ u = ψ₂ u) ∧
        ∀ m' : ℕ, 1 ≤ m' → m' < m →
          ∃ u : ℤ_[p]ˣ, ‖((u : ℤ_[p]) - 1 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(m' : ℝ)) ∧ ψ₁ u ≠ ψ₂ u :=
  Iff.rfl

/-- For equal characters `ψ₁ = ψ₂`, the minimal positive conductor level is `1` (proved under
standard Lean axioms). -/
theorem conductorLevel_self (p : ℕ) [Fact p.Prime] (ψ : ℤ_[p]ˣ →* ℂ_[p]ˣ) :
    conductorLevel p ψ ψ 1 := by
  refine ⟨le_rfl, fun _ _ ↦ rfl, fun m' hm1 hmlt ↦ ?_⟩
  omega

/-- Uniqueness of the minimal positive conductor level `m` (proved under standard Lean axioms). -/
theorem conductorLevel_unique {p : ℕ} [Fact p.Prime] {ψ₁ ψ₂ : ℤ_[p]ˣ →* ℂ_[p]ˣ} {m₁ m₂ : ℕ}
    (h₁ : conductorLevel p ψ₁ ψ₂ m₁) (h₂ : conductorLevel p ψ₁ ψ₂ m₂) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · obtain ⟨u, hu_norm, hu_ne⟩ := h₂.2.2 m₁ h₁.1 hlt
    exact False.elim (hu_ne (h₁.2.1 u hu_norm))
  · rfl
  · obtain ⟨u, hu_norm, hu_ne⟩ := h₁.2.2 m₂ h₂.1 hgt
    exact False.elim (hu_ne (h₂.2.1 u hu_norm))

/-! ### 3. Weakly admissible crystalline Frobenius triples and ultrametric trace identities -/

/-- Weakly admissible rank-`2` crystalline Frobenius triple `(Φ, α₁, α₂)` over `ℂ_[p]` of
Hodge–Tate weights `k₁ ≤ k₂`: `tr(Φ) = α₁ + α₂`, `det(Φ) = α₁ α₂`, `v_p(α₁ α₂) = k₁ + k₂`, and
`k₁ ≤ v_p(α_i) ≤ k₂`. -/
def IsWeaklyAdmissibleFrobenius (p : ℕ) [Fact p.Prime] (k₁ k₂ : ℤ)
    (Φ : Matrix.GeneralLinearGroup (Fin 2) ℂ_[p]) (α₁ α₂ : ℂ_[p]ˣ) : Prop :=
  (Φ : Matrix (Fin 2) (Fin 2) ℂ_[p]).trace = (α₁ : ℂ_[p]) + (α₂ : ℂ_[p]) ∧
    (Φ : Matrix (Fin 2) (Fin 2) ℂ_[p]).det = (α₁ : ℂ_[p]) * (α₂ : ℂ_[p]) ∧
    (padicNormAddVal p ℂ_[p] ((α₁ : ℂ_[p]) * (α₂ : ℂ_[p]))).untop₀ = (k₁ : ℝ) + (k₂ : ℝ) ∧
    (k₁ : ℝ) ≤ (padicNormAddVal p ℂ_[p] (α₁ : ℂ_[p])).untop₀ ∧
    (padicNormAddVal p ℂ_[p] (α₁ : ℂ_[p])).untop₀ ≤ (k₂ : ℝ) ∧
    (k₁ : ℝ) ≤ (padicNormAddVal p ℂ_[p] (α₂ : ℂ_[p])).untop₀ ∧
    (padicNormAddVal p ℂ_[p] (α₂ : ℂ_[p])).untop₀ ≤ (k₂ : ℝ)

/-- Equivalence characterizing `IsWeaklyAdmissibleFrobenius p k₁ k₂ Φ α₁ α₂`. -/
theorem isWeaklyAdmissibleFrobenius_iff (p : ℕ) [Fact p.Prime] (k₁ k₂ : ℤ)
    (Φ : Matrix.GeneralLinearGroup (Fin 2) ℂ_[p]) (α₁ α₂ : ℂ_[p]ˣ) :
    IsWeaklyAdmissibleFrobenius p k₁ k₂ Φ α₁ α₂ ↔
      (Φ : Matrix (Fin 2) (Fin 2) ℂ_[p]).trace = (α₁ : ℂ_[p]) + (α₂ : ℂ_[p]) ∧
        (Φ : Matrix (Fin 2) (Fin 2) ℂ_[p]).det = (α₁ : ℂ_[p]) * (α₂ : ℂ_[p]) ∧
        (padicNormAddVal p ℂ_[p] ((α₁ : ℂ_[p]) * (α₂ : ℂ_[p]))).untop₀ = (k₁ : ℝ) + (k₂ : ℝ) ∧
        (k₁ : ℝ) ≤ (padicNormAddVal p ℂ_[p] (α₁ : ℂ_[p])).untop₀ ∧
        (padicNormAddVal p ℂ_[p] (α₁ : ℂ_[p])).untop₀ ≤ (k₂ : ℝ) ∧
        (k₁ : ℝ) ≤ (padicNormAddVal p ℂ_[p] (α₂ : ℂ_[p])).untop₀ ∧
        (padicNormAddVal p ℂ_[p] (α₂ : ℂ_[p])).untop₀ ≤ (k₂ : ℝ) :=
  Iff.rfl

/-- Exact algebraic relation `α₁⁻¹ + α₂⁻¹ = tr(Φ) / det(Φ)` between the spherical Hecke eigenvalue
`t_p = tr(Φ⁻¹)` and `tr(Φ)` (proved under standard Lean axioms). -/
theorem inv_eigenvalue_sum_eq_trace_div_det {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℤ}
    {Φ : Matrix.GeneralLinearGroup (Fin 2) ℂ_[p]} {α₁ α₂ : ℂ_[p]ˣ}
    (hadm : IsWeaklyAdmissibleFrobenius p k₁ k₂ Φ α₁ α₂) :
    ((α₁⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) + ((α₂⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) =
      (Φ : Matrix (Fin 2) (Fin 2) ℂ_[p]).trace / (Φ : Matrix (Fin 2) (Fin 2) ℂ_[p]).det := by
  have h1 : (α₁ : ℂ_[p]) ≠ 0 := α₁.ne_zero
  have h2 : (α₂ : ℂ_[p]) ≠ 0 := α₂.ne_zero
  rw [hadm.1, hadm.2.1, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
  field_simp [h1, h2]
  ring

private lemma norm_add_eq_right_of_norm_lt {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x y : K} (hlt : ‖x‖ < ‖y‖) : ‖x + y‖ = ‖y‖ := by
  have hle : ‖x + y‖ ≤ ‖y‖ :=
    (IsUltrametricDist.norm_add_le_max x y).trans (max_eq_right (le_of_lt hlt)).le
  have hge : ‖y‖ ≤ ‖x + y‖ := by
    have h1 : ‖y‖ = ‖(x + y) + (-x)‖ := by rw [add_neg_cancel_comm]
    have h2 : ‖(x + y) + (-x)‖ ≤ max ‖x + y‖ ‖-x‖ :=
      IsUltrametricDist.norm_add_le_max (x + y) (-x)
    rw [norm_neg] at h2
    rcases le_total ‖x + y‖ ‖x‖ with hxy | hxy
    · linarith [max_eq_right hxy, h1.le.trans h2]
    · linarith [max_eq_left hxy, h1.le.trans h2]
  exact le_antisymm hle hge

private lemma untop0_padicNormAddVal_mul_units {p : ℕ} [Fact p.Prime] (u₁ u₂ : ℂ_[p]ˣ) :
    (padicNormAddVal p ℂ_[p] ((u₁ : ℂ_[p]) * (u₂ : ℂ_[p]))).untop₀ =
      (padicNormAddVal p ℂ_[p] (u₁ : ℂ_[p])).untop₀ +
        (padicNormAddVal p ℂ_[p] (u₂ : ℂ_[p])).untop₀ := by
  have h1 : (u₁ : ℂ_[p]) ≠ 0 := u₁.ne_zero
  have h2 : (u₂ : ℂ_[p]) ≠ 0 := u₂.ne_zero
  rw [(padicNormAddVal p ℂ_[p]).map_mul, padicNormAddVal_apply_of_ne_zero h1,
    padicNormAddVal_apply_of_ne_zero h2, ← WithTop.coe_add, WithTop.untop₀_coe, WithTop.untop₀_coe,
    WithTop.untop₀_coe]

/-- **Ultrametric Frobenius trace identity for Gouvêa's bound** (proved under standard Lean
axioms): if `(Φ, α₁, α₂)` is weakly admissible of Hodge–Tate weights `(1 - k, 0)` and
`min(-v_p(α₁), -v_p(α₂)) ≤ B < (k - 1) / 2`, then `tr(Φ) ≠ 0` and
`k - 1 + v_p(tr Φ) = min(-v_p(α₁), -v_p(α₂)) ≤ B`. -/
theorem trace_ne_zero_and_valuation_eq_of_slope_bound {p : ℕ} [Fact p.Prime] {k : ℤ}
    {Φ : Matrix.GeneralLinearGroup (Fin 2) ℂ_[p]} {α₁ α₂ : ℂ_[p]ˣ}
    (hadm : IsWeaklyAdmissibleFrobenius p (1 - k) 0 Φ α₁ α₂)
    {B : ℝ} (hB : B < ((k : ℝ) - 1) / 2)
    (hmin : min (-(padicNormAddVal p ℂ_[p] (α₁ : ℂ_[p])).untop₀)
      (-(padicNormAddVal p ℂ_[p] (α₂ : ℂ_[p])).untop₀) ≤ B) :
    (Φ : Matrix (Fin 2) (Fin 2) ℂ_[p]).trace ≠ 0 ∧
      (k : ℝ) - 1 + (padicNormAddVal p ℂ_[p] (Φ : Matrix (Fin 2) (Fin 2) ℂ_[p]).trace).untop₀ =
        min (-(padicNormAddVal p ℂ_[p] (α₁ : ℂ_[p])).untop₀)
          (-(padicNormAddVal p ℂ_[p] (α₂ : ℂ_[p])).untop₀) ∧
      (k : ℝ) - 1 +
        (padicNormAddVal p ℂ_[p] (Φ : Matrix (Fin 2) (Fin 2) ℂ_[p]).trace).untop₀ ≤ B := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set v₁ : ℝ := (padicNormAddVal p ℂ_[p] (α₁ : ℂ_[p])).untop₀
  set v₂ : ℝ := (padicNormAddVal p ℂ_[p] (α₂ : ℂ_[p])).untop₀
  have hv_sum : v₁ + v₂ = 1 - (k : ℝ) := by
    have hdet := hadm.2.2.1
    rw [untop0_padicNormAddVal_mul_units] at hdet
    push_cast at hdet
    linarith
  rcases le_total (-v₁) (-v₂) with hs | hs
  · have hmin_eq : min (-v₁) (-v₂) = -v₁ := min_eq_left hs
    have hs1_lt : -v₁ < ((k : ℝ) - 1) / 2 := by linarith
    have hv2_lt_v1 : v₂ < v₁ := by linarith [hs1_lt, hv_sum]
    have hnorm_lt : ‖(α₁ : ℂ_[p])‖ < ‖(α₂ : ℂ_[p])‖ := by
      rw [norm_eq_rpow_padicNormAddVal (p := p) α₁.ne_zero,
        norm_eq_rpow_padicNormAddVal (p := p) α₂.ne_zero]
      exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith [hv2_lt_v1])
    have hnorm_tr : ‖(Φ : Matrix (Fin 2) (Fin 2) ℂ_[p]).trace‖ = ‖(α₂ : ℂ_[p])‖ := by
      rw [hadm.1]
      exact norm_add_eq_right_of_norm_lt hnorm_lt
    have htr_ne : (Φ : Matrix (Fin 2) (Fin 2) ℂ_[p]).trace ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm_tr
      exact α₂.ne_zero (norm_eq_zero.mp hnorm_tr.symm)
    have hv_tr : (padicNormAddVal p ℂ_[p] (Φ : Matrix (Fin 2) (Fin 2) ℂ_[p]).trace).untop₀ =
        v₂ := by
      dsimp [v₂]
      rw [padicNormAddVal_apply_of_ne_zero htr_ne,
        padicNormAddVal_apply_of_ne_zero α₂.ne_zero, WithTop.untop₀_coe, WithTop.untop₀_coe,
        hnorm_tr]
    refine ⟨htr_ne, ?_, ?_⟩
    · rw [hv_tr, hmin_eq]; linarith
    · rw [hv_tr]; linarith
  · have hmin_eq : min (-v₁) (-v₂) = -v₂ := min_eq_right hs
    have hs2_lt : -v₂ < ((k : ℝ) - 1) / 2 := by linarith
    have hv1_lt_v2 : v₁ < v₂ := by linarith [hs2_lt, hv_sum]
    have hnorm_lt : ‖(α₂ : ℂ_[p])‖ < ‖(α₁ : ℂ_[p])‖ := by
      rw [norm_eq_rpow_padicNormAddVal (p := p) α₂.ne_zero,
        norm_eq_rpow_padicNormAddVal (p := p) α₁.ne_zero]
      exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith [hv1_lt_v2])
    have hnorm_tr : ‖(Φ : Matrix (Fin 2) (Fin 2) ℂ_[p]).trace‖ = ‖(α₁ : ℂ_[p])‖ := by
      rw [hadm.1, add_comm]
      exact norm_add_eq_right_of_norm_lt hnorm_lt
    have htr_ne : (Φ : Matrix (Fin 2) (Fin 2) ℂ_[p]).trace ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm_tr
      exact α₁.ne_zero (norm_eq_zero.mp hnorm_tr.symm)
    have hv_tr : (padicNormAddVal p ℂ_[p] (Φ : Matrix (Fin 2) (Fin 2) ℂ_[p]).trace).untop₀ =
        v₁ := by
      dsimp [v₁]
      rw [padicNormAddVal_apply_of_ne_zero htr_ne,
        padicNormAddVal_apply_of_ne_zero α₁.ne_zero, WithTop.untop₀_coe, WithTop.untop₀_coe,
        hnorm_tr]
    refine ⟨htr_ne, ?_, ?_⟩
    · rw [hv_tr, hmin_eq]; linarith
    · rw [hv_tr]; linarith

/-- **Single-hypothesis sharpness witness** (`B = (k - 1) / 2`, proved under standard Lean axioms):
at `k = 3` and `B = 1 = (3 - 1) / 2`, choosing `α₁ = p⁻¹` and `α₂ = -p⁻¹` yields a weakly
admissible Frobenius triple `(Φ, α₁, α₂)` of weights `(-2, 0)` with
`min(-v_p(α₁), -v_p(α₂)) = 1`, yet `tr(Φ) = 0`. -/
theorem exists_weaklyAdmissibleFrobenius_trace_zero_at_equal_slopes {p : ℕ} [Fact p.Prime] :
    ∃ (Φ : Matrix.GeneralLinearGroup (Fin 2) ℂ_[p]) (α₁ α₂ : ℂ_[p]ˣ),
      IsWeaklyAdmissibleFrobenius p (1 - (3 : ℤ)) 0 Φ α₁ α₂ ∧
      min (-(padicNormAddVal p ℂ_[p] (α₁ : ℂ_[p])).untop₀)
        (-(padicNormAddVal p ℂ_[p] (α₂ : ℂ_[p])).untop₀) = ((3 : ℝ) - 1) / 2 ∧
      (Φ : Matrix (Fin 2) (Fin 2) ℂ_[p]).trace = 0 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hp1).ne'
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpinv_ne : ((p : ℂ_[p])⁻¹) ≠ 0 := inv_ne_zero hp_ne
  set u₁ : ℂ_[p]ˣ := Units.mk0 ((p : ℂ_[p])⁻¹) hpinv_ne
  set u₂ : ℂ_[p]ˣ := -u₁
  have hnorm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    have hcast : (p : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (p : ℚ_[p]) := by simp
    rw [hcast, norm_algebraMap', Padic.norm_p]
  have hnorm_u1 : ‖(u₁ : ℂ_[p])‖ = (p : ℝ) := by
    change ‖((p : ℂ_[p])⁻¹)‖ = (p : ℝ)
    rw [norm_inv, hnorm_p, inv_inv]
  have hv_u1 : (padicNormAddVal p ℂ_[p] (u₁ : ℂ_[p])).untop₀ = -1 := by
    rw [padicNormAddVal_apply_of_ne_zero u₁.ne_zero, WithTop.untop₀_coe, hnorm_u1,
      div_eq_iff hlogp_ne]
    ring
  have hv_u2 : (padicNormAddVal p ℂ_[p] (u₂ : ℂ_[p])).untop₀ = -1 := by
    have hnorm_u2 : ‖(u₂ : ℂ_[p])‖ = ‖(u₁ : ℂ_[p])‖ := by
      change ‖-(u₁ : ℂ_[p])‖ = ‖(u₁ : ℂ_[p])‖
      exact norm_neg _
    rw [padicNormAddVal_apply_of_ne_zero u₂.ne_zero, WithTop.untop₀_coe, hnorm_u2, hnorm_u1,
      div_eq_iff hlogp_ne]
    ring
  refine ⟨diagGL2 u₁ u₂, u₁, u₂, ?_, ?_, ?_⟩
  · refine ⟨by simp [diagGL2], by simp [diagGL2],
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [untop0_padicNormAddVal_mul_units, hv_u1, hv_u2]; norm_num
    · rw [hv_u1]; norm_num
    · rw [hv_u1]; norm_num
    · rw [hv_u2]; norm_num
    · rw [hv_u2]; norm_num
  · rw [hv_u1, hv_u2]
    norm_num
  · simp [diagGL2, u₂]

/-! ### 4. Stretched positive ghost slopes and explicit ghost Fredholm family witnesses -/

/-- Predicate stating that an entire Fredholm family `C` over `{‖w_⋆‖ < 1}` has positive unit
slopes matching the `m`-stretched (`1 ≤ m`) positive ghost Newton polygon of `(a, s)` at every
`w_⋆`, with maximal ghost slope-`0` multiplicity `g₀`
(`0 < unitSlope (ghostNewtonPolygon p a s w_star) g₀`) and `purePositive = true` additionally
requiring zero slope-`0` multiplicity (`i₀ = 0`). -/
def HasStretchedPositiveGhostSlopes (p : ℕ) [Fact p.Prime] (a s m : ℕ) (purePositive : Bool)
    (C : EntireFredholmFamily p) : Prop :=
  1 ≤ m ∧
    ∀ w_star : ℂ_[p], ‖w_star‖ < 1 →
      ∃ i₀ g₀ : ℕ,
        (purePositive = true → i₀ = 0) ∧
        (∀ i < i₀,
          TauCeti.unitSlope
            ((C.series w_star).newtonPolygon (padicNormAddVal p ℂ_[p])) i = 0) ∧
        (∀ j < g₀, TauCeti.unitSlope (ghostNewtonPolygon p a s w_star) j = 0) ∧
        0 < TauCeti.unitSlope (ghostNewtonPolygon p a s w_star) g₀ ∧
        ∀ i : ℕ,
          TauCeti.unitSlope
            ((C.series w_star).newtonPolygon (padicNormAddVal p ℂ_[p])) (i₀ + i) =
            TauCeti.unitSlope (stretchPolygon m (ghostNewtonPolygon p a s w_star)) (m * g₀ + i)

/-- Equivalence characterizing `HasStretchedPositiveGhostSlopes p a s m purePositive C`. -/
theorem hasStretchedPositiveGhostSlopes_iff (p : ℕ) [Fact p.Prime] (a s m : ℕ)
    (purePositive : Bool) (C : EntireFredholmFamily p) :
    HasStretchedPositiveGhostSlopes p a s m purePositive C ↔
      1 ≤ m ∧
        ∀ w_star : ℂ_[p], ‖w_star‖ < 1 →
          ∃ i₀ g₀ : ℕ,
            (purePositive = true → i₀ = 0) ∧
            (∀ i < i₀,
              TauCeti.unitSlope
                ((C.series w_star).newtonPolygon (padicNormAddVal p ℂ_[p])) i = 0) ∧
            (∀ j < g₀, TauCeti.unitSlope (ghostNewtonPolygon p a s w_star) j = 0) ∧
            0 < TauCeti.unitSlope (ghostNewtonPolygon p a s w_star) g₀ ∧
            ∀ i : ℕ,
              TauCeti.unitSlope
                ((C.series w_star).newtonPolygon (padicNormAddVal p ℂ_[p])) (i₀ + i) =
                TauCeti.unitSlope (stretchPolygon m (ghostNewtonPolygon p a s w_star))
                  (m * g₀ + i) :=
  Iff.rfl

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga (ih hfs hgs) (Finset.prod_nonneg hfs) (hfa.trans hga)

private lemma norm_eval₂_ghostCoeffPoly_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a s n : ℕ)
    (w_star : ℂ_[p]) :
    ‖Polynomial.eval₂ ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
        (ghostCoeffPoly p a s n)‖ ≤
      (max ‖w_star‖ (p : ℝ)⁻¹) ^ (ghostCoeffPoly p a s n).natDegree := by
  rw [natDegree_ghostCoeffPoly, ghostCoeffPoly_eq]
  let φ := Polynomial.eval₂RingHom ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
  change ‖φ (∏ k_bullet ∈ Finset.range (ghostSupportBound p n),
    (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k_bullet : ℤ))) ^
      ghostExp p a s n k_bullet)‖ ≤ _
  rw [map_prod, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine prod_le_prod_nonneg _ (fun k _ ↦ norm_nonneg _) fun k _ ↦ ?_
  dsimp [φ]
  simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
    RingHom.comp_apply, norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  have hwk_le :
      ‖algebraMap ℚ_[p] ℂ_[p]
        ((algebraMap ℤ_[p] ℚ_[p]) (weightPoint p (ghostWeight p a s k : ℤ)))‖ ≤ (p : ℝ)⁻¹ := by
    rw [norm_algebraMap']
    exact norm_weightPoint_le hp2 (ghostWeight p a s k : ℤ)
  calc
    ‖w_star - algebraMap ℚ_[p] ℂ_[p]
        ((algebraMap ℤ_[p] ℚ_[p]) (weightPoint p (ghostWeight p a s k : ℤ)))‖
      = ‖w_star + -algebraMap ℚ_[p] ℂ_[p]
          ((algebraMap ℤ_[p] ℚ_[p]) (weightPoint p (ghostWeight p a s k : ℤ)))‖ := by
        rw [sub_eq_add_neg]
    _ ≤ max ‖w_star‖ ‖-algebraMap ℚ_[p] ℂ_[p]
          ((algebraMap ℤ_[p] ℚ_[p]) (weightPoint p (ghostWeight p a s k : ℤ)))‖ :=
        IsUltrametricDist.norm_add_le_max _ _
    _ = max ‖w_star‖ ‖algebraMap ℚ_[p] ℂ_[p]
          ((algebraMap ℤ_[p] ℚ_[p]) (weightPoint p (ghostWeight p a s k : ℤ)))‖ := by
        rw [norm_neg]
    _ ≤ max ‖w_star‖ (p : ℝ)⁻¹ := max_le_max_left _ hwk_le

private lemma natDegree_ghostCoeffPoly_ge_mul_div_six {p : ℕ} [Fact p.Prime] {a s n : ℕ}
    (hp : 5 ≤ p) (hs : s < p - 1) (hn : 12 ≤ n) :
    n * (n / 6) ≤ (ghostCoeffPoly p a s n).natDegree := by
  rw [natDegree_ghostCoeffPoly]
  have hsub : Finset.Ico n (2 * n) ⊆ Finset.range (ghostSupportBound p n) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_range, ghostSupportBound_eq]
    nlinarith
  have hdelta_nonneg : 0 ≤ deltaShift p a s := by
    rw [deltaShift_eq]
    exact Int.ediv_nonneg (by positivity) (by omega)
  have hdelta_le : deltaShift p a s ≤ 1 := by
    rw [deltaShift_eq]
    have hu : modSubOne p ((a : ℤ) + (s : ℤ)) < p - 1 := modSubOne_lt (by omega) _
    have hlt2 : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) < 2 :=
      Int.ediv_lt_of_lt_mul (by omega) (by omega)
    omega
  have ht1_nonneg : 0 ≤ urShift1 p a s := by
    rw [urShift1_eq]
    split_ifs <;> omega
  have ht2_nonneg : 0 ≤ urShift2 p a s := by
    rw [urShift2_eq]
    split_ifs <;> omega
  have hterm : ∀ k ∈ Finset.Ico n (2 * n), n / 6 ≤ ghostExp p a s n k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hn3 : (n : ℤ) < 3 * ((n : ℤ) / 3 + 1) := by omega
    have hq1 : ((k : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) ≤ (n : ℤ) / 3 := by
      have hle : (k : ℤ) - urShift1 p a s < ((n : ℤ) / 3 + 1) * ((p : ℤ) + 1) := by nlinarith
      have := Int.ediv_lt_of_lt_mul (by omega : (0 : ℤ) < (p : ℤ) + 1) hle
      omega
    have hq2 : ((k : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) ≤ (n : ℤ) / 3 := by
      have hle : (k : ℤ) - urShift2 p a s < ((n : ℤ) / 3 + 1) * ((p : ℤ) + 1) := by nlinarith
      have := Int.ediv_lt_of_lt_mul (by omega : (0 : ℤ) < (p : ℤ) + 1) hle
      omega
    have hdur : unramifiedClassicalRank p a s k ≤ 2 * ((n : ℤ) / 3) + 2 := by
      rw [unramifiedClassicalRank_eq]
      omega
    have hdiw : 2 * (n : ℤ) ≤ 2 * (k : ℤ) + 2 - 2 * deltaShift p a s := by omega
    have hn0 : n ≠ 0 := by omega
    rw [ghostExp_eq]
    simp only [hn0, ↓reduceIte]
    have hcond : unramifiedClassicalRank p a s k < (n : ℤ) ∧
        (n : ℤ) < 2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k := by
      omega
    simp only [hcond, and_self, ↓reduceIte]
    have hmin_ge : ((n / 6 : ℕ) : ℤ) ≤
        min ((n : ℤ) - unramifiedClassicalRank p a s k)
          (2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k - (n : ℤ)) := by
      rw [le_min_iff]
      omega
    omega
  calc
    n * (n / 6) = ∑ _k ∈ Finset.Ico n (2 * n), (n / 6) := by
      rw [Finset.sum_const, Nat.card_Ico, show 2 * n - n = n by omega, smul_eq_mul]
    _ ≤ ∑ k ∈ Finset.Ico n (2 * n), ghostExp p a s n k := Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.range (ghostSupportBound p n), ghostExp p a s n k :=
      Finset.sum_le_sum_of_subset hsub

/-- The Bergdall–Pollack ghost power series `G_{a, s}(w_⋆, t) = ∑_{n ≥ 0} g_n(w_⋆) t^n` viewed as
an entire Fredholm family on `{‖w_⋆‖ < 1}` (constructed under standard Lean axioms for all
`p ≥ 5`, `a : ℕ`, and `s < p - 1`). -/
noncomputable def ghostFredholmFamily (p : ℕ) [Fact p.Prime] (a s : ℕ)
    (hp : 5 ≤ p) (hs : s < p - 1) :
    EntireFredholmFamily p where
  series w_star :=
    evalGhostSeries p a s ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
  constantCoeff_eq_one w_star _ := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evalGhostSeries,
      ghostCoeffPoly_zero, Polynomial.eval₂_one]
  summable_at w_star hw t := by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hp2 : p ≠ 2 := by omega
    set r : ℝ := max ‖w_star‖ (p : ℝ)⁻¹
    have hr0 : 0 ≤ r := le_trans (norm_nonneg w_star) (le_max_left _ _)
    have hr1 : r < 1 := max_lt hw (inv_lt_one_of_one_lt₀ hp1)
    have htend : Filter.Tendsto (fun k : ℕ ↦ r ^ k * ‖t‖) Filter.atTop (nhds (0 * ‖t‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const ‖t‖
    rw [zero_mul] at htend
    have hev : ∀ᶠ k : ℕ in Filter.atTop, r ^ k * ‖t‖ < (1 / 2 : ℝ) :=
      htend.eventually (gt_mem_nhds (by norm_num))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K, hK⟩ := hev
    refine Summable.of_norm ?_
    refine (summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
    refine ⟨max 12 (6 * K), fun n hn ↦ ?_⟩
    have hn12 : 12 ≤ n := (le_max_left _ _).trans hn
    have hK_le : K ≤ n / 6 := by
      have : 6 * K ≤ n := (le_max_right _ _).trans hn
      omega
    have hdeg : n * (n / 6) ≤ (ghostCoeffPoly p a s n).natDegree :=
      natDegree_ghostCoeffPoly_ge_mul_div_six hp hs hn12
    have hcoef :
        ‖Polynomial.eval₂ ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
            (ghostCoeffPoly p a s n)‖ ≤ r ^ (n * (n / 6)) :=
      (norm_eval₂_ghostCoeffPoly_le hp2 a s n w_star).trans
        (pow_le_pow_of_le_one hr0 hr1.le hdeg)
    have hbase : r ^ (n / 6) * ‖t‖ ≤ (1 / 2 : ℝ) := (hK (n / 6) hK_le).le
    rw [Real.norm_of_nonneg (norm_nonneg _), coeff_evalGhostSeries, norm_mul, norm_pow]
    calc
      ‖Polynomial.eval₂ ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
          (ghostCoeffPoly p a s n)‖ * ‖t‖ ^ n
        ≤ r ^ (n * (n / 6)) * ‖t‖ ^ n :=
          mul_le_mul_of_nonneg_right hcoef (pow_nonneg (norm_nonneg t) n)
      _ = (r ^ (n / 6) * ‖t‖) ^ n := by rw [mul_pow, ← pow_mul, mul_comm (n / 6) n]
      _ ≤ (1 / 2 : ℝ) ^ n :=
          pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr0 _) (norm_nonneg t)) hbase n

/-- Power series specialization of `ghostFredholmFamily` at `w_⋆`. -/
@[simp]
theorem ghostFredholmFamily_series (p : ℕ) [Fact p.Prime] (a s : ℕ)
    (hp : 5 ≤ p) (hs : s < p - 1) (w_star : ℂ_[p]) :
    (ghostFredholmFamily p a s hp hs).series w_star =
      evalGhostSeries p a s ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_star := by
  rfl

private lemma stretchPolygon_one_eq (h : ℕ → WithTop ℝ) : stretchPolygon 1 h = h := by
  funext n
  have h1 := stretchPolygon_mul_right (m := 1) Nat.one_pos h n
  rw [one_mul] at h1
  rw [h1]
  cases h n <;> simp

private lemma exists_eval₂_ghostCoeffPoly_ne_zero {p : ℕ} [Fact p.Prime] {a s : ℕ}
    (hp : 5 ≤ p) (hs : s < p - 1) (w_star : ℂ_[p]) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧
      Polynomial.eval₂ ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
        (ghostCoeffPoly p a s N) ≠ 0 := by
  let ι : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])
  have hι_inj : Function.Injective ι :=
    (algebraMap ℚ_[p] ℂ_[p]).injective.comp (IsFractionRing.injective ℤ_[p] ℚ_[p])
  have hp2 : p ≠ 2 := by omega
  have hw_inj : Function.Injective fun k : ℕ ↦ ι (weightPoint p (ghostWeight p a s k : ℤ)) := by
    intro k₁ k₂ hk
    have h1 : (ghostWeight p a s k₁ : ℤ) = (ghostWeight p a s k₂ : ℤ) :=
      weightPoint_injective hp2 (hι_inj hk)
    have h2 : ghostWeight p a s k₁ = ghostWeight p a s k₂ := Int.ofNat.inj h1
    rw [ghostWeight_eq, ghostWeight_eq] at h2
    have hp1 : 0 < p - 1 := by omega
    exact mul_left_cancel₀ hp1.ne' (add_left_cancel h2)
  have hdelta_nonneg : 0 ≤ deltaShift p a s := by
    rw [deltaShift_eq]
    exact Int.ediv_nonneg (by positivity) (by omega)
  have ht1_le : urShift1 p a s ≤ (p : ℤ) := by
    rw [urShift1_eq]
    have hu : modSubOne p ((a : ℤ) + (s : ℤ)) < p - 1 := modSubOne_lt (by omega) _
    have hdl : deltaShift p a s ≤ 1 := by
      rw [deltaShift_eq]
      have hlt2 : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) < 2 :=
        Int.ediv_lt_of_lt_mul (by omega) (by omega)
      omega
    split_ifs <;> omega
  have ht2_le : urShift2 p a s ≤ 2 * (p : ℤ) := by
    rw [urShift2_eq]
    have hu : modSubOne p ((a : ℤ) + (s : ℤ)) < p - 1 := modSubOne_lt (by omega) _
    have hdl : deltaShift p a s ≤ 1 := by
      rw [deltaShift_eq]
      have hlt2 : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) < 2 :=
        Int.ediv_lt_of_lt_mul (by omega) (by omega)
      omega
    split_ifs <;> omega
  by_cases hhit : ∃ k₀ : ℕ, w_star = ι (weightPoint p (ghostWeight p a s k₀ : ℤ))
  · obtain ⟨k₀, rfl⟩ := hhit
    refine ⟨max N₀ (2 * k₀ + 4), le_max_left _ _, ?_⟩
    set N := max N₀ (2 * k₀ + 4)
    rw [ghostCoeffPoly_eq]
    let φ := Polynomial.eval₂RingHom ι (ι (weightPoint p (ghostWeight p a s k₀ : ℤ)))
    change φ (∏ k ∈ Finset.range (ghostSupportBound p N),
      (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k : ℤ))) ^
        ghostExp p a s N k) ≠ 0
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro k _
    dsimp [φ]
    simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    by_cases hkk : k = k₀
    · subst hkk
      have hexp0 : ghostExp p a s N k = 0 := by
        rw [ghostExp_eq]
        have hN0 : N ≠ 0 := by omega
        simp only [hN0, ↓reduceIte, ite_eq_right_iff]
        rintro ⟨_, hlt⟩
        exfalso
        have hq1 : -1 ≤ ((k : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) := by
          apply Int.le_ediv_of_mul_le (by omega)
          omega
        have hq2 : -2 ≤ ((k : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) := by
          apply Int.le_ediv_of_mul_le (by omega)
          omega
        have hdur : -1 ≤ unramifiedClassicalRank p a s k := by
          rw [unramifiedClassicalRank_eq]; omega
        omega
      rw [hexp0, pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ (sub_ne_zero.mpr fun heq ↦ hkk (hw_inj heq.symm))
  · refine ⟨N₀, le_rfl, ?_⟩
    rw [ghostCoeffPoly_eq]
    let φ := Polynomial.eval₂RingHom ι w_star
    change φ (∏ k ∈ Finset.range (ghostSupportBound p N₀),
      (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k : ℤ))) ^
        ghostExp p a s N₀ k) ≠ 0
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro k _
    dsimp [φ]
    simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr fun heq ↦ hhit ⟨k, heq⟩)

private lemma ghostCoeff_val_ge_deg_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a s n : ℕ)
    (w_star : ℂ_[p]) :
    ((((ghostCoeffPoly p a s n).natDegree : ℝ) *
        (-Real.log (max ‖w_star‖ (p : ℝ)⁻¹) / Real.log (p : ℝ)) : ℝ) : WithTop ℝ) ≤
      padicNormAddVal p ℂ_[p]
        (PowerSeries.coeff n
          (evalGhostSeries p a s ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p]))
            w_star)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  set r : ℝ := max ‖w_star‖ (p : ℝ)⁻¹
  rw [coeff_evalGhostSeries]
  set x : ℂ_[p] :=
    Polynomial.eval₂ ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
      (ghostCoeffPoly p a s n)
  by_cases hx : x = 0
  · rw [hx, (padicNormAddVal p ℂ_[p]).map_zero]
    exact le_top
  · rw [padicNormAddVal_apply_of_ne_zero hx, WithTop.coe_le_coe]
    have hnorm_le : ‖x‖ ≤ r ^ (ghostCoeffPoly p a s n).natDegree :=
      norm_eval₂_ghostCoeffPoly_le hp2 a s n w_star
    have hlog_le : Real.log ‖x‖ ≤ ((ghostCoeffPoly p a s n).natDegree : ℝ) * Real.log r := by
      have h1 := Real.log_le_log (norm_pos_iff.mpr hx) hnorm_le
      rwa [Real.log_pow] at h1
    have hdiv : (-Real.log r * ((ghostCoeffPoly p a s n).natDegree : ℝ)) / Real.log (p : ℝ) ≤
        -Real.log ‖x‖ / Real.log (p : ℝ) := by
      apply div_le_div_of_nonneg_right _ hlogp.le
      linarith
    have heq : ((ghostCoeffPoly p a s n).natDegree : ℝ) * (-Real.log r / Real.log (p : ℝ)) =
        (-Real.log r * ((ghostCoeffPoly p a s n).natDegree : ℝ)) / Real.log (p : ℝ) := by ring
    linarith

private lemma isAdmissible_ghostVal {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a s : ℕ)
    {w_star : ℂ_[p]} (hw : ‖w_star‖ < 1) :
    TauCeti.IsAdmissible fun n : ℕ ↦
      padicNormAddVal p ℂ_[p]
        (PowerSeries.coeff n
          (evalGhostSeries p a s ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p]))
            w_star)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  set r : ℝ := max ‖w_star‖ (p : ℝ)⁻¹
  have hr_pos : 0 < r := lt_of_lt_of_le (inv_pos.mpr (zero_lt_one.trans hp1)) (le_max_right _ _)
  have hr_lt : r < 1 := max_lt hw (inv_lt_one_of_one_lt₀ hp1)
  have hc_pos : 0 < -Real.log r / Real.log (p : ℝ) :=
    div_pos (neg_pos.mpr (Real.log_neg hr_pos hr_lt)) hlogp
  rw [TauCeti.isAdmissible_iff]
  refine ⟨0, 0, fun n ↦ ?_⟩
  have h0 : ((0 + 0 * (n : ℝ) : ℝ) : WithTop ℝ) ≤
      ((((ghostCoeffPoly p a s n).natDegree : ℝ) *
        (-Real.log r / Real.log (p : ℝ)) : ℝ) : WithTop ℝ) := by
    rw [WithTop.coe_le_coe]
    have : 0 ≤ ((ghostCoeffPoly p a s n).natDegree : ℝ) * (-Real.log r / Real.log (p : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) hc_pos.le
    linarith
  exact h0.trans (ghostCoeff_val_ge_deg_mul hp2 a s n w_star)

private lemma ghostNewtonPolygon_ne_top {p : ℕ} [Fact p.Prime] {a s : ℕ}
    (hp : 5 ≤ p) (hs : s < p - 1) {w_star : ℂ_[p]} (hw : ‖w_star‖ < 1) (n : ℕ) :
    ghostNewtonPolygon p a s w_star n ≠ ⊤ := by
  have hp2 : p ≠ 2 := by omega
  have hadm := isAdmissible_ghostVal hp2 a s hw
  obtain ⟨N, hnN, hN_ne⟩ := exists_eval₂_ghostCoeffPoly_ne_zero (a := a) hp hs w_star n
  have h0_ne : ghostNewtonPolygon p a s w_star 0 ≠ ⊤ := by
    have hle : ghostNewtonPolygon p a s w_star 0 ≤ (0 : WithTop ℝ) := by
      rw [ghostNewtonPolygon_eq]
      calc
        _ ≤ padicNormAddVal p ℂ_[p] (PowerSeries.coeff 0 _) :=
          PowerSeries.newtonPolygon_le hadm 0
        _ = (0 : WithTop ℝ) := by
          rw [coeff_evalGhostSeries, ghostCoeffPoly_zero, Polynomial.eval₂_one,
            (padicNormAddVal p ℂ_[p]).map_one]
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hle
  have hN_np_ne : ghostNewtonPolygon p a s w_star N ≠ ⊤ := by
    have hle : ghostNewtonPolygon p a s w_star N ≤
        padicNormAddVal p ℂ_[p]
          (Polynomial.eval₂ ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
            (ghostCoeffPoly p a s N)) := by
      rw [ghostNewtonPolygon_eq]
      simpa [coeff_evalGhostSeries] using PowerSeries.newtonPolygon_le hadm N
    rw [padicNormAddVal_apply_of_ne_zero hN_ne] at hle
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hle
  have hconv : TauCeti.IsConvexSeq (ghostNewtonPolygon p a s w_star) := by
    rw [ghostNewtonPolygon_eq]
    exact PowerSeries.isConvexSeq_newtonPolygon _ _
  exact hconv.ne_top_of_le_of_le h0_ne hN_np_ne (Nat.zero_le n) hnN

private lemma natDegree_ghostCoeffPoly_seven_two_zero_ge {p : ℕ} [Fact p.Prime] (hp : p = 7)
    (n : ℕ) (hn : 2 ≤ n) :
    n - 1 ≤ (ghostCoeffPoly p 2 0 n).natDegree := by
  subst hp
  by_cases h12 : 12 ≤ n
  · have h := natDegree_ghostCoeffPoly_ge_mul_div_six (p := 7) (a := 2) (s := 0) (by decide)
      (by decide) h12
    have h2 : 2 ≤ n / 6 := by omega
    have h3 : 2 * n ≤ n * (n / 6) := by nlinarith
    omega
  · interval_cases n <;>
    · rw [natDegree_ghostCoeffPoly, ghostSupportBound_eq]
      simp only [ghostExp_eq, unramifiedClassicalRank_eq, urShift1_eq, urShift2_eq, deltaShift_eq,
        modSubOne_eq]
      decide

private lemma natDegree_ghostCoeffPoly_seven_two_four_ge {p : ℕ} [Fact p.Prime] (hp : p = 7)
    (n : ℕ) :
    n ≤ (ghostCoeffPoly p 2 4 n).natDegree := by
  subst hp
  by_cases h12 : 12 ≤ n
  · have h := natDegree_ghostCoeffPoly_ge_mul_div_six (p := 7) (a := 2) (s := 4) (by decide)
      (by decide) h12
    have h2 : 2 ≤ n / 6 := by omega
    have h3 : 2 * n ≤ n * (n / 6) := by nlinarith
    omega
  · interval_cases n <;>
    · rw [natDegree_ghostCoeffPoly, ghostSupportBound_eq]
      simp only [ghostExp_eq, unramifiedClassicalRank_eq, urShift1_eq, urShift2_eq, deltaShift_eq,
        modSubOne_eq]
      decide

private lemma unitSlope_ghostNewtonPolygon_seven_two_zero {p : ℕ} [Fact p.Prime] (hp : p = 7)
    {w_star : ℂ_[p]} (hw : ‖w_star‖ < 1) :
    TauCeti.unitSlope (ghostNewtonPolygon p 2 0 w_star) 0 = 0 ∧
      0 < TauCeti.unitSlope (ghostNewtonPolygon p 2 0 w_star) 1 := by
  subst hp
  have hp1 : (1 : ℝ) < (7 : ℝ) := by norm_num
  have hlogp : 0 < Real.log (7 : ℝ) := Real.log_pos hp1
  set r : ℝ := max ‖w_star‖ (7 : ℝ)⁻¹
  have hr_pos : 0 < r := lt_of_lt_of_le (inv_pos.mpr (by norm_num)) (le_max_right _ _)
  have hr_lt : r < 1 := max_lt hw (inv_lt_one_of_one_lt₀ hp1)
  set c : ℝ := -Real.log r / Real.log (7 : ℝ)
  have hc_pos : 0 < c := div_pos (neg_pos.mpr (Real.log_neg hr_pos hr_lt)) hlogp
  have hadm := isAdmissible_ghostVal (p := 7) (by decide) 2 0 hw
  let H : ℕ → WithTop ℝ :=
    (fun n : ℕ ↦ ((0 + 0 * (n : ℝ) : ℝ) : WithTop ℝ)) ⊔
      (fun n : ℕ ↦ ((-c + c * (n : ℝ) : ℝ) : WithTop ℝ))
  have hH_conv : TauCeti.IsConvexSeq H :=
    (TauCeti.isConvexSeq_affine 0 0).sup (TauCeti.isConvexSeq_affine (-c) c)
  have hH_le : ∀ n : ℕ, H n ≤
      padicNormAddVal 7 ℂ_[7]
        (PowerSeries.coeff n
          (evalGhostSeries 7 2 0 ((algebraMap ℚ_[7] ℂ_[7]).comp (algebraMap ℤ_[7] ℚ_[7]))
            w_star)) := by
    intro n
    have hval := ghostCoeff_val_ge_deg_mul (p := 7) (by decide) 2 0 n w_star
    refine sup_le ?_ ?_
    · have h0 : ((0 + 0 * (n : ℝ) : ℝ) : WithTop ℝ) ≤
          ((((ghostCoeffPoly 7 2 0 n).natDegree : ℝ) * c : ℝ) : WithTop ℝ) := by
        rw [WithTop.coe_le_coe]
        have : 0 ≤ ((ghostCoeffPoly 7 2 0 n).natDegree : ℝ) * c :=
          mul_nonneg (Nat.cast_nonneg _) hc_pos.le
        linarith
      exact h0.trans hval
    · by_cases hn2 : 2 ≤ n
      · have hdeg := natDegree_ghostCoeffPoly_seven_two_zero_ge rfl n hn2
        have hle : ((-c + c * (n : ℝ) : ℝ) : WithTop ℝ) ≤
            ((((ghostCoeffPoly 7 2 0 n).natDegree : ℝ) * c : ℝ) : WithTop ℝ) := by
          rw [WithTop.coe_le_coe]
          have hcast : ((n : ℝ) - 1) ≤ ((ghostCoeffPoly 7 2 0 n).natDegree : ℝ) := by
            have h1 : ((n - 1 : ℕ) : ℝ) ≤ ((ghostCoeffPoly 7 2 0 n).natDegree : ℝ) := by
              exact_mod_cast hdeg
            have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            linarith
          nlinarith
        exact hle.trans hval
      · have hle : ((-c + c * (n : ℝ) : ℝ) : WithTop ℝ) ≤
            ((((ghostCoeffPoly 7 2 0 n).natDegree : ℝ) * c : ℝ) : WithTop ℝ) := by
          rw [WithTop.coe_le_coe]
          have hn1 : (n : ℝ) ≤ 1 := by
            have : n ≤ 1 := by omega
            exact_mod_cast this
          have h0 : 0 ≤ ((ghostCoeffPoly 7 2 0 n).natDegree : ℝ) * c :=
            mul_nonneg (Nat.cast_nonneg _) hc_pos.le
          nlinarith
        exact hle.trans hval
  have hH_np : H ≤ ghostNewtonPolygon 7 2 0 w_star := by
    rw [ghostNewtonPolygon_eq]
    exact PowerSeries.le_newtonPolygon hH_conv hH_le
  have hnp0 : ghostNewtonPolygon 7 2 0 w_star 0 = (0 : WithTop ℝ) := by
    apply le_antisymm
    · rw [ghostNewtonPolygon_eq]
      calc
        _ ≤ padicNormAddVal 7 ℂ_[7] (PowerSeries.coeff 0 _) :=
          PowerSeries.newtonPolygon_le hadm 0
        _ = (0 : WithTop ℝ) := by
          rw [coeff_evalGhostSeries, ghostCoeffPoly_zero, Polynomial.eval₂_one,
            (padicNormAddVal 7 ℂ_[7]).map_one]
    · have h0 := hH_np 0
      exact le_trans (by simp [H]) h0
  have hnp1 : ghostNewtonPolygon 7 2 0 w_star 1 = (0 : WithTop ℝ) := by
    apply le_antisymm
    · rw [ghostNewtonPolygon_eq]
      calc
        _ ≤ padicNormAddVal 7 ℂ_[7] (PowerSeries.coeff 1 _) :=
          PowerSeries.newtonPolygon_le hadm 1
        _ = (0 : WithTop ℝ) := by
          rw [coeff_evalGhostSeries, ghostCoeffPoly_seven_two_zero_one rfl, Polynomial.eval₂_one,
            (padicNormAddVal 7 ℂ_[7]).map_one]
    · have h1 := hH_np 1
      exact le_trans (by simp [H]) h1
  have hnp2_ne : ghostNewtonPolygon 7 2 0 w_star 2 ≠ ⊤ :=
    ghostNewtonPolygon_ne_top (by decide) (by decide) hw 2
  obtain ⟨y₂, hy₂⟩ := WithTop.ne_top_iff_exists.mp hnp2_ne
  have hy₂_ge : c ≤ y₂ := by
    have h2 := hH_np 2
    rw [← hy₂] at h2
    have hH2 : (c : WithTop ℝ) ≤ H 2 := by
      refine le_trans ?_ (le_sup_right : _ ≤ H 2)
      rw [WithTop.coe_le_coe]
      push_cast
      linarith
    exact WithTop.coe_le_coe.mp (hH2.trans h2)
  constructor
  · rw [TauCeti.unitSlope_def, hnp0, hnp1]
    simp
  · rw [TauCeti.unitSlope_def, hnp1, ← hy₂, WithTop.untop₀_coe]
    simpa using hc_pos.trans_le hy₂_ge

private lemma unitSlope_ghostNewtonPolygon_seven_two_four_zero {p : ℕ} [Fact p.Prime] (hp : p = 7)
    {w_star : ℂ_[p]} (hw : ‖w_star‖ < 1) :
    0 < TauCeti.unitSlope (ghostNewtonPolygon p 2 4 w_star) 0 := by
  subst hp
  have hp1 : (1 : ℝ) < (7 : ℝ) := by norm_num
  have hlogp : 0 < Real.log (7 : ℝ) := Real.log_pos hp1
  set r : ℝ := max ‖w_star‖ (7 : ℝ)⁻¹
  have hr_pos : 0 < r := lt_of_lt_of_le (inv_pos.mpr (by norm_num)) (le_max_right _ _)
  have hr_lt : r < 1 := max_lt hw (inv_lt_one_of_one_lt₀ hp1)
  set c : ℝ := -Real.log r / Real.log (7 : ℝ)
  have hc_pos : 0 < c := div_pos (neg_pos.mpr (Real.log_neg hr_pos hr_lt)) hlogp
  have hadm := isAdmissible_ghostVal (p := 7) (by decide) 2 4 hw
  let H : ℕ → WithTop ℝ := fun n : ℕ ↦ ((0 + c * (n : ℝ) : ℝ) : WithTop ℝ)
  have hH_conv : TauCeti.IsConvexSeq H := TauCeti.isConvexSeq_affine 0 c
  have hH_le : ∀ n : ℕ, H n ≤
      padicNormAddVal 7 ℂ_[7]
        (PowerSeries.coeff n
          (evalGhostSeries 7 2 4 ((algebraMap ℚ_[7] ℂ_[7]).comp (algebraMap ℤ_[7] ℚ_[7]))
            w_star)) := by
    intro n
    have hval := ghostCoeff_val_ge_deg_mul (p := 7) (by decide) 2 4 n w_star
    have hdeg := natDegree_ghostCoeffPoly_seven_two_four_ge rfl n
    have hle : H n ≤ ((((ghostCoeffPoly 7 2 4 n).natDegree : ℝ) * c : ℝ) : WithTop ℝ) := by
      change ((0 + c * (n : ℝ) : ℝ) : WithTop ℝ) ≤
        ((((ghostCoeffPoly 7 2 4 n).natDegree : ℝ) * c : ℝ) : WithTop ℝ)
      rw [WithTop.coe_le_coe]
      have hcast : (n : ℝ) ≤ ((ghostCoeffPoly 7 2 4 n).natDegree : ℝ) := by exact_mod_cast hdeg
      nlinarith
    exact hle.trans hval
  have hH_np : H ≤ ghostNewtonPolygon 7 2 4 w_star := by
    rw [ghostNewtonPolygon_eq]
    exact PowerSeries.le_newtonPolygon hH_conv hH_le
  have hnp0 : ghostNewtonPolygon 7 2 4 w_star 0 = (0 : WithTop ℝ) := by
    apply le_antisymm
    · rw [ghostNewtonPolygon_eq]
      calc
        _ ≤ padicNormAddVal 7 ℂ_[7] (PowerSeries.coeff 0 _) :=
          PowerSeries.newtonPolygon_le hadm 0
        _ = (0 : WithTop ℝ) := by
          rw [coeff_evalGhostSeries, ghostCoeffPoly_zero, Polynomial.eval₂_one,
            (padicNormAddVal 7 ℂ_[7]).map_one]
    · have h0 := hH_np 0
      simpa [H] using h0
  have hnp1_ne : ghostNewtonPolygon 7 2 4 w_star 1 ≠ ⊤ :=
    ghostNewtonPolygon_ne_top (by decide) (by decide) hw 1
  obtain ⟨y₁, hy₁⟩ := WithTop.ne_top_iff_exists.mp hnp1_ne
  have hy₁_ge : c ≤ y₁ := by
    have h1 := hH_np 1
    rw [← hy₁] at h1
    have hH1 : (c : WithTop ℝ) = H 1 := by simp [H]
    rw [← hH1] at h1
    exact WithTop.coe_le_coe.mp h1
  rw [TauCeti.unitSlope_def, hnp0, ← hy₁, WithTop.untop₀_coe]
  simpa using hc_pos.trans_le hy₁_ge

/-- **Non-degenerate ghost Fredholm family witness (`purePositive = false`, proved under standard
Lean axioms)**: at `(p, a, s) = (7, 2, 0)`, the Bergdall–Pollack ghost Fredholm family `G_{2, 0}`
satisfies `HasStretchedPositiveGhostSlopes 7 2 0 1 false` on `{‖w_⋆‖ < 1}` with `i₀ = g₀ = 1`. -/
theorem hasStretchedPositiveGhostSlopes_false_seven_two_zero {p : ℕ} [Fact p.Prime] (hp : p = 7) :
    HasStretchedPositiveGhostSlopes p 2 0 1 false
      (ghostFredholmFamily p 2 0 (by omega) (by omega)) := by
  subst hp
  refine ⟨le_rfl, fun w_star hw ↦ ?_⟩
  obtain ⟨h0, h1⟩ := unitSlope_ghostNewtonPolygon_seven_two_zero rfl hw
  refine ⟨1, 1, by simp, ?_, ?_, h1, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [ghostFredholmFamily_series, ghostNewtonPolygon_eq] using h0
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact h0
  · intro i
    simp [ghostFredholmFamily_series, ghostNewtonPolygon_eq, stretchPolygon_one_eq]

/-- **Sharpness refutation (`purePositive = true` at `(7, 2, 0)`, proved under standard Lean
axioms)**: because `g_1^{(1 × ω^2)} = 1` creates a slope-`0` segment at index `0` and maximality
forces `0 < unitSlope (ghostNewtonPolygon 7 2 0 w_star) g₀`, the ghost Fredholm family `G_{2, 0}`
does not satisfy `HasStretchedPositiveGhostSlopes 7 2 0 1 true`. -/
theorem not_hasStretchedPositiveGhostSlopes_true_seven_two_zero {p : ℕ} [Fact p.Prime]
    (hp : p = 7) :
    ¬ HasStretchedPositiveGhostSlopes p 2 0 1 true
      (ghostFredholmFamily p 2 0 (by omega) (by omega)) := by
  subst hp
  intro h
  obtain ⟨i₀, g₀, hi₀, _, _, hg₀_pos, hslope⟩ := h.2 0 (by simp)
  have hi₀0 : i₀ = 0 := hi₀ rfl
  have hmatch := hslope 0
  simp only [hi₀0, one_mul, add_zero, ghostFredholmFamily_series,
    stretchPolygon_one_eq] at hmatch
  rw [← ghostNewtonPolygon_eq] at hmatch
  have h0 : TauCeti.unitSlope (ghostNewtonPolygon 7 2 0 (0 : ℂ_[7])) 0 = 0 :=
    (unitSlope_ghostNewtonPolygon_seven_two_zero rfl (by simp)).1
  linarith

/-- **Non-degenerate pure-positive ghost Fredholm family witness (`purePositive = true`, proved
under standard Lean axioms)**: at `(p, a, s) = (7, 2, 4)`, `deg g_n ≥ n` for all `n`, so the
Bergdall–Pollack ghost Fredholm family `G_{2, 4}` has zero slope-`0` multiplicity (`i₀ = g₀ = 0`)
and satisfies `HasStretchedPositiveGhostSlopes 7 2 4 1 true` on `{‖w_⋆‖ < 1}`. -/
theorem hasStretchedPositiveGhostSlopes_true_seven_two_four {p : ℕ} [Fact p.Prime] (hp : p = 7) :
    HasStretchedPositiveGhostSlopes p 2 4 1 true
      (ghostFredholmFamily p 2 4 (by omega) (by omega)) := by
  subst hp
  refine ⟨le_rfl, fun w_star hw ↦ ?_⟩
  have h0 := unitSlope_ghostNewtonPolygon_seven_two_four_zero rfl hw
  refine ⟨0, 0, fun _ ↦ rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
    fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, h0, fun i ↦ ?_⟩
  simp [ghostFredholmFamily_series, ghostNewtonPolygon_eq, stretchPolygon_one_eq]

end PaperLib.GaloisRepresentation.Trianguline
