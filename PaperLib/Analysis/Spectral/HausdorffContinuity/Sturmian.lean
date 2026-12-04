module

public import PaperLib.Analysis.Spectral.HausdorffContinuity.Basic
public import PaperLib.Analysis.Spectral.JacobiPurity
public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

import PaperLib.Analysis.UnboundedOperator.RealMultiplication
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Sturmian Schrödinger Operators, Free Laplacian Purity, and Point-Defect Sharpness

This module develops the Diophantine, dynamical, and operator-theoretic foundations (under standard
Lean axioms) of whole-line Sturmian discrete Schrödinger operators on `ℓ²(ℤ; ℂ)` together with the
zero-coupling Fourier-analytic base case and the rank-one point-defect sharpness counterexample for
`α`-Hausdorff spectral continuity:

1. **Badly approximable circle rotation numbers (`PaperLib.AddCircle`)**: lift-invariant predicate
   `PaperLib.AddCircle.IsBadlyApproximable` on `AddCircle (1 : ℝ)` via `TauCeti.BadlyApproximable`,
   irrationality and open-interval `(0, 1)` bounds on canonical `[0, 1)` representatives, rational
   and integer shift invariance, and concrete quadratic-irrational witnesses (`√2`, golden ratio).
2. **Sturmian potentials and Schrödinger operators (`PaperLib.JacobiOperator`)**: bounded
   potentials `sturmianPotential lam θ β` on `ℤ` with coordinate
   `λ · 1_{[1 - {θ}, 1)}({n θ + β})`, whole-line self-adjoint operators
   `sturmianSchrodinger lam θ β`, real-lift fractional-part formulas, norm bounds, degenerate
   zero-coupling and zero-frequency reductions, and bilateral-shift covariance.
3. **Free discrete Laplacian purity and point-defect obstruction (`PaperLib.JacobiOperator`)**:
   - exact operator norm `‖discreteSchrodinger 0‖ = 2` and unitary Fourier intertwining of
     `discreteSchrodinger 0` with multiplication by `ξ ↦ 2 cos(2π ξ)` on `L²(ℝ / ℤ)`, yielding
     `(schrodingerSpectralPVM 0).absolutelyContinuousSubspace = ⊤` and pure `α`-Hausdorff
     continuity for every `α ≤ 1`;
   - for every nonzero coupling `V ≠ 0`, explicit construction of the normalizable bound state
     `u_n = r_V ^ |n|` of the rank-one point-defect operator `discreteSchrodinger (lp.single ⊤ 0 V)`
     at energy `E_V = sgn(V) √(4 + V²)`, refuting `α`-Hausdorff continuity for every `α > 0`.

## Main declarations

- Circle Diophantine rotation numbers (`PaperLib.AddCircle`): `IsBadlyApproximable`,
  `isBadlyApproximable_def`, `isBadlyApproximable_iff`, `isBadlyApproximable_coe_iff`,
  `not_isBadlyApproximable_ratCast`, `not_isBadlyApproximable_zero`,
  `IsBadlyApproximable.ne_zero`, `IsBadlyApproximable.irrational_coe_equivIco`,
  `IsBadlyApproximable.coe_equivIco_mem_Ioo`, `isBadlyApproximable_neg_iff`,
  `isBadlyApproximable_add_ratCast_iff`, `isBadlyApproximable_coe_sqrt_two`,
  `isBadlyApproximable_coe_goldenRatio`.
- Sturmian potentials and Schrödinger operators (`PaperLib.JacobiOperator`): `sturmianPotential`,
  `sturmianPotential_def`, `sturmianPotential_apply`, `sturmianPotential_coe_apply`,
  `sturmianPotential_zero_left`, `sturmianPotential_zero_theta`, `norm_sturmianPotential_le`,
  `sturmianPotential_add_theta_apply`, `sturmianSchrodinger`, `sturmianSchrodinger_def`,
  `sturmianSchrodinger_apply`, `sturmianSchrodinger_zero_left`, `sturmianSchrodinger_zero_theta`,
  `isSelfAdjoint_sturmianSchrodinger`, `norm_sturmianSchrodinger_le`,
  `sturmianSchrodinger_add_theta`, `schrodingerSpectralPVM_sturmianPotential_add_theta`.
- Free discrete Laplacian and point-defect sharpness (`PaperLib.JacobiOperator`):
  `norm_discreteSchrodinger_zero`, `absolutelyContinuousSubspace_schrodingerSpectralPVM_zero`,
  `isPurelyAbsolutelyContinuousOn_schrodingerSpectralPVM_zero`,
  `purePointSubspace_schrodingerSpectralPVM_zero`,
  `isPurelyHausdorffContinuous_schrodingerSpectralPVM_zero`,
  `isPurelyHausdorffContinuous_sturmianPotential_zero_left`,
  `isPurelyHausdorffContinuous_sturmianPotential_zero_theta`, `pointDefectPotential`,
  `pointDefectEigenvalue`, `pointDefectDecayRatio`, `pointDefectEigenvector`,
  `discreteSchrodinger_pointDefectPotential_eigenvector`,
  `discreteSchrodinger_single_zero_eigenvector`,
  `pointDefectEigenvector_notMem_hausdorffContinuousSubspace`,
  `not_isPurelyHausdorffContinuous_pointDefectPotential`,
  `not_isPurelyHausdorffContinuous_single_zero`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace

/-! ### 1. Badly Approximable Rotation Numbers on `AddCircle (1 : ℝ)` -/

private lemma coe_equivIco_one_zero_mk (x : ℝ) :
    (_root_.AddCircle.equivIco (1 : ℝ) 0 (x : AddCircle (1 : ℝ)) : ℝ) = Int.fract x := by
  simp [_root_.AddCircle.coe_equivIco_mk_apply]

namespace PaperLib.AddCircle

open _root_.AddCircle

/-- A rotation number `θ : AddCircle (1 : ℝ)` is *badly approximable* (equivalently, irrational of
bounded continued-fraction partial quotients / bounded Sturmian density) if its canonical
representative in `[0, 1)` satisfies `TauCeti.BadlyApproximable`. -/
def IsBadlyApproximable (θ : AddCircle (1 : ℝ)) : Prop :=
  TauCeti.BadlyApproximable (_root_.AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)

/-- Definitional equality for `PaperLib.AddCircle.IsBadlyApproximable`. -/
theorem isBadlyApproximable_def (θ : AddCircle (1 : ℝ)) :
    IsBadlyApproximable θ =
      TauCeti.BadlyApproximable (_root_.AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) := (rfl)

/-- Unfolding equivalence for `PaperLib.AddCircle.IsBadlyApproximable`. -/
@[grind =] theorem isBadlyApproximable_iff (θ : AddCircle (1 : ℝ)) :
    IsBadlyApproximable θ ↔
      TauCeti.BadlyApproximable (_root_.AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) :=
  (Iff.rfl)

/-- Lift-invariance of `PaperLib.AddCircle.IsBadlyApproximable`: the projection
`(x : AddCircle (1 : ℝ))` of a real number `x` is badly approximable on the unit circle if and only
if `x` is badly approximable in `ℝ`. -/
@[simp]
theorem isBadlyApproximable_coe_iff (x : ℝ) :
    IsBadlyApproximable (x : AddCircle (1 : ℝ)) ↔ TauCeti.BadlyApproximable x := by
  rw [isBadlyApproximable_iff, coe_equivIco_one_zero_mk, Int.fract]
  have hshift : x - (⌊x⌋ : ℝ) = x + ((-⌊x⌋ : ℚ) : ℝ) := by push_cast; ring
  rw [hshift, TauCeti.badlyApproximable_add_ratCast_iff]

/-- Rational projections on `AddCircle (1 : ℝ)` are never badly approximable. -/
theorem not_isBadlyApproximable_ratCast (r : ℚ) :
    ¬ IsBadlyApproximable ((r : ℝ) : AddCircle (1 : ℝ)) := by
  rw [isBadlyApproximable_coe_iff]
  exact Rat.not_badlyApproximable r

/-- The zero rotation `0 : AddCircle (1 : ℝ)` is not badly approximable. -/
@[simp]
theorem not_isBadlyApproximable_zero :
    ¬ IsBadlyApproximable (0 : AddCircle (1 : ℝ)) := by
  simpa using not_isBadlyApproximable_ratCast 0

/-- Every badly approximable rotation number on `AddCircle (1 : ℝ)` is nonzero. -/
theorem IsBadlyApproximable.ne_zero {θ : AddCircle (1 : ℝ)} (hθ : IsBadlyApproximable θ) :
    θ ≠ 0 :=
  fun h0 ↦ not_isBadlyApproximable_zero (h0 ▸ hθ)

/-- The canonical `[0, 1)` representative of a badly approximable element of `AddCircle (1 : ℝ)` is
irrational. -/
theorem IsBadlyApproximable.irrational_coe_equivIco {θ : AddCircle (1 : ℝ)}
    (hθ : IsBadlyApproximable θ) :
    Irrational (_root_.AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) :=
  hθ.irrational

/-- The canonical `[0, 1)` representative of a badly approximable element of `AddCircle (1 : ℝ)`
lies strictly inside `(0, 1)`. -/
theorem IsBadlyApproximable.coe_equivIco_mem_Ioo {θ : AddCircle (1 : ℝ)}
    (hθ : IsBadlyApproximable θ) :
    (_root_.AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := (_root_.AddCircle.equivIco (1 : ℝ) 0 θ).2
  exact ⟨lt_of_le_of_ne h0 hθ.irrational.ne_zero.symm, by linarith⟩

/-- Negation on `AddCircle (1 : ℝ)` preserves `IsBadlyApproximable`. -/
@[simp]
theorem isBadlyApproximable_neg_iff {θ : AddCircle (1 : ℝ)} :
    IsBadlyApproximable (-θ) ↔ IsBadlyApproximable θ := by
  induction θ using QuotientAddGroup.induction_on with | H x =>
  rw [← QuotientAddGroup.mk_neg, isBadlyApproximable_coe_iff, isBadlyApproximable_coe_iff,
    TauCeti.badlyApproximable_neg_iff]

/-- Translating by a rational angle `(r : ℝ)` on `AddCircle (1 : ℝ)` preserves
`IsBadlyApproximable`. -/
@[simp]
theorem isBadlyApproximable_add_ratCast_iff {θ : AddCircle (1 : ℝ)} (r : ℚ) :
    IsBadlyApproximable (θ + ((r : ℝ) : AddCircle (1 : ℝ))) ↔ IsBadlyApproximable θ := by
  induction θ using QuotientAddGroup.induction_on with | H x =>
  rw [← QuotientAddGroup.mk_add, isBadlyApproximable_coe_iff, isBadlyApproximable_coe_iff,
    TauCeti.badlyApproximable_add_ratCast_iff]

/-- Concrete Diophantine witness: `((√2 : ℝ) : AddCircle (1 : ℝ))` is badly approximable. -/
theorem isBadlyApproximable_coe_sqrt_two :
    IsBadlyApproximable ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) :=
  (isBadlyApproximable_coe_iff (Real.sqrt 2)).2 TauCeti.badlyApproximable_sqrt_two

/-- Concrete Diophantine witness: the golden-ratio rotation
`((Real.goldenRatio : ℝ) : AddCircle (1 : ℝ))` is badly approximable. -/
theorem isBadlyApproximable_coe_goldenRatio :
    IsBadlyApproximable ((Real.goldenRatio : ℝ) : AddCircle (1 : ℝ)) := by
  rw [isBadlyApproximable_coe_iff]
  refine Real.goldenRatio_irrational.badlyApproximable_of_aeval_eq_zero
    (f := Polynomial.X ^ 2 - Polynomial.X - 1) ?_ ?_ ?_
  · intro h
    have hc := congr_arg (fun p : Polynomial ℤ ↦ p.coeff 2) h
    simp [Polynomial.coeff_X, Polynomial.coeff_one] at hc
  · compute_degree!
  · simp [Real.goldenRatio_sq]

end PaperLib.AddCircle

/-! ### 2. Sturmian Potentials and Discrete Schrödinger Operators -/

namespace PaperLib.JacobiOperator

open _root_.JacobiOperator PaperLib.ProjValMeasure PaperLib.MeasureTheory.Measure

section SturmianOperators

/-- The bounded Sturmian quasicrystal potential `V_{λ, θ, β} ∈ ℓ^∞(ℤ; ℝ)` with coupling `lam : ℝ`,
circle rotation number `θ : AddCircle (1 : ℝ)`, and phase `β : AddCircle (1 : ℝ)`, taking value
`lam` when the canonical `[0, 1)` representative of `n • θ + β` lies in `[1 - {θ}, 1)` and `0`
otherwise. -/
def sturmianPotential (lam : ℝ) (θ β : AddCircle (1 : ℝ)) : lp (fun _ : ℤ ↦ ℝ) ⊤ :=
  ⟨fun n : ℤ ↦
    if 1 - (_root_.AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) ≤
        (_root_.AddCircle.equivIco (1 : ℝ) 0 (n • θ + β) : ℝ) then
      lam
    else
      0,
    memℓp_infty ⟨|lam|, by rintro _ ⟨n, rfl⟩; dsimp only; split_ifs <;> simp⟩⟩

/-- Definitional equality for the underlying sequence of `sturmianPotential`. -/
theorem sturmianPotential_def (lam : ℝ) (θ β : AddCircle (1 : ℝ)) :
    (sturmianPotential lam θ β : ℤ → ℝ) = fun n : ℤ ↦
      if 1 - (_root_.AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) ≤
          (_root_.AddCircle.equivIco (1 : ℝ) 0 (n • θ + β) : ℝ) then lam else 0 := (rfl)

/-- Coordinate evaluation of `sturmianPotential lam θ β` at site `n : ℤ`. -/
@[simp, grind =] theorem sturmianPotential_apply (lam : ℝ) (θ β : AddCircle (1 : ℝ)) (n : ℤ) :
    sturmianPotential lam θ β n =
      if 1 - (_root_.AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) ≤
          (_root_.AddCircle.equivIco (1 : ℝ) 0 (n • θ + β) : ℝ) then lam else 0 := (rfl)

/-- Real-lift formula for `sturmianPotential`: for real parameters `θ₀, β₀ : ℝ`, the `n`-th site
value equals `Set.indicator (Set.Ico (1 - Int.fract θ₀) 1) (fun _ ↦ lam) (Int.fract (n * θ₀ + β₀))`.
-/
theorem sturmianPotential_coe_apply (lam θ₀ β₀ : ℝ) (n : ℤ) :
    sturmianPotential lam (θ₀ : AddCircle (1 : ℝ)) (β₀ : AddCircle (1 : ℝ)) n =
      Set.indicator (Set.Ico (1 - Int.fract θ₀) 1) (fun _ ↦ lam)
        (Int.fract ((n : ℝ) * θ₀ + β₀)) := by
  have hθ := coe_equivIco_one_zero_mk θ₀
  have horb_eq : n • (θ₀ : AddCircle (1 : ℝ)) + (β₀ : AddCircle (1 : ℝ)) =
      (((n : ℝ) * θ₀ + β₀ : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, ← QuotientAddGroup.mk_add]
  have horb : (_root_.AddCircle.equivIco (1 : ℝ) 0
        (n • (θ₀ : AddCircle (1 : ℝ)) + (β₀ : AddCircle (1 : ℝ))) : ℝ) =
      Int.fract ((n : ℝ) * θ₀ + β₀) := by
    rw [horb_eq]; exact coe_equivIco_one_zero_mk ((n : ℝ) * θ₀ + β₀)
  rw [sturmianPotential_apply, hθ, horb]
  have hlt1 : Int.fract ((n : ℝ) * θ₀ + β₀) < 1 := Int.fract_lt_one _
  split_ifs with hle
  · exact (Set.indicator_of_mem (s := Set.Ico (1 - Int.fract θ₀) 1) ⟨hle, hlt1⟩
      (fun _ ↦ lam)).symm
  · exact (Set.indicator_of_notMem (s := Set.Ico (1 - Int.fract θ₀) 1)
      (fun hmem ↦ hle hmem.1) (fun _ ↦ lam)).symm

/-- Every coordinate of `sturmianPotential lam θ β` belongs to `{0, lam}`. -/
theorem sturmianPotential_apply_eq_zero_or_eq (lam : ℝ) (θ β : AddCircle (1 : ℝ)) (n : ℤ) :
    sturmianPotential lam θ β n = 0 ∨ sturmianPotential lam θ β n = lam := by
  rw [sturmianPotential_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- At zero coupling `lam = 0`, the Sturmian potential vanishes identically. -/
@[simp] theorem sturmianPotential_zero_left (θ β : AddCircle (1 : ℝ)) :
    sturmianPotential 0 θ β = 0 := by ext n; simp [sturmianPotential_apply]

/-- At zero rotation number `θ = 0`, the interval `[1 - {0}, 1) = [1, 1)` is empty, so
`sturmianPotential lam 0 β` vanishes identically. -/
@[simp] theorem sturmianPotential_zero_theta (lam : ℝ) (β : AddCircle (1 : ℝ)) :
    sturmianPotential lam 0 β = 0 := by
  ext n
  rw [sturmianPotential_apply, lp.coeFn_zero, Pi.zero_apply]
  have h0 : (_root_.AddCircle.equivIco (1 : ℝ) 0 (0 : AddCircle (1 : ℝ)) : ℝ) = 0 := by
    rw [← QuotientAddGroup.mk_zero, coe_equivIco_one_zero_mk, Int.fract_zero]
  have hlt : (_root_.AddCircle.equivIco (1 : ℝ) 0 (n • (0 : AddCircle (1 : ℝ)) + β) : ℝ) < 1 := by
    linarith [(_root_.AddCircle.equivIco (1 : ℝ) 0 (n • (0 : AddCircle (1 : ℝ)) + β)).2.2]
  rw [h0, sub_zero]
  exact ite_eq_right_iff.2 fun hle ↦ absurd hlt (not_lt.2 hle)

/-- Supremum norm bound `‖sturmianPotential lam θ β‖ ≤ |lam|`. -/
theorem norm_sturmianPotential_le (lam : ℝ) (θ β : AddCircle (1 : ℝ)) :
    ‖sturmianPotential lam θ β‖ ≤ |lam| :=
  lp.norm_le_of_forall_le (abs_nonneg lam) fun n ↦ by
    rw [sturmianPotential_apply]; split_ifs <;> simp

/-- Shift covariance of `sturmianPotential` under advancing the phase `β` by `θ`. -/
theorem sturmianPotential_add_theta_apply (lam : ℝ) (θ β : AddCircle (1 : ℝ)) (n : ℤ) :
    sturmianPotential lam θ (β + θ) n = sturmianPotential lam θ β (n + 1) := by
  simp only [sturmianPotential_apply]
  have heq : n • θ + (β + θ) = (n + 1) • θ + β := by
    rw [add_zsmul, one_zsmul]; abel
  rw [heq]

/-- Iterated shift covariance of `sturmianPotential` under advancing `β` by `k • θ`. -/
theorem sturmianPotential_add_zsmul_apply (lam : ℝ) (θ β : AddCircle (1 : ℝ)) (k n : ℤ) :
    sturmianPotential lam θ (β + k • θ) n = sturmianPotential lam θ β (n + k) := by
  simp only [sturmianPotential_apply]
  have heq : n • θ + (β + k • θ) = (n + k) • θ + β := by
    rw [add_zsmul]; abel
  rw [heq]

/-- The whole-line Sturmian discrete Schrödinger operator `H_{λ, θ, β} = Δ_ℤ + V_{λ, θ, β}` acting
on `ℓ²(ℤ; ℂ)`. -/
def sturmianSchrodinger (lam : ℝ) (θ β : AddCircle (1 : ℝ)) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  discreteSchrodinger (sturmianPotential lam θ β)

/-- Definitional equality for `sturmianSchrodinger`. -/
theorem sturmianSchrodinger_def (lam : ℝ) (θ β : AddCircle (1 : ℝ)) :
    sturmianSchrodinger lam θ β = discreteSchrodinger (sturmianPotential lam θ β) := (rfl)

/-- Coordinate evaluation of `sturmianSchrodinger lam θ β` on `ℓ²(ℤ; ℂ)`. -/
@[simp, grind =] theorem sturmianSchrodinger_apply (lam : ℝ) (θ β : AddCircle (1 : ℝ))
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    sturmianSchrodinger lam θ β ψ n =
      ψ (n + 1) + (sturmianPotential lam θ β n : ℂ) * ψ n + ψ (n - 1) := by
  rw [sturmianSchrodinger_def, discreteSchrodinger_apply]

/-- At zero coupling `lam = 0`, `sturmianSchrodinger 0 θ β` reduces to `discreteSchrodinger 0`. -/
@[simp] theorem sturmianSchrodinger_zero_left (θ β : AddCircle (1 : ℝ)) :
    sturmianSchrodinger 0 θ β = discreteSchrodinger 0 := by
  rw [sturmianSchrodinger_def, sturmianPotential_zero_left]

/-- At zero rotation number `θ = 0`, `sturmianSchrodinger lam 0 β` reduces to
`discreteSchrodinger 0`. -/
@[simp] theorem sturmianSchrodinger_zero_theta (lam : ℝ) (β : AddCircle (1 : ℝ)) :
    sturmianSchrodinger lam 0 β = discreteSchrodinger 0 := by
  rw [sturmianSchrodinger_def, sturmianPotential_zero_theta]

/-- Every Sturmian discrete Schrödinger operator `sturmianSchrodinger lam θ β` is self-adjoint on
`ℓ²(ℤ; ℂ)`. -/
theorem isSelfAdjoint_sturmianSchrodinger (lam : ℝ) (θ β : AddCircle (1 : ℝ)) :
    IsSelfAdjoint (sturmianSchrodinger lam θ β) := by
  rw [sturmianSchrodinger_def, discreteSchrodinger_def]
  exact isSelfAdjoint_jacobiOperator 1 (sturmianPotential lam θ β)

/-- Operator-norm bound `‖sturmianSchrodinger lam θ β‖ ≤ |lam| + 2`. -/
theorem norm_sturmianSchrodinger_le (lam : ℝ) (θ β : AddCircle (1 : ℝ)) :
    ‖sturmianSchrodinger lam θ β‖ ≤ |lam| + 2 := by
  rw [sturmianSchrodinger_def, discreteSchrodinger_def]
  have h1 : ‖(1 : lp (fun _ : ℤ ↦ ℝ) ⊤)‖ = 1 := norm_one
  calc ‖jacobiOperator 1 (sturmianPotential lam θ β)‖
      ≤ ‖sturmianPotential lam θ β‖ + 2 * ‖(1 : lp (fun _ : ℤ ↦ ℝ) ⊤)‖ :=
        norm_jacobiOperator_le 1 (sturmianPotential lam θ β)
    _ ≤ |lam| + 2 := by linarith [norm_sturmianPotential_le lam θ β]

/-- Dynamical shift covariance of `sturmianSchrodinger`: advancing the circle phase `β` by `θ`
conjugates `sturmianSchrodinger lam θ β` by the unitary bilateral shift `bilateralShift`. -/
theorem sturmianSchrodinger_add_theta (lam : ℝ) (θ β : AddCircle (1 : ℝ)) :
    sturmianSchrodinger lam θ (β + θ) =
      bilateralShift.toLinearIsometry.toContinuousLinearMap ∘L
        sturmianSchrodinger lam θ β ∘L
          bilateralShift.symm.toLinearIsometry.toContinuousLinearMap := by
  ext ψ n
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, bilateralShift_apply, sturmianSchrodinger_apply,
    bilateralShift_symm_apply, sturmianPotential_add_theta_apply]
  have h1 : n + 1 + 1 - 1 = n + 1 := by omega
  have h2 : n + 1 - 1 = n := by omega
  rw [h1, h2]

private lemma clm_realSpectralPVM_congr {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T₁ T₂ : H →L[ℂ] H} (h : T₁ = T₂)
    (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂) :
    T₁.realSpectralPVM h₁ = T₂.realSpectralPVM h₂ := by
  subst h; rfl

private lemma pmap_realSpectralPVM_congr {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A₁ A₂ : H →ₗ.[ℂ] H} (h : A₁ = A₂)
    (h₁ : IsSelfAdjoint A₁) (h₂ : IsSelfAdjoint A₂) :
    A₁.realSpectralPVM h₁ = A₂.realSpectralPVM h₂ := by
  subst h; rfl

private lemma schrodingerSpectralPVM_eq_realSpectralPVM (V : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (hV : IsSelfAdjoint (discreteSchrodinger V)) :
    schrodingerSpectralPVM V = (discreteSchrodinger V).realSpectralPVM hV := by
  rw [schrodingerSpectralPVM_def, jacobiSpectralPVM_def]
  exact clm_realSpectralPVM_congr (discreteSchrodinger_def V).symm _ hV

/-- Unitary shift covariance of the spectral projection-valued measure of a Sturmian Schrödinger
operator under advancing `β` by `θ`. -/
theorem schrodingerSpectralPVM_sturmianPotential_add_theta (lam : ℝ) (θ β : AddCircle (1 : ℝ)) :
    schrodingerSpectralPVM (sturmianPotential lam θ (β + θ)) =
      (schrodingerSpectralPVM (sturmianPotential lam θ β)).unitaryConj bilateralShift := by
  let T₁ := sturmianSchrodinger lam θ β
  let T₂ := sturmianSchrodinger lam θ (β + θ)
  have hT₁ : IsSelfAdjoint T₁ := isSelfAdjoint_sturmianSchrodinger lam θ β
  have hT₂ : IsSelfAdjoint T₂ := isSelfAdjoint_sturmianSchrodinger lam θ (β + θ)
  let A₁ := (T₁ : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2).toPMap ⊤
  let A₂ := (T₂ : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2).toPMap ⊤
  have hpmap : LinearPMap.unitaryConj bilateralShift A₁ = A₂ := by
    refine LinearPMap.ext (by ext ψ; simp [A₁, A₂]) fun x hx₁ hx₂ ↦ ?_
    rw [LinearPMap.unitaryConj_apply]
    change bilateralShift (T₁ (bilateralShift.symm x)) = T₂ x
    exact (DFunLike.congr_fun (sturmianSchrodinger_add_theta lam θ β) x).symm
  have hpvm₁ : schrodingerSpectralPVM (sturmianPotential lam θ β) = T₁.realSpectralPVM hT₁ := by
    rw [schrodingerSpectralPVM_eq_realSpectralPVM (sturmianPotential lam θ β)
      (by rwa [← sturmianSchrodinger_def])]
    exact clm_realSpectralPVM_congr (sturmianSchrodinger_def lam θ β).symm _ hT₁
  have hpvm₂ :
      schrodingerSpectralPVM (sturmianPotential lam θ (β + θ)) = T₂.realSpectralPVM hT₂ := by
    rw [schrodingerSpectralPVM_eq_realSpectralPVM (sturmianPotential lam θ (β + θ))
      (by rwa [← sturmianSchrodinger_def])]
    exact clm_realSpectralPVM_congr (sturmianSchrodinger_def lam θ (β + θ)).symm _ hT₂
  have hconj := LinearPMap.realSpectralPVM_unitaryConj bilateralShift
    (LinearPMap.isSelfAdjoint_toPMap_top hT₁)
  rw [hpvm₁, hpvm₂, ← LinearPMap.realSpectralPVM_toPMap_top hT₁,
    ← LinearPMap.realSpectralPVM_toPMap_top hT₂, ← hconj]
  exact pmap_realSpectralPVM_congr hpmap.symm _ _

end SturmianOperators

/-! ### 3. Free Discrete Laplacian: Norm `2` and Pure Absolute / `α`-Hausdorff Continuity -/

section FreeDiscreteLaplacian

/-- The free bilateral discrete Laplacian `discreteSchrodinger 0` is self-adjoint on `ℓ²(ℤ; ℂ)`. -/
theorem isSelfAdjoint_discreteSchrodinger_zero : IsSelfAdjoint (discreteSchrodinger 0) := by
  rw [discreteSchrodinger_def]; exact isSelfAdjoint_jacobiOperator 1 0

/-- Exact operator norm `‖discreteSchrodinger 0‖ = 2` of the free bilateral discrete Laplacian on
`ℓ²(ℤ; ℂ)`. -/
theorem norm_discreteSchrodinger_zero : ‖discreteSchrodinger 0‖ = 2 := by
  refine le_antisymm norm_discreteSchrodinger_zero_bounds.2 ?_
  by_contra! hlt
  have hnn : 0 ≤ ‖discreteSchrodinger 0‖ := norm_nonneg _
  have hsq_lt : ‖discreteSchrodinger 0‖ ^ 2 < 4 := by nlinarith
  set δ : ℝ := 4 - ‖discreteSchrodinger 0‖ ^ 2
  have hδ_pos : 0 < δ := sub_pos.2 hsq_lt
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / δ)
  let N : ℕ := K + 2
  have hN_ge : 2 ≤ N := by omega
  let S : Finset ℤ := Finset.Ico 0 (N : ℤ)
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem : Memℓp (fun n : ℤ ↦ if n ∈ S then (1 : ℂ) else 0) 2 := by
    rw [memℓp_gen_iff hp2]
    refine summable_of_ne_finset_zero (s := S) fun n hn ↦ ?_
    have h0 : (if n ∈ S then (1 : ℂ) else 0) = 0 := ite_eq_right_iff.2 fun h ↦ absurd h hn
    rw [h0, norm_zero, Real.zero_rpow hp2.ne']
  let ψ : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨fun n : ℤ ↦ if n ∈ S then (1 : ℂ) else 0, hmem⟩
  have hψ_in {k : ℤ} (hk : k ∈ S) : ψ k = 1 := ite_eq_left_iff.2 fun h ↦ absurd hk h
  have hψ_out {k : ℤ} (hk : k ∉ S) : ψ k = 0 := ite_eq_right_iff.2 fun h ↦ absurd h hk
  have hψ_norm_sq : ‖ψ‖ ^ 2 = (N : ℝ) := by
    have hsum : HasSum (fun n : ℤ ↦ ‖ψ n‖ ^ 2) (‖ψ‖ ^ 2) := by
      simpa using lp.hasSum_norm hp2 ψ
    have hfin : HasSum (fun n : ℤ ↦ ‖ψ n‖ ^ 2) (∑ n ∈ S, ‖ψ n‖ ^ 2) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [hψ_out hn]
    have hval : ∑ n ∈ S, ‖ψ n‖ ^ 2 = ∑ _n ∈ S, (1 : ℝ) :=
      Finset.sum_congr rfl fun n hn ↦ by simp [hψ_in hn]
    rw [hsum.unique hfin, hval]; simp [S]
  let T : Finset ℤ := Finset.Ico 1 ((N : ℤ) - 1)
  have hT_card : (T.card : ℝ) = (N : ℝ) - 2 := by
    have hc : T.card = N - 2 := by simp [T]; omega
    rw [hc, Nat.cast_sub hN_ge]; norm_num
  have hT_val {n : ℤ} (hn : n ∈ T) : ‖discreteSchrodinger 0 ψ n‖ ^ 2 = 4 := by
    rw [Finset.mem_Ico] at hn
    have hn1 : n + 1 ∈ S := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have hn2 : n - 1 ∈ S := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    rw [discreteSchrodinger_apply, lp.coeFn_zero, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
      add_zero, hψ_in hn1, hψ_in hn2]
    norm_num
  have hHψ_sum : HasSum (fun n : ℤ ↦ ‖discreteSchrodinger 0 ψ n‖ ^ 2)
      (‖discreteSchrodinger 0 ψ‖ ^ 2) := by
    simpa using lp.hasSum_norm hp2 (discreteSchrodinger 0 ψ)
  have hlow : 4 * ((N : ℝ) - 2) ≤ ‖discreteSchrodinger 0 ψ‖ ^ 2 := by
    calc 4 * ((N : ℝ) - 2)
        = ∑ n ∈ T, (4 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, hT_card, mul_comm]
      _ = ∑ n ∈ T, ‖discreteSchrodinger 0 ψ n‖ ^ 2 :=
          Finset.sum_congr rfl fun n hn ↦ (hT_val hn).symm
      _ ≤ ‖discreteSchrodinger 0 ψ‖ ^ 2 :=
          sum_le_hasSum T (fun _ _ ↦ sq_nonneg _) hHψ_sum
  have hup : ‖discreteSchrodinger 0 ψ‖ ^ 2 ≤ ‖discreteSchrodinger 0‖ ^ 2 * (N : ℝ) := by
    have hle := (discreteSchrodinger 0).le_opNorm ψ
    calc ‖discreteSchrodinger 0 ψ‖ ^ 2
        ≤ (‖discreteSchrodinger 0‖ * ‖ψ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = ‖discreteSchrodinger 0‖ ^ 2 * ‖ψ‖ ^ 2 := mul_pow _ _ 2
      _ = ‖discreteSchrodinger 0‖ ^ 2 * (N : ℝ) := by rw [hψ_norm_sq]
  have hN_gt : 8 < δ * (N : ℝ) := by
    have h1 : 8 / δ < (N : ℝ) := hK.trans (by dsimp [N]; push_cast; linarith)
    rwa [div_lt_iff₀ hδ_pos, mul_comm] at h1
  dsimp only [δ] at hN_gt
  linarith

private def circleCosSymbol (ξ : AddCircle (1 : ℝ)) : ℝ :=
  2 * (fourier 1 ξ).re

private lemma continuous_circleCosSymbol : Continuous circleCosSymbol :=
  continuous_const.mul (Complex.continuous_re.comp (fourier (T := (1 : ℝ)) 1).continuous)

private lemma circleCosSymbol_coe (t : ℝ) :
    circleCosSymbol (t : AddCircle (1 : ℝ)) = 2 * Real.cos (2 * Real.pi * t) := by
  dsimp only [circleCosSymbol]
  rw [fourier_coe_apply]
  have hexp : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑t / ↑(1 : ℝ) =
      ↑(2 * Real.pi * t) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

private lemma ofReal_circleCosSymbol (ξ : AddCircle (1 : ℝ)) :
    (circleCosSymbol ξ : ℂ) = fourier 1 ξ + fourier (-1) ξ := by
  dsimp only [circleCosSymbol]
  rw [fourier_neg]
  exact (Complex.add_conj (fourier 1 ξ)).symm

private lemma norm_circleCosSymbol_le (ξ : AddCircle (1 : ℝ)) :
    |circleCosSymbol ξ| ≤ 2 := by
  dsimp only [circleCosSymbol]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : |(fourier 1 ξ).re| ≤ ‖fourier 1 ξ‖ := Complex.abs_re_le_norm _
  have h2 : ‖fourier 1 ξ‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  linarith

private lemma map_haarAddCircle_circleCosSymbol_absolutelyContinuous :
    (@AddCircle.haarAddCircle (1 : ℝ) inferInstance).map circleCosSymbol ≪ volume := by
  let μ_T : Measure (AddCircle (1 : ℝ)) := @AddCircle.haarAddCircle (1 : ℝ) inferInstance
  have hm : Measurable circleCosSymbol := continuous_circleCosSymbol.measurable
  have hvol_T : (volume : Measure (AddCircle (1 : ℝ))) = μ_T := by
    simpa using AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  have hmp : ((volume : Measure ℝ).restrict (Ioc 0 1)).map ((↑) : ℝ → AddCircle (1 : ℝ)) = μ_T := by
    have h := (AddCircle.measurePreserving_mk (1 : ℝ) 0).map_eq
    rwa [zero_add, hvol_T] at h
  let f_real : ℝ → ℝ := fun t ↦ 2 * Real.cos (2 * Real.pi * t)
  have hf_meas : Measurable f_real := by fun_prop
  have hcomp : circleCosSymbol ∘ ((↑) : ℝ → AddCircle (1 : ℝ)) = f_real :=
    funext circleCosSymbol_coe
  have hmap_eq :
      μ_T.map circleCosSymbol = ((volume : Measure ℝ).restrict (Ioc 0 1)).map f_real := by
    rw [← hmp, Measure.map_map hm AddCircle.measurable_mk', hcomp]
  let g₁ : ℝ → ℝ := fun y ↦ Real.arccos (y / 2) / (2 * Real.pi)
  let g₂ : ℝ → ℝ := fun y ↦ 1 - g₁ y
  have hdiff_g₁ : DifferentiableOn ℝ g₁ (Ioo (-2 : ℝ) 2) := fun y hy ↦ by
    have hy1 : y / 2 ≠ -1 := by linarith [hy.1]
    have hy2 : y / 2 ≠ 1 := by linarith [hy.2]
    exact (((Real.differentiableAt_arccos.2 ⟨hy1, hy2⟩).comp y
      ((differentiableAt_id (𝕜 := ℝ)).div_const (2 : ℝ))).div_const
        (2 * Real.pi)).differentiableWithinAt
  have hdiff_g₂ : DifferentiableOn ℝ g₂ (Ioo (-2 : ℝ) 2) :=
    (differentiableOn_const 1).sub hdiff_g₁
  have himg₁ : f_real '' Ioo (0 : ℝ) (1 / 2) ⊆ Ioo (-2 : ℝ) 2 := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hθ0 : 0 < 2 * Real.pi * t := mul_pos Real.two_pi_pos ht0
    have hθpi : 2 * Real.pi * t < Real.pi := by nlinarith [Real.pi_pos]
    have hcos_gt : -1 < Real.cos (2 * Real.pi * t) := by
      have h := Real.strictAntiOn_cos ⟨hθ0.le, hθpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθpi
      rwa [Real.cos_pi] at h
    have hcos_lt : Real.cos (2 * Real.pi * t) < 1 := by
      have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hθpi.le⟩ hθ0
      rwa [Real.cos_zero] at h
    exact ⟨by dsimp [f_real]; linarith, by dsimp [f_real]; linarith⟩
  have hinv₁ : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), g₁ (f_real t) = t := fun t ⟨ht0, ht1⟩ ↦ by
    have hθ0 : 0 ≤ 2 * Real.pi * t := (mul_pos Real.two_pi_pos ht0).le
    have hθpi : 2 * Real.pi * t ≤ Real.pi := by nlinarith [Real.pi_pos]
    dsimp only [g₁, f_real]
    rw [mul_div_cancel_left₀ _ (by norm_num), Real.arccos_cos hθ0 hθpi,
      mul_div_cancel_left₀ t Real.two_pi_pos.ne']
  have hf_symm (t : ℝ) : f_real (1 - t) = f_real t := by
    dsimp only [f_real]
    have harg : 2 * Real.pi * (1 - t) = -(2 * Real.pi * t - 2 * Real.pi) := by ring
    rw [harg, Real.cos_neg, Real.cos_sub_two_pi]
  have himg₂ : f_real '' Ioo (1 / 2 : ℝ) 1 ⊆ Ioo (-2 : ℝ) 2 := by
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    rw [← hf_symm t]
    exact himg₁ ⟨1 - t, ⟨by linarith, by linarith⟩, rfl⟩
  have hinv₂ : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, g₂ (f_real t) = t := fun t ⟨ht1, ht2⟩ ↦ by
    dsimp only [g₂]
    rw [← hf_symm t, hinv₁ (1 - t) ⟨by linarith, by linarith⟩]
    ring
  have hac₁ : ((volume : Measure ℝ).restrict (Ioo 0 (1 / 2))).map f_real ≪ volume :=
    MeasureTheory.map_restrict_volume_absolutelyContinuous_of_leftInverse hf_meas hinv₁
      (hdiff_g₁.mono himg₁)
  have hac₂ : ((volume : Measure ℝ).restrict (Ioo (1 / 2) 1)).map f_real ≪ volume :=
    MeasureTheory.map_restrict_volume_absolutelyContinuous_of_leftInverse hf_meas hinv₂
      (hdiff_g₂.mono himg₂)
  rw [hmap_eq]
  refine Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ ?_
  rw [Measure.map_apply hf_meas hB, Measure.restrict_apply (hf_meas hB)]
  have h1 : volume (f_real ⁻¹' B ∩ Ioo 0 (1 / 2)) = 0 := by
    simpa [Measure.map_apply hf_meas hB, Measure.restrict_apply (hf_meas hB)] using hac₁ hB0
  have h2 : volume (f_real ⁻¹' B ∩ Ioo (1 / 2) 1) = 0 := by
    simpa [Measure.map_apply hf_meas hB, Measure.restrict_apply (hf_meas hB)] using hac₂ hB0
  have h3 : volume (({(1 / 2 : ℝ)} ∪ {(1 : ℝ)}) : Set ℝ) = 0 :=
    measure_union_null Real.volume_singleton Real.volume_singleton
  have hsub : f_real ⁻¹' B ∩ Ioc 0 1 ⊆
      (f_real ⁻¹' B ∩ Ioo 0 (1 / 2)) ∪ (f_real ⁻¹' B ∩ Ioo (1 / 2) 1) ∪
        ({(1 / 2 : ℝ)} ∪ {(1 : ℝ)}) := by
    rintro x ⟨hxB, hx0, hx1⟩
    rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨hxB, hx0, hlt⟩)
    · exact Or.inr (Or.inl rfl)
    · rcases hx1.eq_or_lt with rfl | hlt1
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (Or.inr ⟨hxB, hgt, hlt1⟩)
  exact measure_mono_null hsub (measure_union_null (measure_union_null h1 h2) h3)

private lemma schrodingerSpectralPVM_zero_eq_unitaryConj_fourier :
    schrodingerSpectralPVM 0 =
      (MeasureTheory.mulRealLpPVM (@AddCircle.haarAddCircle (1 : ℝ) inferInstance)
        circleCosSymbol continuous_circleCosSymbol.measurable).unitaryConj
          (@fourierBasis (1 : ℝ) inferInstance).repr := by
  let μ_T : Measure (AddCircle (1 : ℝ)) := @AddCircle.haarAddCircle (1 : ℝ) inferInstance
  let hm : Measurable circleCosSymbol := continuous_circleCosSymbol.measurable
  let U : Lp ℂ 2 μ_T ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := (@fourierBasis (1 : ℝ) inferInstance).repr
  let M := MeasureTheory.mulRealLp μ_T circleCosSymbol
  have hM_dom (g : Lp ℂ 2 μ_T) : g ∈ M.domain := by
    rw [MeasureTheory.mem_mulRealLp_domain_iff]
    have hmeas : AEStronglyMeasurable (fun ξ ↦ (circleCosSymbol ξ : ℂ)) μ_T :=
      (Complex.continuous_ofReal.comp continuous_circleCosSymbol).aestronglyMeasurable
    exact ((Lp.memLp g).norm.const_mul 2).mono' (hmeas.mul (Lp.aestronglyMeasurable g))
      (Eventually.of_forall fun ξ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (norm_circleCosSymbol_le ξ) (norm_nonneg _))
  have hU_intertwine (g : Lp ℂ 2 μ_T) :
      U (M ⟨g, hM_dom g⟩) = discreteSchrodinger 0 (U g) := by
    ext n
    rw [discreteSchrodinger_apply, lp.coeFn_zero, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
      add_zero]
    change (@fourierBasis (1 : ℝ) inferInstance).repr (M ⟨g, hM_dom g⟩) n =
      (@fourierBasis (1 : ℝ) inferInstance).repr g (n + 1) +
        (@fourierBasis (1 : ℝ) inferInstance).repr g (n - 1)
    rw [fourierBasis_repr, fourierBasis_repr, fourierBasis_repr]
    have hg_int : Integrable (g : AddCircle (1 : ℝ) → ℂ) μ_T :=
      (Lp.memLp g).integrable one_le_two
    have hint1 : Integrable (fun ξ ↦ fourier (-(n + 1)) ξ • (g : AddCircle (1 : ℝ) → ℂ) ξ) μ_T :=
      hg_int.fourier_smul (-(n + 1))
    have hint2 : Integrable (fun ξ ↦ fourier (-(n - 1)) ξ • (g : AddCircle (1 : ℝ) → ℂ) ξ) μ_T :=
      hg_int.fourier_smul (-(n - 1))
    have hae : (fun ξ ↦ fourier (-n) ξ • (M ⟨g, hM_dom g⟩ : AddCircle (1 : ℝ) → ℂ) ξ) =ᵐ[μ_T]
        fun ξ ↦ fourier (-(n + 1)) ξ • (g : AddCircle (1 : ℝ) → ℂ) ξ +
          fourier (-(n - 1)) ξ • (g : AddCircle (1 : ℝ) → ℂ) ξ := by
      filter_upwards [MeasureTheory.coeFn_mulRealLp_apply μ_T circleCosSymbol ⟨g, hM_dom g⟩]
        with ξ hξ
      rw [hξ, ofReal_circleCosSymbol]
      have hf1 : fourier (-(n + 1)) ξ = fourier (-n) ξ * fourier (-1) ξ := by
        rw [show -(n + 1) = -n + -1 by omega, fourier_add]
      have hf2 : fourier (-(n - 1)) ξ = fourier (-n) ξ * fourier 1 ξ := by
        rw [show -(n - 1) = -n + 1 by omega, fourier_add]
      simp only [smul_eq_mul, hf1, hf2]
      ring
    dsimp only [fourierCoeff]
    change ∫ t : AddCircle (1 : ℝ), fourier (-n) t • (M ⟨g, hM_dom g⟩ : _ → ℂ) t ∂μ_T =
      (∫ t : AddCircle (1 : ℝ), fourier (-(n + 1)) t • (g : _ → ℂ) t ∂μ_T) +
        ∫ t : AddCircle (1 : ℝ), fourier (-(n - 1)) t • (g : _ → ℂ) t ∂μ_T
    rw [integral_congr_ae hae, integral_add hint1 hint2]
  have hPMap_eq :
      LinearPMap.unitaryConj U M = (discreteSchrodinger 0 : _ →ₗ[ℂ] _).toPMap ⊤ := by
    refine LinearPMap.ext (by ext ψ; simp [hM_dom (U.symm ψ)]) fun x hx₁ hx₂ ↦ ?_
    rw [LinearPMap.unitaryConj_apply]
    change U (M ⟨U.symm x, _⟩) = discreteSchrodinger 0 x
    rw [hU_intertwine (U.symm x), U.apply_symm_apply]
  have hM_sa : IsSelfAdjoint M := MeasureTheory.isSelfAdjoint_mulRealLp μ_T circleCosSymbol
    hm.aemeasurable
  have hPVM_M : M.realSpectralPVM hM_sa = MeasureTheory.mulRealLpPVM μ_T circleCosSymbol hm :=
    (LinearPMap.eq_realSpectralPVM_of_integral_resolvent hM_sa
      (MeasureTheory.resolvent_mulRealLp_eq_integral_mulRealLpPVM μ_T circleCosSymbol hm
        (by simp : (-Complex.I).im ≠ 0)).symm).symm
  have hH0_sa : IsSelfAdjoint (discreteSchrodinger 0) := isSelfAdjoint_discreteSchrodinger_zero
  rw [schrodingerSpectralPVM_eq_realSpectralPVM 0 hH0_sa,
    ← LinearPMap.realSpectralPVM_toPMap_top hH0_sa, ← hPVM_M,
    ← LinearPMap.realSpectralPVM_unitaryConj U hM_sa]
  exact pmap_realSpectralPVM_congr hPMap_eq.symm _ _

/-- The free bilateral discrete Laplacian `discreteSchrodinger 0` has purely absolutely continuous
spectrum on `ℓ²(ℤ; ℂ)`: `(schrodingerSpectralPVM 0).absolutelyContinuousSubspace = ⊤`. -/
theorem absolutelyContinuousSubspace_schrodingerSpectralPVM_zero :
    (schrodingerSpectralPVM 0).absolutelyContinuousSubspace = ⊤ := by
  rw [schrodingerSpectralPVM_zero_eq_unitaryConj_fourier,
    TauCeti.ProjValMeasure.absolutelyContinuousSubspace_unitaryConj_eq_top_iff]
  exact MeasureTheory.absolutelyContinuousSubspace_mulRealLpPVM_eq_top _ circleCosSymbol
    continuous_circleCosSymbol.measurable map_haarAddCircle_circleCosSymbol_absolutelyContinuous

/-- `schrodingerSpectralPVM 0` is purely absolutely continuous on every subset `U ⊆ ℝ`. -/
theorem isPurelyAbsolutelyContinuousOn_schrodingerSpectralPVM_zero (U : Set ℝ) :
    (schrodingerSpectralPVM 0).IsPurelyAbsolutelyContinuousOn U := by
  rw [schrodingerSpectralPVM_zero_eq_unitaryConj_fourier,
    TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_unitaryConj_iff]
  exact MeasureTheory.isPurelyAbsolutelyContinuousOn_mulRealLpPVM _ circleCosSymbol
    continuous_circleCosSymbol.measurable map_haarAddCircle_circleCosSymbol_absolutelyContinuous U

/-- The free bilateral discrete Laplacian `discreteSchrodinger 0` has trivial pure-point spectral
subspace (`= ⊥`). -/
theorem purePointSubspace_schrodingerSpectralPVM_zero :
    (schrodingerSpectralPVM 0).purePointSubspace = ⊥ := by
  rw [schrodingerSpectralPVM_zero_eq_unitaryConj_fourier,
    TauCeti.ProjValMeasure.purePointSubspace_unitaryConj_eq_bot_iff]
  exact MeasureTheory.purePointSubspace_mulRealLpPVM_eq_bot _ circleCosSymbol
    continuous_circleCosSymbol.measurable map_haarAddCircle_circleCosSymbol_absolutelyContinuous

/-- For every Hausdorff exponent `α ≤ 1`, the free bilateral discrete Laplacian
`discreteSchrodinger 0` has purely `α`-Hausdorff continuous spectrum on `ℓ²(ℤ; ℂ)`. -/
theorem isPurelyHausdorffContinuous_schrodingerSpectralPVM_zero {α : ℝ} (hα : α ≤ 1) :
    IsPurelyHausdorffContinuous (schrodingerSpectralPVM 0) α := by
  rw [isPurelyHausdorffContinuous_iff_subspace_eq_top, eq_top_iff]
  have h1 : hausdorffContinuousSubspace (schrodingerSpectralPVM 0) 1 = ⊤ := by
    rw [hausdorffContinuousSubspace_one_eq,
      absolutelyContinuousSubspace_schrodingerSpectralPVM_zero]
  exact h1.symm.le.trans (hausdorffContinuousSubspace_anti (schrodingerSpectralPVM 0) hα)

/-- Zero-coupling Sturmian base case: for every `α ≤ 1` and all `θ, β : AddCircle (1 : ℝ)`,
`schrodingerSpectralPVM (sturmianPotential 0 θ β)` is purely `α`-Hausdorff continuous. -/
theorem isPurelyHausdorffContinuous_sturmianPotential_zero_left {α : ℝ} (hα : α ≤ 1)
    (θ β : AddCircle (1 : ℝ)) :
    IsPurelyHausdorffContinuous (schrodingerSpectralPVM (sturmianPotential 0 θ β)) α := by
  rw [sturmianPotential_zero_left]
  exact isPurelyHausdorffContinuous_schrodingerSpectralPVM_zero hα

/-- Zero-frequency Sturmian base case: for every `α ≤ 1`, `lam : ℝ`, and `β : AddCircle (1 : ℝ)`,
`schrodingerSpectralPVM (sturmianPotential lam 0 β)` is purely `α`-Hausdorff continuous. -/
theorem isPurelyHausdorffContinuous_sturmianPotential_zero_theta {α : ℝ} (hα : α ≤ 1)
    (lam : ℝ) (β : AddCircle (1 : ℝ)) :
    IsPurelyHausdorffContinuous (schrodingerSpectralPVM (sturmianPotential lam 0 β)) α := by
  rw [sturmianPotential_zero_theta]
  exact isPurelyHausdorffContinuous_schrodingerSpectralPVM_zero hα

end FreeDiscreteLaplacian

/-! ### 4. Rank-One Point-Defect Sharpness Counterexample -/

section PointDefectSharpness

/-- The rank-one point-defect potential `V · δ_{n, 0} ∈ ℓ^∞(ℤ; ℝ)` supported at site `0`. -/
def pointDefectPotential (V : ℝ) : lp (fun _ : ℤ ↦ ℝ) ⊤ := lp.single ⊤ (0 : ℤ) V

/-- Definitional equality for `pointDefectPotential`. -/
theorem pointDefectPotential_def (V : ℝ) : pointDefectPotential V = lp.single ⊤ (0 : ℤ) V := (rfl)

/-- Evaluation of `pointDefectPotential V` at site `0`. -/
@[simp, grind =] theorem pointDefectPotential_apply_zero (V : ℝ) :
    pointDefectPotential V 0 = V := by
  simp [pointDefectPotential_def]

/-- Evaluation of `pointDefectPotential V` away from site `0`. -/
@[simp, grind =] theorem pointDefectPotential_apply_of_ne (V : ℝ) {n : ℤ} (hn : n ≠ 0) :
    pointDefectPotential V n = 0 := by
  rw [pointDefectPotential_def]; exact lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) ⊤ (0 : ℤ) V hn

/-- At `V = 0`, `pointDefectPotential 0` vanishes. -/
@[simp] theorem pointDefectPotential_zero : pointDefectPotential 0 = 0 := by
  ext n; by_cases hn : n = 0
  · subst hn; simp
  · simp [pointDefectPotential_apply_of_ne 0 hn]

/-- Bound-state energy `E_V = sgn(V) √(4 + V²)` of the rank-one point-defect Schrödinger operator
for `V ≠ 0`. -/
def pointDefectEigenvalue (V : ℝ) : ℝ := (if 0 < V then 1 else -1) * Real.sqrt (4 + V ^ 2)

/-- Definitional equality for `pointDefectEigenvalue`. -/
theorem pointDefectEigenvalue_def (V : ℝ) :
    pointDefectEigenvalue V = (if 0 < V then 1 else -1) * Real.sqrt (4 + V ^ 2) := (rfl)

/-- For `V ≠ 0`, `|pointDefectEigenvalue V| > 2` (the bound-state energy lies outside `[-2, 2]`).
-/
theorem two_lt_abs_pointDefectEigenvalue {V : ℝ} (hV : V ≠ 0) :
    2 < |pointDefectEigenvalue V| := by
  rw [pointDefectEigenvalue_def, abs_mul]
  have hs : |if 0 < V then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
  have hsq : 4 < 4 + V ^ 2 := by linarith [sq_pos_of_ne_zero hV]
  have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hgt : 2 < Real.sqrt (4 + V ^ 2) := hsqrt4 ▸ Real.sqrt_lt_sqrt (by norm_num) hsq
  rw [hs, one_mul, abs_of_pos (by linarith)]; exact hgt

/-- Spatial exponential decay ratio `r_V = sgn(V) (√(4 + V²) - |V|) / 2` of the rank-one
point-defect bound state for `V ≠ 0`. -/
def pointDefectDecayRatio (V : ℝ) : ℝ :=
  (if 0 < V then 1 else -1) * ((Real.sqrt (4 + V ^ 2) - |V|) / 2)

/-- Definitional equality for `pointDefectDecayRatio`. -/
theorem pointDefectDecayRatio_def (V : ℝ) :
    pointDefectDecayRatio V =
      (if 0 < V then 1 else -1) * ((Real.sqrt (4 + V ^ 2) - |V|) / 2) := (rfl)

private lemma sqrt_four_add_sq_gt_abs (V : ℝ) : |V| < Real.sqrt (4 + V ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg V) (by linarith)

private lemma diff_mul_sum_sqrt_four_add_sq (V : ℝ) :
    ((Real.sqrt (4 + V ^ 2) - |V|) / 2) * ((Real.sqrt (4 + V ^ 2) + |V|) / 2) = 1 := by
  have h1 : (Real.sqrt (4 + V ^ 2)) ^ 2 = 4 + V ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : |V| ^ 2 = V ^ 2 := sq_abs V
  nlinarith

/-- For every `V : ℝ`, `0 < |pointDefectDecayRatio V|`. -/
theorem abs_pointDefectDecayRatio_pos (V : ℝ) : 0 < |pointDefectDecayRatio V| := by
  rw [pointDefectDecayRatio_def, abs_mul]
  have hs : |if 0 < V then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
  have hd : 0 < (Real.sqrt (4 + V ^ 2) - |V|) / 2 := by linarith [sqrt_four_add_sq_gt_abs V]
  rw [hs, one_mul, abs_of_pos hd]
  exact hd

/-- `pointDefectDecayRatio V` is nonzero for every `V : ℝ`. -/
theorem pointDefectDecayRatio_ne_zero (V : ℝ) : pointDefectDecayRatio V ≠ 0 :=
  abs_pos.1 (abs_pointDefectDecayRatio_pos V)

/-- For every nonzero `V ≠ 0`, `|pointDefectDecayRatio V| < 1`. -/
theorem abs_pointDefectDecayRatio_lt_one {V : ℝ} (hV : V ≠ 0) :
    |pointDefectDecayRatio V| < 1 := by
  rw [pointDefectDecayRatio_def, abs_mul]
  have hs : |if 0 < V then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
  have hd_pos : 0 < (Real.sqrt (4 + V ^ 2) - |V|) / 2 := by linarith [sqrt_four_add_sq_gt_abs V]
  rw [hs, one_mul, abs_of_pos hd_pos]
  have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_ge : 2 ≤ Real.sqrt (4 + V ^ 2) := by
    rw [hsqrt4]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg V])
  have habs_pos : 0 < |V| := abs_pos.2 hV
  have hsum_gt : 1 < (Real.sqrt (4 + V ^ 2) + |V|) / 2 := by linarith
  nlinarith [diff_mul_sum_sqrt_four_add_sq V]

/-- Dispersion relation `r_V + r_V⁻¹ = E_V` away from site `0`. -/
theorem pointDefectDecayRatio_add_inv (V : ℝ) :
    pointDefectDecayRatio V + (pointDefectDecayRatio V)⁻¹ = pointDefectEigenvalue V := by
  set s : ℝ := if 0 < V then 1 else -1
  have hs_sq : s * s = 1 := by dsimp [s]; split_ifs <;> norm_num
  set d₁ : ℝ := (Real.sqrt (4 + V ^ 2) - |V|) / 2
  set d₂ : ℝ := (Real.sqrt (4 + V ^ 2) + |V|) / 2
  have hmul : pointDefectDecayRatio V * (s * d₂) = 1 := by
    calc pointDefectDecayRatio V * (s * d₂)
        = (s * s) * (d₁ * d₂) := by rw [pointDefectDecayRatio_def]; ring
      _ = 1 := by rw [hs_sq, diff_mul_sum_sqrt_four_add_sq V, one_mul]
  have hinv : (pointDefectDecayRatio V)⁻¹ = s * d₂ :=
    inv_eq_of_mul_eq_one_right hmul
  rw [hinv, pointDefectDecayRatio_def, pointDefectEigenvalue_def]
  change s * d₁ + s * d₂ = s * Real.sqrt (4 + V ^ 2)
  dsimp only [d₁, d₂]
  ring

/-- Boundary matching identity `2 * r_V + V = E_V` at site `0` for `V ≠ 0`. -/
theorem two_mul_pointDefectDecayRatio_add {V : ℝ} (hV : V ≠ 0) :
    2 * pointDefectDecayRatio V + V = pointDefectEigenvalue V := by
  rw [pointDefectDecayRatio_def, pointDefectEigenvalue_def]
  split_ifs with hpos
  · rw [abs_of_pos hpos]; ring
  · have hneg : V < 0 := lt_of_le_of_ne (not_lt.1 hpos) hV
    rw [abs_of_neg hneg]; ring

private lemma memℓp_pointDefectEigenvector {V : ℝ} (hV : V ≠ 0) :
    Memℓp (fun n : ℤ ↦ ((pointDefectDecayRatio V : ℂ) ^ n.natAbs)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hq0 : 0 ≤ |pointDefectDecayRatio V| ^ 2 := sq_nonneg _
  have hq1 : |pointDefectDecayRatio V| ^ 2 < 1 := by
    have hlt := abs_pointDefectDecayRatio_lt_one hV
    nlinarith [abs_nonneg (pointDefectDecayRatio V)]
  have hgeom : Summable (fun k : ℕ ↦ (|pointDefectDecayRatio V| ^ 2) ^ k) :=
    summable_geometric_of_lt_one hq0 hq1
  have hfun : (fun n : ℤ ↦
      ‖((pointDefectDecayRatio V : ℂ) ^ n.natAbs)‖ ^ (2 : ℝ≥0∞).toReal) =
      fun n : ℤ ↦ (|pointDefectDecayRatio V| ^ 2) ^ n.natAbs := by
    ext n
    rw [ENNReal.toReal_ofNat, norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.rpow_two,
      ← pow_mul, mul_comm, pow_mul]
  rw [hfun]
  have hneg : Summable (fun k : ℕ ↦ (|pointDefectDecayRatio V| ^ 2) ^ (-(k : ℤ)).natAbs) := by
    have heq : (fun k : ℕ ↦ (|pointDefectDecayRatio V| ^ 2) ^ (-(k : ℤ)).natAbs) =
        fun k : ℕ ↦ (|pointDefectDecayRatio V| ^ 2) ^ k := by
      ext k; rw [Int.natAbs_neg, Int.natAbs_natCast]
    rwa [heq]
  exact Summable.of_nat_of_neg hgeom hneg

/-- Normalizable bilateral bound state `u_n^{(V)} = r_V ^ |n| ∈ ℓ²(ℤ; ℂ)` of the rank-one
point-defect Schrödinger operator for `V ≠ 0`. -/
def pointDefectEigenvector {V : ℝ} (hV : V ≠ 0) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  ⟨fun n : ℤ ↦ (pointDefectDecayRatio V : ℂ) ^ n.natAbs, memℓp_pointDefectEigenvector hV⟩

/-- Definitional equality for the underlying sequence of `pointDefectEigenvector`. -/
theorem pointDefectEigenvector_def {V : ℝ} (hV : V ≠ 0) :
    (pointDefectEigenvector hV : ℤ → ℂ) =
      fun n : ℤ ↦ (pointDefectDecayRatio V : ℂ) ^ n.natAbs := (rfl)

/-- Coordinate evaluation of `pointDefectEigenvector hV` at site `n : ℤ`. -/
@[simp, grind =] theorem pointDefectEigenvector_apply {V : ℝ} (hV : V ≠ 0) (n : ℤ) :
    pointDefectEigenvector hV n = (pointDefectDecayRatio V : ℂ) ^ n.natAbs := (rfl)

/-- At site `0`, `pointDefectEigenvector hV 0 = 1`. -/
theorem pointDefectEigenvector_apply_zero {V : ℝ} (hV : V ≠ 0) :
    pointDefectEigenvector hV 0 = 1 := by simp [pointDefectEigenvector_apply]

/-- `pointDefectEigenvector hV` is nonzero in `ℓ²(ℤ; ℂ)`. -/
theorem pointDefectEigenvector_ne_zero {V : ℝ} (hV : V ≠ 0) :
    pointDefectEigenvector hV ≠ 0 := fun h0 ↦ by have h := congr($h0 0); simp at h

/-- Eigenvalue equation `H_V^{def} u^{(V)} = E_V u^{(V)}` for the rank-one point-defect Schrödinger
operator `discreteSchrodinger (pointDefectPotential V)` at any nonzero coupling `V ≠ 0`. -/
theorem discreteSchrodinger_pointDefectPotential_eigenvector {V : ℝ} (hV : V ≠ 0) :
    discreteSchrodinger (pointDefectPotential V) (pointDefectEigenvector hV) =
      (pointDefectEigenvalue V : ℂ) • pointDefectEigenvector hV := by
  ext n
  rw [discreteSchrodinger_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    pointDefectEigenvector_apply, pointDefectEigenvector_apply, pointDefectEigenvector_apply]
  set r : ℝ := pointDefectDecayRatio V
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pointDefectDecayRatio_ne_zero V)
  have hdisp : (r : ℂ) + (r : ℂ)⁻¹ = (pointDefectEigenvalue V : ℂ) := by
    exact_mod_cast pointDefectDecayRatio_add_inv V
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    have hne0 : (-((k + 1 : ℕ) : ℤ)) ≠ 0 := by omega
    have ha1 : (-((k + 1 : ℕ) : ℤ) + 1).natAbs = k := by omega
    have ha0 : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
    have ha2 : (-((k + 1 : ℕ) : ℤ) - 1).natAbs = k + 2 := by omega
    rw [pointDefectPotential_apply_of_ne V hne0, Complex.ofReal_zero, zero_mul, add_zero,
      ha1, ha0, ha2, ← hdisp]
    calc (r : ℂ) ^ k + (r : ℂ) ^ (k + 2)
        = (r : ℂ)⁻¹ * ((r : ℂ) * (r : ℂ) ^ k) + (r : ℂ) * (r : ℂ) ^ (k + 1) := by
          rw [inv_mul_cancel_left₀ hr0, pow_succ (r : ℂ) (k + 1), mul_comm ((r : ℂ) ^ (k + 1))]
      _ = ((r : ℂ) + (r : ℂ)⁻¹) * (r : ℂ) ^ (k + 1) := by
          rw [pow_succ (r : ℂ) k]; ring
  · simp only [zero_add, zero_sub, Int.natAbs_one, Int.natAbs_zero, Int.natAbs_neg, pow_one,
      pow_zero, mul_one, pointDefectPotential_apply_zero]
    rw [show (r : ℂ) + (V : ℂ) + (r : ℂ) = 2 * (r : ℂ) + (V : ℂ) by ring]
    exact_mod_cast two_mul_pointDefectDecayRatio_add hV
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    have hne0 : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have ha1 : (((k + 1 : ℕ) : ℤ) + 1).natAbs = k + 2 := by omega
    have ha0 : ((k + 1 : ℕ) : ℤ).natAbs = k + 1 := by omega
    have ha2 : (((k + 1 : ℕ) : ℤ) - 1).natAbs = k := by omega
    rw [pointDefectPotential_apply_of_ne V hne0, Complex.ofReal_zero, zero_mul, add_zero,
      ha1, ha0, ha2, ← hdisp]
    calc (r : ℂ) ^ (k + 2) + (r : ℂ) ^ k
        = (r : ℂ) * (r : ℂ) ^ (k + 1) + (r : ℂ)⁻¹ * ((r : ℂ) * (r : ℂ) ^ k) := by
          rw [inv_mul_cancel_left₀ hr0, pow_succ (r : ℂ) (k + 1), mul_comm ((r : ℂ) ^ (k + 1))]
      _ = ((r : ℂ) + (r : ℂ)⁻¹) * (r : ℂ) ^ (k + 1) := by
          rw [pow_succ (r : ℂ) k]; ring

/-- Direct `lp.single ⊤ 0 V` form of the point-defect eigenvalue identity. -/
theorem discreteSchrodinger_single_zero_eigenvector {V : ℝ} (hV : V ≠ 0) :
    discreteSchrodinger (lp.single ⊤ (0 : ℤ) V) (pointDefectEigenvector hV) =
      (pointDefectEigenvalue V : ℂ) • pointDefectEigenvector hV :=
  discreteSchrodinger_pointDefectPotential_eigenvector hV

/-- For every `V ≠ 0` and `0 < α`, the bound state `pointDefectEigenvector hV` does not belong to
the `α`-Hausdorff continuous spectral subspace of `pointDefectPotential V`. -/
theorem pointDefectEigenvector_notMem_hausdorffContinuousSubspace {V : ℝ} (hV : V ≠ 0)
    {α : ℝ} (hα : 0 < α) :
    pointDefectEigenvector hV ∉
      hausdorffContinuousSubspace (schrodingerSpectralPVM (pointDefectPotential V)) α := by
  intro hmem
  let T := discreteSchrodinger (pointDefectPotential V)
  have hT : IsSelfAdjoint T := by
    rw [show T = discreteSchrodinger (pointDefectPotential V) from rfl, discreteSchrodinger_def]
    exact isSelfAdjoint_jacobiOperator 1 (pointDefectPotential V)
  let E := pointDefectEigenvalue V
  let u := pointDefectEigenvector hV
  have hPVM : schrodingerSpectralPVM (pointDefectPotential V) = T.realSpectralPVM hT :=
    schrodingerSpectralPVM_eq_realSpectralPVM (pointDefectPotential V) hT
  have hker : u ∈ LinearMap.ker (T - (E : ℂ) • ContinuousLinearMap.id ℂ _).toLinearMap := by
    rw [LinearMap.mem_ker]
    change T u - (E : ℂ) • u = 0
    exact sub_eq_zero.2 (discreteSchrodinger_pointDefectPotential_eigenvector hV)
  rw [T.ker_sub_smul_eq_range_realSpectralPVM_singleton hT E, ← hPVM,
    (schrodingerSpectralPVM (pointDefectPotential V)).mem_range_proj_iff
      (measurableSet_singleton E)] at hker
  have hhc :
      IsHausdorffContinuous α ((schrodingerSpectralPVM (pointDefectPotential V)).diag u) :=
    (mem_hausdorffContinuousSubspace_iff _ α u).1 hmem
  have hdiag0 : (schrodingerSpectralPVM (pointDefectPotential V)).diag u {E} = 0 :=
    hhc.measure_singleton_eq_zero hα E
  rw [(schrodingerSpectralPVM (pointDefectPotential V)).diag_apply_eq_zero_iff
    (measurableSet_singleton E) u, hker] at hdiag0
  exact pointDefectEigenvector_ne_zero hV hdiag0

/-- For every nonzero `V ≠ 0` and every `0 < α`, `schrodingerSpectralPVM (pointDefectPotential V)`
fails to be purely `α`-Hausdorff continuous. -/
theorem not_isPurelyHausdorffContinuous_pointDefectPotential {V : ℝ} (hV : V ≠ 0)
    {α : ℝ} (hα : 0 < α) :
    ¬ IsPurelyHausdorffContinuous (schrodingerSpectralPVM (pointDefectPotential V)) α := by
  intro hpure
  exact pointDefectEigenvector_notMem_hausdorffContinuousSubspace hV hα
    ((mem_hausdorffContinuousSubspace_iff _ α _).2
      ((isPurelyHausdorffContinuous_iff _ α).1 hpure _))

/-- Direct `lp.single ⊤ 0 V` form of the point-defect sharpness counterexample: for every `V ≠ 0`
and `0 < α`, `schrodingerSpectralPVM (lp.single ⊤ 0 V)` is not purely `α`-Hausdorff continuous. -/
theorem not_isPurelyHausdorffContinuous_single_zero {V : ℝ} (hV : V ≠ 0)
    {α : ℝ} (hα : 0 < α) :
    ¬ IsPurelyHausdorffContinuous (schrodingerSpectralPVM (lp.single ⊤ (0 : ℤ) V)) α :=
  not_isPurelyHausdorffContinuous_pointDefectPotential hV hα

end PointDefectSharpness

end PaperLib.JacobiOperator
