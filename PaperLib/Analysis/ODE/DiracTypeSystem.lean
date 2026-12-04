module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Intertwining
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# First-Order `n × n` Dirac-Type ODE Systems and Boundary Value Carriers

Canonical, reusable definitions and foundational properties for first-order `n × n` Dirac-type
differential systems on a finite interval `[0, ℓ]`,
$$\mathcal{L}(Q) y := -i B(x)^{-1} (y' + Q(x) y) = \lambda y, \qquad
  U(y) := C y(0) + D y(\ell) = 0, \qquad \mathrm{rank}(C\ D) = n,$$
with diagonal real weight matrix $B(x) = \mathrm{diag}(\beta_1(x), \ldots, \beta_n(x))$ and
potential $Q \in L^1([0, \ell]; \mathbb{C}^{n \times n})$. All proofs use standard Lean axioms.

## Main declarations

* Weights, phases, and standing conditions (`DiracType`): `diracWeightMatrix`,
  `diracWeightInvMatrix`, `diracPhase`, `diracPhaseEnd`, `diracNegPhaseSum`, `diracPosPhaseSum`,
  `DiracWeightL1`, `DiracWeightUniform`, `DiracWeightUnordered`, `DiracPotentialL1`,
  `HasZeroBlockDiag`.
* Function spaces and operators (`DiracType`): `diracWeightMeasure`, `DiracWeightedSpace`,
  `DiracL2Space`, `diracDiffExpr`, `diracBoundaryMap`, `boundaryBlockMatrix`,
  `IsFullRankBoundaryPair`, `MemDiracBVPDomain`, `diracBVPDomain`, `diracBVPOperator`,
  `MemDiracInitialDomain`, `diracInitialDomain`, `diracInitialOperator`.
* Fundamental matrices, characteristic determinants, and regularity (`DiracType`):
  `diracUnperturbedFundMatrix`, `IsDiracFundMatrix`, `charMatrix`, `charDet`, `charAdjugate`,
  `unperturbedCharMatrixOfEnds`, `unperturbedCharDetOfEnds`, `unperturbedCharAdjugateOfEnds`,
  `unperturbedCharMatrix`, `unperturbedCharDet`, `unperturbedCharAdjugate`, `charEigenvector`,
  `unperturbedCharEigenvector`, `diagIdempotent`, `boundaryCombMatrix`, `boundaryCombDet`,
  `diracSignatureMatrix`, `diracPosProj`, `diracNegProj`, `IsRegularBoundaryPair`,
  `IsStrictlyRegularBoundaryPair`.
* Levin sine-type entire functions and zero sequences (`Complex`): `indicatorFunc`,
  `IsLevinSineType`, `IsIncompressibleSeq`, `IsSeparatedSeq`, `IsAsymptoticallySeparatedSeq`.
* Unbounded operator similarity (`LinearPMap`): `IsSimilar`.
-/

public section

open MeasureTheory Matrix
open scoped Matrix

/-! ### Section 1: Diagonal Weights, Phases, and Standing Conditions -/

namespace DiracType

section WeightsAndPhases

variable {n : ℕ} (β : Fin n → ℝ → ℝ) (Q : ℝ → Matrix (Fin n) (Fin n) ℂ) (ℓ : ℝ)

/-- The `n × n` complex diagonal weight matrix `B(x) = diag(β_1(x), ..., β_n(x))`. -/
def diracWeightMatrix (x : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun k ↦ (β k x : ℂ))
theorem diracWeightMatrix_def (x : ℝ) :
    diracWeightMatrix β x = Matrix.diagonal (fun k ↦ (β k x : ℂ)) := by rfl
@[simp] theorem diracWeightMatrix_apply (x : ℝ) (j k : Fin n) :
    diracWeightMatrix β x j k = if j = k then (β j x : ℂ) else 0 := by
  rw [diracWeightMatrix_def, Matrix.diagonal_apply]

/-- The `n × n` inverse diagonal weight matrix `B(x)⁻¹ = diag(β_1(x)⁻¹, ..., β_n(x)⁻¹)`. -/
noncomputable def diracWeightInvMatrix (x : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun k ↦ ((β k x)⁻¹ : ℂ))
theorem diracWeightInvMatrix_def (x : ℝ) :
    diracWeightInvMatrix β x = Matrix.diagonal (fun k ↦ ((β k x)⁻¹ : ℂ)) := by rfl
@[simp] theorem diracWeightInvMatrix_apply (x : ℝ) (j k : Fin n) :
    diracWeightInvMatrix β x j k = if j = k then ((β j x)⁻¹ : ℂ) else 0 := by
  rw [diracWeightInvMatrix_def, Matrix.diagonal_apply]

/-- `B(x)⁻¹ B(x) = I` whenever every diagonal weight entry is nonzero at `x`. -/
theorem diracWeightInvMatrix_mul_diracWeightMatrix {β : Fin n → ℝ → ℝ} {x : ℝ}
    (hβ : ∀ k : Fin n, β k x ≠ 0) : diracWeightInvMatrix β x * diracWeightMatrix β x = 1 := by
  rw [diracWeightInvMatrix_def, diracWeightMatrix_def, Matrix.diagonal_mul_diagonal]
  ext j k; by_cases hjk : j = k
  · subst hjk; simp [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hβ j))]
  · simp [hjk]

/-- `B(x) B(x)⁻¹ = I` whenever every diagonal weight entry is nonzero at `x`. -/
theorem diracWeightMatrix_mul_diracWeightInvMatrix {β : Fin n → ℝ → ℝ} {x : ℝ}
    (hβ : ∀ k : Fin n, β k x ≠ 0) : diracWeightMatrix β x * diracWeightInvMatrix β x = 1 := by
  rw [diracWeightMatrix_def, diracWeightInvMatrix_def, Matrix.diagonal_mul_diagonal]
  ext j k; by_cases hjk : j = k
  · subst hjk; simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hβ j))]
  · simp [hjk]

/-- Integrated phase function `ρ_k(x) = ∫_0^x β_k(t) dt`. -/
noncomputable def diracPhase (k : Fin n) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, β k t
theorem diracPhase_def (k : Fin n) (x : ℝ) :
    diracPhase β k x = ∫ t in (0 : ℝ)..x, β k t := by rfl
@[simp] theorem diracPhase_zero (k : Fin n) : diracPhase β k 0 = 0 := by
  rw [diracPhase_def, intervalIntegral.integral_same]

/-- Endpoint integrated phase `b_k = ρ_k(ℓ) = ∫_0^ℓ β_k(t) dt`. -/
noncomputable def diracPhaseEnd (k : Fin n) : ℝ := diracPhase β k ℓ
theorem diracPhaseEnd_def (k : Fin n) : diracPhaseEnd β ℓ k = diracPhase β k ℓ := by rfl

/-- Sum of negative endpoint phases `b_- = ∑_{b_k < 0} b_k`. -/
noncomputable def diracNegPhaseSum (b : Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k ↦ b k < 0), b k
theorem diracNegPhaseSum_def (b : Fin n → ℝ) :
    diracNegPhaseSum b = ∑ k ∈ Finset.univ.filter (fun k ↦ b k < 0), b k := by rfl
/-- The sum of negative endpoint phases is nonpositive. -/
theorem diracNegPhaseSum_nonpos (b : Fin n → ℝ) : diracNegPhaseSum b ≤ 0 := by
  rw [diracNegPhaseSum_def]; exact Finset.sum_nonpos fun _ hk ↦ le_of_lt (Finset.mem_filter.mp hk).2

/-- Sum of positive endpoint phases `b_+ = ∑_{0 < b_k} b_k`. -/
noncomputable def diracPosPhaseSum (b : Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k ↦ 0 < b k), b k
theorem diracPosPhaseSum_def (b : Fin n → ℝ) :
    diracPosPhaseSum b = ∑ k ∈ Finset.univ.filter (fun k ↦ 0 < b k), b k := by rfl
/-- The sum of positive endpoint phases is nonnegative. -/
theorem diracPosPhaseSum_nonneg (b : Fin n → ℝ) : 0 ≤ diracPosPhaseSum b := by
  rw [diracPosPhaseSum_def]; exact Finset.sum_nonneg fun _ hk ↦ le_of_lt (Finset.mem_filter.mp hk).2

/-- Standing `L¹` weight condition on `[0, ℓ]`: `0 < ℓ`, each `β k` is integrable on `[0, ℓ]`,
and each `β k` has constant strict sign on `[0, ℓ]`. -/
def DiracWeightL1 : Prop :=
  0 < ℓ ∧ ∀ k : Fin n, IntegrableOn (β k) (Set.Icc 0 ℓ) volume ∧
    ((∀ x ∈ Set.Icc 0 ℓ, 0 < β k x) ∨ (∀ x ∈ Set.Icc 0 ℓ, β k x < 0))
@[simp] theorem diracWeightL1_iff {β : Fin n → ℝ → ℝ} {ℓ : ℝ} : DiracWeightL1 β ℓ ↔
    0 < ℓ ∧ ∀ k : Fin n, IntegrableOn (β k) (Set.Icc 0 ℓ) volume ∧
      ((∀ x ∈ Set.Icc 0 ℓ, 0 < β k x) ∨ (∀ x ∈ Set.Icc 0 ℓ, β k x < 0)) := by rfl
theorem DiracWeightL1.length_pos {β : Fin n → ℝ → ℝ} {ℓ : ℝ} (hβ : DiracWeightL1 β ℓ) : 0 < ℓ :=
  (diracWeightL1_iff.mp hβ).1
theorem DiracWeightL1.integrableOn {β : Fin n → ℝ → ℝ} {ℓ : ℝ} (hβ : DiracWeightL1 β ℓ)
    (k : Fin n) : IntegrableOn (β k) (Set.Icc 0 ℓ) volume := ((diracWeightL1_iff.mp hβ).2 k).1
theorem DiracWeightL1.sign_const {β : Fin n → ℝ → ℝ} {ℓ : ℝ} (hβ : DiracWeightL1 β ℓ) (k : Fin n) :
    (∀ x ∈ Set.Icc 0 ℓ, 0 < β k x) ∨ (∀ x ∈ Set.Icc 0 ℓ, β k x < 0) :=
  ((diracWeightL1_iff.mp hβ).2 k).2
/-- Under `DiracWeightL1`, every weight entry is nonzero on `[0, ℓ]`. -/
theorem DiracWeightL1.ne_zero {β : Fin n → ℝ → ℝ} {ℓ : ℝ} (hβ : DiracWeightL1 β ℓ) (k : Fin n)
    {x : ℝ} (hx : x ∈ Set.Icc 0 ℓ) : β k x ≠ 0 := by
  rcases hβ.sign_const k with hp | hn
  · exact ne_of_gt (hp x hx)
  · exact ne_of_lt (hn x hx)

/-- Ordered uniform weight condition on `[0, ℓ]` with `nMinus` negative entries and separation
parameter `θ ∈ (0, 1)`. -/
def DiracWeightUniform (nMinus : ℕ) (θ : ℝ) : Prop :=
  0 < ℓ ∧ nMinus ≤ n ∧ 0 < θ ∧ θ < 1 ∧
    (∀ k : Fin n, AEStronglyMeasurable (β k) (volume.restrict (Set.Icc 0 ℓ))) ∧
    (∀ k : Fin n, k.val < nMinus → ∀ x ∈ Set.Icc 0 ℓ, -θ⁻¹ < β k x ∧ β k x < -θ) ∧
    (∀ k : Fin n, nMinus ≤ k.val → ∀ x ∈ Set.Icc 0 ℓ, θ < β k x ∧ β k x < θ⁻¹) ∧
    (∀ j k : Fin n, j ≤ k → ∀ x ∈ Set.Icc 0 ℓ, β j x ≤ β k x) ∧
    (∀ (k : Fin n) (hk : k.val + 1 < n), Set.EqOn (β k) (β ⟨k.val + 1, hk⟩) (Set.Icc 0 ℓ) ∨
      ∀ x ∈ Set.Icc 0 ℓ, β k x + θ < β ⟨k.val + 1, hk⟩ x)
@[simp] theorem diracWeightUniform_iff {β : Fin n → ℝ → ℝ} {ℓ : ℝ} {nMinus : ℕ} {θ : ℝ} :
    DiracWeightUniform β ℓ nMinus θ ↔ 0 < ℓ ∧ nMinus ≤ n ∧ 0 < θ ∧ θ < 1 ∧
      (∀ k : Fin n, AEStronglyMeasurable (β k) (volume.restrict (Set.Icc 0 ℓ))) ∧
      (∀ k : Fin n, k.val < nMinus → ∀ x ∈ Set.Icc 0 ℓ, -θ⁻¹ < β k x ∧ β k x < -θ) ∧
      (∀ k : Fin n, nMinus ≤ k.val → ∀ x ∈ Set.Icc 0 ℓ, θ < β k x ∧ β k x < θ⁻¹) ∧
      (∀ j k : Fin n, j ≤ k → ∀ x ∈ Set.Icc 0 ℓ, β j x ≤ β k x) ∧
      (∀ (k : Fin n) (hk : k.val + 1 < n), Set.EqOn (β k) (β ⟨k.val + 1, hk⟩) (Set.Icc 0 ℓ) ∨
        ∀ x ∈ Set.Icc 0 ℓ, β k x + θ < β ⟨k.val + 1, hk⟩ x) := by rfl

/-- Unordered uniform weight condition on `[0, ℓ]` with separation parameter `θ ∈ (0, 1)`. -/
def DiracWeightUnordered (θ : ℝ) : Prop :=
  0 < ℓ ∧ 0 < θ ∧ θ < 1 ∧
    (∀ k : Fin n, AEStronglyMeasurable (β k) (volume.restrict (Set.Icc 0 ℓ))) ∧
    (∀ k : Fin n, (∀ x ∈ Set.Icc 0 ℓ, θ < |β k x| ∧ |β k x| < θ⁻¹) ∧
      ((∀ x ∈ Set.Icc 0 ℓ, 0 < β k x) ∨ (∀ x ∈ Set.Icc 0 ℓ, β k x < 0))) ∧
    (∀ j k : Fin n, Set.EqOn (β j) (β k) (Set.Icc 0 ℓ) ∨
      (∀ x ∈ Set.Icc 0 ℓ, θ < β j x - β k x) ∨ (∀ x ∈ Set.Icc 0 ℓ, β j x - β k x < -θ))
@[simp] theorem diracWeightUnordered_iff {β : Fin n → ℝ → ℝ} {ℓ : ℝ} {θ : ℝ} :
    DiracWeightUnordered β ℓ θ ↔ 0 < ℓ ∧ 0 < θ ∧ θ < 1 ∧
      (∀ k : Fin n, AEStronglyMeasurable (β k) (volume.restrict (Set.Icc 0 ℓ))) ∧
      (∀ k : Fin n, (∀ x ∈ Set.Icc 0 ℓ, θ < |β k x| ∧ |β k x| < θ⁻¹) ∧
        ((∀ x ∈ Set.Icc 0 ℓ, 0 < β k x) ∨ (∀ x ∈ Set.Icc 0 ℓ, β k x < 0))) ∧
      (∀ j k : Fin n, Set.EqOn (β j) (β k) (Set.Icc 0 ℓ) ∨
        (∀ x ∈ Set.Icc 0 ℓ, θ < β j x - β k x) ∨ (∀ x ∈ Set.Icc 0 ℓ, β j x - β k x < -θ)) := by rfl

/-- Integrability condition `Q ∈ L¹([0, ℓ]; ℂ^{n × n})` for a Dirac-type potential matrix. -/
def DiracPotentialL1 : Prop :=
  ∀ j k : Fin n, IntegrableOn (fun x ↦ Q x j k) (Set.Icc 0 ℓ) volume
@[simp] theorem diracPotentialL1_iff {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} {ℓ : ℝ} :
    DiracPotentialL1 Q ℓ ↔
      ∀ j k : Fin n, IntegrableOn (fun x ↦ Q x j k) (Set.Icc 0 ℓ) volume := by rfl

/-- Zero block-diagonal condition: `Q_{jk} ≡ 0` on `[0, ℓ]` whenever `β_j ≡ β_k` on `[0, ℓ]`. -/
def HasZeroBlockDiag : Prop :=
  ∀ j k : Fin n, Set.EqOn (β j) (β k) (Set.Icc 0 ℓ) → ∀ x ∈ Set.Icc 0 ℓ, Q x j k = 0
@[simp] theorem hasZeroBlockDiag_iff {β : Fin n → ℝ → ℝ}
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} {ℓ : ℝ} :
    HasZeroBlockDiag β Q ℓ ↔
      ∀ j k : Fin n, Set.EqOn (β j) (β k) (Set.Icc 0 ℓ) → ∀ x ∈ Set.Icc 0 ℓ, Q x j k = 0 := by rfl

private lemma diracWeightUniform_sep_lt {β : Fin n → ℝ → ℝ} {ℓ : ℝ} {nMinus : ℕ} {θ : ℝ}
    (hβ : DiracWeightUniform β ℓ nMinus θ) :
    ∀ {j k : Fin n}, j.val ≤ k.val →
      Set.EqOn (β j) (β k) (Set.Icc 0 ℓ) ∨ ∀ x ∈ Set.Icc 0 ℓ, β j x + θ < β k x := by
  obtain ⟨_, _, _, _, _, _, _, hmono, hadj⟩ := hβ
  intro j k hjk; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk
  induction d generalizing k with
  | zero => left; have : j = k := Fin.ext (by omega); subst this; exact Set.eqOn_refl _ _
  | succ d ih =>
    let k' : Fin n := ⟨j.val + d, by omega⟩
    have hk'_val : k'.val = j.val + d := rfl
    have hk_succ : k'.val + 1 < n := by omega
    have hstep : k = ⟨k'.val + 1, hk_succ⟩ := Fin.ext (by omega)
    rcases ih (k := k') (by omega) (by omega) with heq | hsep
    · rcases hadj k' hk_succ with heq' | hsep'
      · left; rw [hstep]; exact heq.trans heq'
      · right; rw [hstep]; intro x hx; rw [heq hx]; exact hsep' x hx
    · right; intro x hx
      linarith [hsep x hx, hmono k' k (by change k'.val ≤ k.val; omega) x hx]

/-- Ordered uniform weights satisfy the unordered uniform weight condition. -/
theorem DiracWeightUniform.toDiracWeightUnordered {β : Fin n → ℝ → ℝ} {ℓ : ℝ}
    {nMinus : ℕ} {θ : ℝ} (hβ : DiracWeightUniform β ℓ nMinus θ) :
    DiracWeightUnordered β ℓ θ := by
  have ⟨hℓ, _, hθ0, hθ1, hmeas, hneg, hpos, _, _⟩ := hβ
  refine ⟨hℓ, hθ0, hθ1, hmeas, fun k ↦ ?_, fun j k ↦ ?_⟩
  · by_cases hk : k.val < nMinus
    · refine ⟨fun x hx ↦ ?_, Or.inr fun x hx ↦ by linarith [(hneg k hk x hx).2]⟩
      obtain ⟨h1, h2⟩ := hneg k hk x hx
      rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
    · have hk' : nMinus ≤ k.val := Nat.le_of_not_lt hk
      refine ⟨fun x hx ↦ ?_, Or.inl fun x hx ↦ by linarith [(hpos k hk' x hx).1]⟩
      obtain ⟨h1, h2⟩ := hpos k hk' x hx; rw [abs_of_pos (by linarith)]; exact ⟨h1, h2⟩
  · rcases le_total j.val k.val with hjk | hkj
    · rcases diracWeightUniform_sep_lt hβ hjk with heq | hsep
      · exact Or.inl heq
      · exact Or.inr (Or.inr fun x hx ↦ by linarith [hsep x hx])
    · rcases diracWeightUniform_sep_lt hβ hkj with heq | hsep
      · exact Or.inl heq.symm
      · exact Or.inr (Or.inl fun x hx ↦ by linarith [hsep x hx])

/-- Unordered uniform weights satisfy the standing `L¹` weight condition. -/
theorem DiracWeightUnordered.toDiracWeightL1 {β : Fin n → ℝ → ℝ} {ℓ : ℝ} {θ : ℝ}
    (hβ : DiracWeightUnordered β ℓ θ) : DiracWeightL1 β ℓ := by
  obtain ⟨hℓ, _, _, hmeas, hbound, _⟩ := hβ
  refine ⟨hℓ, fun k ↦ ⟨Integrable.of_bound (hmeas k) θ⁻¹ ?_, (hbound k).2⟩⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs]; exact le_of_lt ((hbound k).1 x hx).2

/-- Ordered uniform weights satisfy the standing `L¹` weight condition. -/
theorem DiracWeightUniform.toDiracWeightL1 {β : Fin n → ℝ → ℝ} {ℓ : ℝ} {nMinus : ℕ} {θ : ℝ}
    (hβ : DiracWeightUniform β ℓ nMinus θ) : DiracWeightL1 β ℓ :=
  hβ.toDiracWeightUnordered.toDiracWeightL1

/-- Under `DiracWeightL1`, each integrated phase `ρ_k` is absolutely continuous on `[0, ℓ]`. -/
theorem DiracWeightL1.absolutelyContinuousOnInterval_diracPhase {β : Fin n → ℝ → ℝ} {ℓ : ℝ}
    (hβ : DiracWeightL1 β ℓ) (k : Fin n) :
    AbsolutelyContinuousOnInterval (diracPhase β k) 0 ℓ :=
  ((intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hβ.length_pos)).mpr
    (hβ.integrableOn k)).absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc

/-- If `β_k > 0` on `[0, ℓ]` under `DiracWeightL1`, then `diracPhase β k` is strictly increasing
on `[0, ℓ]`. -/
theorem DiracWeightL1.strictMonoOn_diracPhase {β : Fin n → ℝ → ℝ} {ℓ : ℝ}
    (hβ : DiracWeightL1 β ℓ) (k : Fin n) (hpos : ∀ x ∈ Set.Icc 0 ℓ, 0 < β k x) :
    StrictMonoOn (diracPhase β k) (Set.Icc 0 ℓ) := by
  intro x hx y hy hxy
  have hint_x : IntervalIntegrable (β k) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      ((hβ.integrableOn k).mono_set (Set.Icc_subset_Icc_right hx.2))
  have hint_xy : IntervalIntegrable (β k) volume x y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hxy)).mpr
      ((hβ.integrableOn k).mono_set (Set.Icc_subset_Icc hx.1 hy.2))
  have hsub : diracPhase β k y - diracPhase β k x = ∫ t in Set.Ioc x y, β k t := by
    rw [diracPhase_def, diracPhase_def,
      ← intervalIntegral.integral_add_adjacent_intervals hint_x hint_xy,
      add_sub_cancel_left, intervalIntegral.integral_of_le (le_of_lt hxy)]
  have hsub_supp : Set.Ioc x y ⊆ Function.support (β k) ∩ Set.Ioc x y := fun t ht ↦
    ⟨ne_of_gt (hpos t ⟨le_trans hx.1 (le_of_lt ht.1), le_trans ht.2 hy.2⟩), ht⟩
  have hpos_int : 0 < ∫ t in Set.Ioc x y, β k t := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
    · exact lt_of_lt_of_le
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy))
        (measure_mono hsub_supp)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact le_of_lt (hpos t ⟨le_trans hx.1 (le_of_lt ht.1), le_trans ht.2 hy.2⟩)
    · exact (hβ.integrableOn k).mono_set
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hx.1 hy.2))
  linarith

/-- If `β_k < 0` on `[0, ℓ]` under `DiracWeightL1`, then `diracPhase β k` is strictly decreasing
on `[0, ℓ]`. -/
theorem DiracWeightL1.strictAntiOn_diracPhase {β : Fin n → ℝ → ℝ} {ℓ : ℝ}
    (hβ : DiracWeightL1 β ℓ) (k : Fin n) (hneg : ∀ x ∈ Set.Icc 0 ℓ, β k x < 0) :
    StrictAntiOn (diracPhase β k) (Set.Icc 0 ℓ) := by
  have hβ_neg : DiracWeightL1 (fun j x ↦ -β j x) ℓ := by
    refine ⟨hβ.length_pos, fun j ↦ ⟨(hβ.integrableOn j).neg, ?_⟩⟩
    rcases hβ.sign_const j with hp | hn
    · exact Or.inr fun x hx ↦ neg_lt_zero.mpr (hp x hx)
    · exact Or.inl fun x hx ↦ neg_pos.mpr (hn x hx)
  intro x hx y hy hxy
  have hlt := hβ_neg.strictMonoOn_diracPhase k (fun t ht ↦ neg_pos.mpr (hneg t ht)) hx hy hxy
  rw [diracPhase_def, diracPhase_def, intervalIntegral.integral_neg,
    intervalIntegral.integral_neg] at hlt
  rw [diracPhase_def, diracPhase_def]; linarith

/-- Positive weight `β_k > 0` on `[0, ℓ]` implies positive endpoint phase `b_k > 0`. -/
theorem DiracWeightL1.diracPhaseEnd_pos {β : Fin n → ℝ → ℝ} {ℓ : ℝ} (hβ : DiracWeightL1 β ℓ)
    (k : Fin n) (hpos : ∀ x ∈ Set.Icc 0 ℓ, 0 < β k x) : 0 < diracPhaseEnd β ℓ k := by
  simpa [diracPhaseEnd_def] using hβ.strictMonoOn_diracPhase k hpos
    (Set.left_mem_Icc.mpr (le_of_lt hβ.length_pos))
    (Set.right_mem_Icc.mpr (le_of_lt hβ.length_pos)) hβ.length_pos

/-- Negative weight `β_k < 0` on `[0, ℓ]` implies negative endpoint phase `b_k < 0`. -/
theorem DiracWeightL1.diracPhaseEnd_neg {β : Fin n → ℝ → ℝ} {ℓ : ℝ} (hβ : DiracWeightL1 β ℓ)
    (k : Fin n) (hneg : ∀ x ∈ Set.Icc 0 ℓ, β k x < 0) : diracPhaseEnd β ℓ k < 0 := by
  simpa [diracPhaseEnd_def] using hβ.strictAntiOn_diracPhase k hneg
    (Set.left_mem_Icc.mpr (le_of_lt hβ.length_pos))
    (Set.right_mem_Icc.mpr (le_of_lt hβ.length_pos)) hβ.length_pos

/-- Under `DiracWeightL1`, every endpoint phase `b_k` is nonzero. -/
theorem DiracWeightL1.diracPhaseEnd_ne_zero {β : Fin n → ℝ → ℝ} {ℓ : ℝ}
    (hβ : DiracWeightL1 β ℓ) (k : Fin n) : diracPhaseEnd β ℓ k ≠ 0 := by
  rcases hβ.sign_const k with hp | hn
  · exact ne_of_gt (hβ.diracPhaseEnd_pos k hp)
  · exact ne_of_lt (hβ.diracPhaseEnd_neg k hn)

end WeightsAndPhases

/-! ### Section 2: Weighted Hilbert Space -/

/-- Weighted measure `|β(x)| dx` restricted to `[0, ℓ]`. -/
noncomputable def diracWeightMeasure (β : ℝ → ℝ) (ℓ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc 0 ℓ)).withDensity (fun x ↦ ENNReal.ofReal |β x|)
theorem diracWeightMeasure_def (β : ℝ → ℝ) (ℓ : ℝ) : diracWeightMeasure β ℓ =
    (volume.restrict (Set.Icc 0 ℓ)).withDensity (fun x ↦ ENNReal.ofReal |β x|) := by rfl

/-- For the constant unit weight `β ≡ 1`, `diracWeightMeasure` is Lebesgue measure on `[0, ℓ]`. -/
theorem diracWeightMeasure_one (ℓ : ℝ) :
    diracWeightMeasure (fun _ ↦ 1) ℓ = volume.restrict (Set.Icc 0 ℓ) := by
  rw [diracWeightMeasure_def]; simp

/-- The weighted measure is absolutely continuous with respect to Lebesgue measure on `[0, ℓ]`. -/
theorem diracWeightMeasure_absolutelyContinuous (β : ℝ → ℝ) (ℓ : ℝ) :
    diracWeightMeasure β ℓ ≪ volume.restrict (Set.Icc 0 ℓ) := by
  rw [diracWeightMeasure_def]; exact withDensity_absolutelyContinuous _ _

/-- The weighted Hilbert space `𝔗 = ⨁_{k=1}^n L²_{|β_k|}[0, ℓ]`. -/
abbrev DiracWeightedSpace {n : ℕ} (β : Fin n → ℝ → ℝ) (ℓ : ℝ) : Type :=
  PiLp 2 (fun k : Fin n ↦ Lp ℂ 2 (diracWeightMeasure (β k) ℓ))

/-- The unweighted Hilbert space `L²([0, ℓ]; ℂⁿ)` modeled as a `PiLp 2` direct sum. -/
abbrev DiracL2Space (n : ℕ) (ℓ : ℝ) : Type :=
  PiLp 2 (fun _ : Fin n ↦ Lp ℂ 2 (volume.restrict (Set.Icc 0 ℓ)))

/-- Verification that `DiracWeightedSpace β ℓ` carries a canonical `InnerProductSpace ℂ`. -/
theorem diracWeightedSpace_innerProductSpace {n : ℕ} (β : Fin n → ℝ → ℝ) (ℓ : ℝ) :
    Nonempty (InnerProductSpace ℂ (DiracWeightedSpace β ℓ)) := ⟨inferInstance⟩

/-- Verification that `DiracWeightedSpace β ℓ` is a complete metric space. -/
theorem diracWeightedSpace_completeSpace {n : ℕ} (β : Fin n → ℝ → ℝ) (ℓ : ℝ) :
    CompleteSpace (DiracWeightedSpace β ℓ) := inferInstance

/-- Two continuous functions on `[0, ℓ]` that agree almost everywhere with respect to
`diracWeightMeasure β ℓ` (with `0 < ℓ`, measurable `β`, and `β ≠ 0` on `[0, ℓ]`) agree everywhere
on `[0, ℓ]`. -/
theorem eqOn_Icc_of_ae_eq_diracWeightMeasure {E : Type*} [TopologicalSpace E] [T2Space E]
    {β : ℝ → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hmeas : AEStronglyMeasurable β (volume.restrict (Set.Icc 0 ℓ)))
    (hβne : ∀ x ∈ Set.Icc 0 ℓ, β x ≠ 0)
    {f g : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 ℓ)) (hg : ContinuousOn g (Set.Icc 0 ℓ))
    (hae : f =ᵐ[diracWeightMeasure β ℓ] g) : Set.EqOn f g (Set.Icc 0 ℓ) := by
  intro x₀ hx₀; by_contra hne
  have hpre : (fun x ↦ (f x, g x)) ⁻¹' (Set.diagonal E)ᶜ ∈ nhdsWithin x₀ (Set.Icc 0 ℓ) :=
    ((hf x₀ hx₀).prodMk (hg x₀ hx₀)) (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hpre
  let a : ℝ := max 0 (x₀ - ε / 2)
  let b : ℝ := min ℓ (x₀ + ε / 2)
  have hab : a < b := by
    simp only [a, b, max_lt_iff, lt_min_iff]
    exact ⟨⟨hℓ, by linarith [hx₀.2]⟩, ⟨by linarith [hx₀.1], by linarith⟩⟩
  have hU_sub : Set.Ioo a b ⊆ Set.Icc 0 ℓ := fun x hx ↦
    ⟨le_trans (le_max_left _ _) (le_of_lt hx.1), le_trans (le_of_lt hx.2) (min_le_left _ _)⟩
  have hU_ne : Set.Ioo a b ⊆ {x : ℝ | f x ≠ g x} := fun x hx ↦ hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [lt_of_le_of_lt (le_max_right 0 (x₀ - ε / 2)) hx.1],
      by linarith [lt_of_lt_of_le hx.2 (min_le_right ℓ (x₀ + ε / 2))]⟩, hU_sub hx⟩
  have hzero_U : diracWeightMeasure β ℓ (Set.Ioo a b) = 0 := measure_mono_null hU_ne hae
  rw [diracWeightMeasure_def, withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_restrict_of_subset hU_sub] at hzero_U
  have hae_w : AEMeasurable (fun x ↦ ENNReal.ofReal |β x|) (volume.restrict (Set.Ioo a b)) :=
    (hmeas.mono_measure (Measure.restrict_mono hU_sub le_rfl)).norm.aemeasurable.ennreal_ofReal
  have hvol_zero : volume (Set.Ioo a b) = 0 := by
    have : volume.restrict (Set.Ioo a b) (Set.Ioo a b) = 0 :=
      measure_mono_null (fun x hx ↦ ne_of_gt (ENNReal.ofReal_pos.mpr
        (abs_pos.mpr (hβne x (hU_sub hx))))) ((lintegral_eq_zero_iff' hae_w).mp hzero_U)
    simpa [Measure.restrict_apply_self] using this
  rw [Real.volume_Ioo] at hvol_zero
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)) hvol_zero

/-! ### Section 3: Differential Expression, Boundary Conditions, and BVP Operator -/

section DiffExprAndBoundary

variable {n : ℕ} (β : Fin n → ℝ → ℝ) (Q : ℝ → Matrix (Fin n) (Fin n) ℂ)
  (C D : Matrix (Fin n) (Fin n) ℂ) (ℓ : ℝ)

/-- Formal Dirac-type differential expression
`ℒ(Q) y (x) = -i B(x)⁻¹ (y'(x) + Q(x) y(x))`. -/
noncomputable def diracDiffExpr (y : ℝ → Fin n → ℂ) (x : ℝ) : Fin n → ℂ :=
  (-Complex.I) • (diracWeightInvMatrix β x *ᵥ (deriv y x + Q x *ᵥ y x))
theorem diracDiffExpr_def (y : ℝ → Fin n → ℂ) :
    diracDiffExpr β Q y =
      fun x ↦ (-Complex.I) • (diracWeightInvMatrix β x *ᵥ (deriv y x + Q x *ᵥ y x)) := by rfl
@[simp] theorem diracDiffExpr_apply (y : ℝ → Fin n → ℂ) (x : ℝ) :
    diracDiffExpr β Q y x =
      (-Complex.I) • (diracWeightInvMatrix β x *ᵥ (deriv y x + Q x *ᵥ y x)) := by rfl
theorem diracDiffExpr_zero (x : ℝ) : diracDiffExpr β Q 0 x = 0 := by
  simp [diracDiffExpr_apply]

/-- Two-point linear boundary map `U(y) = C y(0) + D y(ℓ)`. -/
def diracBoundaryMap (y : ℝ → Fin n → ℂ) : Fin n → ℂ := C *ᵥ y 0 + D *ᵥ y ℓ
theorem diracBoundaryMap_def (y : ℝ → Fin n → ℂ) :
    diracBoundaryMap C D ℓ y = C *ᵥ y 0 + D *ᵥ y ℓ := by rfl
@[simp] theorem diracBoundaryMap_apply (y : ℝ → Fin n → ℂ) (k : Fin n) :
    diracBoundaryMap C D ℓ y k = (C *ᵥ y 0) k + (D *ᵥ y ℓ) k := by rfl
@[simp] theorem diracBoundaryMap_zero : diracBoundaryMap C D ℓ 0 = 0 := by
  simp [diracBoundaryMap_def]

/-- The boundary map is additive. -/
theorem diracBoundaryMap_add (y₁ y₂ : ℝ → Fin n → ℂ) :
    diracBoundaryMap C D ℓ (y₁ + y₂) = diracBoundaryMap C D ℓ y₁ + diracBoundaryMap C D ℓ y₂ := by
  simp only [diracBoundaryMap_def, Pi.add_apply, Matrix.mulVec_add]; abel

/-- The boundary map is homogeneous with respect to complex scalar multiplication. -/
theorem diracBoundaryMap_smul (c : ℂ) (y : ℝ → Fin n → ℂ) :
    diracBoundaryMap C D ℓ (c • y) = c • diracBoundaryMap C D ℓ y := by
  simp only [diracBoundaryMap_def, Pi.smul_apply, Matrix.mulVec_smul, smul_add]

/-- Horizontal concatenation `[C | D]` of two `n × n` complex matrices. -/
def boundaryBlockMatrix : Matrix (Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.of fun i ↦ Sum.elim (C i) (D i)
theorem boundaryBlockMatrix_def :
    boundaryBlockMatrix C D = Matrix.of fun i ↦ Sum.elim (C i) (D i) := by rfl
@[simp] theorem boundaryBlockMatrix_inl (i j : Fin n) :
    boundaryBlockMatrix C D i (Sum.inl j) = C i j := by rfl
@[simp] theorem boundaryBlockMatrix_inr (i j : Fin n) :
    boundaryBlockMatrix C D i (Sum.inr j) = D i j := by rfl

/-- Product `[C | D] [C | D]ᴴ = C Cᴴ + D Dᴴ`. -/
theorem boundaryBlockMatrix_mul_conjTranspose :
    boundaryBlockMatrix C D * (boundaryBlockMatrix C D)ᴴ = C * Cᴴ + D * Dᴴ := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.conjTranspose_apply,
    boundaryBlockMatrix_inl, boundaryBlockMatrix_inr]

/-- Full-rank condition on a boundary matrix pair `(C, D)`: `ker(C Cᴴ + D Dᴴ) = ⊥`,
equivalently `rank [C | D] = n`. -/
def IsFullRankBoundaryPair : Prop := LinearMap.ker (C * Cᴴ + D * Dᴴ).mulVecLin = ⊥
@[simp] theorem isFullRankBoundaryPair_iff_ker_eq_bot {C D : Matrix (Fin n) (Fin n) ℂ} :
    IsFullRankBoundaryPair C D ↔ LinearMap.ker (C * Cᴴ + D * Dᴴ).mulVecLin = ⊥ := by rfl

private lemma dotProduct_star_mul_conjTranspose {ι α : Type*} [Fintype ι] [Fintype α]
    (A : Matrix ι α ℂ) (v : ι → ℂ) :
    dotProduct (star v) ((A * Aᴴ) *ᵥ v) = ∑ j : α, ((‖(Aᴴ *ᵥ v) j‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec]
  have hvec : star v ᵥ* A = star (Aᴴ *ᵥ v) := by
    ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  rw [hvec]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma ker_mul_conjTranspose_eq_ker_conjTranspose {ι α : Type*} [Fintype ι] [Fintype α]
    (A : Matrix ι α ℂ) :
    LinearMap.ker (A * Aᴴ).mulVecLin = LinearMap.ker Aᴴ.mulVecLin := by
  ext v; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]⟩
  have hdot : dotProduct (star v) ((A * Aᴴ) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  rw [dotProduct_star_mul_conjTranspose] at hdot
  have hre : ∑ j : α, ‖(Aᴴ *ᵥ v) j‖ ^ 2 = 0 := by
    have h0 := congrArg Complex.re hdot
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at h0; exact h0
  ext j
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hre j (Finset.mem_univ j)))

/-- Rank characterization: `(C, D)` is a full-rank boundary pair if and only if
`rank [C | D] = n`. -/
theorem isFullRankBoundaryPair_iff_rank_eq {C D : Matrix (Fin n) (Fin n) ℂ} :
    IsFullRankBoundaryPair C D ↔ (boundaryBlockMatrix C D).rank = n := by
  let M := boundaryBlockMatrix C D
  have hM : M * Mᴴ = C * Cᴴ + D * Dᴴ := boundaryBlockMatrix_mul_conjTranspose C D
  have hker := ker_mul_conjTranspose_eq_ker_conjTranspose M
  have hnull1 := LinearMap.finrank_range_add_finrank_ker (M * Mᴴ).mulVecLin
  have hnull2 := LinearMap.finrank_range_add_finrank_ker Mᴴ.mulVecLin
  have hrank_conj : Mᴴ.rank = M.rank := by
    have h1 : LinearMap.ker (Mᴴ * M).mulVecLin = LinearMap.ker M.mulVecLin := by
      simpa [Matrix.conjTranspose_conjTranspose] using
        ker_mul_conjTranspose_eq_ker_conjTranspose Mᴴ
    have hnA := LinearMap.finrank_range_add_finrank_ker (Mᴴ * M).mulVecLin
    have hnB := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hEq1 : (Mᴴ * M).rank = M.rank := by
      change Module.finrank ℂ (LinearMap.range (Mᴴ * M).mulVecLin) =
        Module.finrank ℂ (LinearMap.range M.mulVecLin)
      rw [h1] at hnA; omega
    have hEq2 : (M * Mᴴ).rank = Mᴴ.rank := by
      change Module.finrank ℂ (LinearMap.range (M * Mᴴ).mulVecLin) =
        Module.finrank ℂ (LinearMap.range Mᴴ.mulVecLin)
      rw [hker] at hnull1; omega
    exact le_antisymm (hEq2 ▸ Matrix.rank_mul_le_left M Mᴴ)
      (hEq1 ▸ Matrix.rank_mul_le_left Mᴴ M)
  rw [isFullRankBoundaryPair_iff_ker_eq_bot, ← hM, hker]
  rw [Module.finrank_fin_fun] at hnull2
  change Mᴴ.rank + Module.finrank ℂ (LinearMap.ker Mᴴ.mulVecLin) = n at hnull2
  rw [hrank_conj] at hnull2
  change LinearMap.ker Mᴴ.mulVecLin = ⊥ ↔ M.rank = n
  refine ⟨fun hk ↦ ?_, fun hrn ↦ Submodule.finrank_eq_zero.mp (by omega)⟩
  have h0 : Module.finrank ℂ (LinearMap.ker Mᴴ.mulVecLin) = 0 := by rw [hk, finrank_bot]
  omega

/-- Determinant characterization: `(C, D)` is a full-rank boundary pair if and only if
`det(C Cᴴ + D Dᴴ) ≠ 0`. -/
theorem isFullRankBoundaryPair_iff_det_ne_zero {C D : Matrix (Fin n) (Fin n) ℂ} :
    IsFullRankBoundaryPair C D ↔ (C * Cᴴ + D * Dᴴ).det ≠ 0 := by
  rw [isFullRankBoundaryPair_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  change Function.Injective (C * Cᴴ + D * Dᴴ).mulVec ↔ _
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

private lemma ae_differentiableAt_vec {y : ℝ → Fin n → ℂ} {ℓ : ℝ}
    (hy : AbsolutelyContinuousOnInterval y 0 ℓ) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc 0 ℓ)), DifferentiableAt ℝ y x := by
  have hcoord : ∀ k : Fin n,
      ∀ᵐ x ∂(volume.restrict (Set.Icc 0 ℓ)), DifferentiableAt ℝ (fun t ↦ y t k) x := fun k ↦ by
    have hlip_eval : LipschitzWith 1 (fun v : Fin n → ℂ ↦ v k) :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by simpa using dist_le_pi_dist u v k
    have hlip_re : LipschitzWith 1 (fun z : ℂ ↦ z.re) :=
      LipschitzWith.of_dist_le_mul fun z w ↦ by
        simpa [Real.dist_eq, Complex.dist_eq] using Complex.abs_re_le_norm (z - w)
    have hlip_im : LipschitzWith 1 (fun z : ℂ ↦ z.im) :=
      LipschitzWith.of_dist_le_mul fun z w ↦ by
        simpa [Real.dist_eq, Complex.dist_eq] using Complex.abs_im_le_norm (z - w)
    have hyk := hlip_eval.comp_absolutelyContinuousOnInterval hy
    have hre := ae_restrict_of_ae (s := Set.Icc 0 ℓ)
      (hlip_re.comp_absolutelyContinuousOnInterval hyk).ae_differentiableAt
    have him := ae_restrict_of_ae (s := Set.Icc 0 ℓ)
      (hlip_im.comp_absolutelyContinuousOnInterval hyk).ae_differentiableAt
    filter_upwards [hre, him, ae_restrict_mem measurableSet_Icc] with x hxre hxim hxIcc
    have h1 := Complex.ofRealCLM.differentiableAt.comp x (hxre (Set.Icc_subset_uIcc hxIcc))
    have h2 := (Complex.ofRealCLM.differentiableAt.comp x
      (hxim (Set.Icc_subset_uIcc hxIcc))).mul_const Complex.I
    have h12 : DifferentiableAt ℝ (fun t ↦ ((y t k).re : ℂ) + ((y t k).im : ℂ) * Complex.I) x :=
      h1.add h2
    have heq : (fun t ↦ ((y t k).re : ℂ) + ((y t k).im : ℂ) * Complex.I) = fun t ↦ y t k := by
      ext t; exact Complex.re_add_im (y t k)
    exact heq ▸ h12
  rw [← ae_all_iff] at hcoord
  filter_upwards [hcoord] with x hx; exact differentiableAt_pi.mpr hx

private lemma ae_eq_deriv_of_eqOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℓ : ℝ} {f g : ℝ → E} (hfg : Set.EqOn f g (Set.Icc 0 ℓ)) :
    deriv f =ᵐ[volume.restrict (Set.Icc 0 ℓ)] deriv g := by
  have hdiff : volume (Set.Icc 0 ℓ \ Set.Ioo 0 ℓ) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null (measure_singleton (0 : ℝ)) (measure_singleton ℓ))
    rcases hx with ⟨⟨h0, h1⟩, hnot⟩
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
    rcases hnot with hle0 | hge1
    · exact Or.inl (le_antisymm hle0 h0)
    · exact Or.inr (le_antisymm h1 hge1)
  have hae_Ioo : ∀ᵐ x ∂(volume.restrict (Set.Icc 0 ℓ)), x ∈ Set.Ioo 0 ℓ := by
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hdiff
    simp only [Set.mem_ofPred_eq, not_imp] at hx; exact hx
  filter_upwards [hae_Ioo] with x hx
  exact Filter.EventuallyEq.deriv_eq (by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact hfg (Set.Ioo_subset_Icc_self ht))

private lemma diracDiffExpr_add_ae {ℓ : ℝ} {μ : Measure ℝ}
    (hμ : μ ≪ volume.restrict (Set.Icc 0 ℓ)) {y₁ y₂ : ℝ → Fin n → ℂ}
    (hy₁ : AbsolutelyContinuousOnInterval y₁ 0 ℓ)
    (hy₂ : AbsolutelyContinuousOnInterval y₂ 0 ℓ) (k : Fin n) :
    (fun x ↦ diracDiffExpr β Q (y₁ + y₂) x k) =ᵐ[μ]
      fun x ↦ diracDiffExpr β Q y₁ x k + diracDiffExpr β Q y₂ x k := by
  filter_upwards [hμ (ae_differentiableAt_vec hy₁),
    hμ (ae_differentiableAt_vec hy₂)] with x hx1 hx2
  simp only [diracDiffExpr_apply, deriv_add hx1 hx2, Pi.add_apply, Matrix.mulVec_add, smul_add]
  ring

private lemma diracDiffExpr_smul_ae {ℓ : ℝ} {μ : Measure ℝ}
    (hμ : μ ≪ volume.restrict (Set.Icc 0 ℓ)) (c : ℂ) {y : ℝ → Fin n → ℂ}
    (hy : AbsolutelyContinuousOnInterval y 0 ℓ) (k : Fin n) :
    (fun x ↦ diracDiffExpr β Q (c • y) x k) =ᵐ[μ] fun x ↦ c * diracDiffExpr β Q y x k := by
  filter_upwards [hμ (ae_differentiableAt_vec hy)] with x hx
  have hderiv : deriv (c • y) x = c • deriv y x := (hx.hasDerivAt.const_smul c).deriv
  simp only [diracDiffExpr_apply, hderiv, Pi.smul_apply, Matrix.mulVec_smul, ← smul_add,
    smul_eq_mul]
  ring

private def mkDiracSubmodule (μ : Fin n → Measure ℝ)
    (hμ : ∀ k, μ k ≪ volume.restrict (Set.Icc 0 ℓ)) :
    Submodule ℂ (PiLp 2 (fun k : Fin n ↦ Lp ℂ 2 (μ k))) where
  carrier := {f | ∃ y : ℝ → Fin n → ℂ,
    (AbsolutelyContinuousOnInterval y 0 ℓ ∧ diracBoundaryMap C D ℓ y = 0 ∧
      ∀ k : Fin n, MemLp (fun x ↦ diracDiffExpr β Q y x k) 2 (μ k)) ∧
    ∀ k : Fin n, (fun x ↦ y x k) =ᵐ[μ k] f k}
  zero_mem' :=
    ⟨0, ⟨(LipschitzWith.const (0 : Fin n → ℂ)).lipschitzOnWith.absolutelyContinuousOnInterval,
      diracBoundaryMap_zero C D ℓ, fun _ ↦ by simp⟩, fun k ↦ (Lp.coeFn_zero ℂ 2 (μ k)).symm⟩
  add_mem' := by
    rintro f₁ f₂ ⟨y₁, ⟨hac₁, hbc₁, hlp₁⟩, hf₁⟩ ⟨y₂, ⟨hac₂, hbc₂, hlp₂⟩, hf₂⟩
    refine ⟨y₁ + y₂, ⟨hac₁.add hac₂, by rw [diracBoundaryMap_add, hbc₁, hbc₂, add_zero],
      fun k ↦ ((hlp₁ k).add (hlp₂ k)).ae_eq (diracDiffExpr_add_ae β Q (hμ k) hac₁ hac₂ k).symm⟩,
      fun k ↦ ((hf₁ k).add (hf₂ k)).trans (Lp.coeFn_add (f₁ k) (f₂ k)).symm⟩
  smul_mem' := by
    rintro c f ⟨y, ⟨hac, hbc, hlp⟩, hf⟩
    refine ⟨c • y, ⟨hac.const_smul c, by rw [diracBoundaryMap_smul, hbc, smul_zero],
      fun k ↦ ((hlp k).const_mul c).ae_eq (diracDiffExpr_smul_ae β Q (hμ k) c hac k).symm⟩,
      fun k ↦ ?_⟩
    have h1 : (fun x ↦ (c • y) x k) =ᵐ[μ k] fun x ↦ c * (f k : ℝ → ℂ) x := by
      filter_upwards [hf k] with x hx; simp [hx]
    exact h1.trans (Lp.coeFn_smul c (f k)).symm

private lemma mkDirac_toLp_congr {μ : Fin n → Measure ℝ}
    (hμ : ∀ k, μ k ≪ volume.restrict (Set.Icc 0 ℓ))
    (huniq : ∀ (k : Fin n) {f g : ℝ → ℂ}, ContinuousOn f (Set.Icc 0 ℓ) →
      ContinuousOn g (Set.Icc 0 ℓ) → f =ᵐ[μ k] g → Set.EqOn f g (Set.Icc 0 ℓ))
    {y₁ y₂ : ℝ → Fin n → ℂ} (hy₁ : AbsolutelyContinuousOnInterval y₁ 0 ℓ)
    (hy₂ : AbsolutelyContinuousOnInterval y₂ 0 ℓ)
    (hae : ∀ k : Fin n, (fun x ↦ y₁ x k) =ᵐ[μ k] fun x ↦ y₂ x k)
    (hm₁ : ∀ k : Fin n, MemLp (fun x ↦ diracDiffExpr β Q y₁ x k) 2 (μ k))
    (hm₂ : ∀ k : Fin n, MemLp (fun x ↦ diracDiffExpr β Q y₂ x k) 2 (μ k)) :
    (WithLp.toLp 2 fun k ↦ (hm₁ k).toLp (fun x ↦ diracDiffExpr β Q y₁ x k)) =
      (WithLp.toLp 2 fun k ↦ (hm₂ k).toLp (fun x ↦ diracDiffExpr β Q y₂ x k)) := by
  have heqOn : Set.EqOn y₁ y₂ (Set.Icc 0 ℓ) := fun x hx ↦ by
    ext k
    exact huniq k
      (((continuous_apply k).comp_continuousOn hy₁.continuousOn).mono Set.Icc_subset_uIcc)
      (((continuous_apply k).comp_continuousOn hy₂.continuousOn).mono Set.Icc_subset_uIcc)
      (hae k) hx
  have hderiv := ae_eq_deriv_of_eqOn_Icc heqOn
  refine PiLp.ext fun k ↦ Lp.ext ?_
  filter_upwards [(hm₁ k).coeFn_toLp, (hm₂ k).coeFn_toLp, hμ k hderiv,
    hμ k (ae_restrict_mem measurableSet_Icc)] with x hx1 hx2 hdx hxIcc
  rw [hx1, hx2, diracDiffExpr_apply, diracDiffExpr_apply, hdx, heqOn hxIcc]

private noncomputable def mkDiracOperator (μ : Fin n → Measure ℝ)
    (hμ : ∀ k, μ k ≪ volume.restrict (Set.Icc 0 ℓ))
    (huniq : ∀ (k : Fin n) {f g : ℝ → ℂ}, ContinuousOn f (Set.Icc 0 ℓ) →
      ContinuousOn g (Set.Icc 0 ℓ) → f =ᵐ[μ k] g → Set.EqOn f g (Set.Icc 0 ℓ)) :
    PiLp 2 (fun k : Fin n ↦ Lp ℂ 2 (μ k)) →ₗ.[ℂ] PiLp 2 (fun k : Fin n ↦ Lp ℂ 2 (μ k)) where
  domain := mkDiracSubmodule β Q C D ℓ μ hμ
  toFun :=
    { toFun := fun f ↦
        let y := Classical.choose f.property
        let hy := (Classical.choose_spec f.property).1
        WithLp.toLp 2 fun k ↦ (hy.2.2 k).toLp (fun x ↦ diracDiffExpr β Q y x k)
      map_add' := fun f₁ f₂ ↦ by
        dsimp only
        set y₁ := Classical.choose f₁.property; set hy₁ := Classical.choose_spec f₁.property
        set y₂ := Classical.choose f₂.property; set hy₂ := Classical.choose_spec f₂.property
        set y₁₂ := Classical.choose (f₁ + f₂).property
        set hy₁₂ := Classical.choose_spec (f₁ + f₂).property
        have hlp12 : ∀ k : Fin n, MemLp (fun x ↦ diracDiffExpr β Q (y₁ + y₂) x k) 2 (μ k) :=
          fun k ↦ ((hy₁.1.2.2 k).add (hy₂.1.2.2 k)).ae_eq
            (diracDiffExpr_add_ae β Q (hμ k) hy₁.1.1 hy₂.1.1 k).symm
        have hae : ∀ k : Fin n, (fun x ↦ y₁₂ x k) =ᵐ[μ k] fun x ↦ (y₁ + y₂) x k := fun k ↦
          (hy₁₂.2 k).trans
            ((Lp.coeFn_add (f₁.1 k) (f₂.1 k)).trans ((hy₁.2 k).symm.add (hy₂.2 k).symm))
        rw [mkDirac_toLp_congr β Q ℓ hμ huniq hy₁₂.1.1 (hy₁.1.1.add hy₂.1.1) hae hy₁₂.1.2.2 hlp12]
        refine PiLp.ext fun k ↦ Lp.ext ?_
        change ((hlp12 k).toLp (fun x ↦ diracDiffExpr β Q (y₁ + y₂) x k) : ℝ → ℂ) =ᵐ[μ k]
          ((hy₁.1.2.2 k).toLp (fun x ↦ diracDiffExpr β Q y₁ x k) +
            (hy₂.1.2.2 k).toLp (fun x ↦ diracDiffExpr β Q y₂ x k) : Lp ℂ 2 (μ k))
        filter_upwards [(hlp12 k).coeFn_toLp,
          Lp.coeFn_add ((hy₁.1.2.2 k).toLp _) ((hy₂.1.2.2 k).toLp _),
          (hy₁.1.2.2 k).coeFn_toLp, (hy₂.1.2.2 k).coeFn_toLp,
          diracDiffExpr_add_ae β Q (hμ k) hy₁.1.1 hy₂.1.1 k] with x h0 h1 h2 h3 h4
        rw [h0, h1, Pi.add_apply, h2, h3, h4]
      map_smul' := fun c f ↦ by
        dsimp only
        set y := Classical.choose f.property; set hy := Classical.choose_spec f.property
        set yc := Classical.choose (c • f).property
        set hyc := Classical.choose_spec (c • f).property
        have hlpc : ∀ k : Fin n, MemLp (fun x ↦ diracDiffExpr β Q (c • y) x k) 2 (μ k) :=
          fun k ↦ ((hy.1.2.2 k).const_mul c).ae_eq
            (diracDiffExpr_smul_ae β Q (hμ k) c hy.1.1 k).symm
        have hae : ∀ k : Fin n, (fun x ↦ yc x k) =ᵐ[μ k] fun x ↦ (c • y) x k := fun k ↦ by
          refine (hyc.2 k).trans ((Lp.coeFn_smul c (f.1 k)).trans ?_)
          filter_upwards [hy.2 k] with x hx
          dsimp only [Pi.smul_apply, smul_eq_mul]; exact congrArg (c * ·) hx.symm
        rw [mkDirac_toLp_congr β Q ℓ hμ huniq hyc.1.1 (hy.1.1.const_smul c) hae hyc.1.2.2 hlpc]
        refine PiLp.ext fun k ↦ Lp.ext ?_
        change ((hlpc k).toLp (fun x ↦ diracDiffExpr β Q (c • y) x k) : ℝ → ℂ) =ᵐ[μ k]
          (c • (hy.1.2.2 k).toLp (fun x ↦ diracDiffExpr β Q y x k) : Lp ℂ 2 (μ k))
        filter_upwards [(hlpc k).coeFn_toLp, Lp.coeFn_smul c ((hy.1.2.2 k).toLp _),
          (hy.1.2.2 k).coeFn_toLp, diracDiffExpr_smul_ae β Q (hμ k) c hy.1.1 k] with x h0 h1 h2 h3
        rw [h0, h1, Pi.smul_apply, smul_eq_mul, h2, h3] }

private lemma mkDiracOperator_apply_ae {μ : Fin n → Measure ℝ}
    (hμ : ∀ k, μ k ≪ volume.restrict (Set.Icc 0 ℓ))
    (huniq : ∀ (k : Fin n) {f g : ℝ → ℂ}, ContinuousOn f (Set.Icc 0 ℓ) →
      ContinuousOn g (Set.Icc 0 ℓ) → f =ᵐ[μ k] g → Set.EqOn f g (Set.Icc 0 ℓ))
    {f : PiLp 2 (fun k : Fin n ↦ Lp ℂ 2 (μ k))} {y : ℝ → Fin n → ℂ}
    (hac : AbsolutelyContinuousOnInterval y 0 ℓ)
    (hlp : ∀ k : Fin n, MemLp (fun x ↦ diracDiffExpr β Q y x k) 2 (μ k))
    (hrep : ∀ k : Fin n, (fun x ↦ y x k) =ᵐ[μ k] f k)
    (hf : f ∈ (mkDiracOperator β Q C D ℓ μ hμ huniq).domain) (k : Fin n) :
    ((mkDiracOperator β Q C D ℓ μ hμ huniq ⟨f, hf⟩) k : ℝ → ℂ) =ᵐ[μ k]
      fun x ↦ diracDiffExpr β Q y x k := by
  have heq : mkDiracOperator β Q C D ℓ μ hμ huniq ⟨f, hf⟩ =
      WithLp.toLp 2 fun j ↦ (hlp j).toLp (fun x ↦ diracDiffExpr β Q y x j) :=
    mkDirac_toLp_congr β Q ℓ hμ huniq (Classical.choose_spec hf).1.1 hac
      (fun j ↦ ((Classical.choose_spec hf).2 j).trans (hrep j).symm) _ _
  rw [heq]; exact (hlp k).coeFn_toLp

/-- Domain predicate for classical representatives of `L_U(Q)`: `y` is absolutely continuous on
`[0, ℓ]`, satisfies `U(y) = C y(0) + D y(ℓ) = 0`, and `ℒ(Q) y ∈ DiracWeightedSpace β ℓ`. -/
def MemDiracBVPDomain (y : ℝ → Fin n → ℂ) : Prop :=
  AbsolutelyContinuousOnInterval y 0 ℓ ∧ diracBoundaryMap C D ℓ y = 0 ∧
    ∀ k : Fin n, MemLp (fun x ↦ diracDiffExpr β Q y x k) 2 (diracWeightMeasure (β k) ℓ)
@[simp] theorem memDiracBVPDomain_iff {β : Fin n → ℝ → ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {C D : Matrix (Fin n) (Fin n) ℂ} {ℓ : ℝ} {y : ℝ → Fin n → ℂ} :
    MemDiracBVPDomain β Q C D ℓ y ↔
      AbsolutelyContinuousOnInterval y 0 ℓ ∧ diracBoundaryMap C D ℓ y = 0 ∧
        ∀ k : Fin n, MemLp (fun x ↦ diracDiffExpr β Q y x k) 2 (diracWeightMeasure (β k) ℓ) := by
  rfl

/-- The domain submodule of `L_U(Q)` inside `DiracWeightedSpace β ℓ`. -/
noncomputable def diracBVPDomain : Submodule ℂ (DiracWeightedSpace β ℓ) :=
  mkDiracSubmodule β Q C D ℓ (fun k ↦ diracWeightMeasure (β k) ℓ)
    (fun k ↦ diracWeightMeasure_absolutelyContinuous (β k) ℓ)
@[simp] theorem mem_diracBVPDomain_iff {β : Fin n → ℝ → ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {C D : Matrix (Fin n) (Fin n) ℂ} {ℓ : ℝ} {f : DiracWeightedSpace β ℓ} :
    f ∈ diracBVPDomain β Q C D ℓ ↔
      ∃ y : ℝ → Fin n → ℂ, MemDiracBVPDomain β Q C D ℓ y ∧
        ∀ k : Fin n, (fun x ↦ y x k) =ᵐ[diracWeightMeasure (β k) ℓ] f k := by rfl

/-- The unbounded Dirac-type BVP operator `L_U(Q)` on `DiracWeightedSpace β ℓ`. -/
noncomputable def diracBVPOperator (hβ : DiracWeightL1 β ℓ) :
    DiracWeightedSpace β ℓ →ₗ.[ℂ] DiracWeightedSpace β ℓ :=
  mkDiracOperator β Q C D ℓ (fun k ↦ diracWeightMeasure (β k) ℓ)
    (fun k ↦ diracWeightMeasure_absolutelyContinuous (β k) ℓ)
    (fun k _ _ hf hg hae ↦ eqOn_Icc_of_ae_eq_diracWeightMeasure hβ.length_pos
      (hβ.integrableOn k).aestronglyMeasurable (fun _ hx ↦ hβ.ne_zero k hx) hf hg hae)
@[simp] theorem diracBVPOperator_domain (hβ : DiracWeightL1 β ℓ) :
    (diracBVPOperator β Q C D ℓ hβ).domain = diracBVPDomain β Q C D ℓ := by rfl

/-- Almost-everywhere evaluation of `diracBVPOperator` on any element represented by
`y ∈ MemDiracBVPDomain`. -/
theorem diracBVPOperator_apply_ae {β : Fin n → ℝ → ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {C D : Matrix (Fin n) (Fin n) ℂ} {ℓ : ℝ} (hβ : DiracWeightL1 β ℓ)
    {f : DiracWeightedSpace β ℓ} {y : ℝ → Fin n → ℂ} (hy : MemDiracBVPDomain β Q C D ℓ y)
    (hrep : ∀ k : Fin n, (fun x ↦ y x k) =ᵐ[diracWeightMeasure (β k) ℓ] f k)
    (hf : f ∈ (diracBVPOperator β Q C D ℓ hβ).domain) (k : Fin n) :
    ((diracBVPOperator β Q C D ℓ hβ ⟨f, hf⟩) k : ℝ → ℂ) =ᵐ[diracWeightMeasure (β k) ℓ]
      fun x ↦ diracDiffExpr β Q y x k :=
  mkDiracOperator_apply_ae β Q C D ℓ _ _ (memDiracBVPDomain_iff.mp hy).1
    (memDiracBVPDomain_iff.mp hy).2.2 hrep hf k

/-- Domain predicate for classical representatives of the initial-value operator `ℒ₀(Q)` on
`L²([0, ℓ]; ℂⁿ)`: `y` is absolutely continuous on `[0, ℓ]`, `y(0) = 0`, and `ℒ(Q) y ∈ L²`. -/
def MemDiracInitialDomain (y : ℝ → Fin n → ℂ) : Prop :=
  AbsolutelyContinuousOnInterval y 0 ℓ ∧ y 0 = 0 ∧
    ∀ k : Fin n, MemLp (fun x ↦ diracDiffExpr β Q y x k) 2 (volume.restrict (Set.Icc 0 ℓ))
@[simp] theorem memDiracInitialDomain_iff {β : Fin n → ℝ → ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {ℓ : ℝ} {y : ℝ → Fin n → ℂ} :
    MemDiracInitialDomain β Q ℓ y ↔
      AbsolutelyContinuousOnInterval y 0 ℓ ∧ y 0 = 0 ∧
        ∀ k : Fin n,
          MemLp (fun x ↦ diracDiffExpr β Q y x k) 2 (volume.restrict (Set.Icc 0 ℓ)) := by rfl

/-- The domain submodule of the initial-value operator `ℒ₀(Q)` inside `DiracL2Space n ℓ`. -/
noncomputable def diracInitialDomain : Submodule ℂ (DiracL2Space n ℓ) :=
  mkDiracSubmodule β Q 1 0 ℓ (fun _ ↦ volume.restrict (Set.Icc 0 ℓ))
    (fun _ ↦ Measure.AbsolutelyContinuous.rfl)
@[simp] theorem mem_diracInitialDomain_iff {β : Fin n → ℝ → ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {ℓ : ℝ} {f : DiracL2Space n ℓ} :
    f ∈ diracInitialDomain β Q ℓ ↔
      ∃ y : ℝ → Fin n → ℂ, MemDiracInitialDomain β Q ℓ y ∧
        ∀ k : Fin n, (fun x ↦ y x k) =ᵐ[volume.restrict (Set.Icc 0 ℓ)] f k := by
  change (∃ y : ℝ → Fin n → ℂ,
    (AbsolutelyContinuousOnInterval y 0 ℓ ∧ diracBoundaryMap 1 0 ℓ y = 0 ∧
      ∀ k : Fin n, MemLp (fun x ↦ diracDiffExpr β Q y x k) 2 (volume.restrict (Set.Icc 0 ℓ))) ∧
    ∀ k : Fin n, (fun x ↦ y x k) =ᵐ[volume.restrict (Set.Icc 0 ℓ)] f k) ↔ _
  simp [diracBoundaryMap_def]

/-- The initial-value Dirac-type operator `ℒ₀(Q)` on `DiracL2Space n ℓ` with domain `y(0) = 0`. -/
noncomputable def diracInitialOperator (hℓ : 0 < ℓ) : DiracL2Space n ℓ →ₗ.[ℂ] DiracL2Space n ℓ :=
  mkDiracOperator β Q 1 0 ℓ (fun _ ↦ volume.restrict (Set.Icc 0 ℓ))
    (fun _ ↦ Measure.AbsolutelyContinuous.rfl)
    (fun _ _ _ hf hg hae ↦ eqOn_Icc_of_ae_eq_diracWeightMeasure hℓ aestronglyMeasurable_const
      (fun _ _ ↦ one_ne_zero) hf hg (by rw [diracWeightMeasure_one]; exact hae))
@[simp] theorem diracInitialOperator_domain (hℓ : 0 < ℓ) :
    (diracInitialOperator β Q ℓ hℓ).domain = diracInitialDomain β Q ℓ := by rfl

/-- Almost-everywhere evaluation of `diracInitialOperator` on any element represented by
`y ∈ MemDiracInitialDomain`. -/
theorem diracInitialOperator_apply_ae {β : Fin n → ℝ → ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {ℓ : ℝ} (hℓ : 0 < ℓ) {f : DiracL2Space n ℓ} {y : ℝ → Fin n → ℂ}
    (hy : MemDiracInitialDomain β Q ℓ y)
    (hrep : ∀ k : Fin n, (fun x ↦ y x k) =ᵐ[volume.restrict (Set.Icc 0 ℓ)] f k)
    (hf : f ∈ (diracInitialOperator β Q ℓ hℓ).domain) (k : Fin n) :
    ((diracInitialOperator β Q ℓ hℓ ⟨f, hf⟩) k : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc 0 ℓ)]
      fun x ↦ diracDiffExpr β Q y x k :=
  mkDiracOperator_apply_ae β Q 1 0 ℓ _ _ (memDiracInitialDomain_iff.mp hy).1
    (memDiracInitialDomain_iff.mp hy).2.2 hrep hf k

end DiffExprAndBoundary

/-! ### Section 4: Fundamental Matrix, Characteristic Determinant, and Regular BCs -/

section FundamentalAndRegular

variable {n : ℕ}

/-- Unperturbed fundamental matrix `Φ₀(x, λ) = diag(e^{i λ ρ_1(x)}, ..., e^{i λ ρ_n(x)})`. -/
noncomputable def diracUnperturbedFundMatrix (β : Fin n → ℝ → ℝ) (x : ℝ) (lam : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun k ↦ Complex.exp (Complex.I * lam * (diracPhase β k x : ℂ)))
theorem diracUnperturbedFundMatrix_def (β : Fin n → ℝ → ℝ) (x : ℝ) (lam : ℂ) :
    diracUnperturbedFundMatrix β x lam =
      Matrix.diagonal (fun k ↦ Complex.exp (Complex.I * lam * (diracPhase β k x : ℂ))) := by rfl
@[simp] theorem diracUnperturbedFundMatrix_apply (β : Fin n → ℝ → ℝ) (x : ℝ) (lam : ℂ)
    (j k : Fin n) :
    diracUnperturbedFundMatrix β x lam j k =
      if j = k then Complex.exp (Complex.I * lam * (diracPhase β j x : ℂ)) else 0 := by
  rw [diracUnperturbedFundMatrix_def, Matrix.diagonal_apply]
@[simp] theorem diracUnperturbedFundMatrix_zero (β : Fin n → ℝ → ℝ) (lam : ℂ) :
    diracUnperturbedFundMatrix β 0 lam = 1 := by
  ext j k; simp [Matrix.one_apply]

/-- Fundamental matrix predicate: for every `lam : ℂ`, every entry of `Φ(·, lam)` is absolutely
continuous on `[0, ℓ]`, `Φ(0, lam) = 1`, and `Φ'(x, lam) = (i lam B(x) - Q(x)) Φ(x, lam)` holds
entrywise almost everywhere on `[0, ℓ]`. -/
def IsDiracFundMatrix (β : Fin n → ℝ → ℝ) (Q : ℝ → Matrix (Fin n) (Fin n) ℂ) (ℓ : ℝ)
    (Φ : ℝ → ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ lam : ℂ,
    (∀ j k : Fin n, AbsolutelyContinuousOnInterval (fun x ↦ Φ x lam j k) 0 ℓ) ∧
      Φ 0 lam = 1 ∧
      ∀ᵐ x ∂(volume.restrict (Set.Icc 0 ℓ)), ∀ j k : Fin n,
        deriv (fun t ↦ Φ t lam j k) x =
          (((Complex.I * lam) • diracWeightMatrix β x - Q x) * Φ x lam) j k
@[simp] theorem isDiracFundMatrix_iff {β : Fin n → ℝ → ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {ℓ : ℝ} {Φ : ℝ → ℂ → Matrix (Fin n) (Fin n) ℂ} :
    IsDiracFundMatrix β Q ℓ Φ ↔
      ∀ lam : ℂ,
        (∀ j k : Fin n, AbsolutelyContinuousOnInterval (fun x ↦ Φ x lam j k) 0 ℓ) ∧
          Φ 0 lam = 1 ∧
          ∀ᵐ x ∂(volume.restrict (Set.Icc 0 ℓ)), ∀ j k : Fin n,
            deriv (fun t ↦ Φ t lam j k) x =
              (((Complex.I * lam) • diracWeightMatrix β x - Q x) * Φ x lam) j k := by rfl

/-- Under `DiracWeightL1 β ℓ`, `diracUnperturbedFundMatrix β` satisfies `IsDiracFundMatrix` for
zero potential `Q = 0`. -/
theorem isDiracFundMatrix_unperturbed {β : Fin n → ℝ → ℝ} {ℓ : ℝ} (hβ : DiracWeightL1 β ℓ) :
    IsDiracFundMatrix β (fun _ ↦ 0) ℓ (diracUnperturbedFundMatrix β) := by
  intro lam
  refine ⟨fun j k ↦ ?_, diracUnperturbedFundMatrix_zero β lam, ?_⟩
  · by_cases hjk : j = k
    · subst hjk; simp only [diracUnperturbedFundMatrix_apply, ↓reduceIte]
      have hac := hβ.absolutelyContinuousOnInterval_diracPhase j
      obtain ⟨M, hM⟩ := hac.exists_bound
      have hcd : ContDiffOn ℝ 1 (fun t : ℝ ↦ Complex.exp (Complex.I * lam * (t : ℂ)))
          (Set.Icc (-M) M) :=
        (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).contDiffOn
      obtain ⟨K, hK⟩ := hcd.exists_lipschitzOnWith (by decide) (convex_Icc (-M) M) isCompact_Icc
      exact hK.comp_absolutelyContinuousOnInterval
        (fun x hx ↦ by have hle := hM x hx; rw [Real.norm_eq_abs, abs_le] at hle; exact hle) hac
    · simp only [diracUnperturbedFundMatrix_apply, hjk, ↓reduceIte]
      exact (LipschitzWith.const (0 : ℂ)).lipschitzOnWith.absolutelyContinuousOnInterval
  · have hcoord : ∀ k : Fin n,
        ∀ᵐ x ∂(volume.restrict (Set.Icc 0 ℓ)), HasDerivAt (diracPhase β k) (β k x) x := fun k ↦ by
      have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le
        (le_of_lt hβ.length_pos)).mpr (hβ.integrableOn k)
      filter_upwards [ae_restrict_of_ae hint.ae_hasDerivAt_integral,
        ae_restrict_mem measurableSet_Icc] with x hx hxIcc
      exact hx (Set.Icc_subset_uIcc hxIcc) 0 Set.left_mem_uIcc
    rw [← ae_all_iff] at hcoord
    filter_upwards [hcoord] with x hx j k
    have hmat : ((Complex.I * lam) • diracWeightMatrix β x - 0) *
        diracUnperturbedFundMatrix β x lam =
        Matrix.diagonal (fun i ↦ Complex.exp (Complex.I * lam * (diracPhase β i x : ℂ)) *
          (Complex.I * lam * (β i x : ℂ))) := by
      rw [sub_zero, diracWeightMatrix_def, diracUnperturbedFundMatrix_def,
        Matrix.smul_mul, Matrix.diagonal_mul_diagonal]
      ext a b'; by_cases hab : a = b'
      · subst hab; simp only [Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul]
        ring
      · simp [hab]
    rw [hmat, Matrix.diagonal_apply]
    by_cases hjk : j = k
    · subst hjk; simp only [diracUnperturbedFundMatrix_apply, ↓reduceIte]
      exact (((hx j).ofReal_comp.const_mul (Complex.I * lam)).cexp).deriv
    · simp only [diracUnperturbedFundMatrix_apply, hjk, ↓reduceIte]
      exact (hasDerivAt_const x (0 : ℂ)).deriv

/-- Characteristic matrix `A_Q(λ) = C + D Φ(ℓ, λ)`. -/
def charMatrix (C D : Matrix (Fin n) (Fin n) ℂ) (Φ : ℝ → ℂ → Matrix (Fin n) (Fin n) ℂ)
    (ℓ : ℝ) (lam : ℂ) : Matrix (Fin n) (Fin n) ℂ := C + D * Φ ℓ lam
theorem charMatrix_def (C D : Matrix (Fin n) (Fin n) ℂ) (Φ : ℝ → ℂ → Matrix (Fin n) (Fin n) ℂ)
    (ℓ : ℝ) (lam : ℂ) : charMatrix C D Φ ℓ lam = C + D * Φ ℓ lam := by rfl

/-- Characteristic determinant `Δ_Q(λ) = det(C + D Φ(ℓ, λ))`. -/
def charDet (C D : Matrix (Fin n) (Fin n) ℂ) (Φ : ℝ → ℂ → Matrix (Fin n) (Fin n) ℂ)
    (ℓ : ℝ) (lam : ℂ) : ℂ := (charMatrix C D Φ ℓ lam).det
theorem charDet_def (C D : Matrix (Fin n) (Fin n) ℂ) (Φ : ℝ → ℂ → Matrix (Fin n) (Fin n) ℂ)
    (ℓ : ℝ) (lam : ℂ) : charDet C D Φ ℓ lam = (charMatrix C D Φ ℓ lam).det := by rfl

/-- Adjugate characteristic matrix `A_Q^a(λ) = adj(C + D Φ(ℓ, λ))`. -/
def charAdjugate (C D : Matrix (Fin n) (Fin n) ℂ) (Φ : ℝ → ℂ → Matrix (Fin n) (Fin n) ℂ)
    (ℓ : ℝ) (lam : ℂ) : Matrix (Fin n) (Fin n) ℂ := (charMatrix C D Φ ℓ lam).adjugate
theorem charAdjugate_def (C D : Matrix (Fin n) (Fin n) ℂ) (Φ : ℝ → ℂ → Matrix (Fin n) (Fin n) ℂ)
    (ℓ : ℝ) (lam : ℂ) : charAdjugate C D Φ ℓ lam = (charMatrix C D Φ ℓ lam).adjugate := by rfl

/-- Endpoint-parameterized unperturbed characteristic matrix
`A_0(λ) = C + D diag(e^{i λ b_1}, ..., e^{i λ b_n})`. -/
noncomputable def unperturbedCharMatrixOfEnds (C D : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℝ)
    (lam : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  C + D * Matrix.diagonal (fun k ↦ Complex.exp (Complex.I * lam * (b k : ℂ)))
theorem unperturbedCharMatrixOfEnds_def (C D : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℝ)
    (lam : ℂ) : unperturbedCharMatrixOfEnds C D b lam =
      C + D * Matrix.diagonal (fun k ↦ Complex.exp (Complex.I * lam * (b k : ℂ))) := by rfl
@[simp] theorem unperturbedCharMatrixOfEnds_apply (C D : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℝ)
    (lam : ℂ) (j k : Fin n) : unperturbedCharMatrixOfEnds C D b lam j k =
      C j k + D j k * Complex.exp (Complex.I * lam * (b k : ℂ)) := by
  simp [unperturbedCharMatrixOfEnds_def, Matrix.mul_diagonal]

/-- Endpoint-parameterized unperturbed characteristic determinant `Δ_0(λ)`. -/
noncomputable def unperturbedCharDetOfEnds (C D : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℝ)
    (lam : ℂ) : ℂ := (unperturbedCharMatrixOfEnds C D b lam).det
theorem unperturbedCharDetOfEnds_def (C D : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℝ) (lam : ℂ) :
    unperturbedCharDetOfEnds C D b lam = (unperturbedCharMatrixOfEnds C D b lam).det := by rfl

/-- Endpoint-parameterized unperturbed adjugate characteristic matrix `A_0^a(λ)`. -/
noncomputable def unperturbedCharAdjugateOfEnds (C D : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℝ)
    (lam : ℂ) : Matrix (Fin n) (Fin n) ℂ := (unperturbedCharMatrixOfEnds C D b lam).adjugate
theorem unperturbedCharAdjugateOfEnds_def (C D : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℝ)
    (lam : ℂ) : unperturbedCharAdjugateOfEnds C D b lam =
      (unperturbedCharMatrixOfEnds C D b lam).adjugate := by rfl

/-- Unperturbed characteristic matrix `A_0(λ) = C + D Φ_0(ℓ, λ)`. -/
noncomputable def unperturbedCharMatrix (C D : Matrix (Fin n) (Fin n) ℂ) (β : Fin n → ℝ → ℝ)
    (ℓ : ℝ) (lam : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  charMatrix C D (diracUnperturbedFundMatrix β) ℓ lam
theorem unperturbedCharMatrix_def (C D : Matrix (Fin n) (Fin n) ℂ) (β : Fin n → ℝ → ℝ)
    (ℓ : ℝ) (lam : ℂ) : unperturbedCharMatrix C D β ℓ lam =
      charMatrix C D (diracUnperturbedFundMatrix β) ℓ lam := by rfl
/-- The unperturbed characteristic matrix depends only on `diracPhaseEnd β ℓ`. -/
theorem unperturbedCharMatrix_eq_ofEnds (C D : Matrix (Fin n) (Fin n) ℂ) (β : Fin n → ℝ → ℝ)
    (ℓ : ℝ) (lam : ℂ) : unperturbedCharMatrix C D β ℓ lam =
      unperturbedCharMatrixOfEnds C D (diracPhaseEnd β ℓ) lam := by rfl

/-- Unperturbed characteristic determinant `Δ_0(λ) = det(A_0(λ))`. -/
noncomputable def unperturbedCharDet (C D : Matrix (Fin n) (Fin n) ℂ) (β : Fin n → ℝ → ℝ)
    (ℓ : ℝ) (lam : ℂ) : ℂ := (unperturbedCharMatrix C D β ℓ lam).det
theorem unperturbedCharDet_def (C D : Matrix (Fin n) (Fin n) ℂ) (β : Fin n → ℝ → ℝ)
    (ℓ : ℝ) (lam : ℂ) :
    unperturbedCharDet C D β ℓ lam = (unperturbedCharMatrix C D β ℓ lam).det := by rfl
/-- The unperturbed characteristic determinant depends only on `diracPhaseEnd β ℓ`. -/
theorem unperturbedCharDet_eq_ofEnds (C D : Matrix (Fin n) (Fin n) ℂ) (β : Fin n → ℝ → ℝ)
    (ℓ : ℝ) (lam : ℂ) : unperturbedCharDet C D β ℓ lam =
      unperturbedCharDetOfEnds C D (diracPhaseEnd β ℓ) lam := by rfl

/-- Unperturbed adjugate characteristic matrix `A_0^a(λ)`. -/
noncomputable def unperturbedCharAdjugate (C D : Matrix (Fin n) (Fin n) ℂ) (β : Fin n → ℝ → ℝ)
    (ℓ : ℝ) (lam : ℂ) : Matrix (Fin n) (Fin n) ℂ := (unperturbedCharMatrix C D β ℓ lam).adjugate
theorem unperturbedCharAdjugate_def (C D : Matrix (Fin n) (Fin n) ℂ) (β : Fin n → ℝ → ℝ)
    (ℓ : ℝ) (lam : ℂ) :
    unperturbedCharAdjugate C D β ℓ lam = (unperturbedCharMatrix C D β ℓ lam).adjugate := by rfl
/-- The unperturbed adjugate characteristic matrix depends only on `diracPhaseEnd β ℓ`. -/
theorem unperturbedCharAdjugate_eq_ofEnds (C D : Matrix (Fin n) (Fin n) ℂ) (β : Fin n → ℝ → ℝ)
    (ℓ : ℝ) (lam : ℂ) : unperturbedCharAdjugate C D β ℓ lam =
      unperturbedCharAdjugateOfEnds C D (diracPhaseEnd β ℓ) lam := by rfl

/-- Canonical eigenvector candidate `Y_p(x, λ) = ∑_k (A_Q^a(λ))_{kp} Φ_k(x, λ)`. -/
def charEigenvector (C D : Matrix (Fin n) (Fin n) ℂ) (Φ : ℝ → ℂ → Matrix (Fin n) (Fin n) ℂ)
    (ℓ : ℝ) (p : Fin n) (x : ℝ) (lam : ℂ) : Fin n → ℂ :=
  Φ x lam *ᵥ fun k ↦ charAdjugate C D Φ ℓ lam k p
theorem charEigenvector_def (C D : Matrix (Fin n) (Fin n) ℂ)
    (Φ : ℝ → ℂ → Matrix (Fin n) (Fin n) ℂ) (ℓ : ℝ) (p : Fin n) (x : ℝ) (lam : ℂ) :
    charEigenvector C D Φ ℓ p x lam = Φ x lam *ᵥ fun k ↦ charAdjugate C D Φ ℓ lam k p := by rfl
@[simp] theorem charEigenvector_apply (C D : Matrix (Fin n) (Fin n) ℂ)
    (Φ : ℝ → ℂ → Matrix (Fin n) (Fin n) ℂ) (ℓ : ℝ) (p : Fin n) (x : ℝ) (lam : ℂ) (j : Fin n) :
    charEigenvector C D Φ ℓ p x lam j =
      ∑ k : Fin n, Φ x lam j k * charAdjugate C D Φ ℓ lam k p := by rfl

/-- Whenever `Φ(0, λ) = 1` and `Δ_Q(λ) = 0`, each `Y_p(·, λ)` satisfies `U(Y_p(·, λ)) = 0`. -/
theorem diracBoundaryMap_charEigenvector (C D : Matrix (Fin n) (Fin n) ℂ)
    (Φ : ℝ → ℂ → Matrix (Fin n) (Fin n) ℂ) (ℓ : ℝ) (p : Fin n) (lam : ℂ)
    (h0 : Φ 0 lam = 1) (hdet : charDet C D Φ ℓ lam = 0) :
    diracBoundaryMap C D ℓ (fun x ↦ charEigenvector C D Φ ℓ p x lam) = 0 := by
  rw [diracBoundaryMap_def]
  simp only [charEigenvector_def, h0, Matrix.one_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
  ext j
  have hmul : (charMatrix C D Φ ℓ lam * charAdjugate C D Φ ℓ lam) j p = 0 := by
    rw [charAdjugate_def, Matrix.mul_adjugate, ← charDet_def, hdet, zero_smul, Matrix.zero_apply]
  simpa [charMatrix_def, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hmul

/-- Unperturbed eigenvector candidate `Y_p^0(x, λ)`. -/
noncomputable def unperturbedCharEigenvector (C D : Matrix (Fin n) (Fin n) ℂ) (β : Fin n → ℝ → ℝ)
    (ℓ : ℝ) (p : Fin n) (x : ℝ) (lam : ℂ) : Fin n → ℂ :=
  charEigenvector C D (diracUnperturbedFundMatrix β) ℓ p x lam
theorem unperturbedCharEigenvector_def (C D : Matrix (Fin n) (Fin n) ℂ) (β : Fin n → ℝ → ℝ)
    (ℓ : ℝ) (p : Fin n) (x : ℝ) (lam : ℂ) : unperturbedCharEigenvector C D β ℓ p x lam =
      charEigenvector C D (diracUnperturbedFundMatrix β) ℓ p x lam := by rfl
@[simp] theorem unperturbedCharEigenvector_apply (C D : Matrix (Fin n) (Fin n) ℂ)
    (β : Fin n → ℝ → ℝ) (ℓ : ℝ) (p : Fin n) (x : ℝ) (lam : ℂ) (j : Fin n) :
    unperturbedCharEigenvector C D β ℓ p x lam j =
      unperturbedCharAdjugate C D β ℓ lam j p *
        Complex.exp (Complex.I * lam * (diracPhase β j x : ℂ)) := by
  simp only [unperturbedCharEigenvector_def, charEigenvector_apply,
    diracUnperturbedFundMatrix_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, unperturbedCharAdjugate_def, unperturbedCharMatrix_def, charAdjugate_def]; ring

/-- Diagonal idempotent matrix `P_S = diag(1_{k ∈ S})` for `S ⊆ Fin n`. -/
def diagIdempotent (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun k ↦ if k ∈ S then 1 else 0)
theorem diagIdempotent_def (S : Finset (Fin n)) :
    diagIdempotent S = Matrix.diagonal (fun k ↦ if k ∈ S then 1 else 0) := by rfl
@[simp] theorem diagIdempotent_apply (S : Finset (Fin n)) (j k : Fin n) :
    diagIdempotent S j k = if j = k then (if j ∈ S then 1 else 0) else 0 := by
  rw [diagIdempotent_def, Matrix.diagonal_apply]
@[simp] theorem diagIdempotent_mul_self (S : Finset (Fin n)) :
    diagIdempotent S * diagIdempotent S = diagIdempotent S := by
  rw [diagIdempotent_def, Matrix.diagonal_mul_diagonal]; congr 1; ext k; split_ifs <;> simp

/-- Boundary combination matrix `T_P(C, D) = C (I - P) + D P`. -/
def boundaryCombMatrix (C D P : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  C * (1 - P) + D * P
theorem boundaryCombMatrix_def (C D P : Matrix (Fin n) (Fin n) ℂ) :
    boundaryCombMatrix C D P = C * (1 - P) + D * P := by rfl

/-- Boundary combination determinant `J_P(C, D) = det(C (I - P) + D P)`. -/
def boundaryCombDet (C D P : Matrix (Fin n) (Fin n) ℂ) : ℂ := (boundaryCombMatrix C D P).det
theorem boundaryCombDet_def (C D P : Matrix (Fin n) (Fin n) ℂ) :
    boundaryCombDet C D P = (boundaryCombMatrix C D P).det := by rfl

/-- If `J_P(C, D) ≠ 0` for some matrix `P`, then `(C, D)` is a full-rank boundary pair. -/
theorem isFullRankBoundaryPair_of_boundaryCombDet_ne_zero {C D P : Matrix (Fin n) (Fin n) ℂ}
    (hJ : boundaryCombDet C D P ≠ 0) : IsFullRankBoundaryPair C D := by
  rw [isFullRankBoundaryPair_iff_ker_eq_bot, ← boundaryBlockMatrix_mul_conjTranspose,
    ker_mul_conjTranspose_eq_ker_conjTranspose, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  have hCv : Cᴴ *ᵥ v = 0 := by
    ext j
    simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, boundaryBlockMatrix_inl] using
      congrFun hv (Sum.inl j)
  have hDv : Dᴴ *ᵥ v = 0 := by
    ext j
    simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, boundaryBlockMatrix_inr] using
      congrFun hv (Sum.inr j)
  have hTv : (boundaryCombMatrix C D P)ᴴ *ᵥ v = 0 := by
    rw [boundaryCombMatrix_def, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hCv, hDv, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  have hdet_conj : (boundaryCombMatrix C D P)ᴴ.det ≠ 0 := by
    rw [Matrix.det_conjTranspose, star_ne_zero]; exact hJ
  exact ((Matrix.mulVec_injective_iff_isUnit (A := (boundaryCombMatrix C D P)ᴴ)).mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_conj)))
    (by rw [hTv, Matrix.mulVec_zero])

/-- Signature matrix `S = diag(sign(b_1), ..., sign(b_n))`. -/
noncomputable def diracSignatureMatrix (b : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun k ↦ if 0 < b k then 1 else if b k < 0 then -1 else 0)
theorem diracSignatureMatrix_def (b : Fin n → ℝ) : diracSignatureMatrix b =
    Matrix.diagonal (fun k ↦ if 0 < b k then 1 else if b k < 0 then -1 else 0) := by rfl

/-- Positive spectral projection `P_+ = diag(1_{b_k > 0})`. -/
noncomputable def diracPosProj (b : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  diagIdempotent (Finset.univ.filter (fun k ↦ 0 < b k))
theorem diracPosProj_def (b : Fin n → ℝ) :
    diracPosProj b = diagIdempotent (Finset.univ.filter (fun k ↦ 0 < b k)) := by rfl
@[simp] theorem diracPosProj_apply (b : Fin n → ℝ) (j k : Fin n) :
    diracPosProj b j k = if j = k then (if 0 < b j then 1 else 0) else 0 := by
  simp [diracPosProj_def]

/-- Negative spectral projection `P_- = diag(1_{b_k < 0})`. -/
noncomputable def diracNegProj (b : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  diagIdempotent (Finset.univ.filter (fun k ↦ b k < 0))
theorem diracNegProj_def (b : Fin n → ℝ) :
    diracNegProj b = diagIdempotent (Finset.univ.filter (fun k ↦ b k < 0)) := by rfl
@[simp] theorem diracNegProj_apply (b : Fin n → ℝ) (j k : Fin n) :
    diracNegProj b j k = if j = k then (if b j < 0 then 1 else 0) else 0 := by
  simp [diracNegProj_def]

/-- When every endpoint phase is nonzero, `P_+ + P_- = 1`. -/
theorem diracPosProj_add_diracNegProj {b : Fin n → ℝ} (hb : ∀ k : Fin n, b k ≠ 0) :
    diracPosProj b + diracNegProj b = 1 := by
  ext j k; by_cases hjk : j = k
  · subst hjk; rcases lt_or_gt_of_ne (hb j) with h | h <;> simp [h, not_lt_of_gt h]
  · simp [hjk]

/-- `P_+ - P_- = S` for any phase vector `b`. -/
theorem diracPosProj_sub_diracNegProj (b : Fin n → ℝ) :
    diracPosProj b - diracNegProj b = diracSignatureMatrix b := by
  ext j k; by_cases hjk : j = k
  · subst hjk; simp only [Matrix.sub_apply, diracPosProj_apply, diracNegProj_apply,
      diracSignatureMatrix_def, Matrix.diagonal_apply, ↓reduceIte]
    rcases lt_trichotomy (b j) 0 with h | h | h
    · simp [h, not_lt_of_gt h]
    · simp [h]
    · simp [h, not_lt_of_gt h]
  · simp [diracSignatureMatrix_def, hjk]

/-- `1 - P_+ = P_-` when every endpoint phase is nonzero. -/
theorem one_sub_diracPosProj {b : Fin n → ℝ} (hb : ∀ k : Fin n, b k ≠ 0) :
    1 - diracPosProj b = diracNegProj b := by rw [← diracPosProj_add_diracNegProj hb]; abel

/-- `1 - P_- = P_+` when every endpoint phase is nonzero. -/
theorem one_sub_diracNegProj {b : Fin n → ℝ} (hb : ∀ k : Fin n, b k ≠ 0) :
    1 - diracNegProj b = diracPosProj b := by rw [← diracPosProj_add_diracNegProj hb]; abel

@[simp] theorem diracPosProj_mul_diracNegProj (b : Fin n → ℝ) :
    diracPosProj b * diracNegProj b = 0 := by
  rw [diracPosProj_def, diracNegProj_def, diagIdempotent_def, diagIdempotent_def,
    Matrix.diagonal_mul_diagonal]
  ext j k; by_cases hjk : j = k
  · subst hjk; simp only [Matrix.diagonal_apply, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
      true_and, Matrix.zero_apply]
    by_cases hp : 0 < b j <;> simp [hp, not_lt_of_gt]
  · simp [hjk]

/-- Birkhoff–Langer regularity of `(C, D)` with respect to endpoint phases `b`:
`(C, D)` has full rank, `J_{P_+}(C, D) ≠ 0`, and `J_{P_-}(C, D) ≠ 0`. -/
def IsRegularBoundaryPair (b : Fin n → ℝ) (C D : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsFullRankBoundaryPair C D ∧
    boundaryCombDet C D (diracPosProj b) ≠ 0 ∧
    boundaryCombDet C D (diracNegProj b) ≠ 0
@[simp] theorem isRegularBoundaryPair_iff {b : Fin n → ℝ} {C D : Matrix (Fin n) (Fin n) ℂ} :
    IsRegularBoundaryPair b C D ↔
      IsFullRankBoundaryPair C D ∧
        boundaryCombDet C D (diracPosProj b) ≠ 0 ∧
        boundaryCombDet C D (diracNegProj b) ≠ 0 := by rfl

/-- Expansion of the endpoint-parameterized unperturbed characteristic determinant over all
diagonal idempotents: `Δ_0(λ) = ∑_{S ⊆ Fin n} J_{P_S}(C, D) exp(i λ ∑_{k ∈ S} b_k)`. -/
theorem unperturbedCharDetOfEnds_eq_sum_diagIdempotent (C D : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin n → ℝ) (lam : ℂ) :
    unperturbedCharDetOfEnds C D b lam =
      ∑ S : Finset (Fin n),
        boundaryCombDet C D (diagIdempotent S) *
          Complex.exp (Complex.I * lam * ((∑ k ∈ S, b k : ℝ) : ℂ)) := by
  rw [unperturbedCharDetOfEnds_def, Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ • ∏ k : Fin n, unperturbedCharMatrixOfEnds C D b lam (σ k) k =
      ∑ S : Finset (Fin n),
        (Equiv.Perm.sign σ • ∏ k : Fin n, boundaryCombMatrix C D (diagIdempotent S) (σ k) k) *
          Complex.exp (Complex.I * lam * ((∑ k ∈ S, b k : ℝ) : ℂ)) := fun σ ↦ by
    have hcomm : ∏ k : Fin n, unperturbedCharMatrixOfEnds C D b lam (σ k) k =
        ∏ k : Fin n, (D (σ k) k * Complex.exp (Complex.I * lam * (b k : ℂ)) + C (σ k) k) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [unperturbedCharMatrixOfEnds_apply, add_comm]
    rw [hcomm, Finset.prod_add, Finset.smul_sum]
    have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext S; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hexp : ∏ k ∈ S, Complex.exp (Complex.I * lam * (b k : ℂ)) =
        Complex.exp (Complex.I * lam * ((∑ k ∈ S, b k : ℝ) : ℂ)) := by
      rw [← Complex.exp_sum, ← Finset.mul_sum]; push_cast; rfl
    have hcomb : ∀ k : Fin n,
        boundaryCombMatrix C D (diagIdempotent S) (σ k) k =
          if k ∈ S then D (σ k) k else C (σ k) k := fun k ↦ by
      simp only [boundaryCombMatrix_def, Matrix.add_apply, Matrix.mul_sub, Matrix.mul_one,
        Matrix.sub_apply, diagIdempotent_def, Matrix.mul_diagonal]
      split_ifs <;> ring
    have hprod_S : (∏ k ∈ S, D (σ k) k * Complex.exp (Complex.I * lam * (b k : ℂ))) *
        (∏ k ∈ Finset.univ \ S, C (σ k) k) =
        (∏ k : Fin n, boundaryCombMatrix C D (diagIdempotent S) (σ k) k) *
          Complex.exp (Complex.I * lam * ((∑ k ∈ S, b k : ℝ) : ℂ)) := by
      rw [Finset.prod_mul_distrib, hexp]
      simp_rw [hcomb]
      rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hfilt : Finset.univ.filter (fun k : Fin n ↦ k ∉ S) = Finset.univ \ S := by ext k; simp
      rw [hfilt]; ring
    rw [hprod_S, smul_mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.sum_mul, boundaryCombDet_def, Matrix.det_apply]

/-- Expansion of the unperturbed characteristic determinant `Δ_0(λ)` over all diagonal
idempotents in terms of `diracPhaseEnd β ℓ`. -/
theorem unperturbedCharDet_eq_sum_diagIdempotent (C D : Matrix (Fin n) (Fin n) ℂ)
    (β : Fin n → ℝ → ℝ) (ℓ : ℝ) (lam : ℂ) :
    unperturbedCharDet C D β ℓ lam =
      ∑ S : Finset (Fin n),
        boundaryCombDet C D (diagIdempotent S) *
          Complex.exp (Complex.I * lam * ((∑ k ∈ S, diracPhaseEnd β ℓ k : ℝ) : ℂ)) :=
  unperturbedCharDetOfEnds_eq_sum_diagIdempotent C D (diracPhaseEnd β ℓ) lam

end FundamentalAndRegular

end DiracType

/-! ### Section 5: Levin Sine-Type Functions, Zero Sequences, Strictly Regular BCs, Similarity -/

namespace Complex

/-- Phragmén–Lindelöf indicator `h_F(φ) = limsup_{r → +∞} (log ‖F(r e^{i φ})‖) / r` in `EReal`,
mapping zeros of `F` along the ray to `⊥` (`-∞`). -/
noncomputable def indicatorFunc (F : ℂ → ℂ) (φ : ℝ) : EReal :=
  Filter.limsup (fun r : ℝ ↦ let z := (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    if F z = 0 then (⊥ : EReal) else ((Real.log ‖F z‖ / r : ℝ) : EReal)) Filter.atTop
theorem indicatorFunc_def (F : ℂ → ℂ) (φ : ℝ) : indicatorFunc F φ =
    Filter.limsup (fun r : ℝ ↦ let z := (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
      if F z = 0 then (⊥ : EReal) else ((Real.log ‖F z‖ / r : ℝ) : EReal)) Filter.atTop := by rfl

/-- Levin (1961) sine-type entire function: an entire function `F` of exponential type whose zeros
all lie in a horizontal strip `{|Im z| ≤ h}` (`h ≥ 0`) and which is bounded above and away from
zero along some horizontal line `Im z = h₀ > h`. -/
def IsLevinSineType (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ (∃ A B : ℝ, ∀ z : ℂ, ‖F z‖ ≤ A * Real.exp (B * ‖z‖)) ∧
    ∃ h : ℝ, 0 ≤ h ∧ (∀ z : ℂ, F z = 0 → |z.im| ≤ h) ∧
      ∃ C₁ C₂ h₀ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ h < h₀ ∧
        ∀ x : ℝ, C₁ ≤ ‖F ((x : ℂ) + (h₀ : ℂ) * Complex.I)‖ ∧
          ‖F ((x : ℂ) + (h₀ : ℂ) * Complex.I)‖ ≤ C₂
@[simp] theorem isLevinSineType_iff {F : ℂ → ℂ} :
    IsLevinSineType F ↔
      Differentiable ℂ F ∧ (∃ A B : ℝ, ∀ z : ℂ, ‖F z‖ ≤ A * Real.exp (B * ‖z‖)) ∧
        ∃ h : ℝ, 0 ≤ h ∧ (∀ z : ℂ, F z = 0 → |z.im| ≤ h) ∧
          ∃ C₁ C₂ h₀ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ h < h₀ ∧
            ∀ x : ℝ, C₁ ≤ ‖F ((x : ℂ) + (h₀ : ℂ) * Complex.I)‖ ∧
              ‖F ((x : ℂ) + (h₀ : ℂ) * Complex.I)‖ ≤ C₂ := by rfl

/-- A two-sided complex sequence `μ : ℤ → ℂ` is incompressible if there exists `d : ℕ` such that
every vertical strip `{|Re z - t| ≤ 1}` contains finitely many and at most `d` indices. -/
def IsIncompressibleSeq (μ : ℤ → ℂ) : Prop :=
  ∃ d : ℕ, ∀ t : ℝ,
    {m : ℤ | |(μ m).re - t| ≤ 1}.Finite ∧ Set.ncard {m : ℤ | |(μ m).re - t| ≤ 1} ≤ d
@[simp] theorem isIncompressibleSeq_iff {μ : ℤ → ℂ} : IsIncompressibleSeq μ ↔
    ∃ d : ℕ, ∀ t : ℝ,
      {m : ℤ | |(μ m).re - t| ≤ 1}.Finite ∧ Set.ncard {m : ℤ | |(μ m).re - t| ≤ 1} ≤ d := by rfl

/-- A two-sided complex sequence `μ : ℤ → ℂ` is separated if distinct terms have a uniform
positive lower bound on their pairwise distances. -/
def IsSeparatedSeq (μ : ℤ → ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ j k : ℤ, j ≠ k → δ ≤ ‖μ j - μ k‖
@[simp] theorem isSeparatedSeq_iff {μ : ℤ → ℂ} :
    IsSeparatedSeq μ ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ j k : ℤ, j ≠ k → δ ≤ ‖μ j - μ k‖ := by rfl

/-- Every separated sequence is injective. -/
theorem IsSeparatedSeq.injective {μ : ℤ → ℂ} (hμ : IsSeparatedSeq μ) : Function.Injective μ := by
  obtain ⟨δ, hδ, hsep⟩ := hμ; intro j k hjk; by_contra hne
  have hle := hsep j k hne; rw [hjk, sub_self, norm_zero] at hle; linarith

/-- A two-sided complex sequence `μ : ℤ → ℂ` is asymptotically separated if its tail
`{|m| ≥ M}` is separated for some `M : ℕ`. -/
def IsAsymptoticallySeparatedSeq (μ : ℤ → ℂ) : Prop :=
  ∃ (M : ℕ) (δ : ℝ), 0 < δ ∧
    ∀ j k : ℤ, M ≤ Int.natAbs j → M ≤ Int.natAbs k → j ≠ k → δ ≤ ‖μ j - μ k‖
@[simp] theorem isAsymptoticallySeparatedSeq_iff {μ : ℤ → ℂ} : IsAsymptoticallySeparatedSeq μ ↔
    ∃ (M : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ j k : ℤ, M ≤ Int.natAbs j → M ≤ Int.natAbs k → j ≠ k → δ ≤ ‖μ j - μ k‖ := by rfl

/-- Every separated sequence is asymptotically separated. -/
theorem IsSeparatedSeq.toAsymptoticallySeparatedSeq {μ : ℤ → ℂ} (hμ : IsSeparatedSeq μ) :
    IsAsymptoticallySeparatedSeq μ := by
  obtain ⟨δ, hδ, hsep⟩ := hμ; exact ⟨0, δ, hδ, fun j k _ _ hne ↦ hsep j k hne⟩

end Complex

namespace DiracType

/-- Birkhoff–Langer strict regularity of `(C, D)` with respect to endpoint phases `b`:
`(C, D)` is regular, and outside some disk `{‖z‖ < R}` all zeros of the unperturbed
characteristic determinant `Δ_0` are simple and uniformly separated. -/
def IsStrictlyRegularBoundaryPair {n : ℕ} (b : Fin n → ℝ)
    (C D : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsRegularBoundaryPair b C D ∧ ∃ (R δ : ℝ), 0 < δ ∧
    (∀ z w : ℂ, R ≤ ‖z‖ → R ≤ ‖w‖ → unperturbedCharDetOfEnds C D b z = 0 →
      unperturbedCharDetOfEnds C D b w = 0 → z ≠ w → δ ≤ ‖z - w‖) ∧
    (∀ z : ℂ, R ≤ ‖z‖ → unperturbedCharDetOfEnds C D b z = 0 →
      deriv (unperturbedCharDetOfEnds C D b) z ≠ 0)
@[simp] theorem isStrictlyRegularBoundaryPair_iff {n : ℕ} {b : Fin n → ℝ}
    {C D : Matrix (Fin n) (Fin n) ℂ} :
    IsStrictlyRegularBoundaryPair b C D ↔
      IsRegularBoundaryPair b C D ∧ ∃ (R δ : ℝ), 0 < δ ∧
        (∀ z w : ℂ, R ≤ ‖z‖ → R ≤ ‖w‖ → unperturbedCharDetOfEnds C D b z = 0 →
          unperturbedCharDetOfEnds C D b w = 0 → z ≠ w → δ ≤ ‖z - w‖) ∧
        (∀ z : ℂ, R ≤ ‖z‖ → unperturbedCharDetOfEnds C D b z = 0 →
          deriv (unperturbedCharDetOfEnds C D b) z ≠ 0) := by rfl

/-- Every strictly regular boundary pair is regular. -/
theorem IsStrictlyRegularBoundaryPair.toIsRegularBoundaryPair {n : ℕ} {b : Fin n → ℝ}
    {C D : Matrix (Fin n) (Fin n) ℂ} (h : IsStrictlyRegularBoundaryPair b C D) :
    IsRegularBoundaryPair b C D := h.1

end DiracType

namespace LinearPMap

section Similarity

variable {𝕜 E F G : Type*} [Ring 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]
  [AddCommGroup G] [TopologicalSpace G] [Module 𝕜 G]

/-- Similarity of unbounded partial linear operators via an invertible continuous linear
intertwiner `T : E ≃L[𝕜] F`. -/
def IsSimilar (L₁ : E →ₗ.[𝕜] E) (L₂ : F →ₗ.[𝕜] F) : Prop :=
  ∃ T : E ≃L[𝕜] F, L₁.Intertwines L₂ T.toContinuousLinearMap ∧
    L₂.Intertwines L₁ T.symm.toContinuousLinearMap
@[simp] theorem isSimilar_iff {L₁ : E →ₗ.[𝕜] E} {L₂ : F →ₗ.[𝕜] F} :
    L₁.IsSimilar L₂ ↔ ∃ T : E ≃L[𝕜] F, L₁.Intertwines L₂ T.toContinuousLinearMap ∧
      L₂.Intertwines L₁ T.symm.toContinuousLinearMap := by rfl

/-- Similarity of partial linear operators is reflexive. -/
theorem IsSimilar.refl (L : E →ₗ.[𝕜] E) : L.IsSimilar L :=
  ⟨ContinuousLinearEquiv.refl 𝕜 E, intertwines_id L, intertwines_id L⟩

/-- Similarity of partial linear operators is symmetric. -/
theorem IsSimilar.symm {L₁ : E →ₗ.[𝕜] E} {L₂ : F →ₗ.[𝕜] F} (h : L₁.IsSimilar L₂) :
    L₂.IsSimilar L₁ := by obtain ⟨T, h₁, h₂⟩ := h; exact ⟨T.symm, h₂, h₁⟩

/-- Similarity of partial linear operators is transitive. -/
theorem IsSimilar.trans {L₁ : E →ₗ.[𝕜] E} {L₂ : F →ₗ.[𝕜] F} {L₃ : G →ₗ.[𝕜] G}
    (h₁₂ : L₁.IsSimilar L₂) (h₂₃ : L₂.IsSimilar L₃) : L₁.IsSimilar L₃ := by
  obtain ⟨T₁, h₁a, h₁b⟩ := h₁₂; obtain ⟨T₂, h₂a, h₂b⟩ := h₂₃
  exact ⟨T₁.trans T₂, h₁a.comp h₂a, h₂b.comp h₁b⟩

end Similarity

end LinearPMap

/-! ### Section 6: Positive and Negative Carrier Witnesses -/

namespace DiracType

/-- Standard `2 × 2` Dirac weight `β = (-1, 1)` on `[0, 1]`. -/
def stdDiracWeight2 : Fin 2 → ℝ → ℝ := ![fun _ ↦ -1, fun _ ↦ 1]
theorem stdDiracWeight2_def : stdDiracWeight2 = ![fun _ ↦ -1, fun _ ↦ 1] := by rfl
@[simp] theorem stdDiracWeight2_zero (x : ℝ) : stdDiracWeight2 0 x = -1 := by rfl
@[simp] theorem stdDiracWeight2_one (x : ℝ) : stdDiracWeight2 1 x = 1 := by rfl
@[simp] theorem diracPhaseEnd_stdDiracWeight2_zero : diracPhaseEnd stdDiracWeight2 1 0 = -1 := by
  simp [diracPhaseEnd_def, diracPhase_def]
@[simp] theorem diracPhaseEnd_stdDiracWeight2_one : diracPhaseEnd stdDiracWeight2 1 1 = 1 := by
  simp [diracPhaseEnd_def, diracPhase_def]

/-- Positive witness: `stdDiracWeight2` satisfies `DiracWeightUniform` on `[0, 1]` with
`nMinus = 1` and `θ = 1/2`. -/
theorem diracWeightUniform_stdDiracWeight2 : DiracWeightUniform stdDiracWeight2 1 1 (1 / 2) := by
  refine ⟨zero_lt_one, by decide, by norm_num, by norm_num,
    fun k ↦ by fin_cases k <;> exact aestronglyMeasurable_const,
    fun k hk x _ ↦ by have : k = 0 := Fin.ext (by omega); subst this; norm_num,
    fun k hk x _ ↦ by have : k = 1 := Fin.ext (by omega); subst this; norm_num,
    fun j k hjk x _ ↦ by fin_cases j <;> fin_cases k <;> simp at hjk ⊢,
    fun k hk ↦ by have : k = 0 := Fin.ext (by omega); subst this; right; intro x _; norm_num⟩

/-- Positive witness: `stdDiracWeight2` satisfies `DiracWeightL1` on `[0, 1]`. -/
theorem diracWeightL1_stdDiracWeight2 : DiracWeightL1 stdDiracWeight2 1 :=
  diracWeightUniform_stdDiracWeight2.toDiracWeightL1

/-- Positive witness: antiperiodic boundary conditions `(I₂, I₂)` are regular for
`stdDiracWeight2` on `[0, 1]`. -/
theorem isRegularBoundaryPair_antiperiodic2 :
    IsRegularBoundaryPair (diracPhaseEnd stdDiracWeight2 1) (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 := by
  have h1 : boundaryCombDet (1 : Matrix (Fin 2) (Fin 2) ℂ) 1
      (diracPosProj (diracPhaseEnd stdDiracWeight2 1)) = 1 := by
    rw [boundaryCombDet_def, boundaryCombMatrix_def]; simp
  have h2 : boundaryCombDet (1 : Matrix (Fin 2) (Fin 2) ℂ) 1
      (diracNegProj (diracPhaseEnd stdDiracWeight2 1)) = 1 := by
    rw [boundaryCombDet_def, boundaryCombMatrix_def]; simp
  exact ⟨isFullRankBoundaryPair_of_boundaryCombDet_ne_zero (by rw [h1]; exact one_ne_zero),
    by rw [h1]; exact one_ne_zero, by rw [h2]; exact one_ne_zero⟩

/-- Positive witness: Dirichlet-type boundary conditions
`C = !![1, 1; 0, 0]`, `D = !![0, 0; 1, 1]` are regular for `stdDiracWeight2` on `[0, 1]`. -/
theorem isRegularBoundaryPair_dirichlet2 :
    IsRegularBoundaryPair (diracPhaseEnd stdDiracWeight2 1)
      !![(1 : ℂ), 1; 0, 0] !![(0 : ℂ), 0; 1, 1] := by
  have hM1 : boundaryCombMatrix !![(1 : ℂ), 1; 0, 0] !![(0 : ℂ), 0; 1, 1]
      (diracPosProj (diracPhaseEnd stdDiracWeight2 1)) = !![(1 : ℂ), 0; 0, 1] := by
    ext i j; rw [boundaryCombMatrix_def, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
  have hM2 : boundaryCombMatrix !![(1 : ℂ), 1; 0, 0] !![(0 : ℂ), 0; 1, 1]
      (diracNegProj (diracPhaseEnd stdDiracWeight2 1)) = !![(0 : ℂ), 1; 1, 0] := by
    ext i j; rw [boundaryCombMatrix_def, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
  have h1 : boundaryCombDet !![(1 : ℂ), 1; 0, 0] !![(0 : ℂ), 0; 1, 1]
      (diracPosProj (diracPhaseEnd stdDiracWeight2 1)) = 1 := by
    rw [boundaryCombDet_def, hM1, Matrix.det_fin_two]; norm_num
  have h2 : boundaryCombDet !![(1 : ℂ), 1; 0, 0] !![(0 : ℂ), 0; 1, 1]
      (diracNegProj (diracPhaseEnd stdDiracWeight2 1)) = -1 := by
    rw [boundaryCombDet_def, hM2, Matrix.det_fin_two]; norm_num
  exact ⟨isFullRankBoundaryPair_of_boundaryCombDet_ne_zero (by rw [h1]; exact one_ne_zero),
    by rw [h1]; exact one_ne_zero, by rw [h2]; norm_num⟩

/-- Positive witness: the Dirichlet-type `2 × 2` boundary pair is strictly regular for
`stdDiracWeight2` on `[0, 1]` (its unperturbed characteristic determinant is `2i sin λ`). -/
theorem isStrictlyRegularBoundaryPair_dirichlet2 :
    IsStrictlyRegularBoundaryPair (diracPhaseEnd stdDiracWeight2 1)
      !![(1 : ℂ), 1; 0, 0] !![(0 : ℂ), 0; 1, 1] := by
  have hdet_fun : unperturbedCharDetOfEnds !![(1 : ℂ), 1; 0, 0] !![(0 : ℂ), 0; 1, 1]
      (diracPhaseEnd stdDiracWeight2 1) = fun lam ↦ 2 * Complex.I * Complex.sin lam := by
    ext lam; rw [unperturbedCharDetOfEnds_def, Matrix.det_fin_two]
    simp only [unperturbedCharMatrixOfEnds_apply, diracPhaseEnd_stdDiracWeight2_zero,
      diracPhaseEnd_stdDiracWeight2_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_neg, Complex.ofReal_one,
      mul_neg, mul_one, one_mul, zero_mul, add_zero, zero_add]
    rw [Complex.sin]; field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  refine ⟨isRegularBoundaryPair_dirichlet2, 0, Real.pi, Real.pi_pos, ?_, ?_⟩
  · intro z w _ _ hz hw hne; rw [hdet_fun] at hz hw
    obtain ⟨kz, rfl⟩ := Complex.sin_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left h2I)
    obtain ⟨kw, rfl⟩ := Complex.sin_eq_zero_iff.mp ((mul_eq_zero.mp hw).resolve_left h2I)
    have hdiff : (kz : ℂ) * Real.pi - (kw : ℂ) * Real.pi = ((kz - kw : ℤ) : ℂ) * Real.pi := by
      push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_intCast, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    have hge1 : (1 : ℝ) ≤ |((kz - kw : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hne (by rw [h]))
    nlinarith [Real.pi_pos]
  · intro z _ hz; rw [hdet_fun] at hz ⊢
    have hsinz : Complex.sin z = 0 := (mul_eq_zero.mp hz).resolve_left h2I
    rw [((Complex.hasDerivAt_sin z).const_mul (2 * Complex.I)).deriv]
    refine mul_ne_zero h2I fun hcos ↦ ?_
    have h1 := Complex.sin_sq_add_cos_sq z; rw [hsinz, hcos] at h1; norm_num at h1

/-- Negative witness: the zero boundary pair `(0, 0)` does not have full rank. -/
theorem not_isFullRankBoundaryPair_zero2 :
    ¬ IsFullRankBoundaryPair (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 := by
  rw [isFullRankBoundaryPair_iff_det_ne_zero]; simp

/-- Negative witness: the boundary pair `(P_+, P_-)` has full rank yet is NOT regular for
`stdDiracWeight2` on `[0, 1]`, because `J_{P_+}(P_+, P_-) = det(P_+ P_- + P_- P_+) = 0`. -/
theorem not_isRegularBoundaryPair_degenerate2 :
    IsFullRankBoundaryPair (diracPosProj (diracPhaseEnd stdDiracWeight2 1))
        (diracNegProj (diracPhaseEnd stdDiracWeight2 1)) ∧
      ¬ IsRegularBoundaryPair (diracPhaseEnd stdDiracWeight2 1)
        (diracPosProj (diracPhaseEnd stdDiracWeight2 1))
        (diracNegProj (diracPhaseEnd stdDiracWeight2 1)) := by
  have hbne : ∀ k : Fin 2, diracPhaseEnd stdDiracWeight2 1 k ≠ 0 := fun k ↦ by fin_cases k <;> simp
  constructor
  · rw [isFullRankBoundaryPair_iff_det_ne_zero]
    have hsum : diracPosProj (diracPhaseEnd stdDiracWeight2 1) *
          (diracPosProj (diracPhaseEnd stdDiracWeight2 1))ᴴ +
        diracNegProj (diracPhaseEnd stdDiracWeight2 1) *
          (diracNegProj (diracPhaseEnd stdDiracWeight2 1))ᴴ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hsum, Matrix.det_one]; exact one_ne_zero
  · intro hreg; apply hreg.2.1
    rw [boundaryCombDet_def, boundaryCombMatrix_def, one_sub_diracPosProj hbne,
      diracPosProj_mul_diracNegProj, zero_add]
    have hcomm : diracNegProj (diracPhaseEnd stdDiracWeight2 1) *
        diracPosProj (diracPhaseEnd stdDiracWeight2 1) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    rw [hcomm, Matrix.det_zero]

/-- Positive witness: the integer sequence `m ↦ (m : ℂ)` is separated. -/
theorem isSeparatedSeq_intCast : Complex.IsSeparatedSeq (fun m : ℤ ↦ (m : ℂ)) := by
  refine ⟨1, zero_lt_one, fun j k hne ↦ ?_⟩
  have hsub : (j : ℂ) - (k : ℂ) = ((j - k : ℤ) : ℂ) := by push_cast; rfl
  rw [hsub, Complex.norm_intCast]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)

/-- Positive witness: the integer sequence `m ↦ (m : ℂ)` is incompressible (with density `3`). -/
theorem isIncompressibleSeq_intCast : Complex.IsIncompressibleSeq (fun m : ℤ ↦ (m : ℂ)) := by
  refine ⟨3, fun t ↦ ?_⟩
  let a : ℤ := ⌈t - 1⌉; let b : ℤ := ⌊t + 1⌋
  have hsub : {m : ℤ | |((m : ℂ)).re - t| ≤ 1} ⊆ (Finset.Icc a b : Set ℤ) := fun m hm ↦ by
    simp only [Set.mem_ofPred_eq, Complex.intCast_re, abs_le] at hm
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  refine ⟨(Finset.Icc a b).finite_toSet.subset hsub, ?_⟩
  calc Set.ncard {m : ℤ | |((m : ℂ)).re - t| ≤ 1}
      ≤ Set.ncard (Finset.Icc a b : Set ℤ) := Set.ncard_le_ncard hsub (Finset.Icc a b).finite_toSet
    _ = (Finset.Icc a b).card := Set.ncard_coe_finset _
    _ ≤ 3 := by
      rw [Int.card_Icc]
      have h3 : ((b - a : ℤ) : ℝ) < 3 := by
        push_cast; linarith [Int.floor_le (t + 1), Int.le_ceil (t - 1)]
      have h4 : b - a < 3 := by exact_mod_cast h3
      omega

end DiracType
