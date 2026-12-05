module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Root-Weight and Siegel-Cone Convergence Calculus for Weil's Threshold

Motivated by André Weil (*Acta Mathematica* **113** (1965), Proposition 8 and Theorem 1) and
Stephen S. Kudla (*Progress in Mathematics* **258** (2008), Section 2, Theorem 2.1), this module
formalizes the elementary root-weight combinatorics, multi-variable `rpow` Siegel-cone majorant
calculus on `(c₀, ∞)^{r₀}`, and abstract Bochner-integral Fubini–Tonelli interchange for
majorized series over product measure spaces. The parameters `(m, r₀, r, c₀)` are modeled
numerically by `HermitianWittSignature` (`r₀ = 0` or `r + r₀ < m`); adelic quotients `[U(V)]`,
CM extensions `E/F`, Hermitian spaces, and Weil representations are not formalized here.

## Main declarations

* `NumberTheory.Automorphic.WeilConvergenceThreshold.HermitianWittSignature`,
  `NumberTheory.Automorphic.WeilConvergenceThreshold.quasiSplitWittIndex`,
  `NumberTheory.Automorphic.WeilConvergenceThreshold.signatureWittIndex`,
  `NumberTheory.Automorphic.WeilConvergenceThreshold.weilCriticalPoint`
* `NumberTheory.Automorphic.WeilConvergenceThreshold.IsWeilThresholdSignature`,
  `NumberTheory.Automorphic.WeilConvergenceThreshold.IsStrongIsotropicMargin`,
  `NumberTheory.Automorphic.WeilConvergenceThreshold.IsUnitaryConvergentRange`,
  `NumberTheory.Automorphic.WeilConvergenceThreshold.unitary_convergent_iff_quasiSplit_threshold`
* `NumberTheory.Automorphic.WeilConvergenceThreshold.SiegelLogWeight`,
  `NumberTheory.Automorphic.WeilConvergenceThreshold.instAddCommGroupSiegelLogWeight`,
  `NumberTheory.Automorphic.WeilConvergenceThreshold.sum_unitaryTorusNetWeight_eq`,
  `NumberTheory.Automorphic.WeilConvergenceThreshold.torusProduct_eq_siegelConeMajorant`
* `NumberTheory.Automorphic.WeilConvergenceThreshold.siegelConeMajorant`,
  `NumberTheory.Automorphic.WeilConvergenceThreshold.integrable_siegelConeMajorant`,
  `NumberTheory.Automorphic.WeilConvergenceThreshold.integral_siegelConeMajorant_eq`
* `NumberTheory.Automorphic.WeilConvergenceThreshold.globalThetaSeries`,
  `NumberTheory.Automorphic.WeilConvergenceThreshold.globalThetaIntegral`,
  `NumberTheory.Automorphic.WeilConvergenceThreshold.anisotropic_globalThetaIntegral_eq_tsum`,
  `NumberTheory.Automorphic.WeilConvergenceThreshold.weil_hermitian_theta_fubini`,
  `NumberTheory.Automorphic.WeilConvergenceThreshold.not_integrable_siegelConeMajorant_of_le`
-/

@[expose] public section

open Finset Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NumberTheory.Automorphic.WeilConvergenceThreshold

/-! ### 1. Hermitian Witt Signatures, Relative Split Rank, and the Weil Critical Point -/

/-- Numerical parameters `(m, r₀, r, c₀)` modeling a Hermitian dual pair `(U(V), U(r, r))`:
ambient dimension `ambientDim = m`, relative Witt index `wittIndex = r₀`, target rank
`targetRank = r`, and Siegel simple-root cutoff `cuspFloor = c₀`. -/
structure HermitianWittSignature where
  /-- Ambient Hermitian dimension `m = dim_E V`. -/
  ambientDim : ℕ
  /-- Relative split rank / Witt index `r₀` of `V` over `E`. -/
  wittIndex : ℕ
  /-- Target skew-Hermitian Witt rank `r` of `U(r, r)`. -/
  targetRank : ℕ
  /-- Lower simple-root coordinate cutoff `c₀ > 0` on the Siegel cone. -/
  cuspFloor : ℝ

/-- Extensionality for `HermitianWittSignature`. -/
@[scoped ext]
theorem HermitianWittSignature.ext {S₁ S₂ : HermitianWittSignature}
    (hm : S₁.ambientDim = S₂.ambientDim) (hr₀ : S₁.wittIndex = S₂.wittIndex)
    (hr : S₁.targetRank = S₂.targetRank) (hc : S₁.cuspFloor = S₂.cuspFloor) : S₁ = S₂ := by
  rcases S₁ with ⟨_, _, _, _⟩
  rcases S₂ with ⟨_, _, _, _⟩
  simp only [HermitianWittSignature.mk.injEq] at hm hr₀ hr hc ⊢
  exact ⟨hm, hr₀, hr, hc⟩

/-- Ground signature `(3, 1, 1, 1)` for quasi-split Picard `U(2, 1)` paired with `U(1, 1)`. -/
def picardQuasiSplitSignature : HermitianWittSignature := ⟨3, 1, 1, 1⟩

/-- Ground signature `(4, 1, 1, 1)` for Lorentzian `U(3, 1)` inside `m - r₀ > r + 1`. -/
def lorentzFourOneSignature : HermitianWittSignature := ⟨4, 1, 1, 1⟩

/-- Ground signature `(4, 2, 1, 1)` for quasi-split `U(2, 2)` paired with `U(1, 1)`. -/
def splitFourTwoSignature : HermitianWittSignature := ⟨4, 2, 1, 1⟩

/-- Ground signature `(5, 2, 2, 2)` for quasi-split `U(3, 2)` paired with `U(2, 2)`. -/
def quasiSplitFiveTwoSignature : HermitianWittSignature := ⟨5, 2, 2, 2⟩

/-- Simp evaluation of the fields of `picardQuasiSplitSignature`. -/
@[scoped simp]
theorem picardQuasiSplitSignature_fields :
    picardQuasiSplitSignature.ambientDim = 3 ∧ picardQuasiSplitSignature.wittIndex = 1 ∧
      picardQuasiSplitSignature.targetRank = 1 ∧ picardQuasiSplitSignature.cuspFloor = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Simp evaluation of the fields of `lorentzFourOneSignature`. -/
@[scoped simp]
theorem lorentzFourOneSignature_fields :
    lorentzFourOneSignature.ambientDim = 4 ∧ lorentzFourOneSignature.wittIndex = 1 ∧
      lorentzFourOneSignature.targetRank = 1 ∧ lorentzFourOneSignature.cuspFloor = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Simp evaluation of the fields of `splitFourTwoSignature`. -/
@[scoped simp]
theorem splitFourTwoSignature_fields :
    splitFourTwoSignature.ambientDim = 4 ∧ splitFourTwoSignature.wittIndex = 2 ∧
      splitFourTwoSignature.targetRank = 1 ∧ splitFourTwoSignature.cuspFloor = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Simp evaluation of the fields of `quasiSplitFiveTwoSignature`. -/
@[scoped simp]
theorem quasiSplitFiveTwoSignature_fields :
    quasiSplitFiveTwoSignature.ambientDim = 5 ∧ quasiSplitFiveTwoSignature.wittIndex = 2 ∧
      quasiSplitFiveTwoSignature.targetRank = 2 ∧ quasiSplitFiveTwoSignature.cuspFloor = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Relative split rank `⌊m / 2⌋` of a quasi-split Hermitian space of dimension `m` over `E`. -/
def quasiSplitWittIndex (m : ℕ) : ℕ := m / 2

/-- Definitional unfolding of `quasiSplitWittIndex`. -/
theorem quasiSplitWittIndex_def (m : ℕ) : quasiSplitWittIndex m = m / 2 := rfl

/-- Twice the quasi-split Witt index never exceeds the ambient Hermitian dimension `m`. -/
theorem two_mul_quasiSplitWittIndex_le (m : ℕ) : 2 * quasiSplitWittIndex m ≤ m := by
  rw [quasiSplitWittIndex_def]
  omega

/-- For `m ≥ 1`, the relative split rank `⌊m / 2⌋` is strictly smaller than `m`. -/
theorem quasiSplitWittIndex_lt_dim {m : ℕ} (hm : 1 ≤ m) : quasiSplitWittIndex m < m := by
  rw [quasiSplitWittIndex_def]
  omega

/-- Explicit low-rank evaluations of `quasiSplitWittIndex` for `m = 3, 4, 5`. -/
theorem quasiSplitWittIndex_low_ranks :
    quasiSplitWittIndex 3 = 1 ∧ quasiSplitWittIndex 4 = 2 ∧ quasiSplitWittIndex 5 = 2 := by decide

/-- Relative split rank `min(p, q)` of an archimedean Hermitian form of signature `(p, q)`. -/
def signatureWittIndex (p q : ℕ) : ℕ := min p q

/-- Definitional unfolding of `signatureWittIndex`. -/
theorem signatureWittIndex_def (p q : ℕ) : signatureWittIndex p q = min p q := rfl

/-- Symmetry of `signatureWittIndex` under Hermitian form negation `(p, q) ↦ (q, p)`. -/
theorem signatureWittIndex_comm (p q : ℕ) : signatureWittIndex p q = signatureWittIndex q p :=
  Nat.min_comm p q

/-- Witt decomposition inequality `2 min(p, q) ≤ p + q` for signature `(p, q)`. -/
theorem two_mul_signatureWittIndex_le_add (p q : ℕ) : 2 * signatureWittIndex p q ≤ p + q := by
  rw [signatureWittIndex_def]
  omega

/-- Signature `(p, q)` is anisotropic (`signatureWittIndex p q = 0`) iff `p = 0 ∨ q = 0`. -/
theorem signatureWittIndex_eq_zero_iff (p q : ℕ) :
    signatureWittIndex p q = 0 ↔ p = 0 ∨ q = 0 := by
  rw [signatureWittIndex_def]
  omega

/-- Explicit Witt indices of `U(3, 0)`, `U(2, 1)`, `U(3, 1)`, and `U(2, 2)`. -/
theorem signatureWittIndex_low_ranks :
    signatureWittIndex 3 0 = 0 ∧ signatureWittIndex 2 1 = 1 ∧
      signatureWittIndex 3 1 = 1 ∧ signatureWittIndex 2 2 = 2 := by decide

/-- Weil's critical evaluation point `s₀ = (m - r) / 2` for `(U(V), U(r, r))`. -/
noncomputable def weilCriticalPoint (m r : ℕ) : ℝ := ((m : ℝ) - (r : ℝ)) / 2

/-- Definitional unfolding of `weilCriticalPoint`. -/
theorem weilCriticalPoint_def (m r : ℕ) :
    weilCriticalPoint m r = ((m : ℝ) - (r : ℝ)) / 2 := rfl

/-- Doubling `weilCriticalPoint m r` recovers the real dimension gap `m - r`. -/
theorem two_mul_weilCriticalPoint (m r : ℕ) :
    2 * weilCriticalPoint m r = (m : ℝ) - (r : ℝ) := by
  rw [weilCriticalPoint_def]
  ring

/-- `s₀ = (m - r) / 2 > r / 2` holds if and only if `2 * r < m`. -/
theorem weilCriticalPoint_gt_half_rank_iff (m r : ℕ) :
    (r : ℝ) / 2 < weilCriticalPoint m r ↔ 2 * r < m := by
  rw [weilCriticalPoint_def]
  constructor
  · intro h
    have hreal : (2 : ℝ) * (r : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast hreal
  · intro h
    have hreal : (2 : ℝ) * (r : ℝ) < (m : ℝ) := by exact_mod_cast h
    linarith

/-- Explicit values of `weilCriticalPoint` on `(3, 1)`, `(4, 1)`, `(5, 2)`, and `(2, 1)`. -/
theorem weilCriticalPoint_low_ranks :
    weilCriticalPoint 3 1 = 1 ∧ weilCriticalPoint 4 1 = 3 / 2 ∧
      weilCriticalPoint 5 2 = 3 / 2 ∧ weilCriticalPoint 2 1 = 1 / 2 := by
  simp only [weilCriticalPoint_def]
  norm_num

/-- Weil's general Hermitian convergence threshold predicate: `m ≥ 3`, `2 r₀ ≤ m`, `r ≥ 1`,
`c₀ > 0`, and either `r₀ = 0` (anisotropic) or `r + r₀ < m` (`m - r₀ > r`). -/
def IsWeilThresholdSignature (S : HermitianWittSignature) : Prop :=
  3 ≤ S.ambientDim ∧ 2 * S.wittIndex ≤ S.ambientDim ∧ 1 ≤ S.targetRank ∧ 0 < S.cuspFloor ∧
    (S.wittIndex = 0 ∨ S.targetRank + S.wittIndex < S.ambientDim)

/-- Ground instantiation: `picardQuasiSplitSignature` `(3, 1, 1, 1)` satisfies threshold. -/
theorem isWeilThresholdSignature_picardQuasiSplit :
    IsWeilThresholdSignature picardQuasiSplitSignature := by
  refine ⟨by decide, by decide, by decide, ?_, Or.inr (by decide)⟩
  simp only [picardQuasiSplitSignature]
  norm_num

/-- Ground instantiation: `lorentzFourOneSignature` `(4, 1, 1, 1)` satisfies threshold. -/
theorem isWeilThresholdSignature_lorentzFourOne :
    IsWeilThresholdSignature lorentzFourOneSignature := by
  refine ⟨by decide, by decide, by decide, ?_, Or.inr (by decide)⟩
  simp only [lorentzFourOneSignature]
  norm_num

/-- Ground instantiation: `splitFourTwoSignature` `(4, 2, 1, 1)` satisfies threshold. -/
theorem isWeilThresholdSignature_splitFourTwo :
    IsWeilThresholdSignature splitFourTwoSignature := by
  refine ⟨by decide, by decide, by decide, ?_, Or.inr (by decide)⟩
  simp only [splitFourTwoSignature]
  norm_num

/-- Ground instantiation: `quasiSplitFiveTwoSignature` `(5, 2, 2, 2)` satisfies threshold. -/
theorem isWeilThresholdSignature_quasiSplitFiveTwo :
    IsWeilThresholdSignature quasiSplitFiveTwoSignature := by
  refine ⟨by decide, by decide, by decide, ?_, Or.inr (by decide)⟩
  simp only [quasiSplitFiveTwoSignature]
  norm_num

/-- Ground instantiation in the anisotropic regime (`r₀ = 0`, `m = 3`, `r = 5`). -/
theorem isWeilThreshold_anisotropic_three_five :
    IsWeilThresholdSignature ⟨3, 0, 5, 1⟩ := by
  refine ⟨by decide, by decide, by decide, ?_, Or.inl rfl⟩
  norm_num

/-- Stronger isotropic margin `m - r₀ > r + 1` (`r + 1 + r₀ < m` with `r₀ ≥ 1`). -/
def IsStrongIsotropicMargin (S : HermitianWittSignature) : Prop :=
  3 ≤ S.ambientDim ∧ 1 ≤ S.wittIndex ∧ 2 * S.wittIndex ≤ S.ambientDim ∧
    1 ≤ S.targetRank ∧ 0 < S.cuspFloor ∧ S.targetRank + 1 + S.wittIndex < S.ambientDim

/-- Ground instantiation: `lorentzFourOneSignature` satisfies `IsStrongIsotropicMargin`. -/
theorem isStrongIsotropicMargin_lorentzFourOne :
    IsStrongIsotropicMargin lorentzFourOneSignature := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
  simp only [lorentzFourOneSignature]
  norm_num

/-- Ground instantiation: `(5, 1, 2, 1)` (`U(4, 1)` with `r = 2`) satisfies strong margin. -/
theorem isStrongIsotropicMargin_five_one_two :
    IsStrongIsotropicMargin ⟨5, 1, 2, 1⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
  norm_num

/-- Ground instantiation in Witt rank two: `(6, 2, 2, 1)` (`U(4, 2)` with `r = 2`) satisfies
`IsStrongIsotropicMargin`. -/
theorem isStrongIsotropicMargin_six_two_two :
    IsStrongIsotropicMargin ⟨6, 2, 2, 1⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
  norm_num

/-- Every signature in `IsStrongIsotropicMargin` satisfies `IsWeilThresholdSignature`. -/
theorem IsStrongIsotropicMargin.isWeilThreshold {S : HermitianWittSignature}
    (hS : IsStrongIsotropicMargin S) : IsWeilThresholdSignature S := by
  rcases hS with ⟨hm, _, hwitt, hr, hc, hstrong⟩
  exact ⟨hm, hwitt, hr, hc, Or.inr (by omega)⟩

/-- Classical unitary convergent range `m > 2r` with `m ≥ 3` and `r ≥ 1`. -/
def IsUnitaryConvergentRange (m r : ℕ) : Prop := 3 ≤ m ∧ 1 ≤ r ∧ 2 * r < m

/-- Characterization of `IsUnitaryConvergentRange m r`. -/
theorem isUnitaryConvergentRange_iff (m r : ℕ) :
    IsUnitaryConvergentRange m r ↔ 3 ≤ m ∧ 1 ≤ r ∧ 2 * r < m := Iff.rfl

/-- Ground instantiation: `(m, r) = (3, 1)` lies in `IsUnitaryConvergentRange`. -/
theorem isUnitaryConvergentRange_three_one : IsUnitaryConvergentRange 3 1 :=
  ⟨by decide, by decide, by decide⟩

/-- Ground instantiation: `(m, r) = (4, 1)` lies in `IsUnitaryConvergentRange`. -/
theorem isUnitaryConvergentRange_four_one : IsUnitaryConvergentRange 4 1 :=
  ⟨by decide, by decide, by decide⟩

/-- Ground instantiation: `(m, r) = (5, 2)` lies in `IsUnitaryConvergentRange`. -/
theorem isUnitaryConvergentRange_five_two : IsUnitaryConvergentRange 5 2 :=
  ⟨by decide, by decide, by decide⟩

/-- Ground instantiation: `(m, r) = (6, 2)` lies in `IsUnitaryConvergentRange`. -/
theorem isUnitaryConvergentRange_six_two : IsUnitaryConvergentRange 6 2 :=
  ⟨by decide, by decide, by decide⟩

/-- `2 * r < m` holds iff `r + ⌊m / 2⌋ < m` at the maximal quasi-split Witt index. -/
theorem unitary_convergent_iff_quasiSplit_threshold (m r : ℕ) :
    2 * r < m ↔ r + quasiSplitWittIndex m < m := by
  rw [quasiSplitWittIndex_def]
  omega

/-- Every `(m, r)` in `IsUnitaryConvergentRange` satisfies `IsWeilThresholdSignature` for all
admissible Witt indices `2 * r₀ ≤ m` and `0 < c₀`. -/
theorem IsUnitaryConvergentRange.isWeilThreshold {m r₀ r : ℕ} {c₀ : ℝ}
    (hconv : IsUnitaryConvergentRange m r) (hwitt : 2 * r₀ ≤ m) (hc₀ : 0 < c₀) :
    IsWeilThresholdSignature ⟨m, r₀, r, c₀⟩ := by
  rcases hconv with ⟨hm, hr, h2r⟩
  unfold IsWeilThresholdSignature
  dsimp only
  exact ⟨hm, hwitt, hr, hc₀, Or.inr (by omega)⟩

/-! ### 2. Unitary Parabolic Root Multiplicities and Telescoping Siegel Cone Weights -/

/-- Minimal-parabolic torus modulus exponent `d_i(m) = 2(m - 2i - 1)` on the `(i + 1)`-st
hyperbolic coordinate (`0 ≤ i < r₀`) of `U(V)` over `[E : F] = 2`. -/
def unitaryTorusModulusWeight (m i : ℕ) : ℝ := 2 * ((m : ℝ) - 2 * (i : ℝ) - 1)

/-- Definitional unfolding of `unitaryTorusModulusWeight`. -/
theorem unitaryTorusModulusWeight_def (m i : ℕ) :
    unitaryTorusModulusWeight m i = 2 * ((m : ℝ) - 2 * (i : ℝ) - 1) := rfl

/-- Exact `ℕ` root-multiplicity identity for `0 ≤ i < r₀` and `2 * r₀ ≤ m`: `4(r₀ - 1 - i)`
from roots `t_i t_j^{±1}`, `2(m - 2 r₀)` from `Hom_E(E f_i, V₀)`, and `2` from the imaginary
skew-Hermitian root `t_i²` sum to `unitaryTorusModulusWeight m i`. -/
theorem unitaryTorusModulusWeight_eq_nat_root_sum {m r₀ i : ℕ}
    (hwitt : 2 * r₀ ≤ m) (hi : i < r₀) :
    ((4 * (r₀ - 1 - i) + 2 * (m - 2 * r₀) + 2 : ℕ) : ℝ) = unitaryTorusModulusWeight m i := by
  have hnat : 4 * (r₀ - 1 - i) + 2 * (m - 2 * r₀) + 2 = 2 * (m - (2 * i + 1)) := by omega
  have hle : 2 * i + 1 ≤ m := by omega
  rw [hnat, Nat.cast_mul, Nat.cast_sub hle]
  push_cast
  rw [unitaryTorusModulusWeight_def]
  ring

/-- Maximal-parabolic modulus exponent `2k(m - k)` for the stabilizer `P_k ≤ U(V)`. -/
def unitaryParabolicModulusExp (m k : ℕ) : ℝ := 2 * (k : ℝ) * ((m : ℝ) - (k : ℝ))

/-- Definitional unfolding of `unitaryParabolicModulusExp`. -/
theorem unitaryParabolicModulusExp_def (m k : ℕ) :
    unitaryParabolicModulusExp m k = 2 * (k : ℝ) * ((m : ℝ) - (k : ℝ)) := rfl

/-- Decomposition of `unitaryParabolicModulusExp m k` into step-1 `2k(m - 2k)` and skew-Hermitian
center `2 k²`. -/
theorem unitaryParabolicModulusExp_decomp (m k : ℕ) :
    2 * (k : ℝ) * ((m : ℝ) - 2 * (k : ℝ)) + 2 * ((k : ℝ) ^ 2) =
      unitaryParabolicModulusExp m k := by
  rw [unitaryParabolicModulusExp_def]
  ring

/-- Telescoping sum identity `∑_{i < k} (d_i(m) - 2r) = 2k(m - k - r)`. -/
theorem sum_unitaryTorusNetWeight_eq (m r k : ℕ) :
    (∑ i ∈ Finset.range k, (unitaryTorusModulusWeight m i - 2 * (r : ℝ))) =
      2 * (k : ℝ) * ((m : ℝ) - (k : ℝ) - (r : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, unitaryTorusModulusWeight_def, Nat.cast_add, Nat.cast_one]
    ring

/-- Logarithmic weight vector in `ℝ^{r₀} × ℝ^{r₀}` pairing parabolic-modulus and lattice slopes. -/
structure SiegelLogWeight (r₀ : ℕ) where
  /-- Logarithmic parabolic-modulus decay slope in coordinate `i : Fin r₀`. -/
  modulusSlope : Fin r₀ → ℝ
  /-- Logarithmic lattice-point growth slope in coordinate `i : Fin r₀`. -/
  latticeSlope : Fin r₀ → ℝ

/-- Extensionality for `SiegelLogWeight`. -/
@[scoped ext]
theorem SiegelLogWeight.ext {r₀ : ℕ} {W₁ W₂ : SiegelLogWeight r₀}
    (hm : W₁.modulusSlope = W₂.modulusSlope) (hl : W₁.latticeSlope = W₂.latticeSlope) :
    W₁ = W₂ := by
  rcases W₁ with ⟨_, _⟩
  rcases W₂ with ⟨_, _⟩
  exact congr_arg₂ SiegelLogWeight.mk hm hl

/-- Coordinatewise additive commutative group structure on `SiegelLogWeight r₀`. -/
scoped instance instAddCommGroupSiegelLogWeight (r₀ : ℕ) :
    AddCommGroup (SiegelLogWeight r₀) where
  add W₁ W₂ := ⟨W₁.modulusSlope + W₂.modulusSlope, W₁.latticeSlope + W₂.latticeSlope⟩
  add_assoc W₁ W₂ W₃ :=
    SiegelLogWeight.ext (add_assoc W₁.modulusSlope W₂.modulusSlope W₃.modulusSlope)
      (add_assoc W₁.latticeSlope W₂.latticeSlope W₃.latticeSlope)
  zero := ⟨0, 0⟩
  zero_add W := SiegelLogWeight.ext (zero_add W.modulusSlope) (zero_add W.latticeSlope)
  add_zero W := SiegelLogWeight.ext (add_zero W.modulusSlope) (add_zero W.latticeSlope)
  nsmul n W := ⟨n • W.modulusSlope, n • W.latticeSlope⟩
  nsmul_zero W := SiegelLogWeight.ext (zero_nsmul W.modulusSlope) (zero_nsmul W.latticeSlope)
  nsmul_succ n W :=
    SiegelLogWeight.ext (succ_nsmul W.modulusSlope n) (succ_nsmul W.latticeSlope n)
  neg W := ⟨-W.modulusSlope, -W.latticeSlope⟩
  sub W₁ W₂ := ⟨W₁.modulusSlope - W₂.modulusSlope, W₁.latticeSlope - W₂.latticeSlope⟩
  sub_eq_add_neg W₁ W₂ :=
    SiegelLogWeight.ext (sub_eq_add_neg W₁.modulusSlope W₂.modulusSlope)
      (sub_eq_add_neg W₁.latticeSlope W₂.latticeSlope)
  zsmul z W := ⟨z • W.modulusSlope, z • W.latticeSlope⟩
  zsmul_zero' W := SiegelLogWeight.ext (zero_zsmul W.modulusSlope) (zero_zsmul W.latticeSlope)
  zsmul_succ' n W :=
    SiegelLogWeight.ext (SubNegMonoid.zsmul_succ' n W.modulusSlope)
      (SubNegMonoid.zsmul_succ' n W.latticeSlope)
  zsmul_neg' n W :=
    SiegelLogWeight.ext (SubNegMonoid.zsmul_neg' n W.modulusSlope)
      (SubNegMonoid.zsmul_neg' n W.latticeSlope)
  neg_add_cancel W :=
    SiegelLogWeight.ext (neg_add_cancel W.modulusSlope) (neg_add_cancel W.latticeSlope)
  add_comm W₁ W₂ :=
    SiegelLogWeight.ext (add_comm W₁.modulusSlope W₂.modulusSlope)
      (add_comm W₁.latticeSlope W₂.latticeSlope)

/-- Simp evaluation of coordinatewise addition on `SiegelLogWeight`. -/
@[scoped simp]
theorem SiegelLogWeight.add_slopes {r₀ : ℕ} (W₁ W₂ : SiegelLogWeight r₀) (i : Fin r₀) :
    (W₁ + W₂).modulusSlope i = W₁.modulusSlope i + W₂.modulusSlope i ∧
      (W₁ + W₂).latticeSlope i = W₁.latticeSlope i + W₂.latticeSlope i :=
  ⟨rfl, rfl⟩

/-- Canonical `SiegelLogWeight r₀` attached to `(m, r₀, r)`. -/
def canonicalSiegelLogWeight (m r₀ r : ℕ) : SiegelLogWeight r₀ where
  modulusSlope := fun i => unitaryTorusModulusWeight m i.val
  latticeSlope := fun _ => 2 * (r : ℝ)

/-- Ground `SiegelLogWeight` producer for Picard `U(2, 1)` (`m = 3, r₀ = 1, r = 1`). -/
def picardSiegelLogWeight : SiegelLogWeight 1 := canonicalSiegelLogWeight 3 1 1

/-- Ground `SiegelLogWeight` producer for `U(2, 2)` (`m = 4, r₀ = 2, r = 1`). -/
def splitFourSiegelLogWeight : SiegelLogWeight 2 := canonicalSiegelLogWeight 4 2 1

/-- Ground `SiegelLogWeight` producer for `U(3, 2)` (`m = 5, r₀ = 2, r = 2`). -/
def quasiSplitFiveSiegelLogWeight : SiegelLogWeight 2 := canonicalSiegelLogWeight 5 2 2

/-- Net partial-sum decay slope `∑_{i ≤ k} (modulusSlope i - latticeSlope i)`. -/
def netSimpleRootSlope {r₀ : ℕ} (W : SiegelLogWeight r₀) (k : Fin r₀) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin r₀ => i ≤ k), (W.modulusSlope i - W.latticeSlope i)

/-- Additivity of `netSimpleRootSlope` wrt `instAddCommGroupSiegelLogWeight`. -/
theorem netSimpleRootSlope_add {r₀ : ℕ} (W₁ W₂ : SiegelLogWeight r₀) (k : Fin r₀) :
    netSimpleRootSlope (W₁ + W₂) k = netSimpleRootSlope W₁ k + netSimpleRootSlope W₂ k := by
  simp only [netSimpleRootSlope]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (W₁.modulusSlope i + W₂.modulusSlope i) - (W₁.latticeSlope i + W₂.latticeSlope i) =
    (W₁.modulusSlope i - W₁.latticeSlope i) + (W₂.modulusSlope i - W₂.latticeSlope i)
  ring

/-- Exact evaluation of `netSimpleRootSlope` on `canonicalSiegelLogWeight m r₀ r`. -/
theorem netSimpleRootSlope_canonical (m r₀ r : ℕ) (k : Fin r₀) :
    netSimpleRootSlope (canonicalSiegelLogWeight m r₀ r) k =
      2 * ((k.val : ℝ) + 1) * ((m : ℝ) - ((k.val : ℝ) + 1) - (r : ℝ)) := by
  unfold netSimpleRootSlope canonicalSiegelLogWeight
  have hbij :
      (∑ i ∈ Finset.univ.filter (fun i : Fin r₀ => i ≤ k),
        (unitaryTorusModulusWeight m i.val - 2 * (r : ℝ))) =
      ∑ j ∈ Finset.range (k.val + 1), (unitaryTorusModulusWeight m j - 2 * (r : ℝ)) := by
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hi.2)
    · intro i₁ _ i₂ _ hval
      exact Fin.ext hval
    · intro j hj
      rw [Finset.mem_range] at hj
      have hj_le : j ≤ k.val := by omega
      refine ⟨⟨j, Nat.lt_of_le_of_lt hj_le k.isLt⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.mpr hj_le⟩
    · intro _ _
      rfl
  rw [hbij, sum_unitaryTorusNetWeight_eq, Nat.cast_add, Nat.cast_one]

/-- Explicit nonzero evaluations of `netSimpleRootSlope` on the ground producers. -/
theorem netSimpleRootSlope_ground_producers :
    netSimpleRootSlope picardSiegelLogWeight ⟨0, by decide⟩ = 2 ∧
      netSimpleRootSlope splitFourSiegelLogWeight ⟨0, by decide⟩ = 4 ∧
      netSimpleRootSlope splitFourSiegelLogWeight ⟨1, by decide⟩ = 4 ∧
      netSimpleRootSlope quasiSplitFiveSiegelLogWeight ⟨1, by decide⟩ = 4 := by
  simp only [picardSiegelLogWeight, splitFourSiegelLogWeight, quasiSplitFiveSiegelLogWeight,
    netSimpleRootSlope_canonical]
  norm_num

/-! ### 3. Weil's Simple-Root Cone Factorization and Multi-Parabolic Cone Integrability -/

/-- Simple-root power exponent `-2(k + 1)(m - (k + 1) - r) - 1` wrt `du_k` on `(c₀, ∞)`. -/
def siegelRootExponent (m r k : ℕ) : ℝ :=
  -2 * ((k : ℝ) + 1) * ((m : ℝ) - ((k : ℝ) + 1) - (r : ℝ)) - 1

/-- Definitional unfolding of `siegelRootExponent`. -/
theorem siegelRootExponent_def (m r k : ℕ) :
    siegelRootExponent m r k =
      -2 * ((k : ℝ) + 1) * ((m : ℝ) - ((k : ℝ) + 1) - (r : ℝ)) - 1 := rfl

/-- One-dimensional simple-root majorant factor `u_k ^ siegelRootExponent m r k`. -/
noncomputable def siegelRootFactor (m r k : ℕ) (u : ℝ) : ℝ := u ^ siegelRootExponent m r k

/-- Definitional unfolding of `siegelRootFactor`. -/
theorem siegelRootFactor_def (m r k : ℕ) (u : ℝ) :
    siegelRootFactor m r k u = u ^ siegelRootExponent m r k := rfl

/-- Strict positivity of `siegelRootFactor m r k u` for `0 < u`. -/
theorem siegelRootFactor_pos (m r k : ℕ) {u : ℝ} (hu : 0 < u) :
    0 < siegelRootFactor m r k u := by
  rw [siegelRootFactor_def]
  exact Real.rpow_pos_of_pos hu _

/-- Nonnegativity of `siegelRootFactor m r k u` for `0 ≤ u`. -/
theorem siegelRootFactor_nonneg (m r k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ siegelRootFactor m r k u := by
  rw [siegelRootFactor_def]
  exact Real.rpow_nonneg hu _

/-- Continuity of `siegelRootFactor m r k` on `(0, ∞)`. -/
theorem continuousOn_siegelRootFactor (m r k : ℕ) :
    ContinuousOn (siegelRootFactor m r k) (Set.Ioi 0) := fun u hu =>
  (Real.continuousAt_rpow_const u (siegelRootExponent m r k)
    (Or.inl (ne_of_gt hu))).continuousWithinAt

/-- `siegelRootExponent m r k < -1` holds if and only if `(k + 1) + r < m`. -/
theorem siegelRootExponent_lt_neg_one_iff (m r k : ℕ) :
    siegelRootExponent m r k < -1 ↔ (k + 1) + r < m := by
  rw [siegelRootExponent_def]
  have hk_pos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  constructor
  · intro hlt
    have hprod : 0 < 2 * ((k : ℝ) + 1) * ((m : ℝ) - ((k : ℝ) + 1) - (r : ℝ)) := by linarith
    have hdiff : 0 < (m : ℝ) - ((k : ℝ) + 1) - (r : ℝ) :=
      pos_of_mul_pos_right hprod (le_of_lt hk_pos)
    have hreal : ((k : ℝ) + 1) + (r : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast hreal
  · intro hlt
    have hreal : ((k : ℝ) + 1) + (r : ℝ) < (m : ℝ) := by exact_mod_cast hlt
    have hdiff : 0 < (m : ℝ) - ((k : ℝ) + 1) - (r : ℝ) := by linarith
    have hprod : 0 < 2 * ((k : ℝ) + 1) * ((m : ℝ) - ((k : ℝ) + 1) - (r : ℝ)) :=
      mul_pos hk_pos hdiff
    linarith

/-- Integrability criterion for `siegelRootFactor m r k` on `(c₀, ∞)` (`0 < c₀`). -/
theorem integrableOn_siegelRootFactor_iff (m r k : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    IntegrableOn (siegelRootFactor m r k) (Set.Ioi c₀) volume ↔ (k + 1) + r < m := by
  rw [show siegelRootFactor m r k = fun u : ℝ => u ^ siegelRootExponent m r k from rfl]
  rw [integrableOn_Ioi_rpow_iff hc₀]
  exact siegelRootExponent_lt_neg_one_iff m r k

/-- Exact closed-form integral of `siegelRootFactor m r k` on `(c₀, ∞)` for `(k + 1) + r < m`. -/
theorem integral_siegelRootFactor_eq {m r k : ℕ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hk : (k + 1) + r < m) :
    (∫ u in Set.Ioi c₀, siegelRootFactor m r k u) =
      c₀ ^ (-2 * ((k : ℝ) + 1) * ((m : ℝ) - ((k : ℝ) + 1) - (r : ℝ))) /
        (2 * ((k : ℝ) + 1) * ((m : ℝ) - ((k : ℝ) + 1) - (r : ℝ))) := by
  have hexp : siegelRootExponent m r k < -1 := (siegelRootExponent_lt_neg_one_iff m r k).mpr hk
  rw [show siegelRootFactor m r k = fun u : ℝ => u ^ siegelRootExponent m r k from rfl]
  rw [integral_Ioi_rpow_of_lt hexp hc₀]
  have h1 : siegelRootExponent m r k + 1 =
      -2 * ((k : ℝ) + 1) * ((m : ℝ) - ((k : ℝ) + 1) - (r : ℝ)) := by
    rw [siegelRootExponent_def]
    ring
  rw [h1]
  have hden : 2 * ((k : ℝ) + 1) * ((m : ℝ) - ((k : ℝ) + 1) - (r : ℝ)) ≠ 0 := by
    have hlt : 0 < 2 * ((k : ℝ) + 1) * ((m : ℝ) - ((k : ℝ) + 1) - (r : ℝ)) := by linarith
    exact ne_of_gt hlt
  field_simp [hden]

/-- Product Lebesgue measure on the `r₀`-dimensional Siegel simple-root cone `(c₀, ∞)^{r₀}`. -/
noncomputable def siegelConeMeasure (r₀ : ℕ) (c₀ : ℝ) : Measure (Fin r₀ → ℝ) :=
  Measure.pi (fun _ : Fin r₀ => volume.restrict (Set.Ioi c₀))

/-- Sigma-finiteness of `siegelConeMeasure r₀ c₀`. -/
scoped instance instSigmaFiniteSiegelConeMeasure (r₀ : ℕ) (c₀ : ℝ) :
    SigmaFinite (siegelConeMeasure r₀ c₀) := by
  unfold siegelConeMeasure
  infer_instance

/-- Weil's `r₀`-variable mixed-parabolic majorant `∏_{k=0}^{r₀-1} siegelRootFactor m r k (u k)`. -/
noncomputable def siegelConeMajorant (m r₀ r : ℕ) (u : Fin r₀ → ℝ) : ℝ :=
  ∏ k : Fin r₀, siegelRootFactor m r k.val (u k)

/-- Definitional unfolding of `siegelConeMajorant`. -/
theorem siegelConeMajorant_def (m r₀ r : ℕ) (u : Fin r₀ → ℝ) :
    siegelConeMajorant m r₀ r u = ∏ k : Fin r₀, siegelRootFactor m r k.val (u k) := rfl

/-- Anisotropic collapse (`r₀ = 0`): on `Fin 0 → ℝ`, `siegelConeMajorant m 0 r u = 1`. -/
@[scoped simp]
theorem siegelConeMajorant_zero (m r : ℕ) (u : Fin 0 → ℝ) :
    siegelConeMajorant m 0 r u = 1 := by
  simp [siegelConeMajorant_def]

/-- Nonnegativity of `siegelConeMajorant m r₀ r u` whenever `0 ≤ u k` for all `k`. -/
theorem siegelConeMajorant_nonneg (m r₀ r : ℕ) {u : Fin r₀ → ℝ}
    (hu : ∀ k : Fin r₀, 0 ≤ u k) : 0 ≤ siegelConeMajorant m r₀ r u := by
  rw [siegelConeMajorant_def]
  exact Finset.prod_nonneg fun k _ => siegelRootFactor_nonneg m r k.val (hu k)

/-- Strict positivity of `siegelConeMajorant m r₀ r u` whenever `0 < u k` for all `k`. -/
theorem siegelConeMajorant_pos (m r₀ r : ℕ) {u : Fin r₀ → ℝ}
    (hu : ∀ k : Fin r₀, 0 < u k) : 0 < siegelConeMajorant m r₀ r u := by
  rw [siegelConeMajorant_def]
  exact Finset.prod_pos fun k _ => siegelRootFactor_pos m r k.val (hu k)

/-- Reconstruction of the `i`-th minimal-parabolic torus coordinate `t_i = ∏_{k ≥ i} u_k`. -/
noncomputable def siegelTorusCoord {r₀ : ℕ} (u : Fin r₀ → ℝ) (i : Fin r₀) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin r₀ => i ≤ k), u k

/-- Strict positivity of `siegelTorusCoord u i` whenever `0 < u k` for all `k`. -/
theorem siegelTorusCoord_pos {r₀ : ℕ} {u : Fin r₀ → ℝ}
    (hu : ∀ k : Fin r₀, 0 < u k) (i : Fin r₀) : 0 < siegelTorusCoord u i :=
  Finset.prod_pos fun k _ => hu k

/-- Auxiliary bound `1 ≤ ∏ k ∈ s, f k` for real factors satisfying `1 ≤ f k`. -/
private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ k ∈ s, 1 ≤ f k) : 1 ≤ ∏ k ∈ s, f k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k₀ s hk₀ ih =>
    rw [Finset.prod_insert hk₀]
    exact one_le_mul_of_one_le_of_one_le (hf k₀ (Finset.mem_insert_self k₀ s))
      (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))

/-- Monotonicity `t_j ≤ t_i` for `i ≤ j` when all simple-root ratios satisfy `1 ≤ u k`. -/
theorem siegelTorusCoord_anti_of_one_le {r₀ : ℕ} {u : Fin r₀ → ℝ}
    (hu : ∀ k : Fin r₀, 1 ≤ u k) {i j : Fin r₀} (hij : i ≤ j) :
    siegelTorusCoord u j ≤ siegelTorusCoord u i := by
  unfold siegelTorusCoord
  let S_j := Finset.univ.filter (fun k : Fin r₀ => j ≤ k)
  let S_i := Finset.univ.filter (fun k : Fin r₀ => i ≤ k)
  have hsub : S_j ⊆ S_i := by
    intro k hk
    simp only [S_j, S_i, Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, le_trans hij hk.2⟩
  change (∏ k ∈ S_j, u k) ≤ ∏ k ∈ S_i, u k
  rw [← Finset.prod_sdiff hsub]
  exact le_mul_of_one_le_left
    (Finset.prod_nonneg fun k _ => le_trans zero_le_one (hu k))
    (one_le_prod_real _ _ (fun k _ => hu k))

/-- Auxiliary real-power distribution over a finite product of positive reals. -/
private lemma finset_prod_rpow_pos {ι : Type*}
    (s : Finset ι) (f : ι → ℝ) (hf : ∀ k ∈ s, 0 < f k) (a : ℝ) :
    (∏ k ∈ s, f k) ^ a = ∏ k ∈ s, (f k) ^ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k₀ s hk₀ ih =>
    rw [Finset.prod_insert hk₀, Finset.prod_insert hk₀]
    have hk₀_pos : 0 ≤ f k₀ := le_of_lt (hf k₀ (Finset.mem_insert_self k₀ s))
    have hs_pos : 0 ≤ ∏ k ∈ s, f k :=
      Finset.prod_nonneg fun k hk => le_of_lt (hf k (Finset.mem_insert_of_mem hk))
    rw [Real.mul_rpow hk₀_pos hs_pos, ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))]

/-- Multi-variable Siegel cone factorization theorem (Weil 1965, Proposition 8): multiplying the
minimal-parabolic modulus density `∏_i t_i(u)^{-d_i(m)}`, the theta lattice growth factor
`∏_i t_i(u)^{2r}`, and `∏_k u_k⁻¹` produces `siegelConeMajorant m r₀ r u`. -/
theorem torusProduct_eq_siegelConeMajorant (m r₀ r : ℕ) {u : Fin r₀ → ℝ}
    (hu : ∀ k : Fin r₀, 0 < u k) :
    (∏ i : Fin r₀,
        (siegelTorusCoord u i) ^ (2 * (r : ℝ) - unitaryTorusModulusWeight m i.val)) *
      (∏ k : Fin r₀, (u k)⁻¹) = siegelConeMajorant m r₀ r u := by
  have hpow : ∀ i : Fin r₀,
      (siegelTorusCoord u i) ^ (2 * (r : ℝ) - unitaryTorusModulusWeight m i.val) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin r₀ => i ≤ k),
          (u k) ^ (2 * (r : ℝ) - unitaryTorusModulusWeight m i.val) := by
    intro i
    unfold siegelTorusCoord
    exact finset_prod_rpow_pos _ _ (fun k _ => hu k) _
  simp_rw [hpow]
  have hswap :
      (∏ i : Fin r₀, ∏ k ∈ Finset.univ.filter (fun k : Fin r₀ => i ≤ k),
        (u k) ^ (2 * (r : ℝ) - unitaryTorusModulusWeight m i.val)) =
      ∏ k : Fin r₀, ∏ i ∈ Finset.univ.filter (fun i : Fin r₀ => i ≤ k),
        (u k) ^ (2 * (r : ℝ) - unitaryTorusModulusWeight m i.val) := by
    simp_rw [Finset.prod_filter]
    rw [Finset.prod_comm]
  rw [hswap, ← Finset.prod_mul_distrib, siegelConeMajorant_def]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Real.rpow_sum_of_pos (hu k)]
  have hexp_neg :
      (∑ i ∈ Finset.univ.filter (fun i : Fin r₀ => i ≤ k),
        (2 * (r : ℝ) - unitaryTorusModulusWeight m i.val)) =
      -netSimpleRootSlope (canonicalSiegelLogWeight m r₀ r) k := by
    unfold netSimpleRootSlope canonicalSiegelLogWeight
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hexp_neg, netSimpleRootSlope_canonical, ← Real.rpow_neg_one (u k)]
  rw [← Real.rpow_add (hu k), siegelRootFactor_def, siegelRootExponent_def]
  congr 1
  ring

/-- Multi-parabolic integrability of `siegelConeMajorant m r₀ r` on `(c₀, ∞)^{r₀}` whenever
`0 < c₀` and either `r₀ = 0` or Weil's strict inequality `r + r₀ < m` holds. -/
theorem integrable_siegelConeMajorant {m r₀ r : ℕ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hweil : r₀ = 0 ∨ r + r₀ < m) :
    Integrable (siegelConeMajorant m r₀ r) (siegelConeMeasure r₀ c₀) := by
  unfold siegelConeMajorant siegelConeMeasure
  refine MeasureTheory.Integrable.fin_nat_prod fun k => ?_
  rcases hweil with hr₀ | hlt
  · exact Fin.elim0 (hr₀ ▸ k)
  · have hk : (k.val + 1) + r < m := by
      have hk_lt : k.val < r₀ := k.isLt
      omega
    exact (integrableOn_siegelRootFactor_iff m r k.val hc₀).mpr hk

/-- Exact closed-form evaluation of the `r₀`-dimensional Siegel cone integral of
`siegelConeMajorant m r₀ r` across the convergent regime `r₀ = 0 ∨ r + r₀ < m`. -/
theorem integral_siegelConeMajorant_eq {m r₀ r : ℕ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hweil : r₀ = 0 ∨ r + r₀ < m) :
    (∫ u, siegelConeMajorant m r₀ r u ∂(siegelConeMeasure r₀ c₀)) =
      ∏ k : Fin r₀,
        (c₀ ^ (-2 * ((k.val : ℝ) + 1) * ((m : ℝ) - ((k.val : ℝ) + 1) - (r : ℝ))) /
          (2 * ((k.val : ℝ) + 1) * ((m : ℝ) - ((k.val : ℝ) + 1) - (r : ℝ)))) := by
  unfold siegelConeMajorant siegelConeMeasure
  rw [MeasureTheory.integral_fin_nat_prod_eq_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rcases hweil with hr₀ | hlt
  · exact Fin.elim0 (hr₀ ▸ k)
  · have hk : (k.val + 1) + r < m := by
      have hk_lt : k.val < r₀ := k.isLt
      omega
    exact integral_siegelRootFactor_eq hc₀ hk

/-- Strict positivity of the Siegel cone integral across `r₀ = 0 ∨ r + r₀ < m` (`0 < c₀`). -/
theorem integral_siegelConeMajorant_pos {m r₀ r : ℕ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hweil : r₀ = 0 ∨ r + r₀ < m) :
    0 < ∫ u, siegelConeMajorant m r₀ r u ∂(siegelConeMeasure r₀ c₀) := by
  rw [integral_siegelConeMajorant_eq hc₀ hweil]
  refine Finset.prod_pos fun k _ => ?_
  rcases hweil with hr₀ | hlt
  · exact Fin.elim0 (hr₀ ▸ k)
  · have hk : (k.val + 1) + r < m := by
      have hk_lt : k.val < r₀ := k.isLt
      omega
    have hk_real : ((k.val : ℝ) + 1) + (r : ℝ) < (m : ℝ) := by exact_mod_cast hk
    have hnum :
        0 < c₀ ^ (-2 * ((k.val : ℝ) + 1) * ((m : ℝ) - ((k.val : ℝ) + 1) - (r : ℝ))) :=
      Real.rpow_pos_of_pos hc₀ _
    have hden : 0 < 2 * ((k.val : ℝ) + 1) * ((m : ℝ) - ((k.val : ℝ) + 1) - (r : ℝ)) :=
      mul_pos (by positivity) (by linarith)
    exact div_pos hnum hden

/-- Explicit closed-form ground evaluations on `(3, 0, 1)`, `(3, 1, 1)`, `(4, 1, 1)`, and
`(4, 2, 1)` at `c₀ = 1`. -/
theorem integral_siegelConeMajorant_ground_values :
    (∫ u, siegelConeMajorant 3 0 1 u ∂(siegelConeMeasure 0 1)) = 1 ∧
      (∫ u, siegelConeMajorant 3 1 1 u ∂(siegelConeMeasure 1 1)) = 1 / 2 ∧
      (∫ u, siegelConeMajorant 4 1 1 u ∂(siegelConeMeasure 1 1)) = 1 / 4 ∧
      (∫ u, siegelConeMajorant 4 2 1 u ∂(siegelConeMeasure 2 1)) = 1 / 16 := by
  have hc1 : (0 : ℝ) < 1 := zero_lt_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_siegelConeMajorant_eq hc1 (Or.inl rfl)]
    simp
  · rw [integral_siegelConeMajorant_eq hc1 (Or.inr (by decide)), Fin.prod_univ_one]
    norm_num
  · rw [integral_siegelConeMajorant_eq hc1 (Or.inr (by decide)), Fin.prod_univ_one]
    norm_num
  · rw [integral_siegelConeMajorant_eq hc1 (Or.inr (by decide)), Fin.prod_univ_two]
    norm_num

/-! ### 4. Global Theta Series and Unconditional Anisotropic Convergence (`r₀ = 0`) -/

/-- Abstract theta-type series `Θ_Φ(g, h) = ∑_{x ∈ Λ} Φ(g, h, x)` over an index type `Λ`. -/
noncomputable def globalThetaSeries {G Q Λ : Type*}
    (Φ : G → Q → Λ → ℂ) (g : G) (h : Q) : ℂ := ∑' x : Λ, Φ g h x

/-- Definitional unfolding of `globalThetaSeries`. -/
@[scoped simp]
theorem globalThetaSeries_def {G Q Λ : Type*} (Φ : G → Q → Λ → ℂ) (g : G) (h : Q) :
    globalThetaSeries Φ g h = ∑' x : Λ, Φ g h x := rfl

/-- Abstract Bochner integral `I(g, Φ) = ∫_{h ∈ Q} Θ_Φ(g, h) dμ(h)` of `globalThetaSeries`. -/
noncomputable def globalThetaIntegral {G Q Λ : Type*} [MeasurableSpace Q]
    (μ : Measure Q) (Φ : G → Q → Λ → ℂ) (g : G) : ℂ :=
  ∫ h, globalThetaSeries Φ g h ∂μ

/-- Definitional unfolding of `globalThetaIntegral`. -/
@[scoped simp]
theorem globalThetaIntegral_def {G Q Λ : Type*} [MeasurableSpace Q]
    (μ : Measure Q) (Φ : G → Q → Λ → ℂ) (g : G) :
    globalThetaIntegral μ Φ g = ∫ h, globalThetaSeries Φ g h ∂μ := rfl

/-- Pointwise absolute summability and norm estimate for `globalThetaSeries Φ g h`. -/
theorem summable_and_norm_le_globalThetaSeries {G Q Λ : Type*}
    {Φ : G → Q → Λ → ℂ} {b : Λ → ℝ} {g : G} {h : Q}
    (hb : Summable b) (hbound : ∀ x : Λ, ‖Φ g h x‖ ≤ b x) :
    Summable (fun x : Λ => Φ g h x) ∧ ‖globalThetaSeries Φ g h‖ ≤ ∑' x : Λ, b x := by
  have hsum_norm : Summable (fun x : Λ => ‖Φ g h x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hb
  refine ⟨hsum_norm.of_norm, ?_⟩
  rw [globalThetaSeries_def]
  exact le_trans (norm_tsum_le_tsum_norm hsum_norm) (Summable.tsum_le_tsum hbound hsum_norm hb)

/-- Locally uniform convergence (`TendstoUniformlyOn`) of finite lattice partial sums. -/
theorem tendstoUniformlyOn_globalThetaSeries {G Q Λ : Type*}
    {Φ : G → Q → Λ → ℂ} {b : Λ → ℝ} {S : Set (G × Q)}
    (hb : Summable b) (hbound : ∀ x : Λ, ∀ p ∈ S, ‖Φ p.1 p.2 x‖ ≤ b x) :
    TendstoUniformlyOn
      (fun (F : Finset Λ) (p : G × Q) => ∑ x ∈ F, Φ p.1 p.2 x)
      (fun p : G × Q => globalThetaSeries Φ p.1 p.2) atTop S :=
  tendstoUniformlyOn_tsum hb hbound

/-- General Fubini--Tonelli interchange lemma for a global theta series dominated pointwise by a
product `b x * M h` of a summable lattice weight `b` and a Bochner-integrable majorant `M`. -/
theorem globalThetaIntegral_fubini_of_majorant {G Q Λ : Type*}
    [MeasurableSpace Q] [Countable Λ] (μ : Measure Q)
    {Φ : G → Q → Λ → ℂ} {b : Λ → ℝ} {M : Q → ℝ} {g : G}
    (hb : Summable b) (hM_int : Integrable M μ)
    (hmeas : ∀ x : Λ, AEStronglyMeasurable (fun h : Q => Φ g h x) μ)
    (hbound : ∀ x : Λ, ∀ h : Q, ‖Φ g h x‖ ≤ b x * M h) :
    (∀ x : Λ, Integrable (fun h : Q => Φ g h x) μ) ∧
      Summable (fun x : Λ => ∫ h : Q, ‖Φ g h x‖ ∂μ) ∧
      Integrable (globalThetaSeries Φ g) μ ∧
      HasSum (fun x : Λ => ∫ h : Q, Φ g h x ∂μ) (globalThetaIntegral μ Φ g) ∧
      globalThetaIntegral μ Φ g = ∑' x : Λ, ∫ h : Q, Φ g h x ∂μ := by
  have hint_term : ∀ x : Λ, Integrable (fun h : Q => Φ g h x) μ := fun x =>
    (hM_int.const_mul (b x)).mono' (hmeas x) (Filter.Eventually.of_forall (fun h => hbound x h))
  have hsum_int_norm : Summable (fun x : Λ => ∫ h : Q, ‖Φ g h x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le
      (fun x => integral_nonneg (fun _ => norm_nonneg _)) ?_ (hb.mul_right (∫ h : Q, M h ∂μ))
    intro x
    calc
      (∫ h : Q, ‖Φ g h x‖ ∂μ) ≤ ∫ h : Q, b x * M h ∂μ :=
        integral_mono (hint_term x).norm (hM_int.const_mul (b x)) (fun h => hbound x h)
      _ = b x * ∫ h : Q, M h ∂μ := integral_const_mul (b x) M
  have hint_series : Integrable (globalThetaSeries Φ g) μ := by
    have hsum_pt : ∀ h : Q, Summable (fun x : Λ => ‖Φ g h x‖) := fun h =>
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun x => hbound x h) (hb.mul_right (M h))
    have hseries_meas : AEStronglyMeasurable (globalThetaSeries Φ g) μ := by
      unfold globalThetaSeries
      exact aestronglyMeasurable_iff_aemeasurable.mpr
        (AEMeasurable.tsum (fun x => (hmeas x).aemeasurable))
    refine ((hM_int.const_mul (∑' x : Λ, b x))).mono' hseries_meas ?_
    refine Filter.Eventually.of_forall fun h => ?_
    calc
      ‖globalThetaSeries Φ g h‖ ≤ ∑' x : Λ, ‖Φ g h x‖ := norm_tsum_le_tsum_norm (hsum_pt h)
      _ ≤ ∑' x : Λ, b x * M h :=
        Summable.tsum_le_tsum (fun x => hbound x h) (hsum_pt h) (hb.mul_right (M h))
      _ = (∑' x : Λ, b x) * M h := tsum_mul_right
  have hhasSum : HasSum (fun x : Λ => ∫ h : Q, Φ g h x ∂μ) (globalThetaIntegral μ Φ g) := by
    rw [globalThetaIntegral_def]
    exact hasSum_integral_of_summable_integral_norm hint_term hsum_int_norm
  exact ⟨hint_term, hsum_int_norm, hint_series, hhasSum, hhasSum.tsum_eq.symm⟩

/-- Unconditional Fubini–Tonelli interchange for `globalThetaIntegral` on a finite measure space
`[IsFiniteMeasure μ]`, modeling the anisotropic (`r₀ = 0`) compact-quotient regime. -/
theorem anisotropic_globalThetaIntegral_eq_tsum {G Q Λ : Type*}
    [MeasurableSpace Q] [Countable Λ] (μ : Measure Q) [IsFiniteMeasure μ]
    {Φ : G → Q → Λ → ℂ} {b : Λ → ℝ} {g : G} (hb : Summable b)
    (hmeas : ∀ x : Λ, AEStronglyMeasurable (fun h : Q => Φ g h x) μ)
    (hbound : ∀ x : Λ, ∀ h : Q, ‖Φ g h x‖ ≤ b x) :
    Integrable (globalThetaSeries Φ g) μ ∧
      Summable (fun x : Λ => ∫ h : Q, ‖Φ g h x‖ ∂μ) ∧
      HasSum (fun x : Λ => ∫ h : Q, Φ g h x ∂μ) (globalThetaIntegral μ Φ g) ∧
      globalThetaIntegral μ Φ g = ∑' x : Λ, ∫ h : Q, Φ g h x ∂μ := by
  have hbound1 : ∀ x : Λ, ∀ h : Q, ‖Φ g h x‖ ≤ |b x| * (1 : ℝ) := by
    intro x h
    rw [mul_one]
    exact le_trans (hbound x h) (le_abs_self (b x))
  rcases globalThetaIntegral_fubini_of_majorant μ hb.abs (integrable_const (1 : ℝ)) hmeas hbound1
    with ⟨_, hsum, hint, hhas, heq⟩
  exact ⟨hint, hsum, hhas, heq⟩

/-- Uniform convergence (`TendstoUniformlyOn`) of integrated orbital partial sums over a compact
anisotropic quotient `[IsFiniteMeasure μ]`. -/
theorem tendstoUniformlyOn_anisotropic_theta {G Q Λ : Type*}
    [MeasurableSpace Q] [Countable Λ] (μ : Measure Q) [IsFiniteMeasure μ]
    {Φ : G → Q → Λ → ℂ} {b : Λ → ℝ} {S : Set G} (hb : Summable b)
    (hmeas : ∀ g ∈ S, ∀ x : Λ, AEStronglyMeasurable (fun h : Q => Φ g h x) μ)
    (hbound : ∀ x : Λ, ∀ g ∈ S, ∀ h : Q, ‖Φ g h x‖ ≤ b x) :
    TendstoUniformlyOn
      (fun (F : Finset Λ) (g : G) => ∑ x ∈ F, ∫ h : Q, Φ g h x ∂μ)
      (globalThetaIntegral μ Φ) atTop S := by
  have hmaj : Summable (fun x : Λ => b x * μ.real Set.univ) := hb.mul_right (μ.real Set.univ)
  have hunif :
      TendstoUniformlyOn
        (fun (F : Finset Λ) (g : G) => ∑ x ∈ F, ∫ h : Q, Φ g h x ∂μ)
        (fun g : G => ∑' x : Λ, ∫ h : Q, Φ g h x ∂μ) atTop S := by
    refine tendstoUniformlyOn_tsum hmaj fun x g hg => ?_
    calc
      ‖∫ h : Q, Φ g h x ∂μ‖ ≤ ∫ h : Q, ‖Φ g h x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Q, b x ∂μ := by
        refine integral_mono ?_ (integrable_const (b x)) (fun h => hbound x g hg h)
        exact ((integrable_const (b x)).mono' (hmeas g hg x)
          (Filter.Eventually.of_forall (fun h => hbound x g hg h))).norm
      _ = b x * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  refine hunif.congr_right fun g hg => ?_
  exact (anisotropic_globalThetaIntegral_eq_tsum μ hb (hmeas g hg)
    (fun x h => hbound x g hg h)).2.2.2.symm

/-! ### 5. Isotropic Weil Convergent Range (`m - r₀ > r`) and Siegel-Domain Fubini Interchange -/

/-- Product measure on a global Siegel fundamental domain `(c₀, ∞)^{r₀} × K`. -/
noncomputable def siegelDomainMeasure (r₀ : ℕ) (c₀ : ℝ)
    {K : Type*} [MeasurableSpace K] (μ_K : Measure K) : Measure ((Fin r₀ → ℝ) × K) :=
  (siegelConeMeasure r₀ c₀).prod μ_K

/-- Definitional unfolding of `siegelDomainMeasure`. -/
@[scoped simp]
theorem siegelDomainMeasure_def (r₀ : ℕ) (c₀ : ℝ)
    {K : Type*} [MeasurableSpace K] (μ_K : Measure K) :
    siegelDomainMeasure r₀ c₀ μ_K = (siegelConeMeasure r₀ c₀).prod μ_K := rfl

/-- Pure numerical envelope constants governing a Schwartz--Bruhat majorant on a Siegel domain. -/
structure HermitianSiegelMajorant where
  /-- Uniform Schwartz seminorm amplitude `C_φ > 0`. -/
  schwartzScale : ℝ
  /-- Upper bound on the compact unipotent-anisotropic-compact fiber volume. -/
  compactVolBound : ℝ
  /-- Exponential or polynomial lattice decay parameter `α > 0`. -/
  latticeDecayRate : ℝ
  /-- Lower Siegel simple-root cutoff `c₀ > 0`. -/
  cuspThreshold : ℝ

/-- Extensionality for `HermitianSiegelMajorant`. -/
@[scoped ext]
theorem HermitianSiegelMajorant.ext {M₁ M₂ : HermitianSiegelMajorant}
    (hs : M₁.schwartzScale = M₂.schwartzScale) (hv : M₁.compactVolBound = M₂.compactVolBound)
    (hl : M₁.latticeDecayRate = M₂.latticeDecayRate) (hc : M₁.cuspThreshold = M₂.cuspThreshold) :
    M₁ = M₂ := by
  rcases M₁ with ⟨_, _, _, _⟩
  rcases M₂ with ⟨_, _, _, _⟩
  simp only [HermitianSiegelMajorant.mk.injEq] at hs hv hl hc ⊢
  exact ⟨hs, hv, hl, hc⟩

/-- Ground `HermitianSiegelMajorant` producer for Picard `U(2, 1)` Gaussian test functions. -/
def picardHermitianMajorant : HermitianSiegelMajorant := ⟨2, 1, 1, 1⟩

/-- Ground `HermitianSiegelMajorant` producer for Lorentzian `U(3, 1)` Schwartz test functions. -/
def lorentzHermitianMajorant : HermitianSiegelMajorant := ⟨3, 2, 3, 1⟩

/-- Ground `HermitianSiegelMajorant` producer for quasi-split `U(2, 2)` Schwartz test functions. -/
def splitFourHermitianMajorant : HermitianSiegelMajorant := ⟨4, 3, 2, 2⟩

/-- Simp evaluation of `picardHermitianMajorant` fields. -/
@[scoped simp]
theorem picardHermitianMajorant_fields :
    picardHermitianMajorant.schwartzScale = 2 ∧ picardHermitianMajorant.compactVolBound = 1 ∧
      picardHermitianMajorant.latticeDecayRate = 1 ∧ picardHermitianMajorant.cuspThreshold = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Positivity predicate requiring all four majorant parameters of `HermitianSiegelMajorant`
to be strictly positive. -/
def IsAdmissibleSiegelMajorant (M : HermitianSiegelMajorant) : Prop :=
  0 < M.schwartzScale ∧ 0 < M.compactVolBound ∧ 0 < M.latticeDecayRate ∧ 0 < M.cuspThreshold

/-- Ground instantiation: `picardHermitianMajorant` satisfies `IsAdmissibleSiegelMajorant`. -/
theorem isAdmissibleSiegelMajorant_picard :
    IsAdmissibleSiegelMajorant picardHermitianMajorant := by
  simp only [IsAdmissibleSiegelMajorant, picardHermitianMajorant]
  norm_num

/-- Ground instantiation: `lorentzHermitianMajorant` satisfies `IsAdmissibleSiegelMajorant`. -/
theorem isAdmissibleSiegelMajorant_lorentz :
    IsAdmissibleSiegelMajorant lorentzHermitianMajorant := by
  simp only [IsAdmissibleSiegelMajorant, lorentzHermitianMajorant]
  norm_num

/-- Ground instantiation: `splitFourHermitianMajorant` satisfies `IsAdmissibleSiegelMajorant`. -/
theorem isAdmissibleSiegelMajorant_splitFour :
    IsAdmissibleSiegelMajorant splitFourHermitianMajorant := by
  simp only [IsAdmissibleSiegelMajorant, splitFourHermitianMajorant]
  norm_num

/-- Effective scalar amplitude `schwartzScale * compactVolBound * (1 + latticeDecayRate)`. -/
noncomputable def majorantAmplitude (M : HermitianSiegelMajorant) : ℝ :=
  M.schwartzScale * M.compactVolBound * (1 + M.latticeDecayRate)

/-- Strict positivity of `majorantAmplitude M` for admissible `M`. -/
theorem majorantAmplitude_pos {M : HermitianSiegelMajorant}
    (hM : IsAdmissibleSiegelMajorant M) : 0 < majorantAmplitude M := by
  rcases hM with ⟨hs, hv, hl, _⟩
  unfold majorantAmplitude
  positivity

/-- Siegel-domain majorant `(u, κ) ↦ majorantAmplitude M * siegelConeMajorant m r₀ r u`. -/
noncomputable def siegelDomainEnvelope (M : HermitianSiegelMajorant)
    (m r₀ r : ℕ) {K : Type*} (p : (Fin r₀ → ℝ) × K) : ℝ :=
  majorantAmplitude M * siegelConeMajorant m r₀ r p.1

/-- Integrability and exact product evaluation of `siegelDomainEnvelope`. -/
theorem integrable_and_integral_siegelEnvelope
    {M : HermitianSiegelMajorant} {m r₀ r : ℕ}
    {K : Type*} [MeasurableSpace K] (μ_K : Measure K) [IsFiniteMeasure μ_K]
    (hM : IsAdmissibleSiegelMajorant M) (hweil : r₀ = 0 ∨ r + r₀ < m) :
    Integrable (siegelDomainEnvelope M m r₀ r)
        (siegelDomainMeasure r₀ M.cuspThreshold μ_K) ∧
      (∫ p, siegelDomainEnvelope M m r₀ r p ∂(siegelDomainMeasure r₀ M.cuspThreshold μ_K)) =
        μ_K.real Set.univ * majorantAmplitude M *
          ∫ u, siegelConeMajorant m r₀ r u ∂(siegelConeMeasure r₀ M.cuspThreshold) := by
  have hc₀ : 0 < M.cuspThreshold := hM.2.2.2
  have hscaled :
      Integrable (fun u : Fin r₀ → ℝ => majorantAmplitude M * siegelConeMajorant m r₀ r u)
        (siegelConeMeasure r₀ M.cuspThreshold) :=
    (integrable_siegelConeMajorant hc₀ hweil).const_mul (majorantAmplitude M)
  refine ⟨hscaled.comp_fst μ_K, ?_⟩
  unfold siegelDomainEnvelope siegelDomainMeasure
  rw [integral_fun_fst (fun u => majorantAmplitude M * siegelConeMajorant m r₀ r u)]
  rw [integral_const_mul, smul_eq_mul]
  ring

/-- Almost-everywhere coordinate lower bound `c₀ < u k` under `siegelConeMeasure r₀ c₀`. -/
private lemma ae_gt_siegelConeMeasure (r₀ : ℕ) (c₀ : ℝ) :
    ∀ᵐ u ∂(siegelConeMeasure r₀ c₀), ∀ k : Fin r₀, c₀ < u k := by
  induction r₀ with
  | zero => exact Filter.Eventually.of_forall (fun _ k => Fin.elim0 k)
  | succ n ih =>
    let μ₁ : Measure ℝ := volume.restrict (Set.Ioi c₀)
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ₁) 0
    have hae_fst : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂(μ₁.prod (siegelConeMeasure n c₀)), c₀ < p.1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioi)
    have hae_snd :
        ∀ᵐ p : ℝ × (Fin n → ℝ) ∂(μ₁.prod (siegelConeMeasure n c₀)),
          ∀ j : Fin n, c₀ < p.2 j :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd ih
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hae_pair :
        ∀ᵐ p : ℝ × (Fin n → ℝ) ∂(μ₁.prod (siegelConeMeasure n c₀)),
          ∀ k : Fin (n + 1), c₀ < e.symm p k := by
      filter_upwards [hae_fst, hae_snd] with p hp1 hp2 k
      refine Fin.cases ?_ ?_ k
      · simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using hp1
      · intro j
        simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using hp2 j
    have hae_pull :
        ∀ᵐ u : Fin (n + 1) → ℝ ∂(siegelConeMeasure (n + 1) c₀),
          ∀ k : Fin (n + 1), c₀ < e.symm (e u) k :=
      hmp.quasiMeasurePreserving.ae hae_pair
    filter_upwards [hae_pull] with u hu k
    simpa [MeasurableEquiv.symm_apply_apply] using hu k

/-- Absolute convergence and Fubini–Tonelli interchange on a product Siegel domain
`(c₀, ∞)^{r₀} × K` under `IsWeilThresholdSignature S` (`r₀ = 0` or `r + r₀ < m`), modeling
Weil's convergence threshold (Weil 1965, Proposition 8 and Theorem 1; Kudla 2008, Section 2):
any series majorized by `b x * siegelConeMajorant` is Bochner-integrable and commutes with
summation over `Λ`. -/
theorem weil_hermitian_theta_fubini {G K Λ : Type*}
    [MeasurableSpace K] [Countable Λ] (μ_K : Measure K) [IsFiniteMeasure μ_K]
    {S : HermitianWittSignature} (hS : IsWeilThresholdSignature S)
    {Φ : G → ((Fin S.wittIndex → ℝ) × K) → Λ → ℂ} {b : Λ → ℝ} {g : G} (hb : Summable b)
    (hmeas : ∀ x : Λ,
      AEStronglyMeasurable (fun p : (Fin S.wittIndex → ℝ) × K => Φ g p x)
        (siegelDomainMeasure S.wittIndex S.cuspFloor μ_K))
    (hbound : ∀ x : Λ, ∀ p : (Fin S.wittIndex → ℝ) × K,
      (∀ k : Fin S.wittIndex, S.cuspFloor < p.1 k) →
        ‖Φ g p x‖ ≤ b x * siegelConeMajorant S.ambientDim S.wittIndex S.targetRank p.1) :
    (∀ x : Λ, Integrable (fun p => Φ g p x)
        (siegelDomainMeasure S.wittIndex S.cuspFloor μ_K)) ∧
      Summable (fun x : Λ =>
        ∫ p, ‖Φ g p x‖ ∂(siegelDomainMeasure S.wittIndex S.cuspFloor μ_K)) ∧
      Integrable (globalThetaSeries Φ g)
        (siegelDomainMeasure S.wittIndex S.cuspFloor μ_K) ∧
      HasSum
        (fun x : Λ => ∫ p, Φ g p x ∂(siegelDomainMeasure S.wittIndex S.cuspFloor μ_K))
        (globalThetaIntegral (siegelDomainMeasure S.wittIndex S.cuspFloor μ_K) Φ g) ∧
      globalThetaIntegral (siegelDomainMeasure S.wittIndex S.cuspFloor μ_K) Φ g =
        ∑' x : Λ, ∫ p, Φ g p x ∂(siegelDomainMeasure S.wittIndex S.cuspFloor μ_K) := by
  rcases hS with ⟨_, _, _, hc₀, hweil⟩
  let μ_dom := siegelDomainMeasure S.wittIndex S.cuspFloor μ_K
  have hae_dom : ∀ᵐ p ∂μ_dom, ∀ k : Fin S.wittIndex, S.cuspFloor < p.1 k :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_gt_siegelConeMeasure S.wittIndex S.cuspFloor)
  let M : ((Fin S.wittIndex → ℝ) × K) → ℝ := fun p =>
    if ∀ k : Fin S.wittIndex, S.cuspFloor < p.1 k then
      siegelConeMajorant S.ambientDim S.wittIndex S.targetRank p.1
    else 0
  have hM_ae : M =ᶠ[ae μ_dom]
      fun p => siegelConeMajorant S.ambientDim S.wittIndex S.targetRank p.1 := by
    filter_upwards [hae_dom] with p hp
    simp [M, hp]
  have hM_int : Integrable M μ_dom :=
    ((integrable_siegelConeMajorant hc₀ hweil).comp_fst μ_K).congr hM_ae.symm
  let Φ' : G → ((Fin S.wittIndex → ℝ) × K) → Λ → ℂ := fun g' p x =>
    if ∀ k : Fin S.wittIndex, S.cuspFloor < p.1 k then Φ g' p x else 0
  have hΦ'_ae : ∀ x : Λ, (fun p => Φ' g p x) =ᶠ[ae μ_dom] (fun p => Φ g p x) := by
    intro x
    filter_upwards [hae_dom] with p hp
    simp [Φ', hp]
  have hmeas' : ∀ x : Λ, AEStronglyMeasurable (fun p => Φ' g p x) μ_dom :=
    fun x => (hmeas x).congr (hΦ'_ae x).symm
  have hbound' : ∀ x : Λ, ∀ p, ‖Φ' g p x‖ ≤ |b x| * M p := by
    intro x p
    dsimp only [Φ', M]
    split_ifs with hp
    · exact le_trans (hbound x p hp)
        (mul_le_mul_of_nonneg_right (le_abs_self (b x))
          (siegelConeMajorant_nonneg _ _ _ (fun k => le_of_lt (lt_trans hc₀ (hp k)))))
    · simp
  rcases globalThetaIntegral_fubini_of_majorant μ_dom hb.abs hM_int hmeas' hbound'
    with ⟨hint', hsum', hint_ser', hhas', _⟩
  have hint : ∀ x : Λ, Integrable (fun p => Φ g p x) μ_dom :=
    fun x => (hint' x).congr (hΦ'_ae x)
  have hnorm_eq : (fun x : Λ => ∫ p, ‖Φ' g p x‖ ∂μ_dom) =
      (fun x : Λ => ∫ p, ‖Φ g p x‖ ∂μ_dom) := by
    ext x
    refine integral_congr_ae ?_
    filter_upwards [hΦ'_ae x] with p hp
    rw [hp]
  have hsum : Summable (fun x : Λ => ∫ p, ‖Φ g p x‖ ∂μ_dom) := hnorm_eq ▸ hsum'
  have hser_ae : globalThetaSeries Φ' g =ᶠ[ae μ_dom] globalThetaSeries Φ g := by
    filter_upwards [hae_dom] with p hp
    simp [globalThetaSeries, Φ', hp]
  have hint_ser : Integrable (globalThetaSeries Φ g) μ_dom := hint_ser'.congr hser_ae
  have hint_eq : (fun x : Λ => ∫ p, Φ' g p x ∂μ_dom) =
      (fun x : Λ => ∫ p, Φ g p x ∂μ_dom) :=
    funext fun x => integral_congr_ae (hΦ'_ae x)
  have hglob_eq : globalThetaIntegral μ_dom Φ' g = globalThetaIntegral μ_dom Φ g :=
    integral_congr_ae hser_ae
  have hhas : HasSum (fun x : Λ => ∫ p, Φ g p x ∂μ_dom) (globalThetaIntegral μ_dom Φ g) := by
    rw [← hint_eq, ← hglob_eq]
    exact hhas'
  exact ⟨hint, hsum, hint_ser, hhas, hhas.tsum_eq.symm⟩

/-- Locally uniform convergence (`TendstoUniformlyOn`) of integrated orbital partial sums across
`U ⊆ G` under `IsWeilThresholdSignature S`. -/
theorem tendstoUniformlyOn_weil_thetaIntegral {G K Λ : Type*}
    [MeasurableSpace K] [Countable Λ] (μ_K : Measure K) [IsFiniteMeasure μ_K]
    {S : HermitianWittSignature} (hS : IsWeilThresholdSignature S)
    {Φ : G → ((Fin S.wittIndex → ℝ) × K) → Λ → ℂ} {b : Λ → ℝ} {U : Set G} (hb : Summable b)
    (hmeas : ∀ g ∈ U, ∀ x : Λ,
      AEStronglyMeasurable (fun p : (Fin S.wittIndex → ℝ) × K => Φ g p x)
        (siegelDomainMeasure S.wittIndex S.cuspFloor μ_K))
    (hbound : ∀ x : Λ, ∀ g ∈ U, ∀ p : (Fin S.wittIndex → ℝ) × K,
      (∀ k : Fin S.wittIndex, S.cuspFloor < p.1 k) →
        ‖Φ g p x‖ ≤ b x * siegelConeMajorant S.ambientDim S.wittIndex S.targetRank p.1) :
    TendstoUniformlyOn
      (fun (F : Finset Λ) (g : G) =>
        ∑ x ∈ F, ∫ p, Φ g p x ∂(siegelDomainMeasure S.wittIndex S.cuspFloor μ_K))
      (globalThetaIntegral (siegelDomainMeasure S.wittIndex S.cuspFloor μ_K) Φ) atTop U := by
  have hc₀ : 0 < S.cuspFloor := hS.2.2.2.1
  have hweil : S.wittIndex = 0 ∨ S.targetRank + S.wittIndex < S.ambientDim := hS.2.2.2.2
  let μ_dom := siegelDomainMeasure S.wittIndex S.cuspFloor μ_K
  let C_cone : ℝ :=
    μ_K.real Set.univ *
      ∫ u, siegelConeMajorant S.ambientDim S.wittIndex S.targetRank u
        ∂(siegelConeMeasure S.wittIndex S.cuspFloor)
  have hae_dom : ∀ᵐ p ∂μ_dom, ∀ k : Fin S.wittIndex, S.cuspFloor < p.1 k :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_gt_siegelConeMeasure S.wittIndex S.cuspFloor)
  have hcone_int :
      Integrable
        (fun p : (Fin S.wittIndex → ℝ) × K =>
          siegelConeMajorant S.ambientDim S.wittIndex S.targetRank p.1) μ_dom :=
    (integrable_siegelConeMajorant hc₀ hweil).comp_fst μ_K
  have hunif :
      TendstoUniformlyOn
        (fun (F : Finset Λ) (g : G) => ∑ x ∈ F, ∫ p, Φ g p x ∂μ_dom)
        (fun g : G => ∑' x : Λ, ∫ p, Φ g p x ∂μ_dom) atTop U := by
    refine tendstoUniformlyOn_tsum (hb.mul_right C_cone) fun x g hg => ?_
    have hfub := weil_hermitian_theta_fubini μ_K hS hb (hmeas g hg)
      (fun y p hp => hbound y g hg p hp)
    calc
      ‖∫ p, Φ g p x ∂μ_dom‖ ≤ ∫ p, ‖Φ g p x‖ ∂μ_dom := norm_integral_le_integral_norm _
      _ ≤ ∫ p, b x * siegelConeMajorant S.ambientDim S.wittIndex S.targetRank p.1 ∂μ_dom := by
        refine integral_mono_ae (hfub.1 x).norm (hcone_int.const_mul (b x)) ?_
        filter_upwards [hae_dom] with p hp
        exact hbound x g hg p hp
      _ = b x * C_cone := by
        unfold μ_dom siegelDomainMeasure C_cone
        rw [integral_fun_fst
          (fun u => b x * siegelConeMajorant S.ambientDim S.wittIndex S.targetRank u)]
        rw [integral_const_mul, smul_eq_mul]
        ring
  refine hunif.congr_right fun g hg => ?_
  exact (weil_hermitian_theta_fubini μ_K hS hb (hmeas g hg)
    (fun x p hp => hbound x g hg p hp)).2.2.2.2.symm

/-- Specialization of Weil's global Hermitian Fubini theorem to `IsUnitaryConvergentRange m r`
(`m ≥ 3`, `r ≥ 1`, `m > 2r`), uniform across every Witt index `r₀` (`2 * r₀ ≤ m`). -/
theorem weil_unitary_convergent_range_fubini {G K Λ : Type*}
    [MeasurableSpace K] [Countable Λ] (μ_K : Measure K) [IsFiniteMeasure μ_K]
    {m r₀ r : ℕ} {c₀ : ℝ}
    (hconv : IsUnitaryConvergentRange m r) (hwitt : 2 * r₀ ≤ m) (hc₀ : 0 < c₀)
    {Φ : G → ((Fin r₀ → ℝ) × K) → Λ → ℂ} {b : Λ → ℝ} {g : G} (hb : Summable b)
    (hmeas : ∀ x : Λ,
      AEStronglyMeasurable (fun p : (Fin r₀ → ℝ) × K => Φ g p x)
        (siegelDomainMeasure r₀ c₀ μ_K))
    (hbound : ∀ x : Λ, ∀ p : (Fin r₀ → ℝ) × K,
      (∀ k : Fin r₀, c₀ < p.1 k) → ‖Φ g p x‖ ≤ b x * siegelConeMajorant m r₀ r p.1) :
    Integrable (globalThetaSeries Φ g) (siegelDomainMeasure r₀ c₀ μ_K) ∧
      globalThetaIntegral (siegelDomainMeasure r₀ c₀ μ_K) Φ g =
        ∑' x : Λ, ∫ p, Φ g p x ∂(siegelDomainMeasure r₀ c₀ μ_K) := by
  have hS : IsWeilThresholdSignature ⟨m, r₀, r, c₀⟩ :=
    hconv.isWeilThreshold hwitt hc₀
  have hfub := weil_hermitian_theta_fubini (S := ⟨m, r₀, r, c₀⟩) μ_K hS hb hmeas hbound
  exact ⟨hfub.2.2.1, hfub.2.2.2.2⟩

/-! ### 6. Boundary Divergence and Sharpness Counterexamples (`r₀ ≥ 1`, `m - r₀ ≤ r`) -/

/-- Divergence of the `(k + 1)`-st simple-root cusp integral whenever `m ≤ (k + 1) + r`. -/
theorem not_integrableOn_siegelRootFactor_of_le {m r k : ℕ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hle : m ≤ (k + 1) + r) :
    ¬ IntegrableOn (siegelRootFactor m r k) (Set.Ioi c₀) volume := by
  rw [integrableOn_siegelRootFactor_iff m r k hc₀]
  omega

/-- Simultaneous integrability across all `r₀` simple-root rays iff `r₀ = 0 ∨ r + r₀ < m`. -/
theorem forall_integrableOn_siegelRootFactor_iff (m r₀ r : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    (∀ k : Fin r₀, IntegrableOn (siegelRootFactor m r k.val) (Set.Ioi c₀) volume) ↔
      (r₀ = 0 ∨ r + r₀ < m) := by
  constructor
  · intro hall
    by_cases hr₀ : r₀ = 0
    · exact Or.inl hr₀
    · right
      have hpos : 0 < r₀ := Nat.pos_of_ne_zero hr₀
      let k_last : Fin r₀ := ⟨r₀ - 1, Nat.sub_lt hpos zero_lt_one⟩
      have hlast := (integrableOn_siegelRootFactor_iff m r k_last.val hc₀).mp (hall k_last)
      have hval : k_last.val + 1 = r₀ := Nat.sub_add_cancel hpos
      omega
  · intro hweil k
    rcases hweil with hr₀ | hlt
    · exact Fin.elim0 (hr₀ ▸ k)
    · have hk : (k.val + 1) + r < m := by
        have hk_lt : k.val < r₀ := k.isLt
        omega
      exact (integrableOn_siegelRootFactor_iff m r k.val hc₀).mpr hk

/-- Witness extraction from an almost-everywhere property on a nonzero measure space. -/
private lemma exists_of_ae_ne_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ ≠ 0) {P : α → Prop} (hP : ∀ᵐ a ∂μ, P a) : ∃ a : α, P a := by
  by_contra hnone
  apply hμ
  rw [← Measure.measure_univ_eq_zero]
  have hfalse : ∀ᵐ a ∂μ, False := by
    filter_upwards [hP] with a ha
    exact hnone ⟨a, ha⟩
  simpa [ae_iff] using hfalse

/-- Every `siegelConeMeasure n c₀` is nonzero (`siegelConeMeasure n c₀ ≠ 0`). -/
private lemma siegelConeMeasure_ne_zero (n : ℕ) (c₀ : ℝ) : siegelConeMeasure n c₀ ≠ 0 := by
  intro hzero
  have huniv : siegelConeMeasure n c₀ Set.univ = 0 := by simp [hzero]
  unfold siegelConeMeasure at huniv
  rw [Measure.pi_univ] at huniv
  have hray : (volume.restrict (Set.Ioi c₀)) Set.univ = ⊤ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioi]
  simp only [hray, Finset.prod_const] at huniv
  exact pow_ne_zero _ ENNReal.top_ne_zero huniv

/-- Auxiliary product-measure non-integrability lemma on `siegelConeMeasure n c₀`. -/
private lemma not_integrable_fin_prod_of_exists {n : ℕ} {c₀ : ℝ}
    {f : Fin n → ℝ → ℝ} (hpos : ∀ k : Fin n, ∀ u : ℝ, c₀ < u → 0 < f k u)
    {k₀ : Fin n} (hk₀ : ¬ Integrable (f k₀) (volume.restrict (Set.Ioi c₀))) :
    ¬ Integrable (fun u : Fin n → ℝ => ∏ k : Fin n, f k (u k)) (siegelConeMeasure n c₀) := by
  induction n with
  | zero => exact Fin.elim0 k₀
  | succ n ih =>
    intro hprod
    let μ₁ : Measure ℝ := volume.restrict (Set.Ioi c₀)
    have hmp :=
      (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ₁) 0).symm
    have hpair :
        Integrable (fun p : ℝ × (Fin n → ℝ) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j))
          (μ₁.prod (siegelConeMeasure n c₀)) := by
      have hemb :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.measurableEmbedding
      have hcomp := (hmp.integrable_comp_emb hemb).mpr hprod
      refine hcomp.congr (Filter.Eventually.of_forall fun p => ?_)
      simp only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Fin.prod_univ_succ, Fin.insertNth_zero, Fin.zero_succAbove]
      rfl
    have hμ₁_ne : μ₁ ≠ 0 := by
      intro hzero
      have hm : μ₁ Set.univ = 0 := by simp [hzero]
      rw [Measure.restrict_apply_univ, Real.volume_Ioi] at hm
      exact ENNReal.top_ne_zero hm
    refine Fin.cases ?_ ?_ k₀ hk₀
    · intro hnot0
      have hae_y := hpair.prod_left_ae
      have hae_gt := ae_gt_siegelConeMeasure n c₀
      rcases exists_of_ae_ne_zero (siegelConeMeasure_ne_zero n c₀) (hae_gt.and hae_y)
        with ⟨y, hy_gt, hy_int⟩
      have hC_pos : 0 < ∏ j : Fin n, f j.succ (y j) :=
        Finset.prod_pos fun j _ => hpos j.succ (y j) (hy_gt j)
      have hf0 : Integrable (f 0) μ₁ := by
        refine (hy_int.mul_const (∏ j : Fin n, f j.succ (y j))⁻¹).congr
          (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hC_pos), mul_one]
      exact hnot0 hf0
    · intro j₀ hj₀
      have hae_x := hpair.prod_right_ae
      have hae_gt_x : ∀ᵐ x ∂μ₁, c₀ < x := ae_restrict_mem measurableSet_Ioi
      rcases exists_of_ae_ne_zero hμ₁_ne (hae_gt_x.and hae_x) with ⟨x, hx_gt, hx_int⟩
      have hfx_pos : 0 < f 0 x := hpos 0 x hx_gt
      have htail_int :
          Integrable (fun y : Fin n → ℝ => ∏ j : Fin n, f j.succ (y j))
            (siegelConeMeasure n c₀) := by
        refine (hx_int.const_mul (f 0 x)⁻¹).congr (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hfx_pos), one_mul]
      exact ih (fun j u hu => hpos j.succ u hu) hj₀ htail_int

/-- **Sharpness of Weil's Hermitian Convergence Threshold**: whenever `r₀ ≥ 1`, `m ≤ r + r₀`, and
`0 < c₀`, `siegelConeMajorant m r₀ r` is not integrable on `(c₀, ∞)^{r₀}`. -/
theorem not_integrable_siegelConeMajorant_of_le {m r₀ r : ℕ} {c₀ : ℝ}
    (hr₀ : 1 ≤ r₀) (hle : m ≤ r + r₀) (hc₀ : 0 < c₀) :
    ¬ Integrable (siegelConeMajorant m r₀ r) (siegelConeMeasure r₀ c₀) := by
  let k_last : Fin r₀ := ⟨r₀ - 1, Nat.sub_lt hr₀ zero_lt_one⟩
  have hk_le : m ≤ (k_last.val + 1) + r := by
    have hval : k_last.val + 1 = r₀ := Nat.sub_add_cancel hr₀
    omega
  exact not_integrable_fin_prod_of_exists
    (fun k u hu => siegelRootFactor_pos m r k.val (lt_trans hc₀ hu))
    (not_integrableOn_siegelRootFactor_of_le hc₀ hk_le)

/-- Necessary and sufficient integrability theorem for `siegelConeMajorant m r₀ r` (`0 < c₀`). -/
theorem integrable_siegelConeMajorant_iff (m r₀ r : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Integrable (siegelConeMajorant m r₀ r) (siegelConeMeasure r₀ c₀) ↔
      (r₀ = 0 ∨ r + r₀ < m) := by
  constructor
  · intro hint
    by_cases hr₀ : r₀ = 0
    · exact Or.inl hr₀
    · right
      by_contra hnot
      exact not_integrable_siegelConeMajorant_of_le
        (Nat.one_le_iff_ne_zero.mpr hr₀) (by omega) hc₀ hint
  · exact integrable_siegelConeMajorant hc₀

/-- Sharpness counterexample 1: split Hermitian plane `U(1, 1)` (`m = 2, r₀ = 1, r = 1`), where
`siegelRootExponent 2 1 0 = -1` and `∫_1^∞ u⁻¹ du` diverges. -/
theorem split_hermitian_plane_divergence :
    siegelRootExponent 2 1 0 = -1 ∧
      ¬ IntegrableOn (siegelRootFactor 2 1 0) (Set.Ioi 1) volume ∧
      ¬ Integrable (siegelConeMajorant 2 1 1) (siegelConeMeasure 1 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [siegelRootExponent_def]
    norm_num
  · exact not_integrableOn_siegelRootFactor_of_le zero_lt_one (by decide)
  · exact not_integrable_siegelConeMajorant_of_le (by decide) (by decide) zero_lt_one

/-- Sharpness counterexample 2: Picard `U(2, 1)` paired with `U(2, 2)` (`m = 3, r₀ = 1, r = 2`). -/
theorem picard_rank_two_boundary_divergence :
    siegelRootExponent 3 2 0 = -1 ∧
      ¬ Integrable (siegelConeMajorant 3 1 2) (siegelConeMeasure 1 1) := by
  refine ⟨?_, not_integrable_siegelConeMajorant_of_le (by decide) (by decide) zero_lt_one⟩
  rw [siegelRootExponent_def]
  norm_num

/-- Sharpness counterexample 3 (`r₀ = 2`): for `U(2, 2)` paired with `U(2, 2)` (`m = 4, r₀ = 2,
r = 2`), the `P₁` ray (`k = 0`) converges (`u₁^{-3}`) while the `P₂` Siegel ray (`k = 1`) diverges
(`u₂^{-1}`), forcing divergence of the 2D Siegel cone majorant. -/
theorem split_four_rank_two_parabolic_divergence :
    siegelRootExponent 4 2 0 = -3 ∧
      IntegrableOn (siegelRootFactor 4 2 0) (Set.Ioi 1) volume ∧
      siegelRootExponent 4 2 1 = -1 ∧
      ¬ IntegrableOn (siegelRootFactor 4 2 1) (Set.Ioi 1) volume ∧
      ¬ Integrable (siegelConeMajorant 4 2 2) (siegelConeMeasure 2 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [siegelRootExponent_def]
    norm_num
  · exact (integrableOn_siegelRootFactor_iff 4 2 0 zero_lt_one).mpr (by decide)
  · rw [siegelRootExponent_def]
    norm_num
  · exact not_integrableOn_siegelRootFactor_of_le zero_lt_one (by decide)
  · exact not_integrable_siegelConeMajorant_of_le (by decide) (by decide) zero_lt_one

/-- Picard `(3, 1, 1)` violates `IsStrongIsotropicMargin` (`m - r₀ = 2 = r + 1`) yet converges
(`siegelRootExponent 3 1 0 = -3`, cone integral `1 / 2`). -/
theorem picard_converges_outside_strong_margin :
    ¬ IsStrongIsotropicMargin picardQuasiSplitSignature ∧
      IsWeilThresholdSignature picardQuasiSplitSignature ∧
      siegelRootExponent 3 1 0 = -3 ∧
      (∫ u, siegelConeMajorant 3 1 1 u ∂(siegelConeMeasure 1 1)) = 1 / 2 := by
  refine ⟨?_, isWeilThresholdSignature_picardQuasiSplit, ?_, ?_⟩
  · intro hstrong
    have hlt := hstrong.2.2.2.2.2
    simp only [picardQuasiSplitSignature] at hlt
    omega
  · rw [siegelRootExponent_def]
    norm_num
  · exact integral_siegelConeMajorant_ground_values.2.1

/-! ### 7. Concrete Gaussian--Schwartz Theta Series Ground Realizations -/

/-- Explicit complex Gaussian-damped theta lattice kernel on the Siegel domain. -/
noncomputable def gaussianSiegelThetaKernel (m r₀ r : ℕ) {K : Type*}
    (g : ℝ) (p : (Fin r₀ → ℝ) × K) (n : ℕ) : ℂ :=
  Complex.ofReal ((Real.exp (-1)) ^ n * siegelConeMajorant m r₀ r p.1) *
    Complex.exp (Complex.I * Complex.ofReal g * (n : ℂ))

/-- Summability of `n ↦ (Real.exp (-1)) ^ n` with exact sum `(1 - Real.exp (-1))⁻¹`. -/
theorem summable_and_tsum_exp_neg_one_pow :
    Summable (fun n : ℕ => (Real.exp (-1)) ^ n) ∧
      (∑' n : ℕ, (Real.exp (-1)) ^ n) = (1 - Real.exp (-1))⁻¹ := by
  have h0 : 0 ≤ Real.exp (-1) := le_of_lt (Real.exp_pos (-1))
  have h1 : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  exact ⟨summable_geometric_of_lt_one h0 h1, tsum_geometric_of_lt_one h0 h1⟩

/-- Pointwise norm identity on `gaussianSiegelThetaKernel` for `0 < p.1 k`. -/
theorem norm_gaussianSiegelThetaKernel_eq {m r₀ r : ℕ} {K : Type*}
    (g : ℝ) {p : (Fin r₀ → ℝ) × K} (hp : ∀ k : Fin r₀, 0 < p.1 k) (n : ℕ) :
    ‖gaussianSiegelThetaKernel m r₀ r g p n‖ =
      (Real.exp (-1)) ^ n * siegelConeMajorant m r₀ r p.1 := by
  unfold gaussianSiegelThetaKernel
  rw [norm_mul]
  have hunit :
      Complex.I * Complex.ofReal g * (n : ℂ) = Complex.ofReal (g * (n : ℝ)) * Complex.I := by
    push_cast
    ring
  rw [hunit, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
  exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt (Real.exp_pos (-1))) n)
    (siegelConeMajorant_nonneg m r₀ r (fun k => le_of_lt (hp k))))

/-- Exact closed-form evaluation of `globalThetaIntegral` for `gaussianSiegelThetaKernel` at `g = 0`
across any `S` satisfying `IsWeilThresholdSignature S` and any probability compact fiber `μ_K`. -/
theorem gaussian_theta_eval_of_threshold {K : Type*} [MeasurableSpace K]
    (μ_K : Measure K) [IsProbabilityMeasure μ_K]
    {S : HermitianWittSignature} (hS : IsWeilThresholdSignature S) :
    Integrable
        (globalThetaSeries
          (gaussianSiegelThetaKernel S.ambientDim S.wittIndex S.targetRank (K := K)) (0 : ℝ))
        (siegelDomainMeasure S.wittIndex S.cuspFloor μ_K) ∧
      globalThetaIntegral (siegelDomainMeasure S.wittIndex S.cuspFloor μ_K)
          (gaussianSiegelThetaKernel S.ambientDim S.wittIndex S.targetRank (K := K)) (0 : ℝ) =
        Complex.ofReal ((1 - Real.exp (-1))⁻¹ *
          ∫ u, siegelConeMajorant S.ambientDim S.wittIndex S.targetRank u
            ∂(siegelConeMeasure S.wittIndex S.cuspFloor)) := by
  let μ_dom := siegelDomainMeasure S.wittIndex S.cuspFloor μ_K
  have hb := summable_and_tsum_exp_neg_one_pow.1
  have hdom_int :
      Integrable (fun p : (Fin S.wittIndex → ℝ) × K =>
        siegelConeMajorant S.ambientDim S.wittIndex S.targetRank p.1) μ_dom :=
    (integrable_siegelConeMajorant hS.2.2.2.1 hS.2.2.2.2).comp_fst μ_K
  have hmeas : ∀ n : ℕ,
      AEStronglyMeasurable (fun p : (Fin S.wittIndex → ℝ) × K =>
        gaussianSiegelThetaKernel S.ambientDim S.wittIndex S.targetRank (0 : ℝ) p n) μ_dom := by
    intro n
    have hzero :
        (fun p : (Fin S.wittIndex → ℝ) × K =>
          gaussianSiegelThetaKernel S.ambientDim S.wittIndex S.targetRank (0 : ℝ) p n) =
          fun p => Complex.ofReal ((Real.exp (-1)) ^ n *
            siegelConeMajorant S.ambientDim S.wittIndex S.targetRank p.1) := by
      ext p
      simp [gaussianSiegelThetaKernel]
    rw [hzero]
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((hdom_int.const_mul ((Real.exp (-1)) ^ n)).aestronglyMeasurable)
  have hbound : ∀ n : ℕ, ∀ p : (Fin S.wittIndex → ℝ) × K,
      (∀ k : Fin S.wittIndex, S.cuspFloor < p.1 k) →
        ‖gaussianSiegelThetaKernel S.ambientDim S.wittIndex S.targetRank (0 : ℝ) p n‖ ≤
          (Real.exp (-1)) ^ n * siegelConeMajorant S.ambientDim S.wittIndex S.targetRank p.1 :=
    fun n p hp =>
      le_of_eq (norm_gaussianSiegelThetaKernel_eq (0 : ℝ) (fun k => lt_trans hS.2.2.2.1 (hp k)) n)
  have hfub := weil_hermitian_theta_fubini μ_K hS hb hmeas hbound
  refine ⟨hfub.2.2.1, hfub.2.2.2.2.trans ?_⟩
  have hterm : ∀ n : ℕ,
      (∫ p : (Fin S.wittIndex → ℝ) × K,
        gaussianSiegelThetaKernel S.ambientDim S.wittIndex S.targetRank (0 : ℝ) p n ∂μ_dom) =
        Complex.ofReal ((Real.exp (-1)) ^ n *
          ∫ u, siegelConeMajorant S.ambientDim S.wittIndex S.targetRank u
            ∂(siegelConeMeasure S.wittIndex S.cuspFloor)) := by
    intro n
    have hzero :
        (fun p : (Fin S.wittIndex → ℝ) × K =>
          gaussianSiegelThetaKernel S.ambientDim S.wittIndex S.targetRank (0 : ℝ) p n) =
          fun p => Complex.ofReal ((Real.exp (-1)) ^ n *
            siegelConeMajorant S.ambientDim S.wittIndex S.targetRank p.1) := by
      ext p
      simp [gaussianSiegelThetaKernel]
    rw [hzero, integral_complex_ofReal]
    congr 1
    unfold μ_dom siegelDomainMeasure
    rw [integral_fun_fst (fun u =>
      (Real.exp (-1)) ^ n * siegelConeMajorant S.ambientDim S.wittIndex S.targetRank u)]
    rw [integral_const_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  change (∑' x : ℕ, ∫ p : (Fin S.wittIndex → ℝ) × K,
    gaussianSiegelThetaKernel S.ambientDim S.wittIndex S.targetRank (0 : ℝ) p x ∂μ_dom) = _
  rw [funext hterm, ← Complex.ofReal_tsum, tsum_mul_right, summable_and_tsum_exp_neg_one_pow.2]

/-- Concrete non-vacuous ground instantiation of `weil_hermitian_theta_fubini` on Picard `U(2, 1)`
(`m = 3, r₀ = 1, r = 1, c₀ = 1`) at `g = 0`: evaluates to `((1 - Real.exp (-1))⁻¹ / 2 : ℝ)`. -/
theorem picard_gaussian_theta_ground_eval :
    Integrable (globalThetaSeries (gaussianSiegelThetaKernel 3 1 1 (K := Unit)) (0 : ℝ))
        (siegelDomainMeasure 1 1 (Measure.dirac ())) ∧
      globalThetaIntegral (siegelDomainMeasure 1 1 (Measure.dirac ()))
          (gaussianSiegelThetaKernel 3 1 1 (K := Unit)) (0 : ℝ) =
        Complex.ofReal ((1 - Real.exp (-1))⁻¹ * (1 / 2)) := by
  have h := gaussian_theta_eval_of_threshold (S := ⟨3, 1, 1, 1⟩) (Measure.dirac ())
    isWeilThresholdSignature_picardQuasiSplit
  exact ⟨h.1, h.2.trans (by rw [integral_siegelConeMajorant_ground_values.2.1])⟩

/-- Rank-two multi-parabolic ground instantiation of `weil_hermitian_theta_fubini` on quasi-split
`U(2, 2)` (`m = 4, r₀ = 2, r = 1, c₀ = 1`) over `(1, ∞)² × Bool`: evaluates to
`((1 - Real.exp (-1))⁻¹ * (1 / 16) : ℝ)`. -/
theorem splitFour_gaussian_theta_ground_eval :
    Integrable (globalThetaSeries (gaussianSiegelThetaKernel 4 2 1 (K := Bool)) (0 : ℝ))
        (siegelDomainMeasure 2 1 (Measure.dirac true)) ∧
      globalThetaIntegral (siegelDomainMeasure 2 1 (Measure.dirac true))
          (gaussianSiegelThetaKernel 4 2 1 (K := Bool)) (0 : ℝ) =
        Complex.ofReal ((1 - Real.exp (-1))⁻¹ * (1 / 16)) := by
  have h := gaussian_theta_eval_of_threshold (S := ⟨4, 2, 1, 1⟩) (Measure.dirac true)
    isWeilThresholdSignature_splitFourTwo
  exact ⟨h.1, h.2.trans (by rw [integral_siegelConeMajorant_ground_values.2.2.2])⟩

end NumberTheory.Automorphic.WeilConvergenceThreshold
