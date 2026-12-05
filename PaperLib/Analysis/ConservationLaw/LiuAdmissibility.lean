module

public import PaperLib.Analysis.ConservationLaw.NonlinearViscositySystem
public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovConservation
public import PaperLib.Analysis.NonlinearKineticDecoupling.StrictlyHyperbolic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Majda–Pego Viscous Stability, Viscous Shock Profiles, and Liu Admissibility

Foundational theory for one-dimensional Riemann problems, Majda–Pego strict stability of viscosity
matrices, travelling viscous shock profiles, Hugoniot shock curves, Liu's E-condition and its
scalar equivalence with Oleinik's chord condition, vanishing-viscosity Riemann admissibility, and
local Riemann blowup admissibility for weak solutions of hyperbolic systems of conservation laws.

## Main declarations

- **Riemann data & shock waves**: `ConservationLaw.riemannInitialData`,
  `ConservationLaw.riemannShockWave`, `ConservationLaw.eVariationOn_riemannInitialData`,
  `ConservationLaw.riemannShockWave_scale`.
- **Majda–Pego strict stability**: `ConservationLaw.viscousSymbolMatrix`,
  `ConservationLaw.IsMajdaPegoStrictlyStableAt`,
  `ConservationLaw.isMajdaPegoStrictlyStableAt_of_commuting`,
  `ConservationLaw.isMajdaPegoStrictlyStableAt_of_commutingOn`.
- **Viscous shock profiles, Hugoniot curves & Liu admissibility**:
  `ConservationLaw.IsViscousShockProfile`,
  `ConservationLaw.IsViscousShockProfile.satisfiesRankineHugoniot`,
  `ConservationLaw.IsHugoniotCurveAt`, `ConservationLaw.SatisfiesLiuEConditionOnCurve`,
  `ConservationLaw.satisfiesLiuEConditionOnCurve_scalar_iff_oleinik`,
  `ConservationLaw.IsVanishingViscosityRiemannAdmissible`,
  `ConservationLaw.HasLocalRiemannBlowupAt`, `ConservationLaw.IsLiuAdmissibleJump`,
  `ConservationLaw.IsLiuAdmissibleWeakSolOn`.
- **Positive and negative non-degenerate witnesses** on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Standalone graduate-level exposition following the classical theory of Liu (1975), Majda–Pego
(1985), Bressan (2000), and Bianchini–Bressan (2005); proved under standard Lean axioms.
-/

open MeasureTheory Filter Topology
open scoped ENNReal Matrix

public section

namespace ConservationLaw

/-! ### Section 1: Riemann Initial Data and Riemann Shock Waves -/

section RiemannData

/-- Piecewise constant Riemann initial datum taking value `uMinus` on $(-\infty, 0)$ and
`uPlus` on $[0, \infty)$. -/
noncomputable def riemannInitialData {E : Type*} (uMinus uPlus : E) (x : ℝ) : E :=
  @ite _ (x < 0) (Classical.propDecidable _) uMinus uPlus

/-- Function-level definitional unfolding of `riemannInitialData`. -/
theorem riemannInitialData_def {E : Type*} :
    riemannInitialData (E := E) = fun uMinus uPlus x ↦
      @ite _ (x < 0) (Classical.propDecidable _) uMinus uPlus := by rfl

/-- Left branch of `riemannInitialData` for $x < 0$. -/
@[simp] theorem riemannInitialData_of_neg {E : Type*} (uMinus uPlus : E) {x : ℝ} (hx : x < 0) :
    riemannInitialData uMinus uPlus x = uMinus :=
  ite_eq_left_iff.mpr fun h ↦ (h hx).elim

/-- Right branch of `riemannInitialData` for $0 \le x$. -/
@[simp] theorem riemannInitialData_of_nonneg {E : Type*} (uMinus uPlus : E) {x : ℝ}
    (hx : 0 ≤ x) : riemannInitialData uMinus uPlus x = uPlus :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hx h).elim

/-- `riemannInitialData` converges to `uMinus` as $x \to -\infty$. -/
theorem riemannInitialData_tendsto_atBot {E : Type*} [TopologicalSpace E] (uMinus uPlus : E) :
    Tendsto (riemannInitialData uMinus uPlus) atBot (nhds uMinus) :=
  tendsto_const_nhds.congr' <| eventually_atBot.mpr
    ⟨-1, fun _ hx ↦ (riemannInitialData_of_neg uMinus uPlus (by linarith)).symm⟩

/-- `riemannInitialData` converges to `uPlus` as $x \to +\infty$. -/
theorem riemannInitialData_tendsto_atTop {E : Type*} [TopologicalSpace E] (uMinus uPlus : E) :
    Tendsto (riemannInitialData uMinus uPlus) atTop (nhds uPlus) :=
  tendsto_const_nhds.congr' <| eventually_atTop.mpr
    ⟨0, fun _ hx ↦ (riemannInitialData_of_nonneg uMinus uPlus hx).symm⟩

/-- Total Jordan variation of `riemannInitialData` on $\mathbb{R}$ equals `edist uMinus uPlus`. -/
theorem eVariationOn_riemannInitialData {E : Type*} [PseudoEMetricSpace E] (uMinus uPlus : E) :
    eVariationOn (riemannInitialData uMinus uPlus) Set.univ = edist uMinus uPlus := by
  refine le_antisymm (iSup_le fun ⟨m, u, hu, _⟩ ↦ ?_) ?_
  · by_cases hex : ∃ i ∈ Finset.range m, u i < 0 ∧ 0 ≤ u (i + 1)
    · obtain ⟨i₀, hi₀, hlt₀, hge₀⟩ := hex
      rw [Finset.sum_eq_single i₀]
      · rw [riemannInitialData_of_nonneg _ _ hge₀, riemannInitialData_of_neg _ _ hlt₀, edist_comm]
      · intro j _ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [riemannInitialData_of_neg _ _ (lt_of_le_of_lt (hu hlt.le) hlt₀),
            riemannInitialData_of_neg _ _ (lt_of_le_of_lt (hu (Nat.succ_le_of_lt hlt)) hlt₀),
            edist_self]
        · have h1 : 0 ≤ u j := hge₀.trans (hu (Nat.succ_le_of_lt hgt))
          rw [riemannInitialData_of_nonneg _ _ h1,
            riemannInitialData_of_nonneg _ _ (h1.trans (hu (Nat.le_succ j))), edist_self]
      · exact fun hnot ↦ (hnot hi₀).elim
    · push Not at hex
      rw [Finset.sum_eq_zero fun i hi ↦ ?_]
      · exact zero_le
      · by_cases h1 : u i < 0
        · rw [riemannInitialData_of_neg _ _ h1, riemannInitialData_of_neg _ _ (hex i hi h1),
            edist_self]
        · have h1' : 0 ≤ u i := not_lt.mp h1
          rw [riemannInitialData_of_nonneg _ _ h1',
            riemannInitialData_of_nonneg _ _ (h1'.trans (hu (Nat.le_succ i))), edist_self]
  · have hstep : edist (riemannInitialData uMinus uPlus 0) (riemannInitialData uMinus uPlus (-1)) ≤
        eVariationOn (riemannInitialData uMinus uPlus) Set.univ :=
      le_iSup_of_le ⟨1, fun k ↦ if k = 0 then (-1 : ℝ) else 0, fun a b hab ↦ by
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp_all, fun _ ↦ trivial⟩ (by simp)
    simpa [riemannInitialData_of_nonneg _ _ le_rfl,
      riemannInitialData_of_neg _ _ (by norm_num : (-1 : ℝ) < 0), edist_comm] using hstep

/-- Self-similar Riemann shock wave propagating at speed `lam`, taking value `uMinus` for
$x < \lambda t$ and `uPlus` for $\lambda t \le x$. -/
noncomputable def riemannShockWave {E : Type*} (uMinus uPlus : E) (lam t x : ℝ) : E :=
  @ite _ (x < lam * t) (Classical.propDecidable _) uMinus uPlus

/-- Function-level definitional unfolding of `riemannShockWave`. -/
theorem riemannShockWave_def {E : Type*} :
    riemannShockWave (E := E) = fun uMinus uPlus lam t x ↦
      @ite _ (x < lam * t) (Classical.propDecidable _) uMinus uPlus := by rfl

/-- Left state of `riemannShockWave` for $x < \lambda t$. -/
@[simp] theorem riemannShockWave_of_lt {E : Type*} (uMinus uPlus : E) {lam t x : ℝ}
    (h : x < lam * t) : riemannShockWave uMinus uPlus lam t x = uMinus :=
  ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim

/-- Right state of `riemannShockWave` for $\lambda t \le x$. -/
@[simp] theorem riemannShockWave_of_le {E : Type*} (uMinus uPlus : E) {lam t x : ℝ}
    (h : lam * t ≤ x) : riemannShockWave uMinus uPlus lam t x = uPlus :=
  ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge h hlt).elim

/-- Constant shock wave when left and right states coincide. -/
@[simp] theorem riemannShockWave_self {E : Type*} (u₀ : E) (lam t x : ℝ) :
    riemannShockWave u₀ u₀ lam t x = u₀ := by
  by_cases h : x < lam * t
  · exact riemannShockWave_of_lt u₀ u₀ h
  · exact riemannShockWave_of_le u₀ u₀ (not_lt.mp h)

/-- At $t = 0$, `riemannShockWave` reduces to `riemannInitialData`. -/
@[simp] theorem riemannShockWave_zero {E : Type*} (uMinus uPlus : E) (lam : ℝ) :
    riemannShockWave uMinus uPlus lam 0 = riemannInitialData uMinus uPlus := by
  funext x
  by_cases hx : x < 0
  · rw [riemannShockWave_of_lt _ _ (by simpa using hx), riemannInitialData_of_neg _ _ hx]
  · rw [riemannShockWave_of_le _ _ (by simpa using not_lt.mp hx),
      riemannInitialData_of_nonneg _ _ (not_lt.mp hx)]

/-- Positive hyperbolic scale invariance of `riemannShockWave`. -/
theorem riemannShockWave_scale {E : Type*} (uMinus uPlus : E) (lam : ℝ) {ε : ℝ} (hε : 0 < ε)
    (t x : ℝ) :
    riemannShockWave uMinus uPlus lam (ε * t) (ε * x) = riemannShockWave uMinus uPlus lam t x := by
  by_cases hx : x < lam * t
  · rw [riemannShockWave_of_lt _ _ (by linarith [mul_lt_mul_of_pos_left hx hε]),
      riemannShockWave_of_lt _ _ hx]
  · have hle : lam * t ≤ x := not_lt.mp hx
    rw [riemannShockWave_of_le _ _ (by linarith [mul_le_mul_of_nonneg_left hle hε.le]),
      riemannShockWave_of_le _ _ hle]

end RiemannData

/-! ### Section 2: Majda–Pego Strict Stability of Viscosity Matrices -/

section MajdaPegoStability

/-- Fourier–Laplace viscous symbol matrix $-z^2 B - i z A \in \mathbb{C}^{n \times n}$ for a
hyperbolic–viscous matrix pair `(A, B)` at real wavenumber `z`. -/
noncomputable def viscousSymbolMatrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (-((z ^ 2 : ℝ) : ℂ)) • B.map Complex.ofReal - (Complex.I * (z : ℂ)) • A.map Complex.ofReal

/-- Function-level definitional unfolding of `viscousSymbolMatrix`. -/
theorem viscousSymbolMatrix_def {n : ℕ} :
    viscousSymbolMatrix (n := n) = fun A B z ↦
      (-((z ^ 2 : ℝ) : ℂ)) • B.map Complex.ofReal -
        (Complex.I * (z : ℂ)) • A.map Complex.ofReal := by rfl

/-- Entry formula for `viscousSymbolMatrix`. -/
@[simp] theorem viscousSymbolMatrix_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (z : ℝ)
    (i j : Fin n) :
    viscousSymbolMatrix A B z i j =
      -((z ^ 2 : ℝ) : ℂ) * (B i j : ℂ) - Complex.I * (z : ℂ) * (A i j : ℂ) := by
  simp [viscousSymbolMatrix, smul_eq_mul]

/-- At zero wavenumber, `viscousSymbolMatrix` vanishes. -/
@[simp] theorem viscousSymbolMatrix_zero {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    viscousSymbolMatrix A B 0 = 0 := by ext i j; simp

/-- Majda–Pego strict parabolic stability of `(A, B)` with decay constant `c₂ > 0`: every complex
eigenvalue $\zeta$ of $-z^2 B - i z A$ satisfies $\mathrm{Re}(\zeta) \le -c_2 z^2$. -/
def IsMajdaPegoStrictlyStableAt {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (c₂ : ℝ) : Prop :=
  0 < c₂ ∧ ∀ (z : ℝ) (ζ : ℂ) (v : Fin n → ℂ),
    v ≠ 0 → viscousSymbolMatrix A B z *ᵥ v = ζ • v → ζ.re ≤ -c₂ * z ^ 2

/-- Function-level definitional unfolding of `IsMajdaPegoStrictlyStableAt`. -/
theorem isMajdaPegoStrictlyStableAt_def {n : ℕ} :
    IsMajdaPegoStrictlyStableAt (n := n) = fun A B c₂ ↦
      0 < c₂ ∧ ∀ (z : ℝ) (ζ : ℂ) (v : Fin n → ℂ),
        v ≠ 0 → viscousSymbolMatrix A B z *ᵥ v = ζ • v → ζ.re ≤ -c₂ * z ^ 2 := by rfl

section MajdaPegoAPI
variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {c₂ : ℝ}
/-- Definitional characterization of `IsMajdaPegoStrictlyStableAt`. -/
@[simp, grind =] theorem isMajdaPegoStrictlyStableAt_iff :
    IsMajdaPegoStrictlyStableAt A B c₂ ↔
      0 < c₂ ∧ ∀ (z : ℝ) (ζ : ℂ) (v : Fin n → ℂ),
        v ≠ 0 → viscousSymbolMatrix A B z *ᵥ v = ζ • v → ζ.re ≤ -c₂ * z ^ 2 := by rfl

/-- Positivity of the Majda–Pego decay constant `c₂`. -/
theorem IsMajdaPegoStrictlyStableAt.lowerBound_pos (h : IsMajdaPegoStrictlyStableAt A B c₂) :
    0 < c₂ := h.1

/-- Spectral real-part dissipation bound $\mathrm{Re}(\zeta) \le -c_2 z^2$. -/
theorem IsMajdaPegoStrictlyStableAt.re_eigval_le (h : IsMajdaPegoStrictlyStableAt A B c₂)
    {z : ℝ} {ζ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (heig : viscousSymbolMatrix A B z *ᵥ v = ζ • v) : ζ.re ≤ -c₂ * z ^ 2 := h.2 z ζ v hv heig
end MajdaPegoAPI

private lemma complex_map_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma complex_map_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp

private lemma complex_map_diagonal {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal d).map Complex.ofReal = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
  ext i j; simp only [Matrix.map_apply, Matrix.diagonal_apply]; split_ifs <;> simp

private lemma eig_sandwich_of_rightEig {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    {lam mu : Fin n → ℝ} {l r : Fin n → EuclideanSpace ℝ (Fin n)}
    (hA : IsStrictlyHyperbolicMatrixAt A lam l r)
    (hBeig : ∀ i, matrixAct B (r i) = mu i • r i) :
    leftEigMatrix l * B * rightEigMatrix r = Matrix.diagonal mu := by
  ext i j
  have hsand : (leftEigMatrix l * B * rightEigMatrix r) i j =
      inner ℝ (l i) (matrixAct B (r j)) := by
    rw [Matrix.mul_apply, PiLp.inner_apply]
    simp only [Matrix.mul_apply, leftEigMatrix_apply, rightEigMatrix_apply, matrixAct_apply,
      Finset.sum_mul, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsand, hBeig j, inner_smul_right, hA.inner_left_right i j, Matrix.diagonal_apply]
  split_ifs with hij <;> [subst hij; skip] <;> ring

/-- Every strictly hyperbolic matrix `A` paired with a simultaneously diagonalizable viscosity
matrix `B` whose eigenvalues satisfy $c_1 \le \mu_i$ ($c_1 > 0$) is Majda–Pego strictly stable
with constant $c_1$. -/
theorem isMajdaPegoStrictlyStableAt_of_commuting {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} {lam mu : Fin n → ℝ}
    {l r : Fin n → EuclideanSpace ℝ (Fin n)} {c₁ : ℝ}
    (hA : IsStrictlyHyperbolicMatrixAt A lam l r) (hc₁ : 0 < c₁) (hmu : ∀ i, c₁ ≤ mu i)
    (hBeig : ∀ i, matrixAct B (r i) = mu i • r i) :
    IsMajdaPegoStrictlyStableAt A B c₁ := by
  refine ⟨hc₁, fun z ζ v hv heig ↦ ?_⟩
  let Lℂ : Matrix (Fin n) (Fin n) ℂ := (leftEigMatrix l).map Complex.ofReal
  let Rℂ : Matrix (Fin n) (Fin n) ℂ := (rightEigMatrix r).map Complex.ofReal
  have hRL : Rℂ * Lℂ = 1 := by
    rw [← complex_map_mul, hA.rightEigMatrix_mul_leftEigMatrix, complex_map_one]
  have hdiagA : Lℂ * A.map Complex.ofReal * Rℂ = Matrix.diagonal (fun i ↦ (lam i : ℂ)) := by
    rw [← complex_map_mul, ← complex_map_mul, hA.diag_eq, complex_map_diagonal]
  have hdiagB : Lℂ * B.map Complex.ofReal * Rℂ = Matrix.diagonal (fun i ↦ (mu i : ℂ)) := by
    rw [← complex_map_mul, ← complex_map_mul, eig_sandwich_of_rightEig hA hBeig,
      complex_map_diagonal]
  have hdiagSym : Lℂ * viscousSymbolMatrix A B z * Rℂ =
      Matrix.diagonal (fun i ↦ -((z ^ 2 : ℝ) : ℂ) * (mu i : ℂ) -
        Complex.I * (z : ℂ) * (lam i : ℂ)) := by
    rw [viscousSymbolMatrix_def]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hdiagA, hdiagB]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  let w : Fin n → ℂ := Lℂ *ᵥ v
  have hRw : Rℂ *ᵥ w = v := by dsimp only [w]; rw [Matrix.mulVec_mulVec, hRL, Matrix.one_mulVec]
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv (by rw [← hRw, hw0, Matrix.mulVec_zero])
  obtain ⟨k, hwk⟩ : ∃ k : Fin n, w k ≠ 0 := Function.ne_iff.mp hw_ne
  have hmulw : (Lℂ * viscousSymbolMatrix A B z * Rℂ) *ᵥ w = ζ • w := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRw, heig, Matrix.mulVec_smul]
  have hk := congr_fun hmulw k
  rw [hdiagSym, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hk
  have hζ : ζ = -((z ^ 2 : ℝ) : ℂ) * (mu k : ℂ) - Complex.I * (z : ℂ) * (lam k : ℂ) :=
    (mul_right_cancel₀ hwk hk).symm
  have hre : ζ.re = -(mu k) * z ^ 2 := by
    rw [hζ]
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre]; nlinarith [hmu k, sq_nonneg z]

/-- Every smooth commuting strictly hyperbolic–viscous system on `U` satisfies Majda–Pego strict
stability with constant `c₁` at every state `u ∈ U`. -/
theorem isMajdaPegoStrictlyStableAt_of_commutingOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {A B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam mu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {l r : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c₁ : ℝ}
    (h : IsCommutingHyperbolicViscousOn U A B lam mu l r c₁)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) :
    IsMajdaPegoStrictlyStableAt (A u) (B u) c₁ :=
  isMajdaPegoStrictlyStableAt_of_commuting (h.strictlyHyperbolic.at_mem hu)
    h.positiveViscosity.lowerBound_pos (h.positiveViscosity.le_eigval hu)
    (h.positiveViscosity.rightEigvec_eq hu)

end MajdaPegoStability

/-! ### Section 3: Viscous Shock Profiles, Hugoniot Curves, and Liu Admissibility -/

section ShockProfilesAndLiu

/-- Travelling viscous shock profile $\Phi \in C^1(\mathbb{R}; \mathbb{R}^n)$ connecting left state
`uMinus` to right state `uPlus` at speed `lam` for flux `f` and viscosity matrix `B`. -/
def IsViscousShockProfile {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (uMinus uPlus : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiff ℝ 1 Φ ∧ Tendsto Φ atBot (nhds uMinus) ∧ Tendsto Φ atTop (nhds uPlus) ∧
    Tendsto (deriv Φ) atTop (nhds 0) ∧
    ∀ ξ : ℝ, matrixAct (B (Φ ξ)) (deriv Φ ξ) = f (Φ ξ) - f uMinus - lam • (Φ ξ - uMinus)

/-- Function-level definitional unfolding of `IsViscousShockProfile`. -/
theorem isViscousShockProfile_def {n : ℕ} :
    IsViscousShockProfile (n := n) = fun f B uMinus uPlus lam Φ ↦
      ContDiff ℝ 1 Φ ∧ Tendsto Φ atBot (nhds uMinus) ∧ Tendsto Φ atTop (nhds uPlus) ∧
        Tendsto (deriv Φ) atTop (nhds 0) ∧
        ∀ ξ : ℝ, matrixAct (B (Φ ξ)) (deriv Φ ξ) = f (Φ ξ) - f uMinus - lam • (Φ ξ - uMinus) :=
  by rfl

section ViscousShockProfileAPI
variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {uMinus uPlus : EuclideanSpace ℝ (Fin n)} {lam : ℝ} {Φ : ℝ → EuclideanSpace ℝ (Fin n)}
/-- Definitional characterization of `IsViscousShockProfile`. -/
@[simp, grind =] theorem isViscousShockProfile_iff :
    IsViscousShockProfile f B uMinus uPlus lam Φ ↔
      ContDiff ℝ 1 Φ ∧ Tendsto Φ atBot (nhds uMinus) ∧ Tendsto Φ atTop (nhds uPlus) ∧
        Tendsto (deriv Φ) atTop (nhds 0) ∧
        ∀ ξ : ℝ, matrixAct (B (Φ ξ)) (deriv Φ ξ) = f (Φ ξ) - f uMinus - lam • (Φ ξ - uMinus) :=
  by rfl

/-- $C^1$ regularity of a viscous shock profile. -/
theorem IsViscousShockProfile.contDiff (h : IsViscousShockProfile f B uMinus uPlus lam Φ) :
    ContDiff ℝ 1 Φ := h.1

/-- Left asymptotic state $\Phi(-\infty) = u_-$. -/
theorem IsViscousShockProfile.tendsto_atBot (h : IsViscousShockProfile f B uMinus uPlus lam Φ) :
    Tendsto Φ atBot (nhds uMinus) := h.2.1

/-- Right asymptotic state $\Phi(+\infty) = u_+$. -/
theorem IsViscousShockProfile.tendsto_atTop (h : IsViscousShockProfile f B uMinus uPlus lam Φ) :
    Tendsto Φ atTop (nhds uPlus) := h.2.2.1

/-- Vanishing derivative limit $\Phi'(\xi) \to 0$ as $\xi \to +\infty$. -/
theorem IsViscousShockProfile.tendsto_deriv_atTop
    (h : IsViscousShockProfile f B uMinus uPlus lam Φ) :
    Tendsto (deriv Φ) atTop (nhds 0) := h.2.2.2.1

/-- Integrated travelling-wave ODE $B(\Phi) \Phi' = f(\Phi) - f(u_-) - \lambda (\Phi - u_-)$. -/
theorem IsViscousShockProfile.ode_eq (h : IsViscousShockProfile f B uMinus uPlus lam Φ) (ξ : ℝ) :
    matrixAct (B (Φ ξ)) (deriv Φ ξ) = f (Φ ξ) - f uMinus - lam • (Φ ξ - uMinus) := h.2.2.2.2 ξ

/-- Every viscous shock profile whose flux `f` and viscosity matrix `B` are continuous at the right
end state `uPlus` satisfies the Rankine–Hugoniot jump condition. -/
theorem IsViscousShockProfile.satisfiesRankineHugoniot
    (h : IsViscousShockProfile f B uMinus uPlus lam Φ)
    (hf : ContinuousAt f uPlus) (hB : ∀ i j, ContinuousAt (fun u ↦ B u i j) uPlus) :
    MeasureTheory.SatisfiesRankineHugoniot f lam uMinus uPlus := by
  have h_rhs : Tendsto (fun ξ ↦ f (Φ ξ) - f uMinus - lam • (Φ ξ - uMinus)) atTop
      (nhds (f uPlus - f uMinus - lam • (uPlus - uMinus))) :=
    ((hf.tendsto.comp h.tendsto_atTop).sub tendsto_const_nhds).sub
      ((h.tendsto_atTop.sub tendsto_const_nhds).const_smul lam)
  have h_pi : Tendsto (fun ξ i ↦ matrixAct (B (Φ ξ)) (deriv Φ ξ) i) atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro i
    have hcoord : ∀ j : Fin n,
        Tendsto (fun ξ ↦ B (Φ ξ) i j * deriv Φ ξ j) atTop (nhds 0) := fun j ↦ by
      have hBij := (hB i j).tendsto.comp h.tendsto_atTop
      have hd := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.tendsto).comp
        h.tendsto_deriv_atTop
      simpa using hBij.mul hd
    have hsum : ∀ s : Finset (Fin n),
        Tendsto (fun ξ ↦ ∑ j ∈ s, B (Φ ξ) i j * deriv Φ ξ j) atTop (nhds 0) :=
      Finset.induction (by simp) fun a s ha ih ↦ by
        simpa [Finset.sum_insert ha] using (hcoord a).add ih
    simpa [matrixAct_apply] using hsum Finset.univ
  have h_lhs : Tendsto (fun ξ ↦ matrixAct (B (Φ ξ)) (deriv Φ ξ)) atTop (nhds 0) := by
    have hcont := (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt (x := 0)
    exact (hcont.tendsto.comp h_pi).congr fun ξ ↦ by ext i; rfl
  have hzero : f uPlus - f uMinus - lam • (uPlus - uMinus) = 0 :=
    tendsto_nhds_unique h_rhs (h_lhs.congr h.ode_eq)
  rw [MeasureTheory.satisfiesRankineHugoniot_iff]
  exact sub_eq_zero.mp hzero
end ViscousShockProfileAPI

/-- Parametrized Hugoniot curve `(S, σ)` through `uMinus` on parameter domain `I ⊆ ℝ`. -/
def IsHugoniotCurveAt {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (uMinus : EuclideanSpace ℝ (Fin n)) (I : Set ℝ)
    (S : ℝ → EuclideanSpace ℝ (Fin n)) (σ : ℝ → ℝ) : Prop :=
  0 ∈ I ∧ S 0 = uMinus ∧ ∀ s ∈ I, MeasureTheory.SatisfiesRankineHugoniot f (σ s) uMinus (S s)

/-- Function-level definitional unfolding of `IsHugoniotCurveAt`. -/
theorem isHugoniotCurveAt_def {n : ℕ} :
    IsHugoniotCurveAt (n := n) = fun f uMinus I S σ ↦
      0 ∈ I ∧ S 0 = uMinus ∧
        ∀ s ∈ I, MeasureTheory.SatisfiesRankineHugoniot f (σ s) uMinus (S s) := by rfl

section HugoniotCurveAPI
variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {uMinus : EuclideanSpace ℝ (Fin n)} {I : Set ℝ} {S : ℝ → EuclideanSpace ℝ (Fin n)} {σ : ℝ → ℝ}
/-- Definitional characterization of `IsHugoniotCurveAt`. -/
@[simp, grind =] theorem isHugoniotCurveAt_iff :
    IsHugoniotCurveAt f uMinus I S σ ↔
      0 ∈ I ∧ S 0 = uMinus ∧
        ∀ s ∈ I, MeasureTheory.SatisfiesRankineHugoniot f (σ s) uMinus (S s) := by rfl

/-- Parameter origin lies in `I`. -/
theorem IsHugoniotCurveAt.zero_mem (h : IsHugoniotCurveAt f uMinus I S σ) : 0 ∈ I := h.1

/-- Basepoint condition $S(0) = u_-$. -/
theorem IsHugoniotCurveAt.apply_zero (h : IsHugoniotCurveAt f uMinus I S σ) : S 0 = uMinus := h.2.1

/-- Rankine–Hugoniot jump condition along every point of the curve. -/
theorem IsHugoniotCurveAt.rankineHugoniot (h : IsHugoniotCurveAt f uMinus I S σ) {s : ℝ}
    (hs : s ∈ I) : MeasureTheory.SatisfiesRankineHugoniot f (σ s) uMinus (S s) := h.2.2 s hs
end HugoniotCurveAPI

/-- Liu's E-condition along a Hugoniot curve `(S, σ)` from `0` to `sPlus`: the terminal shock
speed $\sigma(s_+)$ does not exceed $\sigma(s)$ for any $s \in I$ strictly between $0$ and
$s_+$. -/
def SatisfiesLiuEConditionOnCurve {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (uMinus : EuclideanSpace ℝ (Fin n)) (I : Set ℝ)
    (S : ℝ → EuclideanSpace ℝ (Fin n)) (σ : ℝ → ℝ) (sPlus : ℝ) : Prop :=
  IsHugoniotCurveAt f uMinus I S σ ∧ sPlus ∈ I ∧
    ∀ s ∈ I, MeasureTheory.StrictlyBetween 0 sPlus s → σ sPlus ≤ σ s

/-- Function-level definitional unfolding of `SatisfiesLiuEConditionOnCurve`. -/
theorem satisfiesLiuEConditionOnCurve_def {n : ℕ} :
    SatisfiesLiuEConditionOnCurve (n := n) = fun f uMinus I S σ sPlus ↦
      IsHugoniotCurveAt f uMinus I S σ ∧ sPlus ∈ I ∧
        ∀ s ∈ I, MeasureTheory.StrictlyBetween 0 sPlus s → σ sPlus ≤ σ s := by rfl

section LiuEConditionAPI
variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {uMinus : EuclideanSpace ℝ (Fin n)} {I : Set ℝ} {S : ℝ → EuclideanSpace ℝ (Fin n)}
  {σ : ℝ → ℝ} {sPlus : ℝ}
/-- Definitional characterization of `SatisfiesLiuEConditionOnCurve`. -/
@[simp, grind =] theorem satisfiesLiuEConditionOnCurve_iff :
    SatisfiesLiuEConditionOnCurve f uMinus I S σ sPlus ↔
      IsHugoniotCurveAt f uMinus I S σ ∧ sPlus ∈ I ∧
        ∀ s ∈ I, MeasureTheory.StrictlyBetween 0 sPlus s → σ sPlus ≤ σ s := by rfl

/-- Underlying Hugoniot curve of a Liu E-condition witness. -/
theorem SatisfiesLiuEConditionOnCurve.isHugoniotCurveAt
    (h : SatisfiesLiuEConditionOnCurve f uMinus I S σ sPlus) :
    IsHugoniotCurveAt f uMinus I S σ := h.1

/-- Terminal parameter membership $s_+ \in I$. -/
theorem SatisfiesLiuEConditionOnCurve.sPlus_mem
    (h : SatisfiesLiuEConditionOnCurve f uMinus I S σ sPlus) : sPlus ∈ I := h.2.1

/-- Speed monotonicity $\sigma(s_+) \le \sigma(s)$ for intermediate parameters $s$. -/
theorem SatisfiesLiuEConditionOnCurve.speed_le
    (h : SatisfiesLiuEConditionOnCurve f uMinus I S σ sPlus) {s : ℝ} (hs : s ∈ I)
    (hbet : MeasureTheory.StrictlyBetween 0 sPlus s) : σ sPlus ≤ σ s := h.2.2 s hs hbet
end LiuEConditionAPI

/-- In one scalar dimension ($n = 1$), Liu's E-condition along the canonical Hugoniot curve
$S(s) = u_- + s$ with secant speed $\sigma(s) = (F(u_- + s) - F(u_-)) / s$ is equivalent to
Oleinik's scalar chord admissibility condition for any distinct states $u_- \ne u_+$. -/
theorem satisfiesLiuEConditionOnCurve_scalar_iff_oleinik (F : ℝ → ℝ)
    {uMinus uPlus : ℝ} (hne : uMinus ≠ uPlus) :
    SatisfiesLiuEConditionOnCurve
      (fun v : EuclideanSpace ℝ (Fin 1) ↦ F (v 0) • EuclideanSpace.single 0 (1 : ℝ))
      (uMinus • EuclideanSpace.single 0 (1 : ℝ)) Set.univ
      (fun s ↦ (uMinus + s) • EuclideanSpace.single 0 (1 : ℝ))
      (fun s ↦ (F (uMinus + s) - F uMinus) / s) (uPlus - uMinus) ↔
      MeasureTheory.SatisfiesOleinikChordCondition F
        ((F uPlus - F uMinus) / (uPlus - uMinus)) uMinus uPlus := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hcurve : IsHugoniotCurveAt
      (fun v : EuclideanSpace ℝ (Fin 1) ↦ F (v 0) • e0) (uMinus • e0) Set.univ
      (fun s ↦ (uMinus + s) • e0) (fun s ↦ (F (uMinus + s) - F uMinus) / s) := by
    refine ⟨trivial, by simp, fun s _ ↦ ?_⟩
    rw [MeasureTheory.satisfiesRankineHugoniot_iff]
    ext i; fin_cases i
    simp only [e0, Fin.zero_eta, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, ite_true,
      smul_eq_mul, mul_one, add_sub_cancel_left]
    by_cases hs : s = 0
    · simp [hs]
    · exact (div_mul_cancel₀ _ hs).symm
  have hbet_iff : ∀ k : ℝ,
      MeasureTheory.StrictlyBetween 0 (uPlus - uMinus) (k - uMinus) ↔
        MeasureTheory.StrictlyBetween uMinus uPlus k := fun k ↦ by
    simp only [MeasureTheory.strictlyBetween_iff]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hsec : ∀ a b : ℝ, (F b - F a) / (b - a) = (F a - F b) / (a - b) := fun a b ↦ by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  have hσplus : (F (uMinus + (uPlus - uMinus)) - F uMinus) / (uPlus - uMinus) =
      (F uPlus - F uMinus) / (uPlus - uMinus) := by rw [add_sub_cancel]
  rw [satisfiesLiuEConditionOnCurve_iff, MeasureTheory.satisfiesOleinikChordCondition_iff]
  constructor
  · rintro ⟨_, _, hliu⟩ k hk
    have hlow : (F uPlus - F uMinus) / (uPlus - uMinus) ≤ (F uMinus - F k) / (uMinus - k) := by
      have h1 := hliu (k - uMinus) trivial ((hbet_iff k).mpr hk)
      rwa [hσplus, add_sub_cancel, hsec uMinus k] at h1
    refine ⟨?_, hlow⟩
    set σ0 := (F uPlus - F uMinus) / (uPlus - uMinus)
    have hrh : F uPlus - F uMinus = σ0 * (uPlus - uMinus) :=
      (div_mul_cancel₀ (F uPlus - F uMinus) (sub_ne_zero.mpr hne.symm)).symm
    rcases (MeasureTheory.strictlyBetween_iff.mp hk) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlow' : σ0 ≤ (F k - F uMinus) / (k - uMinus) := by rwa [hsec uMinus k]
      have hmul : σ0 * (k - uMinus) ≤ F k - F uMinus := (le_div_iff₀ (sub_pos.mpr h1)).mp hlow'
      exact (div_le_iff₀ (sub_pos.mpr h2)).mpr (by linarith)
    · have hmul : σ0 * (uMinus - k) ≤ F uMinus - F k := (le_div_iff₀ (sub_pos.mpr h2)).mp hlow
      have hup : (F k - F uPlus) / (k - uPlus) ≤ σ0 :=
        (div_le_iff₀ (sub_pos.mpr h1)).mpr (by linarith)
      rwa [hsec uPlus k] at hup
  · intro hol
    refine ⟨hcurve, trivial, fun s _ hs ↦ ?_⟩
    have hk : MeasureTheory.StrictlyBetween uMinus uPlus (uMinus + s) :=
      (hbet_iff (uMinus + s)).mp (by simpa [add_sub_cancel_left] using hs)
    have h2 := (hol (uMinus + s) hk).2
    rw [← hsec uMinus (uMinus + s), add_sub_cancel_left] at h2
    rwa [hσplus]

/-- Vanishing-viscosity Riemann admissibility for a quasilinear viscous system `(A, B)`: there
exists a family of classical nonlinear viscous solutions starting from `riemannInitialData` that
converges in $L^1_{\mathrm{loc}}(\mathbb{R})$ at every positive time $t > 0$ to the Riemann shock
wave `riemannShockWave uMinus uPlus lam` as $\varepsilon \to 0^+$. -/
def IsVanishingViscosityRiemannAdmissible {n : ℕ}
    (A B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (uMinus uPlus : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : Prop :=
  ∃ uFam : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin n),
    (∀ ε > 0, IsNonlinearViscousSolOn A B ε (riemannInitialData uMinus uPlus) (uFam ε)) ∧
    ∀ t > 0, ∀ K : Set ℝ, IsCompact K → Tendsto
      (fun ε ↦ eLpNorm (fun x ↦ uFam ε t x - riemannShockWave uMinus uPlus lam t x)
        1 (volume.restrict K)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- Function-level definitional unfolding of `IsVanishingViscosityRiemannAdmissible`. -/
theorem isVanishingViscosityRiemannAdmissible_def {n : ℕ} :
    IsVanishingViscosityRiemannAdmissible (n := n) = fun A B uMinus uPlus lam ↦
      ∃ uFam : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin n),
        (∀ ε > 0, IsNonlinearViscousSolOn A B ε (riemannInitialData uMinus uPlus) (uFam ε)) ∧
        ∀ t > 0, ∀ K : Set ℝ, IsCompact K → Tendsto
          (fun ε ↦ eLpNorm (fun x ↦ uFam ε t x - riemannShockWave uMinus uPlus lam t x)
            1 (volume.restrict K)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by rfl

/-- Definitional characterization of `IsVanishingViscosityRiemannAdmissible`. -/
@[simp, grind =] theorem isVanishingViscosityRiemannAdmissible_iff {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {uMinus uPlus : EuclideanSpace ℝ (Fin n)} {lam : ℝ} :
    IsVanishingViscosityRiemannAdmissible A B uMinus uPlus lam ↔
      ∃ uFam : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin n),
        (∀ ε > 0, IsNonlinearViscousSolOn A B ε (riemannInitialData uMinus uPlus) (uFam ε)) ∧
        ∀ t > 0, ∀ K : Set ℝ, IsCompact K → Tendsto
          (fun ε ↦ eLpNorm (fun x ↦ uFam ε t x - riemannShockWave uMinus uPlus lam t x)
            1 (volume.restrict K)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by rfl

/-- Local Riemann blowup of a spacetime profile `u` at `(τ, ξ)` with left/right limits
`(uMinus, uPlus)` and propagation speed `lam`: one-sided spatial limits at time `τ` together with
both space-time and fixed-time $L^1_{\mathrm{loc}}$ convergence of the zoomed profiles
$(t, x) \mapsto u(\tau + r t, \xi + r x)$ to `riemannShockWave uMinus uPlus lam` as $r \to 0^+$. -/
def HasLocalRiemannBlowupAt {n : ℕ} (u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (τ ξ : ℝ)
    (uMinus uPlus : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : Prop :=
  Tendsto (u τ) (nhdsWithin ξ (Set.Iio ξ)) (nhds uMinus) ∧
    Tendsto (u τ) (nhdsWithin ξ (Set.Ioi ξ)) (nhds uPlus) ∧
    (∀ K : Set (ℝ × ℝ), IsCompact K → Tendsto
      (fun r ↦ eLpNorm (fun p : ℝ × ℝ ↦ u (τ + r * p.1) (ξ + r * p.2) -
        riemannShockWave uMinus uPlus lam p.1 p.2) 1 (volume.restrict K))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    ∀ t : ℝ, ∀ K : Set ℝ, IsCompact K → Tendsto
      (fun r ↦ eLpNorm (fun x ↦ u (τ + r * t) (ξ + r * x) -
        riemannShockWave uMinus uPlus lam t x) 1 (volume.restrict K))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- Function-level definitional unfolding of `HasLocalRiemannBlowupAt`. -/
theorem hasLocalRiemannBlowupAt_def {n : ℕ} :
    HasLocalRiemannBlowupAt (n := n) = fun u τ ξ uMinus uPlus lam ↦
      Tendsto (u τ) (nhdsWithin ξ (Set.Iio ξ)) (nhds uMinus) ∧
        Tendsto (u τ) (nhdsWithin ξ (Set.Ioi ξ)) (nhds uPlus) ∧
        (∀ K : Set (ℝ × ℝ), IsCompact K → Tendsto
          (fun r ↦ eLpNorm (fun p : ℝ × ℝ ↦ u (τ + r * p.1) (ξ + r * p.2) -
            riemannShockWave uMinus uPlus lam p.1 p.2) 1 (volume.restrict K))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
        ∀ t : ℝ, ∀ K : Set ℝ, IsCompact K → Tendsto
          (fun r ↦ eLpNorm (fun x ↦ u (τ + r * t) (ξ + r * x) -
            riemannShockWave uMinus uPlus lam t x) 1 (volume.restrict K))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by rfl

/-- Definitional characterization of `HasLocalRiemannBlowupAt`. -/
@[simp, grind =] theorem hasLocalRiemannBlowupAt_iff {n : ℕ}
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {τ ξ : ℝ}
    {uMinus uPlus : EuclideanSpace ℝ (Fin n)} {lam : ℝ} :
    HasLocalRiemannBlowupAt u τ ξ uMinus uPlus lam ↔
      Tendsto (u τ) (nhdsWithin ξ (Set.Iio ξ)) (nhds uMinus) ∧
        Tendsto (u τ) (nhdsWithin ξ (Set.Ioi ξ)) (nhds uPlus) ∧
        (∀ K : Set (ℝ × ℝ), IsCompact K → Tendsto
          (fun r ↦ eLpNorm (fun p : ℝ × ℝ ↦ u (τ + r * p.1) (ξ + r * p.2) -
            riemannShockWave uMinus uPlus lam p.1 p.2) 1 (volume.restrict K))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
        ∀ t : ℝ, ∀ K : Set ℝ, IsCompact K → Tendsto
          (fun r ↦ eLpNorm (fun x ↦ u (τ + r * t) (ξ + r * x) -
            riemannShockWave uMinus uPlus lam t x) 1 (volume.restrict K))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by rfl

private lemma tendsto_eLpNorm_restrict_of_uniform {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {K : Set α} (hKm : MeasurableSet K) (hK : μ K < ⊤)
    {ι : Type*} {F : Filter ι} {g : ι → α → E}
    (hmeas : ∀ i, AEStronglyMeasurable (g i) (μ.restrict K))
    (hunif : ∀ ε > 0, ∀ᶠ i in F, ∀ x ∈ K, ‖g i x‖ ≤ ε) :
    Tendsto (fun i ↦ eLpNorm (g i) 1 (μ.restrict K)) F (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  let d : ℝ≥0∞ := min η 1
  have hd_pos : 0 < d := lt_min hη zero_lt_one
  have hd_ne_top : d ≠ ⊤ := ((min_le_right η 1).trans_lt ENNReal.one_lt_top).ne
  have hd_real_pos : 0 < d.toReal := ENNReal.toReal_pos hd_pos.ne' hd_ne_top
  let M : ℝ := (μ K).toReal + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith [ENNReal.toReal_nonneg (a := μ K)]
  have hμK_le : μ K ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hK.ne]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [M]; linarith)
  filter_upwards [hunif (d.toReal / M) (div_pos hd_real_pos hM_pos)] with i hi
  calc eLpNorm (g i) 1 (μ.restrict K)
      ≤ (μ.restrict K) Set.univ ^ (1 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (d.toReal / M) :=
        eLpNorm_le_of_ae_bound (hmeas i) (ae_restrict_of_forall_mem hKm hi)
    _ = μ K * ENNReal.ofReal (d.toReal / M) := by
        rw [ENNReal.toReal_one, inv_one, ENNReal.rpow_one, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (d.toReal / M) := by gcongr
    _ = ENNReal.ofReal (M * (d.toReal / M)) := (ENNReal.ofReal_mul hM_pos.le).symm
    _ = ENNReal.ofReal d.toReal := by rw [mul_div_cancel₀ _ hM_pos.ne']
    _ = d := ENNReal.ofReal_toReal hd_ne_top
    _ ≤ η := min_le_left η 1

private lemma tendsto_blowup_of_continuous {n : ℕ} {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {μ : Measure α}
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} (hu : Continuous (Function.uncurry u)) (τ ξ : ℝ)
    {K : Set α} (hKm : MeasurableSet K) (hK : μ K < ⊤) {a b : α → ℝ} (ha : Continuous a)
    (hb : Continuous b) {R : ℝ} (hR : 0 < R) (hbd : ∀ y ∈ K, |a y| ≤ R ∧ |b y| ≤ R) :
    Tendsto (fun r ↦ eLpNorm (fun y ↦ u (τ + r * a y) (ξ + r * b y) - u τ ξ) 1 (μ.restrict K))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine tendsto_eLpNorm_restrict_of_uniform hKm hK (fun r ↦ ((hu.comp
    ((continuous_const.add (continuous_const.mul ha)).prodMk
      (continuous_const.add (continuous_const.mul hb)))).sub continuous_const).aestronglyMeasurable)
    fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp (hu.continuousAt (x := (τ, ξ))) ε hε
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hR)] with r hr y hyK
  have hstep : ∀ s : ℝ, |s| ≤ R → |r| * |s| < δ := fun s hs ↦ by
    rw [abs_of_pos hr.1]
    exact (mul_le_mul_of_nonneg_left hs hr.1.le).trans_lt
      ((mul_lt_mul_of_pos_right hr.2 hR).trans_eq (div_mul_cancel₀ δ hR.ne'))
  have hq : dist (τ + r * a y, ξ + r * b y) (τ, ξ) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, add_sub_cancel_left,
      abs_mul, abs_mul]
    exact max_lt (hstep _ (hbd y hyK).1) (hstep _ (hbd y hyK).2)
  exact (hdist hq).le

/-- Every continuous spacetime profile `u` has a trivial constant local Riemann blowup at every
point `(τ, ξ)`. -/
theorem hasLocalRiemannBlowupAt_of_continuous {n : ℕ} {u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : Continuous (Function.uncurry u)) (τ ξ lam : ℝ) :
    HasLocalRiemannBlowupAt u τ ξ (u τ ξ) (u τ ξ) lam := by
  have hslice : Continuous (u τ) := hu.comp (continuous_const.prodMk continuous_id)
  refine ⟨hslice.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    hslice.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_, ?_⟩
  · intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
    simp_rw [riemannShockWave_self]
    refine tendsto_blowup_of_continuous hu τ ξ hK.measurableSet hK.measure_lt_top continuous_fst
      continuous_snd (lt_of_lt_of_le zero_lt_one (le_max_right R 1)) fun p hpK ↦ ?_
    have hnorm : ‖p‖ ≤ R := by simpa [dist_zero_right] using Metric.mem_closedBall.mp (hR hpK)
    exact ⟨(Real.norm_eq_abs p.1 ▸ norm_fst_le p).trans (hnorm.trans (le_max_left R 1)),
      (Real.norm_eq_abs p.2 ▸ norm_snd_le p).trans (hnorm.trans (le_max_left R 1))⟩
  · intro t K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    simp_rw [riemannShockWave_self]
    refine tendsto_blowup_of_continuous hu τ ξ hK.measurableSet hK.measure_lt_top continuous_const
      continuous_id (lt_of_lt_of_le zero_lt_one (le_max_right (max |t| R) 1)) fun x hxK ↦ ?_
    have hx : |x| ≤ R := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hR hxK)
    exact ⟨(le_max_left |t| R).trans (le_max_left _ 1),
      hx.trans ((le_max_right |t| R).trans (le_max_left _ 1))⟩

/-- A pure Riemann shock wave `riemannShockWave uMinus uPlus lam` has exact local Riemann blowup
`(uMinus, uPlus, lam)` at every point `(τ, lam * τ)` on its shock line. -/
theorem hasLocalRiemannBlowupAt_riemannShockWave {n : ℕ}
    (uMinus uPlus : EuclideanSpace ℝ (Fin n)) (lam τ : ℝ) :
    HasLocalRiemannBlowupAt (riemannShockWave uMinus uPlus lam) τ (lam * τ) uMinus uPlus lam := by
  have hshift : ∀ r > 0, ∀ t x : ℝ,
      riemannShockWave uMinus uPlus lam (τ + r * t) (lam * τ + r * x) =
        riemannShockWave uMinus uPlus lam t x := fun r hr t x ↦ by
    by_cases hx : x < lam * t
    · rw [riemannShockWave_of_lt _ _ (by linarith [mul_lt_mul_of_pos_left hx hr]),
        riemannShockWave_of_lt _ _ hx]
    · have hle : lam * t ≤ x := not_lt.mp hx
      rw [riemannShockWave_of_le _ _ (by linarith [mul_le_mul_of_nonneg_left hle hr.le]),
        riemannShockWave_of_le _ _ hle]
  refine ⟨tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hx ↦
        (riemannShockWave_of_lt _ _ hx).symm),
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hx ↦
        (riemannShockWave_of_le _ _ (le_of_lt hx)).symm),
    fun _ _ ↦ tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ by
      simp [hshift r hr]),
    fun _ _ _ ↦ tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ by
      simp [hshift r hr])⟩

/-- Liu admissibility of a jump `(uMinus, uPlus; lam)` inside a state domain `U`: both states lie
in `U`, Rankine–Hugoniot holds, and either $u_- = u_+$ or `(uMinus, uPlus; lam)` lies at the
endpoint of a continuous preconnected Hugoniot curve in `U` satisfying Liu's E-condition. -/
def IsLiuAdmissibleJump {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (uMinus uPlus : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : Prop :=
  uMinus ∈ U ∧ uPlus ∈ U ∧ MeasureTheory.SatisfiesRankineHugoniot f lam uMinus uPlus ∧
    (uMinus = uPlus ∨
      ∃ (I : Set ℝ) (S : ℝ → EuclideanSpace ℝ (Fin n)) (σ : ℝ → ℝ) (sPlus : ℝ),
        IsPreconnected I ∧ ContinuousOn S I ∧ (∀ s ∈ I, S s ∈ U) ∧ S sPlus = uPlus ∧
        σ sPlus = lam ∧ SatisfiesLiuEConditionOnCurve f uMinus I S σ sPlus)

/-- Function-level definitional unfolding of `IsLiuAdmissibleJump`. -/
theorem isLiuAdmissibleJump_def {n : ℕ} :
    IsLiuAdmissibleJump (n := n) = fun U f uMinus uPlus lam ↦
      uMinus ∈ U ∧ uPlus ∈ U ∧ MeasureTheory.SatisfiesRankineHugoniot f lam uMinus uPlus ∧
        (uMinus = uPlus ∨
          ∃ (I : Set ℝ) (S : ℝ → EuclideanSpace ℝ (Fin n)) (σ : ℝ → ℝ) (sPlus : ℝ),
            IsPreconnected I ∧ ContinuousOn S I ∧ (∀ s ∈ I, S s ∈ U) ∧ S sPlus = uPlus ∧
            σ sPlus = lam ∧ SatisfiesLiuEConditionOnCurve f uMinus I S σ sPlus) := by rfl

/-- Definitional characterization of `IsLiuAdmissibleJump`. -/
@[simp, grind =] theorem isLiuAdmissibleJump_iff {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {uMinus uPlus : EuclideanSpace ℝ (Fin n)} {lam : ℝ} :
    IsLiuAdmissibleJump U f uMinus uPlus lam ↔
      uMinus ∈ U ∧ uPlus ∈ U ∧ MeasureTheory.SatisfiesRankineHugoniot f lam uMinus uPlus ∧
        (uMinus = uPlus ∨
          ∃ (I : Set ℝ) (S : ℝ → EuclideanSpace ℝ (Fin n)) (σ : ℝ → ℝ) (sPlus : ℝ),
            IsPreconnected I ∧ ContinuousOn S I ∧ (∀ s ∈ I, S s ∈ U) ∧ S sPlus = uPlus ∧
            σ sPlus = lam ∧ SatisfiesLiuEConditionOnCurve f uMinus I S σ sPlus) := by rfl

/-- Every trivial zero-amplitude jump `(u, u; lam)` in `U` is Liu admissible. -/
theorem isLiuAdmissibleJump_self {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) (lam : ℝ) :
    IsLiuAdmissibleJump U f u u lam :=
  ⟨hu, hu, by simp [MeasureTheory.satisfiesRankineHugoniot_iff], Or.inl rfl⟩

/-- Weak solution `u` of $\partial_t u + \partial_x f(u) = 0$ on $[0, \infty) \times \mathbb{R}$
taking values in `U` with initial datum `uBar` attained in $L^1_{\mathrm{loc}}$ such that at
almost every positive time $\tau > 0$ and every $\xi \in \mathbb{R}$, `u` admits a local Riemann
blowup whose jump is Liu admissible. -/
def IsLiuAdmissibleWeakSolOn {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (uBar : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ t ≥ 0, ∀ x : ℝ, u t x ∈ U) ∧ (∀ x : ℝ, u 0 x = uBar x) ∧
    (∀ K : Set ℝ, IsCompact K → Tendsto
      (fun t ↦ eLpNorm (fun x ↦ u t x - uBar x) 1 (volume.restrict K))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    MeasureTheory.IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) f
      (Function.uncurry u) ∧
    ∃ N : Set ℝ, volume N = 0 ∧ ∀ τ > 0, τ ∉ N → ∀ ξ : ℝ, ∃ uMinus uPlus lam,
      HasLocalRiemannBlowupAt u τ ξ uMinus uPlus lam ∧
        IsLiuAdmissibleJump U f uMinus uPlus lam

/-- Function-level definitional unfolding of `IsLiuAdmissibleWeakSolOn`. -/
theorem isLiuAdmissibleWeakSolOn_def {n : ℕ} :
    IsLiuAdmissibleWeakSolOn (n := n) = fun U f uBar u ↦
      (∀ t ≥ 0, ∀ x : ℝ, u t x ∈ U) ∧ (∀ x : ℝ, u 0 x = uBar x) ∧
        (∀ K : Set ℝ, IsCompact K → Tendsto
          (fun t ↦ eLpNorm (fun x ↦ u t x - uBar x) 1 (volume.restrict K))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
        MeasureTheory.IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) f
          (Function.uncurry u) ∧
        ∃ N : Set ℝ, volume N = 0 ∧ ∀ τ > 0, τ ∉ N → ∀ ξ : ℝ, ∃ uMinus uPlus lam,
          HasLocalRiemannBlowupAt u τ ξ uMinus uPlus lam ∧
            IsLiuAdmissibleJump U f uMinus uPlus lam := by rfl

/-- Definitional characterization of `IsLiuAdmissibleWeakSolOn`. -/
@[simp, grind =] theorem isLiuAdmissibleWeakSolOn_iff {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {uBar : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} :
    IsLiuAdmissibleWeakSolOn U f uBar u ↔
      (∀ t ≥ 0, ∀ x : ℝ, u t x ∈ U) ∧ (∀ x : ℝ, u 0 x = uBar x) ∧
        (∀ K : Set ℝ, IsCompact K → Tendsto
          (fun t ↦ eLpNorm (fun x ↦ u t x - uBar x) 1 (volume.restrict K))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
        MeasureTheory.IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) f
          (Function.uncurry u) ∧
        ∃ N : Set ℝ, volume N = 0 ∧ ∀ τ > 0, τ ∉ N → ∀ ξ : ℝ, ∃ uMinus uPlus lam,
          HasLocalRiemannBlowupAt u τ ξ uMinus uPlus lam ∧
            IsLiuAdmissibleJump U f uMinus uPlus lam := by rfl

end ShockProfilesAndLiu

/-! ### Section 4: Positive and Negative Non-Degenerate Witnesses -/

section Witnesses

/-- Non-degenerate positive witness of `IsMajdaPegoStrictlyStableAt` in dimension $2$ from
$A = \mathrm{diag}(-1, 2)$, $B = \mathrm{diag}(1, 3)$, and $c_2 = 1$. -/
theorem exists_isMajdaPegoStrictlyStableAt_fin2 :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (c₂ : ℝ), IsMajdaPegoStrictlyStableAt A B c₂ := by
  obtain ⟨A, B, lam, mu, l, r, h⟩ := exists_isCommutingHyperbolicViscousOn_fin2
  exact ⟨A 0, B 0, 1, isMajdaPegoStrictlyStableAt_of_commutingOn h (Set.mem_univ 0)⟩

/-- Negative witness in dimension $2$: $A = \mathrm{diag}(-1, 2)$ with indefinite viscosity
$B = \mathrm{diag}(-1, 1)$ fails Majda–Pego strict stability for every $c_2 \in \mathbb{R}$. -/
theorem exists_not_isMajdaPegoStrictlyStableAt_fin2 :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ), ∀ c₂ : ℝ, ¬ IsMajdaPegoStrictlyStableAt A B c₂ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 2]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
  refine ⟨A, B, fun c₂ h ↦ ?_⟩
  let v : Fin 2 → ℂ := ![1, 0]
  have hv : v ≠ 0 := fun h0 ↦ one_ne_zero (congr_fun h0 0)
  have heig : viscousSymbolMatrix A B 1 *ᵥ v = ((1 : ℂ) + Complex.I) • v := by
    ext i; fin_cases i <;> simp [A, B, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hre := h.re_eigval_le hv heig
  simp only [Complex.add_re, Complex.one_re, Complex.I_re, add_zero, one_pow, mul_one] at hre
  linarith [h.lowerBound_pos]

/-- Positive non-degenerate compressive shock witness for `IsLiuAdmissibleJump` on the $2 \times 2$
Burgers–advection system $f(u_0, u_1) = (u_0^2 / 2, 2 u_1)$ with $u_- = (1, 0)$, $u_+ = (0, 0)$,
and $\lambda = 1 / 2$. -/
theorem exists_isLiuAdmissibleJump_fin2 :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (uMinus uPlus : EuclideanSpace ℝ (Fin 2)) (lam : ℝ),
      uMinus ≠ uPlus ∧ IsLiuAdmissibleJump U f uMinus uPlus lam := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ (u 0 ^ 2 / 2) • e0 + (2 * u 1) • e1
  let S : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (1 + s) • e0
  let σ : ℝ → ℝ := fun s ↦ 1 + s / 2
  have hne : e0 ≠ 0 := fun h0 ↦ by
    have := congr_fun (congr_arg WithLp.ofLp h0) 0; simp [e0] at this
  have hrh : ∀ s : ℝ, MeasureTheory.SatisfiesRankineHugoniot f (σ s) e0 (S s) := fun s ↦ by
    rw [MeasureTheory.satisfiesRankineHugoniot_iff]
    ext i; fin_cases i
    · simp [f, S, σ, e0, e1]; ring
    · simp [f, S, σ, e0, e1]
  refine ⟨Set.univ, f, e0, 0, 1 / 2, hne, trivial, trivial, ?_, Or.inr ?_⟩
  · have h := hrh (-1)
    rwa [show S (-1) = 0 by simp [S], show σ (-1) = 1 / 2 by norm_num [σ]] at h
  · refine ⟨Set.univ, S, σ, -1, isPreconnected_univ,
      ((continuous_const.add continuous_id).smul continuous_const).continuousOn,
      fun _ _ ↦ trivial, by simp [S], by norm_num [σ],
      ⟨trivial, by simp [S], fun s _ ↦ hrh s⟩, trivial, fun s _ hs ↦ ?_⟩
    rcases MeasureTheory.strictlyBetween_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · dsimp only [σ]; linarith

/-- Negative expansion-shock witness refuting `SatisfiesLiuEConditionOnCurve` on the $2 \times 2$
Burgers–advection system $f(u_0, u_1) = (u_0^2 / 2, 2 u_1)$ with $u_- = (0, 0)$ and
$u_+ = (1, 0)$. -/
theorem exists_not_satisfiesLiuEConditionOnCurve_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (uMinus : EuclideanSpace ℝ (Fin 2)) (I : Set ℝ)
      (S : ℝ → EuclideanSpace ℝ (Fin 2)) (σ : ℝ → ℝ) (sPlus : ℝ),
      IsHugoniotCurveAt f uMinus I S σ ∧ sPlus ∈ I ∧ S sPlus ≠ uMinus ∧
      ¬ SatisfiesLiuEConditionOnCurve f uMinus I S σ sPlus := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ (u 0 ^ 2 / 2) • e0 + (2 * u 1) • e1
  let S : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ s • e0
  let σ : ℝ → ℝ := fun s ↦ s / 2
  have hcurve : IsHugoniotCurveAt f 0 Set.univ S σ := by
    refine ⟨trivial, by simp [S], fun s _ ↦ ?_⟩
    rw [MeasureTheory.satisfiesRankineHugoniot_iff]
    ext i; fin_cases i
    · simp [f, S, σ, e0, e1]; ring
    · simp [f, S, σ, e0, e1]
  have hne : S 1 ≠ 0 := fun h0 ↦ by
    have := congr_fun (congr_arg WithLp.ofLp h0) 0; simp [S, e0] at this
  refine ⟨f, 0, Set.univ, S, σ, 1, hcurve, trivial, hne, fun hliu ↦ ?_⟩
  have hmid := hliu.speed_le (s := 1 / 2) trivial (Or.inl ⟨by norm_num, by norm_num⟩)
  norm_num [σ] at hmid

/-- Non-constant smooth travelling-wave witness for `IsLiuAdmissibleWeakSolOn` on
`EuclideanSpace ℝ (Fin 2)` for linear advection $f(u_0, u_1) = (u_0, 2 u_1)$ with
$u(t, x) = (\sin(x - t), \sin(x - 2 t))$. -/
theorem exists_isLiuAdmissibleWeakSolOn_fin2 :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (uBar : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      IsLiuAdmissibleWeakSolOn U f uBar u ∧ u 0 0 ≠ u 0 1 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ v 0 • e0 + (2 * v 1) • e1
  let u : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t x ↦ Real.sin (x - t) • e0 + Real.sin (x - 2 * t) • e1
  have hu_cont : Continuous (Function.uncurry u) :=
    ((Real.continuous_sin.comp (continuous_snd.sub continuous_fst)).smul continuous_const).add
      ((Real.continuous_sin.comp
        (continuous_snd.sub (continuous_const.mul continuous_fst))).smul continuous_const)
  have hf_cont : Continuous f :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.smul continuous_const).add
      ((continuous_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).smul continuous_const)
  refine ⟨Set.univ, f, u 0, u, ?_, ?_⟩
  · refine ⟨fun _ _ _ ↦ trivial, fun _ ↦ rfl, ?_, ?_, ∅, measure_empty, fun τ _ _ ξ ↦
        ⟨u τ ξ, u τ ξ, 0, hasLocalRiemannBlowupAt_of_continuous hu_cont τ ξ 0,
          isLiuAdmissibleJump_self f trivial 0⟩⟩
    · intro K hK
      have hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun x ↦ u t x - u 0 x) (volume.restrict K) :=
        fun t ↦ ((hu_cont.comp (continuous_const.prodMk continuous_id)).sub
          (hu_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      refine tendsto_eLpNorm_restrict_of_uniform hK.measurableSet hK.measure_lt_top hmeas
        fun ε hε ↦ ?_
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ε / 3)] with t ht x _
      have hsub : u t x - u 0 x = (Real.sin (x - t) - Real.sin x) • e0 +
          (Real.sin (x - 2 * t) - Real.sin x) • e1 := by simp [u]; module
      have hs1 : |Real.sin (x - t) - Real.sin x| ≤ t :=
        (Real.abs_sin_sub_sin_le (x - t) x).trans_eq (by
          rw [show x - t - x = -t by ring, abs_neg, abs_of_pos ht.1])
      have hs2 : |Real.sin (x - 2 * t) - Real.sin x| ≤ 2 * t :=
        (Real.abs_sin_sub_sin_le (x - 2 * t) x).trans_eq (by
          rw [show x - 2 * t - x = -(2 * t) by ring, abs_neg, abs_of_pos (by linarith [ht.1])])
      rw [hsub]
      calc ‖(Real.sin (x - t) - Real.sin x) • e0 +
            (Real.sin (x - 2 * t) - Real.sin x) • e1‖
          ≤ ‖(Real.sin (x - t) - Real.sin x) • e0‖ +
              ‖(Real.sin (x - 2 * t) - Real.sin x) • e1‖ := norm_add_le _ _
        _ = |Real.sin (x - t) - Real.sin x| + |Real.sin (x - 2 * t) - Real.sin x| := by
              simp [e0, e1, norm_smul, PiLp.norm_single]
        _ ≤ ε := by linarith [ht.2]
    · refine ⟨hu_cont.locallyIntegrable.locallyIntegrableOn _,
        (hf_cont.comp hu_cont).locallyIntegrable.locallyIntegrableOn _, fun φ hφ ↦ ?_⟩
      let g0 : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ Real.sin s • e0
      let g1 : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ Real.sin s • e1
      have hg0_cont : Continuous g0 := Real.continuous_sin.smul continuous_const
      have hg1_cont : Continuous g1 := Real.continuous_sin.smul continuous_const
      have hg0_bd : ∀ s, ‖g0 s‖ ≤ 1 := fun s ↦ by
        simpa [g0, e0, norm_smul, PiLp.norm_single] using Real.abs_sin_le_one s
      have hg1_bd : ∀ s, ‖g1 s‖ ≤ 1 := fun s ↦ by
        simpa [g1, e1, norm_smul, PiLp.norm_single] using Real.abs_sin_le_one s
      have hsplit : ∀ p : ℝ × ℝ,
          deriv (fun t ↦ φ (t, p.2)) p.1 • Function.uncurry u p +
            deriv (fun x ↦ φ (p.1, x)) p.2 • f (Function.uncurry u p) =
          (deriv (fun t ↦ φ (t, p.2)) p.1 + 1 * deriv (fun x ↦ φ (p.1, x)) p.2) •
              g0 (p.2 - 1 * p.1) +
            (deriv (fun t ↦ φ (t, p.2)) p.1 + 2 * deriv (fun x ↦ φ (p.1, x)) p.2) •
              g1 (p.2 - 2 * p.1) := fun p ↦ by
        have hfu : f (Function.uncurry u p) =
            g0 (p.2 - 1 * p.1) + (2 : ℝ) • g1 (p.2 - 2 * p.1) := by
          ext i; fin_cases i <;> simp [Function.uncurry, f, u, g0, g1, e0, e1]
        have hup : Function.uncurry u p = g0 (p.2 - 1 * p.1) + g1 (p.2 - 2 * p.1) := by
          simp [Function.uncurry, u, g0, g1]
        rw [hfu, hup]; module
      have hint : ∀ (c : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin 2)), Continuous g → (∀ s, ‖g s‖ ≤ 1) →
          IntegrableOn (fun p : ℝ × ℝ ↦
            (deriv (fun t ↦ φ (t, p.2)) p.1 + c * deriv (fun x ↦ φ (p.1, x)) p.2) •
              g (p.2 - c * p.1)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := fun c g hgc hgb ↦
        (((MeasureTheory.integrable_deriv_t_smoothCompactTest hφ).add
          ((MeasureTheory.integrable_deriv_x_smoothCompactTest hφ).const_mul c)).smul_of_top_left
          (memLp_top_of_bound (hgc.comp
            (continuous_snd.sub (continuous_const.mul continuous_fst))).aestronglyMeasurable 1
            (Eventually.of_forall fun p ↦ hgb _))).integrableOn
      simp_rw [hsplit]
      rw [integral_add (hint 1 g0 hg0_cont hg0_bd) (hint 2 g1 hg1_cont hg1_bd),
        MeasureTheory.integral_traveling_weak_zero 1 hφ hg0_cont.aestronglyMeasurable
          (Eventually.of_forall hg0_bd),
        MeasureTheory.integral_traveling_weak_zero 2 hφ hg1_cont.aestronglyMeasurable
          (Eventually.of_forall hg1_bd), add_zero]
  · intro heq
    have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0
    simp [u, e0, e1] at h0
    exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne' h0.symm

end Witnesses

end ConservationLaw

end
