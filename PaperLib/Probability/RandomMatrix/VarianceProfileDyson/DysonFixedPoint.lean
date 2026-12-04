module

public import PaperLib.Probability.RandomMatrix.VarianceProfileDyson.HlnResolvent
public import Mathlib.Analysis.RCLike.Sqrt

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.Sqrt

/-!
# Cut-Plane Square Root, Poincaré Contraction, and Bipartite Dyson Fixed Point

Constructs the canonical solution `(T_p(z), T̃_n(z))` of the coupled bipartite Dyson system for a
rectangular variance-profile matrix `γ : Matrix (Fin n) (Fin p) ℝ` across the cut complex plane
`ℂ \ [0, ∞)` (`TauCeti.extNonnegReals`):

* The canonical upper-half-plane square root `ProbabilityTheory.dysonZeta` (`ζ(z) = i √(-z)`),
  satisfying `ζ(z)² = z`, `0 < Im(ζ(z)) ↔ z ∈ ℂ \ [0, ∞)`, conjugation symmetry
  `ζ(conj z) = -conj(ζ(z))`, holomorphy on `ℂ \ [0, ∞)`, and the cone bridge identity.
* Bipartite Dyson solution predicate `ProbabilityTheory.IsBipartiteDysonSol`.
* Existence and cone uniqueness via Poincaré hyperbolic contraction on `(Fin p → ℍ)`, yielding
  `ProbabilityTheory.dysonRightEntry`, `ProbabilityTheory.dysonLeftEntry`,
  `ProbabilityTheory.dysonRightSol`, `ProbabilityTheory.dysonLeftSol`.
* Picard iteration `ProbabilityTheory.dysonPicard`, uniform convergence on cut-plane balls, and
  holomorphy of `z ↦ T_p(z)` and `z ↦ T̃_n(z)` on `ℂ \ [0, ∞)`.

## Main declarations

* `ProbabilityTheory.dysonZeta`, `ProbabilityTheory.dysonZeta_sq`,
  `ProbabilityTheory.dysonZeta_im_pos_iff`, `ProbabilityTheory.dysonZeta_conj`,
  `ProbabilityTheory.analyticOnNhd_dysonZeta`.
* `ProbabilityTheory.IsBipartiteDysonSol`, `ProbabilityTheory.dysonRightEntry`,
  `ProbabilityTheory.dysonLeftEntry`, `ProbabilityTheory.dysonRightSol`,
  `ProbabilityTheory.dysonLeftSol`.
* `ProbabilityTheory.isBipartiteDysonSol_dysonEntry`,
  `ProbabilityTheory.eq_dysonEntry_of_isBipartiteDysonSol_zeta`,
  `ProbabilityTheory.dysonPicard`, `ProbabilityTheory.tendsto_dysonPicard`,
  `ProbabilityTheory.analyticOnNhd_dysonRightEntry`,
  `ProbabilityTheory.analyticOnNhd_dysonLeftEntry`,
  `ProbabilityTheory.analyticOnNhd_dysonRightSol`,
  `ProbabilityTheory.analyticOnNhd_dysonLeftSol`.
-/

public section
noncomputable section

open Complex Filter Set Topology
open scoped ComplexConjugate ComplexOrder Matrix NNReal UpperHalfPlane

namespace ProbabilityTheory

/-! ### Canonical cut-plane square root `ζ(z) = i √(-z)` -/

section CutPlaneZeta

/-- Canonical upper-half-plane square root `ζ(z) = i * √(-z)` on `ℂ \ [0, ∞)`. -/
def dysonZeta (z : ℂ) : ℂ := I * Complex.sqrt (-z)

/-- Definitional expansion of `ProbabilityTheory.dysonZeta`. -/
theorem dysonZeta_def (z : ℂ) : dysonZeta z = I * Complex.sqrt (-z) := by rfl

/-- `dysonZeta z ^ 2 = z` everywhere on `ℂ`. -/
@[simp] theorem dysonZeta_sq (z : ℂ) : dysonZeta z ^ 2 = z := by
  rw [dysonZeta_def, mul_pow, Complex.I_sq, Complex.sq_sqrt]; ring

/-- `(dysonZeta z).im = (Complex.sqrt (-z)).re`. -/
@[simp] theorem dysonZeta_im (z : ℂ) : (dysonZeta z).im = (Complex.sqrt (-z)).re := by
  simp [dysonZeta_def]

/-- `(dysonZeta z).re = -(Complex.sqrt (-z)).im`. -/
@[simp] theorem dysonZeta_re (z : ℂ) : (dysonZeta z).re = -(Complex.sqrt (-z)).im := by
  simp [dysonZeta_def]

/-- `0 < (dysonZeta z).im` if and only if `z ∈ TauCeti.extNonnegReals`. -/
@[grind =] theorem dysonZeta_im_pos_iff {z : ℂ} :
    0 < (dysonZeta z).im ↔ z ∈ TauCeti.extNonnegReals := by
  rw [dysonZeta_im, Complex.sqrt_re_pos_iff, TauCeti.extNonnegReals_def]
  rfl

/-- `0 < (dysonZeta z).im` on `TauCeti.extNonnegReals`. -/
theorem dysonZeta_im_pos {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) : 0 < (dysonZeta z).im :=
  dysonZeta_im_pos_iff.mpr hz

/-- `dysonZeta z ≠ 0` on `TauCeti.extNonnegReals`. -/
theorem dysonZeta_ne_zero {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) : dysonZeta z ≠ 0 := by
  intro h0; have him := dysonZeta_im_pos hz; simp [h0] at him

/-- Exact identity `2 * Re(ζ(z)) * Im(ζ(z)) = Im(z)` for every `z : ℂ`. -/
theorem two_mul_re_mul_im_dysonZeta (z : ℂ) :
    2 * (dysonZeta z).re * (dysonZeta z).im = z.im := by
  have him := congrArg Complex.im (dysonZeta_sq z)
  rw [sq, Complex.mul_im] at him
  linarith

/-- On `ℂ₊`, `0 < (dysonZeta z).re`. -/
theorem dysonZeta_re_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (dysonZeta z).re := by
  have him : 0 < (dysonZeta z).im :=
    dysonZeta_im_pos (TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne')
  have hprod := two_mul_re_mul_im_dysonZeta z
  nlinarith

/-- On `ℂ₋`, `(dysonZeta z).re < 0`. -/
theorem dysonZeta_re_neg_of_im_neg {z : ℂ} (hz : z.im < 0) : (dysonZeta z).re < 0 := by
  have him : 0 < (dysonZeta z).im :=
    dysonZeta_im_pos (TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne)
  have hprod := two_mul_re_mul_im_dysonZeta z
  nlinarith

/-- On `(-∞, 0]`, `dysonZeta (-lam) = I * √lam`. -/
theorem dysonZeta_neg_ofReal {lam : ℝ} (hlam : 0 ≤ lam) :
    dysonZeta (-(lam : ℂ)) = I * (Real.sqrt lam : ℂ) := by
  rw [dysonZeta_def, neg_neg, Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hlam),
    Complex.ofReal_re]

/-- Uniqueness of upper-half-plane square roots: `0 < w.im` and `w^2 = z` implies `w = ζ(z)`. -/
theorem eq_dysonZeta_of_sq_eq {z w : ℂ} (hw : 0 < w.im) (hsq : w ^ 2 = z) :
    w = dysonZeta z := by
  have hz : z ∈ TauCeti.extNonnegReals := by
    rw [TauCeti.mem_extNonnegReals_iff]
    have hre : z.re = w.re ^ 2 - w.im ^ 2 := by
      have h := congrArg Complex.re hsq; rw [sq, Complex.mul_re] at h; linarith
    have him : z.im = 2 * w.re * w.im := by
      have h := congrArg Complex.im hsq; rw [sq, Complex.mul_im] at h; linarith
    by_cases hre0 : w.re = 0
    · left; rw [hre, hre0]; nlinarith
    · right; rw [him]; exact mul_ne_zero (mul_ne_zero two_ne_zero hre0) hw.ne'
  have hfac : (w - dysonZeta z) * (w + dysonZeta z) = 0 := by
    linear_combination hsq - dysonZeta_sq z
  have hne : w + dysonZeta z ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    rw [Complex.add_im, Complex.zero_im] at him
    linarith [dysonZeta_im_pos hz]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)

/-- Conjugation symmetry `dysonZeta (conj z) = -conj (dysonZeta z)` on `extNonnegReals`. -/
@[simp] theorem dysonZeta_conj {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    dysonZeta (conj z) = -conj (dysonZeta z) := by
  refine (eq_dysonZeta_of_sq_eq (z := conj z) (w := -conj (dysonZeta z)) ?_ ?_).symm
  · simpa using dysonZeta_im_pos hz
  · rw [neg_sq, ← map_pow, dysonZeta_sq]

/-- Complex derivative of `dysonZeta` on `TauCeti.extNonnegReals`. -/
theorem hasDerivAt_dysonZeta {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    HasDerivAt dysonZeta ((2 * dysonZeta z)⁻¹) z := by
  have hslit : -z ∈ slitPlane := by simpa [TauCeti.extNonnegReals_def] using hz
  have hd_neg : HasDerivAt (fun w : ℂ ↦ -w) (-1) z := (hasDerivAt_id z).neg
  have hd_sqrt : HasDerivAt (fun w : ℂ ↦ Complex.sqrt (-w))
      ((1 / 2 : ℂ) * (-z) ^ ((1 / 2 : ℂ) - 1) * (-1)) z := by
    simpa only [Complex.sqrt, one_div] using hd_neg.cpow_const hslit
  have hd_mul := hd_sqrt.const_mul I
  have hfun : (fun w : ℂ ↦ I * Complex.sqrt (-w)) = dysonZeta :=
    funext fun w ↦ (dysonZeta_def w).symm
  rw [hfun] at hd_mul
  refine hd_mul.congr_deriv ?_
  have hpow : (-z) ^ ((1 / 2 : ℂ) - 1) = (Complex.sqrt (-z))⁻¹ := by
    rw [Complex.sqrt, show (1 / 2 : ℂ) - 1 = -(2⁻¹ : ℂ) by norm_num, Complex.cpow_neg]
  rw [hpow, dysonZeta_def]
  calc I * ((1 / 2 : ℂ) * (Complex.sqrt (-z))⁻¹ * -1)
      = -(I * (2 * Complex.sqrt (-z))⁻¹) := by ring
    _ = (2 * (I * Complex.sqrt (-z)))⁻¹ := by
        have hI2 : I⁻¹ = -I := Complex.inv_I
        simp only [mul_inv, hI2]; ring

/-- `dysonZeta` is holomorphic on `TauCeti.extNonnegReals`. -/
theorem analyticOnNhd_dysonZeta : AnalyticOnNhd ℂ dysonZeta TauCeti.extNonnegReals :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (hasDerivAt_dysonZeta hz).differentiableAt.differentiableWithinAt)
    TauCeti.isOpen_extNonnegReals

/-- Cone bridge identity: `2 * Re(ζ(z)) * Im(ζ(z) * T) = ‖ζ(z)‖² * Im(T) + Im(z * T)`. -/
theorem dysonZeta_cone_identity (z T : ℂ) :
    2 * (dysonZeta z).re * (dysonZeta z * T).im =
      ‖dysonZeta z‖ ^ 2 * T.im + (z * T).im := by
  have hzre : z.re = (dysonZeta z).re ^ 2 - (dysonZeta z).im ^ 2 := by
    have h := congrArg Complex.re (dysonZeta_sq z); rw [sq, Complex.mul_re] at h; linarith
  have hzim : z.im = 2 * (dysonZeta z).re * (dysonZeta z).im :=
    (two_mul_re_mul_im_dysonZeta z).symm
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_im, Complex.mul_im, hzre, hzim]
  ring

end CutPlaneZeta

/-! ### Bipartite Dyson system and Poincaré contraction -/

section DysonDef

/-- A pair `(T, T̃)` solves the coupled bipartite Dyson system at `z` for variance profile
`γ : Matrix (Fin n) (Fin p) ℝ` if all denominators are nonzero and both equations hold. -/
def IsBipartiteDysonSol {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (z : ℂ)
    (T : Fin p → ℂ) (Ttilde : Fin n → ℂ) : Prop :=
  (∀ j : Fin p,
      z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * Ttilde i) ≠ 0 ∧
        T j = -(z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * Ttilde i))⁻¹) ∧
    (∀ i : Fin n,
      z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * T j) ≠ 0 ∧
        Ttilde i = -(z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * T j))⁻¹)

/-- Definitional expansion of `ProbabilityTheory.IsBipartiteDysonSol`. -/
theorem isBipartiteDysonSol_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (z : ℂ)
    (T : Fin p → ℂ) (Ttilde : Fin n → ℂ) :
    IsBipartiteDysonSol γ z T Ttilde =
      ((∀ j : Fin p,
          z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * Ttilde i) ≠ 0 ∧
            T j = -(z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * Ttilde i))⁻¹) ∧
        (∀ i : Fin n,
          z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * T j) ≠ 0 ∧
            Ttilde i = -(z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * T j))⁻¹)) := by rfl

/-- Characterization of `ProbabilityTheory.IsBipartiteDysonSol`. -/
@[simp, grind =] theorem isBipartiteDysonSol_iff {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (z : ℂ) (T : Fin p → ℂ) (Ttilde : Fin n → ℂ) :
    IsBipartiteDysonSol γ z T Ttilde ↔
      (∀ j : Fin p,
          z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * Ttilde i) ≠ 0 ∧
            T j = -(z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * Ttilde i))⁻¹) ∧
        (∀ i : Fin n,
          z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * T j) ≠ 0 ∧
            Ttilde i = -(z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * T j))⁻¹) := Iff.rfl

end DysonDef

section PoincareContraction

private def invN (n : ℕ) : ℝ := (n : ℝ)⁻¹

private lemma invN_nonneg (n : ℕ) : 0 ≤ invN n := by dsimp [invN]; positivity

private def maxVarSqNN {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) : ℝ≥0 :=
  Finset.univ.sup fun ij : Fin n × Fin p ↦ ⟨(γ ij.1 ij.2) ^ 2, sq_nonneg _⟩

private def maxVarSq {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (maxVarSqNN γ : ℝ)

private lemma maxVarSq_nonneg {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) : 0 ≤ maxVarSq γ :=
  (maxVarSqNN γ).coe_nonneg

private lemma sq_le_maxVarSq {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (j : Fin p) :
    (γ i j) ^ 2 ≤ maxVarSq γ :=
  Finset.le_sup (f := fun ij : Fin n × Fin p ↦ (⟨(γ ij.1 ij.2) ^ 2, sq_nonneg _⟩ : ℝ≥0))
    (Finset.mem_univ (i, j))

private lemma inv_neg_im_pos (w : ℂ) (hw : 0 < w.im) : 0 < (-(w⁻¹)).im := by
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hw (Complex.normSq_pos.mpr fun h0 ↦ by simp [h0] at hw)

private lemma invN_mul_weightedSum_im_nonneg {m : ℕ} (n : ℕ) (c : Fin m → ℝ) (hc : ∀ k, 0 ≤ c k)
    (v : Fin m → ℂ) (hv : ∀ k, 0 ≤ (v k).im) :
    0 ≤ ((invN n : ℂ) * ∑ k : Fin m, (c k : ℂ) * v k).im := by
  rw [Complex.im_ofReal_mul, Complex.im_sum]
  exact mul_nonneg (invN_nonneg n) (Finset.sum_nonneg fun k _ ↦ by
    rw [Complex.im_ofReal_mul]; exact mul_nonneg (hc k) (hv k))

private lemma zeta_add_den_im_pos {m : ℕ} (n : ℕ) (ζ : ℍ) (c : Fin m → ℝ) (hc : ∀ k, 0 ≤ c k)
    (v : Fin m → ℂ) (hv : ∀ k, 0 ≤ (v k).im) :
    0 < ((ζ : ℂ) + (invN n : ℂ) * ∑ k : Fin m, (c k : ℂ) * v k).im := by
  rw [Complex.add_im, UpperHalfPlane.coe_im]
  exact add_pos_of_pos_of_nonneg ζ.im_pos (invN_mul_weightedSum_im_nonneg n c hc v hv)

private lemma zeta_add_den_norm_neg_inv_le {m : ℕ} (n : ℕ) (ζ : ℍ) (c : Fin m → ℝ)
    (hc : ∀ k, 0 ≤ c k) (v : Fin m → ℂ) (hv : ∀ k, 0 ≤ (v k).im) :
    ‖-((ζ : ℂ) + (invN n : ℂ) * ∑ k : Fin m, (c k : ℂ) * v k)⁻¹‖ ≤ ζ.im⁻¹ := by
  have him : ζ.im ≤ ((ζ : ℂ) + (invN n : ℂ) * ∑ k : Fin m, (c k : ℂ) * v k).im := by
    rw [Complex.add_im, UpperHalfPlane.coe_im]
    linarith [invN_mul_weightedSum_im_nonneg n c hc v hv]
  rw [norm_neg, norm_inv]
  exact inv_anti₀ ζ.im_pos (him.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _)))

private lemma dysonTildePsi_den_im_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ)
    (u : Fin p → ℍ) (i : Fin n) :
    0 < ((ζ : ℂ) + (invN n : ℂ) *
      ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * (u j : ℂ)).im :=
  zeta_add_den_im_pos n ζ (fun j ↦ (γ i j) ^ 2) (fun _ ↦ sq_nonneg _)
    (fun j ↦ (u j : ℂ)) (fun j ↦ (u j).im_pos.le)

private def dysonTildePsi {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ)
    (u : Fin p → ℍ) (i : Fin n) : ℍ :=
  ⟨-((ζ : ℂ) + (invN n : ℂ) *
      ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * (u j : ℂ))⁻¹,
    inv_neg_im_pos _ (dysonTildePsi_den_im_pos γ ζ u i)⟩

private lemma dysonPhi_den_im_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ)
    (u : Fin p → ℍ) (j : Fin p) :
    0 < ((ζ : ℂ) + (invN n : ℂ) *
      ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * (dysonTildePsi γ ζ u i : ℂ)).im :=
  zeta_add_den_im_pos n ζ (fun i ↦ (γ i j) ^ 2) (fun _ ↦ sq_nonneg _)
    (fun i ↦ (dysonTildePsi γ ζ u i : ℂ)) (fun i ↦ (dysonTildePsi γ ζ u i).im_pos.le)

private def dysonPhi {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ)
    (u : Fin p → ℍ) (j : Fin p) : ℍ :=
  ⟨-((ζ : ℂ) + (invN n : ℂ) *
      ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * (dysonTildePsi γ ζ u i : ℂ))⁻¹,
    inv_neg_im_pos _ (dysonPhi_den_im_pos γ ζ u j)⟩

private lemma dysonTildePsi_norm_le {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ)
    (u : Fin p → ℍ) (i : Fin n) :
    ‖(dysonTildePsi γ ζ u i : ℂ)‖ ≤ ζ.im⁻¹ :=
  zeta_add_den_norm_neg_inv_le n ζ (fun j ↦ (γ i j) ^ 2) (fun _ ↦ sq_nonneg _)
    (fun j ↦ (u j : ℂ)) (fun j ↦ (u j).im_pos.le)

private lemma dysonPhi_norm_le {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ)
    (u : Fin p → ℍ) (j : Fin p) :
    ‖(dysonPhi γ ζ u j : ℂ)‖ ≤ ζ.im⁻¹ :=
  zeta_add_den_norm_neg_inv_le n ζ (fun i ↦ (γ i j) ^ 2) (fun _ ↦ sq_nonneg _)
    (fun i ↦ (dysonTildePsi γ ζ u i : ℂ)) (fun i ↦ (dysonTildePsi γ ζ u i).im_pos.le)

private lemma dysonPhi_im_ge {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ)
    (u : Fin p → ℍ) (j : Fin p) :
    ζ.im / (‖(ζ : ℂ)‖ + maxVarSq γ / ζ.im) ^ 2 ≤ (dysonPhi γ ζ u j).im := by
  set w : ℂ := (invN n : ℂ) *
    ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * (dysonTildePsi γ ζ u i : ℂ)
  have hw_im : 0 ≤ w.im := invN_mul_weightedSum_im_nonneg n (fun i ↦ (γ i j) ^ 2)
    (fun _ ↦ sq_nonneg _) (fun i ↦ (dysonTildePsi γ ζ u i : ℂ))
    (fun i ↦ (dysonTildePsi γ ζ u i).im_pos.le)
  have hw_norm : ‖w‖ ≤ maxVarSq γ / ζ.im := by
    dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (invN_nonneg n)]
    have hsum : ‖∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * (dysonTildePsi γ ζ u i : ℂ)‖ ≤
        ∑ _i : Fin n, maxVarSq γ * ζ.im⁻¹ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (sq_le_maxVarSq γ i j) (dysonTildePsi_norm_le γ ζ u i) (norm_nonneg _)
        (maxVarSq_nonneg γ)
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    by_cases hn : n = 0
    · subst hn; simp [invN, div_nonneg (maxVarSq_nonneg γ) ζ.im_pos.le]
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      calc invN n * ‖∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * (dysonTildePsi γ ζ u i : ℂ)‖
          ≤ invN n * ((n : ℝ) * (maxVarSq γ * ζ.im⁻¹)) :=
            mul_le_mul_of_nonneg_left hsum (invN_nonneg n)
        _ = maxVarSq γ / ζ.im := by
            rw [invN, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul, div_eq_mul_inv]
  have hden_norm : ‖(ζ : ℂ) + w‖ ≤ ‖(ζ : ℂ)‖ + maxVarSq γ / ζ.im :=
    (norm_add_le _ _).trans (add_le_add_right hw_norm _)
  have hden_sq : Complex.normSq ((ζ : ℂ) + w) ≤ (‖(ζ : ℂ)‖ + maxVarSq γ / ζ.im) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hden_norm 2
  have him_den : ζ.im ≤ ((ζ : ℂ) + w).im := by
    rw [Complex.add_im, UpperHalfPlane.coe_im]; linarith
  have hden_pos : 0 < Complex.normSq ((ζ : ℂ) + w) :=
    Complex.normSq_pos.mpr fun h0 ↦ by have := him_den; simp [h0] at this; linarith [ζ.im_pos]
  change ζ.im / (‖(ζ : ℂ)‖ + maxVarSq γ / ζ.im) ^ 2 ≤ (-((ζ : ℂ) + w)⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_le_div₀ (ζ.im_pos.le.trans him_den) him_den hden_pos hden_sq

private lemma sinh_half_dist_neg_inv (z₁ z₂ : ℂ) (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) :
    Real.sinh (dist (UpperHalfPlane.mk (-(z₁⁻¹)) (inv_neg_im_pos z₁ hz₁))
      (UpperHalfPlane.mk (-(z₂⁻¹)) (inv_neg_im_pos z₂ hz₂)) / 2) =
      Real.sinh (dist (UpperHalfPlane.mk z₁ hz₁) (UpperHalfPlane.mk z₂ hz₂) / 2) := by
  have hz1_ne : z₁ ≠ 0 := fun h0 ↦ by simp [h0] at hz₁
  have hz2_ne : z₂ ≠ 0 := fun h0 ↦ by simp [h0] at hz₂
  rw [UpperHalfPlane.sinh_half_dist, UpperHalfPlane.sinh_half_dist]
  simp only [UpperHalfPlane.mk_im, Complex.dist_eq, neg_sub_neg, Complex.neg_im, Complex.inv_im,
    neg_div, neg_neg, Complex.normSq_eq_norm_sq]
  have hnorm_inv : ‖z₂⁻¹ - z₁⁻¹‖ = ‖z₁ - z₂‖ / (‖z₁‖ * ‖z₂‖) := by
    calc ‖z₂⁻¹ - z₁⁻¹‖ = ‖(z₁ - z₂) / (z₁ * z₂)‖ := by
          congr 1; field_simp [hz1_ne, hz2_ne]
      _ = ‖z₁ - z₂‖ / (‖z₁‖ * ‖z₂‖) := by rw [norm_div, norm_mul]
  have hden : 2 * Real.sqrt ((z₁.im / ‖z₁‖ ^ 2) * (z₂.im / ‖z₂‖ ^ 2)) =
      2 * Real.sqrt (z₁.im * z₂.im) / (‖z₁‖ * ‖z₂‖) := by
    have hprod : (z₁.im / ‖z₁‖ ^ 2) * (z₂.im / ‖z₂‖ ^ 2) =
        (z₁.im * z₂.im) / (‖z₁‖ * ‖z₂‖) ^ 2 := by ring
    rw [hprod, Real.sqrt_div (mul_pos hz₁ hz₂).le, Real.sqrt_sq (by positivity), mul_div_assoc]
  rw [hnorm_inv, hden]
  have hn1 : 0 < ‖z₁‖ := norm_pos_iff.mpr hz1_ne
  have hn2 : 0 < ‖z₂‖ := norm_pos_iff.mpr hz2_ne
  have hs : 0 < Real.sqrt (z₁.im * z₂.im) := Real.sqrt_pos.mpr (mul_pos hz₁ hz₂)
  field_simp

private lemma sinh_half_dist_add_le {z a b : ℂ} (hz : 0 < z.im) (ha : 0 ≤ a.im) (hb : 0 ≤ b.im)
    {C : ℝ} (hC : 0 ≤ C) (hnorm : ‖a - b‖ ≤ 2 * C * Real.sqrt (a.im * b.im)) :
    Real.sinh (dist (UpperHalfPlane.mk (z + a) (by simp only [Complex.add_im]; linarith))
      (UpperHalfPlane.mk (z + b) (by simp only [Complex.add_im]; linarith)) / 2) ≤
      (Real.sqrt (a.im * b.im) / (z.im + Real.sqrt (a.im * b.im))) * C := by
  set s : ℝ := Real.sqrt (a.im * b.im)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hden_pos : 0 < z.im + s := by linarith
  have hs_sq : s ^ 2 = a.im * b.im := Real.sq_sqrt (mul_nonneg ha hb)
  have h2s_le : 2 * s ≤ a.im + b.im := by
    have hs_prod : s = Real.sqrt a.im * Real.sqrt b.im := Real.sqrt_mul ha b.im
    have hsq_diff : 0 ≤ (Real.sqrt a.im - Real.sqrt b.im) ^ 2 := sq_nonneg _
    have ha_sq : Real.sqrt a.im ^ 2 = a.im := Real.sq_sqrt ha
    have hb_sq : Real.sqrt b.im ^ 2 = b.im := Real.sq_sqrt hb
    nlinarith
  have hsq_den : (z.im + s) ^ 2 ≤ (z + a).im * (z + b).im := by
    simp only [Complex.add_im]; nlinarith
  have hsqrt_le : z.im + s ≤ Real.sqrt ((z + a).im * (z + b).im) :=
    (Real.le_sqrt_of_sq_le hsq_den).trans_eq rfl
  rw [UpperHalfPlane.sinh_half_dist]
  simp only [Complex.dist_eq, add_sub_add_left_eq_sub]
  calc ‖a - b‖ / (2 * Real.sqrt ((z + a).im * (z + b).im))
      ≤ (2 * C * s) / (2 * (z.im + s)) :=
        div_le_div₀ (by positivity) hnorm (by positivity) (by linarith)
    _ = (s / (z.im + s)) * C := by field_simp

private lemma weighted_sum_diff_norm_le {p : ℕ} (w : Fin p → ℝ) (hw : ∀ j, 0 ≤ w j)
    (u v : Fin p → ℍ) {C : ℝ} (hC : 0 ≤ C)
    (hdiff : ∀ j : Fin p, ‖(u j : ℂ) - (v j : ℂ)‖ ≤ 2 * C * Real.sqrt ((u j).im * (v j).im)) :
    let a : ℂ := ∑ j : Fin p, (w j : ℂ) * (u j : ℂ)
    let b : ℂ := ∑ j : Fin p, (w j : ℂ) * (v j : ℂ)
    ‖a - b‖ ≤ 2 * C * Real.sqrt (a.im * b.im) := by
  intro a b
  have ha_im : a.im = ∑ j : Fin p, w j * (u j).im := by simp [a, Complex.im_sum]
  have hb_im : b.im = ∑ j : Fin p, w j * (v j).im := by simp [b, Complex.im_sum]
  have hcs : (∑ j : Fin p, w j * Real.sqrt ((u j).im * (v j).im)) ^ 2 ≤ a.im * b.im := by
    rw [ha_im, hb_im]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun j _ ↦ mul_nonneg (hw j) (u j).im_pos.le)
      (fun j _ ↦ mul_nonneg (hw j) (v j).im_pos.le) (fun j _ ↦ ?_)
    have huv_nn : 0 ≤ (u j).im * (v j).im := mul_nonneg (u j).im_pos.le (v j).im_pos.le
    have huv_eq : (w j * Real.sqrt ((u j).im * (v j).im)) ^ 2 =
        (w j * (u j).im) * (w j * (v j).im) := by
      calc (w j * Real.sqrt ((u j).im * (v j).im)) ^ 2
          = w j ^ 2 * Real.sqrt ((u j).im * (v j).im) ^ 2 := by ring
        _ = w j ^ 2 * ((u j).im * (v j).im) := by rw [Real.sq_sqrt huv_nn]
        _ = (w j * (u j).im) * (w j * (v j).im) := by ring
    exact huv_eq.le
  have hsqrt_cs : ∑ j : Fin p, w j * Real.sqrt ((u j).im * (v j).im) ≤ Real.sqrt (a.im * b.im) :=
    Real.le_sqrt_of_sq_le hcs
  have hnorm_ab : a - b = ∑ j : Fin p, (w j : ℂ) * ((u j : ℂ) - (v j : ℂ)) := by
    simp only [a, b, ← Finset.sum_sub_distrib, ← mul_sub]
  calc ‖a - b‖
      = ‖∑ j : Fin p, (w j : ℂ) * ((u j : ℂ) - (v j : ℂ))‖ := by rw [hnorm_ab]
    _ ≤ ∑ j : Fin p, ‖(w j : ℂ) * ((u j : ℂ) - (v j : ℂ))‖ := norm_sum_le _ _
    _ = ∑ j : Fin p, w j * ‖(u j : ℂ) - (v j : ℂ)‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw j)]
    _ ≤ ∑ j : Fin p, w j * (2 * C * Real.sqrt ((u j).im * (v j).im)) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hdiff j) (hw j)
    _ = 2 * C * ∑ j : Fin p, w j * Real.sqrt ((u j).im * (v j).im) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ 2 * C * Real.sqrt (a.im * b.im) :=
        mul_le_mul_of_nonneg_left hsqrt_cs (by positivity)

private lemma dysonTildePsi_sinh_half_dist_le {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ)
    (u v : Fin p → ℍ) (i : Fin n) :
    Real.sinh (dist (dysonTildePsi γ ζ u i) (dysonTildePsi γ ζ v i) / 2) ≤
      Real.sinh (dist u v / 2) := by
  set S : ℝ := Real.sinh (dist u v / 2)
  have hS : 0 ≤ S := Real.sinh_nonneg_iff.mpr (by positivity)
  let w : Fin p → ℝ := fun j ↦ invN n * (γ i j) ^ 2
  have hw : ∀ j, 0 ≤ w j := fun j ↦ mul_nonneg (invN_nonneg n) (sq_nonneg _)
  set a : ℂ := ∑ j : Fin p, (w j : ℂ) * (u j : ℂ)
  set b : ℂ := ∑ j : Fin p, (w j : ℂ) * (v j : ℂ)
  have ha_eq : a = (invN n : ℂ) * ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * (u j : ℂ) := by
    simp only [a, w, Complex.ofReal_mul, Complex.ofReal_pow, Finset.mul_sum, mul_assoc]
  have hb_eq : b = (invN n : ℂ) * ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * (v j : ℂ) := by
    simp only [b, w, Complex.ofReal_mul, Complex.ofReal_pow, Finset.mul_sum, mul_assoc]
  have ha_im : 0 ≤ a.im := by
    rw [ha_eq]
    exact invN_mul_weightedSum_im_nonneg n (fun j ↦ (γ i j) ^ 2) (fun _ ↦ sq_nonneg _)
      (fun j ↦ (u j : ℂ)) (fun j ↦ (u j).im_pos.le)
  have hb_im : 0 ≤ b.im := by
    rw [hb_eq]
    exact invN_mul_weightedSum_im_nonneg n (fun j ↦ (γ i j) ^ 2) (fun _ ↦ sq_nonneg _)
      (fun j ↦ (v j : ℂ)) (fun j ↦ (v j).im_pos.le)
  have hdiff : ∀ j : Fin p,
      ‖(u j : ℂ) - (v j : ℂ)‖ ≤ 2 * S * Real.sqrt ((u j).im * (v j).im) := by
    intro j
    have hd : dist (u j) (v j) ≤ dist u v := dist_le_pi_dist u v j
    have hs : Real.sinh (dist (u j) (v j) / 2) ≤ S := Real.sinh_le_sinh.mpr (by linarith)
    rw [UpperHalfPlane.sinh_half_dist, Complex.dist_eq] at hs
    have hden_pos : 0 < 2 * Real.sqrt ((u j).im * (v j).im) :=
      mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos (u j).im_pos (v j).im_pos))
    exact ((div_le_iff₀ hden_pos).mp hs).trans_eq (by ring)
  have hnorm : ‖a - b‖ ≤ 2 * S * Real.sqrt (a.im * b.im) :=
    weighted_sum_diff_norm_le w hw u v hS hdiff
  have hz1 : 0 < ((ζ : ℂ) + a).im := by rw [ha_eq]; exact dysonTildePsi_den_im_pos γ ζ u i
  have hz2 : 0 < ((ζ : ℂ) + b).im := by rw [hb_eq]; exact dysonTildePsi_den_im_pos γ ζ v i
  have hstep1 : dist (dysonTildePsi γ ζ u i) (dysonTildePsi γ ζ v i) =
      dist (UpperHalfPlane.mk ((ζ : ℂ) + a) hz1) (UpperHalfPlane.mk ((ζ : ℂ) + b) hz2) := by
    have hinj := Real.sinh_strictMono.injective
      (sinh_half_dist_neg_inv ((ζ : ℂ) + a) ((ζ : ℂ) + b) hz1 hz2)
    have hl : UpperHalfPlane.mk (-(((ζ : ℂ) + a)⁻¹)) (inv_neg_im_pos _ hz1) =
        dysonTildePsi γ ζ u i := by ext; simp [dysonTildePsi, ha_eq]
    have hr : UpperHalfPlane.mk (-(((ζ : ℂ) + b)⁻¹)) (inv_neg_im_pos _ hz2) =
        dysonTildePsi γ ζ v i := by ext; simp [dysonTildePsi, hb_eq]
    rw [hl, hr] at hinj; linarith
  rw [hstep1]
  refine (sinh_half_dist_add_le ζ.im_pos ha_im hb_im hS hnorm).trans ?_
  have hfrac_le : Real.sqrt (a.im * b.im) / (ζ.im + Real.sqrt (a.im * b.im)) ≤ 1 := by
    rw [div_le_one (by linarith [Real.sqrt_nonneg (a.im * b.im), ζ.im_pos])]
    linarith [ζ.im_pos]
  calc (Real.sqrt (a.im * b.im) / (ζ.im + Real.sqrt (a.im * b.im))) * S ≤ 1 * S :=
        mul_le_mul_of_nonneg_right hfrac_le hS
    _ = S := one_mul S

private def dysonQ {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ) : ℝ :=
  maxVarSq γ / (ζ.im ^ 2 + maxVarSq γ)

private lemma dysonQ_nonneg {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ) :
    0 ≤ dysonQ γ ζ :=
  div_nonneg (maxVarSq_nonneg γ) (add_nonneg (sq_nonneg _) (maxVarSq_nonneg γ))

private lemma dysonQ_lt_one {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ) :
    dysonQ γ ζ < 1 := by
  dsimp [dysonQ]
  rw [div_lt_one (add_pos_of_pos_of_nonneg (sq_pos_of_pos ζ.im_pos) (maxVarSq_nonneg γ))]
  linarith [sq_pos_of_pos ζ.im_pos]

private lemma dysonPhi_sinh_half_dist_le {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ)
    (u v : Fin p → ℍ) (j : Fin p) :
    Real.sinh (dist (dysonPhi γ ζ u j) (dysonPhi γ ζ v j) / 2) ≤
      dysonQ γ ζ * Real.sinh (dist u v / 2) := by
  set S : ℝ := Real.sinh (dist u v / 2)
  have hS : 0 ≤ S := Real.sinh_nonneg_iff.mpr (by positivity)
  let w : Fin n → ℝ := fun i ↦ invN n * (γ i j) ^ 2
  have hw : ∀ i, 0 ≤ w i := fun i ↦ mul_nonneg (invN_nonneg n) (sq_nonneg _)
  set a : ℂ := ∑ i : Fin n, (w i : ℂ) * (dysonTildePsi γ ζ u i : ℂ)
  set b : ℂ := ∑ i : Fin n, (w i : ℂ) * (dysonTildePsi γ ζ v i : ℂ)
  have ha_eq : a = (invN n : ℂ) *
      ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * (dysonTildePsi γ ζ u i : ℂ) := by
    simp only [a, w, Complex.ofReal_mul, Complex.ofReal_pow, Finset.mul_sum, mul_assoc]
  have hb_eq : b = (invN n : ℂ) *
      ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * (dysonTildePsi γ ζ v i : ℂ) := by
    simp only [b, w, Complex.ofReal_mul, Complex.ofReal_pow, Finset.mul_sum, mul_assoc]
  have ha_im : 0 ≤ a.im := by
    rw [ha_eq]
    exact invN_mul_weightedSum_im_nonneg n (fun i ↦ (γ i j) ^ 2) (fun _ ↦ sq_nonneg _)
      (fun i ↦ (dysonTildePsi γ ζ u i : ℂ)) (fun i ↦ (dysonTildePsi γ ζ u i).im_pos.le)
  have hb_im : 0 ≤ b.im := by
    rw [hb_eq]
    exact invN_mul_weightedSum_im_nonneg n (fun i ↦ (γ i j) ^ 2) (fun _ ↦ sq_nonneg _)
      (fun i ↦ (dysonTildePsi γ ζ v i : ℂ)) (fun i ↦ (dysonTildePsi γ ζ v i).im_pos.le)
  have him_le : ∀ x : Fin p → ℍ,
      (∑ i : Fin n, (w i : ℂ) * (dysonTildePsi γ ζ x i : ℂ)).im ≤ maxVarSq γ / ζ.im := by
    intro x
    rw [Complex.im_sum]
    have hsum : ∑ i : Fin n, ((w i : ℂ) * (dysonTildePsi γ ζ x i : ℂ)).im ≤
        ∑ _i : Fin n, (invN n * maxVarSq γ) * ζ.im⁻¹ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Complex.im_ofReal_mul]
      have him_psi : (dysonTildePsi γ ζ x i).im ≤ ζ.im⁻¹ :=
        ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (dysonTildePsi_norm_le γ ζ x i)
      refine mul_le_mul ?_ him_psi (dysonTildePsi γ ζ x i).im_pos.le
        (mul_nonneg (invN_nonneg n) (maxVarSq_nonneg γ))
      exact mul_le_mul_of_nonneg_left (sq_le_maxVarSq γ i j) (invN_nonneg n)
    refine hsum.trans ?_
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    by_cases hn : n = 0
    · subst hn; simp [invN, div_nonneg (maxVarSq_nonneg γ) ζ.im_pos.le]
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have heq : (n : ℝ) * (invN n * maxVarSq γ * ζ.im⁻¹) = maxVarSq γ / ζ.im := by
        rw [invN]; field_simp [hn0]
      exact heq.le
  have hs_ub : Real.sqrt (a.im * b.im) ≤ maxVarSq γ / ζ.im := by
    refine Real.sqrt_le_iff.mpr ⟨div_nonneg (maxVarSq_nonneg γ) ζ.im_pos.le, ?_⟩
    rw [sq]
    exact mul_le_mul (him_le u) (him_le v) hb_im (div_nonneg (maxVarSq_nonneg γ) ζ.im_pos.le)
  have hdiff : ∀ i : Fin n,
      ‖(dysonTildePsi γ ζ u i : ℂ) - (dysonTildePsi γ ζ v i : ℂ)‖ ≤
        2 * S * Real.sqrt ((dysonTildePsi γ ζ u i).im * (dysonTildePsi γ ζ v i).im) := by
    intro i
    have hs := dysonTildePsi_sinh_half_dist_le γ ζ u v i
    rw [UpperHalfPlane.sinh_half_dist, Complex.dist_eq] at hs
    have hden_pos :
        0 < 2 * Real.sqrt ((dysonTildePsi γ ζ u i).im * (dysonTildePsi γ ζ v i).im) :=
      mul_pos two_pos (Real.sqrt_pos.mpr
        (mul_pos (dysonTildePsi γ ζ u i).im_pos (dysonTildePsi γ ζ v i).im_pos))
    exact ((div_le_iff₀ hden_pos).mp hs).trans_eq (by ring)
  have hnorm : ‖a - b‖ ≤ 2 * S * Real.sqrt (a.im * b.im) :=
    weighted_sum_diff_norm_le w hw (dysonTildePsi γ ζ u) (dysonTildePsi γ ζ v) hS hdiff
  have hz1 : 0 < ((ζ : ℂ) + a).im := by rw [ha_eq]; exact dysonPhi_den_im_pos γ ζ u j
  have hz2 : 0 < ((ζ : ℂ) + b).im := by rw [hb_eq]; exact dysonPhi_den_im_pos γ ζ v j
  have hstep1 : dist (dysonPhi γ ζ u j) (dysonPhi γ ζ v j) =
      dist (UpperHalfPlane.mk ((ζ : ℂ) + a) hz1) (UpperHalfPlane.mk ((ζ : ℂ) + b) hz2) := by
    have hinj := Real.sinh_strictMono.injective
      (sinh_half_dist_neg_inv ((ζ : ℂ) + a) ((ζ : ℂ) + b) hz1 hz2)
    have hl : UpperHalfPlane.mk (-(((ζ : ℂ) + a)⁻¹)) (inv_neg_im_pos _ hz1) =
        dysonPhi γ ζ u j := by ext; simp [dysonPhi, ha_eq]
    have hr : UpperHalfPlane.mk (-(((ζ : ℂ) + b)⁻¹)) (inv_neg_im_pos _ hz2) =
        dysonPhi γ ζ v j := by ext; simp [dysonPhi, hb_eq]
    rw [hl, hr] at hinj; linarith
  rw [hstep1]
  refine (sinh_half_dist_add_le ζ.im_pos ha_im hb_im hS hnorm).trans ?_
  have hfrac_mono : Real.sqrt (a.im * b.im) / (ζ.im + Real.sqrt (a.im * b.im)) ≤
      (maxVarSq γ / ζ.im) / (ζ.im + maxVarSq γ / ζ.im) := by
    rw [div_le_div_iff₀ (by linarith [Real.sqrt_nonneg (a.im * b.im), ζ.im_pos])
      (by have := div_nonneg (maxVarSq_nonneg γ) ζ.im_pos.le; linarith [ζ.im_pos])]
    nlinarith [hs_ub, ζ.im_pos]
  have hq_eq : (maxVarSq γ / ζ.im) / (ζ.im + maxVarSq γ / ζ.im) = dysonQ γ ζ := by
    have hne : ζ.im ≠ 0 := ζ.im_pos.ne'
    dsimp [dysonQ]; field_simp
  rw [hq_eq] at hfrac_mono
  exact mul_le_mul_of_nonneg_right hfrac_mono hS

private lemma arsinh_mul_sinh_le_ratio {q b y : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hb : 0 < b)
    (hy0 : 0 ≤ y) (hyb : y ≤ b) :
    Real.arsinh (q * Real.sinh y) ≤ (Real.arsinh (q * Real.sinh b) / b) * y := by
  by_cases hy0_eq : y = 0
  · subst hy0_eq; simp
  by_cases hyb_eq : y = b
  · subst hyb_eq; simp [div_mul_cancel₀ _ hb.ne']
  have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy0_eq)
  have hy_lt_b : y < b := lt_of_le_of_ne hyb hyb_eq
  let f : ℝ → ℝ := fun t ↦ Real.arsinh (q * Real.sinh t)
  let f' : ℝ → ℝ := fun t ↦ (q * Real.cosh t) / Real.sqrt (1 + (q * Real.sinh t) ^ 2)
  have hdf : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    have hg : HasDerivAt (fun s ↦ q * Real.sinh s) (q * Real.cosh t) t :=
      (Real.hasDerivAt_sinh t).const_mul q
    have hd := (Real.hasDerivAt_arsinh (q * Real.sinh t)).comp t hg
    exact hd.congr_deriv (by simp [f', div_eq_mul_inv, mul_comm])
  have hf'_mono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → f' s ≤ f' t := by
    intro s t hs hst
    have hsq_le : f' s ^ 2 ≤ f' t ^ 2 := by
      have hds_pos : 0 < 1 + (q * Real.sinh s) ^ 2 := by positivity
      have hdt_pos : 0 < 1 + (q * Real.sinh t) ^ 2 := by positivity
      have hs_sq : f' s ^ 2 = (q * Real.cosh s) ^ 2 / (1 + (q * Real.sinh s) ^ 2) := by
        simp [f', div_pow, Real.sq_sqrt hds_pos.le]
      have ht_sq : f' t ^ 2 = (q * Real.cosh t) ^ 2 / (1 + (q * Real.sinh t) ^ 2) := by
        simp [f', div_pow, Real.sq_sqrt hdt_pos.le]
      have hid (u : ℝ) : (q * Real.cosh u) ^ 2 / (1 + (q * Real.sinh u) ^ 2) =
          q ^ 2 + q ^ 2 * (1 - q ^ 2) * Real.sinh u ^ 2 / (1 + (q * Real.sinh u) ^ 2) := by
        have hch : Real.cosh u ^ 2 = Real.sinh u ^ 2 + 1 := Real.cosh_sq u
        have hne : 1 + (q * Real.sinh u) ^ 2 ≠ 0 := by positivity
        field_simp; nlinarith [hch]
      rw [hs_sq, ht_sq, hid s, hid t]
      have hsinh_le : Real.sinh s ≤ Real.sinh t := Real.sinh_le_sinh.mpr hst
      have hsinh_nn : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs
      have hsinh_sq_le : Real.sinh s ^ 2 ≤ Real.sinh t ^ 2 :=
        pow_le_pow_left₀ hsinh_nn hsinh_le 2
      have hden_le : 1 + (q * Real.sinh s) ^ 2 ≤ 1 + (q * Real.sinh t) ^ 2 := by gcongr
      have hq1_sq : 0 ≤ 1 - q ^ 2 := by nlinarith
      rw [add_le_add_iff_left, div_le_div_iff₀ hds_pos hdt_pos]
      nlinarith [mul_nonneg (sq_nonneg q) hq1_sq]
    have hfs_nn : 0 ≤ f' s := div_nonneg (mul_nonneg hq0 (Real.cosh_pos s).le) (Real.sqrt_nonneg _)
    have hft_nn : 0 ≤ f' t := div_nonneg (mul_nonneg hq0 (Real.cosh_pos t).le) (Real.sqrt_nonneg _)
    nlinarith
  obtain ⟨c₁, ⟨hc₁0, hc₁y⟩, hslope₁⟩ := exists_hasDerivAt_eq_slope f f' hy_pos
    (fun t _ ↦ (hdf t).continuousAt.continuousWithinAt) (fun t _ ↦ hdf t)
  obtain ⟨c₂, ⟨hc₂y, hc₂b⟩, hslope₂⟩ := exists_hasDerivAt_eq_slope f f' hy_lt_b
    (fun t _ ↦ (hdf t).continuousAt.continuousWithinAt) (fun t _ ↦ hdf t)
  have hc_mono : f' c₁ ≤ f' c₂ := hf'_mono hc₁0.le (hc₁y.le.trans hc₂y.le)
  rw [hslope₁, hslope₂] at hc_mono
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero, sub_zero] at hc_mono
  have hyb_pos : 0 < b - y := sub_pos.mpr hy_lt_b
  have hcross : f y * (b - y) ≤ (f b - f y) * y := by
    calc f y * (b - y) = (f y / y) * (y * (b - y)) := by field_simp
      _ ≤ ((f b - f y) / (b - y)) * (y * (b - y)) :=
          mul_le_mul_of_nonneg_right hc_mono (mul_nonneg hy_pos.le hyb_pos.le)
      _ = (f b - f y) * y := by field_simp
  have hmul : b * f y ≤ f b * y := by linarith
  calc f y = (b * f y) / b := by field_simp
    _ ≤ (f b * y) / b := div_le_div_of_nonneg_right hmul hb.le
    _ = (f b / b) * y := by ring

private lemma ratio_arsinh_mul_sinh_le {q₁ q₂ b₁ b₂ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁₂ : q₁ ≤ q₂)
    (hq₂1 : q₂ < 1) (hb₁ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂) :
    Real.arsinh (q₁ * Real.sinh b₁) / b₁ ≤ Real.arsinh (q₂ * Real.sinh b₂) / b₂ := by
  have h1 := arsinh_mul_sinh_le_ratio hq₁0 (lt_of_le_of_lt hq₁₂ hq₂1) (hb₁.trans_le hb₁₂)
    hb₁.le hb₁₂
  have h1' : Real.arsinh (q₁ * Real.sinh b₁) / b₁ ≤ Real.arsinh (q₁ * Real.sinh b₂) / b₂ := by
    rw [← div_le_iff₀ hb₁] at h1
    simpa [mul_comm] using h1.trans_eq (by ring)
  have h2 : Real.arsinh (q₁ * Real.sinh b₂) / b₂ ≤ Real.arsinh (q₂ * Real.sinh b₂) / b₂ :=
    div_le_div_of_nonneg_right (Real.arsinh_le_arsinh.mpr (mul_le_mul_of_nonneg_right hq₁₂
      (Real.sinh_nonneg_iff.mpr (hb₁.trans_le hb₁₂).le))) (hb₁.trans_le hb₁₂).le
  exact h1'.trans h2

private def dysonBoxImMin {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ) : ℝ :=
  ζ.im / (‖(ζ : ℂ)‖ + maxVarSq γ / ζ.im) ^ 2

private lemma dysonBoxImMin_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ) :
    0 < dysonBoxImMin γ ζ := by
  have h1 : 0 < ζ.im := ζ.im_pos
  have h2 : 0 ≤ maxVarSq γ / ζ.im := div_nonneg (maxVarSq_nonneg γ) h1.le
  have hnorm_pos : 0 < ‖(ζ : ℂ)‖ :=
    lt_of_lt_of_le h1 ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  dsimp [dysonBoxImMin]; positivity

private def dysonBox {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ) : Set (Fin p → ℍ) :=
  {u | ∀ j : Fin p, ‖(u j : ℂ)‖ ≤ ζ.im⁻¹ ∧ dysonBoxImMin γ ζ ≤ (u j).im}

private lemma isClosed_dysonBox {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ) :
    IsClosed (dysonBox γ ζ) := by
  have heq : dysonBox γ ζ = ⋂ j : Fin p,
      ({u : Fin p → ℍ | ‖(u j : ℂ)‖ ≤ ζ.im⁻¹} ∩
        {u : Fin p → ℍ | dysonBoxImMin γ ζ ≤ (u j).im}) := by ext u; simp [dysonBox]
  rw [heq]
  refine isClosed_iInter fun j ↦ IsClosed.inter
    (isClosed_le ((continuous_norm.comp UpperHalfPlane.continuous_coe).comp (continuous_apply j))
      continuous_const)
    (isClosed_le continuous_const (UpperHalfPlane.continuous_im.comp (continuous_apply j)))

private lemma mapsTo_dysonPhi_dysonBox {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ) :
    MapsTo (dysonPhi γ ζ) (dysonBox γ ζ) (dysonBox γ ζ) :=
  fun u _ j ↦ ⟨dysonPhi_norm_le γ ζ u j, dysonPhi_im_ge γ ζ u j⟩

private def dysonSeed {p : ℕ} (ζ : ℍ) : Fin p → ℍ :=
  fun _ ↦ ⟨-((ζ : ℂ)⁻¹), inv_neg_im_pos (ζ : ℂ) ζ.im_pos⟩

private lemma dysonSeed_mem_dysonBox {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ) :
    dysonSeed ζ ∈ dysonBox γ ζ := by
  intro j
  refine ⟨?_, ?_⟩
  · change ‖-((ζ : ℂ)⁻¹)‖ ≤ ζ.im⁻¹
    rw [norm_neg, norm_inv]
    exact inv_anti₀ ζ.im_pos ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  · change dysonBoxImMin γ ζ ≤ (-((ζ : ℂ)⁻¹)).im
    rw [dysonBoxImMin, Complex.neg_im, Complex.inv_im, neg_div, neg_neg, Complex.normSq_eq_norm_sq]
    have hnorm_pos : 0 < ‖(ζ : ℂ)‖ :=
      lt_of_lt_of_le ζ.im_pos ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have hle : ‖(ζ : ℂ)‖ ≤ ‖(ζ : ℂ)‖ + maxVarSq γ / ζ.im :=
      le_add_of_nonneg_right (div_nonneg (maxVarSq_nonneg γ) ζ.im_pos.le)
    exact div_le_div_of_nonneg_left ζ.im_pos.le (sq_pos_of_pos hnorm_pos)
      (pow_le_pow_left₀ hnorm_pos.le hle 2)

private def dysonBoxRadius {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ) : ℝ :=
  Real.arsinh (ζ.im⁻¹ / dysonBoxImMin γ ζ)

private lemma dysonBoxRadius_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ) :
    0 < dysonBoxRadius γ ζ :=
  Real.arsinh_pos_iff.mpr (div_pos (inv_pos.mpr ζ.im_pos) (dysonBoxImMin_pos γ ζ))

private lemma dist_le_two_mul_dysonBoxRadius {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ)
    {u v : Fin p → ℍ} (hu : u ∈ dysonBox γ ζ) (hv : v ∈ dysonBox γ ζ) :
    dist u v ≤ 2 * dysonBoxRadius γ ζ := by
  have hr_nn : 0 ≤ 2 * dysonBoxRadius γ ζ := (mul_pos two_pos (dysonBoxRadius_pos γ ζ)).le
  rw [dist_pi_le_iff hr_nn]
  intro j
  rw [UpperHalfPlane.dist_le_iff_le_sinh, mul_div_cancel_left₀ _ two_ne_zero]
  dsimp [dysonBoxRadius]
  rw [Real.sinh_arsinh, Complex.dist_eq]
  have hnorm_diff : ‖(u j : ℂ) - (v j : ℂ)‖ ≤ 2 * ζ.im⁻¹ := by
    calc ‖(u j : ℂ) - (v j : ℂ)‖ ≤ ‖(u j : ℂ)‖ + ‖(v j : ℂ)‖ := norm_sub_le _ _
      _ ≤ ζ.im⁻¹ + ζ.im⁻¹ := add_le_add (hu j).1 (hv j).1
      _ = 2 * ζ.im⁻¹ := by ring
  have hc_pos : 0 < dysonBoxImMin γ ζ := dysonBoxImMin_pos γ ζ
  have hsqrt_ge : dysonBoxImMin γ ζ ≤ Real.sqrt ((u j).im * (v j).im) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]; exact mul_le_mul (hu j).2 (hv j).2 hc_pos.le (u j).im_pos.le
  calc ‖(u j : ℂ) - (v j : ℂ)‖ / (2 * Real.sqrt ((u j).im * (v j).im))
      ≤ (2 * ζ.im⁻¹) / (2 * dysonBoxImMin γ ζ) :=
        div_le_div₀ (by positivity) hnorm_diff (by positivity) (by linarith)
    _ = ζ.im⁻¹ / dysonBoxImMin γ ζ := by ring

private noncomputable def dysonTheta {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ) : ℝ≥0 :=
  ⟨Real.arsinh (dysonQ γ ζ * Real.sinh (dysonBoxRadius γ ζ)) / dysonBoxRadius γ ζ,
    div_nonneg (Real.arsinh_nonneg_iff.mpr
      (mul_nonneg (dysonQ_nonneg γ ζ) (Real.sinh_nonneg_iff.mpr (dysonBoxRadius_pos γ ζ).le)))
      (dysonBoxRadius_pos γ ζ).le⟩

private lemma dysonTheta_lt_one {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ) :
    dysonTheta γ ζ < 1 := by
  change Real.arsinh (dysonQ γ ζ * Real.sinh (dysonBoxRadius γ ζ)) / dysonBoxRadius γ ζ < 1
  have hb := dysonBoxRadius_pos γ ζ
  rw [div_lt_one hb]
  have hq : dysonQ γ ζ * Real.sinh (dysonBoxRadius γ ζ) < Real.sinh (dysonBoxRadius γ ζ) :=
    mul_lt_of_lt_one_left (Real.sinh_pos_iff.mpr hb) (dysonQ_lt_one γ ζ)
  calc Real.arsinh (dysonQ γ ζ * Real.sinh (dysonBoxRadius γ ζ))
      < Real.arsinh (Real.sinh (dysonBoxRadius γ ζ)) := Real.arsinh_strictMono hq
    _ = dysonBoxRadius γ ζ := Real.arsinh_sinh _

private lemma contractingWith_dysonPhi {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (ζ : ℍ) :
    ContractingWith (dysonTheta γ ζ)
      ((mapsTo_dysonPhi_dysonBox γ ζ).restrict (dysonPhi γ ζ) (dysonBox γ ζ) (dysonBox γ ζ)) := by
  refine ⟨dysonTheta_lt_one γ ζ, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  have hdiam : dist (u : Fin p → ℍ) v ≤ 2 * dysonBoxRadius γ ζ :=
    dist_le_two_mul_dysonBoxRadius γ ζ u.2 v.2
  have hθ_nn : 0 ≤ (dysonTheta γ ζ : ℝ) := (dysonTheta γ ζ).coe_nonneg
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_pi_le_iff (mul_nonneg hθ_nn dist_nonneg)]
  intro j
  rw [UpperHalfPlane.dist_le_iff_le_sinh, ← UpperHalfPlane.sinh_half_dist]
  change Real.sinh (dist (dysonPhi γ ζ u j) (dysonPhi γ ζ v j) / 2) ≤
    Real.sinh ((dysonTheta γ ζ : ℝ) * dist (u : Fin p → ℍ) v / 2)
  have h1 := dysonPhi_sinh_half_dist_le γ ζ (u : Fin p → ℍ) (v : Fin p → ℍ) j
  have h2 := arsinh_mul_sinh_le_ratio (dysonQ_nonneg γ ζ) (dysonQ_lt_one γ ζ)
    (dysonBoxRadius_pos γ ζ) (div_nonneg dist_nonneg zero_le_two)
    (by linarith : dist (u : Fin p → ℍ) v / 2 ≤ dysonBoxRadius γ ζ)
  have h2_eq : Real.arsinh (dysonQ γ ζ * Real.sinh (dysonBoxRadius γ ζ)) / dysonBoxRadius γ ζ *
      (dist (u : Fin p → ℍ) v / 2) = (dysonTheta γ ζ : ℝ) * dist (u : Fin p → ℍ) v / 2 := by
    change Real.arsinh (dysonQ γ ζ * Real.sinh (dysonBoxRadius γ ζ)) / dysonBoxRadius γ ζ *
      (dist (u : Fin p → ℍ) v / 2) =
      (Real.arsinh (dysonQ γ ζ * Real.sinh (dysonBoxRadius γ ζ)) / dysonBoxRadius γ ζ) *
        dist (u : Fin p → ℍ) v / 2
    ring
  rw [h2_eq] at h2
  calc Real.sinh (dist (dysonPhi γ ζ u j) (dysonPhi γ ζ v j) / 2)
      ≤ dysonQ γ ζ * Real.sinh (dist (u : Fin p → ℍ) v / 2) := h1
    _ ≤ Real.sinh ((dysonTheta γ ζ : ℝ) * dist (u : Fin p → ℍ) v / 2) := by
        simpa [Real.sinh_arsinh] using Real.sinh_le_sinh.mpr h2

private noncomputable def dysonUpperFixed {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) : Fin p → ℍ :=
  let ζ : ℍ := ⟨dysonZeta z, dysonZeta_im_pos hz⟩
  ContractingWith.efixedPoint' (dysonPhi γ ζ) (isClosed_dysonBox γ ζ).isComplete
    (mapsTo_dysonPhi_dysonBox γ ζ) (contractingWith_dysonPhi γ ζ)
    (dysonSeed ζ) (dysonSeed_mem_dysonBox γ ζ) (edist_ne_top _ _)

private lemma dysonUpperFixed_isFixedPt {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    dysonPhi γ ⟨dysonZeta z, dysonZeta_im_pos hz⟩ (dysonUpperFixed γ hz) =
      dysonUpperFixed γ hz :=
  ContractingWith.efixedPoint_isFixedPt'
    (isClosed_dysonBox γ ⟨dysonZeta z, dysonZeta_im_pos hz⟩).isComplete
    (mapsTo_dysonPhi_dysonBox γ ⟨dysonZeta z, dysonZeta_im_pos hz⟩)
    (contractingWith_dysonPhi γ ⟨dysonZeta z, dysonZeta_im_pos hz⟩)
    (dysonSeed_mem_dysonBox γ ⟨dysonZeta z, dysonZeta_im_pos hz⟩) (edist_ne_top _ _)

private lemma eq_dysonUpperFixed_of_isFixedPt {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) {u : Fin p → ℍ}
    (hu : dysonPhi γ ⟨dysonZeta z, dysonZeta_im_pos hz⟩ u = u) :
    u = dysonUpperFixed γ hz := by
  let ζ : ℍ := ⟨dysonZeta z, dysonZeta_im_pos hz⟩
  have hfix : dysonPhi γ ζ (dysonUpperFixed γ hz) = dysonUpperFixed γ hz :=
    dysonUpperFixed_isFixedPt γ hz
  have hcontr := (contractingWith_dysonPhi γ ζ).toLipschitzWith
  have h1 : dysonUpperFixed γ hz ∈ dysonBox γ ζ :=
    ContractingWith.efixedPoint_mem' (isClosed_dysonBox γ ζ).isComplete
      (mapsTo_dysonPhi_dysonBox γ ζ) (contractingWith_dysonPhi γ ζ)
      (dysonSeed_mem_dysonBox γ ζ) (edist_ne_top _ _)
  have hu_box : u ∈ dysonBox γ ζ := by
    intro j; rw [← hu]; exact ⟨dysonPhi_norm_le γ ζ u j, dysonPhi_im_ge γ ζ u j⟩
  have hfix1 : ((mapsTo_dysonPhi_dysonBox γ ζ).restrict (dysonPhi γ ζ) (dysonBox γ ζ)
      (dysonBox γ ζ)) ⟨u, hu_box⟩ = ⟨u, hu_box⟩ := Subtype.ext hu
  have hfix2 : ((mapsTo_dysonPhi_dysonBox γ ζ).restrict (dysonPhi γ ζ) (dysonBox γ ζ)
      (dysonBox γ ζ)) ⟨dysonUpperFixed γ hz, h1⟩ = ⟨dysonUpperFixed γ hz, h1⟩ :=
    Subtype.ext hfix
  have hdle : dist (⟨u, hu_box⟩ : dysonBox γ ζ) ⟨dysonUpperFixed γ hz, h1⟩ ≤
      (dysonTheta γ ζ : ℝ) *
        dist (⟨u, hu_box⟩ : dysonBox γ ζ) ⟨dysonUpperFixed γ hz, h1⟩ := by
    have hdist := hcontr.dist_le_mul ⟨u, hu_box⟩ ⟨dysonUpperFixed γ hz, h1⟩
    rwa [hfix1, hfix2] at hdist
  have h0 : dist (⟨u, hu_box⟩ : dysonBox γ ζ) ⟨dysonUpperFixed γ hz, h1⟩ = 0 := by
    by_contra hnz
    have hpos : 0 < dist (⟨u, hu_box⟩ : dysonBox γ ζ) ⟨dysonUpperFixed γ hz, h1⟩ :=
      lt_of_le_of_ne dist_nonneg (Ne.symm hnz)
    exact absurd (mul_lt_of_lt_one_left hpos (dysonTheta_lt_one γ ζ)) (not_lt_of_ge hdle)
  exact Subtype.ext_iff.mp (dist_eq_zero.mp h0)

private lemma zeta_mul_one_add_sum {m : ℕ} (n : ℕ) (w : Fin m → ℝ) {z ζ : ℂ}
    (hsq : ζ * ζ = z) (v : Fin m → ℂ) :
    z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin m, (w k : ℂ) * v k) =
      ζ * (ζ + (invN n : ℂ) * ∑ k : Fin m, (w k : ℂ) * (ζ * v k)) := by
  rw [← hsq, invN]
  simp only [mul_add, mul_one, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma exists_bipartiteDysonSol_zeta_aux {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    ∃ (T : Fin p → ℂ) (Ttilde : Fin n → ℂ),
      IsBipartiteDysonSol γ z T Ttilde ∧
        (∀ j : Fin p, 0 < (dysonZeta z * T j).im) ∧
        (∀ i : Fin n, 0 < (dysonZeta z * Ttilde i).im) := by
  let ζ : ℍ := ⟨dysonZeta z, dysonZeta_im_pos hz⟩
  have hζ_ne : dysonZeta z ≠ 0 := dysonZeta_ne_zero hz
  have hsq : dysonZeta z * dysonZeta z = z := by rw [← sq, dysonZeta_sq]
  have hfix := dysonUpperFixed_isFixedPt γ hz
  let T : Fin p → ℂ := fun j ↦ (dysonUpperFixed γ hz j : ℂ) / dysonZeta z
  let Ttilde : Fin n → ℂ := fun i ↦
    (dysonTildePsi γ ζ (dysonUpperFixed γ hz) i : ℂ) / dysonZeta z
  refine ⟨T, Ttilde, ⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun j ↦ ?_, fun i ↦ ?_⟩
  · have hden_ne : (ζ : ℂ) + (invN n : ℂ) * ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) *
        (dysonTildePsi γ ζ (dysonUpperFixed γ hz) i : ℂ) ≠ 0 := fun h0 ↦ by
      have him := dysonPhi_den_im_pos γ ζ (dysonUpperFixed γ hz) j
      rw [h0, Complex.zero_im] at him; exact lt_irrefl _ him
    have hprod : z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * Ttilde i) =
        dysonZeta z * ((ζ : ℂ) + (invN n : ℂ) * ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) *
          (dysonTildePsi γ ζ (dysonUpperFixed γ hz) i : ℂ)) := by
      rw [zeta_mul_one_add_sum n (fun i ↦ (γ i j) ^ 2) hsq Ttilde]
      simp_rw [show ∀ i, dysonZeta z * Ttilde i =
        (dysonTildePsi γ ζ (dysonUpperFixed γ hz) i : ℂ) from fun i ↦ mul_div_cancel₀ _ hζ_ne]
      rfl
    refine ⟨by rw [hprod]; exact mul_ne_zero hζ_ne hden_ne, ?_⟩
    have hj_eq : (dysonUpperFixed γ hz j : ℂ) =
        -((ζ : ℂ) + (invN n : ℂ) * ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) *
          (dysonTildePsi γ ζ (dysonUpperFixed γ hz) i : ℂ))⁻¹ :=
      (congrArg (fun u : Fin p → ℍ ↦ (u j : ℂ)) hfix).symm
    change (dysonUpperFixed γ hz j : ℂ) / dysonZeta z = _
    rw [hprod, hj_eq, neg_div, div_eq_mul_inv, mul_inv_rev]
  · have hden_ne : (ζ : ℂ) + (invN n : ℂ) * ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) *
        (dysonUpperFixed γ hz j : ℂ) ≠ 0 := fun h0 ↦ by
      have him := dysonTildePsi_den_im_pos γ ζ (dysonUpperFixed γ hz) i
      rw [h0, Complex.zero_im] at him; exact lt_irrefl _ him
    have hprod : z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * T j) =
        dysonZeta z * ((ζ : ℂ) + (invN n : ℂ) * ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) *
          (dysonUpperFixed γ hz j : ℂ)) := by
      rw [zeta_mul_one_add_sum n (fun j ↦ (γ i j) ^ 2) hsq T]
      simp_rw [show ∀ j, dysonZeta z * T j = (dysonUpperFixed γ hz j : ℂ) from
        fun j ↦ mul_div_cancel₀ _ hζ_ne]
      rfl
    refine ⟨by rw [hprod]; exact mul_ne_zero hζ_ne hden_ne, ?_⟩
    have hi_eq : (dysonTildePsi γ ζ (dysonUpperFixed γ hz) i : ℂ) =
        -((ζ : ℂ) + (invN n : ℂ) * ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) *
          (dysonUpperFixed γ hz j : ℂ))⁻¹ := rfl
    change (dysonTildePsi γ ζ (dysonUpperFixed γ hz) i : ℂ) / dysonZeta z = _
    rw [hprod, hi_eq, neg_div, div_eq_mul_inv, mul_inv_rev]
  · change 0 < (dysonZeta z * ((dysonUpperFixed γ hz j : ℂ) / dysonZeta z)).im
    rw [mul_div_cancel₀ _ hζ_ne]; exact (dysonUpperFixed γ hz j).im_pos
  · change 0 <
        (dysonZeta z * ((dysonTildePsi γ ζ (dysonUpperFixed γ hz) i : ℂ) / dysonZeta z)).im
    rw [mul_div_cancel₀ _ hζ_ne]
    exact (dysonTildePsi γ ζ (dysonUpperFixed γ hz) i).im_pos

end PoincareContraction

/-! ### Canonical bipartite Dyson solution `(T_p(z), T̃_n(z))` -/

section DysonSolutions

private noncomputable def dysonSolPair {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) : (Fin p → ℂ) × (Fin n → ℂ) :=
  let h := exists_bipartiteDysonSol_zeta_aux γ hz
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

private lemma dysonSolPair_spec {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    IsBipartiteDysonSol γ z (dysonSolPair γ hz).1 (dysonSolPair γ hz).2 ∧
      (∀ j : Fin p, 0 < (dysonZeta z * (dysonSolPair γ hz).1 j).im) ∧
      (∀ i : Fin n, 0 < (dysonZeta z * (dysonSolPair γ hz).2 i).im) :=
  Classical.choose_spec (Classical.choose_spec (exists_bipartiteDysonSol_zeta_aux γ hz))

/-- Canonical diagonal entry `T_p^{(j)}(z)` solving the bipartite Dyson system on
`TauCeti.extNonnegReals` (defaulting to `0` outside `TauCeti.extNonnegReals`). -/
def dysonRightEntry {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (z : ℂ) (j : Fin p) : ℂ := by
  classical
  exact if hz : z ∈ TauCeti.extNonnegReals then (dysonSolPair γ hz).1 j else 0

/-- Canonical companion diagonal entry `T̃_n^{(i)}(z)` solving the bipartite Dyson system on
`TauCeti.extNonnegReals` (defaulting to `0` outside `TauCeti.extNonnegReals`). -/
def dysonLeftEntry {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (z : ℂ) (i : Fin n) : ℂ := by
  classical
  exact if hz : z ∈ TauCeti.extNonnegReals then (dysonSolPair γ hz).2 i else 0

private lemma dysonRightEntry_eq_solPair {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (j : Fin p) :
    dysonRightEntry γ z j = (dysonSolPair γ hz).1 j := by
  classical
  change (if hz' : z ∈ TauCeti.extNonnegReals then (dysonSolPair γ hz').1 j else 0) = _
  simp [hz]

private lemma dysonLeftEntry_eq_solPair {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (i : Fin n) :
    dysonLeftEntry γ z i = (dysonSolPair γ hz).2 i := by
  classical
  change (if hz' : z ∈ TauCeti.extNonnegReals then (dysonSolPair γ hz').2 i else 0) = _
  simp [hz]

/-- Off `TauCeti.extNonnegReals`, `dysonRightEntry` defaults to `0`. -/
@[simp] theorem dysonRightEntry_of_notMem {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∉ TauCeti.extNonnegReals) (j : Fin p) :
    dysonRightEntry γ z j = 0 := by
  classical
  change (if hz' : z ∈ TauCeti.extNonnegReals then (dysonSolPair γ hz').1 j else 0) = 0
  simp [hz]

/-- Off `TauCeti.extNonnegReals`, `dysonLeftEntry` defaults to `0`. -/
@[simp] theorem dysonLeftEntry_of_notMem {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∉ TauCeti.extNonnegReals) (i : Fin n) :
    dysonLeftEntry γ z i = 0 := by
  classical
  change (if hz' : z ∈ TauCeti.extNonnegReals then (dysonSolPair γ hz').2 i else 0) = 0
  simp [hz]

/-- Canonical feature-space diagonal Dyson matrix `T_p(z) = diag(T_p^{(0)}(z), ...)`. -/
def dysonRightSol {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (z : ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.diagonal (dysonRightEntry γ z)

/-- Definitional expansion of `ProbabilityTheory.dysonRightSol`. -/
theorem dysonRightSol_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (z : ℂ) :
    dysonRightSol γ z = Matrix.diagonal (dysonRightEntry γ z) := by rfl

@[simp, grind =] theorem dysonRightSol_apply_same {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (z : ℂ) (j : Fin p) : dysonRightSol γ z j j = dysonRightEntry γ z j := by
  simp [dysonRightSol_def]

@[simp, grind =] theorem dysonRightSol_apply_ne {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (z : ℂ) {j k : Fin p} (hjk : j ≠ k) : dysonRightSol γ z j k = 0 := by
  simp [dysonRightSol_def, hjk]

/-- Canonical sample-space companion diagonal Dyson matrix
`T̃_n(z) = diag(T̃_n^{(0)}(z), ...)`. -/
def dysonLeftSol {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (dysonLeftEntry γ z)

/-- Definitional expansion of `ProbabilityTheory.dysonLeftSol`. -/
theorem dysonLeftSol_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (z : ℂ) :
    dysonLeftSol γ z = Matrix.diagonal (dysonLeftEntry γ z) := by rfl

@[simp, grind =] theorem dysonLeftSol_apply_same {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (z : ℂ) (i : Fin n) : dysonLeftSol γ z i i = dysonLeftEntry γ z i := by
  simp [dysonLeftSol_def]

@[simp, grind =] theorem dysonLeftSol_apply_ne {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (z : ℂ) {i k : Fin n} (hik : i ≠ k) : dysonLeftSol γ z i k = 0 := by
  simp [dysonLeftSol_def, hik]

/-- `(dysonRightEntry γ z, dysonLeftEntry γ z)` solves `IsBipartiteDysonSol γ z` for every
`z ∈ TauCeti.extNonnegReals`. -/
theorem isBipartiteDysonSol_dysonEntry {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    IsBipartiteDysonSol γ z (dysonRightEntry γ z) (dysonLeftEntry γ z) := by
  have h1 : dysonRightEntry γ z = (dysonSolPair γ hz).1 :=
    funext fun j ↦ dysonRightEntry_eq_solPair γ hz j
  have h2 : dysonLeftEntry γ z = (dysonSolPair γ hz).2 :=
    funext fun i ↦ dysonLeftEntry_eq_solPair γ hz i
  rw [h1, h2]; exact (dysonSolPair_spec γ hz).1

/-- On `TauCeti.extNonnegReals`, `0 < Im(ζ(z) * dysonRightEntry γ z j)`. -/
theorem im_dysonZeta_mul_dysonRightEntry_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (j : Fin p) :
    0 < (dysonZeta z * dysonRightEntry γ z j).im := by
  rw [dysonRightEntry_eq_solPair γ hz j]; exact (dysonSolPair_spec γ hz).2.1 j

/-- On `TauCeti.extNonnegReals`, `0 < Im(ζ(z) * dysonLeftEntry γ z i)`. -/
theorem im_dysonZeta_mul_dysonLeftEntry_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (i : Fin n) :
    0 < (dysonZeta z * dysonLeftEntry γ z i).im := by
  rw [dysonLeftEntry_eq_solPair γ hz i]; exact (dysonSolPair_spec γ hz).2.2 i

/-- Right Dyson equation at `z ∈ TauCeti.extNonnegReals`. -/
theorem dysonRightEntry_eq {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (j : Fin p) :
    dysonRightEntry γ z j = -(z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * dysonLeftEntry γ z i))⁻¹ :=
  ((isBipartiteDysonSol_dysonEntry γ hz).1 j).2

/-- Left Dyson equation at `z ∈ TauCeti.extNonnegReals`. -/
theorem dysonLeftEntry_eq {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (i : Fin n) :
    dysonLeftEntry γ z i = -(z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * dysonRightEntry γ z j))⁻¹ :=
  ((isBipartiteDysonSol_dysonEntry γ hz).2 i).2

/-- Nonzero right Dyson entries on `TauCeti.extNonnegReals`. -/
theorem dysonRightEntry_ne_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (j : Fin p) : dysonRightEntry γ z j ≠ 0 := by
  have h := (isBipartiteDysonSol_dysonEntry γ hz).1 j
  rw [h.2]; exact neg_ne_zero.mpr (inv_ne_zero h.1)

/-- Nonzero left Dyson entries on `TauCeti.extNonnegReals`. -/
theorem dysonLeftEntry_ne_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (i : Fin n) : dysonLeftEntry γ z i ≠ 0 := by
  have h := (isBipartiteDysonSol_dysonEntry γ hz).2 i
  rw [h.2]; exact neg_ne_zero.mpr (inv_ne_zero h.1)

/-- Nonzero denominator `1 + n⁻¹ ∑_j γ_{ij}^2 T_p^{(j)}(z) ≠ 0` on `TauCeti.extNonnegReals`. -/
theorem one_add_trace_rowVarDiag_mul_dysonRightSol_ne_zero {n p : ℕ}
    (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (i : Fin n) :
    1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * dysonRightEntry γ z j ≠ 0 :=
  right_ne_zero_of_mul ((isBipartiteDysonSol_dysonEntry γ hz).2 i).1

/-- Nonzero denominator `1 + n⁻¹ ∑_i γ_{ij}^2 T̃_n^{(i)}(z) ≠ 0` on `TauCeti.extNonnegReals`. -/
theorem one_add_trace_colVarDiag_mul_dysonLeftSol_ne_zero {n p : ℕ}
    (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (j : Fin p) :
    1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * dysonLeftEntry γ z i ≠ 0 :=
  right_ne_zero_of_mul ((isBipartiteDysonSol_dysonEntry γ hz).1 j).1

private lemma upperFixed_eq_of_isBipartiteDysonSol_zeta {n p : ℕ}
    (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals)
    {T : Fin p → ℂ} {Ttilde : Fin n → ℂ} (hsol : IsBipartiteDysonSol γ z T Ttilde)
    (hT : ∀ j : Fin p, 0 < (dysonZeta z * T j).im) :
    (fun j : Fin p ↦ dysonZeta z * T j) = fun j : Fin p ↦ (dysonUpperFixed γ hz j : ℂ) := by
  let ζ : ℍ := ⟨dysonZeta z, dysonZeta_im_pos hz⟩
  have hζ_ne : dysonZeta z ≠ 0 := dysonZeta_ne_zero hz
  have hsq : dysonZeta z * dysonZeta z = z := by rw [← sq, dysonZeta_sq]
  let u : Fin p → ℍ := fun j ↦ ⟨dysonZeta z * T j, hT j⟩
  have hmul (D : ℂ) : dysonZeta z * -(dysonZeta z * D)⁻¹ = -D⁻¹ := by
    rw [mul_neg, mul_inv_rev, mul_comm _ (dysonZeta z)⁻¹, ← mul_assoc, mul_inv_cancel₀ hζ_ne,
      one_mul]
  have hu_Ttilde : ∀ i : Fin n, dysonZeta z * Ttilde i = (dysonTildePsi γ ζ u i : ℂ) := by
    intro i
    have hprod := zeta_mul_one_add_sum n (fun j ↦ (γ i j) ^ 2) hsq T
    rw [(hsol.2 i).2, hprod, hmul]
    rfl
  have hu_fix : dysonPhi γ ζ u = u := by
    ext j
    have hprod := zeta_mul_one_add_sum n (fun i ↦ (γ i j) ^ 2) hsq Ttilde
    simp_rw [hu_Ttilde] at hprod
    change (dysonPhi γ ζ u j : ℂ) = (u j : ℂ)
    have hj_rhs : (u j : ℂ) = dysonZeta z * T j := rfl
    rw [hj_rhs, (hsol.1 j).2, hprod, hmul]
    rfl
  have hu_eq := eq_dysonUpperFixed_of_isFixedPt γ hz hu_fix
  funext j; exact congrArg (fun f : Fin p → ℍ ↦ (f j : ℂ)) hu_eq

private lemma dysonZeta_mul_dysonRightEntry_eq_upperFixed {n p : ℕ}
    (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    (fun j : Fin p ↦ dysonZeta z * dysonRightEntry γ z j) =
      fun j : Fin p ↦ (dysonUpperFixed γ hz j : ℂ) :=
  upperFixed_eq_of_isBipartiteDysonSol_zeta γ hz (isBipartiteDysonSol_dysonEntry γ hz)
    (im_dysonZeta_mul_dysonRightEntry_pos γ hz)

/-- Cut-plane uniqueness: any solution `(T, T̃)` of `IsBipartiteDysonSol γ z` with
`0 < Im(ζ(z) * T j)` for all `j` agrees with `(dysonRightEntry γ z, dysonLeftEntry γ z)`. -/
theorem eq_dysonEntry_of_isBipartiteDysonSol_zeta {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) {T : Fin p → ℂ} {Ttilde : Fin n → ℂ}
    (hsol : IsBipartiteDysonSol γ z T Ttilde)
    (hT : ∀ j : Fin p, 0 < (dysonZeta z * T j).im) :
    T = dysonRightEntry γ z ∧ Ttilde = dysonLeftEntry γ z := by
  have hζ_ne : dysonZeta z ≠ 0 := dysonZeta_ne_zero hz
  have hL := upperFixed_eq_of_isBipartiteDysonSol_zeta γ hz hsol hT
  have hR := dysonZeta_mul_dysonRightEntry_eq_upperFixed γ hz
  have hT_eq : T = dysonRightEntry γ z := funext fun j ↦
    mul_left_cancel₀ hζ_ne ((congrFun hL j).trans (congrFun hR j).symm)
  refine ⟨hT_eq, funext fun i ↦ ?_⟩
  rw [(hsol.2 i).2, hT_eq, dysonLeftEntry_eq γ hz i]

end DysonSolutions

/-! ### Picard iteration and cut-plane holomorphy -/

section Holomorphy

/-- Rescaled Picard iterates `u^{(m)}(z) = dysonPicard γ m z` satisfying `u^{(0)} = -ζ(z)⁻¹` and
converging uniformly on compact subsets of `ℂ \ [0, ∞)` to `ζ(z) * dysonRightEntry γ z`. -/
def dysonPicard {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) : ℕ → ℂ → Fin p → ℂ
  | 0, z, _ => -(dysonZeta z)⁻¹
  | m + 1, z, j =>
      -(dysonZeta z + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) *
        -(dysonZeta z + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin p, (((γ i k) ^ 2 : ℝ) : ℂ) *
          dysonPicard γ m z k)⁻¹)⁻¹

/-- Base step of `ProbabilityTheory.dysonPicard`. -/
@[simp] theorem dysonPicard_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (z : ℂ) (j : Fin p) :
    dysonPicard γ 0 z j = -(dysonZeta z)⁻¹ := by rfl

/-- Recursive step of `ProbabilityTheory.dysonPicard`. -/
@[simp] theorem dysonPicard_succ {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (m : ℕ) (z : ℂ)
    (j : Fin p) :
    dysonPicard γ (m + 1) z j =
      -(dysonZeta z + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) *
        -(dysonZeta z + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin p, (((γ i k) ^ 2 : ℝ) : ℂ) *
          dysonPicard γ m z k)⁻¹)⁻¹ := by rfl

private lemma dysonPicard_eq_iterate {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (m : ℕ) (j : Fin p) :
    dysonPicard γ m z j =
      (((dysonPhi γ ⟨dysonZeta z, dysonZeta_im_pos hz⟩)^[m]
        (dysonSeed ⟨dysonZeta z, dysonZeta_im_pos hz⟩)) j : ℂ) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', dysonPicard_succ]; simp only [ih]; rfl

private lemma dysonPicard_den1_ne_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (m : ℕ) (i : Fin n) :
    dysonZeta z + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin p, (((γ i k) ^ 2 : ℝ) : ℂ) *
      dysonPicard γ m z k ≠ 0 := by
  have heq : ∀ k : Fin p, dysonPicard γ m z k =
      (((dysonPhi γ ⟨dysonZeta z, dysonZeta_im_pos hz⟩)^[m]
        (dysonSeed ⟨dysonZeta z, dysonZeta_im_pos hz⟩)) k : ℂ) :=
    fun k ↦ dysonPicard_eq_iterate γ hz m k
  simp_rw [heq]
  intro h0
  have him := dysonTildePsi_den_im_pos γ ⟨dysonZeta z, dysonZeta_im_pos hz⟩
    ((dysonPhi γ ⟨dysonZeta z, dysonZeta_im_pos hz⟩)^[m]
      (dysonSeed ⟨dysonZeta z, dysonZeta_im_pos hz⟩)) i
  change 0 < (dysonZeta z + (invN n : ℂ) * _).im at him
  rw [invN, h0, Complex.zero_im] at him
  exact lt_irrefl _ him

private lemma dysonPicard_den2_ne_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (m : ℕ) (j : Fin p) :
    dysonZeta z + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) *
      -(dysonZeta z + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin p, (((γ i k) ^ 2 : ℝ) : ℂ) *
        dysonPicard γ m z k)⁻¹ ≠ 0 := by
  have heq : ∀ k : Fin p, dysonPicard γ m z k =
      (((dysonPhi γ ⟨dysonZeta z, dysonZeta_im_pos hz⟩)^[m]
        (dysonSeed ⟨dysonZeta z, dysonZeta_im_pos hz⟩)) k : ℂ) :=
    fun k ↦ dysonPicard_eq_iterate γ hz m k
  simp_rw [heq]
  intro h0
  have him := dysonPhi_den_im_pos γ ⟨dysonZeta z, dysonZeta_im_pos hz⟩
    ((dysonPhi γ ⟨dysonZeta z, dysonZeta_im_pos hz⟩)^[m]
      (dysonSeed ⟨dysonZeta z, dysonZeta_im_pos hz⟩)) j
  change 0 < (dysonZeta z + (invN n : ℂ) * ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) *
    -(dysonZeta z + (invN n : ℂ) * _ )⁻¹).im at him
  rw [invN, h0, Complex.zero_im] at him
  exact lt_irrefl _ him

/-- Convergence of the rescaled Picard iterates `dysonPicard γ m z j` to
`dysonZeta z * dysonRightEntry γ z j` for every `z ∈ TauCeti.extNonnegReals`. -/
theorem tendsto_dysonPicard {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (j : Fin p) :
    Tendsto (fun m : ℕ ↦ dysonPicard γ m z j) atTop
      (𝓝 (dysonZeta z * dysonRightEntry γ z j)) := by
  let ζ : ℍ := ⟨dysonZeta z, dysonZeta_im_pos hz⟩
  have htend_H : Tendsto (fun m : ℕ ↦ (dysonPhi γ ζ)^[m] (dysonSeed ζ)) atTop
      (𝓝 (dysonUpperFixed γ hz)) :=
    ContractingWith.tendsto_iterate_efixedPoint' (isClosed_dysonBox γ ζ).isComplete
      (mapsTo_dysonPhi_dysonBox γ ζ) (contractingWith_dysonPhi γ ζ)
      (dysonSeed_mem_dysonBox γ ζ) (edist_ne_top _ _)
  have htend_j : Tendsto (fun m : ℕ ↦ ((dysonPhi γ ζ)^[m] (dysonSeed ζ)) j) atTop
      (𝓝 (dysonUpperFixed γ hz j)) :=
    (continuous_apply j).continuousAt.tendsto.comp htend_H
  have htend_c : Tendsto (fun m : ℕ ↦ (((dysonPhi γ ζ)^[m] (dysonSeed ζ)) j : ℂ)) atTop
      (𝓝 (dysonUpperFixed γ hz j : ℂ)) :=
    UpperHalfPlane.continuous_coe.continuousAt.tendsto.comp htend_j
  rw [← congrFun (dysonZeta_mul_dysonRightEntry_eq_upperFixed γ hz) j] at htend_c
  exact htend_c.congr fun m ↦ (dysonPicard_eq_iterate γ hz m j).symm

private lemma analyticOnNhd_dysonPicard {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (m : ℕ) (j : Fin p) :
    AnalyticOnNhd ℂ (fun z ↦ dysonPicard γ m z j) TauCeti.extNonnegReals := by
  induction m generalizing j with
  | zero =>
    intro z hz; exact ((analyticOnNhd_dysonZeta z hz).inv (dysonZeta_ne_zero hz)).fun_neg
  | succ m ih =>
    intro z hz
    have hden1 : ∀ i : Fin n, AnalyticAt ℂ (fun w ↦ dysonZeta w + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ k : Fin p, (((γ i k) ^ 2 : ℝ) : ℂ) * dysonPicard γ m w k) z := fun i ↦
      (analyticOnNhd_dysonZeta z hz).fun_add (analyticAt_const.fun_mul
        (Finset.analyticAt_fun_sum Finset.univ fun k _ ↦ analyticAt_const.fun_mul (ih k z hz)))
    have hterm : ∀ i : Fin n, AnalyticAt ℂ (fun w ↦ -(dysonZeta w + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ k : Fin p, (((γ i k) ^ 2 : ℝ) : ℂ) * dysonPicard γ m w k)⁻¹) z := fun i ↦
      ((hden1 i).inv (dysonPicard_den1_ne_zero γ hz m i)).fun_neg
    have hden2 : AnalyticAt ℂ (fun w ↦ dysonZeta w + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * -(dysonZeta w + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ k : Fin p, (((γ i k) ^ 2 : ℝ) : ℂ) * dysonPicard γ m w k)⁻¹) z :=
      (analyticOnNhd_dysonZeta z hz).fun_add (analyticAt_const.fun_mul
        (Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ analyticAt_const.fun_mul (hterm i)))
    have hinv : AnalyticAt ℂ (fun w ↦ -(dysonZeta w + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * -(dysonZeta w + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ k : Fin p, (((γ i k) ^ 2 : ℝ) : ℂ) * dysonPicard γ m w k)⁻¹)⁻¹) z :=
      (hden2.inv (dysonPicard_den2_ne_zero γ hz m j)).fun_neg
    exact hinv.congr (Eventually.of_forall fun w ↦ (dysonPicard_succ γ m w j).symm)

private lemma dist_dysonPicard_le {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {delta Rz cMin Rmax qMax θMax : ℝ} (hdelta_pos : 0 < delta)
    (hcMin_pos : 0 < cMin) (hqMax_lt : qMax < 1) (hθMax_nn : 0 ≤ θMax)
    (hcMin_def : cMin = delta / (Rz + maxVarSq γ / delta) ^ 2)
    (hRmax_def : Rmax = Real.arsinh (delta⁻¹ / cMin))
    (hqMax_def : qMax = maxVarSq γ / (delta ^ 2 + maxVarSq γ))
    (hθMax_def : θMax = Real.arsinh (qMax * Real.sinh Rmax) / Rmax)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (hδ_le : delta ≤ (dysonZeta z).im)
    (hRz_ge : ‖dysonZeta z‖ ≤ Rz) (m : ℕ) (j : Fin p) :
    dist (dysonPicard γ m z j) (dysonZeta z * dysonRightEntry γ z j) ≤
      delta⁻¹ * (Real.exp (2 * Rmax * θMax ^ m) - 1) := by
  rw [dysonPicard_eq_iterate γ hz m j,
    congrFun (dysonZeta_mul_dysonRightEntry_eq_upperFixed γ hz) j]
  let ζ : ℍ := ⟨dysonZeta z, dysonZeta_im_pos hz⟩
  have hm := maxVarSq_nonneg γ
  have hcMin_le : cMin ≤ dysonBoxImMin γ ζ := by
    rw [hcMin_def]; dsimp [dysonBoxImMin]
    have hden : ‖(ζ : ℂ)‖ + maxVarSq γ / ζ.im ≤ Rz + maxVarSq γ / delta :=
      add_le_add hRz_ge (div_le_div_of_nonneg_left hm hdelta_pos hδ_le)
    have hden_pos1 : 0 < ‖(ζ : ℂ)‖ + maxVarSq γ / ζ.im :=
      add_pos_of_pos_of_nonneg (lt_of_lt_of_le (hdelta_pos.trans_le hδ_le)
        ((le_abs_self _).trans (Complex.abs_im_le_norm _))) (div_nonneg hm ζ.im_pos.le)
    exact (div_le_div_of_nonneg_left hdelta_pos.le (sq_pos_of_pos hden_pos1)
      (pow_le_pow_left₀ hden_pos1.le hden 2)).trans
      (div_le_div_of_nonneg_right hδ_le (sq_nonneg _))
  have hR_le : dysonBoxRadius γ ζ ≤ Rmax := by
    rw [hRmax_def]; dsimp [dysonBoxRadius]
    exact Real.arsinh_le_arsinh.mpr (div_le_div₀ (inv_nonneg.mpr hdelta_pos.le)
      (inv_anti₀ hdelta_pos hδ_le) hcMin_pos hcMin_le)
  have hq_le : dysonQ γ ζ ≤ qMax := by
    rw [hqMax_def]; dsimp [dysonQ]
    have hd1 : 0 < delta ^ 2 + maxVarSq γ := add_pos_of_pos_of_nonneg (sq_pos_of_pos hdelta_pos) hm
    have hd2 : 0 < ζ.im ^ 2 + maxVarSq γ :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos ζ.im_pos) hm
    rw [div_le_div_iff₀ hd2 hd1]
    have hsq : delta ^ 2 ≤ ζ.im ^ 2 := pow_le_pow_left₀ hdelta_pos.le hδ_le 2
    nlinarith
  have hθ_le : (dysonTheta γ ζ : ℝ) ≤ θMax := by
    rw [hθMax_def]
    exact ratio_arsinh_mul_sinh_le (dysonQ_nonneg γ ζ) hq_le hqMax_lt (dysonBoxRadius_pos γ ζ) hR_le
  have hiter_mem : ∀ k : ℕ, (dysonPhi γ ζ)^[k] (dysonSeed ζ) ∈ dysonBox γ ζ := fun k ↦ by
    induction k with
    | zero => exact dysonSeed_mem_dysonBox γ ζ
    | succ k ih => rw [Function.iterate_succ_apply']; exact mapsTo_dysonPhi_dysonBox γ ζ ih
  have hfix_mem : dysonUpperFixed γ hz ∈ dysonBox γ ζ :=
    ContractingWith.efixedPoint_mem' (isClosed_dysonBox γ ζ).isComplete
      (mapsTo_dysonPhi_dysonBox γ ζ) (contractingWith_dysonPhi γ ζ)
      (dysonSeed_mem_dysonBox γ ζ) (edist_ne_top _ _)
  have hcontr := (contractingWith_dysonPhi γ ζ).toLipschitzWith
  have hpow : ∀ k : ℕ, dist ((dysonPhi γ ζ)^[k] (dysonSeed ζ)) (dysonUpperFixed γ hz) ≤
      (dysonTheta γ ζ : ℝ) ^ k * dist (dysonSeed ζ) (dysonUpperFixed γ hz) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      have hstep := hcontr.dist_le_mul ⟨(dysonPhi γ ζ)^[k] (dysonSeed ζ), hiter_mem k⟩
        ⟨dysonUpperFixed γ hz, hfix_mem⟩
      rw [Subtype.dist_eq, Subtype.dist_eq] at hstep
      change dist (dysonPhi γ ζ ((dysonPhi γ ζ)^[k] (dysonSeed ζ)))
          (dysonPhi γ ζ (dysonUpperFixed γ hz)) ≤
          (dysonTheta γ ζ : ℝ) *
            dist ((dysonPhi γ ζ)^[k] (dysonSeed ζ)) (dysonUpperFixed γ hz) at hstep
      rw [dysonUpperFixed_isFixedPt γ hz] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_left ih (dysonTheta γ ζ).coe_nonneg)
  have hdist_iter : dist ((dysonPhi γ ζ)^[m] (dysonSeed ζ)) (dysonUpperFixed γ hz) ≤
      2 * Rmax * θMax ^ m := by
    have h0 := dist_le_two_mul_dysonBoxRadius γ ζ (dysonSeed_mem_dysonBox γ ζ) hfix_mem
    calc dist ((dysonPhi γ ζ)^[m] (dysonSeed ζ)) (dysonUpperFixed γ hz)
        ≤ (dysonTheta γ ζ : ℝ) ^ m * dist (dysonSeed ζ) (dysonUpperFixed γ hz) := hpow m
      _ ≤ θMax ^ m * (2 * dysonBoxRadius γ ζ) :=
          mul_le_mul (pow_le_pow_left₀ (dysonTheta γ ζ).coe_nonneg hθ_le m) h0 dist_nonneg
            (pow_nonneg hθMax_nn m)
      _ ≤ θMax ^ m * (2 * Rmax) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hθMax_nn m)
      _ = 2 * Rmax * θMax ^ m := by ring
  have hj_dist : dist (((dysonPhi γ ζ)^[m] (dysonSeed ζ)) j) (dysonUpperFixed γ hz j) ≤
      2 * Rmax * θMax ^ m := (dist_le_pi_dist _ _ j).trans hdist_iter
  have him_fix : (dysonUpperFixed γ hz j).im ≤ delta⁻¹ :=
    (((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hfix_mem j).1).trans
      (inv_anti₀ hdelta_pos hδ_le)
  have hexp_ge : 0 ≤ Real.exp (dist (((dysonPhi γ ζ)^[m] (dysonSeed ζ)) j)
      (dysonUpperFixed γ hz j)) - 1 := by
    linarith [Real.one_le_exp (@dist_nonneg ℍ _ (((dysonPhi γ ζ)^[m] (dysonSeed ζ)) j)
      (dysonUpperFixed γ hz j))]
  calc dist (((dysonPhi γ ζ)^[m] (dysonSeed ζ)) j : ℂ) (dysonUpperFixed γ hz j : ℂ)
      ≤ (dysonUpperFixed γ hz j).im * (Real.exp (dist (((dysonPhi γ ζ)^[m] (dysonSeed ζ)) j)
          (dysonUpperFixed γ hz j)) - 1) :=
        UpperHalfPlane.dist_coe_le (((dysonPhi γ ζ)^[m] (dysonSeed ζ)) j) (dysonUpperFixed γ hz j)
    _ ≤ delta⁻¹ * (Real.exp (2 * Rmax * θMax ^ m) - 1) :=
        mul_le_mul him_fix (sub_le_sub_right (Real.exp_le_exp.mpr hj_dist) 1) hexp_ge
          (inv_pos.mpr hdelta_pos).le

/-- Holomorphy of `z ↦ dysonRightEntry γ z j` on `TauCeti.extNonnegReals`. -/
theorem analyticOnNhd_dysonRightEntry {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    AnalyticOnNhd ℂ (fun z ↦ dysonRightEntry γ z j) TauCeti.extNonnegReals := by
  classical
  intro z₀ hz₀
  have hcont_zeta : ContinuousAt dysonZeta z₀ :=
    (analyticOnNhd_dysonZeta z₀ hz₀).continuousAt
  have hz₀_im : 0 < (dysonZeta z₀).im := dysonZeta_im_pos hz₀
  have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ TauCeti.extNonnegReals :=
    TauCeti.isOpen_extNonnegReals.mem_nhds hz₀
  have h2 : ∀ᶠ z in 𝓝 z₀, (dysonZeta z₀).im / 2 ≤ (dysonZeta z).im :=
    (Complex.continuous_im.continuousAt.comp hcont_zeta).tendsto.eventually
      (Ici_mem_nhds (by change (dysonZeta z₀).im / 2 < (dysonZeta z₀).im; linarith [hz₀_im]))
  have h3 : ∀ᶠ z in 𝓝 z₀, ‖dysonZeta z‖ ≤ ‖dysonZeta z₀‖ + 1 :=
    (continuous_norm.continuousAt.comp hcont_zeta).tendsto.eventually
      (Iic_mem_nhds (by change ‖dysonZeta z₀‖ < ‖dysonZeta z₀‖ + 1; linarith))
  obtain ⟨r, hr_pos, hsub⟩ := Metric.mem_nhds_iff.mp (h1.and (h2.and h3))
  have hr_sub : Metric.ball z₀ r ⊆ TauCeti.extNonnegReals := fun z hz ↦ (hsub hz).1
  have hr_bd : ∀ z ∈ Metric.ball z₀ r, (dysonZeta z₀).im / 2 ≤ (dysonZeta z).im ∧
      ‖dysonZeta z‖ ≤ ‖dysonZeta z₀‖ + 1 := fun z hz ↦ (hsub hz).2
  have hm := maxVarSq_nonneg γ
  let delta : ℝ := (dysonZeta z₀).im / 2
  have hdelta_pos : 0 < delta := half_pos hz₀_im
  let Rz : ℝ := ‖dysonZeta z₀‖ + 1
  have hRz_pos : 0 < Rz := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  let cMin : ℝ := delta / (Rz + maxVarSq γ / delta) ^ 2
  have hcMin_pos : 0 < cMin :=
    div_pos hdelta_pos
      (sq_pos_of_pos (add_pos_of_pos_of_nonneg hRz_pos (div_nonneg hm hdelta_pos.le)))
  let Rmax : ℝ := Real.arsinh (delta⁻¹ / cMin)
  have hRmax_pos : 0 < Rmax :=
    Real.arsinh_pos_iff.mpr (div_pos (inv_pos.mpr hdelta_pos) hcMin_pos)
  let qMax : ℝ := maxVarSq γ / (delta ^ 2 + maxVarSq γ)
  have hqMax_nn : 0 ≤ qMax :=
    div_nonneg hm (add_nonneg (sq_nonneg delta) hm)
  have hqMax_lt : qMax < 1 := by
    dsimp [qMax]; rw [div_lt_one (add_pos_of_pos_of_nonneg (sq_pos_of_pos hdelta_pos) hm)]
    linarith [sq_pos_of_pos hdelta_pos]
  let θMax : ℝ := Real.arsinh (qMax * Real.sinh Rmax) / Rmax
  have hθMax_nn : 0 ≤ θMax := div_nonneg (Real.arsinh_nonneg_iff.mpr
    (mul_nonneg hqMax_nn (Real.sinh_nonneg_iff.mpr hRmax_pos.le))) hRmax_pos.le
  have hθMax_lt : θMax < 1 := by
    dsimp [θMax]; rw [div_lt_one hRmax_pos]
    calc Real.arsinh (qMax * Real.sinh Rmax) < Real.arsinh (Real.sinh Rmax) :=
          Real.arsinh_strictMono (mul_lt_of_lt_one_left (Real.sinh_pos_iff.mpr hRmax_pos) hqMax_lt)
      _ = Rmax := Real.arsinh_sinh Rmax
  let target : ℂ → ℂ := fun z ↦ dysonZeta z * dysonRightEntry γ z j
  have hunif_u : TendstoUniformlyOn (fun m z ↦ dysonPicard γ m z j) target atTop
      (Metric.ball z₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro eps heps
    have hlim : Tendsto (fun m : ℕ ↦ delta⁻¹ * (Real.exp (2 * Rmax * θMax ^ m) - 1)) atTop
        (𝓝 (delta⁻¹ * (Real.exp 0 - 1))) := by
      refine tendsto_const_nhds.mul ?_
      refine (Real.continuous_exp.continuousAt.tendsto.comp ?_).sub tendsto_const_nhds
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθMax_nn hθMax_lt)
    simp only [Real.exp_zero, sub_self, mul_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds heps)] with m hm z hzB
    rw [dist_comm]
    exact (dist_dysonPicard_le γ hdelta_pos hcMin_pos hqMax_lt hθMax_nn rfl rfl rfl rfl
      (hr_sub hzB) (hr_bd z hzB).1 (hr_bd z hzB).2 m j).trans_lt hm
  have hdiff : DifferentiableOn ℂ target (Metric.ball z₀ r) :=
    hunif_u.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun m ↦ (analyticOnNhd_dysonPicard γ m j).differentiableOn.mono hr_sub)
      Metric.isOpen_ball
  have hadiv : AnalyticAt ℂ (fun z ↦ target z / dysonZeta z) z₀ :=
    ((hdiff.analyticOnNhd Metric.isOpen_ball) z₀ (Metric.mem_ball_self hr_pos)).div
      (analyticOnNhd_dysonZeta z₀ hz₀) (dysonZeta_ne_zero hz₀)
  refine hadiv.congr ?_
  filter_upwards [TauCeti.isOpen_extNonnegReals.mem_nhds hz₀] with z hz
  exact mul_div_cancel_left₀ _ (dysonZeta_ne_zero hz)

/-- Holomorphy of `z ↦ dysonLeftEntry γ z i` on `TauCeti.extNonnegReals`. -/
theorem analyticOnNhd_dysonLeftEntry {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    AnalyticOnNhd ℂ (fun z ↦ dysonLeftEntry γ z i) TauCeti.extNonnegReals := by
  intro z hz
  have hden : AnalyticAt ℂ (fun w ↦ w * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * dysonRightEntry γ w j)) z :=
    analyticAt_id.fun_mul (analyticAt_const.fun_add (analyticAt_const.fun_mul
      (Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
        analyticAt_const.fun_mul (analyticOnNhd_dysonRightEntry γ j z hz))))
  have hinv : AnalyticAt ℂ (fun w ↦ -(w * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * dysonRightEntry γ w j))⁻¹) z :=
    (hden.inv ((isBipartiteDysonSol_dysonEntry γ hz).2 i).1).fun_neg
  refine hinv.congr ?_
  filter_upwards [TauCeti.isOpen_extNonnegReals.mem_nhds hz] with w hw
  exact (dysonLeftEntry_eq γ hw i).symm

section L2Norm

open scoped Matrix.Norms.L2Operator

/-- Holomorphy of the feature-space diagonal Dyson matrix `z ↦ dysonRightSol γ z` on
`TauCeti.extNonnegReals`. -/
theorem analyticOnNhd_dysonRightSol {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    AnalyticOnNhd ℂ (dysonRightSol γ) TauCeti.extNonnegReals := by
  have hfun : dysonRightSol γ =
      fun w ↦ ∑ j : Fin p, dysonRightEntry γ w j • Matrix.single j j (1 : ℂ) := by
    ext w a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab; simp [Matrix.single_apply]
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite, mul_one, mul_zero,
        dysonRightSol_apply_ne _ _ hab]
      exact (Finset.sum_eq_zero fun c _ ↦
        ite_eq_right_iff.mpr fun ⟨hca, hcb⟩ ↦ (hab (hca.symm.trans hcb)).elim).symm
  rw [hfun]
  intro z hz
  exact Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
    (analyticOnNhd_dysonRightEntry γ j z hz).smul analyticAt_const

/-- Holomorphy of the sample-space companion diagonal Dyson matrix `z ↦ dysonLeftSol γ z` on
`TauCeti.extNonnegReals`. -/
theorem analyticOnNhd_dysonLeftSol {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    AnalyticOnNhd ℂ (dysonLeftSol γ) TauCeti.extNonnegReals := by
  have hfun : dysonLeftSol γ =
      fun w ↦ ∑ i : Fin n, dysonLeftEntry γ w i • Matrix.single i i (1 : ℂ) := by
    ext w a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab; simp [Matrix.single_apply]
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite, mul_one, mul_zero,
        dysonLeftSol_apply_ne _ _ hab]
      exact (Finset.sum_eq_zero fun c _ ↦
        ite_eq_right_iff.mpr fun ⟨hca, hcb⟩ ↦ (hab (hca.symm.trans hcb)).elim).symm
  rw [hfun]
  intro z hz
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
    (analyticOnNhd_dysonLeftEntry γ i z hz).smul analyticAt_const

end L2Norm

end Holomorphy

end ProbabilityTheory
