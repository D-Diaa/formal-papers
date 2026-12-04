module

public import PaperLib.NumericalAnalysis.Approximation.PadeBlaschke
public import PaperLib.NumericalAnalysis.Approximation.HelmholtzPropagator

/-!
# Diagonal Padé Approximants to the Helmholtz Square-Root Propagator

Develops the diagonal $[P/P]$ Padé approximation theory for the wide-angle one-way Helmholtz
square-root propagator $f_t(z) = \exp(\mathrm{i}\,t\,(\sqrt{1 + z} - 1))$, building on the
conjugate-unitary Padé symmetry, Blaschke contraction theory, and Helmholtz Taylor series
recurrence:
1. the Cramer–Toeplitz diagonal $[P/P]$ Padé polynomials $T_{t,P}, Q_{t,P} \in \mathbb{C}[X]$ and
   rational propagator symbol $R_{t,P}(z) = T_{t,P}(z) / Q_{t,P}(z)$;
2. conjugate-reciprocity symmetry $Q_{t,P} = \overline{T_{t,P}}$, exact degree
   $\deg Q_{t,P} = \deg T_{t,P} = P$, normalization $Q_{t,P}(0) = T_{t,P}(0) = R_{t,P}(0) = 1$,
   and real-axis unitarity $\|R_{t,P}(x)\| = 1$ whenever $\det A_P^{(P)}(t) \neq 0$;
3. the canonical open forward-step lower half-plane pole conjecture of Walsken, Ehrhardt, and
   Petrov (2026) (`Polynomial.HelmholtzPadeLowerHalfPlaneConjecture`) and conditional upper
   half-plane Blaschke contraction $\|R_{t,P}(z)\| \le 1$ (strictly $< 1$ on $\mathrm{Im}(z) > 0$
   for $P \ge 1$);
4. unconditional verification of lower half-plane pole localization for $P \in \{0, 1, 2\}$ and
   all $t > 0$ (via explicit root extraction for $P = 1$ and the Hermite–Bezoutian criterion
   for $P = 2$), together with sharpness counterexamples at $t = 0$ and $t < 0$.

## Main declarations

* `Polynomial.helmholtzPadeNum`, `Polynomial.helmholtzPadeDen`, `Complex.helmholtzPadeRat`:
  Cramer–Toeplitz diagonal $[P/P]$ Helmholtz Padé polynomials and rational symbol, with
  Baker property, conjugate symmetry $Q_{t,P} = \overline{T_{t,P}}$, exact degree $P$, and
  real-axis unitarity.
* `Polynomial.HasLowerHalfPlaneHelmholtzPadePoles`,
  `Polynomial.HelmholtzPadeLowerHalfPlaneConjecture`: lower half-plane pole property and
  forward-step pole-localization conjecture, with conditional upper half-plane contraction
  (`Complex.norm_helmholtzPadeRat_le_one_of_conjecture`,
  `Complex.norm_helmholtzPadeRat_eq_one_iff_im_eq_zero_of_conjecture`).
* `Polynomial.hasLowerHalfPlaneHelmholtzPadePoles_zero`,
  `Polynomial.hasLowerHalfPlaneHelmholtzPadePoles_one`,
  `Polynomial.hasLowerHalfPlaneHelmholtzPadePoles_two`,
  `Polynomial.exists_hasLowerHalfPlaneHelmholtzPadePoles`,
  `Polynomial.not_hasLowerHalfPlaneHelmholtzPadePoles_zero_left`,
  `Polynomial.not_hasLowerHalfPlaneHelmholtzPadePoles_one_of_neg`: explicit Toeplitz determinants,
  unconditional $P \in \{0, 1, 2\}$ pole localization, non-vacuity witness, and sharpness for
  $t \le 0$.
-/

public section

open scoped Polynomial PowerSeries

/-! ### 1. Diagonal `[P/P]` Helmholtz Padé approximants and conjugate symmetry -/

namespace Polynomial

section DiagonalPade

/-- Cramer–Toeplitz $[P/P]$ Padé numerator polynomial $T_{t,P} \in \mathbb{C}[X]$ of the Helmholtz
square-root propagator. -/
noncomputable def helmholtzPadeNum (t : ℝ) (P : ℕ) : ℂ[X] :=
  PowerSeries.padeNumPoly (PowerSeries.helmholtzPropagatorCoeff t) P P

theorem helmholtzPadeNum_def (t : ℝ) (P : ℕ) :
    helmholtzPadeNum t P =
      PowerSeries.padeNumPoly (PowerSeries.helmholtzPropagatorCoeff t) P P := by rfl

/-- Cramer–Toeplitz $[P/P]$ Padé denominator polynomial $Q_{t,P} \in \mathbb{C}[X]$ of the
Helmholtz square-root propagator. -/
noncomputable def helmholtzPadeDen (t : ℝ) (P : ℕ) : ℂ[X] :=
  PowerSeries.padeDenPoly (PowerSeries.helmholtzPropagatorCoeff t) P P

theorem helmholtzPadeDen_def (t : ℝ) (P : ℕ) :
    helmholtzPadeDen t P =
      PowerSeries.padeDenPoly (PowerSeries.helmholtzPropagatorCoeff t) P P := by rfl

@[simp, grind =]
theorem coeff_helmholtzPadeNum (t : ℝ) (P k : ℕ) :
    (helmholtzPadeNum t P).coeff k =
      if hk : k < P + 1 then
        PowerSeries.padeNumVec (PowerSeries.helmholtzPropagatorCoeff t) P P ⟨k, hk⟩
      else 0 :=
  PowerSeries.coeff_padeNumPoly _ P P k

@[simp, grind =]
theorem coeff_helmholtzPadeDen (t : ℝ) (P k : ℕ) :
    (helmholtzPadeDen t P).coeff k =
      if hk : k < P + 1 then
        PowerSeries.padeDenVec (PowerSeries.helmholtzPropagatorCoeff t) P P ⟨k, hk⟩
      else 0 :=
  PowerSeries.coeff_padeDenPoly _ P P k

/-- Degree bound $\deg T_{t,P} \le P$ for the diagonal Helmholtz Padé numerator. -/
theorem natDegree_helmholtzPadeNum_le (t : ℝ) (P : ℕ) : (helmholtzPadeNum t P).natDegree ≤ P :=
  PowerSeries.natDegree_padeNumPoly_le _ P P

/-- Degree bound $\deg Q_{t,P} \le P$ for the diagonal Helmholtz Padé denominator. -/
theorem natDegree_helmholtzPadeDen_le (t : ℝ) (P : ℕ) : (helmholtzPadeDen t P).natDegree ≤ P :=
  PowerSeries.natDegree_padeDenPoly_le _ P P

end DiagonalPade

end Polynomial

private lemma coeff_helmholtzPropagatorSeries_eq (t : ℝ) :
    (fun k ↦ PowerSeries.coeff k (PowerSeries.helmholtzPropagatorSeries t)) =
      PowerSeries.helmholtzPropagatorCoeff t := by
  ext k; exact PowerSeries.coeff_helmholtzPropagatorSeries t k

namespace Complex

/-- Diagonal $[P/P]$ Padé rational propagator symbol $R_{t,P}(z) = T_{t,P}(z) / Q_{t,P}(z)$. -/
noncomputable def helmholtzPadeRat (t : ℝ) (P : ℕ) (z : ℂ) : ℂ :=
  (Polynomial.helmholtzPadeNum t P).eval z / (Polynomial.helmholtzPadeDen t P).eval z

theorem helmholtzPadeRat_def (t : ℝ) (P : ℕ) (z : ℂ) :
    helmholtzPadeRat t P z =
      (Polynomial.helmholtzPadeNum t P).eval z /
        (Polynomial.helmholtzPadeDen t P).eval z := by rfl

end Complex

namespace Polynomial

section DiagonalPadeSymmetry

/-- When $\det A_P^{(P)}(t) \neq 0$, $(T_{t,P}, Q_{t,P})$ is a Baker $[P/P]$-Padé approximant to
`PowerSeries.helmholtzPropagatorSeries t`. -/
theorem isBakerPadeApprox_helmholtzPadeNum_helmholtzPadeDen {t : ℝ} {P : ℕ}
    (hA : (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) P P).det ≠ 0) :
    PowerSeries.IsBakerPadeApprox (PowerSeries.helmholtzPropagatorSeries t) P P
      (helmholtzPadeNum t P) (helmholtzPadeDen t P) := by
  rw [PowerSeries.helmholtzPropagatorSeries_def, helmholtzPadeNum_def, helmholtzPadeDen_def]
  exact PowerSeries.isBakerPadeApprox_padeNumPoly_padeDenPoly hA

/-- Nonvanishing of $Q_{t,P}$ when $\det A_P^{(P)}(t) \neq 0$. -/
theorem helmholtzPadeDen_ne_zero {t : ℝ} {P : ℕ}
    (hA : (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) P P).det ≠ 0) :
    helmholtzPadeDen t P ≠ 0 := by
  rw [helmholtzPadeDen_def]
  exact PowerSeries.padeDenPoly_ne_zero hA

/-- Normalization $Q_{t,P}(0) = 1$ when $\det A_P^{(P)}(t) \neq 0$. -/
theorem eval_zero_helmholtzPadeDen {t : ℝ} {P : ℕ}
    (hA : (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) P P).det ≠ 0) :
    (helmholtzPadeDen t P).eval 0 = 1 := by
  rw [helmholtzPadeDen_def]
  exact PowerSeries.eval_zero_padeDenPoly hA

/-- Normalization $T_{t,P}(0) = 1$ when $\det A_P^{(P)}(t) \neq 0$. -/
theorem eval_zero_helmholtzPadeNum {t : ℝ} {P : ℕ}
    (hA : (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) P P).det ≠ 0) :
    (helmholtzPadeNum t P).eval 0 = 1 := by
  rw [helmholtzPadeNum_def, PowerSeries.eval_zero_padeNumPoly hA,
    PowerSeries.helmholtzPropagatorCoeff_zero]

/-- **Conjugate symmetry** $Q_{t,P} = \overline{T_{t,P}}$ of the diagonal $[P/P]$ Helmholtz Padé
polynomials when $\det A_P^{(P)}(t) \neq 0$. -/
theorem helmholtzPadeDen_eq_mapConj_helmholtzPadeNum {t : ℝ} {P : ℕ}
    (hA : (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) P P).det ≠ 0) :
    helmholtzPadeDen t P = mapConj (helmholtzPadeNum t P) := by
  have hcoeff := coeff_helmholtzPropagatorSeries_eq t
  have hA' : (PowerSeries.padeAMatrix
      (fun k ↦ (PowerSeries.helmholtzPropagatorSeries t).coeff k) P P).det ≠ 0 := by
    rwa [hcoeff]
  have h := PowerSeries.padeDenPoly_eq_mapConj_padeNumPoly
    (PowerSeries.isConjUnitary_helmholtzPropagatorSeries t) (by simp) hA'
  rwa [hcoeff, ← helmholtzPadeDen_def, ← helmholtzPadeNum_def] at h

/-- Dual conjugate symmetry $T_{t,P} = \overline{Q_{t,P}}$ when $\det A_P^{(P)}(t) \neq 0$. -/
theorem helmholtzPadeNum_eq_mapConj_helmholtzPadeDen {t : ℝ} {P : ℕ}
    (hA : (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) P P).det ≠ 0) :
    helmholtzPadeNum t P = mapConj (helmholtzPadeDen t P) := by
  rw [helmholtzPadeDen_eq_mapConj_helmholtzPadeNum hA, mapConj_mapConj]

/-- Pointwise Schwarz reflection $Q_{t,P}(z) = \overline{T_{t,P}(\overline{z})}$ when
$\det A_P^{(P)}(t) \neq 0$. -/
theorem eval_helmholtzPadeDen_eq_star_eval_helmholtzPadeNum {t : ℝ} {P : ℕ}
    (hA : (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) P P).det ≠ 0)
    (z : ℂ) :
    (helmholtzPadeDen t P).eval z = star ((helmholtzPadeNum t P).eval (star z)) := by
  rw [helmholtzPadeDen_eq_mapConj_helmholtzPadeNum hA, eval_mapConj]

/-- Exact denominator degree $\deg Q_{t,P} = P$ when $\det A_P^{(P)}(t) \neq 0$ and
$\det A_{P+1}^{(P)}(t) \neq 0$. -/
theorem natDegree_helmholtzPadeDen {t : ℝ} {P : ℕ}
    (hA : (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) P P).det ≠ 0)
    (hA1 :
      (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) (P + 1) P).det ≠ 0) :
    (helmholtzPadeDen t P).natDegree = P := by
  rw [helmholtzPadeDen_def]
  exact PowerSeries.natDegree_padeDenPoly hA hA1

/-- Exact numerator degree $\deg T_{t,P} = P$ when $\det A_P^{(P)}(t) \neq 0$ and
$\det A_{P+1}^{(P)}(t) \neq 0$. -/
theorem natDegree_helmholtzPadeNum {t : ℝ} {P : ℕ}
    (hA : (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) P P).det ≠ 0)
    (hA1 :
      (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) (P + 1) P).det ≠ 0) :
    (helmholtzPadeNum t P).natDegree = P := by
  rw [helmholtzPadeNum_eq_mapConj_helmholtzPadeDen hA, natDegree_mapConj,
    natDegree_helmholtzPadeDen hA hA1]

end DiagonalPadeSymmetry

end Polynomial

namespace Complex

/-- At the origin $z = 0$, $R_{t,P}(0) = 1$ whenever $\det A_P^{(P)}(t) \neq 0$. -/
theorem helmholtzPadeRat_zero {t : ℝ} {P : ℕ}
    (hA : (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) P P).det ≠ 0) :
    helmholtzPadeRat t P 0 = 1 := by
  rw [helmholtzPadeRat_def, Polynomial.eval_zero_helmholtzPadeNum hA,
    Polynomial.eval_zero_helmholtzPadeDen hA, div_one]

/-- **Real-axis unitarity** $\|R_{t,P}(x)\| = 1$ for every $x \in \mathbb{R}$ with
$Q_{t,P}(x) \neq 0$ when $\det A_P^{(P)}(t) \neq 0$. -/
theorem norm_helmholtzPadeRat_ofReal {t : ℝ} {P : ℕ}
    (hA : (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) P P).det ≠ 0)
    {x : ℝ} (hx : (Polynomial.helmholtzPadeDen t P).eval (x : ℂ) ≠ 0) :
    ‖helmholtzPadeRat t P x‖ = 1 := by
  have hcoeff := coeff_helmholtzPropagatorSeries_eq t
  have hA' : (PowerSeries.padeAMatrix
      (fun k ↦ (PowerSeries.helmholtzPropagatorSeries t).coeff k) P P).det ≠ 0 := by
    rwa [hcoeff]
  have hx' : (PowerSeries.padeDenPoly
      (fun k ↦ (PowerSeries.helmholtzPropagatorSeries t).coeff k) P P).eval (x : ℂ) ≠ 0 := by
    rwa [hcoeff, ← Polynomial.helmholtzPadeDen_def]
  rw [helmholtzPadeRat_def, Polynomial.helmholtzPadeNum_def, Polynomial.helmholtzPadeDen_def,
    ← hcoeff]
  exact PowerSeries.norm_eval_padeNumPoly_div_padeDenPoly_eq_one
    (PowerSeries.isConjUnitary_helmholtzPropagatorSeries t) hA' hx'

end Complex

/-! ### 2. Lower half-plane pole conjecture and conditional upper half-plane contraction -/

namespace Polynomial

/-- Non-degenerate lower half-plane pole property for the $[P/P]$ Helmholtz Padé approximant at
parameter $(t, P)$: both Toeplitz determinants $\det A_P^{(P)}(t)$ and $\det A_{P+1}^{(P)}(t)$
are nonzero (so $\deg Q_{t,P} = \deg T_{t,P} = P$) and every root of $Q_{t,P}$ lies in the open
lower half-plane $\mathrm{Im}(z) < 0$. -/
def HasLowerHalfPlaneHelmholtzPadePoles (t : ℝ) (P : ℕ) : Prop :=
  (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) P P).det ≠ 0 ∧
    (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) (P + 1) P).det ≠ 0 ∧
    AllRootsInLowerHalfPlane (helmholtzPadeDen t P)

theorem hasLowerHalfPlaneHelmholtzPadePoles_def (t : ℝ) (P : ℕ) :
    HasLowerHalfPlaneHelmholtzPadePoles t P =
      ((PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) P P).det ≠ 0 ∧
        (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) (P + 1) P).det ≠ 0 ∧
        AllRootsInLowerHalfPlane (helmholtzPadeDen t P)) := by rfl

@[simp, grind =]
theorem hasLowerHalfPlaneHelmholtzPadePoles_iff (t : ℝ) (P : ℕ) :
    HasLowerHalfPlaneHelmholtzPadePoles t P ↔
      (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) P P).det ≠ 0 ∧
        (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) (P + 1) P).det ≠ 0 ∧
        ∀ z : ℂ, (helmholtzPadeDen t P).IsRoot z → z.im < 0 := by
  rw [hasLowerHalfPlaneHelmholtzPadePoles_def, allRootsInLowerHalfPlane_iff]

/-- Nonvanishing of $\det A_P^{(P)}(t)$ from `HasLowerHalfPlaneHelmholtzPadePoles`. -/
theorem HasLowerHalfPlaneHelmholtzPadePoles.det_padeAMatrix_ne_zero {t : ℝ} {P : ℕ}
    (h : HasLowerHalfPlaneHelmholtzPadePoles t P) :
    (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) P P).det ≠ 0 := h.1

/-- Nonvanishing of $\det A_{P+1}^{(P)}(t)$ from `HasLowerHalfPlaneHelmholtzPadePoles`. -/
theorem HasLowerHalfPlaneHelmholtzPadePoles.det_padeAMatrix_succ_ne_zero {t : ℝ} {P : ℕ}
    (h : HasLowerHalfPlaneHelmholtzPadePoles t P) :
    (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) (P + 1) P).det ≠ 0 := h.2.1

/-- Lower half-plane root property from `HasLowerHalfPlaneHelmholtzPadePoles`. -/
theorem HasLowerHalfPlaneHelmholtzPadePoles.allRootsInLowerHalfPlane {t : ℝ} {P : ℕ}
    (h : HasLowerHalfPlaneHelmholtzPadePoles t P) :
    AllRootsInLowerHalfPlane (helmholtzPadeDen t P) := h.2.2

/-- Strictly negative imaginary part for every root of $Q_{t,P}$. -/
theorem HasLowerHalfPlaneHelmholtzPadePoles.im_lt_zero_of_isRoot {t : ℝ} {P : ℕ}
    (h : HasLowerHalfPlaneHelmholtzPadePoles t P) {z : ℂ}
    (hz : (helmholtzPadeDen t P).IsRoot z) : z.im < 0 :=
  (allRootsInLowerHalfPlane_iff _).mp h.allRootsInLowerHalfPlane z hz

/-- Exact denominator degree $\deg Q_{t,P} = P$. -/
theorem HasLowerHalfPlaneHelmholtzPadePoles.natDegree_den {t : ℝ} {P : ℕ}
    (h : HasLowerHalfPlaneHelmholtzPadePoles t P) : (helmholtzPadeDen t P).natDegree = P :=
  natDegree_helmholtzPadeDen h.det_padeAMatrix_ne_zero h.det_padeAMatrix_succ_ne_zero

/-- Exact numerator degree $\deg T_{t,P} = P$. -/
theorem HasLowerHalfPlaneHelmholtzPadePoles.natDegree_num {t : ℝ} {P : ℕ}
    (h : HasLowerHalfPlaneHelmholtzPadePoles t P) : (helmholtzPadeNum t P).natDegree = P :=
  natDegree_helmholtzPadeNum h.det_padeAMatrix_ne_zero h.det_padeAMatrix_succ_ne_zero

/-- **Helmholtz Padé lower half-plane pole conjecture** (Walsken, Ehrhardt, and Petrov (2026),
formulated for forward propagation step $t > 0$): for every $t > 0$ and every diagonal order
$P \in \mathbb{N}$, the $[P/P]$ Padé approximant to
$\exp(\mathrm{i}\,t\,(\sqrt{1 + z} - 1))$ is non-degenerate of exact degree $P$ and all zeros of
its denominator $Q_{t,P}$ lie strictly in the open lower half-plane $\mathrm{Im}(z) < 0$. -/
def HelmholtzPadeLowerHalfPlaneConjecture : Prop :=
  ∀ (t : ℝ) (P : ℕ), 0 < t → HasLowerHalfPlaneHelmholtzPadePoles t P

theorem helmholtzPadeLowerHalfPlaneConjecture_def :
    HelmholtzPadeLowerHalfPlaneConjecture =
      (∀ (t : ℝ) (P : ℕ), 0 < t → HasLowerHalfPlaneHelmholtzPadePoles t P) := by rfl

@[simp, grind =]
theorem helmholtzPadeLowerHalfPlaneConjecture_iff :
    HelmholtzPadeLowerHalfPlaneConjecture ↔
      ∀ (t : ℝ) (P : ℕ), 0 < t → HasLowerHalfPlaneHelmholtzPadePoles t P := Iff.rfl

/-- Closed upper half-plane nonvanishing $Q_{t,P}(z) \neq 0$ for $\mathrm{Im}(z) \ge 0$. -/
theorem HasLowerHalfPlaneHelmholtzPadePoles.eval_den_ne_zero_of_im_nonneg {t : ℝ} {P : ℕ}
    (h : HasLowerHalfPlaneHelmholtzPadePoles t P) {z : ℂ} (hz : 0 ≤ z.im) :
    (helmholtzPadeDen t P).eval z ≠ 0 :=
  eval_ne_zero_of_im_nonneg_of_roots_im_neg (fun _ hz' ↦ h.im_lt_zero_of_isRoot hz') hz

/-- Unconditional real-axis unitarity $\|R_{t,P}(x)\| = 1$ for all $x \in \mathbb{R}$. -/
theorem HasLowerHalfPlaneHelmholtzPadePoles.norm_helmholtzPadeRat_ofReal {t : ℝ} {P : ℕ}
    (h : HasLowerHalfPlaneHelmholtzPadePoles t P) (x : ℝ) :
    ‖Complex.helmholtzPadeRat t P x‖ = 1 :=
  Complex.norm_helmholtzPadeRat_ofReal h.det_padeAMatrix_ne_zero
    (h.eval_den_ne_zero_of_im_nonneg (by simp))

/-- Closed upper half-plane contraction $\|R_{t,P}(z)\| \le 1$ on $\mathrm{Im}(z) \ge 0$. -/
theorem HasLowerHalfPlaneHelmholtzPadePoles.norm_helmholtzPadeRat_le_one {t : ℝ} {P : ℕ}
    (h : HasLowerHalfPlaneHelmholtzPadePoles t P) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖Complex.helmholtzPadeRat t P z‖ ≤ 1 := by
  rw [Complex.helmholtzPadeRat_def]
  exact norm_eval_div_le_one_of_eq_mapConj
    (helmholtzPadeDen_eq_mapConj_helmholtzPadeNum h.det_padeAMatrix_ne_zero)
    (helmholtzPadeDen_ne_zero h.det_padeAMatrix_ne_zero)
    (fun _ hz' ↦ h.im_lt_zero_of_isRoot hz') hz

/-- Strict open upper half-plane contraction $\|R_{t,P}(z)\| < 1$ for $1 \le P$ and
$\mathrm{Im}(z) > 0$. -/
theorem HasLowerHalfPlaneHelmholtzPadePoles.norm_helmholtzPadeRat_lt_one_of_im_pos
    {t : ℝ} {P : ℕ} (h : HasLowerHalfPlaneHelmholtzPadePoles t P) (hP : 1 ≤ P) {z : ℂ}
    (hz : 0 < z.im) : ‖Complex.helmholtzPadeRat t P z‖ < 1 := by
  rw [Complex.helmholtzPadeRat_def]
  exact norm_eval_div_lt_one_of_im_pos_of_eq_smul_mapConj norm_one
    (by simpa using helmholtzPadeDen_eq_mapConj_helmholtzPadeNum h.det_padeAMatrix_ne_zero)
    (by rw [h.natDegree_den]; exact hP) (fun _ hz' ↦ h.im_lt_zero_of_isRoot hz') hz

/-- Boundary-modulus characterization $\|R_{t,P}(z)\| = 1 \iff \mathrm{Im}(z) = 0$ on
$\mathrm{Im}(z) \ge 0$ for $1 \le P$. -/
theorem HasLowerHalfPlaneHelmholtzPadePoles.norm_helmholtzPadeRat_eq_one_iff_im_eq_zero
    {t : ℝ} {P : ℕ} (h : HasLowerHalfPlaneHelmholtzPadePoles t P) (hP : 1 ≤ P) {z : ℂ}
    (hz : 0 ≤ z.im) : ‖Complex.helmholtzPadeRat t P z‖ = 1 ↔ z.im = 0 := by
  rw [Complex.helmholtzPadeRat_def]
  exact norm_eval_div_eq_one_iff_im_eq_zero_of_eq_mapConj
    (helmholtzPadeDen_eq_mapConj_helmholtzPadeNum h.det_padeAMatrix_ne_zero)
    (by rw [h.natDegree_den]; exact hP) (fun _ hz' ↦ h.im_lt_zero_of_isRoot hz') hz

end Polynomial

namespace Complex

/-- Conditional upper half-plane nonvanishing $Q_{t,P}(z) \neq 0$ for $t > 0$. -/
theorem eval_helmholtzPadeDen_ne_zero_of_conjecture
    (hConj : Polynomial.HelmholtzPadeLowerHalfPlaneConjecture) {t : ℝ} (ht : 0 < t) (P : ℕ)
    {z : ℂ} (hz : 0 ≤ z.im) : (Polynomial.helmholtzPadeDen t P).eval z ≠ 0 :=
  (hConj t P ht).eval_den_ne_zero_of_im_nonneg hz

/-- Conditional upper half-plane contraction $\|R_{t,P}(z)\| \le 1$ for $t > 0$. -/
theorem norm_helmholtzPadeRat_le_one_of_conjecture
    (hConj : Polynomial.HelmholtzPadeLowerHalfPlaneConjecture) {t : ℝ} (ht : 0 < t) (P : ℕ)
    {z : ℂ} (hz : 0 ≤ z.im) : ‖helmholtzPadeRat t P z‖ ≤ 1 :=
  (hConj t P ht).norm_helmholtzPadeRat_le_one hz

/-- Conditional boundary-modulus characterization $\|R_{t,P}(z)\| = 1 \iff \mathrm{Im}(z) = 0$
on $\mathrm{Im}(z) \ge 0$ for $1 \le P$ and $t > 0$. -/
theorem norm_helmholtzPadeRat_eq_one_iff_im_eq_zero_of_conjecture
    (hConj : Polynomial.HelmholtzPadeLowerHalfPlaneConjecture) {t : ℝ} (ht : 0 < t) {P : ℕ}
    (hP : 1 ≤ P) {z : ℂ} (hz : 0 ≤ z.im) : ‖helmholtzPadeRat t P z‖ = 1 ↔ z.im = 0 :=
  (hConj t P ht).norm_helmholtzPadeRat_eq_one_iff_im_eq_zero hP hz

end Complex

/-! ### 3. Unconditional proofs for `P = 0, 1, 2` and sharpness for `t ≤ 0` -/

namespace PowerSeries

/-- Explicit $[1/1]$ Toeplitz determinant $\det A_1^{(1)}(t) = \mathrm{i}\,t / 2$. -/
theorem det_padeAMatrix_helmholtzPropagatorCoeff_one_one (t : ℝ) :
    (padeAMatrix (helmholtzPropagatorCoeff t) 1 1).det = Complex.I * (t : ℂ) / 2 := by
  rw [Matrix.det_fin_one, padeAMatrix_apply]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, sub_zero, Nat.cast_one]
  rw [seqCoeff_of_nonneg _ zero_le_one]
  exact helmholtzPropagatorCoeff_one t

/-- Explicit shifted Toeplitz determinant $\det A_2^{(1)}(t) = (-\mathrm{i}\,t - t^2) / 8$. -/
theorem det_padeAMatrix_helmholtzPropagatorCoeff_two_one (t : ℝ) :
    (padeAMatrix (helmholtzPropagatorCoeff t) 2 1).det =
      (-Complex.I * (t : ℂ) - (t : ℂ) ^ 2) / 8 := by
  rw [Matrix.det_fin_one, padeAMatrix_apply]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, sub_zero, Nat.cast_ofNat]
  rw [seqCoeff_of_nonneg _ (by norm_num)]
  exact helmholtzPropagatorCoeff_two t

/-- Explicit $[2/2]$ Toeplitz determinant $\det A_2^{(2)}(t) = t^2(3 + t^2) / 192$, which is real
and strictly positive for every $t \neq 0$. -/
theorem det_padeAMatrix_helmholtzPropagatorCoeff_two_two (t : ℝ) :
    (padeAMatrix (helmholtzPropagatorCoeff t) 2 2).det =
      (t : ℂ) ^ 2 * (3 + (t : ℂ) ^ 2) / 192 := by
  rw [Matrix.det_fin_two]
  simp only [padeAMatrix_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  norm_num [seqCoeff_of_nonneg]
  rw [helmholtzPropagatorCoeff_one, helmholtzPropagatorCoeff_two, helmholtzPropagatorCoeff_three]
  ring_nf; rw [Complex.I_sq]; ring

/-- Explicit shifted $[3/2]$ Toeplitz determinant
$\det A_3^{(2)}(t) = t^2(9 - 3t^2 - t^4)/9216 - \mathrm{i}\,t^3(6 + t^2)/3072$. -/
theorem det_padeAMatrix_helmholtzPropagatorCoeff_three_two (t : ℝ) :
    (padeAMatrix (helmholtzPropagatorCoeff t) 3 2).det =
      (t : ℂ) ^ 2 * (9 - 3 * (t : ℂ) ^ 2 - (t : ℂ) ^ 4) / 9216 -
        Complex.I * (t : ℂ) ^ 3 * (6 + (t : ℂ) ^ 2) / 3072 := by
  rw [Matrix.det_fin_two]
  simp only [padeAMatrix_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  norm_num [seqCoeff_of_nonneg]
  rw [helmholtzPropagatorCoeff_two, helmholtzPropagatorCoeff_three, helmholtzPropagatorCoeff_four]
  ring_nf; rw [Complex.I_sq]; ring

/-- **Degeneracy at $t = 0$**: for every $P \ge 1$, the $[P/P]$ Toeplitz matrix at $t = 0$ has
zero determinant. -/
theorem padeAMatrix_helmholtzPropagatorCoeff_zero_det {P : ℕ} (hP : 1 ≤ P) :
    (padeAMatrix (helmholtzPropagatorCoeff 0) P P).det = 0 := by
  have hzero : padeAMatrix (helmholtzPropagatorCoeff 0) P P = 0 := by
    ext i j
    rw [padeAMatrix_apply, Matrix.zero_apply]
    by_cases hnonneg : 0 ≤ (P : ℤ) + (i.1 : ℤ) - (j.1 : ℤ)
    · rw [seqCoeff_of_nonneg _ hnonneg, helmholtzPropagatorCoeff_zero_left]
      exact ite_eq_right_iff.mpr fun h0 ↦ by have := j.isLt; omega
    · exact seqCoeff_of_neg _ (not_le.mp hnonneg)
  have : Nonempty (Fin P) := Fin.pos_iff_nonempty.mp hP
  rw [hzero, Matrix.det_zero]

end PowerSeries

namespace Polynomial

private lemma det_padeAMatrix_one_one_ne_zero {t : ℝ} (ht : t ≠ 0) :
    (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) 1 1).det ≠ 0 := by
  rw [PowerSeries.det_padeAMatrix_helmholtzPropagatorCoeff_one_one]
  exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)) two_ne_zero

private lemma det_padeAMatrix_two_two_ne_zero {t : ℝ} (ht : t ≠ 0) :
    (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) 2 2).det ≠ 0 := by
  have h3t2_pos : 0 < 3 + t ^ 2 := by positivity
  have h3t2_ne : (3 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h3t2_pos.ne'
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [PowerSeries.det_padeAMatrix_helmholtzPropagatorCoeff_two_two]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 htc) h3t2_ne) (by norm_num)

/-- **Unconditional base case $P = 0$**: `HasLowerHalfPlaneHelmholtzPadePoles t 0` holds for
every $t \in \mathbb{R}$. -/
theorem hasLowerHalfPlaneHelmholtzPadePoles_zero (t : ℝ) :
    HasLowerHalfPlaneHelmholtzPadePoles t 0 := by
  rw [hasLowerHalfPlaneHelmholtzPadePoles_iff]
  refine ⟨by simp, by simp, fun z hz ↦ ?_⟩
  have h0 : (helmholtzPadeDen t 0).eval z = 1 := by
    have hdeg : (helmholtzPadeDen t 0).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (natDegree_helmholtzPadeDen_le t 0)
    rw [eq_C_of_natDegree_eq_zero hdeg, eval_C, coeff_zero_eq_eval_zero,
      eval_zero_helmholtzPadeDen (by simp)]
  rw [IsRoot.def, h0] at hz
  exact absurd hz one_ne_zero

/-- Explicit $[1/1]$ Helmholtz Padé denominator $Q_{t,1}(X) = 1 + \frac{1 - \mathrm{i}\,t}{4}\,X$
for $t \neq 0$. -/
theorem helmholtzPadeDen_one {t : ℝ} (ht : t ≠ 0) :
    helmholtzPadeDen t 1 = 1 + C ((1 - Complex.I * (t : ℂ)) / 4) * X := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hdet := det_padeAMatrix_one_one_ne_zero ht
  ext k
  rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk
  · rw [coeff_zero_eq_eval_zero, eval_zero_helmholtzPadeDen hdet]; simp
  · rw [helmholtzPadeDen_def, PowerSeries.coeff_n_padeDenPoly,
      PowerSeries.det_padeAMatrix_helmholtzPropagatorCoeff_two_one,
      PowerSeries.det_padeAMatrix_helmholtzPropagatorCoeff_one_one]
    simp only [coeff_add, coeff_one, one_ne_zero, ↓reduceIte, coeff_C_mul, coeff_X_one, mul_one,
      zero_add, pow_one]
    field_simp [Complex.I_ne_zero, htc]
    ring_nf; rw [Complex.I_sq]; ring
  · have hrhs : (1 + C ((1 - Complex.I * (t : ℂ)) / 4) * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X])))
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_helmholtzPadeDen_le t 1) hk),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hrhs hk)]

/-- Explicit $[1/1]$ Helmholtz Padé numerator $T_{t,1}(X) = 1 + \frac{1 + \mathrm{i}\,t}{4}\,X$
for $t \neq 0$. -/
theorem helmholtzPadeNum_one {t : ℝ} (ht : t ≠ 0) :
    helmholtzPadeNum t 1 = 1 + C ((1 + Complex.I * (t : ℂ)) / 4) * X := by
  rw [helmholtzPadeNum_eq_mapConj_helmholtzPadeDen (det_padeAMatrix_one_one_ne_zero ht),
    helmholtzPadeDen_one ht, mapConj_add, mapConj_one, mapConj_mul, mapConj_C, mapConj_X]
  congr 2; simp [sub_eq_add_neg]

/-- Unique root formula $z_1(t) = -4 / (1 - \mathrm{i}\,t)$ for $Q_{t,1}$ when $t \neq 0$. -/
theorem isRoot_helmholtzPadeDen_one_iff {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    (helmholtzPadeDen t 1).IsRoot z ↔ z = -4 / (1 - Complex.I * (t : ℂ)) := by
  have h1it : 1 - Complex.I * (t : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  rw [helmholtzPadeDen_one ht, IsRoot.def]
  simp only [eval_add, eval_one, eval_mul, eval_C, eval_X]
  refine ⟨fun h ↦ mul_left_cancel₀ h1it ?_, ?_⟩
  · rw [mul_div_cancel₀ _ h1it]; linear_combination 4 * h
  · rintro rfl; field_simp [h1it]; ring

private lemma im_neg_four_div_one_sub_I_mul (t : ℝ) :
    (-4 / (1 - Complex.I * (t : ℂ))).im = -4 * t / (1 + t ^ 2) := by
  have hns : Complex.normSq (1 - Complex.I * (t : ℂ)) = 1 + t ^ 2 := by
    rw [Complex.normSq_apply]; simp [sq]
  rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im, hns]; simp; ring

/-- **Unconditional $P = 1$ theorem**: for every forward step $t > 0$,
`HasLowerHalfPlaneHelmholtzPadePoles t 1` holds. -/
theorem hasLowerHalfPlaneHelmholtzPadePoles_one {t : ℝ} (ht : 0 < t) :
    HasLowerHalfPlaneHelmholtzPadePoles t 1 := by
  have ht_ne : t ≠ 0 := ht.ne'
  have hdet2 :
      (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) 2 1).det ≠ 0 := by
    rw [PowerSeries.det_padeAMatrix_helmholtzPropagatorCoeff_two_one]
    have hit_ne : -Complex.I * (t : ℂ) - (t : ℂ) ^ 2 ≠ 0 := fun h0 ↦ by
      have him : (-Complex.I * (t : ℂ) - (t : ℂ) ^ 2).im = -t := by simp [sq]
      rw [h0, Complex.zero_im] at him; linarith
    exact div_ne_zero hit_ne (by norm_num)
  rw [hasLowerHalfPlaneHelmholtzPadePoles_iff]
  refine ⟨det_padeAMatrix_one_one_ne_zero ht_ne, hdet2, fun z hz ↦ ?_⟩
  rw [isRoot_helmholtzPadeDen_one_iff ht_ne] at hz
  rw [hz, im_neg_four_div_one_sub_I_mul]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

private noncomputable def qTildeTwo (t : ℝ) : ℂ[X] :=
  C (48 * (3 + (t : ℂ) ^ 2)) +
    C (12 * (9 + 2 * (t : ℂ) ^ 2) - 12 * Complex.I * (t : ℂ) * (3 + (t : ℂ) ^ 2)) * X +
    C ((9 - 3 * (t : ℂ) ^ 2 - (t : ℂ) ^ 4) -
      3 * Complex.I * (t : ℂ) * (6 + (t : ℂ) ^ 2)) * X ^ 2

private lemma eval_qTildeTwo (t : ℝ) (w : ℂ) :
    (qTildeTwo t).eval w =
      (((48 * (3 + t ^ 2) : ℝ) : ℂ) +
        (((12 * (9 + 2 * t ^ 2) : ℝ) : ℂ) -
          Complex.I * (((12 * t * (3 + t ^ 2) : ℝ) : ℂ))) * w +
        (((9 - 3 * t ^ 2 - t ^ 4 : ℝ) : ℂ) -
          Complex.I * (((3 * t * (6 + t ^ 2) : ℝ) : ℂ))) * (w * w)) := by
  simp only [qTildeTwo, eval_add, eval_mul, eval_C, eval_X, sq]
  push_cast; ring

private lemma helmholtzPadeDen_two_eq_smul_qTildeTwo {t : ℝ} (ht : t ≠ 0) :
    helmholtzPadeDen t 2 = (48 * (3 + (t : ℂ) ^ 2))⁻¹ • qTildeTwo t := by
  have h3t2_pos : 0 < 3 + t ^ 2 := by positivity
  have h3t2_ne : (3 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h3t2_pos.ne'
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hdet2 := det_padeAMatrix_two_two_ne_zero ht
  ext k
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk
  · rw [coeff_zero_eq_eval_zero, eval_zero_helmholtzPadeDen hdet2,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    simp only [qTildeTwo, coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero,
      coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte]
    exact (inv_mul_cancel₀ (mul_ne_zero (by norm_num) h3t2_ne)).symm
  · have hQ1 : (qTildeTwo t).coeff 1 =
        12 * (9 + 2 * (t : ℂ) ^ 2) - 12 * Complex.I * (t : ℂ) * (3 + (t : ℂ) ^ 2) := by
      simp only [qTildeTwo, coeff_add, coeff_C_succ, zero_add, coeff_C_mul, coeff_X_one, mul_one,
        coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, mul_zero, add_zero]
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hQ1, helmholtzPadeDen_def,
      PowerSeries.coeff_padeDenPoly]
    simp only [show (1 : ℕ) < 2 + 1 by decide, ↓reduceDIte, PowerSeries.padeDenVec_apply]
    rw [PowerSeries.det_padeAMatrix_helmholtzPropagatorCoeff_two_two, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq, Fin.succAbove, Fin.lt_def, Fin.val_zero,
      Fin.val_one, PowerSeries.padeTMatrix_apply]
    norm_num [PowerSeries.seqCoeff_of_nonneg]
    rw [PowerSeries.helmholtzPropagatorCoeff_one, PowerSeries.helmholtzPropagatorCoeff_two,
      PowerSeries.helmholtzPropagatorCoeff_three, PowerSeries.helmholtzPropagatorCoeff_four]
    field_simp [htc, h3t2_ne]; ring_nf; rw [Complex.I_sq]; ring
  · have hQ2 : (qTildeTwo t).coeff 2 =
        (9 - 3 * (t : ℂ) ^ 2 - (t : ℂ) ^ 4) - 3 * Complex.I * (t : ℂ) * (6 + (t : ℂ) ^ 2) := by
      simp only [qTildeTwo, coeff_add, coeff_C_succ, zero_add, coeff_C_mul, coeff_X, coeff_X_pow]
      norm_num
    rw [helmholtzPadeDen_def, PowerSeries.coeff_n_padeDenPoly,
      PowerSeries.det_padeAMatrix_helmholtzPropagatorCoeff_three_two,
      PowerSeries.det_padeAMatrix_helmholtzPropagatorCoeff_two_two,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hQ2]
    field_simp [htc, h3t2_ne]; ring
  · have hdeg : (qTildeTwo t).natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; omega) ?_)
        exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
    have hdeg_rhs : ((48 * (3 + (t : ℂ) ^ 2))⁻¹ • qTildeTwo t).natDegree ≤ 2 :=
      (natDegree_smul_le _ _).trans hdeg
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_helmholtzPadeDen_le t 2) hk),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_rhs hk)]

/-- Explicit $[2/2]$ Helmholtz Padé denominator $Q_{t,2}$ in scaled quadratic form for $t \neq 0$.
-/
theorem helmholtzPadeDen_two {t : ℝ} (ht : t ≠ 0) :
    helmholtzPadeDen t 2 =
      (48 * (3 + (t : ℂ) ^ 2))⁻¹ •
        (C (48 * (3 + (t : ℂ) ^ 2)) +
          C (12 * (9 + 2 * (t : ℂ) ^ 2) - 12 * Complex.I * (t : ℂ) * (3 + (t : ℂ) ^ 2)) * X +
          C ((9 - 3 * (t : ℂ) ^ 2 - (t : ℂ) ^ 4) -
            3 * Complex.I * (t : ℂ) * (6 + (t : ℂ) ^ 2)) * X ^ 2) :=
  helmholtzPadeDen_two_eq_smul_qTildeTwo ht

/-- **Unconditional $P = 2$ theorem**: for every forward step $t > 0$,
`HasLowerHalfPlaneHelmholtzPadePoles t 2` holds. -/
theorem hasLowerHalfPlaneHelmholtzPadePoles_two {t : ℝ} (ht : 0 < t) :
    HasLowerHalfPlaneHelmholtzPadePoles t 2 := by
  have ht_ne : t ≠ 0 := ht.ne'
  have h3t2_pos : 0 < 3 + t ^ 2 := by positivity
  have h3t2_ne : (3 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h3t2_pos.ne'
  have hdet3 :
      (PowerSeries.padeAMatrix (PowerSeries.helmholtzPropagatorCoeff t) 3 2).det ≠ 0 := by
    intro h0
    have him := congrArg Complex.im
      (PowerSeries.det_padeAMatrix_helmholtzPropagatorCoeff_three_two t)
    rw [h0, Complex.zero_im] at him
    simp only [Complex.sub_im, Complex.div_ofNat_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.sub_re, Complex.add_re, Complex.add_im, Complex.mul_re] at him
    have him' : 0 = -t ^ 3 * (6 + t ^ 2) / 3072 := by linarith
    linarith [div_neg_of_neg_of_pos (by nlinarith [pow_pos ht 3] : -t ^ 3 * (6 + t ^ 2) < 0)
      (by norm_num : (0 : ℝ) < 3072)]
  have hc_ne : (48 * (3 + (t : ℂ) ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (by norm_num) h3t2_ne)
  rw [hasLowerHalfPlaneHelmholtzPadePoles_def]
  refine ⟨det_padeAMatrix_two_two_ne_zero ht_ne, hdet3, ?_⟩
  rw [helmholtzPadeDen_two_eq_smul_qTildeTwo ht_ne, allRootsInLowerHalfPlane_smul_iff hc_ne]
  let m00 : ℝ := 576 * t * (3 + t ^ 2) ^ 2
  let m01 : ℝ := 144 * t * (3 + t ^ 2) * (6 + t ^ 2)
  let m11 : ℝ := 12 * t * (135 + 63 * t ^ 2 + 12 * t ^ 4 + t ^ 6)
  let B : ℂ → ℝ := fun z ↦ 2 * (m00 + 2 * z.re * m01 + (z.re ^ 2 + z.im ^ 2) * m11)
  have hB_cont : Continuous B := by dsimp only [B]; fun_prop
  have hm11_pos : 0 < m11 := by dsimp only [m11]; positivity
  have hB_pos : ∀ z : ℂ, 0 < B z := fun z ↦ by
    have hsq : m11 * B z =
        2 * ((m11 * z.re + m01) ^ 2 + m11 ^ 2 * z.im ^ 2 +
          6912 * t ^ 2 * (3 + t ^ 2) ^ 5) := by
      dsimp only [B, m00, m01, m11]; ring
    exact pos_of_mul_pos_right (by rw [hsq]; positivity) hm11_pos.le
  have hid : ∀ z : ℂ,
      ‖(qTildeTwo t).eval z‖ ^ 2 - ‖(mapConj (qTildeTwo t)).eval z‖ ^ 2 = 2 * z.im * B z := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, eval_mapConj, Complex.star_def,
      Complex.normSq_conj, eval_qTildeTwo, eval_qTildeTwo, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im, B, m00, m01, m11]
    ring
  exact allRootsInLowerHalfPlane_of_norm_sq_sub_mapConj hB_cont hB_pos hid

/-- Concrete non-vacuity witness for `Polynomial.HasLowerHalfPlaneHelmholtzPadePoles` at
nontrivial order $P = 2$ and $t = 1$. -/
theorem exists_hasLowerHalfPlaneHelmholtzPadePoles :
    ∃ (t : ℝ) (P : ℕ), 0 < t ∧ 1 ≤ P ∧ HasLowerHalfPlaneHelmholtzPadePoles t P :=
  ⟨1, 2, zero_lt_one, by omega, hasLowerHalfPlaneHelmholtzPadePoles_two zero_lt_one⟩

/-- **Sharpness at $t = 0$**: `HasLowerHalfPlaneHelmholtzPadePoles 0 P` fails for every
$P \ge 1$ because $\det A_P^{(P)}(0) = 0$. -/
theorem not_hasLowerHalfPlaneHelmholtzPadePoles_zero_left {P : ℕ} (hP : 1 ≤ P) :
    ¬ HasLowerHalfPlaneHelmholtzPadePoles 0 P :=
  fun h ↦ h.det_padeAMatrix_ne_zero (PowerSeries.padeAMatrix_helmholtzPropagatorCoeff_zero_det hP)

/-- **Sharpness for backward step $t < 0$**: for every $t < 0$, the $[1/1]$ Helmholtz Padé
denominator $Q_{t,1}$ has a root strictly in the open upper half-plane $\mathrm{Im}(z) > 0$. -/
theorem exists_root_im_pos_helmholtzPadeDen_one_of_neg {t : ℝ} (ht : t < 0) :
    ∃ z : ℂ, (helmholtzPadeDen t 1).IsRoot z ∧ 0 < z.im := by
  refine ⟨-4 / (1 - Complex.I * (t : ℂ)), (isRoot_helmholtzPadeDen_one_iff ht.ne _).mpr rfl, ?_⟩
  rw [im_neg_four_div_one_sub_I_mul]
  exact div_pos (by linarith) (by positivity)

/-- For $t < 0$, `AllRootsInLowerHalfPlane (helmholtzPadeDen t 1)` is false. -/
theorem not_allRootsInLowerHalfPlane_helmholtzPadeDen_one_of_neg {t : ℝ} (ht : t < 0) :
    ¬ AllRootsInLowerHalfPlane (helmholtzPadeDen t 1) := fun h ↦ by
  obtain ⟨z, hz_root, hz_pos⟩ := exists_root_im_pos_helmholtzPadeDen_one_of_neg ht
  rw [allRootsInLowerHalfPlane_iff] at h
  linarith [h z hz_root]

/-- For $t < 0$, `HasLowerHalfPlaneHelmholtzPadePoles t 1` is false, showing that the
forward-step condition $t > 0$ in `Polynomial.HelmholtzPadeLowerHalfPlaneConjecture` is sharp.
-/
theorem not_hasLowerHalfPlaneHelmholtzPadePoles_one_of_neg {t : ℝ} (ht : t < 0) :
    ¬ HasLowerHalfPlaneHelmholtzPadePoles t 1 :=
  fun h ↦ not_allRootsInLowerHalfPlane_helmholtzPadeDen_one_of_neg ht h.allRootsInLowerHalfPlane

end Polynomial
