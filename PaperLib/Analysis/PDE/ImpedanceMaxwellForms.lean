module

public import PaperLib.Analysis.PDE.ImpedanceMaxwellSpace
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# Wavenumber-Weighted Norms and Sesquilinear Forms for Impedance Maxwell

This module develops wavenumber-weighted mass and energy norms together with the continuous
physics-order sesquilinear forms on the complex Hilbert impedance Maxwell space
`MeasureTheory.impedanceMaxwellSubmodule`.

## Main declarations

* `MeasureTheory.impedanceMassNormSq`, `MeasureTheory.impedanceMassNorm`,
  `MeasureTheory.impedanceEnergyNormSq`, `MeasureTheory.impedanceEnergyNorm`:
  wavenumber-weighted mass and energy norms and their equivalence with the unweighted Hilbert
  norm for $|k| \ge 1$ (`MeasureTheory.norm_le_impedanceEnergyNorm`,
  `MeasureTheory.impedanceEnergyNorm_le_abs_mul_norm`).
* `MeasureTheory.impedanceMassForm`, `MeasureTheory.impedanceMaxwellForm`,
  `MeasureTheory.impedanceMaxwellGoodSignForm`:
  continuous physics-order sesquilinear forms $((u, v))_k$, $A_k(u, v)$, and $A_k^+(u, v)$.
* `MeasureTheory.impedanceMaxwellForm_eq_sub`,
  `MeasureTheory.impedanceMaxwellForm_of_curl_eq_zero`,
  `MeasureTheory.impedanceMassForm_conj_symm`,
  `MeasureTheory.impedanceMaxwellForm_conj_symm`,
  `MeasureTheory.norm_impedanceMassForm_le`,
  `MeasureTheory.norm_impedanceMaxwellForm_le`,
  `MeasureTheory.norm_impedanceMaxwellGoodSignForm_le`,
  `MeasureTheory.im_impedanceMaxwellForm_self`,
  `MeasureTheory.re_rotated_impedanceMaxwellGoodSignForm_self`:
  algebraic splittings, conjugate-symmetry identities between wavenumbers $k$ and $-k$, sharp
  continuity bounds with constant $1$, diagonal imaginary-part boundary identity, and exact
  rotated coercivity of the good-sign form $A_k^+$.
-/

public section

noncomputable section

namespace MeasureTheory

open scoped InnerProductSpace

/-! ### 1. Wavenumber-Weighted Mass and Energy Norms -/

section WavenumberNorms

variable {Ω : Set Euclid3} {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3}

/-- Squared wavenumber-weighted mass seminorm
$k^2 \|u\|_{L^2(\Omega)}^2 + |k| \|u_T\|_{L^2(\partial\Omega)}^2$. -/
def impedanceMassNormSq (k : ℝ) (u : impedanceMaxwellSubmodule hbdd D) : ℝ :=
  k ^ 2 * ‖impedanceMaxwellFieldCLM hbdd D u‖ ^ 2 +
    |k| * ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2

/-- Function-level unfolding of `impedanceMassNormSq`. -/
lemma impedanceMassNormSq_def (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3) (k : ℝ) :
    impedanceMassNormSq (hbdd := hbdd) (D := D) k = fun u ↦
      k ^ 2 * ‖impedanceMaxwellFieldCLM hbdd D u‖ ^ 2 +
        |k| * ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2 := by rfl

/-- Pointwise evaluation of `impedanceMassNormSq`. -/
@[simp, grind =] lemma impedanceMassNormSq_apply (k : ℝ) (u : impedanceMaxwellSubmodule hbdd D) :
    impedanceMassNormSq k u =
      k ^ 2 * ‖impedanceMaxwellFieldCLM hbdd D u‖ ^ 2 +
        |k| * ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2 := by rfl

/-- Nonnegativity of `impedanceMassNormSq`. -/
lemma impedanceMassNormSq_nonneg (k : ℝ) (u : impedanceMaxwellSubmodule hbdd D) :
    0 ≤ impedanceMassNormSq k u := by rw [impedanceMassNormSq_apply]; positivity

/-- Vanishing of `impedanceMassNormSq` at zero. -/
lemma impedanceMassNormSq_zero (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (k : ℝ) : impedanceMassNormSq (hbdd := hbdd) (D := D) k 0 = 0 := by
  simp [impedanceMassNormSq_apply]

/-- Wavenumber-weighted mass seminorm
$\|u\|_{\mathrm{mass}, k} =
(k^2 \|u\|_{L^2(\Omega)}^2 + |k| \|u_T\|_{L^2(\partial\Omega)}^2)^{1/2}$. -/
def impedanceMassNorm (k : ℝ) (u : impedanceMaxwellSubmodule hbdd D) : ℝ :=
  Real.sqrt (impedanceMassNormSq k u)

/-- Function-level unfolding of `impedanceMassNorm`. -/
lemma impedanceMassNorm_def (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3) (k : ℝ) :
    impedanceMassNorm (hbdd := hbdd) (D := D) k = fun u ↦
      Real.sqrt (impedanceMassNormSq k u) := by rfl

/-- Pointwise evaluation of `impedanceMassNorm`. -/
@[simp, grind =] lemma impedanceMassNorm_apply (k : ℝ) (u : impedanceMaxwellSubmodule hbdd D) :
    impedanceMassNorm k u = Real.sqrt (impedanceMassNormSq k u) := by rfl

/-- Nonnegativity of `impedanceMassNorm`. -/
lemma impedanceMassNorm_nonneg (k : ℝ) (u : impedanceMaxwellSubmodule hbdd D) :
    0 ≤ impedanceMassNorm k u := Real.sqrt_nonneg _

/-- Vanishing of `impedanceMassNorm` at zero. -/
lemma impedanceMassNorm_zero (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (k : ℝ) : impedanceMassNorm (hbdd := hbdd) (D := D) k 0 = 0 := by
  simp [impedanceMassNorm_apply]

/-- Squared wavenumber-weighted energy norm
$\|\nabla \times u\|_{L^2(\Omega)}^2 + k^2 \|u\|_{L^2(\Omega)}^2 +
|k| \|u_T\|_{L^2(\partial\Omega)}^2$. -/
def impedanceEnergyNormSq (k : ℝ) (u : impedanceMaxwellSubmodule hbdd D) : ℝ :=
  ‖impedanceMaxwellCurlCLM hbdd D u‖ ^ 2 + impedanceMassNormSq k u

/-- Function-level unfolding of `impedanceEnergyNormSq`. -/
lemma impedanceEnergyNormSq_def (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3) (k : ℝ) :
    impedanceEnergyNormSq (hbdd := hbdd) (D := D) k = fun u ↦
      ‖impedanceMaxwellCurlCLM hbdd D u‖ ^ 2 + impedanceMassNormSq k u := by rfl

/-- Pointwise evaluation of `impedanceEnergyNormSq`. -/
@[simp, grind =] lemma impedanceEnergyNormSq_apply (k : ℝ) (u : impedanceMaxwellSubmodule hbdd D) :
    impedanceEnergyNormSq k u =
      ‖impedanceMaxwellCurlCLM hbdd D u‖ ^ 2 + impedanceMassNormSq k u := by rfl

/-- Nonnegativity of `impedanceEnergyNormSq`. -/
lemma impedanceEnergyNormSq_nonneg (k : ℝ) (u : impedanceMaxwellSubmodule hbdd D) :
    0 ≤ impedanceEnergyNormSq k u :=
  add_nonneg (sq_nonneg _) (impedanceMassNormSq_nonneg k u)

/-- Vanishing of `impedanceEnergyNormSq` at zero. -/
lemma impedanceEnergyNormSq_zero (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (k : ℝ) : impedanceEnergyNormSq (hbdd := hbdd) (D := D) k 0 = 0 := by
  simp [impedanceEnergyNormSq_apply]

/-- Wavenumber-weighted impedance Maxwell energy norm
$\|u\|_k = (\|\nabla \times u\|_{L^2(\Omega)}^2 + k^2 \|u\|_{L^2(\Omega)}^2 +
|k| \|u_T\|_{L^2(\partial\Omega)}^2)^{1/2}$. -/
def impedanceEnergyNorm (k : ℝ) (u : impedanceMaxwellSubmodule hbdd D) : ℝ :=
  Real.sqrt (impedanceEnergyNormSq k u)

/-- Function-level unfolding of `impedanceEnergyNorm`. -/
lemma impedanceEnergyNorm_def (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3) (k : ℝ) :
    impedanceEnergyNorm (hbdd := hbdd) (D := D) k = fun u ↦
      Real.sqrt (impedanceEnergyNormSq k u) := by rfl

/-- Pointwise evaluation of `impedanceEnergyNorm`. -/
@[simp, grind =] lemma impedanceEnergyNorm_apply (k : ℝ) (u : impedanceMaxwellSubmodule hbdd D) :
    impedanceEnergyNorm k u = Real.sqrt (impedanceEnergyNormSq k u) := by rfl

/-- Nonnegativity of `impedanceEnergyNorm`. -/
lemma impedanceEnergyNorm_nonneg (k : ℝ) (u : impedanceMaxwellSubmodule hbdd D) :
    0 ≤ impedanceEnergyNorm k u := Real.sqrt_nonneg _

/-- Vanishing of `impedanceEnergyNorm` at zero. -/
lemma impedanceEnergyNorm_zero (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (k : ℝ) : impedanceEnergyNorm (hbdd := hbdd) (D := D) k 0 = 0 := by
  simp [impedanceEnergyNorm_apply]

/-- Bound on the curl norm by the wavenumber-weighted energy norm. -/
theorem norm_curl_le_impedanceEnergyNorm (k : ℝ) (u : impedanceMaxwellSubmodule hbdd D) :
    ‖impedanceMaxwellCurlCLM hbdd D u‖ ≤ impedanceEnergyNorm k u := by
  rw [impedanceEnergyNorm_apply, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (impedanceMassNormSq_nonneg k u))

/-- Bound on the weighted field norm by the wavenumber-weighted mass seminorm. -/
theorem abs_mul_norm_field_le_impedanceMassNorm (k : ℝ) (u : impedanceMaxwellSubmodule hbdd D) :
    |k| * ‖impedanceMaxwellFieldCLM hbdd D u‖ ≤ impedanceMassNorm k u := by
  rw [impedanceMassNorm_apply, ← Real.sqrt_sq (mul_nonneg (abs_nonneg k) (norm_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, sq_abs, impedanceMassNormSq_apply]
  exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg k) (sq_nonneg _))

/-- Bound on the field norm by the wavenumber-weighted energy norm for $|k| \ge 1$. -/
theorem norm_field_le_impedanceEnergyNorm {k : ℝ} (hk : 1 ≤ |k|)
    (u : impedanceMaxwellSubmodule hbdd D) :
    ‖impedanceMaxwellFieldCLM hbdd D u‖ ≤ impedanceEnergyNorm k u := by
  calc ‖impedanceMaxwellFieldCLM hbdd D u‖
    _ = 1 * ‖impedanceMaxwellFieldCLM hbdd D u‖ := (one_mul _).symm
    _ ≤ |k| * ‖impedanceMaxwellFieldCLM hbdd D u‖ :=
      mul_le_mul_of_nonneg_right hk (norm_nonneg _)
    _ ≤ impedanceMassNorm k u := abs_mul_norm_field_le_impedanceMassNorm k u
    _ ≤ impedanceEnergyNorm k u := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Bound on the tangential trace norm by the wavenumber-weighted energy norm for $|k| \ge 1$. -/
theorem norm_trace_le_impedanceEnergyNorm {k : ℝ} (hk : 1 ≤ |k|)
    (u : impedanceMaxwellSubmodule hbdd D) :
    ‖impedanceMaxwellTraceCLM hbdd D u‖ ≤ impedanceEnergyNorm k u := by
  rw [impedanceEnergyNorm_apply, ← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have h1 : ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2 ≤
      |k| * ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2 := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  have h2 : |k| * ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2 ≤ impedanceMassNormSq k u := by
    rw [impedanceMassNormSq_apply]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg k) (sq_nonneg _))
  exact h1.trans (h2.trans (le_add_of_nonneg_left (sq_nonneg _)))

/-- Lower norm equivalence for $|k| \ge 1$: $\|u\| \le \|u\|_k$. -/
theorem norm_le_impedanceEnergyNorm {k : ℝ} (hk : 1 ≤ |k|)
    (u : impedanceMaxwellSubmodule hbdd D) :
    ‖u‖ ≤ impedanceEnergyNorm k u := by
  rw [impedanceEnergyNorm_apply, ← Real.sqrt_sq (norm_nonneg u), norm_sq_impedanceMaxwell,
    impedanceEnergyNormSq_apply, impedanceMassNormSq_apply]
  refine Real.sqrt_le_sqrt ?_
  have hk2 : 1 ≤ k ^ 2 := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ |k| * |k| := mul_le_mul hk hk zero_le_one (zero_le_one.trans hk)
      _ = k ^ 2 := by rw [← sq, sq_abs]
  have hf : ‖impedanceMaxwellFieldCLM hbdd D u‖ ^ 2 ≤
      k ^ 2 * ‖impedanceMaxwellFieldCLM hbdd D u‖ ^ 2 := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
  have ht : ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2 ≤
      |k| * ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2 := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  calc ‖impedanceMaxwellFieldCLM hbdd D u‖ ^ 2 +
          ‖impedanceMaxwellCurlCLM hbdd D u‖ ^ 2 +
          ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2
    _ = ‖impedanceMaxwellCurlCLM hbdd D u‖ ^ 2 +
          (‖impedanceMaxwellFieldCLM hbdd D u‖ ^ 2 +
            ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2) := by ring
    _ ≤ ‖impedanceMaxwellCurlCLM hbdd D u‖ ^ 2 +
          (k ^ 2 * ‖impedanceMaxwellFieldCLM hbdd D u‖ ^ 2 +
            |k| * ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2) :=
        add_le_add_right (add_le_add hf ht) _

/-- Upper norm equivalence for $|k| \ge 1$: $\|u\|_k \le |k| \|u\|$. -/
theorem impedanceEnergyNorm_le_abs_mul_norm {k : ℝ} (hk : 1 ≤ |k|)
    (u : impedanceMaxwellSubmodule hbdd D) :
    impedanceEnergyNorm k u ≤ |k| * ‖u‖ := by
  rw [impedanceEnergyNorm_apply, ← Real.sqrt_sq (mul_nonneg (abs_nonneg k) (norm_nonneg u)),
    mul_pow, sq_abs, norm_sq_impedanceMaxwell, impedanceEnergyNormSq_apply,
    impedanceMassNormSq_apply]
  refine Real.sqrt_le_sqrt ?_
  have hk2 : 1 ≤ k ^ 2 := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ |k| * |k| := mul_le_mul hk hk zero_le_one (zero_le_one.trans hk)
      _ = k ^ 2 := by rw [← sq, sq_abs]
  have habs_le : |k| ≤ k ^ 2 := by
    calc |k| = |k| * 1 := (mul_one _).symm
      _ ≤ |k| * |k| := mul_le_mul_of_nonneg_left hk (abs_nonneg k)
      _ = k ^ 2 := by rw [← sq, sq_abs]
  have hc : ‖impedanceMaxwellCurlCLM hbdd D u‖ ^ 2 ≤
      k ^ 2 * ‖impedanceMaxwellCurlCLM hbdd D u‖ ^ 2 := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
  have ht : |k| * ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2 ≤
      k ^ 2 * ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right habs_le (sq_nonneg _)
  calc ‖impedanceMaxwellCurlCLM hbdd D u‖ ^ 2 +
          (k ^ 2 * ‖impedanceMaxwellFieldCLM hbdd D u‖ ^ 2 +
            |k| * ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2)
    _ ≤ k ^ 2 * ‖impedanceMaxwellCurlCLM hbdd D u‖ ^ 2 +
          (k ^ 2 * ‖impedanceMaxwellFieldCLM hbdd D u‖ ^ 2 +
            k ^ 2 * ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2) :=
        add_le_add hc (add_le_add_right ht _)
    _ = k ^ 2 * (‖impedanceMaxwellFieldCLM hbdd D u‖ ^ 2 +
          ‖impedanceMaxwellCurlCLM hbdd D u‖ ^ 2 +
          ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2) := by ring

end WavenumberNorms

/-! ### 2. Continuous Physics-Order Sesquilinear Forms -/

section SesquilinearForms

variable {Ω : Set Euclid3} {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3}

private lemma cauchy_schwarz_two {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) :
    a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (add_nonneg (sq_nonneg a) (sq_nonneg b)),
    ← Real.sqrt_sq (add_nonneg (mul_nonneg ha hc) (mul_nonneg hb hd))]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a * d - b * c)])

/-- Continuous physics-order mass sesquilinear form
$((u, v))_k = k^2 \langle v, u \rangle_{L^2(\Omega)} +
i k \langle v_T, u_T \rangle_{L^2(\partial\Omega)}$. -/
def impedanceMassForm (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3) (k : ℝ) :
    impedanceMaxwellSubmodule hbdd D →L[ℂ] impedanceMaxwellSubmodule hbdd D →L⋆[ℂ] ℂ :=
  ((k : ℂ) ^ 2) •
      ((innerSL ℂ).flip.bilinearComp (impedanceMaxwellFieldCLM hbdd D)
        (impedanceMaxwellFieldCLM hbdd D)) +
    (Complex.I * (k : ℂ)) •
      ((innerSL ℂ).flip.bilinearComp (impedanceMaxwellTraceCLM hbdd D)
        (impedanceMaxwellTraceCLM hbdd D))

/-- Unfolding of `impedanceMassForm`. -/
lemma impedanceMassForm_def (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3) (k : ℝ) :
    impedanceMassForm hbdd D k =
      ((k : ℂ) ^ 2) •
          ((innerSL ℂ).flip.bilinearComp (impedanceMaxwellFieldCLM hbdd D)
            (impedanceMaxwellFieldCLM hbdd D)) +
        (Complex.I * (k : ℂ)) •
          ((innerSL ℂ).flip.bilinearComp (impedanceMaxwellTraceCLM hbdd D)
            (impedanceMaxwellTraceCLM hbdd D)) := by
  rfl

/-- Pointwise evaluation of `impedanceMassForm`. -/
@[simp, grind =] lemma impedanceMassForm_apply (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) (k : ℝ) (u v : impedanceMaxwellSubmodule hbdd D) :
    impedanceMassForm hbdd D k u v =
      (k : ℂ) ^ 2 * ⟪impedanceMaxwellFieldCLM hbdd D v, impedanceMaxwellFieldCLM hbdd D u⟫_ℂ +
        Complex.I * (k : ℂ) *
          ⟪impedanceMaxwellTraceCLM hbdd D v, impedanceMaxwellTraceCLM hbdd D u⟫_ℂ := by
  rfl

/-- Continuous physics-order impedance Maxwell sesquilinear form
$A_k(u, v) = \langle \nabla \times v, \nabla \times u \rangle_{L^2(\Omega)} -
k^2 \langle v, u \rangle_{L^2(\Omega)} -
i k \langle v_T, u_T \rangle_{L^2(\partial\Omega)}$. -/
def impedanceMaxwellForm (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3) (k : ℝ) :
    impedanceMaxwellSubmodule hbdd D →L[ℂ] impedanceMaxwellSubmodule hbdd D →L⋆[ℂ] ℂ :=
  (innerSL ℂ).flip.bilinearComp (impedanceMaxwellCurlCLM hbdd D)
      (impedanceMaxwellCurlCLM hbdd D) -
    impedanceMassForm hbdd D k

/-- Unfolding of `impedanceMaxwellForm`. -/
lemma impedanceMaxwellForm_def (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3) (k : ℝ) :
    impedanceMaxwellForm hbdd D k =
      (innerSL ℂ).flip.bilinearComp (impedanceMaxwellCurlCLM hbdd D)
          (impedanceMaxwellCurlCLM hbdd D) -
        impedanceMassForm hbdd D k := by
  rfl

/-- Pointwise evaluation of `impedanceMaxwellForm`. -/
@[simp, grind =] lemma impedanceMaxwellForm_apply (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) (k : ℝ) (u v : impedanceMaxwellSubmodule hbdd D) :
    impedanceMaxwellForm hbdd D k u v =
      ⟪impedanceMaxwellCurlCLM hbdd D v, impedanceMaxwellCurlCLM hbdd D u⟫_ℂ -
        (k : ℂ) ^ 2 * ⟪impedanceMaxwellFieldCLM hbdd D v, impedanceMaxwellFieldCLM hbdd D u⟫_ℂ -
        Complex.I * (k : ℂ) *
          ⟪impedanceMaxwellTraceCLM hbdd D v, impedanceMaxwellTraceCLM hbdd D u⟫_ℂ := by
  have h : impedanceMaxwellForm hbdd D k u v =
      ⟪impedanceMaxwellCurlCLM hbdd D v, impedanceMaxwellCurlCLM hbdd D u⟫_ℂ -
        ((k : ℂ) ^ 2 * ⟪impedanceMaxwellFieldCLM hbdd D v, impedanceMaxwellFieldCLM hbdd D u⟫_ℂ +
          Complex.I * (k : ℂ) *
            ⟪impedanceMaxwellTraceCLM hbdd D v, impedanceMaxwellTraceCLM hbdd D u⟫_ℂ) := rfl
  exact h.trans (by ring)

/-- Continuous physics-order good-sign impedance Maxwell sesquilinear form
$A_k^+(u, v) = \langle \nabla \times v, \nabla \times u \rangle_{L^2(\Omega)} +
k^2 \langle v, u \rangle_{L^2(\Omega)} -
i k \langle v_T, u_T \rangle_{L^2(\partial\Omega)}$. -/
def impedanceMaxwellGoodSignForm (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (k : ℝ) :
    impedanceMaxwellSubmodule hbdd D →L[ℂ] impedanceMaxwellSubmodule hbdd D →L⋆[ℂ] ℂ :=
  (innerSL ℂ).flip.bilinearComp (impedanceMaxwellCurlCLM hbdd D)
      (impedanceMaxwellCurlCLM hbdd D) +
    ((k : ℂ) ^ 2) •
      ((innerSL ℂ).flip.bilinearComp (impedanceMaxwellFieldCLM hbdd D)
        (impedanceMaxwellFieldCLM hbdd D)) -
    (Complex.I * (k : ℂ)) •
      ((innerSL ℂ).flip.bilinearComp (impedanceMaxwellTraceCLM hbdd D)
        (impedanceMaxwellTraceCLM hbdd D))

/-- Unfolding of `impedanceMaxwellGoodSignForm`. -/
lemma impedanceMaxwellGoodSignForm_def (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (k : ℝ) :
    impedanceMaxwellGoodSignForm hbdd D k =
      (innerSL ℂ).flip.bilinearComp (impedanceMaxwellCurlCLM hbdd D)
          (impedanceMaxwellCurlCLM hbdd D) +
        ((k : ℂ) ^ 2) •
          ((innerSL ℂ).flip.bilinearComp (impedanceMaxwellFieldCLM hbdd D)
            (impedanceMaxwellFieldCLM hbdd D)) -
        (Complex.I * (k : ℂ)) •
          ((innerSL ℂ).flip.bilinearComp (impedanceMaxwellTraceCLM hbdd D)
            (impedanceMaxwellTraceCLM hbdd D)) := by
  rfl

/-- Pointwise evaluation of `impedanceMaxwellGoodSignForm`. -/
@[simp, grind =] lemma impedanceMaxwellGoodSignForm_apply (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) (k : ℝ) (u v : impedanceMaxwellSubmodule hbdd D) :
    impedanceMaxwellGoodSignForm hbdd D k u v =
      ⟪impedanceMaxwellCurlCLM hbdd D v, impedanceMaxwellCurlCLM hbdd D u⟫_ℂ +
        (k : ℂ) ^ 2 * ⟪impedanceMaxwellFieldCLM hbdd D v, impedanceMaxwellFieldCLM hbdd D u⟫_ℂ -
        Complex.I * (k : ℂ) *
          ⟪impedanceMaxwellTraceCLM hbdd D v, impedanceMaxwellTraceCLM hbdd D u⟫_ℂ := by
  rfl

/-- Splitting of `impedanceMaxwellForm` into curl inner product minus `impedanceMassForm`. -/
theorem impedanceMaxwellForm_eq_sub (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (k : ℝ) (u v : impedanceMaxwellSubmodule hbdd D) :
    impedanceMaxwellForm hbdd D k u v =
      ⟪impedanceMaxwellCurlCLM hbdd D v, impedanceMaxwellCurlCLM hbdd D u⟫_ℂ -
        impedanceMassForm hbdd D k u v :=
  (impedanceMaxwellForm_apply hbdd D k u v).trans
    (Eq.trans (by ring)
      (congrArg (⟪impedanceMaxwellCurlCLM hbdd D v, impedanceMaxwellCurlCLM hbdd D u⟫_ℂ - ·)
        (impedanceMassForm_apply hbdd D k u v).symm))

/-- On curl-free test fields, `impedanceMaxwellForm` reduces to the negated mass form. -/
theorem impedanceMaxwellForm_of_curl_eq_zero (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) (k : ℝ) {u v : impedanceMaxwellSubmodule hbdd D}
    (hv : impedanceMaxwellCurlCLM hbdd D v = 0) :
    impedanceMaxwellForm hbdd D k u v = -impedanceMassForm hbdd D k u v :=
  calc impedanceMaxwellForm hbdd D k u v
    _ = ⟪impedanceMaxwellCurlCLM hbdd D v, impedanceMaxwellCurlCLM hbdd D u⟫_ℂ -
          impedanceMassForm hbdd D k u v := impedanceMaxwellForm_eq_sub hbdd D k u v
    _ = ⟪(0 : Lp Vec3C 2 (volume.restrict Ω)), impedanceMaxwellCurlCLM hbdd D u⟫_ℂ -
          impedanceMassForm hbdd D k u v :=
        congrArg (fun w ↦ ⟪w, impedanceMaxwellCurlCLM hbdd D u⟫_ℂ -
          impedanceMassForm hbdd D k u v) hv
    _ = 0 - impedanceMassForm hbdd D k u v :=
        congrArg (· - impedanceMassForm hbdd D k u v) (inner_zero_left _)
    _ = -impedanceMassForm hbdd D k u v := zero_sub _

private lemma massForm_conj_symm_aux {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (k : ℝ) (uf vf : E) (ut vt : F) :
    (k : ℂ) ^ 2 * ⟪vf, uf⟫_ℂ + Complex.I * (k : ℂ) * ⟪vt, ut⟫_ℂ =
      starRingEnd ℂ (((-k : ℝ) : ℂ) ^ 2 * ⟪uf, vf⟫_ℂ +
        Complex.I * ((-k : ℝ) : ℂ) * ⟪ut, vt⟫_ℂ) := by
  simp only [Complex.ofReal_neg, neg_sq, map_add, map_mul, map_pow, Complex.conj_ofReal,
    Complex.conj_I, inner_conj_symm, map_neg]
  ring

/-- Conjugate-symmetry identity relating `impedanceMassForm` at wavenumbers $k$ and $-k$. -/
theorem impedanceMassForm_conj_symm (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (k : ℝ) (u v : impedanceMaxwellSubmodule hbdd D) :
    impedanceMassForm hbdd D k u v = starRingEnd ℂ (impedanceMassForm hbdd D (-k) v u) :=
  (impedanceMassForm_apply hbdd D k u v).trans
    ((massForm_conj_symm_aux k _ _ _ _).trans
      (congrArg (starRingEnd ℂ) (impedanceMassForm_apply hbdd D (-k) v u)).symm)

/-- Conjugate-symmetry identity relating `impedanceMaxwellForm` at wavenumbers $k$ and $-k$. -/
theorem impedanceMaxwellForm_conj_symm (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (k : ℝ) (u v : impedanceMaxwellSubmodule hbdd D) :
    impedanceMaxwellForm hbdd D k u v = starRingEnd ℂ (impedanceMaxwellForm hbdd D (-k) v u) := by
  have hc : ⟪impedanceMaxwellCurlCLM hbdd D v, impedanceMaxwellCurlCLM hbdd D u⟫_ℂ =
      starRingEnd ℂ ⟪impedanceMaxwellCurlCLM hbdd D u, impedanceMaxwellCurlCLM hbdd D v⟫_ℂ :=
    (inner_conj_symm _ _).symm
  calc impedanceMaxwellForm hbdd D k u v
    _ = ⟪impedanceMaxwellCurlCLM hbdd D v, impedanceMaxwellCurlCLM hbdd D u⟫_ℂ -
          impedanceMassForm hbdd D k u v := impedanceMaxwellForm_eq_sub hbdd D k u v
    _ = starRingEnd ℂ ⟪impedanceMaxwellCurlCLM hbdd D u, impedanceMaxwellCurlCLM hbdd D v⟫_ℂ -
          starRingEnd ℂ (impedanceMassForm hbdd D (-k) v u) :=
        congrArg₂ (· - ·) hc (impedanceMassForm_conj_symm hbdd D k u v)
    _ = starRingEnd ℂ (⟪impedanceMaxwellCurlCLM hbdd D u, impedanceMaxwellCurlCLM hbdd D v⟫_ℂ -
          impedanceMassForm hbdd D (-k) v u) := (map_sub _ _ _).symm
    _ = starRingEnd ℂ (impedanceMaxwellForm hbdd D (-k) v u) :=
        congrArg (starRingEnd ℂ) (impedanceMaxwellForm_eq_sub hbdd D (-k) v u).symm

private lemma norm_massForm_le_aux {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (k : ℝ) (uf vf : E) (ut vt : F) :
    ‖(k : ℂ) ^ 2 * ⟪vf, uf⟫_ℂ + Complex.I * (k : ℂ) * ⟪vt, ut⟫_ℂ‖ ≤
      Real.sqrt (k ^ 2 * ‖uf‖ ^ 2 + |k| * ‖ut‖ ^ 2) *
        Real.sqrt (k ^ 2 * ‖vf‖ ^ 2 + |k| * ‖vt‖ ^ 2) := by
  have h1 : ‖(k : ℂ) ^ 2 * ⟪vf, uf⟫_ℂ‖ ≤ (|k| * ‖uf‖) * (|k| * ‖vf‖) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |k| ^ 2 * ‖⟪vf, uf⟫_ℂ‖
      _ ≤ |k| ^ 2 * (‖vf‖ * ‖uf‖) := by gcongr; exact norm_inner_le_norm vf uf
      _ = (|k| * ‖uf‖) * (|k| * ‖vf‖) := by ring
  have h2 : ‖Complex.I * (k : ℂ) * ⟪vt, ut⟫_ℂ‖ ≤
      (Real.sqrt |k| * ‖ut‖) * (Real.sqrt |k| * ‖vt‖) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |k| * ‖⟪vt, ut⟫_ℂ‖
      _ ≤ |k| * (‖vt‖ * ‖ut‖) := by gcongr; exact norm_inner_le_norm vt ut
      _ = (Real.sqrt |k| * Real.sqrt |k|) * (‖vt‖ * ‖ut‖) := by
        rw [Real.mul_self_sqrt (abs_nonneg k)]
      _ = (Real.sqrt |k| * ‖ut‖) * (Real.sqrt |k| * ‖vt‖) := by ring
  have hcs := cauchy_schwarz_two
    (mul_nonneg (abs_nonneg k) (norm_nonneg uf))
    (mul_nonneg (Real.sqrt_nonneg |k|) (norm_nonneg ut))
    (mul_nonneg (abs_nonneg k) (norm_nonneg vf))
    (mul_nonneg (Real.sqrt_nonneg |k|) (norm_nonneg vt))
  have hsq_u : (|k| * ‖uf‖) ^ 2 + (Real.sqrt |k| * ‖ut‖) ^ 2 =
      k ^ 2 * ‖uf‖ ^ 2 + |k| * ‖ut‖ ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg k)]
  have hsq_v : (|k| * ‖vf‖) ^ 2 + (Real.sqrt |k| * ‖vt‖) ^ 2 =
      k ^ 2 * ‖vf‖ ^ 2 + |k| * ‖vt‖ ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg k)]
  rw [hsq_u, hsq_v] at hcs
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans hcs

/-- Sharp continuity bound for `impedanceMassForm` with constant $1$ in `impedanceMassNorm`. -/
theorem norm_impedanceMassForm_le (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (k : ℝ) (u v : impedanceMaxwellSubmodule hbdd D) :
    ‖impedanceMassForm hbdd D k u v‖ ≤ impedanceMassNorm k u * impedanceMassNorm k v :=
  (congrArg norm (impedanceMassForm_apply hbdd D k u v)).trans_le
    (norm_massForm_le_aux k _ _ _ _)

private lemma norm_curl_sub_mass_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {uc vc : E} {m : ℂ} {mu mv : ℝ} (hmu : 0 ≤ mu) (hmv : 0 ≤ mv)
    (hm : ‖m‖ ≤ Real.sqrt mu * Real.sqrt mv) :
    ‖⟪vc, uc⟫_ℂ - m‖ ≤ Real.sqrt (‖uc‖ ^ 2 + mu) * Real.sqrt (‖vc‖ ^ 2 + mv) := by
  have h1 : ‖⟪vc, uc⟫_ℂ‖ ≤ ‖uc‖ * ‖vc‖ := by simpa [mul_comm] using norm_inner_le_norm vc uc
  have hcs := cauchy_schwarz_two (norm_nonneg uc) (Real.sqrt_nonneg mu)
    (norm_nonneg vc) (Real.sqrt_nonneg mv)
  rw [Real.sq_sqrt hmu, Real.sq_sqrt hmv] at hcs
  exact ((norm_sub_le _ _).trans (add_le_add h1 hm)).trans hcs

private lemma norm_curl_add_mass_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {uc vc : E} {m : ℂ} {mu mv : ℝ} (hmu : 0 ≤ mu) (hmv : 0 ≤ mv)
    (hm : ‖m‖ ≤ Real.sqrt mu * Real.sqrt mv) :
    ‖⟪vc, uc⟫_ℂ + m‖ ≤ Real.sqrt (‖uc‖ ^ 2 + mu) * Real.sqrt (‖vc‖ ^ 2 + mv) := by
  have h1 : ‖⟪vc, uc⟫_ℂ‖ ≤ ‖uc‖ * ‖vc‖ := by simpa [mul_comm] using norm_inner_le_norm vc uc
  have hcs := cauchy_schwarz_two (norm_nonneg uc) (Real.sqrt_nonneg mu)
    (norm_nonneg vc) (Real.sqrt_nonneg mv)
  rw [Real.sq_sqrt hmu, Real.sq_sqrt hmv] at hcs
  exact ((norm_add_le _ _).trans (add_le_add h1 hm)).trans hcs

/-- Sharp continuity bound for `impedanceMaxwellForm` with constant $C_{\mathrm{cont}} = 1$ in
`impedanceEnergyNorm`. -/
theorem norm_impedanceMaxwellForm_le (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (k : ℝ) (u v : impedanceMaxwellSubmodule hbdd D) :
    ‖impedanceMaxwellForm hbdd D k u v‖ ≤
      impedanceEnergyNorm k u * impedanceEnergyNorm k v :=
  (congrArg norm (impedanceMaxwellForm_eq_sub hbdd D k u v)).trans_le
    (norm_curl_sub_mass_aux (impedanceMassNormSq_nonneg k u) (impedanceMassNormSq_nonneg k v)
      (norm_impedanceMassForm_le hbdd D k u v))

/-- Sharp continuity bound for `impedanceMaxwellGoodSignForm` with constant $1$ in
`impedanceEnergyNorm`. -/
theorem norm_impedanceMaxwellGoodSignForm_le (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) (k : ℝ) (u v : impedanceMaxwellSubmodule hbdd D) :
    ‖impedanceMaxwellGoodSignForm hbdd D k u v‖ ≤
      impedanceEnergyNorm k u * impedanceEnergyNorm k v := by
  have hsplit : impedanceMaxwellGoodSignForm hbdd D k u v =
      ⟪impedanceMaxwellCurlCLM hbdd D v, impedanceMaxwellCurlCLM hbdd D u⟫_ℂ +
        impedanceMassForm hbdd D (-k) u v := by
    refine (impedanceMaxwellGoodSignForm_apply hbdd D k u v).trans (Eq.trans ?_
      (congrArg (⟪impedanceMaxwellCurlCLM hbdd D v, impedanceMaxwellCurlCLM hbdd D u⟫_ℂ + ·)
        (impedanceMassForm_apply hbdd D (-k) u v)).symm)
    simp only [Complex.ofReal_neg, neg_sq]
    ring
  have hmass_eq (w : impedanceMaxwellSubmodule hbdd D) :
      impedanceMassNorm (-k) w = impedanceMassNorm k w := by
    simp only [impedanceMassNorm_apply, impedanceMassNormSq_apply, neg_sq, abs_neg]
  have h2 : ‖impedanceMassForm hbdd D (-k) u v‖ ≤
      Real.sqrt (impedanceMassNormSq k u) * Real.sqrt (impedanceMassNormSq k v) :=
    (norm_impedanceMassForm_le hbdd D (-k) u v).trans_eq
      (congrArg₂ (· * ·) (hmass_eq u) (hmass_eq v))
  exact (congrArg norm hsplit).trans_le
    (norm_curl_add_mass_aux (impedanceMassNormSq_nonneg k u) (impedanceMassNormSq_nonneg k v) h2)

private lemma inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

private lemma im_maxwellForm_self_aux {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (k : ℝ) (uc uf : E) (ut : F) :
    (⟪uc, uc⟫_ℂ - (k : ℂ) ^ 2 * ⟪uf, uf⟫_ℂ - Complex.I * (k : ℂ) * ⟪ut, ut⟫_ℂ).im =
      -k * ‖ut‖ ^ 2 := by
  have hsq : (k : ℂ) ^ 2 = ((k ^ 2 : ℝ) : ℂ) := (Complex.ofReal_pow k 2).symm
  rw [inner_self_eq_ofReal_norm_sq uc, inner_self_eq_ofReal_norm_sq uf,
    inner_self_eq_ofReal_norm_sq ut, hsq]
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- Imaginary part of the diagonal evaluation of `impedanceMaxwellForm`. -/
theorem im_impedanceMaxwellForm_self (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (k : ℝ) (u : impedanceMaxwellSubmodule hbdd D) :
    (impedanceMaxwellForm hbdd D k u u).im =
      -k * ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2 :=
  (congrArg Complex.im (impedanceMaxwellForm_apply hbdd D k u u)).trans
    (im_maxwellForm_self_aux k _ _ _)

private lemma re_rotated_goodSign_self_aux {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (k : ℝ) (uc uf : E) (ut : F) :
    ((1 + Complex.I * (Real.sign k : ℂ)) *
        (⟪uc, uc⟫_ℂ + (k : ℂ) ^ 2 * ⟪uf, uf⟫_ℂ - Complex.I * (k : ℂ) * ⟪ut, ut⟫_ℂ)).re =
      ‖uc‖ ^ 2 + (k ^ 2 * ‖uf‖ ^ 2 + |k| * ‖ut‖ ^ 2) := by
  have hsq : (k : ℂ) ^ 2 = ((k ^ 2 : ℝ) : ℂ) := (Complex.ofReal_pow k 2).symm
  have hsign : Real.sign k * k = |k| := by
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · rw [Real.sign_of_neg hk, abs_of_neg hk]; ring
    · simp
    · rw [Real.sign_of_pos hk, abs_of_pos hk, one_mul]
  rw [inner_self_eq_ofReal_norm_sq uc, inner_self_eq_ofReal_norm_sq uf,
    inner_self_eq_ofReal_norm_sq ut, hsq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  linear_combination ‖ut‖ ^ 2 * hsign

/-- Exact rotated coercivity of the good-sign impedance Maxwell form: multiplying
$A_k^+(u, u)$ by $1 + i\,\mathrm{sign}(k)$ yields real part equal to
`impedanceEnergyNormSq k u`. -/
theorem re_rotated_impedanceMaxwellGoodSignForm_self (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) (k : ℝ) (u : impedanceMaxwellSubmodule hbdd D) :
    ((1 + Complex.I * (Real.sign k : ℂ)) * impedanceMaxwellGoodSignForm hbdd D k u u).re =
      impedanceEnergyNormSq k u :=
  (congrArg (fun z : ℂ ↦ ((1 + Complex.I * (Real.sign k : ℂ)) * z).re)
    (impedanceMaxwellGoodSignForm_apply hbdd D k u u)).trans
    (re_rotated_goodSign_self_aux k _ _ _)

end SesquilinearForms

end MeasureTheory
