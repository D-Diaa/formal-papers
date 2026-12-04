module

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.InformationTheory.VajdaPinsker.Basic

/-!
# Parametrization, Variational Formula, and Polynomial Bounds for Vajda's Function

This module establishes the Fedotov–Harremoës–Topsøe hyperbolic parametrization of Vajda's tight
lower bound `InformationTheory.vajdaLowerBound`, deduces the Reid–Williamson explicit variational
formula over binary couplings, and proves the sharp Fedotov–Harremoës–Topsøe eighth-degree
polynomial lower bound `fedotovPoly (2 * δ) ≤ (vajdaLowerBound δ).toReal`.

## Main declarations

* `InformationTheory.fhtParamTV`, `InformationTheory.fhtParamTV_def`,
  `InformationTheory.fhtParamNormTV`, `InformationTheory.fhtParamNormTV_def`,
  `InformationTheory.fhtParamKL`, `InformationTheory.fhtParamKL_def`: the Fedotov–Harremoës–Topsøe
  hyperbolic parametrization `V(t)`, normalized total variation `δ(t) = V(t) / 2`, and relative
  entropy `D(t)`.
* `InformationTheory.fhtParamTV_neg`, `InformationTheory.fhtParamNormTV_neg`,
  `InformationTheory.fhtParamKL_neg`: parity symmetries.
* `InformationTheory.fhtParamTV_pos`, `InformationTheory.fhtParamTV_lt_two`,
  `InformationTheory.fhtParamTV_le_two_sub_inv`, `InformationTheory.fhtParamNormTV_pos`,
  `InformationTheory.fhtParamNormTV_lt_one`, `InformationTheory.fhtParamKL_pos`: range bounds on
  `(0, ∞)`.
* `InformationTheory.hasDerivAt_fhtParamTV`, `InformationTheory.hasDerivAt_fhtParamNormTV`,
  `InformationTheory.hasDerivAt_fhtParamKL`, `InformationTheory.strictMonoOn_fhtParamTV_Ioi`,
  `InformationTheory.strictMonoOn_fhtParamNormTV_Ioi`: derivative identities and monotonicity.
* `InformationTheory.tendsto_fhtParamNormTV_nhdsWithin_zero`,
  `InformationTheory.tendsto_fhtParamNormTV_atTop`,
  `InformationTheory.existsUnique_fhtParamNormTV_eq`: limits and bijection `(0, ∞) ↔ (0, 1)`.
* `InformationTheory.fhtOptP`, `InformationTheory.fhtOptQ`,
  `InformationTheory.vajdaLowerBound_fhtParamNormTV`,
  `InformationTheory.differentiableOn_toReal_vajdaLowerBound_Ioo`,
  `InformationTheory.hasDerivAt_toReal_vajdaLowerBound_fhtParamNormTV`: explicit Bernoulli
  optimizers, exact parametric formula for `vajdaLowerBound`, and differentiability on `(0, 1)`.
* `InformationTheory.reidWilliamsonObj`, `InformationTheory.reidWilliamsonObj_def`,
  `InformationTheory.reidWilliamsonObj_eq_toReal_binaryKL`,
  `InformationTheory.vajdaLowerBound_eq_ofReal_sInf_reidWilliamsonObj`,
  `InformationTheory.exists_mem_Ioo_reidWilliamsonObj_eq_vajdaLowerBound`: Reid–Williamson
  explicit one-dimensional variational formula and attainment.
* `InformationTheory.fedotovPoly`, `InformationTheory.fedotovPoly_def`,
  `InformationTheory.ofReal_fedotovPoly_le_vajdaLowerBound`,
  `InformationTheory.ofReal_fedotovPoly_two_mul_le_vajdaLowerBound`: Fedotov–Harremoës–Topsøe
  eighth-degree polynomial lower bound on `vajdaLowerBound`.
-/

public section

open Filter Real Set
open scoped ENNReal Nat Topology unitInterval

namespace InformationTheory

/-! ### Fedotov–Harremoës–Topsøe parametrization -/

section ParametrizationDefs

/-- The Fedotov–Harremoës–Topsøe total-variation parameter
$V(t) = t (1 - (\coth t - t^{-1})^2)$ in $[0, 2)$ total-variation normalization. -/
noncomputable def fhtParamTV (t : ℝ) : ℝ :=
  t * (1 - (Real.coth t - t⁻¹) ^ 2)

/-- Definitional unfolding of `fhtParamTV`. -/
theorem fhtParamTV_def (t : ℝ) :
    fhtParamTV t = t * (1 - (Real.coth t - t⁻¹) ^ 2) := by rfl

/-- At `0`, the totalized total-variation parameter vanishes. -/
@[simp, grind =]
theorem fhtParamTV_zero : fhtParamTV 0 = 0 := by simp [fhtParamTV_def]

/-- Odd parity of `fhtParamTV`. -/
@[simp, grind =]
theorem fhtParamTV_neg (t : ℝ) : fhtParamTV (-t) = -fhtParamTV t := by
  rw [fhtParamTV_def, fhtParamTV_def, Real.coth_neg, inv_neg]; ring

/-- The Fedotov–Harremoës–Topsøe normalized total-variation parameter
$\delta(t) = \frac{1}{2} V(t) \in (0, 1)$ for $t > 0$. -/
noncomputable def fhtParamNormTV (t : ℝ) : ℝ :=
  2⁻¹ * fhtParamTV t

/-- Definitional unfolding of `fhtParamNormTV`. -/
theorem fhtParamNormTV_def (t : ℝ) :
    fhtParamNormTV t = 2⁻¹ * fhtParamTV t := by rfl

/-- At `0`, the normalized total-variation parameter vanishes. -/
@[simp, grind =]
theorem fhtParamNormTV_zero : fhtParamNormTV 0 = 0 := by simp [fhtParamNormTV_def]

/-- Odd parity of `fhtParamNormTV`. -/
@[simp, grind =]
theorem fhtParamNormTV_neg (t : ℝ) : fhtParamNormTV (-t) = -fhtParamNormTV t := by
  rw [fhtParamNormTV_def, fhtParamNormTV_def, fhtParamTV_neg, mul_neg]

/-- The Fedotov–Harremoës–Topsøe relative-entropy parameter
$D(t) = \log(t / \sinh t) + t \coth t - t^2 / \sinh^2 t$. -/
noncomputable def fhtParamKL (t : ℝ) : ℝ :=
  Real.log (t / Real.sinh t) + t * Real.coth t - t ^ 2 / Real.sinh t ^ 2

/-- Definitional unfolding of `fhtParamKL`. -/
theorem fhtParamKL_def (t : ℝ) :
    fhtParamKL t = Real.log (t / Real.sinh t) + t * Real.coth t - t ^ 2 / Real.sinh t ^ 2 := by
  rfl

/-- At `0`, the totalized relative-entropy parameter vanishes. -/
@[simp, grind =]
theorem fhtParamKL_zero : fhtParamKL 0 = 0 := by simp [fhtParamKL_def]

/-- Even parity of `fhtParamKL`. -/
@[simp, grind =]
theorem fhtParamKL_neg (t : ℝ) : fhtParamKL (-t) = fhtParamKL t := by
  rw [fhtParamKL_def, fhtParamKL_def, Real.sinh_neg, Real.coth_neg, neg_div_neg_eq]
  ring

end ParametrizationDefs

section BoundsAndDerivatives

private lemma sinh_cosh_exp_neg_two (t : ℝ) :
    Real.exp (-t) ^ 2 = Real.exp (-2 * t) ∧
    1 - Real.exp (-2 * t) = 2 * Real.exp (-t) * Real.sinh t ∧
    1 + Real.exp (-2 * t) = 2 * Real.exp (-t) * Real.cosh t ∧
    2 * Real.sinh t = Real.exp t * (1 - Real.exp (-2 * t)) := by
  have he1 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have he2 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hep : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨he2, ?_, ?_, ?_⟩
  · calc 1 - Real.exp (-2 * t) = Real.exp (-t) * Real.exp t - Real.exp (-t) ^ 2 := by rw [he1, he2]
      _ = 2 * Real.exp (-t) * Real.sinh t := by rw [Real.sinh_eq]; ring
  · calc 1 + Real.exp (-2 * t) = Real.exp (-t) * Real.exp t + Real.exp (-t) ^ 2 := by rw [he1, he2]
      _ = 2 * Real.exp (-t) * Real.cosh t := by rw [Real.cosh_eq]; ring
  · calc 2 * Real.sinh t = Real.exp t - Real.exp (-t) := by rw [Real.sinh_eq]; ring
      _ = Real.exp t * (1 - Real.exp (-2 * t)) := by rw [mul_sub, mul_one, hep]

private lemma coth_sub_inv_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < Real.coth t - t⁻¹ := by
  have h1 : 1 < Real.mulCoth t := Real.one_lt_mulCoth_of_ne_zero ht.ne'
  rw [Real.mulCoth_of_ne_zero ht.ne'] at h1
  have hdiv : t⁻¹ < Real.coth t := by rw [inv_eq_one_div, div_lt_iff₀ ht]; linarith
  exact sub_pos.mpr hdiv

private lemma coth_sub_inv_lt_one_of_pos {t : ℝ} (ht : 0 < t) : Real.coth t - t⁻¹ < 1 := by
  have hexp : 1 + 2 * t < Real.exp (2 * t) := by
    simpa [add_comm] using Real.add_one_lt_exp (by positivity : (2 * t) ≠ 0)
  have hmul : (1 + 2 * t) * Real.exp (-t) < Real.exp (2 * t) * Real.exp (-t) :=
    mul_lt_mul_of_pos_right hexp (Real.exp_pos (-t))
  rw [show Real.exp (2 * t) * Real.exp (-t) = Real.exp t by rw [← Real.exp_add]; ring_nf,
    add_mul, one_mul] at hmul
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hdiff : 2 * Real.sinh t = Real.exp t - Real.exp (-t) := by rw [Real.sinh_eq]; ring
  have hcs : 2 * t * (Real.cosh t - Real.sinh t) = 2 * t * Real.exp (-t) := by
    rw [Real.cosh_sub_sinh]
  have hdivt : Real.cosh t - Real.sinh t < Real.sinh t / t := (lt_div_iff₀' ht).mpr (by linarith)
  rw [sub_lt_iff_lt_add, Real.coth_def, div_lt_iff₀ hsh,
    show (1 + t⁻¹) * Real.sinh t = Real.sinh t + Real.sinh t / t by field_simp [ht.ne']]
  linarith

private lemma fhtParamTV_eq_two_sub_inv_add {t : ℝ} (ht : t ≠ 0) :
    fhtParamTV t =
      2 - t⁻¹ + 4 * Real.exp (-2 * t) * (1 - Real.exp (-2 * t) - t) /
        (1 - Real.exp (-2 * t)) ^ 2 := by
  obtain ⟨he2, h1e, _, _⟩ := sinh_cosh_exp_neg_two t
  set e := Real.exp (-2 * t)
  change Real.exp (-t) ^ 2 = e at he2
  change 1 - e = 2 * Real.exp (-t) * Real.sinh t at h1e
  have hsh : Real.sinh t ≠ 0 := Real.sinh_ne_zero.mpr ht
  have he1_ne : Real.exp (-t) ≠ 0 := Real.exp_ne_zero _
  have h1e_ne : 1 - e ≠ 0 := by rw [h1e]; exact mul_ne_zero (mul_ne_zero two_ne_zero he1_ne) hsh
  have hcoth1 : Real.coth t - 1 = 2 * e / (1 - e) := by
    rw [Real.coth_def, div_sub_one hsh, Real.cosh_sub_sinh, h1e, ← he2]; field_simp [hsh, he1_ne]
  have hsh2 : 1 / Real.sinh t ^ 2 = 4 * e / (1 - e) ^ 2 := by
    rw [h1e, ← he2]; field_simp [hsh, he1_ne]; norm_num
  have hbase : fhtParamTV t = 2 * Real.coth t - t⁻¹ - t / Real.sinh t ^ 2 := by
    rw [fhtParamTV_def, show (1 : ℝ) - (Real.coth t - t⁻¹) ^ 2 =
      -(Real.coth t ^ 2 - 1) + 2 * Real.coth t * t⁻¹ - t⁻¹ ^ 2 by ring, Real.coth_sq_sub_one ht]
    field_simp [ht]; ring
  rw [hbase, show 2 * Real.coth t = 2 + 2 * (Real.coth t - 1) by ring, hcoth1,
    show t / Real.sinh t ^ 2 = t * (1 / Real.sinh t ^ 2) by ring, hsh2]
  field_simp [ht, h1e_ne]; ring

/-- For `t > 0`, the total-variation parameter `fhtParamTV t` is strictly positive. -/
theorem fhtParamTV_pos {t : ℝ} (ht : 0 < t) : 0 < fhtParamTV t := by
  rw [fhtParamTV_def]
  have h0 : 0 < Real.coth t - t⁻¹ := coth_sub_inv_pos_of_pos ht
  have h1 : Real.coth t - t⁻¹ < 1 := coth_sub_inv_lt_one_of_pos ht
  exact mul_pos ht (sub_pos.mpr (by nlinarith))

/-- For `t > 0`, `fhtParamTV t < t`. -/
theorem fhtParamTV_lt_self {t : ℝ} (ht : 0 < t) : fhtParamTV t < t := by
  rw [fhtParamTV_def]
  exact mul_lt_of_lt_one_right ht (sub_lt_self 1 (sq_pos_of_pos (coth_sub_inv_pos_of_pos ht)))

/-- For `t ≥ 1`, `fhtParamTV t ≤ 2 - t⁻¹`. -/
theorem fhtParamTV_le_two_sub_inv {t : ℝ} (ht : 1 ≤ t) : fhtParamTV t ≤ 2 - t⁻¹ := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rw [fhtParamTV_eq_two_sub_inv_add ht0.ne']
  have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  linarith [div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4 * Real.exp (-2 * t))
      (by linarith : 1 - Real.exp (-2 * t) - t ≤ 0))
    (sq_nonneg (1 - Real.exp (-2 * t)))]

/-- For `t > 0`, `fhtParamTV t < 2`. -/
theorem fhtParamTV_lt_two {t : ℝ} (ht : 0 < t) : fhtParamTV t < 2 := by
  rcases lt_or_ge t 2 with hlt | hge
  · exact (fhtParamTV_lt_self ht).trans hlt
  · have hinv : 0 < t⁻¹ := inv_pos.mpr ht
    linarith [fhtParamTV_le_two_sub_inv (by linarith : 1 ≤ t)]

/-- For `t > 0`, `0 < fhtParamNormTV t`. -/
theorem fhtParamNormTV_pos {t : ℝ} (ht : 0 < t) : 0 < fhtParamNormTV t := by
  rw [fhtParamNormTV_def]; exact mul_pos (by norm_num) (fhtParamTV_pos ht)

/-- For `t > 0`, `fhtParamNormTV t < 1`. -/
theorem fhtParamNormTV_lt_one {t : ℝ} (ht : 0 < t) : fhtParamNormTV t < 1 := by
  rw [fhtParamNormTV_def]; linarith [fhtParamTV_lt_two ht]

/-- For `t > 0`, `fhtParamNormTV t ∈ Set.Ioo 0 1`. -/
theorem fhtParamNormTV_mem_Ioo {t : ℝ} (ht : 0 < t) : fhtParamNormTV t ∈ Set.Ioo 0 1 :=
  ⟨fhtParamNormTV_pos ht, fhtParamNormTV_lt_one ht⟩

/-- Derivative of `fhtParamTV` away from `0`. -/
theorem hasDerivAt_fhtParamTV {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt fhtParamTV
      ((Real.sinh t ^ 3 - 3 * t ^ 2 * Real.sinh t + 2 * t ^ 3 * Real.cosh t) /
        (t ^ 2 * Real.sinh t ^ 3)) t := by
  have hsh : Real.sinh t ≠ 0 := Real.sinh_ne_zero.mpr ht
  have hsub : HasDerivAt (fun x ↦ Real.coth x - x⁻¹) (-1 / Real.sinh t ^ 2 - -(t ^ 2)⁻¹) t :=
    (Real.hasDerivAt_coth ht).fun_sub (hasDerivAt_inv ht)
  have hmul := (hasDerivAt_id' t).fun_mul ((hasDerivAt_const t 1).fun_sub (hsub.fun_pow 2))
  rw [show fhtParamTV = fun x ↦ x * (1 - (Real.coth x - x⁻¹) ^ 2) from funext fhtParamTV_def]
  refine hmul.congr_deriv ?_
  have hpyth : Real.coth t ^ 2 - 1 = 1 / Real.sinh t ^ 2 := Real.coth_sq_sub_one ht
  rw [show (1 : ℝ) - (Real.coth t - t⁻¹) ^ 2 =
    2 * Real.coth t / t - t⁻¹ ^ 2 - 1 / Real.sinh t ^ 2 by linear_combination -hpyth,
    Real.coth_def]
  simp only [one_mul, zero_sub, Nat.reduceSub, pow_one, mul_neg]
  field_simp [ht, hsh]; ring

/-- Derivative of `fhtParamNormTV` away from `0`. -/
theorem hasDerivAt_fhtParamNormTV {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt fhtParamNormTV
      (2⁻¹ * ((Real.sinh t ^ 3 - 3 * t ^ 2 * Real.sinh t + 2 * t ^ 3 * Real.cosh t) /
        (t ^ 2 * Real.sinh t ^ 3))) t := by
  rw [show fhtParamNormTV = fun x ↦ 2⁻¹ * fhtParamTV x from funext fhtParamNormTV_def]
  exact (hasDerivAt_fhtParamTV ht).const_mul 2⁻¹

/-- Derivative of `fhtParamKL` away from `0`: `fhtParamKL'(t) = t * fhtParamTV'(t)`. -/
theorem hasDerivAt_fhtParamKL {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt fhtParamKL
      (t * ((Real.sinh t ^ 3 - 3 * t ^ 2 * Real.sinh t + 2 * t ^ 3 * Real.cosh t) /
        (t ^ 2 * Real.sinh t ^ 3))) t := by
  have hsh : Real.sinh t ≠ 0 := Real.sinh_ne_zero.mpr ht
  have hlog := ((hasDerivAt_id' t).fun_div (Real.hasDerivAt_sinh t) hsh).log (div_ne_zero ht hsh)
  have htc := (hasDerivAt_id' t).fun_mul (Real.hasDerivAt_coth ht)
  have hts := ((hasDerivAt_id' t).fun_pow 2).fun_div
    ((Real.hasDerivAt_sinh t).fun_pow 2) (pow_ne_zero 2 hsh)
  rw [show fhtParamKL = fun x ↦ Real.log (x / Real.sinh x) + x * Real.coth x -
    x ^ 2 / Real.sinh x ^ 2 from funext fhtParamKL_def]
  refine ((hlog.fun_add htc).fun_sub hts).congr_deriv ?_
  rw [Real.coth_def]; field_simp [ht, hsh]; ring

/-- Derivative identity `deriv fhtParamKL t = t * deriv fhtParamTV t` for `t ≠ 0`. -/
theorem deriv_fhtParamKL {t : ℝ} (ht : t ≠ 0) :
    deriv fhtParamKL t = t * deriv fhtParamTV t := by
  rw [(hasDerivAt_fhtParamKL ht).deriv, (hasDerivAt_fhtParamTV ht).deriv]

/-- Derivative identity `deriv fhtParamTV t = 2 * deriv fhtParamNormTV t` for `t ≠ 0`. -/
theorem deriv_fhtParamTV_eq_two_mul_deriv_fhtParamNormTV {t : ℝ} (ht : t ≠ 0) :
    deriv fhtParamTV t = 2 * deriv fhtParamNormTV t := by
  rw [(hasDerivAt_fhtParamTV ht).deriv, (hasDerivAt_fhtParamNormTV ht).deriv]; ring

private lemma fht_deriv_num_pos {t : ℝ} (ht : 0 < t) :
    0 < Real.sinh t ^ 3 - 3 * t ^ 2 * Real.sinh t + 2 * t ^ 3 * Real.cosh t := by
  let f₀ : ℝ → ℝ := fun x ↦ Real.sinh x ^ 3 - 3 * x ^ 2 * Real.sinh x + 2 * x ^ 3 * Real.cosh x
  have hf₀_deriv : ∀ x : ℝ, HasDerivAt f₀
      (3 * Real.cosh x * (Real.sinh x ^ 2 + x ^ 2) - 6 * x * Real.sinh x +
        2 * x ^ 3 * Real.sinh x) x := fun x ↦ by
    have h1 := (Real.hasDerivAt_sinh x).fun_pow 3
    have h2 := ((hasDerivAt_pow 2 x).const_mul 3).fun_mul (Real.hasDerivAt_sinh x)
    have h3 := ((hasDerivAt_pow 3 x).const_mul 2).fun_mul (Real.hasDerivAt_cosh x)
    exact ((h1.fun_sub h2).fun_add h3).congr_deriv (by ring)
  have hmono : StrictMonoOn f₀ (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ ↦ (hf₀_deriv x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hf₀_deriv x).deriv]
    have hsh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
    have hcosh : 1 < Real.cosh x := Real.one_lt_cosh.mpr hx.ne'
    have hsq : 2 * x * Real.sinh x ≤ Real.sinh x ^ 2 + x ^ 2 := by
      nlinarith [sq_nonneg (Real.sinh x - x)]
    have hsum_pos : 0 < Real.sinh x ^ 2 + x ^ 2 := by positivity
    nlinarith [mul_pos (by positivity : 0 < 2 * x ^ 3) hsh]
  have h0 : f₀ 0 = 0 := by simp [f₀]
  exact h0 ▸ hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht.le ht

private lemma deriv_fhtParamTV_pos {t : ℝ} (ht : 0 < t) : 0 < deriv fhtParamTV t := by
  rw [(hasDerivAt_fhtParamTV ht.ne').deriv]
  exact div_pos (fht_deriv_num_pos ht)
    (mul_pos (sq_pos_of_pos ht) (pow_pos (Real.sinh_pos_iff.mpr ht) 3))

/-- `fhtParamTV` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_fhtParamTV_Ioi : StrictMonoOn fhtParamTV (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_fhtParamTV (ne_of_gt hx)).continuousAt.continuousWithinAt) ?_
  intro x hx; rw [interior_Ioi, mem_Ioi] at hx; exact deriv_fhtParamTV_pos hx

/-- `fhtParamNormTV` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_fhtParamNormTV_Ioi : StrictMonoOn fhtParamNormTV (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [fhtParamNormTV_def, fhtParamNormTV_def]
  exact mul_lt_mul_of_pos_left (strictMonoOn_fhtParamTV_Ioi hx hy hxy) (by norm_num)

/-- `fhtParamKL` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_fhtParamKL_Ioi : StrictMonoOn fhtParamKL (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_fhtParamKL (ne_of_gt hx)).continuousAt.continuousWithinAt) ?_
  intro x hx; rw [interior_Ioi, mem_Ioi] at hx
  rw [deriv_fhtParamKL hx.ne']; exact mul_pos hx (deriv_fhtParamTV_pos hx)

end BoundsAndDerivatives

section LimitsAndBijection

/-- Right-hand limit `fhtParamNormTV t → 0` as `t → 0⁺`. -/
theorem tendsto_fhtParamNormTV_nhdsWithin_zero :
    Tendsto fhtParamNormTV (𝓝[>] 0) (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ ↦ 2⁻¹ * t) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ ↦ 2⁻¹ * t) (𝓝 0) (𝓝 (2⁻¹ * 0)) :=
      (continuous_const.mul continuous_id).continuousAt
    rw [mul_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact (fhtParamNormTV_pos ht).le
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [fhtParamNormTV_def]
    exact mul_le_mul_of_nonneg_left (fhtParamTV_lt_self ht).le (by norm_num)

/-- Limit `fhtParamNormTV t → 1` as `t → +∞`. -/
theorem tendsto_fhtParamNormTV_atTop : Tendsto fhtParamNormTV atTop (𝓝 1) := by
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos))).congr fun t ↦ ?_
    dsimp only [Function.comp_apply, id_eq]; congr 1; ring
  have hinv0 : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlin : Tendsto (fun t : ℝ ↦ 2 * t) atTop atTop := tendsto_id.const_mul_atTop two_pos
  have hnum0 : Tendsto (fun t : ℝ ↦ 2 * (2 * t * Real.exp (-(2 * t)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, mul_zero] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin).const_mul (2 : ℝ)
  have hden1 : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-2 * t)) ^ 2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).pow 2
  have htail0 : Tendsto
      (fun t : ℝ ↦ 4 * Real.exp (-2 * t) * (1 - Real.exp (-2 * t) - t) /
        (1 - Real.exp (-2 * t)) ^ 2) atTop (𝓝 0) := by
    have hprod :=
      ((((tendsto_const_nhds (x := (4 : ℝ))).mul hexp0).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0)).sub hnum0).div
        hden1 one_ne_zero
    convert hprod.congr fun t ↦ ?_ using 2
    · norm_num
    · dsimp only [Pi.div_apply]
      rw [show Real.exp (-(2 * t)) = Real.exp (-2 * t) by congr 1; ring]; ring
  have hlow : Tendsto
      (fun t : ℝ ↦ 2⁻¹ * (2 - t⁻¹ + 4 * Real.exp (-2 * t) * (1 - Real.exp (-2 * t) - t) /
        (1 - Real.exp (-2 * t)) ^ 2)) atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (2 : ℝ))).sub hinv0).add htail0).const_mul (2⁻¹ : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [fhtParamNormTV_def, fhtParamTV_eq_two_sub_inv_add ht.ne']
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (fhtParamNormTV_lt_one ht).le

/-- Right-hand limit `fhtParamKL t → 0` as `t → 0⁺`. -/
theorem tendsto_fhtParamKL_nhdsWithin_zero :
    Tendsto fhtParamKL (𝓝[>] 0) (𝓝 0) := by
  have hsl : Tendsto (fun t : ℝ ↦ Real.sinh t / t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [slope_def_field, div_eq_inv_mul, Real.sinh_zero, Real.cosh_zero] using
      (Real.hasDerivAt_sinh 0).tendsto_slope_zero
  have hratio : Tendsto (fun t : ℝ ↦ t / Real.sinh t) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hsl.inv₀ one_ne_zero).mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hlog : Tendsto (fun t : ℝ ↦ Real.log (t / Real.sinh t)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  have hcoth : Tendsto (fun t : ℝ ↦ t * Real.coth t) (𝓝[>] 0) (𝓝 1) := by
    have hprod := hratio.mul
      (Real.continuous_cosh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simp only [Real.cosh_zero, mul_one] at hprod
    exact hprod.congr fun t ↦ by rw [Real.coth_def]; ring
  have hsq : Tendsto (fun t : ℝ ↦ t ^ 2 / Real.sinh t ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa [one_pow, div_pow] using hratio.pow 2
  have htot := (hlog.add hcoth).sub hsq
  simp only [zero_add, sub_self] at htot
  exact htot.congr fun t ↦ (fhtParamKL_def t).symm

/-- For `t > 0`, `fhtParamKL t` is strictly positive. -/
theorem fhtParamKL_pos {t : ℝ} (ht : 0 < t) : 0 < fhtParamKL t := by
  have h2 : 0 < t / 2 := half_pos ht
  have hle : 0 ≤ fhtParamKL (t / 2) := by
    refine le_of_tendsto tendsto_fhtParamKL_nhdsWithin_zero ?_
    filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds h2)] with ε hε
    exact (strictMonoOn_fhtParamKL_Ioi hε.1 h2 hε.2).le
  exact hle.trans_lt (strictMonoOn_fhtParamKL_Ioi h2 ht (by linarith))

/-- Bijection `(0, ∞) ↔ (0, 1)` under `fhtParamNormTV`: every `δ ∈ (0, 1)` has a unique
positive parameter `t > 0` with `fhtParamNormTV t = δ`. -/
theorem existsUnique_fhtParamNormTV_eq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃! t : ℝ, 0 < t ∧ fhtParamNormTV t = δ := by
  obtain ⟨a, ha_lt, ha0⟩ :=
    ((tendsto_fhtParamNormTV_nhdsWithin_zero.eventually (Iio_mem_nhds hδ0)).and
      self_mem_nhdsWithin).exists
  obtain ⟨b, hab, hb_gt⟩ :=
    ((eventually_gt_atTop a).and
      (tendsto_fhtParamNormTV_atTop.eventually (Ioi_mem_nhds hδ1))).exists
  have hcont : ContinuousOn fhtParamNormTV (Set.Icc a b) := fun x hx ↦
    (hasDerivAt_fhtParamNormTV (ha0.trans_le hx.1).ne').continuousAt.continuousWithinAt
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hab.le hcont ⟨ha_lt.le, hb_gt.le⟩
  refine ⟨t, ⟨ha0.trans_le ht_mem.1, ht_eq⟩, fun s ⟨hs0, hs_eq⟩ ↦ ?_⟩
  exact strictMonoOn_fhtParamNormTV_Ioi.injOn hs0 (ha0.trans_le ht_mem.1) (hs_eq.trans ht_eq.symm)

end LimitsAndBijection

section OptimizersAndMainTheorem

private lemma two_mul_add_exp_sub_one_pos {t : ℝ} (ht : 0 < t) :
    0 < 2 * t + Real.exp (-2 * t) - 1 := by
  have h := Real.add_one_lt_exp (by positivity : (-2 * t) ≠ 0); linarith

private lemma one_sub_one_add_two_mul_mul_exp_pos {t : ℝ} (ht : 0 < t) :
    0 < 1 - (1 + 2 * t) * Real.exp (-2 * t) := by
  have h := Real.add_one_lt_exp (by positivity : (2 * t) ≠ 0)
  have hmul : (1 + 2 * t) * Real.exp (-2 * t) < Real.exp (2 * t) * Real.exp (-2 * t) :=
    mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
  have h1 : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by rw [← Real.exp_add]; simp
  linarith

private lemma fhtOptP_raw_mem_Ioo {t : ℝ} (ht : 0 < t) :
    Real.exp (-2 * t) * (2 * t + Real.exp (-2 * t) - 1) / (Real.exp (-2 * t) - 1) ^ 2 ∈
      Set.Ioo (0 : ℝ) 1 := by
  set e := Real.exp (-2 * t)
  have he_lt : e < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < (e - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr he_lt.ne)
  refine ⟨div_pos (mul_pos (Real.exp_pos _) (two_mul_add_exp_sub_one_pos ht)) hden, ?_⟩
  rw [div_lt_one hden]
  have hdiff : (e - 1) ^ 2 - e * (2 * t + e - 1) = 1 - (1 + 2 * t) * e := by ring
  linarith [one_sub_one_add_two_mul_mul_exp_pos ht]

private lemma fhtOptQ_raw_mem_Ioo {t : ℝ} (ht : 0 < t) :
    1 / (1 - Real.exp (-2 * t)) - 1 / (2 * t) ∈ Set.Ioo (0 : ℝ) 1 := by
  set e := Real.exp (-2 * t)
  have h1e : 0 < 1 - e := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h2t : 0 < 2 * t := by positivity
  rw [show 1 / (1 - e) - 1 / (2 * t) = (2 * t + e - 1) / (2 * t * (1 - e)) by
    field_simp [h1e.ne', h2t.ne']; ring]
  have hden : 0 < 2 * t * (1 - e) := mul_pos h2t h1e
  refine ⟨div_pos (two_mul_add_exp_sub_one_pos ht) hden, ?_⟩
  rw [div_lt_one hden]
  have hdiff : 2 * t * (1 - e) - (2 * t + e - 1) = 1 - (1 + 2 * t) * e := by ring
  linarith [one_sub_one_add_two_mul_mul_exp_pos ht]

/-- Interior first Bernoulli optimizer `fhtOptP t : unitInterval` achieving `vajdaLowerBound`
at normalized total variation `fhtParamNormTV t` for `t > 0`, taking value `0` for `t ≤ 0`. -/
noncomputable def fhtOptP (t : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one
    (if 0 < t then
      Real.exp (-2 * t) * (2 * t + Real.exp (-2 * t) - 1) / (Real.exp (-2 * t) - 1) ^ 2
    else 0)

/-- Definitional unfolding of `fhtOptP`. -/
theorem fhtOptP_def (t : ℝ) :
    fhtOptP t =
      Set.projIcc 0 1 zero_le_one
        (if 0 < t then
          Real.exp (-2 * t) * (2 * t + Real.exp (-2 * t) - 1) / (Real.exp (-2 * t) - 1) ^ 2
        else 0) := by rfl

/-- Closed-form evaluation of `(fhtOptP t : ℝ)` for `t > 0`. -/
theorem fhtOptP_of_pos {t : ℝ} (ht : 0 < t) :
    (fhtOptP t : ℝ) =
      Real.exp (-2 * t) * (2 * t + Real.exp (-2 * t) - 1) / (Real.exp (-2 * t) - 1) ^ 2 := by
  have hm := fhtOptP_raw_mem_Ioo ht
  rw [fhtOptP_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hm.1.le, hm.2.le⟩)

/-- At `0`, `fhtOptP 0 = 0`. -/
@[simp, grind =]
theorem fhtOptP_zero : fhtOptP 0 = 0 := by
  rw [fhtOptP_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
    Set.projIcc_left zero_le_one]; rfl

/-- Interior second Bernoulli optimizer `fhtOptQ t : unitInterval` achieving `vajdaLowerBound`
at normalized total variation `fhtParamNormTV t` for `t > 0`, taking value `0` for `t ≤ 0`. -/
noncomputable def fhtOptQ (t : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (if 0 < t then 1 / (1 - Real.exp (-2 * t)) - 1 / (2 * t) else 0)

/-- Definitional unfolding of `fhtOptQ`. -/
theorem fhtOptQ_def (t : ℝ) :
    fhtOptQ t =
      Set.projIcc 0 1 zero_le_one
        (if 0 < t then 1 / (1 - Real.exp (-2 * t)) - 1 / (2 * t) else 0) := by rfl

/-- Closed-form evaluation of `(fhtOptQ t : ℝ)` for `t > 0`. -/
theorem fhtOptQ_of_pos {t : ℝ} (ht : 0 < t) :
    (fhtOptQ t : ℝ) = 1 / (1 - Real.exp (-2 * t)) - 1 / (2 * t) := by
  have hm := fhtOptQ_raw_mem_Ioo ht
  rw [fhtOptQ_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hm.1.le, hm.2.le⟩)

/-- At `0`, `fhtOptQ 0 = 0`. -/
@[simp, grind =]
theorem fhtOptQ_zero : fhtOptQ 0 = 0 := by
  rw [fhtOptQ_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
    Set.projIcc_left zero_le_one]; rfl

/-- For `t > 0`, `fhtOptP t` lies strictly inside `(0, 1)`. -/
theorem fhtOptP_mem_Ioo {t : ℝ} (ht : 0 < t) : (fhtOptP t : ℝ) ∈ Set.Ioo 0 1 := by
  rw [fhtOptP_of_pos ht]; exact fhtOptP_raw_mem_Ioo ht

/-- For `t > 0`, `fhtOptQ t` lies strictly inside `(0, 1)`. -/
theorem fhtOptQ_mem_Ioo {t : ℝ} (ht : 0 < t) : (fhtOptQ t : ℝ) ∈ Set.Ioo 0 1 := by
  rw [fhtOptQ_of_pos ht]; exact fhtOptQ_raw_mem_Ioo ht

private lemma coth_eq_exp_neg_two {t : ℝ} (ht : t ≠ 0) :
    Real.coth t = (1 + Real.exp (-2 * t)) / (1 - Real.exp (-2 * t)) := by
  obtain ⟨_, h1e, h1p, _⟩ := sinh_cosh_exp_neg_two t
  rw [Real.coth_def, h1e, h1p]
  field_simp [Real.sinh_ne_zero.mpr ht, Real.exp_ne_zero (-t)]

/-- For `t > 0`, `(fhtOptQ t : ℝ) - (fhtOptP t : ℝ) = fhtParamNormTV t`. -/
theorem fhtOptQ_sub_fhtOptP {t : ℝ} (ht : 0 < t) :
    (fhtOptQ t : ℝ) - (fhtOptP t : ℝ) = fhtParamNormTV t := by
  rw [fhtOptQ_of_pos ht, fhtOptP_of_pos ht, fhtParamNormTV_def, fhtParamTV_def,
    coth_eq_exp_neg_two ht.ne']
  set e := Real.exp (-2 * t)
  have h1e : 1 - e ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  have he1 : e - 1 ≠ 0 := (sub_neg.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne
  field_simp [ht.ne', h1e, he1]; ring

private lemma fhtOptP_div_fhtOptQ {t : ℝ} (ht : 0 < t) :
    (fhtOptP t : ℝ) / (fhtOptQ t : ℝ) = (t / Real.sinh t) * Real.exp (-t) := by
  rw [fhtOptP_of_pos ht, fhtOptQ_of_pos ht]
  obtain ⟨he2, h1e_eq, _, _⟩ := sinh_cosh_exp_neg_two t
  set e := Real.exp (-2 * t)
  set e1 := Real.exp (-t)
  have hsh : Real.sinh t ≠ 0 := Real.sinh_ne_zero.mpr ht.ne'
  have he1_ne : e1 ≠ 0 := Real.exp_ne_zero _
  have h1e : 1 - e ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  have hpos : 2 * t + e - 1 ≠ 0 := (two_mul_add_exp_sub_one_pos ht).ne'
  have hrew1 : e * (2 * t + e - 1) / (e - 1) ^ 2 = e * (2 * t + e - 1) / (1 - e) ^ 2 := by ring
  have hrew2 : 1 / (1 - e) - 1 / (2 * t) = (2 * t + e - 1) / (2 * t * (1 - e)) := by
    field_simp [h1e, ht.ne']; ring
  change (e * (2 * t + e - 1) / (e - 1) ^ 2) / (1 / (1 - e) - 1 / (2 * t)) =
    (t / Real.sinh t) * e1
  rw [hrew1, hrew2]
  calc (e * (2 * t + e - 1) / (1 - e) ^ 2) / ((2 * t + e - 1) / (2 * t * (1 - e)))
      = (2 * t * e) / (1 - e) := by field_simp [h1e, hpos, ht.ne']
    _ = (2 * t * e1 ^ 2) / (2 * e1 * Real.sinh t) := by rw [h1e_eq, ← he2]
    _ = (t / Real.sinh t) * e1 := by field_simp [hsh, he1_ne]

private lemma one_sub_fhtOptP_div_one_sub_fhtOptQ {t : ℝ} (ht : 0 < t) :
    (1 - (fhtOptP t : ℝ)) / (1 - (fhtOptQ t : ℝ)) = (t / Real.sinh t) * Real.exp t := by
  rw [fhtOptP_of_pos ht, fhtOptQ_of_pos ht]
  obtain ⟨_, _, _, h2sh⟩ := sinh_cosh_exp_neg_two t
  set e := Real.exp (-2 * t)
  have hsh : Real.sinh t ≠ 0 := Real.sinh_ne_zero.mpr ht.ne'
  have h1e : 1 - e ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  have he1 : e - 1 ≠ 0 := (sub_neg.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne
  have hpos : 1 - (1 + 2 * t) * e ≠ 0 := (one_sub_one_add_two_mul_mul_exp_pos ht).ne'
  have hrew1 : 1 - e * (2 * t + e - 1) / (e - 1) ^ 2 =
      (1 - (1 + 2 * t) * e) / (1 - e) ^ 2 := by field_simp [he1]; ring
  have hrew2 : 1 - (1 / (1 - e) - 1 / (2 * t)) =
      (1 - (1 + 2 * t) * e) / (2 * t * (1 - e)) := by field_simp [ht.ne', h1e]; ring
  change (1 - e * (2 * t + e - 1) / (e - 1) ^ 2) / (1 - (1 / (1 - e) - 1 / (2 * t))) =
    (t / Real.sinh t) * Real.exp t
  rw [hrew1, hrew2]
  calc ((1 - (1 + 2 * t) * e) / (1 - e) ^ 2) / ((1 - (1 + 2 * t) * e) / (2 * t * (1 - e)))
      = (2 * t) / (1 - e) := by field_simp [ht.ne', h1e, hpos]
    _ = (t / Real.sinh t) * Real.exp t := by
          rw [div_mul_eq_mul_div, div_eq_div_iff h1e hsh]
          calc 2 * t * Real.sinh t = t * (2 * Real.sinh t) := by ring
            _ = t * (Real.exp t * (1 - e)) := by rw [h2sh]
            _ = t * Real.exp t * (1 - e) := by ring

private lemma one_sub_two_mul_fhtOptP {t : ℝ} (ht : 0 < t) :
    1 - 2 * (fhtOptP t : ℝ) = Real.coth t - t / Real.sinh t ^ 2 := by
  rw [fhtOptP_of_pos ht, coth_eq_exp_neg_two ht.ne']
  obtain ⟨he2, hsub, _, _⟩ := sinh_cosh_exp_neg_two t
  set e := Real.exp (-2 * t)
  set e1 := Real.exp (-t)
  have hsh : Real.sinh t ≠ 0 := Real.sinh_ne_zero.mpr ht.ne'
  have he1_ne : e1 ≠ 0 := Real.exp_ne_zero _
  have h1e : 1 - e ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  have he1 : e - 1 ≠ 0 := (sub_neg.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne
  have hterm : 4 * t * e / (1 - e) ^ 2 = t / Real.sinh t ^ 2 := by
    rw [hsub, ← he2]; field_simp [hsh, he1_ne]; ring
  change 1 - 2 * (e * (2 * t + e - 1) / (e - 1) ^ 2) = (1 + e) / (1 - e) - t / Real.sinh t ^ 2
  calc 1 - 2 * (e * (2 * t + e - 1) / (e - 1) ^ 2)
      = (1 + e) / (1 - e) - 4 * t * e / (1 - e) ^ 2 := by field_simp [h1e, he1]; ring
    _ = (1 + e) / (1 - e) - t / Real.sinh t ^ 2 := by rw [hterm]

private lemma fhtOptP_kl_val {t : ℝ} (ht : 0 < t) :
    (fhtOptP t : ℝ) * Real.log ((fhtOptP t : ℝ) / (fhtOptQ t : ℝ)) +
      (1 - (fhtOptP t : ℝ)) * Real.log ((1 - (fhtOptP t : ℝ)) / (1 - (fhtOptQ t : ℝ))) =
      fhtParamKL t := by
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hratio_pos : 0 < t / Real.sinh t := div_pos ht hsh
  rw [fhtOptP_div_fhtOptQ ht, one_sub_fhtOptP_div_one_sub_fhtOptQ ht,
    Real.log_mul hratio_pos.ne' (Real.exp_ne_zero _),
    Real.log_mul hratio_pos.ne' (Real.exp_ne_zero _),
    Real.log_exp, Real.log_exp, fhtParamKL_def]
  have hlin : (fhtOptP t : ℝ) * (Real.log (t / Real.sinh t) + -t) +
      (1 - (fhtOptP t : ℝ)) * (Real.log (t / Real.sinh t) + t) =
      Real.log (t / Real.sinh t) + (1 - 2 * (fhtOptP t : ℝ)) * t := by ring
  rw [hlin, one_sub_two_mul_fhtOptP ht]; ring

/-- Exact evaluation `binaryKL (fhtOptP t) (fhtOptQ t) = ENNReal.ofReal (fhtParamKL t)`
for `t > 0`. -/
theorem binaryKL_fhtOptP_fhtOptQ {t : ℝ} (ht : 0 < t) :
    binaryKL (fhtOptP t) (fhtOptQ t) = ENNReal.ofReal (fhtParamKL t) := by
  have hq := fhtOptQ_mem_Ioo ht
  rw [binaryKL_of_pos_of_lt_one (fhtOptP t) hq.1 hq.2, fhtOptP_kl_val ht]

private lemma vajda_obj_hasDerivAt {δ x : ℝ} (hδ0 : 0 < δ) (hx : x ∈ Set.Ioo 0 (1 - δ)) :
    HasDerivAt (fun y ↦ y * Real.log y - y * Real.log (y + δ) +
        (1 - y) * Real.log (1 - y) - (1 - y) * Real.log (1 - y - δ))
      (Real.log (x / (x + δ)) - Real.log ((1 - x) / (1 - x - δ)) +
        δ / (x + δ) + δ / (1 - x - δ)) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hxd : 0 < x + δ := add_pos hx.1 hδ0
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hx1d : 0 < 1 - x - δ := by linarith [hx.2]
  have h1 := Real.hasDerivAt_mul_log hx0
  have h2 := (hasDerivAt_id' x).fun_mul
    (((hasDerivAt_id' x).fun_add (hasDerivAt_const x δ)).log hxd.ne')
  have h1sub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_const x 1).fun_sub (hasDerivAt_id' x)
  have h3 := h1sub.fun_mul (h1sub.log hx1.ne')
  have h4 := h1sub.fun_mul ((h1sub.fun_sub (hasDerivAt_const x δ)).log hx1d.ne')
  refine (((h1.fun_sub h2).fun_add h3).fun_sub h4).congr_deriv ?_
  rw [Real.log_div hx0 hxd.ne', Real.log_div hx1.ne' hx1d.ne']
  field_simp [hx1.ne', hxd.ne', hx1d.ne']; ring

private lemma vajda_obj_deriv2_hasDerivAt {δ x : ℝ} (hδ0 : 0 < δ) (hx : x ∈ Set.Ioo 0 (1 - δ)) :
    HasDerivAt (fun y ↦ Real.log (y / (y + δ)) - Real.log ((1 - y) / (1 - y - δ)) +
        δ / (y + δ) + δ / (1 - y - δ))
      (δ ^ 2 / (x * (x + δ) ^ 2) + δ ^ 2 / ((1 - x) * (1 - x - δ) ^ 2)) x := by
  have hx0 : 0 < x := hx.1
  have hxd : 0 < x + δ := add_pos hx0 hδ0
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hx1d : 0 < 1 - x - δ := by linarith [hx.2]
  have h1sub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_const x 1).fun_sub (hasDerivAt_id' x)
  have h1 := ((hasDerivAt_id' x).fun_div ((hasDerivAt_id' x).fun_add (hasDerivAt_const x δ))
    hxd.ne').log (div_ne_zero hx0.ne' hxd.ne')
  have h2 := (h1sub.fun_div (h1sub.fun_sub (hasDerivAt_const x δ)) hx1d.ne').log
    (div_ne_zero hx1.ne' hx1d.ne')
  have h3 := (hasDerivAt_const x δ).fun_div
    ((hasDerivAt_id' x).fun_add (hasDerivAt_const x δ)) hxd.ne'
  have h4 := (hasDerivAt_const x δ).fun_div
    (h1sub.fun_sub (hasDerivAt_const x δ)) hx1d.ne'
  refine (((h1.fun_sub h2).fun_add h3).fun_add h4).congr_deriv ?_
  field_simp [hx0.ne', hxd.ne', hx1.ne', hx1d.ne']; ring

private lemma fhtOptP_stationary {t : ℝ} (ht : 0 < t) :
    let δ := fhtParamNormTV t
    let x := (fhtOptP t : ℝ)
    Real.log (x / (x + δ)) - Real.log ((1 - x) / (1 - x - δ)) +
      δ / (x + δ) + δ / (1 - x - δ) = 0 := by
  intro δ x
  have hq : x + δ = (fhtOptQ t : ℝ) := by dsimp only [δ, x]; linarith [fhtOptQ_sub_fhtOptP ht]
  have hq1 : 1 - x - δ = 1 - (fhtOptQ t : ℝ) := by linarith [hq]
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hratio_pos : 0 < t / Real.sinh t := div_pos ht hsh
  have hd_q : δ / (fhtOptQ t : ℝ) = 1 - (fhtOptP t : ℝ) / (fhtOptQ t : ℝ) := by
    rw [show δ = (fhtOptQ t : ℝ) - x by linarith [hq]]
    field_simp [(fhtOptQ_mem_Ioo ht).1.ne']; rfl
  have hd_q1 : δ / (1 - (fhtOptQ t : ℝ)) =
      (1 - (fhtOptP t : ℝ)) / (1 - (fhtOptQ t : ℝ)) - 1 := by
    rw [show δ = (1 - x) - (1 - (fhtOptQ t : ℝ)) by linarith [hq]]
    field_simp [(sub_pos.mpr (fhtOptQ_mem_Ioo ht).2).ne']; rfl
  rw [hq, hq1, hd_q, hd_q1, fhtOptP_div_fhtOptQ ht, one_sub_fhtOptP_div_one_sub_fhtOptQ ht,
    Real.log_mul hratio_pos.ne' (Real.exp_ne_zero _),
    Real.log_mul hratio_pos.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]
  have hexp_diff : Real.exp t - Real.exp (-t) = 2 * Real.sinh t := by rw [Real.sinh_eq]; ring
  have hsum : (t / Real.sinh t) * Real.exp t - (t / Real.sinh t) * Real.exp (-t) = 2 * t := by
    calc (t / Real.sinh t) * Real.exp t - (t / Real.sinh t) * Real.exp (-t)
        = (t / Real.sinh t) * (Real.exp t - Real.exp (-t)) := by ring
      _ = (t / Real.sinh t) * (2 * Real.sinh t) := by rw [hexp_diff]
      _ = 2 * t := by field_simp [hsh.ne']
  linarith

/-- **Fedotov–Harremoës–Topsøe parametrization theorem**: for every `t > 0`,
`vajdaLowerBound (fhtParamNormTV t) = ENNReal.ofReal (fhtParamKL t)`. -/
theorem vajdaLowerBound_fhtParamNormTV {t : ℝ} (ht : 0 < t) :
    vajdaLowerBound (fhtParamNormTV t) = ENNReal.ofReal (fhtParamKL t) := by
  set δ := fhtParamNormTV t
  have hδ0 : 0 < δ := fhtParamNormTV_pos ht
  have hx₀_eq : (fhtOptP t : ℝ) + δ = (fhtOptQ t : ℝ) := by linarith [fhtOptQ_sub_fhtOptP ht]
  refine le_antisymm ?_ ?_
  · rw [vajdaLowerBound_eq_iInf_unitInterval hδ0.le]
    have hp_le : (fhtOptP t : ℝ) + δ ≤ 1 := hx₀_eq ▸ unitInterval.le_one (fhtOptQ t)
    have hq_sub : (⟨(fhtOptP t : ℝ) + δ,
        add_nonneg (unitInterval.nonneg _) hδ0.le, hp_le⟩ : unitInterval) = fhtOptQ t :=
      Subtype.ext hx₀_eq
    exact (iInf_le_of_le (fhtOptP t) (iInf_le _ hp_le)).trans_eq
      (by rw [hq_sub, binaryKL_fhtOptP_fhtOptQ ht])
  · rw [vajdaLowerBound_eq_iInf_unitInterval hδ0.le]
    refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
    set x := (p : ℝ)
    let q : unitInterval := ⟨x + δ, add_nonneg (unitInterval.nonneg p) hδ0.le, hp⟩
    rcases (show x ≤ 1 - δ by linarith).eq_or_lt with hx_top | hx_lt
    · have hq1 : q = 1 := Subtype.ext (by change x + δ = 1; linarith)
      have hp1 : p ≠ 1 := fun h ↦ by have hv : x = 1 := congrArg Subtype.val h; linarith
      change ENNReal.ofReal (fhtParamKL t) ≤ binaryKL p q
      rw [hq1, binaryKL_one_right p, ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim]
      exact le_top
    · have hq0 : 0 < (q : ℝ) := by change 0 < x + δ; linarith [unitInterval.nonneg p]
      have hq1 : (q : ℝ) < 1 := by change x + δ < 1; linarith
      rw [binaryKL_of_pos_of_lt_one p hq0 hq1]
      refine ENNReal.ofReal_le_ofReal ?_
      let g : ℝ → ℝ := fun y ↦ y * Real.log y - y * Real.log (y + δ) +
        (1 - y) * Real.log (1 - y) - (1 - y) * Real.log (1 - y - δ)
      let dg : ℝ → ℝ := fun y ↦ Real.log (y / (y + δ)) - Real.log ((1 - y) / (1 - y - δ)) +
        δ / (y + δ) + δ / (1 - y - δ)
      have hg_eq : ∀ {y : ℝ}, y ∈ Set.Ico 0 (1 - δ) →
          y * Real.log (y / (y + δ)) + (1 - y) * Real.log ((1 - y) / (1 - y - δ)) = g y := by
        intro y hy
        have hyd : 0 < y + δ := by linarith [hy.1]
        have hy1d : 0 < 1 - y - δ := by linarith [hy.2]
        have hy1 : 0 < 1 - y := by linarith
        rcases hy.1.eq_or_lt with rfl | hy0
        · simp only [g, zero_div, Real.log_zero, zero_mul, sub_zero, one_mul, zero_add]
          rw [Real.log_div one_ne_zero (by linarith [hy.2]), Real.log_one]
        · rw [Real.log_div hy0.ne' hyd.ne', Real.log_div hy1.ne' hy1d.ne']; dsimp only [g]; ring
      have hcont : ContinuousOn g (Set.Ico 0 (1 - δ)) := by
        have hc1 : ContinuousOn (fun y : ℝ ↦ y * Real.log y) (Set.Ico 0 (1 - δ)) :=
          Real.continuous_mul_log.continuousOn
        have hc2 : ContinuousOn (fun y : ℝ ↦ y * Real.log (y + δ)) (Set.Ico 0 (1 - δ)) :=
          continuousOn_id.mul ((continuous_id.add continuous_const).continuousOn.log
            fun y hy ↦ show y + δ ≠ 0 by linarith [hy.1])
        have hc3 : ContinuousOn (fun y : ℝ ↦ (1 - y) * Real.log (1 - y)) (Set.Ico 0 (1 - δ)) :=
          (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousOn
        have hc4 : ContinuousOn (fun y : ℝ ↦ (1 - y) * Real.log (1 - y - δ))
            (Set.Ico 0 (1 - δ)) :=
          (continuous_const.sub continuous_id).continuousOn.mul
            (((continuous_const.sub continuous_id).sub continuous_const).continuousOn.log
              fun y hy ↦ show 1 - y - δ ≠ 0 by linarith [hy.2])
        exact ((hc1.sub hc2).add hc3).sub hc4
      have hdg_mono : StrictMonoOn dg (Set.Ioo 0 (1 - δ)) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (1 - δ))
          (fun y hy ↦ (vajda_obj_deriv2_hasDerivAt hδ0 hy).continuousAt.continuousWithinAt)
          fun y hy ↦ ?_
        rw [interior_Ioo] at hy
        rw [(vajda_obj_deriv2_hasDerivAt hδ0 hy).deriv]
        have hy0 : 0 < y := hy.1
        have hyd : 0 < y + δ := add_pos hy0 hδ0
        have hy1 : 0 < 1 - y := by linarith [hy.2]
        have hy1d : 0 < 1 - y - δ := by linarith [hy.2]
        positivity
      set x₀ := (fhtOptP t : ℝ)
      have hx₀_mem : x₀ ∈ Set.Ioo 0 (1 - δ) :=
        ⟨(fhtOptP_mem_Ioo ht).1, by linarith [(fhtOptQ_mem_Ioo ht).2, hx₀_eq]⟩
      have hdg_x₀ : dg x₀ = 0 := fhtOptP_stationary ht
      have hg_x₀ : g x₀ = fhtParamKL t := by
        rw [← hg_eq ⟨hx₀_mem.1.le, hx₀_mem.2⟩, show x₀ + δ = (fhtOptQ t : ℝ) from hx₀_eq,
          show 1 - x₀ - δ = 1 - (fhtOptQ t : ℝ) by linarith [hx₀_eq]]
        exact fhtOptP_kl_val ht
      have hx_mem : x ∈ Set.Ico 0 (1 - δ) := ⟨unitInterval.nonneg p, hx_lt⟩
      change fhtParamKL t ≤ x * Real.log (x / (x + δ)) +
        (1 - x) * Real.log ((1 - x) / (1 - (x + δ)))
      rw [show 1 - (x + δ) = 1 - x - δ by ring, hg_eq hx_mem, ← hg_x₀]
      rcases le_total x x₀ with hxx₀ | hx₀x
      · refine (antitoneOn_of_deriv_nonpos (convex_Icc 0 x₀)
          (hcont.mono fun y hy ↦ ⟨hy.1, hy.2.trans_lt hx₀_mem.2⟩) (fun y hy ↦ ?_)
          (fun y hy ↦ ?_)) ⟨hx_mem.1, hxx₀⟩ ⟨hx₀_mem.1.le, le_rfl⟩ hxx₀
        · rw [interior_Icc] at hy
          exact (vajda_obj_hasDerivAt hδ0
            ⟨hy.1, hy.2.trans hx₀_mem.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hy
          have hy_mem : y ∈ Set.Ioo 0 (1 - δ) := ⟨hy.1, hy.2.trans hx₀_mem.2⟩
          rw [(vajda_obj_hasDerivAt hδ0 hy_mem).deriv]
          exact hdg_x₀ ▸ (hdg_mono hy_mem hx₀_mem hy.2).le
      · refine (monotoneOn_of_deriv_nonneg (convex_Ico x₀ (1 - δ))
          (hcont.mono fun y hy ↦ ⟨hx₀_mem.1.le.trans hy.1, hy.2⟩) (fun y hy ↦ ?_)
          (fun y hy ↦ ?_)) ⟨le_rfl, hx₀_mem.2⟩ ⟨hx₀x, hx_lt⟩ hx₀x
        · rw [interior_Ico] at hy
          exact (vajda_obj_hasDerivAt hδ0
            ⟨hx₀_mem.1.trans hy.1, hy.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Ico] at hy
          have hy_mem : y ∈ Set.Ioo 0 (1 - δ) := ⟨hx₀_mem.1.trans hy.1, hy.2⟩
          rw [(vajda_obj_hasDerivAt hδ0 hy_mem).deriv]
          exact hdg_x₀ ▸ (hdg_mono hx₀_mem hy_mem hy.1).le

private noncomputable def fhtParamInv (δ : ℝ) : ℝ :=
  if h : δ ∈ Set.Ioo (0 : ℝ) 1 then (existsUnique_fhtParamNormTV_eq h.1 h.2).choose else 0

private lemma fhtParamInv_pos {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) : 0 < fhtParamInv δ := by
  simp only [fhtParamInv, hδ, ↓reduceDIte]
  exact (existsUnique_fhtParamNormTV_eq hδ.1 hδ.2).choose_spec.1.1

private lemma fhtParamNormTV_fhtParamInv {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    fhtParamNormTV (fhtParamInv δ) = δ := by
  simp only [fhtParamInv, hδ, ↓reduceDIte]
  exact (existsUnique_fhtParamNormTV_eq hδ.1 hδ.2).choose_spec.1.2

private lemma fhtParamInv_fhtParamNormTV {t : ℝ} (ht : 0 < t) :
    fhtParamInv (fhtParamNormTV t) = t :=
  strictMonoOn_fhtParamNormTV_Ioi.injOn (fhtParamInv_pos (fhtParamNormTV_mem_Ioo ht)) ht
    (fhtParamNormTV_fhtParamInv (fhtParamNormTV_mem_Ioo ht))

private lemma strictMonoOn_fhtParamInv : StrictMonoOn fhtParamInv (Set.Ioo 0 1) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  by_contra hle; push Not at hle
  have hmono := strictMonoOn_fhtParamNormTV_Ioi.monotoneOn
    (fhtParamInv_pos hδ₂) (fhtParamInv_pos hδ₁) hle
  rw [fhtParamNormTV_fhtParamInv hδ₂, fhtParamNormTV_fhtParamInv hδ₁] at hmono; linarith

private lemma fhtParamInv_image_Ioo : fhtParamInv '' Set.Ioo 0 1 = Set.Ioi 0 :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hδ, h⟩ ↦ h ▸ fhtParamInv_pos hδ,
    fun ht ↦ ⟨fhtParamNormTV _, fhtParamNormTV_mem_Ioo ht, fhtParamInv_fhtParamNormTV ht⟩⟩

/-- At `δ = fhtParamNormTV t` (`t > 0`), the real-valued Vajda lower bound
`δ ↦ (vajdaLowerBound δ).toReal` is differentiable with derivative `2 * t`. -/
theorem hasDerivAt_toReal_vajdaLowerBound_fhtParamNormTV {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun δ ↦ (vajdaLowerBound δ).toReal) (2 * t) (fhtParamNormTV t) := by
  set a := fhtParamNormTV t
  have ha_mem : a ∈ Set.Ioo (0 : ℝ) 1 := fhtParamNormTV_mem_Ioo ht
  have hg_cont : ContinuousAt fhtParamInv a :=
    strictMonoOn_fhtParamInv.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds ha_mem)
      (by rw [fhtParamInv_image_Ioo, fhtParamInv_fhtParamNormTV ht]; exact isOpen_Ioi.mem_nhds ht)
  have hfg : ∀ᶠ y in 𝓝 a, fhtParamNormTV (fhtParamInv y) = y := by
    filter_upwards [isOpen_Ioo.mem_nhds ha_mem] with y hy; exact fhtParamNormTV_fhtParamInv hy
  set f' := 2⁻¹ * ((Real.sinh t ^ 3 - 3 * t ^ 2 * Real.sinh t + 2 * t ^ 3 * Real.cosh t) /
    (t ^ 2 * Real.sinh t ^ 3))
  have hf'_pos : 0 < f' := mul_pos (by norm_num) (div_pos (fht_deriv_num_pos ht)
    (mul_pos (sq_pos_of_pos ht) (pow_pos (Real.sinh_pos_iff.mpr ht) 3)))
  have hf_at : HasDerivAt fhtParamNormTV f' (fhtParamInv a) := by
    rw [fhtParamInv_fhtParamNormTV ht]; exact hasDerivAt_fhtParamNormTV ht.ne'
  have hkl_deriv : HasDerivAt fhtParamKL (2 * t * f') (fhtParamInv a) := by
    rw [fhtParamInv_fhtParamNormTV ht]
    exact (hasDerivAt_fhtParamKL ht.ne').congr_deriv (by dsimp only [f']; ring)
  have hcomp : HasDerivAt (fhtParamKL ∘ fhtParamInv) (2 * t) a :=
    (hkl_deriv.comp a (hf_at.of_local_left_inverse hg_cont hf'_pos.ne' hfg)).congr_deriv
      (by field_simp [hf'_pos.ne'])
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ha_mem] with y hy
  have hy_pos : 0 < fhtParamInv y := fhtParamInv_pos hy
  change (vajdaLowerBound y).toReal = fhtParamKL (fhtParamInv y)
  conv_lhs => rw [← fhtParamNormTV_fhtParamInv hy, vajdaLowerBound_fhtParamNormTV hy_pos]
  exact ENNReal.toReal_ofReal (fhtParamKL_pos hy_pos).le

/-- The real-valued Vajda lower bound `δ ↦ (vajdaLowerBound δ).toReal` is differentiable on
the open interval `(0, 1)`. -/
theorem differentiableOn_toReal_vajdaLowerBound_Ioo :
    DifferentiableOn ℝ (fun δ ↦ (vajdaLowerBound δ).toReal) (Set.Ioo 0 1) := fun _ hδ ↦ by
  have hd := hasDerivAt_toReal_vajdaLowerBound_fhtParamNormTV (fhtParamInv_pos hδ)
  rw [fhtParamNormTV_fhtParamInv hδ] at hd
  exact hd.differentiableAt.differentiableWithinAt

end OptimizersAndMainTheorem

/-! ### Reid–Williamson explicit variational formula -/

section ReidWilliamson

/-- The Reid–Williamson objective function
$\frac{V + 2 - \gamma}{4} \log\frac{\gamma - 2 - V}{\gamma - 2 + V} +
\frac{\gamma + 2 - V}{4} \log\frac{\gamma + 2 - V}{\gamma + 2 + V}$
for unnormalized total variation $V = 2 \delta$ and coupling parameter $\gamma$. -/
noncomputable def reidWilliamsonObj (V γ : ℝ) : ℝ :=
  ((V + 2 - γ) / 4) * Real.log ((γ - 2 - V) / (γ - 2 + V)) +
    ((γ + 2 - V) / 4) * Real.log ((γ + 2 - V) / (γ + 2 + V))

/-- Definitional unfolding of `reidWilliamsonObj`. -/
theorem reidWilliamsonObj_def (V γ : ℝ) :
    reidWilliamsonObj V γ =
      ((V + 2 - γ) / 4) * Real.log ((γ - 2 - V) / (γ - 2 + V)) +
        ((γ + 2 - V) / 4) * Real.log ((γ + 2 - V) / (γ + 2 + V)) := by rfl

/-- At `V = 0`, the Reid–Williamson objective vanishes identically. -/
@[simp, grind =]
theorem reidWilliamsonObj_zero_left (γ : ℝ) : reidWilliamsonObj 0 γ = 0 := by
  rw [reidWilliamsonObj_def]
  by_cases h1 : γ - 2 = 0 <;> by_cases h2 : γ + 2 = 0 <;> simp [h1, h2]

private lemma binaryKL_real_nonneg_of_Ioo {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  have h1 : p * Real.log (q / p) ≤ q - p := by
    rcases hp0.eq_or_lt with rfl | hp0'
    · simp; linarith
    · have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq0 hp0')) hp0
      rwa [mul_sub, mul_div_cancel₀ _ hp0'.ne', mul_one] at this
  have h2 : (1 - p) * Real.log ((1 - q) / (1 - p)) ≤ (1 - q) - (1 - p) := by
    rcases (sub_nonneg.mpr hp1).eq_or_lt with h1p | h1p
    · rw [← h1p]; simp; linarith
    · have := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hq1) h1p)) (sub_nonneg.mpr hp1)
      rwa [mul_sub, mul_div_cancel₀ _ h1p.ne', mul_one] at this
  have hs1 : Real.log (q / p) = -Real.log (p / q) := by rw [← Real.log_inv, inv_div]
  have hs2 : Real.log ((1 - q) / (1 - p)) = -Real.log ((1 - p) / (1 - q)) := by
    rw [← Real.log_inv, inv_div]
  rw [hs1] at h1
  rw [hs2] at h2
  linarith

/-- Identification of `reidWilliamsonObj (2 * δ) γ` with `(binaryKL p q).toReal` on the open
interval `γ ∈ (2 * δ - 2, 2 - 2 * δ)` for `0 ≤ δ` (note `γ ∈ Ioo (2 * δ - 2) (2 - 2 * δ)`
implies `δ < 1`, excluding the right endpoint `2 - 2 * δ` where `binaryKL δ 0 = ⊤` while
totalized `Real.log (x / 0) = 0`). -/
theorem reidWilliamsonObj_eq_toReal_binaryKL {δ γ : ℝ} (hδ0 : 0 ≤ δ)
    (hγ : γ ∈ Set.Ioo (2 * δ - 2) (2 - 2 * δ)) :
    reidWilliamsonObj (2 * δ) γ =
      (binaryKL ⟨(2 + 2 * δ - γ) / 4, by linarith [hγ.1, hγ.2], by linarith [hγ.1, hγ.2]⟩
        ⟨(2 - 2 * δ - γ) / 4, by linarith [hγ.1, hγ.2], by linarith [hγ.1, hγ.2]⟩).toReal := by
  let p : unitInterval :=
    ⟨(2 + 2 * δ - γ) / 4, by linarith [hγ.1, hγ.2], by linarith [hγ.1, hγ.2]⟩
  let q : unitInterval :=
    ⟨(2 - 2 * δ - γ) / 4, by linarith [hγ.1, hγ.2], by linarith [hγ.1, hγ.2]⟩
  have hq0 : 0 < (q : ℝ) := by change 0 < (2 - 2 * δ - γ) / 4; linarith [hγ.2]
  have hq1 : (q : ℝ) < 1 := by change (2 - 2 * δ - γ) / 4 < 1; linarith [hγ.1, hδ0]
  have hnn := binaryKL_real_nonneg_of_Ioo (unitInterval.nonneg p) (unitInterval.le_one p) hq0 hq1
  change reidWilliamsonObj (2 * δ) γ = (binaryKL p q).toReal
  rw [binaryKL_of_pos_of_lt_one p hq0 hq1, ENNReal.toReal_ofReal hnn, reidWilliamsonObj_def]
  have h1 : (2 * δ + 2 - γ) / 4 = (p : ℝ) := by dsimp only [p]; ring
  have h2 : (γ - 2 - 2 * δ) / (γ - 2 + 2 * δ) = (p : ℝ) / (q : ℝ) := by
    dsimp only [p, q]
    rw [div_eq_div_iff (by linarith [hγ.2]) (by linarith [hγ.2])]; ring
  have h3 : (γ + 2 - 2 * δ) / 4 = 1 - (p : ℝ) := by dsimp only [p]; ring
  have h4 : (γ + 2 - 2 * δ) / (γ + 2 + 2 * δ) = (1 - (p : ℝ)) / (1 - (q : ℝ)) := by
    dsimp only [p, q]
    rw [div_eq_div_iff (by linarith [hγ.1, hδ0]) (sub_pos.mpr hq1).ne']; ring
  rw [h1, h2, h3, h4]

/-- **Attainment in the Reid–Williamson variational formula**: for every `δ ∈ (0, 1)`, there
exists an interior parameter `γ ∈ (2 * δ - 2, 2 - 2 * δ)` such that
`vajdaLowerBound δ = ENNReal.ofReal (reidWilliamsonObj (2 * δ) γ)`. -/
theorem exists_mem_Ioo_reidWilliamsonObj_eq_vajdaLowerBound {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ∃ γ ∈ Set.Ioo (2 * δ - 2) (2 - 2 * δ),
      vajdaLowerBound δ = ENNReal.ofReal (reidWilliamsonObj (2 * δ) γ) := by
  obtain ⟨t, ⟨ht, ht_eq⟩, -⟩ := existsUnique_fhtParamNormTV_eq hδ.1 hδ.2
  set x₀ := (fhtOptP t : ℝ)
  have hq_eq : x₀ + δ = (fhtOptQ t : ℝ) := by
    dsimp only [x₀]; linarith [fhtOptQ_sub_fhtOptP ht, ht_eq]
  have hx₀_pos : 0 < x₀ := (fhtOptP_mem_Ioo ht).1
  have hx₀_lt : x₀ < 1 - δ := by linarith [(fhtOptQ_mem_Ioo ht).2, hq_eq]
  let γ₀ := 4 * x₀ + 2 * δ - 2
  have hγ₀ : γ₀ ∈ Set.Ioo (2 * δ - 2) (2 - 2 * δ) := ⟨by linarith, by linarith⟩
  refine ⟨γ₀, hγ₀, ?_⟩
  have hp_eq : (⟨(2 + 2 * δ - γ₀) / 4, by linarith [hγ₀.1, hγ₀.2, hδ.1, hδ.2],
      by linarith [hγ₀.1, hγ₀.2, hδ.1, hδ.2]⟩ : unitInterval) = unitInterval.symm (fhtOptP t) :=
    Subtype.ext (by change (2 + 2 * δ - (4 * x₀ + 2 * δ - 2)) / 4 = 1 - x₀; ring)
  have hq_sub : (⟨(2 - 2 * δ - γ₀) / 4, by linarith [hγ₀.1, hγ₀.2, hδ.1, hδ.2],
      by linarith [hγ₀.1, hγ₀.2, hδ.1, hδ.2]⟩ : unitInterval) = unitInterval.symm (fhtOptQ t) :=
    Subtype.ext (by change (2 - 2 * δ - (4 * x₀ + 2 * δ - 2)) / 4 = 1 - (fhtOptQ t : ℝ); linarith)
  have hrw := reidWilliamsonObj_eq_toReal_binaryKL hδ.1.le hγ₀
  rw [hp_eq, hq_sub, binaryKL_symm, binaryKL_fhtOptP_fhtOptQ ht,
    ENNReal.toReal_ofReal (fhtParamKL_pos ht).le] at hrw
  rw [hrw, ← ht_eq, vajdaLowerBound_fhtParamNormTV ht]

/-- **Reid–Williamson explicit variational formula**: for every `δ ∈ [0, 1)`,
`vajdaLowerBound δ` equals `ENNReal.ofReal` of the infimum of `reidWilliamsonObj (2 * δ)` over
`Set.Ioo (2 * δ - 2) (2 - 2 * δ)`. -/
theorem vajdaLowerBound_eq_ofReal_sInf_reidWilliamsonObj {δ : ℝ} (hδ : δ ∈ Set.Ico 0 1) :
    vajdaLowerBound δ =
      ENNReal.ofReal
        (sInf ((reidWilliamsonObj (2 * δ)) '' Set.Ioo (2 * δ - 2) (2 - 2 * δ))) := by
  rcases hδ.1.eq_or_lt with rfl | hδ0
  · have himg : (reidWilliamsonObj (2 * (0 : ℝ))) '' Set.Ioo (2 * (0 : ℝ) - 2) (2 - 2 * 0) =
        {0} := by
      ext y; simp only [mul_zero, zero_sub, sub_zero, mem_image, mem_Ioo, mem_singleton_iff]
      exact ⟨fun ⟨γ, _, h⟩ ↦ h ▸ reidWilliamsonObj_zero_left γ,
        fun h ↦ ⟨0, ⟨by norm_num, by norm_num⟩, h.symm ▸ reidWilliamsonObj_zero_left 0⟩⟩
    rw [himg, csInf_singleton, ENNReal.ofReal_zero, vajdaLowerBound_zero]
  · obtain ⟨γ₀, hγ₀, hopt⟩ := exists_mem_Ioo_reidWilliamsonObj_eq_vajdaLowerBound ⟨hδ0, hδ.2⟩
    have hleast : IsLeast ((reidWilliamsonObj (2 * δ)) '' Set.Ioo (2 * δ - 2) (2 - 2 * δ))
        (reidWilliamsonObj (2 * δ) γ₀) := by
      refine ⟨⟨γ₀, hγ₀, rfl⟩, ?_⟩
      rintro _ ⟨γ, hγ, rfl⟩
      let p : unitInterval :=
        ⟨(2 + 2 * δ - γ) / 4, by linarith [hγ.1, hγ.2], by linarith [hγ.1, hγ.2]⟩
      let q : unitInterval :=
        ⟨(2 - 2 * δ - γ) / 4, by linarith [hγ.1, hγ.2], by linarith [hγ.1, hγ.2]⟩
      have hq0 : 0 < (q : ℝ) := by change 0 < (2 - 2 * δ - γ) / 4; linarith [hγ.2]
      have hq1 : (q : ℝ) < 1 := by change (2 - 2 * δ - γ) / 4 < 1; linarith [hγ.1, hδ0]
      have hpq : |(p : ℝ) - (q : ℝ)| = δ := by
        change |(2 + 2 * δ - γ) / 4 - (2 - 2 * δ - γ) / 4| = δ
        rw [show (2 + 2 * δ - γ) / 4 - (2 - 2 * δ - γ) / 4 = δ by ring, abs_of_pos hδ0]
      have hle_kl : vajdaLowerBound δ ≤ binaryKL p q := by
        rw [vajdaLowerBound_eq_iInf_binaryKL δ]
        exact iInf_le_of_le p <| iInf_le_of_le q <| iInf_le _ hpq
      have hnn0 : 0 ≤ reidWilliamsonObj (2 * δ) γ₀ := by
        rw [reidWilliamsonObj_eq_toReal_binaryKL hδ0.le hγ₀]; exact ENNReal.toReal_nonneg
      have hreal : (vajdaLowerBound δ).toReal ≤ reidWilliamsonObj (2 * δ) γ := by
        rw [reidWilliamsonObj_eq_toReal_binaryKL hδ0.le hγ]
        exact ENNReal.toReal_mono (binaryKL_ne_top_of_pos_of_lt_one p hq0 hq1) hle_kl
      rwa [hopt, ENNReal.toReal_ofReal hnn0] at hreal
    rw [hleast.csInf_eq, ← hopt]

end ReidWilliamson

/-! ### Fedotov–Harremoës–Topsøe 8th-degree polynomial lower bound -/

section FedotovPolyBound

/-- The Fedotov–Harremoës–Topsøe eighth-degree polynomial lower bound
$P(v) = \frac{1}{2} v^2 + \frac{1}{36} v^4 + \frac{1}{270} v^6 + \frac{221}{340200} v^8$,
applied to $v = 2 \delta$ for normalized total variation $\delta$. -/
noncomputable def fedotovPoly (v : ℝ) : ℝ :=
  (1 / 2) * v ^ 2 + (1 / 36) * v ^ 4 + (1 / 270) * v ^ 6 + (221 / 340200) * v ^ 8

/-- Definitional unfolding of `fedotovPoly`. -/
theorem fedotovPoly_def (v : ℝ) :
    fedotovPoly v =
      (1 / 2) * v ^ 2 + (1 / 36) * v ^ 4 + (1 / 270) * v ^ 6 + (221 / 340200) * v ^ 8 := by rfl

/-- At `0`, `fedotovPoly 0 = 0`. -/
@[simp, grind =]
theorem fedotovPoly_zero : fedotovPoly 0 = 0 := by simp [fedotovPoly_def]

/-- Even parity of `fedotovPoly`. -/
@[simp, grind =]
theorem fedotovPoly_neg (v : ℝ) : fedotovPoly (-v) = fedotovPoly v := by
  rw [fedotovPoly_def, fedotovPoly_def]; ring

/-- Derivative of `fedotovPoly` at `v`. -/
theorem hasDerivAt_fedotovPoly (v : ℝ) :
    HasDerivAt fedotovPoly
      (v + (1 / 9) * v ^ 3 + (1 / 45) * v ^ 5 + (221 / 42525) * v ^ 7) v := by
  rw [show fedotovPoly = fun x : ℝ ↦
    (1 / 2) * x ^ 2 + (1 / 36) * x ^ 4 + (1 / 270) * x ^ 6 + (221 / 340200) * x ^ 8 from
    funext fedotovPoly_def]
  exact (((((hasDerivAt_pow 2 v).const_mul (1 / 2)).fun_add
    ((hasDerivAt_pow 4 v).const_mul (1 / 36))).fun_add
    ((hasDerivAt_pow 6 v).const_mul (1 / 270))).fun_add
    ((hasDerivAt_pow 8 v).const_mul (221 / 340200))).congr_deriv (by ring)

private noncomputable def fedotovPolyDeriv (v : ℝ) : ℝ :=
  v + (1 / 9) * v ^ 3 + (1 / 45) * v ^ 5 + (221 / 42525) * v ^ 7

private lemma fedotovPolyDeriv_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    fedotovPolyDeriv a ≤ fedotovPolyDeriv b := by
  dsimp only [fedotovPolyDeriv]; gcongr

private lemma coth_pade_term_coeff (n : ℕ) :
    (945 / ((2 * n + 4)! : ℝ) + 105 / ((2 * n + 2)! : ℝ) + 1 / ((2 * n)! : ℝ) -
      945 / ((2 * n + 5)! : ℝ) - 420 / ((2 * n + 3)! : ℝ) - 15 / ((2 * n + 1)! : ℝ)) =
      32 * ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) /
        ((2 * n + 5)! : ℝ) := by
  have hf : ∀ m : ℕ, ((m + 1)! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := fun m ↦ by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfn : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hf (2 * n + 4), hf (2 * n + 3), hf (2 * n + 2), hf (2 * n + 1), hf (2 * n)]
  push_cast
  have hp1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hp2 : (2 * (n : ℝ) + 1 + 1) ≠ 0 := by positivity
  have hp3 : (2 * (n : ℝ) + 2 + 1) ≠ 0 := by positivity
  have hp4 : (2 * (n : ℝ) + 3 + 1) ≠ 0 := by positivity
  have hp5 : (2 * (n : ℝ) + 4 + 1) ≠ 0 := by positivity
  field_simp [hfn, hp1, hp2, hp3, hp4, hp5]; ring

private lemma hasSum_cosh_shift1 (t : ℝ) :
    HasSum (fun n : ℕ ↦ t ^ (2 * n + 2) / ((2 * n + 2)! : ℝ)) (Real.cosh t - 1) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ t ^ (2 * n) / ((2 * n)! : ℝ)) 1).mpr
    (Real.hasSum_cosh t)
  rw [Finset.sum_range_one] at h
  simpa [show ∀ n : ℕ, 2 * (n + 1) = 2 * n + 2 from fun n ↦ by ring] using h

private lemma hasSum_cosh_shift2 (t : ℝ) :
    HasSum (fun n : ℕ ↦ t ^ (2 * n + 4) / ((2 * n + 4)! : ℝ))
      (Real.cosh t - (1 + t ^ 2 / 2)) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ t ^ (2 * n) / ((2 * n)! : ℝ)) 2).mpr
    (Real.hasSum_cosh t)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  have hf2 : (2 : ℕ)! = 2 := by decide
  simp only [mul_zero, mul_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, hf2,
    Nat.cast_ofNat] at h
  rw [show Real.cosh t - (1 + t ^ 2 / 2) = Real.cosh t - (1 + t ^ (2 * 1) / 2) by ring_nf]
  simpa [show ∀ n : ℕ, 2 * (n + 2) = 2 * n + 4 from fun n ↦ by ring] using h

private lemma hasSum_sinh_shift1 (t : ℝ) :
    HasSum (fun n : ℕ ↦ t ^ (2 * n + 3) / ((2 * n + 3)! : ℝ)) (Real.sinh t - t) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ t ^ (2 * n + 1) / ((2 * n + 1)! : ℝ)) 1).mpr
    (Real.hasSum_sinh t)
  rw [Finset.sum_range_one] at h
  simpa [show ∀ n : ℕ, 2 * (n + 1) + 1 = 2 * n + 3 from fun n ↦ by ring] using h

private lemma hasSum_sinh_shift2 (t : ℝ) :
    HasSum (fun n : ℕ ↦ t ^ (2 * n + 5) / ((2 * n + 5)! : ℝ))
      (Real.sinh t - (t + t ^ 3 / 6)) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ t ^ (2 * n + 1) / ((2 * n + 1)! : ℝ)) 2).mpr
    (Real.hasSum_sinh t)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  have hf3 : (3 : ℕ)! = 6 := by decide
  simp only [mul_zero, mul_one, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, hf3,
    Nat.cast_ofNat] at h
  rw [show Real.sinh t - (t + t ^ 3 / 6) = Real.sinh t - (t + t ^ (2 * 1 + 1) / 6) by ring_nf]
  simpa [show ∀ n : ℕ, 2 * (n + 2) + 1 = 2 * n + 5 from fun n ↦ by ring] using h

private lemma coth_pade_num_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (945 + 105 * t ^ 2 + t ^ 4) * (t * Real.cosh t - Real.sinh t) -
      t ^ 2 * (315 + 14 * t ^ 2) * Real.sinh t := by
  have hsum := ((((((hasSum_cosh_shift2 t).mul_left (945 * t)).add
    ((hasSum_cosh_shift1 t).mul_left (105 * t ^ 3))).add
    ((Real.hasSum_cosh t).mul_left (t ^ 5))).sub
    ((hasSum_sinh_shift2 t).mul_left 945)).sub
    ((hasSum_sinh_shift1 t).mul_left (420 * t ^ 2))).sub
    ((Real.hasSum_sinh t).mul_left (15 * t ^ 4))
  have hlim :
      945 * t * (Real.cosh t - (1 + t ^ 2 / 2)) + 105 * t ^ 3 * (Real.cosh t - 1) +
        t ^ 5 * Real.cosh t - 945 * (Real.sinh t - (t + t ^ 3 / 6)) -
        420 * t ^ 2 * (Real.sinh t - t) - 15 * t ^ 4 * Real.sinh t =
      (945 + 105 * t ^ 2 + t ^ 4) * (t * Real.cosh t - Real.sinh t) -
        t ^ 2 * (315 + 14 * t ^ 2) * Real.sinh t := by ring
  have hterm : ∀ n : ℕ,
      32 * ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
        t ^ (2 * n + 5) / ((2 * n + 5)! : ℝ) =
      (945 * t * (t ^ (2 * n + 4) / ↑(2 * n + 4)!) +
        105 * t ^ 3 * (t ^ (2 * n + 2) / ↑(2 * n + 2)!) + t ^ 5 * (t ^ (2 * n) / ↑(2 * n)!)) -
        945 * (t ^ (2 * n + 5) / ↑(2 * n + 5)!) -
        420 * t ^ 2 * (t ^ (2 * n + 3) / ↑(2 * n + 3)!) -
        15 * t ^ 4 * (t ^ (2 * n + 1) / ↑(2 * n + 1)!) := by
    intro n
    have hpow : t * t ^ (2 * n + 4) = t ^ (2 * n + 5) ∧
        t ^ 3 * t ^ (2 * n + 2) = t ^ (2 * n + 5) ∧ t ^ 5 * t ^ (2 * n) = t ^ (2 * n + 5) ∧
        t ^ 2 * t ^ (2 * n + 3) = t ^ (2 * n + 5) ∧
        t ^ 4 * t ^ (2 * n + 1) = t ^ (2 * n + 5) := ⟨by ring, by ring, by ring, by ring, by ring⟩
    calc 32 * ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
          t ^ (2 * n + 5) / ((2 * n + 5)! : ℝ)
        = (32 * ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) /
            ((2 * n + 5)! : ℝ)) * t ^ (2 * n + 5) := by ring
      _ = (945 / ((2 * n + 4)! : ℝ) + 105 / ((2 * n + 2)! : ℝ) + 1 / ((2 * n)! : ℝ) -
            945 / ((2 * n + 5)! : ℝ) - 420 / ((2 * n + 3)! : ℝ) - 15 / ((2 * n + 1)! : ℝ)) *
            t ^ (2 * n + 5) := by rw [coth_pade_term_coeff]
      _ = 945 * t ^ (2 * n + 5) / ↑(2 * n + 4)! + 105 * t ^ (2 * n + 5) / ↑(2 * n + 2)! +
            t ^ (2 * n + 5) / ↑(2 * n)! - 945 * t ^ (2 * n + 5) / ↑(2 * n + 5)! -
            420 * t ^ (2 * n + 5) / ↑(2 * n + 3)! - 15 * t ^ (2 * n + 5) / ↑(2 * n + 1)! := by ring
      _ = _ := by
            conv_rhs =>
              rw [← mul_div_assoc (945 * t), mul_assoc 945 t, hpow.1]
              rw [← mul_div_assoc (105 * t ^ 3), mul_assoc 105 (t ^ 3), hpow.2.1]
              rw [← mul_div_assoc (t ^ 5), hpow.2.2.1]
              rw [← mul_div_assoc (420 * t ^ 2), mul_assoc 420 (t ^ 2), hpow.2.2.2.1]
              rw [← mul_div_assoc (15 * t ^ 4), mul_assoc 15 (t ^ 4), hpow.2.2.2.2]
            ring
  have hsum' := hsum.congr_fun hterm
  rw [← hlim, ← hsum'.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  rcases n with _ | _ | _ | n
  · simp
  · simp [sub_self]
  · simp
  · have h1 : (0 : ℝ) ≤ ↑(n + 1 + 1 + 1) - 1 := by push_cast; linarith
    have h2 : (0 : ℝ) ≤ ↑(n + 1 + 1 + 1) - 2 := by push_cast; linarith
    positivity

private lemma coth_sub_inv_ge_pade {t : ℝ} (ht : 0 < t) :
    t * (315 + 14 * t ^ 2) / (945 + 105 * t ^ 2 + t ^ 4) ≤ Real.coth t - t⁻¹ := by
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hden : 0 < 945 + 105 * t ^ 2 + t ^ 4 := by positivity
  have hg := coth_pade_num_nonneg ht.le
  rw [Real.coth_def, le_sub_iff_add_le, inv_eq_one_div, div_add_div _ _ hden.ne' ht.ne',
    div_le_div_iff₀ (mul_pos hden ht) hsh]
  linarith

private lemma fhtParamTV_le_pade {t : ℝ} (ht : 0 < t) :
    let s := t ^ 2
    let D := (945 + 105 * s + s ^ 2) ^ 2
    let N := D - s * (315 + 14 * s) ^ 2
    fhtParamTV t ≤ t * (N / D) := by
  intro s D N
  have hpos : 0 < t * (315 + 14 * t ^ 2) / (945 + 105 * t ^ 2 + t ^ 4) := by positivity
  have hsq := pow_le_pow_left₀ hpos.le (coth_sub_inv_ge_pade ht) 2
  rw [fhtParamTV_def]
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  have hid : 1 - (t * (315 + 14 * t ^ 2) / (945 + 105 * t ^ 2 + t ^ 4)) ^ 2 = N / D := by
    dsimp only [N, D, s]
    have hden : 945 + 105 * t ^ 2 + t ^ 4 ≠ 0 := by positivity
    field_simp [hden]
  linarith [hid, hsq]

private lemma pade_ratio_le_T4 {s : ℝ} (hs : 0 ≤ s) :
    let D := (945 + 105 * s + s ^ 2) ^ 2
    let N := D - s * (315 + 14 * s) ^ 2
    N / D ≤ 1 - (1 / 9) * s + (2 / 135) * s ^ 2 - (1 / 525) * s ^ 3 + (2 / 8505) * s ^ 4 := by
  intro D N
  rw [div_le_iff₀ (sq_pos_of_pos (by positivity))]
  have hdiff : D * (1 - (1 / 9) * s + (2 / 135) * s ^ 2 - (1 / 525) * s ^ 3 +
      (2 / 8505) * s ^ 4) - N =
      (376 / 15) * s ^ 5 + (358 / 135) * s ^ 6 + (673 / 14175) * s ^ 7 +
        (2 / 8505) * s ^ 8 := by dsimp only [N, D]; ring
  linarith [show (0 : ℝ) ≤ (376 / 15) * s ^ 5 + (358 / 135) * s ^ 6 +
    (673 / 14175) * s ^ 7 + (2 / 8505) * s ^ 8 by positivity]

private lemma pade_ratio_le_T2 {s : ℝ} (hs : 0 ≤ s) :
    let D := (945 + 105 * s + s ^ 2) ^ 2
    let N := D - s * (315 + 14 * s) ^ 2
    N / D ≤ 1 - (1 / 9) * s + (2 / 135) * s ^ 2 := by
  intro D N
  rw [div_le_iff₀ (sq_pos_of_pos (by positivity))]
  have hdiff : D * (1 - (1 / 9) * s + (2 / 135) * s ^ 2) - N =
      1701 * s ^ 3 + 168 * s ^ 4 + 3 * s ^ 5 + (2 / 135) * s ^ 6 := by dsimp only [N, D]; ring
  linarith [show (0 : ℝ) ≤ 1701 * s ^ 3 + 168 * s ^ 4 + 3 * s ^ 5 + (2 / 135) * s ^ 6 by
    positivity]

private lemma pade_ratio_le_R11 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 25 / 4) :
    let D := (945 + 105 * s + s ^ 2) ^ 2
    let N := D - s * (315 + 14 * s) ^ 2
    N / D ≤ (450 + 13 * s) / (450 + 63 * s) := by
  intro D N
  rw [div_le_div_iff₀ (sq_pos_of_pos (by positivity)) (by positivity)]
  have hdiff : D * (450 + 13 * s) - N * (450 + 63 * s) =
      s ^ 2 * (297675 - 1890 * s) + s ^ 4 * (1848 - 50 * s) := by dsimp only [N, D]; ring
  nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]

private lemma fedotov_small_s_le_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 5 / 4) :
    let D := (945 + 105 * s + s ^ 2) ^ 2
    let N := D - s * (315 + 14 * s) ^ 2
    let r := N / D
    r + (1 / 9) * s * r ^ 3 + (1 / 45) * s ^ 2 * r ^ 5 + (221 / 42525) * s ^ 3 * r ^ 7 ≤ 1 := by
  intro D N r
  have hr_pos : 0 ≤ r := by
    dsimp only [r, N, D]
    refine div_nonneg ?_ (sq_nonneg _)
    rw [show (945 + 105 * s + s ^ 2) ^ 2 - s * (315 + 14 * s) ^ 2 =
      893025 + 99225 * s + 4095 * s ^ 2 + 14 * s ^ 3 + s ^ 4 by ring]
    positivity
  have hr_T4 := pade_ratio_le_T4 hs0
  have hr_T2 := pade_ratio_le_T2 hs0
  have hr_R3 : r ≤ 1 - (1 / 9) * s + (2 / 135) * s ^ 2 - (137 / 85050) * s ^ 3 := by
    have h43 : (2 / 8505 : ℝ) * s ^ 4 ≤ (2 / 8505) * (5 / 4) * s ^ 3 := by
      nlinarith [pow_nonneg hs0 3]
    linarith
  have hr3_ub : r ^ 3 ≤ 1 - (1 / 3) * s + (11 / 135) * s ^ 2 - (4103 / 255150) * s ^ 3 +
      (97 / 42525) * s ^ 4 := by
    have hpow := pow_le_pow_left₀ hr_pos hr_R3 3
    have hid : (1 - (1 / 9) * s + (2 / 135) * s ^ 2 - (137 / 85050) * s ^ 3) ^ 3 -
        (1 - (1 / 3) * s + (11 / 135) * s ^ 2 - (4103 / 255150) * s ^ 3 +
          (97 / 42525) * s ^ 4) =
        s ^ 5 * (-3169 / 11481750 + (64969 / 2411167500) * s) +
        s ^ 7 * (-8357 / 4340101500 + (18769 / 162753806250) * s) -
        (2571353 / 615209387625000) * s ^ 9 := by ring
    linarith [pow_le_pow_left₀ hr_pos hr_R3 3,
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs0 5) (by linarith :
        -3169 / 11481750 + (64969 / 2411167500) * s ≤ 0),
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs0 7) (by linarith :
        -8357 / 4340101500 + (18769 / 162753806250) * s ≤ 0),
      (by positivity : 0 ≤ (2571353 / 615209387625000) * s ^ 9)]
  have hr5_ub : r ^ 5 ≤ 1 - (5 / 9) * s + (16 / 81) * s ^ 2 - (947 / 26244) * s ^ 3 := by
    have hid : (1 - (1 / 9) * s + (2 / 135) * s ^ 2) ^ 5 -
        (1 - (5 / 9) * s + (16 / 81) * s ^ 2 - (947 / 26244) * s ^ 3) =
        s ^ 3 * (277 / 32805) * (s - 5 / 4) +
        s ^ 5 * (-341 / 295245 + (554 / 4428675) * s) +
        s ^ 7 * (-136 / 13286025 + (128 / 199290375) * s) +
        s ^ 9 * (-16 / 597871125 + (32 / 44840334375) * s) := by ring
    linarith [pow_le_pow_left₀ hr_pos hr_T2 5,
      mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ s ^ 3 * (277 / 32805)) (by linarith :
        s - 5 / 4 ≤ 0),
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs0 5) (by linarith :
        -341 / 295245 + (554 / 4428675) * s ≤ 0),
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs0 7) (by linarith :
        -136 / 13286025 + (128 / 199290375) * s ≤ 0),
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs0 9) (by linarith :
        -16 / 597871125 + (32 / 44840334375) * s ≤ 0)]
  have hr_lin : r ≤ 1 - (5 / 54) * s := by
    have hq : (2 / 135 : ℝ) * s ^ 2 ≤ (2 / 135) * (5 / 4) * s := by nlinarith
    linarith
  have hr7_ub : r ^ 7 ≤ 1 - (35 / 54) * s + (175 / 972) * s ^ 2 := by
    set x := (5 / 54) * s
    have htail : 0 ≤ x ^ 3 * (35 * (1 - x) + 7 * x ^ 2 * (3 - x) + x ^ 4) := by
      have h1 : 0 ≤ 1 - x := by dsimp only [x]; linarith
      have h2 : 0 ≤ 3 - x := by dsimp only [x]; linarith
      positivity
    have hid : (1 - x) ^ 7 = 1 - 7 * x + 21 * x ^ 2 -
        x ^ 3 * (35 * (1 - x) + 7 * x ^ 2 * (3 - x) + x ^ 4) := by ring
    have hlin_eq : 1 - 7 * x + 21 * x ^ 2 = 1 - (35 / 54) * s + (175 / 972) * s ^ 2 := by
      dsimp only [x]; ring
    linarith [pow_le_pow_left₀ hr_pos hr_lin 7]
  have hcomb : (1 - (1 / 9) * s + (2 / 135) * s ^ 2 - (1 / 525) * s ^ 3 + (2 / 8505) * s ^ 4) +
      (1 / 9) * s * (1 - (1 / 3) * s + (11 / 135) * s ^ 2 - (4103 / 255150) * s ^ 3 +
        (97 / 42525) * s ^ 4) +
      (1 / 45) * s ^ 2 * (1 - (5 / 9) * s + (16 / 81) * s ^ 2 - (947 / 26244) * s ^ 3) +
      (221 / 42525) * s ^ 3 * (1 - (35 / 54) * s + (175 / 972) * s ^ 2) =
      1 - s ^ 4 * (29 / 54675 - (8003 / 20667150) * s) := by ring
  have hrem : 0 ≤ s ^ 4 * (29 / 54675 - (8003 / 20667150) * s) :=
    mul_nonneg (pow_nonneg hs0 4) (by linarith)
  nlinarith [sq_nonneg s, pow_nonneg hs0 3]

private lemma fedotov_mid_s_le_one {s : ℝ} (hs1 : 5 / 4 ≤ s) (hs2 : s ≤ 25 / 4) :
    let D := (945 + 105 * s + s ^ 2) ^ 2
    let N := D - s * (315 + 14 * s) ^ 2
    let r := N / D
    r + (1 / 9) * s * r ^ 3 + (1 / 45) * s ^ 2 * r ^ 5 + (221 / 42525) * s ^ 3 * r ^ 7 ≤ 1 := by
  intro D N r
  have hs0 : 0 ≤ s := by linarith
  have hr_pos : 0 ≤ r := by
    dsimp only [r, N, D]
    refine div_nonneg ?_ (sq_nonneg _)
    rw [show (945 + 105 * s + s ^ 2) ^ 2 - s * (315 + 14 * s) ^ 2 =
      893025 + 99225 * s + 4095 * s ^ 2 + 14 * s ^ 3 + s ^ 4 by ring]
    positivity
  set R := (450 + 13 * s) / (450 + 63 * s)
  have hr_le : r ≤ R := pade_ratio_le_R11 hs0 hs2
  have hmain : R + (1 / 9) * s * R ^ 3 + (1 / 45) * s ^ 2 * R ^ 5 + (221 / 42525) * s ^ 3 * R ^ 7 ≤
      1 := by
    have hden_pos : 0 < 450 + 63 * s := by positivity
    have hone_sub : 1 - R = 50 * s / (450 + 63 * s) := by
      dsimp only [R]; field_simp [hden_pos.ne']; ring
    suffices h : (1 / 9) * R ^ 3 + (1 / 45) * s * R ^ 5 + (221 / 42525) * s ^ 2 * R ^ 7 ≤
        50 / (450 + 63 * s) by
      have hmul := mul_le_mul_of_nonneg_left h hs0
      rw [show s * (50 / (450 + 63 * s)) = 1 - R by rw [hone_sub]; ring] at hmul
      linarith
    rw [← sub_nonneg]
    set y := s - 5 / 4
    have hy0 : 0 ≤ y := by dsimp only [y]; linarith
    have hy5 : y ≤ 5 := by dsimp only [y]; linarith
    have hs_eq : s = 5 / 4 + y := by dsimp only [y]; ring
    set A := 450 + 13 * s
    set B := 450 + 63 * s
    have hrew : 50 / B - ((1 / 9) * (A / B) ^ 3 + (1 / 45) * s * (A / B) ^ 5 +
        (221 / 42525) * s ^ 2 * (A / B) ^ 7) =
        (50 * B ^ 6 - ((1 / 9) * A ^ 3 * B ^ 4 + (1 / 45) * s * A ^ 5 * B ^ 2 +
          (221 / 42525) * s ^ 2 * A ^ 7)) / B ^ 7 := by field_simp [hden_pos.ne']
    change 0 ≤ 50 / B - ((1 / 9) * (A / B) ^ 3 + (1 / 45) * s * (A / B) ^ 5 +
      (221 / 42525) * s ^ 2 * (A / B) ^ 7)
    rw [hrew]
    refine div_nonneg ?_ (pow_pos hden_pos 7).le
    have hpoly : 50 * B ^ 6 - ((1 / 9) * A ^ 3 * B ^ 4 + (1 / 45) * s * A ^ 5 * B ^ 2 +
        (221 / 42525) * s ^ 2 * A ^ 7) =
        (1046248514858978075234375 / 445906944 : ℝ) +
          (68534130332626208828125 / 4128768) * y +
          (16815929025114780746875 / 774144) * y ^ 2 +
          (795111732050962271875 / 82944) * y ^ 3 +
          (2160665482208618375 / 1536) * y ^ 4 +
          (288953326631088575 / 3456) * y ^ 5 +
          (1949772526358675 / 1296) * y ^ 6 - (4869345053287 / 252) * y ^ 7 -
          (87267592841 / 756) * y ^ 8 - (13867422257 / 42525) * y ^ 9 := by
      dsimp only [A, B]; rw [hs_eq]; ring
    rw [hpoly]
    have hmid : 0 ≤ (68534130332626208828125 / 4128768 : ℝ) * y +
        (16815929025114780746875 / 774144) * y ^ 2 +
        (795111732050962271875 / 82944) * y ^ 3 +
        (2160665482208618375 / 1536) * y ^ 4 +
        (288953326631088575 / 3456) * y ^ 5 +
        (1949772526358675 / 1296) * y ^ 6 := by positivity
    linarith [pow_le_pow_left₀ hy0 hy5 7, pow_le_pow_left₀ hy0 hy5 8, pow_le_pow_left₀ hy0 hy5 9]
  nlinarith [pow_le_pow_left₀ hr_pos hr_le 3, pow_le_pow_left₀ hr_pos hr_le 5,
    pow_le_pow_left₀ hr_pos hr_le 7, sq_nonneg s, pow_nonneg hs0 3]

private lemma fedotovPolyDeriv_fhtParamTV_le_of_Icc {a b t : ℝ} (ha : 1 ≤ a) (ht : t ∈ Set.Icc a b)
    (hnum : fedotovPolyDeriv (2 - b⁻¹) ≤ a) : fedotovPolyDeriv (fhtParamTV t) ≤ t := by
  have ht1 : 1 ≤ t := ha.trans ht.1
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hinv : b⁻¹ ≤ t⁻¹ := inv_anti₀ ht0 ht.2
  have hv_le : fhtParamTV t ≤ 2 - b⁻¹ := (fhtParamTV_le_two_sub_inv ht1).trans (by linarith)
  exact (fedotovPolyDeriv_mono (fhtParamTV_pos ht0).le hv_le).trans (hnum.trans ht.1)

private lemma fedotovPolyDeriv_fhtParamTV_le {t : ℝ} (ht : 0 < t) :
    fedotovPolyDeriv (fhtParamTV t) ≤ t := by
  rcases le_or_gt (43 / 10) t with hbig | hlt_big
  · have h2 : fedotovPolyDeriv 2 ≤ 43 / 10 := by dsimp only [fedotovPolyDeriv]; norm_num
    exact (fedotovPolyDeriv_mono (fhtParamTV_pos ht).le (fhtParamTV_lt_two ht).le).trans
      (h2.trans hbig)
  · rcases le_or_gt (5 / 2) t with hmid | hsmall
    · have hsub (a b : ℝ) (ha : 1 ≤ a) (hab : t ∈ Set.Icc a b)
          (hn : fedotovPolyDeriv (2 - b⁻¹) ≤ a) :=
        fedotovPolyDeriv_fhtParamTV_le_of_Icc ha hab hn
      rcases le_or_gt t (13 / 5) with h1 | h1
      · exact hsub _ _ (by norm_num) ⟨hmid, h1⟩ (by norm_num [fedotovPolyDeriv])
      · rcases le_or_gt t (14 / 5) with h2 | h2
        · exact hsub _ _ (by norm_num) ⟨h1.le, h2⟩ (by norm_num [fedotovPolyDeriv])
        · rcases le_or_gt t (31 / 10) with h3 | h3
          · exact hsub _ _ (by norm_num) ⟨h2.le, h3⟩ (by norm_num [fedotovPolyDeriv])
          · rcases le_or_gt t (18 / 5) with h4 | h4
            · exact hsub _ _ (by norm_num) ⟨h3.le, h4⟩ (by norm_num [fedotovPolyDeriv])
            · exact hsub _ _ (by norm_num) ⟨h4.le, hlt_big.le⟩ (by norm_num [fedotovPolyDeriv])
    · set s := t ^ 2
      set D := (945 + 105 * s + s ^ 2) ^ 2
      set N := D - s * (315 + 14 * s) ^ 2
      set r := N / D
      have hm := fedotovPolyDeriv_mono (fhtParamTV_pos ht).le (fhtParamTV_le_pade ht)
      have hfac : fedotovPolyDeriv (t * r) =
          t * (r + (1 / 9) * s * r ^ 3 + (1 / 45) * s ^ 2 * r ^ 5 +
            (221 / 42525) * s ^ 3 * r ^ 7) := by dsimp only [fedotovPolyDeriv, s]; ring
      have hr_bound : r + (1 / 9) * s * r ^ 3 + (1 / 45) * s ^ 2 * r ^ 5 +
          (221 / 42525) * s ^ 3 * r ^ 7 ≤ 1 := by
        rcases le_or_gt s (5 / 4) with hs_small | hs_mid
        · exact fedotov_small_s_le_one (sq_nonneg t) hs_small
        · exact fedotov_mid_s_le_one hs_mid.le (by dsimp only [s]; nlinarith)
      rw [hfac] at hm
      exact hm.trans (by nlinarith)

/-- For every `t > 0`, `fedotovPoly (fhtParamTV t) ≤ fhtParamKL t`. -/
theorem fedotovPoly_le_fhtParamKL {t : ℝ} (ht : 0 < t) :
    fedotovPoly (fhtParamTV t) ≤ fhtParamKL t := by
  let F : ℝ → ℝ := fun x ↦ fhtParamKL x - fedotovPoly (fhtParamTV x)
  have hF_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F
      ((x - fedotovPolyDeriv (fhtParamTV x)) * deriv fhtParamTV x) x := fun x hx ↦ by
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have h1 : HasDerivAt fhtParamKL (x * deriv fhtParamTV x) x :=
      (hasDerivAt_fhtParamKL hx_ne).congr_deriv (by rw [(hasDerivAt_fhtParamTV hx_ne).deriv])
    have h2 : HasDerivAt (fun y ↦ fedotovPoly (fhtParamTV y))
        (fedotovPolyDeriv (fhtParamTV x) * deriv fhtParamTV x) x := by
      have hv := hasDerivAt_fhtParamTV hx_ne
      rw [← hv.deriv] at hv
      exact (hasDerivAt_fedotovPoly (fhtParamTV x)).comp x hv
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn F (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx ↦ (hF_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hF_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ioi, mem_Ioi] at hx
    rw [(hF_deriv x hx).deriv]
    exact mul_nonneg (sub_nonneg.mpr (fedotovPolyDeriv_fhtParamTV_le hx))
      (deriv_fhtParamTV_pos hx).le
  have hF_tend : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have htv0 : Tendsto fhtParamTV (𝓝[>] 0) (𝓝 0) := by
      simpa [fhtParamNormTV_def] using
        tendsto_fhtParamNormTV_nhdsWithin_zero.const_mul (2 : ℝ)
    have hpoly_cont : Continuous fedotovPoly := by
      rw [show fedotovPoly = fun v ↦
        (1 / 2) * v ^ 2 + (1 / 36) * v ^ 4 + (1 / 270) * v ^ 6 + (221 / 340200) * v ^ 8 from
        funext fedotovPoly_def]
      fun_prop
    have hpoly0 : Tendsto (fun x ↦ fedotovPoly (fhtParamTV x)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def, fedotovPoly_zero] using hpoly_cont.continuousAt.tendsto.comp htv0
    simpa [F] using tendsto_fhtParamKL_nhdsWithin_zero.sub hpoly0
  have hle0 : 0 ≤ F t := by
    refine le_of_tendsto hF_tend ?_
    filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds ht)] with ε hε
    exact hmono hε.1 ht hε.2.le
  dsimp only [F] at hle0
  linarith

/-- **Fedotov–Harremoës–Topsøe eighth-degree polynomial lower bound** (Theorem 7):
for all `δ : ℝ`, `ENNReal.ofReal (fedotovPoly (2 * δ)) ≤ vajdaLowerBound δ`. -/
theorem ofReal_fedotovPoly_two_mul_le_vajdaLowerBound (δ : ℝ) :
    ENNReal.ofReal (fedotovPoly (2 * δ)) ≤ vajdaLowerBound δ := by
  by_cases hmem : δ ∈ Set.Icc (0 : ℝ) 1
  · rcases hmem.1.eq_or_lt with rfl | hδ0
    · simp
    · rcases hmem.2.eq_or_lt with rfl | hδ1
      · simp
      · obtain ⟨t, ⟨ht, ht_eq⟩, -⟩ := existsUnique_fhtParamNormTV_eq hδ0 hδ1
        have hv : fhtParamTV t = 2 * δ := by
          rw [← ht_eq, fhtParamNormTV_def]; ring
        conv_rhs => rw [← ht_eq, vajdaLowerBound_fhtParamNormTV ht]
        rw [← hv]
        exact ENNReal.ofReal_le_ofReal (fedotovPoly_le_fhtParamKL ht)
  · rw [vajdaLowerBound_eq_top_of_notMem_Icc hmem]
    exact le_top

/-- **Fedotov–Harremoës–Topsøe polynomial lower bound** evaluated at `δ`:
`ENNReal.ofReal (fedotovPoly δ) ≤ vajdaLowerBound δ` for all `δ : ℝ`. -/
theorem ofReal_fedotovPoly_le_vajdaLowerBound (δ : ℝ) :
    ENNReal.ofReal (fedotovPoly δ) ≤ vajdaLowerBound δ := by
  have hle : fedotovPoly δ ≤ fedotovPoly (2 * δ) := by
    rw [fedotovPoly_def, fedotovPoly_def]
    have hsq : δ ^ 2 ≤ (2 * δ) ^ 2 := by nlinarith [sq_nonneg δ]
    have h4 : δ ^ 4 ≤ (2 * δ) ^ 4 := by nlinarith [sq_nonneg (δ ^ 2)]
    have h6 : δ ^ 6 ≤ (2 * δ) ^ 6 := by nlinarith [pow_nonneg (sq_nonneg δ) 3]
    have h8 : δ ^ 8 ≤ (2 * δ) ^ 8 := by nlinarith [pow_nonneg (sq_nonneg δ) 4]
    linarith
  exact (ENNReal.ofReal_le_ofReal hle).trans (ofReal_fedotovPoly_two_mul_le_vajdaLowerBound δ)

end FedotovPolyBound

end InformationTheory
