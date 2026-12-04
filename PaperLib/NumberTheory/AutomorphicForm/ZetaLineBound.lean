module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
import PaperLib.NumberTheory.LSeries.ZetaShortInterval.ZetaDiffL2
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Reciprocal Riemann Zeta Bounds on the Edge of the Critical Strip

Continuous extension of $|\zeta(1 + i u)|^{-2}$ to the real line $\mathbb{R}$ (with value $0$ at
the pole $u = 0$) and a proof under standard Lean axioms of the classical Titchmarsh vertical-line
growth bound
$|\zeta(1 + i u)|^{-2} \ll_\varepsilon (1 + |u|)^{2\varepsilon}$:
* **Continuous reciprocal zeta square**: `AutomorphicForm.invNormSqZeta`, value at $0$,
  nonnegativity, strict positivity for $u \ne 0$, and even symmetry via Schwarz reflection;
* **De la Vallée Poussin / Titchmarsh lower bound**: Euler--Maclaurin bound on $\Re(s) > 1$,
  $3\text{--}4\text{--}1$ trigonometric inequality, mean-value shift along horizontal segments, and
  logarithmic bound $|\zeta(1 + i t)|^{-2} \ll (\log t)^{18}$ for $t \ge 4$;
* **Global polynomial-epsilon bound**: compactness on $[-B, B]$ combined with
  $(\log |u|)^{18} \ll_\varepsilon (1 + |u|)^{2\varepsilon}$ yields
  `AutomorphicForm.exists_invNormSqZeta_le_rpow`.

## Main declarations

- `AutomorphicForm.invNormSqZeta`, `AutomorphicForm.invNormSqZeta_def`,
  `AutomorphicForm.invNormSqZeta_zero`, `AutomorphicForm.invNormSqZeta_nonneg`,
  `AutomorphicForm.invNormSqZeta_pos_of_ne_zero`, `AutomorphicForm.invNormSqZeta_neg`
- `AutomorphicForm.exists_invNormSqZeta_le_rpow`
-/

@[expose] public section

open Complex ComplexConjugate Filter Finset Topology

namespace AutomorphicForm

/-! ### Classical Reciprocal Riemann Zeta Bound on $\Re(s) = 1$ -/
section ReciprocalZeta

/-- Continuous extension of $|\zeta(1 + i u)|^{-2}$ to $\mathbb{R}$, with value $0$ at $u = 0$. -/
noncomputable def invNormSqZeta (u : ℝ) : ℝ :=
  if u = 0 then 0 else (‖riemannZeta (1 + (u : ℂ) * Complex.I)‖ ^ 2)⁻¹

/-- Unfolding formula for `AutomorphicForm.invNormSqZeta`. -/
lemma invNormSqZeta_def (u : ℝ) : invNormSqZeta u =
    if u = 0 then 0 else (‖riemannZeta (1 + (u : ℂ) * Complex.I)‖ ^ 2)⁻¹ := rfl

/-- Normalization `invNormSqZeta 0 = 0` at the pole $s = 1$. -/
@[simp, grind =]
theorem invNormSqZeta_zero : invNormSqZeta 0 = 0 := by simp [invNormSqZeta_def]

/-- Nonnegativity of `AutomorphicForm.invNormSqZeta`. -/
theorem invNormSqZeta_nonneg (u : ℝ) : 0 ≤ invNormSqZeta u := by
  rw [invNormSqZeta_def]; split_ifs <;> positivity

/-- Strict positivity of `AutomorphicForm.invNormSqZeta` at every nonzero real ordinate $u \ne 0$,
via the nonvanishing of $\zeta(1 + i u)$ on $\Re(s) = 1$. -/
theorem invNormSqZeta_pos_of_ne_zero {u : ℝ} (hu : u ≠ 0) : 0 < invNormSqZeta u := by
  rw [invNormSqZeta_def, ite_eq_right hu]
  have hnz : riemannZeta (1 + (u : ℂ) * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp)
  positivity

/-- Even symmetry `invNormSqZeta (-u) = invNormSqZeta u` via Schwarz reflection. -/
theorem invNormSqZeta_neg (u : ℝ) : invNormSqZeta (-u) = invNormSqZeta u := by
  by_cases hu : u = 0
  · simp [hu]
  · have hnu : -u ≠ 0 := neg_ne_zero.mpr hu
    rw [invNormSqZeta_def, invNormSqZeta_def, ite_eq_right hnu, ite_eq_right hu]
    have hconj : (1 : ℂ) + ((-u : ℝ) : ℂ) * Complex.I = conj (1 + (u : ℂ) * Complex.I) := by simp
    rw [hconj, riemannZeta_conj, Complex.norm_conj]

private lemma norm_riemannZeta_one_add_two_mul_I_le {σ t : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (ht : 4 ≤ t) :
    ‖riemannZeta (1 + (σ : ℂ) + 2 * (t : ℂ) * Complex.I)‖ ≤ 20 * Real.log t := by
  set N : ℕ := ⌈2 * t⌉₊
  have ht0 : 0 < t := by linarith
  have hN1 : 1 ≤ N := by
    have : (8 : ℝ) ≤ (N : ℝ) := (by linarith : (8 : ℝ) ≤ 2 * t).trans (Nat.le_ceil _)
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (N : ℝ))
  have hN_ge : 2 * t ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ 2 * t + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hlogt_ge1 : 1 ≤ Real.log t := by
    have he4 : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he4.trans ht)
  set s : ℂ := 1 + (σ : ℂ) + 2 * (t : ℂ) * Complex.I
  have hs_re : s.re = 1 + σ := by simp [s]
  have hs_im : s.im = 2 * t := by simp [s]
  have hEM := RiemannZeta.norm_riemannZeta_sub_sum_le hN1
    (show 0 < s.re by rw [hs_re]; linarith) (show s.im ≠ 0 by rw [hs_im]; linarith)
  have hsum_le : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ 3 * Real.log t := by
    have hlogN : Real.log (N : ℝ) ≤ 2 * Real.log t := by
      have h1 := Real.log_le_log (by positivity) (show (N : ℝ) ≤ t ^ 2 by nlinarith)
      rw [Real.log_pow] at h1; simpa using h1
    calc ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ((n : ℝ)⁻¹) := Finset.sum_le_sum fun n hn ↦ by
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
            Complex.neg_re, hs_re, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      _ ≤ Real.log (N : ℝ) + 1 := Nat.sum_Icc_inv_le_log_add_one hN1
      _ ≤ 3 * Real.log t := by linarith
  have hrem_le : (N : ℝ) ^ (1 - s.re) / |s.im| + ‖s‖ / s.re * (N : ℝ) ^ (-s.re) ≤ 4 := by
    rw [hs_re, hs_im, abs_of_pos (by linarith)]
    have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hr1 : (N : ℝ) ^ (1 - (1 + σ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1_r (by linarith)
    have hr2 : (N : ℝ) ^ (-(1 + σ)) ≤ (N : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1_r (by linarith)
    have hs_norm : ‖s‖ ≤ 2 + 2 * t := by
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ = (1 + σ) + 2 * t := by
            rw [hs_re, hs_im, abs_of_pos (by linarith), abs_of_pos (by linarith)]
        _ ≤ 2 + 2 * t := by linarith
    have ht1 : (N : ℝ) ^ (1 - (1 + σ)) / (2 * t) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    have ht2 : ‖s‖ / (1 + σ) * (N : ℝ) ^ (-(1 + σ)) ≤ 3 := by
      have hdiv : ‖s‖ / (1 + σ) ≤ 2 + 2 * t :=
        (div_le_iff₀ (by linarith)).mpr (by nlinarith)
      calc ‖s‖ / (1 + σ) * (N : ℝ) ^ (-(1 + σ))
          ≤ (2 + 2 * t) * (N : ℝ) ^ (-(1 : ℝ)) :=
            mul_le_mul hdiv hr2 (by positivity) (by positivity)
        _ = (2 + 2 * t) / (N : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
        _ ≤ 3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have htri := norm_le_norm_sub_add (riemannZeta s) (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s))
  linarith

private lemma riemannZeta_shift_pow4_ge {σ t : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (ht : 4 ≤ t) :
    σ ^ 3 / (160 * Real.log t) ≤
      ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 := by
  have hlogt_ge1 : 1 ≤ Real.log t := by
    have he4 : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he4.trans ht)
  have h341 : (1 : ℝ) ≤ ‖riemannZeta (1 + (σ : ℂ))‖ ^ 3 *
      ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
      ‖riemannZeta (1 + (σ : ℂ) + 2 * (t : ℂ) * Complex.I)‖ := by
    have hL := DirichletCharacter.norm_LFunction_product_ge_one
      (χ := (1 : DirichletCharacter ℂ 1)) hσ0 t
    have htriv : DirichletCharacter.LFunctionTrivChar 1 = riemannZeta := by
      ext z; rw [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    rw [htriv, one_pow 2, DirichletCharacter.LFunction_modOne_eq, norm_mul, norm_mul, norm_pow,
      norm_pow] at hL
    have heq1 : (1 : ℂ) + (σ : ℂ) + Complex.I * (t : ℂ) = 1 + (σ : ℂ) + (t : ℂ) * Complex.I := by
      ring
    have heq2 : (1 : ℂ) + (σ : ℂ) + 2 * Complex.I * (t : ℂ) =
        1 + (σ : ℂ) + 2 * (t : ℂ) * Complex.I := by ring
    rwa [heq1, heq2] at hL
  have hbd1 : ‖riemannZeta (1 + (σ : ℂ))‖ ≤ 2 / σ := by
    have h := RiemannZeta.norm_riemannZeta_le_one_add_inv (s := 1 + (σ : ℂ)) (by simp [hσ0])
    have hre : (1 + (σ : ℂ)).re - 1 = σ := by simp
    rw [hre] at h
    have h1σ : 1 ≤ 1 / σ := (one_le_div hσ0).mpr hσ1
    linarith [show 2 / σ = 1 / σ + 1 / σ by ring]
  have hbd2 := norm_riemannZeta_one_add_two_mul_I_le hσ0 hσ1 ht
  have hprod_le : ‖riemannZeta (1 + (σ : ℂ))‖ ^ 3 *
      ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
      ‖riemannZeta (1 + (σ : ℂ) + 2 * (t : ℂ) * Complex.I)‖ ≤
      (2 / σ) ^ 3 * ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
        (20 * Real.log t) := by gcongr
  have hstep := h341.trans hprod_le
  rw [div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ σ ^ 3)
  have hsimp : σ ^ 3 * ((2 / σ) ^ 3 * ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
      (20 * Real.log t)) =
      ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 * (160 * Real.log t) := by
    field_simp [hσ0.ne']; ring
  linarith

private lemma norm_riemannZeta_shift_sub_le {σ t : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (ht : 4 ≤ t) :
    ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * Complex.I) -
      riemannZeta (1 + (t : ℂ) * Complex.I)‖ ≤ 100 * (Real.log t) ^ 2 * σ := by
  let S : Set ℂ := {z : ℂ | 1 ≤ z.re ∧ z.re ≤ 2 ∧ z.im = t}
  have hS_conv : Convex ℝ S := fun x hx y hy a b ha hb hab ↦
    ⟨by simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        nlinarith [hx.1, hy.1],
     by simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        nlinarith [hx.2.1, hy.2.1],
     by simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        rw [hx.2.2, hy.2.2, ← add_mul, hab, one_mul]⟩
  have hdiff : ∀ z ∈ S, DifferentiableAt ℂ riemannZeta z := fun z hz ↦
    differentiableAt_riemannZeta fun h ↦ by subst h; have := hz.2.2; simp at this; linarith
  have hderiv : ∀ z ∈ S, ‖deriv riemannZeta z‖ ≤ 100 * (Real.log t) ^ 2 := fun z hz ↦ by
    have hz_eq : z = ((1 + (z.re - 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz.2.2]
    rw [hz_eq]
    exact RiemannZeta.norm_deriv_riemannZeta_le_of_re_ge_one
      (by linarith [hz.1]) (by linarith [hz.2.1]) ht
  have h := hS_conv.norm_image_sub_le_of_norm_deriv_le hdiff hderiv
    (show (1 : ℂ) + (t : ℂ) * Complex.I ∈ S by simp [S])
    (show (1 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I ∈ S from
      ⟨by simp; linarith, by simp; linarith, by simp⟩)
  have hnd : ‖(1 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I - (1 + (t : ℂ) * Complex.I)‖ = σ := by
    rw [show (1 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I - (1 + (t : ℂ) * Complex.I) = (σ : ℂ) by
      ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ0]
  rwa [hnd] at h

private lemma invNormSqZeta_le_log_pow_of_four_le {t : ℝ} (ht : 4 ≤ t) :
    invNormSqZeta t ≤ (16 * 160 * 100 ^ 4 : ℝ) ^ 2 * (Real.log t) ^ 18 := by
  have hlogt_ge1 : 1 ≤ Real.log t := by
    have he4 : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he4.trans ht)
  have hlog_pos : 0 < Real.log t := by linarith
  let K : ℝ := 16 * 160 * 100 ^ 4
  let σ : ℝ := 1 / (K * (Real.log t) ^ 9)
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 := (div_le_one (by positivity)).mpr <| by
    have : 1 ≤ (Real.log t) ^ 9 := one_le_pow₀ hlogt_ge1
    have : (1 : ℝ) ≤ K := by dsimp only [K]; norm_num
    nlinarith
  let M : ℝ := 100 * (Real.log t) ^ 2
  have hshift_ge : 2 * (M * σ) ≤ ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    have h4 : (2 * (M * σ)) ^ 4 ≤ ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 := by
      have hid : (2 * (M * σ)) ^ 4 = σ ^ 3 / (160 * Real.log t) := by
        dsimp only [M, σ, K]; field_simp [hlog_pos.ne']; ring
      rw [hid]; exact riemannZeta_shift_pow4_ge hσ0 hσ1 ht
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num : 4 ≠ 0)).mp h4
  have hmvt := norm_riemannZeta_shift_sub_le hσ0 hσ1 ht
  have hlow : 1 / (K * (Real.log t) ^ 9) ≤ ‖riemannZeta (1 + (t : ℂ) * Complex.I)‖ := by
    change σ ≤ ‖riemannZeta (1 + (t : ℂ) * Complex.I)‖
    have htri := norm_sub_norm_le (riemannZeta (1 + (σ : ℂ) + (t : ℂ) * Complex.I))
      (riemannZeta (1 + (t : ℂ) * Complex.I))
    have h1M : 1 ≤ M := by dsimp only [M]; nlinarith
    have hσ_le : σ ≤ M * σ := le_mul_of_one_le_left hσ0.le h1M
    linarith
  rw [invNormSqZeta_def, ite_eq_right (by linarith : t ≠ 0)]
  have hsq : (1 / (K * (Real.log t) ^ 9)) ^ 2 ≤ ‖riemannZeta (1 + (t : ℂ) * Complex.I)‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlow 2
  exact (inv_anti₀ (by positivity) hsq).trans_eq (by dsimp only [K]; field_simp [hlog_pos.ne'])

private lemma continuous_invNormSqZeta : Continuous invNormSqZeta := by
  rw [continuous_iff_continuousAt]; intro u
  by_cases hu : u = 0
  · subst hu
    have hemb : Tendsto (fun v : ℝ ↦ (1 : ℂ) + (v : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous fun v : ℝ ↦ (1 : ℂ) + (v : ℂ) * Complex.I := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with v hv
        intro h; exact hv (by simpa using congrArg Complex.im h)
    have hnorm : Tendsto (fun v : ℝ ↦ ‖((1 : ℂ) + (v : ℂ) * Complex.I - 1) *
        riemannZeta (1 + (v : ℂ) * Complex.I)‖) (𝓝[≠] 0) (𝓝 1) := by
      simpa using (riemannZeta_residue_one.comp hemb).norm
    have hprod_eq : ∀ v : ℝ, ‖((1 : ℂ) + (v : ℂ) * Complex.I - 1) *
        riemannZeta (1 + (v : ℂ) * Complex.I)‖ =
        |v| * ‖riemannZeta (1 + (v : ℂ) * Complex.I)‖ := fun v ↦ by
      rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs]
    simp_rw [hprod_eq] at hnorm
    have hsq_tend : Tendsto (fun v : ℝ ↦ v ^ 2 /
        (|v| * ‖riemannZeta (1 + (v : ℂ) * Complex.I)‖) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have hv0 : Tendsto (fun v : ℝ ↦ v ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      have hdiv := hv0.div (hnorm.pow 2) (by norm_num)
      rw [zero_div] at hdiv
      exact hdiv.congr fun _ ↦ rfl
    have hpunc : Tendsto invNormSqZeta (𝓝[≠] 0) (𝓝 0) :=
      hsq_tend.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with v hv
        have hv' : v ≠ 0 := Set.mem_compl_singleton_iff.mp hv
        rw [invNormSqZeta_def, ite_eq_right hv', mul_pow, sq_abs]
        have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv'
        field_simp [hv2]
    rw [continuousAt_iff_punctured_nhds, invNormSqZeta_zero]; exact hpunc
  · have hcont_z :
        ContinuousAt (fun v : ℝ ↦ (‖riemannZeta (1 + (v : ℂ) * Complex.I)‖ ^ 2)⁻¹) u := by
      have hs1 : (1 : ℂ) + (u : ℂ) * Complex.I ≠ 1 := fun h ↦
        hu (by simpa using congrArg Complex.im h)
      have hnz : ‖riemannZeta (1 + (u : ℂ) * Complex.I)‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by simp)))
      have hc1 : ContinuousAt (fun v : ℝ ↦ riemannZeta (1 + (v : ℂ) * Complex.I)) u :=
        (differentiableAt_riemannZeta hs1).continuousAt.comp
          (f := fun v : ℝ ↦ (1 : ℂ) + (v : ℂ) * Complex.I) (by fun_prop)
      exact (hc1.norm.pow 2).inv₀ hnz
    exact hcont_z.congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{0}ᶜ, isOpen_compl_singleton.mem_nhds hu, fun v hv ↦ by
        have hv' : v ≠ 0 := Set.mem_compl_singleton_iff.mp hv
        rw [invNormSqZeta_def, ite_eq_right hv']⟩)

/-- Classical Titchmarsh reciprocal Riemann zeta bound: for every $\varepsilon > 0$ there exists
$C > 0$ such that `invNormSqZeta u ≤ C * (1 + |u|) ^ (2 * ε)` for all $u \in \mathbb{R}$. -/
theorem exists_invNormSqZeta_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, invNormSqZeta u ≤ C * (1 + |u|) ^ (2 * ε) := by
  have hlit :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 2 * ε / 18 by positivity)).bound zero_lt_one
  rw [Filter.eventually_atTop] at hlit; obtain ⟨T₀, hT₀⟩ := hlit
  let B : ℝ := max 4 T₀
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := invNormSqZeta) (s := Set.Icc (-B) B) continuous_invNormSqZeta.continuousOn
  let C₁ : ℝ := (16 * 160 * 100 ^ 4 : ℝ) ^ 2
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨max M₁ C₁ + 1, by linarith [le_max_right M₁ C₁], fun u ↦ ?_⟩
  have h1u : (1 : ℝ) ≤ 1 + |u| := by linarith [abs_nonneg u]
  have hrpow_ge1 : (1 : ℝ) ≤ (1 + |u|) ^ (2 * ε) := Real.one_le_rpow h1u (by positivity)
  by_cases huB : |u| ≤ B
  · have hb : invNormSqZeta u ≤ M₁ := (le_abs_self _).trans (hM₁ u (abs_le.mp huB))
    calc invNormSqZeta u ≤ max M₁ C₁ + 1 := hb.trans (by linarith [le_max_left M₁ C₁])
      _ = (max M₁ C₁ + 1) * 1 := (mul_one _).symm
      _ ≤ (max M₁ C₁ + 1) * (1 + |u|) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_left hrpow_ge1 (by linarith [le_max_right M₁ C₁])
  · push Not at huB
    have hu4 : 4 ≤ |u| := (le_max_left 4 T₀).trans huB.le
    have huT : T₀ ≤ |u| := (le_max_right 4 T₀).trans huB.le
    have hlog_pos : 0 < Real.log |u| := Real.log_pos (by linarith)
    have hlog_rpow : Real.log |u| ≤ |u| ^ (2 * ε / 18) := by
      have h := hT₀ |u| huT
      rwa [Real.norm_of_nonneg hlog_pos.le,
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _), one_mul] at h
    have hpow18 : (Real.log |u|) ^ 18 ≤ (1 + |u|) ^ (2 * ε) := by
      calc (Real.log |u|) ^ 18 ≤ (|u| ^ (2 * ε / 18)) ^ 18 :=
            pow_le_pow_left₀ hlog_pos.le hlog_rpow 18
        _ = |u| ^ (2 * ε) := by
            rw [← Real.rpow_natCast (|u| ^ _), ← Real.rpow_mul (abs_nonneg u)]; congr 1; ring
        _ ≤ (1 + |u|) ^ (2 * ε) := Real.rpow_le_rpow (abs_nonneg u) (by linarith) (by positivity)
    have hsym : invNormSqZeta u = invNormSqZeta |u| := by
      rcases le_or_gt 0 u with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, invNormSqZeta_neg]
    rw [hsym]
    calc invNormSqZeta |u| ≤ C₁ * (Real.log |u|) ^ 18 := invNormSqZeta_le_log_pow_of_four_le hu4
      _ ≤ C₁ * (1 + |u|) ^ (2 * ε) := mul_le_mul_of_nonneg_left hpow18 hC₁.le
      _ ≤ (max M₁ C₁ + 1) * (1 + |u|) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_right M₁ C₁]) (by positivity)

end ReciprocalZeta

end AutomorphicForm
