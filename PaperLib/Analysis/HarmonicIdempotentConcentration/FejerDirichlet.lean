module

public import PaperLib.Analysis.HarmonicIdempotentConcentration.TaylorIdempotent

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Unconditional Peaking of Taylor Dirichlet Kernels and Fejér Polynomials

This module establishes self-contained unconditional local $L^p$ and $L^1$ concentration on
`UnitAddCircle` ($\mathbb{T} = \mathbb{R}/\mathbb{Z}$) for Taylor Dirichlet kernels and positive
definite Fejér trigonometric polynomials, together with sharp two-sided logarithmic $L^1$ growth
bounds for Taylor Dirichlet kernels:
1. **Taylor Dirichlet kernels** (`AddCircle.taylorDirichlet`, `AddCircle.norm_taylorDirichlet_le`,
   `AddCircle.exists_atTop_taylorDirichlet_peaking_zero`): one-sided Dirichlet idempotents
   $D_n = T_{\{0, \dots, n - 1\}}$, the circle-norm Jordan bound
   $\|D_n(u)\| \le (2\|u\|)^{-1}$ for $u \neq 0$, and uniform-tail $(1 - \varepsilon)$
   $L^p([0, 1])$ concentration ($p > 1$) on arbitrary high-density measurable subsets of
   $[-\delta, \delta]$.
2. **Fejér trigonometric polynomials** (`AddCircle.torusFejerPoly`,
   `AddCircle.natCast_mul_torusFejerPoly_eq_norm_taylorDirichlet_sq`,
   `AddCircle.isFourierMajorant_self_torusFejerPoly`,
   `AddCircle.intervalIntegral_norm_torusFejerPoly_eq_one`,
   `AddCircle.exists_torusFejerPoly_peaking_zero_and_half`): the algebraic identity
   $N \Phi_N(u) = \|D_N(u)\|^2$, Fourier self-majorancy, unit $L^1([0, 1])$ normalization, and
   simultaneous $(1 - \varepsilon)$ $L^1([0, 1])$ peaking around $0$ and (after half-period
   translation) around $1 / 2$.
3. **Dirichlet-kernel $L^1$ bounds and sharpness**
   (`AddCircle.two_div_pi_sq_mul_harmonic_le_integral_norm_taylorDirichlet`,
   `AddCircle.two_div_pi_sq_mul_log_le_integral_norm_taylorDirichlet`,
   `AddCircle.integral_norm_taylorDirichlet_le_one_add_log`,
   `AddCircle.not_exists_rpow_lower_bound_taylorDirichlet`,
   `AddCircle.integral_norm_taylorDirichlet_le_sqrt`): harmonic and logarithmic $L^1$ lower
   bounds, the matching $1 + \log n$ upper bound, refutation of any positive power-law $L^1$
   lower bound, and the Parseval/Cauchy–Schwarz $\sqrt{n}$ upper bound.

## Main declarations

- `AddCircle.taylorDirichlet`, `AddCircle.norm_taylorDirichlet_le`,
  `AddCircle.norm_taylorDirichlet_coe_le`,
  `AddCircle.exists_atTop_taylorDirichlet_peaking_zero`,
  `AddCircle.exists_taylorDirichlet_peaking_zero`: Taylor Dirichlet kernels, circle-norm Jordan
  bound, and unconditional $L^p$ ($p > 1$) peaking at $0$.
- `AddCircle.torusFejerPoly`,
  `AddCircle.natCast_mul_torusFejerPoly_eq_norm_taylorDirichlet_sq`,
  `AddCircle.isFourierMajorant_self_torusFejerPoly`,
  `AddCircle.intervalIntegral_norm_torusFejerPoly_eq_one`,
  `AddCircle.exists_torusFejerPoly_peaking_zero_and_half`,
  `AddCircle.exists_torusFejerPoly_peaking_zero`,
  `AddCircle.exists_modulatedFejerPoly_peaking_half`: Fejér trigonometric polynomials on
  `UnitAddCircle`, Dirichlet-square identity, and unconditional $L^1$ peaking at $0$ and $1 / 2$.
- `AddCircle.two_div_pi_sq_mul_harmonic_le_integral_norm_taylorDirichlet`,
  `AddCircle.two_div_pi_sq_mul_log_le_integral_norm_taylorDirichlet`,
  `AddCircle.integral_norm_taylorDirichlet_le_one_add_log`,
  `AddCircle.not_exists_rpow_lower_bound_taylorDirichlet`,
  `AddCircle.integral_norm_taylorDirichlet_le_sqrt`: harmonic and logarithmic $L^1$ lower bounds,
  matching $1 + \log n$ upper bound, power-law sharpness refutation, and $\sqrt{n}$ Parseval
  upper bound for `AddCircle.taylorDirichlet`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace AddCircle

section FejerAndDirichletPeaking

private lemma intervalIntegral_neg_half_half_eq_zero_one {g : UnitAddCircle → ℝ} :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2), g (x : UnitAddCircle)) =
      ∫ x in (0 : ℝ)..1, g (x : UnitAddCircle) := by
  have hper : Function.Periodic (fun x : ℝ ↦ g (x : UnitAddCircle)) 1 := fun x ↦ by
    dsimp only
    rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  have hs := hper.intervalIntegral_add_eq (-1 / 2) 0
  have ha : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
  rw [ha, zero_add] at hs
  exact hs

private lemma measureReal_Icc_sdiff_lt {α δ η : ℝ} (hδ : 0 < δ) {E : Set ℝ}
    (hE : MeasurableSet E)
    (hmeas : ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ Set.Icc (α - δ) (α + δ))) :
    volume.real (Set.Icc (α - δ) (α + δ) \ (E ∩ Set.Icc (α - δ) (α + δ))) < 2 * η * δ := by
  have hIcc_fin : volume (Set.Icc (α - δ) (α + δ)) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hinter_fin : volume (E ∩ Set.Icc (α - δ) (α + δ)) ≠ ⊤ :=
    ne_top_of_le_ne_top hIcc_fin (measure_mono Set.inter_subset_right)
  have hsub : E ∩ Set.Icc (α - δ) (α + δ) ⊆ Set.Icc (α - δ) (α + δ) := Set.inter_subset_right
  have hsdiff := measureReal_sdiff hsub (hE.inter measurableSet_Icc) hIcc_fin
  have hIcc_real : volume.real (Set.Icc (α - δ) (α + δ)) = 2 * δ := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hinter_gt : 2 * (1 - η) * δ < volume.real (E ∩ Set.Icc (α - δ) (α + δ)) := by
    rw [Measure.real]
    rcases le_or_gt 0 (2 * (1 - η) * δ) with hnn | hneg
    · exact (ENNReal.ofReal_lt_iff_lt_toReal hnn hinter_fin).mp hmeas
    · exact lt_of_lt_of_le hneg ENNReal.toReal_nonneg
  linarith

private lemma intervalIntegral_neg_half_half_sub_le_Icc {g : ℝ → ℝ} (hg : Continuous g)
    {δ C : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hoff : ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 / 2 → g x ≤ C) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2), g x) - 2 * (1 / 2 - δ) * C ≤
      ∫ x in Set.Icc (-δ) δ, g x := by
  have hsplit : (∫ x in (-1 / 2 : ℝ)..(1 / 2), g x) =
      (∫ x in (-1 / 2 : ℝ)..(-δ), g x) + (∫ x in Set.Icc (-δ) δ, g x) +
        ∫ x in δ..(1 / 2), g x := by
    have hmid : (∫ x in (-δ)..δ, g x) = ∫ x in Set.Icc (-δ) δ, g x := by
      rw [intervalIntegral.integral_of_le (by linarith),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    rw [← hmid, intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hleft : (∫ x in (-1 / 2 : ℝ)..(-δ), g x) ≤ (1 / 2 - δ) * C := by
    calc ∫ x in (-1 / 2 : ℝ)..(-δ), g x
      _ ≤ ∫ _x in (-1 / 2 : ℝ)..(-δ), C :=
          intervalIntegral.integral_mono_on (by linarith) (hg.intervalIntegrable _ _)
            intervalIntegrable_const fun x hx ↦
            hoff x (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2])
              (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.1])
      _ = (1 / 2 - δ) * C := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hright : (∫ x in δ..(1 / 2), g x) ≤ (1 / 2 - δ) * C := by
    calc ∫ x in δ..(1 / 2), g x
      _ ≤ ∫ _x in δ..(1 / 2), C :=
          intervalIntegral.integral_mono_on (by linarith) (hg.intervalIntegrable _ _)
            intervalIntegrable_const fun x hx ↦
            hoff x (by rw [abs_of_pos (by linarith [hx.1])]; exact hx.1)
              (by rw [abs_of_pos (by linarith [hx.1])]; exact hx.2)
      _ = (1 / 2 - δ) * C := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have htwo : 2 * (1 / 2 - δ) * C = (1 / 2 - δ) * C + (1 / 2 - δ) * C := by ring
  linarith

private lemma setIntegral_Icc_neg_sub_le_inter {g : ℝ → ℝ} (hg : Continuous g)
    {M δ η : ℝ} (hM : 0 ≤ M) (hg_le : ∀ x, g x ≤ M) (hδ0 : 0 < δ)
    {E : Set ℝ} (hE : MeasurableSet E)
    (hmeas : ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ Set.Icc (-δ) δ)) :
    (∫ x in Set.Icc (-δ) δ, g x) - (2 * η * δ) * M ≤
      ∫ x in E ∩ Set.Icc (-δ) δ, g x := by
  have hsdiff_lt := measureReal_Icc_sdiff_lt (α := 0) hδ0 hE (by simpa using hmeas)
  simp only [zero_sub, zero_add] at hsdiff_lt
  have hunion : (E ∩ Set.Icc (-δ) δ) ∪ (Set.Icc (-δ) δ \ (E ∩ Set.Icc (-δ) δ)) =
      Set.Icc (-δ) δ := Set.union_sdiff_cancel Set.inter_subset_right
  have hdisj : Disjoint (E ∩ Set.Icc (-δ) δ) (Set.Icc (-δ) δ \ (E ∩ Set.Icc (-δ) δ)) :=
    disjoint_sdiff_self_right
  have hsum := setIntegral_union (μ := volume) (f := g) hdisj
    (measurableSet_Icc.diff (hE.inter measurableSet_Icc))
    (hg.integrableOn_Icc.mono_set Set.inter_subset_right)
    (hg.integrableOn_Icc.mono_set Set.sdiff_subset)
  rw [hunion] at hsum
  have hrem_le : (∫ x in Set.Icc (-δ) δ \ (E ∩ Set.Icc (-δ) δ), g x) ≤ (2 * η * δ) * M := by
    calc ∫ x in Set.Icc (-δ) δ \ (E ∩ Set.Icc (-δ) δ), g x
      _ ≤ ∫ _x in Set.Icc (-δ) δ \ (E ∩ Set.Icc (-δ) δ), M :=
          setIntegral_mono_on (hg.integrableOn_Icc.mono_set Set.sdiff_subset)
            (continuous_const.integrableOn_Icc.mono_set Set.sdiff_subset)
            (measurableSet_Icc.diff (hE.inter measurableSet_Icc)) fun x _ ↦ hg_le x
      _ = volume.real (Set.Icc (-δ) δ \ (E ∩ Set.Icc (-δ) δ)) * M := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ (2 * η * δ) * M := mul_le_mul_of_nonneg_right hsdiff_lt.le hM
  linarith

private lemma setIntegral_inter_Icc_neg_ge_of_offDiag_of_le {g : ℝ → ℝ} (hg : Continuous g)
    {C M δ η : ℝ} (hM : 0 ≤ M) (hg_le : ∀ x, g x ≤ M)
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hoff : ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 / 2 → g x ≤ C)
    {E : Set ℝ} (hE : MeasurableSet E)
    (hmeas : ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ Set.Icc (-δ) δ)) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2), g x) - 2 * (1 / 2 - δ) * C - (2 * η * δ) * M ≤
      ∫ x in E ∩ Set.Icc (-δ) δ, g x := by
  have h1 := intervalIntegral_neg_half_half_sub_le_Icc hg hδ0 hδ2 hoff
  have h2 := setIntegral_Icc_neg_sub_le_inter hg hM hg_le hδ0 hE hmeas
  linarith

private lemma norm_coe_ge_of_abs_ge_of_abs_le_half {δ x : ℝ} (hx1 : δ ≤ |x|)
    (hx2 : |x| ≤ 1 / 2) : δ ≤ ‖(x : UnitAddCircle)‖ := by
  have hnorm : ‖(x : UnitAddCircle)‖ = |x| :=
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hx2)
  linarith

/-- The one-sided *Taylor Dirichlet kernel* $D_n(u) = \sum_{h = 0}^{n - 1} e_h(u)$ on
`UnitAddCircle`, defined as `AddCircle.taylorIdempotent (Finset.range n)`. -/
noncomputable def taylorDirichlet (n : ℕ) : UnitAddCircle → ℂ :=
  taylorIdempotent (Finset.range n)

/-- Pointwise evaluation of `AddCircle.taylorDirichlet` via `AddCircle.taylorIdempotent`. -/
@[simp, grind =]
lemma taylorDirichlet_apply (n : ℕ) (u : UnitAddCircle) :
    taylorDirichlet n u = taylorIdempotent (Finset.range n) u :=
  rfl

/-- Explicit function definition of `AddCircle.taylorDirichlet`. -/
lemma taylorDirichlet_def (n : ℕ) :
    taylorDirichlet n = taylorIdempotent (Finset.range n) :=
  rfl

/-- At $n = 0$, `AddCircle.taylorDirichlet` is identically zero. -/
@[simp]
theorem taylorDirichlet_zero : taylorDirichlet 0 = 0 := by
  rw [taylorDirichlet_def, Finset.range_zero, taylorIdempotent_empty_eq]

/-- Continuity of `AddCircle.taylorDirichlet` on `UnitAddCircle`. -/
@[fun_prop]
theorem continuous_taylorDirichlet (n : ℕ) : Continuous (taylorDirichlet n) := by
  rw [taylorDirichlet_def]
  exact continuous_taylorIdempotent (Finset.range n)

private lemma fourier_one_sub_one_mul_taylorDirichlet (n : ℕ) (u : UnitAddCircle) :
    (fourier 1 u - 1) * taylorDirichlet n u = fourier (n : ℤ) u - 1 := by
  induction n with
  | zero =>
    rw [taylorDirichlet_apply, Finset.range_zero, taylorIdempotent_empty, mul_zero,
      Nat.cast_zero, fourier_zero, sub_self]
  | succ m ih =>
    rw [taylorDirichlet_apply, taylorIdempotent_apply] at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih]
    have hm1 : fourier 1 u * fourier (m : ℤ) u = fourier ((m + 1 : ℕ) : ℤ) u := by
      rw [← fourier_add]
      exact congr_arg (fun z : ℤ ↦ fourier z u) (by omega)
    linear_combination hm1

private lemma abs_sin_mul_norm_taylorDirichlet_coe (n : ℕ) (t : ℝ) :
    |Real.sin (Real.pi * t)| * ‖taylorDirichlet n (t : UnitAddCircle)‖ =
      |Real.sin (Real.pi * (n : ℝ) * t)| := by
  have hnorm_sub : ∀ k : ℤ, ‖fourier k (t : UnitAddCircle) - 1‖ =
      2 * |Real.sin (Real.pi * (k : ℝ) * t)| := fun k ↦ by
    rw [fourier_coe_apply]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ) / ((1 : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) := by push_cast; ring
    have hdiv : (2 * Real.pi * (k : ℝ) * t) / 2 = Real.pi * (k : ℝ) * t := by ring
    rw [harg, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, hdiv, abs_mul,
      abs_of_pos zero_lt_two]
  have hprod := congr_arg norm (fourier_one_sub_one_mul_taylorDirichlet n (t : UnitAddCircle))
  rw [norm_mul, hnorm_sub 1, hnorm_sub n, Int.cast_one, mul_one, Int.cast_natCast] at hprod
  linarith

/-- **Circle-norm Jordan bound for `AddCircle.taylorDirichlet`**: for every $n \in \mathbb{N}$ and
every nonzero $u \in \mathrm{UnitAddCircle}$, $\|D_n(u)\| \le (2 \|u\|)^{-1}$. -/
theorem norm_taylorDirichlet_le (n : ℕ) {u : UnitAddCircle} (hu : u ≠ 0) :
    ‖taylorDirichlet n u‖ ≤ (2 * ‖u‖)⁻¹ := by
  rcases QuotientAddGroup.mk_surjective u with ⟨x, rfl⟩
  set t : ℝ := x - round x
  have ht_coe : (t : UnitAddCircle) = (x : UnitAddCircle) := by
    dsimp only [t]
    rw [QuotientAddGroup.mk_sub]
    have hround : (((round x : ℤ) : ℝ) : UnitAddCircle) = 0 := by simp
    rw [hround, sub_zero]
  have ht_abs : |t| = ‖(x : UnitAddCircle)‖ := by
    have heq := AddCircle.norm_eq (1 : ℝ) (x := x)
    simpa [t] using heq.symm
  have hu_pos : 0 < ‖(x : UnitAddCircle)‖ := norm_pos_iff.mpr hu
  have ht_le : |t| ≤ 1 / 2 := by
    rw [ht_abs]
    simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := (x : UnitAddCircle)) one_ne_zero
  have hpi_le : |Real.pi * t| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hjordan : 2 * ‖(x : UnitAddCircle)‖ ≤ |Real.sin (Real.pi * t)| := by
    have hj := Real.mul_abs_le_abs_sin hpi_le
    rw [abs_mul, abs_of_pos Real.pi_pos, ht_abs] at hj
    have hcancel : 2 / Real.pi * (Real.pi * ‖(x : UnitAddCircle)‖) =
        2 * ‖(x : UnitAddCircle)‖ := by
      field_simp [Real.pi_ne_zero]
    linarith
  have hprod := abs_sin_mul_norm_taylorDirichlet_coe n t
  rw [ht_coe] at hprod
  have hmul_le : (2 * ‖(x : UnitAddCircle)‖) * ‖taylorDirichlet n (x : UnitAddCircle)‖ ≤ 1 := by
    calc (2 * ‖(x : UnitAddCircle)‖) * ‖taylorDirichlet n (x : UnitAddCircle)‖
      _ ≤ |Real.sin (Real.pi * t)| * ‖taylorDirichlet n (x : UnitAddCircle)‖ :=
          mul_le_mul_of_nonneg_right hjordan (norm_nonneg _)
      _ = |Real.sin (Real.pi * (n : ℝ) * t)| := hprod
      _ ≤ 1 := Real.abs_sin_le_one _
  rw [← one_div, le_div_iff₀' (by positivity : 0 < 2 * ‖(x : UnitAddCircle)‖)]
  exact hmul_le

/-- Real-quotient specialization of `AddCircle.norm_taylorDirichlet_le`: whenever
$(x : \mathrm{UnitAddCircle}) \neq 0$,
$\|D_n(\bar{x})\| \le (2 \|\bar{x}\|)^{-1}$. -/
theorem norm_taylorDirichlet_coe_le (n : ℕ) {x : ℝ} (hx : (x : UnitAddCircle) ≠ 0) :
    ‖taylorDirichlet n (x : UnitAddCircle)‖ ≤ (2 * ‖(x : UnitAddCircle)‖)⁻¹ :=
  norm_taylorDirichlet_le n hx

private lemma norm_taylorDirichlet_coe_le_on_offDiag (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    {x : ℝ} (hx1 : δ ≤ |x|) (hx2 : |x| ≤ 1 / 2) :
    ‖taylorDirichlet n (x : UnitAddCircle)‖ ≤ (2 * δ)⁻¹ := by
  have hnorm_ge := norm_coe_ge_of_abs_ge_of_abs_le_half hx1 hx2
  have hx_ne : (x : UnitAddCircle) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  exact (norm_taylorDirichlet_le n hx_ne).trans
    (inv_anti₀ (by positivity) (by linarith))

private lemma core_integral_taylorDirichlet_ge {p : ℝ} (hp0 : 0 ≤ p) {n : ℕ} (hn1 : 1 ≤ n) :
    (1 / (6 * (2 : ℝ) ^ p)) * (n : ℝ) ^ (p - 1) ≤
      ∫ x in (0 : ℝ)..1, ‖taylorDirichlet n (x : UnitAddCircle)‖ ^ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  let g : ℝ → ℝ := fun x ↦ ‖taylorDirichlet n (x : UnitAddCircle)‖ ^ p
  have hg_cont : Continuous g :=
    (((continuous_taylorDirichlet n).comp (AddCircle.continuous_mk' 1)).norm).rpow_const
      fun _ ↦ Or.inr hp0
  set r : ℝ := 1 / (6 * (n : ℝ))
  have hr_pos : 0 < r := by positivity
  have hr_le_one : r ≤ 1 := by
    dsimp only [r]
    rw [div_le_one (by positivity)]
    linarith
  have hcore_lb : ∀ x ∈ Set.Icc (0 : ℝ) r, ((n : ℝ) / 2) ^ p ≤ g x := by
    rintro x ⟨hx0, hx_ub⟩
    have hre_ge : (n : ℝ) / 2 ≤ (taylorDirichlet n (x : UnitAddCircle)).re := by
      rw [taylorDirichlet_apply, taylorIdempotent_apply, Complex.re_sum]
      have hterm : ∀ h ∈ Finset.range n,
          (1 / 2 : ℝ) ≤ (fourier (h : ℤ) (x : UnitAddCircle)).re := fun h hh ↦ by
        rw [fourier_coe_apply]
        have harg : 2 * (Real.pi : ℂ) * Complex.I * ((h : ℤ) : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) =
            ((2 * Real.pi * (h : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_ofReal_mul_I, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
          Complex.I_im, mul_one, sub_zero, add_zero]
        have hh_le : (h : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.mem_range.mp hh).le
        have hangle_nn : 0 ≤ 2 * Real.pi * (h : ℝ) * x := by positivity
        have hangle_ub : 2 * Real.pi * (h : ℝ) * x ≤ Real.pi / 3 := by
          have hxr : (h : ℝ) * x ≤ (n : ℝ) * r := mul_le_mul hh_le hx_ub hx0 hn_pos.le
          have hnr : (n : ℝ) * r = 1 / 6 := by dsimp only [r]; field_simp [hn_pos.ne']
          nlinarith [Real.pi_pos]
        calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
          _ ≤ Real.cos (2 * Real.pi * (h : ℝ) * x) :=
              Real.cos_le_cos_of_nonneg_of_le_pi hangle_nn (by linarith [Real.pi_pos]) hangle_ub
      calc (n : ℝ) / 2 = ∑ _h ∈ Finset.range n, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ ∑ h ∈ Finset.range n, (fourier (h : ℤ) (x : UnitAddCircle)).re :=
            Finset.sum_le_sum hterm
    have hnorm_ge : (n : ℝ) / 2 ≤ ‖taylorDirichlet n (x : UnitAddCircle)‖ :=
      hre_ge.trans (Complex.re_le_norm _)
    exact Real.rpow_le_rpow (by positivity) hnorm_ge hp0
  have hsplit : (∫ x in (0 : ℝ)..1, g x) =
      (∫ x in (0 : ℝ)..r, g x) + ∫ x in r..1, g x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 r) (hg_cont.intervalIntegrable r 1)).symm
  have htail_nn : 0 ≤ ∫ x in r..1, g x :=
    intervalIntegral.integral_nonneg hr_le_one fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hcore_int : (1 / (6 * (2 : ℝ) ^ p)) * (n : ℝ) ^ (p - 1) ≤ ∫ x in (0 : ℝ)..r, g x := by
    calc (1 / (6 * (2 : ℝ) ^ p)) * (n : ℝ) ^ (p - 1)
      _ = r * ((n : ℝ) / 2) ^ p := by
          dsimp only [r]
          rw [Real.div_rpow hn_pos.le zero_le_two, Real.rpow_sub hn_pos, Real.rpow_one]
          field_simp [hn_pos.ne']
      _ = ∫ _x in (0 : ℝ)..r, ((n : ℝ) / 2) ^ p := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ ∫ x in (0 : ℝ)..r, g x :=
          intervalIntegral.integral_mono_on hr_pos.le intervalIntegrable_const
            (hg_cont.intervalIntegrable 0 r) hcore_lb
  change _ ≤ ∫ x in (0 : ℝ)..1, g x
  linarith [hsplit, htail_nn, hcore_int]

/-- **Uniform-tail unconditional $L^p$ peaking of `AddCircle.taylorDirichlet` at $0$ for $p > 1$**:
for every $p > 1$, $\varepsilon > 0$, and $0 < \delta < 1 / 2$, there exists $n_0 \ge 1$ such that
for every $n \ge n_0$ there exists $\eta > 0$ for which every Lebesgue measurable set
$E \subseteq \mathbb{R}$ satisfying $|E \cap [-\delta, \delta]| > 2 (1 - \eta) \delta$ obeys
$\int_{E \cap [-\delta, \delta]} \|D_n(\bar{x})\|^p\,dx >
(1 - \varepsilon) \int_0^1 \|D_n(\bar{x})\|^p\,dx$. -/
theorem exists_atTop_taylorDirichlet_peaking_zero {p ε δ : ℝ} (hp : 1 < p) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ ⦃n : ℕ⦄, n₀ ≤ n →
        ∃ η > 0, ∀ ⦃E : Set ℝ⦄, MeasurableSet E →
          ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ Set.Icc (-δ) δ) →
          (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorDirichlet n (x : UnitAddCircle)‖ ^ p) <
            ∫ x in E ∩ Set.Icc (-δ) δ, ‖taylorDirichlet n (x : UnitAddCircle)‖ ^ p := by
  let c₀ : ℝ := 1 / (6 * (2 : ℝ) ^ p)
  have hc₀_pos : 0 < c₀ := by positivity
  let B : ℝ := 2 * ((2 * δ)⁻¹) ^ p
  have hB_pos : 0 < B := by positivity
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(p - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(p - 1)) < ε * c₀ / (2 * B) :=
    htend.eventually (gt_mem_nhds (by positivity))
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp hev
  let n₀ : ℕ := max 1 n₁
  refine ⟨n₀, le_max_left 1 n₁, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 n₁).trans hn
  have hn_decay : (n : ℝ) ^ (-(p - 1)) < ε * c₀ / (2 * B) :=
    hn₁ n ((le_max_right 1 n₁).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hp0 : 0 ≤ p := by linarith
  let η : ℝ := ε * c₀ / (4 * δ * (n : ℝ))
  refine ⟨η, by positivity, fun E hE hmeas ↦ ?_⟩
  let g : ℝ → ℝ := fun x ↦ ‖taylorDirichlet n (x : UnitAddCircle)‖ ^ p
  have hg_cont : Continuous g :=
    (((continuous_taylorDirichlet n).comp (AddCircle.continuous_mk' 1)).norm).rpow_const
      fun _ ↦ Or.inr hp0
  have hg_le : ∀ x, g x ≤ (n : ℝ) ^ p := fun x ↦ by
    dsimp only [g]
    rw [taylorDirichlet_apply]
    calc ‖taylorIdempotent (Finset.range n) (x : UnitAddCircle)‖ ^ p
      _ ≤ ((Finset.range n).card : ℝ) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_taylorIdempotent_le_card _ _) hp0
      _ = (n : ℝ) ^ p := by rw [Finset.card_range]
  have hint_shift : (∫ x in (0 : ℝ)..1, g x) = ∫ x in (-1 / 2 : ℝ)..(1 / 2), g x :=
    (intervalIntegral_neg_half_half_eq_zero_one
      (g := fun u : UnitAddCircle ↦ ‖taylorDirichlet n u‖ ^ p)).symm
  have hoff_rpow : ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 / 2 → g x ≤ ((2 * δ)⁻¹) ^ p :=
    fun x hx1 hx2 ↦ Real.rpow_le_rpow (norm_nonneg _)
      (norm_taylorDirichlet_coe_le_on_offDiag n hδ0 hx1 hx2) hp0
  have hloc := setIntegral_inter_Icc_neg_ge_of_offDiag_of_le hg_cont (by positivity) hg_le
    hδ0 hδ2.le hoff_rpow hE hmeas
  have htails_le : 2 * (1 / 2 - δ) * ((2 * δ)⁻¹) ^ p ≤ B :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hcore_lb : c₀ * (n : ℝ) ^ (p - 1) ≤ ∫ x in (0 : ℝ)..1, g x :=
    core_integral_taylorDirichlet_ge hp0 hn1
  have hB_lt : B < (ε / 2) * ∫ x in (0 : ℝ)..1, g x := by
    have h1 : B < (ε / 2) * (c₀ * (n : ℝ) ^ (p - 1)) := by
      have hneg := (lt_div_iff₀ (by positivity : 0 < 2 * B)).mp hn_decay
      have hpow : (n : ℝ) ^ (-(p - 1)) * (n : ℝ) ^ (p - 1) = 1 := by
        rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
      have hmul := mul_lt_mul_of_pos_right hneg (Real.rpow_pos_of_pos hn_pos (p - 1))
      have hmul' : 2 * B < ε * c₀ * (n : ℝ) ^ (p - 1) := by
        calc 2 * B = 2 * B * ((n : ℝ) ^ (-(p - 1)) * (n : ℝ) ^ (p - 1)) := by rw [hpow, mul_one]
          _ = ((n : ℝ) ^ (-(p - 1)) * (2 * B)) * (n : ℝ) ^ (p - 1) := by ring
          _ < (ε * c₀) * (n : ℝ) ^ (p - 1) := hmul
      linarith
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hcore_lb (by positivity))
  have hrem_le : (2 * η * δ) * (n : ℝ) ^ p ≤ (ε / 2) * ∫ x in (0 : ℝ)..1, g x := by
    have hstep : (2 * η * δ) * (n : ℝ) ^ p = (ε / 2) * (c₀ * (n : ℝ) ^ (p - 1)) := by
      dsimp only [η]
      rw [Real.rpow_sub hn_pos, Real.rpow_one]
      have hne : (4 * δ * (n : ℝ)) ≠ 0 := by positivity
      field_simp [hne, hn_pos.ne']
      norm_num
    exact hstep.le.trans (mul_le_mul_of_nonneg_left hcore_lb (by positivity))
  change (1 - ε) * (∫ x in (0 : ℝ)..1, g x) < ∫ x in E ∩ Set.Icc (-δ) δ, g x
  have hexpand : (1 - ε) * (∫ x in (0 : ℝ)..1, g x) =
      (∫ x in (0 : ℝ)..1, g x) - (ε / 2) * (∫ x in (0 : ℝ)..1, g x) -
        (ε / 2) * ∫ x in (0 : ℝ)..1, g x := by ring
  linarith [hint_shift, hloc, htails_le, hB_lt, hrem_le, hexpand]

/-- **Single-witness $L^p$ peaking of `AddCircle.taylorDirichlet` at $0$ for $p > 1$**: immediate
corollary of `AddCircle.exists_atTop_taylorDirichlet_peaking_zero`. -/
theorem exists_taylorDirichlet_peaking_zero {p ε δ : ℝ} (hp : 1 < p) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ η > 0,
      ∀ ⦃E : Set ℝ⦄, MeasurableSet E →
        ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ Set.Icc (-δ) δ) →
        (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorDirichlet n (x : UnitAddCircle)‖ ^ p) <
          ∫ x in E ∩ Set.Icc (-δ) δ, ‖taylorDirichlet n (x : UnitAddCircle)‖ ^ p := by
  obtain ⟨n₀, hn₀, htail⟩ := exists_atTop_taylorDirichlet_peaking_zero hp hε hδ0 hδ2
  exact ⟨n₀, hn₀, htail le_rfl⟩

/-- The normalized *Fejér trigonometric polynomial*
$\Phi_N(u) = \sum_{k = -(N - 1)}^{N - 1} \left(1 - \frac{|k|}{N}\right) e_k(u)$ on
`UnitAddCircle` of order $N \in \mathbb{N}$ (with $\Phi_0 = 0$). -/
noncomputable def torusFejerPoly (N : ℕ) (u : UnitAddCircle) : ℂ :=
  ∑ k ∈ Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1),
    ((1 - (|k| : ℝ) / (N : ℝ) : ℝ) : ℂ) * fourier k u

/-- Pointwise evaluation formula for `AddCircle.torusFejerPoly`. -/
@[simp, grind =]
lemma torusFejerPoly_apply (N : ℕ) (u : UnitAddCircle) :
    torusFejerPoly N u =
      ∑ k ∈ Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1),
        ((1 - (|k| : ℝ) / (N : ℝ) : ℝ) : ℂ) * fourier k u :=
  rfl

/-- Explicit function definition of `AddCircle.torusFejerPoly`. -/
lemma torusFejerPoly_def (N : ℕ) :
    torusFejerPoly N = fun u ↦
      ∑ k ∈ Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1),
        ((1 - (|k| : ℝ) / (N : ℝ) : ℝ) : ℂ) * fourier k u :=
  rfl

/-- At $N = 0$, `AddCircle.torusFejerPoly` is identically zero. -/
@[simp]
theorem torusFejerPoly_zero : torusFejerPoly 0 = 0 := by
  ext u
  simp [torusFejerPoly_apply]

/-- Continuity of `AddCircle.torusFejerPoly` on `UnitAddCircle`. -/
@[fun_prop]
theorem continuous_torusFejerPoly (N : ℕ) : Continuous (torusFejerPoly N) := by
  rw [torusFejerPoly_def]
  fun_prop

/-- **Algebraic Fejér–Dirichlet identity on `UnitAddCircle`**: for every $N \in \mathbb{N}$ and
$u \in \mathrm{UnitAddCircle}$, $N \Phi_N(u) = \|D_N(u)\|^2$. -/
theorem natCast_mul_torusFejerPoly_eq_norm_taylorDirichlet_sq (N : ℕ) (u : UnitAddCircle) :
    (N : ℂ) * torusFejerPoly N u = ((‖taylorDirichlet N u‖ ^ 2 : ℝ) : ℂ) := by
  have hlhs : ∀ M : ℕ, (M : ℂ) * torusFejerPoly M u =
      ∑ k ∈ Finset.Icc (-((M : ℤ) - 1)) ((M : ℤ) - 1),
        (((M : ℤ) - |k| : ℤ) : ℂ) * fourier k u := fun M ↦ by
    rcases eq_or_ne M 0 with rfl | hM
    · simp [torusFejerPoly_apply]
    · have hM_re : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
      rw [torusFejerPoly_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc]
      congr 1
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      have hsub : (M : ℝ) * (1 - (|k| : ℝ) / (M : ℝ)) = ((M : ℤ) - |k| : ℤ) := by
        push_cast
        field_simp [hM_re]
      rw [hsub, Complex.ofReal_intCast]
  rw [hlhs N]
  induction N with
  | zero =>
    simp [taylorDirichlet_apply]
  | succ M ih =>
    have hext : (∑ k ∈ Finset.Icc (-((M : ℤ) - 1)) ((M : ℤ) - 1),
        (((M : ℤ) - |k| : ℤ) : ℂ) * fourier k u) =
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (((M : ℤ) - |k| : ℤ) : ℂ) * fourier k u := by
      refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
      · simp only [Finset.mem_Icc] at hk ⊢; omega
      · simp only [Finset.mem_Icc, not_and_or] at hk hnot
        have habs : |k| = (M : ℤ) := by
          rcases le_or_gt 0 k with hk0 | hk0
          · rw [abs_of_nonneg hk0]; omega
          · rw [abs_of_neg hk0]; omega
        simp [habs]
    have hstep_lhs : (∑ k ∈ Finset.Icc (-(((M + 1 : ℕ) : ℤ) - 1)) (((M + 1 : ℕ) : ℤ) - 1),
        ((((M + 1 : ℕ) : ℤ) - |k| : ℤ) : ℂ) * fourier k u) =
        (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (((M : ℤ) - |k| : ℤ) : ℂ) * fourier k u) +
          ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), fourier k u := by
      have hIcc : Finset.Icc (-(((M + 1 : ℕ) : ℤ) - 1)) (((M + 1 : ℕ) : ℤ) - 1) =
          Finset.Icc (-(M : ℤ)) (M : ℤ) := by
        ext k; simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [hIcc, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    rw [hstep_lhs, ← hext, ih]
    have hnorm_sq : ∀ K : ℕ, ((‖taylorDirichlet K u‖ ^ 2 : ℝ) : ℂ) =
        taylorDirichlet K u * starRingEnd ℂ (taylorDirichlet K u) := fun K ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm_sq M, hnorm_sq (M + 1)]
    have hD_succ : taylorDirichlet (M + 1) u = taylorDirichlet M u + fourier (M : ℤ) u := by
      simp only [taylorDirichlet_apply, taylorIdempotent_apply, Finset.sum_range_succ]
    rw [hD_succ, map_add, add_mul, mul_add, mul_add, add_assoc]
    congr 1
    have hmid : fourier (M : ℤ) u * starRingEnd ℂ (fourier (M : ℤ) u) = fourier 0 u := by
      rw [← fourier_neg, ← fourier_add, add_neg_cancel]
    have hneg_sum : taylorDirichlet M u * starRingEnd ℂ (fourier (M : ℤ) u) =
        ∑ k ∈ Finset.Ico (-(M : ℤ)) 0, fourier k u := by
      rw [taylorDirichlet_apply, taylorIdempotent_apply, Finset.sum_mul]
      refine Finset.sum_bij (fun h _ ↦ (h : ℤ) - (M : ℤ))
        (fun h hh ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hh ⊢; omega)
        (fun a _ b _ hab ↦ by omega)
        (fun k hk ↦ ⟨(k + (M : ℤ)).natAbs, ?_, ?_⟩)
        (fun h _ ↦ by rw [← fourier_neg, ← fourier_add, sub_eq_add_neg])
      · simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
      · simp only [Finset.mem_Ico] at hk; omega
    have hpos_sum : fourier (M : ℤ) u * starRingEnd ℂ (taylorDirichlet M u) =
        ∑ k ∈ Finset.Ioc 0 (M : ℤ), fourier k u := by
      rw [taylorDirichlet_apply, taylorIdempotent_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun h _ ↦ (M : ℤ) - (h : ℤ))
        (fun h hh ↦ by simp only [Finset.mem_range, Finset.mem_Ioc] at hh ⊢; omega)
        (fun a _ b _ hab ↦ by omega)
        (fun k hk ↦ ⟨((M : ℤ) - k).natAbs, ?_, ?_⟩)
        (fun h _ ↦ by rw [← fourier_neg, ← fourier_add, sub_eq_add_neg])
      · simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢; omega
      · simp only [Finset.mem_Ioc] at hk; omega
    rw [hmid, hneg_sum, hpos_sum]
    have hpart1 : Finset.Icc (-(M : ℤ)) (M : ℤ) =
        Finset.Ico (-(M : ℤ)) 0 ∪ Finset.Icc 0 (M : ℤ) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj1 : Disjoint (Finset.Ico (-(M : ℤ)) 0) (Finset.Icc 0 (M : ℤ)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hk1 hk2; omega
    have hpart2 : Finset.Icc (0 : ℤ) (M : ℤ) = insert 0 (Finset.Ioc 0 (M : ℤ)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hpart1, Finset.sum_union hdisj1, hpart2,
      Finset.sum_insert (by simp : (0 : ℤ) ∉ Finset.Ioc 0 (M : ℤ))]
    ring

private lemma torusFejerPoly_eq_inv_mul_norm_sq {N : ℕ} (hN : 1 ≤ N) (u : UnitAddCircle) :
    torusFejerPoly N u = (((N : ℝ)⁻¹ * ‖taylorDirichlet N u‖ ^ 2 : ℝ) : ℂ) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hid := natCast_mul_torusFejerPoly_eq_norm_taylorDirichlet_sq N u
  calc torusFejerPoly N u = (N : ℂ)⁻¹ * ((N : ℂ) * torusFejerPoly N u) := by
        rw [inv_mul_cancel_left₀ hN_ne]
    _ = (N : ℂ)⁻¹ * ((‖taylorDirichlet N u‖ ^ 2 : ℝ) : ℂ) := by rw [hid]
    _ = (((N : ℝ)⁻¹ * ‖taylorDirichlet N u‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl

private lemma norm_torusFejerPoly_eq_inv_mul_norm_sq {N : ℕ} (hN : 1 ≤ N) (u : UnitAddCircle) :
    ‖torusFejerPoly N u‖ = (N : ℝ)⁻¹ * ‖taylorDirichlet N u‖ ^ 2 := by
  rw [torusFejerPoly_eq_inv_mul_norm_sq hN u, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

private lemma fourierCoeff_torusFejerPoly (N : ℕ) (n : ℤ) :
    fourierCoeff (torusFejerPoly N) n =
      if n ∈ Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1) then
        ((1 - (|n| : ℝ) / (N : ℝ) : ℝ) : ℂ)
      else 0 := by
  let S : Finset ℤ := Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1)
  let c : ℤ → ℂ := fun k ↦ ((1 - (|k| : ℝ) / (N : ℝ) : ℝ) : ℂ)
  have hfn : torusFejerPoly N = ∑ k ∈ S, fun u : UnitAddCircle ↦ c k * fourier k u := by
    ext u
    simp [torusFejerPoly_apply, S, c]
  have hint : ∀ k ∈ S, Integrable (fun u : UnitAddCircle ↦ c k * fourier k u) haarAddCircle :=
    fun k _ ↦ ((continuous_const.mul (fourier k).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [hfn, fourierCoeff.sum S (fun k u ↦ c k * fourier k u) hint, Finset.sum_apply]
  have hterm : ∀ k : ℤ, fourierCoeff (fun u : UnitAddCircle ↦ c k * fourier k u) n =
      if n = k then c k else 0 := fun k ↦ by
    rw [fourierCoeff.const_mul]
    have hfk : fourierCoeff (T := 1) (fourier k) n = if n = k then (1 : ℂ) else 0 := by
      rw [fourierCoeff_fourier, Pi.single_apply]
    change c k * fourierCoeff (T := 1) (fourier k) n = _
    rw [hfk]
    split_ifs <;> simp
  simp_rw [hterm]
  simp [S, c]

/-- Every `AddCircle.torusFejerPoly` has real non-negative Fourier coefficients, hence majorizes
itself under `AddCircle.IsFourierMajorant`. -/
theorem isFourierMajorant_self_torusFejerPoly (N : ℕ) :
    IsFourierMajorant (torusFejerPoly N) (torusFejerPoly N) := by
  rw [isFourierMajorant_self_iff]
  refine ⟨(continuous_torusFejerPoly N).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), fun n ↦ ?_⟩
  rw [fourierCoeff_torusFejerPoly]
  by_cases hn : n ∈ Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1)
  · simp only [hn, ↓reduceIte, Complex.ofReal_im, Complex.ofReal_re, true_and]
    have hN1 : (1 : ℤ) ≤ (N : ℤ) := by
      simp only [Finset.mem_Icc] at hn; omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have habs_le : (|n| : ℝ) ≤ (N : ℝ) := by
      have hZ : |n| ≤ (N : ℤ) := by
        simp only [Finset.mem_Icc] at hn
        exact (abs_le.mpr hn).trans (by omega)
      exact_mod_cast hZ
    rw [sub_nonneg, div_le_one hN_pos]
    exact habs_le
  · simp only [hn, ↓reduceIte, Complex.zero_im, Complex.zero_re, le_refl, and_self]

/-- Unit $L^1([0, 1])$ normalization of `AddCircle.torusFejerPoly`: for every $N \ge 1$,
$\int_0^1 \|\Phi_N(\bar{x})\|\,dx = 1$. -/
theorem intervalIntegral_norm_torusFejerPoly_eq_one {N : ℕ} (hN : 1 ≤ N) :
    (∫ x in (0 : ℝ)..1, ‖torusFejerPoly N (x : UnitAddCircle)‖) = 1 := by
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1) := by
    simp only [Finset.mem_Icc]; omega
  have hfc0 : fourierCoeff (torusFejerPoly N) 0 = 1 := by
    simp only [fourierCoeff_torusFejerPoly, h0_mem, ↓reduceIte]
    simp
  have hfc_int := fourierCoeff_eq_intervalIntegral (torusFejerPoly N) 0 0
  simp only [div_one, one_smul, zero_add, neg_zero, fourier_zero, smul_eq_mul, one_mul] at hfc_int
  rw [hfc0] at hfc_int
  have hreal_eq : ∀ x : ℝ, torusFejerPoly N (x : UnitAddCircle) =
      ((‖torusFejerPoly N (x : UnitAddCircle)‖ : ℝ) : ℂ) := fun x ↦ by
    nth_rw 1 [torusFejerPoly_eq_inv_mul_norm_sq hN]
    rw [norm_torusFejerPoly_eq_inv_mul_norm_sq hN]
  have hint_congr : (∫ x in (0 : ℝ)..1, torusFejerPoly N (x : UnitAddCircle)) =
      ∫ x in (0 : ℝ)..1, ((‖torusFejerPoly N (x : UnitAddCircle)‖ : ℝ) : ℂ) :=
    intervalIntegral.integral_congr fun x _ ↦ hreal_eq x
  rw [hint_congr] at hfc_int
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ ((‖torusFejerPoly N (x : UnitAddCircle)‖ : ℝ) : ℂ)) volume 0 1 :=
    (Complex.continuous_ofReal.comp
      (((continuous_torusFejerPoly N).comp
        (AddCircle.continuous_mk' 1)).norm)).intervalIntegrable 0 1
  have hre := congr_arg Complex.re hfc_int
  change (1 : ℝ) = Complex.reCLM
    (∫ x in (0 : ℝ)..1, ((‖torusFejerPoly N (x : UnitAddCircle)‖ : ℝ) : ℂ)) at hre
  rw [← Complex.reCLM.intervalIntegral_comp_comm hint] at hre
  simpa using hre.symm

private lemma modulatedFejerPoly_peaking_half_of_zero {N : ℕ} {ε δ η : ℝ}
    (hzero : ∀ ⦃E : Set ℝ⦄, MeasurableSet E →
      ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ Set.Icc (-δ) δ) →
      (1 - ε) * (∫ x in (0 : ℝ)..1, ‖torusFejerPoly N (x : UnitAddCircle)‖) <
        ∫ x in E ∩ Set.Icc (-δ) δ, ‖torusFejerPoly N (x : UnitAddCircle)‖) :
    ∀ ⦃E : Set ℝ⦄, MeasurableSet E →
      ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) →
      (1 - ε) * (∫ x in (0 : ℝ)..1,
          ‖torusFejerPoly N ((x : UnitAddCircle) - ((1 / 2 : ℝ) : UnitAddCircle))‖) <
        ∫ x in E ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ),
          ‖torusFejerPoly N ((x : UnitAddCircle) - ((1 / 2 : ℝ) : UnitAddCircle))‖ := by
  intro E hE hmeas
  let E₀ : Set ℝ := (fun y : ℝ ↦ y + 1 / 2) ⁻¹' E
  have hE₀_meas : MeasurableSet E₀ := hE.preimage (measurable_id.add_const _)
  have hpre : (fun y : ℝ ↦ y + 1 / 2) ⁻¹' (E ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) =
      E₀ ∩ Set.Icc (-δ) δ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc, E₀]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  have hmp := measurePreserving_add_right volume (1 / 2 : ℝ)
  have hmeas₀ : ENNReal.ofReal (2 * (1 - η) * δ) < volume (E₀ ∩ Set.Icc (-δ) δ) := by
    rw [← hpre, hmp.measure_preimage (hE.inter measurableSet_Icc).nullMeasurableSet]
    exact hmeas
  have hpeak₀ := hzero hE₀_meas hmeas₀
  have hint_shift : (∫ x in (0 : ℝ)..1,
      ‖torusFejerPoly N ((x : UnitAddCircle) - ((1 / 2 : ℝ) : UnitAddCircle))‖) =
      ∫ x in (0 : ℝ)..1, ‖torusFejerPoly N (x : UnitAddCircle)‖ := by
    have h1 := integral_norm_rpow_unitAddCircle_eq_intervalIntegral
      (fun u ↦ torusFejerPoly N (u - ((1 / 2 : ℝ) : UnitAddCircle))) 1 0
    have h2 := integral_norm_rpow_unitAddCircle_eq_intervalIntegral (torusFejerPoly N) 1 0
    simp only [zero_add, Real.rpow_one] at h1 h2
    rw [← h1, ← h2, integral_sub_right_eq_self (fun u ↦ ‖torusFejerPoly N u‖)]
  have hset_shift : (∫ x in E ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ),
      ‖torusFejerPoly N ((x : UnitAddCircle) - ((1 / 2 : ℝ) : UnitAddCircle))‖) =
      ∫ y in E₀ ∩ Set.Icc (-δ) δ, ‖torusFejerPoly N (y : UnitAddCircle)‖ := by
    have hcont : Continuous fun x : ℝ ↦
        ‖torusFejerPoly N ((x : UnitAddCircle) - ((1 / 2 : ℝ) : UnitAddCircle))‖ :=
      (((continuous_torusFejerPoly N).comp
        ((AddCircle.continuous_mk' 1).sub continuous_const))).norm
    have hmap := setIntegral_map (μ := volume) (g := fun y : ℝ ↦ y + 1 / 2)
      (f := fun x : ℝ ↦ ‖torusFejerPoly N ((x : UnitAddCircle) - ((1 / 2 : ℝ) : UnitAddCircle))‖)
      (s := E ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ))
      (hE.inter measurableSet_Icc)
      (by rw [hmp.map_eq]; exact hcont.aestronglyMeasurable)
      hmp.measurable.aemeasurable
    rw [hmp.map_eq] at hmap
    rw [hmap, hpre]
    refine setIntegral_congr_fun (hE₀_meas.inter measurableSet_Icc) fun y _ ↦ ?_
    have hcoe : (((y + 1 / 2 : ℝ) : UnitAddCircle) - ((1 / 2 : ℝ) : UnitAddCircle)) =
        (y : UnitAddCircle) := by
      rw [← QuotientAddGroup.mk_sub, add_sub_cancel_right]
    rw [hcoe]
  rwa [hint_shift, hset_shift]

/-- **Unconditional $L^1$ peaking of Fejér polynomials at $0$ and modulated Fejér polynomials at
$1 / 2$**: for every $\varepsilon > 0$ and $0 < \delta < 1 / 2$, there exist $N \ge 1$ and
$\eta > 0$ such that $\Phi_N$ majorizes itself, $\Phi_N$ concentrates $> 1 - \varepsilon$ of its
$L^1([0, 1])$ norm on any measurable $E \cap [-\delta, \delta]$ of measure $> 2(1 - \eta)\delta$,
and its half-period translate $\widetilde{\Phi}_N(u) = \Phi_N(u - \overline{1/2})$ concentrates
$> 1 - \varepsilon$ of its $L^1([0, 1])$ norm on any measurable
$E \cap [1/2 - \delta, 1/2 + \delta]$ of measure $> 2(1 - \eta)\delta$. -/
theorem exists_torusFejerPoly_peaking_zero_and_half {ε δ : ℝ} (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ N : ℕ, 1 ≤ N ∧
      IsFourierMajorant (torusFejerPoly N) (torusFejerPoly N) ∧
      ∃ η > 0,
        (∀ ⦃E : Set ℝ⦄, MeasurableSet E →
          ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ Set.Icc (-δ) δ) →
          (1 - ε) * (∫ x in (0 : ℝ)..1, ‖torusFejerPoly N (x : UnitAddCircle)‖) <
            ∫ x in E ∩ Set.Icc (-δ) δ, ‖torusFejerPoly N (x : UnitAddCircle)‖) ∧
        (∀ ⦃E : Set ℝ⦄, MeasurableSet E →
          ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) →
          (1 - ε) * (∫ x in (0 : ℝ)..1,
              ‖torusFejerPoly N ((x : UnitAddCircle) - ((1 / 2 : ℝ) : UnitAddCircle))‖) <
            ∫ x in E ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ),
              ‖torusFejerPoly N ((x : UnitAddCircle) - ((1 / 2 : ℝ) : UnitAddCircle))‖) := by
  set N : ℕ := max 1 (⌈1 / (2 * ε * δ ^ 2)⌉₊ + 1)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_gt : 1 / (2 * ε * δ ^ 2) < (N : ℝ) := by
    have hlt : ⌈1 / (2 * ε * δ ^ 2)⌉₊ < N :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hlt)
  have htail_lt : (4 * (N : ℝ) * δ ^ 2)⁻¹ < ε / 2 := by
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * ε * δ ^ 2)).mp hN_gt
    nlinarith
  have hint_unit : (∫ x in (0 : ℝ)..1, ‖torusFejerPoly N (x : UnitAddCircle)‖) = 1 :=
    intervalIntegral_norm_torusFejerPoly_eq_one hN1
  let g : ℝ → ℝ := fun x ↦ ‖torusFejerPoly N (x : UnitAddCircle)‖
  have hg_cont : Continuous g :=
    ((continuous_torusFejerPoly N).comp (AddCircle.continuous_mk' 1)).norm
  have hint_symm : (∫ x in (-1 / 2 : ℝ)..(1 / 2), g x) = 1 :=
    (intervalIntegral_neg_half_half_eq_zero_one
      (g := fun u : UnitAddCircle ↦ ‖torusFejerPoly N u‖)).trans hint_unit
  have hg_le : ∀ x : ℝ, g x ≤ (N : ℝ) := fun x ↦ by
    dsimp only [g]
    rw [norm_torusFejerPoly_eq_inv_mul_norm_sq hN1, taylorDirichlet_apply]
    have hD_le : ‖taylorIdempotent (Finset.range N) (x : UnitAddCircle)‖ ≤ (N : ℝ) := by
      simpa [Finset.card_range] using
        norm_taylorIdempotent_le_card (Finset.range N) (x : UnitAddCircle)
    have hsq_le : ‖taylorIdempotent (Finset.range N) (x : UnitAddCircle)‖ ^ 2 ≤ (N : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hD_le 2
    calc (N : ℝ)⁻¹ * ‖taylorIdempotent (Finset.range N) (x : UnitAddCircle)‖ ^ 2
      _ ≤ (N : ℝ)⁻¹ * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = (N : ℝ) := by field_simp [hN_pos.ne']
  have hoff_bound : ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 / 2 → g x ≤ (4 * (N : ℝ) * δ ^ 2)⁻¹ :=
    fun x hx1 hx2 ↦ by
      dsimp only [g]
      rw [norm_torusFejerPoly_eq_inv_mul_norm_sq hN1]
      have hD_off := norm_taylorDirichlet_coe_le_on_offDiag N hδ0 hx1 hx2
      have hsq_off : ‖taylorDirichlet N (x : UnitAddCircle)‖ ^ 2 ≤ ((2 * δ)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hD_off 2
      calc (N : ℝ)⁻¹ * ‖taylorDirichlet N (x : UnitAddCircle)‖ ^ 2
        _ ≤ (N : ℝ)⁻¹ * ((2 * δ)⁻¹) ^ 2 := mul_le_mul_of_nonneg_left hsq_off (by positivity)
        _ = (4 * (N : ℝ) * δ ^ 2)⁻¹ := by
            have hδ_ne : δ ≠ 0 := hδ0.ne'
            field_simp [hN_pos.ne', hδ_ne]
            ring
  set η : ℝ := ε / (4 * (N : ℝ) * δ)
  have hη_pos : 0 < η := by positivity
  have hzero : ∀ ⦃E : Set ℝ⦄, MeasurableSet E →
      ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ Set.Icc (-δ) δ) →
      (1 - ε) * (∫ x in (0 : ℝ)..1, ‖torusFejerPoly N (x : UnitAddCircle)‖) <
        ∫ x in E ∩ Set.Icc (-δ) δ, ‖torusFejerPoly N (x : UnitAddCircle)‖ := by
    intro E hE hmeas
    rw [hint_unit, mul_one]
    have hloc := setIntegral_inter_Icc_neg_ge_of_offDiag_of_le hg_cont (Nat.cast_nonneg N)
      hg_le hδ0 hδ2.le hoff_bound hE hmeas
    have htails_lt : 2 * (1 / 2 - δ) * (4 * (N : ℝ) * δ ^ 2)⁻¹ < ε / 2 := by
      have hfactor : 2 * (1 / 2 - δ) < 1 := by linarith
      calc 2 * (1 / 2 - δ) * (4 * (N : ℝ) * δ ^ 2)⁻¹
        _ < 1 * (4 * (N : ℝ) * δ ^ 2)⁻¹ :=
            mul_lt_mul_of_pos_right hfactor (by positivity)
        _ < ε / 2 := by simpa only [one_mul] using htail_lt
    have hrem_eq : (2 * η * δ) * (N : ℝ) = ε / 2 := by
      dsimp only [η]
      have hne : (4 * (N : ℝ) * δ) ≠ 0 := by positivity
      field_simp [hne]
      norm_num
    change 1 - ε < ∫ x in E ∩ Set.Icc (-δ) δ, g x
    linarith [hint_symm, hloc, htails_lt, hrem_eq]
  exact ⟨N, hN1, isFourierMajorant_self_torusFejerPoly N, η, hη_pos, hzero,
    modulatedFejerPoly_peaking_half_of_zero hzero⟩

/-- **Unconditional $L^1$ peaking of `AddCircle.torusFejerPoly` at $0$**: specialization of
`AddCircle.exists_torusFejerPoly_peaking_zero_and_half` at center $\alpha = 0$. -/
theorem exists_torusFejerPoly_peaking_zero {ε δ : ℝ} (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ N : ℕ, 1 ≤ N ∧
      IsFourierMajorant (torusFejerPoly N) (torusFejerPoly N) ∧
      ∃ η > 0, ∀ ⦃E : Set ℝ⦄, MeasurableSet E →
        ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ Set.Icc (-δ) δ) →
        (1 - ε) * (∫ x in (0 : ℝ)..1, ‖torusFejerPoly N (x : UnitAddCircle)‖) <
          ∫ x in E ∩ Set.Icc (-δ) δ, ‖torusFejerPoly N (x : UnitAddCircle)‖ := by
  obtain ⟨N, hN1, hmaj, η, hη, hzero, _⟩ :=
    exists_torusFejerPoly_peaking_zero_and_half hε hδ0 hδ2
  exact ⟨N, hN1, hmaj, η, hη, hzero⟩

/-- **Unconditional $L^1$ peaking of modulated `AddCircle.torusFejerPoly` at $1 / 2$**:
specialization of `AddCircle.exists_torusFejerPoly_peaking_zero_and_half` to the half-period
translate $u \mapsto \Phi_N(u - \overline{1/2})$ around $\alpha = 1 / 2$. -/
theorem exists_modulatedFejerPoly_peaking_half {ε δ : ℝ} (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ η > 0,
      ∀ ⦃E : Set ℝ⦄, MeasurableSet E →
        ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) →
        (1 - ε) * (∫ x in (0 : ℝ)..1,
            ‖torusFejerPoly N ((x : UnitAddCircle) - ((1 / 2 : ℝ) : UnitAddCircle))‖) <
          ∫ x in E ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ),
            ‖torusFejerPoly N ((x : UnitAddCircle) - ((1 / 2 : ℝ) : UnitAddCircle))‖ := by
  obtain ⟨N, hN1, _, η, hη, _, hhalf⟩ :=
    exists_torusFejerPoly_peaking_zero_and_half hε hδ0 hδ2
  exact ⟨N, hN1, η, hη, hhalf⟩

end FejerAndDirichletPeaking

section DirichletL1Bounds

private lemma intervalIntegral_abs_sin_pi_mul_natCast {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (∫ t in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)),
      |Real.sin (Real.pi * (n : ℝ) * t)|) = 2 / (Real.pi * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcomp := intervalIntegral.integral_comp_mul_left (f := fun u : ℝ ↦ |Real.sin u|)
    (a := (k : ℝ) / (n : ℝ)) (b := ((k + 1 : ℕ) : ℝ) / (n : ℝ))
    (by positivity : Real.pi * (n : ℝ) ≠ 0)
  have ha : Real.pi * (n : ℝ) * ((k : ℝ) / (n : ℝ)) = 0 + (k : ℝ) * Real.pi := by
    field_simp [hn_pos.ne']; ring
  have hb : Real.pi * (n : ℝ) * (((k + 1 : ℕ) : ℝ) / (n : ℝ)) =
      Real.pi + (k : ℝ) * Real.pi := by
    push_cast; field_simp [hn_pos.ne']; ring
  have hshift := intervalIntegral.integral_comp_add_right
    (a := 0) (b := Real.pi) (fun u : ℝ ↦ |Real.sin u|) ((k : ℝ) * Real.pi)
  rw [smul_eq_mul, ha, hb, ← hshift] at hcomp
  have hper : (∫ u in (0 : ℝ)..Real.pi, |Real.sin (u + (k : ℝ) * Real.pi)|) =
      ∫ u in (0 : ℝ)..Real.pi, Real.sin u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hu
    rw [Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)]
  have hsin : (∫ u in (0 : ℝ)..Real.pi, Real.sin u) = 2 := by
    rw [integral_sin, Real.cos_zero, Real.cos_pi]; norm_num
  rw [hcomp, hper, hsin, div_eq_inv_mul]

/-- **Harmonic $L^1$ lower bound for `AddCircle.taylorDirichlet`**: for every $n \in \mathbb{N}$,
$(2 / \pi^2) \sum_{k = 0}^{n - 1} (k + 1)^{-1} \le \int_{\mathrm{UnitAddCircle}} \|D_n(u)\|\,du$. -/
theorem two_div_pi_sq_mul_harmonic_le_integral_norm_taylorDirichlet (n : ℕ) :
    (2 / Real.pi ^ 2) * ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ ≤
      ∫ u : UnitAddCircle, ‖taylorDirichlet n u‖ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    exact integral_nonneg fun _ ↦ norm_nonneg _
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hrhs := integral_norm_rpow_unitAddCircle_eq_intervalIntegral (taylorDirichlet n) 1 0
  simp only [zero_add, Real.rpow_one] at hrhs
  rw [hrhs]
  let g : ℝ → ℝ := fun t ↦ ‖taylorDirichlet n (t : UnitAddCircle)‖
  have hg_cont : Continuous g :=
    ((continuous_taylorDirichlet n).comp (AddCircle.continuous_mk' 1)).norm
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) / (n : ℝ)
  have hsplit : (∑ k ∈ Finset.range n, ∫ t in f k..f (k + 1), g t) =
      ∫ t in (0 : ℝ)..1, g t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := f) (n := n)
      (f := g) fun k _ ↦ hg_cont.intervalIntegrable _ _
    have hf0 : f 0 = 0 := by simp [f]
    have hfn : f n = 1 := div_self hn_pos.ne'
    simpa only [hf0, hfn] using h
  rw [← hsplit, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  have hle : f k ≤ f (k + 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hn_pos.le
  have hf_le_one : f (k + 1) ≤ 1 := by
    dsimp only [f]; rw [div_le_one hn_pos]; exact_mod_cast hk_lt
  have hfk1_pos : 0 < f (k + 1) := by dsimp only [f]; positivity
  let c : ℝ := (Real.pi * f (k + 1))⁻¹
  have hc_pos : 0 < c := by positivity
  have hpt : ∀ t ∈ Set.Icc (f k) (f (k + 1)),
      c * |Real.sin (Real.pi * (n : ℝ) * t)| ≤ g t := by
    rintro t ⟨ht1, ht2⟩
    have ht0 : 0 ≤ t := le_trans (by dsimp only [f]; positivity) ht1
    have ht_le_one : t ≤ 1 := ht2.trans hf_le_one
    have hsin_nn : 0 ≤ Real.sin (Real.pi * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hsin_le : |Real.sin (Real.pi * t)| ≤ Real.pi * f (k + 1) := by
      rw [abs_of_nonneg hsin_nn]
      exact (Real.sin_le (by positivity)).trans (mul_le_mul_of_nonneg_left ht2 Real.pi_pos.le)
    have hmul : |Real.sin (Real.pi * (n : ℝ) * t)| ≤ (Real.pi * f (k + 1)) * g t := by
      rw [← abs_sin_mul_norm_taylorDirichlet_coe n t]
      exact mul_le_mul_of_nonneg_right hsin_le (norm_nonneg _)
    calc c * |Real.sin (Real.pi * (n : ℝ) * t)|
      _ ≤ c * ((Real.pi * f (k + 1)) * g t) := mul_le_mul_of_nonneg_left hmul hc_pos.le
      _ = g t := by dsimp only [c]; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hsin_cont : Continuous fun t : ℝ ↦ c * |Real.sin (Real.pi * (n : ℝ) * t)| := by
    fun_prop
  calc (2 / Real.pi ^ 2) * ((k : ℝ) + 1)⁻¹
    _ = c * (2 / (Real.pi * (n : ℝ))) := by
        dsimp only [c, f]; push_cast
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hpi, hn_pos.ne', hk1]
    _ = c * ∫ t in f k..f (k + 1), |Real.sin (Real.pi * (n : ℝ) * t)| := by
        rw [intervalIntegral_abs_sin_pi_mul_natCast hn1 k]
    _ = ∫ t in f k..f (k + 1), c * |Real.sin (Real.pi * (n : ℝ) * t)| :=
        (intervalIntegral.integral_const_mul c _).symm
    _ ≤ ∫ t in f k..f (k + 1), g t :=
        intervalIntegral.integral_mono_on hle (hsin_cont.intervalIntegrable _ _)
          (hg_cont.intervalIntegrable _ _) hpt

private lemma log_natCast_add_one_le_harmonic (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
    have hle := Real.log_le_sub_one_of_pos (div_pos hm2 hm1)
    have hsub : ((m : ℝ) + 1 + 1) / ((m : ℝ) + 1) - 1 = ((m : ℝ) + 1)⁻¹ := by
      field_simp [hm1.ne']; ring
    rw [Real.log_div hm2.ne' hm1.ne', hsub] at hle
    linarith

/-- **Logarithmic $L^1$ lower bound for `AddCircle.taylorDirichlet`**: for every
$n \in \mathbb{N}$,
$(2 / \pi^2) \log(n + 1) \le \int_{\mathrm{UnitAddCircle}} \|D_n(u)\|\,du$. -/
theorem two_div_pi_sq_mul_log_le_integral_norm_taylorDirichlet (n : ℕ) :
    (2 / Real.pi ^ 2) * Real.log ((n : ℝ) + 1) ≤
      ∫ u : UnitAddCircle, ‖taylorDirichlet n u‖ :=
  (mul_le_mul_of_nonneg_left (log_natCast_add_one_le_harmonic n) (by positivity)).trans
    (two_div_pi_sq_mul_harmonic_le_integral_norm_taylorDirichlet n)

/-- **Logarithmic $L^1$ upper bound for `AddCircle.taylorDirichlet`**: for every $n \ge 1$,
$\int_{\mathrm{UnitAddCircle}} \|D_n(u)\|\,du \le 1 + \log n$. -/
theorem integral_norm_taylorDirichlet_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    (∫ u : UnitAddCircle, ‖taylorDirichlet n u‖) ≤ 1 + Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let δ : ℝ := 1 / (2 * (n : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 2 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
  let g : ℝ → ℝ := fun x ↦ ‖taylorDirichlet n (x : UnitAddCircle)‖
  have hg_cont : Continuous g :=
    ((continuous_taylorDirichlet n).comp (AddCircle.continuous_mk' 1)).norm
  have hlhs := integral_norm_rpow_unitAddCircle_eq_intervalIntegral (taylorDirichlet n) 1 0
  simp only [zero_add, Real.rpow_one] at hlhs
  rw [hlhs, ← intervalIntegral_neg_half_half_eq_zero_one
    (g := fun u : UnitAddCircle ↦ ‖taylorDirichlet n u‖)]
  change (∫ x in (-1 / 2 : ℝ)..(1 / 2), g x) ≤ 1 + Real.log (n : ℝ)
  have hsplit : (∫ x in (-1 / 2 : ℝ)..(1 / 2), g x) =
      (∫ x in (-1 / 2 : ℝ)..(-δ), g x) + (∫ x in (-δ)..δ, g x) +
        ∫ x in δ..(1 / 2), g x := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
  have hmid : (∫ x in (-δ)..δ, g x) ≤ 1 := by
    have hpt : ∀ x ∈ Set.Icc (-δ) δ, g x ≤ (n : ℝ) := fun x _ ↦ by
      simpa [g, taylorDirichlet_apply, Finset.card_range] using
        norm_taylorIdempotent_le_card (Finset.range n) (x : UnitAddCircle)
    calc ∫ x in (-δ)..δ, g x
      _ ≤ ∫ _x in (-δ)..δ, (n : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
            intervalIntegrable_const hpt
      _ = (δ - (-δ)) * (n : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = 1 := by dsimp only [δ]; field_simp [hn_pos.ne']; ring
  have hright : (∫ x in δ..(1 / 2), g x) ≤ (1 / 2) * Real.log (n : ℝ) := by
    have hint_inv : IntervalIntegrable (fun x : ℝ ↦ (2 * x)⁻¹) volume δ (1 / 2) := by
      refine ContinuousOn.intervalIntegrable
        ((continuousOn_const.mul continuousOn_id).inv₀ fun x hx ↦ ?_)
      rw [Set.uIcc_of_le hδ_le] at hx
      change 2 * x ≠ 0
      linarith [hx.1]
    have hpt : ∀ x ∈ Set.Icc δ (1 / 2), g x ≤ (2 * x)⁻¹ := by
      rintro x ⟨hx1, hx2⟩
      have hx_pos : 0 < x := lt_of_lt_of_le hδ_pos hx1
      have hnorm : ‖(x : UnitAddCircle)‖ = x := by
        have h := (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero (x := x)).mpr
          (by simpa [abs_of_pos hx_pos] using hx2)
        rwa [abs_of_pos hx_pos] at h
      have hx_ne : (x : UnitAddCircle) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      simpa only [g, hnorm] using norm_taylorDirichlet_coe_le n hx_ne
    calc ∫ x in δ..(1 / 2), g x
      _ ≤ ∫ x in δ..(1 / 2), (2 * x)⁻¹ :=
          intervalIntegral.integral_mono_on hδ_le (hg_cont.intervalIntegrable _ _) hint_inv hpt
      _ = 2⁻¹ * ∫ x in δ..(1 / 2), x⁻¹ := by
          simp_rw [mul_inv, intervalIntegral.integral_const_mul]
      _ = 2⁻¹ * Real.log ((1 / 2) / δ) := by
          rw [integral_inv_of_pos hδ_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ = (1 / 2) * Real.log (n : ℝ) := by
          have hdiv : (1 / 2) / δ = (n : ℝ) := by dsimp only [δ]; field_simp [hn_pos.ne']
          rw [hdiv, one_div]
  have hleft_eq : (∫ x in (-1 / 2 : ℝ)..(-δ), g x) = ∫ x in δ..(1 / 2), g x := by
    have hcomp := intervalIntegral.integral_comp_neg (a := δ) (b := 1 / 2) (f := g)
    have hneg_half : -(1 / 2 : ℝ) = -1 / 2 := by ring
    rw [hneg_half] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [g, QuotientAddGroup.mk_neg, taylorDirichlet_apply, norm_taylorIdempotent_neg]
  linarith

/-- **Power-law sharpness refutation for `AddCircle.taylorDirichlet`**: for every $\alpha > 0$,
there is no constant $C > 0$ such that
$C n^\alpha \le \int_{\mathrm{UnitAddCircle}} \|D_n(u)\|\,du$ holds for all $n \ge 1$. -/
theorem not_exists_rpow_lower_bound_taylorDirichlet {α : ℝ} (hα : 0 < α) :
    ¬ ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      C * (n : ℝ) ^ α ≤ ∫ u : UnitAddCircle, ‖taylorDirichlet n u‖ := by
  rintro ⟨C, hC, hbound⟩
  let β : ℝ := α / 2
  have hβ : 0 < β := half_pos hα
  let M : ℝ := (1 + β⁻¹) / C
  have hM : 0 < M := by positivity
  let n : ℕ := max 1 (⌈M ^ β⁻¹⌉₊ + 1)
  have hn1 : 1 ≤ n := le_max_left _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_gt : M ^ β⁻¹ < (n : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _)
      (by exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have hpow_gt : M < (n : ℝ) ^ β := by
    have h1 := Real.rpow_lt_rpow (by positivity) hn_gt hβ
    rwa [← Real.rpow_mul hM.le, inv_mul_cancel₀ hβ.ne', Real.rpow_one] at h1
  have hlog_le : Real.log (n : ℝ) ≤ β⁻¹ * (n : ℝ) ^ β := by
    have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos β)
    rw [Real.log_rpow hn_pos] at hle
    have hmul : β * Real.log (n : ℝ) ≤ (n : ℝ) ^ β := by linarith
    calc Real.log (n : ℝ) = β⁻¹ * (β * Real.log (n : ℝ)) :=
          by rw [inv_mul_cancel_left₀ hβ.ne']
      _ ≤ β⁻¹ * (n : ℝ) ^ β := mul_le_mul_of_nonneg_left hmul (by positivity)
  have hone_le : (1 : ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hn_ge_one hβ.le
  have hupper : (∫ u : UnitAddCircle, ‖taylorDirichlet n u‖) ≤
      (1 + β⁻¹) * (n : ℝ) ^ β := by
    have hlog := integral_norm_taylorDirichlet_le_one_add_log hn1
    nlinarith
  have hsplit : (n : ℝ) ^ α = (n : ℝ) ^ β * (n : ℝ) ^ β := by
    rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [β]; ring
  have hCpow : C * (n : ℝ) ^ β ≤ 1 + β⁻¹ := by
    have hmul_le : (C * (n : ℝ) ^ β) * (n : ℝ) ^ β ≤ (1 + β⁻¹) * (n : ℝ) ^ β := by
      have hle := (hbound n hn1).trans hupper
      rw [hsplit] at hle
      linarith
    exact le_of_mul_le_mul_right hmul_le (Real.rpow_pos_of_pos hn_pos β)
  have hcontra : 1 + β⁻¹ < C * (n : ℝ) ^ β := by
    have h := mul_lt_mul_of_pos_left hpow_gt hC
    dsimp only [M] at h
    rwa [mul_div_cancel₀ _ hC.ne'] at h
  linarith

/-- **Parseval / Cauchy–Schwarz $L^1$ upper bound for `AddCircle.taylorDirichlet`**: for every
$n \in \mathbb{N}$, $\int_{\mathrm{UnitAddCircle}} \|D_n(u)\|\,du \le \sqrt{n}$. -/
theorem integral_norm_taylorDirichlet_le_sqrt (n : ℕ) :
    (∫ u : UnitAddCircle, ‖taylorDirichlet n u‖) ≤ Real.sqrt (n : ℝ) := by
  let f : UnitAddCircle → ℝ := fun u ↦ ‖taylorDirichlet n u‖
  let m : ℝ := ∫ u : UnitAddCircle, f u
  have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ norm_nonneg _
  have hf_cont : Continuous f := (continuous_taylorDirichlet n).norm
  have hf_int : Integrable f volume :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf2_int : Integrable (fun u ↦ f u ^ 2) volume :=
    (hf_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlin_int : Integrable (fun u ↦ 2 * m * f u) volume := hf_int.const_mul (2 * m)
  have hdiff_int : Integrable (fun u ↦ f u ^ 2 - 2 * m * f u) volume := hf2_int.sub hlin_int
  have hsq_nn : 0 ≤ ∫ u : UnitAddCircle, (f u - m) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun u ↦ (f u - m) ^ 2) = fun u ↦ f u ^ 2 - 2 * m * f u + m ^ 2 := by
    ext u; ring
  have hconst : (∫ _u : UnitAddCircle, m ^ 2) = m ^ 2 := by
    rw [← UnitAddCircle.intervalIntegral_preimage 0 fun _ ↦ m ^ 2]; simp
  have hl2 : (∫ u : UnitAddCircle, f u ^ 2) = (n : ℝ) := by
    simpa [f, taylorDirichlet_apply, Finset.card_range] using
      integral_norm_sq_taylorIdempotent (Finset.range n)
  rw [hexp, integral_add hdiff_int (integrable_const _), integral_sub hf2_int hlin_int,
    integral_const_mul, hl2, hconst] at hsq_nn
  change 0 ≤ (n : ℝ) - 2 * m * m + m ^ 2 at hsq_nn
  calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm_nn).symm
    _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by nlinarith)

end DirichletL1Bounds

end AddCircle
