module

public import PaperLib.NumberTheory.Equidistribution.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.ZetaValues

import PaperLib.NumberTheory.Equidistribution.Polynomial

/-!
# Ceiling Displacements and Cesàro Averages Modulo One

This module develops the ceiling displacement $\delta_N(p) = \lceil N p \rceil - N p$ for
$N \in \mathbb{N}$ and $p \in \mathbb{R}$, general Cesàro convergence for continuous (not
necessarily $1$-periodic) observables on $[0, 1]$ along sequences equidistributed modulo one, and
the dichotomy between irrational equidistribution and rational periodic grid averages for
`Real.ceilDisp` and Bernoulli polynomials `bernoulliFun`.

## Main declarations

- `Real.ceilDisp`, `Real.ceilDisp_def`, `Real.ceilDisp_eq_fract_neg`, `Real.ceilDisp_one_sub`,
  `Real.fract_mul_fract_one_sub_eq_ceilDisp_mul_one_sub`: the ceiling displacement
  $\lceil N p \rceil - N p$, its unconditional identification with $\{-N p\}$, reflection under
  $p \mapsto 1 - p$, and the unconditional Frame fractional-part product identity.
- `Real.tendsto_cesaro_of_isEquidistributedModOne_of_continuousOn`: Cesàro convergence of
  $M^{-1} \sum_{n=1}^M f(\{s_n\})$ to $\int_0^1 f(u)\,du$ for every `ContinuousOn f (Set.Icc 0 1)`
  and every sequence $s$ equidistributed modulo one.
- `Real.isEquidistributedModOne_ceilDisp_iff`,
  `Real.isEquidistributedModOne_ceilDisp_of_irrational`,
  `Real.tendsto_cesaro_ceilDisp_of_irrational_of_continuousOn`,
  `Real.tendsto_cesaro_bernoulliFun_ceilDisp_of_irrational`: equidistribution and vanishing
  Bernoulli Cesàro averages for irrational $p$.
- `Real.ceilDisp_add_period`, `Real.sum_Icc_ceilDisp_rat_eq_sum_range`,
  `Real.avg_Icc_bernoulliFun_ceilDisp_rat`, `Real.tendsto_cesaro_of_periodic`,
  `Real.tendsto_cesaro_ceilDisp_rat`, `Real.tendsto_cesaro_bernoulliFun_ceilDisp_rat`: rational
  periodicity, uniform grid bijection for coprime $a/b$, Cesàro convergence of periodic sequences,
  and Raabe evaluation of Bernoulli Cesàro averages at rational slopes.
-/

@[expose] public section

namespace Real

/-! ### Ceiling displacement and basic algebraic identities -/

/-- The ceiling displacement $\delta_N(p) = \lceil N p \rceil - N p \in [0, 1)$ for
$N \in \mathbb{N}$ and $p \in \mathbb{R}$. -/
noncomputable def ceilDisp (N : ℕ) (p : ℝ) : ℝ :=
  (⌈(N : ℝ) * p⌉ : ℝ) - (N : ℝ) * p

/-- Definitional equality for `Real.ceilDisp`. -/
theorem ceilDisp_def (N : ℕ) (p : ℝ) :
    ceilDisp N p = (⌈(N : ℝ) * p⌉ : ℝ) - (N : ℝ) * p :=
  rfl

/-- At $N = 0$, the ceiling displacement vanishes for every $p \in \mathbb{R}$. -/
@[simp, grind =]
theorem ceilDisp_zero (p : ℝ) : ceilDisp 0 p = 0 := by
  simp [ceilDisp]

/-- At $p = 0$, the ceiling displacement vanishes for every $N \in \mathbb{N}$. -/
@[simp, grind =]
theorem ceilDisp_zero_right (N : ℕ) : ceilDisp N 0 = 0 := by
  simp [ceilDisp]

/-- At $p = 1$, the ceiling displacement vanishes for every $N \in \mathbb{N}$. -/
@[simp, grind =]
theorem ceilDisp_one_right (N : ℕ) : ceilDisp N 1 = 0 := by
  simp [ceilDisp]

/-- The ceiling displacement $\lceil N p \rceil - N p$ is nonnegative. -/
theorem ceilDisp_nonneg (N : ℕ) (p : ℝ) : 0 ≤ ceilDisp N p :=
  sub_nonneg.mpr (Int.le_ceil _)

/-- The ceiling displacement $\lceil N p \rceil - N p$ is strictly less than $1$. -/
theorem ceilDisp_lt_one (N : ℕ) (p : ℝ) : ceilDisp N p < 1 :=
  sub_lt_iff_lt_add'.mpr (Int.ceil_lt_add_one _)

/-- The ceiling displacement always lies in the half-open unit interval $[0, 1)$. -/
theorem ceilDisp_mem_Ico (N : ℕ) (p : ℝ) : ceilDisp N p ∈ Set.Ico 0 1 :=
  ⟨ceilDisp_nonneg N p, ceilDisp_lt_one N p⟩

/-- Taking the fractional part of `Real.ceilDisp` leaves it unchanged. -/
@[simp, grind =]
theorem fract_ceilDisp (N : ℕ) (p : ℝ) : Int.fract (ceilDisp N p) = ceilDisp N p :=
  Int.fract_eq_self.mpr (ceilDisp_mem_Ico N p)

/-- The ceiling displacement vanishes if and only if $N p$ is an integer. -/
theorem ceilDisp_eq_zero_iff (N : ℕ) (p : ℝ) :
    ceilDisp N p = 0 ↔ ∃ m : ℤ, (N : ℝ) * p = m := by
  rw [ceilDisp_def, sub_eq_zero]
  refine ⟨fun h ↦ ⟨⌈(N : ℝ) * p⌉, h.symm⟩, ?_⟩
  rintro ⟨m, hm⟩
  rw [hm, Int.ceil_intCast]

/-- Unconditional identification $\lceil N p \rceil - N p = \{-N p\}$ for all $N \in \mathbb{N}$
and $p \in \mathbb{R}$. -/
theorem ceilDisp_eq_fract_neg (N : ℕ) (p : ℝ) :
    ceilDisp N p = Int.fract (-((N : ℝ) * p)) := by
  rw [ceilDisp_def, Int.fract, Int.floor_neg]
  push_cast
  ring

/-- Integer-translation invariance $\delta_N(p + m) = \delta_N(p)$ for all $m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem ceilDisp_add_intCast (N : ℕ) (p : ℝ) (m : ℤ) :
    ceilDisp N (p + m) = ceilDisp N p := by
  rw [ceilDisp_eq_fract_neg, ceilDisp_eq_fract_neg,
    show -((N : ℝ) * (p + m)) = -((N : ℝ) * p) + ((-(N : ℤ) * m : ℤ) : ℝ) by push_cast; ring,
    Int.fract_add_intCast]

/-- For $p \ge 0$, the ceiling displacement agrees with the natural-number ceiling formula
$\lceil N p \rceil_+ - N p$. -/
theorem ceilDisp_eq_natCeil_sub {N : ℕ} {p : ℝ} (hp : 0 ≤ p) :
    ceilDisp N p = (⌈(N : ℝ) * p⌉₊ : ℝ) - (N : ℝ) * p := by
  have hnn : 0 ≤ (N : ℝ) * p := mul_nonneg (Nat.cast_nonneg N) hp
  have hceil : ⌈(N : ℝ) * p⌉ = (⌈(N : ℝ) * p⌉₊ : ℤ) := by
    rw [Int.ceil_eq_iff]
    refine ⟨?_, by exact_mod_cast Nat.le_ceil ((N : ℝ) * p)⟩
    have hlt := Nat.ceil_lt_add_one hnn
    push_cast
    linarith
  rw [ceilDisp_def, hceil, Int.cast_natCast]

/-- The fractional part of $N(1 - p)$ equals the ceiling displacement $\delta_N(p)$. -/
theorem fract_nat_mul_one_sub (N : ℕ) (p : ℝ) :
    Int.fract ((N : ℝ) * (1 - p)) = ceilDisp N p := by
  rw [ceilDisp_eq_fract_neg,
    show (N : ℝ) * (1 - p) = -((N : ℝ) * p) + ((N : ℤ) : ℝ) by push_cast; ring,
    Int.fract_add_intCast]

/-- The ceiling displacement at $1 - p$ equals the fractional part $\{N p\}$. -/
theorem ceilDisp_one_sub_eq_fract (N : ℕ) (p : ℝ) :
    ceilDisp N (1 - p) = Int.fract ((N : ℝ) * p) := by
  simpa only [sub_sub_cancel] using (fract_nat_mul_one_sub N (1 - p)).symm

/-- Reflection formula for `Real.ceilDisp` under $p \mapsto 1 - p$: $\delta_N(1 - p) = 0$ if
$\delta_N(p) = 0$, and $1 - \delta_N(p)$ otherwise. -/
theorem ceilDisp_one_sub (N : ℕ) (p : ℝ) :
    ceilDisp N (1 - p) = if ceilDisp N p = 0 then 0 else 1 - ceilDisp N p := by
  rw [ceilDisp_one_sub_eq_fract, ceilDisp_eq_fract_neg]
  split_ifs with h
  · simpa only [neg_neg] using Int.fract_neg_eq_zero.mpr h
  · simpa only [neg_neg] using Int.fract_neg h

/-- Unconditional Frame fractional-part identity:
$\{N p\} \{N (1 - p)\} = \delta_N(p) (1 - \delta_N(p))$ for all $N \in \mathbb{N}$ and
$p \in \mathbb{R}$. -/
theorem fract_mul_fract_one_sub_eq_ceilDisp_mul_one_sub (N : ℕ) (p : ℝ) :
    Int.fract ((N : ℝ) * p) * Int.fract ((N : ℝ) * (1 - p)) =
      ceilDisp N p * (1 - ceilDisp N p) := by
  rw [← ceilDisp_one_sub_eq_fract, fract_nat_mul_one_sub, ceilDisp_one_sub]
  split_ifs with h
  · simp [h]
  · ring

/-! ### Internal periodic cutoff helpers for continuous observables on `[0, 1]` -/

private noncomputable def unitCutoff (δ x : ℝ) : ℝ :=
  max 0 (min 1 ((2 * distInt x - δ) / δ))

private lemma continuous_unitCutoff (δ : ℝ) : Continuous (unitCutoff δ) := by
  unfold unitCutoff
  fun_prop

private lemma periodic_unitCutoff (δ : ℝ) : Function.Periodic (unitCutoff δ) 1 := fun x ↦ by
  simp only [unitCutoff, distInt_add_one]

private lemma unitCutoff_fract (δ x : ℝ) : unitCutoff δ (Int.fract x) = unitCutoff δ x := by
  simp only [unitCutoff, distInt_fract]

private lemma unitCutoff_nonneg (δ x : ℝ) : 0 ≤ unitCutoff δ x :=
  le_max_left 0 _

private lemma unitCutoff_le_one (δ x : ℝ) : unitCutoff δ x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma unitCutoff_eq_zero_of_distInt_le {δ x : ℝ} (hδ : 0 < δ) (hx : distInt x ≤ δ / 2) :
    unitCutoff δ x = 0 := by
  have hle : (2 * distInt x - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  exact max_eq_left ((min_le_right 1 _).trans hle)

private lemma unitCutoff_eq_one_of_le_distInt {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ distInt x) :
    unitCutoff δ x = 1 := by
  have hge : 1 ≤ (2 * distInt x - δ) / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  simp [unitCutoff, min_eq_left hge]

private lemma distInt_ge_of_mem_Icc_sub {δ u : ℝ} (hδ : 0 < δ)
    (hu1 : δ ≤ u) (hu2 : u ≤ 1 - δ) : δ ≤ distInt u := by
  obtain ⟨m, hm⟩ := exists_int_distInt_eq u
  rw [hm]
  rcases le_or_gt m 0 with hm0 | hm1
  · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
    have hnn : 0 ≤ u - m := by linarith
    rw [abs_of_nonneg hnn]
    linarith
  · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_iff.mpr hm1
    have hnp : u - m ≤ 0 := by linarith
    rw [abs_of_nonpos hnp]
    linarith

private noncomputable def periodicCutoffMul (f : ℝ → ℝ) (δ x : ℝ) : ℝ :=
  unitCutoff δ x * f (max 0 (min 1 (Int.fract x)))

private lemma periodic_periodicCutoffMul (f : ℝ → ℝ) (δ : ℝ) :
    Function.Periodic (periodicCutoffMul f δ) 1 := fun x ↦ by
  simp only [periodicCutoffMul, periodic_unitCutoff δ x, Int.fract_add_one]

private lemma periodicCutoffMul_fract (f : ℝ → ℝ) (δ x : ℝ) :
    periodicCutoffMul f δ (Int.fract x) = periodicCutoffMul f δ x := by
  simp only [periodicCutoffMul, unitCutoff_fract, Int.fract_fract]

private lemma continuous_periodicCutoffMul {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {δ : ℝ} (hδ : 0 < δ) : Continuous (periodicCutoffMul f δ) := by
  let clamp : ℝ → ℝ := fun u ↦ max 0 (min 1 u)
  have hclamp_mem : ∀ u : ℝ, clamp u ∈ Set.Icc (0 : ℝ) 1 := fun u ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 u)⟩
  have hf_clamp : Continuous (fun u : ℝ ↦ f (clamp u)) :=
    hf.comp_continuous (by unfold clamp; fun_prop) hclamp_mem
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hfr : Int.fract x₀ = 0
  · have hd0 : distInt x₀ = 0 := by rw [← distInt_fract, hfr, distInt_zero]
    have hopen : IsOpen {x : ℝ | distInt x < δ / 2} :=
      isOpen_lt continuous_distInt continuous_const
    have hmem : x₀ ∈ {x : ℝ | distInt x < δ / 2} := Set.mem_ofPred.mpr (by linarith)
    have hev : periodicCutoffMul f δ =ᶠ[nhds x₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hmem] with x hx
      simp [periodicCutoffMul, unitCutoff_eq_zero_of_distInt_le hδ (le_of_lt hx)]
    exact continuousAt_const.congr hev.symm
  · have hfr_pos : 0 < Int.fract x₀ := lt_of_le_of_ne (Int.fract_nonneg x₀) (Ne.symm hfr)
    have hfr_lt : Int.fract x₀ < 1 := Int.fract_lt_one x₀
    have hmem : x₀ ∈ Set.Ioo (⌊x₀⌋ : ℝ) ((⌊x₀⌋ : ℝ) + 1) := by
      rw [Int.fract] at hfr_pos hfr_lt
      exact ⟨by linarith, by linarith⟩
    have hfr_eq : Int.fract =ᶠ[nhds x₀] fun x : ℝ ↦ x - (⌊x₀⌋ : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with x hx
      have hfl : ⌊x⌋ = ⌊x₀⌋ := Int.floor_eq_iff.mpr ⟨le_of_lt hx.1, hx.2⟩
      rw [Int.fract, hfl]
    have hfr_cont : ContinuousAt Int.fract x₀ :=
      (continuousAt_id.sub continuousAt_const).congr hfr_eq.symm
    exact ((continuous_unitCutoff δ).continuousAt).mul (hf_clamp.continuousAt.comp hfr_cont)

private lemma periodicCutoffMul_eq_of_mem_Icc_sub (f : ℝ → ℝ) {δ u : ℝ} (hδ : 0 < δ)
    (hu1 : δ ≤ u) (hu2 : u ≤ 1 - δ) : periodicCutoffMul f δ u = f u := by
  have hu0 : 0 ≤ u := by linarith
  have hu_lt : u < 1 := by linarith
  have hfr : Int.fract u = u := Int.fract_eq_self.mpr ⟨hu0, hu_lt⟩
  have hchi : unitCutoff δ u = 1 :=
    unitCutoff_eq_one_of_le_distInt hδ (distInt_ge_of_mem_Icc_sub hδ hu1 hu2)
  simp [periodicCutoffMul, hchi, hfr, min_eq_right hu_lt.le, max_eq_right hu0]

private lemma abs_sub_periodicCutoffMul_le {f : ℝ → ℝ} {B δ u : ℝ}
    (hfb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ B) (hδ : 0 < δ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |f u - periodicCutoffMul f δ u| ≤ B := by
  rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
  · have hchi : unitCutoff δ 1 = 0 :=
      unitCutoff_eq_zero_of_distInt_le hδ (by rw [distInt_one]; linarith)
    simpa [periodicCutoffMul, hchi] using hfb 1 hu
  · have hfr : Int.fract u = u := Int.fract_eq_self.mpr ⟨hu.1, hu_lt⟩
    have hval : periodicCutoffMul f δ u = unitCutoff δ u * f u := by
      simp [periodicCutoffMul, hfr, min_eq_right hu.2, max_eq_right hu.1]
    rw [hval, show f u - unitCutoff δ u * f u = (1 - unitCutoff δ u) * f u by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (unitCutoff_le_one δ u))]
    have h1 : 1 - unitCutoff δ u ≤ 1 := by linarith [unitCutoff_nonneg δ u]
    calc (1 - unitCutoff δ u) * |f u|
        ≤ 1 * B := mul_le_mul h1 (hfb u hu) (abs_nonneg _) zero_le_one
      _ = B := one_mul B

private lemma abs_integral_sub_periodicCutoffMul_le {f : ℝ → ℝ} {B δ : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1))
    (hfb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ B) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 4) :
    |(∫ u in (0 : ℝ)..1, f u) - ∫ u in (0 : ℝ)..1, periodicCutoffMul f δ u| ≤ 2 * B * δ := by
  let g := periodicCutoffMul f δ
  have hg : Continuous g := continuous_periodicCutoffMul hf hδ
  have hint_fg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun u ↦ f u - g u) MeasureTheory.volume a b := fun a b ha hab hb ↦
    (hf.mono (fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)).intervalIntegrable_of_Icc hab
      |>.sub (hg.intervalIntegrable a b)
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc zero_le_one)
      (hg.intervalIntegrable 0 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_fg 0 (1 - δ) le_rfl (by linarith) (by linarith))
      (hint_fg (1 - δ) 1 (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_fg 0 δ le_rfl hδ.le (by linarith))
      (hint_fg δ (1 - δ) hδ.le (by linarith) (by linarith))]
  have hmid : ∫ u in δ..(1 - δ), (f u - g u) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_).trans (by simp)
    rw [Set.uIcc_of_le (by linarith : δ ≤ 1 - δ)]
    intro u hu
    rw [sub_eq_zero]
    exact (periodicCutoffMul_eq_of_mem_Icc_sub f hδ hu.1 hu.2).symm
  have hleft : |∫ u in (0 : ℝ)..δ, (f u - g u)| ≤ B * δ := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := B)
      (f := fun u ↦ f u - g u) (a := 0) (b := δ) fun u hu ↦ by
        rw [Set.uIoc_of_le hδ.le] at hu
        exact abs_sub_periodicCutoffMul_le hfb hδ ⟨hu.1.le, by linarith [hu.2]⟩
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hδ] using hnorm
  have hright : |∫ u in (1 - δ)..1, (f u - g u)| ≤ B * δ := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := B)
      (f := fun u ↦ f u - g u) (a := 1 - δ) (b := 1) fun u hu ↦ by
        rw [Set.uIoc_of_le (by linarith : 1 - δ ≤ 1)] at hu
        exact abs_sub_periodicCutoffMul_le hfb hδ ⟨by linarith [hu.1], hu.2⟩
    simpa only [Real.norm_eq_abs, sub_sub_cancel, abs_of_pos hδ] using hnorm
  rw [hmid, add_zero]
  calc |(∫ u in (0 : ℝ)..δ, (f u - g u)) + ∫ u in (1 - δ)..1, (f u - g u)|
      ≤ |∫ u in (0 : ℝ)..δ, (f u - g u)| + |∫ u in (1 - δ)..1, (f u - g u)| := abs_add_le _ _
    _ ≤ B * δ + B * δ := add_le_add hleft hright
    _ = 2 * B * δ := by ring

/-! ### Cesàro convergence for continuous observables on `[0, 1]` -/

/-- General Cesàro convergence modulo one for continuous observables on $[0, 1]$ (not requiring
$1$-periodicity): if $s : \mathbb{N} \to \mathbb{R}$ is equidistributed modulo $1$ and $f$ is
continuous on $[0, 1]$, then
$M^{-1} \sum_{n=1}^M f(\{s_n\}) \to \int_0^1 f(u)\,du$ as $M \to \infty$. -/
theorem tendsto_cesaro_of_isEquidistributedModOne_of_continuousOn {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (Int.fract (s n)))
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, f u)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  set B : ℝ := max C 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hfb : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f u| ≤ B := fun u hu ↦
    (hC u hu).trans (le_max_left C 1)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (1 / 4) (ε / (12 * B))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have h6Bδ : 6 * B * δ ≤ ε / 2 := by
    have hle : δ ≤ ε / (12 * B) := min_le_right _ _
    have h12 : δ * (12 * B) ≤ ε := (le_div_iff₀ (show (0 : ℝ) < 12 * B by positivity)).mp hle
    linarith
  let g : ℝ → ℝ := periodicCutoffMul f δ
  have hg_cont : Continuous g := continuous_periodicCutoffMul hf hδ_pos
  have hg_per : Function.Periodic g 1 := periodic_periodicCutoffMul f δ
  have hg_lim := (isEquidistributedModOne_iff_forall_periodic s).mp hs g hg_cont hg_per
  have hL_lim := (isEquidistributedModOne_iff s).mp hs 0 δ le_rfl hδ_pos (by linarith)
  have hR_lim := (isEquidistributedModOne_iff s).mp hs (1 - δ) 1 (by linarith) (by linarith) le_rfl
  have hev_g : ∀ᶠ M : ℕ in Filter.atTop,
      |(M : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 M, g (s n)) - ∫ u in (0 : ℝ)..1, g u| < ε / 4 := by
    filter_upwards [Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hg_lim (ε / 4) (by positivity))] with M hM
    simpa only [Real.dist_eq] using hM
  have hev_L : ∀ᶠ M : ℕ in Filter.atTop,
      (((Finset.Icc 1 M).filter fun n ↦
        0 ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ δ).card : ℝ) / (M : ℝ) < 2 * δ := by
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hL_lim δ hδ_pos)] with M hM
    rw [Real.dist_eq, sub_zero] at hM
    linarith [(abs_lt.mp hM).2]
  have hev_R : ∀ᶠ M : ℕ in Filter.atTop,
      (((Finset.Icc 1 M).filter fun n ↦
        1 - δ ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ 1).card : ℝ) / (M : ℝ) < 2 * δ := by
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hR_lim δ hδ_pos)] with M hM
    rw [Real.dist_eq, sub_sub_cancel] at hM
    linarith [(abs_lt.mp hM).2]
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hev_g.and (hev_L.and hev_R))
  refine ⟨M₀, fun M hM ↦ ?_⟩
  rcases hM₀ M hM with ⟨hMg, hML, hMR⟩
  have hsum_diff : |(M : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 M, f (Int.fract (s n))) -
        (M : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 M, g (s n))| ≤
      B * ((((Finset.Icc 1 M).filter fun n ↦
          0 ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ δ).card : ℝ) / (M : ℝ) +
        (((Finset.Icc 1 M).filter fun n ↦
          1 - δ ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ 1).card : ℝ) / (M : ℝ)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))]
    have hpt : ∀ n ∈ Finset.Icc 1 M, |f (Int.fract (s n)) - g (s n)| ≤
        (if 0 ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ δ then B else 0) +
        (if 1 - δ ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ 1 then B else 0) := fun n _ ↦ by
      set u := Int.fract (s n)
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      have hgu : g (s n) = g u := (periodicCutoffMul_fract f δ (s n)).symm
      rw [hgu]
      by_cases hmid : δ ≤ u ∧ u ≤ 1 - δ
      · dsimp only [g]
        rw [periodicCutoffMul_eq_of_mem_Icc_sub f hδ_pos hmid.1 hmid.2, sub_self, abs_zero]
        positivity
      · have hbd : |f u - g u| ≤ B := abs_sub_periodicCutoffMul_le hfb hδ_pos hu
        by_cases h1 : u ≤ δ
        · have hcond : 0 ≤ u ∧ u ≤ δ := ⟨hu.1, h1⟩
          simp only [hcond, and_self, ↓reduceIte]
          linarith [show 0 ≤ (if 1 - δ ≤ u ∧ u ≤ 1 then B else 0) by positivity]
        · have h2 : 1 - δ ≤ u := by
            push Not at hmid h1
            exact (hmid h1.le).le
          have hcond : 1 - δ ≤ u ∧ u ≤ 1 := ⟨h2, hu.2⟩
          simp only [hcond, and_self, ↓reduceIte]
          linarith [show 0 ≤ (if 0 ≤ u ∧ u ≤ δ then B else 0) by positivity]
    have hsum_le : |∑ n ∈ Finset.Icc 1 M, (f (Int.fract (s n)) - g (s n))| ≤
        B * (((Finset.Icc 1 M).filter fun n ↦
            0 ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ δ).card : ℝ) +
        B * (((Finset.Icc 1 M).filter fun n ↦
            1 - δ ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ 1).card : ℝ) := by
      calc |∑ n ∈ Finset.Icc 1 M, (f (Int.fract (s n)) - g (s n))|
          ≤ ∑ n ∈ Finset.Icc 1 M, |f (Int.fract (s n)) - g (s n)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 M,
              ((if 0 ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ δ then B else 0) +
               (if 1 - δ ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ 1 then B else 0)) :=
            Finset.sum_le_sum hpt
        _ = (∑ n ∈ Finset.Icc 1 M,
              if 0 ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ δ then B else 0) +
            (∑ n ∈ Finset.Icc 1 M,
              if 1 - δ ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ 1 then B else 0) :=
            Finset.sum_add_distrib
        _ = B * (((Finset.Icc 1 M).filter fun n ↦
              0 ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ δ).card : ℝ) +
            B * (((Finset.Icc 1 M).filter fun n ↦
              1 - δ ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ 1).card : ℝ) := by
            simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
            ring
    calc (M : ℝ)⁻¹ * |∑ n ∈ Finset.Icc 1 M, (f (Int.fract (s n)) - g (s n))|
        ≤ (M : ℝ)⁻¹ * (B * (((Finset.Icc 1 M).filter fun n ↦
              0 ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ δ).card : ℝ) +
            B * (((Finset.Icc 1 M).filter fun n ↦
              1 - δ ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ 1).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg M))
      _ = B * ((((Finset.Icc 1 M).filter fun n ↦
              0 ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ δ).card : ℝ) / (M : ℝ) +
            (((Finset.Icc 1 M).filter fun n ↦
              1 - δ ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ 1).card : ℝ) / (M : ℝ)) := by ring
  have hint_diff : |(∫ u in (0 : ℝ)..1, g u) - ∫ u in (0 : ℝ)..1, f u| ≤ 2 * B * δ := by
    rw [abs_sub_comm]
    exact abs_integral_sub_periodicCutoffMul_le hf hfb hδ_pos hδ_le
  have hsum_lt : |(M : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 M, f (Int.fract (s n))) -
      (M : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 M, g (s n))| < 4 * B * δ := by
    have hlt : B * ((((Finset.Icc 1 M).filter fun n ↦
          0 ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ δ).card : ℝ) / (M : ℝ) +
        (((Finset.Icc 1 M).filter fun n ↦
          1 - δ ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ 1).card : ℝ) / (M : ℝ)) <
        B * (2 * δ + 2 * δ) := mul_lt_mul_of_pos_left (add_lt_add hML hMR) hB_pos
    linarith
  rw [Real.dist_eq]
  have htri1 := abs_sub_le
    ((M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (Int.fract (s n)))
    ((M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, g (s n))
    (∫ u in (0 : ℝ)..1, f u)
  have htri2 := abs_sub_le
    ((M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, g (s n))
    (∫ u in (0 : ℝ)..1, g u)
    (∫ u in (0 : ℝ)..1, f u)
  linarith

/-- The ceiling-displacement sequence $N \mapsto \delta_N(p)$ is equidistributed modulo $1$ if and
only if $p$ is irrational. -/
theorem isEquidistributedModOne_ceilDisp_iff (p : ℝ) :
    IsEquidistributedModOne (fun N : ℕ ↦ ceilDisp N p) ↔ Irrational p := by
  have hcongr : IsEquidistributedModOne (fun N : ℕ ↦ ceilDisp N p) ↔
      IsEquidistributedModOne (fun N : ℕ ↦ -((N : ℝ) * p)) :=
    isEquidistributedModOne_congr fun N ↦ by
      rw [ceilDisp_eq_fract_neg, Int.fract_fract]
  rw [hcongr, isEquidistributedModOne_neg_iff, isEquidistributedModOne_nat_mul_iff]

/-- For every irrational $p \in \mathbb{R}$, the ceiling-displacement sequence
$N \mapsto \delta_N(p)$ is equidistributed modulo $1$. -/
theorem isEquidistributedModOne_ceilDisp_of_irrational {p : ℝ} (hp : Irrational p) :
    IsEquidistributedModOne (fun N : ℕ ↦ ceilDisp N p) :=
  (isEquidistributedModOne_ceilDisp_iff p).mpr hp

/-- For irrational $p \in \mathbb{R}$ and any $f$ continuous on $[0, 1]$, the Cesàro average
$M^{-1} \sum_{N=1}^M f(\delta_N(p))$ converges to $\int_0^1 f(u)\,du$. -/
theorem tendsto_cesaro_ceilDisp_of_irrational_of_continuousOn {p : ℝ} (hp : Irrational p)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ N ∈ Finset.Icc 1 M, f (ceilDisp N p))
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, f u)) := by
  simpa only [fract_ceilDisp] using
    tendsto_cesaro_of_isEquidistributedModOne_of_continuousOn
      (isEquidistributedModOne_ceilDisp_of_irrational hp) hf

/-- For irrational $p \in \mathbb{R}$ and any $j \ge 1$, the Cesàro average of the $j$-th
Bernoulli polynomial along the ceiling-displacement sequence tends to $0$. -/
theorem tendsto_cesaro_bernoulliFun_ceilDisp_of_irrational {p : ℝ} (hp : Irrational p)
    {j : ℕ} (hj : 1 ≤ j) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ N ∈ Finset.Icc 1 M, bernoulliFun j (ceilDisp N p))
      Filter.atTop (nhds 0) := by
  have h := tendsto_cesaro_ceilDisp_of_irrational_of_continuousOn hp
    (continuous_bernoulliFun (k := j)).continuousOn
  rwa [integral_bernoulliFun_eq_zero (by omega)] at h

/-! ### Rational periodicity, uniform grid bijection, and Raabe Cesàro averages -/

/-- For rational slope $p = a / b$ with $b > 0$, the ceiling displacement $N \mapsto \delta_N(a/b)$
is $b$-periodic in $N$. -/
theorem ceilDisp_add_period (N : ℕ) (a : ℤ) {b : ℕ} (hb : 0 < b) :
    ceilDisp (N + b) ((a : ℝ) / b) = ceilDisp N ((a : ℝ) / b) := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [ceilDisp_eq_fract_neg, ceilDisp_eq_fract_neg]
  have hshift : -(((N + b : ℕ) : ℝ) * ((a : ℝ) / b)) =
      -((N : ℝ) * ((a : ℝ) / b)) + ((-a : ℤ) : ℝ) := by
    push_cast
    field_simp [hb0]
    ring
  rw [hshift, Int.fract_add_intCast]

private lemma ceilDisp_rat_eq_emod (N : ℕ) (a : ℤ) {b : ℕ} (hb : 0 < b) :
    ceilDisp N ((a : ℝ) / b) = ((((-(N : ℤ) * a) % (b : ℤ)).toNat : ℝ) / (b : ℝ)) := by
  have hbZ : (0 : ℤ) < (b : ℤ) := mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  set m : ℤ := -(N : ℤ) * a
  set r : ℕ := (m % (b : ℤ)).toNat
  have hr_nn : 0 ≤ m % (b : ℤ) := Int.emod_nonneg m hbZ.ne'
  have hr_lt : m % (b : ℤ) < (b : ℤ) := Int.emod_lt_of_pos m hbZ
  have hr_cast : (r : ℤ) = m % (b : ℤ) := Int.toNat_of_nonneg hr_nn
  have hdiv : (m : ℝ) = (b : ℝ) * ((m / (b : ℤ) : ℤ) : ℝ) + (r : ℝ) := by
    exact_mod_cast (hr_cast ▸ (Int.mul_ediv_add_emod m (b : ℤ)).symm)
  have hfrac : -((N : ℝ) * ((a : ℝ) / b)) = (r : ℝ) / (b : ℝ) + ((m / (b : ℤ) : ℤ) : ℝ) := by
    have hm : -((N : ℝ) * ((a : ℝ) / b)) = (m : ℝ) / (b : ℝ) := by
      dsimp only [m]
      push_cast
      ring
    rw [hm, hdiv]
    field_simp [hb0]
    ring
  have hr_lt_nat : r < b := by omega
  have hr_mem : (r : ℝ) / (b : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (Nat.cast_pos.mpr hb)).mpr (mod_cast hr_lt_nat)⟩
  rw [ceilDisp_eq_fract_neg, hfrac, Int.fract_add_intCast, Int.fract_eq_self.mpr hr_mem]

/-- Uniform grid bijection over one full period: for coprime $a \in \mathbb{Z}$ and $b > 0$,
as $N$ ranges over $\{1, \dots, b\}$, the values $\delta_N(a / b)$ permute the uniform grid
$\{r / b : 0 \le r < b\}$. -/
theorem sum_Icc_ceilDisp_rat_eq_sum_range {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hcop : Nat.Coprime a.natAbs b) (f : ℝ → ℝ) :
    ∑ N ∈ Finset.Icc 1 b, f (ceilDisp N ((a : ℝ) / b)) =
      ∑ r ∈ Finset.range b, f ((r : ℝ) / b) := by
  have hbZ : (0 : ℤ) < (b : ℤ) := mod_cast hb
  let φ : ℕ → ℕ := fun N ↦ ((-(N : ℤ) * a) % (b : ℤ)).toNat
  have hsub : (Finset.Icc 1 b).image φ ⊆ Finset.range b := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨N, _, rfl⟩
    rw [Finset.mem_range]
    dsimp only [φ]
    have hnn := Int.emod_nonneg (-(N : ℤ) * a) hbZ.ne'
    have hlt := Int.emod_lt_of_pos (-(N : ℤ) * a) hbZ
    omega
  have hinj : Set.InjOn φ (Finset.Icc 1 b) := by
    intro N₁ hN₁ N₂ hN₂ hEq
    rw [Finset.mem_coe, Finset.mem_Icc] at hN₁ hN₂
    have hEqZ : (-(N₁ : ℤ) * a) % (b : ℤ) = (-(N₂ : ℤ) * a) % (b : ℤ) := by
      have h := congrArg (Nat.cast : ℕ → ℤ) hEq
      rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hbZ.ne'),
        Int.toNat_of_nonneg (Int.emod_nonneg _ hbZ.ne')] at h
    have hdvd_mul : (b : ℤ) ∣ ((N₂ : ℤ) - (N₁ : ℤ)) * a := by
      have hmod : (b : ℤ) ∣ (-(N₁ : ℤ) * a) - (-(N₂ : ℤ) * a) :=
        Int.ModEq.dvd hEqZ.symm
      simpa only [show (-(N₁ : ℤ) * a) - (-(N₂ : ℤ) * a) = ((N₂ : ℤ) - (N₁ : ℤ)) * a by ring]
        using hmod
    have hcopZ : IsCoprime (b : ℤ) a := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      simpa only [Int.gcd, Int.natAbs_natCast] using hcop.gcd_eq_one
    have hdvd : (b : ℤ) ∣ (N₂ : ℤ) - (N₁ : ℤ) :=
      hcopZ.dvd_of_dvd_mul_right hdvd_mul
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hklt | hkgt
      · have : (b : ℤ) * k ≤ -(b : ℤ) := by nlinarith
        omega
      · have : (b : ℤ) ≤ (b : ℤ) * k := by nlinarith
        omega
    subst hk0
    omega
  have him : (Finset.Icc 1 b).image φ = Finset.range b :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj]; simp)
  rw [← him, Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)]
  exact Finset.sum_congr rfl fun N _ ↦ congrArg f (ceilDisp_rat_eq_emod N a hb)

/-- Raabe period-average identity for Bernoulli polynomials along rational ceiling displacements:
for coprime $a \in \mathbb{Z}$ and $b > 0$,
$b^{-1} \sum_{N=1}^b B_j(\delta_N(a/b)) = b^{-j} B_j$. -/
theorem avg_Icc_bernoulliFun_ceilDisp_rat {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hcop : Nat.Coprime a.natAbs b) (j : ℕ) :
    (b : ℝ)⁻¹ * ∑ N ∈ Finset.Icc 1 b, bernoulliFun j (ceilDisp N ((a : ℝ) / b)) =
      ((b : ℝ) ^ j)⁻¹ * (bernoulli j : ℝ) := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [sum_Icc_ceilDisp_rat_eq_sum_range hb hcop (bernoulliFun j)]
  have hmul := bernoulliFun_mul j hb.ne' 0
  simp only [mul_zero, zero_add, bernoulliFun_eval_zero] at hmul
  have hpow0 : (b : ℝ) ^ j ≠ 0 := pow_ne_zero j hb0
  rw [hmul]
  field_simp [hb0, hpow0]

private lemma periodic_add_mul {b : ℕ} {g : ℕ → ℝ} (hg : ∀ N, g (N + b) = g N) (m N : ℕ) :
    g (N + m * b) = g N := by
  induction m with
  | zero => simp
  | succ m ih => rw [show N + (m + 1) * b = (N + m * b) + b by ring, hg, ih]

private lemma sum_Icc_one_add (k m : ℕ) (g : ℕ → ℝ) :
    ∑ N ∈ Finset.Icc 1 (k + m), g N =
      (∑ N ∈ Finset.Icc 1 k, g N) + ∑ j ∈ Finset.Icc 1 m, g (j + k) := by
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) (k + m)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rw [Finset.mem_Icc] at hx1 hx2
      omega
  have hunion : Finset.Icc 1 (k + m) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (k + m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    constructor
    · intro hx
      by_cases hle : x ≤ k
      · exact Or.inl ⟨hx.1, hle⟩
      · exact Or.inr ⟨by omega, hx.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨by omega, h2⟩
  have hshift : ∑ N ∈ Finset.Icc (k + 1) (k + m), g N = ∑ j ∈ Finset.Icc 1 m, g (j + k) := by
    refine Finset.sum_bij (fun N _ ↦ N - k) ?_ ?_ ?_ ?_
    · intro N hN; rw [Finset.mem_Icc] at hN ⊢; omega
    · intro N₁ hN₁ N₂ hN₂ h; rw [Finset.mem_Icc] at hN₁ hN₂; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro N hN; rw [Finset.mem_Icc] at hN; congr 1; omega
  rw [hunion, Finset.sum_union hdisj, hshift]

private lemma sum_Icc_periodic_mul {b : ℕ} {g : ℕ → ℝ} (hg : ∀ N, g (N + b) = g N) (q : ℕ) :
    ∑ N ∈ Finset.Icc 1 (q * b), g N = (q : ℝ) * ∑ N ∈ Finset.Icc 1 b, g N := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * b = q * b + b by ring, sum_Icc_one_add, ih]
    have hblock : ∑ j ∈ Finset.Icc 1 b, g (j + q * b) = ∑ j ∈ Finset.Icc 1 b, g j :=
      Finset.sum_congr rfl fun j _ ↦ periodic_add_mul hg q j
    rw [hblock]
    push_cast
    ring

/-- Cesàro convergence of a $b$-periodic real sequence: for $b > 0$ and $g(N + b) = g(N)$ for all
$N \in \mathbb{N}$, the Cesàro average $M^{-1} \sum_{N=1}^M g(N)$ converges to the period average
$b^{-1} \sum_{N=1}^b g(N)$. -/
theorem tendsto_cesaro_of_periodic {b : ℕ} (hb : 0 < b) {g : ℕ → ℝ}
    (hg : ∀ N, g (N + b) = g N) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ N ∈ Finset.Icc 1 M, g N)
      Filter.atTop (nhds ((b : ℝ)⁻¹ * ∑ N ∈ Finset.Icc 1 b, g N)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  set S : ℝ := ∑ N ∈ Finset.Icc 1 b, g N
  set C : ℝ := ∑ N ∈ Finset.Icc 1 b, |g N|
  have hS_le : |S| ≤ C := Finset.abs_sum_le_sum_abs _ _
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrhs : Filter.Tendsto (fun M : ℕ ↦ (2 * C) * (1 / (M : ℝ))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 * C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  set q : ℕ := M / b
  set r : ℕ := M % b
  have hM_eq : M = q * b + r := by
    have h := Nat.div_add_mod M b
    rw [mul_comm] at h
    exact h.symm
  have hr_lt : r < b := Nat.mod_lt M hb
  set R : ℝ := ∑ j ∈ Finset.Icc 1 r, g j
  have hR_le : |R| ≤ C := by
    calc |R| ≤ ∑ j ∈ Finset.Icc 1 r, |g j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 b, |g j| :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right hr_lt.le) (fun _ _ _ ↦ abs_nonneg _)
  have hsum : ∑ N ∈ Finset.Icc 1 M, g N = (q : ℝ) * S + R := by
    rw [hM_eq, sum_Icc_one_add, sum_Icc_periodic_mul hg q]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ periodic_add_mul hg q j
  have hM_real : (M : ℝ) = (q : ℝ) * (b : ℝ) + (r : ℝ) := by exact_mod_cast hM_eq
  have hdiff : (M : ℝ)⁻¹ * (∑ N ∈ Finset.Icc 1 M, g N) - (b : ℝ)⁻¹ * S =
      -(r : ℝ) / ((M : ℝ) * (b : ℝ)) * S + (M : ℝ)⁻¹ * R := by
    rw [hsum]
    field_simp [hM_pos.ne', hb_pos.ne']
    rw [hM_real]
    ring
  have hr_le_b : (r : ℝ) ≤ (b : ℝ) := by exact_mod_cast hr_lt.le
  have hterm1 : |-(r : ℝ) / ((M : ℝ) * (b : ℝ)) * S| ≤ C / (M : ℝ) := by
    rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg r),
      abs_of_pos (mul_pos hM_pos hb_pos)]
    have hdiv_le : (r : ℝ) / ((M : ℝ) * (b : ℝ)) ≤ 1 / (M : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hM_pos hb_pos) hM_pos]
      nlinarith
    calc (r : ℝ) / ((M : ℝ) * (b : ℝ)) * |S|
        ≤ (1 / (M : ℝ)) * C := mul_le_mul hdiv_le hS_le (abs_nonneg S) (by positivity)
      _ = C / (M : ℝ) := by ring
  have hterm2 : |(M : ℝ)⁻¹ * R| ≤ C / (M : ℝ) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    calc (M : ℝ)⁻¹ * |R| ≤ (M : ℝ)⁻¹ * C := mul_le_mul_of_nonneg_left hR_le (by positivity)
      _ = C / (M : ℝ) := by ring
  rw [Real.norm_eq_abs, hdiff]
  calc |-(r : ℝ) / ((M : ℝ) * (b : ℝ)) * S + (M : ℝ)⁻¹ * R|
      ≤ |-(r : ℝ) / ((M : ℝ) * (b : ℝ)) * S| + |(M : ℝ)⁻¹ * R| := abs_add_le _ _
    _ ≤ C / (M : ℝ) + C / (M : ℝ) := add_le_add hterm1 hterm2
    _ = 2 * C * (1 / (M : ℝ)) := by ring

/-- Cesàro convergence along rational ceiling displacements: for coprime $a \in \mathbb{Z}$,
$b > 0$, and any function $f : \mathbb{R} \to \mathbb{R}$,
$M^{-1} \sum_{N=1}^M f(\delta_N(a/b)) \to b^{-1} \sum_{r=0}^{b-1} f(r / b)$. -/
theorem tendsto_cesaro_ceilDisp_rat {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hcop : Nat.Coprime a.natAbs b) (f : ℝ → ℝ) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ N ∈ Finset.Icc 1 M, f (ceilDisp N ((a : ℝ) / b)))
      Filter.atTop (nhds ((b : ℝ)⁻¹ * ∑ r ∈ Finset.range b, f ((r : ℝ) / b))) := by
  rw [← sum_Icc_ceilDisp_rat_eq_sum_range hb hcop f]
  exact tendsto_cesaro_of_periodic hb fun N ↦ congrArg f (ceilDisp_add_period N a hb)

/-- Cesàro limit of Bernoulli polynomials along rational ceiling displacements: for coprime
$a \in \mathbb{Z}$, $b > 0$, and every $j \in \mathbb{N}$,
$M^{-1} \sum_{N=1}^M B_j(\delta_N(a/b)) \to b^{-j} B_j$. -/
theorem tendsto_cesaro_bernoulliFun_ceilDisp_rat {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hcop : Nat.Coprime a.natAbs b) (j : ℕ) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ N ∈ Finset.Icc 1 M, bernoulliFun j (ceilDisp N ((a : ℝ) / b)))
      Filter.atTop (nhds (((b : ℝ) ^ j)⁻¹ * (bernoulli j : ℝ))) := by
  rw [← avg_Icc_bernoulliFun_ceilDisp_rat hb hcop j]
  exact tendsto_cesaro_of_periodic hb fun N ↦
    congrArg (bernoulliFun j) (ceilDisp_add_period N a hb)

end Real
