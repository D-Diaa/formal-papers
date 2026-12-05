module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.Padics.Measure.AmiceTransform
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.NumberTheory.Padics.Measure.Moments
public import TauCeti.NumberTheory.Padics.Measure.PhiPsi
public import TauCeti.NumberTheory.Padics.Measure.Units.Basic
public import TauCeti.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.PowerSeries.MahlerDerivation
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
public import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Cyclotomic Amice–Mellin Transform and Analytic Iwasawa Power-Series Algebras

This module develops logarithmic growth-order analytic power series on the open unit disc and the
cyclotomic differential calculus on formal and bounded analytic power series over ultrametric
fields (the companion module `TemperedDistributions` links these spaces to
`TauCeti.LocallyAnalyticDistribution` via the Amice–Vélu / Colmez equivalence):

* `SyntomicRegulator.HasLogGrowthOrder`: logarithmic growth order $h$ on $K\llbracket X \rrbracket$,
  proving convergence on the open unit disc (`PowerSeries.OnOpenDisc`), submodule structure
  (`logGrowthSubmodule`), multiplicative growth-order grading under Cauchy products in ultrametric
  fields, the bounded Iwasawa algebra `boundedSeriesSubalgebra`, and sharp order-$1$ growth of
  $\log(1 + X)$ over $\mathbb{Q}_p$.
* Cyclotomic Frobenius $\varphi(f)(X) = f((1+X)^p - 1)$ (`frobSeries`), $\Gamma$-action
  $\sigma_\gamma(f)(X) = f((1+X)^\gamma - 1)$ (`gammaActSeries`), logarithmic coordinate
  isomorphism `expCoordEquiv` conjugating $\partial = (1+X)\frac{d}{dX}$ to $\frac{d}{dt}$,
  the Mellin–Euler operator $\nabla = \log(1+X)\,\partial$ (`mellinNabla`) and Perrin-Riou
  differential product $\Delta_h = \prod_{i=0}^{h-1} (\nabla - i) = \log(1+X)^h \partial^h$
  (`mellinDelta`), together with $\psi$ left-inverse to $\varphi$ and Mellin projection onto
  $(\cdot)^{\psi = 0}$ over both $\mathbb{Z}_p\llbracket X \rrbracket$ and
  $\Lambda_{\mathbb{Q}_p} = \mathcal{H}_0(\mathbb{Q}_p)$.

## References

* B. Perrin-Riou (1994), *Théorie d'Iwasawa des représentations $p$-adiques sur un corps local*,
  Invent. Math. 115, 81–161.
* P. Colmez (1998), *Théorie d'Iwasawa des représentations de de Rham d'un corps local*,
  Ann. of Math. (2) 148, 485–571.
* L. Berger (2003), *Bloch and Kato's exponential map: three explicit formulas*,
  Doc. Math. Extra Vol. Kazuya Kato, 99–129.
-/

public section

noncomputable section

open scoped PowerSeries
open AbstractMeasure PowerSeries

namespace SyntomicRegulator

private theorem exists_prime_pow_gt (p : ℕ) [hp : Fact p.Prime] (C : ℝ) :
    ∃ k : ℕ, C < (p : ℝ) ^ k := by
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  have hk_le : (k : ℝ) ≤ (p : ℝ) ^ k :=
    (by exact_mod_cast Nat.lt_two_pow_self.le : (k : ℝ) ≤ (2 : ℝ) ^ k).trans
      (pow_le_pow_left₀ (by norm_num) hp_ge2 k)
  exact ⟨k, hk.trans_le hk_le⟩

/-! ### Logarithmic growth order $h$ analytic power series -/

/-- A formal power series $f(X) = \sum_{n \ge 0} a_n X^n \in K\llbracket X \rrbracket$ has
logarithmic growth order $h \in \mathbb{R}$ if there exists $C \ge 0$ such that
$\|a_n\| \le C (n + 1)^h$ for all $n \in \mathbb{N}$. -/
def HasLogGrowthOrder (K : Type*) [NormedField K] (h : ℝ) (f : K⟦X⟧) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖PowerSeries.coeff n f‖ ≤ C * ((n : ℝ) + 1) ^ h

theorem hasLogGrowthOrder_def (K : Type*) [NormedField K] (h : ℝ) (f : K⟦X⟧) :
    HasLogGrowthOrder K h f =
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖PowerSeries.coeff n f‖ ≤ C * ((n : ℝ) + 1) ^ h) := by
  rfl

theorem hasLogGrowthOrder_iff {K : Type*} [NormedField K] {h : ℝ} {f : K⟦X⟧} :
    HasLogGrowthOrder K h f ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖PowerSeries.coeff n f‖ ≤ C * ((n : ℝ) + 1) ^ h := by
  rfl

section LogGrowthOrder

variable {K : Type*} [NormedField K]

theorem HasLogGrowthOrder.mono {h₁ h₂ : ℝ} {f : K⟦X⟧}
    (hf : HasLogGrowthOrder K h₁ f) (hle : h₁ ≤ h₂) :
    HasLogGrowthOrder K h₂ f := by
  rcases hf with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun n ↦ (hbound n).trans ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hle) hC

@[simp]
theorem hasLogGrowthOrder_zero (h : ℝ) : HasLogGrowthOrder K h (0 : K⟦X⟧) :=
  ⟨0, le_rfl, fun _ ↦ by simp⟩

theorem hasLogGrowthOrder_C (h : ℝ) (a : K) :
    HasLogGrowthOrder K h (PowerSeries.C a) := by
  refine ⟨‖a‖, norm_nonneg a, fun n ↦ ?_⟩
  cases n with
  | zero => simp
  | succ m => simp only [PowerSeries.coeff_succ_C, norm_zero]; positivity

theorem hasLogGrowthOrder_one (h : ℝ) : HasLogGrowthOrder K h (1 : K⟦X⟧) := by
  simpa using hasLogGrowthOrder_C (K := K) h 1

theorem hasLogGrowthOrder_X (h : ℝ) (hh : 0 ≤ h) :
    HasLogGrowthOrder K h (PowerSeries.X : K⟦X⟧) := by
  refine ⟨1, zero_le_one, fun n ↦ ?_⟩
  rcases eq_or_ne n 1 with rfl | hn
  · simp only [PowerSeries.coeff_one_X, norm_one, one_mul, Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) hh
  · simp only [PowerSeries.coeff_X, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hn), norm_zero]
    positivity

theorem hasLogGrowthOrder_monomial (h : ℝ) (hh : 0 ≤ h) (m : ℕ) (a : K) :
    HasLogGrowthOrder K h (PowerSeries.monomial m a) := by
  refine ⟨‖a‖, norm_nonneg a, fun n ↦ ?_⟩
  rw [PowerSeries.coeff_monomial]
  split_ifs
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_rpow hn1 hh) (norm_nonneg a)
  · simp only [norm_zero]; positivity

theorem HasLogGrowthOrder.add {h : ℝ} {f g : K⟦X⟧}
    (hf : HasLogGrowthOrder K h f) (hg : HasLogGrowthOrder K h g) :
    HasLogGrowthOrder K h (f + g) := by
  rcases hf with ⟨C₁, hC₁, hf⟩; rcases hg with ⟨C₂, hC₂, hg⟩
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun n ↦ ?_⟩
  rw [map_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf n) (hg n))

theorem HasLogGrowthOrder.neg {h : ℝ} {f : K⟦X⟧} (hf : HasLogGrowthOrder K h f) :
    HasLogGrowthOrder K h (-f) := by
  rcases hf with ⟨C, hC, hf⟩
  exact ⟨C, hC, fun n ↦ by simpa using hf n⟩

theorem HasLogGrowthOrder.sub {h : ℝ} {f g : K⟦X⟧}
    (hf : HasLogGrowthOrder K h f) (hg : HasLogGrowthOrder K h g) :
    HasLogGrowthOrder K h (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem HasLogGrowthOrder.smul {h : ℝ} (c : K) {f : K⟦X⟧} (hf : HasLogGrowthOrder K h f) :
    HasLogGrowthOrder K h (c • f) := by
  rcases hf with ⟨C, hC, hf⟩
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun n ↦ ?_⟩
  rw [map_smul, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf n) (norm_nonneg c)

/-- Ultrametric multiplicative grading of logarithmic growth orders: if $f \in \mathcal{H}_{h_1}$
and $g \in \mathcal{H}_{h_2}$ with $h_1, h_2 \ge 0$, then $f g \in \mathcal{H}_{h_1 + h_2}$. -/
theorem HasLogGrowthOrder.mul [IsUltrametricDist K] {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    {f g : K⟦X⟧} (hf : HasLogGrowthOrder K h₁ f) (hg : HasLogGrowthOrder K h₂ g) :
    HasLogGrowthOrder K (h₁ + h₂) (f * g) := by
  rcases hf with ⟨C₁, hC₁, hf⟩; rcases hg with ⟨C₂, hC₂, hg⟩
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun n ↦ ?_⟩
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have hp1 : (p.1 : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (by omega) 1
  have hp2 : (p.2 : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (by omega) 1
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc
    ‖PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖
        = ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖ := norm_mul _ _
    _ ≤ (C₁ * ((p.1 : ℝ) + 1) ^ h₁) * (C₂ * ((p.2 : ℝ) + 1) ^ h₂) :=
        mul_le_mul (hf p.1) (hg p.2) (norm_nonneg _) (by positivity)
    _ ≤ (C₁ * ((n : ℝ) + 1) ^ h₁) * (C₂ * ((n : ℝ) + 1) ^ h₂) := by gcongr
    _ = C₁ * C₂ * (((n : ℝ) + 1) ^ h₁ * ((n : ℝ) + 1) ^ h₂) := by ring
    _ = C₁ * C₂ * ((n : ℝ) + 1) ^ (h₁ + h₂) := by rw [← Real.rpow_add hn_pos]

theorem HasLogGrowthOrder.pow [IsUltrametricDist K] {h : ℝ} (hh : 0 ≤ h) {f : K⟦X⟧}
    (hf : HasLogGrowthOrder K h f) :
    ∀ m : ℕ, HasLogGrowthOrder K ((m : ℝ) * h) (f ^ m)
  | 0 => by simpa using hasLogGrowthOrder_one (K := K) 0
  | m + 1 => by
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (hf.pow hh m).mul (mul_nonneg (Nat.cast_nonneg m) hh) hh hf

/-- Every formal power series of logarithmic growth order $h \in \mathbb{R}$ converges analytically
on the open unit disc $B(0, 1)$. -/
theorem HasLogGrowthOrder.onOpenDisc {h : ℝ} {f : K⟦X⟧}
    (hf : HasLogGrowthOrder K h f) :
    f.OnOpenDisc 1 := by
  rw [PowerSeries.onOpenDisc_iff]
  intro r hr0 hr1
  rcases hf with ⟨C, hC, hbound⟩
  rw [PowerSeries.isRestricted_iff, Nat.cofinite_eq_atTop]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ ⌈h⌉₊ * r ^ n)
      Filter.atTop (nhds 0) := by
    have hshift := (tendsto_pow_const_mul_const_pow_of_lt_one ⌈h⌉₊ hr0.le hr1).comp
      (Filter.tendsto_add_atTop_nat 1)
    have hdiv := hshift.div_const r
    rw [zero_div] at hdiv
    refine hdiv.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hr0.ne', Nat.cast_add, Nat.cast_one]
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) (by simpa using hlim.const_mul C)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow : ((n : ℝ) + 1) ^ h ≤ ((n : ℝ) + 1) ^ ⌈h⌉₊ := by
    simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil h)
  calc
    ‖PowerSeries.coeff n f‖ * r ^ n ≤ (C * ((n : ℝ) + 1) ^ h) * r ^ n :=
      mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg hr0.le n)
    _ ≤ (C * ((n : ℝ) + 1) ^ ⌈h⌉₊) * r ^ n := by gcongr
    _ = C * (((n : ℝ) + 1) ^ ⌈h⌉₊ * r ^ n) := by ring

/-- Boundedness of coefficients coincides with logarithmic growth order $0$. -/
theorem hasLogGrowthOrder_zero_iff_bddAbove {f : K⟦X⟧} :
    HasLogGrowthOrder K 0 f ↔ BddAbove (Set.range fun n : ℕ ↦ ‖PowerSeries.coeff n f‖) := by
  constructor
  · rintro ⟨C, _, hC⟩
    exact ⟨C, by rintro _ ⟨n, rfl⟩; simpa using hC n⟩
  · rintro ⟨C, hC⟩
    exact ⟨max C 0, le_max_right _ _, fun n ↦ by
      simpa using (hC ⟨n, rfl⟩ : ‖PowerSeries.coeff n f‖ ≤ C).trans (le_max_left C 0)⟩

end LogGrowthOrder

/-- The $K$-submodule $\mathcal{H}_h(K) \subseteq \mathcal{H}(K)$ of analytic power series on the
open unit disc of logarithmic growth order $h$. -/
def logGrowthSubmodule (K : Type*) [NormedField K] (h : ℝ) :
    Submodule K (PowerSeries.OnOpenDisc.subring K 1) where
  carrier := {f | HasLogGrowthOrder K h (f : K⟦X⟧)}
  zero_mem' := hasLogGrowthOrder_zero h
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

@[simp]
theorem mem_logGrowthSubmodule_iff {K : Type*} [NormedField K] {h : ℝ}
    {f : PowerSeries.OnOpenDisc.subring K 1} :
    f ∈ logGrowthSubmodule K h ↔ HasLogGrowthOrder K h (f : K⟦X⟧) := by
  rfl

/-- The bounded open-disc analytic algebra $\Lambda_K = \mathcal{H}_0(K)$ over an ultrametric
normed field $K$. -/
def boundedSeriesSubalgebra (K : Type*) [NormedField K] [IsUltrametricDist K] :
    Subalgebra K (PowerSeries.OnOpenDisc.subring K 1) where
  carrier := {f | HasLogGrowthOrder K 0 (f : K⟦X⟧)}
  mul_mem' hf hg := by simpa using hf.mul le_rfl le_rfl hg
  one_mem' := hasLogGrowthOrder_one 0
  add_mem' hf hg := hf.add hg
  zero_mem' := hasLogGrowthOrder_zero 0
  algebraMap_mem' a := hasLogGrowthOrder_C 0 a

@[simp]
theorem mem_boundedSeriesSubalgebra_iff {K : Type*} [NormedField K] [IsUltrametricDist K]
    {f : PowerSeries.OnOpenDisc.subring K 1} :
    f ∈ boundedSeriesSubalgebra K ↔ HasLogGrowthOrder K 0 (f : K⟦X⟧) := by
  rfl

section LogGrowthOrder

variable {K : Type*} [NormedField K]

/-- In an ultrametric field whose integers have norm $\le 1$, the cyclotomic differential operator
$\partial = (1 + X)\frac{d}{dX}$ (`PowerSeries.mahlerDerivation`) preserves logarithmic growth
order $h \ge 0$. -/
theorem HasLogGrowthOrder.mahlerDerivation [IsUltrametricDist K]
    (hnat : ∀ n : ℕ, ‖(n : K)‖ ≤ 1) {h : ℝ} (hh : 0 ≤ h) {f : K⟦X⟧}
    (hf : HasLogGrowthOrder K h f) :
    HasLogGrowthOrder K h (PowerSeries.mahlerDerivation K f) := by
  rcases hf with ⟨C, hC, hf⟩
  refine ⟨C * (2 : ℝ) ^ h, mul_nonneg hC (by positivity), fun n ↦ ?_⟩
  rw [PowerSeries.coeff_mahlerDerivation]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · have hstep : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : (((n + 1 : ℕ) : ℝ) + 1) ^ h ≤ (2 : ℝ) ^ h * ((n : ℝ) + 1) ^ h :=
      (Real.rpow_le_rpow (by positivity) hstep hh).trans_eq
        (Real.mul_rpow (by norm_num) (by positivity))
    calc
      ‖((n : K) + 1) * PowerSeries.coeff (n + 1) f‖
          = ‖((n + 1 : ℕ) : K)‖ * ‖PowerSeries.coeff (n + 1) f‖ := by
            rw [Nat.cast_add, Nat.cast_one, norm_mul]
      _ ≤ 1 * ‖PowerSeries.coeff (n + 1) f‖ :=
            mul_le_mul_of_nonneg_right (hnat (n + 1)) (norm_nonneg _)
      _ ≤ C * (((n + 1 : ℕ) : ℝ) + 1) ^ h := by rw [one_mul]; exact hf (n + 1)
      _ ≤ C * ((2 : ℝ) ^ h * ((n : ℝ) + 1) ^ h) := mul_le_mul_of_nonneg_left hpow hC
      _ = C * (2 : ℝ) ^ h * ((n : ℝ) + 1) ^ h := by ring
  · have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ h := Real.one_le_rpow (by norm_num) hh
    calc
      ‖(n : K) * PowerSeries.coeff n f‖ = ‖(n : K)‖ * ‖PowerSeries.coeff n f‖ := norm_mul _ _
      _ ≤ 1 * ‖PowerSeries.coeff n f‖ := mul_le_mul_of_nonneg_right (hnat n) (norm_nonneg _)
      _ ≤ C * ((n : ℝ) + 1) ^ h := by rw [one_mul]; exact hf n
      _ ≤ C * (2 : ℝ) ^ h * ((n : ℝ) + 1) ^ h :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC h2) (by positivity)

theorem HasLogGrowthOrder.iterate_mahlerDerivation [IsUltrametricDist K]
    (hnat : ∀ n : ℕ, ‖(n : K)‖ ≤ 1) {h : ℝ} (hh : 0 ≤ h) {f : K⟦X⟧}
    (hf : HasLogGrowthOrder K h f) :
    ∀ k : ℕ, HasLogGrowthOrder K h ((PowerSeries.mahlerDerivation K)^[k] f)
  | 0 => hf
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (hf.iterate_mahlerDerivation hnat hh k).mahlerDerivation hnat hh

end LogGrowthOrder

section PadicLogGrowth

variable (p : ℕ) [hp : Fact p.Prime]

theorem padic_norm_natCast_le_one (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  rw [← PadicInt.coe_natCast]
  exact PadicInt.norm_le_one (n : ℤ_[p])

/-- Every integral power series $f \in \mathbb{Z}_p\llbracket X \rrbracket$ maps to a bounded
analytic power series in $\mathcal{H}_0(\mathbb{Q}_p)$. -/
theorem hasLogGrowthOrder_zero_map_padicInt (f : ℤ_[p]⟦X⟧) :
    HasLogGrowthOrder ℚ_[p] 0 (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) f) := by
  refine ⟨1, zero_le_one, fun n ↦ ?_⟩
  rw [PowerSeries.coeff_map, Real.rpow_zero, mul_one]
  exact PadicInt.norm_le_one _

/-- The formal $p$-adic logarithm $\log(1 + X) \in \mathbb{Q}_p\llbracket X \rrbracket$ has
logarithmic growth order $1$. -/
theorem hasLogGrowthOrder_one_log_padic :
    HasLogGrowthOrder ℚ_[p] 1 (PowerSeries.log ℚ_[p]) := by
  refine ⟨1, zero_le_one, fun n ↦ ?_⟩
  rw [Real.rpow_one, one_mul]
  cases n with
  | zero => simp [PowerSeries.coeff_log]
  | succ m =>
    have hm_ne : ((m + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hinv : ‖((m + 1 : ℕ) : ℚ_[p])⁻¹‖ ≤ ((m + 1 : ℕ) : ℝ) := by
      rw [norm_inv, Padic.norm_eq_zpow_neg_valuation hm_ne, Padic.valuation_natCast,
        zpow_neg, zpow_natCast, inv_inv]
      exact_mod_cast Nat.le_of_dvd (Nat.succ_pos m) (pow_multiplicity_dvd p (m + 1))
    exact (PowerSeries.norm_coeff_log_le (m + 1)).trans (hinv.trans (by linarith))

/-- Sharpness witness: $\log(1 + X) \in \mathbb{Q}_p\llbracket X \rrbracket$ does **not** have
logarithmic growth order $0$ (its coefficients are unbounded in $\mathbb{Q}_p$). -/
theorem not_hasLogGrowthOrder_zero_log_padic :
    ¬ HasLogGrowthOrder ℚ_[p] 0 (PowerSeries.log ℚ_[p]) := by
  rintro ⟨C, _, hC⟩
  obtain ⟨k, hpow_gt⟩ := exists_prime_pow_gt p C
  have hbound := hC (p ^ k)
  rw [Real.rpow_zero, mul_one] at hbound
  have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.out.ne_zero
  have hcoeff : PowerSeries.coeff (p ^ k) (PowerSeries.log ℚ_[p]) =
      ((-1 : ℚ_[p]) ^ (p ^ k + 1)) / ((p : ℚ_[p]) ^ k) := by
    rw [PowerSeries.coeff_log, ite_eq_right_iff.mpr (fun h ↦ absurd h hpk_ne)]
    simp [map_div₀, map_pow, map_neg, map_one]
  rw [hcoeff, norm_div, norm_pow, norm_neg, norm_one, one_pow, Padic.norm_p_pow,
    zpow_neg, zpow_natCast, one_div, inv_inv] at hbound
  linarith

end PadicLogGrowth

/-! ### Cyclotomic Frobenius $\varphi$, $\Gamma$-action, $\nabla$, and $\Delta_h$ -/

section CyclotomicOperators

/-- `HasSubst` witness for $(1 + X)^p - 1$ over any commutative ring $R$. -/
theorem hasSubst_frobParam (p : ℕ) (R : Type*) [CommRing R] :
    PowerSeries.HasSubst ((1 + PowerSeries.X : R⟦X⟧) ^ p - 1) := by
  refine PowerSeries.HasSubst.of_constantCoeff_zero ?_
  change PowerSeries.constantCoeff ((1 + PowerSeries.X : R⟦X⟧) ^ p - 1) = 0
  rw [map_sub, map_pow, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_pow, sub_self]

/-- The cyclotomic Frobenius endomorphism $\varphi(f)(X) = f((1 + X)^p - 1)$ on
$R\llbracket X \rrbracket$. -/
def frobSeries (p : ℕ) (R : Type*) [CommRing R] : R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  PowerSeries.substAlgHom (hasSubst_frobParam p R)

theorem frobSeries_def (p : ℕ) (R : Type*) [CommRing R] (f : R⟦X⟧) :
    frobSeries p R f = f.subst ((1 + PowerSeries.X : R⟦X⟧) ^ p - 1) :=
  congrFun (PowerSeries.coe_substAlgHom (hasSubst_frobParam p R)) f

@[simp]
theorem frobSeries_X (p : ℕ) (R : Type*) [CommRing R] :
    frobSeries p R PowerSeries.X = (1 + PowerSeries.X : R⟦X⟧) ^ p - 1 :=
  PowerSeries.substAlgHom_X (hasSubst_frobParam p R)

@[simp]
theorem frobSeries_one_add_X (p : ℕ) (R : Type*) [CommRing R] :
    frobSeries p R (1 + PowerSeries.X) = (1 + PowerSeries.X : R⟦X⟧) ^ p := by
  rw [map_add, map_one, frobSeries_X, add_sub_cancel]

@[simp]
theorem constantCoeff_frobSeries (p : ℕ) (R : Type*) [CommRing R] (f : R⟦X⟧) :
    PowerSeries.constantCoeff (frobSeries p R f) = PowerSeries.constantCoeff f := by
  have h0 : PowerSeries.constantCoeff ((1 + PowerSeries.X : R⟦X⟧) ^ p - 1) = 0 := by
    rw [map_sub, map_pow, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_pow,
      sub_self]
  rw [frobSeries_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_subst_eq_sum_range f h0]
  simp

theorem map_frobSeries (p : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : R⟦X⟧) :
    PowerSeries.map φ (frobSeries p R f) = frobSeries p S (PowerSeries.map φ f) := by
  ext n
  have h0R : PowerSeries.constantCoeff ((1 + PowerSeries.X : R⟦X⟧) ^ p - 1) = 0 := by
    rw [map_sub, map_pow, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_pow,
      sub_self]
  have h0S : PowerSeries.constantCoeff ((1 + PowerSeries.X : S⟦X⟧) ^ p - 1) = 0 := by
    rw [map_sub, map_pow, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_pow,
      sub_self]
  rw [PowerSeries.coeff_map, frobSeries_def, frobSeries_def,
    PowerSeries.coeff_subst_eq_sum_range f h0R,
    PowerSeries.coeff_subst_eq_sum_range (PowerSeries.map φ f) h0S, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : PowerSeries.map φ (((1 + PowerSeries.X : R⟦X⟧) ^ p - 1) ^ k) =
      ((1 + PowerSeries.X : S⟦X⟧) ^ p - 1) ^ k := by
    rw [map_pow, map_sub, map_pow, map_add, map_one, PowerSeries.map_X]
  rw [smul_eq_mul, smul_eq_mul, map_mul, PowerSeries.coeff_map,
    ← PowerSeries.coeff_map (f := φ) n (((1 + PowerSeries.X : R⟦X⟧) ^ p - 1) ^ k), hpow]

/-- Cyclotomic group action $\sigma_\gamma(f)(X) = f((1 + X)^\gamma - 1)$ for a binomial ring $R$
and $\gamma \in R$ (in particular $\gamma \in \mathbb{Z}_p^\times$ or $\mathbb{Q}_p^\times$). -/
def gammaActSeries (R : Type*) [CommRing R] [BinomialRing R] (γ : R) : R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  PowerSeries.substAlgHom (TauCeti.hasSubst_binomialSeries_sub_one (R := R) (S := R) γ)

theorem gammaActSeries_def (R : Type*) [CommRing R] [BinomialRing R] (γ : R) (f : R⟦X⟧) :
    gammaActSeries R γ f = f.subst (PowerSeries.binomialSeries R γ - 1) :=
  congrFun (PowerSeries.coe_substAlgHom
    (TauCeti.hasSubst_binomialSeries_sub_one (R := R) (S := R) γ)) f

@[simp]
theorem gammaActSeries_X (R : Type*) [CommRing R] [BinomialRing R] (γ : R) :
    gammaActSeries R γ PowerSeries.X = PowerSeries.binomialSeries R γ - 1 :=
  PowerSeries.substAlgHom_X (TauCeti.hasSubst_binomialSeries_sub_one (R := R) (S := R) γ)

@[simp]
theorem gammaActSeries_one_add_X (R : Type*) [CommRing R] [BinomialRing R] (γ : R) :
    gammaActSeries R γ (1 + PowerSeries.X) = PowerSeries.binomialSeries R γ := by
  rw [map_add, map_one, gammaActSeries_X, add_sub_cancel]

theorem gammaActSeries_natCast (R : Type*) [CommRing R] [BinomialRing R] (m : ℕ) (f : R⟦X⟧) :
    gammaActSeries R (m : R) f = frobSeries m R f := by
  rw [gammaActSeries_def, frobSeries_def, PowerSeries.binomialSeries_nat]

theorem mahlerDerivation_binomialSeries (R : Type*) [CommRing R] [BinomialRing R] (γ : R) :
    PowerSeries.mahlerDerivation R (PowerSeries.binomialSeries R γ) =
      PowerSeries.C γ * PowerSeries.binomialSeries R γ := by
  ext n
  rw [PowerSeries.coeff_mahlerDerivation, PowerSeries.coeff_C_mul]
  simp only [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
  have hsmul := Ring.choose_smul_choose γ (Nat.le_succ n)
  have hsub : n.succ - n = 1 := by omega
  rw [Nat.choose_succ_self_right, hsub, Ring.choose_one_right,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsmul
  change ((n : R) + 1) * Ring.choose γ n.succ + (n : R) * Ring.choose γ n = γ * Ring.choose γ n
  rw [hsmul]; ring

private theorem subst_X_self {R : Type*} [CommRing R] (f : R⟦X⟧) :
    f.subst (PowerSeries.X : R⟦X⟧) = f := by
  have h0 : PowerSeries.constantCoeff (PowerSeries.X : R⟦X⟧) = 0 := PowerSeries.constantCoeff_X
  ext n
  rw [PowerSeries.coeff_subst_eq_sum_range f h0, Finset.sum_eq_single n]
  · simp [PowerSeries.coeff_X_pow]
  · intro k _ hkn
    rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hkn), smul_zero]
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

theorem gammaActSeries_one (R : Type*) [CommRing R] [BinomialRing R] (f : R⟦X⟧) :
    gammaActSeries R 1 f = f := by
  have h1 : PowerSeries.binomialSeries R (1 : R) - 1 = (PowerSeries.X : R⟦X⟧) := by
    have := PowerSeries.binomialSeries_nat (R := R) (A := R) 1
    simp only [Nat.cast_one, pow_one] at this
    rw [this, add_sub_cancel_left]
  rw [gammaActSeries_def, h1, subst_X_self]

/-- The logarithmic coordinate algebra isomorphism
$\Phi_{\exp} : A\llbracket X \rrbracket \xrightarrow{\sim} A\llbracket X \rrbracket$ sending
$f(X) \mapsto f(\exp(X) - 1)$ with inverse $h(t) \mapsto h(\log(1 + X))$. -/
def expCoordEquiv (A : Type*) [CommRing A] [Algebra ℚ A] : A⟦X⟧ ≃ₐ[A] A⟦X⟧ where
  toFun f := f.subst (PowerSeries.exp A - 1)
  invFun h := h.subst (PowerSeries.log A)
  left_inv f := by
    dsimp only
    rw [PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one
      PowerSeries.HasSubst.log]
    have hsub : (PowerSeries.exp A - 1).subst (PowerSeries.log A) = PowerSeries.X := by
      rw [PowerSeries.subst_sub PowerSeries.HasSubst.log, PowerSeries.subst_exp_log,
        PowerSeries.subst_one, add_sub_cancel_left]
    rw [hsub, subst_X_self]
  right_inv h := by
    dsimp only
    rw [PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log
      PowerSeries.HasSubst.exp_sub_one, PowerSeries.subst_log_exp_sub_one, subst_X_self]
  map_mul' f g := PowerSeries.subst_mul PowerSeries.HasSubst.exp_sub_one f g
  map_add' f g := PowerSeries.subst_add PowerSeries.HasSubst.exp_sub_one f g
  commutes' a := PowerSeries.subst_C a

section ExpCoord
variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem expCoordEquiv_apply (f : A⟦X⟧) :
    expCoordEquiv A f = f.subst (PowerSeries.exp A - 1) := by rfl

theorem expCoordEquiv_symm_apply (h : A⟦X⟧) :
    (expCoordEquiv A).symm h = h.subst (PowerSeries.log A) := by rfl

@[simp] theorem expCoordEquiv_log : expCoordEquiv A (PowerSeries.log A) = PowerSeries.X := by
  rw [expCoordEquiv_apply]; exact PowerSeries.subst_log_exp_sub_one A

@[simp] theorem expCoordEquiv_symm_X :
    (expCoordEquiv A).symm PowerSeries.X = PowerSeries.log A := by
  rw [expCoordEquiv_symm_apply, PowerSeries.subst_X PowerSeries.HasSubst.log]

@[simp] theorem expCoordEquiv_one_add_X :
    expCoordEquiv A (1 + PowerSeries.X) = PowerSeries.exp A := by
  rw [map_add, map_one, expCoordEquiv_apply, PowerSeries.subst_X PowerSeries.HasSubst.exp_sub_one,
    add_sub_cancel]

@[simp] theorem constantCoeff_expCoordEquiv (f : A⟦X⟧) :
    PowerSeries.constantCoeff (expCoordEquiv A f) = PowerSeries.constantCoeff f := by
  have h0 : PowerSeries.constantCoeff (PowerSeries.exp A - 1) = 0 := by simp
  rw [expCoordEquiv_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_subst_eq_sum_range f h0]
  simp

/-- In the logarithmic coordinate $t = \log(1 + X)$, the cyclotomic differential operator
$\partial = (1 + X)\frac{d}{dX}$ becomes ordinary differentiation $\frac{d}{dt}$. -/
theorem expCoordEquiv_mahlerDerivation (f : A⟦X⟧) :
    expCoordEquiv A (PowerSeries.mahlerDerivation A f) = d⁄dX (expCoordEquiv A f) := by
  rw [expCoordEquiv_apply, expCoordEquiv_apply]
  exact (PowerSeries.derivative_subst_exp_sub_one f).symm

theorem expCoordEquiv_iterate_mahlerDerivation (f : A⟦X⟧) (k : ℕ) :
    expCoordEquiv A ((PowerSeries.mahlerDerivation A)^[k] f) = (d⁄dX)^[k] (expCoordEquiv A f) := by
  rw [expCoordEquiv_apply, expCoordEquiv_apply]
  exact (PowerSeries.iterate_derivative_subst_exp_sub_one f k).symm

/-- Fundamental identity $\partial(\log(1 + X)) = 1$. -/
@[simp] theorem mahlerDerivation_log : PowerSeries.mahlerDerivation A (PowerSeries.log A) = 1 := by
  rw [PowerSeries.mahlerDerivation_apply, mul_comm, PowerSeries.derivative_log_mul_one_add_X]

omit [Algebra ℚ A] in
private theorem subst_rescale_eq {a : A} (h : A⟦X⟧) :
    PowerSeries.rescale a h = h.subst (PowerSeries.C a * PowerSeries.X) := by
  have h0 : PowerSeries.constantCoeff (PowerSeries.C a * PowerSeries.X) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_X, mul_zero]
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_subst_eq_sum_range h h0, Finset.sum_eq_single n]
  · rw [mul_pow, ← map_pow PowerSeries.C, PowerSeries.coeff_C_mul_X_pow]
    simp [smul_eq_mul, mul_comm]
  · intro k _ hkn
    rw [mul_pow, ← map_pow PowerSeries.C, PowerSeries.coeff_C_mul_X_pow,
      ite_eq_right_iff.mpr (fun h' ↦ absurd h'.symm hkn), smul_zero]
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

omit [Algebra ℚ A] in
private theorem hasSubst_C_mul_X (a : A) :
    PowerSeries.HasSubst (PowerSeries.C a * PowerSeries.X) := by
  refine PowerSeries.HasSubst.of_constantCoeff_zero ?_
  change PowerSeries.constantCoeff (PowerSeries.C a * PowerSeries.X) = 0
  rw [map_mul, PowerSeries.constantCoeff_X, mul_zero]

/-- In the logarithmic coordinate $t = \log(1 + X)$, the cyclotomic Frobenius
$\varphi(f)(X) = f((1 + X)^p - 1)$ becomes $t$-rescaling $h(t) \mapsto h(p t)$. -/
theorem expCoordEquiv_frobSeries (p : ℕ) (f : A⟦X⟧) :
    expCoordEquiv A (frobSeries p A f) = PowerSeries.rescale (p : A) (expCoordEquiv A f) := by
  rw [expCoordEquiv_apply, frobSeries_def,
    PowerSeries.subst_comp_subst_apply (hasSubst_frobParam p A) PowerSeries.HasSubst.exp_sub_one]
  have hparam : ((1 + PowerSeries.X : A⟦X⟧) ^ p - 1).subst (PowerSeries.exp A - 1) =
      (PowerSeries.exp A - 1).subst (PowerSeries.C (p : A) * PowerSeries.X) := by
    rw [PowerSeries.subst_sub PowerSeries.HasSubst.exp_sub_one,
      PowerSeries.subst_pow PowerSeries.HasSubst.exp_sub_one,
      PowerSeries.subst_add PowerSeries.HasSubst.exp_sub_one,
      PowerSeries.subst_one, PowerSeries.subst_X PowerSeries.HasSubst.exp_sub_one,
      add_sub_cancel, PowerSeries.exp_pow_eq_rescale_exp p,
      ← subst_rescale_eq, map_sub, map_one]
  rw [hparam, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one
    (hasSubst_C_mul_X (p : A)), ← subst_rescale_eq, expCoordEquiv_apply]

/-- Frobenius action on $\log(1 + X)$: $\varphi(\log(1 + X)) = p \cdot \log(1 + X)$. -/
@[simp]
theorem frobSeries_log (p : ℕ) :
    frobSeries p A (PowerSeries.log A) = (p : A) • PowerSeries.log A := by
  apply (expCoordEquiv A).injective
  rw [expCoordEquiv_frobSeries, expCoordEquiv_log, map_smul, expCoordEquiv_log]
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X]
  split_ifs with hn
  · subst hn; simp
  · simp

/-- Fundamental commutation between cyclotomic differentiation and Frobenius:
$\partial(\varphi(f)) = p \cdot \varphi(\partial f)$. -/
theorem mahlerDerivation_frobSeries (p : ℕ) (f : A⟦X⟧) :
    PowerSeries.mahlerDerivation A (frobSeries p A f) =
      (p : A) • frobSeries p A (PowerSeries.mahlerDerivation A f) := by
  apply (expCoordEquiv A).injective
  rw [expCoordEquiv_mahlerDerivation, expCoordEquiv_frobSeries, PowerSeries.derivative_rescale,
    map_smul, expCoordEquiv_frobSeries, expCoordEquiv_mahlerDerivation, Algebra.smul_def]
  rfl

theorem iterate_mahlerDerivation_frobSeries (p : ℕ) (f : A⟦X⟧) :
    ∀ k : ℕ, (PowerSeries.mahlerDerivation A)^[k] (frobSeries p A f) =
      ((p : A) ^ k) • frobSeries p A ((PowerSeries.mahlerDerivation A)^[k] f)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_mahlerDerivation_frobSeries p f k,
      (PowerSeries.mahlerDerivation A).map_smul, mahlerDerivation_frobSeries, smul_smul,
      pow_succ, Function.iterate_succ_apply']

private theorem eq_rescale_exp_of_deriv {γ : A} {g : A⟦X⟧}
    (h0 : PowerSeries.constantCoeff g = 1) (hd : d⁄dX g = PowerSeries.C γ * g) :
    g = PowerSeries.rescale γ (PowerSeries.exp A) := by
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n g =
      PowerSeries.coeff n (PowerSeries.rescale γ (PowerSeries.exp A)) := by
    intro n
    induction n with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
    | succ m ih =>
      have hdm := congrArg (PowerSeries.coeff m) hd
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, ih] at hdm
      have hre : d⁄dX (PowerSeries.rescale γ (PowerSeries.exp A)) =
          PowerSeries.C γ * PowerSeries.rescale γ (PowerSeries.exp A) := by
        rw [PowerSeries.derivative_rescale, PowerSeries.derivative_exp]
      have hdm2 := congrArg (PowerSeries.coeff m) hre
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul] at hdm2
      have hEq : PowerSeries.coeff (m + 1) g * ((m + 1 : ℕ) : A) =
          PowerSeries.coeff (m + 1) (PowerSeries.rescale γ (PowerSeries.exp A)) *
            ((m + 1 : ℕ) : A) := by
        simpa [Nat.cast_add, Nat.cast_one] using hdm.trans hdm2.symm
      have hinv : ((m + 1 : ℕ) : A) * algebraMap ℚ A ((m + 1 : ℕ) : ℚ)⁻¹ = 1 := by
        rw [← map_natCast (algebraMap ℚ A), ← map_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), map_one]
      calc
        PowerSeries.coeff (m + 1) g
            = (PowerSeries.coeff (m + 1) g * ((m + 1 : ℕ) : A)) *
                algebraMap ℚ A ((m + 1 : ℕ) : ℚ)⁻¹ := by rw [mul_assoc, hinv, mul_one]
        _ = (PowerSeries.coeff (m + 1) (PowerSeries.rescale γ (PowerSeries.exp A)) *
              ((m + 1 : ℕ) : A)) * algebraMap ℚ A ((m + 1 : ℕ) : ℚ)⁻¹ := by rw [hEq]
        _ = PowerSeries.coeff (m + 1) (PowerSeries.rescale γ (PowerSeries.exp A)) := by
              rw [mul_assoc, hinv, mul_one]
  ext n; exact hcoeff n

/-- In characteristic $0$ (over a $\mathbb{Q}$-algebra with `BinomialRing`), substituting
$X = \exp(t) - 1$ into $(1 + X)^\gamma$ yields $\exp(\gamma t)$. -/
theorem binomialSeries_subst_exp_sub_one [BinomialRing A] (γ : A) :
    (PowerSeries.binomialSeries A γ).subst (PowerSeries.exp A - 1) =
      PowerSeries.rescale γ (PowerSeries.exp A) := by
  refine eq_rescale_exp_of_deriv ?_ ?_
  · simpa [expCoordEquiv_apply, PowerSeries.binomialSeries_constantCoeff] using
      constantCoeff_expCoordEquiv (A := A) (PowerSeries.binomialSeries A γ)
  · rw [PowerSeries.derivative_subst_exp_sub_one, mahlerDerivation_binomialSeries,
      PowerSeries.subst_mul PowerSeries.HasSubst.exp_sub_one, PowerSeries.subst_C]
    rfl

/-- In the logarithmic coordinate $t = \log(1 + X)$, the cyclotomic group action $\sigma_\gamma$
becomes $t$-rescaling $h(t) \mapsto h(\gamma t)$. -/
theorem expCoordEquiv_gammaActSeries [BinomialRing A] (γ : A) (f : A⟦X⟧) :
    expCoordEquiv A (gammaActSeries A γ f) = PowerSeries.rescale γ (expCoordEquiv A f) := by
  rw [expCoordEquiv_apply, gammaActSeries_def,
    PowerSeries.subst_comp_subst_apply
      (TauCeti.hasSubst_binomialSeries_sub_one (R := A) (S := A) γ)
      PowerSeries.HasSubst.exp_sub_one]
  have hparam : (PowerSeries.binomialSeries A γ - 1).subst (PowerSeries.exp A - 1) =
      (PowerSeries.exp A - 1).subst (PowerSeries.C γ * PowerSeries.X) := by
    rw [PowerSeries.subst_sub PowerSeries.HasSubst.exp_sub_one,
      binomialSeries_subst_exp_sub_one, PowerSeries.subst_one,
      ← subst_rescale_eq, map_sub, map_one]
  rw [hparam, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one
    (hasSubst_C_mul_X γ), ← subst_rescale_eq, expCoordEquiv_apply]

theorem gammaActSeries_mul [BinomialRing A] (γ₁ γ₂ : A) (f : A⟦X⟧) :
    gammaActSeries A (γ₁ * γ₂) f = gammaActSeries A γ₁ (gammaActSeries A γ₂ f) := by
  apply (expCoordEquiv A).injective
  rw [expCoordEquiv_gammaActSeries, expCoordEquiv_gammaActSeries, expCoordEquiv_gammaActSeries]
  ext n; simp [PowerSeries.coeff_rescale, mul_pow, mul_assoc]

theorem frobSeries_comm_gammaActSeries [BinomialRing A] (p : ℕ) (γ : A) (f : A⟦X⟧) :
    frobSeries p A (gammaActSeries A γ f) = gammaActSeries A γ (frobSeries p A f) := by
  apply (expCoordEquiv A).injective
  rw [expCoordEquiv_frobSeries, expCoordEquiv_gammaActSeries,
    expCoordEquiv_gammaActSeries, expCoordEquiv_frobSeries]
  ext n; simp [PowerSeries.coeff_rescale, mul_left_comm]

/-- Action of $\Gamma$ on $\log(1 + X)$: $\sigma_\gamma(\log(1 + X)) = \gamma \cdot \log(1 + X)$. -/
@[simp]
theorem gammaActSeries_log [BinomialRing A] (γ : A) :
    gammaActSeries A γ (PowerSeries.log A) = γ • PowerSeries.log A := by
  apply (expCoordEquiv A).injective
  rw [expCoordEquiv_gammaActSeries, expCoordEquiv_log, map_smul, expCoordEquiv_log]
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X]
  split_ifs with hn
  · subst hn; simp
  · simp

/-- Fundamental commutation between $\partial$ and $\sigma_\gamma$:
$\partial(\sigma_\gamma(f)) = \gamma \cdot \sigma_\gamma(\partial f)$. -/
theorem mahlerDerivation_gammaActSeries [BinomialRing A] (γ : A) (f : A⟦X⟧) :
    PowerSeries.mahlerDerivation A (gammaActSeries A γ f) =
      γ • gammaActSeries A γ (PowerSeries.mahlerDerivation A f) := by
  apply (expCoordEquiv A).injective
  rw [expCoordEquiv_mahlerDerivation, expCoordEquiv_gammaActSeries, PowerSeries.derivative_rescale,
    map_smul, expCoordEquiv_gammaActSeries, expCoordEquiv_mahlerDerivation, Algebra.smul_def]
  rfl

theorem iterate_mahlerDerivation_gammaActSeries [BinomialRing A] (γ : A) (f : A⟦X⟧) :
    ∀ k : ℕ, (PowerSeries.mahlerDerivation A)^[k] (gammaActSeries A γ f) =
      (γ ^ k) • gammaActSeries A γ ((PowerSeries.mahlerDerivation A)^[k] f)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_mahlerDerivation_gammaActSeries γ f k,
      (PowerSeries.mahlerDerivation A).map_smul, mahlerDerivation_gammaActSeries, smul_smul,
      pow_succ, Function.iterate_succ_apply']

end ExpCoord

/-! ### Mellin–Euler differential operator $\nabla = \log(1 + X)\,\partial$ and $\Delta_h$ -/

/-- The cyclotomic Mellin–Euler differential operator
$\nabla(f) = \log(1 + X) \cdot \partial f = \log(1 + X)(1 + X)\frac{df}{dX}$ on
$A\llbracket X \rrbracket$. -/
def mellinNabla (A : Type*) [CommRing A] [Algebra ℚ A] : A⟦X⟧ →ₗ[A] A⟦X⟧ where
  toFun f := PowerSeries.log A * PowerSeries.mahlerDerivation A f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' c f := by
    rw [(PowerSeries.mahlerDerivation A).map_smul, mul_smul_comm, RingHom.id_apply]

/-- Perrin-Riou's height-$h$ cyclotomic differential operator
$\Delta_h = \prod_{i=0}^{h-1} (\nabla - i)$ on $A\llbracket X \rrbracket$. -/
def mellinDelta (A : Type*) [CommRing A] [Algebra ℚ A] : ℕ → (A⟦X⟧ →ₗ[A] A⟦X⟧)
  | 0 => LinearMap.id
  | h + 1 => (mellinNabla A - (h : A) • LinearMap.id) ∘ₗ mellinDelta A h

section ExpCoord
variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem mellinNabla_apply (f : A⟦X⟧) :
    mellinNabla A f = PowerSeries.log A * PowerSeries.mahlerDerivation A f := by rfl

/-- In the logarithmic coordinate $t = \log(1 + X)$, $\nabla$ is the Euler operator
$t \frac{d}{dt}$. -/
theorem expCoordEquiv_mellinNabla (f : A⟦X⟧) :
    expCoordEquiv A (mellinNabla A f) = PowerSeries.X * d⁄dX (expCoordEquiv A f) := by
  rw [mellinNabla_apply, map_mul, expCoordEquiv_log, expCoordEquiv_mahlerDerivation]

theorem coeff_expCoordEquiv_mellinNabla (f : A⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (expCoordEquiv A (mellinNabla A f)) =
      (n : A) * PowerSeries.coeff n (expCoordEquiv A f) := by
  rw [expCoordEquiv_mellinNabla]
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_add, Nat.cast_one,
      mul_comm]

/-- $\nabla$ commutes identically with the cyclotomic Frobenius $\varphi$. -/
theorem mellinNabla_frobSeries (p : ℕ) (f : A⟦X⟧) :
    mellinNabla A (frobSeries p A f) = frobSeries p A (mellinNabla A f) := by
  rw [mellinNabla_apply, mahlerDerivation_frobSeries, mellinNabla_apply, map_mul, frobSeries_log,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- $\nabla$ commutes identically with the cyclotomic group action $\sigma_\gamma$. -/
theorem mellinNabla_gammaActSeries [BinomialRing A] (γ : A) (f : A⟦X⟧) :
    mellinNabla A (gammaActSeries A γ f) = gammaActSeries A γ (mellinNabla A f) := by
  rw [mellinNabla_apply, mahlerDerivation_gammaActSeries, mellinNabla_apply, map_mul,
    gammaActSeries_log, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Commutation relation $\partial \circ \nabla = (\nabla + 1) \circ \partial$. -/
theorem mahlerDerivation_mellinNabla (f : A⟦X⟧) :
    PowerSeries.mahlerDerivation A (mellinNabla A f) =
      mellinNabla A (PowerSeries.mahlerDerivation A f) + PowerSeries.mahlerDerivation A f := by
  rw [mellinNabla_apply, Derivation.leibniz, mahlerDerivation_log, smul_eq_mul, smul_eq_mul,
    mul_one, mellinNabla_apply]

@[simp] theorem mellinDelta_zero (f : A⟦X⟧) : mellinDelta A 0 f = f := by rfl

theorem mellinDelta_succ (h : ℕ) (f : A⟦X⟧) :
    mellinDelta A (h + 1) f = mellinNabla A (mellinDelta A h f) - (h : A) • mellinDelta A h f := by
  simp [mellinDelta]

/-- Berger–Perrin-Riou factorization identity:
$\Delta_h(f) = \prod_{i=0}^{h-1}(\nabla - i)(f) = \log(1 + X)^h \cdot \partial^h f$. -/
theorem mellinDelta_eq_log_pow_mul_iterate_mahlerDerivation (h : ℕ) (f : A⟦X⟧) :
    mellinDelta A h f =
      PowerSeries.log A ^ h * (PowerSeries.mahlerDerivation A)^[h] f := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [mellinDelta_succ, ih, mellinNabla_apply, Derivation.leibniz, Derivation.leibniz_pow,
      mahlerDerivation_log, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_add,
      Function.iterate_succ_apply']
    have h1 : PowerSeries.log A * (PowerSeries.log A ^ h *
        PowerSeries.mahlerDerivation A ((PowerSeries.mahlerDerivation A)^[h] f)) =
        PowerSeries.log A ^ (h + 1) *
        PowerSeries.mahlerDerivation A ((PowerSeries.mahlerDerivation A)^[h] f) := by
      rw [pow_succ', mul_assoc]
    rw [h1]
    cases h with
    | zero => simp
    | succ k =>
      have h2 : PowerSeries.log A *
          ((PowerSeries.mahlerDerivation A)^[k + 1] f * ((k + 1 : ℕ) • PowerSeries.log A ^ k)) =
          ((k + 1 : ℕ) : A) •
            (PowerSeries.log A ^ (k + 1) * (PowerSeries.mahlerDerivation A)^[k + 1] f) := by
        rw [nsmul_eq_mul, Algebra.smul_def]
        change PowerSeries.log A *
          ((PowerSeries.mahlerDerivation A)^[k + 1] f *
            (((k + 1 : ℕ) : A⟦X⟧) * PowerSeries.log A ^ k)) =
          PowerSeries.C ((k + 1 : ℕ) : A) *
            (PowerSeries.log A ^ (k + 1) * (PowerSeries.mahlerDerivation A)^[k + 1] f)
        rw [map_natCast, pow_succ']; ring
      simp only [Nat.add_sub_cancel]
      rw [h2, add_sub_cancel_right]

/-- $\Delta_h$ commutes identically with Frobenius $\varphi$. -/
theorem mellinDelta_frobSeries (p h : ℕ) (f : A⟦X⟧) :
    mellinDelta A h (frobSeries p A f) = frobSeries p A (mellinDelta A h f) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [mellinDelta_succ, ih, mellinNabla_frobSeries, mellinDelta_succ, map_sub, map_smul]

/-- $\Delta_h$ commutes identically with the cyclotomic group action $\sigma_\gamma$. -/
theorem mellinDelta_gammaActSeries [BinomialRing A] (γ : A) (h : ℕ) (f : A⟦X⟧) :
    mellinDelta A h (gammaActSeries A γ f) = gammaActSeries A γ (mellinDelta A h f) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [mellinDelta_succ, ih, mellinNabla_gammaActSeries, mellinDelta_succ, map_sub, map_smul]

/-- Exact logarithmic-coordinate coefficient formula for $\Delta_h$:
the $t^n$-coefficient of $\Delta_h(f)$ is $n^{\underline{h}} \cdot [t^n]\,f(\exp(t) - 1)$. -/
theorem coeff_expCoordEquiv_mellinDelta (h : ℕ) (f : A⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (expCoordEquiv A (mellinDelta A h f)) =
      (n.descFactorial h : A) * PowerSeries.coeff n (expCoordEquiv A f) := by
  rw [mellinDelta_eq_log_pow_mul_iterate_mahlerDerivation, map_mul, map_pow, expCoordEquiv_log,
    expCoordEquiv_iterate_mahlerDerivation, PowerSeries.coeff_X_pow_mul_iterate_derivative]

/-- Growth-order preservation of $\nabla$ and $\Delta_h$ on $\mathcal{H}_h(\mathbb{Q}_p)$:
$\nabla$ increases logarithmic growth order by at most $1$ and $\Delta_m$ increases it by at
most $m$. -/
theorem HasLogGrowthOrder.mellinNabla_padic (p : ℕ) [Fact p.Prime] {h : ℝ} (hh : 0 ≤ h)
    {f : ℚ_[p]⟦X⟧} (hf : HasLogGrowthOrder ℚ_[p] h f) :
    HasLogGrowthOrder ℚ_[p] (h + 1) (mellinNabla ℚ_[p] f) := by
  rw [mellinNabla_apply, add_comm]
  exact (hasLogGrowthOrder_one_log_padic p).mul zero_le_one hh
    (hf.mahlerDerivation (padic_norm_natCast_le_one p) hh)

theorem HasLogGrowthOrder.mellinDelta_padic (p : ℕ) [Fact p.Prime] {h : ℝ} (hh : 0 ≤ h)
    (m : ℕ) {f : ℚ_[p]⟦X⟧} (hf : HasLogGrowthOrder ℚ_[p] h f) :
    HasLogGrowthOrder ℚ_[p] (h + m) (mellinDelta ℚ_[p] m f) := by
  rw [mellinDelta_eq_log_pow_mul_iterate_mahlerDerivation, add_comm]
  have hlog : HasLogGrowthOrder ℚ_[p] (m : ℝ) (PowerSeries.log ℚ_[p] ^ m) := by
    simpa using (hasLogGrowthOrder_one_log_padic p).pow zero_le_one m
  exact hlog.mul (Nat.cast_nonneg m) hh
    (hf.iterate_mahlerDerivation (padic_norm_natCast_le_one p) hh m)

end ExpCoord

end CyclotomicOperators

/-! ### Left-inverse $\psi$ to Frobenius $\varphi$ and Mellin projection onto $(\cdot)^{\psi =
  0}$ -/

section PsiAndMellin

variable (p : ℕ) [hp : Fact p.Prime]

/-- The Mellin projection $f \mapsto f - \varphi(\psi(f))$ on $\mathbb{Z}_p\llbracket X \rrbracket$,
projecting onto the kernel $(\mathbb{Z}_p\llbracket X \rrbracket)^{\psi = 0}$ corresponding to
measures supported on $\mathbb{Z}_p^\times$. -/
def mellinProjInt : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]] ℤ_[p]⟦X⟧ :=
  LinearMap.id - (frobSeries p ℤ_[p]).toLinearMap ∘ₗ TauCeti.psiSeries p

theorem mellinProjInt_apply (f : ℤ_[p]⟦X⟧) :
    mellinProjInt p f = f - frobSeries p ℤ_[p] (TauCeti.psiSeries p f) := by rfl

@[simp]
theorem psiSeries_mellinProjInt (f : ℤ_[p]⟦X⟧) :
    TauCeti.psiSeries p (mellinProjInt p f) = 0 := by
  rw [mellinProjInt_apply, map_sub, frobSeries_def, TauCeti.psiSeries_phi, sub_self]

theorem mellinProjInt_idem (f : ℤ_[p]⟦X⟧) :
    mellinProjInt p (mellinProjInt p f) = mellinProjInt p f := by
  rw [mellinProjInt_apply (f := mellinProjInt p f), psiSeries_mellinProjInt, map_zero, sub_zero]

theorem mellinProjInt_eq_self_iff (f : ℤ_[p]⟦X⟧) :
    mellinProjInt p f = f ↔ TauCeti.psiSeries p f = 0 := by
  constructor
  · intro h; rw [← h, psiSeries_mellinProjInt]
  · intro h; rw [mellinProjInt_apply, h, map_zero, sub_zero]

theorem mellinProjInt_amiceTransform (μ : D(ℤ_[p], ℤ_[p])) :
    mellinProjInt p μ.amiceTransform = (AbstractMeasure.unitRestriction μ).amiceTransform := by
  rw [AbstractMeasure.amiceTransform_unitRestriction, mellinProjInt_apply, frobSeries_def]

/-- Commutation between $\partial = (1 + X)\frac{d}{dX}$ and $\psi$ on
$\mathbb{Z}_p\llbracket X \rrbracket$: $\psi(\partial f) = p \cdot \partial(\psi f)$. -/
theorem psiSeries_mahlerDerivation (f : ℤ_[p]⟦X⟧) :
    TauCeti.psiSeries p (PowerSeries.mahlerDerivation ℤ_[p] f) =
      (p : ℤ_[p]) • PowerSeries.mahlerDerivation ℤ_[p] (TauCeti.psiSeries p f) := by
  set μ : D(ℤ_[p], ℤ_[p]) := AbstractMeasure.amiceTransformEquiv.symm f
  have hf : μ.amiceTransform = f := by
    rw [← AbstractMeasure.amiceTransformEquiv_apply]
    exact AbstractMeasure.amiceTransformEquiv.apply_symm_apply f
  rw [← hf, ← AbstractMeasure.amiceTransform_weight_id, TauCeti.psiSeries_amiceTransform,
    TauCeti.psiSeries_amiceTransform, ← AbstractMeasure.amiceTransform_weight_id, ← map_smul]
  congr 1
  refine AbstractMeasure.ext fun g ↦ ?_
  change AbstractMeasure.psiMeasure (AbstractMeasure.weight (ContinuousMap.id ℤ_[p]) μ) g =
    (p : ℤ_[p]) * (AbstractMeasure.weight (ContinuousMap.id ℤ_[p])
      (AbstractMeasure.psiMeasure μ)) g
  rw [AbstractMeasure.psiMeasure_apply, AbstractMeasure.weight_apply,
    AbstractMeasure.weight_apply, AbstractMeasure.psiMeasure_apply,
    ← smul_eq_mul (a := (p : ℤ_[p])), ← map_smul]
  congr 1
  refine ContinuousMap.ext fun x ↦ ?_
  simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.id_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  by_cases hx : (p : ℤ_[p]) ∣ x
  · have hdiv : (p : ℤ_[p]) * PadicInt.divideByP p x = x := PadicInt.mul_divideByP p hx
    calc
      x * (AbstractMeasure.pMultiplesIndicator p ℤ_[p] x * g (PadicInt.divideByP p x))
          = ((p : ℤ_[p]) * PadicInt.divideByP p x) *
              (AbstractMeasure.pMultiplesIndicator p ℤ_[p] x * g (PadicInt.divideByP p x)) := by
            rw [hdiv]
      _ = (p : ℤ_[p]) * (AbstractMeasure.pMultiplesIndicator p ℤ_[p] x *
            (PadicInt.divideByP p x * g (PadicInt.divideByP p x))) := by ring
  · rw [AbstractMeasure.pMultiplesIndicator_eq_zero hx]; ring

/-- Every bounded power series $f \in \mathcal{H}_0(\mathbb{Q}_p)$ can be scaled by a power of
$p$ into $\mathbb{Z}_p\llbracket X \rrbracket$. -/
theorem exists_pow_smul_mem_padicInt {f : ℚ_[p]⟦X⟧} (hf : HasLogGrowthOrder ℚ_[p] 0 f) :
    ∃ (k : ℕ) (g : ℤ_[p]⟦X⟧),
      ((p : ℚ_[p]) ^ k) • f = PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) g := by
  rcases hf with ⟨C, _, hC⟩
  obtain ⟨k, hC_lt⟩ := exists_prime_pow_gt p C
  have hnorm_le : ∀ n : ℕ, ‖((p : ℚ_[p]) ^ k) * PowerSeries.coeff n f‖ ≤ 1 := by
    intro n
    have hn : ‖PowerSeries.coeff n f‖ ≤ C := by simpa using hC n
    rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
    have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hp.out.pos) k
    calc
      ((p : ℝ) ^ k)⁻¹ * ‖PowerSeries.coeff n f‖
          ≤ ((p : ℝ) ^ k)⁻¹ * (p : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (hn.trans hC_lt.le) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  refine ⟨k, PowerSeries.mk fun n ↦ Padic.lift (((p : ℚ_[p]) ^ k) * PowerSeries.coeff n f)
    (hnorm_le n), ?_⟩
  ext n
  rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  rfl

private theorem map_padicInt_injective :
    Function.Injective (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])) := by
  intro f g hEq
  ext n
  simpa [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) hEq

/-- Frobenius endomorphism $\varphi$ restricted to the bounded Iwasawa algebra
$\Lambda_{\mathbb{Q}_p} = \mathcal{H}_0(\mathbb{Q}_p)$. -/
def frobSeriesBounded :
    boundedSeriesSubalgebra ℚ_[p] →ₐ[ℚ_[p]] boundedSeriesSubalgebra ℚ_[p] where
  toFun f :=
    have hgrow : HasLogGrowthOrder ℚ_[p] 0 (frobSeries p ℚ_[p] (f.1 : ℚ_[p]⟦X⟧)) := by
      rcases exists_pow_smul_mem_padicInt p f.2 with ⟨k, g, hg⟩
      have hpne : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      have hgf : frobSeries p ℚ_[p] (f.1 : ℚ_[p]⟦X⟧) =
          ((p : ℚ_[p]) ^ k)⁻¹ •
            PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (frobSeries p ℤ_[p] g) := by
        rw [map_frobSeries, ← hg, map_smul, inv_smul_smul₀ hpne]
      rw [hgf]
      exact (hasLogGrowthOrder_zero_map_padicInt p _).smul _
    ⟨⟨frobSeries p ℚ_[p] (f.1 : ℚ_[p]⟦X⟧),
      PowerSeries.OnOpenDisc.mem_subring.mpr hgrow.onOpenDisc⟩, hgrow⟩
  map_one' := by apply Subtype.ext; apply Subtype.ext; exact map_one (frobSeries p ℚ_[p])
  map_mul' f g := by
    apply Subtype.ext; apply Subtype.ext; exact map_mul (frobSeries p ℚ_[p]) (f.1 : ℚ_[p]⟦X⟧) _
  map_zero' := by apply Subtype.ext; apply Subtype.ext; exact map_zero (frobSeries p ℚ_[p])
  map_add' f g := by
    apply Subtype.ext; apply Subtype.ext; exact map_add (frobSeries p ℚ_[p]) (f.1 : ℚ_[p]⟦X⟧) _
  commutes' c := by apply Subtype.ext; apply Subtype.ext; exact (frobSeries p ℚ_[p]).commutes c

@[simp]
theorem coe_frobSeriesBounded (f : boundedSeriesSubalgebra ℚ_[p]) :
    ((frobSeriesBounded p f : PowerSeries.OnOpenDisc.subring ℚ_[p] 1) : ℚ_[p]⟦X⟧) =
      frobSeries p ℚ_[p] (f.1 : ℚ_[p]⟦X⟧) := by rfl

private theorem psiSeries_pow_smul_eq (k₁ k₂ : ℕ) (g₁ g₂ : ℤ_[p]⟦X⟧) (f : ℚ_[p]⟦X⟧)
    (h₁ : ((p : ℚ_[p]) ^ k₁) • f = PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) g₁)
    (h₂ : ((p : ℚ_[p]) ^ k₂) • f = PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) g₂) :
    ((p : ℚ_[p]) ^ k₁)⁻¹ • PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (TauCeti.psiSeries p g₁) =
      ((p : ℚ_[p]) ^ k₂)⁻¹ • PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (TauCeti.psiSeries p g₂) := by
  have hp1 : (p : ℚ_[p]) ^ k₁ ≠ 0 := pow_ne_zero k₁ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hp2 : (p : ℚ_[p]) ^ k₂ ≠ 0 := pow_ne_zero k₂ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hmap_smul : ∀ (m : ℕ) (u : ℤ_[p]⟦X⟧),
      PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (((p : ℤ_[p]) ^ m) • u) =
        ((p : ℚ_[p]) ^ m) • PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) u := by
    intro m u; ext n; simp
  have hg : ((p : ℤ_[p]) ^ k₂) • g₁ = ((p : ℤ_[p]) ^ k₁) • g₂ := by
    apply map_padicInt_injective p
    rw [hmap_smul, hmap_smul, ← h₁, ← h₂, smul_smul, smul_smul, mul_comm]
  have hmap := congrArg (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]))
    (by simpa [map_smul] using congrArg (TauCeti.psiSeries p) hg)
  rw [hmap_smul, hmap_smul] at hmap
  calc
    ((p : ℚ_[p]) ^ k₁)⁻¹ • PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (TauCeti.psiSeries p g₁)
        = (((p : ℚ_[p]) ^ k₁)⁻¹ * ((p : ℚ_[p]) ^ k₂)⁻¹) •
            (((p : ℚ_[p]) ^ k₂) • PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
              (TauCeti.psiSeries p g₁)) := by
          rw [smul_smul, mul_assoc, inv_mul_cancel₀ hp2, mul_one]
    _ = (((p : ℚ_[p]) ^ k₁)⁻¹ * ((p : ℚ_[p]) ^ k₂)⁻¹) •
            (((p : ℚ_[p]) ^ k₁) • PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
              (TauCeti.psiSeries p g₂)) := by rw [hmap]
    _ = ((p : ℚ_[p]) ^ k₂)⁻¹ • PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
          (TauCeti.psiSeries p g₂) := by
          rw [smul_smul, mul_comm (((p : ℚ_[p]) ^ k₁)⁻¹), mul_assoc, inv_mul_cancel₀ hp1, mul_one]

/-- The raw $\mathbb{Q}_p$-linear left-inverse $\psi$ on bounded series
$\Lambda_{\mathbb{Q}_p} = \mathcal{H}_0(\mathbb{Q}_p)$, obtained by $\mathbb{Q}_p$-linear
extension of `TauCeti.psiSeries`. -/
def psiSeriesBoundedRaw (f : boundedSeriesSubalgebra ℚ_[p]) : ℚ_[p]⟦X⟧ :=
  let h := exists_pow_smul_mem_padicInt p f.2
  ((p : ℚ_[p]) ^ h.choose)⁻¹ •
    PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (TauCeti.psiSeries p h.choose_spec.choose)

theorem psiSeriesBoundedRaw_eq_of_scale (f : boundedSeriesSubalgebra ℚ_[p])
    {k : ℕ} {g : ℤ_[p]⟦X⟧}
    (hkg : ((p : ℚ_[p]) ^ k) • (f.1 : ℚ_[p]⟦X⟧) = PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) g) :
    psiSeriesBoundedRaw p f =
      ((p : ℚ_[p]) ^ k)⁻¹ • PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (TauCeti.psiSeries p g) := by
  unfold psiSeriesBoundedRaw
  exact psiSeries_pow_smul_eq p _ k _ g (f.1 : ℚ_[p]⟦X⟧)
    (exists_pow_smul_mem_padicInt p f.2).choose_spec.choose_spec hkg

theorem hasLogGrowthOrder_psiSeriesBoundedRaw (f : boundedSeriesSubalgebra ℚ_[p]) :
    HasLogGrowthOrder ℚ_[p] 0 (psiSeriesBoundedRaw p f) := by
  rcases exists_pow_smul_mem_padicInt p f.2 with ⟨k, g, hkg⟩
  rw [psiSeriesBoundedRaw_eq_of_scale p f hkg]
  exact (hasLogGrowthOrder_zero_map_padicInt p _).smul _

/-- The $\mathbb{Q}_p$-linear left-inverse
$\psi : \Lambda_{\mathbb{Q}_p} \to \Lambda_{\mathbb{Q}_p}$ to Frobenius $\varphi$ on the bounded
Iwasawa algebra $\Lambda_{\mathbb{Q}_p} = \mathcal{H}_0(\mathbb{Q}_p)$. -/
def psiSeriesBounded : boundedSeriesSubalgebra ℚ_[p] →ₗ[ℚ_[p]] boundedSeriesSubalgebra ℚ_[p] where
  toFun f :=
    ⟨⟨psiSeriesBoundedRaw p f,
      PowerSeries.OnOpenDisc.mem_subring.mpr
        (hasLogGrowthOrder_psiSeriesBoundedRaw p f).onOpenDisc⟩,
      hasLogGrowthOrder_psiSeriesBoundedRaw p f⟩
  map_add' f₁ f₂ := by
    apply Subtype.ext; apply Subtype.ext
    rcases exists_pow_smul_mem_padicInt p f₁.2 with ⟨k₁, g₁, h₁⟩
    rcases exists_pow_smul_mem_padicInt p f₂.2 with ⟨k₂, g₂, h₂⟩
    have hsum : ((p : ℚ_[p]) ^ (k₁ + k₂)) • ((f₁ + f₂).1 : ℚ_[p]⟦X⟧) =
        PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
          (((p : ℤ_[p]) ^ k₂) • g₁ + ((p : ℤ_[p]) ^ k₁) • g₂) := by
      change ((p : ℚ_[p]) ^ (k₁ + k₂)) • ((f₁.1 : ℚ_[p]⟦X⟧) + (f₂.1 : ℚ_[p]⟦X⟧)) = _
      have hL : ((p : ℚ_[p]) ^ (k₁ + k₂)) • ((f₁.1 : ℚ_[p]⟦X⟧) + (f₂.1 : ℚ_[p]⟦X⟧)) =
          ((p : ℚ_[p]) ^ k₂) • (((p : ℚ_[p]) ^ k₁) • (f₁.1 : ℚ_[p]⟦X⟧)) +
          ((p : ℚ_[p]) ^ k₁) • (((p : ℚ_[p]) ^ k₂) • (f₂.1 : ℚ_[p]⟦X⟧)) := by
        rw [smul_add, pow_add, mul_comm ((p : ℚ_[p]) ^ k₁), mul_smul,
          mul_comm ((p : ℚ_[p]) ^ k₂), mul_smul]
      rw [hL, h₁, h₂]; ext n; simp
    change psiSeriesBoundedRaw p (f₁ + f₂) =
      psiSeriesBoundedRaw p f₁ + psiSeriesBoundedRaw p f₂
    rw [psiSeriesBoundedRaw_eq_of_scale p (f₁ + f₂) hsum,
      psiSeriesBoundedRaw_eq_of_scale p f₁ h₁, psiSeriesBoundedRaw_eq_of_scale p f₂ h₂,
      map_add, map_smul, map_smul, map_add]
    have hp1 : (p : ℚ_[p]) ^ k₁ ≠ 0 := pow_ne_zero k₁ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hp2 : (p : ℚ_[p]) ^ k₂ ≠ 0 := pow_ne_zero k₂ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    ext n
    simp only [map_add, PowerSeries.coeff_map, PowerSeries.coeff_smul, smul_eq_mul,
      map_mul, map_pow, map_natCast]
    rw [pow_add, mul_inv]
    field_simp [hp1, hp2]
  map_smul' c f := by
    apply Subtype.ext; apply Subtype.ext
    rcases exists_pow_smul_mem_padicInt p f.2 with ⟨k, g, hkg⟩
    change psiSeriesBoundedRaw p (c • f) = c • psiSeriesBoundedRaw p f
    rcases eq_or_ne c 0 with rfl | hc
    · have h0 : ((p : ℚ_[p]) ^ 0) • (((0 : ℚ_[p]) • f).1 : ℚ_[p]⟦X⟧) =
          PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) 0 := by simp
      rw [psiSeriesBoundedRaw_eq_of_scale p _ h0, zero_smul, map_zero, map_zero, smul_zero]
    · obtain ⟨m, hm⟩ := exists_prime_pow_gt p ‖c‖
      have hcnorm : ‖(p : ℚ_[p]) ^ m * c‖ ≤ 1 := by
        rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
        have hpos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hp.out.pos) m
        exact (mul_le_mul_of_nonneg_left hm.le (inv_nonneg.mpr hpos.le)).trans_eq
          (inv_mul_cancel₀ hpos.ne')
      set cInt : ℤ_[p] := Padic.lift ((p : ℚ_[p]) ^ m * c) hcnorm
      have hcInt_coe : algebraMap ℤ_[p] ℚ_[p] cInt = (p : ℚ_[p]) ^ m * c := rfl
      have hsc : ((p : ℚ_[p]) ^ (m + k)) • ((c • f).1 : ℚ_[p]⟦X⟧) =
          PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (cInt • g) := by
        change ((p : ℚ_[p]) ^ (m + k)) • (c • (f.1 : ℚ_[p]⟦X⟧)) = _
        have hrew : ((p : ℚ_[p]) ^ (m + k)) • (c • (f.1 : ℚ_[p]⟦X⟧)) =
            ((p : ℚ_[p]) ^ m * c) • (((p : ℚ_[p]) ^ k) • (f.1 : ℚ_[p]⟦X⟧)) := by
          rw [smul_smul, smul_smul, pow_add]; ring_nf
        rw [hrew, hkg]
        ext n
        rw [PowerSeries.coeff_smul, PowerSeries.coeff_map, PowerSeries.coeff_map,
          PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul, map_mul, hcInt_coe]
      rw [psiSeriesBoundedRaw_eq_of_scale p (c • f) hsc,
        psiSeriesBoundedRaw_eq_of_scale p f hkg, map_smul]
      have hpm : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      have hpk : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      ext n
      rw [PowerSeries.coeff_smul, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
        PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, hcInt_coe,
        pow_add, mul_inv]
      field_simp [hpm, hpk]

@[simp]
theorem coe_psiSeriesBounded (f : boundedSeriesSubalgebra ℚ_[p]) :
    ((psiSeriesBounded p f : PowerSeries.OnOpenDisc.subring ℚ_[p] 1) : ℚ_[p]⟦X⟧) =
      psiSeriesBoundedRaw p f := by rfl

/-- Left-inverse law $\psi(\varphi(f)) = f$ on the bounded Iwasawa algebra
$\Lambda_{\mathbb{Q}_p} = \mathcal{H}_0(\mathbb{Q}_p)$. -/
@[simp]
theorem psiSeriesBounded_frobSeriesBounded (f : boundedSeriesSubalgebra ℚ_[p]) :
    psiSeriesBounded p (frobSeriesBounded p f) = f := by
  apply Subtype.ext; apply Subtype.ext
  rcases exists_pow_smul_mem_padicInt p f.2 with ⟨k, g, hkg⟩
  have hfrob : ((p : ℚ_[p]) ^ k) • ((frobSeriesBounded p f).1 : ℚ_[p]⟦X⟧) =
      PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (frobSeries p ℤ_[p] g) := by
    rw [coe_frobSeriesBounded, ← map_smul, hkg, map_frobSeries]
  rw [coe_psiSeriesBounded, psiSeriesBoundedRaw_eq_of_scale p (frobSeriesBounded p f) hfrob,
    frobSeries_def, TauCeti.psiSeries_phi, ← hkg]
  have hpk : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [inv_smul_smul₀ hpk]

/-- The Mellin projection $f \mapsto f - \varphi(\psi(f))$ on
$\Lambda_{\mathbb{Q}_p} = \mathcal{H}_0(\mathbb{Q}_p)$, projecting onto
$\Lambda_{\mathbb{Q}_p}^{\psi = 0}$. -/
def mellinProjBounded :
    boundedSeriesSubalgebra ℚ_[p] →ₗ[ℚ_[p]] boundedSeriesSubalgebra ℚ_[p] :=
  LinearMap.id - (frobSeriesBounded p).toLinearMap ∘ₗ psiSeriesBounded p

theorem mellinProjBounded_apply (f : boundedSeriesSubalgebra ℚ_[p]) :
    mellinProjBounded p f = f - frobSeriesBounded p (psiSeriesBounded p f) := by rfl

@[simp]
theorem psiSeriesBounded_mellinProjBounded (f : boundedSeriesSubalgebra ℚ_[p]) :
    psiSeriesBounded p (mellinProjBounded p f) = 0 := by
  rw [mellinProjBounded_apply, map_sub, psiSeriesBounded_frobSeriesBounded, sub_self]

theorem mellinProjBounded_idem (f : boundedSeriesSubalgebra ℚ_[p]) :
    mellinProjBounded p (mellinProjBounded p f) = mellinProjBounded p f := by
  rw [mellinProjBounded_apply (f := mellinProjBounded p f), psiSeriesBounded_mellinProjBounded,
    map_zero, sub_zero]

theorem mellinProjBounded_eq_self_iff (f : boundedSeriesSubalgebra ℚ_[p]) :
    mellinProjBounded p f = f ↔ psiSeriesBounded p f = 0 := by
  constructor
  · intro h; rw [← h, psiSeriesBounded_mellinProjBounded]
  · intro h; rw [mellinProjBounded_apply, h, map_zero, sub_zero]

end PsiAndMellin

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity and sharpness witness for $(\mathbb{Z}_p\llbracket X \rrbracket)^{\psi = 0}$:
$1 + X$ is a nonzero element of $\ker(\psi)$, while $1 \notin \ker(\psi)$. -/
theorem exists_nonzero_ker_psiSeries_and_not_mem (p : ℕ) [Fact p.Prime] :
    ∃ f g : ℤ_[p]⟦X⟧, f ≠ 0 ∧ TauCeti.psiSeries p f = 0 ∧ TauCeti.psiSeries p g ≠ 0 := by
  refine ⟨1 + PowerSeries.X, 1, ?_, TauCeti.psiSeries_one_add_X, ?_⟩
  · intro h
    have h0 := congrArg PowerSeries.constantCoeff h
    simp at h0
  · rw [TauCeti.psiSeries_one]
    exact one_ne_zero

/-- Explicit witness for the Berger–Perrin-Riou operator $\Delta_2$: on $\mathbb{Q}\llbracket X
\rrbracket$, $\Delta_2(\log(1 + X)) = 0$ while $\Delta_2(\log(1 + X)^3) = 6 \log(1 + X)^3 \ne 0$. -/
theorem mellinDelta_two_witness :
    mellinDelta ℚ 2 (PowerSeries.log ℚ) = 0 ∧
      mellinDelta ℚ 2 (PowerSeries.log ℚ ^ 3) = (6 : ℚ) • PowerSeries.log ℚ ^ 3 := by
  constructor
  · apply (expCoordEquiv ℚ).injective; ext n
    rw [coeff_expCoordEquiv_mellinDelta, expCoordEquiv_log, map_zero, map_zero, PowerSeries.coeff_X]
    split_ifs with hn
    · subst hn; simp [Nat.descFactorial]
    · simp
  · apply (expCoordEquiv ℚ).injective; ext n
    rw [coeff_expCoordEquiv_mellinDelta, map_smul, map_pow, expCoordEquiv_log,
      PowerSeries.coeff_smul, PowerSeries.coeff_X_pow]
    split_ifs with hn
    · subst hn; simp [Nat.descFactorial]
    · simp

end Witnesses

end SyntomicRegulator
