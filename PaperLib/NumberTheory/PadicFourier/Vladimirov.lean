module

public import PaperLib.NumberTheory.PadicFourier.Distribution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Vladimirov--Taibleson Fractional Differentiation Operator on $\mathbb{Q}_p^n$

This module develops the Vladimirov--Taibleson pseudo-differential / fractional differentiation
operator $D^{\alpha, n}$ ($\alpha > 0$) on $\mathbb{Q}_p^n = (\mathrm{Fin}\,n \to \mathbb{Q}_p)$
over `PaperLib.NumberTheory.PadicFourier.Distribution`:

1. **Fourier multipliers and truncated Riesz kernel**: radial symbols
   `vladimirovSymbol p n α ξ = ‖ξ‖ ^ α` and `vladimirovInvSymbol p n α ξ`, local constancy away
   from the origin, shellwise integrability of $\|y\|^{-\alpha - n}$ outside $B_p^n(\ell)$, and
   the exact spectral identity `integral_rieszKernel_sub_one`.
2. **Test-function operator and hypersingular integral representation**:
   `vladimirovTestFun p n α u` defined via $\mathcal{F}_p^{-1}(|\cdot|_p^\alpha \mathcal{F}_p u)$,
   pointwise hypersingular integral `vladimirovPointwise p n α f`, exact coincidence
   `vladimirovTestFun_eq_vladimirovPointwise`, exterior decay, and $L^1$ integrability.
3. **Lizorkin invariance and topological automorphism**: invariance of $\Phi(\mathbb{Q}_p^n)$
   under $D^{\alpha, n}$, two-sided inverse `vladimirovInvTestFun`, and topological linear
   automorphism `vladimirovLizorkinCLE : LizorkinTestFunction p n ≃L[ℂ] LizorkinTestFunction p n`.
4. **$L^2$-symmetry, distributional operator, and Kochubei's coincidence lemma**: symmetry
   `integral_vladimirovTestFun_mul`, continuous linear operator
   `vladimirovDistrib : LizorkinDistribution p n →L[ℂ] LizorkinDistribution p n`, Fourier
   intertwining with `lizorkinToPuncturedDistribInvFourier`, and Kochubei's coincidence lemma
   `vladimirovDistrib_regularLizorkinDistrib` for bounded locally constant functions.

## Main declarations

* `PadicAnalysis.vladimirovSymbol`, `PadicAnalysis.vladimirovInvSymbol`,
  `PadicAnalysis.integral_rieszKernel_sub_one`: radial symbol $|\xi|_p^\alpha$, inverse symbol,
  and truncated Riesz kernel spectral identity.
* `PadicAnalysis.vladimirovTestFun`, `PadicAnalysis.vladimirovPointwise`,
  `PadicAnalysis.vladimirovTestFun_eq_vladimirovPointwise`,
  `PadicAnalysis.vladimirovTestFun_eq_of_notMem_padicBall`,
  `PadicAnalysis.integrable_vladimirovTestFun`, `PadicAnalysis.padicFourier_vladimirovTestFun`:
  Vladimirov--Taibleson operator on $\mathcal{D}(\mathbb{Q}_p^n)$, hypersingular integral
  representation, exterior decay, and Fourier multiplier identity.
* `PadicAnalysis.vladimirovTestFun_mem_lizorkinSubmodule`, `PadicAnalysis.vladimirovInvTestFun`,
  `PadicAnalysis.vladimirovLizorkinCLE`: invariance of $\Phi(\mathbb{Q}_p^n)$ and topological
  automorphism.
* `PadicAnalysis.integral_vladimirovTestFun_mul`, `PadicAnalysis.vladimirovDistrib`,
  `PadicAnalysis.lizorkinToPuncturedDistribInvFourier_vladimirovDistrib`,
  `PadicAnalysis.locallyIntegrable_vladimirovPointwise`,
  `PadicAnalysis.vladimirovDistrib_regularLizorkinDistrib`: symmetry, distributional operator on
  $\Phi'(\mathbb{Q}_p^n)$, Fourier intertwining, and Kochubei's coincidence lemma.
* `PadicAnalysis.vladimirovPointwise_const_zero_witness`,
  `PadicAnalysis.vladimirovTestFun_unitBall_two_witness`: concrete $2$-adic witnesses.
-/

@[expose] public section

open Filter MeasureTheory Measure Set TauCeti Topology
open scoped ENNReal NNReal Pointwise

namespace PadicAnalysis

/-! ### Vladimirov Symbols and Truncated Riesz Kernel Integral -/

section VladimirovSymbolAndRiesz

variable (p n : ℕ) [Fact p.Prime]

/-- Fourier multiplier symbol $|\xi|_p^\alpha$ ($\alpha \in \mathbb{R}$) of the
Vladimirov--Taibleson operator $D^{\alpha, n}$ on $\mathbb{Q}_p^n$. -/
noncomputable def vladimirovSymbol (α : ℝ) (ξ : Fin n → ℚ_[p]) : ℝ :=
  ‖ξ‖ ^ α

/-- Definitional formula for `PadicAnalysis.vladimirovSymbol`. -/
theorem vladimirovSymbol_def (α : ℝ) (ξ : Fin n → ℚ_[p]) :
    vladimirovSymbol p n α ξ = ‖ξ‖ ^ α := rfl

/-- Value of `vladimirovSymbol p n α` at $\xi = 0$ for $\alpha > 0$. -/
@[simp, grind =]
theorem vladimirovSymbol_zero {α : ℝ} (hα : 0 < α) :
    vladimirovSymbol p n α (0 : Fin n → ℚ_[p]) = 0 := by
  rw [vladimirovSymbol_def, norm_zero, Real.zero_rpow hα.ne']

/-- Nonnegativity of `vladimirovSymbol p n α`. -/
theorem vladimirovSymbol_nonneg (α : ℝ) (ξ : Fin n → ℚ_[p]) :
    0 ≤ vladimirovSymbol p n α ξ :=
  Real.rpow_nonneg (norm_nonneg ξ) α

/-- Inverse Vladimirov symbol $m_{-\alpha}(\xi) = |\xi|_p^{-\alpha}$ for $\xi \ne 0$ and
$m_{-\alpha}(0) = 0$. -/
noncomputable def vladimirovInvSymbol (α : ℝ) (ξ : Fin n → ℚ_[p]) : ℝ := by
  classical
  exact if ξ = 0 then 0 else ‖ξ‖ ^ (-α)

/-- Definitional formula for `PadicAnalysis.vladimirovInvSymbol`. -/
theorem vladimirovInvSymbol_def (α : ℝ) (ξ : Fin n → ℚ_[p]) :
    vladimirovInvSymbol p n α ξ =
      have := Classical.decEq (Fin n → ℚ_[p])
      if ξ = 0 then 0 else ‖ξ‖ ^ (-α) := by
  dsimp [vladimirovInvSymbol]
  split_ifs <;> rfl

/-- Value of `vladimirovInvSymbol p n α` at $\xi = 0$. -/
@[simp, grind =]
theorem vladimirovInvSymbol_zero (α : ℝ) :
    vladimirovInvSymbol p n α (0 : Fin n → ℚ_[p]) = 0 := by
  simp [vladimirovInvSymbol_def]

/-- Product of `vladimirovSymbol p n α` and `vladimirovInvSymbol p n α` away from $0$. -/
theorem vladimirovSymbol_mul_invSymbol_of_ne_zero (α : ℝ) {ξ : Fin n → ℚ_[p]} (hξ : ξ ≠ 0) :
    vladimirovSymbol p n α ξ * vladimirovInvSymbol p n α ξ = 1 := by
  classical
  simp only [vladimirovSymbol_def, vladimirovInvSymbol_def, hξ, ↓reduceIte]
  rw [← Real.rpow_add (norm_pos_iff.mpr hξ), add_neg_cancel, Real.rpow_zero]

private lemma norm_add_eq_of_notMem_padicBall {γ : ℤ} {ξ η : Fin n → ℚ_[p]}
    (hξ : ξ ∉ padicBall p n γ) (hη : η ∈ padicBall p n γ) :
    ‖ξ + η‖ = ‖ξ‖ := by
  rw [mem_padicBall_iff, not_le] at hξ
  rw [mem_padicBall_iff] at hη
  exact norm_add_eq_max_of_ne_norm p n (ne_of_gt (hη.trans_lt hξ)) |>.trans
    (max_eq_left (hη.trans hξ.le))

/-- On the complement of `padicBall p n γ`, `vladimirovSymbol p n α` is invariant under
translations by `padicBall p n γ`. -/
theorem vladimirovSymbol_add_of_notMem_padicBall (α : ℝ) {γ : ℤ}
    {ξ η : Fin n → ℚ_[p]} (hξ : ξ ∉ padicBall p n γ) (hη : η ∈ padicBall p n γ) :
    vladimirovSymbol p n α (ξ + η) = vladimirovSymbol p n α ξ := by
  rw [vladimirovSymbol_def, vladimirovSymbol_def, norm_add_eq_of_notMem_padicBall p n hξ hη]

/-- On the complement of `padicBall p n γ`, `vladimirovInvSymbol p n α` is invariant under
translations by `padicBall p n γ`. -/
theorem vladimirovInvSymbol_add_of_notMem_padicBall (α : ℝ) {γ : ℤ}
    {ξ η : Fin n → ℚ_[p]} (hξ : ξ ∉ padicBall p n γ) (hη : η ∈ padicBall p n γ) :
    vladimirovInvSymbol p n α (ξ + η) = vladimirovInvSymbol p n α ξ := by
  classical
  have hξ0 : ξ ≠ 0 := fun h0 ↦ hξ (h0 ▸ zero_mem_padicBall p n γ)
  have hξη_not : ξ + η ∉ padicBall p n γ := by
    rw [mem_padicBall_iff, norm_add_eq_of_notMem_padicBall p n hξ hη]
    exact hξ
  have hξη0 : ξ + η ≠ 0 := fun h0 ↦ hξη_not (h0 ▸ zero_mem_padicBall p n γ)
  simp only [vladimirovInvSymbol_def, hξη0, hξ0, ↓reduceIte]
  rw [norm_add_eq_of_notMem_padicBall p n hξ hη]

section RieszKernel

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma prime_real_gt_one : (1 : ℝ) < p :=
  Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma prime_real_pos : (0 : ℝ) < p :=
  Nat.cast_pos.mpr (Fact.out : p.Prime).pos

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma compl_padicBall_eq_iUnion_padicSphere (ℓ : ℤ) :
    (padicBall p n ℓ)ᶜ = ⋃ k : ℕ, padicSphere p n (ℓ + 1 + k) := by
  ext y
  simp only [mem_compl_iff, mem_padicBall_iff, not_le, mem_iUnion, mem_padicSphere_iff]
  constructor
  · intro hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp only [norm_zero] at hy
      exact not_lt_of_ge (zpow_nonneg (prime_real_pos p).le ℓ) hy
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (Subsingleton.elim y 0) hy0
    · obtain ⟨γ, hγ⟩ := norm_eq_zpow_of_ne_zero p n hn hy0
      rw [hγ] at hy
      have hlt : ℓ < γ := (zpow_right_strictMono₀ (prime_real_gt_one p)).lt_iff_lt.mp hy
      refine ⟨(γ - (ℓ + 1)).toNat, ?_⟩
      rw [hγ]
      congr 1
      omega
  · rintro ⟨k, hk⟩
    rw [hk]
    exact zpow_right_strictMono₀ (prime_real_gt_one p) (by omega)

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma rpow_norm_eq_zpow_on_padicSphere (r : ℝ) (γ : ℤ) {y : Fin n → ℚ_[p]}
    (hy : y ∈ padicSphere p n γ) :
    ‖y‖ ^ r = (p : ℝ) ^ (r * γ) := by
  rw [(mem_padicSphere_iff p n).mp hy,
    ← Real.rpow_intCast (p : ℝ) γ, ← Real.rpow_mul (prime_real_pos p).le, mul_comm]

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma rpow_neg_alpha_sub_one_lt_one {α : ℝ} (hα : 0 < α) :
    (p : ℝ) ^ (-α) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (prime_real_gt_one p) (neg_lt_zero.mpr hα)

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma summable_shell_riesz (_hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) (ℓ : ℤ) :
    Summable fun k : ℕ ↦
      ((1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ ((n : ℤ) * (ℓ + 1 + k))) *
        (p : ℝ) ^ ((-α - n) * (ℓ + 1 + k)) := by
  have hp_pos : (0 : ℝ) < p := prime_real_pos p
  have hterm (k : ℕ) :
      ((1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ ((n : ℤ) * (ℓ + 1 + k))) *
        (p : ℝ) ^ ((-α - n) * (ℓ + 1 + k)) =
      ((1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ (-α * (ℓ + 1))) *
        ((p : ℝ) ^ (-α)) ^ k := by
    rw [← Real.rpow_intCast (p : ℝ) ((n : ℤ) * (ℓ + 1 + k)),
      ← Real.rpow_natCast ((p : ℝ) ^ (-α)) k, ← Real.rpow_mul hp_pos.le]
    have hmul :
        (p : ℝ) ^ (((n : ℤ) * (ℓ + 1 + k) : ℤ) : ℝ) * (p : ℝ) ^ ((-α - n) * (ℓ + 1 + k)) =
          (p : ℝ) ^ (-α * (ℓ + 1)) * (p : ℝ) ^ (-α * (k : ℝ)) := by
      rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
      congr 1
      push_cast
      ring
    calc ((1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ (((n : ℤ) * (ℓ + 1 + k) : ℤ) : ℝ)) *
          (p : ℝ) ^ ((-α - n) * (ℓ + 1 + k))
        = (1 - (p : ℝ) ^ (-(n : ℤ))) *
            ((p : ℝ) ^ (((n : ℤ) * (ℓ + 1 + k) : ℤ) : ℝ) *
              (p : ℝ) ^ ((-α - n) * (ℓ + 1 + k))) := by
          ring
      _ = (1 - (p : ℝ) ^ (-(n : ℤ))) *
            ((p : ℝ) ^ (-α * (ℓ + 1)) * (p : ℝ) ^ (-α * (k : ℝ))) := by rw [hmul]
      _ = ((1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ (-α * (ℓ + 1))) *
            (p : ℝ) ^ (-α * (k : ℝ)) := by ring
  simp_rw [hterm]
  exact (summable_geometric_of_lt_one (Real.rpow_nonneg hp_pos.le _)
    (rpow_neg_alpha_sub_one_lt_one p hα)).mul_left _

/-- Integrability of the Riesz weight $y \mapsto \|y\|^{-\alpha - n}$ on
$\mathbb{Q}_p^n \setminus B_p^n(\ell)$ for $n \ge 1$ and $\alpha > 0$. -/
theorem integrableOn_norm_rpow_compl_padicBall (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) (ℓ : ℤ) :
    IntegrableOn (fun y : Fin n → ℚ_[p] ↦ ‖y‖ ^ (-α - n)) (padicBall p n ℓ)ᶜ
      (padicAddHaar p n) := by
  rw [compl_padicBall_eq_iUnion_padicSphere]
  refine integrableOn_iUnion_of_summable_integral_norm
    (fun k ↦ (continuous_norm.continuousOn.rpow_const fun y hy ↦ Or.inl (by
      rw [(mem_padicSphere_iff p n).mp hy]
      exact (zpow_pos (prime_real_pos p) _).ne')).integrableOn_compact
      (isCompact_padicSphere p n hn (ℓ + 1 + k))) ?_
  have hint (k : ℕ) :
      ∫ y in padicSphere p n (ℓ + 1 + k), ‖‖y‖ ^ (-α - n)‖ ∂(padicAddHaar p n) =
        ((1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ ((n : ℤ) * (ℓ + 1 + k))) *
          (p : ℝ) ^ ((-α - n) * (ℓ + 1 + k)) := by
    have hcongr : EqOn (fun y : Fin n → ℚ_[p] ↦ ‖‖y‖ ^ (-α - n)‖)
        (fun _ ↦ (p : ℝ) ^ ((-α - n) * (ℓ + 1 + k))) (padicSphere p n (ℓ + 1 + k)) := by
      intro y hy
      dsimp only
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _),
        rpow_norm_eq_zpow_on_padicSphere p n _ _ hy]
      push_cast
      rfl
    rw [setIntegral_congr_fun (measurableSet_padicSphere p n hn (ℓ + 1 + k)) hcongr,
      setIntegral_const, smul_eq_mul, padicAddHaar_real_padicSphere p n hn]
  simp_rw [hint]
  exact summable_shell_riesz p n hn hα ℓ

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma prefactor_ne_zero {α : ℝ} (hα : 0 < α) :
    (1 - (p : ℂ) ^ (-(α : ℂ) - n)) ≠ 0 := by
  have hp1 : (1 : ℝ) < p := prime_real_gt_one p
  have hcast : (p : ℂ) ^ (-(α : ℂ) - n) = (((p : ℝ) ^ (-α - n) : ℝ) : ℂ) := by
    rw [show -(α : ℂ) - n = ((-α - n : ℝ) : ℂ) by push_cast; rfl]
    exact (Complex.ofReal_cpow (prime_real_pos p).le (-α - n)).symm
  rw [hcast]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
  have hlt : (p : ℝ) ^ (-α - n) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma one_sub_cpow_alpha_ne_zero {α : ℝ} (hα : 0 < α) :
    (1 - (p : ℂ) ^ (α : ℂ)) ≠ 0 := by
  have hcast : (p : ℂ) ^ (α : ℂ) = (((p : ℝ) ^ α : ℝ) : ℂ) :=
    (Complex.ofReal_cpow (prime_real_pos p).le α).symm
  rw [hcast]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
  have hgt : 1 < (p : ℝ) ^ α := Real.one_lt_rpow (prime_real_gt_one p) hα
  linarith

/-- **Truncated Riesz kernel spectral identity**: for $n \ge 1$, $\alpha > 0$,
$\ell \in \mathbb{Z}$,
and $\|\xi\| \le p^{-\ell}$,
$$\frac{1 - p^\alpha}{1 - p^{-\alpha - n}} \int_{\mathbb{Q}_p^n \setminus B_p^n(\ell)}
\|y\|^{-\alpha - n} (\psi_p(\xi \cdot y) - 1)\,d\mu_p^n(y) = \|\xi\|^\alpha.$$ -/
theorem integral_rieszKernel_sub_one (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) (ℓ : ℤ)
    {ξ : Fin n → ℚ_[p]} (hξ : ‖ξ‖ ≤ (p : ℝ) ^ (-ℓ)) :
    ((1 - (p : ℂ) ^ (α : ℂ)) / (1 - (p : ℂ) ^ (-(α : ℂ) - n))) *
      ∫ y in (padicBall p n ℓ)ᶜ,
        ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (padicCanonicalAddChar p (padicDot ξ y) - 1)
        ∂(padicAddHaar p n) =
      ((‖ξ‖ ^ α : ℝ) : ℂ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ0
  · simp [hα.ne']
  · obtain ⟨m, hm⟩ := norm_eq_zpow_of_ne_zero p n hn hξ0
    have hp_pos : (0 : ℝ) < p := prime_real_pos p
    have hp1 : (1 : ℝ) < p := prime_real_gt_one p
    have hm_le : m ≤ -ℓ := (zpow_right_strictMono₀ hp1).le_iff_le.mp (hm ▸ hξ)
    have hψ_cont : Continuous (padicCanonicalAddChar p) :=
      (isSmoothUnitaryAddChar_iff.mp (isSmoothUnitaryAddChar_padicCanonicalAddChar p)).1
    have hdisj : Pairwise fun i j : ℕ ↦
        Disjoint (padicSphere p n (ℓ + 1 + i)) (padicSphere p n (ℓ + 1 + j)) :=
      fun i j hij ↦ pairwiseDisjoint_padicSphere p n (by omega)
    have hmeas : ∀ k : ℕ, MeasurableSet (padicSphere p n (ℓ + 1 + k)) :=
      fun k ↦ measurableSet_padicSphere p n hn (ℓ + 1 + k)
    have hdot_cont : Continuous (fun y : Fin n → ℚ_[p] ↦ padicDot ξ y) := by
      simp only [padicDot_def]; fun_prop
    have hint_compl : IntegrableOn (fun y : Fin n → ℚ_[p] ↦
        ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (padicCanonicalAddChar p (padicDot ξ y) - 1))
        (padicBall p n ℓ)ᶜ (padicAddHaar p n) := by
      refine Integrable.mono' ((integrableOn_norm_rpow_compl_padicBall p n hn hα ℓ).const_mul 2)
        (((Complex.measurable_ofReal.comp
          (measurable_norm.pow_const (-α - n))).aestronglyMeasurable).mul
          ((hψ_cont.comp hdot_cont).sub continuous_const).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg y) _)
      calc ‖padicCanonicalAddChar p (padicDot ξ y) - 1‖
          ≤ ‖padicCanonicalAddChar p (padicDot ξ y)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by
          rw [(isSmoothUnitaryAddChar_iff.mp
            (isSmoothUnitaryAddChar_padicCanonicalAddChar p)).2.1, norm_one]; norm_num
    rw [compl_padicBall_eq_iUnion_padicSphere] at hint_compl ⊢
    rw [integral_iUnion hmeas hdisj hint_compl]
    let k₀ : ℕ := (1 - m - (ℓ + 1)).toNat
    have hk₀_eq : ℓ + 1 + (k₀ : ℤ) = 1 - m := by dsimp [k₀]; omega
    have hdot_cont' : Continuous (fun y : Fin n → ℚ_[p] ↦ padicDot y ξ) := by
      simp only [padicDot_def]; fun_prop
    have hshell (k : ℕ) :
        ∫ y in padicSphere p n (ℓ + 1 + k),
          ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (padicCanonicalAddChar p (padicDot ξ y) - 1)
          ∂(padicAddHaar p n) =
        if k < k₀ then 0
        else if k = k₀ then -(((p : ℝ) ^ (-α * (1 - m)) : ℝ) : ℂ)
        else -(((1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ (-α * (ℓ + 1 + k)) : ℝ) : ℂ) := by
      set γ : ℤ := ℓ + 1 + k
      have hcongr : EqOn (fun y : Fin n → ℚ_[p] ↦
          ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (padicCanonicalAddChar p (padicDot ξ y) - 1))
          (fun y ↦ (((p : ℝ) ^ ((-α - n) * γ) : ℝ) : ℂ) *
            (padicCanonicalAddChar p (padicDot y ξ) - 1))
          (padicSphere p n γ) := by
        intro y hy
        dsimp only
        rw [rpow_norm_eq_zpow_on_padicSphere p n (-α - n) γ hy, padicDot_comm ξ y]
      rw [setIntegral_congr_fun (measurableSet_padicSphere p n hn γ) hcongr, integral_const_mul]
      have hint_char : IntegrableOn (fun y : Fin n → ℚ_[p] ↦
          padicCanonicalAddChar p (padicDot y ξ)) (padicSphere p n γ) (padicAddHaar p n) :=
        (hψ_cont.comp hdot_cont').continuousOn.integrableOn_compact
          (isCompact_padicSphere p n hn γ)
      rw [integral_sub hint_char (integrableOn_const (hs := by
        rw [padicAddHaar_padicSphere p n hn]; exact ENNReal.mul_ne_top (by simp)
          (ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
            (ENNReal.natCast_ne_top p) _))),
        setIntegral_const, Complex.real_smul, mul_one, padicAddHaar_real_padicSphere p n hn]
      by_cases hk_lt : k < k₀
      · simp only [hk_lt, ↓reduceIte]
        have hγ_le : m ≤ -γ := by dsimp [γ]; omega
        rw [integral_padicSphere_padicCanonicalAddChar_of_le p n hn γ
          (by rw [hm]; exact zpow_le_zpow_right₀ hp1.le hγ_le), sub_self, mul_zero]
      · simp only [hk_lt, ↓reduceIte]
        by_cases hk : k = k₀
        · subst hk
          have hγ_eq : γ = 1 - m := hk₀_eq
          simp only [↓reduceIte]
          rw [integral_padicSphere_padicCanonicalAddChar_of_eq p n hn γ
            (by rw [hm, hγ_eq]; congr 1; omega), hγ_eq]
          have hpow_eq :
              ((p : ℝ) ^ ((-α - n) * (1 - m)) : ℝ) *
                (-((p : ℝ) ^ ((n : ℤ) * (1 - m - 1))) -
                  (1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ ((n : ℤ) * (1 - m))) =
              -((p : ℝ) ^ (-α * (1 - m))) := by
            have h1 : (p : ℝ) ^ ((n : ℤ) * (1 - m - 1)) =
                (p : ℝ) ^ (-(n : ℤ)) * (p : ℝ) ^ ((n : ℤ) * (1 - m)) := by
              rw [show (n : ℤ) * (1 - m - 1) = -(n : ℤ) + (n : ℤ) * (1 - m) by ring,
                zpow_add₀ hp_pos.ne']
            have h2 : (p : ℝ) ^ ((-α - n) * (1 - m)) * (p : ℝ) ^ ((n : ℤ) * (1 - m)) =
                (p : ℝ) ^ (-α * (1 - m)) := by
              rw [← Real.rpow_intCast (p : ℝ) ((n : ℤ) * (1 - m)), ← Real.rpow_add hp_pos]
              congr 1; push_cast; ring
            calc (p : ℝ) ^ ((-α - n) * (1 - m)) *
                  (-((p : ℝ) ^ ((n : ℤ) * (1 - m - 1))) -
                    (1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ ((n : ℤ) * (1 - m)))
                = -((p : ℝ) ^ ((-α - n) * (1 - m)) * (p : ℝ) ^ ((n : ℤ) * (1 - m))) := by
                  rw [h1]; ring
              _ = -((p : ℝ) ^ (-α * (1 - m))) := by rw [h2]
          exact_mod_cast hpow_eq
        · simp only [hk, ↓reduceIte]
          have hγ_ge : 2 - γ ≤ m := by dsimp [γ]; omega
          rw [integral_padicSphere_padicCanonicalAddChar_of_ge p n hn γ
            (by rw [hm]; exact zpow_le_zpow_right₀ hp1.le hγ_ge)]
          have hpow_eq :
              (p : ℝ) ^ ((-α - n) * (γ : ℝ)) *
                (0 - (1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ ((n : ℤ) * γ)) =
              -((1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ (-α * (γ : ℝ))) := by
            have h2 : (p : ℝ) ^ ((-α - n) * (γ : ℝ)) * (p : ℝ) ^ ((n : ℤ) * γ) =
                (p : ℝ) ^ (-α * (γ : ℝ)) := by
              rw [← Real.rpow_intCast (p : ℝ) ((n : ℤ) * γ), ← Real.rpow_add hp_pos]
              congr 1; push_cast; ring
            calc (p : ℝ) ^ ((-α - n) * (γ : ℝ)) *
                  (0 - (1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ ((n : ℤ) * γ))
                = -(1 - (p : ℝ) ^ (-(n : ℤ))) *
                    ((p : ℝ) ^ ((-α - n) * (γ : ℝ)) * (p : ℝ) ^ ((n : ℤ) * γ)) := by ring
              _ = -((1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ (-α * (γ : ℝ))) := by rw [h2]; ring
          exact_mod_cast hpow_eq
    simp_rw [hshell]
    let r : ℝ := (p : ℝ) ^ (-α)
    have hr_nonneg : 0 ≤ r := Real.rpow_nonneg hp_pos.le _
    have hr_lt : r < 1 := rpow_neg_alpha_sub_one_lt_one p hα
    let c₁ : ℝ := -((1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ (-α * (2 - m)))
    have hgeom : HasSum (fun j : ℕ ↦ c₁ * r ^ j) (c₁ * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr_nonneg hr_lt).mul_left c₁
    let f_tail : ℕ → ℝ := fun k ↦
      if k < k₀ + 1 then 0
      else -((1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ (-α * (ℓ + 1 + k)))
    have htail : HasSum f_tail (c₁ * (1 - r)⁻¹) := by
      have h0 : ∑ i ∈ Finset.range (k₀ + 1), f_tail i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi' : i < k₀ + 1 := Finset.mem_range.mp hi
          simp only [f_tail, hi', ↓reduceIte]
      rw [show c₁ * (1 - r)⁻¹ = c₁ * (1 - r)⁻¹ + ∑ i ∈ Finset.range (k₀ + 1), f_tail i by
        rw [h0, add_zero], ← hasSum_nat_add_iff (k₀ + 1)]
      have hshift_eq : (fun j : ℕ ↦ f_tail (j + (k₀ + 1))) = fun j : ℕ ↦ c₁ * r ^ j := by
        ext j
        have hnot : ¬ (j + (k₀ + 1) < k₀ + 1) := by omega
        simp only [f_tail, hnot, ↓reduceIte, c₁]
        have hpow : (p : ℝ) ^ (-α * (ℓ + 1 + (j + (k₀ + 1) : ℕ))) =
            (p : ℝ) ^ (-α * (2 - m)) * r ^ j := by
          dsimp [r]
          rw [← Real.rpow_natCast ((p : ℝ) ^ (-α)) j, ← Real.rpow_mul hp_pos.le,
            ← Real.rpow_add hp_pos]
          congr 1
          have hk₀' : (ℓ : ℝ) + 1 + (k₀ : ℝ) = 1 - (m : ℝ) := by exact_mod_cast hk₀_eq
          push_cast
          linear_combination -α * hk₀'
        rw [hpow]
        ring
      rw [hshift_eq]
      exact hgeom
    let f_pt : ℕ → ℝ := fun k ↦ if k = k₀ then -((p : ℝ) ^ (-α * (1 - m))) else 0
    have hpt_sum : HasSum f_pt (-((p : ℝ) ^ (-α * (1 - m)))) :=
      hasSum_ite_eq k₀ (-((p : ℝ) ^ (-α * (1 - m))))
    have hsum_real : HasSum (fun k : ℕ ↦
        if k < k₀ then 0
        else if k = k₀ then -((p : ℝ) ^ (-α * (1 - m)))
        else -((1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ (-α * (ℓ + 1 + k))))
        (-((p : ℝ) ^ (-α * (1 - m))) + c₁ * (1 - r)⁻¹) := by
      convert hpt_sum.add htail using 1
      ext k
      by_cases hlt : k < k₀
      · have hne : k ≠ k₀ := by omega
        have hlt1 : k < k₀ + 1 := by omega
        simp only [hlt, hne, hlt1, f_pt, f_tail, ↓reduceIte, add_zero]
      · by_cases heq : k = k₀
        · have hlt1 : k < k₀ + 1 := by omega
          subst heq
          simp only [hlt, hlt1, f_pt, f_tail, ↓reduceIte, add_zero]
        · have hnot1 : ¬ (k < k₀ + 1) := by omega
          simp only [hlt, heq, hnot1, f_pt, f_tail, ↓reduceIte, zero_add]
    have hsum_complex :
        ∑' k : ℕ, (if k < k₀ then 0
          else if k = k₀ then -(((p : ℝ) ^ (-α * (1 - m)) : ℝ) : ℂ)
          else -(((1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ (-α * (ℓ + 1 + k)) : ℝ) : ℂ)) =
        ((-((p : ℝ) ^ (-α * (1 - m))) + c₁ * (1 - r)⁻¹ : ℝ) : ℂ) := by
      have hcast_fn : (fun k : ℕ ↦
          if k < k₀ then 0
          else if k = k₀ then -(((p : ℝ) ^ (-α * (1 - m)) : ℝ) : ℂ)
          else -(((1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ (-α * (ℓ + 1 + k)) : ℝ) : ℂ)) =
        fun k ↦ ((if k < k₀ then 0
          else if k = k₀ then -((p : ℝ) ^ (-α * (1 - m)))
          else -((1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ (-α * (ℓ + 1 + k))) : ℝ) : ℂ) := by
        ext k; split_ifs <;> simp
      rw [hcast_fn]
      exact (Complex.ofRealCLM.hasSum hsum_real).tsum_eq
    rw [hsum_complex]
    have h1mr : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt.ne'
    have h1pan : 1 - (p : ℝ) ^ (-α - n) ≠ 0 := by
      have hlt : (p : ℝ) ^ (-α - n) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have h1pa : 1 - (p : ℝ) ^ α ≠ 0 := by
      have hgt : 1 < (p : ℝ) ^ α := Real.one_lt_rpow hp1 hα
      linarith
    have hreal_id :
        ((1 - (p : ℝ) ^ α) / (1 - (p : ℝ) ^ (-α - n))) *
          (-((p : ℝ) ^ (-α * (1 - m))) + c₁ * (1 - r)⁻¹) =
          (p : ℝ) ^ (α * m) := by
      have hc₁_val : c₁ = -(1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ (-α * (1 - m)) * r := by
        dsimp [c₁, r]
        rw [show -α * (2 - (m : ℝ)) = -α * (1 - (m : ℝ)) + -α by ring, Real.rpow_add hp_pos]
        ring
      have hsplit1 : (p : ℝ) ^ (-α * (1 - m)) = (p : ℝ) ^ (α * m) * r := by
        dsimp [r]; rw [← Real.rpow_add hp_pos]; congr 1; ring
      have hsplit2 : (p : ℝ) ^ (-(n : ℤ)) * r = (p : ℝ) ^ (-α - n) := by
        dsimp [r]; rw [← Real.rpow_intCast (p : ℝ) (-(n : ℤ)), ← Real.rpow_add hp_pos]
        congr 1; push_cast; ring
      have hsplit3 : (p : ℝ) ^ α * r = 1 := by
        dsimp [r]; rw [← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero]
      rw [hc₁_val]
      have hfac :
          -((p : ℝ) ^ (-α * (1 - m))) +
            -(1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ (-α * (1 - m)) * r * (1 - r)⁻¹ =
          (p : ℝ) ^ (-α * (1 - m)) * (-1 - (1 - (p : ℝ) ^ (-(n : ℤ))) * r * (1 - r)⁻¹) := by
        ring
      rw [hfac, hsplit1]
      have hinner :
          r * (-1 - (1 - (p : ℝ) ^ (-(n : ℤ))) * r * (1 - r)⁻¹) =
            (1 - (p : ℝ) ^ (-α - n)) / (1 - (p : ℝ) ^ α) := by
        field_simp
        linear_combination (1 - r * (p : ℝ) ^ (-(n : ℤ))) * hsplit3 - (1 - r) * hsplit2
      calc ((1 - (p : ℝ) ^ α) / (1 - (p : ℝ) ^ (-α - n))) *
            ((p : ℝ) ^ (α * m) * r * (-1 - (1 - (p : ℝ) ^ (-(n : ℤ))) * r * (1 - r)⁻¹))
          = ((1 - (p : ℝ) ^ α) / (1 - (p : ℝ) ^ (-α - n))) * (p : ℝ) ^ (α * m) *
              (r * (-1 - (1 - (p : ℝ) ^ (-(n : ℤ))) * r * (1 - r)⁻¹)) := by ring
        _ = ((1 - (p : ℝ) ^ α) / (1 - (p : ℝ) ^ (-α - n))) * (p : ℝ) ^ (α * m) *
              ((1 - (p : ℝ) ^ (-α - n)) / (1 - (p : ℝ) ^ α)) := by rw [hinner]
        _ = (p : ℝ) ^ (α * m) := by field_simp
    have hcast_lhs :
        ((1 - (p : ℂ) ^ (α : ℂ)) / (1 - (p : ℂ) ^ (-(α : ℂ) - n))) *
          ((-((p : ℝ) ^ (-α * (1 - m))) + c₁ * (1 - r)⁻¹ : ℝ) : ℂ) =
        ((((1 - (p : ℝ) ^ α) / (1 - (p : ℝ) ^ (-α - n))) *
          (-((p : ℝ) ^ (-α * (1 - m))) + c₁ * (1 - r)⁻¹) : ℝ) : ℂ) := by
      have ha1 : (p : ℂ) ^ (α : ℂ) = (((p : ℝ) ^ α : ℝ) : ℂ) :=
        (Complex.ofReal_cpow hp_pos.le α).symm
      have ha2 : (p : ℂ) ^ (-(α : ℂ) - n) = (((p : ℝ) ^ (-α - n) : ℝ) : ℂ) := by
        rw [show -(α : ℂ) - n = ((-α - n : ℝ) : ℂ) by push_cast; rfl]
        exact (Complex.ofReal_cpow (prime_real_pos p).le (-α - n)).symm
      rw [ha1, ha2]
      push_cast
      rfl
    rw [hcast_lhs, hreal_id, hm, ← Real.rpow_intCast (p : ℝ) m, ← Real.rpow_mul hp_pos.le,
      mul_comm (m : ℝ) α]

end RieszKernel

end VladimirovSymbolAndRiesz

/-! ### Vladimirov--Taibleson Operator on Test Functions and Hypersingular Representation -/

section VladimirovTestFunctions

variable (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- The Vladimirov--Taibleson fractional differentiation operator
$(D^{\alpha, n} u)(x) = \mathcal{F}_p^{-1}(|\cdot|_p^\alpha\,\mathcal{F}_p u)(x)$
on Schwartz--Bruhat test functions $u \in \mathcal{D}(\mathbb{Q}_p^n)$. -/
noncomputable def vladimirovTestFun (α : ℝ) (u : BruhatTestFunction p n)
    (x : Fin n → ℚ_[p]) : ℂ :=
  padicInvFourier p n (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ) * padicFourier p n u ξ) x

/-- Definitional formula for `PadicAnalysis.vladimirovTestFun`. -/
theorem vladimirovTestFun_def (α : ℝ) (u : BruhatTestFunction p n) (x : Fin n → ℚ_[p]) :
    vladimirovTestFun p n α u x =
      padicInvFourier p n (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ) * padicFourier p n u ξ) x := rfl

/-- Pointwise hypersingular integral
$(D^{\alpha, n}_{\mathrm{pt}} f)(x) = \frac{1 - p^\alpha}{1 - p^{-\alpha - n}}
\int_{\mathbb{Q}_p^n} \|y\|^{-\alpha - n} (f(x - y) - f(x))\,d\mu_p^n(y)$
for a function $f \colon \mathbb{Q}_p^n \to \mathbb{C}$. -/
noncomputable def vladimirovPointwise (α : ℝ) (f : (Fin n → ℚ_[p]) → ℂ)
    (x : Fin n → ℚ_[p]) : ℂ :=
  ((1 - (p : ℂ) ^ (α : ℂ)) / (1 - (p : ℂ) ^ (-(α : ℂ) - n))) *
    ∫ y, ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (f (x - y) - f x) ∂(padicAddHaar p n)

/-- Definitional formula for `PadicAnalysis.vladimirovPointwise`. -/
theorem vladimirovPointwise_def (α : ℝ) (f : (Fin n → ℚ_[p]) → ℂ) (x : Fin n → ℚ_[p]) :
    vladimirovPointwise p n α f x =
      ((1 - (p : ℂ) ^ (α : ℂ)) / (1 - (p : ℂ) ^ (-(α : ℂ) - n))) *
        ∫ y, ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (f (x - y) - f x) ∂(padicAddHaar p n) := rfl

private lemma padicFourier_eq_zero_of_notMem_padicBall {ℓ N : ℤ} {u : BruhatTestFunction p n}
    (hu : u ∈ bruhatLevelSubmodule p n ℓ N) {ξ : Fin n → ℚ_[p]}
    (hξ : ξ ∉ padicBall p n (-ℓ)) :
    padicFourier p n u ξ = 0 := by
  have hψ := isSmoothUnitaryAddChar_padicCanonicalAddChar p
  rw [mem_padicBall_iff, not_le] at hξ
  have hp_pos : (0 : ℝ) < p := prime_real_pos p
  have hξ_ne : ξ ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at hξ
    exact not_lt_of_ge (zpow_nonneg hp_pos.le (-ℓ)) hξ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (Subsingleton.elim ξ 0) hξ_ne
  · obtain ⟨k, hk⟩ := norm_eq_zpow_of_ne_zero p n hn hξ_ne
    have hk_gt : -ℓ < k := (zpow_right_strictMono₀ (prime_real_gt_one p)).lt_iff_lt.mp (hk ▸ hξ)
    have hex_coord : ∃ j : Fin n, ‖ξ j‖ = ‖ξ‖ := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖ξ i‖) hne
      refine ⟨j, le_antisymm (norm_le_pi_norm ξ j) ?_⟩
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      exact fun i ↦ hj i (Finset.mem_univ i)
    obtain ⟨j₀, hj₀⟩ := hex_coord
    have hξj₀_ne : ξ j₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero, hk] at hj₀
      exact (zpow_pos hp_pos k).ne' hj₀.symm
    let h : Fin n → ℚ_[p] := Pi.single j₀ ((p : ℚ_[p])⁻¹ * (ξ j₀)⁻¹)
    have hh_single_norm : ‖h‖ = ‖(p : ℚ_[p])⁻¹ * (ξ j₀)⁻¹‖ := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_) ?_
      · by_cases hi : i = j₀
        · subst hi; simp [h]
        · simp only [h, Pi.single_eq_of_ne hi, norm_zero]; positivity
      · simpa [h] using norm_le_pi_norm h j₀
    have hh_norm : ‖h‖ = (p : ℝ) ^ (1 - k) := by
      rw [hh_single_norm, norm_mul, norm_inv, norm_inv,
        show (p : ℚ_[p]) = ((p : ℕ) : ℚ_[p]) from rfl, Padic.norm_p, hj₀, hk, inv_inv,
        ← zpow_neg, ← zpow_one_add₀ hp_pos.ne', ← sub_eq_add_neg]
    have hh_mem : h ∈ padicBall p n ℓ := by
      rw [mem_padicBall_iff, hh_norm]
      exact zpow_le_zpow_right₀ (prime_real_gt_one p).le (by omega)
    have hshift : padicFourier p n u ξ =
        padicCanonicalAddChar p (padicDot (-h) ξ) * padicFourier p n u ξ := by
      rw [padicFourier_def, ← integral_const_mul,
        ← integral_sub_right_eq_self (fun x ↦ u x * padicCanonicalAddChar p (padicDot x ξ)) h]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hsub_mem : -h ∈ padicBall p n ℓ := by
        rwa [mem_padicBall_iff, norm_neg, ← mem_padicBall_iff]
      rw [sub_eq_add_neg, hu.2 x (-h) hsub_mem, padicDot_add_left, AddChar.map_add_eq_mul]
      ring
    have hdot_eq : padicDot h ξ = (p : ℚ_[p])⁻¹ := by
      rw [padicDot_def, Finset.sum_eq_single j₀]
      · simp [h, mul_assoc, inv_mul_cancel₀ hξj₀_ne]
      · intro j _ hji; simp [h, Pi.single_eq_of_ne hji]
      · intro hj; exact (hj (Finset.mem_univ j₀)).elim
    have hchar_ne : padicCanonicalAddChar p (padicDot (-h) ξ) ≠ 1 := by
      rw [padicDot_neg_left, hdot_eq,
        (isSmoothUnitaryAddChar_padicCanonicalAddChar p).apply_neg]
      intro hconj
      have h1 : padicCanonicalAddChar p (p : ℚ_[p])⁻¹ = 1 := by
        have h2 := congrArg (starRingEnd ℂ) hconj
        simpa using h2
      exact padicCanonicalAddChar_inv_p_ne_one p h1
    by_contra hF_ne
    have hone : (1 : ℂ) = padicCanonicalAddChar p (padicDot (-h) ξ) := by
      calc (1 : ℂ) = padicFourier p n u ξ * (padicFourier p n u ξ)⁻¹ := (mul_inv_cancel₀ hF_ne).symm
        _ = (padicCanonicalAddChar p (padicDot (-h) ξ) * padicFourier p n u ξ) *
              (padicFourier p n u ξ)⁻¹ := by rw [← hshift]
        _ = padicCanonicalAddChar p (padicDot (-h) ξ) := by
          rw [mul_assoc, mul_inv_cancel₀ hF_ne, mul_one]
    exact hchar_ne hone.symm

/-- **Hypersingular integral representation** of `vladimirovTestFun`: for $n \ge 1$, $\alpha > 0$,
and $u \in \mathcal{D}(\mathbb{Q}_p^n)$,
$$(D^{\alpha, n} u)(x) = \frac{1 - p^\alpha}{1 - p^{-\alpha - n}}
\int_{\mathbb{Q}_p^n} \|y\|^{-\alpha - n} (u(x - y) - u(x))\,d\mu_p^n(y).$$ -/
theorem vladimirovTestFun_eq_vladimirovPointwise (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    (u : BruhatTestFunction p n) (x : Fin n → ℚ_[p]) :
    vladimirovTestFun p n α u x = vladimirovPointwise p n α u x := by
  obtain ⟨ℓ, N, -, hu⟩ := exists_mem_bruhatLevelSubmodule p n u
  have hψ := isSmoothUnitaryAddChar_padicCanonicalAddChar p
  have hψ_cont : Continuous (padicCanonicalAddChar p) := (isSmoothUnitaryAddChar_iff.mp hψ).1
  have hF_supp : ∀ ξ, ξ ∉ padicBall p n (-ℓ) → padicFourier p n u ξ = 0 :=
    fun ξ hξ ↦ padicFourier_eq_zero_of_notMem_padicBall p n hu hξ
  have hpoint_zero : ∀ y ∈ padicBall p n ℓ,
      ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (u (x - y) - u x) = 0 := by
    intro y hy
    have hneg : -y ∈ padicBall p n ℓ := by rwa [mem_padicBall_iff, norm_neg, ← mem_padicBall_iff]
    have hu_eq : u (x - y) = u x := by
      rw [sub_eq_add_neg]; exact hu.2 x (-y) hneg
    rw [hu_eq, sub_self, mul_zero]
  rw [vladimirovPointwise_def,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (padicBall p n ℓ)ᶜ)
      fun y hy ↦ hpoint_zero y (by simpa using hy)]
  let F : (Fin n → ℚ_[p]) → (Fin n → ℚ_[p]) → ℂ := fun y ξ ↦
    ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (padicCanonicalAddChar p (padicDot (-x) ξ) *
      (padicCanonicalAddChar p (padicDot y ξ) - 1) * padicFourier p n u ξ)
  have hFu_mem : padicFourier p n u ∈ localSchwartz (Fin n → ℚ_[p]) :=
    padicFourier_mem_localSchwartz p n u.mem_localSchwartz
  have hFu_int : Integrable (padicFourier p n u) (padicAddHaar p n) :=
    localSchwartz_integrable (padicAddHaar p n) hFu_mem
  have hF_int : Integrable (Function.uncurry F)
      (((padicAddHaar p n).restrict (padicBall p n ℓ)ᶜ).prod (padicAddHaar p n)) := by
    have hmeas_riesz : AEStronglyMeasurable
        (fun q : (Fin n → ℚ_[p]) × (Fin n → ℚ_[p]) ↦ ((‖q.1‖ ^ (-α - n) : ℝ) : ℂ))
        (((padicAddHaar p n).restrict (padicBall p n ℓ)ᶜ).prod (padicAddHaar p n)) :=
      (Complex.measurable_ofReal.comp
        ((measurable_norm.comp measurable_fst).pow_const (-α - n))).aestronglyMeasurable
    have hcont_dot1 : Continuous
        (fun q : (Fin n → ℚ_[p]) × (Fin n → ℚ_[p]) ↦ padicDot (-x) q.2) := by
      simp_rw [padicDot_def]; fun_prop
    have hcont_dot2 : Continuous
        (fun q : (Fin n → ℚ_[p]) × (Fin n → ℚ_[p]) ↦ padicDot q.1 q.2) := by
      simp_rw [padicDot_def]; fun_prop
    refine Integrable.mono'
      (((integrableOn_norm_rpow_compl_padicBall p n hn hα ℓ).const_mul 2).mul_prod hFu_int.norm)
      (hmeas_riesz.mul
        (((hψ_cont.comp hcont_dot1).mul
          ((hψ_cont.comp hcont_dot2).sub continuous_const)).mul
          (hFu_mem.1.continuous.comp continuous_snd)).aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ ?_)
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_mul, norm_mul,
      Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg q.1) _),
      (isSmoothUnitaryAddChar_iff.mp hψ).2.1, one_mul]
    have hdiff : ‖padicCanonicalAddChar p (padicDot q.1 q.2) - 1‖ ≤ 2 := by
      calc ‖padicCanonicalAddChar p (padicDot q.1 q.2) - 1‖
          ≤ ‖padicCanonicalAddChar p (padicDot q.1 q.2)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [(isSmoothUnitaryAddChar_iff.mp hψ).2.1, norm_one]; norm_num
    calc ‖q.1‖ ^ (-α - n) * (‖padicCanonicalAddChar p (padicDot q.1 q.2) - 1‖ *
          ‖padicFourier p n u q.2‖)
        ≤ ‖q.1‖ ^ (-α - n) * (2 * ‖padicFourier p n u q.2‖) := by gcongr
      _ = 2 * ‖q.1‖ ^ (-α - n) * ‖padicFourier p n u q.2‖ := by ring
  have hinner_y (y : Fin n → ℚ_[p]) :
      ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (u (x - y) - u x) = ∫ ξ, F y ξ ∂(padicAddHaar p n) := by
    have hinv1 := padicFourier_padicFourier_neg p n u.mem_localSchwartz (x - y)
    have hinv2 := padicFourier_padicFourier_neg p n u.mem_localSchwartz x
    rw [padicFourier_def] at hinv1 hinv2
    have hdot_c1 : Continuous (fun ξ : Fin n → ℚ_[p] ↦ padicDot ξ (-(x - y))) := by
      simp_rw [padicDot_def]; fun_prop
    have hdot_c2 : Continuous (fun ξ : Fin n → ℚ_[p] ↦ padicDot ξ (-x)) := by
      simp_rw [padicDot_def]; fun_prop
    have hint1 : Integrable (fun ξ : Fin n → ℚ_[p] ↦
        padicFourier p n u ξ * padicCanonicalAddChar p (padicDot ξ (-(x - y))))
        (padicAddHaar p n) :=
      (hFu_int.bdd_mul (hψ_cont.comp hdot_c1).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ by
          change ‖padicCanonicalAddChar p (padicDot ξ (-(x - y)))‖ ≤ 1
          rw [(isSmoothUnitaryAddChar_iff.mp hψ).2.1])).congr
        (Eventually.of_forall fun ξ ↦ mul_comm _ _)
    have hint2 : Integrable (fun ξ : Fin n → ℚ_[p] ↦
        padicFourier p n u ξ * padicCanonicalAddChar p (padicDot ξ (-x)))
        (padicAddHaar p n) :=
      (hFu_int.bdd_mul (hψ_cont.comp hdot_c2).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ by
          change ‖padicCanonicalAddChar p (padicDot ξ (-x))‖ ≤ 1
          rw [(isSmoothUnitaryAddChar_iff.mp hψ).2.1])).congr
        (Eventually.of_forall fun ξ ↦ mul_comm _ _)
    rw [← hinv1, ← hinv2, ← integral_sub hint1 hint2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [F]
    have hdot1 : padicDot ξ (-(x - y)) = padicDot (-x) ξ + padicDot y ξ := by
      rw [neg_sub, padicDot_comm ξ (y - x), sub_eq_add_neg, padicDot_add_left, add_comm]
    have hdot2 : padicDot ξ (-x) = padicDot (-x) ξ := padicDot_comm ξ (-x)
    rw [hdot1, hdot2, AddChar.map_add_eq_mul]
    ring
  simp_rw [hinner_y]
  rw [integral_integral_swap hF_int, ← integral_const_mul, vladimirovTestFun_def,
    padicInvFourier_def, padicFourier_def]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [F]
  have hfactor : (fun y : Fin n → ℚ_[p] ↦
      ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (padicCanonicalAddChar p (padicDot (-x) ξ) *
        (padicCanonicalAddChar p (padicDot y ξ) - 1) * padicFourier p n u ξ)) =
    fun y ↦ (((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (padicCanonicalAddChar p (padicDot ξ y) - 1)) *
      (padicCanonicalAddChar p (padicDot (-x) ξ) * padicFourier p n u ξ) := by
    ext y; rw [padicDot_comm ξ y]; ring
  simp_rw [hfactor, integral_mul_const, ← mul_assoc]
  by_cases hξ : ξ ∈ padicBall p n (-ℓ)
  · rw [integral_rieszKernel_sub_one p n hn hα ℓ ((mem_padicBall_iff p n).mp hξ),
      padicDot_comm (-x) ξ, ← vladimirovSymbol_def]
    ring
  · rw [hF_supp ξ hξ, mul_zero, mul_zero, zero_mul]

/-- Exterior decay of `vladimirovTestFun`: if $u$ vanishes outside $B_p^n(N)$ and $x \notin
B_p^n(N)$, then
$$(D^{\alpha, n} u)(x) = \frac{1 - p^\alpha}{1 - p^{-\alpha - n}}
\left(\int_{\mathbb{Q}_p^n} u(z)\,d\mu_p^n(z)\right) \|x\|^{-\alpha - n}.$$ -/
theorem vladimirovTestFun_eq_of_notMem_padicBall (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {N : ℤ} {u : BruhatTestFunction p n} (hsupp : ∀ z, z ∉ padicBall p n N → u z = 0)
    {x : Fin n → ℚ_[p]} (hx : x ∉ padicBall p n N) :
    vladimirovTestFun p n α u x =
      ((1 - (p : ℂ) ^ (α : ℂ)) / (1 - (p : ℂ) ^ (-(α : ℂ) - n))) *
        (∫ z, u z ∂(padicAddHaar p n)) * ((‖x‖ ^ (-α - n) : ℝ) : ℂ) := by
  rw [vladimirovTestFun_eq_vladimirovPointwise p n hn hα u x, vladimirovPointwise_def, hx_eq_zero]
  · simp_rw [sub_zero]
    have hcongr (y : Fin n → ℚ_[p]) :
        ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * u (x - y) =
          ((‖x‖ ^ (-α - n) : ℝ) : ℂ) * u (x - y) := by
      by_cases hxy : x - y ∈ padicBall p n N
      · have hnorm_eq : ‖y‖ = ‖x‖ := by
          have hlt : ‖x - y‖ < ‖x‖ :=
            lt_of_le_of_lt ((mem_padicBall_iff p n).mp hxy)
              (lt_of_not_ge fun hle ↦ hx ((mem_padicBall_iff p n).mpr hle))
          have hy_eq : y = x - (x - y) := by abel
          rw [hy_eq]
          exact (norm_sub_eq_max_of_ne_norm p n hlt.ne').trans (max_eq_left hlt.le)
        rw [hnorm_eq]
      · rw [hsupp (x - y) hxy, mul_zero, mul_zero]
    simp_rw [hcongr, integral_const_mul]
    have hshift : ∫ y, u (x - y) ∂(padicAddHaar p n) = ∫ z, u z ∂(padicAddHaar p n) := by
      have heq := integral_sub_left_eq_self u (padicAddHaar p n) x
      exact heq
    rw [hshift]
    ring
  where
    hx_eq_zero : u x = 0 := hsupp x hx

/-- $L^1(\mathbb{Q}_p^n, \mu_p^n)$-integrability of `vladimirovTestFun p n α u` for $n \ge 1$,
$\alpha > 0$, and $u \in \mathcal{D}(\mathbb{Q}_p^n)$. -/
theorem integrable_vladimirovTestFun (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    (u : BruhatTestFunction p n) :
    Integrable (vladimirovTestFun p n α u) (padicAddHaar p n) := by
  obtain ⟨ℓ, N, -, hu⟩ := exists_mem_bruhatLevelSubmodule p n u
  rw [← integrableOn_univ, ← union_compl_self (padicBall p n N)]
  refine IntegrableOn.union ?_ ?_
  · have hcont : Continuous (vladimirovTestFun p n α u) := by
      change Continuous (fun x ↦ padicFourier p n
        (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ) * padicFourier p n u ξ) (-x))
      refine (continuous_padicFourier p n ?_).comp continuous_neg
      have hFu_mem : padicFourier p n u ∈ localSchwartz (Fin n → ℚ_[p]) :=
        padicFourier_mem_localSchwartz p n u.mem_localSchwartz
      exact ((Complex.continuous_ofReal.comp
        (continuous_norm.rpow_const fun _ ↦ Or.inr hα.le)).mul
        hFu_mem.1.continuous).integrable_of_hasCompactSupport (μ := padicAddHaar p n)
        hFu_mem.2.mul_left
    exact hcont.continuousOn.integrableOn_compact (isCompact_padicBall p n N)
  · refine IntegrableOn.congr_fun
      ((integrableOn_norm_rpow_compl_padicBall p n hn hα N).ofReal.const_mul
        (((1 - (p : ℂ) ^ (α : ℂ)) / (1 - (p : ℂ) ^ (-(α : ℂ) - n))) *
          ∫ z, u z ∂(padicAddHaar p n)))
      (fun x hx ↦ (vladimirovTestFun_eq_of_notMem_padicBall p n hn hα hu.1 hx).symm)
      (measurableSet_padicBall p n N).compl

/-- If two continuous functions $f, g \colon \mathbb{Q}_p^n \to \mathbb{C}$ have equal
integrals against every test function in $\mathcal{D}(\mathbb{Q}_p^n)$, then $f = g$. -/
private lemma eq_of_integral_mul_bruhat_eq {f g : (Fin n → ℚ_[p]) → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ φ : BruhatTestFunction p n,
      ∫ η, f η * φ η ∂(padicAddHaar p n) = ∫ η, g η * φ η ∂(padicAddHaar p n)) :
    f = g := by
  ext ξ
  by_contra hne
  have hdiff_cont : Continuous (fun η ↦ f η - g η) := hf.sub hg
  have hpos : 0 < ‖f ξ - g ξ‖ / 2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hopen : IsOpen {η | ‖(f η - g η) - (f ξ - g ξ)‖ < ‖f ξ - g ξ‖ / 2} :=
    isOpen_lt ((hdiff_cont.sub continuous_const).norm) continuous_const
  obtain ⟨m, hm⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero
    ((continuous_const_add ξ).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds (by simp [hpos])))
  let S : Set (Fin n → ℚ_[p]) := ξ +ᵥ padicBall p n (-m)
  have hS_meas : MeasurableSet S := ((isOpen_padicBall p n (-m)).vadd ξ).measurableSet
  have hS_comp : IsCompact S := (isCompact_padicBall p n (-m)).vadd ξ
  have hint_zero : ∫ η in S, (f η - g η) ∂(padicAddHaar p n) = 0 := by
    have h1 := heq (bruhatCosetIndicator p n ξ (-m))
    rw [← sub_eq_zero, ← integral_sub
      (LocallyIntegrable.integrable_mul_bruhat p n hf.locallyIntegrable _)
      (LocallyIntegrable.integrable_mul_bruhat p n hg.locallyIntegrable _)] at h1
    have hcongr : (fun η ↦ f η * bruhatCosetIndicator p n ξ (-m) η -
        g η * bruhatCosetIndicator p n ξ (-m) η) = S.indicator (fun η ↦ f η - g η) := by
      ext η; rw [bruhatCosetIndicator_apply]
      by_cases hη : η ∈ S <;> simp [S, hη]
    rwa [hcongr, integral_indicator hS_meas] at h1
  have hdecomp : ∫ η in S, (f η - g η) ∂(padicAddHaar p n) =
      ∫ η in S, ((f ξ - g ξ) + ((f η - g η) - (f ξ - g ξ))) ∂(padicAddHaar p n) := by
    refine setIntegral_congr_fun hS_meas fun η _ ↦ by ring
  have hint1 : IntegrableOn (fun _ : Fin n → ℚ_[p] ↦ f ξ - g ξ) S (padicAddHaar p n) :=
    continuous_const.continuousOn.integrableOn_compact hS_comp
  have hint2 : IntegrableOn (fun η : Fin n → ℚ_[p] ↦ (f η - g η) - (f ξ - g ξ)) S
      (padicAddHaar p n) :=
    (hdiff_cont.sub continuous_const).continuousOn.integrableOn_compact hS_comp
  rw [hdecomp, integral_add hint1 hint2, setIntegral_const] at hint_zero
  have hvol_pos : 0 < (padicAddHaar p n).real S := by
    rw [measureReal_def, measure_vadd, ← measureReal_def, padicAddHaar_real_padicBall]
    exact zpow_pos (prime_real_pos p) _
  have hbound_err : ‖∫ η in S, ((f η - g η) - (f ξ - g ξ)) ∂(padicAddHaar p n)‖ ≤
      (‖f ξ - g ξ‖ / 2) * (padicAddHaar p n).real S := by
    calc ‖∫ η in S, ((f η - g η) - (f ξ - g ξ)) ∂(padicAddHaar p n)‖
        ≤ ∫ η in S, ‖(f η - g η) - (f ξ - g ξ)‖ ∂(padicAddHaar p n) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in S, (‖f ξ - g ξ‖ / 2) ∂(padicAddHaar p n) := by
          refine setIntegral_mono_on hint2.norm
            (continuous_const.continuousOn.integrableOn_compact hS_comp) hS_meas fun η hη ↦ ?_
          rcases mem_vadd_set.mp hη with ⟨w, hw, rfl⟩
          rw [padicBall_eq_localLatticeBox, neg_neg] at hw
          exact (hm hw).le
      _ = (‖f ξ - g ξ‖ / 2) * (padicAddHaar p n).real S := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hnorm_sum : ‖((padicAddHaar p n).real S • (f ξ - g ξ)) +
      ∫ η in S, ((f η - g η) - (f ξ - g ξ)) ∂(padicAddHaar p n)‖ = 0 := by
    rw [hint_zero, norm_zero]
  have htri : (padicAddHaar p n).real S * ‖f ξ - g ξ‖ ≤
      ‖∫ η in S, ((f η - g η) - (f ξ - g ξ)) ∂(padicAddHaar p n)‖ := by
    have h2 : ‖(padicAddHaar p n).real S • (f ξ - g ξ)‖ =
        (padicAddHaar p n).real S * ‖f ξ - g ξ‖ := by
      rw [Complex.real_smul, norm_mul, Complex.norm_of_nonneg hvol_pos.le]
    have h3 : ‖(padicAddHaar p n).real S • (f ξ - g ξ)‖ ≤
        ‖∫ η in S, ((f η - g η) - (f ξ - g ξ)) ∂(padicAddHaar p n)‖ := by
      have h0 : ‖(padicAddHaar p n).real S • (f ξ - g ξ)‖ -
          ‖-∫ η in S, ((f η - g η) - (f ξ - g ξ)) ∂(padicAddHaar p n)‖ ≤
          ‖((padicAddHaar p n).real S • (f ξ - g ξ)) -
            (-∫ η in S, ((f η - g η) - (f ξ - g ξ)) ∂(padicAddHaar p n))‖ :=
        norm_sub_norm_le _ _
      rw [norm_neg, sub_neg_eq_add] at h0
      linarith [hnorm_sum]
    linarith [h2, h3]
  nlinarith [hbound_err, htri, hvol_pos, norm_pos_iff.mpr (sub_ne_zero.mpr hne)]

/-- Fourier multiplier identity $\mathcal{F}_p(D^{\alpha, n} u)(\xi) = |\xi|_p^\alpha
(\mathcal{F}_p u)(\xi)$ for $n \ge 1$, $\alpha > 0$, and $u \in \mathcal{D}(\mathbb{Q}_p^n)$. -/
theorem padicFourier_vladimirovTestFun (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    (u : BruhatTestFunction p n) (ξ : Fin n → ℚ_[p]) :
    padicFourier p n (vladimirovTestFun p n α u) ξ =
      (vladimirovSymbol p n α ξ : ℂ) * padicFourier p n u ξ := by
  let g : (Fin n → ℚ_[p]) → ℂ :=
    fun η ↦ (vladimirovSymbol p n α η : ℂ) * padicFourier p n u η
  have hFu_mem : padicFourier p n u ∈ localSchwartz (Fin n → ℚ_[p]) :=
    padicFourier_mem_localSchwartz p n u.mem_localSchwartz
  have hg_cont : Continuous g := by
    change Continuous (fun η ↦ ((‖η‖ ^ α : ℝ) : ℂ) * padicFourier p n u η)
    exact (Complex.continuous_ofReal.comp (continuous_norm.rpow_const fun _ ↦ Or.inr hα.le)).mul
      hFu_mem.1.continuous
  have hg_supp : HasCompactSupport g := hFu_mem.2.mul_left
  have hg_int : Integrable g (padicAddHaar p n) := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hDu_int : Integrable (vladimirovTestFun p n α u) (padicAddHaar p n) :=
    integrable_vladimirovTestFun p n hn hα u
  have heq_fn : padicFourier p n (vladimirovTestFun p n α u) = g := by
    refine eq_of_integral_mul_bruhat_eq p n (continuous_padicFourier p n hDu_int) hg_cont fun φ ↦ ?_
    have h2 := bruhatDistribFourier_regular p n hDu_int
    have h3 := congr_arg (fun T : BruhatDistribution p n ↦ T φ) h2
    rw [bruhatDistribFourier_apply, regularBruhatDistrib_apply, regularBruhatDistrib_apply] at h3
    simp_rw [bruhatFourierCLE_apply] at h3
    rw [h3.symm]
    have hψ := isSmoothUnitaryAddChar_padicCanonicalAddChar p
    have hψ_cont : Continuous (padicCanonicalAddChar p) := (isSmoothUnitaryAddChar_iff.mp hψ).1
    let F : (Fin n → ℚ_[p]) × (Fin n → ℚ_[p]) → ℂ := fun q ↦
      g q.2 * padicCanonicalAddChar p (padicDot q.2 (-q.1)) * padicFourier p n φ q.1
    have hF_int : Integrable F ((padicAddHaar p n).prod (padicAddHaar p n)) := by
      have hFφ_mem := padicFourier_mem_localSchwartz p n φ.mem_localSchwartz
      refine Integrable.mono'
        ((localSchwartz_integrable (padicAddHaar p n) hFφ_mem).norm.mul_prod hg_int.norm)
        (((hg_cont.comp continuous_snd).mul
          (hψ_cont.comp (by simp_rw [padicDot_def]; fun_prop))).mul
          (hFφ_mem.1.continuous.comp continuous_fst)).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ ?_)
      dsimp only [F]
      rw [norm_mul, norm_mul, (isSmoothUnitaryAddChar_iff.mp hψ).2.1, mul_one]
      ring_nf; exact le_rfl
    have hL : ∫ x, vladimirovTestFun p n α u x * padicFourier p n φ x ∂(padicAddHaar p n) =
        ∫ x, ∫ η, F (x, η) ∂(padicAddHaar p n) ∂(padicAddHaar p n) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        change padicInvFourier p n g x * padicFourier p n φ x = _
        rw [padicInvFourier_def, padicFourier_def, ← integral_mul_const])
    have hR : ∫ η, g η * φ η ∂(padicAddHaar p n) =
        ∫ η, ∫ x, F (x, η) ∂(padicAddHaar p n) ∂(padicAddHaar p n) :=
      integral_congr_ae (Eventually.of_forall fun η ↦ by
        have hinv := padicFourier_padicFourier_neg p n φ.mem_localSchwartz η
        rw [padicFourier_def] at hinv
        dsimp only
        rw [← hinv, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [F]
        rw [padicDot_comm x (-η), padicDot_neg_left, padicDot_neg_right]
        ring)
    rw [hL, hR, integral_integral_swap hF_int]
  exact congr_fun heq_fn ξ

end VladimirovTestFunctions

/-! ### Lizorkin Invariance and Topological Automorphism -/

section VladimirovLizorkin

variable (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Inverse fractional differentiation operator
$(D^{-\alpha, n} u)(x) = \mathcal{F}_p^{-1}(m_{-\alpha}\,\mathcal{F}_p u)(x)$ on
`BruhatTestFunction p n`. -/
noncomputable def vladimirovInvTestFun (α : ℝ) (u : BruhatTestFunction p n)
    (x : Fin n → ℚ_[p]) : ℂ :=
  padicInvFourier p n (fun ξ ↦ (vladimirovInvSymbol p n α ξ : ℂ) * padicFourier p n u ξ) x

/-- Definitional formula for `PadicAnalysis.vladimirovInvTestFun`. -/
theorem vladimirovInvTestFun_def (α : ℝ) (u : BruhatTestFunction p n) (x : Fin n → ℚ_[p]) :
    vladimirovInvTestFun p n α u x =
      padicInvFourier p n
        (fun ξ ↦ (vladimirovInvSymbol p n α ξ : ℂ) * padicFourier p n u ξ) x := rfl

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma puncturedLocalSchwartz_mul_locallyConstant_compl (m : (Fin n → ℚ_[p]) → ℂ)
    {γ : ℤ} (hm : ∀ ξ η, ξ ∉ padicBall p n γ → η ∈ padicBall p n γ → m (ξ + η) = m ξ)
    {ψ : (Fin n → ℚ_[p]) → ℂ} (hψ : ψ ∈ puncturedLocalSchwartz (Fin n → ℚ_[p]))
    (hψ_ball : ∀ ξ ∈ padicBall p n γ, ψ ξ = 0) :
    (fun ξ ↦ m ξ * ψ ξ) ∈ puncturedLocalSchwartz (Fin n → ℚ_[p]) := by
  have hloc : (fun ξ ↦ m ξ * ψ ξ) ∈ localSchwartz (Fin n → ℚ_[p]) := by
    rw [mem_localSchwartz_iff]
    refine ⟨?_, ?_⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro ξ
      by_cases hξ : ξ ∈ padicBall p n γ
      · filter_upwards [(isOpen_padicBall p n γ).mem_nhds hξ] with ξ' hξ'
        simp [hψ_ball ξ' hξ', hψ_ball ξ hξ]
      · have hopen_compl : IsOpen (padicBall p n γ)ᶜ := by
          simpa only [Set.compl_def, mem_padicBall_iff, not_le] using
            isOpen_lt continuous_const continuous_norm
        have hnhds1 : (padicBall p n γ)ᶜ ∈ 𝓝 ξ := hopen_compl.mem_nhds hξ
        have hnhds2 : ξ +ᵥ padicBall p n γ ∈ 𝓝 ξ :=
          ((isOpen_padicBall p n γ).vadd ξ).mem_nhds
            (mem_vadd_set.mpr ⟨0, zero_mem_padicBall p n γ, add_zero ξ⟩)
        filter_upwards [hnhds1, hnhds2, hψ.1.1.eventually_eq ξ] with ξ' _ hξ'2 hψ_eq
        rcases mem_vadd_set.mp hξ'2 with ⟨η, hη, rfl⟩
        rw [vadd_eq_add] at hψ_eq ⊢
        rw [hm ξ η hξ hη, hψ_eq]
    · refine HasCompactSupport.of_support_subset_isCompact hψ.1.2.isCompact fun ξ hξ ↦ ?_
      rw [Function.mem_support] at hξ
      exact subset_tsupport ψ fun h0 ↦ hξ (by simp [h0])
  exact (mem_puncturedLocalSchwartz_iff_apply_zero hloc).mpr
    (by simp [hψ_ball 0 (zero_mem_padicBall p n γ)])

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma exists_ball_zero_of_mem_puncturedLocalSchwartz {ψ : (Fin n → ℚ_[p]) → ℂ}
    (hψ : ψ ∈ puncturedLocalSchwartz (Fin n → ℚ_[p])) :
    ∃ γ : ℤ, ∀ ξ ∈ padicBall p n γ, ψ ξ = 0 := by
  have hev : {ξ : Fin n → ℚ_[p] | ψ ξ = ψ 0} ∈ 𝓝 (0 : Fin n → ℚ_[p]) :=
    hψ.1.1.eventually_eq 0
  obtain ⟨m, hm⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero hev
  refine ⟨-m, fun ξ hξ ↦ ?_⟩
  rw [padicBall_eq_localLatticeBox, neg_neg] at hξ
  rw [hm hξ, (mem_puncturedLocalSchwartz_iff_apply_zero hψ.1).mp hψ]

private lemma mul_symbol_mem_puncturedLocalSchwartz
    (m : (Fin n → ℚ_[p]) → ℂ)
    (hm : ∀ (γ : ℤ) (ξ η : Fin n → ℚ_[p]),
      ξ ∉ padicBall p n γ → η ∈ padicBall p n γ → m (ξ + η) = m ξ)
    (φ : LizorkinTestFunction p n) :
    (fun ξ ↦ m ξ * padicFourier p n φ.1 ξ) ∈ puncturedLocalSchwartz (Fin n → ℚ_[p]) := by
  have hψ : padicFourier p n φ.1 ∈ puncturedLocalSchwartz (Fin n → ℚ_[p]) := by
    rw [mem_puncturedLocalSchwartz_iff_apply_zero
      (padicFourier_mem_localSchwartz p n φ.1.mem_localSchwartz), padicFourier_zero]
    exact (mem_lizorkinSubmodule_iff p n).mp φ.2
  obtain ⟨γ, hγ⟩ := exists_ball_zero_of_mem_puncturedLocalSchwartz p n hψ
  exact puncturedLocalSchwartz_mul_locallyConstant_compl p n m (hm γ) hψ hγ

private lemma padicInvFourier_punctured_mem_lizorkinSubmodule
    {g : (Fin n → ℚ_[p]) → ℂ} (hg : g ∈ puncturedLocalSchwartz (Fin n → ℚ_[p])) :
    BruhatTestFunction.ofLocalSchwartz (padicInvFourier p n g)
      (padicInvFourier_mem_localSchwartz p n hg.1) ∈ lizorkinSubmodule p n := by
  rw [mem_lizorkinSubmodule_iff]
  change ∫ x, padicInvFourier p n g x ∂(padicAddHaar p n) = 0
  simp_rw [padicInvFourier_def]
  rw [integral_neg_eq_self]
  have h0 : padicFourier p n (padicFourier p n g) 0 =
      ∫ x, padicFourier p n g x ∂(padicAddHaar p n) :=
    padicFourier_zero p n _
  rw [← h0, padicFourier_padicFourier p n hg.1, neg_zero]
  exact (mem_puncturedLocalSchwartz_iff_apply_zero hg.1).mp hg

/-- On $\Phi(\mathbb{Q}_p^n)$, `vladimirovTestFun p n α` maps into $C_c^\infty(\mathbb{Q}_p^n)$. -/
theorem vladimirovTestFun_mem_localSchwartz_of_lizorkin (α : ℝ) (φ : LizorkinTestFunction p n) :
    vladimirovTestFun p n α φ.1 ∈ localSchwartz (Fin n → ℚ_[p]) :=
  padicInvFourier_mem_localSchwartz p n
    (mul_symbol_mem_puncturedLocalSchwartz p n (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ))
      (fun _ _ _ hξ hη ↦
        congr_arg Complex.ofReal (vladimirovSymbol_add_of_notMem_padicBall p n α hξ hη)) φ).1

/-- `vladimirovTestFun p n α` maps `LizorkinTestFunction p n` into `lizorkinSubmodule p n`. -/
theorem vladimirovTestFun_mem_lizorkinSubmodule (α : ℝ) (φ : LizorkinTestFunction p n) :
    BruhatTestFunction.ofLocalSchwartz (vladimirovTestFun p n α φ.1)
      (vladimirovTestFun_mem_localSchwartz_of_lizorkin p n α φ) ∈
      lizorkinSubmodule p n :=
  padicInvFourier_punctured_mem_lizorkinSubmodule p n
    (mul_symbol_mem_puncturedLocalSchwartz p n (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ))
      (fun _ _ _ hξ hη ↦
        congr_arg Complex.ofReal (vladimirovSymbol_add_of_notMem_padicBall p n α hξ hη)) φ)

/-- On $\Phi(\mathbb{Q}_p^n)$, `vladimirovInvTestFun p n α` maps into
$C_c^\infty(\mathbb{Q}_p^n)$. -/
theorem vladimirovInvTestFun_mem_localSchwartz_of_lizorkin (α : ℝ) (φ : LizorkinTestFunction p n) :
    vladimirovInvTestFun p n α φ.1 ∈ localSchwartz (Fin n → ℚ_[p]) :=
  padicInvFourier_mem_localSchwartz p n
    (mul_symbol_mem_puncturedLocalSchwartz p n (fun ξ ↦ (vladimirovInvSymbol p n α ξ : ℂ))
      (fun _ _ _ hξ hη ↦
        congr_arg Complex.ofReal (vladimirovInvSymbol_add_of_notMem_padicBall p n α hξ hη)) φ).1

/-- `vladimirovInvTestFun p n α` maps `LizorkinTestFunction p n` into `lizorkinSubmodule p n`. -/
theorem vladimirovInvTestFun_mem_lizorkinSubmodule (α : ℝ) (φ : LizorkinTestFunction p n) :
    BruhatTestFunction.ofLocalSchwartz (vladimirovInvTestFun p n α φ.1)
      (vladimirovInvTestFun_mem_localSchwartz_of_lizorkin p n α φ) ∈
      lizorkinSubmodule p n :=
  padicInvFourier_punctured_mem_lizorkinSubmodule p n
    (mul_symbol_mem_puncturedLocalSchwartz p n (fun ξ ↦ (vladimirovInvSymbol p n α ξ : ℂ))
      (fun _ _ _ hξ hη ↦
        congr_arg Complex.ofReal (vladimirovInvSymbol_add_of_notMem_padicBall p n α hξ hη)) φ)

/-- Topological linear automorphism $D^{\alpha, n} \colon \Phi(\mathbb{Q}_p^n) \xrightarrow{\sim}
\Phi(\mathbb{Q}_p^n)$ on the $p$-adic Lizorkin test space. -/
noncomputable def vladimirovLizorkinCLE (α : ℝ) :
    LizorkinTestFunction p n ≃L[ℂ] LizorkinTestFunction p n :=
  let toLin : LizorkinTestFunction p n →ₗ[ℂ] LizorkinTestFunction p n :=
    { toFun := fun φ ↦
        ⟨BruhatTestFunction.ofLocalSchwartz (vladimirovTestFun p n α φ.1)
          (vladimirovTestFun_mem_localSchwartz_of_lizorkin p n α φ),
          vladimirovTestFun_mem_lizorkinSubmodule p n α φ⟩
      map_add' := fun φ₁ φ₂ ↦ LizorkinTestFunction.ext p n fun x ↦ by
        have hψ₁ := padicFourier_mem_localSchwartz p n φ₁.1.mem_localSchwartz
        have hψ₂ := padicFourier_mem_localSchwartz p n φ₂.1.mem_localSchwartz
        have h1 : padicFourier p n φ₁.1 ∈ puncturedLocalSchwartz (Fin n → ℚ_[p]) := by
          rw [mem_puncturedLocalSchwartz_iff_apply_zero hψ₁, padicFourier_zero]
          exact (mem_lizorkinSubmodule_iff p n).mp φ₁.2
        have h2 : padicFourier p n φ₂.1 ∈ puncturedLocalSchwartz (Fin n → ℚ_[p]) := by
          rw [mem_puncturedLocalSchwartz_iff_apply_zero hψ₂, padicFourier_zero]
          exact (mem_lizorkinSubmodule_iff p n).mp φ₂.2
        obtain ⟨γ₁, hγ₁⟩ := exists_ball_zero_of_mem_puncturedLocalSchwartz p n h1
        obtain ⟨γ₂, hγ₂⟩ := exists_ball_zero_of_mem_puncturedLocalSchwartz p n h2
        have hsym₁ : ∀ ξ η : Fin n → ℚ_[p], ξ ∉ padicBall p n γ₁ → η ∈ padicBall p n γ₁ →
            ((vladimirovSymbol p n α (ξ + η) : ℝ) : ℂ) = ((vladimirovSymbol p n α ξ : ℝ) : ℂ) :=
          fun ξ η hξ hη ↦
            congr_arg Complex.ofReal (vladimirovSymbol_add_of_notMem_padicBall p n α hξ hη)
        have hsym₂ : ∀ ξ η : Fin n → ℚ_[p], ξ ∉ padicBall p n γ₂ → η ∈ padicBall p n γ₂ →
            ((vladimirovSymbol p n α (ξ + η) : ℝ) : ℂ) = ((vladimirovSymbol p n α ξ : ℝ) : ℂ) :=
          fun ξ η hξ hη ↦
            congr_arg Complex.ofReal (vladimirovSymbol_add_of_notMem_padicBall p n α hξ hη)
        have hm₁ := (puncturedLocalSchwartz_mul_locallyConstant_compl p n
          (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ)) hsym₁ h1 hγ₁).1
        have hm₂ := (puncturedLocalSchwartz_mul_locallyConstant_compl p n
          (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ)) hsym₂ h2 hγ₂).1
        change vladimirovTestFun p n α (φ₁.1 + φ₂.1) x =
          vladimirovTestFun p n α φ₁.1 x + vladimirovTestFun p n α φ₂.1 x
        rw [vladimirovTestFun_def, vladimirovTestFun_def, vladimirovTestFun_def]
        have hfun : (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ) * padicFourier p n (φ₁.1 + φ₂.1) ξ) =
            (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ) * padicFourier p n φ₁.1 ξ) +
              (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ) * padicFourier p n φ₂.1 ξ) := by
          ext ξ
          rw [padicFourier_add p n φ₁.1.mem_localSchwartz φ₂.1.mem_localSchwartz, Pi.add_apply,
            Pi.add_apply, mul_add]
        change padicInvFourier p n
            (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ) * padicFourier p n (φ₁.1 + φ₂.1) ξ) x =
          padicInvFourier p n
              (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ) * padicFourier p n φ₁.1 ξ) x +
            padicInvFourier p n
              (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ) * padicFourier p n φ₂.1 ξ) x
        rw [hfun, padicInvFourier_add p n hm₁ hm₂, Pi.add_apply]
      map_smul' := fun c φ ↦ LizorkinTestFunction.ext p n fun x ↦ by
        change vladimirovTestFun p n α (c • φ.1) x = c • vladimirovTestFun p n α φ.1 x
        rw [vladimirovTestFun_def, vladimirovTestFun_def]
        have hfun : (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ) * padicFourier p n (c • φ.1) ξ) =
            c • (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ) * padicFourier p n φ.1 ξ) := by
          ext ξ
          rw [padicFourier_smul p n c φ.1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
            smul_eq_mul]
          ring
        change padicInvFourier p n
            (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ) * padicFourier p n (c • φ.1) ξ) x =
          c • padicInvFourier p n
            (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ) * padicFourier p n φ.1 ξ) x
        rw [hfun, padicInvFourier_smul p n c _, Pi.smul_apply] }
  let invLin : LizorkinTestFunction p n → LizorkinTestFunction p n := fun φ ↦
    ⟨BruhatTestFunction.ofLocalSchwartz (vladimirovInvTestFun p n α φ.1)
      (vladimirovInvTestFun_mem_localSchwartz_of_lizorkin p n α φ),
      vladimirovInvTestFun_mem_lizorkinSubmodule p n α φ⟩
  let e : LizorkinTestFunction p n ≃ₗ[ℂ] LizorkinTestFunction p n :=
    { toLin with
      invFun := invLin
      left_inv := fun φ ↦ LizorkinTestFunction.ext p n fun x ↦ by
        have hψ : padicFourier p n φ.1 ∈ puncturedLocalSchwartz (Fin n → ℚ_[p]) := by
          rw [mem_puncturedLocalSchwartz_iff_apply_zero
            (padicFourier_mem_localSchwartz p n φ.1.mem_localSchwartz), padicFourier_zero]
          exact (mem_lizorkinSubmodule_iff p n).mp φ.2
        obtain ⟨γ, hγ⟩ := exists_ball_zero_of_mem_puncturedLocalSchwartz p n hψ
        have hsym : ∀ ξ η : Fin n → ℚ_[p], ξ ∉ padicBall p n γ → η ∈ padicBall p n γ →
            ((vladimirovSymbol p n α (ξ + η) : ℝ) : ℂ) = ((vladimirovSymbol p n α ξ : ℝ) : ℂ) :=
          fun ξ η hξ hη ↦
            congr_arg Complex.ofReal (vladimirovSymbol_add_of_notMem_padicBall p n α hξ hη)
        have hmul := puncturedLocalSchwartz_mul_locallyConstant_compl p n
          (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ)) hsym hψ hγ
        change vladimirovInvTestFun p n α (toLin φ).1 x = φ.1 x
        rw [vladimirovInvTestFun_def]
        have hF : padicFourier p n (toLin φ).1 =
            fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ) * padicFourier p n φ.1 ξ :=
          padicFourier_padicInvFourier p n hmul.1
        rw [hF]
        have hprod : (fun ξ ↦ (vladimirovInvSymbol p n α ξ : ℂ) *
            ((vladimirovSymbol p n α ξ : ℂ) * padicFourier p n φ.1 ξ)) =
            padicFourier p n φ.1 := by
          ext ξ
          by_cases hξ0 : ξ = 0
          · subst hξ0
            have h0 : padicFourier p n φ.1 0 = 0 := by
              rw [padicFourier_zero]; exact (mem_lizorkinSubmodule_iff p n).mp φ.2
            simp [h0]
          · have h1 := vladimirovSymbol_mul_invSymbol_of_ne_zero p n α hξ0
            have h1c : ((vladimirovInvSymbol p n α ξ : ℝ) : ℂ) *
                ((vladimirovSymbol p n α ξ : ℝ) : ℂ) = 1 := by
              exact_mod_cast (mul_comm _ _).trans h1
            rw [← mul_assoc, h1c, one_mul]
        rw [hprod, padicInvFourier_padicFourier p n φ.1.mem_localSchwartz]
      right_inv := fun φ ↦ LizorkinTestFunction.ext p n fun x ↦ by
        have hψ : padicFourier p n φ.1 ∈ puncturedLocalSchwartz (Fin n → ℚ_[p]) := by
          rw [mem_puncturedLocalSchwartz_iff_apply_zero
            (padicFourier_mem_localSchwartz p n φ.1.mem_localSchwartz), padicFourier_zero]
          exact (mem_lizorkinSubmodule_iff p n).mp φ.2
        obtain ⟨γ, hγ⟩ := exists_ball_zero_of_mem_puncturedLocalSchwartz p n hψ
        have hsym : ∀ ξ η : Fin n → ℚ_[p], ξ ∉ padicBall p n γ → η ∈ padicBall p n γ →
            ((vladimirovInvSymbol p n α (ξ + η) : ℝ) : ℂ) =
              ((vladimirovInvSymbol p n α ξ : ℝ) : ℂ) :=
          fun ξ η hξ hη ↦
            congr_arg Complex.ofReal (vladimirovInvSymbol_add_of_notMem_padicBall p n α hξ hη)
        have hmul := puncturedLocalSchwartz_mul_locallyConstant_compl p n
          (fun ξ ↦ (vladimirovInvSymbol p n α ξ : ℂ)) hsym hψ hγ
        change vladimirovTestFun p n α (invLin φ).1 x = φ.1 x
        rw [vladimirovTestFun_def]
        have hF : padicFourier p n (invLin φ).1 =
            fun ξ ↦ (vladimirovInvSymbol p n α ξ : ℂ) * padicFourier p n φ.1 ξ :=
          padicFourier_padicInvFourier p n hmul.1
        rw [hF]
        have hprod : (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ) *
            ((vladimirovInvSymbol p n α ξ : ℂ) * padicFourier p n φ.1 ξ)) =
            padicFourier p n φ.1 := by
          ext ξ
          by_cases hξ0 : ξ = 0
          · subst hξ0
            have h0 : padicFourier p n φ.1 0 = 0 := by
              rw [padicFourier_zero]; exact (mem_lizorkinSubmodule_iff p n).mp φ.2
            simp [h0]
          · have h1 := vladimirovSymbol_mul_invSymbol_of_ne_zero p n α hξ0
            have h1c : ((vladimirovSymbol p n α ξ : ℝ) : ℂ) *
                ((vladimirovInvSymbol p n α ξ : ℝ) : ℂ) = 1 := by exact_mod_cast h1
            rw [← mul_assoc, h1c, one_mul]
        rw [hprod, padicInvFourier_padicFourier p n φ.1.mem_localSchwartz] }
  ⟨e, LizorkinTestFunction.continuous_of_linear p n e.toLinearMap,
    LizorkinTestFunction.continuous_of_linear p n e.symm.toLinearMap⟩

/-- Pointwise evaluation of `vladimirovLizorkinCLE`. -/
@[simp, grind =]
theorem vladimirovLizorkinCLE_apply (α : ℝ) (φ : LizorkinTestFunction p n) (x : Fin n → ℚ_[p]) :
    (vladimirovLizorkinCLE p n α φ).1 x = vladimirovTestFun p n α φ.1 x := by
  rfl

/-- Pointwise evaluation of `(vladimirovLizorkinCLE p n α).symm`. -/
@[simp, grind =]
theorem vladimirovLizorkinCLE_symm_apply (α : ℝ) (φ : LizorkinTestFunction p n)
    (x : Fin n → ℚ_[p]) :
    ((vladimirovLizorkinCLE p n α).symm φ).1 x = vladimirovInvTestFun p n α φ.1 x := by
  rfl

end VladimirovLizorkin

end PadicAnalysis
