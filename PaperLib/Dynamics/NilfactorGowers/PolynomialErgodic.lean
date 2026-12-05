module

public import PaperLib.Dynamics.NilfactorGowers.PolyAverages

import PaperLib.Dynamics.NilfactorGowers.HostKraCube
import PaperLib.Dynamics.NilfactorGowers.PolynomialProof

/-!
# Pointwise Polynomial and Prime-Polynomial Ergodic Theorems and Variational Bounds

This module publicly re-exports the canonical single-polynomial and prime-polynomial ergodic
averages for invertible measure-preserving transformations `T : X ≃ᵐ X` via `Equiv.Perm` integer
powers `(T.toEquiv ^ m) x` (defined in `PolyAverages`), proves the Bourgain–Mirek–Stein–Trojan
variational polynomial ergodic theorem under standard Lean axioms, gives explicit base-case
witnesses and
hypothesis-sharpness counterexamples, and deduces maximal inequalities and pointwise/$L^p$
convergence corollaries.

## Main declarations

* Averages and API (re-exported from `PolyAverages`): `MeasureTheory.polyErgodicAverage`,
  `MeasureTheory.primePolyErgodicAverage` (`_def`, `_apply`, `measurable_*`, `eLpNorm_*`, `memLp_*`
  at base indices `N = 1, 2`).
* Main theorem: `MeasureTheory.bourgain_mirek_stein_trojan_poly_variation`.
* Base cases (under standard Lean axioms) (`MeasurableEquiv.refl` and `ZMod 2`):
  `MeasureTheory.bourgain_poly_variation_refl`, `MeasureTheory.bourgain_poly_variation_zmodTwo`.
* Sharpness witnesses (under standard Lean axioms) (`r ≤ 1` and non-measure-preserving):
  `MeasureTheory.not_bourgain_poly_variation_of_le_one`,
  `MeasureTheory.not_bourgain_poly_variation_of_not_measurePreserving`.
* Proved consequences:
  `MeasureTheory.eLpNorm_maximalSupFunctional_polyErgodicAverage_le`,
  `MeasureTheory.eLpNorm_maximalSupFunctional_primePolyErgodicAverage_le`,
  `MeasureTheory.exists_tendsto_ae_and_eLpNorm_polyErgodicAverage`,
  `MeasureTheory.exists_tendsto_ae_and_eLpNorm_primePolyErgodicAverage`,
  `MeasureTheory.rVariation_poly_add_prime_le`.
-/

@[expose] public section

universe u

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Bourgain–Mirek–Stein–Trojan Variational Polynomial Ergodic Theorem -/

section MainTheorem

/-- **Bourgain–Mirek–Stein–Trojan Polynomial and Prime-Polynomial Variational Theorem**
(Bourgain 1989; Wierdl 1988; Mirek–Stein–Trojan 2015–2019). For every `1 < p < ∞`, `r > 2`, and
degree `d ≥ 1`, there exist constants uniform over all invertible probability measure-preserving
systems `(X, μ, T)` and all integer polynomials `P` of degree `d` such that:
(1) `polyErgodicAverage T P N f` satisfies $L^p(\mu)$ $r$-variation bounds;
(2) `primePolyErgodicAverage T P N f` satisfies $L^p(\mu)$ $r$-variation bounds; and
(3) `polyErgodicAverage T P N f` satisfies $L^p(\mu)$ truncated oscillation and $\lambda$-jump
bounds. -/
theorem bourgain_mirek_stein_trojan_poly_variation
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {r : ℝ} (hr : 2 < r) :
    (∀ d : ℕ, 1 ≤ d → ∃ C : ℝ≥0,
      ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
        (T : X ≃ᵐ X), MeasurePreserving T μ μ →
      ∀ (P : Polynomial ℤ), P.degree = (d : WithBot ℕ) →
      ∀ (f : X → ℂ), MemLp f p μ →
        eLpNorm (rVariationFunctional {N : ℕ | 1 ≤ N} r
          (fun N ↦ polyErgodicAverage T P N f)) p μ ≤ (C : ℝ≥0∞) * eLpNorm f p μ) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ C : ℝ≥0,
      ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
        (T : X ≃ᵐ X), MeasurePreserving T μ μ →
      ∀ (P : Polynomial ℤ), P.degree = (d : WithBot ℕ) →
      ∀ (f : X → ℂ), MemLp f p μ →
        eLpNorm (rVariationFunctional {N : ℕ | 2 ≤ N} r
          (fun N ↦ primePolyErgodicAverage T P N f)) p μ ≤
          (C : ℝ≥0∞) * eLpNorm f p μ) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ C : ℝ≥0,
      ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
        (T : X ≃ᵐ X), MeasurePreserving T μ μ →
      ∀ (P : Polynomial ℤ), P.degree = (d : WithBot ℕ) →
      ∀ (f : X → ℂ), MemLp f p μ →
      ∀ (J : ℕ), 1 ≤ J → ∀ (seq : Fin (J + 1) → ℕ),
        StrictMono seq → (∀ j, 2 ≤ seq j) →
        eLpNorm (oscillationFunctional {N : ℕ | 1 ≤ N} J seq
          (fun N ↦ polyErgodicAverage T P N f)) p μ +
        ⨆ (lam : ℝ) (_ : 0 < lam),
          eLpNorm (fun x ↦ ENNReal.ofReal lam *
            ((jumpCountingFunctional {N : ℕ | 1 ≤ N} lam
              (fun N ↦ polyErgodicAverage T P N f) x).toENNReal) ^ (1 / 2 : ℝ)) p μ ≤
        (C : ℝ≥0∞) * eLpNorm f p μ) :=
  PolynomialProof.bourgain_mirek_stein_trojan_poly_variation_proof.{u} hp hpt hr

end MainTheorem

/-! ### 2. Base-Case (under standard Lean axioms) Witnesses (Identity and Ergodic `ZMod 2`
Involution) -/

section BaseCases

private lemma card_Icc_one_cast (N : ℕ) : ((Finset.Icc 1 N).card : ℂ) = (N : ℂ) := by
  rw [Nat.card_Icc]; exact_mod_cast Nat.add_sub_cancel N 1

private lemma card_filter_prime_Icc_two (N : ℕ) :
    ((Finset.Icc 2 N).filter Nat.Prime).card = Nat.primeCounting N := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  exact ⟨fun ⟨⟨_, hqN⟩, hqp⟩ ↦ ⟨Nat.lt_succ_of_le hqN, hqp⟩,
    fun ⟨hqN, hqp⟩ ↦ ⟨⟨hqp.two_le, Nat.le_of_lt_succ hqN⟩, hqp⟩⟩

private lemma primeCounting_pos_of_two_le {N : ℕ} (hN : 2 ≤ N) : 0 < Nat.primeCounting N :=
  lt_of_lt_of_le (by decide : 0 < Nat.primeCounting 2) (Nat.monotone_primeCounting hN)

private lemma refl_zpow_apply {X : Type*} [MeasurableSpace X] (m : ℤ) (x : X) :
    ((MeasurableEquiv.refl X).toEquiv ^ m) x = x := by
  change ((1 : Equiv.Perm X) ^ m) x = x; simp

private lemma polyErgodicAverage_refl_eq {X : Type*} [MeasurableSpace X] (P : Polynomial ℤ)
    {N : ℕ} (hN : 1 ≤ N) (f : X → ℂ) (x : X) :
    polyErgodicAverage (MeasurableEquiv.refl X) P N f x = f x := by
  simp only [polyErgodicAverage_apply, refl_zpow_apply, Finset.sum_const, nsmul_eq_mul,
    card_Icc_one_cast]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

private lemma primePolyErgodicAverage_refl_eq {X : Type*} [MeasurableSpace X] (P : Polynomial ℤ)
    {N : ℕ} (hN : 2 ≤ N) (f : X → ℂ) (x : X) :
    primePolyErgodicAverage (MeasurableEquiv.refl X) P N f x = f x := by
  have hpc : (Nat.primeCounting N : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (primeCounting_pos_of_two_le hN).ne'
  simp only [primePolyErgodicAverage_apply, refl_zpow_apply, Finset.sum_const, nsmul_eq_mul,
    card_filter_prime_Icc_two]
  rw [inv_mul_cancel_left₀ hpc]

/-- Base-case (under standard Lean axioms) witness for `bourgain_mirek_stein_trojan_poly_variation`
on
`MeasurableEquiv.refl X`: all variation, oscillation, and $\lambda$-jump functionals vanish
identically and both polynomial averages converge everywhere to `f x`. -/
theorem bourgain_poly_variation_refl {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : ℝ≥0∞} {r : ℝ} (hr : 0 < r) (P : Polynomial ℤ) (f : X → ℂ) :
    eLpNorm (rVariationFunctional {N : ℕ | 1 ≤ N} r
        (fun N ↦ polyErgodicAverage (MeasurableEquiv.refl X) P N f)) p μ = 0 ∧
      eLpNorm (rVariationFunctional {N : ℕ | 2 ≤ N} r
        (fun N ↦ primePolyErgodicAverage (MeasurableEquiv.refl X) P N f)) p μ = 0 ∧
      (∀ (J : ℕ) (seq : Fin (J + 1) → ℕ), (∀ j, 1 ≤ seq j) →
        eLpNorm (oscillationFunctional {N : ℕ | 1 ≤ N} J seq
          (fun N ↦ polyErgodicAverage (MeasurableEquiv.refl X) P N f)) p μ +
        ⨆ (lam : ℝ) (_ : 0 < lam),
          eLpNorm (fun x ↦ ENNReal.ofReal lam *
            ((jumpCountingFunctional {N : ℕ | 1 ≤ N} lam
              (fun N ↦ polyErgodicAverage (MeasurableEquiv.refl X) P N f) x).toENNReal) ^
              (1 / 2 : ℝ)) p μ = 0) ∧
      (∀ x, Tendsto (fun N ↦ polyErgodicAverage (MeasurableEquiv.refl X) P N f x)
        atTop (𝓝 (f x))) ∧
      (∀ x, Tendsto (fun N ↦ primePolyErgodicAverage (MeasurableEquiv.refl X) P N f x)
        atTop (𝓝 (f x))) := by
  have hv1 : rVariationFunctional {N : ℕ | 1 ≤ N} r
      (fun N ↦ polyErgodicAverage (MeasurableEquiv.refl X) P N f) = 0 := by
    rw [rVariationFunctional_eq_of_eqOn (B := fun _ ↦ f)
      (fun N hN x ↦ polyErgodicAverage_refl_eq P hN f x)]
    ext x; exact rVariationSeminorm_const_of_pos _ hr (f x)
  have hv2 : rVariationFunctional {N : ℕ | 2 ≤ N} r
      (fun N ↦ primePolyErgodicAverage (MeasurableEquiv.refl X) P N f) = 0 := by
    rw [rVariationFunctional_eq_of_eqOn (B := fun _ ↦ f)
      (fun N hN x ↦ primePolyErgodicAverage_refl_eq P hN f x)]
    ext x; exact rVariationSeminorm_const_of_pos _ hr (f x)
  refine ⟨by rw [hv1, eLpNorm_zero], by rw [hv2, eLpNorm_zero], fun J seq hseq ↦ ?_,
    fun x ↦ tendsto_const_nhds.congr' <| eventually_atTop.mpr
      ⟨1, fun N hN ↦ (polyErgodicAverage_refl_eq P hN f x).symm⟩,
    fun x ↦ tendsto_const_nhds.congr' <| eventually_atTop.mpr
      ⟨2, fun N hN ↦ (primePolyErgodicAverage_refl_eq P hN f x).symm⟩⟩
  have hosc : oscillationFunctional {N : ℕ | 1 ≤ N} J seq
      (fun N ↦ polyErgodicAverage (MeasurableEquiv.refl X) P N f) = 0 := by
    rw [oscillationFunctional_eq_of_eqOn hseq (B := fun _ ↦ f)
      (fun N hN x ↦ polyErgodicAverage_refl_eq P hN f x)]
    ext x; exact oscillationOperator_const _ J seq (f x)
  rw [hosc, eLpNorm_zero, zero_add, ← nonpos_iff_eq_zero]
  refine iSup_le fun lam ↦ iSup_le fun hlam ↦ ?_
  have hjp : (fun x ↦ ENNReal.ofReal lam *
      ((jumpCountingFunctional {N : ℕ | 1 ≤ N} lam
        (fun N ↦ polyErgodicAverage (MeasurableEquiv.refl X) P N f) x).toENNReal) ^
        (1 / 2 : ℝ)) = 0 := by
    rw [jumpCountingFunctional_eq_of_eqOn (B := fun _ ↦ f)
      (fun N hN x ↦ polyErgodicAverage_refl_eq P hN f x)]
    ext x; simp [jumpCountingFunction_const_of_nonneg _ hlam.le (f x)]
  rw [hjp, eLpNorm_zero]

/-- Measure-preserving involution $x \mapsto x + 1$ on `ZMod 2`. -/
abbrev zmodTwoShift : ZMod 2 ≃ᵐ ZMod 2 := MeasurableEquiv.addRight (1 : ZMod 2)

/-- Alternating sign character $0 \mapsto 1$, $1 \mapsto -1$ on `ZMod 2`. -/
def zmodTwoSign (x : ZMod 2) : ℂ := if x = 0 then 1 else -1

theorem zmodTwoSign_def : zmodTwoSign = fun x : ZMod 2 ↦ if x = 0 then (1 : ℂ) else -1 := rfl

@[simp, grind =] theorem zmodTwoSign_apply (x : ZMod 2) :
    zmodTwoSign x = if x = 0 then 1 else -1 := rfl

/-- Action of integer powers of `zmodTwoShift` on `ZMod 2`. -/
theorem zmodTwoShift_zpow_apply (m : ℤ) (x : ZMod 2) :
    (zmodTwoShift.toEquiv ^ m) x = x + (m : ZMod 2) := by
  have hsq : zmodTwoShift.toEquiv ^ (2 : ℤ) = 1 := by ext y; fin_cases y <;> decide
  have hzpow : zmodTwoShift.toEquiv ^ m = zmodTwoShift.toEquiv ^ (m % 2) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod m 2]
    rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul]
  have hcast : (m : ZMod 2) = ((m % 2 : ℤ) : ZMod 2) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod m 2]
    push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
  rw [hzpow, hcast]
  rcases Int.emod_two_eq_zero_or_one m with hm | hm <;> simp [hm, zmodTwoShift]

private lemma eval_emod_two_eq (P : Polynomial ℤ) {a b : ℤ} (h : a % 2 = b % 2) :
    P.eval a % 2 = P.eval b % 2 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; omega
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    have hpow : a ^ n % 2 = b ^ n % 2 := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_succ, Int.mul_emod, Int.mul_emod (b ^ n), ih, h]
    rw [Int.mul_emod, Int.mul_emod c, hpow]

/-- Period-$2$ invariance of `zmodTwoShift` integer powers along polynomial orbits. -/
theorem zmodTwoShift_zpow_eval_add_two (P : Polynomial ℤ) (n : ℕ) (x : ZMod 2) :
    (zmodTwoShift.toEquiv ^ P.eval ((n + 2 : ℕ) : ℤ)) x =
      (zmodTwoShift.toEquiv ^ P.eval (n : ℤ)) x := by
  have hm := eval_emod_two_eq P (a := ((n + 2 : ℕ) : ℤ)) (b := (n : ℤ)) (by push_cast; omega)
  rw [zmodTwoShift_zpow_apply, zmodTwoShift_zpow_apply]
  congr 1; exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mpr (by omega)

private lemma norm_apply_zmodTwo_le (f : ZMod 2 → ℂ) (x : ZMod 2) :
    ‖f x‖ ≤ max ‖f 0‖ ‖f 1‖ := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma eLpNorm_le_of_zmodTwo {g : ZMod 2 → ℝ≥0∞} {p : ℝ≥0∞} (hp : p ≠ 0)
    {C : ℝ≥0∞} (hg : ∀ x : ZMod 2, g x ≤ C) :
    eLpNorm g p (ZMod.uniformMeasure 2) ≤ C :=
  (eLpNorm_mono_eNorm (f := g) (g := fun _ : ZMod 2 ↦ C)
    (measurable_of_countable _).aestronglyMeasurable
    fun x ↦ by simpa using hg x).trans_eq <| by
      simp [eLpNorm_const C hp (IsProbabilityMeasure.ne_zero _)]

/-- Reverse $L^\infty$-to-$L^p$ comparison on `(ZMod 2, ZMod.uniformMeasure 2)` for
$0 < p < \infty$. -/
theorem ofReal_max_norm_le_eLpNorm_zmodTwo {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ ⊤)
    (f : ZMod 2 → ℂ) :
    ENNReal.ofReal (max ‖f 0‖ ‖f 1‖) ≤
      (((2 : ℝ≥0) ^ (1 / p.toReal) : ℝ≥0) : ℝ≥0∞) *
        eLpNorm f p (ZMod.uniformMeasure 2) := by
  have hppos : 0 < p.toReal := ENNReal.toReal_pos hp hpt
  have hpt_le (x : ZMod 2) : ENNReal.ofReal ‖f x‖ ≤
      (((2 : ℝ≥0) ^ (1 / p.toReal) : ℝ≥0) : ℝ≥0∞) *
        eLpNorm f p (ZMod.uniformMeasure 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hpt
      (measurable_of_countable _).aestronglyMeasurable]
    have hsing : ENNReal.ofReal ‖f x‖ ^ p.toReal * (2 : ℝ≥0∞)⁻¹ ≤
        ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂ZMod.uniformMeasure 2 := by
      calc ENNReal.ofReal ‖f x‖ ^ p.toReal * (2 : ℝ≥0∞)⁻¹
          = ∫⁻ y in ({x} : Set (ZMod 2)), ‖f y‖ₑ ^ p.toReal ∂ZMod.uniformMeasure 2 := by
            simp [ofReal_norm, mul_comm]
        _ ≤ _ := setLIntegral_le_lintegral _ _
    have hpow := ENNReal.rpow_le_rpow hsing (one_div_nonneg.mpr hppos.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hppos.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hppos.ne', ENNReal.rpow_one] at hpow
    have h2 : (((2 : ℝ≥0) ^ (1 / p.toReal) : ℝ≥0) : ℝ≥0∞) *
        ((2 : ℝ≥0∞)⁻¹ ^ (1 / p.toReal)) = 1 := by
      rw [ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.mpr hppos.le), ENNReal.coe_ofNat,
        ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hppos.le),
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), ENNReal.one_rpow]
    calc ENNReal.ofReal ‖f x‖
        = (((2 : ℝ≥0) ^ (1 / p.toReal) : ℝ≥0) : ℝ≥0∞) *
            (ENNReal.ofReal ‖f x‖ * (2 : ℝ≥0∞)⁻¹ ^ (1 / p.toReal)) := by
          rw [mul_left_comm, h2, mul_one]
      _ ≤ _ := by gcongr
  rcases le_total ‖f 0‖ ‖f 1‖ with h01 | h10
  · rw [max_eq_right h01]; exact hpt_le 1
  · rw [max_eq_left h10]; exact hpt_le 0

private lemma polyErgodicAverage_zmodTwo_sub_le (P : Polynomial ℤ) (f : ZMod 2 → ℂ)
    {N : ℕ} (hN : 1 ≤ N) (x : ZMod 2) :
    ‖polyErgodicAverage zmodTwoShift P N f x -
        (f ((zmodTwoShift.toEquiv ^ P.eval 1) x) +
          f ((zmodTwoShift.toEquiv ^ P.eval 2) x)) / 2‖ ≤
      max ‖f 0‖ ‖f 1‖ / N :=
  (cesaro_two_periodic_norm_sub_le
    (u := fun n ↦ f ((zmodTwoShift.toEquiv ^ P.eval (n : ℤ)) x))
    (fun n _ ↦ by rw [zmodTwoShift_zpow_eval_add_two]) hN).trans
    (div_le_div_of_nonneg_right (max_le (norm_apply_zmodTwo_le f _) (norm_apply_zmodTwo_le f _))
      (Nat.cast_nonneg N))

private lemma primePolyErgodicAverage_zmodTwo_eq (P : Polynomial ℤ) (f : ZMod 2 → ℂ)
    {N : ℕ} (hN : 2 ≤ N) (x : ZMod 2) :
    primePolyErgodicAverage zmodTwoShift P N f x =
      f ((zmodTwoShift.toEquiv ^ P.eval 1) x) +
        (f ((zmodTwoShift.toEquiv ^ P.eval 2) x) -
          f ((zmodTwoShift.toEquiv ^ P.eval 1) x)) * (Nat.primeCounting N : ℂ)⁻¹ := by
  set S : Finset ℕ := (Finset.Icc 2 N).filter Nat.Prime
  have h2mem : (2 : ℕ) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, Nat.prime_two⟩
  have hpc_ne : (Nat.primeCounting N : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (primeCounting_pos_of_two_le hN).ne'
  have hodd : ∀ q ∈ S.erase 2,
      f ((zmodTwoShift.toEquiv ^ P.eval (q : ℤ)) x) =
        f ((zmodTwoShift.toEquiv ^ P.eval 1) x) := fun q hq ↦ by
    rcases Finset.mem_erase.mp hq with ⟨hq2, hqS⟩
    have hq_odd : (q : ℤ) % 2 = 1 := by
      have h2 := (Finset.mem_filter.mp hqS).2.eq_two_or_odd.resolve_left hq2; omega
    have hpe : P.eval (q : ℤ) % 2 = P.eval 1 % 2 := eval_emod_two_eq P hq_odd
    rw [zmodTwoShift_zpow_apply, zmodTwoShift_zpow_apply]
    congr 2; exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mpr (by omega)
  have hcard_erase : ((S.erase 2).card : ℂ) = (Nat.primeCounting N : ℂ) - 1 := by
    rw [Finset.card_erase_of_mem h2mem, card_filter_prime_Icc_two,
      Nat.cast_sub (primeCounting_pos_of_two_le hN), Nat.cast_one]
  rw [primePolyErgodicAverage_apply, ← Finset.add_sum_erase _ _ h2mem,
    Finset.sum_congr rfl hodd, Finset.sum_const, nsmul_eq_mul, hcard_erase, Nat.cast_ofNat]
  field_simp [hpc_ne]; ring

private lemma rVariation_primePoly_zmodTwo_le (P : Polynomial ℤ) (f : ZMod 2 → ℂ)
    {r : ℝ} (hr1 : 1 ≤ r) (x : ZMod 2) :
    rVariationFunctional {N : ℕ | 2 ≤ N} r
        (fun N ↦ primePolyErgodicAverage zmodTwoShift P N f) x ≤
      ENNReal.ofReal (2 * max ‖f 0‖ ‖f 1‖) := by
  have hr0 : 0 < r := by linarith
  let M : ℝ := max ‖f 0‖ ‖f 1‖
  have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  let D : ℂ := f ((zmodTwoShift.toEquiv ^ P.eval 2) x) - f ((zmodTwoShift.toEquiv ^ P.eval 1) x)
  have hD : ‖D‖ ≤ 2 * M := by
    linarith [norm_sub_le (f ((zmodTwoShift.toEquiv ^ P.eval 2) x))
        (f ((zmodTwoShift.toEquiv ^ P.eval 1) x)),
      norm_apply_zmodTwo_le f ((zmodTwoShift.toEquiv ^ P.eval 2) x),
      norm_apply_zmodTwo_le f ((zmodTwoShift.toEquiv ^ P.eval 1) x)]
  refine iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun s ↦
    iSup_le fun hs ↦ iSup_le fun hs2 ↦ ?_
  let c : ℕ → ℝ := fun N ↦ (Nat.primeCounting N : ℝ)⁻¹
  have hc {u v : ℕ} (hu : 2 ≤ u) (huv : u ≤ v) : 0 ≤ c u - c v ∧ c u - c v ≤ 1 := by
    have hpu : (0 : ℝ) < Nat.primeCounting u := Nat.cast_pos.mpr (primeCounting_pos_of_two_le hu)
    have hcu1 : c u ≤ 1 :=
      inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (primeCounting_pos_of_two_le hu))
    exact ⟨sub_nonneg.mpr (inv_anti₀ hpu (Nat.cast_le.mpr (Nat.monotone_primeCounting huv))),
      by linarith [show (0 : ℝ) ≤ c v by positivity]⟩
  have htel : ∑ j : Fin K, (c (s j.castSucc) - c (s j.succ)) ≤ 1 := by
    have heq : ∀ (m : ℕ) (u : Fin (m + 1) → ℕ),
        ∑ j : Fin m, (c (u j.castSucc) - c (u j.succ)) = c (u 0) - c (u (Fin.last m)) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro u; rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl fun i _ ↦
          show c (u i.castSucc.castSucc) - c (u i.castSucc.succ) =
              c ((u ∘ Fin.castSucc) i.castSucc) - c ((u ∘ Fin.castSucc) i.succ) by
            simp only [Function.comp_apply, Fin.castSucc_succ], ihm (u ∘ Fin.castSucc)]
        simp only [Function.comp_apply, Fin.castSucc_zero, Fin.succ_last]; ring
    rw [heq K s]; exact (hc (hs2 0) (hs.monotone (Fin.zero_le _))).2
  have hsum : ∑ j : Fin K,
      ENNReal.ofReal ‖primePolyErgodicAverage zmodTwoShift P (s j.succ) f x -
        primePolyErgodicAverage zmodTwoShift P (s j.castSucc) f x‖ ^ r ≤
      ENNReal.ofReal ((2 * M) ^ r) := by
    calc _ ≤ ∑ j : Fin K, ENNReal.ofReal ((2 * M) ^ r * (c (s j.castSucc) - c (s j.succ))) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hanti := hc (hs2 j.castSucc) (hs.monotone j.castSucc_lt_succ.le)
          rw [primePolyErgodicAverage_zmodTwo_eq P f (hs2 j.succ) x,
            primePolyErgodicAverage_zmodTwo_eq P f (hs2 j.castSucc) x]
          have hnorm : ‖(f ((zmodTwoShift.toEquiv ^ P.eval 1) x) +
              D * (Nat.primeCounting (s j.succ) : ℂ)⁻¹) -
              (f ((zmodTwoShift.toEquiv ^ P.eval 1) x) +
                D * (Nat.primeCounting (s j.castSucc) : ℂ)⁻¹)‖ ≤
              2 * M * (c (s j.castSucc) - c (s j.succ)) := by
            rw [show (f ((zmodTwoShift.toEquiv ^ P.eval 1) x) +
                D * (Nat.primeCounting (s j.succ) : ℂ)⁻¹) -
                (f ((zmodTwoShift.toEquiv ^ P.eval 1) x) +
                  D * (Nat.primeCounting (s j.castSucc) : ℂ)⁻¹) =
                -D * (((c (s j.castSucc) - c (s j.succ)) : ℝ) : ℂ) by simp [c]; ring,
              norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hanti.1]
            exact mul_le_mul_of_nonneg_right hD hanti.1
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
          refine ENNReal.ofReal_le_ofReal <| (Real.rpow_le_rpow (norm_nonneg _) hnorm hr0.le).trans
            ((Real.mul_rpow (by positivity) hanti.1).le.trans (mul_le_mul_of_nonneg_left ?_
              (by positivity)))
          rcases eq_or_lt_of_le hanti.1 with h0 | hpos
          · rw [← h0, Real.zero_rpow hr0.ne']
          · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hanti.2 hr1
      _ = ENNReal.ofReal ((2 * M) ^ r * ∑ j : Fin K, (c (s j.castSucc) - c (s j.succ))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (by positivity)
            (hc (hs2 j.castSucc) (hs.monotone j.castSucc_lt_succ.le)).1), ← Finset.mul_sum]
      _ ≤ ENNReal.ofReal ((2 * M) ^ r) :=
          ENNReal.ofReal_le_ofReal (by simpa using mul_le_mul_of_nonneg_left htel (by positivity))
  exact (ENNReal.rpow_le_rpow hsum (by positivity)).trans_eq <| by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hr0.ne', Real.rpow_one]

private lemma oscillationOperator_le_rVariationSeminorm_two (Idx : Set ℕ) (J : ℕ)
    {seq : Fin (J + 1) → ℕ} (hsm : StrictMono seq) (hmem : ∀ j, seq j ∈ Idx)
    (a : ℕ → ℂ) :
    oscillationOperator Idx J seq a ≤ rVariationSeminorm Idx 2 a := by
  classical
  rw [oscillationOperator_def,
    rVariationSeminorm_eq_ePVariationOn_rpow (by norm_num : (0 : ℝ) < 2)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hex (j : Fin J) : ∃ m : ℕ, seq j.castSucc ≤ m ∧ m < seq j.succ ∧ m ∈ Idx ∧
      (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
        ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ)) ≤
        ENNReal.ofReal ‖a m - a (seq j.castSucc)‖ ^ (2 : ℝ) := by
    let S : Finset ℕ := (Finset.Ico (seq j.castSucc) (seq j.succ)).filter (· ∈ Idx)
    obtain ⟨m, hmS, hmax⟩ := S.exists_max_image
      (fun N ↦ ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ))
      ⟨seq j.castSucc, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨le_rfl, hsm j.castSucc_lt_succ⟩, hmem j.castSucc⟩⟩
    rcases Finset.mem_filter.mp hmS with ⟨hmIco, hmIdx⟩
    rcases Finset.mem_Ico.mp hmIco with ⟨hm1, hm2⟩
    exact ⟨m, hm1, hm2, hmIdx, iSup_le fun N ↦ iSup_le fun ⟨h1, h2, h3⟩ ↦
      hmax N (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, h3⟩)⟩
  let m : Fin J → ℕ := fun j ↦ Classical.choose (hex j)
  have hm := fun j ↦ Classical.choose_spec (hex j)
  let u : ℕ → ℕ := fun i ↦
    if hi : i ≤ 2 * J then
      if he : i % 2 = 0 then seq ⟨i / 2, by omega⟩ else m ⟨i / 2, by omega⟩
    else seq (Fin.last J)
  have hu_le : ∀ k : ℕ, k < 2 * J → u k ≤ u (k + 1) := fun k hk ↦ by
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · simp only [u, show k ≤ 2 * J by omega, show k + 1 ≤ 2 * J by omega, hk0,
        show (k + 1) % 2 = 1 by omega, ↓reduceDIte, one_ne_zero]
      exact (hm ⟨k / 2, by omega⟩).1.trans_eq (congrArg m (Fin.ext (by dsimp; omega)))
    · simp only [u, show k ≤ 2 * J by omega, show k + 1 ≤ 2 * J by omega, hk1,
        show (k + 1) % 2 = 0 by omega, ↓reduceDIte, one_ne_zero]
      exact ((hm ⟨k / 2, by omega⟩).2.1.trans_eq (congrArg seq (Fin.ext (by dsimp; omega)))).le
  have hu_mono : MonotoneOn u (Iic (2 * J)) := by
    intro i _ j hj hij; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      exact (ih (by have := mem_Iic.mp hj; simp [mem_Iic]; omega) (by omega)).trans
        (hu_le (i + d) (by have := mem_Iic.mp hj; omega))
  have hu_mem : ∀ i ∈ Iic (2 * J), u i ∈ Idx := fun i hi ↦ by
    simp only [u, mem_Iic.mp hi, ↓reduceDIte]; split_ifs
    · exact hmem _
    · exact (hm _).2.2.1
  let emb : Fin J ↪ ℕ := ⟨fun j ↦ 2 * j.1, fun i j h ↦ Fin.ext (by dsimp at h; omega)⟩
  calc _ ≤ ∑ j : Fin J, edist (a (u (emb j + 1))) (a (u (emb j))) ^ (2 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ (hm j).2.2.2.trans_eq ?_
        have h0 : u (emb j) = seq j.castSucc := by
          change u (2 * j.1) = seq j.castSucc
          simp only [u, show 2 * j.1 ≤ 2 * J by omega, Nat.mul_mod_right, ↓reduceDIte]
          exact congrArg seq (Fin.ext (by simp))
        have h1 : u (emb j + 1) = m j := by
          change u (2 * j.1 + 1) = m j
          simp only [u, show 2 * j.1 + 1 ≤ 2 * J by omega,
            show (2 * j.1 + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceDIte]
          exact congrArg m (Fin.ext (by dsimp; omega))
        rw [h0, h1, edist_dist, dist_eq_norm]
    _ = ∑ i ∈ Finset.univ.map emb, edist (a (u (i + 1))) (a (u i)) ^ (2 : ℝ) :=
        (Finset.sum_map Finset.univ emb
          (fun i ↦ edist (a (u (i + 1))) (a (u i)) ^ (2 : ℝ))).symm
    _ ≤ ∑ i ∈ Finset.range (2 * J), edist (a (u (i + 1))) (a (u i)) ^ (2 : ℝ) :=
        Finset.sum_le_sum_of_subset fun i hi ↦ by
          rcases Finset.mem_map.mp hi with ⟨j, _, rfl⟩
          exact Finset.mem_range.mpr (by change 2 * j.1 < 2 * J; omega)
    _ ≤ ePVariationOn 2 a Idx := ePVariationOn.sum_le_of_monotoneOn_Iic hu_mono hu_mem

/-- Base-case (under standard Lean axioms) witness proving all three clauses of
`bourgain_mirek_stein_trojan_poly_variation` unconditionally on the ergodic two-point involution
`(ZMod 2, ZMod.uniformMeasure 2, MeasurableEquiv.addRight 1)`. -/
theorem bourgain_poly_variation_zmodTwo {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤)
    {r : ℝ} (hr : 2 < r) :
    (∀ d : ℕ, 1 ≤ d → ∃ C : ℝ≥0,
      ∀ (P : Polynomial ℤ), P.degree = (d : WithBot ℕ) →
      ∀ (f : ZMod 2 → ℂ), MemLp f p (ZMod.uniformMeasure 2) →
        eLpNorm (rVariationFunctional {N : ℕ | 1 ≤ N} r
          (fun N ↦ polyErgodicAverage (MeasurableEquiv.addRight (1 : ZMod 2)) P N f))
          p (ZMod.uniformMeasure 2) ≤ (C : ℝ≥0∞) * eLpNorm f p (ZMod.uniformMeasure 2)) ∧
    (∀ (P : Polynomial ℤ), (1 : WithBot ℕ) ≤ P.degree → ∃ C : ℝ≥0,
      ∀ (f : ZMod 2 → ℂ), MemLp f p (ZMod.uniformMeasure 2) →
        eLpNorm (rVariationFunctional {N : ℕ | 2 ≤ N} r
          (fun N ↦ primePolyErgodicAverage (MeasurableEquiv.addRight (1 : ZMod 2)) P N f))
          p (ZMod.uniformMeasure 2) ≤ (C : ℝ≥0∞) * eLpNorm f p (ZMod.uniformMeasure 2)) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ C : ℝ≥0,
      ∀ (P : Polynomial ℤ), P.degree = (d : WithBot ℕ) →
      ∀ (f : ZMod 2 → ℂ), MemLp f p (ZMod.uniformMeasure 2) →
      ∀ (J : ℕ), 1 ≤ J → ∀ (seq : Fin (J + 1) → ℕ),
        StrictMono seq → (∀ j, 2 ≤ seq j) →
        eLpNorm (oscillationFunctional {N : ℕ | 1 ≤ N} J seq
          (fun N ↦ polyErgodicAverage (MeasurableEquiv.addRight (1 : ZMod 2)) P N f))
          p (ZMod.uniformMeasure 2) +
        ⨆ (lam : ℝ) (_ : 0 < lam),
          eLpNorm (fun x ↦ ENNReal.ofReal lam *
            ((jumpCountingFunctional {N : ℕ | 1 ≤ N} lam
              (fun N ↦ polyErgodicAverage (MeasurableEquiv.addRight (1 : ZMod 2)) P N f)
                x).toENNReal) ^ (1 / 2 : ℝ))
            p (ZMod.uniformMeasure 2) ≤
        (C : ℝ≥0∞) * eLpNorm f p (ZMod.uniformMeasure 2)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  let Kp : ℝ≥0 := (2 : ℝ≥0) ^ (1 / p.toReal)
  have hmul (c : ℝ≥0) (f : ZMod 2 → ℂ) :
      ENNReal.ofReal ((c : ℝ) * max ‖f 0‖ ‖f 1‖) ≤
        ((c * Kp : ℝ≥0) : ℝ≥0∞) * eLpNorm f p (ZMod.uniformMeasure 2) := by
    calc ENNReal.ofReal ((c : ℝ) * max ‖f 0‖ ‖f 1‖)
        = (c : ℝ≥0∞) * ENNReal.ofReal (max ‖f 0‖ ‖f 1‖) := by
          rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ ≤ (c : ℝ≥0∞) * ((Kp : ℝ≥0∞) * eLpNorm f p (ZMod.uniformMeasure 2)) :=
          mul_le_mul_right (ofReal_max_norm_le_eLpNorm_zmodTwo hp0 hpt f) _
      _ = ((c * Kp : ℝ≥0) : ℝ≥0∞) * eLpNorm f p (ZMod.uniformMeasure 2) := by
          push_cast; ring
  refine ⟨fun _ _ ↦ ⟨4 * Kp, fun P _ f _ ↦ ?_⟩, fun P _ ↦ ⟨2 * Kp, fun f _ ↦ ?_⟩,
    fun _ _ ↦ ⟨8 * Kp, fun P _ f _ J _ seq hsm hseq2 ↦ ?_⟩⟩
  · exact (eLpNorm_le_of_zmodTwo hp0 fun x ↦ rVariationSeminorm_le_of_norm_sub_le_div hr.le
      (le_max_of_le_left (norm_nonneg _))
      (fun N hN ↦ polyErgodicAverage_zmodTwo_sub_le P f hN x)).trans (hmul 4 f)
  · exact (eLpNorm_le_of_zmodTwo hp0 fun x ↦
      rVariation_primePoly_zmodTwo_le P f (by linarith) x).trans (hmul 2 f)
  · let M : ℝ := max ‖f 0‖ ‖f 1‖
    have hv2 (x : ZMod 2) :
        rVariationSeminorm {N : ℕ | 1 ≤ N} 2
            (fun N ↦ polyErgodicAverage zmodTwoShift P N f x) ≤ ENNReal.ofReal (4 * M) :=
      rVariationSeminorm_le_of_norm_sub_le_div le_rfl (le_max_of_le_left (norm_nonneg _))
        (fun N hN ↦ polyErgodicAverage_zmodTwo_sub_le P f hN x)
    have h1 : eLpNorm (oscillationFunctional {N : ℕ | 1 ≤ N} J seq
        (fun N ↦ polyErgodicAverage zmodTwoShift P N f)) p (ZMod.uniformMeasure 2) ≤
        ENNReal.ofReal (4 * M) := eLpNorm_le_of_zmodTwo hp0 fun x ↦
      (oscillationOperator_le_rVariationSeminorm_two {N : ℕ | 1 ≤ N} J hsm
        (fun j ↦ le_trans (by decide) (hseq2 j)) _).trans (hv2 x)
    have h2 : (⨆ (lam : ℝ) (_ : 0 < lam),
        eLpNorm (fun x ↦ ENNReal.ofReal lam *
          ((jumpCountingFunctional {N : ℕ | 1 ≤ N} lam
            (fun N ↦ polyErgodicAverage zmodTwoShift P N f) x).toENNReal) ^ (1 / 2 : ℝ))
          p (ZMod.uniformMeasure 2)) ≤ ENNReal.ofReal (4 * M) := by
      refine iSup_le fun lam ↦ iSup_le fun hlam ↦ eLpNorm_le_of_zmodTwo hp0 fun x ↦ ?_
      have hrp := ENNReal.rpow_le_rpow (rpow_mul_jumpCountingFunction_le_rVariationSeminorm_rpow
        {N : ℕ | 1 ≤ N} (by norm_num : (0 : ℝ) < 2) hlam
        (fun N ↦ polyErgodicAverage zmodTwoShift P N f x)) (by positivity : (0 : ℝ) ≤ 1 / 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← Real.rpow_mul hlam.le, mul_one_div_cancel two_ne_zero, Real.rpow_one,
        ← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one] at hrp
      exact hrp.trans (hv2 x)
    have hM0 : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
    calc _ ≤ ENNReal.ofReal (4 * M) + ENNReal.ofReal (4 * M) := add_le_add h1 h2
      _ = ENNReal.ofReal (((8 : ℝ≥0) : ℝ) * M) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; push_cast; ring_nf
      _ ≤ _ := hmul 8 f

end BaseCases

/-! ### 4. Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- Alternating partial sums of `zmodTwoSign` along `Finset.Icc 1 N`. -/
theorem sum_zmodTwoSign_Icc (x : ZMod 2) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, zmodTwoSign (x + (n : ZMod 2)) =
      if N % 2 = 0 then 0 else -zmodTwoSign x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih]
    rcases Nat.mod_two_eq_zero_or_one N with hN0 | hN1
    · have hN1' : (N + 1) % 2 = 1 := by omega
      have hcast : ((N + 1 : ℕ) : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, hN1']; rfl
      simp only [hN0, hN1', ↓reduceIte, one_ne_zero, add_zero, hcast]
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;>
        simp [zmodTwoSign, show (1 + 1 : ZMod 2) = 0 by decide]
    · have hN0' : (N + 1) % 2 = 0 := by omega
      have hcast : ((N + 1 : ℕ) : ZMod 2) = 0 := by rw [← ZMod.natCast_mod, hN0']; rfl
      simp only [hN1, hN0', one_ne_zero, ↓reduceIte, hcast, add_zero]; ring

/-- Divergence of the $r$-variation seminorm ($0 < r \le 1$) for the Cesàro averages of
`zmodTwoSign` along the `ZMod 2` shift orbit. -/
theorem rVariation_zmodTwoSign_cesaro_eq_top {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (x : ZMod 2) :
    rVariationSeminorm {N : ℕ | 1 ≤ N} r (fun N : ℕ ↦
      ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, zmodTwoSign (x + (n : ZMod 2))) = ⊤ := by
  refine rVariationSeminorm_eq_top_of_harmonic_jumps hr0 hr1 zero_lt_one fun k _ ↦ ?_
  have hev : ((2 * k : ℕ) : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (2 * k), zmodTwoSign (x + (n : ZMod 2)) = 0 := by
    rw [sum_zmodTwoSign_Icc]; simp [Nat.mul_mod_right]
  have hodd : ((2 * k + 1 : ℕ) : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (2 * k + 1), zmodTwoSign (x + (n : ZMod 2)) =
      ((2 * k + 1 : ℕ) : ℂ)⁻¹ * (-zmodTwoSign x) := by
    rw [sum_zmodTwoSign_Icc]; simp [show (2 * k + 1) % 2 = 1 by omega]
  have hns : ‖zmodTwoSign x‖ = 1 := by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;> simp [zmodTwoSign]
  rw [hev, hodd, sub_zero, norm_mul, norm_inv, norm_neg, hns, mul_one, Complex.norm_natCast,
    one_div]; push_cast; exact le_rfl

/-- Sharpness of `2 < r` in `bourgain_mirek_stein_trojan_poly_variation`: for every `0 < r ≤ 1`
and `p ≠ 0`, the $r$-variation of `polyErgodicAverage (MeasurableEquiv.addRight 1) Polynomial.X N`
applied to the alternating sign character on `ZMod 2` has infinite $L^p$ norm. -/
theorem not_bourgain_poly_variation_of_le_one {p : ℝ≥0∞} (hp : p ≠ 0) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    eLpNorm (rVariationFunctional {N : ℕ | 1 ≤ N} r
        (fun N ↦ polyErgodicAverage (MeasurableEquiv.addRight (1 : ZMod 2)) Polynomial.X N
          (fun x : ZMod 2 ↦ if x = 0 then (1 : ℂ) else -1)))
      p (ZMod.uniformMeasure 2) = ⊤ := by
  have htop : rVariationFunctional {N : ℕ | 1 ≤ N} r
      (fun N ↦ polyErgodicAverage zmodTwoShift Polynomial.X N zmodTwoSign) = fun _ ↦ ⊤ := by
    ext x
    rw [rVariationFunctional_apply, show (fun N : ℕ ↦
        polyErgodicAverage zmodTwoShift Polynomial.X N zmodTwoSign x) =
        fun N : ℕ ↦ ((N : ℂ))⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, zmodTwoSign (x + (n : ZMod 2)) from
      funext fun N ↦ by
        rw [polyErgodicAverage_apply]
        exact congrArg _ (Finset.sum_congr rfl fun n _ ↦ by
          rw [Polynomial.eval_X, zmodTwoShift_zpow_apply, Int.cast_natCast])]
    exact rVariation_zmodTwoSign_cesaro_eq_top hr0 hr1 x
  change eLpNorm (rVariationFunctional {N : ℕ | 1 ≤ N} r
      (fun N ↦ polyErgodicAverage zmodTwoShift Polynomial.X N zmodTwoSign))
    p (ZMod.uniformMeasure 2) = ⊤
  rw [htop]; simp [eLpNorm_const (⊤ : ℝ≥0∞) hp (IsProbabilityMeasure.ne_zero _)]

/-- Sharpness of `MeasurePreserving T μ μ` in `bourgain_mirek_stein_trojan_poly_variation`: on
`(ZMod 2, Measure.dirac 0, MeasurableEquiv.addRight 1)`, `Set.indicator {1} (fun _ ↦ 1)` has zero
$L^p$ norm while the $r$-variation of `polyErgodicAverage` has strictly positive $L^p$ norm for all
`p ≠ 0` and `r > 0`. -/
theorem not_bourgain_poly_variation_of_not_measurePreserving {p : ℝ≥0∞} (hp : p ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    ¬ MeasurePreserving (MeasurableEquiv.addRight (1 : ZMod 2))
        (Measure.dirac (0 : ZMod 2)) (Measure.dirac 0) ∧
      eLpNorm (Set.indicator {(1 : ZMod 2)} (fun _ ↦ (1 : ℂ))) p (Measure.dirac 0) = 0 ∧
      0 < eLpNorm (rVariationFunctional {N : ℕ | 1 ≤ N} r
        (fun N ↦ polyErgodicAverage (MeasurableEquiv.addRight (1 : ZMod 2)) Polynomial.X N
          (Set.indicator {(1 : ZMod 2)} (fun _ ↦ (1 : ℂ))))) p (Measure.dirac 0) := by
  let f : ZMod 2 → ℂ := Set.indicator {(1 : ZMod 2)} (fun _ ↦ 1)
  refine ⟨fun hmp ↦ ?_, eLpNorm_eq_zero_of_ae_zero <|
    (ae_dirac_iff MeasurableSet.of_discrete).mpr (by simp), ?_⟩
  · have h0 := hmp.measure_preimage (s := {(1 : ZMod 2)})
      MeasurableSet.of_discrete.nullMeasurableSet
    rw [show zmodTwoShift ⁻¹' {(1 : ZMod 2)} = {(0 : ZMod 2)} by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, MeasurableEquiv.coe_addRight]
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;> decide,
      Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete] at h0; simp at h0
  · have hA1 : polyErgodicAverage zmodTwoShift Polynomial.X 1 f 0 = 1 := by
      rw [polyErgodicAverage_apply, Finset.Icc_self, Finset.sum_singleton, Polynomial.eval_X,
        zmodTwoShift_zpow_apply]; simp [f]
    have hA2 : polyErgodicAverage zmodTwoShift Polynomial.X 2 f 0 = (2 : ℂ)⁻¹ := by
      rw [polyErgodicAverage_apply, show Finset.Icc 1 2 = {1, 2} by decide,
        Finset.sum_pair (by decide), Polynomial.eval_X, Polynomial.eval_X,
        zmodTwoShift_zpow_apply, zmodTwoShift_zpow_apply, Int.cast_natCast, Int.cast_natCast,
        show ((2 : ℕ) : ZMod 2) = 0 by decide]; simp [f]
    have hdiff : ENNReal.ofReal (1 / 2 : ℝ) ≤
        rVariationFunctional {N : ℕ | 1 ≤ N} r
          (fun N ↦ polyErgodicAverage zmodTwoShift Polynomial.X N f) 0 := by
      refine le_trans ?_ (ofReal_norm_sub_le_rVariationSeminorm {N : ℕ | 1 ≤ N} hr
        (fun N ↦ polyErgodicAverage zmodTwoShift Polynomial.X N f 0) (N := 2) (M := 1)
        (by decide) (by decide))
      rw [hA2, hA1, show ((2 : ℂ)⁻¹ - 1) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real]; norm_num
    refine (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).trans_le ?_
    rw [show ENNReal.ofReal (1 / 2 : ℝ) =
        eLpNorm (fun _ : ZMod 2 ↦ ENNReal.ofReal (1 / 2 : ℝ)) p (Measure.dirac 0) by
      rw [eLpNorm_const (ENNReal.ofReal (1 / 2 : ℝ)) hp (IsProbabilityMeasure.ne_zero _),
        measure_univ, ENNReal.one_rpow, mul_one, eNorm_eq_self]]
    refine eLpNorm_mono_eNorm_ae measurable_const.aestronglyMeasurable ?_
    rw [ae_dirac_iff MeasurableSet.of_discrete, eNorm_eq_self, eNorm_eq_self]; exact hdiff

end SharpnessCounterexamples

/-! ### 5. Proved `@[megatheorem_corollary]` Corollaries -/

section Corollaries

private lemma ae_polyErgodicAverage_congr {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (P : Polynomial ℤ) {f g : X → ℂ}
    (hfg : f =ᵐ[μ] g) :
    ∀ᵐ x ∂μ, ∀ N : ℕ, polyErgodicAverage T P N f x = polyErgodicAverage T P N g x :=
  (ae_all_iff.mpr fun n ↦
    (measurePreserving_zpow_of_measurableEquiv hT
      (P.eval (n : ℤ))).quasiMeasurePreserving.ae_eq_comp hfg).mono fun _ hx _ ↦ by
    simp only [polyErgodicAverage_apply]
    exact congrArg _ (Finset.sum_congr rfl fun n _ ↦ hx n)

private lemma ae_primePolyErgodicAverage_congr {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (P : Polynomial ℤ) {f g : X → ℂ}
    (hfg : f =ᵐ[μ] g) :
    ∀ᵐ x ∂μ, ∀ N : ℕ,
      primePolyErgodicAverage T P N f x = primePolyErgodicAverage T P N g x :=
  (ae_all_iff.mpr fun n ↦
    (measurePreserving_zpow_of_measurableEquiv hT
      (P.eval (n : ℤ))).quasiMeasurePreserving.ae_eq_comp hfg).mono fun _ hx _ ↦ by
    simp only [primePolyErgodicAverage_apply]
    exact congrArg _ (Finset.sum_congr rfl fun q _ ↦ hx q)

private lemma exists_natDegree_eq_of_one_le_degree {P : Polynomial ℤ}
    (hdeg : (1 : WithBot ℕ) ≤ P.degree) :
    1 ≤ P.natDegree ∧ P.degree = (P.natDegree : WithBot ℕ) := by
  have hEq : P.degree = (P.natDegree : WithBot ℕ) :=
    Polynomial.degree_eq_natDegree fun h0 ↦ by subst h0; simp at hdeg
  rw [hEq] at hdeg; exact ⟨WithBot.coe_le_coe.mp hdeg, hEq⟩

private lemma rpow_two_max_zero_of_one_lt {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    (2 : ℝ) ^ max (0 : ℝ) (1 / p.toReal - 1) = 1 := by
  have hpr : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp
  rw [max_eq_left (by linarith [div_le_one_of_le₀ hpr.le (by positivity)]), Real.rpow_zero]

/-- **System- and degree-uniform $L^p(\mu)$ maximal inequality for polynomial ergodic averages**,
deduced from `bourgain_mirek_stein_trojan_poly_variation` via `eLpNorm_maximalSupFunctional_le`. -/
theorem eLpNorm_maximalSupFunctional_polyErgodicAverage_le
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ≥0,
      ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
        (T : X ≃ᵐ X), MeasurePreserving T μ μ →
      ∀ (P : Polynomial ℤ), P.degree = (d : WithBot ℕ) →
      ∀ (f : X → ℂ), MemLp f p μ →
        eLpNorm (maximalSupFunctional {N : ℕ | 1 ≤ N}
          (fun N ↦ polyErgodicAverage T P N f)) p μ ≤ (C : ℝ≥0∞) * eLpNorm f p μ := by
  obtain ⟨C₁, hC₁⟩ :=
    (bourgain_mirek_stein_trojan_poly_variation.{u} hp hpt (r := 3) (by norm_num)).1 d hd
  refine ⟨1 + C₁, fun {_ _ μ _} T hT P hP f hf ↦ ?_⟩
  have hff' : f =ᵐ[μ] hf.aestronglyMeasurable.mk f := hf.aestronglyMeasurable.ae_eq_mk
  have hle := eLpNorm_maximalSupFunctional_of_ae_congr {N : ℕ | 1 ≤ N}
    (zero_lt_one.trans hp).ne' hpt (r := 3) (by norm_num)
    (fun N _ ↦ measurable_polyErgodicAverage T P N
      hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
    (ae_polyErgodicAverage_congr T hT P hff') (N₀ := 1) (by simp)
  rw [rpow_two_max_zero_of_one_lt hp hpt, ENNReal.ofReal_one, one_mul,
    eLpNorm_polyErgodicAverage_one T hT P
      hf.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable,
    ← eLpNorm_congr_ae hff'] at hle
  calc _ ≤ eLpNorm f p μ + (C₁ : ℝ≥0∞) * eLpNorm f p μ :=
        hle.trans (add_le_add_right (hC₁ T hT P hP f hf) _)
    _ = ((1 + C₁ : ℝ≥0) : ℝ≥0∞) * eLpNorm f p μ := by push_cast; ring

/-- **System- and degree-uniform $L^p(\mu)$ maximal inequality for prime-polynomial ergodic
averages**, deduced from `bourgain_mirek_stein_trojan_poly_variation` via
`eLpNorm_maximalSupFunctional_le`. -/
theorem eLpNorm_maximalSupFunctional_primePolyErgodicAverage_le
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ≥0,
      ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
        (T : X ≃ᵐ X), MeasurePreserving T μ μ →
      ∀ (P : Polynomial ℤ), P.degree = (d : WithBot ℕ) →
      ∀ (f : X → ℂ), MemLp f p μ →
        eLpNorm (maximalSupFunctional {N : ℕ | 2 ≤ N}
          (fun N ↦ primePolyErgodicAverage T P N f)) p μ ≤
          (C : ℝ≥0∞) * eLpNorm f p μ := by
  obtain ⟨C₁, hC₁⟩ :=
    (bourgain_mirek_stein_trojan_poly_variation.{u} hp hpt (r := 3) (by norm_num)).2.1 d hd
  refine ⟨1 + C₁, fun {_ _ μ _} T hT P hP f hf ↦ ?_⟩
  have hff' : f =ᵐ[μ] hf.aestronglyMeasurable.mk f := hf.aestronglyMeasurable.ae_eq_mk
  have hle := eLpNorm_maximalSupFunctional_of_ae_congr {N : ℕ | 2 ≤ N}
    (zero_lt_one.trans hp).ne' hpt (r := 3) (by norm_num)
    (fun N _ ↦ measurable_primePolyErgodicAverage T P N
      hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
    (ae_primePolyErgodicAverage_congr T hT P hff') (N₀ := 2) (by simp)
  rw [rpow_two_max_zero_of_one_lt hp hpt, ENNReal.ofReal_one, one_mul,
    eLpNorm_primePolyErgodicAverage_two T hT P
      hf.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable,
    ← eLpNorm_congr_ae hff'] at hle
  calc _ ≤ eLpNorm f p μ + (C₁ : ℝ≥0∞) * eLpNorm f p μ :=
        hle.trans (add_le_add_right (hC₁ T hT P hP f hf) _)
    _ = ((1 + C₁ : ℝ≥0) : ℝ≥0∞) * eLpNorm f p μ := by push_cast; ring

/-- **Bourgain's pointwise and $L^p(\mu)$ polynomial ergodic theorem**, derived without dense
subspaces from `bourgain_mirek_stein_trojan_poly_variation`. -/
theorem exists_tendsto_ae_and_eLpNorm_polyErgodicAverage
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {P : Polynomial ℤ} (hdeg : (1 : WithBot ℕ) ≤ P.degree)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {f : X → ℂ} (hf : MemLp f p μ) :
    ∃ g : X → ℂ, MemLp g p μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun N ↦ polyErgodicAverage T P N f x) atTop (𝓝 (g x))) ∧
      Tendsto (fun N ↦ eLpNorm (fun x ↦ polyErgodicAverage T P N f x - g x) p μ)
        atTop (𝓝 0) := by
  obtain ⟨hd, hP⟩ := exists_natDegree_eq_of_one_le_degree hdeg
  obtain ⟨C, hC⟩ :=
    (bourgain_mirek_stein_trojan_poly_variation.{u} hp hpt (r := 3) (by norm_num)).1 P.natDegree hd
  have hff' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'_lp : MemLp (hf.aestronglyMeasurable.mk f) p μ := hf.ae_eq hff'
  exact exists_tendsto_ae_and_eLpNorm_of_ae_rVariation (zero_lt_one.trans hp).ne' hpt
    (r := 3) (by norm_num)
    (fun N _ ↦ measurable_polyErgodicAverage T P N
      hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
    (ae_polyErgodicAverage_congr T hT P hff') (memLp_polyErgodicAverage_one T hT P hf'_lp)
    ((hC T hT P hP _ hf'_lp).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf'_lp.eLpNorm_lt_top))

/-- **Bourgain–Wierdl pointwise and $L^p(\mu)$ prime-polynomial ergodic theorem**, derived without
dense subspaces from `bourgain_mirek_stein_trojan_poly_variation`. -/
theorem exists_tendsto_ae_and_eLpNorm_primePolyErgodicAverage
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {P : Polynomial ℤ} (hdeg : (1 : WithBot ℕ) ≤ P.degree)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {f : X → ℂ} (hf : MemLp f p μ) :
    ∃ g : X → ℂ, MemLp g p μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun N ↦ primePolyErgodicAverage T P N f x) atTop (𝓝 (g x))) ∧
      Tendsto (fun N ↦ eLpNorm (fun x ↦ primePolyErgodicAverage T P N f x - g x) p μ)
        atTop (𝓝 0) := by
  obtain ⟨hd, hP⟩ := exists_natDegree_eq_of_one_le_degree hdeg
  obtain ⟨C, hC⟩ :=
    (bourgain_mirek_stein_trojan_poly_variation.{u} hp hpt (r := 3) (by norm_num)).2.1
      P.natDegree hd
  have hff' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'_lp : MemLp (hf.aestronglyMeasurable.mk f) p μ := hf.ae_eq hff'
  exact exists_tendsto_ae_and_eLpNorm_of_ae_rVariation (zero_lt_one.trans hp).ne' hpt
    (r := 3) (by norm_num)
    (fun N _ ↦ measurable_primePolyErgodicAverage T P N
      hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
    (ae_primePolyErgodicAverage_congr T hT P hff') (memLp_primePolyErgodicAverage_two T hT P hf'_lp)
    ((hC T hT P hP _ hf'_lp).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf'_lp.eLpNorm_lt_top))

/-- System- and degree-uniform combined $L^p(\mu)$ $r$-variation bound for both full-integer and
prime-polynomial ergodic averages of integer polynomials of degree `d ≥ 1`. -/
theorem rVariation_poly_add_prime_le
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {r : ℝ} (hr : 2 < r) {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ≥0,
      ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
        (T : X ≃ᵐ X), MeasurePreserving T μ μ →
      ∀ (P : Polynomial ℤ), P.degree = (d : WithBot ℕ) →
      ∀ (f : X → ℂ), MemLp f p μ →
        eLpNorm (rVariationFunctional {N : ℕ | 1 ≤ N} r
            (fun N ↦ polyErgodicAverage T P N f)) p μ +
          eLpNorm (rVariationFunctional {N : ℕ | 2 ≤ N} r
            (fun N ↦ primePolyErgodicAverage T P N f)) p μ ≤
          (C : ℝ≥0∞) * eLpNorm f p μ := by
  have hbmst := bourgain_mirek_stein_trojan_poly_variation.{u} hp hpt hr
  obtain ⟨C₁, hC₁⟩ := hbmst.1 d hd
  obtain ⟨C₂, hC₂⟩ := hbmst.2.1 d hd
  refine ⟨C₁ + C₂, fun {_ _ μ _} T hT P hP f hf ↦ ?_⟩
  calc _ ≤ (C₁ : ℝ≥0∞) * eLpNorm f p μ + (C₂ : ℝ≥0∞) * eLpNorm f p μ :=
        add_le_add (hC₁ T hT P hP f hf) (hC₂ T hT P hP f hf)
    _ = ((C₁ + C₂ : ℝ≥0) : ℝ≥0∞) * eLpNorm f p μ := by push_cast; ring

end Corollaries

end MeasureTheory
