module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_3.NonArchimedean

import Mathlib.Topology.Algebra.IsOpenUnits

/-!
# $p$-Adic Standard Additive Character and Non-Vacuity Witnesses (Section B.4.3)

Concrete $p$-adic instantiation of the nonarchimedean logarithmic Fourier distribution theory from
`PaperLib.NumberTheory.HeckeAnalytic.SecB_4_3.NonArchimedean`: rational approximation modulo
$\mathbb{Z}_p$, construction of the canonical conductor-$0$ additive character $\psi_p$ on
$\mathbb{Q}_p$, proof that `localAddHaar ℚ_[p]` is self-dual for $\psi_p$, and joint non-vacuity
witnesses on $\mathbb{Q}_2$ for both the punctured evaluation and multiplicative equivariance laws.

## Main declarations

* `HeckeAnalytic.localLogNormQuot_padic_p`
* `HeckeAnalytic.exists_int_div_pow_norm_sub_le_one`
* `HeckeAnalytic.padicStdAddChar`,
  `HeckeAnalytic.padicStdAddChar_eq_exp_of_norm_sub_le_one`,
  `HeckeAnalytic.padicStdAddChar_eq_one_of_norm_le_one`
* `HeckeAnalytic.isSmoothUnitaryAddChar_padicStdAddChar`,
  `HeckeAnalytic.isSelfDualAddHaar_localAddHaar_padicStdAddChar`
* `HeckeAnalytic.exists_prop_B_4_3_1_witness_padic_two`,
  `HeckeAnalytic.exists_prop_B_4_3_1_equivariance_witness_padic_two`

## Source correspondence

* Concrete $p$-adic non-vacuity and character normalization for Proposition B.4.3.1 (Section B.4.3).
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal NNRat Pointwise

namespace HeckeAnalytic

open TauCeti TauCeti.HeckeAnalytic

section PadicWitnesses

/-- On $\mathbb{Q}_p$, `localLogNormQuot ℚ_[p] (p : ℚ_[p]) = -1`. -/
theorem localLogNormQuot_padic_p (p : ℕ) [Fact p.Prime] :
    localLogNormQuot ℚ_[p] (p : ℚ_[p]) = -1 := by
  let u : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [show (p : ℚ_[p]) = (u : ℚ_[p]) from rfl, localLogNormQuot_coe_units,
    Padic.toAdd_normalizedValuation_eq_valuation, Units.val_mk0, Padic.valuation_p]; simp

/-- Every $p$-adic number differs from some rational $a / p^n$ by a $p$-adic integer. -/
theorem exists_int_div_pow_norm_sub_le_one {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    ∃ (a : ℤ) (n : ℕ), ‖x - (a : ℚ_[p]) / (p : ℚ_[p]) ^ n‖ ≤ 1 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, 0, by simp⟩
  · set n : ℕ := (-x.valuation).toNat; have hpn_ne : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n hp0
    have hy_norm : ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hx,
        inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hp_pos.ne']
      exact (zpow_le_zpow_right₀ hp_gt1.le (by omega : -(n : ℤ) + -x.valuation ≤ 0)).trans_eq
        (zpow_zero _)
    let y : ℤ_[p] := ⟨(p : ℚ_[p]) ^ n * x, hy_norm⟩
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n y)
    refine ⟨(y.appr n : ℤ), n, ?_⟩
    have hval : (p : ℚ_[p]) ^ n * x - (y.appr n : ℚ_[p]) = (p : ℚ_[p]) ^ n * (z : ℚ_[p]) := by
      have hc := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hz
      rwa [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
        PadicInt.coe_natCast] at hc
    have hsub : x - ((y.appr n : ℤ) : ℚ_[p]) / (p : ℚ_[p]) ^ n = (z : ℚ_[p]) := by
      push_cast; exact (mul_left_cancel₀ hpn_ne
        (by rw [mul_sub, mul_div_cancel₀ _ hpn_ne, hval])).symm
    rw [hsub]; exact PadicInt.norm_le_one z

private lemma exp_eq_of_norm_div_pow_sub_le_one {p : ℕ} [Fact p.Prime] {a₁ a₂ : ℤ} {n₁ n₂ : ℕ}
    (h : ‖(a₁ : ℚ_[p]) / (p : ℚ_[p]) ^ n₁ - (a₂ : ℚ_[p]) / (p : ℚ_[p]) ^ n₂‖ ≤ 1) :
    Complex.exp (2 * Real.pi * Complex.I * ((a₁ : ℝ) / (p : ℝ) ^ n₁)) =
      Complex.exp (2 * Real.pi * Complex.I * ((a₂ : ℝ) / (p : ℝ) ^ n₂)) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpR0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  set m : ℤ := a₁ * (p : ℤ) ^ n₂ - a₂ * (p : ℤ) ^ n₁
  have hfrac : (a₁ : ℚ_[p]) / (p : ℚ_[p]) ^ n₁ - (a₂ : ℚ_[p]) / (p : ℚ_[p]) ^ n₂ =
      (m : ℚ_[p]) / (p : ℚ_[p]) ^ (n₁ + n₂) := by
    dsimp only [m]; push_cast; rw [pow_add]; field_simp [pow_ne_zero n₁ hp0, pow_ne_zero n₂ hp0]
  rw [hfrac, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul] at h
  obtain ⟨q, hq⟩ : ((p : ℤ) ^ (n₁ + n₂)) ∣ m :=
    (Padic.norm_int_le_pow_iff_dvd m (n₁ + n₂)).mp <| by
      rw [zpow_neg, zpow_natCast, ← one_div]
      exact (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _)).mpr h
  have hreal : (a₁ : ℝ) / (p : ℝ) ^ n₁ - (a₂ : ℝ) / (p : ℝ) ^ n₂ = (q : ℝ) := by
    have hqR : (a₁ : ℝ) * (p : ℝ) ^ n₂ - (p : ℝ) ^ n₁ * (a₂ : ℝ) = (p : ℝ) ^ (n₁ + n₂) * q := by
      have hc : (m : ℝ) = ((p : ℤ) ^ (n₁ + n₂) * q : ℤ) := by exact_mod_cast hq
      dsimp only [m] at hc; push_cast at hc; linarith
    rw [div_sub_div _ _ (pow_ne_zero n₁ hpR0) (pow_ne_zero n₂ hpR0), ← pow_add, hqR,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hpR0)]
  have hrc :
      (((a₁ : ℝ) / (p : ℝ) ^ n₁ : ℝ) : ℂ) = (((a₂ : ℝ) / (p : ℝ) ^ n₂ : ℝ) : ℂ) + q := by
    exact_mod_cast (show (a₁ : ℝ) / (p : ℝ) ^ n₁ = (a₂ : ℝ) / (p : ℝ) ^ n₂ + (q : ℝ) by linarith)
  rw [show 2 * Real.pi * Complex.I * ((a₁ : ℝ) / (p : ℝ) ^ n₁) =
        2 * Real.pi * Complex.I * ((a₂ : ℝ) / (p : ℝ) ^ n₂) + (q : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast at hrc ⊢; linear_combination (2 * Real.pi * Complex.I) * hrc,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The canonical Tate additive character $\psi_p : \mathbb{Q}_p \to \mathbb{C}^\times$ of
conductor $0$, sending $x \in \mathbb{Q}_p$ with $x - a/p^n \in \mathbb{Z}_p$ to
$\exp(2\pi i a / p^n)$. -/
noncomputable def padicStdAddChar (p : ℕ) [Fact p.Prime] : AddChar ℚ_[p] ℂ where
  toFun x :=
    let a : ℤ := Classical.choose (exists_int_div_pow_norm_sub_le_one x)
    let n : ℕ := Classical.choose (Classical.choose_spec (exists_int_div_pow_norm_sub_le_one x))
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) / (p : ℝ) ^ n))
  map_zero_eq_one' := by
    dsimp only
    let h0 := exists_int_div_pow_norm_sub_le_one (0 : ℚ_[p])
    let a : ℤ := Classical.choose h0; let n : ℕ := Classical.choose (Classical.choose_spec h0)
    have h : ‖(0 : ℚ_[p]) - (a : ℚ_[p]) / (p : ℚ_[p]) ^ n‖ ≤ 1 :=
      Classical.choose_spec (Classical.choose_spec h0)
    change Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) / (p : ℝ) ^ n)) = 1
    rw [exp_eq_of_norm_div_pow_sub_le_one (a₂ := 0) (n₂ := 0) (by simpa [norm_neg] using h)]; simp
  map_add_eq_mul' x y := by
    dsimp only
    let hx0 := exists_int_div_pow_norm_sub_le_one x
    let ax : ℤ := Classical.choose hx0; let nx : ℕ := Classical.choose (Classical.choose_spec hx0)
    have hx : ‖x - (ax : ℚ_[p]) / (p : ℚ_[p]) ^ nx‖ ≤ 1 :=
      Classical.choose_spec (Classical.choose_spec hx0)
    let hy0 := exists_int_div_pow_norm_sub_le_one y
    let ay : ℤ := Classical.choose hy0; let ny : ℕ := Classical.choose (Classical.choose_spec hy0)
    have hy : ‖y - (ay : ℚ_[p]) / (p : ℚ_[p]) ^ ny‖ ≤ 1 :=
      Classical.choose_spec (Classical.choose_spec hy0)
    let hz0 := exists_int_div_pow_norm_sub_le_one (x + y)
    let az : ℤ := Classical.choose hz0; let nz : ℕ := Classical.choose (Classical.choose_spec hz0)
    have hz : ‖(x + y) - (az : ℚ_[p]) / (p : ℚ_[p]) ^ nz‖ ≤ 1 :=
      Classical.choose_spec (Classical.choose_spec hz0)
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hpR0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    set a_sum : ℤ := ax * (p : ℤ) ^ ny + ay * (p : ℤ) ^ nx
    have hdiff : ‖(az : ℚ_[p]) / (p : ℚ_[p]) ^ nz -
        (a_sum : ℚ_[p]) / (p : ℚ_[p]) ^ (nx + ny)‖ ≤ 1 := by
      have hsq : (a_sum : ℚ_[p]) / (p : ℚ_[p]) ^ (nx + ny) =
          (ax : ℚ_[p]) / (p : ℚ_[p]) ^ nx + (ay : ℚ_[p]) / (p : ℚ_[p]) ^ ny := by
        dsimp only [a_sum]; push_cast; rw [pow_add]
        field_simp [pow_ne_zero nx hp0, pow_ne_zero ny hp0]
      rw [hsq, show (az : ℚ_[p]) / (p : ℚ_[p]) ^ nz -
          ((ax : ℚ_[p]) / (p : ℚ_[p]) ^ nx + (ay : ℚ_[p]) / (p : ℚ_[p]) ^ ny) =
          (x - (ax : ℚ_[p]) / (p : ℚ_[p]) ^ nx) + ((y - (ay : ℚ_[p]) / (p : ℚ_[p]) ^ ny) +
            (-((x + y) - (az : ℚ_[p]) / (p : ℚ_[p]) ^ nz))) by ring]
      exact (Padic.nonarchimedean _ _).trans (max_le hx
        ((Padic.nonarchimedean _ _).trans (max_le hy (by rwa [norm_neg]))))
    change Complex.exp (2 * Real.pi * Complex.I * ((az : ℝ) / (p : ℝ) ^ nz)) =
      Complex.exp (2 * Real.pi * Complex.I * ((ax : ℝ) / (p : ℝ) ^ nx)) *
        Complex.exp (2 * Real.pi * Complex.I * ((ay : ℝ) / (p : ℝ) ^ ny))
    rw [exp_eq_of_norm_div_pow_sub_le_one hdiff, ← Complex.exp_add]; congr 1
    have hsc : ((((a_sum : ℝ) / (p : ℝ) ^ (nx + ny)) : ℝ) : ℂ) =
        (((ax : ℝ) / (p : ℝ) ^ nx : ℝ) : ℂ) + (((ay : ℝ) / (p : ℝ) ^ ny : ℝ) : ℂ) := by
      exact_mod_cast (show ((a_sum : ℝ) / (p : ℝ) ^ (nx + ny)) =
          (ax : ℝ) / (p : ℝ) ^ nx + (ay : ℝ) / (p : ℝ) ^ ny by
        dsimp only [a_sum]; push_cast; rw [pow_add]
        field_simp [pow_ne_zero nx hpR0, pow_ne_zero ny hpR0])
    push_cast at hsc ⊢; rw [hsc]; ring

/-- Characterization of `padicStdAddChar p` via any approximation $x - a/p^n \in \mathbb{Z}_p$. -/
theorem padicStdAddChar_eq_exp_of_norm_sub_le_one {p : ℕ} [Fact p.Prime]
    {x : ℚ_[p]} {a : ℤ} {n : ℕ} (h : ‖x - (a : ℚ_[p]) / (p : ℚ_[p]) ^ n‖ ≤ 1) :
    padicStdAddChar p x = Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) / (p : ℝ) ^ n)) := by
  let hx0 := exists_int_div_pow_norm_sub_le_one x
  let ax : ℤ := Classical.choose hx0; let nx : ℕ := Classical.choose (Classical.choose_spec hx0)
  have hx : ‖x - (ax : ℚ_[p]) / (p : ℚ_[p]) ^ nx‖ ≤ 1 :=
    Classical.choose_spec (Classical.choose_spec hx0)
  change Complex.exp (2 * Real.pi * Complex.I * ((ax : ℝ) / (p : ℝ) ^ nx)) = _
  refine exp_eq_of_norm_div_pow_sub_le_one ?_
  rw [show (ax : ℚ_[p]) / (p : ℚ_[p]) ^ nx - (a : ℚ_[p]) / (p : ℚ_[p]) ^ n =
      (x - (a : ℚ_[p]) / (p : ℚ_[p]) ^ n) + (-(x - (ax : ℚ_[p]) / (p : ℚ_[p]) ^ nx)) by ring]
  exact (Padic.nonarchimedean _ _).trans (max_le h (by rwa [norm_neg]))

/-- `padicStdAddChar p` is trivial on the ring of $p$-adic integers ($\|x\| \le 1$). -/
theorem padicStdAddChar_eq_one_of_norm_le_one {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    padicStdAddChar p x = 1 := by
  rw [padicStdAddChar_eq_exp_of_norm_sub_le_one (a := 0) (n := 0) (by simpa using hx)]; simp

private lemma padicStdAddChar_inv_p_ne_one (p : ℕ) [Fact p.Prime] :
    padicStdAddChar p (p : ℚ_[p])⁻¹ ≠ 1 := by
  rw [padicStdAddChar_eq_exp_of_norm_sub_le_one (a := 1) (n := 1) (by simp [one_div])]
  intro hexp; rcases Complex.exp_eq_one_iff.mp hexp with ⟨k, hk⟩
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hk' : ((1 : ℝ) / (p : ℝ) : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2pi; push_cast at hk ⊢; linear_combination hk
  have hkr : (1 : ℝ) / (p : ℝ) = (k : ℝ) := by exact_mod_cast hk'
  have h1eq : (1 : ℤ) = k * (p : ℤ) := by
    exact_mod_cast ((div_eq_iff (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).mp hkr)
  have hdvd : (p : ℤ) ∣ 1 := ⟨k, by linarith⟩
  exact not_lt_of_ge (Int.ofNat_le.mp (Int.le_of_dvd one_pos hdvd)) (Fact.out : p.Prime).one_lt

/-- The canonical $p$-adic additive character `padicStdAddChar p` is smooth, unitary, and
nontrivial. -/
theorem isSmoothUnitaryAddChar_padicStdAddChar (p : ℕ) [Fact p.Prime] :
    IsSmoothUnitaryAddChar (padicStdAddChar p) := by
  rw [isSmoothUnitaryAddChar_iff]
  refine ⟨continuous_iff_continuousAt.mpr fun x ↦ ?_, fun x ↦ ?_,
    ⟨(p : ℚ_[p])⁻¹, padicStdAddChar_inv_p_ne_one p⟩⟩
  · have hev : padicStdAddChar p =ᶠ[𝓝 x] fun _ ↦ padicStdAddChar p x := by
      filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      rw [show y = x + (y - x) by abel, AddChar.map_add_eq_mul,
        padicStdAddChar_eq_one_of_norm_le_one hy, mul_one]
    exact continuousAt_const.congr hev.symm
  · obtain ⟨a, n, h⟩ := exists_int_div_pow_norm_sub_le_one x
    rw [padicStdAddChar_eq_exp_of_norm_sub_le_one h,
      show 2 * Real.pi * Complex.I * ((a : ℝ) / (p : ℝ) ^ n) =
        ((2 * Real.pi * ((a : ℝ) / (p : ℝ) ^ n) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _

/-- Because `padicStdAddChar p` has conductor $0$, `localAddHaar ℚ_[p]` is self-dual for
`padicStdAddChar p`. -/
theorem isSelfDualAddHaar_localAddHaar_padicStdAddChar (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] :
    IsSelfDualAddHaar (padicStdAddChar p) (localAddHaar ℚ_[p]) := by
  obtain ⟨ν, hν⟩ := exists_isSelfDualAddHaar (isSmoothUnitaryAddChar_padicStdAddChar p)
  have _ : ν.IsAddHaarMeasure := hν.1
  have hc_triv : ∀ x ∈ valuationBall ℚ_[p] 0, padicStdAddChar p x = 1 := fun x hx ↦ by
    rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_zero, zpow_zero] at hx
    have h1 : (normalizedAbsoluteValue ℚ_[p] x : ℝ≥0) ≤ 1 := by exact_mod_cast hx
    rw [Padic.normalizedAbsoluteValue_eq_nnnorm p x] at h1
    exact padicStdAddChar_eq_one_of_norm_le_one (by exact_mod_cast h1)
  have hc_nontriv : ∃ x₀ ∈ valuationBall ℚ_[p] (0 - 1), padicStdAddChar p x₀ ≠ 1 := by
    refine ⟨(p : ℚ_[p])⁻¹, ?_, padicStdAddChar_inv_p_ne_one p⟩
    rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, zero_sub, neg_neg, zpow_one,
      Padic.natCard_residueField, map_inv₀, normalizedAbsoluteValue_apply_ne_zero (p : ℚ_[p])
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
      Padic.natCard_residueField, Padic.toAdd_normalizedValuation_eq_valuation, Units.val_mk0,
      Padic.valuation_p, zpow_neg_one, inv_inv]
  have hreal0 := measureReal_valuationBall_of_isSelfDualAddHaar hc_triv hc_nontriv hν 0
  rw [zpow_zero, Real.sqrt_one, neg_zero, zpow_zero, mul_one, valuationBall_zero] at hreal0
  have hlt : ν (𝒪[ℚ_[p]] : Set ℚ_[p]) ≠ ∞ :=
    (IsNonarchimedeanLocalField.isCompact_closedBall ℚ_[p] 1).measure_lt_top.ne
  have hν_O : ν (𝒪[ℚ_[p]] : Set ℚ_[p]) = 1 := by
    rw [← ENNReal.ofReal_toReal hlt, ← Measure.real, hreal0, ENNReal.ofReal_one]
  rwa [eq_localAddHaar_of_measure_integer_eq_one ℚ_[p] ν hν_O] at hν

/-- **Concrete joint non-vacuity witness on $\mathbb{Q}_2$:** all hypotheses of the nonarchimedean
logarithmic Fourier distribution theorem are jointly inhabited on $\mathbb{Q}_2$ by
$\psi = \psi_2$, $\nu = \mu_{\mathbb{Q}_2}$, and $f = \mathbf{1}_{\mathbb{Z}_2^\times}$. -/
theorem exists_prop_B_4_3_1_witness_padic_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]; have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    let _ : MeasurableSpace ℚ_[2]ˣ := borel ℚ_[2]ˣ; have _ : BorelSpace ℚ_[2]ˣ := ⟨rfl⟩
    ∃ (ψ : AddChar ℚ_[2] ℂ) (ν : Measure ℚ_[2]) (f : ℚ_[2] → ℂ),
      IsSmoothUnitaryAddChar ψ ∧ IsSelfDualAddHaar ψ ν ∧ f ∈ puncturedLocalSchwartz ℚ_[2] ∧
      localLogNormQuot ℚ_[2] (2 : ℚ_[2]) = -1 ∧ localLogFourierPairing ψ ν f = -1 ∧
      localLogFourierPairing ψ ν f = - ∫ g : ℚ_[2]ˣ, f g ∂(localMulHaar ℚ_[2]) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]; have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  let _ : MeasurableSpace ℚ_[2]ˣ := borel ℚ_[2]ˣ; have _ : BorelSpace ℚ_[2]ˣ := ⟨rfl⟩
  let f : ℚ_[2] → ℂ := (valuationSphere ℚ_[2] 0).indicator fun _ ↦ 1
  have hf_loc : f ∈ localSchwartz ℚ_[2] := by
    rw [show f = (Units.val '' (unitFiltration ℚ_[2] 0 : Set ℚ_[2]ˣ)).indicator fun _ ↦ 1 by
      rw [image_unitFiltration_zero_eq_valuationSphere_zero]]
    exact localSchwartz_indicator_isCompact_isOpen
      ((isCompact_unitFiltration 0).image Units.continuous_val)
      ((IsOpenUnits.isOpenEmbedding_unitsVal (M := ℚ_[2])).isOpenMap _ (isOpen_unitFiltration 0)) 1
  have hψ := isSmoothUnitaryAddChar_padicStdAddChar 2
  have hν := isSelfDualAddHaar_localAddHaar_padicStdAddChar 2
  have hf_p : f ∈ puncturedLocalSchwartz ℚ_[2] := by
    rw [mem_puncturedLocalSchwartz_iff_apply_zero hf_loc]
    exact Set.indicator_of_notMem (zero_notMem_valuationSphere 0) _
  exact ⟨padicStdAddChar 2, localAddHaar ℚ_[2], f, hψ, hν, hf_p, localLogNormQuot_padic_p 2,
    localLogFourierPairing_indicator_valuationSphere_zero hψ hν,
    localLogFourierPairing_of_mem_puncturedLocalSchwartz_localMulHaar hψ hν hf_p⟩

/-- **Concrete equivariance non-vacuity witness on $\mathbb{Q}_2$:** for $\psi = \psi_2$,
$\nu = \mu_{\mathbb{Q}_2}$, $f = \mathbf{1}_{\mathbb{Z}_2}$ (so $f(0) = 1$), and $g = 2$,
`localLogFourierPairing ψ ν (localMulAction g f) = localLogFourierPairing ψ ν f + 1`. -/
theorem exists_prop_B_4_3_1_equivariance_witness_padic_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]; have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    ∃ (ψ : AddChar ℚ_[2] ℂ) (ν : Measure ℚ_[2]) (f : ℚ_[2] → ℂ) (g : ℚ_[2]ˣ),
      IsSmoothUnitaryAddChar ψ ∧ IsSelfDualAddHaar ψ ν ∧ f ∈ localSchwartz ℚ_[2] ∧
      (g : ℚ_[2]) = 2 ∧ f 0 = 1 ∧
      localLogFourierPairing ψ ν (localMulAction g f) = localLogFourierPairing ψ ν f + 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]; have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  let f : ℚ_[2] → ℂ := (𝒪[ℚ_[2]] : Set ℚ_[2]).indicator fun _ ↦ 1
  let g : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
  have hf : f ∈ localSchwartz ℚ_[2] := localSchwartz_indicator_isCompact_isOpen
    (IsNonarchimedeanLocalField.isCompact_closedBall ℚ_[2] 1) Valuation.isOpen_integer 1
  have hf0 : f 0 = 1 := Set.indicator_of_mem (zero_mem _) _
  have hψ := isSmoothUnitaryAddChar_padicStdAddChar 2
  have hν := isSelfDualAddHaar_localAddHaar_padicStdAddChar 2
  have hpair := localLogFourierPairing_localMulAction hν hf g
  rw [show (g : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by dsimp [g],
    localLogNormQuot_padic_p 2, hf0] at hpair
  exact ⟨padicStdAddChar 2, localAddHaar ℚ_[2], f, g, hψ, hν, hf, rfl, hf0, by
    rw [hpair]; ring⟩

end PadicWitnesses

end HeckeAnalytic
