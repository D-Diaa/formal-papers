module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_4.DiscriminantFactor
public import PaperLib.NumberTheory.LocalField.LocalFourier
public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.NumberTheory.LocalField.Different.Trace
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Exponent
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Discriminant
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.InertiaDegree
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex

/-!
# Non-Archimedean Local Tamagawa Measures and Standard Additive Characters

For a number field `F` and each non-Archimedean place `v : HeightOneSpectrum (𝓞 F)`, this module
defines the local different exponent `d_v`, the local discriminant absolute value `|D_v|_v`, the
standard smooth unitary additive character `ψ_v`, the self-dual local additive Tamagawa measure
`ν_v`, and the local multiplicative Tamagawa measure `μ_v`. It establishes local Fourier
inversion, Plancherel isometry, and the explicit local Fourier transform of `1_{𝒪_v}`
(Remark A.3.4.2), together with its exact unramified characterization and cofinite-place stability.

## Main declarations

- `AdelicAnalysis.localDifferentExp`, `AdelicAnalysis.localDifferentExp_eq_differentExponent`,
  `AdelicAnalysis.localDiscrAbs`, `AdelicAnalysis.localDiscrAbs_eq_inv_localDiscrFactor`,
  `AdelicAnalysis.localDiscrAbs_eq_p_pow`,
  `AdelicAnalysis.localDifferentExp_eq_zero_iff_unramified`,
  `AdelicAnalysis.localDifferentExp_eq_zero_iff_ramificationIdx_eq_one`.
- `AdelicAnalysis.ratFiniteAddChar`, `AdelicAnalysis.finiteAddChar`,
  `AdelicAnalysis.finiteAddChar_isSmoothUnitary`,
  `AdelicAnalysis.finiteAddChar_trivial_on_invDifferent`,
  `AdelicAnalysis.finiteAddChar_nontrivial_on_pred_invDifferent`.
- `AdelicAnalysis.finiteAddTamagawa`, `AdelicAnalysis.finiteAddTamagawa_integer`,
  `AdelicAnalysis.finiteAddTamagawa_adicCompletionIntegers`,
  `AdelicAnalysis.isAddHaarMeasure_finiteAddTamagawa`, `AdelicAnalysis.finiteMulTamagawa`,
  `AdelicAnalysis.isHaarMeasure_finiteMulTamagawa`,
  `AdelicAnalysis.finiteAddTamagawa_image_eq_mul_finiteMulTamagawa`.
- `AdelicAnalysis.finiteFourierTransform`,
  `AdelicAnalysis.finiteFourierTransform_mem_localSchwartz`,
  `AdelicAnalysis.finiteFourierTransform_inversion`,
  `AdelicAnalysis.finiteFourierTransform_plancherel`.
- `AdelicAnalysis.finiteFourierTransform_indicator_integer`,
  `AdelicAnalysis.finiteFourierTransform_indicator_integer_p_pow`,
  `AdelicAnalysis.finiteFourierTransform_indicator_integer_eq_self_iff`,
  `AdelicAnalysis.finiteFourierTransform_indicator_integer_eq_self_iff_unramified`,
  `AdelicAnalysis.eventually_finiteFourierTransform_indicator_integer_eq_self`.

## Source correspondence

- Non-Archimedean local additive characters, local Tamagawa measures, self-duality, and the
  Fourier transform of `1_{𝒪_v}` (Definition A.3.4.1, Remark A.3.4.2).
-/

public section

noncomputable section

open Filter IsDedekindDomain MeasureTheory Measure NumberField Set Topology ValuativeRel
open scoped AdicCompletionExtension ENNReal FourierTransform NNReal NumberField Pointwise Real
  WithZero

namespace AdelicAnalysis

section NonArchimedean

variable {F : Type*} [Field F] [NumberField F]

/-! #### Local different exponent and local discriminant absolute value -/

/-- The local different exponent `d_v = v(𝔡_{F/ℚ})` at a finite place `v` of `F`. -/
def localDifferentExp (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))

/-- The local different exponent `localDifferentExp v` equals the local field different exponent
`TauCeti.differentExponent (v₀.adicCompletion ℚ) (v.adicCompletion F)`. -/
theorem localDifferentExp_eq_differentExponent (v : HeightOneSpectrum (𝓞 F)) :
    localDifferentExp v =
      TauCeti.differentExponent ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion F) := by
  let v₀ := v.under (𝓞 ℚ)
  rw [HeightOneSpectrum.differentExponent_adicCompletion_eq_multiplicity_differentIdeal v₀ v,
    HeightOneSpectrum.multiplicity_differentIdeal_adicCompletionIntegers (K := ℚ) (L := F) v₀ v,
    TauCeti.differentIdeal_ringOfIntegers_rat_eq_int, localDifferentExp]

/-- The local discriminant absolute value `|D_v|_v = q_v^{-d_v} = (N(v)^{d_v})⁻¹`. -/
def localDiscrAbs (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
  ((Ideal.absNorm v.asIdeal : ℝ) ^ (localDifferentExp v))⁻¹

/-- `localDiscrAbs v` is the reciprocal of `localDiscrFactor v`. -/
theorem localDiscrAbs_eq_inv_localDiscrFactor (v : HeightOneSpectrum (𝓞 F)) :
    localDiscrAbs v = (localDiscrFactor v : ℝ)⁻¹ := by
  rw [localDiscrAbs, localDiscrFactor_def, localDifferentExp, Nat.cast_pow]

/-- `localDiscrAbs v` is strictly positive. -/
theorem localDiscrAbs_pos (v : HeightOneSpectrum (𝓞 F)) : 0 < localDiscrAbs v :=
  inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (zero_lt_one.trans
    (HeightOneSpectrum.one_lt_absNorm v))) _)

/-- `localDiscrAbs v` equals `p^{-δ}` where `p` is the rational prime below `v` and
`δ = TauCeti.discriminantExponent (v₀.adicCompletion ℚ) (v.adicCompletion F)`. -/
theorem localDiscrAbs_eq_p_pow (v : HeightOneSpectrum (𝓞 F)) :
    localDiscrAbs v =
      (Rat.HeightOneSpectrum.natGenerator (v.under (𝓞 ℚ)) : ℝ) ^
        (-(TauCeti.discriminantExponent ((v.under (𝓞 ℚ)).adicCompletion ℚ)
          (v.adicCompletion F) : ℤ)) := by
  let v₀ := v.under (𝓞 ℚ)
  have hcard :
      Ideal.absNorm v.asIdeal =
        Rat.HeightOneSpectrum.natGenerator v₀ ^ v.asIdeal.inertiaDeg (𝓞 ℚ) := by
    rw [← HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm (K := F) v,
      HeightOneSpectrum.natCard_residueField_adicCompletion_eq_pow_inertiaDeg
        (K := ℚ) (L := F) v₀ v,
      HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm (K := ℚ) v₀,
      Rat.HeightOneSpectrum.absNorm_asIdeal]
  have hδ :
      TauCeti.discriminantExponent (v₀.adicCompletion ℚ) (v.adicCompletion F) =
        v.asIdeal.inertiaDeg (𝓞 ℚ) * localDifferentExp v := by
    rw [HeightOneSpectrum.discriminantExponent_adicCompletion (K := ℚ) (L := F) v₀ v,
      TauCeti.differentIdeal_ringOfIntegers_rat_eq_int, localDifferentExp]
  rw [localDiscrAbs, hcard, hδ, zpow_neg, zpow_natCast]
  push_cast
  rw [← pow_mul]

/-- The local different exponent at `v` vanishes if and only if the completed extension
`F_v / ℚ_{v₀}` is unramified. -/
theorem localDifferentExp_eq_zero_iff_unramified (v : HeightOneSpectrum (𝓞 F)) :
    localDifferentExp v = 0 ↔
      TauCeti.IsUnramified ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion F) := by
  rw [localDifferentExp_eq_differentExponent v, TauCeti.differentExponent_eq_zero_iff]

/-- The local different exponent at `v` vanishes if and only if `v` has ramification index `1`
over `ℤ`. -/
theorem localDifferentExp_eq_zero_iff_ramificationIdx_eq_one (v : HeightOneSpectrum (𝓞 F)) :
    localDifferentExp v = 0 ↔ v.asIdeal.ramificationIdx ℤ = 1 := by
  let v₀ := v.under (𝓞 ℚ)
  rw [localDifferentExp_eq_zero_iff_unramified v,
    TauCeti.isUnramified_iff_ramificationIndex_eq_one,
    HeightOneSpectrum.ramificationIndex_adicCompletion (K := ℚ) (L := F) v₀ v,
    Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]

/-! #### Standard local additive character on `ℚ_p` and `F_v` -/

private lemma valued_algebraMap_rat (v₀ : HeightOneSpectrum (𝓞 ℚ)) (q : ℚ) :
    Valued.v (algebraMap ℚ (v₀.adicCompletion ℚ) q) = v₀.valuation ℚ q := by
  let c : ℚ →+* v₀.adicCompletion ℚ :=
    { toFun := fun x : ℚ ↦
        HeightOneSpectrum.adicCompletion.ofCompletion
          (((WithVal.equiv (v₀.valuation ℚ)).symm x : WithVal (v₀.valuation ℚ)) :
            (v₀.valuation ℚ).Completion)
      map_one' := by apply HeightOneSpectrum.adicCompletion.ext; simp
      map_mul' _ _ := by
        apply HeightOneSpectrum.adicCompletion.ext; simp [UniformSpace.Completion.coe_mul]
      map_zero' := by apply HeightOneSpectrum.adicCompletion.ext; simp
      map_add' _ _ := by
        apply HeightOneSpectrum.adicCompletion.ext; simp [UniformSpace.Completion.coe_add] }
  have h1 : algebraMap ℚ (v₀.adicCompletion ℚ) q = (q : v₀.adicCompletion ℚ) :=
    map_ratCast (algebraMap ℚ (v₀.adicCompletion ℚ)) q
  have h2 : c q = (q : v₀.adicCompletion ℚ) := map_ratCast c q
  have hc : c q = HeightOneSpectrum.adicCompletion.ofCompletion
      (((WithVal.equiv (v₀.valuation ℚ)).symm q : WithVal (v₀.valuation ℚ)) :
        (v₀.valuation ℚ).Completion) := rfl
  rw [h1, ← h2, hc, HeightOneSpectrum.adicCompletion.valued_ofCompletion_apply,
    Valued.valuedCompletion_apply]
  rfl

private lemma div_pow_eq_mul_pow_div_pow {p : ℕ} (hp : (p : ℚ) ≠ 0) (a : ℤ) {k K : ℕ}
    (hk : k ≤ K) :
    (a : ℚ) / (p : ℚ) ^ k = ((a * (p : ℤ) ^ (K - k) : ℤ) : ℚ) / (p : ℚ) ^ K := by
  push_cast
  rw [show (p : ℚ) ^ K = (p : ℚ) ^ k * (p : ℚ) ^ (K - k) from by
    rw [← pow_add, Nat.add_sub_of_le hk],
    mul_div_mul_right _ _ (pow_ne_zero _ hp)]

private lemma rat_exists_principal_part (v₀ : HeightOneSpectrum (𝓞 ℚ)) (x : v₀.adicCompletion ℚ) :
    ∃ (a : ℤ) (k : ℕ),
      x - algebraMap ℚ (v₀.adicCompletion ℚ)
          ((a : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ k)
        ∈ 𝒪[v₀.adicCompletion ℚ] := by
  let p : ℕ := Rat.HeightOneSpectrum.natGenerator v₀
  have hp : p.Prime := Rat.HeightOneSpectrum.prime_natGenerator v₀
  have hopen : IsOpen (x +ᵥ (𝒪[v₀.adicCompletion ℚ] : Set (v₀.adicCompletion ℚ))) :=
    (Valuation.isOpen_integer (R := v₀.adicCompletion ℚ)).vadd x
  obtain ⟨y, ⟨z, hz, hxz⟩, q, hq⟩ :=
    (v₀.denseRange_algebraMap ℚ).inter_open_nonempty _ hopen ⟨x, 0, zero_mem _, by simp⟩
  have hxq : x - algebraMap ℚ (v₀.adicCompletion ℚ) q ∈ 𝒪[v₀.adicCompletion ℚ] := by
    have h1 : x + z = algebraMap ℚ (v₀.adicCompletion ℚ) q := by
      simpa [vadd_eq_add] using hxz.trans hq.symm
    rw [show x - algebraMap ℚ (v₀.adicCompletion ℚ) q = -z by linear_combination h1]
    exact neg_mem hz
  let k : ℕ := q.den.factorization p
  let m : ℕ := q.den / p ^ k
  have hqden_eq : q.den = p ^ k * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd q.den p)).symm
  have hm_ne : m ≠ 0 := fun hm0 ↦ q.den_nz (by rw [hm0, mul_zero] at hqden_eq; exact hqden_eq)
  have hnot_dvd : ¬ p ∣ m := fun hpm ↦ by
    have h1 : p ^ (k + 1) ∣ q.den := by
      rw [hqden_eq, pow_succ]; exact mul_dvd_mul_left (p ^ k) hpm
    have h2 := (hp.pow_dvd_iff_le_factorization q.den_nz).mp h1
    omega
  obtain ⟨u, v, huv⟩ : IsCoprime ((p : ℤ) ^ k) (m : ℤ) := by
    simpa [Int.isCoprime_iff_nat_coprime, Int.natAbs_pow] using
      Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hnot_dvd)
  let nq : ℤ := q.num
  let a : ℤ := nq * v
  have hq_diff : q - (a : ℚ) / (p : ℚ) ^ k = (nq * u : ℤ) / (m : ℚ) := by
    have hpk0 : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
    have hq_eq : q = (nq : ℚ) / ((p : ℚ) ^ k * (m : ℚ)) :=
      (Rat.num_div_den q).symm.trans (by rw [hqden_eq, Nat.cast_mul, Nat.cast_pow])
    have huv_q : (u : ℚ) * (p : ℚ) ^ k + (v : ℚ) * (m : ℚ) = 1 := by exact_mod_cast huv
    rw [hq_eq]; dsimp only [a]; push_cast; field_simp [hpk0, hm0]
    linear_combination -(nq : ℚ) * huv_q
  have hdiff_mem :
      algebraMap ℚ (v₀.adicCompletion ℚ) (q - (a : ℚ) / (p : ℚ) ^ k) ∈
        𝒪[v₀.adicCompletion ℚ] := by
    rw [hq_diff, HeightOneSpectrum.integer_eq_adicCompletionIntegers,
      ValuationSubring.mem_toSubring, HeightOneSpectrum.mem_adicCompletionIntegers,
      valued_algebraMap_rat, map_div₀]
    have hnum_le : v₀.valuation ℚ ((nq * u : ℤ) : ℚ) ≤ 1 := by
      rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ), v₀.valuation_of_algebraMap]
      exact v₀.intValuation_le_one _
    have hden_eq : v₀.valuation ℚ (m : ℚ) = 1 := by
      rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), v₀.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_eq_one_iff,
        Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd,
        Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact hnot_dvd
    rw [hden_eq, div_one]; exact hnum_le
  refine ⟨a, k, ?_⟩
  rw [show x - algebraMap ℚ (v₀.adicCompletion ℚ) ((a : ℚ) / (p : ℚ) ^ k) =
      (x - algebraMap ℚ (v₀.adicCompletion ℚ) q) +
        algebraMap ℚ (v₀.adicCompletion ℚ) (q - (a : ℚ) / (p : ℚ) ^ k) by
    rw [map_sub]; ring]
  exact add_mem hxq hdiff_mem

private lemma rat_principal_part_unique_mod_int (v₀ : HeightOneSpectrum (𝓞 ℚ))
    {a₁ a₂ : ℤ} {k₁ k₂ : ℕ}
    (h : algebraMap ℚ (v₀.adicCompletion ℚ)
        ((a₁ : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ k₁ -
          (a₂ : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ k₂) ∈
        𝒪[v₀.adicCompletion ℚ]) :
    ∃ n : ℤ,
      (a₁ : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ k₁ -
        (a₂ : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ k₂ = n := by
  let p : ℕ := Rat.HeightOneSpectrum.natGenerator v₀
  have hp_q : (p : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.prime_natGenerator v₀).ne_zero
  let K : ℕ := max k₁ k₂
  let N : ℤ := a₁ * (p : ℤ) ^ (K - k₁) - a₂ * (p : ℤ) ^ (K - k₂)
  have hN_eq :
      (a₁ : ℚ) / (p : ℚ) ^ k₁ - (a₂ : ℚ) / (p : ℚ) ^ k₂ = (N : ℚ) / (p : ℚ) ^ K := by
    rw [div_pow_eq_mul_pow_div_pow hp_q a₁ (le_max_left k₁ k₂),
      div_pow_eq_mul_pow_div_pow hp_q a₂ (le_max_right k₁ k₂), ← sub_div]
    push_cast [N]; rfl
  rw [hN_eq, HeightOneSpectrum.integer_eq_adicCompletionIntegers,
    ValuationSubring.mem_toSubring, HeightOneSpectrum.mem_adicCompletionIntegers,
    valued_algebraMap_rat, map_div₀, map_pow,
    Rat.HeightOneSpectrum.valuation_natGenerator v₀] at h
  have hval_le : v₀.valuation ℚ (N : ℚ) ≤ WithZero.exp (-(K : ℤ)) := by
    have hpow : (WithZero.exp (-1 : ℤ)) ^ K = WithZero.exp (-(K : ℤ)) := by
      rw [← WithZero.exp_nsmul]; simp
    rw [hpow] at h
    have hmul := mul_le_mul_of_nonneg_right h
      (bot_le : (0 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-(K : ℤ)))
    rwa [div_mul_cancel₀ _ WithZero.exp_ne_zero, one_mul] at hmul
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ), v₀.valuation_of_algebraMap,
    Rat.HeightOneSpectrum.intValuation_intCast_le_exp_neg_iff] at hval_le
  obtain ⟨n, hn⟩ := hval_le
  refine ⟨n, ?_⟩
  rw [hN_eq, hn]; push_cast; rw [mul_div_cancel_left₀ _ (pow_ne_zero K hp_q)]

private lemma fourierChar_int_eq_one (n : ℤ) : Real.fourierChar (n : ℝ) = 1 := by
  apply Subtype.ext
  rw [Real.fourierChar_apply, Circle.coe_one,
    show (↑(2 * π * (n : ℝ)) : ℂ) * Complex.I = (n : ℂ) * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

private lemma fourierChar_eq_of_sub_int {r₁ r₂ : ℝ} {n : ℤ} (h : r₁ - r₂ = n) :
    Real.fourierChar r₁ = Real.fourierChar r₂ := by
  rw [show r₁ = r₂ + n by linarith, AddChar.map_add_eq_mul, fourierChar_int_eq_one, mul_one]

/-- The standard additive character `ψ_{v₀} : ℚ_p → ℂ` at a finite place `v₀` of `ℚ`, sending
`x = r + z` (with `r ∈ ℤ[1/p]` and `z ∈ ℤ_p`) to `exp(2πi r)`. -/
def ratFiniteAddChar (v₀ : HeightOneSpectrum (𝓞 ℚ)) : AddChar (v₀.adicCompletion ℚ) ℂ where
  toFun x :=
    let h := rat_exists_principal_part v₀ x
    (Real.fourierChar (((h.choose : ℚ) /
      (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ h.choose_spec.choose : ℚ) : ℝ) : ℂ)
  map_zero_eq_one' := by
    dsimp only
    have h0 := rat_exists_principal_part v₀ 0
    have hmem :
        algebraMap ℚ (v₀.adicCompletion ℚ)
            ((h0.choose : ℚ) /
              (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ h0.choose_spec.choose -
            ((0 : ℤ) : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ 0) ∈
          𝒪[v₀.adicCompletion ℚ] := by
      simpa using neg_mem h0.choose_spec.choose_spec
    obtain ⟨n, hn⟩ := rat_principal_part_unique_mod_int v₀ hmem
    have hreal :
        (((h0.choose : ℚ) /
          (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ h0.choose_spec.choose : ℚ) : ℝ) - 0 =
          (n : ℝ) := by
      simpa using congrArg (fun q : ℚ ↦ (q : ℝ)) hn
    rw [congrArg Subtype.val (fourierChar_eq_of_sub_int hreal), AddChar.map_zero_eq_one,
      Circle.coe_one]
  map_add_eq_mul' x y := by
    dsimp only
    have hx := rat_exists_principal_part v₀ x
    have hy := rat_exists_principal_part v₀ y
    have hxy := rat_exists_principal_part v₀ (x + y)
    let p : ℕ := Rat.HeightOneSpectrum.natGenerator v₀
    let rx : ℚ := (hx.choose : ℚ) / (p : ℚ) ^ hx.choose_spec.choose
    let ry : ℚ := (hy.choose : ℚ) / (p : ℚ) ^ hy.choose_spec.choose
    let rxy : ℚ := (hxy.choose : ℚ) / (p : ℚ) ^ hxy.choose_spec.choose
    let K : ℕ := max hx.choose_spec.choose hy.choose_spec.choose
    let A : ℤ :=
      hx.choose * (p : ℤ) ^ (K - hx.choose_spec.choose) +
        hy.choose * (p : ℤ) ^ (K - hy.choose_spec.choose)
    have hp_q : (p : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.prime_natGenerator v₀).ne_zero
    have hsum : rx + ry = (A : ℚ) / (p : ℚ) ^ K := by
      dsimp only [rx, ry]
      rw [div_pow_eq_mul_pow_div_pow hp_q hx.choose (le_max_left _ _),
        div_pow_eq_mul_pow_div_pow hp_q hy.choose (le_max_right _ _), ← add_div]
      push_cast [A]; rfl
    have hmem :
        algebraMap ℚ (v₀.adicCompletion ℚ) (rxy - (A : ℚ) / (p : ℚ) ^ K) ∈
          𝒪[v₀.adicCompletion ℚ] := by
      rw [show algebraMap ℚ (v₀.adicCompletion ℚ) (rxy - (A : ℚ) / (p : ℚ) ^ K) =
          (x - algebraMap ℚ (v₀.adicCompletion ℚ) rx) +
            (y - algebraMap ℚ (v₀.adicCompletion ℚ) ry) -
            ((x + y) - algebraMap ℚ (v₀.adicCompletion ℚ) rxy) from by
        rw [← hsum, map_sub, map_add]; ring]
      exact sub_mem (add_mem hx.choose_spec.choose_spec hy.choose_spec.choose_spec)
        hxy.choose_spec.choose_spec
    obtain ⟨n, hn⟩ := rat_principal_part_unique_mod_int v₀ hmem
    have hreal : (rxy : ℝ) - ((rx : ℝ) + (ry : ℝ)) = (n : ℝ) := by
      have hq := congrArg (fun q : ℚ ↦ (q : ℝ)) hn
      rw [← hsum] at hq
      simpa only [Rat.cast_sub, Rat.cast_add, Rat.cast_intCast] using hq
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    exact congrArg Subtype.val (fourierChar_eq_of_sub_int hreal)

/-- Evaluation formula for `ratFiniteAddChar v₀` on an explicit `ℤ[1/p]` principal part. -/
theorem ratFiniteAddChar_eq_of_sub_mem (v₀ : HeightOneSpectrum (𝓞 ℚ))
    {x : v₀.adicCompletion ℚ} {a : ℤ} {k : ℕ}
    (hx : x - algebraMap ℚ (v₀.adicCompletion ℚ)
        ((a : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ k) ∈
        𝒪[v₀.adicCompletion ℚ]) :
    ratFiniteAddChar v₀ x =
      (Real.fourierChar (((a : ℚ) /
        (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ k : ℚ) : ℝ) : ℂ) := by
  have h := rat_exists_principal_part v₀ x
  let p : ℕ := Rat.HeightOneSpectrum.natGenerator v₀
  have hmem :
      algebraMap ℚ (v₀.adicCompletion ℚ)
          ((h.choose : ℚ) / (p : ℚ) ^ h.choose_spec.choose - (a : ℚ) / (p : ℚ) ^ k) ∈
        𝒪[v₀.adicCompletion ℚ] := by
    rw [show algebraMap ℚ (v₀.adicCompletion ℚ)
          ((h.choose : ℚ) / (p : ℚ) ^ h.choose_spec.choose - (a : ℚ) / (p : ℚ) ^ k) =
        (x - algebraMap ℚ (v₀.adicCompletion ℚ) ((a : ℚ) / (p : ℚ) ^ k)) -
          (x - algebraMap ℚ (v₀.adicCompletion ℚ)
            ((h.choose : ℚ) / (p : ℚ) ^ h.choose_spec.choose)) from by rw [map_sub]; ring]
    exact sub_mem hx h.choose_spec.choose_spec
  obtain ⟨n, hn⟩ := rat_principal_part_unique_mod_int v₀ hmem
  have hreal :
      (((h.choose : ℚ) / (p : ℚ) ^ h.choose_spec.choose : ℚ) : ℝ) -
        (((a : ℚ) / (p : ℚ) ^ k : ℚ) : ℝ) = (n : ℝ) := by
    simpa using congrArg (fun q : ℚ ↦ (q : ℝ)) hn
  change (Real.fourierChar (((h.choose : ℚ) / (p : ℚ) ^ h.choose_spec.choose : ℚ) : ℝ) : ℂ) = _
  exact congrArg Subtype.val (fourierChar_eq_of_sub_int hreal)

/-- `ratFiniteAddChar v₀` takes values on the unit circle. -/
@[simp]
theorem norm_ratFiniteAddChar (v₀ : HeightOneSpectrum (𝓞 ℚ)) (x : v₀.adicCompletion ℚ) :
    ‖ratFiniteAddChar v₀ x‖ = 1 := by
  obtain ⟨a, k, hx⟩ := rat_exists_principal_part v₀ x
  rw [ratFiniteAddChar_eq_of_sub_mem v₀ hx]; exact Circle.norm_coe _

/-- `ratFiniteAddChar v₀` is trivial on the ring of integers `𝒪[v₀.adicCompletion ℚ]`. -/
theorem ratFiniteAddChar_eq_one_of_mem_integer (v₀ : HeightOneSpectrum (𝓞 ℚ))
    {x : v₀.adicCompletion ℚ} (hx : x ∈ 𝒪[v₀.adicCompletion ℚ]) :
    ratFiniteAddChar v₀ x = 1 := by
  have hx0 : x - algebraMap ℚ (v₀.adicCompletion ℚ)
      (((0 : ℤ) : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ 0) ∈
      𝒪[v₀.adicCompletion ℚ] := by
    simpa using hx
  rw [ratFiniteAddChar_eq_of_sub_mem v₀ hx0]; simp

/-- `ratFiniteAddChar v₀` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ratFiniteAddChar (v₀ : HeightOneSpectrum (𝓞 ℚ)) :
    Continuous (ratFiniteAddChar v₀) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hopen : IsOpen (x +ᵥ (𝒪[v₀.adicCompletion ℚ] : Set (v₀.adicCompletion ℚ))) :=
    (Valuation.isOpen_integer (R := v₀.adicCompletion ℚ)).vadd x
  have hconst : (ratFiniteAddChar v₀ : v₀.adicCompletion ℚ → ℂ) =ᶠ[𝓝 x]
      fun _ ↦ ratFiniteAddChar v₀ x := by
    filter_upwards [hopen.mem_nhds ⟨0, zero_mem _, by simp⟩] with y hy
    rcases hy with ⟨z, hz, rfl⟩
    change ratFiniteAddChar v₀ (x + z) = ratFiniteAddChar v₀ x
    rw [AddChar.map_add_eq_mul, ratFiniteAddChar_eq_one_of_mem_integer v₀ hz, mul_one]
  exact continuousAt_const.congr hconst.symm

/-- `ratFiniteAddChar v₀` is nontrivial on `p⁻¹ 𝒪_{v₀} = valuationBall _ (-1)`. -/
theorem exists_ratFiniteAddChar_ne_one_on_ball_neg_one (v₀ : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ x ∈ TauCeti.valuationBall (v₀.adicCompletion ℚ) (-1), ratFiniteAddChar v₀ x ≠ 1 := by
  let p : ℕ := Rat.HeightOneSpectrum.natGenerator v₀
  have hp : p.Prime := Rat.HeightOneSpectrum.prime_natGenerator v₀
  let x : v₀.adicCompletion ℚ := algebraMap ℚ (v₀.adicCompletion ℚ) ((1 : ℤ) / (p : ℚ) ^ 1)
  refine ⟨x, ?_, ?_⟩
  · rw [TauCeti.mem_valuationBall_iff]; right
    dsimp only [x]
    rw [HeightOneSpectrum.normalizedValuationWithZero_adicCompletion, valued_algebraMap_rat,
      pow_one, Int.cast_one, map_div₀, map_one, Rat.HeightOneSpectrum.valuation_natGenerator v₀,
      one_div, inv_inv]
  · have hsub : x - algebraMap ℚ (v₀.adicCompletion ℚ)
        ((1 : ℤ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ 1) ∈
        𝒪[v₀.adicCompletion ℚ] := by
      change x - x ∈ 𝒪[v₀.adicCompletion ℚ]; rw [sub_self]; exact zero_mem _
    rw [ratFiniteAddChar_eq_of_sub_mem v₀ hsub, pow_one, Int.cast_one]
    intro h1
    rw [Real.fourierChar_apply, Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have hpi : (2 * π : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hr : (p : ℝ)⁻¹ = (n : ℝ) := Complex.ofReal_injective <| by
      apply mul_right_cancel₀ hpi
      push_cast at hn ⊢; linear_combination hn
    have hpos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp.pos)
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    have hn_pos : (0 : ℤ) < n := by exact_mod_cast hr ▸ hpos
    have hn_lt : n < 1 := by exact_mod_cast hr ▸ hlt
    omega

/-- The standard additive character `ψ_v : F_v → ℂ` at a finite place `v` of a number field `F`,
defined as `ψ_{v₀} ∘ Tr_{F_v / ℚ_{v₀}}`. -/
def finiteAddChar (v : HeightOneSpectrum (𝓞 F)) : AddChar (v.adicCompletion F) ℂ :=
  (ratFiniteAddChar (v.under (𝓞 ℚ))).compAddMonoidHom
    (Algebra.trace ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion F)).toAddMonoidHom

private lemma normalizedValuation_algebraMap_uniformizer (v : HeightOneSpectrum (𝓞 F))
    {ϖK : ((v.under (𝓞 ℚ)).adicCompletion ℚ)ˣ}
    (hϖK : TauCeti.normalizedValuation ((v.under (𝓞 ℚ)).adicCompletion ℚ) ϖK = .ofAdd 1) :
    TauCeti.normalizedValuation (v.adicCompletion F)
        (Units.map (algebraMap ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion F) : _ →* _)
          ϖK) =
      .ofAdd (TauCeti.ramificationIndex ((v.under (𝓞 ℚ)).adicCompletion ℚ)
        (v.adicCompletion F) : ℤ) := by
  rw [TauCeti.normalizedValuation_algebraMap, hϖK, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

private lemma unit_zpow_mem_valuationBall {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {u : Kˣ} {a : ℤ}
    (hu : TauCeti.normalizedValuation K u = .ofAdd a) (n : ℤ) :
    ((u ^ n : Kˣ) : K) ∈ TauCeti.valuationBall K (n * a) := by
  rw [TauCeti.mem_valuationBall_iff]; right
  rw [TauCeti.normalizedValuationWithZero_coe, map_zpow, hu, ← ofAdd_zsmul, zsmul_eq_mul,
    ← WithZero.exp_eq_coe_ofAdd]
  simp only [Int.cast_id, le_refl]

private lemma trace_image_valuationBall_neg_different (v : HeightOneSpectrum (𝓞 F)) :
    ∀ x ∈ TauCeti.valuationBall (v.adicCompletion F) (-(localDifferentExp v : ℤ)),
      Algebra.trace ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion F) x ∈
        𝒪[(v.under (𝓞 ℚ)).adicCompletion ℚ] := by
  let v₀ := v.under (𝓞 ℚ)
  let K := v₀.adicCompletion ℚ
  let L := v.adicCompletion F
  let d : ℕ := TauCeti.differentExponent K L
  let e : ℕ := TauCeti.ramificationIndex K L
  have hd : localDifferentExp v = d := localDifferentExp_eq_differentExponent v
  have he_pos : 0 < e := TauCeti.ramificationIndex_pos (K := K) (L := L)
  obtain ⟨ϖK, hϖK⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  have hϖL : TauCeti.normalizedValuation L (Units.map (algebraMap K L : K →* L) ϖK) =
      .ofAdd (e : ℤ) := normalizedValuation_algebraMap_uniformizer v hϖK
  intro x hx; rw [hd] at hx
  let k : ℕ := d; let m : ℕ := k * e - d
  have hke : d ≤ k * e := Nat.le_mul_of_pos_right d he_pos
  have halg_ϖK_pow :
      algebraMap K L ((ϖK ^ k : Kˣ) : K) ∈ TauCeti.valuationBall L ((k * e : ℕ) : ℤ) := by
    simpa [zpow_natCast] using unit_zpow_mem_valuationBall hϖL (k : ℤ)
  have hy_ball : algebraMap K L ((ϖK ^ k : Kˣ) : K) * x ∈ TauCeti.valuationBall L (m : ℤ) := by
    have hmul := TauCeti.mul_mem_valuationBall halg_ϖK_pow hx
    rwa [show ((k * e : ℕ) : ℤ) + -(d : ℤ) = (m : ℤ) by omega] at hmul
  rw [← TauCeti.image_maximalIdeal_pow_eq_valuationBall (K := L) m] at hy_ball
  obtain ⟨y, hy_mem, hy_eq⟩ := hy_ball
  have htr_mem : Algebra.intTrace 𝒪[K] 𝒪[L] y ∈ 𝓂[K] ^ k :=
    TauCeti.intTrace_mem_maximalIdeal_pow_of_mem (K := K) (L := L) hy_mem
      (by change e * k ≤ m + d; rw [mul_comm]; omega)
  have htr_in_ball : ((Algebra.intTrace 𝒪[K] 𝒪[L] y : 𝒪[K]) : K) ∈
      TauCeti.valuationBall K (k : ℤ) := by
    rw [← TauCeti.image_maximalIdeal_pow_eq_valuationBall (K := K) k]
    exact ⟨Algebra.intTrace 𝒪[K] 𝒪[L] y, htr_mem, rfl⟩
  have htr_eq : ((Algebra.intTrace 𝒪[K] 𝒪[L] y : 𝒪[K]) : K) =
      ((ϖK ^ k : Kˣ) : K) * Algebra.trace K L x := by
    have h1 := Algebra.algebraMap_intTrace (A := 𝒪[K]) (B := 𝒪[L]) (K := K) (L := L) y
    change ((Algebra.intTrace 𝒪[K] 𝒪[L] y : 𝒪[K]) : K) = Algebra.trace K L (y : L) at h1
    rw [h1, hy_eq, ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [htr_eq] at htr_in_ball
  have hinv_ball : (((ϖK ^ (-(k : ℤ)) : Kˣ) : K)) ∈ TauCeti.valuationBall K (-(k : ℤ)) := by
    simpa using unit_zpow_mem_valuationBall hϖK (-(k : ℤ))
  have hfinal := TauCeti.mul_mem_valuationBall hinv_ball htr_in_ball
  rw [neg_add_cancel, TauCeti.valuationBall_zero] at hfinal
  rwa [show (((ϖK ^ (-(k : ℤ)) : Kˣ) : K)) * (((ϖK ^ k : Kˣ) : K) * Algebra.trace K L x) =
      Algebra.trace K L x by
    rw [← mul_assoc, ← Units.val_mul, ← zpow_natCast ϖK k, ← zpow_add, neg_add_cancel,
      zpow_zero, Units.val_one, one_mul]] at hfinal

private lemma trace_surj_valuationBall_pred_neg_different (v : HeightOneSpectrum (𝓞 F)) :
    ∀ t ∈ TauCeti.valuationBall ((v.under (𝓞 ℚ)).adicCompletion ℚ) (-1),
      ∃ x ∈ TauCeti.valuationBall (v.adicCompletion F) (-(localDifferentExp v : ℤ) - 1),
        Algebra.trace ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion F) x = t := by
  let v₀ := v.under (𝓞 ℚ)
  let K := v₀.adicCompletion ℚ
  let L := v.adicCompletion F
  let d : ℕ := TauCeti.differentExponent K L
  let e : ℕ := TauCeti.ramificationIndex K L
  have hd : localDifferentExp v = d := localDifferentExp_eq_differentExponent v
  have he_pos : 0 < e := TauCeti.ramificationIndex_pos (K := K) (L := L)
  obtain ⟨ϖK, hϖK⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  have hϖL : TauCeti.normalizedValuation L (Units.map (algebraMap K L : K →* L) ϖK) =
      .ofAdd (e : ℤ) := normalizedValuation_algebraMap_uniformizer v hϖK
  intro t ht
  let k : ℕ := d + 1
  have hke : d + 1 ≤ k * e := (mul_one k).symm.trans_le (Nat.mul_le_mul_left k he_pos)
  let m : ℕ := k * e - d - 1
  have hdiv : (m + d) / e = k - 1 := by
    have hmd : m + d = e * (k - 1) + (e - 1) := by
      have h1 : (k - 1) * e + e = k * e := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      rw [mul_comm e (k - 1)]; omega
    rw [hmd, Nat.mul_add_div he_pos, Nat.div_eq_of_lt (by omega : e - 1 < e), add_zero]
  have hϖK_pow : ((ϖK ^ k : Kˣ) : K) ∈ TauCeti.valuationBall K (k : ℤ) := by
    simpa [zpow_natCast] using unit_zpow_mem_valuationBall hϖK (k : ℤ)
  have ht' : ((ϖK ^ k : Kˣ) : K) * t ∈ TauCeti.valuationBall K ((k - 1 : ℕ) : ℤ) := by
    have hmul := TauCeti.mul_mem_valuationBall hϖK_pow ht
    rwa [show (k : ℤ) + -1 = ((k - 1 : ℕ) : ℤ) by omega] at hmul
  rw [← TauCeti.image_maximalIdeal_pow_eq_valuationBall (K := K) (k - 1)] at ht'
  obtain ⟨s, hs_mem, hs_eq⟩ := ht'
  have hmap := TauCeti.map_intTrace_maximalIdeal_pow K L m
  rw [hdiv] at hmap; rw [← hmap] at hs_mem
  rcases Submodule.mem_map.mp hs_mem with ⟨y, hy_mem, hy_tr⟩
  rw [Submodule.restrictScalars_mem] at hy_mem
  have hy_ball : (y : L) ∈ TauCeti.valuationBall L (m : ℤ) := by
    rw [← TauCeti.image_maximalIdeal_pow_eq_valuationBall (K := L) m]; exact ⟨y, hy_mem, rfl⟩
  let uinv : Lˣ := (Units.map (algebraMap K L : K →* L) ϖK) ^ (-(k : ℤ))
  have huinv_ball : (uinv : L) ∈ TauCeti.valuationBall L (-((k * e : ℕ) : ℤ)) := by
    simpa [uinv] using unit_zpow_mem_valuationBall hϖL (-(k : ℤ))
  refine ⟨(uinv : L) * (y : L), ?_, ?_⟩
  · rw [hd]
    have hmul := TauCeti.mul_mem_valuationBall huinv_ball hy_ball
    rwa [show -((k * e : ℕ) : ℤ) + (m : ℤ) = -(d : ℤ) - 1 by omega] at hmul
  · have huinv_eq : (uinv : L) = algebraMap K L ((ϖK ^ (-(k : ℤ)) : Kˣ) : K) := by simp [uinv]
    rw [huinv_eq, ← Algebra.smul_def, map_smul, smul_eq_mul]
    have htr_y : Algebra.trace K L (y : L) = ((s : 𝒪[K]) : K) := by
      rw [← hy_tr]
      exact (Algebra.algebraMap_intTrace (A := 𝒪[K]) (B := 𝒪[L]) (K := K) (L := L) y).symm
    rw [htr_y, hs_eq, ← mul_assoc, ← Units.val_mul, ← zpow_natCast ϖK k, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, one_mul]

/-- `finiteAddChar v` is trivial on the inverse different
`valuationBall (v.adicCompletion F) (-d_v)`. -/
theorem finiteAddChar_trivial_on_invDifferent (v : HeightOneSpectrum (𝓞 F)) :
    ∀ x ∈ TauCeti.valuationBall (v.adicCompletion F) (-(localDifferentExp v : ℤ)),
      finiteAddChar v x = 1 := fun x hx ↦
  ratFiniteAddChar_eq_one_of_mem_integer (v.under (𝓞 ℚ))
    (trace_image_valuationBall_neg_different v x hx)

/-- `finiteAddChar v` is nontrivial on `valuationBall (v.adicCompletion F) (-d_v - 1)`. -/
theorem finiteAddChar_nontrivial_on_pred_invDifferent (v : HeightOneSpectrum (𝓞 F)) :
    ∃ x ∈ TauCeti.valuationBall (v.adicCompletion F) (-(localDifferentExp v : ℤ) - 1),
      finiteAddChar v x ≠ 1 := by
  obtain ⟨t, ht_ball, ht_ne⟩ := exists_ratFiniteAddChar_ne_one_on_ball_neg_one (v.under (𝓞 ℚ))
  obtain ⟨x, hx_ball, hx_tr⟩ := trace_surj_valuationBall_pred_neg_different v t ht_ball
  refine ⟨x, hx_ball, ?_⟩
  change ratFiniteAddChar (v.under (𝓞 ℚ))
    (Algebra.trace ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion F) x) ≠ 1
  rwa [hx_tr]

/-- `finiteAddChar v` is a smooth nontrivial unitary additive character on `v.adicCompletion F`. -/
theorem finiteAddChar_isSmoothUnitary (v : HeightOneSpectrum (𝓞 F)) :
    TauCeti.IsSmoothUnitaryAddChar (finiteAddChar v) := by
  rw [TauCeti.isSmoothUnitaryAddChar_iff]
  refine ⟨?_, fun x ↦ norm_ratFiniteAddChar (v.under (𝓞 ℚ)) (Algebra.trace _ _ x), ?_⟩
  · refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    let B : Set (v.adicCompletion F) :=
      TauCeti.valuationBall (v.adicCompletion F) (-(localDifferentExp v : ℤ))
    have hB_open : IsOpen B := by
      obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := v.adicCompletion F) (.ofAdd 1)
      rw [show B = ((ϖ ^ (-(localDifferentExp v : ℤ)) : (v.adicCompletion F)ˣ) :
          v.adicCompletion F) • (𝒪[v.adicCompletion F] : Set (v.adicCompletion F)) from
        TauCeti.valuationBall_eq_smul_integer hϖ _]
      exact Valuation.isOpen_integer.smul₀ (Units.ne_zero _)
    have hconst : (finiteAddChar v : v.adicCompletion F → ℂ) =ᶠ[𝓝 x]
        fun _ ↦ finiteAddChar v x := by
      filter_upwards [(hB_open.vadd x).mem_nhds ⟨0, TauCeti.zero_mem_valuationBall _, by simp⟩]
        with y hy
      rcases hy with ⟨z, hz, rfl⟩
      change finiteAddChar v (x + z) = finiteAddChar v x
      rw [AddChar.map_add_eq_mul, finiteAddChar_trivial_on_invDifferent v z hz, mul_one]
    exact continuousAt_const.congr hconst.symm
  · obtain ⟨x, -, hx⟩ := finiteAddChar_nontrivial_on_pred_invDifferent v
    exact ⟨x, hx⟩

/-- `finiteAddChar v` is continuous. -/
@[continuity, fun_prop]
theorem continuous_finiteAddChar (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (finiteAddChar v) :=
  (finiteAddChar_isSmoothUnitary v).1

/-- `finiteAddChar v` takes values on the unit circle. -/
@[simp]
theorem norm_finiteAddChar (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    ‖finiteAddChar v x‖ = 1 :=
  (finiteAddChar_isSmoothUnitary v).2.1 x

/-! #### Local additive and multiplicative Tamagawa measures at finite places -/

/-- Local additive Tamagawa measure `ν_v = |D_v|_v^{1/2} • μ_v` on `v.adicCompletion F`. -/
def finiteAddTamagawa (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)] :
    Measure (v.adicCompletion F) :=
  ENNReal.ofReal (Real.sqrt (localDiscrAbs v)) • TauCeti.localAddHaar (v.adicCompletion F)

/-- Volume of the local ring of integers `𝒪[v.adicCompletion F]` under `finiteAddTamagawa v`. -/
@[simp]
theorem finiteAddTamagawa_integer (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)] :
    finiteAddTamagawa v (𝒪[v.adicCompletion F] : Set (v.adicCompletion F)) =
      ENNReal.ofReal (Real.sqrt (localDiscrAbs v)) := by
  rw [finiteAddTamagawa, smul_apply, smul_eq_mul, TauCeti.localAddHaar_integer, mul_one]

/-- Volume of `v.adicCompletionIntegers F` under `finiteAddTamagawa v`. -/
@[simp]
theorem finiteAddTamagawa_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)] :
    finiteAddTamagawa v (v.adicCompletionIntegers F : Set (v.adicCompletion F)) =
      ENNReal.ofReal (Real.sqrt ((localDiscrFactor v : ℝ)⁻¹)) := by
  have hset :
      (𝒪[v.adicCompletion F] : Set (v.adicCompletion F)) =
        (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
    congrArg (fun S : Subring (v.adicCompletion F) ↦ (S : Set (v.adicCompletion F)))
      (HeightOneSpectrum.integer_eq_adicCompletionIntegers (K := F) (v := v))
  rw [← hset, finiteAddTamagawa_integer, localDiscrAbs_eq_inv_localDiscrFactor]

/-- `finiteAddTamagawa v` is an additive Haar measure on `v.adicCompletion F`. -/
instance isAddHaarMeasure_finiteAddTamagawa (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)] :
    IsAddHaarMeasure (finiteAddTamagawa v) := IsAddHaarMeasure.smul _
  (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (localDiscrAbs_pos v))).ne' ENNReal.ofReal_ne_top

/-- `finiteAddTamagawa v` is `σ`-finite. -/
instance sigmaFinite_finiteAddTamagawa (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)] :
    SigmaFinite (finiteAddTamagawa v) := by
  have : SigmaCompactSpace (v.adicCompletion F) := inferInstance
  exact IsAddHaarMeasure.sigmaFinite _

/-- Local multiplicative Tamagawa measure `μ_v = |D_v|_v^{1/2} • μ_v^×` on
`(v.adicCompletion F)ˣ`. -/
def finiteMulTamagawa (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)ˣ] [BorelSpace (v.adicCompletion F)ˣ] :
    Measure (v.adicCompletion F)ˣ :=
  ENNReal.ofReal (Real.sqrt (localDiscrAbs v)) • TauCeti.localMulHaar (v.adicCompletion F)

/-- Definitional formula for `finiteMulTamagawa`. -/
theorem finiteMulTamagawa_def (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)ˣ] [BorelSpace (v.adicCompletion F)ˣ] :
    finiteMulTamagawa v =
      ENNReal.ofReal (Real.sqrt (localDiscrAbs v)) • TauCeti.localMulHaar (v.adicCompletion F) := by
  rw [finiteMulTamagawa]

/-- `finiteMulTamagawa v` is a multiplicative Haar measure on `(v.adicCompletion F)ˣ`. -/
instance isHaarMeasure_finiteMulTamagawa (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)ˣ] [BorelSpace (v.adicCompletion F)ˣ] :
    IsHaarMeasure (finiteMulTamagawa v) := IsHaarMeasure.smul _
  (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (localDiscrAbs_pos v))).ne' ENNReal.ofReal_ne_top

/-- `finiteMulTamagawa v` is `σ`-finite. -/
instance sigmaFinite_finiteMulTamagawa (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)ˣ] [BorelSpace (v.adicCompletion F)ˣ] :
    SigmaFinite (finiteMulTamagawa v) := by
  rw [finiteMulTamagawa]
  let c : ℝ≥0 := ⟨Real.sqrt (localDiscrAbs v), Real.sqrt_nonneg _⟩
  have hsmul : ENNReal.ofReal (Real.sqrt (localDiscrAbs v)) •
      TauCeti.localMulHaar (v.adicCompletion F) =
      c • TauCeti.localMulHaar (v.adicCompletion F) := by
    ext s _
    rw [smul_apply, smul_eq_mul, Measure.coe_nnreal_smul_apply,
      ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg _)]
    rfl
  rw [hsmul]
  infer_instance

/-- Comparison between the local additive and multiplicative Tamagawa measures on `𝒪_vˣ`:
`(1 - q_v⁻¹) * finiteMulTamagawa v E = finiteAddTamagawa v (Units.val '' E)` for
`E ⊆ unitFiltration (v.adicCompletion F) 0`. -/
theorem finiteAddTamagawa_image_eq_mul_finiteMulTamagawa (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    [MeasurableSpace (v.adicCompletion F)ˣ] [BorelSpace (v.adicCompletion F)ˣ]
    {E : Set (v.adicCompletion F)ˣ}
    (hE : E ⊆ (TauCeti.unitFiltration (v.adicCompletion F) 0 : Set (v.adicCompletion F)ˣ)) :
    (1 - (Ideal.absNorm v.asIdeal : ℝ≥0∞)⁻¹) * finiteMulTamagawa v E =
      finiteAddTamagawa v (Units.val '' E) := by
  rw [finiteAddTamagawa, finiteMulTamagawa, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    TauCeti.localAddHaar_image_eq_mul_localMulHaar hE,
    HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm (K := F) v]
  ring

/-! #### Self-duality of `finiteAddTamagawa` and Remark A.3.4.2 -/

/-- Local non-Archimedean Fourier transform with respect to `finiteAddChar v` and
`finiteAddTamagawa v`. -/
def finiteFourierTransform (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (f : v.adicCompletion F → ℂ) (y : v.adicCompletion F) : ℂ :=
  ∫ x, f x * finiteAddChar v (x * y) ∂(finiteAddTamagawa v)

/-- Definitional formula for `finiteFourierTransform`. -/
theorem finiteFourierTransform_def (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (f : v.adicCompletion F → ℂ) (y : v.adicCompletion F) :
    finiteFourierTransform v f y =
      ∫ x, f x * finiteAddChar v (x * y) ∂(finiteAddTamagawa v) := by
  rw [finiteFourierTransform]

/-- **Remark A.3.4.2 (explicit local Fourier transform of `1_{𝒪_v}`):**
the Fourier transform of the indicator of `𝒪_v` with respect to `finiteAddChar v` and
`finiteAddTamagawa v` is `|D_v|_v^{1/2}` times the indicator of the inverse different
`valuationBall (v.adicCompletion F) (-d_v)`. -/
theorem finiteFourierTransform_indicator_integer (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (y : v.adicCompletion F) :
    finiteFourierTransform v
        ((𝒪[v.adicCompletion F] : Set (v.adicCompletion F)).indicator fun _ ↦ (1 : ℂ)) y =
      (Real.sqrt (localDiscrAbs v) : ℂ) *
        (TauCeti.valuationBall (v.adicCompletion F) (-(localDifferentExp v : ℤ))).indicator
          (fun _ ↦ (1 : ℂ)) y := by
  let L := v.adicCompletion F
  let c : ℤ := -(localDifferentExp v : ℤ)
  have hO_meas : MeasurableSet (𝒪[L] : Set L) := Valuation.isOpen_integer.measurableSet
  rw [finiteFourierTransform]
  change ∫ x : L, (𝒪[L] : Set L).indicator (fun _ ↦ (1 : ℂ)) x * finiteAddChar v (x * y)
      ∂(finiteAddTamagawa v) = _
  have hind (x : L) :
      (𝒪[L] : Set L).indicator (fun _ ↦ (1 : ℂ)) x * finiteAddChar v (x * y) =
        (𝒪[L] : Set L).indicator (fun z ↦ finiteAddChar v (z * y)) x := by
    by_cases hx : x ∈ (𝒪[L] : Set L) <;> simp [hx]
  simp_rw [hind]; rw [integral_indicator hO_meas]
  by_cases hy : y ∈ TauCeti.valuationBall L c
  · rw [Set.indicator_of_mem hy, mul_one]
    have htriv : Set.EqOn (fun z : L ↦ finiteAddChar v (z * y)) (fun _ ↦ (1 : ℂ)) (𝒪[L] : Set L) :=
      fun z hz ↦ by
        rw [← TauCeti.valuationBall_zero] at hz
        have hzy := TauCeti.mul_mem_valuationBall hz hy
        rw [zero_add] at hzy
        exact finiteAddChar_trivial_on_invDifferent v _ hzy
    rw [setIntegral_congr_fun hO_meas htriv, setIntegral_const, Measure.real,
      finiteAddTamagawa_integer, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Complex.real_smul,
      mul_one]
  · rw [Set.indicator_of_notMem hy, mul_zero]
    have hy_ne : y ≠ 0 := fun h0 ↦ hy (h0 ▸ TauCeti.zero_mem_valuationBall c)
    set k : ℤ := (TauCeti.normalizedValuation L (Units.mk0 y hy_ne)).toAdd
    have hk_lt : k < c := by
      by_contra hge; push Not at hge
      refine hy (Or.inr ?_)
      have hc := TauCeti.normalizedValuationWithZero_coe (Units.mk0 y hy_ne)
      rw [Units.val_mk0] at hc
      rw [hc, ← ofAdd_toAdd (TauCeti.normalizedValuation L (Units.mk0 y hy_ne)),
        ← WithZero.exp_eq_coe_ofAdd]
      exact WithZero.exp_le_exp.mpr hge
    obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := finiteAddChar_nontrivial_on_pred_invDifferent v
    let u : L := x₀ * ((Units.mk0 y hy_ne)⁻¹ : Lˣ)
    have hinv_mem : (((Units.mk0 y hy_ne)⁻¹ : Lˣ) : L) ∈ TauCeti.valuationBall L (-k) := by
      rw [TauCeti.mem_valuationBall_iff]; right
      rw [TauCeti.normalizedValuationWithZero_coe, map_inv,
        ← ofAdd_toAdd (TauCeti.normalizedValuation L _), ← ofAdd_neg, ← WithZero.exp_eq_coe_ofAdd]
    have hu_mem : u ∈ (𝒪[L] : Set L) := by
      rw [← TauCeti.valuationBall_zero]
      exact (TauCeti.mul_mem_valuationBall hx₀_mem hinv_mem).imp id
        (WithZero.exp_le_exp.mpr (by omega : (0 : ℤ) ≤ (c - 1) + -k)).trans
    have huy_eq : u * y = x₀ := by
      dsimp only [u]; rw [mul_assoc]
      change x₀ * (((Units.mk0 y hy_ne)⁻¹ : Lˣ) * (Units.mk0 y hy_ne : Lˣ) : L) = x₀
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    set I : ℂ := ∫ z in (𝒪[L] : Set L), finiteAddChar v (z * y) ∂(finiteAddTamagawa v)
    have hshift : finiteAddChar v (u * y) * I = I := by
      dsimp only [I]; rw [← integral_const_mul]
      simp_rw [show ∀ z : L, finiteAddChar v (u * y) * finiteAddChar v (z * y) =
          finiteAddChar v ((z + u) * y) from fun z ↦ by
        rw [add_mul, add_comm (z * y), AddChar.map_add_eq_mul]]
      rw [← integral_indicator hO_meas, ← integral_indicator hO_meas]
      have hind_shift (z : L) :
          (𝒪[L] : Set L).indicator (fun w ↦ finiteAddChar v ((w + u) * y)) z =
            (𝒪[L] : Set L).indicator (fun w ↦ finiteAddChar v (w * y)) (z + u) := by
        have hiff : z ∈ (𝒪[L] : Set L) ↔ z + u ∈ (𝒪[L] : Set L) :=
          ⟨fun hz ↦ add_mem hz hu_mem, fun hzu ↦ by simpa using sub_mem hzu hu_mem⟩
        by_cases hz : z ∈ (𝒪[L] : Set L)
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hiff.mp hz)]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hiff.mpr hz)]
      have hfun_eq :
          (fun z : L ↦ (𝒪[L] : Set L).indicator (fun w ↦ finiteAddChar v ((w + u) * y)) z) =
            fun z : L ↦ (𝒪[L] : Set L).indicator (fun w ↦ finiteAddChar v (w * y)) (z + u) :=
        funext hind_shift
      rw [hfun_eq]
      exact integral_add_right_eq_self
        ((𝒪[L] : Set L).indicator fun w ↦ finiteAddChar v (w * y)) u
    rw [huy_eq] at hshift
    exact (mul_eq_zero.mp (show (finiteAddChar v x₀ - 1) * I = 0 by
      linear_combination hshift)).resolve_left (sub_ne_zero.mpr hx₀_ne)

/-- **Remark A.3.4.2 (`p`-adic discriminant form):** the Fourier transform of `1_{𝒪_v}` with
respect to `finiteAddChar v` and `finiteAddTamagawa v` equals `p^{-δ / 2} 1_{𝔡_v^{-1}}`, where
`p` is the residue characteristic of `v` and `δ = discriminantExponent ℚ_{v₀} F_v`. -/
theorem finiteFourierTransform_indicator_integer_p_pow (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (y : v.adicCompletion F) :
    finiteFourierTransform v
        ((𝒪[v.adicCompletion F] : Set (v.adicCompletion F)).indicator fun _ ↦ (1 : ℂ)) y =
      (Real.sqrt ((Rat.HeightOneSpectrum.natGenerator (v.under (𝓞 ℚ)) : ℝ) ^
          (-(TauCeti.discriminantExponent ((v.under (𝓞 ℚ)).adicCompletion ℚ)
            (v.adicCompletion F) : ℤ))) : ℂ) *
        (TauCeti.valuationBall (v.adicCompletion F) (-(localDifferentExp v : ℤ))).indicator
          (fun _ ↦ (1 : ℂ)) y := by
  rw [finiteFourierTransform_indicator_integer, localDiscrAbs_eq_p_pow]

private lemma finiteAddTamagawa_selfDual_core (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)] :
    (∀ f ∈ TauCeti.localSchwartz (v.adicCompletion F),
      finiteFourierTransform v f ∈ TauCeti.localSchwartz (v.adicCompletion F) ∧
      (∀ x : v.adicCompletion F,
        ∫ y, finiteFourierTransform v f y * finiteAddChar v (-(y * x))
          ∂(finiteAddTamagawa v) = f x) ∧
      ∫ y, ‖finiteFourierTransform v f y‖ ^ 2 ∂(finiteAddTamagawa v) =
        ∫ x, ‖f x‖ ^ 2 ∂(finiteAddTamagawa v)) := by
  let L := v.adicCompletion F
  let e : (Fin 1 → L) ≃ₜ L := Homeomorph.funUnique (Fin 1) L
  have he_emb : MeasurableEmbedding (e : (Fin 1 → L) → L) :=
    e.toMeasurableEquiv.measurableEmbedding
  let B : LinearMap.BilinForm L (Fin 1 → L) :=
    LinearMap.mk₂ L (fun x y ↦ x 0 * y 0)
      (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ mul_assoc _ _ _)
      (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)
  have hB_symm : B.IsSymm := ⟨fun x y ↦ mul_comm (x 0) (y 0)⟩
  have hB_nd : B.Nondegenerate :=
    ⟨fun x hx ↦ funext fun i ↦ by rw [Fin.eq_zero i]; simpa [B] using hx (fun _ ↦ 1),
     fun y hy ↦ funext fun i ↦ by rw [Fin.eq_zero i]; simpa [B] using hy (fun _ ↦ 1)⟩
  obtain ⟨μ, μ', hμ, _, hself, hinv, hplanch, _, _⟩ :=
    TauCeti.poonenTate_local_fourier_plancherel (d := 1) (finiteAddChar_isSmoothUnitary v) hB_nd
  have hμμ' : μ = μ' := hself (Or.inl hB_symm)
  subst hμμ'
  let ν : Measure L := μ.map e
  have hν_haar : ν.IsAddHaarMeasure :=
    (AddEquiv.funUnique (Fin 1) L).isAddHaarMeasure_map μ e.continuous e.symm.continuous
  obtain ⟨r, hr_pos, hν_eq⟩ : ∃ r : ℝ≥0, 0 < r ∧ ν = (r : ℝ≥0∞) • finiteAddTamagawa v :=
    ⟨addHaarScalarFactor ν (finiteAddTamagawa v),
      addHaarScalarFactor_pos_of_isAddHaarMeasure ν (finiteAddTamagawa v),
      isAddLeftInvariant_eq_smul_of_regular ν (finiteAddTamagawa v)⟩
  have hFT_rel (f : L → ℂ) (y : L) :
      TauCeti.localFourierTransform B (finiteAddChar v) μ (f ∘ e) (e.symm y) =
        (r : ℂ) * finiteFourierTransform v f y := by
    rw [TauCeti.localFourierTransform_def, finiteFourierTransform]
    have h1 := he_emb.integral_map (μ := μ) (fun x : L ↦ f x * finiteAddChar v (x * y))
    change ∫ x : L, f x * finiteAddChar v (x * y) ∂ν = _ at h1
    rw [hν_eq, integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul] at h1
    exact (integral_congr_ae (Eventually.of_forall fun u ↦ by simp [B, e])).trans h1.symm
  have hFT_bwd_rel (g : L → ℂ) (x : L) :
      TauCeti.localFourierTransform (-B.flip) (finiteAddChar v) μ (g ∘ e) (e.symm x) =
        (r : ℂ) * ∫ y : L, g y * finiteAddChar v (-(y * x)) ∂(finiteAddTamagawa v) := by
    rw [TauCeti.localFourierTransform_def]
    have h1 := he_emb.integral_map (μ := μ) (fun y : L ↦ g y * finiteAddChar v (-(y * x)))
    change ∫ y : L, g y * finiteAddChar v (-(y * x)) ∂ν = _ at h1
    rw [hν_eq, integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul] at h1
    refine (integral_congr_ae (Eventually.of_forall fun u ↦ ?_)).trans h1.symm
    have hBflip : (-B.flip) u (e.symm x) = -(e u * x) := by
      change -(B (e.symm x) u) = -(u 0 * x); simp [B, e, mul_comm]
    rw [hBflip]; rfl
  have hr_eq_one : r = 1 := by
    let f₀ : L → ℂ := (𝒪[L] : Set L).indicator fun _ ↦ (1 : ℂ)
    have hf₀_s : f₀ ∈ TauCeti.localSchwartz L :=
      TauCeti.localSchwartz_indicator_isCompact_isOpen
        (IsNonarchimedeanLocalField.isCompact_closedBall L 1) Valuation.isOpen_integer 1
    have hf₀e_s : f₀ ∘ e ∈ TauCeti.localSchwartz (Fin 1 → L) :=
      TauCeti.localSchwartz_comp_homeomorph hf₀_s e
    have hinv0 := congrFun (hinv (f₀ ∘ e) hf₀e_s).2.2.1 (e.symm 0)
    have hcomp_eq :
        TauCeti.localFourierTransform B (finiteAddChar v) μ (f₀ ∘ e) =
          (fun y ↦ (r : ℂ) * finiteFourierTransform v f₀ y) ∘ e := by
      funext u; simpa using hFT_rel f₀ (e u)
    rw [hcomp_eq, hFT_bwd_rel] at hinv0
    dsimp only [f₀, Function.comp_apply] at hinv0
    simp only [Homeomorph.apply_symm_apply, mul_zero, neg_zero, AddChar.map_zero_eq_one,
      mul_one, Set.indicator_of_mem (zero_mem _)] at hinv0
    have hft0 : ∀ y : L,
        finiteFourierTransform v ((𝒪[L] : Set L).indicator fun _ ↦ (1 : ℂ)) y =
          (Real.sqrt (localDiscrAbs v) : ℂ) *
            (TauCeti.valuationBall L (-(localDifferentExp v : ℤ))).indicator (fun _ ↦ (1 : ℂ)) y :=
      finiteFourierTransform_indicator_integer v
    simp_rw [hft0] at hinv0
    have hB_meas :
        MeasurableSet (TauCeti.valuationBall L (-(localDifferentExp v : ℤ))) := by
      obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := L) (.ofAdd 1)
      rw [TauCeti.valuationBall_eq_smul_integer hϖ _]
      exact (Valuation.isOpen_integer.smul₀ (Units.ne_zero _)).measurableSet
    rw [integral_const_mul, integral_const_mul, integral_indicator_const _ hB_meas,
      Measure.real, finiteAddTamagawa, smul_apply, smul_eq_mul,
      TauCeti.localAddHaar_valuationBall, neg_neg, zpow_natCast,
      HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm (K := F) v,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_pow,
      ENNReal.toReal_natCast, Complex.real_smul, mul_one] at hinv0
    have hsq :
        (Real.sqrt (localDiscrAbs v) : ℂ) *
            ((Real.sqrt (localDiscrAbs v) * (Ideal.absNorm v.asIdeal : ℝ) ^ localDifferentExp v :
              ℝ) : ℂ) = 1 := by
      have hreal :
          Real.sqrt (localDiscrAbs v) *
              (Real.sqrt (localDiscrAbs v) * (Ideal.absNorm v.asIdeal : ℝ) ^ localDifferentExp v) =
            1 := by
        rw [← mul_assoc, Real.mul_self_sqrt (localDiscrAbs_pos v).le, localDiscrAbs,
          inv_mul_cancel₀ (pow_pos (Nat.cast_pos.mpr
            (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))) _).ne']
      exact_mod_cast hreal
    have hr2 : ((r : ℝ) ^ 2 : ℂ) = 1 := by
      linear_combination hinv0 - ((r : ℂ) * (r : ℂ)) * hsq
    have hr2_real : (r : ℝ) ^ 2 = 1 := Complex.ofReal_injective (by simpa using hr2)
    apply NNReal.eq
    rw [NNReal.coe_one]
    nlinarith [NNReal.coe_pos.mpr hr_pos, hr2_real]
  have hν_self : ν = finiteAddTamagawa v := by
    rw [hν_eq, hr_eq_one, ENNReal.coe_one, one_smul]
  intro f hf
  have hfe : f ∘ e ∈ TauCeti.localSchwartz (Fin 1 → L) :=
    TauCeti.localSchwartz_comp_homeomorph hf e
  have hF_comp :
      TauCeti.localFourierTransform B (finiteAddChar v) μ (f ∘ e) =
        finiteFourierTransform v f ∘ e := by
    funext u; simpa [hr_eq_one] using hFT_rel f (e u)
  have hFf_s : finiteFourierTransform v f ∈ TauCeti.localSchwartz L := by
    have h1 := TauCeti.localSchwartz_comp_homeomorph (hinv (f ∘ e) hfe).1 e.symm
    rw [hF_comp] at h1; simpa [Function.comp_def] using h1
  refine ⟨hFf_s, fun x ↦ ?_, ?_⟩
  · have h1 := congrFun (hinv (f ∘ e) hfe).2.2.1 (e.symm x)
    rw [hF_comp, hFT_bwd_rel] at h1; simpa [hr_eq_one] using h1
  · have hpl := hplanch (f ∘ e) hfe; rw [hF_comp] at hpl
    have hL1 := he_emb.integral_map (μ := μ) (fun y : L ↦ ‖finiteFourierTransform v f y‖ ^ 2)
    have hR1 := he_emb.integral_map (μ := μ) (fun x : L ↦ ‖f x‖ ^ 2)
    change ∫ y : L, ‖finiteFourierTransform v f y‖ ^ 2 ∂ν = _ at hL1
    change ∫ x : L, ‖f x‖ ^ 2 ∂ν = _ at hR1
    rw [← hν_self, hL1, hR1]; exact hpl

/-- The local Fourier transform `finiteFourierTransform v` preserves the Schwartz--Bruhat space
`TauCeti.localSchwartz (v.adicCompletion F)`. -/
theorem finiteFourierTransform_mem_localSchwartz (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    {f : v.adicCompletion F → ℂ} (hf : f ∈ TauCeti.localSchwartz (v.adicCompletion F)) :
    finiteFourierTransform v f ∈ TauCeti.localSchwartz (v.adicCompletion F) :=
  (finiteAddTamagawa_selfDual_core v f hf).1

/-- **Self-duality of `finiteAddTamagawa v` (Fourier inversion):** for every Schwartz--Bruhat
function `f ∈ TauCeti.localSchwartz (v.adicCompletion F)`, Fourier inversion holds with respect
to `finiteAddTamagawa v` itself. -/
theorem finiteFourierTransform_inversion (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    {f : v.adicCompletion F → ℂ} (hf : f ∈ TauCeti.localSchwartz (v.adicCompletion F))
    (x : v.adicCompletion F) : ∫ y,
      finiteFourierTransform v f y * finiteAddChar v (-(y * x)) ∂(finiteAddTamagawa v) = f x :=
  (finiteAddTamagawa_selfDual_core v f hf).2.1 x

/-- **Self-duality of `finiteAddTamagawa v` (Plancherel isometry):** for every Schwartz--Bruhat
function `f ∈ TauCeti.localSchwartz (v.adicCompletion F)`, the `L²` norm is preserved by
`finiteFourierTransform v`. -/
theorem finiteFourierTransform_plancherel (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    {f : v.adicCompletion F → ℂ} (hf : f ∈ TauCeti.localSchwartz (v.adicCompletion F)) :
    ∫ y, ‖finiteFourierTransform v f y‖ ^ 2 ∂(finiteAddTamagawa v) =
      ∫ x, ‖f x‖ ^ 2 ∂(finiteAddTamagawa v) :=
  (finiteAddTamagawa_selfDual_core v f hf).2.2

/-- The indicator function `1_{𝒪_v}` is fixed by `finiteFourierTransform v` if and only if
`localDifferentExp v = 0`. -/
theorem finiteFourierTransform_indicator_integer_eq_self_iff (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)] :
    finiteFourierTransform v
        ((𝒪[v.adicCompletion F] : Set (v.adicCompletion F)).indicator fun _ ↦ (1 : ℂ)) =
      (𝒪[v.adicCompletion F] : Set (v.adicCompletion F)).indicator (fun _ ↦ (1 : ℂ)) ↔
      localDifferentExp v = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    rw [finiteFourierTransform_indicator_integer v 0, Set.indicator_of_mem
      (TauCeti.zero_mem_valuationBall _), Set.indicator_of_mem (zero_mem _), mul_one] at h0
    have hreal : Real.sqrt (localDiscrAbs v) = 1 := Complex.ofReal_injective (by simpa using h0)
    have hdisc : localDiscrAbs v = 1 := by
      rw [← Real.mul_self_sqrt (localDiscrAbs_pos v).le, hreal, mul_one]
    rw [localDiscrAbs, inv_eq_one] at hdisc
    exact (Nat.pow_eq_one.mp (by exact_mod_cast hdisc)).resolve_left
      (HeightOneSpectrum.one_lt_absNorm v).ne'
  · intro hd; funext y
    rw [finiteFourierTransform_indicator_integer v y, localDiscrAbs, hd, pow_zero, inv_one,
      Real.sqrt_one, Complex.ofReal_one, one_mul, Nat.cast_zero, neg_zero,
      TauCeti.valuationBall_zero]

/-- The indicator function `1_{𝒪_v}` is fixed by `finiteFourierTransform v` if and only if
`F_v / ℚ_{v₀}` is unramified. -/
theorem finiteFourierTransform_indicator_integer_eq_self_iff_unramified
    (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)] :
    finiteFourierTransform v
        ((𝒪[v.adicCompletion F] : Set (v.adicCompletion F)).indicator fun _ ↦ (1 : ℂ)) =
      (𝒪[v.adicCompletion F] : Set (v.adicCompletion F)).indicator (fun _ ↦ (1 : ℂ)) ↔
      TauCeti.IsUnramified ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion F) :=
  (finiteFourierTransform_indicator_integer_eq_self_iff v).trans
    (localDifferentExp_eq_zero_iff_unramified v)

/-- For all but finitely many finite places `v` of `F`, the indicator function `1_{𝒪_v}` is fixed
by `finiteFourierTransform v`. -/
theorem eventually_finiteFourierTransform_indicator_integer_eq_self
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)] :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      finiteFourierTransform v
          ((𝒪[v.adicCompletion F] : Set (v.adicCompletion F)).indicator fun _ ↦ (1 : ℂ)) =
        (𝒪[v.adicCompletion F] : Set (v.adicCompletion F)).indicator (fun _ ↦ (1 : ℂ)) := by
  rw [Filter.eventually_cofinite]
  refine (hasFiniteMulSupport_localDiscrFactor (F := F)).subset fun v hv ↦ ?_
  rw [Set.mem_ofPred_eq, finiteFourierTransform_indicator_integer_eq_self_iff v] at hv
  rwa [Function.mem_mulSupport, ne_eq, localDiscrFactor_eq_one_iff]

end NonArchimedean

end AdelicAnalysis
