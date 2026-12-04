module

public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import TauCeti.Analysis.Fourier.ZMod
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Unramified Conductor-Zero Additive Characters and Nonarchimedean Haar Shell Orthogonality

Under standard Lean axioms, this module formalizes unramified conductor-zero additive characters
and depth-one ramified additive characters on genuine nonarchimedean local fields
`[IsNonarchimedeanLocalField K]`, constructs explicit unconditional realizations on both
equal-characteristic Laurent-series local fields `(ZMod p)⸨X⸩` and mixed-characteristic $p$-adic
fields `ℚ_[p]`, and establishes exact Haar shell orthogonality against `TauCeti.localAddHaar K`
over fractional valuation balls `TauCeti.valuationBall K n` and spheres
`TauCeti.valuationSphere K n`.

## References

* J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*, Algebraic Number
  Theory (Proc. Instructional Conf., Brighton, 1965), Academic Press, 1967, 305–347.
* W. Casselman and J. Shalika, *The unramified principal series of $\mathfrak{p}$-adic groups. II.
  The Whittaker function*, Compos. Math. **41** (1980), 207–231, §2.

## Main declarations

* `AutomorphicForm.LanglandsShahidi.CasselmanShalika.IsConductorZeroAddChar`,
  `AutomorphicForm.LanglandsShahidi.CasselmanShalika.IsConductorOneAddChar`
* `AutomorphicForm.LanglandsShahidi.CasselmanShalika.laurentUnramifiedAddChar`,
  `AutomorphicForm.LanglandsShahidi.CasselmanShalika.padicTateAddChar`
* `AutomorphicForm.LanglandsShahidi.CasselmanShalika.setIntegral_conductorZero_ball_zero`,
  `AutomorphicForm.LanglandsShahidi.CasselmanShalika.setIntegral_conductorZero_ball_neg_one`,
  `AutomorphicForm.LanglandsShahidi.CasselmanShalika.setIntegral_conductorZero_sphere_neg_one`,
  `AutomorphicForm.LanglandsShahidi.CasselmanShalika.setIntegral_conductorZero_sphere_neg_ge_two`
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal LaurentSeries NNRat NNReal Pointwise WithZero

namespace AutomorphicForm.LanglandsShahidi.CasselmanShalika

/-! ### Conductor-Zero and Depth-One Additive Characters on Nonarchimedean Local Fields -/

section AdditiveCharacters

/-- Unramified additive character $\psi : K \to \mathbb{C}$ of conductor zero on $K$. -/
def IsConductorZeroAddChar (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (ψ : K → ℂ) : Prop :=
  ψ 0 = 1 ∧ (∀ x y : K, ψ (x + y) = ψ x * ψ y) ∧ Continuous ψ ∧
    (∀ x ∈ TauCeti.valuationBall K 0, ψ x = 1) ∧ (∃ x₀ ∈ TauCeti.valuationBall K (-1), ψ x₀ ≠ 1)

/-- Definitional formula for `IsConductorZeroAddChar`. -/
theorem isConductorZeroAddChar_def (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (ψ : K → ℂ) :
    IsConductorZeroAddChar K ψ = (ψ 0 = 1 ∧ (∀ x y : K, ψ (x + y) = ψ x * ψ y) ∧ Continuous ψ ∧
      (∀ x ∈ TauCeti.valuationBall K 0, ψ x = 1) ∧
      (∃ x₀ ∈ TauCeti.valuationBall K (-1), ψ x₀ ≠ 1)) := rfl

/-- Characterization of `IsConductorZeroAddChar`. -/
@[simp]
theorem isConductorZeroAddChar_iff {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {ψ : K → ℂ} :
    IsConductorZeroAddChar K ψ ↔ ψ 0 = 1 ∧ (∀ x y : K, ψ (x + y) = ψ x * ψ y) ∧ Continuous ψ ∧
      (∀ x ∈ TauCeti.valuationBall K 0, ψ x = 1) ∧
      (∃ x₀ ∈ TauCeti.valuationBall K (-1), ψ x₀ ≠ 1) := Iff.rfl

/-- Depth-one ramified additive character $\psi : K \to \mathbb{C}$ of conductor $B_K(1)$. -/
def IsConductorOneAddChar (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (ψ : K → ℂ) : Prop :=
  ψ 0 = 1 ∧ (∀ x y : K, ψ (x + y) = ψ x * ψ y) ∧ Continuous ψ ∧
    (∀ x ∈ TauCeti.valuationBall K 1, ψ x = 1) ∧ (∃ x₀ ∈ TauCeti.valuationBall K 0, ψ x₀ ≠ 1)

/-- Definitional formula for `IsConductorOneAddChar`. -/
theorem isConductorOneAddChar_def (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (ψ : K → ℂ) :
    IsConductorOneAddChar K ψ = (ψ 0 = 1 ∧ (∀ x y : K, ψ (x + y) = ψ x * ψ y) ∧ Continuous ψ ∧
      (∀ x ∈ TauCeti.valuationBall K 1, ψ x = 1) ∧
      (∃ x₀ ∈ TauCeti.valuationBall K 0, ψ x₀ ≠ 1)) := rfl

/-- Characterization of `IsConductorOneAddChar`. -/
@[simp]
theorem isConductorOneAddChar_iff {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {ψ : K → ℂ} :
    IsConductorOneAddChar K ψ ↔ ψ 0 = 1 ∧ (∀ x y : K, ψ (x + y) = ψ x * ψ y) ∧ Continuous ψ ∧
      (∀ x ∈ TauCeti.valuationBall K 1, ψ x = 1) ∧
      (∃ x₀ ∈ TauCeti.valuationBall K 0, ψ x₀ ≠ 1) := Iff.rfl

/-- Residue-coefficient unramified additive character on `(ZMod p)⸨X⸩`. -/
noncomputable def laurentUnramifiedAddChar (p : ℕ) (f : (ZMod p)⸨X⸩) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((HahnSeries.coeff f (-1)).val : ℝ) / p)

/-- Definitional formula for `laurentUnramifiedAddChar`. -/
theorem laurentUnramifiedAddChar_def (p : ℕ) (f : (ZMod p)⸨X⸩) :
    laurentUnramifiedAddChar p f =
      Complex.exp (2 * Real.pi * Complex.I * ((HahnSeries.coeff f (-1)).val : ℝ) / p) := rfl

/-- Concrete conductor-zero additive character on `(ZMod 2)⸨X⸩`. -/
noncomputable def dyadicLaurentAddChar : (ZMod 2)⸨X⸩ → ℂ := laurentUnramifiedAddChar 2

/-- Concrete conductor-zero additive character on `(ZMod 3)⸨X⸩`. -/
noncomputable def ternaryLaurentAddChar : (ZMod 3)⸨X⸩ → ℂ := laurentUnramifiedAddChar 3

/-- Constant-term depth-one ramified additive character on `(ZMod p)⸨X⸩`. -/
noncomputable def laurentRamifiedAddChar (p : ℕ) (f : (ZMod p)⸨X⸩) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((HahnSeries.coeff f 0).val : ℝ) / p)

/-- Definitional formula for `laurentRamifiedAddChar`. -/
theorem laurentRamifiedAddChar_def (p : ℕ) (f : (ZMod p)⸨X⸩) :
    laurentRamifiedAddChar p f =
      Complex.exp (2 * Real.pi * Complex.I * ((HahnSeries.coeff f 0).val : ℝ) / p) := rfl

/-- Concrete depth-one ramified additive character on `(ZMod 2)⸨X⸩`. -/
noncomputable def dyadicRamifiedAddChar : (ZMod 2)⸨X⸩ → ℂ := laurentRamifiedAddChar 2

/-- Concrete depth-one ramified additive character on `(ZMod 3)⸨X⸩`. -/
noncomputable def ternaryRamifiedAddChar : (ZMod 3)⸨X⸩ → ℂ := laurentRamifiedAddChar 3

/-- Clearing the pole of $x \in \mathbb{Q}_p$ by $p^{|\min(0, v_p(x))|}$ lands in $\mathbb{Z}_p$. -/
lemma padic_pow_mul_norm_le_one (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    ‖(p : ℚ_[p]) ^ (min 0 x.valuation).natAbs * x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    rw [norm_mul, Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation hx,
      ← zpow_add₀ (by positivity : (p : ℝ) ≠ 0)]
    exact zpow_le_one_of_nonpos₀ hp1 (by omega)

/-- Tate's canonical unramified additive character on $\mathbb{Q}_p$. -/
noncomputable def padicTateAddChar (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℂ :=
  let n : ℕ := (min 0 x.valuation).natAbs
  let y : ℤ_[p] := ⟨(p : ℚ_[p]) ^ n * x, padic_pow_mul_norm_le_one p x⟩
  @ZMod.stdAddChar (p ^ n) ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
    ((PadicInt.appr y n : ℕ) : ZMod (p ^ n))

/-- Concrete conductor-zero Tate additive character on $\mathbb{Q}_2$. -/
noncomputable def dyadicPadicAddChar : ℚ_[2] → ℂ :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  padicTateAddChar 2

/-- Concrete conductor-zero Tate additive character on $\mathbb{Q}_3$. -/
noncomputable def ternaryPadicAddChar : ℚ_[3] → ℂ :=
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  padicTateAddChar 3

end AdditiveCharacters

/-! ### Unitarity, Conjugation Duality, and Unconditional Local-Field Character Producers -/

section CharacterProducers

section GeneralField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private lemma normalizedAbsoluteValue_neg_local (x : K) :
    TauCeti.normalizedAbsoluteValue K (-x) = TauCeti.normalizedAbsoluteValue K x := by
  have hneg1 : TauCeti.normalizedAbsoluteValue K (-1 : K) = 1 := by simp
  rw [neg_eq_neg_one_mul, map_mul, hneg1, one_mul]

/-- Every fractional valuation ball $B_K(n)$ is open in $K$. -/
lemma isOpen_valuationBall (n : ℤ) : IsOpen (TauCeti.valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [TauCeti.valuationBall_eq_smul_integer hϖ n]
  exact Valuation.isOpen_integer.smul₀ ((ϖ ^ n : Kˣ).ne_zero)

/-- Every fractional valuation ball $B_K(n)$ is compact in $K$. -/
lemma isCompact_valuationBall (n : ℤ) : IsCompact (TauCeti.valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [TauCeti.valuationBall_eq_smul_integer hϖ n]
  exact (IsNonarchimedeanLocalField.isCompact_closedBall K 1).image (continuous_const_smul _)

/-- Ultrametric additive closure of $B_K(n)$. -/
lemma add_mem_valuationBall {n : ℤ} {x y : K}
    (hx : x ∈ TauCeti.valuationBall K n) (hy : y ∈ TauCeti.valuationBall K n) :
    x + y ∈ TauCeti.valuationBall K n := by
  rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le] at hx hy ⊢
  exact (TauCeti.isNonarchimedean_normalizedAbsoluteValue x y).trans (max_le hx hy)

/-- Negation invariance of $B_K(n)$. -/
lemma neg_mem_valuationBall {n : ℤ} {x : K}
    (hx : x ∈ TauCeti.valuationBall K n) : -x ∈ TauCeti.valuationBall K n := by
  rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le] at hx ⊢
  rwa [normalizedAbsoluteValue_neg_local]

private lemma continuous_of_add_hom_ball {ψ : K → ℂ} (hadd : ∀ x y : K, ψ (x + y) = ψ x * ψ y)
    {c : ℤ} (htriv : ∀ u ∈ TauCeti.valuationBall K c, ψ u = 1) : Continuous ψ := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hnhds : (fun y : K ↦ y - x) ⁻¹' TauCeti.valuationBall K c ∈ 𝓝 x := by
    refine ContinuousAt.preimage_mem_nhds (continuous_id.sub continuous_const).continuousAt ?_
    rw [sub_self]
    exact (isOpen_valuationBall c).mem_nhds (TauCeti.zero_mem_valuationBall c)
  refine (continuousAt_const : ContinuousAt (fun _ : K ↦ ψ x) x).congr ?_
  filter_upwards [hnhds] with y hy
  rw [show y = x + (y - x) by ring, hadd x (y - x), htriv (y - x) hy, mul_one]

private lemma norm_eq_one_of_add_hom_continuous {ψ : K → ℂ} (h0 : ψ 0 = 1)
    (hadd : ∀ x y : K, ψ (x + y) = ψ x * ψ y) (hcont : Continuous ψ) (x : K) :
    ‖ψ x‖ = 1 := by
  classical
  let n : ℤ := if hx : x = 0 then 0 else (TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd
  have hx_mem : x ∈ TauCeti.valuationBall K n := by
    by_cases hx : x = 0
    · subst hx
      exact TauCeti.zero_mem_valuationBall _
    · rw [TauCeti.mem_valuationBall_iff]
      right
      have hc := TauCeti.normalizedValuationWithZero_coe (Units.mk0 x hx)
      rw [Units.val_mk0] at hc
      simp only [n, hx, ↓reduceDIte]
      rw [hc, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
  obtain ⟨C, hC⟩ := ((isCompact_valuationBall n).image hcont).isBounded.exists_norm_le
  have hle_ball (y : K) (hy : y ∈ TauCeti.valuationBall K n) : ‖ψ y‖ ≤ 1 := by
    have hpow (m : ℕ) : m • y ∈ TauCeti.valuationBall K n ∧ ψ (m • y) = (ψ y) ^ m := by
      induction m with
      | zero =>
        simp only [zero_smul, pow_zero]
        exact ⟨TauCeti.zero_mem_valuationBall n, h0⟩
      | succ m ih =>
        rw [succ_nsmul, hadd, pow_succ, ih.2]
        exact ⟨add_mem_valuationBall ih.1 hy, rfl⟩
    by_contra! hgt
    obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop C).exists
    have hbound : ‖ψ (m • y)‖ ≤ C := hC _ ⟨m • y, (hpow m).1, rfl⟩
    rw [(hpow m).2, norm_pow] at hbound
    linarith
  have hx_le : ‖ψ x‖ ≤ 1 := hle_ball x hx_mem
  have hnx_le : ‖ψ (-x)‖ ≤ 1 := hle_ball (-x) (neg_mem_valuationBall hx_mem)
  have hprod : ‖ψ x‖ * ‖ψ (-x)‖ = 1 := by
    rw [← norm_mul, ← hadd x (-x), add_neg_cancel, h0, norm_one]
  nlinarith [norm_nonneg (ψ x), norm_nonneg (ψ (-x))]

/-- Every conductor-zero additive character on $K$ takes values on the complex unit circle. -/
theorem IsConductorZeroAddChar.norm_apply {ψ : K → ℂ} (hψ : IsConductorZeroAddChar K ψ) (x : K) :
    ‖ψ x‖ = 1 :=
  norm_eq_one_of_add_hom_continuous hψ.1 hψ.2.1 hψ.2.2.1 x

/-- Every depth-one ramified additive character on $K$ takes values on the complex unit circle. -/
theorem IsConductorOneAddChar.norm_apply {ψ : K → ℂ} (hψ : IsConductorOneAddChar K ψ) (x : K) :
    ‖ψ x‖ = 1 :=
  norm_eq_one_of_add_hom_continuous hψ.1 hψ.2.1 hψ.2.2.1 x

/-- For a conductor-zero additive character $\psi$, $\psi(-x) = \overline{\psi(x)}$. -/
theorem IsConductorZeroAddChar.apply_neg {ψ : K → ℂ} (hψ : IsConductorZeroAddChar K ψ) (x : K) :
    ψ (-x) = star (ψ x) := by
  have hnorm : ‖ψ x‖ = 1 := hψ.norm_apply x
  have hne : ψ x ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hnorm)
  have hmul : ψ (-x) * ψ x = 1 := by rw [← hψ.2.1 (-x) x, neg_add_cancel, hψ.1]
  have hstar : star (ψ x) * ψ x = 1 := by
    rw [RCLike.star_def, Complex.conj_mul', hnorm]
    simp
  exact mul_right_cancel₀ hne (hmul.trans hstar.symm)

/-- Complex conjugation preserves `IsConductorZeroAddChar`. -/
theorem IsConductorZeroAddChar.star {ψ : K → ℂ} (hψ : IsConductorZeroAddChar K ψ) :
    IsConductorZeroAddChar K (fun x ↦ star (ψ x)) := by
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hψ.2.2.2.2
  refine ⟨by simp [hψ.1], fun x y ↦ ?_, continuous_star.comp hψ.2.2.1, fun x hx ↦ ?_,
    ⟨x₀, hx₀_mem, ?_⟩⟩
  · dsimp only
    rw [hψ.2.1 x y, star_mul']
  · simp [hψ.2.2.2.1 x hx]
  · intro hst
    apply hx₀_ne
    simpa using congrArg Star.star hst

/-- Dilating a conductor-zero character by $\varpi^{-1}$ produces a depth-one ramified character. -/
theorem IsConductorZeroAddChar.shiftUniformizerInv {ψ : K → ℂ} (hψ : IsConductorZeroAddChar K ψ)
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    IsConductorOneAddChar K (fun x ↦ ψ (((ϖ⁻¹ : Kˣ) : K) * x)) := by
  have hq : (Nat.card 𝓀[K] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hϖ_pos : (0 : ℚ≥0) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
  have hϖ_abs : TauCeti.normalizedAbsoluteValue K ((ϖ⁻¹ : Kˣ) : K) = Nat.card 𝓀[K] := by
    rw [TauCeti.normalizedAbsoluteValue_coe, map_inv, hϖ, toAdd_inv, toAdd_ofAdd, neg_neg, zpow_one]
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hψ.2.2.2.2
  refine ⟨by simp [hψ.1], fun x y ↦ ?_, hψ.2.2.1.comp (continuous_const.mul continuous_id),
    fun x hx ↦ hψ.2.2.2.1 _ ?_, ⟨(ϖ : K) * x₀, ?_, ?_⟩⟩
  · dsimp only
    rw [mul_add, hψ.2.1]
  · rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, zpow_neg_one] at hx
    rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_zero, zpow_zero, map_mul,
      hϖ_abs]
    exact (mul_le_mul_of_nonneg_left hx hϖ_pos.le).trans_eq (mul_inv_cancel₀ hq)
  · rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg, zpow_one] at hx₀_mem
    have hϖ1 : TauCeti.normalizedAbsoluteValue K (ϖ : K) = (Nat.card 𝓀[K] : ℚ≥0)⁻¹ := by
      rw [TauCeti.normalizedAbsoluteValue_coe, hϖ, toAdd_ofAdd, zpow_neg_one]
    rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_zero, zpow_zero, map_mul, hϖ1]
    exact (mul_le_mul_of_nonneg_left hx₀_mem (inv_nonneg.mpr hϖ_pos.le)).trans_eq
      (inv_mul_cancel₀ hq)
  · dsimp only
    rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

end GeneralField

section LaurentProducers

private lemma surjective_valued_laurent (F : Type*) [Field F] :
    Function.Surjective (Valued.v : Valuation F⸨X⸩ ℤᵐ⁰) := by
  intro γ
  cases γ using WithZero.cases_on with
  | zero => exact ⟨0, map_zero _⟩
  | coe a =>
    refine ⟨HahnSeries.single (-a.toAdd) (1 : F), ?_⟩
    have hne : (HahnSeries.single (-a.toAdd) (1 : F) : F⸨X⸩) ≠ 0 :=
      HahnSeries.single_ne_zero one_ne_zero
    rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hne,
      HahnSeries.order_single one_ne_zero, neg_neg, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]

private lemma mem_valuationBall_laurent_iff (p : ℕ) [Fact p.Prime] (n : ℤ) (f : (ZMod p)⸨X⸩) :
    f ∈ TauCeti.valuationBall ((ZMod p)⸨X⸩) n ↔ ∀ m : ℤ, m < n → f.coeff m = 0 := by
  rw [TauCeti.mem_valuationBall_iff_inv_normalizedValuationWithZero_le,
    Valuation.normalizedValuationWithZero_eq_inv_of_surjective
      (Valued.v : Valuation ((ZMod p)⸨X⸩) ℤᵐ⁰) (surjective_valued_laurent (ZMod p)),
    inv_inv, LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]

private lemma stdAddChar_eq_exp_val (p : ℕ) [NeZero p] (a : ZMod p) :
    ZMod.stdAddChar (N := p) a = Complex.exp (2 * Real.pi * Complex.I * (a.val : ℝ) / p) := by
  have hcast : ((a.val : ℤ) : ZMod p) = a := by simp
  conv_lhs => rw [← hcast, ZMod.stdAddChar_coe]
  push_cast
  rfl

/-- `laurentUnramifiedAddChar p` is a conductor-zero additive character on `(ZMod p)⸨X⸩`. -/
theorem isConductorZeroAddChar_laurentUnramifiedAddChar (p : ℕ) [Fact p.Prime] :
    IsConductorZeroAddChar ((ZMod p)⸨X⸩) (laurentUnramifiedAddChar p) := by
  have hstd (f : (ZMod p)⸨X⸩) :
      laurentUnramifiedAddChar p f = ZMod.stdAddChar (N := p) (HahnSeries.coeff f (-1)) :=
    (stdAddChar_eq_exp_val p (HahnSeries.coeff f (-1))).symm
  have hadd (f g : (ZMod p)⸨X⸩) :
      laurentUnramifiedAddChar p (f + g) =
        laurentUnramifiedAddChar p f * laurentUnramifiedAddChar p g := by
    rw [hstd, hstd, hstd, HahnSeries.coeff_add, AddChar.map_add_eq_mul]
  have htriv (f : (ZMod p)⸨X⸩) (hf : f ∈ TauCeti.valuationBall ((ZMod p)⸨X⸩) 0) :
      laurentUnramifiedAddChar p f = 1 := by
    rw [hstd, (mem_valuationBall_laurent_iff p 0 f).mp hf (-1) (by omega),
      AddChar.map_zero_eq_one]
  refine ⟨?_, hadd, continuous_of_add_hom_ball hadd htriv, htriv, ?_⟩
  · rw [hstd, HahnSeries.coeff_zero, AddChar.map_zero_eq_one]
  · refine ⟨HahnSeries.single (-1) (1 : ZMod p), ?_, ?_⟩
    · rw [mem_valuationBall_laurent_iff]
      exact fun m hm ↦ HahnSeries.coeff_single_of_ne hm.ne
    · rw [hstd, HahnSeries.coeff_single_same]
      intro h1
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h1
      exact one_ne_zero (ZMod.injective_stdAddChar h1)

/-- Concrete `0`-hypothesis conductor-zero producer on `(ZMod 2)⸨X⸩`. -/
theorem isConductorZeroAddChar_dyadicLaurentAddChar :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    IsConductorZeroAddChar ((ZMod 2)⸨X⸩) dyadicLaurentAddChar := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isConductorZeroAddChar_laurentUnramifiedAddChar 2

/-- Concrete `0`-hypothesis conductor-zero producer on `(ZMod 3)⸨X⸩`. -/
theorem isConductorZeroAddChar_ternaryLaurentAddChar :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    IsConductorZeroAddChar ((ZMod 3)⸨X⸩) ternaryLaurentAddChar := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact isConductorZeroAddChar_laurentUnramifiedAddChar 3

/-- `laurentRamifiedAddChar p` is a depth-one ramified additive character on `(ZMod p)⸨X⸩`. -/
theorem isConductorOneAddChar_laurentRamifiedAddChar (p : ℕ) [Fact p.Prime] :
    IsConductorOneAddChar ((ZMod p)⸨X⸩) (laurentRamifiedAddChar p) := by
  have hstd (f : (ZMod p)⸨X⸩) :
      laurentRamifiedAddChar p f = ZMod.stdAddChar (N := p) (HahnSeries.coeff f 0) :=
    (stdAddChar_eq_exp_val p (HahnSeries.coeff f 0)).symm
  have hadd (f g : (ZMod p)⸨X⸩) :
      laurentRamifiedAddChar p (f + g) =
        laurentRamifiedAddChar p f * laurentRamifiedAddChar p g := by
    rw [hstd, hstd, hstd, HahnSeries.coeff_add, AddChar.map_add_eq_mul]
  have htriv (f : (ZMod p)⸨X⸩) (hf : f ∈ TauCeti.valuationBall ((ZMod p)⸨X⸩) 1) :
      laurentRamifiedAddChar p f = 1 := by
    rw [hstd, (mem_valuationBall_laurent_iff p 1 f).mp hf 0 (by omega),
      AddChar.map_zero_eq_one]
  refine ⟨?_, hadd, continuous_of_add_hom_ball hadd htriv, htriv, ?_⟩
  · rw [hstd, HahnSeries.coeff_zero, AddChar.map_zero_eq_one]
  · refine ⟨HahnSeries.single 0 (1 : ZMod p), ?_, ?_⟩
    · rw [mem_valuationBall_laurent_iff]
      exact fun m hm ↦ HahnSeries.coeff_single_of_ne hm.ne
    · rw [hstd, HahnSeries.coeff_single_same]
      intro h1
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h1
      exact one_ne_zero (ZMod.injective_stdAddChar h1)

/-- Concrete `0`-hypothesis depth-one ramified producer on `(ZMod 2)⸨X⸩`. -/
theorem isConductorOneAddChar_dyadicRamifiedAddChar :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    IsConductorOneAddChar ((ZMod 2)⸨X⸩) dyadicRamifiedAddChar := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isConductorOneAddChar_laurentRamifiedAddChar 2

/-- Concrete `0`-hypothesis depth-one ramified producer on `(ZMod 3)⸨X⸩`. -/
theorem isConductorOneAddChar_ternaryRamifiedAddChar :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    IsConductorOneAddChar ((ZMod 3)⸨X⸩) ternaryRamifiedAddChar := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact isConductorOneAddChar_laurentRamifiedAddChar 3

end LaurentProducers

section PadicProducers

private lemma padicTateAddChar_eq_of_mem_subring (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (N : ℕ)
    (hN : (p : ℚ_[p]) ^ N * x ∈ PadicInt.subring p) :
    padicTateAddChar p x =
      @ZMod.stdAddChar (p ^ N) ⟨pow_ne_zero N (Fact.out : p.Prime).ne_zero⟩
        ((PadicInt.appr (⟨(p : ℚ_[p]) ^ N * x, hN⟩ : ℤ_[p]) N : ℕ) : ZMod (p ^ N)) := by
  let n : ℕ := (min 0 x.valuation).natAbs
  have hn : ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1 := padic_pow_mul_norm_le_one p x
  have hn_le_N : n ≤ N := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [n]
    · have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have hprod : ‖(p : ℚ_[p]) ^ N * x‖ ≤ 1 := hN
      rw [norm_mul, Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation hx,
        ← zpow_add₀ (by positivity : (p : ℝ) ≠ 0)] at hprod
      have hle0 : -(N : ℤ) + (-x.valuation) ≤ 0 := by
        by_contra! hpos
        linarith [one_lt_zpow₀ hp1 hpos]
      dsimp only [n]
      omega
  set y_n : ℤ_[p] := ⟨(p : ℚ_[p]) ^ n * x, hn⟩
  set y_N : ℤ_[p] := ⟨(p : ℚ_[p]) ^ N * x, hN⟩
  have hy_rel : y_N = (p : ℤ_[p]) ^ (N - n) * y_n := by
    ext
    change (p : ℚ_[p]) ^ N * x = (p : ℚ_[p]) ^ (N - n) * ((p : ℚ_[p]) ^ n * x)
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hn_le_N]
  have happr_mod : PadicInt.appr y_N N ≡ p ^ (N - n) * PadicInt.appr y_n n [MOD p ^ N] := by
    rw [hy_rel]
    have h1 := PadicInt.appr_mul_modEq ((p : ℤ_[p]) ^ (N - n)) y_n N
    have h2 := PadicInt.appr_natCast_modEq (p := p) (p ^ (N - n)) N
    simp only [Nat.cast_pow] at h2
    have hm : (PadicInt.appr y_n N : ℤ) ≡ (PadicInt.appr y_n n : ℤ) [ZMOD (p ^ n : ℕ)] := by
      exact_mod_cast PadicInt.appr_modEq y_n hn_le_N
    have hdvd : ((p ^ N : ℕ) : ℤ) ∣
        ((p ^ (N - n) * PadicInt.appr y_n n : ℕ) : ℤ) -
          ((p ^ (N - n) * PadicInt.appr y_n N : ℕ) : ℤ) := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hm
      refine ⟨q, ?_⟩
      have hpow : (p : ℤ) ^ N = (p : ℤ) ^ (N - n) * (p : ℤ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hn_le_N]
      push_cast at hq ⊢
      rw [hpow, mul_assoc, ← hq]
      ring
    have h3 : p ^ (N - n) * PadicInt.appr y_n N ≡ p ^ (N - n) * PadicInt.appr y_n n [MOD p ^ N] :=
      Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd)
    exact h1.trans ((h2.mul_right (PadicInt.appr y_n N)).trans h3)
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ N) := ⟨pow_ne_zero N (Fact.out : p.Prime).ne_zero⟩
  change ZMod.stdAddChar (N := p ^ n) ((PadicInt.appr y_n n : ℕ) : ZMod (p ^ n)) =
    ZMod.stdAddChar (N := p ^ N) ((PadicInt.appr y_N N : ℕ) : ZMod (p ^ N))
  have hnat_eq : ((PadicInt.appr y_N N : ℕ) : ZMod (p ^ N)) =
      (((p ^ (N - n) * PadicInt.appr y_n n : ℕ) : ℤ) : ZMod (p ^ N)) := by
    have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr happr_mod
    rw [h1]
    simp
  rw [hnat_eq, ZMod.stdAddChar_coe]
  have hcast_n : ((PadicInt.appr y_n n : ℕ) : ZMod (p ^ n)) =
      ((PadicInt.appr y_n n : ℤ) : ZMod (p ^ n)) := by simp
  rw [hcast_n, ZMod.stdAddChar_coe]
  congr 1
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpow_c : (p : ℂ) ^ N = (p : ℂ) ^ (N - n) * (p : ℂ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hn_le_N]
  push_cast
  rw [hpow_c]
  field_simp [hp_ne]

/-- `padicTateAddChar p` is a conductor-zero additive character on $\mathbb{Q}_p$. -/
theorem isConductorZeroAddChar_padicTateAddChar (p : ℕ) [Fact p.Prime] :
    IsConductorZeroAddChar ℚ_[p] (padicTateAddChar p) := by
  have htriv (x : ℚ_[p]) (hx : x ∈ TauCeti.valuationBall ℚ_[p] 0) :
      padicTateAddChar p x = 1 := by
    rw [TauCeti.valuationBall_zero, SetLike.mem_coe, Padic.integerRing_eq_subring] at hx
    have hx_mem : (p : ℚ_[p]) ^ 0 * x ∈ PadicInt.subring p := by simpa using hx
    rw [padicTateAddChar_eq_of_mem_subring p x 0 hx_mem]
    have happr0 : PadicInt.appr (⟨(p : ℚ_[p]) ^ 0 * x, hx_mem⟩ : ℤ_[p]) 0 = 0 :=
      PadicInt.appr_zero_right _
    let _ : NeZero (p ^ 0) := ⟨pow_ne_zero 0 (Fact.out : p.Prime).ne_zero⟩
    rw [happr0, Nat.cast_zero, AddChar.map_zero_eq_one]
  have hadd (x y : ℚ_[p]) :
      padicTateAddChar p (x + y) = padicTateAddChar p x * padicTateAddChar p y := by
    let N : ℕ := max (min 0 x.valuation).natAbs (min 0 y.valuation).natAbs
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have hbound (z : ℚ_[p]) (hz_le : (min 0 z.valuation).natAbs ≤ N) :
        (p : ℚ_[p]) ^ N * z ∈ PadicInt.subring p := by
      change ‖(p : ℚ_[p]) ^ N * z‖ ≤ 1
      set k := (min 0 z.valuation).natAbs
      have hpow_le : ‖(p : ℚ_[p]) ^ (N - k)‖ ≤ 1 := by
        rw [Padic.norm_p_pow]
        exact zpow_le_one_of_nonpos₀ hp1 (by omega)
      rw [show (p : ℚ_[p]) ^ N * z = (p : ℚ_[p]) ^ (N - k) * ((p : ℚ_[p]) ^ k * z) by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hz_le], norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hpow_le).trans (padic_pow_mul_norm_le_one p z)
    have hNx := hbound x (le_max_left _ _)
    have hNy := hbound y (le_max_right _ _)
    have hNxy : (p : ℚ_[p]) ^ N * (x + y) ∈ PadicInt.subring p := by
      rw [mul_add]
      exact add_mem hNx hNy
    rw [padicTateAddChar_eq_of_mem_subring p (x + y) N hNxy,
      padicTateAddChar_eq_of_mem_subring p x N hNx, padicTateAddChar_eq_of_mem_subring p y N hNy]
    set zx : ℤ_[p] := ⟨(p : ℚ_[p]) ^ N * x, hNx⟩
    set zy : ℤ_[p] := ⟨(p : ℚ_[p]) ^ N * y, hNy⟩
    have hzxy : (⟨(p : ℚ_[p]) ^ N * (x + y), hNxy⟩ : ℤ_[p]) = zx + zy := by
      ext
      exact mul_add _ x y
    let _ : NeZero (p ^ N) := ⟨pow_ne_zero N (Fact.out : p.Prime).ne_zero⟩
    have hcast : ((PadicInt.appr (zx + zy) N : ℕ) : ZMod (p ^ N)) =
        ((PadicInt.appr zx N : ℕ) : ZMod (p ^ N)) + ((PadicInt.appr zy N : ℕ) : ZMod (p ^ N)) := by
      rw [← Nat.cast_add]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (PadicInt.appr_add_modEq zx zy N)
    rw [hzxy, hcast, AddChar.map_add_eq_mul]
  refine ⟨htriv 0 (TauCeti.zero_mem_valuationBall (K := ℚ_[p]) 0), hadd,
    continuous_of_add_hom_ball hadd htriv, htriv, ?_⟩
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨(p : ℚ_[p])⁻¹, ?_, ?_⟩
  · rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, Padic.natCard_residueField,
      neg_neg, zpow_one]
    have hval := Padic.toAdd_normalizedValuation_mk0_natCast_pow (p := p) 1 (by simpa using hp0)
    have hco := TauCeti.normalizedAbsoluteValue_coe ((Units.mk0 (p : ℚ_[p]) hp0)⁻¹)
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, map_inv, toAdd_inv, neg_neg] at hco
    simp only [pow_one] at hval
    have hp_val : (TauCeti.normalizedValuation ℚ_[p] (Units.mk0 (p : ℚ_[p]) hp0)).toAdd = 1 :=
      by simpa using hval
    rw [hco, hp_val, Padic.natCard_residueField, zpow_one]
  · have h1 : (p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹ ∈ PadicInt.subring p := by
      change ‖(p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹‖ ≤ 1
      rw [pow_one, mul_inv_cancel₀ hp0, norm_one]
    rw [padicTateAddChar_eq_of_mem_subring p (p : ℚ_[p])⁻¹ 1 h1]
    have hone : (⟨(p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹, h1⟩ : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) := by
      ext
      simp [hp0]
    have happr1 : PadicInt.appr ((1 : ℕ) : ℤ_[p]) 1 = 1 := by
      rw [PadicInt.appr_natCast, pow_one]
      exact Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt
    rw [hone, happr1]
    intro heq
    let _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 (Fact.out : p.Prime).ne_zero⟩
    have hzero : ((1 : ℕ) : ZMod (p ^ 1)) = 0 :=
      ZMod.injective_stdAddChar (heq.trans (AddChar.map_zero_eq_one _).symm)
    rw [pow_one, Nat.cast_one] at hzero
    exact one_ne_zero hzero

/-- Concrete `0`-hypothesis conductor-zero producer on $\mathbb{Q}_2$. -/
theorem isConductorZeroAddChar_dyadicPadicAddChar :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    IsConductorZeroAddChar ℚ_[2] dyadicPadicAddChar := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isConductorZeroAddChar_padicTateAddChar 2

/-- Concrete `0`-hypothesis conductor-zero producer on $\mathbb{Q}_3$. -/
theorem isConductorZeroAddChar_ternaryPadicAddChar :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    IsConductorZeroAddChar ℚ_[3] ternaryPadicAddChar := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact isConductorZeroAddChar_padicTateAddChar 3

end PadicProducers

end CharacterProducers

/-! ### Exact Nonarchimedean Haar Shell Orthogonality and Conductor Sharpness -/

section HaarShellOrthogonality

section UltrametricSphereShift

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Strict ultrametric translation invariance of valuation spheres: if $|x_0|_K < q_K^{-n}$, then
$x_0 + x \in S_K(n) \iff x \in S_K(n)$. -/
theorem shift_mem_valuationSphere_of_lt {n : ℤ} {x₀ x : K}
    (hx₀ : TauCeti.normalizedAbsoluteValue K x₀ < (Nat.card 𝓀[K] : ℚ≥0) ^ (-n)) :
    x₀ + x ∈ TauCeti.valuationSphere K n ↔ x ∈ TauCeti.valuationSphere K n := by
  have hultra (u v : K)
      (hu : TauCeti.normalizedAbsoluteValue K u < (Nat.card 𝓀[K] : ℚ≥0) ^ (-n))
      (hv : TauCeti.normalizedAbsoluteValue K v = (Nat.card 𝓀[K] : ℚ≥0) ^ (-n)) :
      TauCeti.normalizedAbsoluteValue K (u + v) = (Nat.card 𝓀[K] : ℚ≥0) ^ (-n) := by
    have hle : TauCeti.normalizedAbsoluteValue K (u + v) ≤ (Nat.card 𝓀[K] : ℚ≥0) ^ (-n) := by
      refine (TauCeti.isNonarchimedean_normalizedAbsoluteValue u v).trans ?_
      rw [hv]
      exact max_le hu.le le_rfl
    have hge : (Nat.card 𝓀[K] : ℚ≥0) ^ (-n) ≤ TauCeti.normalizedAbsoluteValue K (u + v) := by
      have htri := TauCeti.isNonarchimedean_normalizedAbsoluteValue (-u) (u + v)
      rw [show -u + (u + v) = v by ring, hv, normalizedAbsoluteValue_neg_local] at htri
      exact (le_max_iff.mp htri).resolve_left (not_le_of_gt hu)
    exact le_antisymm hle hge
  simp only [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq]
  refine ⟨fun hsum ↦ ?_, fun hx ↦ hultra x₀ x hx₀ hx⟩
  rw [show x = -x₀ + (x₀ + x) by ring]
  exact hultra (-x₀) (x₀ + x) (by rwa [normalizedAbsoluteValue_neg_local]) hsum

/-- Conductor zero and depth one are mutually exclusive on every nonarchimedean local field. -/
theorem not_isConductorZeroAddChar_of_isConductorOneAddChar {ψ : K → ℂ}
    (hψ : IsConductorOneAddChar K ψ) : ¬ IsConductorZeroAddChar K ψ := by
  intro h0
  obtain ⟨x₀, hx₀, hne⟩ := hψ.2.2.2.2
  exact hne (h0.2.2.2.1 x₀ hx₀)

end UltrametricSphereShift

section ShellIntegrals

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Every fractional valuation ball $B_K(n)$ is Borel measurable in $K$. -/
lemma measurableSet_valuationBall (n : ℤ) :
    MeasurableSet (TauCeti.valuationBall K n) :=
  (isOpen_valuationBall n).measurableSet

/-- Every valuation sphere $S_K(n)$ is Borel measurable in $K$. -/
lemma measurableSet_valuationSphere (n : ℤ) :
    MeasurableSet (TauCeti.valuationSphere K n) := by
  rw [TauCeti.valuationSphere_eq_sdiff]
  exact (measurableSet_valuationBall n).diff (measurableSet_valuationBall (n + 1))

/-- Every continuous complex-valued function on $K$ is Haar-integrable on $B_K(n)$. -/
lemma integrableOn_valuationBall_of_continuous {f : K → ℂ} (hf : Continuous f) (n : ℤ) :
    IntegrableOn f (TauCeti.valuationBall K n) (TauCeti.localAddHaar K) :=
  hf.continuousOn.integrableOn_compact (isCompact_valuationBall n)

/-- Every continuous complex-valued function on $K$ is Haar-integrable on $S_K(n)$. -/
lemma integrableOn_valuationSphere_of_continuous {f : K → ℂ} (hf : Continuous f) (n : ℤ) :
    IntegrableOn f (TauCeti.valuationSphere K n) (TauCeti.localAddHaar K) := by
  rw [TauCeti.valuationSphere_eq_sdiff]
  exact (integrableOn_valuationBall_of_continuous hf n).mono_set sdiff_subset

/-- Pushforward of `TauCeti.localAddHaar K` under multiplication by $u \in K^\times$. -/
lemma map_smul_localAddHaar_eq (u : Kˣ) :
    (TauCeti.localAddHaar K).map (Homeomorph.smulOfNeZero (u : K) u.ne_zero) =
      (TauCeti.normalizedAbsoluteValue K ((u⁻¹ : Kˣ) : K) : ℝ≥0∞) • TauCeti.localAddHaar K := by
  let e : K ≃ₜ K := Homeomorph.smulOfNeZero (u : K) u.ne_zero
  ext S hS
  have hpre : e ⁻¹' S = ((u⁻¹ : Kˣ) : K) • S := by
    ext x
    simp only [mem_preimage, mem_smul_set, e, Homeomorph.smulOfNeZero_apply]
    refine ⟨fun h ↦ ⟨(u : K) • x, h, ?_⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
    · rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    · subst hxy
      rwa [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  rw [Measure.map_apply e.continuous.measurable hS, hpre,
    TauCeti.addHaar_smul_units (TauCeti.localAddHaar K), _root_.smul_apply, smul_eq_mul]

/-- Translation orthogonality for a Haar-integrable character on an $x_0$-invariant measurable
subset $S \subseteq K$. -/
theorem setIntegral_eq_zero_of_shift_invariant {S : Set K} (hS : MeasurableSet S)
    {ψ : K → ℂ} (hint : IntegrableOn ψ S (TauCeti.localAddHaar K))
    (hadd : ∀ x y : K, ψ (x + y) = ψ x * ψ y) {x₀ : K}
    (hinv : ∀ x : K, x₀ + x ∈ S ↔ x ∈ S) (hne : ψ x₀ ≠ 1) :
    ∫ x in S, ψ x ∂(TauCeti.localAddHaar K) = 0 := by
  have hint_ind : Integrable (S.indicator ψ) (TauCeti.localAddHaar K) :=
    (integrable_indicator_iff hS).mpr hint
  rw [← MeasureTheory.integral_indicator hS]
  have hpt (x : K) : S.indicator ψ (x₀ + x) = ψ x₀ * S.indicator ψ x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem ((hinv x).mpr hx), Set.indicator_of_mem hx, hadd x₀ x]
    · rw [Set.indicator_of_notMem (fun h ↦ hx ((hinv x).mp h)), Set.indicator_of_notMem hx,
        mul_zero]
  have hzero : ∫ x, (ψ x₀ * S.indicator ψ x - S.indicator ψ x) ∂(TauCeti.localAddHaar K) = 0 := by
    rw [integral_sub (hint_ind.const_mul (ψ x₀)) hint_ind]
    simp_rw [← hpt]
    rw [integral_add_left_eq_self (S.indicator ψ) x₀, sub_self]
  simp_rw [ ← sub_one_mul (ψ x₀) (S.indicator ψ _)] at hzero
  rw [integral_const_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

/-- **Haar shell integral on $B_K(0) = \mathcal{O}_K$:** $\int_{B_K(0)} \psi\,d\mu_K = 1$. -/
theorem setIntegral_conductorZero_ball_zero {ψ : K → ℂ} (hψ : IsConductorZeroAddChar K ψ) :
    ∫ x in TauCeti.valuationBall K 0, ψ x ∂(TauCeti.localAddHaar K) = 1 := by
  rw [setIntegral_congr_fun (measurableSet_valuationBall 0) (fun x hx ↦ hψ.2.2.2.1 x hx),
    setIntegral_const, Measure.real, TauCeti.valuationBall_zero, TauCeti.localAddHaar_integer,
    ENNReal.toReal_one, one_smul]

/-- **Haar shell integral on $B_K(-1) = \mathfrak{p}_K^{-1}$:**
$\int_{B_K(-1)} \psi\,d\mu_K = 0$. -/
theorem setIntegral_conductorZero_ball_neg_one {ψ : K → ℂ} (hψ : IsConductorZeroAddChar K ψ) :
    ∫ x in TauCeti.valuationBall K (-1), ψ x ∂(TauCeti.localAddHaar K) = 0 := by
  obtain ⟨x₀, hx₀, hne⟩ := hψ.2.2.2.2
  refine setIntegral_eq_zero_of_shift_invariant (measurableSet_valuationBall (-1))
    (integrableOn_valuationBall_of_continuous hψ.2.2.1 (-1))
    hψ.2.1 (fun x ↦ ⟨fun h ↦ ?_, fun h ↦ add_mem_valuationBall hx₀ h⟩) hne
  rw [show x = -x₀ + (x₀ + x) by ring]
  exact add_mem_valuationBall (neg_mem_valuationBall hx₀) h

/-- **Haar shell integral on $S_K(-1)$:** $\int_{S_K(-1)} \psi\,d\mu_K = -1$. -/
theorem setIntegral_conductorZero_sphere_neg_one {ψ : K → ℂ} (hψ : IsConductorZeroAddChar K ψ) :
    ∫ x in TauCeti.valuationSphere K (-1), ψ x ∂(TauCeti.localAddHaar K) = -1 := by
  have hsub : TauCeti.valuationBall K 0 ⊆ TauCeti.valuationBall K (-1) :=
    fun _ hx ↦ hx.elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr (by omega)).trans h)
  have hunion : TauCeti.valuationSphere K (-1) ∪ TauCeti.valuationBall K 0 =
      TauCeti.valuationBall K (-1) := by
    rw [TauCeti.valuationSphere_eq_sdiff (-1), show (-1 : ℤ) + 1 = 0 by ring]
    exact sdiff_union_of_subset hsub
  have hdisj : Disjoint (TauCeti.valuationSphere K (-1)) (TauCeti.valuationBall K 0) := by
    rw [TauCeti.valuationSphere_eq_sdiff (-1), show (-1 : ℤ) + 1 = 0 by ring]
    exact disjoint_sdiff_self_left
  have hint_big := integrableOn_valuationBall_of_continuous hψ.2.2.1 (-1)
  have hsp_sub : TauCeti.valuationSphere K (-1) ⊆ TauCeti.valuationBall K (-1) := by
    rw [← hunion]
    exact subset_union_left
  have hsum := MeasureTheory.setIntegral_union hdisj (measurableSet_valuationBall 0)
    (hint_big.mono_set hsp_sub) (hint_big.mono_set hsub)
  rw [hunion, setIntegral_conductorZero_ball_neg_one hψ,
    setIntegral_conductorZero_ball_zero hψ] at hsum
  linear_combination -hsum

/-- **Haar shell integral on $S_K(-k)$ for $k \ge 2$:** $\int_{S_K(-k)} \psi\,d\mu_K = 0$. -/
theorem setIntegral_conductorZero_sphere_neg_ge_two {ψ : K → ℂ} (hψ : IsConductorZeroAddChar K ψ)
    {k : ℕ} (hk : 2 ≤ k) :
    ∫ x in TauCeti.valuationSphere K (-(k : ℤ)), ψ x ∂(TauCeti.localAddHaar K) = 0 := by
  obtain ⟨x₀, hx₀, hne⟩ := hψ.2.2.2.2
  rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg, zpow_one] at hx₀
  have hq1 : (1 : ℚ≥0) < Nat.card 𝓀[K] :=
    by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hx₀_lt : TauCeti.normalizedAbsoluteValue K x₀ < (Nat.card 𝓀[K] : ℚ≥0) ^ (-(-(k : ℤ))) := by
    rw [neg_neg]
    exact hx₀.trans_lt (by simpa using zpow_lt_zpow_right₀ hq1 (by omega : (1 : ℤ) < (k : ℤ)))
  exact setIntegral_eq_zero_of_shift_invariant (measurableSet_valuationSphere (-(k : ℤ)))
    (integrableOn_valuationSphere_of_continuous hψ.2.2.1 (-(k : ℤ)))
    hψ.2.1 (fun x ↦ shift_mem_valuationSphere_of_lt hx₀_lt) hne

/-- **Scaled Haar shell integral on $S_K(-(m + 1))$:** for any uniformizer $\varpi \in K^\times$
and $m \in \mathbb{N}$, $\int_{S_K(-(m + 1))} \psi(\varpi^m x)\,d\mu_K(x) = -q_K^m$. -/
theorem setIntegral_conductorZero_sphere_pow_mul {ψ : K → ℂ} (hψ : IsConductorZeroAddChar K ψ)
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (m : ℕ) :
    ∫ x in TauCeti.valuationSphere K (-((m + 1 : ℕ) : ℤ)),
      ψ (((ϖ ^ m : Kˣ) : K) * x) ∂(TauCeti.localAddHaar K) = -((Nat.card 𝓀[K] : ℂ) ^ m) := by
  have hq0 : (Nat.card 𝓀[K] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hϖm_abs : TauCeti.normalizedAbsoluteValue K ((ϖ ^ m : Kˣ) : K) =
      ((Nat.card 𝓀[K] : ℚ≥0) ^ (m : ℤ))⁻¹ := by
    rw [← zpow_natCast, TauCeti.normalizedAbsoluteValue_coe,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd, zpow_neg]
  let u : Kˣ := ϖ ^ m
  let e : K ≃ₜ K := Homeomorph.smulOfNeZero (u : K) u.ne_zero
  have himg_sp : e ⁻¹' TauCeti.valuationSphere K (-1) =
      TauCeti.valuationSphere K (-((m + 1 : ℕ) : ℤ)) := by
    ext x
    simp only [mem_preimage, e, Homeomorph.smulOfNeZero_apply, smul_eq_mul,
      TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq, map_mul]
    dsimp only [u]
    rw [hϖm_abs, neg_neg, zpow_one, neg_neg, ← zpow_neg,
      show (-(m : ℤ)) = 1 - ((m + 1 : ℕ) : ℤ) by omega, zpow_sub₀ hq0, zpow_one]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul := congrArg ((Nat.card 𝓀[K] : ℚ≥0) ^ ((m + 1 : ℕ) : ℤ) * ·) h
      rw [← mul_assoc, mul_div_cancel₀ _ (zpow_ne_zero _ hq0), mul_comm] at hmul
      exact mul_right_cancel₀ hq0 hmul
    · rw [h, div_mul_cancel₀ _ (zpow_ne_zero _ hq0)]
  rw [← himg_sp, ← MeasureTheory.integral_indicator
    ((measurableSet_valuationSphere (-1)).preimage e.continuous.measurable)]
  have hind_eq : (e ⁻¹' TauCeti.valuationSphere K (-1)).indicator
      (fun x ↦ ψ (((ϖ ^ m : Kˣ) : K) * x)) =
      fun x ↦ (TauCeti.valuationSphere K (-1)).indicator ψ (e x) := by
    ext x
    by_cases hx : e x ∈ TauCeti.valuationSphere K (-1)
    · have hx' : x ∈ e ⁻¹' TauCeti.valuationSphere K (-1) := hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
      rfl
    · have hx' : x ∉ e ⁻¹' TauCeti.valuationSphere K (-1) := hx
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  have hu_inv : (TauCeti.normalizedAbsoluteValue K ((u⁻¹ : Kˣ) : K) : ℝ≥0∞) =
      (Nat.card 𝓀[K] : ℝ≥0∞) ^ m := by
    have h1 : TauCeti.normalizedAbsoluteValue K ((u⁻¹ : Kˣ) : K) = (Nat.card 𝓀[K] : ℚ≥0) ^ m := by
      rw [TauCeti.normalizedAbsoluteValue_coe, map_inv, toAdd_inv, neg_neg]
      dsimp only [u]
      rw [← zpow_natCast, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd,
        zpow_natCast]
    change (((TauCeti.normalizedAbsoluteValue K ((u⁻¹ : Kˣ) : K) : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = _
    rw [h1, NNRat.cast_pow, NNRat.cast_natCast, ENNReal.coe_pow, ENNReal.coe_natCast]
  rw [hind_eq, ← e.measurableEmbedding.integral_map, map_smul_localAddHaar_eq u, hu_inv,
    integral_smul_measure,
    MeasureTheory.integral_indicator (measurableSet_valuationSphere (-1)),
    setIntegral_conductorZero_sphere_neg_one hψ, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ← Complex.coe_smul]
  push_cast
  ring

end ShellIntegrals

/-- Unconditional multi-field witness for conductor-zero shell orthogonality on `(ZMod 2)⸨X⸩`,
`(ZMod 3)⸨X⸩`, and $\mathbb{Q}_2$. -/
theorem exists_unramifiedAddChar_shell_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : MeasurableSpace ((ZMod 2)⸨X⸩) := borel ((ZMod 2)⸨X⸩)
    have _ : BorelSpace ((ZMod 2)⸨X⸩) := ⟨rfl⟩
    let _ : MeasurableSpace ((ZMod 3)⸨X⸩) := borel ((ZMod 3)⸨X⸩)
    have _ : BorelSpace ((ZMod 3)⸨X⸩) := ⟨rfl⟩
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    (∫ x in TauCeti.valuationBall ((ZMod 2)⸨X⸩) 0, dyadicLaurentAddChar x
        ∂(TauCeti.localAddHaar ((ZMod 2)⸨X⸩)) = 1) ∧
      (∫ x in TauCeti.valuationSphere ((ZMod 3)⸨X⸩) (-1), ternaryLaurentAddChar x
        ∂(TauCeti.localAddHaar ((ZMod 3)⸨X⸩)) = -1) ∧
      (∫ x in TauCeti.valuationSphere ℚ_[2] (-2), dyadicPadicAddChar x
        ∂(TauCeti.localAddHaar ℚ_[2]) = 0) ∧
      ¬ IsConductorZeroAddChar ((ZMod 2)⸨X⸩) dyadicRamifiedAddChar := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : MeasurableSpace ((ZMod 2)⸨X⸩) := borel ((ZMod 2)⸨X⸩)
  have _ : BorelSpace ((ZMod 2)⸨X⸩) := ⟨rfl⟩
  let _ : MeasurableSpace ((ZMod 3)⸨X⸩) := borel ((ZMod 3)⸨X⸩)
  have _ : BorelSpace ((ZMod 3)⸨X⸩) := ⟨rfl⟩
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  refine ⟨setIntegral_conductorZero_ball_zero isConductorZeroAddChar_dyadicLaurentAddChar,
    setIntegral_conductorZero_sphere_neg_one isConductorZeroAddChar_ternaryLaurentAddChar, ?_,
    not_isConductorZeroAddChar_of_isConductorOneAddChar isConductorOneAddChar_dyadicRamifiedAddChar⟩
  exact setIntegral_conductorZero_sphere_neg_ge_two isConductorZeroAddChar_dyadicPadicAddChar
    (k := 2) (by omega)

end HaarShellOrthogonality

end AutomorphicForm.LanglandsShahidi.CasselmanShalika

end
