module

public import PaperLib.NumberTheory.LocalField.LocalFourier
public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Support

/-!
# Non-Archimedean 1D Local Fourier Transform and Radial Kernel

This module develops the one-dimensional non-Archimedean local Fourier transform relative to
an arbitrary smooth nontrivial unitary additive character $\alpha \in \widehat{K} \setminus \{1\}$
and its self-dual additive Haar measure $\nu_\alpha = q_K^{c(\alpha)/2} \mu_K$, together with
the locally integrable radial kernel $J_K(x) = \log \lvert x \rvert_K / \log q_K = -v_K(x)$
on a non-Archimedean local field $K$.

## Main declarations

* `HeckeAnalytic.addCharMul`, `HeckeAnalytic.addCharConductor`,
  `HeckeAnalytic.addCharConductor_addCharMul`: character dilation and conductor arithmetic.
* `HeckeAnalytic.selfDualAddHaar`, `HeckeAnalytic.selfDualAddHaar_addCharMul`:
  self-dual additive Haar measure and its scaling law under character dilation.
* `HeckeAnalytic.localFourier1D`, `HeckeAnalytic.localFourier1D_mem_localSchwartz`,
  `HeckeAnalytic.localFourier1D_inversion`, `HeckeAnalytic.integral_localFourier1D_mul_eq`:
  1D local Fourier transform on $C_c^\infty(K)$, inversion, and self-adjointness.
* `HeckeAnalytic.nonarchJ`, `HeckeAnalytic.locallyIntegrable_nonarchJ`,
  `HeckeAnalytic.integrable_nonarchJ_mul_localSchwartz`,
  `HeckeAnalytic.setIntegral_nonarchJ_valuationBall`: the radial kernel $J_K$, local
  integrability, and exact integrals on valuation balls.
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise Real

namespace HeckeAnalytic

/-! ### Self-Dual Measure, 1D Fourier Transform, and Conductor Arithmetic -/

section NonArchimedeanAddCharMul

/-- Pre-composing an additive character $\psi$ with multiplication by $a \in K$:
$(a \cdot \psi)(x) = \psi(a x)$. -/
def addCharMul {K : Type*} [Ring K] (ψ : AddChar K ℂ) (a : K) : AddChar K ℂ :=
  ψ.compAddMonoidHom (AddMonoidHom.mulLeft a)

@[simp, grind =]
theorem addCharMul_apply {K : Type*} [Ring K] (ψ : AddChar K ℂ) (a x : K) :
    addCharMul ψ a x = ψ (a * x) := rfl

/-- The 1D local Fourier transform on $K$ relative to $\psi$ and an additive measure $\nu$:
$\mathcal{F}_{\psi,\nu} f(y) = \int_K f(x)\,\psi(x y)\,d\nu(x)$. -/
noncomputable def localFourier1D {K : Type*} [Ring K] [MeasurableSpace K]
    (ψ : AddChar K ℂ) (ν : Measure K) (f : K → ℂ) (y : K) : ℂ :=
  ∫ x, f x * ψ (x * y) ∂ν

/-- Definitional formula for `localFourier1D`. -/
theorem localFourier1D_def {K : Type*} [Ring K] [MeasurableSpace K]
    (ψ : AddChar K ℂ) (ν : Measure K) (f : K → ℂ) (y : K) :
    localFourier1D ψ ν f y = ∫ x, f x * ψ (x * y) ∂ν := rfl

/-- Scalar homogeneity of `localFourier1D`. -/
theorem localFourier1D_smul {K : Type*} [Ring K] [MeasurableSpace K]
    (ψ : AddChar K ℂ) (ν : Measure K) (c : ℂ) (f : K → ℂ) :
    localFourier1D ψ ν (c • f) = c • localFourier1D ψ ν f := by
  ext y
  rw [localFourier1D_def, Pi.smul_apply, localFourier1D_def, smul_eq_mul, ← integral_const_mul]
  congr 1; ext x; simp [mul_assoc]

/-- Evaluation at $0$: $\mathcal{F}_{\psi,\nu} f(0) = \int_K f\,d\nu$. -/
theorem localFourier1D_zero {K : Type*} [Ring K] [MeasurableSpace K]
    (ψ : AddChar K ℂ) (ν : Measure K) (f : K → ℂ) :
    localFourier1D ψ ν f 0 = ∫ x, f x ∂ν := by
  simp [localFourier1D_def]

end NonArchimedeanAddCharMul

section NonArchimedeanFourier1D

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Coercion of `((Nat.card 𝓀[K] : ℝ≥0∞) ^ m).toReal` to `(Nat.card 𝓀[K] : ℝ) ^ m`. -/
lemma toReal_zpow_natCard (m : ℤ) :
    (((Nat.card 𝓀[K] : ℝ≥0∞) ^ m)).toReal = (Nat.card 𝓀[K] : ℝ) ^ m := by
  have hq_nn : ((Nat.card 𝓀[K] : ℝ≥0) : ℝ≥0∞) = (Nat.card 𝓀[K] : ℝ≥0∞) := rfl
  rw [← hq_nn]
  cases m with
  | ofNat n =>
    change (((Nat.card 𝓀[K] : ℝ≥0) : ℝ≥0∞) ^ (n : ℤ)).toReal = (Nat.card 𝓀[K] : ℝ) ^ (n : ℤ)
    rw [zpow_natCast, zpow_natCast, ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_natCast]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.coe_toReal, NNReal.coe_natCast]

/-- The exact conductor $c \in \mathbb{Z}$ of a smooth nontrivial unitary additive character
$\psi$ on $K$: $\psi = 1$ on $B_K(c)$ and $\psi \not\equiv 1$ on $B_K(c - 1)$. -/
noncomputable def addCharConductor {ψ : AddChar K ℂ}
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) : ℤ :=
  Classical.choose hψ.exists_conductor

/-- $\psi$ is trivial on the valuation ball of depth `addCharConductor hψ`. -/
theorem apply_eq_one_of_mem_valuationBall_conductor {ψ : AddChar K ℂ}
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) {x : K}
    (hx : x ∈ TauCeti.valuationBall K (addCharConductor hψ)) :
    ψ x = 1 :=
  (Classical.choose_spec hψ.exists_conductor).1 x hx

/-- $\psi$ is nontrivial on the valuation ball of depth `addCharConductor hψ - 1`. -/
theorem exists_mem_valuationBall_conductor_sub_one_ne_one {ψ : AddChar K ℂ}
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) :
    ∃ x ∈ TauCeti.valuationBall K (addCharConductor hψ - 1), ψ x ≠ 1 :=
  (Classical.choose_spec hψ.exists_conductor).2

/-- Uniqueness of the exact conductor of $\psi$. -/
theorem addCharConductor_eq_of_spec {ψ : AddChar K ℂ}
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) {c : ℤ}
    (htriv : ∀ x ∈ TauCeti.valuationBall K c, ψ x = 1)
    (hnontriv : ∃ x ∈ TauCeti.valuationBall K (c - 1), ψ x ≠ 1) :
    addCharConductor hψ = c := by
  set c₀ := addCharConductor hψ
  have htriv₀ : ∀ x ∈ TauCeti.valuationBall K c₀, ψ x = 1 :=
    fun _ hx ↦ apply_eq_one_of_mem_valuationBall_conductor hψ hx
  have hnontriv₀ := exists_mem_valuationBall_conductor_sub_one_ne_one hψ
  have hle1 : c₀ ≤ c := by
    by_contra hgt
    push Not at hgt
    rcases hnontriv₀ with ⟨x, hx, hne⟩
    have hx' : x ∈ TauCeti.valuationBall K c := by
      rcases hx with rfl | h
      · exact TauCeti.zero_mem_valuationBall c
      · exact Or.inr ((WithZero.exp_le_exp.mpr (by omega : c ≤ c₀ - 1)).trans h)
    exact hne (htriv x hx')
  have hle2 : c ≤ c₀ := by
    by_contra hgt
    push Not at hgt
    rcases hnontriv with ⟨x, hx, hne⟩
    have hx' : x ∈ TauCeti.valuationBall K c₀ := by
      rcases hx with rfl | h
      · exact TauCeti.zero_mem_valuationBall c₀
      · exact Or.inr ((WithZero.exp_le_exp.mpr (by omega : c₀ ≤ c - 1)).trans h)
    exact hne (htriv₀ x hx')
  omega

/-- Dilating a smooth nontrivial unitary additive character by $a \in K^\times$ gives another
smooth nontrivial unitary additive character. -/
theorem isSmoothUnitaryAddChar_addCharMul {ψ : AddChar K ℂ}
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) (a : Kˣ) :
    TauCeti.IsSmoothUnitaryAddChar (addCharMul ψ (a : K)) := by
  rw [TauCeti.isSmoothUnitaryAddChar_iff] at hψ ⊢
  obtain ⟨x₀, hx₀⟩ := hψ.2.2
  refine ⟨hψ.1.comp (continuous_const.mul continuous_id), fun x ↦ hψ.2.1 ((a : K) * x),
    ((a⁻¹ : Kˣ) : K) * x₀, ?_⟩
  change ψ ((a : K) * (((a⁻¹ : Kˣ) : K) * x₀)) ≠ 1
  rwa [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- Multiplication by $a \in K^\times$ maps $B_K(m - v_K(a))$ onto $B_K(m)$. -/
theorem mul_mem_valuationBall_iff (a : Kˣ) (m : ℤ) (x : K) :
    (a : K) * x ∈ TauCeti.valuationBall K m ↔
      x ∈ TauCeti.valuationBall K (m - (TauCeti.normalizedValuation K a).toAdd) := by
  have hq_pos : (0 : ℚ≥0) < (Nat.card 𝓀[K] : ℚ≥0) := Nat.cast_pos.mpr Nat.card_pos
  have ha_abs : TauCeti.normalizedAbsoluteValue K (a : K) =
      (Nat.card 𝓀[K] : ℚ≥0) ^ (-(TauCeti.normalizedValuation K a).toAdd) :=
    TauCeti.normalizedAbsoluteValue_coe a
  rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le,
    TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, map_mul, ha_abs]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h
      (zpow_nonneg hq_pos.le (TauCeti.normalizedValuation K a).toAdd)
    rw [← mul_assoc, ← zpow_add₀ hq_pos.ne', add_neg_cancel, zpow_zero, one_mul,
      ← zpow_add₀ hq_pos.ne', show (TauCeti.normalizedValuation K a).toAdd + -m =
        -(m - (TauCeti.normalizedValuation K a).toAdd) by ring] at hmul
    exact hmul
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h
      (zpow_nonneg hq_pos.le (-(TauCeti.normalizedValuation K a).toAdd))
    rw [← zpow_add₀ hq_pos.ne', show -(TauCeti.normalizedValuation K a).toAdd +
        -(m - (TauCeti.normalizedValuation K a).toAdd) = -m by ring] at hmul
    exact hmul

/-- Conductor shift under dilation: the conductor of $x \mapsto \psi(a x)$ is
$c(\psi) - v_K(a)$. -/
theorem addCharConductor_addCharMul {ψ : AddChar K ℂ}
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) (a : Kˣ) :
    addCharConductor (isSmoothUnitaryAddChar_addCharMul hψ a) =
      addCharConductor hψ - (TauCeti.normalizedValuation K a).toAdd := by
  apply addCharConductor_eq_of_spec
  · intro x hx
    rw [addCharMul_apply]
    exact apply_eq_one_of_mem_valuationBall_conductor hψ ((mul_mem_valuationBall_iff a _ x).mpr hx)
  · obtain ⟨y, hy, hne⟩ := exists_mem_valuationBall_conductor_sub_one_ne_one hψ
    refine ⟨((a⁻¹ : Kˣ) : K) * y, ?_, ?_⟩
    · rw [show addCharConductor hψ - (TauCeti.normalizedValuation K a).toAdd - 1 =
          (addCharConductor hψ - 1) - (TauCeti.normalizedValuation K a).toAdd by ring,
        ← mul_mem_valuationBall_iff a]
      rwa [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    · rw [addCharMul_apply, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      exact hne

/-- Every valuation ball $B_K(n)$ is open in $K$. -/
lemma isOpen_valuationBall_aux (n : ℤ) : IsOpen (TauCeti.valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [TauCeti.valuationBall_eq_smul_integer hϖ n]
  exact Valuation.isOpen_integer.smul₀ ((ϖ ^ n : Kˣ).ne_zero)

/-- Every valuation ball $B_K(n)$ is compact in $K$. -/
lemma isCompact_valuationBall_aux (n : ℤ) : IsCompact (TauCeti.valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [TauCeti.valuationBall_eq_smul_integer hϖ n]
  exact (IsNonarchimedeanLocalField.isCompact_closedBall K 1).image (continuous_const_smul _)

/-- Every valuation sphere $S_K(n)$ is open in $K$. -/
lemma isOpen_valuationSphere_aux (n : ℤ) : IsOpen (TauCeti.valuationSphere K n) := by
  rw [TauCeti.valuationSphere_eq_sdiff]
  exact (isOpen_valuationBall_aux n).sdiff (isCompact_valuationBall_aux (n + 1)).isClosed

variable [MeasurableSpace K] [BorelSpace K]

/-- The self-dual additive Haar measure $\nu_\psi = q_K^{c(\psi)/2}\,\mu_K$ on $K$ relative to
$\psi$. -/
noncomputable def selfDualAddHaar {ψ : AddChar K ℂ}
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) : Measure K :=
  ENNReal.ofReal (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ (addCharConductor hψ))) •
    TauCeti.localAddHaar K

/-- Definitional formula for `selfDualAddHaar`. -/
theorem selfDualAddHaar_def {ψ : AddChar K ℂ} (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) :
    selfDualAddHaar hψ =
      ENNReal.ofReal (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ (addCharConductor hψ))) •
        TauCeti.localAddHaar K :=
  rfl

/-- `selfDualAddHaar hψ` is an additive Haar measure on $K$. -/
instance instIsAddHaarMeasureSelfDualAddHaar {ψ : AddChar K ℂ}
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) : (selfDualAddHaar hψ).IsAddHaarMeasure := by
  have hq : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hpos : 0 < Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ (addCharConductor hψ)) :=
    Real.sqrt_pos.mpr (zpow_pos hq _)
  have hne : (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ (addCharConductor hψ))).toNNReal ≠ 0 := by
    intro h0
    have := congrArg NNReal.toReal h0
    rw [Real.coe_toNNReal _ hpos.le, NNReal.coe_zero] at this
    exact hpos.ne' this
  have hcast :
      ENNReal.ofReal (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ (addCharConductor hψ))) =
        ((Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ (addCharConductor hψ))).toNNReal : ℝ≥0∞) := rfl
  rw [selfDualAddHaar_def, hcast]
  exact IsAddHaarMeasure.nnreal_smul (TauCeti.localAddHaar K) hne

/-- The real volume of a valuation ball $B_K(n)$ under `selfDualAddHaar hψ` is
$q_K^{c/2 - n}$. -/
theorem selfDualAddHaar_real_valuationBall {ψ : AddChar K ℂ}
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) (n : ℤ) :
    (selfDualAddHaar hψ).real (TauCeti.valuationBall K n) =
      Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ (addCharConductor hψ)) *
        (Nat.card 𝓀[K] : ℝ) ^ (-n : ℤ) := by
  rw [Measure.real, selfDualAddHaar_def, smul_apply, smul_eq_mul,
    TauCeti.localAddHaar_valuationBall, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), toReal_zpow_natCard]

/-- Scaling law for the self-dual measure under character dilation $\alpha'(x) = \alpha(a x)$:
$\nu_{\alpha'} = \lvert a \rvert_K^{1/2}\,\nu_\alpha$. -/
theorem selfDualAddHaar_addCharMul {ψ : AddChar K ℂ} (hψ : TauCeti.IsSmoothUnitaryAddChar ψ)
    (a : Kˣ) :
    selfDualAddHaar (isSmoothUnitaryAddChar_addCharMul hψ a) =
      ENNReal.ofReal (Real.sqrt (TauCeti.normalizedAbsoluteValue K (a : K) : ℝ)) •
        selfDualAddHaar hψ := by
  have hq : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [selfDualAddHaar_def, selfDualAddHaar_def, addCharConductor_addCharMul hψ a,
    smul_smul, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 2
  rw [← Real.sqrt_mul (NNRat.cast_nonneg _), TauCeti.normalizedAbsoluteValue_coe,
    NNRat.cast_zpow, NNRat.cast_natCast, ← zpow_add₀ hq.ne']
  congr 2; ring

/-- Exact character-orthogonality integral on a valuation ball $B_K(n)$:
$\int_{B_K(n)} \psi(xy)\,d\nu(x) = \nu^{\mathrm{real}}(B_K(n)) \cdot \mathbf{1}_{B_K(c - n)}(y)$. -/
theorem setIntegral_valuationBall_addChar {ψ : AddChar K ℂ}
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) (ν : Measure K) [ν.IsAddHaarMeasure]
    (n : ℤ) (y : K) :
    ∫ x in TauCeti.valuationBall K n, ψ (x * y) ∂ν =
      (TauCeti.valuationBall K (addCharConductor hψ - n)).indicator
        (fun _ ↦ (ν.real (TauCeti.valuationBall K n) : ℂ)) y := by
  set c := addCharConductor hψ
  have htriv : ∀ z ∈ TauCeti.valuationBall K c, ψ z = 1 :=
    fun _ hz ↦ apply_eq_one_of_mem_valuationBall_conductor hψ hz
  have hnontriv := exists_mem_valuationBall_conductor_sub_one_ne_one hψ
  have hBn_open : IsOpen (TauCeti.valuationBall K n) := isOpen_valuationBall_aux n
  have hiff : (∀ x ∈ TauCeti.valuationBall K n, ψ (x * y) = 1) ↔
      y ∈ TauCeti.valuationBall K (c - n) := by
    constructor
    · intro hy
      by_contra hny
      have hy0 : y ≠ 0 := fun h0 ↦ hny (h0 ▸ TauCeti.zero_mem_valuationBall _)
      set uy : Kˣ := Units.mk0 y hy0
      have hvy : (TauCeti.normalizedValuation K uy).toAdd < c - n := by
        by_contra hge
        push Not at hge
        apply hny
        rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le]
        have hq : (1 : ℚ≥0) < Nat.card 𝓀[K] := by
          exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
        rw [show TauCeti.normalizedAbsoluteValue K y =
            (Nat.card 𝓀[K] : ℚ≥0) ^ (-(TauCeti.normalizedValuation K uy).toAdd) from by
          simpa [uy] using TauCeti.normalizedAbsoluteValue_coe uy]
        exact (zpow_le_zpow_iff_right₀ hq).mpr (by omega)
      obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hnontriv
      set x : K := x₀ * ((uy⁻¹ : Kˣ) : K)
      have hx_mem : x ∈ TauCeti.valuationBall K n := by
        have hx_scaled : (uy : K) * x ∈ TauCeti.valuationBall K (c - 1) := by
          have : (uy : K) * x = x₀ := by
            dsimp only [x]; rw [mul_comm, mul_assoc, ← Units.val_mul, inv_mul_cancel,
              Units.val_one, mul_one]
          rwa [this]
        have hx_sub := (mul_mem_valuationBall_iff uy (c - 1) x).mp hx_scaled
        rcases hx_sub with hx0 | h
        · rw [hx0]; exact TauCeti.zero_mem_valuationBall n
        · exact Or.inr ((WithZero.exp_le_exp.mpr
            (by omega : n ≤ (c - 1) - (TauCeti.normalizedValuation K uy).toAdd)).trans h)
      have hxy : x * y = x₀ := by
        dsimp only [x, uy]; rw [mul_assoc, show ((Units.mk0 y hy0)⁻¹ : Kˣ) * y = 1 from by
          simpa using Units.inv_mul (Units.mk0 y hy0), mul_one]
      exact hx₀_ne (hxy ▸ hy x hx_mem)
    · intro hy x hx
      apply htriv
      have hq : (0 : ℚ≥0) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
      rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le] at hx hy ⊢
      rw [map_mul]
      calc TauCeti.normalizedAbsoluteValue K x * TauCeti.normalizedAbsoluteValue K y
        _ ≤ (Nat.card 𝓀[K] : ℚ≥0) ^ (-n) * (Nat.card 𝓀[K] : ℚ≥0) ^ (-(c - n)) :=
              mul_le_mul' hx hy
        _ = (Nat.card 𝓀[K] : ℚ≥0) ^ (-c) := by
              rw [← zpow_add₀ hq.ne']; congr 1; ring
  by_cases hy : y ∈ TauCeti.valuationBall K (c - n)
  · rw [Set.indicator_of_mem hy,
      setIntegral_congr_fun hBn_open.measurableSet (hiff.mpr hy),
      setIntegral_const, Complex.real_smul, mul_one]
  · rw [Set.indicator_of_notMem hy]
    have hnot := mt hiff.mp hy
    push Not at hnot
    rcases hnot with ⟨u, hu_mem, huy_ne⟩
    set I : ℂ := ∫ x in TauCeti.valuationBall K n, ψ (x * y) ∂ν
    have hBn_add : ∀ x : K, x ∈ TauCeti.valuationBall K n ↔
        x + u ∈ TauCeti.valuationBall K n := by
      intro x
      change x ∈ TauCeti.valuationBallAddSubgroup K n ↔
        x + u ∈ TauCeti.valuationBallAddSubgroup K n
      exact ⟨fun hx ↦ (TauCeti.valuationBallAddSubgroup K n).add_mem hx hu_mem,
        fun hxu ↦ by simpa using (TauCeti.valuationBallAddSubgroup K n).sub_mem hxu hu_mem⟩
    have hshift : ψ (u * y) * I = I := by
      dsimp only [I]
      rw [← integral_const_mul]
      simp_rw [show ∀ x : K, ψ (u * y) * ψ (x * y) = ψ ((x + u) * y) from fun x ↦ by
        rw [add_mul, add_comm (x * y), AddChar.map_add_eq_mul]]
      rw [← integral_indicator hBn_open.measurableSet, ← integral_indicator hBn_open.measurableSet]
      have hind (x : K) :
          (TauCeti.valuationBall K n).indicator (fun z ↦ ψ ((z + u) * y)) x =
          (TauCeti.valuationBall K n).indicator (fun z ↦ ψ (z * y)) (x + u) := by
        by_cases hx : x ∈ TauCeti.valuationBall K n
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hBn_add x).mp hx)]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hBn_add x).mpr hx)]
      simp_rw [hind]
      exact integral_add_right_eq_self
        ((TauCeti.valuationBall K n).indicator fun z ↦ ψ (z * y)) u
    exact (mul_eq_zero.mp (show (ψ (u * y) - 1) * I = 0 by linear_combination hshift)).resolve_left
      (sub_ne_zero.mpr huy_ne)

/-- 1D Fourier transform of a coset indicator $\mathbf{1}_{a + B_K(n)}$. -/
theorem localFourier1D_coset_indicator {ψ : AddChar K ℂ}
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) (ν : Measure K) [ν.IsAddHaarMeasure]
    (n : ℤ) (a y : K) :
    localFourier1D ψ ν ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ)) y =
      (ν.real (TauCeti.valuationBall K n) : ℂ) * ψ (a * y) *
        (TauCeti.valuationBall K (addCharConductor hψ - n)).indicator (fun _ ↦ (1 : ℂ)) y := by
  have hBn_open : IsOpen (TauCeti.valuationBall K n) := isOpen_valuationBall_aux n
  rw [localFourier1D_def]
  have hind (x : K) :
      (a +ᵥ TauCeti.valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) x * ψ (x * y) =
        (TauCeti.valuationBall K n).indicator (fun u ↦ ψ ((a + u) * y)) (x + -a) := by
    have hmem : x ∈ a +ᵥ TauCeti.valuationBall K n ↔ x + -a ∈ TauCeti.valuationBall K n := by
      simp only [mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨u, hu, hxu⟩ ↦ hxu ▸ by simpa using hu, fun hu ↦ ⟨x + -a, hu, by abel⟩⟩
    by_cases hx : x ∈ a +ᵥ TauCeti.valuationBall K n
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx), one_mul]
      congr 2; abel_nf
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx), zero_mul]
  simp_rw [hind]
  rw [integral_add_right_eq_self
      ((TauCeti.valuationBall K n).indicator fun u ↦ ψ ((a + u) * y)) (-a),
    integral_indicator hBn_open.measurableSet]
  simp_rw [show ∀ u : K, ψ ((a + u) * y) = ψ (a * y) * ψ (u * y) from fun u ↦ by
    rw [add_mul, AddChar.map_add_eq_mul]]
  rw [integral_const_mul, setIntegral_valuationBall_addChar hψ ν n y]
  by_cases hy : y ∈ TauCeti.valuationBall K (addCharConductor hψ - n)
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, mul_zero]

/-- Linearity of `localFourier1D` on `TauCeti.localSchwartz K`. -/
theorem localFourier1D_add {ψ : AddChar K ℂ} (hψ : TauCeti.IsSmoothUnitaryAddChar ψ)
    (ν : Measure K) [IsFiniteMeasureOnCompacts ν] {f g : K → ℂ}
    (hf : f ∈ TauCeti.localSchwartz K) (hg : g ∈ TauCeti.localSchwartz K) :
    localFourier1D ψ ν (f + g) = localFourier1D ψ ν f + localFourier1D ψ ν g := by
  have hψc : Continuous ψ := hψ.1
  ext y
  rw [localFourier1D_def, Pi.add_apply, localFourier1D_def, localFourier1D_def]
  have hf_int : Integrable (fun x ↦ f x * ψ (x * y)) ν :=
    (hf.1.continuous.mul (hψc.comp (continuous_id.mul continuous_const)))
      |>.integrable_of_hasCompactSupport hf.2.mul_right
  have hg_int : Integrable (fun x ↦ g x * ψ (x * y)) ν :=
    (hg.1.continuous.mul (hψc.comp (continuous_id.mul continuous_const)))
      |>.integrable_of_hasCompactSupport hg.2.mul_right
  simpa only [Pi.add_apply, add_mul] using integral_add hf_int hg_int

/-- Translation law:
$\mathcal{F}_{\psi,\nu}(x \mapsto f(a + x))(y) = \psi(-a y)\,\mathcal{F}_{\psi,\nu} f(y)$. -/
theorem localFourier1D_translate {ψ : AddChar K ℂ} (hψ : TauCeti.IsSmoothUnitaryAddChar ψ)
    (ν : Measure K) [ν.IsAddHaarMeasure] (f : K → ℂ) (a y : K) :
    localFourier1D ψ ν (fun x ↦ f (a + x)) y = ψ (-(a * y)) * localFourier1D ψ ν f y := by
  rw [localFourier1D_def, localFourier1D_def, ← integral_const_mul]
  have hcongr : ∫ x, f (a + x) * ψ (x * y) ∂ν =
      ∫ x, ψ (-(a * y)) * (f (a + x) * ψ ((a + x) * y)) ∂ν := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hmul : ψ (-(a * y)) * ψ (a * y) = 1 := hψ.apply_neg_mul (a * y)
    calc f (a + x) * ψ (x * y)
      _ = 1 * (f (a + x) * ψ (x * y)) := (one_mul _).symm
      _ = (ψ (-(a * y)) * ψ (a * y)) * (f (a + x) * ψ (x * y)) := by rw [hmul]
      _ = ψ (-(a * y)) * (f (a + x) * (ψ (a * y) * ψ (x * y))) := by ring
      _ = ψ (-(a * y)) * (f (a + x) * ψ ((a + x) * y)) := by
            rw [← AddChar.map_add_eq_mul, ← add_mul]
  rw [hcongr]
  simpa [add_comm] using integral_add_right_eq_self
    (fun z ↦ ψ (-(a * y)) * (f z * ψ (z * y))) a

/-- Dilation law for character change $\alpha'(x) = \alpha(a x)$ with self-dual measures:
$\mathcal{F}_{\alpha', \nu_{\alpha'}} f(y) =
  \lvert a \rvert_K^{1/2}\,\mathcal{F}_{\alpha, \nu_\alpha} f(a y)$. -/
theorem localFourier1D_addCharMul_selfDual {ψ : AddChar K ℂ}
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) (a : Kˣ) (f : K → ℂ) (y : K) :
    localFourier1D (addCharMul ψ (a : K))
        (selfDualAddHaar (isSmoothUnitaryAddChar_addCharMul hψ a)) f y =
      ((Real.sqrt (TauCeti.normalizedAbsoluteValue K (a : K) : ℝ) : ℝ) : ℂ) *
        localFourier1D ψ (selfDualAddHaar hψ) f ((a : K) * y) := by
  rw [localFourier1D_def, selfDualAddHaar_addCharMul hψ a, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Complex.real_smul, localFourier1D_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [addCharMul_apply]
  congr 2; ring

omit [MeasurableSpace K] [BorelSpace K] in
/-- Every $f \in C_c^\infty(K)$ is a finite linear combination of disjoint coset indicators
$\mathbf{1}_{a + B_K(n)}$. -/
theorem exists_coset_sum_localSchwartz_1D {f : K → ℂ} (hf : f ∈ TauCeti.localSchwartz K) :
    ∃ (n : ℤ) (s : Finset K),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint (a +ᵥ TauCeti.valuationBall K n) (b +ᵥ TauCeti.valuationBall K n)) ∧
      f = ∑ a ∈ s, f a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ)) := by
  classical
  have hBn_sub_nhds : ∀ U ∈ 𝓝 (0 : K), ∃ m : ℤ, TauCeti.valuationBall K m ⊆ U := by
    intro U hU
    let e : (Fin 1 → K) ≃ₜ K := Homeomorph.funUnique (Fin 1) K
    have hpre : e ⁻¹' U ∈ 𝓝 (0 : Fin 1 → K) :=
      e.continuous.continuousAt.preimage_mem_nhds (by simpa [e] using hU)
    obtain ⟨m, hm⟩ := TauCeti.exists_localLatticeBox_subset_of_mem_nhds_zero hpre
    refine ⟨m, fun x hx ↦ ?_⟩
    have hx' : (fun _ : Fin 1 ↦ x) ∈ TauCeti.localLatticeBox K 1 m :=
      TauCeti.mem_localLatticeBox_iff.mpr fun _ ↦ hx
    exact hm hx'
  have hconst_nhds (x : K) : ∃ m : ℤ, ∀ u ∈ TauCeti.valuationBall K m, f (x + u) = f x := by
    have hev : {y : K | f y = f x} ∈ 𝓝 (x + 0) := by
      rw [add_zero]; exact hf.1.eventually_eq x
    have hcont : ContinuousAt (fun u : K ↦ x + u) 0 :=
      (continuous_const.add continuous_id).continuousAt
    obtain ⟨m, hm⟩ := hBn_sub_nhds _ (hcont.preimage_mem_nhds hev)
    exact ⟨m, fun u hu ↦ hm hu⟩
  choose m hm using hconst_nhds
  obtain ⟨t₀, -, ht₀_cover⟩ := hf.2.isCompact.elim_nhds_subcover
    (fun x ↦ x +ᵥ TauCeti.valuationBall K (m x)) fun x _ ↦
    ((isOpen_valuationBall_aux (m x)).vadd x).mem_nhds
      ⟨0, TauCeti.zero_mem_valuationBall _, add_zero x⟩
  let n : ℤ := (insert (0 : K) t₀).sup' (Finset.insert_nonempty _ t₀) m
  have hBn_anti : ∀ {a b : ℤ}, a ≤ b →
      TauCeti.valuationBall K b ⊆ TauCeti.valuationBall K a := by
    intro a b hab x hx
    rcases hx with rfl | h
    · exact TauCeti.zero_mem_valuationBall a
    · exact Or.inr ((WithZero.exp_le_exp.mpr hab).trans h)
  have hf_inv (x : K) {u : K} (hu : u ∈ TauCeti.valuationBall K n) : f (x + u) = f x := by
    by_cases hx_cov : ∃ z ∈ t₀, x ∈ z +ᵥ TauCeti.valuationBall K (m z)
    · rcases hx_cov with ⟨z, hz, v, hv, rfl⟩
      have hu_mz := hBn_anti (Finset.le_sup' m (Finset.mem_insert_of_mem hz)) hu
      change f ((z + v) + u) = f (z + v)
      rw [add_assoc, hm z (v + u) ((TauCeti.valuationBallAddSubgroup K (m z)).add_mem hv hu_mz),
        hm z v hv]
    · have hx0 : f x = 0 := by_contra fun hfx ↦ by
        rcases mem_iUnion₂.mp (ht₀_cover (subset_tsupport f hfx)) with ⟨z, hz, hxz⟩
        exact hx_cov ⟨z, hz, hxz⟩
      have hxu0 : f (x + u) = 0 := by_contra fun hfxu ↦ by
        rcases mem_iUnion₂.mp (ht₀_cover (subset_tsupport f hfxu)) with ⟨z, hz, v, hv, hzv⟩
        have hu_mz := hBn_anti (Finset.le_sup' m (Finset.mem_insert_of_mem hz)) hu
        refine hx_cov ⟨z, hz, v - u,
          (TauCeti.valuationBallAddSubgroup K (m z)).sub_mem hv hu_mz, ?_⟩
        dsimp only at hzv ⊢; rw [vadd_eq_add] at hzv ⊢
        calc z + (v - u) = (z + v) - u := by abel
          _ = (x + u) - u := by rw [hzv]
          _ = x := by abel
      rw [hxu0, hx0]
  let e : (Fin 1 → K) ≃ₜ K := Homeomorph.funUnique (Fin 1) K
  have hcomp : IsCompact (e ⁻¹' tsupport f) := e.isCompact_preimage.mpr hf.2.isCompact
  obtain ⟨s₁, -, hdisj₁, hcov₁⟩ := TauCeti.exists_coset_representatives_localLatticeBox hcomp n
  refine ⟨n, s₁.image e, ?_, funext fun x ↦ ?_⟩
  · intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b₁, hb₁, rfl⟩
    have hab₁ : a₁ ≠ b₁ := fun h ↦ hab (congrArg e h)
    refine disjoint_left.mpr fun x hxa hxb ↦ ?_
    have hdisj_x := Set.disjoint_left.mp (hdisj₁ a₁ ha₁ b₁ hb₁ hab₁)
    refine hdisj_x (a := e.symm x) ?_ ?_
    · rcases hxa with ⟨u, hu, rfl⟩
      refine ⟨e.symm u, TauCeti.mem_localLatticeBox_iff.mpr fun _ ↦ hu, ?_⟩
      ext i; fin_cases i; simp [e]
    · rcases hxb with ⟨u, hu, rfl⟩
      refine ⟨e.symm u, TauCeti.mem_localLatticeBox_iff.mpr fun _ ↦ hu, ?_⟩
      ext i; fin_cases i; simp [e]
  · by_cases hxs : ∃ a ∈ s₁.image e, x ∈ a +ᵥ TauCeti.valuationBall K n
    · rcases hxs with ⟨a, ha, hxa⟩
      rw [Finset.sum_apply, Finset.sum_eq_single a]
      · rw [Pi.smul_apply, Set.indicator_of_mem hxa, smul_eq_mul, mul_one]
        rcases hxa with ⟨u, hu, rfl⟩; exact hf_inv a hu
      · intro b hb hba
        have hdisj_ab :
            Disjoint (a +ᵥ TauCeti.valuationBall K n) (b +ᵥ TauCeti.valuationBall K n) := by
          rcases Finset.mem_image.mp ha with ⟨a₁, ha₁, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨b₁, hb₁, rfl⟩
          refine disjoint_left.mpr fun z hza hzb ↦ ?_
          have hdisj_z := Set.disjoint_left.mp
            (hdisj₁ a₁ ha₁ b₁ hb₁ (fun h ↦ hba (congrArg e h.symm)))
          refine hdisj_z (a := e.symm z) ?_ ?_
          · rcases hza with ⟨u, hu, rfl⟩
            exact ⟨e.symm u, TauCeti.mem_localLatticeBox_iff.mpr fun _ ↦ hu,
              by ext i; fin_cases i; simp [e]⟩
          · rcases hzb with ⟨u, hu, rfl⟩
            exact ⟨e.symm u, TauCeti.mem_localLatticeBox_iff.mpr fun _ ↦ hu,
              by ext i; fin_cases i; simp [e]⟩
        rw [Pi.smul_apply, Set.indicator_of_notMem (Set.disjoint_left.mp hdisj_ab hxa), smul_zero]
      · intro ha'; exact (ha' ha).elim
    · push Not at hxs
      rw [Finset.sum_apply, Finset.sum_eq_zero]
      · exact by_contra fun hfx ↦ by
          have hx_pre : e.symm x ∈ e ⁻¹' tsupport f := by
            simp only [mem_preimage, Homeomorph.apply_symm_apply]
            exact subset_tsupport f hfx
          rcases hcov₁ (e.symm x) hx_pre with ⟨a₁, ha₁, u₁, hu₁, hEq⟩
          refine hxs (e a₁) (Finset.mem_image_of_mem e ha₁)
            ⟨e u₁, TauCeti.mem_localLatticeBox_iff.mp hu₁ 0, ?_⟩
          have h0 := congrFun hEq 0
          simpa [e] using h0
      · intro a ha; rw [Pi.smul_apply, Set.indicator_of_notMem (hxs a ha), smul_zero]

/-- **1D Local Fourier Preservation on $C_c^\infty(K)$:** `localFourier1D ψ (selfDualAddHaar hψ)`
maps `TauCeti.localSchwartz K` into itself. -/
theorem localFourier1D_mem_localSchwartz {ψ : AddChar K ℂ}
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) {f : K → ℂ} (hf : f ∈ TauCeti.localSchwartz K) :
    localFourier1D ψ (selfDualAddHaar hψ) f ∈ TauCeti.localSchwartz K := by
  set c := addCharConductor hψ
  obtain ⟨n, s, -, hf_eq⟩ := exists_coset_sum_localSchwartz_1D hf
  have hterm_mem (c₀ : ℂ) (a : K) :
      c₀ • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ)) ∈
        TauCeti.localSchwartz K :=
    (TauCeti.localSchwartz K).smul_mem c₀
      (TauCeti.localSchwartz_indicator_isCompact_isOpen
        ((isCompact_valuationBall_aux n).vadd a) ((isOpen_valuationBall_aux n).vadd a) 1)
  have hsum_ft :
      ∀ (t : Finset K) (coeff : K → ℂ),
        localFourier1D ψ (selfDualAddHaar hψ)
          (∑ a ∈ t, coeff a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ))) =
        ∑ a ∈ t, coeff a • localFourier1D ψ (selfDualAddHaar hψ)
          ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ)) := by
    classical
    intro t coeff
    induction t using Finset.induction_on with
    | empty => ext y; simp [localFourier1D_def]
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat,
        localFourier1D_add hψ _ (hterm_mem (coeff a) a) (sum_mem fun b _ ↦ hterm_mem (coeff b) b),
        localFourier1D_smul, ih, Finset.sum_insert hat]
  rw [hf_eq, hsum_ft s f]
  refine sum_mem fun a _ ↦ (TauCeti.localSchwartz K).smul_mem (f a) ?_
  have hcoset :
      localFourier1D ψ (selfDualAddHaar hψ)
          ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ)) =
        ((selfDualAddHaar hψ).real (TauCeti.valuationBall K n) : ℂ) •
          fun y : K ↦ ψ (a * y) *
            (TauCeti.valuationBall K (c - n)).indicator (fun _ ↦ (1 : ℂ)) y := by
    ext y
    rw [localFourier1D_coset_indicator hψ (selfDualAddHaar hψ) n a y]
    simp [Pi.smul_apply, smul_eq_mul, mul_assoc, c]
  rw [hcoset]
  refine (TauCeti.localSchwartz K).smul_mem _ ?_
  have hlc_char : IsLocallyConstant (fun y : K ↦ ψ (a * y)) := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro y₀
    rcases eq_or_ne a 0 with rfl | ha0
    · exact Filter.Eventually.of_forall fun y ↦ by simp
    · set ua : Kˣ := Units.mk0 a ha0
      filter_upwards
        [((isOpen_valuationBall_aux (c - (TauCeti.normalizedValuation K ua).toAdd)).vadd y₀)
          |>.mem_nhds ⟨0, TauCeti.zero_mem_valuationBall _, add_zero y₀⟩] with y hy
      rcases hy with ⟨u, hu, rfl⟩
      dsimp only
      rw [vadd_eq_add, mul_add, AddChar.map_add_eq_mul]
      have hau : a * u ∈ TauCeti.valuationBall K c :=
        (mul_mem_valuationBall_iff ua c u).mpr hu
      rw [apply_eq_one_of_mem_valuationBall_conductor hψ hau, mul_one]
  have hind_s := TauCeti.localSchwartz_indicator_isCompact_isOpen
    (isCompact_valuationBall_aux (K := K) (c - n))
    (isOpen_valuationBall_aux (K := K) (c - n)) (1 : ℂ)
  exact TauCeti.mem_localSchwartz_iff.mpr ⟨hlc_char.mul hind_s.1, hind_s.2.mul_left⟩

/-- **1D Fourier inversion for `localFourier1D`:**
$\int_K (\mathcal{F}_\psi f)(y)\,\psi(-xy)\,d\nu_\psi(y) = f(x)$ for all $f \in C_c^\infty(K)$. -/
theorem localFourier1D_inversion {ψ : AddChar K ℂ} (hψ : TauCeti.IsSmoothUnitaryAddChar ψ)
    {f : K → ℂ} (hf : f ∈ TauCeti.localSchwartz K) (x : K) :
    ∫ y, localFourier1D ψ (selfDualAddHaar hψ) f y * ψ (-(x * y)) ∂(selfDualAddHaar hψ) = f x := by
  set ν := selfDualAddHaar hψ
  set c := addCharConductor hψ
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hprod_one (n : ℤ) :
      ν.real (TauCeti.valuationBall K n) * ν.real (TauCeti.valuationBall K (c - n)) = 1 := by
    rw [selfDualAddHaar_real_valuationBall hψ n, selfDualAddHaar_real_valuationBall hψ (c - n)]
    have hsq : Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) =
        (Nat.card 𝓀[K] : ℝ) ^ c := Real.mul_self_sqrt (zpow_nonneg hq_pos.le c)
    calc (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * (Nat.card 𝓀[K] : ℝ) ^ (-n : ℤ)) *
          (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * (Nat.card 𝓀[K] : ℝ) ^ (-(c - n) : ℤ))
      _ = (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c)) *
            ((Nat.card 𝓀[K] : ℝ) ^ (-n : ℤ) * (Nat.card 𝓀[K] : ℝ) ^ (-(c - n) : ℤ)) := by ring
      _ = (Nat.card 𝓀[K] : ℝ) ^ c * (Nat.card 𝓀[K] : ℝ) ^ (-c : ℤ) := by
            rw [hsq, ← zpow_add₀ hq_pos.ne', show -n + -(c - n) = -c by ring]
      _ = 1 := by rw [← zpow_add₀ hq_pos.ne', add_neg_cancel, zpow_zero]
  obtain ⟨n, s, -, hf_eq⟩ := exists_coset_sum_localSchwartz_1D hf
  have hterm_mem (c₀ : ℂ) (a : K) :
      c₀ • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ)) ∈
        TauCeti.localSchwartz K :=
    (TauCeti.localSchwartz K).smul_mem c₀
      (TauCeti.localSchwartz_indicator_isCompact_isOpen
        ((isCompact_valuationBall_aux n).vadd a) ((isOpen_valuationBall_aux n).vadd a) 1)
  have hcoset_inv (a : K) :
      ∫ y, localFourier1D ψ ν ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ)) y *
          ψ (-(x * y)) ∂ν =
        (a +ᵥ TauCeti.valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) x := by
    have hcongr (y : K) :
        localFourier1D ψ ν ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ)) y *
            ψ (-(x * y)) =
          (ν.real (TauCeti.valuationBall K n) : ℂ) *
            (TauCeti.valuationBall K (c - n)).indicator (fun z ↦ ψ (z * (a - x))) y := by
      rw [localFourier1D_coset_indicator hψ ν n a y]
      by_cases hy : y ∈ TauCeti.valuationBall K (c - n)
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one, mul_assoc]
        congr 1
        rw [← AddChar.map_add_eq_mul]
        congr 1; ring
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, zero_mul, mul_zero]
    simp_rw [hcongr]
    rw [integral_const_mul, integral_indicator (isOpen_valuationBall_aux (c - n)).measurableSet,
      setIntegral_valuationBall_addChar hψ ν (c - n) (a - x), show c - (c - n) = n by ring]
    have hmem_iff : a - x ∈ TauCeti.valuationBall K n ↔ x ∈ a +ᵥ TauCeti.valuationBall K n := by
      simp only [mem_vadd_set, vadd_eq_add]
      constructor
      · intro hax
        refine ⟨x - a, ?_, by abel⟩
        have hneg : -(a - x) ∈ TauCeti.valuationBall K n :=
          (TauCeti.valuationBallAddSubgroup K n).neg_mem hax
        rwa [neg_sub] at hneg
      · rintro ⟨u, hu, rfl⟩
        have hneg : -u ∈ TauCeti.valuationBall K n :=
          (TauCeti.valuationBallAddSubgroup K n).neg_mem hu
        rwa [show a - (a + u) = -u by abel]
    by_cases hx : x ∈ a +ᵥ TauCeti.valuationBall K n
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem_iff.mpr hx)]
      exact_mod_cast hprod_one n
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem_iff.mp hx), mul_zero]
  have hsum_ft :
      ∀ (t : Finset K) (coeff : K → ℂ),
        localFourier1D ψ ν
          (∑ a ∈ t, coeff a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ))) =
        ∑ a ∈ t, coeff a • localFourier1D ψ ν
          ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ)) := by
    classical
    intro t coeff
    induction t using Finset.induction_on with
    | empty => ext y; simp [localFourier1D_def]
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat,
        localFourier1D_add hψ _ (hterm_mem (coeff a) a) (sum_mem fun b _ ↦ hterm_mem (coeff b) b),
        localFourier1D_smul, ih, Finset.sum_insert hat]
  rw [hf_eq, hsum_ft s f]
  conv_rhs => rw [Finset.sum_apply]
  have hint_term (a : K) :
      Integrable (fun y ↦ (f a • localFourier1D ψ ν
        ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ)) y) * ψ (-(x * y))) ν := by
    have hft_s := localFourier1D_mem_localSchwartz hψ (hterm_mem (f a) a)
    rw [localFourier1D_smul] at hft_s
    exact (hft_s.1.continuous.mul
      (hψ.1.comp (continuous_const.mul continuous_id).neg)).integrable_of_hasCompactSupport
      hft_s.2.mul_right
  have hcongr_sum (y : K) :
      (∑ a ∈ s, f a • localFourier1D ψ ν
          ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ))) y * ψ (-(x * y)) =
        ∑ a ∈ s, (f a • localFourier1D ψ ν
          ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ)) y) * ψ (-(x * y)) := by
    rw [Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [Pi.smul_apply]
  simp_rw [hcongr_sum]
  rw [integral_finsetSum s fun a _ ↦ hint_term a]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [smul_eq_mul, mul_assoc, integral_const_mul, hcoset_inv a, Pi.smul_apply]

/-- **Evaluation at $0$ via inverse Fourier transform:**
$f(0) = \int_K (\mathcal{F}_\psi f)(y)\,d\nu_\psi(y)$ for all $f \in C_c^\infty(K)$. -/
theorem integral_localFourier1D_eq_apply_zero {ψ : AddChar K ℂ}
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) {f : K → ℂ} (hf : f ∈ TauCeti.localSchwartz K) :
    ∫ y, localFourier1D ψ (selfDualAddHaar hψ) f y ∂(selfDualAddHaar hψ) = f 0 := by
  simpa using localFourier1D_inversion hψ hf 0

/-- **Self-adjointness of 1D local Fourier transform:**
$\int_K (\mathcal{F}_\psi f)(y)\,g(y)\,d\nu_\psi(y) =
 \int_K f(x)\,(\mathcal{F}_\psi g)(x)\,d\nu_\psi(x)$. -/
theorem integral_localFourier1D_mul_eq {ψ : AddChar K ℂ}
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) {f g : K → ℂ}
    (hf : f ∈ TauCeti.localSchwartz K) (hg : g ∈ TauCeti.localSchwartz K) :
    ∫ y, localFourier1D ψ (selfDualAddHaar hψ) f y * g y ∂(selfDualAddHaar hψ) =
      ∫ x, f x * localFourier1D ψ (selfDualAddHaar hψ) g x ∂(selfDualAddHaar hψ) := by
  set ν := selfDualAddHaar hψ
  have hprod_int :
      Integrable (fun p : K × K ↦ f p.1 * ψ (p.1 * p.2) * g p.2) (ν.prod ν) := by
    have hcont : Continuous (fun p : K × K ↦ f p.1 * ψ (p.1 * p.2) * g p.2) :=
      ((hf.1.continuous.comp continuous_fst).mul
        (hψ.1.comp (continuous_fst.mul continuous_snd))).mul
        (hg.1.continuous.comp continuous_snd)
    have hsupp : HasCompactSupport (fun p : K × K ↦ f p.1 * ψ (p.1 * p.2) * g p.2) := by
      refine HasCompactSupport.of_support_subset_isCompact (hf.2.isCompact.prod hg.2.isCompact) ?_
      intro p hp
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
      exact ⟨subset_tsupport f hp.1.1, subset_tsupport g hp.2⟩
    exact hcont.integrable_of_hasCompactSupport hsupp
  calc ∫ y, localFourier1D ψ ν f y * g y ∂ν
    _ = ∫ y, ∫ x, f x * ψ (x * y) * g y ∂ν ∂ν := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [localFourier1D_def, integral_mul_const]
    _ = ∫ x, ∫ y, f x * ψ (x * y) * g y ∂ν ∂ν :=
          (integral_integral_swap hprod_int).symm
    _ = ∫ x, f x * localFourier1D ψ ν g x ∂ν := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [localFourier1D_def, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [mul_comm x y]; ring

end NonArchimedeanFourier1D

/-! ### The Radial Kernel $J_K(x) = \log\lvert x \rvert_K / \log q_K = -v_K(x)$ -/

section NonArchimedeanKernelJ

/-- The non-Archimedean Connes--Weil kernel $J_K : K \to \mathbb{R}$, defined by
$$J_K(x) = 0 \quad (x = 0), \qquad
  J_K(x) = -v_K(x) = \frac{\log \lvert x \rvert_K}{\log q_K} \quad (x \ne 0).$$
It vanishes on $\mathcal{O}_K^\times = S_K(0)$ and equals $-n$ on the valuation sphere $S_K(n)$. -/
noncomputable def nonarchJ (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : K) : ℝ :=
  @dite _ (x = 0) (Classical.propDecidable _) (fun _ ↦ (0 : ℝ))
    (fun hx ↦ -((TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd : ℝ))

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

@[simp]
theorem nonarchJ_zero : nonarchJ K 0 = 0 := by
  simp [nonarchJ]

/-- On $x \ne 0$, $J_K(x) = -v_K(x)$. -/
theorem nonarchJ_of_ne_zero {x : K} (hx : x ≠ 0) :
    nonarchJ K x = -((TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd : ℝ) := by
  simp [nonarchJ, hx]

/-- On a unit $u \in K^\times$, $J_K(u) = -v_K(u)$. -/
@[simp]
theorem nonarchJ_coe_units (u : Kˣ) :
    nonarchJ K (u : K) = -((TauCeti.normalizedValuation K u).toAdd : ℝ) := by
  rw [nonarchJ_of_ne_zero u.ne_zero]
  congr 3; ext; simp

/-- Logarithmic expression: for $x \ne 0$,
$J_K(x) = \log \lvert x \rvert_K / \log q_K$. -/
theorem nonarchJ_eq_log_div {x : K} (hx : x ≠ 0) :
    nonarchJ K x =
      Real.log (TauCeti.normalizedAbsoluteValue K x : ℝ) / Real.log (Nat.card 𝓀[K] : ℝ) := by
  have hq : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hlogq : Real.log (Nat.card 𝓀[K] : ℝ) ≠ 0 := (Real.log_pos hq).ne'
  rw [nonarchJ_of_ne_zero hx,
    show (TauCeti.normalizedAbsoluteValue K x : ℝ) =
      (Nat.card 𝓀[K] : ℝ) ^ (-(TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd) from by
        have h := TauCeti.normalizedAbsoluteValue_coe (Units.mk0 x hx)
        rw [Units.val_mk0] at h
        rw [h, NNRat.cast_zpow, NNRat.cast_natCast],
    Real.log_zpow, Int.cast_neg, mul_div_cancel_right₀ _ hlogq]

/-- On the valuation sphere $S_K(n)$, $J_K(x) = -n$. -/
theorem nonarchJ_eq_of_mem_valuationSphere {n : ℤ} {x : K}
    (hx : x ∈ TauCeti.valuationSphere K n) :
    nonarchJ K x = -(n : ℝ) := by
  have hx0 : x ≠ 0 := by rintro rfl; exact TauCeti.zero_notMem_valuationSphere n hx
  rw [nonarchJ_of_ne_zero hx0]
  have hval : (TauCeti.normalizedValuation K (Units.mk0 x hx0)).toAdd = n := by
    have h1 := TauCeti.mem_valuationSphere_iff.mp hx
    have h2 := TauCeti.normalizedValuationWithZero_coe (Units.mk0 x hx0)
    rw [Units.val_mk0] at h2
    rw [h2, ← ofAdd_toAdd (TauCeti.normalizedValuation K (Units.mk0 x hx0)),
      ← WithZero.exp_eq_coe_ofAdd, WithZero.exp_inj] at h1
    exact h1
  rw [hval]

/-- $J_K$ vanishes identically on $\mathcal{O}_K^\times = S_K(0)$. -/
theorem nonarchJ_eq_zero_of_mem_unitFiltration_zero {x : K}
    (hx : x ∈ Units.val '' (TauCeti.unitFiltration K 0 : Set Kˣ)) :
    nonarchJ K x = 0 := by
  rw [TauCeti.image_unitFiltration_zero_eq_valuationSphere_zero] at hx
  simpa using nonarchJ_eq_of_mem_valuationSphere hx

/-- Logarithmic multiplication law: for $a \in K^\times$ and $x \ne 0$,
$J_K(a x) = J_K(a) + J_K(x)$. -/
theorem nonarchJ_mul_units (a : Kˣ) {x : K} (hx : x ≠ 0) :
    nonarchJ K ((a : K) * x) = nonarchJ K (a : K) + nonarchJ K x := by
  have hax : (a : K) * x ≠ 0 := mul_ne_zero a.ne_zero hx
  rw [nonarchJ_of_ne_zero hax, nonarchJ_coe_units, nonarchJ_of_ne_zero hx]
  have hmk : Units.mk0 ((a : K) * x) hax = a * Units.mk0 x hx := by ext; simp
  rw [hmk, map_mul, toAdd_mul, Int.cast_add, neg_add]

/-- Negation invariance: $J_K(-x) = J_K(x)$ for all $x \in K$. -/
@[simp]
theorem nonarchJ_neg (x : K) : nonarchJ K (-x) = nonarchJ K x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h := nonarchJ_mul_units (-1 : Kˣ) hx
    have hneg1 : nonarchJ K ((-1 : Kˣ) : K) = 0 := by
      apply nonarchJ_eq_zero_of_mem_unitFiltration_zero
      refine ⟨-1, ?_, rfl⟩
      change (-1 : Kˣ) ∈ TauCeti.unitFiltration K 0
      rw [TauCeti.mem_unitFiltration_zero, ← TauCeti.normalizedAbsoluteValue_eq_one_iff]
      simp
    rw [hneg1, zero_add] at h
    simpa using h

/-- Summability of $\sum_{k : \mathbb{N}} |m + k| \cdot q_K^{-(m + k)}$ for any
$m \in \mathbb{Z}$. -/
private theorem summable_abs_add_mul_zpow_residueCard (m : ℤ) :
    Summable (fun k : ℕ ↦ |(m + (k : ℤ) : ℝ)| * (Nat.card 𝓀[K] : ℝ) ^ (-(m + (k : ℤ)))) := by
  have hq : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq_inv : (Nat.card 𝓀[K] : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hsum0 : Summable (fun k : ℕ ↦ ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k) :=
    summable_geometric_of_lt_one (by positivity) hq_inv
  have hsum1 : Summable (fun k : ℕ ↦ (k : ℝ) * ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one
      (by rw [Real.norm_of_nonneg (by positivity)]; exact hq_inv)).summable
  have hbound : Summable (fun k : ℕ ↦
      ((|m| : ℝ) * (Nat.card 𝓀[K] : ℝ) ^ (-m)) * ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k +
      ((Nat.card 𝓀[K] : ℝ) ^ (-m)) * ((k : ℝ) * ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k)) :=
    (hsum0.mul_left _).add (hsum1.mul_left _)
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hbound
  have hpow : (Nat.card 𝓀[K] : ℝ) ^ (-(m + (k : ℤ))) =
      (Nat.card 𝓀[K] : ℝ) ^ (-m) * ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k := by
    rw [neg_add, zpow_add₀ (zero_lt_one.trans hq).ne', zpow_neg (Nat.card 𝓀[K] : ℝ) (k : ℤ),
      zpow_natCast, inv_pow]
  rw [hpow]
  have habs : |(m + (k : ℤ) : ℝ)| ≤ (|m| : ℝ) + (k : ℝ) := by
    calc |(m : ℝ) + (k : ℝ)| ≤ |(m : ℝ)| + |(k : ℝ)| := abs_add_le _ _
      _ = (|m| : ℝ) + (k : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  calc |(m + (k : ℤ) : ℝ)| * ((Nat.card 𝓀[K] : ℝ) ^ (-m) * ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k)
    _ ≤ ((|m| : ℝ) + (k : ℝ)) * ((Nat.card 𝓀[K] : ℝ) ^ (-m) * ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k) :=
          mul_le_mul_of_nonneg_right habs (by positivity)
    _ = ((|m| : ℝ) * (Nat.card 𝓀[K] : ℝ) ^ (-m)) * ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k +
        ((Nat.card 𝓀[K] : ℝ) ^ (-m)) * ((k : ℝ) * ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k) := by ring

private lemma valuationBall_diff_zero_eq_iUnion (m : ℤ) :
    TauCeti.valuationBall K m \ {0} =
      ⋃ k : ℕ, TauCeti.valuationSphere K (m + (k : ℤ)) := by
  ext x
  simp only [Set.mem_sdiff, TauCeti.mem_valuationBall_iff, mem_singleton_iff, mem_iUnion,
    TauCeti.mem_valuationSphere_iff]
  constructor
  · rintro ⟨hx, hx0⟩
    rw [or_iff_right hx0] at hx
    set v := (TauCeti.normalizedValuation K (Units.mk0 x hx0)).toAdd
    have h2 := TauCeti.normalizedValuationWithZero_coe (Units.mk0 x hx0)
    rw [Units.val_mk0] at h2
    have hnv : TauCeti.normalizedValuationWithZero K x = WithZero.exp v := by
      rw [h2, ← ofAdd_toAdd (TauCeti.normalizedValuation K (Units.mk0 x hx0)),
        ← WithZero.exp_eq_coe_ofAdd]
    rw [hnv, WithZero.exp_le_exp] at hx
    refine ⟨(v - m).toNat, ?_⟩
    rw [hnv, WithZero.exp_inj]; omega
  · rintro ⟨k, hk⟩
    have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hk; exact WithZero.exp_ne_zero hk.symm
    exact ⟨Or.inr (hk ▸ WithZero.exp_le_exp.mpr (by omega)), hx0⟩

variable [MeasurableSpace K] [BorelSpace K]

/-- **Integrability of $J_K$ on every valuation ball $B_K(m)$:** for any additive Haar measure
$\nu$ on $K$, $J_K$ is integrable on $B_K(m)$. -/
theorem integrableOn_nonarchJ_valuationBall (ν : Measure K) [ν.IsAddHaarMeasure] (m : ℤ) :
    IntegrableOn (nonarchJ K) (TauCeti.valuationBall K m) ν := by
  have hν_eq : ν = (addHaarScalarFactor ν (TauCeti.localAddHaar K) : ℝ≥0∞) •
      TauCeti.localAddHaar K :=
    isAddLeftInvariant_eq_smul_of_regular ν (TauCeti.localAddHaar K)
  suffices hloc : IntegrableOn (nonarchJ K) (TauCeti.valuationBall K m) (TauCeti.localAddHaar K) by
    rw [hν_eq, IntegrableOn, Measure.restrict_smul]
    exact hloc.smul_measure ENNReal.coe_ne_top
  have hInt_diff : IntegrableOn (nonarchJ K) (TauCeti.valuationBall K m \ {0})
      (TauCeti.localAddHaar K) := by
    rw [valuationBall_diff_zero_eq_iUnion m]
    refine integrableOn_iUnion_of_summable_integral_norm (fun k ↦ ?_) ?_
    · have hmeas := (isOpen_valuationSphere_aux (K := K) (m + k)).measurableSet
      have hfin : TauCeti.localAddHaar K (TauCeti.valuationSphere K (m + k)) ≠ ∞ := by
        rw [TauCeti.localAddHaar_valuationSphere]
        exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
          (ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _) _)
      refine (integrableOn_const (C := -((m + (k : ℤ) : ℤ) : ℝ)) (hs := hfin)).congr_fun
        (fun x hx ↦ (nonarchJ_eq_of_mem_valuationSphere hx).symm) hmeas
    · have hterm (k : ℕ) :
          ∫ x in TauCeti.valuationSphere K (m + k), ‖nonarchJ K x‖ ∂(TauCeti.localAddHaar K) =
            (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
              (|(m + (k : ℤ) : ℝ)| * (Nat.card 𝓀[K] : ℝ) ^ (-(m + (k : ℤ)))) := by
        have hmeas := (isOpen_valuationSphere_aux (K := K) (m + k)).measurableSet
        rw [setIntegral_congr_fun hmeas fun x hx ↦ by
              rw [nonarchJ_eq_of_mem_valuationSphere hx, Real.norm_eq_abs, abs_neg],
          setIntegral_const, smul_eq_mul, Measure.real, TauCeti.localAddHaar_valuationSphere,
          ENNReal.toReal_mul, ENNReal.toReal_sub_of_le
            (ENNReal.inv_le_one.mpr (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K]).le))
            ENNReal.one_ne_top,
          ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          toReal_zpow_natCard]
        push_cast; ring
      simp_rw [hterm]
      exact (summable_abs_add_mul_zpow_residueCard (K := K) m).mul_left _
  refine hInt_diff.congr_set_ae ?_
  have hzero : TauCeti.localAddHaar K ({0} : Set K) = 0 :=
    TauCeti.addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField (TauCeti.localAddHaar K) 0
  have hsub1 : (TauCeti.valuationBall K m \ {0}) \ TauCeti.valuationBall K m = ∅ := by
    ext x; simp
  have hsub2 : TauCeti.valuationBall K m \ (TauCeti.valuationBall K m \ {0}) = {0} := by
    ext x
    simp only [Set.mem_sdiff, mem_singleton_iff, not_and, not_not]
    constructor
    · rintro ⟨hx, h⟩; exact h hx
    · rintro rfl; exact ⟨TauCeti.zero_mem_valuationBall m, fun _ ↦ rfl⟩
  exact ae_eq_set.mpr ⟨by rw [hsub2]; exact hzero, by rw [hsub1, measure_empty]⟩

/-- **Local integrability of $J_K$** on $K$ with respect to any additive Haar measure $\nu$. -/
theorem locallyIntegrable_nonarchJ (ν : Measure K) [ν.IsAddHaarMeasure] :
    LocallyIntegrable (nonarchJ K) ν := by
  intro x
  obtain ⟨m, hm⟩ : ∃ m : ℤ, x ∈ TauCeti.valuationBall K m := by
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, TauCeti.zero_mem_valuationBall 0⟩
    · refine ⟨(TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd, Or.inr ?_⟩
      have h2 := TauCeti.normalizedValuationWithZero_coe (Units.mk0 x hx)
      rw [Units.val_mk0] at h2
      rw [h2, ← ofAdd_toAdd (TauCeti.normalizedValuation K (Units.mk0 x hx)),
        ← WithZero.exp_eq_coe_ofAdd]
      exact le_rfl
  exact ⟨TauCeti.valuationBall K m, (isOpen_valuationBall_aux m).mem_nhds hm,
    integrableOn_nonarchJ_valuationBall ν m⟩

/-- For every $g \in C_c^\infty(K)$ and additive Haar measure $\nu$, the product
$x \mapsto J_K(x) \cdot g(x)$ is $\nu$-integrable. -/
theorem integrable_nonarchJ_mul_localSchwartz (ν : Measure K) [ν.IsAddHaarMeasure]
    {g : K → ℂ} (hg : g ∈ TauCeti.localSchwartz K) :
    Integrable (fun x ↦ (nonarchJ K x : ℂ) * g x) ν := by
  have hJ_int : IntegrableOn (fun x : K ↦ (nonarchJ K x : ℂ)) (tsupport g) ν :=
    Complex.ofRealCLM.integrable_comp
      ((locallyIntegrable_nonarchJ ν).integrableOn_isCompact hg.2.isCompact)
  have hmul : IntegrableOn (fun x ↦ (nonarchJ K x : ℂ) • g x) (tsupport g) ν :=
    hJ_int.smul_continuousOn hg.1.continuous.continuousOn hg.2.isCompact
  rw [← integrable_indicator_iff hg.2.isCompact.isClosed.measurableSet] at hmul
  refine hmul.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ tsupport g
  · rw [Set.indicator_of_mem hx, smul_eq_mul]
  · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- Exact integral of $J_K$ over a valuation ball $B_K(m)$ with respect to `localAddHaar K`:
$$\int_{B_K(m)} J_K(x)\,d\mu_K(x) = -q_K^{-m}\left(m + \frac{1}{q_K - 1}\right).$$ -/
theorem setIntegral_nonarchJ_valuationBall (m : ℤ) :
    ∫ x in TauCeti.valuationBall K m, nonarchJ K x ∂(TauCeti.localAddHaar K) =
      -((Nat.card 𝓀[K] : ℝ) ^ (-m) * ((m : ℝ) + ((Nat.card 𝓀[K] : ℝ) - 1)⁻¹)) := by
  have hq : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq0 : (Nat.card 𝓀[K] : ℝ) ≠ 0 := (zero_lt_one.trans hq).ne'
  have hqm1 : (Nat.card 𝓀[K] : ℝ) - 1 ≠ 0 := by linarith
  have hzero : TauCeti.localAddHaar K ({0} : Set K) = 0 :=
    TauCeti.addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField (TauCeti.localAddHaar K) 0
  have hae : (TauCeti.valuationBall K m : Set K) =ᵐ[TauCeti.localAddHaar K]
      TauCeti.valuationBall K m \ {0} := by
    have hsub1 : TauCeti.valuationBall K m \ (TauCeti.valuationBall K m \ {0}) = {0} := by
      ext x
      simp only [Set.mem_sdiff, mem_singleton_iff, not_and, not_not]
      constructor
      · rintro ⟨hx, h⟩; exact h hx
      · rintro rfl; exact ⟨TauCeti.zero_mem_valuationBall m, fun _ ↦ rfl⟩
    have hsub2 : (TauCeti.valuationBall K m \ {0}) \ TauCeti.valuationBall K m = ∅ := by
      ext x; simp
    exact ae_eq_set.mpr ⟨by rw [hsub1]; exact hzero, by rw [hsub2, measure_empty]⟩
  have hdisj :
      Pairwise (Function.onFun Disjoint fun k : ℕ ↦ TauCeti.valuationSphere K (m + (k : ℤ))) := by
    intro a b hab
    refine disjoint_left.mpr fun x ha hb ↦ hab ?_
    have h1 : WithZero.exp (m + (a : ℤ)) = WithZero.exp (m + (b : ℤ)) := ha.symm.trans hb
    exact Int.ofNat.inj (add_left_cancel (WithZero.exp_injective h1))
  have hint_union :
      IntegrableOn (nonarchJ K) (⋃ k : ℕ, TauCeti.valuationSphere K (m + (k : ℤ)))
        (TauCeti.localAddHaar K) := by
    rw [← valuationBall_diff_zero_eq_iUnion m]
    exact (integrableOn_nonarchJ_valuationBall (TauCeti.localAddHaar K) m).congr_set_ae hae.symm
  rw [setIntegral_congr_set hae, valuationBall_diff_zero_eq_iUnion m,
    integral_iUnion (fun k : ℕ ↦ (isOpen_valuationSphere_aux (K := K) (m + (k : ℤ))).measurableSet)
      hdisj hint_union]
  have hterm (k : ℕ) :
      ∫ x in TauCeti.valuationSphere K (m + (k : ℤ)), nonarchJ K x ∂(TauCeti.localAddHaar K) =
        (-(1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * (Nat.card 𝓀[K] : ℝ) ^ (-m)) *
          (((m : ℝ) * ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k) + ((k : ℝ) * ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k)) := by
    rw [setIntegral_congr_fun (isOpen_valuationSphere_aux (K := K) (m + (k : ℤ))).measurableSet
          (fun x hx ↦ nonarchJ_eq_of_mem_valuationSphere hx),
      setIntegral_const, smul_eq_mul, Measure.real, TauCeti.localAddHaar_valuationSphere,
      ENNReal.toReal_mul, ENNReal.toReal_sub_of_le
        (ENNReal.inv_le_one.mpr (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K]).le))
        ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      toReal_zpow_natCard,
      neg_add, zpow_add₀ hq0, zpow_neg (Nat.card 𝓀[K] : ℝ) (k : ℤ), zpow_natCast, inv_pow]
    push_cast; ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  set r : ℝ := (Nat.card 𝓀[K] : ℝ)⁻¹
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ hq
  have hsum0 : HasSum (fun k : ℕ ↦ r ^ k) (1 - r)⁻¹ :=
    hasSum_geometric_of_lt_one hr_pos.le hr_lt
  have hsum1 : HasSum (fun k : ℕ ↦ (k : ℝ) * r ^ k) (r / (1 - r) ^ 2) := by
    simpa [div_eq_mul_inv] using hasSum_coe_mul_geometric_of_norm_lt_one
      (by rw [Real.norm_of_nonneg hr_pos.le]; exact hr_lt)
  have hsum_comb :
      (∑' k : ℕ, ((m : ℝ) * r ^ k + (k : ℝ) * r ^ k)) =
        (m : ℝ) * (1 - r)⁻¹ + r / (1 - r) ^ 2 :=
    ((hsum0.mul_left (m : ℝ)).add hsum1).tsum_eq
  rw [hsum_comb]
  have h1r_ne : 1 - r ≠ 0 := by linarith
  dsimp only [r] at h1r_ne ⊢
  field_simp [hq0, hqm1, h1r_ne]

end NonArchimedeanKernelJ

end HeckeAnalytic
