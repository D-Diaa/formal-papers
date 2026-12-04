module

public import PaperLib.NumberTheory.LocalField.FourierPlancherel

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup

/-!
# Local Quadratic Gauss Integrals and the Weil Constant

This module develops smooth additive character dilations and conductors, self-dual additive Haar
measures, scalar Schwartz–Bruhat Fourier transforms, local quadratic Gauss integrals, and Weil's
second-degree character constant $\alpha_\psi(a)$ over a nonarchimedean local field $F$ under
standard Lean axioms, following A. Weil (*Acta Math.* **111** (1964), 143–211; *Basic Number
Theory*, Springer-Verlag, 1967) and J.-P. Serre (*A Course in Arithmetic*, Springer-Verlag, 1973).

## Main declarations

* `IsNonarchimedeanLocalField.dilateAddChar`, `TauCeti.IsSmoothUnitaryAddChar.dilate`,
  `IsNonarchimedeanLocalField.addCharConductor`, `IsNonarchimedeanLocalField.IsOrderZeroAddChar`:
  character dilation, exact integer conductor $c(\psi)$, and unramified (order-zero) characters.
* `IsNonarchimedeanLocalField.selfDualAddHaar`,
  `IsNonarchimedeanLocalField.scalarFourierTransform`: the $\psi$-self-dual additive Haar measure
  $\mu_\psi = q^{c(\psi)/2}\,\mu_F$ and scalar Fourier transform on $F$.
* `IsNonarchimedeanLocalField.localQuadGaussIntegral`,
  `IsNonarchimedeanLocalField.unitQuadGaussIntegral`,
  `IsNonarchimedeanLocalField.unitQuadGaussIntegral_eq_sub`: integral and unit local quadratic
  Gauss integrals $I_\psi(a)$, $I_\psi^*(a)$ and their shell decomposition.
* `IsNonarchimedeanLocalField.IsWeilConstant`,
  `IsNonarchimedeanLocalField.truncatedWeilIntegral`,
  `IsNonarchimedeanLocalField.weilConstant`,
  `IsNonarchimedeanLocalField.isWeilConstant_weilConstant`,
  `IsNonarchimedeanLocalField.isWeilConstant_iff`,
  `IsNonarchimedeanLocalField.norm_weilConstant`: stationary-phase stabilization, existence,
  uniqueness, unitarity, and scaling laws of the Weil constant $\alpha_\psi(a)$.

* A. Weil, *Acta Math.* **111** (1964), 143–211; A. Weil, *Basic Number Theory*, Springer-Verlag,
  1967;
  (`\label{sec:lf_wc_weil_constant}`):
  - `\label{def:lf_wc_order_zero_gauss_weil}`: `IsNonarchimedeanLocalField.dilateAddChar`,
    `TauCeti.IsSmoothUnitaryAddChar.dilate`, `IsNonarchimedeanLocalField.addCharConductor`,
    `IsNonarchimedeanLocalField.IsOrderZeroAddChar`, `IsNonarchimedeanLocalField.selfDualAddHaar`,
    `IsNonarchimedeanLocalField.scalarFourierTransform`,
    `IsNonarchimedeanLocalField.localQuadGaussIntegral`,
    `IsNonarchimedeanLocalField.unitQuadGaussIntegral`,
    `IsNonarchimedeanLocalField.unitQuadGaussIntegral_eq_sub`,
    `IsNonarchimedeanLocalField.IsWeilConstant`.
  - `\label{thm:lf_wc_weil_constant_existence}`:
    `IsNonarchimedeanLocalField.truncatedWeilIntegral`,
    `IsNonarchimedeanLocalField.truncatedWeilIntegral_eq_of_le`,
    `IsNonarchimedeanLocalField.weilConstant`,
    `IsNonarchimedeanLocalField.isWeilConstant_weilConstant`,
    `IsNonarchimedeanLocalField.isWeilConstant_iff`, `IsNonarchimedeanLocalField.norm_weilConstant`,
    `IsNonarchimedeanLocalField.weilConstant_mul_sq`, `IsNonarchimedeanLocalField.weilConstant_neg`,
    `IsNonarchimedeanLocalField.weilConstant_inv`, `IsNonarchimedeanLocalField.weilConstant_dilate`.

## Formalization notes

None.
-/

public section

open Filter IsLocalRing MeasureTheory Measure Multiplicative Set Topology ValuativeRel

namespace IsNonarchimedeanLocalField

open TauCeti
open scoped ENNReal NNReal Pointwise

/-! ### Character Dilation, Conductors, and Self-Dual Haar Measure -/

section DilationBasic

/-- Multiplicative dilation $\psi_w(x) = \psi(w x)$ of an additive character. -/
def dilateAddChar {F : Type*} [CommRing F] (ψ : AddChar F ℂ) (w : F) : AddChar F ℂ where
  toFun x := ψ (w * x)
  map_zero_eq_one' := by rw [mul_zero, AddChar.map_zero_eq_one]
  map_add_eq_mul' x y := by rw [mul_add, AddChar.map_add_eq_mul]

/-- Unapplied function formula for `dilateAddChar`. -/
theorem dilateAddChar_def {F : Type*} [CommRing F] (ψ : AddChar F ℂ) (w : F) :
    ⇑(dilateAddChar ψ w) = fun x ↦ ψ (w * x) := by rfl

@[simp, grind =]
theorem dilateAddChar_apply {F : Type*} [CommRing F] (ψ : AddChar F ℂ) (w x : F) :
    dilateAddChar ψ w x = ψ (w * x) := by rfl

@[simp, grind =]
theorem dilateAddChar_one {F : Type*} [CommRing F] (ψ : AddChar F ℂ) :
    dilateAddChar ψ 1 = ψ := by ext x; simp

@[simp, grind =]
theorem dilateAddChar_dilateAddChar {F : Type*} [CommRing F] (ψ : AddChar F ℂ) (w₁ w₂ : F) :
    dilateAddChar (dilateAddChar ψ w₁) w₂ = dilateAddChar ψ (w₁ * w₂) := by
  ext x; simp [mul_assoc]

/-- Dilation of a smooth nontrivial unitary character by $w \in F^\times$ remains smooth,
nontrivial, and unitary. -/
theorem isSmoothUnitaryAddChar_dilate {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (w : Fˣ) :
    IsSmoothUnitaryAddChar (dilateAddChar ψ (w : F)) := by
  rw [isSmoothUnitaryAddChar_iff] at hψ ⊢
  rcases hψ with ⟨hcont, hnorm, x₀, hx₀⟩
  exact ⟨hcont.comp (continuous_const.mul continuous_id), fun x ↦ hnorm ((w : F) * x),
    ((w⁻¹ : Fˣ) : F) * x₀, by simpa [← mul_assoc] using hx₀⟩

end DilationBasic
end IsNonarchimedeanLocalField

namespace TauCeti.IsSmoothUnitaryAddChar

/-- Dot-notation wrapper: dilating `hψ : IsSmoothUnitaryAddChar ψ` by `w : Fˣ` yields a smooth
nontrivial unitary additive character on $F$. -/
theorem dilate {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (w : Fˣ) :
    IsSmoothUnitaryAddChar (IsNonarchimedeanLocalField.dilateAddChar ψ (w : F)) :=
  IsNonarchimedeanLocalField.isSmoothUnitaryAddChar_dilate hψ w

end TauCeti.IsSmoothUnitaryAddChar

namespace IsNonarchimedeanLocalField

open TauCeti
open scoped ENNReal NNReal Pointwise

section ConductorAndSelfDualHaar

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma valuationBall_antitone {m n : ℤ} (hmn : m ≤ n) :
    valuationBall F n ⊆ valuationBall F m :=
  fun _ hx ↦ (mem_valuationBall_iff.mp hx).imp id (WithZero.exp_le_exp.mpr hmn).trans

private lemma unit_mem_valuationBall_toAdd (w : Fˣ) :
    (w : F) ∈ valuationBall F (normalizedValuation F w).toAdd :=
  mem_valuationBall_iff.mpr <| Or.inr <| by
    rw [normalizedValuationWithZero_coe, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]

private lemma not_mem_valuationBall_of_toAdd_lt {x : Fˣ} {m : ℤ}
    (hlt : (normalizedValuation F x).toAdd < m) : (x : F) ∉ valuationBall F m := by
  rw [mem_valuationBall_iff]; push Not
  exact ⟨x.ne_zero, by
    rw [normalizedValuationWithZero_coe, WithZero.exp_eq_coe_ofAdd,
      ← ofAdd_toAdd (normalizedValuation F x)]
    exact WithZero.exp_lt_exp.mpr hlt⟩

private lemma mul_unit_mem_valuationBall_iff (w : Fˣ) (m : ℤ) (x : F) :
    (w : F) * x ∈ valuationBall F (m + (normalizedValuation F w).toAdd) ↔
      x ∈ valuationBall F m := by
  refine ⟨fun hwx ↦ ?_, fun hx ↦
    add_comm _ m ▸ mul_mem_valuationBall (unit_mem_valuationBall_toAdd w) hx⟩
  have hinv := unit_mem_valuationBall_toAdd w⁻¹; rw [map_inv, toAdd_inv] at hinv
  have hmul := mul_mem_valuationBall hinv hwx
  rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
    neg_add_cancel_comm_assoc] at hmul

private lemma smul_unit_valuationBall (w : Fˣ) (m : ℤ) :
    (w : F) • valuationBall F m = valuationBall F (m + (normalizedValuation F w).toAdd) := by
  ext x; simp only [mem_smul_set, smul_eq_mul]
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ (mul_unit_mem_valuationBall_iff w m y).mpr hy, fun hx ↦
    ⟨((w⁻¹ : Fˣ) : F) * x, (mul_unit_mem_valuationBall_iff w m _).mp ?_, ?_⟩⟩
  · simpa [← mul_assoc, ← Units.val_mul] using hx
  · simp

private lemma normalizedAbsoluteValue_neg (x : F) :
    normalizedAbsoluteValue F (-x) = normalizedAbsoluteValue F x := by
  by_cases hx : x = 0
  · simp [hx]
  · let u : Fˣ := Units.mk0 x hx
    change normalizedAbsoluteValue F ((-u : Fˣ) : F) = normalizedAbsoluteValue F (u : F)
    rw [normalizedAbsoluteValue_coe, normalizedAbsoluteValue_coe, normalizedValuation_neg]

private lemma isOpen_valuationBall (n : ℤ) : IsOpen (valuationBall F n) := by
  have heq : valuationBall F n =
      (fun x : F ↦ fun _ : Fin 1 ↦ x) ⁻¹' (localLatticeBox F 1 n : Set (Fin 1 → F)) := by
    ext x; simp [mem_localLatticeBox_iff]
  rw [heq]; exact (isOpen_localLatticeBox 1 n).preimage (continuous_pi fun _ ↦ continuous_id)

private lemma isCompact_valuationBall (n : ℤ) : IsCompact (valuationBall F n) := by
  have heq : valuationBall F n =
      (fun f : Fin 1 → F ↦ f 0) '' (localLatticeBox F 1 n : Set (Fin 1 → F)) := by
    ext x; simp only [mem_image, SetLike.mem_coe, mem_localLatticeBox_iff]
    exact ⟨fun hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, rfl⟩, fun ⟨f, hf, hfx⟩ ↦ hfx ▸ hf 0⟩
  rw [heq]; exact (isCompact_localLatticeBox 1 n).image (continuous_apply 0)

private lemma isOpen_valuationSphere (n : ℤ) : IsOpen (valuationSphere F n) := by
  rw [valuationSphere_eq_sdiff]
  exact (isOpen_valuationBall n).sdiff (isCompact_valuationBall (n + 1)).isClosed

private lemma isCompact_valuationSphere (n : ℤ) : IsCompact (valuationSphere F n) := by
  rw [valuationSphere_eq_sdiff]
  exact (isCompact_valuationBall n).diff (isOpen_valuationBall (n + 1))

private lemma conductor_unique {ψ : AddChar F ℂ} {c₁ c₂ : ℤ}
    (h₁ : (∀ x ∈ valuationBall F c₁, ψ x = 1) ∧ ∃ x₀ ∈ valuationBall F (c₁ - 1), ψ x₀ ≠ 1)
    (h₂ : (∀ x ∈ valuationBall F c₂, ψ x = 1) ∧ ∃ x₀ ∈ valuationBall F (c₂ - 1), ψ x₀ ≠ 1) :
    c₁ = c₂ := by
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · rcases h₂.2 with ⟨x₀, hx₀, hne⟩
    exact (hne (h₁.1 x₀ (valuationBall_antitone (by omega) hx₀))).elim
  · rfl
  · rcases h₁.2 with ⟨x₀, hx₀, hne⟩
    exact (hne (h₂.1 x₀ (valuationBall_antitone (by omega) hx₀))).elim

/-- The exact integer conductor $c(\psi) \in \mathbb{Z}$ of a smooth nontrivial unitary additive
character $\psi : F \to \mathbb{C}^\times$. -/
noncomputable def addCharConductor {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) : ℤ :=
  hψ.exists_conductor.choose

/-- Defining formula for `addCharConductor`. -/
theorem addCharConductor_def {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) :
    addCharConductor hψ = hψ.exists_conductor.choose := by rfl

/-- Defining specification of `addCharConductor`. -/
theorem addCharConductor_spec {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) :
    (∀ x ∈ valuationBall F (addCharConductor hψ), ψ x = 1) ∧
      ∃ x₀ ∈ valuationBall F (addCharConductor hψ - 1), ψ x₀ ≠ 1 :=
  hψ.exists_conductor.choose_spec

/-- Uniqueness characterization of `addCharConductor`. -/
theorem addCharConductor_eq_iff {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (c : ℤ) :
    addCharConductor hψ = c ↔
      (∀ x ∈ valuationBall F c, ψ x = 1) ∧ ∃ x₀ ∈ valuationBall F (c - 1), ψ x₀ ≠ 1 :=
  ⟨fun h ↦ h ▸ addCharConductor_spec hψ, fun hc ↦ conductor_unique (addCharConductor_spec hψ) hc⟩

/-- Conductor shift under dilation: $c(\psi_w) = c(\psi) - v_F(w)$ for all $w \in F^\times$. -/
theorem addCharConductor_dilate {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (w : Fˣ) :
    addCharConductor (hψ.dilate w) = addCharConductor hψ - (normalizedValuation F w).toAdd := by
  rcases addCharConductor_spec hψ with ⟨htriv, x₀, hx₀_mem, hx₀_ne⟩
  rw [addCharConductor_eq_iff]; set r := (normalizedValuation F w).toAdd
  refine ⟨fun x hx ↦ htriv ((w : F) * x)
      (sub_add_cancel (addCharConductor hψ) r ▸ (mul_unit_mem_valuationBall_iff w _ x).mpr hx),
    ((w⁻¹ : Fˣ) : F) * x₀, ?_, by simpa [← mul_assoc] using hx₀_ne⟩
  have hinv := unit_mem_valuationBall_toAdd w⁻¹; rw [map_inv, toAdd_inv] at hinv
  simpa [sub_eq_add_neg, add_assoc, add_left_comm] using mul_mem_valuationBall hinv hx₀_mem

/-- An additive character $\psi : F \to \mathbb{C}^\times$ has order zero if $c(\psi) = 0$. -/
def IsOrderZeroAddChar (ψ : AddChar F ℂ) : Prop :=
  ∃ hψ : IsSmoothUnitaryAddChar ψ, addCharConductor hψ = 0

/-- Defining formula for `IsOrderZeroAddChar`. -/
theorem isOrderZeroAddChar_def (ψ : AddChar F ℂ) :
    IsOrderZeroAddChar ψ = (∃ hψ : IsSmoothUnitaryAddChar ψ, addCharConductor hψ = 0) := by rfl

@[simp, grind =]
theorem isOrderZeroAddChar_iff {ψ : AddChar F ℂ} :
    IsOrderZeroAddChar ψ ↔
      IsSmoothUnitaryAddChar ψ ∧ (∀ x ∈ (𝒪[F] : Set F), ψ x = 1) ∧
        ∃ x₀ ∈ valuationBall F (-1), ψ x₀ ≠ 1 := by
  rw [isOrderZeroAddChar_def]
  refine ⟨fun ⟨hψ, hc⟩ ↦ ⟨hψ, ?_⟩, fun ⟨hψ, htriv, hnontriv⟩ ↦
    ⟨hψ, (addCharConductor_eq_iff hψ 0).mpr ⟨by rwa [valuationBall_zero], by rwa [zero_sub]⟩⟩⟩
  have hs := addCharConductor_spec hψ; rwa [hc, valuationBall_zero, zero_sub] at hs

variable [MeasurableSpace F] [BorelSpace F]

/-- The $\psi$-self-dual additive Haar measure $\mu_\psi = q^{c(\psi)/2}\,\mu_F$ on $F$. -/
noncomputable def selfDualAddHaar {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) : Measure F :=
  ENNReal.ofReal ((Nat.card 𝓀[F] : ℝ) ^ ((addCharConductor hψ : ℝ) / 2)) • localAddHaar F

/-- Defining formula for `selfDualAddHaar`. -/
theorem selfDualAddHaar_def {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) :
    selfDualAddHaar hψ =
      ENNReal.ofReal ((Nat.card 𝓀[F] : ℝ) ^ ((addCharConductor hψ : ℝ) / 2)) • localAddHaar F := by
  rfl

/-- `selfDualAddHaar hψ` is an additive Haar measure on $F$. -/
instance instIsAddHaarMeasureSelfDualAddHaar {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) :
    (selfDualAddHaar hψ).IsAddHaarMeasure :=
  IsAddHaarMeasure.smul (localAddHaar F)
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Nat.card_pos) _)).ne'
    ENNReal.ofReal_ne_top

/-- When $c(\psi) = 0$, the $\psi$-self-dual Haar measure coincides with `localAddHaar F`. -/
theorem selfDualAddHaar_eq_localAddHaar_of_conductor_zero {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0) :
    selfDualAddHaar hψ = localAddHaar F := by
  rw [selfDualAddHaar_def, hc, Int.cast_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one,
    one_smul]

/-- Dilation scaling $\mu_{\psi_w} = |w|_F^{1/2}\,\mu_\psi$ of `selfDualAddHaar`. -/
theorem selfDualAddHaar_dilate {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (w : Fˣ) :
    selfDualAddHaar (hψ.dilate w) =
      ENNReal.ofReal ((normalizedAbsoluteValue F (w : F) : ℝ) ^ (1 / 2 : ℝ)) •
        selfDualAddHaar hψ := by
  have hq : 0 < (Nat.card 𝓀[F] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [selfDualAddHaar_def, selfDualAddHaar_def, smul_smul, addCharConductor_dilate hψ w,
    normalizedAbsoluteValue_coe]
  congr 1
  have habs : (((Nat.card 𝓀[F] : ℚ≥0) ^ (-(normalizedValuation F w).toAdd) : ℚ≥0) : ℝ) ^
      (1 / 2 : ℝ) = (Nat.card 𝓀[F] : ℝ) ^ (-((normalizedValuation F w).toAdd : ℝ) / 2) := by
    push_cast; rw [← Real.rpow_intCast, ← Real.rpow_mul hq.le]; congr 1; push_cast; ring
  rw [habs, ← ENNReal.ofReal_mul (Real.rpow_nonneg hq.le _), ← Real.rpow_add hq]
  congr 2; push_cast; ring

private lemma toReal_natCast_zpow (q : ℕ) (m : ℤ) : ((q : ℝ≥0∞) ^ m).toReal = (q : ℝ) ^ m := by
  cases m <;> simp [zpow_negSucc, ENNReal.toReal_inv, ENNReal.toReal_pow]

/-- Real volume of `valuationBall F n` under `selfDualAddHaar hψ`:
$\mu_\psi(\mathfrak{m}_F^n) = q^{c(\psi)/2 - n}$. -/
theorem measureReal_selfDualAddHaar_valuationBall {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) (n : ℤ) :
    (selfDualAddHaar hψ).real (valuationBall F n) =
      (Nat.card 𝓀[F] : ℝ) ^ ((addCharConductor hψ : ℝ) / 2 - n) := by
  have hq : 0 < (Nat.card 𝓀[F] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [Measure.real, selfDualAddHaar_def, smul_apply, localAddHaar_valuationBall, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hq.le _), toReal_natCast_zpow,
    ← Real.rpow_intCast, Int.cast_neg, ← Real.rpow_add hq, sub_eq_add_neg]

/-- The scalar Fourier transform $\widehat{\varphi}(x) = \int_F \varphi(y)\,\psi(x y)\,d\mu_\psi(y)$
with respect to `selfDualAddHaar hψ`. -/
noncomputable def scalarFourierTransform {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (φ : F → ℂ) (x : F) : ℂ :=
  ∫ y, φ y * ψ (x * y) ∂(selfDualAddHaar hψ)

/-- Defining formula for `scalarFourierTransform`. -/
theorem scalarFourierTransform_def {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (φ : F → ℂ) (x : F) :
    scalarFourierTransform hψ φ x = ∫ y, φ y * ψ (x * y) ∂(selfDualAddHaar hψ) := by rfl

/-- Additivity of `scalarFourierTransform` on `localSchwartz F`. -/
theorem scalarFourierTransform_add {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {φ₁ φ₂ : F → ℂ} (hφ₁ : φ₁ ∈ localSchwartz F) (hφ₂ : φ₂ ∈ localSchwartz F) (x : F) :
    scalarFourierTransform hψ (φ₁ + φ₂) x =
      scalarFourierTransform hψ φ₁ x + scalarFourierTransform hψ φ₂ x := by
  simp only [scalarFourierTransform_def, Pi.add_apply, add_mul]
  have hint (φ : F → ℂ) (hφ : φ ∈ localSchwartz F) :
      Integrable (fun y ↦ φ y * ψ (x * y)) (selfDualAddHaar hψ) :=
    (hφ.1.continuous.mul
      (hψ.1.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      hφ.2.mul_right
  exact integral_add (hint φ₁ hφ₁) (hint φ₂ hφ₂)

/-- Scalar homogeneity of `scalarFourierTransform`. -/
theorem scalarFourierTransform_smul {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (c : ℂ) (φ : F → ℂ) (x : F) :
    scalarFourierTransform hψ (c • φ) x = c * scalarFourierTransform hψ φ x := by
  simp only [scalarFourierTransform_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

end ConductorAndSelfDualHaar

/-! ### Local Quadratic Gauss Integrals and the Weil Constant -/

section GaussIntegralsAndWeilDef

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma setIntegral_add_right_eq [MeasurableSpace F] [BorelSpace F]
    {S T : Set F} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (μ : Measure F) [μ.IsAddHaarMeasure] (u : F) (hST : ∀ z, z + u ∈ S ↔ z ∈ T) (f : F → ℂ) :
    ∫ x in S, f x ∂μ = ∫ z in T, f (z + u) ∂μ := by
  rw [← integral_indicator hS, ← integral_indicator hT,
    ← integral_add_right_eq_self (S.indicator f) u]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    by_cases hz : z ∈ T <;> simp [hz, (hST z).mpr, mt (hST z).mp])

private lemma add_mem_valuationBall_iff {n : ℤ} {u : F} (hu : u ∈ valuationBall F n) (z : F) :
    z + u ∈ valuationBall F n ↔ z ∈ valuationBall F n :=
  ⟨fun hzu ↦ by simpa [add_neg_cancel_right] using
      add_mem_valuationBall hzu (neg_mem_valuationBall hu),
    fun hz ↦ add_mem_valuationBall hz hu⟩

private lemma addChar_mul_sq_eq_one {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {a : Fˣ} {k : ℤ} {z : F} (hz : z ∈ valuationBall F k)
    (hck : addCharConductor hψ ≤ (normalizedValuation F a).toAdd + 2 * k) :
    ψ ((a : F) * z ^ 2) = 1 :=
  (addCharConductor_spec hψ).1 _ (valuationBall_antitone (by omega)
    (mul_mem_valuationBall (unit_mem_valuationBall_toAdd a) (sq z ▸ mul_mem_valuationBall hz hz)))

private lemma setIntegral_smul_units_addHaar [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] (t : Fˣ) {s : Set F} (hs : MeasurableSet s)
    (f : F → ℂ) :
    ∫ x in (t : F) • s, f x ∂μ =
      ((normalizedAbsoluteValue F (t : F) : ℝ) : ℂ) * ∫ y in s, f ((t : F) * y) ∂μ := by
  let e : F ≃ₜ F := Homeomorph.mulLeft₀ ((t⁻¹ : Fˣ) : F) (t⁻¹).ne_zero
  have hpre (u : Set F) : e ⁻¹' u = (t : F) • u := by
    ext x; simp only [mem_preimage, mem_smul_set, smul_eq_mul]
    refine ⟨fun hx ↦ ⟨e x, hx, ?_⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
    · change (t : F) * (((t⁻¹ : Fˣ) : F) * x) = x; simp
    · rw [← hxy]; change (((t⁻¹ : Fˣ) : F) * ((t : F) * y)) ∈ u
      rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hmap : μ.map e.toMeasurableEquiv = (normalizedAbsoluteValue F (t : F) : ℝ≥0∞) • μ := by
    ext u hu
    rw [Measure.map_apply e.toMeasurableEquiv.measurable hu,
      show ⇑e.toMeasurableEquiv = ⇑e from rfl, hpre, addHaar_smul_units, smul_apply, smul_eq_mul]
  rw [← integral_indicator (hpre s ▸ hs.preimage e.continuous.measurable), ← integral_indicator hs]
  have hind (x : F) : ((t : F) • s).indicator f x =
      s.indicator (fun y ↦ f ((t : F) * y)) (e.toMeasurableEquiv x) := by
    have hmem : x ∈ (t : F) • s ↔ e.toMeasurableEquiv x ∈ s := by rw [← hpre]; rfl
    by_cases hx : x ∈ (t : F) • s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)]
      change f x = f ((t : F) * (((t⁻¹ : Fˣ) : F) * x)); simp
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx)]
  simp_rw [hind]; rw [← integral_map_equiv e.toMeasurableEquiv, hmap, integral_smul_measure,
    Complex.real_smul]; congr 1

/-- The integral local quadratic Gauss integral
$I_\psi(a) = \int_{\mathcal{O}_F} \psi(a x^2)\,d\mu_F(x)$. -/
noncomputable def localQuadGaussIntegral [MeasurableSpace F] [BorelSpace F]
    (ψ : AddChar F ℂ) (a : F) : ℂ :=
  ∫ x in (𝒪[F] : Set F), ψ (a * x ^ 2) ∂(localAddHaar F)

/-- Defining formula for `localQuadGaussIntegral`. -/
theorem localQuadGaussIntegral_def [MeasurableSpace F] [BorelSpace F]
    (ψ : AddChar F ℂ) (a : F) :
    localQuadGaussIntegral ψ a = ∫ x in (𝒪[F] : Set F), ψ (a * x ^ 2) ∂(localAddHaar F) := by rfl

/-- The unit local quadratic Gauss integral
$I_\psi^*(a) = \int_{\mathcal{O}_F^\times} \psi(a x^2)\,d\mu_F(x)$. -/
noncomputable def unitQuadGaussIntegral [MeasurableSpace F] [BorelSpace F]
    (ψ : AddChar F ℂ) (a : F) : ℂ :=
  ∫ x in valuationSphere F 0, ψ (a * x ^ 2) ∂(localAddHaar F)

/-- Defining formula for `unitQuadGaussIntegral`. -/
theorem unitQuadGaussIntegral_def [MeasurableSpace F] [BorelSpace F]
    (ψ : AddChar F ℂ) (a : F) :
    unitQuadGaussIntegral ψ a = ∫ x in valuationSphere F 0, ψ (a * x ^ 2) ∂(localAddHaar F) := by
  rfl

/-- Shell decomposition $I_\psi^*(a) = I_\psi(a) - q^{-1} I_\psi(a \varpi^2)$ for any continuous
additive character $\psi$ and uniformizer $\varpi \in F^\times$ with $v_F(\varpi) = 1$. -/
theorem unitQuadGaussIntegral_eq_sub [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : Continuous ψ) (a : F) {ϖ : Fˣ}
    (hϖ : normalizedValuation F ϖ = .ofAdd 1) :
    unitQuadGaussIntegral ψ a =
      localQuadGaussIntegral ψ a -
        (Nat.card 𝓀[F] : ℂ)⁻¹ * localQuadGaussIntegral ψ (a * (ϖ : F) ^ 2) := by
  rw [unitQuadGaussIntegral_def, localQuadGaussIntegral_def, localQuadGaussIntegral_def]
  have hunion : (𝒪[F] : Set F) = valuationSphere F 0 ∪ valuationBall F 1 := by
    rw [← valuationBall_zero, valuationSphere_eq_sdiff 0, zero_add,
      sdiff_union_of_subset (valuationBall_antitone zero_le_one)]
  have hint : IntegrableOn (fun x : F ↦ ψ (a * x ^ 2)) (𝒪[F] : Set F) (localAddHaar F) :=
    (hψ.comp (continuous_const.mul (continuous_pow 2))).continuousOn.integrableOn_compact
      (valuationBall_zero (K := F) ▸ isCompact_valuationBall 0)
  have hmeas_int := (valuationBall_zero (K := F) ▸ isOpen_valuationBall (F := F) 0).measurableSet
  have hsplit : ∫ x in (𝒪[F] : Set F), ψ (a * x ^ 2) ∂(localAddHaar F) =
      ∫ x in valuationSphere F 0, ψ (a * x ^ 2) ∂(localAddHaar F) +
        ∫ x in valuationBall F 1, ψ (a * x ^ 2) ∂(localAddHaar F) := by
    conv_lhs => rw [hunion]
    have hdisj : Disjoint (valuationSphere F 0) (valuationBall F 1) := by
      rw [valuationSphere_eq_sdiff 0, zero_add]; exact disjoint_sdiff_self_left
    exact setIntegral_union hdisj (isOpen_valuationBall 1).measurableSet
      (hint.mono_set (hunion ▸ subset_union_left)) (hint.mono_set (hunion ▸ subset_union_right))
  have hscale :=
    setIntegral_smul_units_addHaar (localAddHaar F) ϖ hmeas_int (fun x ↦ ψ (a * x ^ 2))
  have hball1 : valuationBall F 1 = (ϖ : F) • (𝒪[F] : Set F) := by
    simpa using valuationBall_eq_smul_integer hϖ 1
  rw [← hball1,
    show ((normalizedAbsoluteValue F (ϖ : F) : ℝ) : ℂ) = (Nat.card 𝓀[F] : ℂ)⁻¹ by
      rw [normalizedAbsoluteValue_coe, hϖ, toAdd_ofAdd, zpow_neg_one]; push_cast; rfl,
    setIntegral_congr_fun hmeas_int fun y _ ↦ (by ring_nf :
      ψ (a * ((ϖ : F) * y) ^ 2) = ψ (a * (ϖ : F) ^ 2 * y ^ 2))] at hscale
  rw [hsplit, hscale]; ring

/-- Functional equation defining a Weil constant $\alpha \in \mathbb{C}$ for $(\psi, a)$ on
$C_c^\infty(F)$. -/
def IsWeilConstant [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (a : Fˣ) (α : ℂ) : Prop :=
  ∀ φ ∈ localSchwartz F,
    ∫ x, φ x * ψ ((a : F) * x ^ 2) ∂(selfDualAddHaar hψ) =
      α * (((normalizedAbsoluteValue F (2 * (a : F)) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ x, scalarFourierTransform hψ φ x * ψ (-x ^ 2 / (4 * (a : F))) ∂(selfDualAddHaar hψ)

/-- Defining formula for `IsWeilConstant`. -/
theorem isWeilConstant_def [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (a : Fˣ) (α : ℂ) :
    IsWeilConstant hψ a α = ∀ φ ∈ localSchwartz F,
      ∫ x, φ x * ψ ((a : F) * x ^ 2) ∂(selfDualAddHaar hψ) =
        α * (((normalizedAbsoluteValue F (2 * (a : F)) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ∫ x, scalarFourierTransform hψ φ x * ψ (-x ^ 2 / (4 * (a : F)))
            ∂(selfDualAddHaar hψ) := by rfl

/-- The $m$-th truncated oscillatory Weil integral
$J_m(\psi, a) = |2a|_F^{1/2} \int_{\mathfrak{m}_F^m} \psi(a x^2)\,d\mu_\psi(x)$. -/
noncomputable def truncatedWeilIntegral [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (a : Fˣ) (m : ℤ) : ℂ :=
  (((normalizedAbsoluteValue F (2 * (a : F)) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
    ∫ x in valuationBall F m, ψ ((a : F) * x ^ 2) ∂(selfDualAddHaar hψ)

/-- Defining formula for `truncatedWeilIntegral`. -/
theorem truncatedWeilIntegral_def [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (a : Fˣ) (m : ℤ) :
    truncatedWeilIntegral hψ a m =
      (((normalizedAbsoluteValue F (2 * (a : F)) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ∫ x in valuationBall F m, ψ ((a : F) * x ^ 2) ∂(selfDualAddHaar hψ) := by rfl

private lemma exists_unit_mul_mem_valuationBall_ne_one {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) {n : ℤ} {w : F}
    (hw : w ∉ valuationBall F (addCharConductor hψ - n)) :
    ∃ u ∈ valuationBall F n, ψ (w * u) ≠ 1 := by
  rcases (addCharConductor_spec hψ).2 with ⟨x₀, hx₀_mem, hx₀_ne⟩
  let wu : Fˣ := Units.mk0 w (fun h0 ↦ hw (h0 ▸ zero_mem_valuationBall _))
  have hvw_lt : (normalizedValuation F wu).toAdd < addCharConductor hψ - n := by
    by_contra hge
    exact hw (valuationBall_antitone (not_lt.mp hge) (unit_mem_valuationBall_toAdd wu))
  have hinv := unit_mem_valuationBall_toAdd wu⁻¹; rw [map_inv, toAdd_inv] at hinv
  refine ⟨((wu⁻¹ : Fˣ) : F) * x₀,
    valuationBall_antitone (by omega) (mul_mem_valuationBall hinv hx₀_mem), ?_⟩
  change ψ ((wu : F) * (((wu⁻¹ : Fˣ) : F) * x₀)) ≠ 1
  simpa [← mul_assoc, ← Units.val_mul] using hx₀_ne

private lemma setIntegral_valuationBall_addChar [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (μ : Measure F) [μ.IsAddHaarMeasure]
    (n : ℤ) (w : F) :
    ∫ y in valuationBall F n, ψ (w * y) ∂μ =
      (valuationBall F (addCharConductor hψ - n)).indicator
        (fun _ ↦ (μ.real (valuationBall F n) : ℂ)) w := by
  by_cases hw : w ∈ valuationBall F (addCharConductor hψ - n)
  · rw [Set.indicator_of_mem hw, setIntegral_congr_fun (isOpen_valuationBall n).measurableSet
      fun y hy ↦ (addCharConductor_spec hψ).1 (w * y)
        (sub_add_cancel (addCharConductor hψ) n ▸ mul_mem_valuationBall hw hy),
      setIntegral_const, Complex.real_smul, mul_one]
  · rw [Set.indicator_of_notMem hw]
    obtain ⟨u, hu_mem, hwu_ne⟩ := exists_unit_mul_mem_valuationBall_ne_one hψ hw
    set I : ℂ := ∫ y in valuationBall F n, ψ (w * y) ∂μ
    have hmeas := (isOpen_valuationBall (F := F) n).measurableSet
    have hshift : ψ (w * u) * I = I := by
      dsimp only [I]; rw [← integral_const_mul]
      simp_rw [show ∀ y : F, ψ (w * u) * ψ (w * y) = ψ (w * (y + u)) from fun y ↦ by
        rw [mul_add, add_comm (w * y), AddChar.map_add_eq_mul]]
      exact (setIntegral_add_right_eq hmeas hmeas μ u
        (add_mem_valuationBall_iff hu_mem) (fun z ↦ ψ (w * z))).symm
    exact (mul_eq_zero.mp (show (ψ (w * u) - 1) * I = 0 by linear_combination hshift)).resolve_left
      (sub_ne_zero.mpr hwu_ne)

private lemma setIntegral_swap_compact [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [IsFiniteMeasureOnCompacts μ] {S H : Set F} (hSc : IsCompact S)
    (hHc : IsCompact H) (g : F → F → ℂ) (hg : Continuous (fun p : F × F ↦ g p.1 p.2)) :
    ∫ h in H, (∫ x in S, g h x ∂μ) ∂μ = ∫ x in S, (∫ h in H, g h x ∂μ) ∂μ :=
  integral_integral_swap (Measure.prod_restrict H S (μ := μ) (ν := μ) ▸
    hg.continuousOn.integrableOn_compact (hHc.prod hSc))

private lemma toAdd_normalizedValuation_two_nonneg (h2 : (2 : F) ≠ 0) :
    0 ≤ (normalizedValuation F (Units.mk0 2 h2)).toAdd :=
  (mem_integer_iff_toAdd_normalizedValuation_nonneg _).mp (natCast_mem 𝒪[F] 2)

private lemma setIntegral_valuationBall_sub_one_eq [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (h2 : (2 : F) ≠ 0) (a : Fˣ) (m : ℤ)
    (hm : 2 * m ≤ addCharConductor hψ -
      (normalizedValuation F (Units.mk0 2 h2 * Units.mk0 2 h2 * a)).toAdd) :
    ∫ x in valuationBall F (m - 1), ψ ((a : F) * x ^ 2) ∂(selfDualAddHaar hψ) =
      ∫ x in valuationBall F m, ψ ((a : F) * x ^ 2) ∂(selfDualAddHaar hψ) := by
  set μ := selfDualAddHaar hψ; set c := addCharConductor hψ
  have hv2 := toAdd_normalizedValuation_two_nonneg h2
  set u2 : Fˣ := Units.mk0 2 h2; set u2a : Fˣ := u2 * a
  have hv4a : (normalizedValuation F (u2 * u2 * a)).toAdd =
      2 * (normalizedValuation F u2).toAdd + (normalizedValuation F a).toAdd := by
    simp only [map_mul, toAdd_mul]; ring
  have hv2a : (normalizedValuation F u2a).toAdd =
      (normalizedValuation F u2).toAdd + (normalizedValuation F a).toAdd := by
    simp only [u2a, map_mul, toAdd_mul]
  set k : ℤ := c - m - (normalizedValuation F u2a).toAdd
  have hmk : m ≤ k := by omega
  have hck : c ≤ (normalizedValuation F a).toAdd + 2 * k := by omega
  have hunion : valuationBall F (m - 1) = valuationSphere F (m - 1) ∪ valuationBall F m := by
    rw [valuationSphere_eq_sdiff (m - 1), sub_add_cancel,
      sdiff_union_of_subset (valuationBall_antitone (by omega))]
  have hint : IntegrableOn (fun x : F ↦ ψ ((a : F) * x ^ 2)) (valuationBall F (m - 1)) μ :=
    (hψ.1.comp (continuous_const.mul (continuous_pow 2))).continuousOn.integrableOn_compact
      (isCompact_valuationBall (m - 1))
  rw [hunion, setIntegral_union
    (by rw [valuationSphere_eq_sdiff (m - 1), sub_add_cancel]; exact disjoint_sdiff_self_left)
    (isOpen_valuationBall m).measurableSet
    (hint.mono_set (valuationSphere_eq_sdiff (K := F) (m - 1) ▸ sdiff_subset))
    (hint.mono_set (valuationBall_antitone (by omega)))]
  suffices hS : ∫ x in valuationSphere F (m - 1), ψ ((a : F) * x ^ 2) ∂μ = 0 by rw [hS, zero_add]
  set S := valuationSphere F (m - 1); set H := valuationBall F k
  set I : ℂ := ∫ x in S, ψ ((a : F) * x ^ 2) ∂μ
  have hmeasS := (isOpen_valuationSphere (F := F) (m - 1)).measurableSet
  have hshift (h : F) (hh : h ∈ H) :
      I = ∫ x in S, ψ ((a : F) * x ^ 2) * ψ ((2 * (a : F) * x) * h) ∂μ := by
    have hh_m : h ∈ valuationBall F m := valuationBall_antitone hmk hh
    have hh_m1 : h ∈ valuationBall F (m - 1) := valuationBall_antitone (by omega) hh_m
    have hmem_S (x : F) : x + h ∈ S ↔ x ∈ S := by
      simp only [S, valuationSphere_eq_sdiff, sub_add_cancel, Set.mem_sdiff,
        add_mem_valuationBall_iff hh_m1, add_mem_valuationBall_iff hh_m]
    dsimp only [I]; rw [setIntegral_add_right_eq hmeasS hmeasS μ h hmem_S]
    refine setIntegral_congr_fun hmeasS fun x _ ↦ ?_
    rw [show (a : F) * (x + h) ^ 2 = (a : F) * x ^ 2 + (2 * (a : F) * x) * h + (a : F) * h ^ 2 by
        ring, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, addChar_mul_sq_eq_one hψ hh hck,
      mul_one]
  have havg : (μ.real H : ℂ) * I =
      ∫ h in H, (∫ x in S, ψ ((a : F) * x ^ 2) * ψ ((2 * (a : F) * x) * h) ∂μ) ∂μ := by
    rw [← setIntegral_congr_fun (isOpen_valuationBall k).measurableSet hshift, setIntegral_const,
      Complex.real_smul]
  rw [setIntegral_swap_compact μ (isCompact_valuationSphere (m - 1)) (isCompact_valuationBall k)
    (fun h x ↦ ψ ((a : F) * x ^ 2) * ψ ((2 * (a : F) * x) * h))
    ((hψ.1.comp (continuous_const.mul (continuous_snd.pow 2))).mul
      (hψ.1.comp ((continuous_const.mul continuous_snd).mul continuous_fst)))] at havg
  have hzero (x : F) (hx : x ∈ S) :
      ∫ h in H, ψ ((a : F) * x ^ 2) * ψ ((2 * (a : F) * x) * h) ∂μ = 0 := by
    rw [integral_const_mul, setIntegral_valuationBall_addChar hψ μ k (2 * (a : F) * x)]
    let xu : Fˣ := Units.mk0 x (fun h0 ↦ zero_notMem_valuationSphere (m - 1) (h0 ▸ hx))
    have hvx : (normalizedValuation F xu).toAdd = m - 1 := by
      have hs := mem_valuationSphere_iff.mp hx
      rw [show x = (xu : F) from rfl, normalizedValuationWithZero_coe, WithZero.exp_eq_coe_ofAdd,
        ← ofAdd_toAdd (normalizedValuation F xu)] at hs
      exact Multiplicative.ofAdd.injective (WithZero.coe_inj.mp hs)
    have h2ax : 2 * (a : F) * x = ((u2a * xu : Fˣ) : F) := rfl
    rw [h2ax, Set.indicator_of_notMem (not_mem_valuationBall_of_toAdd_lt
      (by rw [map_mul, toAdd_mul, hvx]; omega)), mul_zero]
  rw [setIntegral_congr_fun hmeasS hzero, integral_zero] at havg
  exact (mul_eq_zero.mp havg).resolve_left <| Complex.ofReal_ne_zero.mpr <| by
    rw [measureReal_selfDualAddHaar_valuationBall]
    exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Nat.card_pos) _).ne'

/-- **Stationary-phase stabilization:** `truncatedWeilIntegral hψ a m` is constant for all
$m \le \lfloor (c(\psi) - v_F(4a)) / 2 \rfloor$. -/
theorem truncatedWeilIntegral_eq_of_le [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (h2 : (2 : F) ≠ 0) (a : Fˣ)
    {m m₀ : ℤ} (hmm₀ : m ≤ m₀)
    (hm₀ : 2 * m₀ ≤ addCharConductor hψ -
      (normalizedValuation F (Units.mk0 2 h2 * Units.mk0 2 h2 * a)).toAdd) :
    truncatedWeilIntegral hψ a m = truncatedWeilIntegral hψ a m₀ := by
  rw [truncatedWeilIntegral_def, truncatedWeilIntegral_def]; congr 1
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m₀ = m + d := ⟨(m₀ - m).toNat, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ih (by omega) (by omega)]
    have hstep := setIntegral_valuationBall_sub_one_eq hψ h2 a (m + ((d + 1 : ℕ) : ℤ))
      (by push_cast at hm₀ ⊢; omega)
    rwa [show m + ((d + 1 : ℕ) : ℤ) - 1 = m + (d : ℤ) by omega] at hstep

/-- **The Weil constant $\alpha_\psi(a) \in \mathbb{C}$:** the stabilized value of $J_m(\psi, a)$
at $m = \lfloor (c(\psi) - v_F(4a)) / 2 \rfloor$. -/
noncomputable def weilConstant {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (h2 : (2 : F) ≠ 0) (a : Fˣ) : ℂ :=
  let _ : MeasurableSpace F := borel F; let _ : BorelSpace F := ⟨rfl⟩
  truncatedWeilIntegral hψ a
    ((addCharConductor hψ -
      (normalizedValuation F (Units.mk0 2 h2 * Units.mk0 2 h2 * a)).toAdd) / 2)

/-- Defining formula for `weilConstant`. -/
theorem weilConstant_def {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (h2 : (2 : F) ≠ 0) (a : Fˣ) :
    weilConstant hψ h2 a =
      (let _ : MeasurableSpace F := borel F; let _ : BorelSpace F := ⟨rfl⟩
       truncatedWeilIntegral hψ a
         ((addCharConductor hψ -
           (normalizedValuation F (Units.mk0 2 h2 * Units.mk0 2 h2 * a)).toAdd) / 2)) := by rfl

/-- For any Borel measurable space on $F$ and $2m \le c(\psi) - v_F(4a)$, `weilConstant hψ h2 a`
equals `truncatedWeilIntegral hψ a m`. -/
theorem weilConstant_eq_truncatedWeilIntegral [mF : MeasurableSpace F] [hBF : BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (h2 : (2 : F) ≠ 0) (a : Fˣ)
    {m : ℤ} (hm : 2 * m ≤ addCharConductor hψ -
      (normalizedValuation F (Units.mk0 2 h2 * Units.mk0 2 h2 * a)).toAdd) :
    weilConstant hψ h2 a = truncatedWeilIntegral hψ a m := by
  rcases hBF with ⟨rfl⟩; let _ : MeasurableSpace F := borel F; let _ : BorelSpace F := ⟨rfl⟩
  rw [weilConstant_def]
  set q := (addCharConductor hψ -
    (normalizedValuation F (Units.mk0 2 h2 * Units.mk0 2 h2 * a)).toAdd) / 2
  exact (truncatedWeilIntegral_eq_of_le hψ h2 a (by dsimp [q]; omega) (by dsimp [q]; omega)).symm

/-- Unitarity $|\alpha_\psi(a)| = 1$ of the Weil constant. -/
theorem norm_weilConstant {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (h2 : (2 : F) ≠ 0) (a : Fˣ) : ‖weilConstant hψ h2 a‖ = 1 := by
  let _ : MeasurableSpace F := borel F; let _ : BorelSpace F := ⟨rfl⟩
  have hv2 := toAdd_normalizedValuation_two_nonneg h2
  set u2 : Fˣ := Units.mk0 2 h2; set u2a : Fˣ := u2 * a; set c := addCharConductor hψ
  set m := (c - (normalizedValuation F (u2 * u2 * a)).toAdd) / 2
  have hm : 2 * m ≤ c - (normalizedValuation F (u2 * u2 * a)).toAdd := by dsimp [m]; omega
  rw [weilConstant_eq_truncatedWeilIntegral hψ h2 a hm, truncatedWeilIntegral_def]
  set μ := selfDualAddHaar hψ; set L := valuationBall F m
  set I : ℂ := ∫ x in L, ψ ((a : F) * x ^ 2) ∂μ
  have hv2a : (normalizedValuation F u2a).toAdd =
      (normalizedValuation F u2).toAdd + (normalizedValuation F a).toAdd := by
    simp only [u2a, map_mul, toAdd_mul]
  have hv4a : (normalizedValuation F (u2 * u2 * a)).toAdd =
      2 * (normalizedValuation F u2).toAdd + (normalizedValuation F a).toAdd := by
    simp only [map_mul, toAdd_mul]; ring
  set k : ℤ := c - m - (normalizedValuation F u2a).toAdd
  have hmk : m ≤ k := by omega
  have hck : c ≤ (normalizedValuation F a).toAdd + 2 * k := by omega
  have hmeasL := (isOpen_valuationBall (F := F) m).measurableSet
  have hstar_I : star I = ∫ y in L, ψ (-((a : F) * y ^ 2)) ∂μ := by
    dsimp only [I]; rw [RCLike.star_def, ← integral_conj]
    exact setIntegral_congr_fun hmeasL fun y _ ↦ by rw [← RCLike.star_def, ← hψ.apply_neg]
  have hprod : star I * I =
      ∫ y in L, (∫ x in L, ψ (-((a : F) * y ^ 2)) * ψ ((a : F) * x ^ 2) ∂μ) ∂μ := by
    simp_rw [integral_const_mul, integral_mul_const, ← hstar_I]; rfl
  have hsub_y (y : F) (hy : y ∈ L) :
      ∫ x in L, ψ (-((a : F) * y ^ 2)) * ψ ((a : F) * x ^ 2) ∂μ =
        ∫ z in L, ψ ((a : F) * z ^ 2) * ψ ((2 * (a : F) * z) * y) ∂μ := by
    rw [setIntegral_add_right_eq hmeasL hmeasL μ y (add_mem_valuationBall_iff hy)]
    exact setIntegral_congr_fun hmeasL fun z _ ↦ by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
  rw [setIntegral_congr_fun hmeasL hsub_y,
    setIntegral_swap_compact μ (isCompact_valuationBall m) (isCompact_valuationBall m)
      (fun y z ↦ ψ ((a : F) * z ^ 2) * ψ ((2 * (a : F) * z) * y))
      ((hψ.1.comp (continuous_const.mul (continuous_snd.pow 2))).mul
        (hψ.1.comp ((continuous_const.mul continuous_snd).mul continuous_fst)))] at hprod
  have hinner (z : F) : ∫ y in L, ψ ((a : F) * z ^ 2) * ψ ((2 * (a : F) * z) * y) ∂μ =
      (valuationBall F k).indicator (fun _ ↦ (μ.real L : ℂ)) z := by
    rw [integral_const_mul, setIntegral_valuationBall_addChar hψ μ m (2 * (a : F) * z)]
    have hmem_k : 2 * (a : F) * z ∈ valuationBall F (c - m) ↔ z ∈ valuationBall F k := by
      change (u2a : F) * z ∈ valuationBall F (c - m) ↔ z ∈ valuationBall F k
      rw [show c - m = k + (normalizedValuation F u2a).toAdd by dsimp [k]; ring]
      exact mul_unit_mem_valuationBall_iff u2a k z
    by_cases hz : z ∈ valuationBall F k
    · rw [Set.indicator_of_mem (hmem_k.mpr hz), Set.indicator_of_mem hz,
        addChar_mul_sq_eq_one hψ hz hck, one_mul]
    · rw [Set.indicator_of_notMem (mt hmem_k.mp hz), Set.indicator_of_notMem hz, mul_zero]
  rw [setIntegral_congr_fun hmeasL fun z _ ↦ hinner z,
    setIntegral_indicator (isOpen_valuationBall k).measurableSet,
    inter_eq_self_of_subset_right (valuationBall_antitone hmk), setIntegral_const,
    Complex.real_smul] at hprod
  have hnorm_I_sq : ‖I‖ ^ 2 = μ.real (valuationBall F k) * μ.real L := by
    have hc_eq : ((‖I‖ ^ 2 : ℝ) : ℂ) = star I * I := by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hprod] at hc_eq; exact_mod_cast hc_eq
  have hq : 0 < (Nat.card 𝓀[F] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have habs_2a : (normalizedAbsoluteValue F (2 * (a : F)) : ℝ) =
      (Nat.card 𝓀[F] : ℝ) ^ (-(normalizedValuation F u2a).toAdd : ℝ) := by
    change ((normalizedAbsoluteValue F (u2a : F) : ℚ≥0) : ℝ) = _
    rw [normalizedAbsoluteValue_coe]; push_cast; rw [← Real.rpow_intCast, Int.cast_neg]
  have hsq_one :
      ‖(((normalizedAbsoluteValue F (2 * (a : F)) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * I‖ ^ 2 = 1 := by
    rw [norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, hnorm_I_sq, habs_2a,
      measureReal_selfDualAddHaar_valuationBall, measureReal_selfDualAddHaar_valuationBall,
      ← Real.rpow_add hq, ← Real.rpow_add hq,
      show -((normalizedValuation F u2a).toAdd : ℝ) +
        (((c : ℝ) / 2 - (k : ℝ)) + ((c : ℝ) / 2 - (m : ℝ))) = 0 by dsimp [k]; push_cast; ring,
      Real.rpow_zero]
  nlinarith [norm_nonneg
    ((((normalizedAbsoluteValue F (2 * (a : F)) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * I)]

/-- The Weil constant is nonzero everywhere. -/
theorem weilConstant_ne_zero {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (h2 : (2 : F) ≠ 0) (a : Fˣ) : weilConstant hψ h2 a ≠ 0 := fun h0 ↦ by
  have hn := norm_weilConstant hψ h2 a; rw [h0, norm_zero] at hn; exact zero_ne_one hn

/-- Conjugation law $\alpha_\psi(-a) = \overline{\alpha_\psi(a)}$. -/
theorem weilConstant_neg {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (h2 : (2 : F) ≠ 0) (a : Fˣ) :
    weilConstant hψ h2 (-a) = starRingEnd ℂ (weilConstant hψ h2 a) := by
  let _ : MeasurableSpace F := borel F; let _ : BorelSpace F := ⟨rfl⟩
  let u2 : Fˣ := Units.mk0 2 h2
  have hv_neg : normalizedValuation F (u2 * u2 * (-a)) = normalizedValuation F (u2 * u2 * a) := by
    rw [mul_neg, normalizedValuation_neg]
  set m := (addCharConductor hψ - (normalizedValuation F (u2 * u2 * a)).toAdd) / 2
  have hm : 2 * m ≤ addCharConductor hψ - (normalizedValuation F (u2 * u2 * a)).toAdd := by
    dsimp [m]; omega
  have habs_neg : normalizedAbsoluteValue F (2 * ((-a : Fˣ) : F)) =
      normalizedAbsoluteValue F (2 * (a : F)) := by
    rw [Units.val_neg, mul_neg, normalizedAbsoluteValue_neg]
  rw [weilConstant_eq_truncatedWeilIntegral hψ h2 (-a) (by rwa [hv_neg]),
    weilConstant_eq_truncatedWeilIntegral hψ h2 a hm,
    truncatedWeilIntegral_def, truncatedWeilIntegral_def, habs_neg,
    RingHom.map_mul (starRingEnd ℂ), Complex.conj_ofReal]
  congr 1; rw [← integral_conj]
  exact setIntegral_congr_fun (isOpen_valuationBall m).measurableSet fun x _ ↦ by
    rw [Units.val_neg, neg_mul, hψ.apply_neg, RCLike.star_def]

/-- Inversion law $\alpha_\psi(a)^{-1} = \alpha_\psi(-a)$. -/
theorem weilConstant_inv {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (h2 : (2 : F) ≠ 0) (a : Fˣ) : (weilConstant hψ h2 a)⁻¹ = weilConstant hψ h2 (-a) := by
  rw [weilConstant_neg]
  exact inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj', norm_weilConstant]; norm_num)

/-- Square-scaling invariance $\alpha_\psi(a b^2) = \alpha_\psi(a)$. -/
theorem weilConstant_mul_sq {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (h2 : (2 : F) ≠ 0) (a b : Fˣ) : weilConstant hψ h2 (a * b ^ 2) = weilConstant hψ h2 a := by
  let _ : MeasurableSpace F := borel F; let _ : BorelSpace F := ⟨rfl⟩
  set u2 : Fˣ := Units.mk0 2 h2; set c := addCharConductor hψ
  set vb := (normalizedValuation F b).toAdd
  have hv_sq : (normalizedValuation F (u2 * u2 * (a * b ^ 2))).toAdd =
      (normalizedValuation F (u2 * u2 * a)).toAdd + 2 * vb := by
    rw [← mul_assoc (u2 * u2) a, map_mul, map_pow, toAdd_mul]; simp [vb, two_mul]
  set m := (c - (normalizedValuation F (u2 * u2 * (a * b ^ 2))).toAdd) / 2
  have hm1 : 2 * m ≤ c - (normalizedValuation F (u2 * u2 * (a * b ^ 2))).toAdd := by
    dsimp [m]; omega
  have hm2 : 2 * (m + vb) ≤ c - (normalizedValuation F (u2 * u2 * a)).toAdd := by omega
  rw [weilConstant_eq_truncatedWeilIntegral hψ h2 (a * b ^ 2) hm1,
    weilConstant_eq_truncatedWeilIntegral hψ h2 a hm2,
    truncatedWeilIntegral_def, truncatedWeilIntegral_def, ← smul_unit_valuationBall b m,
    setIntegral_smul_units_addHaar (selfDualAddHaar hψ) b (isOpen_valuationBall m).measurableSet,
    setIntegral_congr_fun (isOpen_valuationBall m).measurableSet fun y _ ↦ (by
      congr 1; push_cast; ring :
      ψ ((a : F) * ((b : F) * y) ^ 2) = ψ (((a * b ^ 2 : Fˣ) : F) * y ^ 2)), ← mul_assoc]
  congr 1
  have hb_pos : 0 < (normalizedAbsoluteValue F (b : F) : ℝ) := by
    exact_mod_cast (normalizedAbsoluteValue F).pos b.ne_zero
  have hab2 : (normalizedAbsoluteValue F (2 * ((a * b ^ 2 : Fˣ) : F)) : ℝ) =
      (normalizedAbsoluteValue F (2 * (a : F)) : ℝ) *
        (normalizedAbsoluteValue F (b : F) : ℝ) ^ (2 : ℕ) := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, ← mul_assoc, map_mul, map_pow]; push_cast; rfl
  rw [hab2, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hb_pos.le, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hb_pos.ne']

/-- Character-dilation law $\alpha_{\psi_w}(a) = \alpha_\psi(w a)$. -/
theorem weilConstant_dilate {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (h2 : (2 : F) ≠ 0) (w a : Fˣ) :
    weilConstant (hψ.dilate w) h2 a = weilConstant hψ h2 (w * a) := by
  let _ : MeasurableSpace F := borel F; let _ : BorelSpace F := ⟨rfl⟩
  let u2 : Fˣ := Units.mk0 2 h2
  have hcond : addCharConductor (hψ.dilate w) - (normalizedValuation F (u2 * u2 * a)).toAdd =
      addCharConductor hψ - (normalizedValuation F (u2 * u2 * (w * a))).toAdd := by
    rw [addCharConductor_dilate hψ w, show u2 * u2 * (w * a) = w * (u2 * u2 * a) from
      Units.ext (by push_cast; ring)]; simp only [map_mul, toAdd_mul]; ring
  set m := (addCharConductor hψ - (normalizedValuation F (u2 * u2 * (w * a))).toAdd) / 2
  have hm : 2 * m ≤ addCharConductor hψ - (normalizedValuation F (u2 * u2 * (w * a))).toAdd := by
    dsimp [m]; omega
  rw [weilConstant_eq_truncatedWeilIntegral (hψ.dilate w) h2 a (by rwa [hcond]),
    weilConstant_eq_truncatedWeilIntegral hψ h2 (w * a) hm,
    truncatedWeilIntegral_def, truncatedWeilIntegral_def, selfDualAddHaar_dilate hψ w,
    Measure.restrict_smul, integral_smul_measure, Complex.real_smul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _),
    setIntegral_congr_fun (isOpen_valuationBall m).measurableSet fun x _ ↦ (by
      simp [Units.val_mul, mul_assoc] :
      (dilateAddChar ψ (w : F)) ((a : F) * x ^ 2) = ψ (((w * a : Fˣ) : F) * x ^ 2)), ← mul_assoc]
  congr 1
  have habs : (normalizedAbsoluteValue F (2 * ((w * a : Fˣ) : F)) : ℝ) =
      (normalizedAbsoluteValue F (2 * (a : F)) : ℝ) * (normalizedAbsoluteValue F (w : F) : ℝ) := by
    rw [Units.val_mul, show 2 * ((w : F) * (a : F)) = (2 * (a : F)) * (w : F) by ring, map_mul]
    push_cast; rfl
  rw [habs, Real.mul_rpow (by positivity) (by positivity), Complex.ofReal_mul]

private lemma exists_subset_valuationBall_of_isCompact {K : Set F} (hK : IsCompact K) :
    ∃ M : ℤ, K ⊆ valuationBall F M := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun m : ℤ ↦ valuationBall F m) isOpen_valuationBall
    fun x _ ↦ by
      obtain ⟨m, hm⟩ := exists_mem_localLatticeBox (F := F) (d := 1) (fun _ ↦ x)
      exact mem_iUnion.mpr ⟨m, mem_localLatticeBox_iff.mp hm 0⟩
  rcases t.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun x hx ↦ by simp at ht; simp [ht] at hx⟩
  · exact ⟨t.inf' hne id, fun x hx ↦ by
      rcases mem_iUnion₂.mp (ht hx) with ⟨m, hm, hxm⟩
      exact valuationBall_antitone (Finset.inf'_le id hm) hxm⟩

/-- **Weil's local functional equation:** `weilConstant hψ h2 a` satisfies `IsWeilConstant hψ a`
on the full Schwartz–Bruhat space $C_c^\infty(F)$. -/
theorem isWeilConstant_weilConstant [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (h2 : (2 : F) ≠ 0) (a : Fˣ) :
    IsWeilConstant hψ a (weilConstant hψ h2 a) := by
  classical
  rw [isWeilConstant_def]; intro φ hφ
  rcases mem_localSchwartz_iff.mp hφ with ⟨hφ_lc, hφ_supp⟩
  obtain ⟨M, hM⟩ := exists_subset_valuationBall_of_isCompact hφ_supp.isCompact
  have hconst (x : F) : ∃ m : ℤ, ∀ u ∈ valuationBall F m, φ (x + u) = φ x := by
    have hev : {y : F | φ y = φ x} ∈ 𝓝 (x + 0) := by rw [add_zero]; exact hφ_lc.eventually_eq x
    obtain ⟨m, hm⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero
      ((continuous_apply (0 : Fin 1)).continuousAt.preimage_mem_nhds
        ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds hev))
    exact ⟨m, fun u hu ↦ hm (mem_localLatticeBox_iff.mpr fun _ ↦ hu)⟩
  choose m hm using hconst
  obtain ⟨t₀, -, ht₀_cov⟩ := hφ_supp.isCompact.elim_nhds_subcover
    (fun x ↦ x +ᵥ valuationBall F (m x)) fun x _ ↦
    ((isOpen_valuationBall (m x)).vadd x).mem_nhds ⟨0, zero_mem_valuationBall _, add_zero x⟩
  let n₀ := (insert (0 : F) t₀).sup' (Finset.insert_nonempty _ t₀) m
  set u2 : Fˣ := Units.mk0 2 h2; set u2a : Fˣ := u2 * a; set c := addCharConductor hψ
  let n : ℤ := max n₀ (max (c - M - (normalizedValuation F u2a).toAdd)
    ((c - (normalizedValuation F a).toAdd + 1) / 2 + 1))
  have hn_n0 : n₀ ≤ n := le_max_left _ _
  have hn_m1 : c - n - (normalizedValuation F u2a).toAdd ≤ M := by
    have : c - M - (normalizedValuation F u2a).toAdd ≤ n :=
      (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hn_quad : c ≤ (normalizedValuation F a).toAdd + 2 * n := by
    have : (c - (normalizedValuation F a).toAdd + 1) / 2 + 1 ≤ n :=
      (le_max_right _ _).trans (le_max_right _ _); omega
  have hφ_inv (x : F) {u : F} (hu : u ∈ valuationBall F n) : φ (x + u) = φ x := by
    have hu0 := valuationBall_antitone hn_n0 hu
    by_cases hcov : ∃ z ∈ t₀, x ∈ z +ᵥ valuationBall F (m z)
    · rcases hcov with ⟨z, hz, v, hv, rfl⟩
      have hu_z := valuationBall_antitone (Finset.le_sup' m (Finset.mem_insert_of_mem hz)) hu0
      change φ ((z + v) + u) = φ (z + v)
      rw [add_assoc, hm z (v + u) (add_mem_valuationBall hv hu_z), hm z v hv]
    · have hx0 : φ x = 0 := by_contra fun hfx ↦
        let ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (ht₀_cov (subset_tsupport φ hfx)); hcov ⟨z, hz, hxz⟩
      have hxu0 : φ (x + u) = 0 := by_contra fun hfxu ↦ by
        rcases mem_iUnion₂.mp (ht₀_cov (subset_tsupport φ hfxu)) with ⟨z, hz, v, hv, hzv⟩
        have hu_z := valuationBall_antitone (Finset.le_sup' m (Finset.mem_insert_of_mem hz)) hu0
        refine hcov ⟨z, hz, v + -u, add_mem_valuationBall hv (neg_mem_valuationBall hu_z), ?_⟩
        dsimp only at hzv ⊢; rw [vadd_eq_add] at hzv ⊢; rw [← add_assoc, hzv, add_neg_cancel_right]
      rw [hxu0, hx0]
  set μ := selfDualAddHaar hψ; set m₁ : ℤ := c - n - (normalizedValuation F u2a).toAdd
  have hft_vanish (x : F) (hx : x ∉ valuationBall F (c - n)) :
      scalarFourierTransform hψ φ x = 0 := by
    obtain ⟨u, hu_mem, hxu_ne⟩ := exists_unit_mul_mem_valuationBall_ne_one hψ hx
    set J := scalarFourierTransform hψ φ x
    have hshift : ψ (x * u) * J = J := by
      dsimp only [J]; rw [scalarFourierTransform_def, ← integral_const_mul]
      simp_rw [show ∀ y : F, ψ (x * u) * (φ y * ψ (x * y)) = φ (y + u) * ψ (x * (y + u)) from
        fun y ↦ by rw [hφ_inv y hu_mem, mul_add, AddChar.map_add_eq_mul]; ring]
      exact integral_add_right_eq_self (fun y ↦ φ y * ψ (x * y)) u
    exact (mul_eq_zero.mp (show (ψ (x * u) - 1) * J = 0 by linear_combination hshift)).resolve_left
      (sub_ne_zero.mpr hxu_ne)
  have hφ_out (y : F) (hy : y ∉ valuationBall F M) : φ y = 0 :=
    by_contra fun hfy ↦ hy (hM (subset_tsupport φ hfy))
  have hlhs_M : ∫ y, φ y * ψ ((a : F) * y ^ 2) ∂μ =
      ∫ y in valuationBall F M, φ y * ψ ((a : F) * y ^ 2) ∂μ := by
    rw [← integral_indicator (isOpen_valuationBall M).measurableSet]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      by_cases hy : y ∈ valuationBall F M <;> simp [hy, hφ_out])
  have hft_M (x : F) :
      scalarFourierTransform hψ φ x = ∫ y in valuationBall F M, φ y * ψ (x * y) ∂μ := by
    rw [scalarFourierTransform_def, ← integral_indicator (isOpen_valuationBall M).measurableSet]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      by_cases hy : y ∈ valuationBall F M <;> simp [hy, hφ_out])
  have hrhs_cn : ∫ x, scalarFourierTransform hψ φ x * ψ (-x ^ 2 / (4 * (a : F))) ∂μ =
      ∫ x in valuationBall F (c - n),
        (∫ y in valuationBall F M, φ y * (ψ (x * y) * ψ (-x ^ 2 / (4 * (a : F)))) ∂μ) ∂μ := by
    rw [← integral_indicator (isOpen_valuationBall (c - n)).measurableSet]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ valuationBall F (c - n)
      · simp only [Set.indicator_of_mem hx, hft_M x, ← integral_mul_const, mul_assoc]
      · simp [hx, hft_vanish x hx])
  rw [hrhs_cn, setIntegral_swap_compact μ (isCompact_valuationBall M)
    (isCompact_valuationBall (c - n))
    (fun x y ↦ φ y * (ψ (x * y) * ψ (-x ^ 2 / (4 * (a : F)))))
    ((hφ_lc.continuous.comp continuous_snd).mul
      ((hψ.1.comp (continuous_fst.mul continuous_snd)).mul
        (hψ.1.comp (((continuous_fst.pow 2).neg).div_const _))))]
  have hmeas_m1 := (isOpen_valuationBall (F := F) m₁).measurableSet
  have hinner (y : F) (hyM : y ∈ valuationBall F M) :
      ∫ x in valuationBall F (c - n), φ y * (ψ (x * y) * ψ (-x ^ 2 / (4 * (a : F)))) ∂μ =
        φ y * (((normalizedAbsoluteValue F (u2a : F) : ℝ) : ℂ) *
          (ψ ((a : F) * y ^ 2) * ∫ z in valuationBall F m₁, ψ (-((a : F) * z ^ 2)) ∂μ)) := by
    have hym1 := valuationBall_antitone hn_m1 hyM
    rw [integral_const_mul, show valuationBall F (c - n) = (u2a : F) • valuationBall F m₁ by
        rw [smul_unit_valuationBall]; congr 1; dsimp [m₁]; ring,
      setIntegral_smul_units_addHaar μ u2a hmeas_m1]
    congr 2
    rw [setIntegral_add_right_eq hmeas_m1 hmeas_m1 μ y (add_mem_valuationBall_iff hym1),
      setIntegral_congr_fun hmeas_m1 fun z _ ↦ ?_, integral_const_mul]
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1
    have ha0 : (a : F) ≠ 0 := a.ne_zero
    change ((2 * (a : F)) * (z + y)) * y + -((2 * (a : F)) * (z + y)) ^ 2 / (4 * (a : F)) =
      (a : F) * y ^ 2 + -((a : F) * z ^ 2)
    rw [show (4 : F) = 2 * 2 by norm_num]; field_simp [h2, ha0]; ring
  rw [setIntegral_congr_fun (isOpen_valuationBall M).measurableSet hinner]
  have hm1_stab : 2 * m₁ ≤ c - (normalizedValuation F (u2 * u2 * (-a))).toAdd := by
    have hv4a : (normalizedValuation F (u2 * u2 * (-a))).toAdd =
        2 * (normalizedValuation F u2).toAdd + (normalizedValuation F a).toAdd := by
      rw [mul_neg, normalizedValuation_neg]; simp only [map_mul, toAdd_mul]; ring
    have hv2a : (normalizedValuation F u2a).toAdd =
        (normalizedValuation F u2).toAdd + (normalizedValuation F a).toAdd := by
      simp only [u2a, map_mul, toAdd_mul]
    omega
  have hwc_neg := weilConstant_eq_truncatedWeilIntegral hψ h2 (-a) hm1_stab
  rw [truncatedWeilIntegral_def, show normalizedAbsoluteValue F (2 * ((-a : Fˣ) : F)) =
    normalizedAbsoluteValue F (2 * (a : F)) by
      rw [Units.val_neg, mul_neg, normalizedAbsoluteValue_neg]] at hwc_neg
  simp only [Units.val_neg, neg_mul] at hwc_neg
  set r : ℝ := (normalizedAbsoluteValue F (2 * (a : F)) : ℝ)
  have hr_pos : 0 < r := by
    dsimp [r]; change 0 < ((normalizedAbsoluteValue F (u2a : F) : ℚ≥0) : ℝ)
    exact_mod_cast (normalizedAbsoluteValue F).pos u2a.ne_zero
  have hint_neg : ∫ z in valuationBall F m₁, ψ (-((a : F) * z ^ 2)) ∂μ =
      weilConstant hψ h2 (-a) * (((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr_pos (1 / 2)).ne')
    rw [← hwc_neg, ← mul_assoc, mul_comm (((r ^ (1 / 2 : ℝ) : ℝ) : ℂ)) _, mul_assoc,
      ← Complex.ofReal_mul, ← Real.rpow_add hr_pos]; norm_num
  rw [hlhs_M, hint_neg, show ((normalizedAbsoluteValue F (u2a : F) : ℝ) : ℂ) = (r : ℂ) from rfl,
    weilConstant_neg]
  simp_rw [show ∀ y : F, φ y * ((r : ℂ) * (ψ ((a : F) * y ^ 2) *
        ((starRingEnd ℂ) (weilConstant hψ h2 a) * ((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)))) =
      ((r : ℂ) * (starRingEnd ℂ) (weilConstant hψ h2 a) * ((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
        (φ y * ψ ((a : F) * y ^ 2)) from fun _ ↦ by ring]
  rw [integral_const_mul,
    show weilConstant hψ h2 a * ((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (((r : ℂ) * (starRingEnd ℂ) (weilConstant hψ h2 a) * ((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
        ∫ y in valuationBall F M, φ y * ψ ((a : F) * y ^ 2) ∂μ) =
      (weilConstant hψ h2 a * (starRingEnd ℂ) (weilConstant hψ h2 a)) *
        (((r ^ (-(1 / 2 : ℝ)) * r ^ (1 : ℝ) * r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
        ∫ y in valuationBall F M, φ y * ψ ((a : F) * y ^ 2) ∂μ by
      rw [Real.rpow_one]; push_cast; ring,
    show r ^ (-(1 / 2 : ℝ)) * r ^ (1 : ℝ) * r ^ (-(1 / 2 : ℝ)) = 1 by
      rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; norm_num,
    show weilConstant hψ h2 a * (starRingEnd ℂ) (weilConstant hψ h2 a) = 1 by
      rw [Complex.mul_conj', norm_weilConstant]; norm_num,
    Complex.ofReal_one, one_mul, one_mul]

/-- **Uniqueness of the Weil constant:** $\alpha \in \mathbb{C}$ satisfies `IsWeilConstant hψ a α`
if and only if $\alpha = \alpha_\psi(a)$. -/
theorem isWeilConstant_iff [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (h2 : (2 : F) ≠ 0) (a : Fˣ) (α : ℂ) :
    IsWeilConstant hψ a α ↔ α = weilConstant hψ h2 a := by
  refine ⟨fun hα ↦ ?_, fun h ↦ h ▸ isWeilConstant_weilConstant hψ h2 a⟩
  set n : ℤ := (addCharConductor hψ - (normalizedValuation F a).toAdd + 1) / 2 + 1
  let φ₀ : F → ℂ := (valuationBall F n).indicator fun _ ↦ 1
  have hφ₀ : φ₀ ∈ localSchwartz F :=
    localSchwartz_indicator_isCompact_isOpen
      (isCompact_valuationBall n) (isOpen_valuationBall n) 1
  have h1 := hα φ₀ hφ₀; have h2_eq := isWeilConstant_weilConstant hψ h2 a φ₀ hφ₀
  have hlhs_ne : ∫ x, φ₀ x * ψ ((a : F) * x ^ 2) ∂(selfDualAddHaar hψ) ≠ 0 := by
    have hind (x : F) : φ₀ x * ψ ((a : F) * x ^ 2) = φ₀ x := by
      by_cases hx : x ∈ valuationBall F n
      · dsimp [φ₀]; rw [Set.indicator_of_mem hx, one_mul, addChar_mul_sq_eq_one hψ hx (by omega)]
      · dsimp [φ₀]; rw [Set.indicator_of_notMem hx, zero_mul]
    simp_rw [hind, φ₀]
    rw [integral_indicator_const _ (isOpen_valuationBall n).measurableSet, Complex.real_smul,
      mul_one]
    exact Complex.ofReal_ne_zero.mpr (by
      rw [measureReal_selfDualAddHaar_valuationBall]
      exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Nat.card_pos) _).ne')
  rw [mul_assoc] at h1 h2_eq
  exact mul_right_cancel₀ (fun h0 ↦ hlhs_ne (by rw [h1, h0, mul_zero])) (h1.symm.trans h2_eq)

end GaussIntegralsAndWeilDef

end IsNonarchimedeanLocalField
