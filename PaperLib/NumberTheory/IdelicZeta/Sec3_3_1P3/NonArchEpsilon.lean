module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P3.NonArchZeta

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.IsOpenUnits
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Non-Archimedean Local Functional Equation, Epsilon/Gamma Factors, and $\mathbb{Q}_p$ Witness

For a nonarchimedean local field $K$ with residue cardinality $q = |\kappa_K| > 1$ and a continuous
unitary character $\chi \in \widehat{K^\times}$ (`PontryaginDual Kˣ`), this module develops:

* **Local Fourier duality, $\varepsilon_v$, and $\gamma_v$:** `nonArchFourier`, `addCharConductor`,
  `IsSelfDualAddHaar`, `selfDualAddHaar`, Tate's Fubini functional equation
  `nonArchZetaIntegral_mul_fourier_eq`, `nonArchLocalEpsilon`, `nonArchLocalGamma`, functional
  equations, critical-line unitarity on $\mathrm{Re}(s) = 1/2$, and uniform strip derivative bounds.
* **Concrete instantiation on $\mathbb{Q}_p$:** `nonArchEulerFactor_padic_one`,
  `nonArchZetaDivEuler_padic_one`, `padicStandardAddChar`, self-duality of `localAddHaar ℚ_[p]`,
  and critical-line unitarity of `nonArchLocalGamma`.
-/

public section

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel
open scoped ENNReal NNReal NNRat Pointwise WithZero

namespace IdelicZeta

/-! ### Part 3: Local Fourier Transform, Tate's Functional Equation, $\varepsilon_v$, and $\gamma_v$
-/

section LocalFourierDef
/-- One-dimensional non-archimedean local Fourier transform
$(\mathcal{F}_{\psi, \mu} f)(y) = \int_K f(x)\,\psi(x y)\,d\mu(x)$. -/
@[expose] noncomputable def nonArchFourier {K : Type*} [CommRing K] [MeasurableSpace K]
    (ψ : AddChar K ℂ) (μ : Measure K) (f : K → ℂ) (y : K) : ℂ := ∫ x : K, f x * ψ (x * y) ∂μ

/-- Defining formula for `nonArchFourier`. -/
theorem nonArchFourier_def {K : Type*} [CommRing K] [MeasurableSpace K]
    (ψ : AddChar K ℂ) (μ : Measure K) (f : K → ℂ) (y : K) :
    nonArchFourier ψ μ f y = ∫ x : K, f x * ψ (x * y) ∂μ := rfl

/-- The local Fourier transform of the zero function is zero. -/
@[simp] theorem nonArchFourier_zero {K : Type*} [CommRing K] [MeasurableSpace K]
    (ψ : AddChar K ℂ) (μ : Measure K) :
    nonArchFourier ψ μ (0 : K → ℂ) = 0 := by
  ext y; simp [nonArchFourier_def]

/-- Scaling linearity of `nonArchFourier`. -/
@[simp] theorem nonArchFourier_smul {K : Type*} [CommRing K] [MeasurableSpace K]
    (ψ : AddChar K ℂ) (μ : Measure K) (c : ℂ) (f : K → ℂ) :
    nonArchFourier ψ μ (c • f) = c • nonArchFourier ψ μ f := by
  ext y; simp [nonArchFourier_def, mul_assoc, integral_const_mul]

/-- Self-duality of an additive Haar measure $\mu$ on $K$ with respect to $\psi$. -/
@[expose] def IsSelfDualAddHaar {K : Type*} [CommRing K] [TopologicalSpace K] [MeasurableSpace K]
    (ψ : AddChar K ℂ) (μ : Measure K) : Prop :=
  μ.IsAddHaarMeasure ∧
    ∀ f ∈ localSchwartz K, ∀ x : K, nonArchFourier ψ μ (nonArchFourier ψ μ f) x = f (-x)

/-- Fourier inversion on $C_c^\infty(K)$ for a self-dual Haar measure:
$\mathcal{F}_{\psi, \mu}(\mathcal{F}_{\psi, \mu} f)(x) = f(-x)$. -/
theorem nonArchFourier_nonArchFourier {K : Type*} [CommRing K] [TopologicalSpace K]
    [MeasurableSpace K] {ψ : AddChar K ℂ} {μ : Measure K}
    (hμ : IsSelfDualAddHaar ψ μ) {f : K → ℂ} (hf : f ∈ localSchwartz K) (x : K) :
    nonArchFourier ψ μ (nonArchFourier ψ μ f) x = f (-x) := hμ.2 f hf x
end LocalFourierDef

section LocalFunctionalEquation
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Exact integer conductor $c \in \mathbb{Z}$ of a smooth nontrivial unitary additive character
$\psi$ on $K$. -/
noncomputable def addCharConductor (ψ : AddChar K ℂ) : ℤ := by
  classical exact if hψ : IsSmoothUnitaryAddChar ψ then Classical.choose hψ.exists_conductor else 0

/-- Specification of `addCharConductor`: $\psi|_{B_K(c)} = 1$ and $\psi|_{B_K(c - 1)} \ne 1$. -/
theorem addCharConductor_spec {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ) :
    (∀ x ∈ valuationBall K (addCharConductor ψ), ψ x = 1) ∧
      ∃ x₀ ∈ valuationBall K (addCharConductor ψ - 1), ψ x₀ ≠ 1 := by
  classical
  simpa only [addCharConductor, hψ, ↓reduceDIte] using Classical.choose_spec hψ.exists_conductor

/-- Uniqueness of the conductor of a smooth nontrivial unitary additive character. -/
theorem addCharConductor_eq_of_spec {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {c : ℤ} (h1 : ∀ x ∈ valuationBall K c, ψ x = 1)
    (h2 : ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1) : addCharConductor ψ = c := by
  obtain ⟨hc1, x₀, hx₀, hx₀_ne⟩ := addCharConductor_spec hψ; obtain ⟨y₀, hy₀, hy₀_ne⟩ := h2
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hy₀_ne (hc1 y₀ (valuationBall_antitone' (by omega) hy₀))
  · exact hx₀_ne (h1 x₀ (valuationBall_antitone' (by omega) hx₀))

private noncomputable def charConductorIndex (χ : PontryaginDual Kˣ) : ℕ := by
  classical exact Nat.find (exists_unitFiltration_le_ker χ)

private lemma charConductorIndex_inv (χ : PontryaginDual Kˣ) :
    charConductorIndex χ⁻¹ = charConductorIndex χ := by
  classical exact Nat.find_congr' (fun {_} ↦ forall₂_congr fun u _ ↦ by
    rw [PontryaginDual.inv_apply, inv_eq_one])

private noncomputable def ramifiedTestFn (χ : PontryaginDual Kˣ) : K → ℂ :=
  (Units.val '' (unitFiltration K (charConductorIndex χ) : Set Kˣ)).indicator 1

private lemma ramifiedTestFn_inv (χ : PontryaginDual Kˣ) :
    ramifiedTestFn χ⁻¹ = ramifiedTestFn χ := by simp only [ramifiedTestFn, charConductorIndex_inv]

private lemma ramifiedTestFn_mem_localSchwartz (χ : PontryaginDual Kˣ) :
    ramifiedTestFn χ ∈ localSchwartz K :=
  localSchwartz_indicator_isCompact_isOpen
    ((isCompact_unitFiltration (charConductorIndex χ)).image Units.continuous_val)
    ((IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).isOpenMap _
      (isOpen_unitFiltration (charConductorIndex χ))) 1

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
private lemma coe_char_neg_one_sq (χ : PontryaginDual Kˣ) : (χ (-1) : ℂ) * (χ (-1) : ℂ) = 1 := by
  rw [← Circle.coe_mul, ← map_mul, show (-1 : Kˣ) * (-1 : Kˣ) = 1 by simp, map_one, Circle.coe_one]

section AddHaarFourier
variable [MeasurableSpace K] [BorelSpace K]

/-- Canonical self-dual additive Haar measure $\mu = q^{c/2}\,\mu_K$ attached to $\psi$. -/
noncomputable def selfDualAddHaar (ψ : AddChar K ℂ) : Measure K :=
  (Real.toNNReal (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ (addCharConductor ψ))) : ℝ≥0∞) • localAddHaar K

/-- `selfDualAddHaar ψ` is an additive Haar measure on $K$. -/
instance instIsAddHaarMeasureSelfDualAddHaar (ψ : AddChar K ℂ) :
    (selfDualAddHaar ψ).IsAddHaarMeasure := by
  refine IsAddHaarMeasure.nnreal_smul (localAddHaar K) fun h0 ↦ ?_
  have hpos : 0 < Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ (addCharConductor ψ)) :=
    Real.sqrt_pos.mpr (zpow_pos (Nat.cast_pos.mpr Nat.card_pos) _)
  have hcoe := Real.coe_toNNReal _ hpos.le; rw [h0, NNReal.coe_zero] at hcoe; exact hpos.ne hcoe

/-- Volume of $\mathcal{O}_K$ under `selfDualAddHaar ψ`. -/
theorem selfDualAddHaar_real_integer (ψ : AddChar K ℂ) :
    (selfDualAddHaar ψ).real (𝒪[K] : Set K) =
      Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ (addCharConductor ψ)) := by
  rw [selfDualAddHaar, Measure.real, _root_.smul_apply, smul_eq_mul, localAddHaar_integer,
    mul_one, ENNReal.coe_toReal, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]

private lemma nonArchFourier_valuationBall_indicator {ψ : AddChar K ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) (μ : Measure K) [μ.IsAddHaarMeasure] (n : ℤ) (y : K) :
    nonArchFourier ψ μ ((valuationBall K n).indicator 1) y = (μ.real (valuationBall K n) : ℂ) *
      (valuationBall K (addCharConductor ψ - n)).indicator 1 y := by
  set c : ℤ := addCharConductor ψ; obtain ⟨hc1, x₀, hx₀_mem, hx₀_ne⟩ := addCharConductor_spec hψ
  rw [nonArchFourier_def, show (fun x : K ↦ (valuationBall K n).indicator (1 : K → ℂ) x *
        ψ (x * y)) = (valuationBall K n).indicator (fun z ↦ ψ (z * y)) from
      funext fun x ↦ by by_cases hx : x ∈ valuationBall K n <;> simp [hx],
    integral_indicator (isOpen_valuationBall' n).measurableSet]
  by_cases hy : y ∈ valuationBall K (c - n)
  · rw [indicator_of_mem hy, Pi.one_apply, mul_one,
      setIntegral_congr_fun (isOpen_valuationBall' n).measurableSet fun x hx ↦
        hc1 _ (by simpa [add_sub_cancel] using mul_mem_valuationBall hx hy),
      setIntegral_const, Complex.real_smul, mul_one]
  · rw [indicator_of_notMem hy, mul_zero]
    have hy0 : y ≠ 0 := fun h0 ↦ hy (h0 ▸ zero_mem_valuationBall _)
    set uy : Kˣ := Units.mk0 y hy0
    have hk_lt : (normalizedValuation K uy).toAdd < c - n :=
      lt_of_not_ge (mt (coe_mem_valuationBall_iff uy (c - n)).mpr (by simpa [uy] using hy))
    set u : K := x₀ * (uy⁻¹ : Kˣ)
    have huy_inv : (uy⁻¹ : Kˣ).val ∈ valuationBall K (-(normalizedValuation K uy).toAdd) :=
      (coe_mem_valuationBall_iff uy⁻¹ _).mpr (by rw [map_inv, toAdd_inv])
    have hu_mem : u ∈ valuationBall K n :=
      valuationBall_antitone' (by omega : n ≤ (c - 1) + -(normalizedValuation K uy).toAdd)
        (mul_mem_valuationBall hx₀_mem huy_inv)
    have huy : u * y = x₀ := by
      change x₀ * (uy⁻¹ : Kˣ).val * (uy : K) = x₀
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    have hshift : ψ (u * y) * (∫ x in valuationBall K n, ψ (x * y) ∂μ) =
        ∫ x in valuationBall K n, ψ (x * y) ∂μ := by
      rw [← integral_const_mul, ← integral_indicator (isOpen_valuationBall' n).measurableSet,
        ← integral_indicator (isOpen_valuationBall' n).measurableSet]
      simp_rw [show ∀ x : K, (valuationBall K n).indicator (fun z ↦ ψ (u * y) * ψ (z * y)) x =
            (valuationBall K n).indicator (fun z ↦ ψ (z * y)) (x + u) from fun x ↦ by
        have hmem : x ∈ valuationBall K n ↔ x + u ∈ valuationBall K n :=
          ⟨fun hx ↦ add_mem_valuationBall hx hu_mem, fun hxu ↦ by
            simpa using add_mem_valuationBall hxu (neg_mem_valuationBall hu_mem)⟩
        by_cases hx : x ∈ valuationBall K n
        · rw [indicator_of_mem hx, indicator_of_mem (hmem.mp hx), ← AddChar.map_add_eq_mul,
            ← add_mul, add_comm u x]
        · rw [indicator_of_notMem hx, indicator_of_notMem (mt hmem.mpr hx)]]
      exact integral_add_right_eq_self ((valuationBall K n).indicator fun z ↦ ψ (z * y)) u
    exact (mul_eq_zero.mp (show (ψ (u * y) - 1) * _ = 0 by linear_combination hshift)).resolve_left
      (sub_ne_zero.mpr (huy ▸ hx₀_ne))

private lemma nonArchFourier_indicator_integer {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (μ : Measure K) [μ.IsAddHaarMeasure] :
    nonArchFourier ψ μ ((𝒪[K] : Set K).indicator 1) =
      (μ.real (𝒪[K] : Set K) : ℂ) • (valuationBall K (addCharConductor ψ)).indicator 1 :=
  funext fun y ↦ by
    rw [← valuationBall_zero, nonArchFourier_valuationBall_indicator hψ μ 0 y, sub_zero,
      valuationBall_zero, Pi.smul_apply, smul_eq_mul]

private lemma exists_selfDual_via_poonenTate {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ) :
    ∃ μ : Measure K, IsSelfDualAddHaar ψ μ ∧
      ∀ f ∈ localSchwartz K, nonArchFourier ψ μ f ∈ localSchwartz K := by
  let _ : MeasurableSpace (Fin 1 → K) := borel (Fin 1 → K); have _ : BorelSpace (Fin 1 → K) := ⟨rfl⟩
  let B : LinearMap.BilinForm K (Fin 1 → K) := Matrix.toBilin' (1 : Matrix (Fin 1) (Fin 1) K)
  have hB_val (u v : Fin 1 → K) : B u v = u 0 * v 0 := by
    rw [show B = Matrix.toBilin' (1 : Matrix (Fin 1) (Fin 1) K) from rfl,
      Matrix.toBilin'_apply', Matrix.one_mulVec, dotProduct]; simp
  have hB : B.Nondegenerate := by
    rw [← LinearMap.BilinForm.nondegenerate_toMatrix'_iff,
      show LinearMap.BilinForm.toMatrix' B = 1 from LinearEquiv.apply_symm_apply _ _,
      Matrix.nondegenerate_iff_det_ne_zero, Matrix.det_one]; exact one_ne_zero
  obtain ⟨μ₁, μ₁', hμ₁, _, hself, hinv, _, _, _⟩ := poonenTate_local_fourier_plancherel hψ hB
  have hμμ' : μ₁ = μ₁' := hself (Or.inl ⟨fun x y ↦ by rw [hB_val, hB_val, mul_comm]⟩); subst hμμ'
  let e : (Fin 1 → K) ≃ₜ K := Homeomorph.funUnique (Fin 1) K; let μ : Measure K := μ₁.map e
  have hft_eq (f : K → ℂ) (y : K) :
      nonArchFourier ψ μ f y = localFourierTransform B ψ μ₁ (f ∘ e) (e.symm y) := by
    rw [nonArchFourier_def, localFourierTransform_def, e.measurableEmbedding.integral_map]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by simp [hB_val, e])
  refine ⟨μ, ⟨(AddEquiv.funUnique (Fin 1) K).isAddHaarMeasure_map μ₁ e.continuous e.symm.continuous,
      fun f hf x ↦ ?_⟩, fun f hf ↦ ?_⟩
  · have hf₁ : (f ∘ e) ∈ localSchwartz (Fin 1 → K) :=
      localSchwartz_def (Fin 1 → K) ▸ localSchwartz_comp_homeomorph (localSchwartz_def K ▸ hf) e
    have hcomp : (nonArchFourier ψ μ f) ∘ e = localFourierTransform B ψ μ₁ (f ∘ e) :=
      funext fun u ↦ by rw [Function.comp_apply, hft_eq, e.symm_apply_apply]
    have hneg : nonArchFourier ψ μ (nonArchFourier ψ μ f) x = localFourierTransform (-B.flip) ψ μ₁
        ((nonArchFourier ψ μ f) ∘ e) (e.symm (-x)) := by
      rw [nonArchFourier_def, localFourierTransform_def, e.measurableEmbedding.integral_map]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      change nonArchFourier ψ μ f (e u) * ψ (e u * x) =
        nonArchFourier ψ μ f (e u) * ψ (-(B (e.symm (-x)) u))
      rw [hB_val]; congr 2; change u 0 * x = -((-x) * u 0); ring
    simpa [hneg, hcomp, Function.comp_apply] using congrFun (hinv (f ∘ e) hf₁).2.2.1 (e.symm (-x))
  · have hf₁ : (f ∘ e) ∈ localSchwartz (Fin 1 → K) :=
      localSchwartz_def (Fin 1 → K) ▸ localSchwartz_comp_homeomorph (localSchwartz_def K ▸ hf) e
    exact (funext (hft_eq f)).symm ▸ localSchwartz_def K ▸
      localSchwartz_comp_homeomorph
        (localSchwartz_def (Fin 1 → K) ▸ (hinv (f ∘ e) hf₁).1) e.symm

omit [BorelSpace K] in
private lemma measureReal_integer_pos (μ : Measure K) [μ.IsAddHaarMeasure] :
    0 < μ.real (𝒪[K] : Set K) :=
  ENNReal.toReal_pos (Valuation.isOpen_integer.measure_ne_zero μ ⟨0, zero_mem 𝒪[K]⟩)
    (IsNonarchimedeanLocalField.isCompact_closedBall K 1).measure_lt_top.ne

private lemma measure_eq_real_integer_smul_localAddHaar (μ : Measure K) [μ.IsAddHaarMeasure] :
    μ = (Real.toNNReal (μ.real (𝒪[K] : Set K)) : ℝ≥0∞) • localAddHaar K := by
  have hsmul := isAddLeftInvariant_eq_smul_of_regular μ (localAddHaar K)
  have hc : μ.real (𝒪[K] : Set K) = (addHaarScalarFactor μ (localAddHaar K) : ℝ) := by
    conv_lhs => rw [hsmul]
    rw [Measure.real, _root_.smul_apply, localAddHaar_integer, ENNReal.toReal_smul,
      ENNReal.toReal_one, NNReal.smul_def, smul_eq_mul, mul_one]
  rw [hc, Real.toNNReal_coe]; exact hsmul

/-- Uniqueness of the self-dual additive Haar measure:
`IsSelfDualAddHaar ψ μ → μ = selfDualAddHaar ψ`. -/
theorem eq_selfDualAddHaar_of_isSelfDualAddHaar {ψ : AddChar K ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) {μ : Measure K} (hμ : IsSelfDualAddHaar ψ μ) :
    μ = selfDualAddHaar ψ := by
  have _ : μ.IsAddHaarMeasure := hμ.1
  have hmemO : ((𝒪[K] : Set K).indicator (1 : K → ℂ)) ∈ localSchwartz K :=
    localSchwartz_indicator_isCompact_isOpen
      (IsNonarchimedeanLocalField.isCompact_closedBall K 1) Valuation.isOpen_integer (1 : ℂ)
  have hinv0 := hμ.2 _ hmemO 0
  rw [neg_zero, indicator_of_mem (zero_mem 𝒪[K]), Pi.one_apply,
    nonArchFourier_indicator_integer hψ μ, nonArchFourier_def] at hinv0
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc] at hinv0
  rw [integral_const_mul, ← nonArchFourier_def,
    nonArchFourier_valuationBall_indicator hψ μ (addCharConductor ψ) 0,
    indicator_of_mem (zero_mem_valuationBall _), Pi.one_apply, mul_one,
    ← Complex.ofReal_mul] at hinv0
  have hvol : μ.real (valuationBall K (addCharConductor ψ)) =
      μ.real (𝒪[K] : Set K) * (Nat.card 𝓀[K] : ℝ) ^ (-addCharConductor ψ) := by
    conv_lhs => rw [measure_eq_real_integer_smul_localAddHaar μ]
    rw [Measure.real, _root_.smul_apply, smul_eq_mul, localAddHaar_valuationBall,
      ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ (measureReal_integer_pos μ).le,
      show ((Nat.card 𝓀[K] : ℝ≥0∞) ^ (-addCharConductor ψ)).toReal =
          (Nat.card 𝓀[K] : ℝ) ^ (-addCharConductor ψ) by
        rw [show (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-addCharConductor ψ) =
            (((Nat.card 𝓀[K] : ℝ≥0) ^ (-addCharConductor ψ) : ℝ≥0) : ℝ≥0∞) by
          rw [ENNReal.coe_zpow (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), ENNReal.coe_natCast],
          ENNReal.coe_toReal, NNReal.coe_zpow, NNReal.coe_natCast]]
  have hreal : μ.real (𝒪[K] : Set K) ^ 2 * (Nat.card 𝓀[K] : ℝ) ^ (-addCharConductor ψ) = 1 := by
    have h : μ.real (𝒪[K] : Set K) * μ.real (valuationBall K (addCharConductor ψ)) = 1 :=
      Complex.ofReal_injective (by simpa using hinv0)
    rw [hvol] at h; linarith [sq (μ.real (𝒪[K] : Set K))]
  have hsq : μ.real (𝒪[K] : Set K) ^ 2 = (Nat.card 𝓀[K] : ℝ) ^ (addCharConductor ψ) := by
    calc μ.real (𝒪[K] : Set K) ^ 2
      _ = (μ.real (𝒪[K] : Set K) ^ 2 * (Nat.card 𝓀[K] : ℝ) ^ (-addCharConductor ψ)) *
            (Nat.card 𝓀[K] : ℝ) ^ (addCharConductor ψ) := by
          rw [mul_assoc, ← zpow_add₀ (Nat.cast_pos.mpr Nat.card_pos).ne', neg_add_cancel,
            zpow_zero, mul_one]
      _ = _ := by rw [hreal, one_mul]
  rw [measure_eq_real_integer_smul_localAddHaar μ,
    show μ.real (𝒪[K] : Set K) = Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ (addCharConductor ψ)) by
      rw [← hsq, Real.sqrt_sq (measureReal_integer_pos μ).le]]; rfl

/-- `selfDualAddHaar ψ` is self-dual with respect to $\psi$. -/
theorem isSelfDualAddHaar_selfDualAddHaar {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ) :
    IsSelfDualAddHaar ψ (selfDualAddHaar ψ) := by
  obtain ⟨μ, hμ, _⟩ := exists_selfDual_via_poonenTate hψ
  rwa [eq_selfDualAddHaar_of_isSelfDualAddHaar hψ hμ] at hμ

/-- Existence of a self-dual additive Haar measure on $K$ for $\psi$. -/
theorem exists_isSelfDualAddHaar {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ) :
    ∃ μ : Measure K, IsSelfDualAddHaar ψ μ :=
  ⟨selfDualAddHaar ψ, isSelfDualAddHaar_selfDualAddHaar hψ⟩

/-- The 1D local Fourier transform preserves $C_c^\infty(K)$ for any additive Haar measure $\mu$. -/
theorem nonArchFourier_mem_localSchwartz {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (μ : Measure K) [μ.IsAddHaarMeasure] {f : K → ℂ} (hf : f ∈ localSchwartz K) :
    nonArchFourier ψ μ f ∈ localSchwartz K := by
  obtain ⟨μ₀, hμ₀, hmem₀⟩ := exists_selfDual_via_poonenTate hψ
  have _ : μ₀.IsAddHaarMeasure := hμ₀.1
  have hsmul := isAddLeftInvariant_eq_smul_of_regular μ μ₀
  exact (funext fun y ↦ by
      rw [nonArchFourier_def]
      conv_lhs => rw [hsmul]
      rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]; rfl :
    nonArchFourier ψ μ f =
      ((addHaarScalarFactor μ μ₀ : ℝ) : ℂ) • nonArchFourier ψ μ₀ f) ▸
    (localSchwartz K).smul_mem _ (hmem₀ f hf)

private lemma integral_mul_unit_eq (μ : Measure K) [μ.IsAddHaarMeasure] (w : Kˣ) (F : K → ℂ) :
    ∫ y : K, F ((w : K) * y) ∂μ =
      (((normalizedAbsoluteValue K w : ℝ)⁻¹ : ℝ) : ℂ) * ∫ z : K, F z ∂μ := by
  have hmap : μ.map (fun y : K ↦ (w : K) * y) = ((normalizedAbsoluteValue K w : ℝ≥0∞)⁻¹) • μ := by
    ext s hs
    have hpre : (fun y : K ↦ (w : K) * y) ⁻¹' s = ((w⁻¹ : Kˣ) : K) • s := by
      ext x; simp only [mem_preimage, mem_smul_set, smul_eq_mul]
      exact ⟨fun hx ↦ ⟨(w : K) * x, hx, by simp⟩, fun ⟨y, hy, hxy⟩ ↦ by
        rwa [show (w : K) * x = y by rw [← hxy]; simp]⟩
    have hm : Measurable (fun y : K ↦ (w : K) * y) :=
      (continuous_const_mul (w : K)).measurable
    rw [Measure.map_apply hm hs, hpre, addHaar_smul_units μ w⁻¹ s, _root_.smul_apply, smul_eq_mul]
    congr 1; rw [Units.val_inv_eq_inv_val, map_inv₀]
    have hw0 : (normalizedAbsoluteValue K w : ℝ≥0) ≠ 0 := by
      exact_mod_cast (normalizedAbsoluteValue K).ne_zero_iff.mpr w.ne_zero
    change ((((normalizedAbsoluteValue K w)⁻¹ : ℚ≥0) : ℝ≥0) : ℝ≥0∞) =
      ((((normalizedAbsoluteValue K w : ℚ≥0) : ℝ≥0) : ℝ≥0∞)⁻¹)
    rw [NNRat.cast_inv, ENNReal.coe_inv hw0]
  have heq := integral_map_equiv (μ := μ)
    (Homeomorph.mulLeft₀ (w : K) w.ne_zero).toMeasurableEquiv F
  change ∫ z : K, F z ∂(μ.map (fun y : K ↦ (w : K) * y)) = ∫ y : K, F ((w : K) * y) ∂μ at heq
  rw [← heq]
  rw [hmap, integral_smul_measure, Complex.real_smul, ENNReal.toReal_inv,
    show ((normalizedAbsoluteValue K w : ℝ≥0∞)).toReal = (normalizedAbsoluteValue K w : ℝ) by
      change (((normalizedAbsoluteValue K w : ℚ≥0) : ℝ≥0) : ℝ≥0∞).toReal = _
      rw [ENNReal.coe_toReal]; rfl]

private lemma parseval_mul_nonArchFourier {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (μ : Measure K) [μ.IsAddHaarMeasure] {f g : K → ℂ} (hf : f ∈ localSchwartz K)
    (hg : g ∈ localSchwartz K) (w : Kˣ) :
    ∫ y : K, f ((w : K) * y) * nonArchFourier ψ μ g y ∂μ =
      ∫ y : K, g ((w : K) * y) * nonArchFourier ψ μ f y ∂μ := by
  have hjoint : Integrable (fun p : K × K ↦ f ((w : K) * p.1) * (g p.2 * ψ (p.2 * p.1)))
      (μ.prod μ) :=
    ((hf.1.continuous.comp (continuous_const.mul continuous_fst)).mul
      ((hg.1.continuous.comp continuous_snd).mul
        (hψ.1.comp (continuous_snd.mul continuous_fst)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        ((hf.2.comp_homeomorph (Homeomorph.mulLeft₀ (w : K) w.ne_zero)).isCompact.prod
          hg.2.isCompact)
        fun p hp ↦ ⟨subset_tsupport (fun y ↦ f ((w : K) * y)) (fun h0 ↦ hp (by simp [h0])),
          subset_tsupport g (fun h0 ↦ hp (by simp [h0]))⟩)
  rw [show ∫ y : K, f ((w : K) * y) * nonArchFourier ψ μ g y ∂μ =
      ∫ y : K, ∫ x : K, f ((w : K) * y) * (g x * ψ (x * y)) ∂μ ∂μ from
    integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [nonArchFourier_def, ← integral_const_mul]), integral_integral_swap hjoint]
  simp_rw [show ∀ x : K, ∫ y : K, f ((w : K) * y) * (g x * ψ (x * y)) ∂μ =
      (((normalizedAbsoluteValue K w : ℝ)⁻¹ : ℝ) : ℂ) *
        (g x * nonArchFourier ψ μ f (((w⁻¹ : Kˣ) : K) * x)) from fun x ↦ by
    simp_rw [show ∀ y : K, f ((w : K) * y) * (g x * ψ (x * y)) =
        g x * (f ((w : K) * y) * ψ (((w : K) * y) * (((w⁻¹ : Kˣ) : K) * x))) from fun y ↦ by
      rw [show ((w : K) * y) * (((w⁻¹ : Kˣ) : K) * x) = x * y by
        calc _ = (((w : K) * ((w⁻¹ : Kˣ) : K)) * x) * y := by ring
          _ = x * y := by simp]; ring]
    rw [integral_const_mul,
      integral_mul_unit_eq μ w (fun z ↦ f z * ψ (z * (((w⁻¹ : Kˣ) : K) * x))),
      ← nonArchFourier_def]; ring]
  rw [integral_const_mul]
  have houter := integral_mul_unit_eq μ w
    (fun x ↦ g x * nonArchFourier ψ μ f (((w⁻¹ : Kˣ) : K) * x))
  simp_rw [show ∀ y : K, (((w⁻¹ : Kˣ) : K) * ((w : K) * y)) = y from fun y ↦ by simp] at houter
  have hw0 : ((normalizedAbsoluteValue K w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (by exact_mod_cast (normalizedAbsoluteValue K).ne_zero_iff.mpr w.ne_zero)
  rw [show ∫ x : K, g x * nonArchFourier ψ μ f (((w⁻¹ : Kˣ) : K) * x) ∂μ =
      ((normalizedAbsoluteValue K w : ℝ) : ℂ) *
        ∫ y : K, g ((w : K) * y) * nonArchFourier ψ μ f y ∂μ by
      rw [houter, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hw0, one_mul],
    Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]

section UnitsMeasureComparison
variable [MeasurableSpace Kˣ] [BorelSpace Kˣ]

private lemma localAddHaar_comap_unitsVal :
    (localAddHaar K).comap Units.val =
      (1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹) • (localMulHaar K).withDensity
        (fun u : Kˣ ↦ (normalizedAbsoluteValue K u : ℝ≥0∞)) := by
  have hj := (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).measurableEmbedding
  obtain ⟨π, hπ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  ext E hE
  let V : ℤ → Set Kˣ := fun n ↦ {u : Kˣ | (normalizedValuation K u).toAdd = n}
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℤ ↦ E ∩ V n) :=
    fun _ _ hmn ↦ disjoint_left.mpr fun _ hm hn ↦ hmn (hm.2.symm.trans hn.2)
  have hmeas_n (n : ℤ) : MeasurableSet (E ∩ V n) := hE.inter (isOpen_shell n).measurableSet
  rw [show E = ⋃ n : ℤ, (E ∩ V n) by ext u; simp [V],
    measure_iUnion hdisj hmeas_n, measure_iUnion hdisj hmeas_n]
  congr 1; ext n; set S : Set Kˣ := E ∩ V n
  have hS_sub : (π ^ (-n)) • S ⊆ (unitFiltration K 0 : Set Kˣ) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, ← ker_normalizedValuation, MonoidHom.mem_ker]
    change normalizedValuation K (π ^ (-n) * u) = 1
    rw [map_mul, normalizedValuation_zpow_of_eq_ofAdd_one hπ,
      ← ofAdd_toAdd (normalizedValuation K u), hu.2, ← ofAdd_add, neg_add_cancel, ofAdd_zero]
  have himg : Units.val '' S = ((π ^ n : Kˣ) : K) • (Units.val '' ((π ^ (-n)) • S)) := by
    ext x; simp only [mem_image, mem_smul_set, smul_eq_mul]
    refine ⟨fun ⟨u, hu, h⟩ ↦ ⟨((π ^ (-n) * u : Kˣ) : K), ⟨π ^ (-n) * u, ⟨u, hu, rfl⟩, rfl⟩, ?_⟩,
      fun ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, h⟩ ↦ ⟨u, hu, ?_⟩⟩ <;>
      rw [← h, ← Units.val_mul, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
  have hq_cast (u : Kˣ) (hu : (normalizedValuation K u).toAdd = n) :
      (normalizedAbsoluteValue K u : ℝ≥0∞) = (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-n) := by
    rw [normalizedAbsoluteValue_coe, hu]
    change (((((Nat.card 𝓀[K] : ℚ≥0) ^ (-n) : ℚ≥0) : ℝ≥0) : ℝ≥0∞)) = _
    rw [NNRat.cast_zpow, NNRat.cast_natCast,
      ENNReal.coe_zpow (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), ENNReal.coe_natCast]
  rw [hj.comap_apply, himg, addHaar_smul_units (localAddHaar K),
    localAddHaar_image_eq_mul_localMulHaar hS_sub, measure_smul,
    hq_cast (π ^ n) (by rw [normalizedValuation_zpow_of_eq_ofAdd_one hπ, toAdd_ofAdd]),
    _root_.smul_apply, smul_eq_mul, withDensity_apply _ (hmeas_n n),
    setLIntegral_congr_fun (hmeas_n n) (fun u hu ↦ hq_cast u hu.2), setLIntegral_const]; ring

private lemma integral_addHaar_eq_mul_integral_localMulHaar (μ : Measure K) [μ.IsAddHaarMeasure]
    (F : K → ℂ) :
    ∫ x : K, F x ∂μ =
      ((μ.real (𝒪[K] : Set K) * (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) : ℝ) : ℂ) *
        ∫ u : Kˣ, F (u : K) * (normalizedAbsoluteValue K u : ℝ) ∂(localMulHaar K) := by
  have hj := (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).measurableEmbedding
  have hae : ∀ᵐ x ∂(localAddHaar K), x ∈ range (Units.val : Kˣ → K) := by
    rw [ae_iff, ← compl_def, show (range (Units.val : Kˣ → K))ᶜ = ({0} : Set K) by
      ext x; simp only [mem_compl_iff, mem_range, mem_singleton_iff]
      exact ⟨fun h ↦ by_contra fun hx0 ↦ h ⟨Units.mk0 x hx0, Units.val_mk0 hx0⟩,
        fun hx ⟨u, hu⟩ ↦ u.ne_zero (hu.trans hx)⟩]
    exact addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField _ 0
  have hcont_abs : Continuous (fun u : Kˣ ↦ (normalizedAbsoluteValue K u : ℝ≥0)) :=
    (funext fun u : Kˣ ↦ by simp :
      (fun u : Kˣ ↦ (normalizedAbsoluteValue K u : ℝ≥0)) =
      (fun m : Multiplicative ℤ ↦ (((Nat.card 𝓀[K] : ℚ≥0) ^ (-m.toAdd) : ℚ≥0) : ℝ≥0)) ∘
        normalizedValuation K) ▸
      continuous_of_discreteTopology.comp (continuous_normalizedValuation K)
  conv_lhs => rw [measure_eq_real_integer_smul_localAddHaar μ]
  rw [integral_smul_measure, ENNReal.coe_toReal, Real.coe_toNNReal _ (measureReal_integer_pos μ).le,
    Complex.real_smul, ← Measure.restrict_eq_self_of_ae_mem hae, ← hj.map_comap, hj.integral_map,
    localAddHaar_comap_unitsVal, integral_smul_measure, Complex.real_smul,
    ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.card_pos))
      ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.ofReal_mul, mul_assoc]
  congr 2
  convert integral_withDensity_eq_integral_smul (μ := localMulHaar K)
    hcont_abs.measurable (fun u : Kˣ ↦ F (u : K)) using 1
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by
    dsimp only; rw [NNReal.smul_def, Complex.real_smul, mul_comm]; rfl)

/-- **Tate's Fubini local functional equation:** for $f, g \in C_c^\infty(K)$ and
$0 < \mathrm{Re}(s) < 1$,
$Z_v(f, \chi, s)\,Z_v(\widehat{g}, \chi^{-1}, 1 - s)
  = Z_v(g, \chi, s)\,Z_v(\widehat{f}, \chi^{-1}, 1 - s)$. -/
theorem nonArchZetaIntegral_mul_fourier_eq {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (μ : Measure K) [μ.IsAddHaarMeasure] {f g : K → ℂ} (hf : f ∈ localSchwartz K)
    (hg : g ∈ localSchwartz K) (χ : PontryaginDual Kˣ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    nonArchZetaIntegral f χ s * nonArchZetaIntegral (nonArchFourier ψ μ g) χ⁻¹ (1 - s) =
      nonArchZetaIntegral g χ s * nonArchZetaIntegral (nonArchFourier ψ μ f) χ⁻¹ (1 - s) := by
  have hs1' : 0 < (1 - s).re := by simp [Complex.sub_re]; linarith
  set μu : Measure Kˣ := localMulHaar K
  set absC : Kˣ → ℂ := fun u ↦ (normalizedAbsoluteValue K u : ℝ)
  set κ : ℂ := ((μ.real (𝒪[K] : Set K) * (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) : ℝ) : ℂ)
  have hκ_ne : κ ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos (measureReal_integer_pos μ)
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_residueCard_real (K := K))))).ne'
  let e : (Kˣ × Kˣ) ≃ₜ (Kˣ × Kˣ) :=
    { toFun := fun p ↦ (p.1 * p.2, p.2), invFun := fun p ↦ (p.1 * p.2⁻¹, p.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp
      continuous_toFun := (continuous_fst.mul continuous_snd).prodMk continuous_snd
      continuous_invFun := (continuous_fst.mul continuous_snd.inv).prodMk continuous_snd }
  have hmp : MeasurePreserving e (μu.prod μu) (μu.prod μu) :=
    ⟨e.continuous.measurable, by
      ext S hS
      rw [Measure.map_apply e.continuous.measurable hS,
        Measure.prod_apply_symm (e.continuous.measurable hS), Measure.prod_apply_symm hS]
      refine lintegral_congr fun v ↦ ?_
      rw [show (fun w ↦ (w, v)) ⁻¹' (e ⁻¹' S) = (· * v) ⁻¹' ((fun u ↦ (u, v)) ⁻¹' S) by
        ext w; rfl, measure_preimage_mul_right]⟩
  have hfg_symm : ∀ (f₁ g₁ : K → ℂ), f₁ ∈ localSchwartz K → g₁ ∈ localSchwartz K →
      nonArchZetaIntegral f₁ χ s * nonArchZetaIntegral (nonArchFourier ψ μ g₁) χ⁻¹ (1 - s) =
        κ⁻¹ * ∫ w : Kˣ, (χ w : ℂ) * absC w ^ s *
          (∫ y : K, f₁ ((w : K) * y) * nonArchFourier ψ μ g₁ y ∂μ) ∂μu := by
    intro f₁ g₁ hf₁ hg₁
    let F₁ : Kˣ → ℂ := fun u ↦ f₁ (u : K) * (χ u : ℂ) * absC u ^ s
    let F₂ : Kˣ → ℂ := fun v ↦ nonArchFourier ψ μ g₁ (v : K) * (χ⁻¹ v : ℂ) * absC v ^ (1 - s)
    have hprod_int : Integrable (fun p : Kˣ × Kˣ ↦ F₁ (p.1 * p.2) * F₂ p.2) (μu.prod μu) :=
      (hmp.integrable_comp_emb e.measurableEmbedding (g := fun p : Kˣ × Kˣ ↦ F₁ p.1 * F₂ p.2)).mpr
        ((integrable_nonArchZetaIntegrand_of_re_pos hf₁ χ hs0).mul_prod
          (integrable_nonArchZetaIntegrand_of_re_pos
            (nonArchFourier_mem_localSchwartz hψ μ hg₁) χ⁻¹ hs1'))
    have hrewrite (w v : Kˣ) : F₁ (w * v) * F₂ v = (χ w : ℂ) * absC w ^ s *
        (f₁ ((w : K) * (v : K)) * nonArchFourier ψ μ g₁ (v : K) * absC v) := by
      have hv_pos : (0 : ℝ) < (normalizedAbsoluteValue K v : ℝ) := by
        exact_mod_cast (normalizedAbsoluteValue K).pos v.ne_zero
      have habs_mul : absC (w * v) ^ s = absC w ^ s * absC v ^ s := by
        dsimp only [absC]
        rw [Units.val_mul, map_mul, NNRat.cast_mul, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg (by positivity) hv_pos.le]
      have hχ_mul : (χ (w * v) : ℂ) * (χ⁻¹ v : ℂ) = (χ w : ℂ) := by
        rw [map_mul, PontryaginDual.inv_apply, Circle.coe_mul, Circle.coe_inv, mul_assoc,
          mul_inv_cancel₀ (Circle.coe_ne_zero _), mul_one]
      have habs_v : absC v ^ s * absC v ^ (1 - s) = absC v := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hv_pos.ne'), add_sub_cancel,
          Complex.cpow_one]
      dsimp only [F₁, F₂]; rw [Units.val_mul, habs_mul]
      calc _ = ((χ (w * v) : ℂ) * (χ⁻¹ v : ℂ)) * absC w ^ s *
            (f₁ ((w : K) * (v : K)) * nonArchFourier ψ μ g₁ (v : K) *
              (absC v ^ s * absC v ^ (1 - s))) := by ring
        _ = _ := by rw [hχ_mul, habs_v]
    calc nonArchZetaIntegral f₁ χ s * nonArchZetaIntegral (nonArchFourier ψ μ g₁) χ⁻¹ (1 - s)
      _ = ∫ p : Kˣ × Kˣ, F₁ p.1 * F₂ p.2 ∂(μu.prod μu) := (integral_prod_mul F₁ F₂).symm
      _ = ∫ p : Kˣ × Kˣ, F₁ (p.1 * p.2) * F₂ p.2 ∂(μu.prod μu) :=
          (hmp.integral_comp e.measurableEmbedding (fun p : Kˣ × Kˣ ↦ F₁ p.1 * F₂ p.2)).symm
      _ = ∫ w : Kˣ, (χ w : ℂ) * absC w ^ s * (∫ v : Kˣ,
            f₁ ((w : K) * (v : K)) * nonArchFourier ψ μ g₁ (v : K) * absC v ∂μu) ∂μu := by
          rw [integral_prod _ hprod_int]
          exact integral_congr_ae (Eventually.of_forall fun w ↦ by
            dsimp only; simp_rw [hrewrite w]; rw [integral_const_mul])
      _ = κ⁻¹ * ∫ w : Kˣ, (χ w : ℂ) * absC w ^ s *
            (∫ y : K, f₁ ((w : K) * y) * nonArchFourier ψ μ g₁ y ∂μ) ∂μu := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
          dsimp only; rw [integral_addHaar_eq_mul_integral_localMulHaar μ]
          have h1 : κ⁻¹ * κ = 1 := inv_mul_cancel₀ hκ_ne
          linear_combination -((χ w : ℂ) * absC w ^ s * ∫ v : Kˣ,
            f₁ ((w : K) * (v : K)) * nonArchFourier ψ μ g₁ (v : K) * absC v ∂μu) * h1
  rw [hfg_symm f g hf hg, hfg_symm g f hg hf]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun w ↦ by
    dsimp only; rw [parseval_mul_nonArchFourier hψ μ hf hg w])

omit [MeasurableSpace K] [BorelSpace K] in
private lemma measureReal_unitFiltration_pos (n : ℕ) :
    0 < (localMulHaar K).real (unitFiltration K n : Set Kˣ) :=
  ENNReal.toReal_pos ((isOpen_unitFiltration n).measure_ne_zero _ ⟨1, one_mem _⟩)
    (isCompact_unitFiltration n).measure_lt_top.ne

omit [MeasurableSpace K] [BorelSpace K] in
private lemma nonArchZetaDivEuler_ramifiedTestFn {χ : PontryaginDual Kˣ}
    (hχ : ¬ IsUnramifiedLocalChar χ) (s : ℂ) :
    nonArchZetaDivEuler (ramifiedTestFn χ) χ s =
      ((localMulHaar K).real (unitFiltration K (charConductorIndex χ) : Set Kˣ) : ℂ) := by
  refine nonArchZetaDivEuler_eq_of_entire (ramifiedTestFn_mem_localSchwartz χ) χ
    (differentiable_const _) (fun z _ ↦ ?_) s
  rw [nonArchEulerFactor_of_not_isUnramified hχ, div_one, nonArchZetaIntegral_def]
  set n := charConductorIndex χ
  simp_rw [show ∀ u : Kˣ, ramifiedTestFn χ (u : K) * (χ u : ℂ) *
        ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ z =
      (unitFiltration K n : Set Kˣ).indicator (fun _ ↦ (1 : ℂ)) u from fun u ↦ by
    have hmem : (u : K) ∈ Units.val '' (unitFiltration K n : Set Kˣ) ↔ u ∈ unitFiltration K n :=
      ⟨fun ⟨v, hv, huv⟩ ↦ Units.ext huv ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩
    by_cases hu : u ∈ unitFiltration K n
    · have htriv : χ u = 1 := by classical exact Nat.find_spec (exists_unitFiltration_le_ker χ) u hu
      have hu0 := (mem_unitFiltration_zero u).mp (unitFiltration_antitone (Nat.zero_le n) hu)
      rw [ramifiedTestFn, indicator_of_mem (hmem.mpr hu), indicator_of_mem hu, Pi.one_apply,
        one_mul, htriv, Circle.coe_one, one_mul, (normalizedAbsoluteValue_eq_one_iff _).mpr hu0,
        NNRat.cast_one, Complex.ofReal_one, Complex.one_cpow]
    · rw [ramifiedTestFn, indicator_of_notMem (mt hmem.mp hu), indicator_of_notMem hu,
        zero_mul, zero_mul]]
  rw [integral_indicator_const _ (isOpen_unitFiltration n).measurableSet, Complex.real_smul,
    mul_one]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma nonArchZetaDivEuler_comp_neg {f : K → ℂ} (hf : f ∈ localSchwartz K)
    (χ : PontryaginDual Kˣ) (s : ℂ) :
    nonArchZetaDivEuler (fun x ↦ f (-x)) χ s = (χ (-1) : ℂ) * nonArchZetaDivEuler f χ s := by
  have hf_neg : (fun x ↦ f (-x)) ∈ localSchwartz K := by
    rw [localSchwartz_def] at hf ⊢; exact localSchwartz_comp_homeomorph hf (Homeomorph.neg K)
  refine nonArchZetaDivEuler_eq_of_entire hf_neg χ
    ((differentiable_const (χ (-1) : ℂ)).mul (differentiable_nonArchZetaDivEuler hf χ))
    (fun z hz ↦ ?_) s
  change (χ (-1) : ℂ) * nonArchZetaDivEuler f χ z = _
  rw [nonArchZetaDivEuler_eq_div_of_re_pos hf χ hz, ← mul_div_assoc]; congr 1
  rw [nonArchZetaIntegral_def, nonArchZetaIntegral_def,
    ← integral_mul_left_eq_self (μ := localMulHaar K)
      (fun u : Kˣ ↦ f (-(u : K)) * (χ u : ℂ) * ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ z)
      (-1 : Kˣ), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only
  rw [show -(((-1 : Kˣ) * u : Kˣ) : K) = (u : K) by simp,
    show normalizedAbsoluteValue K (((-1 : Kˣ) * u : Kˣ) : K) = normalizedAbsoluteValue K (u : K) by
      rw [normalizedAbsoluteValue_coe, normalizedAbsoluteValue_coe, neg_one_mul,
        normalizedValuation_neg], map_mul, Circle.coe_mul]; ring

omit [MeasurableSpace K] [BorelSpace K] in
private lemma nonArchZetaDivEuler_smul {f : K → ℂ} (hf : f ∈ localSchwartz K)
    (c : ℂ) (χ : PontryaginDual Kˣ) (s : ℂ) :
    nonArchZetaDivEuler (c • f) χ s = c * nonArchZetaDivEuler f χ s := by
  refine nonArchZetaDivEuler_eq_of_entire ((localSchwartz K).smul_mem c hf) χ
    ((differentiable_const c).mul (differentiable_nonArchZetaDivEuler hf χ)) (fun z hz ↦ ?_) s
  change c * nonArchZetaDivEuler f χ z = _
  rw [nonArchZetaDivEuler_eq_div_of_re_pos hf χ hz, ← mul_div_assoc]; congr 1
  rw [nonArchZetaIntegral_def, nonArchZetaIntegral_def, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by simp [mul_assoc])

/-- Non-archimedean local epsilon factor $\varepsilon_v(\psi, \mu, \chi, s)$. -/
noncomputable def nonArchLocalEpsilon (ψ : AddChar K ℂ) (μ : Measure K)
    (χ : PontryaginDual Kˣ) (s : ℂ) : ℂ := by
  classical
  exact if IsUnramifiedLocalChar χ then
    (μ.real (𝒪[K] : Set K) : ℂ)⁻¹ * (unramifiedFrobVal χ) ^ (addCharConductor ψ) *
      ((Nat.card 𝓀[K] : ℂ) ^ (1 - s)) ^ (addCharConductor ψ)
  else
    (χ (-1) : ℂ) * nonArchZetaDivEuler (nonArchFourier ψ μ (ramifiedTestFn χ)) χ s /
      ((localMulHaar K).real (unitFiltration K (charConductorIndex χ) : Set Kˣ) : ℂ)

/-- Non-archimedean local gamma factor
$\gamma_v(\psi, \mu, \chi, s) = \varepsilon_v(\psi, \mu, \chi, s)\,L_v(\chi, s)/L_v(\chi^{-1},1-s)$.
-/
@[expose] noncomputable def nonArchLocalGamma (ψ : AddChar K ℂ) (μ : Measure K)
    (χ : PontryaginDual Kˣ) (s : ℂ) : ℂ :=
  nonArchLocalEpsilon ψ μ χ s * nonArchEulerFactor χ s / nonArchEulerFactor χ⁻¹ (1 - s)

omit [BorelSpace K] in
/-- Defining formula for `nonArchLocalGamma`. -/
theorem nonArchLocalGamma_def (ψ : AddChar K ℂ) (μ : Measure K)
    (χ : PontryaginDual Kˣ) (s : ℂ) :
    nonArchLocalGamma ψ μ χ s =
      nonArchLocalEpsilon ψ μ χ s * nonArchEulerFactor χ s / nonArchEulerFactor χ⁻¹ (1 - s) := rfl

omit [BorelSpace K] in
private lemma nonArchLocalEpsilon_unramified_eq_mul_q_neg {ψ : AddChar K ℂ} (μ : Measure K)
    {χ : PontryaginDual Kˣ} (hχ : IsUnramifiedLocalChar χ) (s : ℂ) :
    nonArchLocalEpsilon ψ μ χ s =
      ((μ.real (𝒪[K] : Set K) : ℂ)⁻¹ * (unramifiedFrobVal χ) ^ (addCharConductor ψ) *
        (Nat.card 𝓀[K] : ℂ) ^ (addCharConductor ψ)) *
        ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ (addCharConductor ψ) := by
  classical
  simp only [nonArchLocalEpsilon, hχ, ↓reduceIte]
  rw [natCast_cpow_zpow, natCast_cpow_zpow,
    show (addCharConductor ψ : ℂ) * (1 - s) =
      (addCharConductor ψ : ℂ) + (addCharConductor ψ : ℂ) * (-s) by ring,
    Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Complex.cpow_intCast]; ring

/-- The local epsilon factor $s \mapsto \varepsilon_v(\psi, \mu, \chi, s)$ is entire. -/
theorem differentiable_nonArchLocalEpsilon {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (μ : Measure K) [μ.IsAddHaarMeasure] (χ : PontryaginDual Kˣ) :
    Differentiable ℂ (nonArchLocalEpsilon ψ μ χ) := by
  classical
  by_cases hχ : IsUnramifiedLocalChar χ
  · exact (funext (nonArchLocalEpsilon_unramified_eq_mul_q_neg μ hχ)) ▸
      (differentiable_q_neg_zpow (K := K) (addCharConductor ψ)).const_mul _
  · exact (funext fun s ↦ by simp only [nonArchLocalEpsilon, hχ, ↓reduceIte]; ring :
      nonArchLocalEpsilon ψ μ χ = fun s ↦ ((χ (-1) : ℂ) / ((localMulHaar K).real
        (unitFiltration K (charConductorIndex χ) : Set Kˣ) : ℂ)) *
        nonArchZetaDivEuler (nonArchFourier ψ μ (ramifiedTestFn χ)) χ s) ▸
      (differentiable_nonArchZetaDivEuler
        (nonArchFourier_mem_localSchwartz hψ μ (ramifiedTestFn_mem_localSchwartz χ)) χ).const_mul _

private lemma nonArchZetaDivEuler_mul_fourier_eq {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (μ : Measure K) [μ.IsAddHaarMeasure] {f g : K → ℂ} (hf : f ∈ localSchwartz K)
    (hg : g ∈ localSchwartz K) (χ : PontryaginDual Kˣ) (s : ℂ) :
    nonArchZetaDivEuler f χ s * nonArchZetaDivEuler (nonArchFourier ψ μ g) χ⁻¹ (1 - s) =
      nonArchZetaDivEuler g χ s * nonArchZetaDivEuler (nonArchFourier ψ μ f) χ⁻¹ (1 - s) := by
  have hf_hat := nonArchFourier_mem_localSchwartz hψ μ hf
  have hg_hat := nonArchFourier_mem_localSchwartz hψ μ hg
  have hA1 := ((differentiable_nonArchZetaDivEuler hf χ).mul
    ((differentiable_nonArchZetaDivEuler hg_hat χ⁻¹).comp
      ((differentiable_const 1).sub differentiable_id))).differentiableOn.analyticOnNhd isOpen_univ
  have hA2 := ((differentiable_nonArchZetaDivEuler hg χ).mul
    ((differentiable_nonArchZetaDivEuler hf_hat χ⁻¹).comp
      ((differentiable_const 1).sub differentiable_id))).differentiableOn.analyticOnNhd isOpen_univ
  have hhalf : (1 / 2 : ℂ) ∈ {z : ℂ | 0 < z.re ∧ z.re < 1} := by
    simp only [mem_ofPred_eq, Complex.div_ofNat_re, Complex.one_re]; norm_num
  have hev : (fun z ↦ nonArchZetaDivEuler f χ z *
        nonArchZetaDivEuler (nonArchFourier ψ μ g) χ⁻¹ (1 - z)) =ᶠ[𝓝 (1 / 2 : ℂ)]
      fun z ↦ nonArchZetaDivEuler g χ z *
        nonArchZetaDivEuler (nonArchFourier ψ μ f) χ⁻¹ (1 - z) :=
    eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | 0 < z.re ∧ z.re < 1},
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds hhalf,
      fun z ⟨hz0, hz1⟩ ↦ by
        have hz1' : 0 < (1 - z).re := by simp [Complex.sub_re]; linarith
        dsimp only
        rw [nonArchZetaDivEuler_eq_div_of_re_pos hf χ hz0,
          nonArchZetaDivEuler_eq_div_of_re_pos hg_hat χ⁻¹ hz1',
          nonArchZetaDivEuler_eq_div_of_re_pos hg χ hz0,
          nonArchZetaDivEuler_eq_div_of_re_pos hf_hat χ⁻¹ hz1', div_mul_div_comm, div_mul_div_comm,
          nonArchZetaIntegral_mul_fourier_eq hψ μ hf hg χ hz0 hz1]⟩
  exact hA1.eqOn_of_preconnected_of_eventuallyEq hA2 isPreconnected_univ (mem_univ (1 / 2 : ℂ)) hev
    (mem_univ s)

/-- **Non-archimedean local functional equation for $Z_v(f, \chi, s) / L_v(\chi, s)$** on all of
$\mathbb{C}$ when $\mu$ is self-dual with respect to $\psi$. -/
theorem nonArchZetaDivEuler_eq_epsilon_mul_fourier {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {μ : Measure K} (hμ : IsSelfDualAddHaar ψ μ) {f : K → ℂ} (hf : f ∈ localSchwartz K)
    (χ : PontryaginDual Kˣ) (s : ℂ) :
    nonArchZetaDivEuler f χ s =
      nonArchLocalEpsilon ψ μ χ s * nonArchZetaDivEuler (nonArchFourier ψ μ f) χ⁻¹ (1 - s) := by
  classical
  have _ : μ.IsAddHaarMeasure := hμ.1
  by_cases hχ : IsUnramifiedLocalChar χ
  · let g_unr : K → ℂ := (𝒪[K] : Set K).indicator 1
    have hg_unr : g_unr ∈ localSchwartz K := localSchwartz_indicator_isCompact_isOpen
      (IsNonarchimedeanLocalField.isCompact_closedBall K 1) Valuation.isOpen_integer 1
    have hball_mem : ((valuationBall K (addCharConductor ψ)).indicator (1 : K → ℂ)) ∈
        localSchwartz K :=
      localSchwartz_indicator_isCompact_isOpen (isCompact_valuationBall' _)
        (isOpen_valuationBall' _) 1
    have hZ_F : nonArchZetaDivEuler (nonArchFourier ψ μ g_unr) χ⁻¹ (1 - s) =
        (μ.real (𝒪[K] : Set K) : ℂ) * (unramifiedFrobVal χ) ^ (-addCharConductor ψ) *
          ((Nat.card 𝓀[K] : ℂ) ^ (-(1 - s))) ^ (addCharConductor ψ) := by
      rw [show nonArchFourier ψ μ g_unr = (μ.real (𝒪[K] : Set K) : ℂ) •
          ((valuationBall K (addCharConductor ψ)).indicator (1 : K → ℂ)) from
        funext fun y ↦ by
          dsimp only [g_unr]
          rw [← valuationBall_zero, nonArchFourier_valuationBall_indicator hψ μ 0 y, sub_zero,
            valuationBall_zero, Pi.smul_apply, smul_eq_mul],
        nonArchZetaDivEuler_smul hball_mem,
        nonArchZetaDivEuler_valuationBall_of_isUnramified (isUnramifiedLocalChar_inv_iff.mpr hχ),
        unramifiedFrobVal_inv, inv_zpow, zpow_neg, mul_assoc]
    have hid := nonArchZetaDivEuler_mul_fourier_eq hψ μ hf hg_unr χ s
    rw [show nonArchZetaDivEuler g_unr χ s = 1 from
      nonArchZetaDivEuler_indicator_integer_of_isUnramified hχ s, one_mul, hZ_F] at hid
    have hprod_one : nonArchLocalEpsilon ψ μ χ s *
        ((μ.real (𝒪[K] : Set K) : ℂ) * (unramifiedFrobVal χ) ^ (-addCharConductor ψ) *
          ((Nat.card 𝓀[K] : ℂ) ^ (-(1 - s))) ^ (addCharConductor ψ)) = 1 := by
      simp only [nonArchLocalEpsilon, hχ, ↓reduceIte]
      have hμ0 : (μ.real (𝒪[K] : Set K) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (measureReal_integer_pos μ).ne'
      rw [natCast_cpow_zpow, natCast_cpow_zpow]
      have h1 : unramifiedFrobVal χ ^ addCharConductor ψ *
          unramifiedFrobVal χ ^ (-addCharConductor ψ) = 1 := by
        rw [← zpow_add₀ (unramifiedFrobVal_ne_zero χ), add_neg_cancel, zpow_zero]
      have h2 : (Nat.card 𝓀[K] : ℂ) ^ ((addCharConductor ψ : ℂ) * (1 - s)) *
          (Nat.card 𝓀[K] : ℂ) ^ ((addCharConductor ψ : ℂ) * -(1 - s)) = 1 := by
        rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), mul_neg,
          add_neg_cancel, Complex.cpow_zero]
      calc _ = ((μ.real (𝒪[K] : Set K) : ℂ)⁻¹ * (μ.real (𝒪[K] : Set K) : ℂ)) *
            (unramifiedFrobVal χ ^ addCharConductor ψ *
              unramifiedFrobVal χ ^ (-addCharConductor ψ)) *
            ((Nat.card 𝓀[K] : ℂ) ^ ((addCharConductor ψ : ℂ) * (1 - s)) *
              (Nat.card 𝓀[K] : ℂ) ^ ((addCharConductor ψ : ℂ) * -(1 - s))) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hμ0, h1, h2, one_mul, one_mul]
    linear_combination -nonArchZetaDivEuler f χ s * hprod_one + nonArchLocalEpsilon ψ μ χ s * hid
  · have hχ' : ¬ IsUnramifiedLocalChar χ⁻¹ := mt isUnramifiedLocalChar_inv_iff.mp hχ
    set g₀ : K → ℂ := ramifiedTestFn χ; have hg₀ := ramifiedTestFn_mem_localSchwartz χ
    set c₀ : ℂ := ((localMulHaar K).real (unitFiltration K (charConductorIndex χ) : Set Kˣ) : ℂ)
    have hc₀_ne : c₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (measureReal_unitFiltration_pos _).ne'
    have hZ_g₀ : nonArchZetaDivEuler g₀ χ s = c₀ := nonArchZetaDivEuler_ramifiedTestFn hχ s
    have hZ_g₀_inv : nonArchZetaDivEuler g₀ χ⁻¹ (1 - s) = c₀ := by
      have h := nonArchZetaDivEuler_ramifiedTestFn hχ' (1 - s)
      rwa [ramifiedTestFn_inv, charConductorIndex_inv] at h
    have hid1 := nonArchZetaDivEuler_mul_fourier_eq hψ μ hf hg₀ χ s; rw [hZ_g₀] at hid1
    have hid2 := nonArchZetaDivEuler_mul_fourier_eq hψ μ
      (nonArchFourier_mem_localSchwartz hψ μ hg₀) hg₀ χ⁻¹ (1 - s)
    rw [inv_inv, sub_sub_cancel, hZ_g₀_inv,
      show nonArchFourier ψ μ (nonArchFourier ψ μ g₀) = fun x ↦ g₀ (-x) from
        funext (nonArchFourier_nonArchFourier hμ hg₀),
      nonArchZetaDivEuler_comp_neg hg₀, hZ_g₀] at hid2
    have hprod_one : nonArchLocalEpsilon ψ μ χ s *
        (nonArchZetaDivEuler (nonArchFourier ψ μ g₀) χ⁻¹ (1 - s) / c₀) = 1 := by
      rw [show nonArchLocalEpsilon ψ μ χ s =
        (χ (-1) : ℂ) * nonArchZetaDivEuler (nonArchFourier ψ μ g₀) χ s / c₀ by
        simp only [nonArchLocalEpsilon, hχ, ↓reduceIte]; rfl]
      calc _ = (χ (-1) : ℂ) * (nonArchZetaDivEuler (nonArchFourier ψ μ g₀) χ⁻¹ (1 - s) *
              nonArchZetaDivEuler (nonArchFourier ψ μ g₀) χ s) / (c₀ * c₀) := by ring
        _ = ((χ (-1) : ℂ) * (χ (-1) : ℂ)) * ((c₀ * c₀) / (c₀ * c₀)) := by rw [hid2]; ring
        _ = 1 := by rw [coe_char_neg_one_sq, div_self (mul_ne_zero hc₀_ne hc₀_ne), one_mul]
    have hid1' : nonArchZetaDivEuler f χ s *
        (nonArchZetaDivEuler (nonArchFourier ψ μ g₀) χ⁻¹ (1 - s) / c₀) =
        nonArchZetaDivEuler (nonArchFourier ψ μ f) χ⁻¹ (1 - s) := by
      rw [← mul_div_assoc, hid1, mul_div_cancel_left₀ _ hc₀_ne]
    linear_combination -nonArchZetaDivEuler f χ s * hprod_one + nonArchLocalEpsilon ψ μ χ s * hid1'

/-- **Non-archimedean local functional equation for $Z_v(f, \chi, s)$** on $0 < \mathrm{Re}(s) < 1$:
$Z_v(f, \chi, s) = \gamma_v(\psi, \mu, \chi, s)\,Z_v(\widehat{f}, \chi^{-1}, 1 - s)$. -/
theorem nonArchZetaIntegral_eq_gamma_mul_fourier {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {μ : Measure K} (hμ : IsSelfDualAddHaar ψ μ) {f : K → ℂ} (hf : f ∈ localSchwartz K)
    (χ : PontryaginDual Kˣ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    nonArchZetaIntegral f χ s =
      nonArchLocalGamma ψ μ χ s * nonArchZetaIntegral (nonArchFourier ψ μ f) χ⁻¹ (1 - s) := by
  have _ : μ.IsAddHaarMeasure := hμ.1
  have hs1' : 0 < (1 - s).re := by simp [Complex.sub_re]; linarith
  have hfe := nonArchZetaDivEuler_eq_epsilon_mul_fourier hψ hμ hf χ s
  rw [nonArchZetaDivEuler_eq_div_of_re_pos hf χ hs0,
    nonArchZetaDivEuler_eq_div_of_re_pos (nonArchFourier_mem_localSchwartz hψ μ hf) χ⁻¹ hs1'] at hfe
  rw [nonArchLocalGamma_def,
    ← div_mul_cancel₀ (nonArchZetaIntegral f χ s) (nonArchEulerFactor_ne_zero_of_re_pos χ hs0),
    hfe]; ring

/-- Explicit formula for `nonArchLocalEpsilon` when $\chi$ is unramified and $\mu$ is self-dual:
$\varepsilon_v(\psi, \mu, \chi, s) = \chi(\varpi)^c\,q^{c(1/2 - s)}$. -/
theorem nonArchLocalEpsilon_of_isUnramified_of_isSelfDual {ψ : AddChar K ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) {μ : Measure K} (hμ : IsSelfDualAddHaar ψ μ)
    {χ : PontryaginDual Kˣ} (hχ : IsUnramifiedLocalChar χ) (s : ℂ) :
    nonArchLocalEpsilon ψ μ χ s =
      (unramifiedFrobVal χ) ^ (addCharConductor ψ) *
        (Nat.card 𝓀[K] : ℂ) ^ ((addCharConductor ψ : ℂ) * (1 / 2 - s)) := by
  classical
  simp only [nonArchLocalEpsilon, hχ, ↓reduceIte]
  rw [eq_selfDualAddHaar_of_isSelfDualAddHaar hψ hμ, selfDualAddHaar_real_integer,
    natCast_cpow_zpow]
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hsqrt : (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ (addCharConductor ψ)) : ℂ) =
      (Nat.card 𝓀[K] : ℂ) ^ ((addCharConductor ψ : ℂ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hq_pos.le,
      Complex.ofReal_cpow hq_pos.le]; push_cast; congr 1; ring
  rw [hsqrt, ← Complex.cpow_neg, mul_comm ((Nat.card 𝓀[K] : ℂ) ^ _), mul_assoc,
    ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]; congr 2; ring

/-- Functional involution of the local epsilon factor for a self-dual Haar measure:
$\varepsilon_v(\psi, \mu, \chi, s)\,\varepsilon_v(\psi, \mu, \chi^{-1}, 1 - s) = \chi(-1)$. -/
theorem nonArchLocalEpsilon_mul_inv {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {μ : Measure K} (hμ : IsSelfDualAddHaar ψ μ) (χ : PontryaginDual Kˣ) (s : ℂ) :
    nonArchLocalEpsilon ψ μ χ s * nonArchLocalEpsilon ψ μ χ⁻¹ (1 - s) = (χ (-1) : ℂ) := by
  have _ : μ.IsAddHaarMeasure := hμ.1
  by_cases hχ : IsUnramifiedLocalChar χ
  · rw [nonArchLocalEpsilon_of_isUnramified_of_isSelfDual hψ hμ hχ s,
      nonArchLocalEpsilon_of_isUnramified_of_isSelfDual hψ hμ
        (isUnramifiedLocalChar_inv_iff.mpr hχ) (1 - s),
      unramifiedFrobVal_inv, inv_zpow, hχ.apply_neg_one, Circle.coe_one]
    have h1 := mul_inv_cancel₀ (zpow_ne_zero (addCharConductor ψ) (unramifiedFrobVal_ne_zero χ))
    have h2 : (Nat.card 𝓀[K] : ℂ) ^ ((addCharConductor ψ : ℂ) * (1 / 2 - s)) *
        (Nat.card 𝓀[K] : ℂ) ^ ((addCharConductor ψ : ℂ) * (1 / 2 - (1 - s))) = 1 := by
      rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
        show (addCharConductor ψ : ℂ) * (1 / 2 - s) +
          (addCharConductor ψ : ℂ) * (1 / 2 - (1 - s)) = 0 by ring, Complex.cpow_zero]
    calc _ = (unramifiedFrobVal χ ^ addCharConductor ψ *
            (unramifiedFrobVal χ ^ addCharConductor ψ)⁻¹) *
          ((Nat.card 𝓀[K] : ℂ) ^ ((addCharConductor ψ : ℂ) * (1 / 2 - s)) *
            (Nat.card 𝓀[K] : ℂ) ^ ((addCharConductor ψ : ℂ) * (1 / 2 - (1 - s)))) := by ring
      _ = 1 := by rw [h1, h2, mul_one]
  · set g₀ : K → ℂ := ramifiedTestFn χ; have hg₀ := ramifiedTestFn_mem_localSchwartz χ
    have hfe1 := nonArchZetaDivEuler_eq_epsilon_mul_fourier hψ hμ hg₀ χ s
    have hfe2 := nonArchZetaDivEuler_eq_epsilon_mul_fourier hψ hμ
      (nonArchFourier_mem_localSchwartz hψ μ hg₀) χ⁻¹ (1 - s)
    rw [inv_inv, sub_sub_cancel,
      show nonArchFourier ψ μ (nonArchFourier ψ μ g₀) = fun x ↦ g₀ (-x) from
        funext (nonArchFourier_nonArchFourier hμ hg₀),
      nonArchZetaDivEuler_comp_neg hg₀] at hfe2
    rw [hfe2, ← mul_assoc] at hfe1
    have hZ_ne : nonArchZetaDivEuler g₀ χ s ≠ 0 := by
      rw [nonArchZetaDivEuler_ramifiedTestFn hχ s]
      exact Complex.ofReal_ne_zero.mpr (measureReal_unitFiltration_pos _).ne'
    have hprod : nonArchLocalEpsilon ψ μ χ s * nonArchLocalEpsilon ψ μ χ⁻¹ (1 - s) *
        (χ (-1) : ℂ) = 1 := mul_right_cancel₀ hZ_ne (by rw [one_mul]; linear_combination -hfe1)
    linear_combination (χ (-1) : ℂ) * hprod +
      (nonArchLocalEpsilon ψ μ χ s * nonArchLocalEpsilon ψ μ χ⁻¹ (1 - s)) *
        (coe_char_neg_one_sq χ).symm

/-- The local epsilon factor $\varepsilon_v(\psi, \mu, \chi, s)$ never vanishes on $\mathbb{C}$. -/
theorem nonArchLocalEpsilon_ne_zero {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {μ : Measure K} (hμ : IsSelfDualAddHaar ψ μ) (χ : PontryaginDual Kˣ) (s : ℂ) :
    nonArchLocalEpsilon ψ μ χ s ≠ 0 := fun h0 ↦ by
  have h := nonArchLocalEpsilon_mul_inv hψ hμ χ s; rw [h0, zero_mul] at h
  exact Circle.coe_ne_zero (χ (-1)) h.symm

/-- Unitarity of the local epsilon factor on $\mathrm{Re}(s) = 1/2$:
$\|\varepsilon_v(\psi, \mu, \chi, \frac{1}{2} + i t)\| = 1$. -/
theorem norm_nonArchLocalEpsilon_critical {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {μ : Measure K} (hμ : IsSelfDualAddHaar ψ μ) (χ : PontryaginDual Kˣ) (t : ℝ) :
    ‖nonArchLocalEpsilon ψ μ χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ = 1 := by
  have _ : μ.IsAddHaarMeasure := hμ.1; set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  by_cases hχ : IsUnramifiedLocalChar χ
  · rw [nonArchLocalEpsilon_of_isUnramified_of_isSelfDual hψ hμ hχ s, norm_mul, norm_zpow,
      norm_unramifiedFrobVal, one_zpow, one_mul, Complex.norm_natCast_cpow_of_pos Nat.card_pos,
      show ((addCharConductor ψ : ℂ) * (1 / 2 - s)).re = 0 by simp [s], Real.rpow_zero]
  · have hχ' : ¬ IsUnramifiedLocalChar χ⁻¹ := mt isUnramifiedLocalChar_inv_iff.mp hχ
    have hconj_s : starRingEnd ℂ s = 1 - s := by apply Complex.ext <;> simp [s]; norm_num
    have hs_pos : 0 < s.re := by simp [s]
    have h1s_pos : 0 < (1 - s).re := by simp [s]; norm_num
    set g₀ : K → ℂ := ramifiedTestFn χ
    have hg₀_hat := nonArchFourier_mem_localSchwartz hψ μ (ramifiedTestFn_mem_localSchwartz χ)
    have hconj_hat (y : K) :
        starRingEnd ℂ (nonArchFourier ψ μ g₀ y) = nonArchFourier ψ μ g₀ (-y) := by
      rw [nonArchFourier_def, nonArchFourier_def, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hg₀_real : starRingEnd ℂ (g₀ x) = g₀ x := by
        dsimp only [g₀, ramifiedTestFn]
        by_cases hx : x ∈ Units.val '' (unitFiltration K (charConductorIndex χ) : Set Kˣ)
        · rw [indicator_of_mem hx, Pi.one_apply, map_one]
        · rw [indicator_of_notMem hx, map_zero]
      dsimp only; rw [map_mul, hg₀_real, ← RCLike.star_def, ← hψ.apply_neg, mul_neg]
    have hinv_neg1 : (χ⁻¹ (-1) : ℂ) = (χ (-1) : ℂ) := by
      rw [PontryaginDual.inv_apply, Circle.coe_inv]
      exact inv_eq_of_mul_eq_one_right (coe_char_neg_one_sq χ)
    have hconj_Z : starRingEnd ℂ (nonArchZetaDivEuler (nonArchFourier ψ μ g₀) χ s) =
        (χ (-1) : ℂ) * nonArchZetaDivEuler (nonArchFourier ψ μ g₀) χ⁻¹ (1 - s) := by
      rw [nonArchZetaDivEuler_eq_div_of_re_pos hg₀_hat χ hs_pos,
        nonArchZetaDivEuler_eq_div_of_re_pos hg₀_hat χ⁻¹ h1s_pos,
        nonArchEulerFactor_of_not_isUnramified hχ, nonArchEulerFactor_of_not_isUnramified hχ',
        div_one, div_one, nonArchZetaIntegral_def, ← integral_conj]
      have hint_eq : ∫ u : Kˣ, starRingEnd ℂ (nonArchFourier ψ μ g₀ (u : K) * (χ u : ℂ) *
            ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s) ∂(localMulHaar K) =
          nonArchZetaIntegral (fun x ↦ nonArchFourier ψ μ g₀ (-x)) χ⁻¹ (1 - s) :=
        integral_congr_ae (Eventually.of_forall fun u ↦ by
          have habs_pos : (0 : ℝ) < (normalizedAbsoluteValue K u : ℝ) := by
            exact_mod_cast (normalizedAbsoluteValue K).pos u.ne_zero
          dsimp only
          rw [map_mul, map_mul, hconj_hat, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr habs_pos.ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr habs_pos.ne'),
            ← Complex.exp_conj, map_mul, hconj_s, ← Complex.ofReal_log habs_pos.le,
            Complex.conj_ofReal])
      rw [hint_eq]
      have hcomp := nonArchZetaDivEuler_comp_neg hg₀_hat χ⁻¹ (1 - s)
      rw [nonArchZetaDivEuler_eq_div_of_re_pos
            (by rw [localSchwartz_def] at hg₀_hat ⊢
                exact localSchwartz_comp_homeomorph hg₀_hat (Homeomorph.neg K)) χ⁻¹ h1s_pos,
          nonArchZetaDivEuler_eq_div_of_re_pos hg₀_hat χ⁻¹ h1s_pos,
          nonArchEulerFactor_of_not_isUnramified hχ', div_one, div_one, hinv_neg1] at hcomp
      exact hcomp
    have hconj_eps : starRingEnd ℂ (nonArchLocalEpsilon ψ μ χ s) =
        (χ (-1) : ℂ) * nonArchLocalEpsilon ψ μ χ⁻¹ (1 - s) := by
      classical
      simp only [nonArchLocalEpsilon, hχ, hχ', ↓reduceIte, ramifiedTestFn_inv,
        charConductorIndex_inv, map_div₀, map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj,
        ← PontryaginDual.inv_apply, hinv_neg1]
      change (χ (-1) : ℂ) * starRingEnd ℂ (nonArchZetaDivEuler (nonArchFourier ψ μ g₀) χ s) / _ = _
      rw [hconj_Z]
      set d : ℂ := ((localMulHaar K).real (unitFiltration K (charConductorIndex χ) : Set Kˣ) : ℂ)
      change (χ (-1) : ℂ) * ((χ (-1) : ℂ) *
          nonArchZetaDivEuler (nonArchFourier ψ μ g₀) χ⁻¹ (1 - s)) / d =
        (χ (-1) : ℂ) * ((χ (-1) : ℂ) *
          nonArchZetaDivEuler (nonArchFourier ψ μ g₀) χ⁻¹ (1 - s) / d)
      ring
    have hsq1 : ‖nonArchLocalEpsilon ψ μ χ s‖ ^ 2 = 1 :=
      Complex.ofReal_injective <| by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', hconj_eps, ← mul_assoc,
          mul_comm (nonArchLocalEpsilon ψ μ χ s) (χ (-1) : ℂ), mul_assoc,
          nonArchLocalEpsilon_mul_inv hψ hμ χ s, coe_char_neg_one_sq, Complex.ofReal_one]
    nlinarith [norm_nonneg (nonArchLocalEpsilon ψ μ χ s)]

/-- Unitarity of the local gamma factor on $\mathrm{Re}(s) = 1/2$:
$\|\gamma_v(\psi, \mu, \chi, \frac{1}{2} + i t)\| = 1$. -/
theorem norm_nonArchLocalGamma_critical {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {μ : Measure K} (hμ : IsSelfDualAddHaar ψ μ) (χ : PontryaginDual Kˣ) (t : ℝ) :
    ‖nonArchLocalGamma ψ μ χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ = 1 := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hconj_s : starRingEnd ℂ s = 1 - s := by apply Complex.ext <;> simp [s]; norm_num
  have hL_ne : ‖nonArchEulerFactor χ s‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (nonArchEulerFactor_ne_zero_of_re_pos χ (by simp [s]))
  rw [nonArchLocalGamma_def, norm_div, norm_mul, norm_nonArchLocalEpsilon_critical hψ hμ χ t,
    one_mul, ← hconj_s, ← conj_nonArchEulerFactor, Complex.norm_conj, div_self hL_ne]

/-- Uniform vertical-strip bound on all iterated derivatives of `nonArchLocalEpsilon ψ μ χ`. -/
theorem exists_strip_iteratedDeriv_nonArchLocalEpsilon_bound {ψ : AddChar K ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) (μ : Measure K) [μ.IsAddHaarMeasure]
    (χ : PontryaginDual Kˣ) {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖iteratedDeriv k (nonArchLocalEpsilon ψ μ χ) s‖ ≤ C := by
  classical
  by_cases hχ : IsUnramifiedLocalChar χ
  · rw [show nonArchLocalEpsilon ψ μ χ = fun s ↦ ∑ m ∈ ({addCharConductor ψ} : Finset ℤ),
        ((μ.real (𝒪[K] : Set K) : ℂ)⁻¹ * (unramifiedFrobVal χ) ^ (addCharConductor ψ) *
          (Nat.card 𝓀[K] : ℂ) ^ (addCharConductor ψ)) * ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ m from
      funext fun s ↦ by rw [Finset.sum_singleton, nonArchLocalEpsilon_unramified_eq_mul_q_neg μ hχ]]
    exact exists_strip_iteratedDeriv_bound_of_laurent_sum {addCharConductor ψ} _ a b k
  · let coeff : ℂ := (χ (-1) : ℂ) / ((localMulHaar K).real
      (unitFiltration K (charConductorIndex χ) : Set Kˣ) : ℂ)
    obtain ⟨C, hC_nn, hC⟩ := exists_strip_iteratedDeriv_nonArchZetaDivEuler_bound
      (nonArchFourier_mem_localSchwartz hψ μ (ramifiedTestFn_mem_localSchwartz χ)) χ hab k
    refine ⟨‖coeff‖ * C, mul_nonneg (norm_nonneg _) hC_nn, fun s hsa hsb ↦ ?_⟩
    rw [show nonArchLocalEpsilon ψ μ χ = fun s ↦ coeff *
        nonArchZetaDivEuler (nonArchFourier ψ μ (ramifiedTestFn χ)) χ s from
      funext fun s ↦ by simp only [nonArchLocalEpsilon, hχ, ↓reduceIte, coeff]; ring,
      iteratedDeriv_const_mul_field, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC s hsa hsb) (norm_nonneg _)

/-- The local gamma factor $s \mapsto \gamma_v(\psi, \mu, \chi, s)$ is analytic on
$\{s \mid \mathrm{Re}(s) > 0\}$. -/
theorem analyticOnNhd_nonArchLocalGamma_re_pos {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (μ : Measure K) [μ.IsAddHaarMeasure] (χ : PontryaginDual Kˣ) :
    AnalyticOnNhd ℂ (nonArchLocalGamma ψ μ χ) {s : ℂ | 0 < s.re} := by
  have h1 : AnalyticOnNhd ℂ (nonArchLocalEpsilon ψ μ χ) {s : ℂ | 0 < s.re} :=
    ((differentiable_nonArchLocalEpsilon hψ μ χ).differentiableOn.analyticOnNhd isOpen_univ).mono
      (subset_univ _)
  have h3 : AnalyticOnNhd ℂ (fun s ↦ (nonArchEulerFactor χ⁻¹ (1 - s))⁻¹) {s : ℂ | 0 < s.re} :=
    (((differentiable_inv_nonArchEulerFactor χ⁻¹).comp
      ((differentiable_const 1).sub differentiable_id)).differentiableOn.analyticOnNhd
        isOpen_univ).mono (subset_univ _)
  exact (funext fun s ↦ by rw [nonArchLocalGamma_def, div_eq_mul_inv] :
    nonArchLocalGamma ψ μ χ = fun s ↦ (nonArchLocalEpsilon ψ μ χ s * nonArchEulerFactor χ s) *
      (nonArchEulerFactor χ⁻¹ (1 - s))⁻¹) ▸
    (h1.mul (analyticOnNhd_nonArchEulerFactor_re_pos χ)).mul h3

/-- Uniform vertical-strip bound on all iterated derivatives of `nonArchLocalGamma ψ μ χ` on
$0 < a \le \mathrm{Re}(s) \le b$. -/
theorem exists_strip_iteratedDeriv_nonArchLocalGamma_bound {ψ : AddChar K ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) (μ : Measure K) [μ.IsAddHaarMeasure]
    (χ : PontryaginDual Kˣ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖iteratedDeriv k (nonArchLocalGamma ψ μ χ) s‖ ≤ C := by
  have hinv_sub : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖iteratedDeriv j (fun z ↦ (nonArchEulerFactor χ⁻¹ (1 - z))⁻¹) s‖ ≤ C := fun j ↦ by
    obtain ⟨C, hC_nn, hC⟩ := exists_vertical_iteratedDeriv_inv_nonArchEulerFactor_bound χ⁻¹
      (a := 1 - b) (b := 1 - a) (by linarith) j
    refine ⟨C, hC_nn, fun s hsa hsb ↦ ?_⟩
    have h := congrFun (iteratedDeriv_comp_const_sub j
      (fun w ↦ (nonArchEulerFactor χ⁻¹ w)⁻¹) 1) s
    rw [show iteratedDeriv j (fun z ↦ (nonArchEulerFactor χ⁻¹ (1 - z))⁻¹) s =
        (-1 : ℂ) ^ j * iteratedDeriv j (fun w ↦ (nonArchEulerFactor χ⁻¹ w)⁻¹) (1 - s) by
      simpa [smul_eq_mul] using h, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact hC (1 - s) (by simp [Complex.sub_re]; linarith) (by simp [Complex.sub_re]; linarith)
  have hg₁ := fun j ↦ exists_strip_iteratedDeriv_mul_bound
    (U := univ) (fun _ _ _ ↦ mem_univ _)
    ((differentiable_nonArchLocalEpsilon hψ μ χ).differentiableOn.analyticOnNhd isOpen_univ)
    (((differentiable_inv_nonArchEulerFactor χ⁻¹).comp
      ((differentiable_const 1).sub differentiable_id)).differentiableOn.analyticOnNhd isOpen_univ)
    (fun i ↦ exists_strip_iteratedDeriv_nonArchLocalEpsilon_bound hψ μ χ hab i) hinv_sub j
  have hfun : nonArchLocalGamma ψ μ χ = fun z ↦
      (nonArchLocalEpsilon ψ μ χ z * (nonArchEulerFactor χ⁻¹ (1 - z))⁻¹) *
        nonArchEulerFactor χ z :=
    funext fun z ↦ by rw [nonArchLocalGamma_def, div_eq_mul_inv]; ring
  rw [hfun]
  exact exists_strip_iteratedDeriv_mul_bound (U := {z : ℂ | 0 < z.re})
    (fun _ hsa _ ↦ ha.trans_le hsa)
    ((((differentiable_nonArchLocalEpsilon hψ μ χ).mul
      ((differentiable_inv_nonArchEulerFactor χ⁻¹).comp
        ((differentiable_const 1).sub differentiable_id))).differentiableOn.analyticOnNhd
      isOpen_univ).mono (subset_univ _))
    (analyticOnNhd_nonArchEulerFactor_re_pos χ) hg₁
    (fun j ↦ by
      obtain ⟨B, hB_nn, hB⟩ := exists_vertical_iteratedDeriv_nonArchEulerFactor_bound χ ha j
      exact ⟨B, hB_nn, fun s hsa _ ↦ hB s hsa⟩) k
end UnitsMeasureComparison
end AddHaarFourier
end LocalFunctionalEquation

/-! ### Part 4: Concrete Non-Vacuity Instantiation on $\mathbb{Q}_p$ -/

section PadicInstantiation
variable (p : ℕ) [Fact p.Prime]

/-- For the trivial character on $\mathbb{Q}_p$, `nonArchEulerFactor 1 s = (1 - p ^ (-s))⁻¹`. -/
theorem nonArchEulerFactor_padic_one (s : ℂ) :
    nonArchEulerFactor (K := ℚ_[p]) 1 s = (1 - (p : ℂ) ^ (-s))⁻¹ := by
  rw [nonArchEulerFactor_one, localEulerFactor_padic]

/-- On $\mathbb{Q}_p$ for $\mathrm{Re}(s) > 0$,
$Z_p(\mathbf{1}_{\mathcal{O}_{\mathbb{Q}_p}}, 1, s) = (1 - p^{-s})^{-1}$. -/
theorem nonArchZetaIntegral_padic_one [MeasurableSpace ℚ_[p]ˣ] [BorelSpace ℚ_[p]ˣ]
    {s : ℂ} (hs : 0 < s.re) :
    nonArchZetaIntegral ((𝒪[ℚ_[p]] : Set ℚ_[p]).indicator 1) (1 : PontryaginDual ℚ_[p]ˣ) s =
      (1 - (p : ℂ) ^ (-s))⁻¹ := by
  rw [nonArchZetaIntegral_indicator_integer_of_isUnramified isUnramifiedLocalChar_one hs,
    nonArchEulerFactor_padic_one]

/-- On $\mathbb{Q}_p$, `nonArchZetaDivEuler ((𝒪[ℚ_[p]] : Set ℚ_[p]).indicator 1) 1 s = 1`. -/
theorem nonArchZetaDivEuler_padic_one [MeasurableSpace ℚ_[p]ˣ] [BorelSpace ℚ_[p]ˣ] (s : ℂ) :
    nonArchZetaDivEuler ((𝒪[ℚ_[p]] : Set ℚ_[p]).indicator 1) (1 : PontryaginDual ℚ_[p]ˣ) s = 1 :=
  nonArchZetaDivEuler_indicator_integer_of_isUnramified isUnramifiedLocalChar_one s

private lemma padic_mem_integer_iff_norm_le_one (x : ℚ_[p]) : x ∈ 𝒪[ℚ_[p]] ↔ ‖x‖ ≤ 1 := by
  rw [mem_integer_iff_normalizedAbsoluteValue_le_one, ← NNRat.cast_le_one (K := ℝ≥0),
    _root_.Padic.normalizedAbsoluteValue_eq_nnnorm, ← NNReal.coe_le_one, coe_nnNorm]

private lemma padic_exists_p_power_approx (x : ℚ_[p]) :
    ∃ q : ℚ, (∃ (a : ℤ) (k : ℕ), q = (a : ℚ) / (p : ℚ) ^ k) ∧ x - (q : ℚ_[p]) ∈ 𝒪[ℚ_[p]] := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1 := by
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, by simp⟩
    · refine ⟨(-x.valuation).toNat, ?_⟩
      rw [norm_mul, norm_pow, _root_.Padic.norm_p, _root_.Padic.norm_eq_zpow_neg_valuation hx0,
        ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add₀ hp_pos.ne']
      exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) (by omega)
  let y : ℤ_[p] := ⟨(p : ℚ_[p]) ^ k * x, hk⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec k y)
  have hval : (p : ℚ_[p]) ^ k * x - (y.appr k : ℚ_[p]) = (p : ℚ_[p]) ^ k * (z : ℚ_[p]) := by
    have h := congrArg (fun t : ℤ_[p] ↦ (t : ℚ_[p])) hz
    rwa [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_pow,
      PadicInt.coe_natCast] at h
  refine ⟨((y.appr k : ℤ) : ℚ) / (p : ℚ) ^ k, ⟨y.appr k, k, rfl⟩, ?_⟩
  rw [show x - ((((y.appr k : ℤ) : ℚ) / (p : ℚ) ^ k : ℚ) : ℚ_[p]) = (z : ℚ_[p]) from
    mul_left_cancel₀ (pow_ne_zero k hp_ne) (by
      push_cast; rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero k hp_ne), hval]),
    padic_mem_integer_iff_norm_le_one]; exact z.2

private lemma rat_p_power_add {q₁ q₂ : ℚ}
    (h₁ : ∃ (a : ℤ) (k : ℕ), q₁ = (a : ℚ) / (p : ℚ) ^ k)
    (h₂ : ∃ (a : ℤ) (k : ℕ), q₂ = (a : ℚ) / (p : ℚ) ^ k) :
    ∃ (A : ℤ) (K : ℕ), q₁ + q₂ = (A : ℚ) / (p : ℚ) ^ K := by
  rcases h₁ with ⟨a₁, k₁, rfl⟩; rcases h₂ with ⟨a₂, k₂, rfl⟩
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let K := max k₁ k₂; refine ⟨a₁ * (p : ℤ) ^ (K - k₁) + a₂ * (p : ℤ) ^ (K - k₂), K, ?_⟩
  have hpow (a : ℤ) (k : ℕ) (hk : k ≤ K) :
      (a : ℚ) / (p : ℚ) ^ k = ((a : ℚ) * (p : ℚ) ^ (K - k)) / (p : ℚ) ^ K := by
    rw [show (p : ℚ) ^ K = (p : ℚ) ^ k * (p : ℚ) ^ (K - k) by
      rw [← pow_add, Nat.add_sub_cancel' hk], mul_div_mul_right _ _ (pow_ne_zero _ hpq)]
  rw [hpow a₁ k₁ (le_max_left _ _), hpow a₂ k₂ (le_max_right _ _)]; push_cast; ring

private lemma exp_two_pi_I_rat_eq_of_sub_mem {q₁ q₂ : ℚ}
    (h₁ : ∃ (a : ℤ) (k : ℕ), q₁ = (a : ℚ) / (p : ℚ) ^ k)
    (h₂ : ∃ (a : ℤ) (k : ℕ), q₂ = (a : ℚ) / (p : ℚ) ^ k)
    (hsub : ((q₁ - q₂ : ℚ) : ℚ_[p]) ∈ 𝒪[ℚ_[p]]) :
    Complex.exp (2 * Real.pi * Complex.I * (q₁ : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (q₂ : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hneg : ∃ (a : ℤ) (k : ℕ), -q₂ = (a : ℚ) / (p : ℚ) ^ k := by
    rcases h₂ with ⟨a, k, rfl⟩; exact ⟨-a, k, by push_cast; ring⟩
  obtain ⟨A, K, hAK⟩ := rat_p_power_add p h₁ hneg
  rw [← sub_eq_add_neg] at hAK
  have hnorm_le := (padic_mem_integer_iff_norm_le_one p _).mp (hAK ▸ hsub)
  push_cast at hnorm_le
  rw [norm_div, norm_pow, _root_.Padic.norm_p, inv_pow, div_inv_eq_mul] at hnorm_le
  have hdvd : ((p : ℤ) ^ K) ∣ A := by
    have ha_le : ‖(A : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(K : ℤ)) := by
      change ‖(A : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(K : ℤ))
      rw [zpow_neg, zpow_natCast, ← one_div, le_div_iff₀ (pow_pos hp_pos K)]; exact hnorm_le
    have h1 := (PadicInt.norm_le_pow_iff_mem_span_pow (A : ℤ_[p]) K).mp ha_le
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at h1; exact_mod_cast h1
  obtain ⟨m, hmA⟩ := hdvd
  have hm : (A : ℚ) / (p : ℚ) ^ K = (m : ℚ) := by
    rw [hmA]; push_cast; field_simp [pow_ne_zero K hpq]
  have hq : (q₁ : ℝ) = (q₂ : ℝ) + (m : ℝ) := by
    exact_mod_cast (by linarith [hAK.trans hm] : q₁ = q₂ + (m : ℚ))
  rw [hq]; push_cast
  rw [mul_add, Complex.exp_add,
    show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Standard smooth nontrivial unitary additive character on $\mathbb{Q}_p$ of conductor $0$. -/
noncomputable def padicStandardAddChar : AddChar ℚ_[p] ℂ where
  toFun x := Complex.exp (2 * Real.pi * Complex.I *
    ((Classical.choose (padic_exists_p_power_approx p x) : ℚ) : ℝ))
  map_zero_eq_one' := by
    set q0 : ℚ := Classical.choose (padic_exists_p_power_approx p 0)
    obtain ⟨hq, hmem⟩ := Classical.choose_spec (padic_exists_p_power_approx p 0)
    have hq_mem : ((q0 - 0 : ℚ) : ℚ_[p]) ∈ 𝒪[ℚ_[p]] := by
      have h1 : (q0 : ℚ_[p]) ∈ 𝒪[ℚ_[p]] := by simpa [q0] using neg_mem hmem
      simpa using h1
    simpa [q0] using exp_two_pi_I_rat_eq_of_sub_mem p (q₁ := q0) (q₂ := 0) hq ⟨0, 0, by simp⟩ hq_mem
  map_add_eq_mul' x y := by
    set qx : ℚ := Classical.choose (padic_exists_p_power_approx p x)
    set qy : ℚ := Classical.choose (padic_exists_p_power_approx p y)
    set qxy : ℚ := Classical.choose (padic_exists_p_power_approx p (x + y))
    obtain ⟨hqx, hmx⟩ := Classical.choose_spec (padic_exists_p_power_approx p x)
    obtain ⟨hqy, hmy⟩ := Classical.choose_spec (padic_exists_p_power_approx p y)
    obtain ⟨hqxy, hmxy⟩ := Classical.choose_spec (padic_exists_p_power_approx p (x + y))
    have hdiff : ((qxy - (qx + qy) : ℚ) : ℚ_[p]) ∈ 𝒪[ℚ_[p]] :=
      (show ((qxy - (qx + qy) : ℚ) : ℚ_[p]) = (x - (qx : ℚ_[p])) + (y - (qy : ℚ_[p])) -
          ((x + y) - (qxy : ℚ_[p])) by push_cast; ring) ▸ sub_mem (add_mem hmx hmy) hmxy
    rw [exp_two_pi_I_rat_eq_of_sub_mem p hqxy (rat_p_power_add p hqx hqy) hdiff]
    push_cast; rw [mul_add, Complex.exp_add]

private lemma padicStandardAddChar_apply_of_approx {x : ℚ_[p]} {q : ℚ}
    (hq : ∃ (a : ℤ) (k : ℕ), q = (a : ℚ) / (p : ℚ) ^ k) (hmem : x - (q : ℚ_[p]) ∈ 𝒪[ℚ_[p]]) :
    padicStandardAddChar p x = Complex.exp (2 * Real.pi * Complex.I * (q : ℝ)) := by
  set q₀ : ℚ := Classical.choose (padic_exists_p_power_approx p x)
  obtain ⟨hq₀, hm₀⟩ := Classical.choose_spec (padic_exists_p_power_approx p x)
  exact exp_two_pi_I_rat_eq_of_sub_mem p hq₀ hq
    ((show ((q₀ - q : ℚ) : ℚ_[p]) = (x - (q : ℚ_[p])) - (x - (q₀ : ℚ_[p])) by push_cast; ring) ▸
      sub_mem hmem hm₀)

private lemma padicStandardAddChar_inv_p_ne_one : padicStandardAddChar p ((p : ℚ_[p])⁻¹) ≠ 1 := by
  rw [padicStandardAddChar_apply_of_approx p (q := (1 : ℚ) / (p : ℚ) ^ 1) ⟨1, 1, by simp⟩
    (by have : (p : ℚ_[p])⁻¹ - (((1 : ℚ) / (p : ℚ) ^ 1 : ℚ) : ℚ_[p]) = 0 := by push_cast; simp
        rw [this]; exact zero_mem 𝒪[ℚ_[p]])]
  intro heq; obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp heq
  have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have h1 : (((1 : ℚ) / (p : ℚ) ^ 1 : ℚ) : ℂ) = (n : ℂ) :=
    mul_left_cancel₀ hpi (by push_cast at hn ⊢; linear_combination hn)
  have h2 : (1 : ℝ) / (p : ℝ) = (n : ℝ) := by simpa using congrArg Complex.re h1
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hn0 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by rw [← h2]; positivity)
  have hlt1 : (n : ℝ) < 1 := by rw [← h2]; exact (div_lt_one (by linarith)).mpr (by linarith)
  have hn1 : n < 1 := by exact_mod_cast hlt1
  omega

/-- `padicStandardAddChar p` is a smooth nontrivial unitary additive character on $\mathbb{Q}_p$. -/
theorem isSmoothUnitaryAddChar_padicStandardAddChar :
    IsSmoothUnitaryAddChar (padicStandardAddChar p) := by
  have htriv : ∀ x ∈ (𝒪[ℚ_[p]] : Set ℚ_[p]), padicStandardAddChar p x = 1 := fun x hx ↦ by
    rw [padicStandardAddChar_apply_of_approx p (q := 0) ⟨0, 0, by simp⟩ (by simpa using hx)]; simp
  refine ⟨continuous_iff_continuousAt.mpr fun x₀ ↦
      continuousAt_const.congr <| EventuallyEq.symm <| by
        filter_upwards [(Valuation.isOpen_integer.vadd x₀).mem_nhds ⟨0, zero_mem 𝒪[ℚ_[p]], by simp⟩]
          with x hx
        rcases hx with ⟨u, hu, rfl⟩
        dsimp only; rw [vadd_eq_add, AddChar.map_add_eq_mul, htriv u hu, mul_one],
    fun x ↦ ?_, (p : ℚ_[p])⁻¹, padicStandardAddChar_inv_p_ne_one p⟩
  set q : ℚ := Classical.choose (padic_exists_p_power_approx p x)
  change ‖Complex.exp (2 * Real.pi * Complex.I * (q : ℝ))‖ = 1
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (q : ℝ) =
    (((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- The conductor of `padicStandardAddChar p` is $0$. -/
theorem addCharConductor_padicStandardAddChar : addCharConductor (padicStandardAddChar p) = 0 := by
  refine addCharConductor_eq_of_spec (isSmoothUnitaryAddChar_padicStandardAddChar p) (fun x hx ↦ by
      rw [valuationBall_zero] at hx
      rw [padicStandardAddChar_apply_of_approx p (q := 0) ⟨0, 0, by simp⟩ (by simpa using hx)]
      simp)
    ⟨(p : ℚ_[p])⁻¹, ?_, padicStandardAddChar_inv_p_ne_one p⟩
  rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, zero_sub, neg_neg, zpow_one,
    _root_.Padic.natCard_residueField p, ← NNRat.cast_le (K := ℝ≥0),
    _root_.Padic.normalizedAbsoluteValue_eq_nnnorm, nnNorm_inv, NNRat.cast_natCast,
    show ‖(p : ℚ_[p])‖₊ = (p : ℝ≥0)⁻¹ from NNReal.eq (by simp), inv_inv]

/-- `localAddHaar ℚ_[p]` is self-dual with respect to `padicStandardAddChar p`. -/
theorem isSelfDualAddHaar_padicStandardAddChar_localAddHaar
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] :
    IsSelfDualAddHaar (padicStandardAddChar p) (localAddHaar ℚ_[p]) := by
  have hsd := isSelfDualAddHaar_selfDualAddHaar (isSmoothUnitaryAddChar_padicStandardAddChar p)
  rwa [show selfDualAddHaar (padicStandardAddChar p) = localAddHaar ℚ_[p] by
    rw [selfDualAddHaar, addCharConductor_padicStandardAddChar, zpow_zero, Real.sqrt_one,
      Real.toNNReal_one, ENNReal.coe_one, one_smul]] at hsd

/-- On $\mathbb{Q}_p$ with `padicStandardAddChar p`, `localAddHaar ℚ_[p]`, and $\chi = 1$,
the local epsilon factor equals $1$ identically. -/
theorem nonArchLocalEpsilon_padic_one [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    [MeasurableSpace ℚ_[p]ˣ] [BorelSpace ℚ_[p]ˣ] (s : ℂ) :
    nonArchLocalEpsilon (padicStandardAddChar p) (localAddHaar ℚ_[p])
      (1 : PontryaginDual ℚ_[p]ˣ) s = 1 := by
  rw [nonArchLocalEpsilon_of_isUnramified_of_isSelfDual
      (isSmoothUnitaryAddChar_padicStandardAddChar p)
      (isSelfDualAddHaar_padicStandardAddChar_localAddHaar p) isUnramifiedLocalChar_one,
    addCharConductor_padicStandardAddChar, zpow_zero, Int.cast_zero, zero_mul,
    Complex.cpow_zero, mul_one]

/-- Concrete critical-line unitarity on $\mathbb{Q}_p$:
$\|\gamma_p(\psi_p, \mu_{\mathbb{Q}_p}, \chi, \frac{1}{2} + i t)\| = 1$. -/
theorem norm_nonArchLocalGamma_padic_critical [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    [MeasurableSpace ℚ_[p]ˣ] [BorelSpace ℚ_[p]ˣ] (χ : PontryaginDual ℚ_[p]ˣ) (t : ℝ) :
    ‖nonArchLocalGamma (padicStandardAddChar p) (localAddHaar ℚ_[p]) χ
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ = 1 :=
  norm_nonArchLocalGamma_critical (isSmoothUnitaryAddChar_padicStandardAddChar p)
    (isSelfDualAddHaar_padicStandardAddChar_localAddHaar p) χ t
end PadicInstantiation

end IdelicZeta
