module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P1.NonArchimedeanKernel

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Algebra.Support

/-!
# Non-Archimedean Connes Principal Value and Character Change

This module defines Connes' principal value $C_\alpha(\cdot; \mu)$ on $C_c^\infty(K)$ for any
non-Archimedean local field $K$, proves finite-dimensionality of fixed-level subspaces, establishes
the additive-character change formula and unit-dilation invariance, proves the additive-to-
multiplicative Haar measure comparison on $K^\times$, and proves agreement of $C_\alpha$ with the
ordinary multiplicative integral on $\ker(\delta_0) \subset C_c^\infty(K)$.

## Main declarations

* `HeckeAnalytic.nonarchConnesPV`, `HeckeAnalytic.nonarchConnesPVLinearMap`,
  `HeckeAnalytic.finiteDimensional_levelSubspace`: Connes' principal value on $C_c^\infty(K)$
  and finite-dimensionality of fixed-level LF-subspaces.
* `HeckeAnalytic.nonarchConnesPV_addCharMul`, `HeckeAnalytic.nonarchConnesPV_addCharMul_unit`:
  additive character change formula and unit-dilation invariance on $C_c^\infty(K)$.
* `HeckeAnalytic.nonarchConnesPV_indicator_valuationBall`: exact evaluation on valuation balls.
* `HeckeAnalytic.integral_units_eq_addHaar_div_abs`,
  `HeckeAnalytic.nonarchConnesPV_eq_integral_units_of_apply_zero`:
  additive-to-multiplicative Haar comparison and agreement on $\ker(\delta_0)$.
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise Real

namespace HeckeAnalytic

/-! ### Connes' Principal Value, Measure Comparison, Weil's Principal Value, and Character Change -/

section ConnesWeilNonArchimedean

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ]

/-- Non-Archimedean Connes principal value: for any smooth nontrivial unitary additive character
$\alpha$ on $K$, any multiplicative Haar measure $\mu$ on $K^\times$, and any
$f \in \mathcal{S}(K) = C_c^\infty(K)$,
$$C_\alpha(f; \mu) := -\mu^{\mathrm{real}}(\mathcal{O}_K^\times)
  \int_K J_K(x)\,(\mathcal{F}_\alpha f)(x)\,d\nu_\alpha(x).$$ -/
noncomputable def nonarchConnesPV {α : AddChar K ℂ} (hα : TauCeti.IsSmoothUnitaryAddChar α)
    (μ : Measure Kˣ) (f : K → ℂ) : ℂ :=
  -(μ.real (TauCeti.unitFiltration K 0 : Set Kˣ) : ℂ) *
    ∫ x, (nonarchJ K x : ℂ) * localFourier1D α (selfDualAddHaar hα) f x ∂(selfDualAddHaar hα)

/-- Definitional formula for `nonarchConnesPV`. -/
theorem nonarchConnesPV_def {α : AddChar K ℂ} (hα : TauCeti.IsSmoothUnitaryAddChar α)
    (μ : Measure Kˣ) (f : K → ℂ) :
    nonarchConnesPV hα μ f =
      -(μ.real (TauCeti.unitFiltration K 0 : Set Kˣ) : ℂ) *
        ∫ x, (nonarchJ K x : ℂ) * localFourier1D α (selfDualAddHaar hα) f x
          ∂(selfDualAddHaar hα) :=
  rfl

/-- Additivity of `nonarchConnesPV` on `TauCeti.localSchwartz K`. -/
theorem nonarchConnesPV_add {α : AddChar K ℂ} (hα : TauCeti.IsSmoothUnitaryAddChar α)
    (μ : Measure Kˣ) {f g : K → ℂ} (hf : f ∈ TauCeti.localSchwartz K)
    (hg : g ∈ TauCeti.localSchwartz K) :
    nonarchConnesPV hα μ (f + g) = nonarchConnesPV hα μ f + nonarchConnesPV hα μ g := by
  rw [nonarchConnesPV_def, nonarchConnesPV_def, nonarchConnesPV_def,
    localFourier1D_add hα _ hf hg]
  have hint_f := integrable_nonarchJ_mul_localSchwartz (selfDualAddHaar hα)
    (localFourier1D_mem_localSchwartz hα hf)
  have hint_g := integrable_nonarchJ_mul_localSchwartz (selfDualAddHaar hα)
    (localFourier1D_mem_localSchwartz hα hg)
  have hcongr :
      ∫ x, (nonarchJ K x : ℂ) *
          (localFourier1D α (selfDualAddHaar hα) f + localFourier1D α (selfDualAddHaar hα) g) x
          ∂(selfDualAddHaar hα) =
        ∫ x, (nonarchJ K x : ℂ) * localFourier1D α (selfDualAddHaar hα) f x
          ∂(selfDualAddHaar hα) +
        ∫ x, (nonarchJ K x : ℂ) * localFourier1D α (selfDualAddHaar hα) g x
          ∂(selfDualAddHaar hα) := by
    simpa only [Pi.add_apply, mul_add] using integral_add hint_f hint_g
  rw [hcongr, mul_add]

/-- $\mathbb{C}$-scalar homogeneity of `nonarchConnesPV`. -/
theorem nonarchConnesPV_smul {α : AddChar K ℂ} (hα : TauCeti.IsSmoothUnitaryAddChar α)
    (μ : Measure Kˣ) (c : ℂ) (f : K → ℂ) :
    nonarchConnesPV hα μ (c • f) = c * nonarchConnesPV hα μ f := by
  rw [nonarchConnesPV_def, nonarchConnesPV_def, localFourier1D_smul]
  have hcongr :
      ∫ x, (nonarchJ K x : ℂ) * (c • localFourier1D α (selfDualAddHaar hα) f) x
          ∂(selfDualAddHaar hα) =
        c * ∫ x, (nonarchJ K x : ℂ) * localFourier1D α (selfDualAddHaar hα) f x
          ∂(selfDualAddHaar hα) := by
    rw [← integral_const_mul]
    congr 1; ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hcongr]; ring

/-- `nonarchConnesPV` packaged as a $\mathbb{C}$-linear functional on `TauCeti.localSchwartz K`. -/
noncomputable def nonarchConnesPVLinearMap {α : AddChar K ℂ}
    (hα : TauCeti.IsSmoothUnitaryAddChar α) (μ : Measure Kˣ) :
    TauCeti.localSchwartz K →ₗ[ℂ] ℂ where
  toFun f := nonarchConnesPV hα μ f.1
  map_add' f g := nonarchConnesPV_add hα μ f.2 g.2
  map_smul' c f := nonarchConnesPV_smul hα μ c f.1

@[simp]
theorem nonarchConnesPVLinearMap_apply {α : AddChar K ℂ}
    (hα : TauCeti.IsSmoothUnitaryAddChar α) (μ : Measure Kˣ) (f : TauCeti.localSchwartz K) :
    nonarchConnesPVLinearMap hα μ f = nonarchConnesPV hα μ f.1 :=
  rfl

omit [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ] in
/-- Finite-dimensionality of fixed-level Schwartz--Bruhat subspaces: for any integers $m, n$, the
subspace of $f \in C_c^\infty(K)$ supported in $B_K(m)$ and invariant under translation by $B_K(n)$
is finite-dimensional over $\mathbb{C}$, so every $\mathbb{C}$-linear functional on $C_c^\infty(K)$
is automatically continuous on every LF-defining step. -/
theorem finiteDimensional_levelSubspace (m n : ℤ) :
    FiniteDimensional ℂ
      ({ carrier := {f : K → ℂ | (∀ x, x ∉ TauCeti.valuationBall K m → f x = 0) ∧
            (∀ x, ∀ u ∈ TauCeti.valuationBall K n, f (x + u) = f x)}
         zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
         add_mem' := fun {f g} hf hg ↦ ⟨fun x hx ↦ by simp [hf.1 x hx, hg.1 x hx],
           fun x u hu ↦ by simp [hf.2 x u hu, hg.2 x u hu]⟩
         smul_mem' := fun c {f} hf ↦ ⟨fun x hx ↦ by simp [hf.1 x hx],
           fun x u hu ↦ by simp [hf.2 x u hu]⟩ } : Submodule ℂ (K → ℂ)) := by
  classical
  let e : (Fin 1 → K) ≃ₜ K := Homeomorph.funUnique (Fin 1) K
  have hcomp : IsCompact (e ⁻¹' TauCeti.valuationBall K m) :=
    e.isCompact_preimage.mpr (isCompact_valuationBall_aux m)
  obtain ⟨s₁, -, -, hcov₁⟩ := TauCeti.exists_coset_representatives_localLatticeBox hcomp n
  set V : Submodule ℂ (K → ℂ) :=
    { carrier := {f : K → ℂ | (∀ x, x ∉ TauCeti.valuationBall K m → f x = 0) ∧
        (∀ x, ∀ u ∈ TauCeti.valuationBall K n, f (x + u) = f x)}
      zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
      add_mem' := fun {f g} hf hg ↦ ⟨fun x hx ↦ by simp [hf.1 x hx, hg.1 x hx],
        fun x u hu ↦ by simp [hf.2 x u hu, hg.2 x u hu]⟩
      smul_mem' := fun c {f} hf ↦ ⟨fun x hx ↦ by simp [hf.1 x hx],
        fun x u hu ↦ by simp [hf.2 x u hu]⟩ }
  let eval : V →ₗ[ℂ] (s₁ → ℂ) :=
    { toFun := fun f a ↦ f.1 (e a.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective eval := by
    intro f g hfg
    apply Subtype.ext; ext x
    by_cases hxm : x ∈ TauCeti.valuationBall K m
    · have hx_pre : e.symm x ∈ e ⁻¹' TauCeti.valuationBall K m := by
        simpa [e] using hxm
      rcases hcov₁ (e.symm x) hx_pre with ⟨a₁, ha₁, u₁, hu₁, hEq⟩
      have h0 : e a₁ + e u₁ = x := by
        have := congrFun hEq 0
        simpa [e] using this
      have hu_mem : e u₁ ∈ TauCeti.valuationBall K n :=
        TauCeti.mem_localLatticeBox_iff.mp hu₁ 0
      rw [← h0, f.2.2 (e a₁) (e u₁) hu_mem, g.2.2 (e a₁) (e u₁) hu_mem]
      exact congrFun hfg ⟨a₁, ha₁⟩
    · rw [f.2.1 x hxm, g.2.1 x hxm]
  exact FiniteDimensional.of_injective eval hinj

/-- Change of additive character on $\mathcal{S}(K)$: if $\alpha'(x) = \alpha(a x)$ for
$a \in K^\times$, then for every $f \in C_c^\infty(K)$ and every multiplicative Haar measure
$\mu$ on $K^\times$,
$$C_{\alpha'}(f; \mu) =
  f(0)\,\mu^{\mathrm{real}}(\mathcal{O}_K^\times)\,\frac{\log \lvert a \rvert_K}{\log q_K}
  + C_\alpha(f; \mu).$$ -/
theorem nonarchConnesPV_addCharMul {α : AddChar K ℂ} (hα : TauCeti.IsSmoothUnitaryAddChar α)
    (μ : Measure Kˣ) (a : Kˣ) {f : K → ℂ} (hf : f ∈ TauCeti.localSchwartz K) :
    nonarchConnesPV (isSmoothUnitaryAddChar_addCharMul hα a) μ f =
      f 0 * (μ.real (TauCeti.unitFiltration K 0 : Set Kˣ) : ℂ) *
        ((Real.log (TauCeti.normalizedAbsoluteValue K (a : K) : ℝ) /
          Real.log (Nat.card 𝓀[K] : ℝ) : ℝ) : ℂ) +
      nonarchConnesPV hα μ f := by
  set hα' := isSmoothUnitaryAddChar_addCharMul hα a
  set ν := selfDualAddHaar hα
  set ν' := selfDualAddHaar hα'
  set c_a : ℝ := (TauCeti.normalizedAbsoluteValue K (a : K) : ℝ)
  have hca_pos : 0 < c_a := by
    dsimp only [c_a]
    rw [TauCeti.normalizedAbsoluteValue_coe, NNRat.cast_zpow, NNRat.cast_natCast]
    exact zpow_pos (Nat.cast_pos.mpr Nat.card_pos) _
  have hstep1 :
      ∫ x, (nonarchJ K x : ℂ) * localFourier1D (addCharMul α (a : K)) ν' f x ∂ν' =
        ((c_a : ℝ) : ℂ) *
          ∫ x, (nonarchJ K x : ℂ) * localFourier1D α ν f ((a : K) * x) ∂ν := by
    have hcongr (x : K) :
        (nonarchJ K x : ℂ) * localFourier1D (addCharMul α (a : K)) ν' f x =
          ((Real.sqrt c_a : ℝ) : ℂ) *
            ((nonarchJ K x : ℂ) * localFourier1D α ν f ((a : K) * x)) := by
      rw [localFourier1D_addCharMul_selfDual hα a f x]; ring
    simp_rw [hcongr]
    rw [show ν' = ENNReal.ofReal (Real.sqrt c_a) • ν from selfDualAddHaar_addCharMul hα a,
      integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Complex.real_smul,
      integral_const_mul, ← mul_assoc]
    congr 1
    exact_mod_cast Real.mul_self_sqrt hca_pos.le
  have hmap : ν.map (fun x : K ↦ (a : K) * x) = ENNReal.ofReal c_a⁻¹ • ν := by
    ext S hS
    have hmeas : Measurable (fun x : K ↦ (a : K) * x) :=
      (continuous_const.mul continuous_id).measurable
    rw [Measure.map_apply hmeas hS, smul_apply, smul_eq_mul]
    have hpre : (fun x : K ↦ (a : K) * x) ⁻¹' S = ((a⁻¹ : Kˣ) : K) • S := by
      ext x; simp only [mem_preimage, mem_smul_set, smul_eq_mul]
      exact ⟨fun hx ↦ ⟨(a : K) * x, hx, by simp⟩,
        by rintro ⟨y, hy, rfl⟩; simpa [← mul_assoc] using hy⟩
    rw [hpre, TauCeti.addHaar_smul_units ν a⁻¹ S]
    congr 1
    have hinv : (TauCeti.normalizedAbsoluteValue K (a⁻¹ : Kˣ) : ℝ) = c_a⁻¹ := by
      dsimp only [c_a]; rw [Units.val_inv_eq_inv_val, map_inv₀, NNRat.cast_inv]
    rw [← hinv]
    change (((TauCeti.normalizedAbsoluteValue K (a⁻¹ : Kˣ) : ℚ≥0) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal ((TauCeti.normalizedAbsoluteValue K (a⁻¹ : Kˣ) : ℚ≥0) : ℝ)
    rw [ENNReal.ofReal_eq_coe_nnreal (NNRat.cast_nonneg _)]
    congr 1
  let hequiv : Homeomorph K K := Homeomorph.mulLeft₀ (a : K) a.ne_zero
  have hstep2 :
      ((c_a : ℝ) : ℂ) * ∫ x, (nonarchJ K x : ℂ) * localFourier1D α ν f ((a : K) * x) ∂ν =
        ∫ y, (nonarchJ K (((a⁻¹ : Kˣ) : K) * y) : ℂ) * localFourier1D α ν f y ∂ν := by
    have hchg := integral_map_equiv (μ := ν) hequiv.toMeasurableEquiv
      (fun y ↦ (nonarchJ K (((a⁻¹ : Kˣ) : K) * y) : ℂ) * localFourier1D α ν f y)
    have hleft :
        ∫ y, (nonarchJ K (((a⁻¹ : Kˣ) : K) * y) : ℂ) * localFourier1D α ν f y
          ∂(ν.map hequiv) =
        ((c_a⁻¹ : ℝ) : ℂ) *
          ∫ y, (nonarchJ K (((a⁻¹ : Kˣ) : K) * y) : ℂ) * localFourier1D α ν f y ∂ν := by
      rw [show (hequiv : K → K) = fun x ↦ (a : K) * x from rfl, hmap, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hca_pos.le), Complex.real_smul]
    have hright :
        ∫ x, (nonarchJ K (((a⁻¹ : Kˣ) : K) * hequiv x) : ℂ) *
            localFourier1D α ν f (hequiv x) ∂ν =
          ∫ x, (nonarchJ K x : ℂ) * localFourier1D α ν f ((a : K) * x) ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [hequiv]
    rw [Homeomorph.toMeasurableEquiv_coe] at hchg
    rw [hleft, hright] at hchg
    calc ((c_a : ℝ) : ℂ) * ∫ x, (nonarchJ K x : ℂ) * localFourier1D α ν f ((a : K) * x) ∂ν
      _ = ((c_a : ℝ) : ℂ) * (((c_a⁻¹ : ℝ) : ℂ) *
            ∫ y, (nonarchJ K (((a⁻¹ : Kˣ) : K) * y) : ℂ) * localFourier1D α ν f y ∂ν) := by
            rw [hchg]
      _ = ∫ y, (nonarchJ K (((a⁻¹ : Kˣ) : K) * y) : ℂ) * localFourier1D α ν f y ∂ν := by
            rw [← mul_assoc]
            have h1 : ((c_a : ℝ) : ℂ) * ((c_a⁻¹ : ℝ) : ℂ) = 1 := by
              exact_mod_cast mul_inv_cancel₀ hca_pos.ne'
            rw [h1, one_mul]
  have hae_split :
      (fun y : K ↦ (nonarchJ K (((a⁻¹ : Kˣ) : K) * y) : ℂ) * localFourier1D α ν f y) =ᵐ[ν]
      (fun y : K ↦ (-(nonarchJ K (a : K) : ℂ)) * localFourier1D α ν f y +
        (nonarchJ K y : ℂ) * localFourier1D α ν f y) := by
    have hzero : ν ({0} : Set K) = 0 :=
      TauCeti.addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField ν 0
    have hne : ∀ᵐ y ∂ν, y ≠ 0 := by rw [ae_iff]; simpa using hzero
    filter_upwards [hne] with y hy
    rw [nonarchJ_mul_units a⁻¹ hy]
    have hinvJ : nonarchJ K ((a⁻¹ : Kˣ) : K) = -nonarchJ K (a : K) := by
      rw [nonarchJ_coe_units, nonarchJ_coe_units, map_inv, toAdd_inv, Int.cast_neg, neg_neg]
    rw [hinvJ]; push_cast; ring
  have hFf := localFourier1D_mem_localSchwartz hα hf
  have hint1 : Integrable (fun y ↦ (-(nonarchJ K (a : K) : ℂ)) * localFourier1D α ν f y) ν :=
    (TauCeti.localSchwartz_integrable ν hFf).const_mul _
  have hint2 : Integrable (fun y ↦ (nonarchJ K y : ℂ) * localFourier1D α ν f y) ν :=
    integrable_nonarchJ_mul_localSchwartz ν hFf
  rw [nonarchConnesPV_def, nonarchConnesPV_def, hstep1, hstep2, integral_congr_ae hae_split,
    integral_add hint1 hint2, integral_const_mul, integral_localFourier1D_eq_apply_zero hα hf,
    nonarchJ_eq_log_div a.ne_zero]
  push_cast
  ring

/-- Invariance under unit dilation: pre-composing $\alpha$ with multiplication by
$u \in \mathcal{O}_K^\times$ ($\lvert u \rvert_K = 1$) leaves Connes' principal value
$C_\alpha(f; \mu)$ unchanged. -/
theorem nonarchConnesPV_addCharMul_unit {α : AddChar K ℂ} (hα : TauCeti.IsSmoothUnitaryAddChar α)
    (μ : Measure Kˣ) {u : Kˣ} (hu : (TauCeti.normalizedAbsoluteValue K (u : K) : ℝ) = 1)
    {f : K → ℂ} (hf : f ∈ TauCeti.localSchwartz K) :
    nonarchConnesPV (isSmoothUnitaryAddChar_addCharMul hα u) μ f = nonarchConnesPV hα μ f := by
  rw [nonarchConnesPV_addCharMul hα μ u hf, hu, Real.log_one, zero_div]
  simp

/-- Evaluation of $C_\alpha(\mathbf{1}_{B_K(m)}; \mu)$ on any valuation ball $B_K(m)$:
$$C_\alpha(\mathbf{1}_{B_K(m)}; \mu) =
  \mu^{\mathrm{real}}(\mathcal{O}_K^\times)\left(c(\alpha) - m + \frac{1}{q_K - 1}\right).$$ -/
theorem nonarchConnesPV_indicator_valuationBall {α : AddChar K ℂ}
    (hα : TauCeti.IsSmoothUnitaryAddChar α) (μ : Measure Kˣ) (m : ℤ) :
    nonarchConnesPV hα μ ((TauCeti.valuationBall K m).indicator fun _ ↦ (1 : ℂ)) =
      (μ.real (TauCeti.unitFiltration K 0 : Set Kˣ) : ℂ) *
        ((((addCharConductor hα - m : ℤ) : ℝ) + ((Nat.card 𝓀[K] : ℝ) - 1)⁻¹ : ℝ) : ℂ) := by
  set ν := selfDualAddHaar hα
  set c := addCharConductor hα
  have hq : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hft :
      localFourier1D α ν ((TauCeti.valuationBall K m).indicator fun _ ↦ (1 : ℂ)) =
        fun x ↦ (ν.real (TauCeti.valuationBall K m) : ℂ) *
          (TauCeti.valuationBall K (c - m)).indicator (fun _ ↦ (1 : ℂ)) x := by
    ext x
    have h := localFourier1D_coset_indicator hα ν m 0 x
    simpa [c] using h
  rw [nonarchConnesPV_def, hft]
  have hcongr (x : K) :
      (nonarchJ K x : ℂ) *
        ((ν.real (TauCeti.valuationBall K m) : ℂ) *
          (TauCeti.valuationBall K (c - m)).indicator (fun _ ↦ (1 : ℂ)) x) =
      (ν.real (TauCeti.valuationBall K m) : ℂ) *
        (TauCeti.valuationBall K (c - m)).indicator (fun z ↦ (nonarchJ K z : ℂ)) x := by
    by_cases hx : x ∈ TauCeti.valuationBall K (c - m)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, mul_zero]
  simp_rw [hcongr]
  rw [integral_const_mul, integral_indicator (isOpen_valuationBall_aux (c - m)).measurableSet,
    show ∫ x in TauCeti.valuationBall K (c - m), (nonarchJ K x : ℂ) ∂ν =
      ((∫ x in TauCeti.valuationBall K (c - m), nonarchJ K x ∂ν : ℝ) : ℂ) from
      integral_ofReal,
    selfDualAddHaar_real_valuationBall hα m,
    show ν = ENNReal.ofReal (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c)) • TauCeti.localAddHaar K from
      selfDualAddHaar_def hα,
    Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul,
    setIntegral_nonarchJ_valuationBall (c - m)]
  have hsq : Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) =
      (Nat.card 𝓀[K] : ℝ) ^ c := Real.mul_self_sqrt (zpow_nonneg hq.le c)
  have hcancel :
      (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * (Nat.card 𝓀[K] : ℝ) ^ (-m : ℤ)) *
        (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * (Nat.card 𝓀[K] : ℝ) ^ (-(c - m) : ℤ)) = 1 := by
    calc (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * (Nat.card 𝓀[K] : ℝ) ^ (-m : ℤ)) *
          (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * (Nat.card 𝓀[K] : ℝ) ^ (-(c - m) : ℤ))
      _ = (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c)) *
            ((Nat.card 𝓀[K] : ℝ) ^ (-m : ℤ) * (Nat.card 𝓀[K] : ℝ) ^ (-(c - m) : ℤ)) := by ring
      _ = (Nat.card 𝓀[K] : ℝ) ^ c * (Nat.card 𝓀[K] : ℝ) ^ (-c : ℤ) := by
            rw [hsq, ← zpow_add₀ hq.ne', show -m + -(c - m) = -c by ring]
      _ = 1 := by rw [← zpow_add₀ hq.ne', add_neg_cancel, zpow_zero]
  rw [neg_mul, ← mul_neg]
  congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_neg]
  congr 1
  calc -((Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * (Nat.card 𝓀[K] : ℝ) ^ (-m)) *
          (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) *
            -((Nat.card 𝓀[K] : ℝ) ^ (-(c - m)) *
              ((c - m : ℤ) + ((Nat.card 𝓀[K] : ℝ) - 1)⁻¹))))
    _ = ((Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * (Nat.card 𝓀[K] : ℝ) ^ (-m)) *
          (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * (Nat.card 𝓀[K] : ℝ) ^ (-(c - m)))) *
          ((c - m : ℤ) + ((Nat.card 𝓀[K] : ℝ) - 1)⁻¹) := by ring
    _ = ((c - m : ℤ) + ((Nat.card 𝓀[K] : ℝ) - 1)⁻¹) := by rw [hcancel, one_mul]

omit [MeasurableSpace Kˣ] in
/-- Exact character-weighted integral of $J_K$ on $B_K(c - n)$ for $v_K(a) < n$:
$$\int_{B_K(c - n)} J_K(x)\,\alpha(a x)\,d\mu_K(x) =
  -q_K^{-(c - v_K(a))}\,\frac{q_K}{q_K - 1}.$$ -/
private theorem setIntegral_nonarchJ_mul_addChar_valuationBall {α : AddChar K ℂ}
    (hα : TauCeti.IsSmoothUnitaryAddChar α) {a : K} (ha : a ≠ 0) {n : ℤ}
    (hgt : (TauCeti.normalizedValuation K (Units.mk0 a ha)).toAdd < n) :
    ∫ x in TauCeti.valuationBall K (addCharConductor hα - n),
        (nonarchJ K x : ℂ) * α (a * x) ∂(TauCeti.localAddHaar K) =
      -((Nat.card 𝓀[K] : ℝ) ^ (-(addCharConductor hα -
            (TauCeti.normalizedValuation K (Units.mk0 a ha)).toAdd)) *
          ((Nat.card 𝓀[K] : ℝ) / ((Nat.card 𝓀[K] : ℝ) - 1)) : ℝ) := by
  set c := addCharConductor hα
  set v := (TauCeti.normalizedValuation K (Units.mk0 a ha)).toAdd
  set ua : Kˣ := Units.mk0 a ha
  set μ₀ := TauCeti.localAddHaar K
  have hq : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hqm1 : (Nat.card 𝓀[K] : ℝ) - 1 ≠ 0 := by linarith
  have hα_int_ball (m : ℤ) :
      ∫ x in TauCeti.valuationBall K m, α (a * x) ∂μ₀ =
        if c - v ≤ m then ((Nat.card 𝓀[K] : ℝ) ^ (-m) : ℝ) else 0 := by
    have h := setIntegral_valuationBall_addChar hα μ₀ m a
    have hcomm : (fun x : K ↦ α (a * x)) = fun x : K ↦ α (x * a) := by
      ext x; rw [mul_comm]
    rw [hcomm, h]
    have ha_mem : a ∈ TauCeti.valuationBall K (c - m) ↔ c - v ≤ m := by
      rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le]
      have ha_abs : TauCeti.normalizedAbsoluteValue K a = (Nat.card 𝓀[K] : ℚ≥0) ^ (-v) := by
        simpa [ua, v] using TauCeti.normalizedAbsoluteValue_coe ua
      have hq' : (1 : ℚ≥0) < Nat.card 𝓀[K] := by
        exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
      rw [ha_abs, zpow_le_zpow_iff_right₀ hq']
      omega
    by_cases hm : c - v ≤ m
    · rw [ite_eq_left_iff.mpr fun h' ↦ (h' hm).elim, Set.indicator_of_mem (ha_mem.mpr hm),
        Measure.real, TauCeti.localAddHaar_valuationBall, toReal_zpow_natCard]
    · rw [ite_eq_right_iff.mpr fun h' ↦ (hm h').elim, Set.indicator_of_notMem (mt ha_mem.mp hm),
        Complex.ofReal_zero]
  -- For any valuation sphere `S_K(m)`, compute `∫_{S_K(m)} J_K(x) α(a x) dμ₀`.
  have hα_int_sphere (m : ℤ) :
      ∫ x in TauCeti.valuationSphere K m, α (a * x) ∂μ₀ =
        (if c - v ≤ m then ((Nat.card 𝓀[K] : ℝ) ^ (-m) : ℝ) else 0) -
        (if c - v ≤ m + 1 then ((Nat.card 𝓀[K] : ℝ) ^ (-(m + 1)) : ℝ) else 0) := by
    have hsub : TauCeti.valuationBall K (m + 1) ⊆ TauCeti.valuationBall K m := by
      intro x hx
      rcases hx with rfl | h
      · exact TauCeti.zero_mem_valuationBall m
      · exact Or.inr ((WithZero.exp_le_exp.mpr (by omega)).trans h)
    have hsplit : TauCeti.valuationBall K m =
        TauCeti.valuationSphere K m ∪ TauCeti.valuationBall K (m + 1) := by
      rw [TauCeti.valuationSphere_eq_sdiff, sdiff_union_of_subset hsub]
    have hdisj : Disjoint (TauCeti.valuationSphere K m) (TauCeti.valuationBall K (m + 1)) := by
      rw [TauCeti.valuationSphere_eq_sdiff]; exact disjoint_sdiff_self_left
    have hint_m : IntegrableOn (fun x ↦ α (a * x)) (TauCeti.valuationBall K m) μ₀ :=
      (hα.1.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact
        (isCompact_valuationBall_aux m)
    have hint_s : IntegrableOn (fun x ↦ α (a * x)) (TauCeti.valuationSphere K m) μ₀ :=
      hint_m.mono_set (by rw [TauCeti.valuationSphere_eq_sdiff]; exact sdiff_subset)
    have hint_m1 : IntegrableOn (fun x ↦ α (a * x)) (TauCeti.valuationBall K (m + 1)) μ₀ :=
      hint_m.mono_set hsub
    have hadd := setIntegral_union hdisj (isOpen_valuationBall_aux (m + 1)).measurableSet
      hint_s hint_m1
    rw [← hsplit, hα_int_ball m, hα_int_ball (m + 1)] at hadd
    linear_combination hadd.symm
  -- Split `B_K(c - n)` into `B_K(c - v)` plus the finite disjoint union of spheres
  -- `S_K(c - n + k)` for `0 ≤ k < (n - v).toNat`.
  set N : ℕ := (n - v).toNat
  have hN : (N : ℤ) = n - v := Int.toNat_of_nonneg (by omega)
  have hsub_cv : TauCeti.valuationBall K (c - v) ⊆ TauCeti.valuationBall K (c - n) := by
    intro x hx
    rcases hx with rfl | h
    · exact TauCeti.zero_mem_valuationBall _
    · exact Or.inr ((WithZero.exp_le_exp.mpr (by omega)).trans h)
  have hdiff_eq :
      TauCeti.valuationBall K (c - n) \ TauCeti.valuationBall K (c - v) =
        ⋃ k ∈ Finset.range N, TauCeti.valuationSphere K (c - n + k) := by
    ext x
    simp only [Set.mem_sdiff, TauCeti.mem_valuationBall_iff, mem_iUnion, Finset.mem_range,
      TauCeti.mem_valuationSphere_iff, exists_prop]
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · simp only [hx0, false_or]
      set vx := (TauCeti.normalizedValuation K (Units.mk0 x hx0)).toAdd
      have h2 := TauCeti.normalizedValuationWithZero_coe (Units.mk0 x hx0)
      rw [Units.val_mk0] at h2
      have hnv : TauCeti.normalizedValuationWithZero K x = WithZero.exp vx := by
        rw [h2, ← ofAdd_toAdd (TauCeti.normalizedValuation K (Units.mk0 x hx0)),
          ← WithZero.exp_eq_coe_ofAdd]
      rw [hnv, WithZero.exp_le_exp, WithZero.exp_le_exp]
      simp_rw [WithZero.exp_inj]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(vx - (c - n)).toNat, by omega, by omega⟩
      · rintro ⟨k, hk, hEq⟩
        omega
  have hint_full : IntegrableOn (fun x ↦ (nonarchJ K x : ℂ) * α (a * x))
      (TauCeti.valuationBall K (c - n)) μ₀ := by
    have hJ : IntegrableOn (fun x : K ↦ (nonarchJ K x : ℂ))
        (TauCeti.valuationBall K (c - n)) μ₀ :=
      Complex.ofRealCLM.integrable_comp (integrableOn_nonarchJ_valuationBall μ₀ (c - n))
    have hmul : IntegrableOn (fun x ↦ α (a * x) * (nonarchJ K x : ℂ))
        (TauCeti.valuationBall K (c - n)) μ₀ :=
      hJ.bdd_mul ((hα.1.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [hα.2.1 (a * x)])
    exact hmul.congr (ae_of_all _ fun x ↦ mul_comm _ _)
  have hdisj_top :
      Disjoint (TauCeti.valuationBall K (c - n) \ TauCeti.valuationBall K (c - v))
        (TauCeti.valuationBall K (c - v)) := disjoint_sdiff_self_left
  have hunion_top :
      TauCeti.valuationBall K (c - n) =
        (TauCeti.valuationBall K (c - n) \ TauCeti.valuationBall K (c - v)) ∪
          TauCeti.valuationBall K (c - v) := (sdiff_union_of_subset hsub_cv).symm
  rw [hunion_top,
    setIntegral_union hdisj_top (isOpen_valuationBall_aux (c - v)).measurableSet
      (hint_full.mono_set sdiff_subset) (hint_full.mono_set hsub_cv)]
  -- Part 1: On `B_K(c - v)`, `α(a * x) = 1`.
  have hpart_ball :
      ∫ x in TauCeti.valuationBall K (c - v), (nonarchJ K x : ℂ) * α (a * x) ∂μ₀ =
        -((Nat.card 𝓀[K] : ℝ) ^ (-(c - v)) *
          ((c - v : ℝ) + ((Nat.card 𝓀[K] : ℝ) - 1)⁻¹) : ℝ) := by
    have hcongr : ∀ x ∈ TauCeti.valuationBall K (c - v),
        (nonarchJ K x : ℂ) * α (a * x) = (nonarchJ K x : ℂ) := by
      intro x hx
      have hax : a * x ∈ TauCeti.valuationBall K c :=
        (mul_mem_valuationBall_iff ua c x).mpr hx
      rw [apply_eq_one_of_mem_valuationBall_conductor hα hax, mul_one]
    rw [setIntegral_congr_fun (isOpen_valuationBall_aux (c - v)).measurableSet hcongr,
      show ∫ x in TauCeti.valuationBall K (c - v), (nonarchJ K x : ℂ) ∂μ₀ =
        ((∫ x in TauCeti.valuationBall K (c - v), nonarchJ K x ∂μ₀ : ℝ) : ℂ) from integral_ofReal,
      setIntegral_nonarchJ_valuationBall (c - v)]
    push_cast; ring
  -- Part 2: Finite sum over spheres `S_K(c - n + k)`, `k ∈ range N`.
  have hdisj_spheres : PairwiseDisjoint (Finset.range N : Set ℕ)
      (fun k : ℕ ↦ TauCeti.valuationSphere K (c - n + k)) := by
    intro k₁ _ k₂ _ hk
    refine disjoint_left.mpr fun x h1 h2 ↦ hk ?_
    have hEq := WithZero.exp_injective (h1.symm.trans h2)
    omega
  have hpart_diff :
      ∫ x in TauCeti.valuationBall K (c - n) \ TauCeti.valuationBall K (c - v),
          (nonarchJ K x : ℂ) * α (a * x) ∂μ₀ =
        ((c - v - 1 : ℤ) : ℂ) * ((Nat.card 𝓀[K] : ℝ) ^ (-(c - v)) : ℝ) := by
    rw [hdiff_eq,
      integral_biUnion_finset (Finset.range N)
        (fun k _ ↦ (isOpen_valuationSphere_aux (K := K) (c - n + k)).measurableSet)
        hdisj_spheres (fun k hk ↦ hint_full.mono_set (by
          intro x hx; exact (hdiff_eq ▸ mem_biUnion hk hx).1))]
    have hterm (k : ℕ) (hk : k ∈ Finset.range N) :
        ∫ x in TauCeti.valuationSphere K (c - n + k), (nonarchJ K x : ℂ) * α (a * x) ∂μ₀ =
          if k = N - 1 then
            ((c - v - 1 : ℤ) : ℂ) * ((Nat.card 𝓀[K] : ℝ) ^ (-(c - v)) : ℝ)
          else 0 := by
      have hk_lt : k < N := Finset.mem_range.mp hk
      rw [setIntegral_congr_fun (isOpen_valuationSphere_aux (K := K) (c - n + k)).measurableSet
            (fun x hx ↦ by rw [nonarchJ_eq_of_mem_valuationSphere hx]),
        integral_const_mul, hα_int_sphere (c - n + k)]
      have h1 : ¬ (c - v ≤ c - n + (k : ℤ)) := by omega
      rw [ite_eq_right_iff.mpr fun h' ↦ (h1 h').elim]
      by_cases hlast : k = N - 1
      · have h2 : c - v ≤ c - n + (k : ℤ) + 1 := by omega
        have heq1 : c - n + (k : ℤ) = c - v - 1 := by omega
        rw [ite_eq_left_iff.mpr fun h' ↦ (h' hlast).elim,
          ite_eq_left_iff.mpr fun h' ↦ (h' h2).elim, heq1, sub_add_cancel]
        push_cast; ring
      · have h2 : ¬ (c - v ≤ c - n + (k : ℤ) + 1) := by omega
        rw [ite_eq_right_iff.mpr fun h' ↦ (hlast h').elim,
          ite_eq_right_iff.mpr fun h' ↦ (h2 h').elim, Complex.ofReal_zero, sub_self, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range N) (N - 1),
      ite_eq_left_iff.mpr fun h' ↦ (h' (Finset.mem_range.mpr (by omega))).elim]
  rw [hpart_diff, hpart_ball]
  have hreal :
      (((c - v - 1 : ℤ) : ℝ) * (Nat.card 𝓀[K] : ℝ) ^ (-(c - v))) +
        -((Nat.card 𝓀[K] : ℝ) ^ (-(c - v)) *
          ((c - v : ℝ) + ((Nat.card 𝓀[K] : ℝ) - 1)⁻¹)) =
      -((Nat.card 𝓀[K] : ℝ) ^ (-(c - v)) *
          ((Nat.card 𝓀[K] : ℝ) / ((Nat.card 𝓀[K] : ℝ) - 1))) := by
    push_cast
    field_simp [hqm1]
    ring
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_add,
    ← Complex.ofReal_neg]
  exact congrArg Complex.ofReal hreal

omit [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ] in
/-- Ultrametric constancy: on any coset $a + B_K(n)$ not containing $0$, the normalized absolute
value $\lvert x \rvert_K$ is identically equal to $\lvert a \rvert_K$. -/
private lemma normalizedAbsoluteValue_eq_of_mem_coset_not_zero {n : ℤ} {a x : K}
    (h0 : (0 : K) ∉ a +ᵥ TauCeti.valuationBall K n)
    (hx : x ∈ a +ᵥ TauCeti.valuationBall K n) :
    TauCeti.normalizedAbsoluteValue K x = TauCeti.normalizedAbsoluteValue K a := by
  have ha0 : a ≠ 0 := by rintro rfl; exact h0 ⟨0, TauCeti.zero_mem_valuationBall n, by simp⟩
  set ua : Kˣ := Units.mk0 a ha0
  have hlt_abs : (Nat.card 𝓀[K] : ℚ≥0) ^ (-n) < TauCeti.normalizedAbsoluteValue K a := by
    by_contra hle; push Not at hle
    exact h0 ⟨-a, (TauCeti.valuationBallAddSubgroup K n).neg_mem
      (TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le.mpr hle), by simp⟩
  have hq' : (1 : ℚ≥0) < Nat.card 𝓀[K] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hval_lt : (TauCeti.normalizedValuation K ua).toAdd < n := by
    have ha_abs := TauCeti.normalizedAbsoluteValue_coe ua
    rw [Units.val_mk0] at ha_abs
    rw [ha_abs, zpow_lt_zpow_iff_right₀ hq'] at hlt_abs
    omega
  rcases hx with ⟨t, ht, rfl⟩
  have ht1 : ((ua⁻¹ : Kˣ) : K) * t ∈ TauCeti.valuationBall K 1 := by
    rw [mul_mem_valuationBall_iff ua⁻¹ 1 t, map_inv, toAdd_inv, sub_neg_eq_add]
    rcases ht with rfl | h
    · exact TauCeti.zero_mem_valuationBall _
    · exact Or.inr ((WithZero.exp_le_exp.mpr (by omega)).trans h)
  have ht0 : ((ua⁻¹ : Kˣ) : K) * t ∈ TauCeti.valuationBall K 0 := by
    rcases ht1 with h0' | h
    · exact h0' ▸ TauCeti.zero_mem_valuationBall 0
    · exact Or.inr ((WithZero.exp_le_exp.mpr (by omega)).trans h)
  have h1_b0 : (1 : K) + ((ua⁻¹ : Kˣ) : K) * t ∈ TauCeti.valuationBall K 0 := by
    have h1_mem : (1 : K) ∈ TauCeti.valuationBall K 0 := by
      rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le]
      simp
    exact (TauCeti.valuationBallAddSubgroup K 0).add_mem h1_mem ht0
  have hunit : TauCeti.normalizedAbsoluteValue K (1 + ((ua⁻¹ : Kˣ) : K) * t) = 1 := by
    have h1_le : TauCeti.normalizedAbsoluteValue K (1 + ((ua⁻¹ : Kˣ) : K) * t) ≤ 1 := by
      simpa using TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le.mp h1_b0
    refine le_antisymm h1_le ?_
    by_contra hlt1; push Not at hlt1
    have h1z_b1 : 1 + ((ua⁻¹ : Kˣ) : K) * t ∈ TauCeti.valuationBall K 1 := by
      rcases eq_or_ne (1 + ((ua⁻¹ : Kˣ) : K) * t) 0 with h0' | hne'
      · exact h0' ▸ TauCeti.zero_mem_valuationBall 1
      · rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le]
        set uw := Units.mk0 (1 + ((ua⁻¹ : Kˣ) : K) * t) hne'
        have hw_abs := TauCeti.normalizedAbsoluteValue_coe uw
        rw [Units.val_mk0] at hw_abs
        rw [hw_abs] at hlt1 ⊢
        have hw_pos : 0 < (TauCeti.normalizedValuation K uw).toAdd := by
          have h0pow : (Nat.card 𝓀[K] : ℚ≥0) ^ (-(TauCeti.normalizedValuation K uw).toAdd) <
              (Nat.card 𝓀[K] : ℚ≥0) ^ (0 : ℤ) := by simpa using hlt1
          have := (zpow_lt_zpow_iff_right₀ hq').mp h0pow
          omega
        exact (zpow_le_zpow_iff_right₀ hq').mpr (by omega)
    have h1_b1 : (1 : K) ∈ TauCeti.valuationBall K 1 := by
      have hsub := (TauCeti.valuationBallAddSubgroup K 1).sub_mem h1z_b1 ht1
      rw [add_sub_cancel_right] at hsub
      exact hsub
    have h1_le_inv := TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le.mp h1_b1
    rw [map_one, zpow_neg_one] at h1_le_inv
    exact not_lt_of_ge h1_le_inv (inv_lt_one_of_one_lt₀ hq')
  have hfact : a +ᵥ t = a * (1 + ((ua⁻¹ : Kˣ) : K) * t) := by
    rw [vadd_eq_add, mul_add, mul_one, ← mul_assoc,
      show a * ((ua⁻¹ : Kˣ) : K) = 1 from by simpa [ua] using Units.mul_inv ua, one_mul]
  change TauCeti.normalizedAbsoluteValue K (a +ᵥ t) = _
  rw [hfact, map_mul, hunit, mul_one]

/-- Additive-to-multiplicative Haar measure comparison on $K^\times$: for any multiplicative Haar
measure $\mu$ on $K^\times$ and any $g \in C_c^\infty(K)$ with $g(0) = 0$,
$$\int_{K^\times} g(u)\,d\mu(u) =
  \mu^{\mathrm{real}}(\mathcal{O}_K^\times)\,\frac{q_K}{q_K - 1}
  \int_K \frac{g(x)}{\lvert x \rvert_K}\,d\mu_K(x).$$ -/
theorem integral_units_eq_addHaar_div_abs [BorelSpace Kˣ] (μ : Measure Kˣ) [μ.IsHaarMeasure]
    {g : K → ℂ} (hg : g ∈ TauCeti.localSchwartz K) (hg0 : g 0 = 0) :
    ∫ u : Kˣ, g (u : K) ∂μ =
      (μ.real (TauCeti.unitFiltration K 0 : Set Kˣ) : ℂ) *
        (((Nat.card 𝓀[K] : ℝ) / ((Nat.card 𝓀[K] : ℝ) - 1) : ℝ) : ℂ) *
        ∫ x : K, g x / ((TauCeti.normalizedAbsoluteValue K x : ℝ) : ℂ)
          ∂(TauCeti.localAddHaar K) := by
  have hq : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq0 : (Nat.card 𝓀[K] : ℝ) ≠ 0 := (zero_lt_one.trans hq).ne'
  have hqm1 : (Nat.card 𝓀[K] : ℝ) - 1 ≠ 0 := by linarith
  have hμ_eq : μ = μ (TauCeti.unitFiltration K 0 : Set Kˣ) • TauCeti.localMulHaar K := by
    have huniq := haarMeasure_unique μ (TauCeti.unitFiltrationZeroPositiveCompacts K)
    simpa [TauCeti.localMulHaar_def] using huniq
  rw [hμ_eq, integral_smul_measure, Complex.real_smul, Measure.real, smul_apply, smul_eq_mul,
    TauCeti.localMulHaar_unitFiltration_zero_raw, mul_one]
  simp only [mul_assoc]
  congr 1
  obtain ⟨n, s, hdisj, hg_eq⟩ := exists_coset_sum_localSchwartz_1D hg
  have hga_zero_of_mem : ∀ a ∈ s, (0 : K) ∈ a +ᵥ TauCeti.valuationBall K n → g a = 0 := by
    intro a ha h0
    have heval := congrFun hg_eq 0
    rw [hg0, Finset.sum_apply, Finset.sum_eq_single a] at heval
    · rw [Pi.smul_apply, Set.indicator_of_mem h0, smul_eq_mul, mul_one] at heval
      exact heval.symm
    · intro b hb hba
      rw [Pi.smul_apply,
        Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj a ha b hb hba.symm) h0), smul_zero]
    · intro ha'; exact (ha' ha).elim
  have hcoset_measure (a : K) (h0 : (0 : K) ∉ a +ᵥ TauCeti.valuationBall K n) :
      (TauCeti.localMulHaar K).real {u : Kˣ | (u : K) ∈ a +ᵥ TauCeti.valuationBall K n} =
        ((Nat.card 𝓀[K] : ℝ) / ((Nat.card 𝓀[K] : ℝ) - 1)) *
          ((TauCeti.localAddHaar K).real (a +ᵥ TauCeti.valuationBall K n) /
            (TauCeti.normalizedAbsoluteValue K a : ℝ)) := by
    have ha0 : a ≠ 0 := by
      rintro rfl; exact h0 ⟨0, TauCeti.zero_mem_valuationBall n, by simp⟩
    set ua : Kˣ := Units.mk0 a ha0
    have hshift_sub :
        (ua⁻¹ • {u : Kˣ | (u : K) ∈ a +ᵥ TauCeti.valuationBall K n}) ⊆
          (TauCeti.unitFiltration K 0 : Set Kˣ) := by
      rintro w ⟨u, hu, rfl⟩
      rw [SetLike.mem_coe, TauCeti.mem_unitFiltration_zero,
        ← TauCeti.normalizedAbsoluteValue_eq_one_iff]
      have hu_abs := normalizedAbsoluteValue_eq_of_mem_coset_not_zero h0 hu
      change TauCeti.normalizedAbsoluteValue K (((ua⁻¹ : Kˣ) : K) * (u : K)) = 1
      have ha_abs_ne : TauCeti.normalizedAbsoluteValue K a ≠ 0 := by
        have h := TauCeti.normalizedAbsoluteValue_coe ua
        rw [Units.val_mk0] at h
        rw [h]
        exact zpow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      rw [map_mul, hu_abs, Units.val_inv_eq_inv_val, map_inv₀, show (ua : K) = a from rfl,
        inv_mul_cancel₀ ha_abs_ne]
    set E : Set Kˣ := {u : Kˣ | (u : K) ∈ a +ᵥ TauCeti.valuationBall K n}
    have hcomp := TauCeti.localAddHaar_image_eq_mul_localMulHaar hshift_sub
    rw [measure_smul] at hcomp
    have himg : Units.val '' (ua⁻¹ • E) = ((ua⁻¹ : Kˣ) : K) • (a +ᵥ TauCeti.valuationBall K n) := by
      ext x; simp only [mem_image, mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨(u : K), hu, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have hy0 : y ≠ 0 := fun h ↦ h0 (h ▸ hy)
        exact ⟨ua⁻¹ * Units.mk0 y hy0, ⟨Units.mk0 y hy0, by simpa [E] using hy, rfl⟩, by simp⟩
    rw [himg, TauCeti.addHaar_smul_units (TauCeti.localAddHaar K) ua⁻¹] at hcomp
    have hcomp_real := congrArg ENNReal.toReal hcomp
    have hq_inv_le : (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K]).le)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hq_inv_le ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast] at hcomp_real
    have hinv_coe :
        (((TauCeti.normalizedAbsoluteValue K (ua⁻¹ : Kˣ) : ℚ≥0) : ℝ≥0∞)).toReal =
        (TauCeti.normalizedAbsoluteValue K a : ℝ)⁻¹ := by
      have h1 : (((TauCeti.normalizedAbsoluteValue K (ua⁻¹ : Kˣ) : ℚ≥0) : ℝ≥0) : ℝ≥0∞).toReal =
          (((TauCeti.normalizedAbsoluteValue K (ua⁻¹ : Kˣ) : ℚ≥0) : ℝ≥0) : ℝ) :=
        ENNReal.coe_toReal _
      change (((TauCeti.normalizedAbsoluteValue K (ua⁻¹ : Kˣ) : ℚ≥0) : ℝ≥0) : ℝ≥0∞).toReal = _
      rw [h1, Units.val_inv_eq_inv_val, map_inv₀]
      change ((TauCeti.normalizedAbsoluteValue K a)⁻¹ : ℚ≥0) =
        ((TauCeti.normalizedAbsoluteValue K a : ℚ≥0) : ℝ)⁻¹
      rw [NNRat.cast_inv]
    rw [hinv_coe] at hcomp_real
    have h1q : 1 - (Nat.card 𝓀[K] : ℝ)⁻¹ = ((Nat.card 𝓀[K] : ℝ) - 1) / (Nat.card 𝓀[K] : ℝ) := by
      field_simp [hq0]
    rw [h1q] at hcomp_real
    change (TauCeti.localMulHaar K).real E = _
    rw [Measure.real, Measure.real]
    have hdiv_eq :
        ((TauCeti.normalizedAbsoluteValue K a : ℝ)⁻¹ *
          (TauCeti.localAddHaar K (a +ᵥ TauCeti.valuationBall K n)).toReal) =
        (((Nat.card 𝓀[K] : ℝ) - 1) / (Nat.card 𝓀[K] : ℝ)) *
          (TauCeti.localMulHaar K E).toReal := hcomp_real
    field_simp [hq0, hqm1] at hdiv_eq ⊢
    linarith
  have hterm_mem (a : K) :
      g a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ)) ∈
        TauCeti.localSchwartz K :=
    (TauCeti.localSchwartz K).smul_mem (g a)
      (TauCeti.localSchwartz_indicator_isCompact_isOpen
        ((isCompact_valuationBall_aux n).vadd a) ((isOpen_valuationBall_aux n).vadd a) 1)
  have hterm_int_mul (a : K) (ha : a ∈ s) :
      Integrable (fun u : Kˣ ↦
        (g a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ))) (u : K))
        (TauCeti.localMulHaar K) := by
    by_cases h0 : (0 : K) ∈ a +ᵥ TauCeti.valuationBall K n
    · rw [hga_zero_of_mem a ha h0]; simp
    · have hcont : Continuous (fun u : Kˣ ↦
          (g a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ))) (u : K)) :=
        (hterm_mem a).1.continuous.comp Units.continuous_val
      have hsupp : HasCompactSupport (fun u : Kˣ ↦
          (g a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ))) (u : K)) := by
        have hcomp_K : IsCompact (a +ᵥ TauCeti.valuationBall K n) :=
          (isCompact_valuationBall_aux n).vadd a
        have hcomp_pre : IsCompact ((Units.val : Kˣ → K) ⁻¹' (a +ᵥ TauCeti.valuationBall K n)) := by
          have hemb := IsOpenUnits.isOpenEmbedding_unitsVal (M := K)
          refine hemb.isInducing.isCompact_preimage' hcomp_K ?_
          intro x hx
          have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
          exact ⟨Units.mk0 x hx0, Units.val_mk0 hx0⟩
        refine HasCompactSupport.of_support_subset_isCompact hcomp_pre ?_
        intro u hu
        simp only [Function.mem_support, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero,
          not_or] at hu
        by_contra hnu
        have hnu' : (u : K) ∉ a +ᵥ TauCeti.valuationBall K n := hnu
        exact hu.2 (Set.indicator_of_notMem hnu' _)
      exact hcont.integrable_of_hasCompactSupport hsupp
  have hterm_int_add (a : K) (ha : a ∈ s) :
      Integrable (fun x : K ↦
        (g a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ))) x /
          ((TauCeti.normalizedAbsoluteValue K x : ℝ) : ℂ)) (TauCeti.localAddHaar K) := by
    by_cases h0 : (0 : K) ∈ a +ᵥ TauCeti.valuationBall K n
    · rw [hga_zero_of_mem a ha h0]; simp
    · have hfun_eq :
          (fun x : K ↦ (g a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ))) x /
              ((TauCeti.normalizedAbsoluteValue K x : ℝ) : ℂ)) =
            (a +ᵥ TauCeti.valuationBall K n).indicator
              (fun _ ↦ g a / ((TauCeti.normalizedAbsoluteValue K a : ℝ) : ℂ)) := by
        ext x
        by_cases hx : x ∈ a +ᵥ TauCeti.valuationBall K n
        · rw [Pi.smul_apply, Set.indicator_of_mem hx, Set.indicator_of_mem hx, smul_eq_mul,
            mul_one, normalizedAbsoluteValue_eq_of_mem_coset_not_zero h0 hx]
        · rw [Pi.smul_apply, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero,
            zero_div]
      rw [hfun_eq, integrable_indicator_iff ((isOpen_valuationBall_aux n).vadd a).measurableSet]
      exact integrableOn_const (hs := ((isCompact_valuationBall_aux n).vadd a).measure_lt_top.ne)
  conv_lhs => rw [hg_eq]
  conv_rhs => rw [hg_eq]
  simp_rw [Finset.sum_apply, Finset.sum_div]
  rw [integral_finsetSum s hterm_int_mul, integral_finsetSum s hterm_int_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  by_cases h0 : (0 : K) ∈ a +ᵥ TauCeti.valuationBall K n
  · rw [hga_zero_of_mem a ha h0]; simp
  · have hlhs :
        ∫ u : Kˣ, (g a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ))) (u : K)
            ∂(TauCeti.localMulHaar K) =
          g a * ((TauCeti.localMulHaar K).real
            {u : Kˣ | (u : K) ∈ a +ᵥ TauCeti.valuationBall K n} : ℂ) := by
      have hind :
          (fun u : Kˣ ↦
              (g a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ))) (u : K)) =
            {u : Kˣ | (u : K) ∈ a +ᵥ TauCeti.valuationBall K n}.indicator (fun _ ↦ g a) := by
        ext u
        by_cases hu : (u : K) ∈ a +ᵥ TauCeti.valuationBall K n
        · have hu' : u ∈ {u : Kˣ | (u : K) ∈ a +ᵥ TauCeti.valuationBall K n} := hu
          rw [Pi.smul_apply, Set.indicator_of_mem hu, Set.indicator_of_mem hu', smul_eq_mul,
            mul_one]
        · have hu' : u ∉ {u : Kˣ | (u : K) ∈ a +ᵥ TauCeti.valuationBall K n} := hu
          rw [Pi.smul_apply, Set.indicator_of_notMem hu, Set.indicator_of_notMem hu', smul_zero]
      have hopen_u : IsOpen {u : Kˣ | (u : K) ∈ a +ᵥ TauCeti.valuationBall K n} :=
        ((isOpen_valuationBall_aux n).vadd a).preimage Units.continuous_val
      rw [hind, integral_indicator_const _ hopen_u.measurableSet, Complex.real_smul, mul_comm]
    have hrhs :
        ∫ x : K, (g a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ))) x /
            ((TauCeti.normalizedAbsoluteValue K x : ℝ) : ℂ) ∂(TauCeti.localAddHaar K) =
          g a * (((TauCeti.localAddHaar K).real (a +ᵥ TauCeti.valuationBall K n) /
            (TauCeti.normalizedAbsoluteValue K a : ℝ) : ℝ) : ℂ) := by
      have hind :
          (fun x : K ↦ (g a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ))) x /
              ((TauCeti.normalizedAbsoluteValue K x : ℝ) : ℂ)) =
            (a +ᵥ TauCeti.valuationBall K n).indicator
              (fun _ ↦ g a / ((TauCeti.normalizedAbsoluteValue K a : ℝ) : ℂ)) := by
        ext x
        by_cases hx : x ∈ a +ᵥ TauCeti.valuationBall K n
        · rw [Pi.smul_apply, Set.indicator_of_mem hx, Set.indicator_of_mem hx, smul_eq_mul,
            mul_one, normalizedAbsoluteValue_eq_of_mem_coset_not_zero h0 hx]
        · rw [Pi.smul_apply, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero,
            zero_div]
      rw [hind, integral_indicator_const _ ((isOpen_valuationBall_aux n).vadd a).measurableSet,
        Complex.real_smul]
      push_cast; ring
    rw [hlhs, hrhs, hcoset_measure a h0]
    push_cast; ring

/-- Agreement of Connes' principal value with the ordinary multiplicative integral on
$\ker(\delta_0) \subset \mathcal{S}(K)$: for any $g \in C_c^\infty(K)$ with $g(0) = 0$,
$$C_\alpha(g; \mu) = \int_{K^\times} g(u)\,d\mu(u).$$ -/
theorem nonarchConnesPV_eq_integral_units_of_apply_zero [BorelSpace Kˣ] {α : AddChar K ℂ}
    (hα : TauCeti.IsSmoothUnitaryAddChar α) (μ : Measure Kˣ) [μ.IsHaarMeasure]
    {g : K → ℂ} (hg : g ∈ TauCeti.localSchwartz K) (hg0 : g 0 = 0) :
    nonarchConnesPV hα μ g = ∫ u : Kˣ, g (u : K) ∂μ := by
  have hq : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq0 : (Nat.card 𝓀[K] : ℝ) ≠ 0 := (zero_lt_one.trans hq).ne'
  rw [integral_units_eq_addHaar_div_abs μ hg hg0]
  obtain ⟨n, s, hdisj, hg_eq⟩ := exists_coset_sum_localSchwartz_1D hg
  have hga_zero_of_mem : ∀ a ∈ s, (0 : K) ∈ a +ᵥ TauCeti.valuationBall K n → g a = 0 := by
    intro a ha h0
    have heval := congrFun hg_eq 0
    rw [hg0, Finset.sum_apply, Finset.sum_eq_single a] at heval
    · rw [Pi.smul_apply, Set.indicator_of_mem h0, smul_eq_mul, mul_one] at heval
      exact heval.symm
    · intro b hb hba
      rw [Pi.smul_apply,
        Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj a ha b hb hba.symm) h0), smul_zero]
    · intro ha'; exact (ha' ha).elim
  have hterm_mem (coeff : K → ℂ) (a : K) :
      coeff a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ)) ∈
        TauCeti.localSchwartz K :=
    (TauCeti.localSchwartz K).smul_mem (coeff a)
      (TauCeti.localSchwartz_indicator_isCompact_isOpen
        ((isCompact_valuationBall_aux n).vadd a) ((isOpen_valuationBall_aux n).vadd a) 1)
  have hPV_sum_gen (coeff : K → ℂ) (t : Finset K) :
      nonarchConnesPV hα μ
          (∑ a ∈ t, coeff a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ))) =
        ∑ a ∈ t, coeff a * nonarchConnesPV hα μ
          ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ)) := by
    classical
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, nonarchConnesPV_def]
      simp [localFourier1D_def]
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat,
        nonarchConnesPV_add hα μ (hterm_mem coeff a) (sum_mem fun b _ ↦ hterm_mem coeff b),
        nonarchConnesPV_smul, ih, Finset.sum_insert hat]
  have hPV_sum :
      nonarchConnesPV hα μ g =
        ∑ a ∈ s, g a * nonarchConnesPV hα μ
          ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ)) := by
    conv_lhs => rw [hg_eq]
    exact hPV_sum_gen g s
  have hPV_coset (a : K) (h0 : (0 : K) ∉ a +ᵥ TauCeti.valuationBall K n) :
      nonarchConnesPV hα μ ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ)) =
        (μ.real (TauCeti.unitFiltration K 0 : Set Kˣ) : ℂ) *
          (((Nat.card 𝓀[K] : ℝ) / ((Nat.card 𝓀[K] : ℝ) - 1) : ℝ) : ℂ) *
          (((Nat.card 𝓀[K] : ℝ) ^ (-n) / (TauCeti.normalizedAbsoluteValue K a : ℝ) : ℝ) : ℂ) := by
    have ha0 : a ≠ 0 := by rintro rfl; exact h0 ⟨0, TauCeti.zero_mem_valuationBall n, by simp⟩
    set ua : Kˣ := Units.mk0 a ha0
    set c := addCharConductor hα
    set ν := selfDualAddHaar hα
    have hgt : (TauCeti.normalizedValuation K ua).toAdd < n := by
      have hq' : (1 : ℚ≥0) < Nat.card 𝓀[K] := by
        exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
      have hlt_abs : (Nat.card 𝓀[K] : ℚ≥0) ^ (-n) < TauCeti.normalizedAbsoluteValue K a := by
        by_contra hle; push Not at hle
        exact h0 ⟨-a, (TauCeti.valuationBallAddSubgroup K n).neg_mem
          (TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le.mpr hle), by simp⟩
      have ha_abs := TauCeti.normalizedAbsoluteValue_coe ua
      rw [Units.val_mk0] at ha_abs
      rw [ha_abs, zpow_lt_zpow_iff_right₀ hq'] at hlt_abs
      omega
    rw [nonarchConnesPV_def]
    have hcongr (x : K) :
        (nonarchJ K x : ℂ) *
          localFourier1D α ν ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ)) x =
        (ν.real (TauCeti.valuationBall K n) : ℂ) *
          (TauCeti.valuationBall K (c - n)).indicator
            (fun z ↦ (nonarchJ K z : ℂ) * α (a * z)) x := by
      rw [localFourier1D_coset_indicator hα ν n a x]
      by_cases hx : x ∈ TauCeti.valuationBall K (c - n)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, mul_zero, mul_zero]
    rw [show (fun x : K ↦ (nonarchJ K x : ℂ) *
          localFourier1D α ν ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ)) x) =
        fun x : K ↦ (ν.real (TauCeti.valuationBall K n) : ℂ) *
          (TauCeti.valuationBall K (c - n)).indicator
            (fun z ↦ (nonarchJ K z : ℂ) * α (a * z)) x from
        funext hcongr,
      integral_const_mul, integral_indicator (isOpen_valuationBall_aux (c - n)).measurableSet,
      selfDualAddHaar_def, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Complex.real_smul,
      setIntegral_nonarchJ_mul_addChar_valuationBall hα ha0 hgt,
      selfDualAddHaar_real_valuationBall hα n]
    have hsq : Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) =
        (Nat.card 𝓀[K] : ℝ) ^ c := Real.mul_self_sqrt (zpow_nonneg (zero_lt_one.trans hq).le c)
    have ha_abs : (TauCeti.normalizedAbsoluteValue K a : ℝ) =
        (Nat.card 𝓀[K] : ℝ) ^ (-(TauCeti.normalizedValuation K ua).toAdd) := by
      have h := TauCeti.normalizedAbsoluteValue_coe ua
      rw [Units.val_mk0] at h; rw [h, NNRat.cast_zpow, NNRat.cast_natCast]
    rw [ha_abs]
    have hpow :
        (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * (Nat.card 𝓀[K] : ℝ) ^ (-n)) *
          (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) *
            (Nat.card 𝓀[K] : ℝ) ^ (-(c - (TauCeti.normalizedValuation K ua).toAdd))) =
          (Nat.card 𝓀[K] : ℝ) ^ (-n) /
            (Nat.card 𝓀[K] : ℝ) ^ (-(TauCeti.normalizedValuation K ua).toAdd) := by
      calc (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * (Nat.card 𝓀[K] : ℝ) ^ (-n)) *
            (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) *
              (Nat.card 𝓀[K] : ℝ) ^ (-(c - (TauCeti.normalizedValuation K ua).toAdd)))
        _ = (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c)) *
              ((Nat.card 𝓀[K] : ℝ) ^ (-n) *
                (Nat.card 𝓀[K] : ℝ) ^ (-(c - (TauCeti.normalizedValuation K ua).toAdd))) := by ring
        _ = (Nat.card 𝓀[K] : ℝ) ^ (-n) *
              ((Nat.card 𝓀[K] : ℝ) ^ c *
                (Nat.card 𝓀[K] : ℝ) ^ (-(c - (TauCeti.normalizedValuation K ua).toAdd))) := by
              rw [hsq]; ring
        _ = (Nat.card 𝓀[K] : ℝ) ^ (-n) *
              (Nat.card 𝓀[K] : ℝ) ^ ((TauCeti.normalizedValuation K ua).toAdd) := by
              rw [← zpow_add₀ hq0, show c + -(c - (TauCeti.normalizedValuation K ua).toAdd) =
                (TauCeti.normalizedValuation K ua).toAdd by ring]
        _ = (Nat.card 𝓀[K] : ℝ) ^ (-n) /
              (Nat.card 𝓀[K] : ℝ) ^ (-(TauCeti.normalizedValuation K ua).toAdd) := by
              rw [div_eq_mul_inv, ← zpow_neg, neg_neg]
    push_cast
    have hpow_c :
        ((Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * (Nat.card 𝓀[K] : ℝ) ^ (-n)) *
          (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) *
            (Nat.card 𝓀[K] : ℝ) ^ (-(c - (TauCeti.normalizedValuation K ua).toAdd))) : ℂ) =
        ((Nat.card 𝓀[K] : ℝ) ^ (-n) /
          (Nat.card 𝓀[K] : ℝ) ^ (-(TauCeti.normalizedValuation K ua).toAdd) : ℂ) := by
      exact_mod_cast hpow
    calc -(μ.real (TauCeti.unitFiltration K 0 : Set Kˣ) : ℂ) *
          ((Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * (Nat.card 𝓀[K] : ℝ) ^ (-n)) *
            ((Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) : ℂ) *
              -((Nat.card 𝓀[K] : ℝ) ^ (-(c - (TauCeti.normalizedValuation K ua).toAdd)) *
                ((Nat.card 𝓀[K] : ℝ) / ((Nat.card 𝓀[K] : ℝ) - 1)))))
      _ = (μ.real (TauCeti.unitFiltration K 0 : Set Kˣ) : ℂ) *
            ((Nat.card 𝓀[K] : ℝ) / ((Nat.card 𝓀[K] : ℝ) - 1)) *
            ((Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * (Nat.card 𝓀[K] : ℝ) ^ (-n)) *
              (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) *
                (Nat.card 𝓀[K] : ℝ) ^ (-(c - (TauCeti.normalizedValuation K ua).toAdd)))) := by ring
      _ = (μ.real (TauCeti.unitFiltration K 0 : Set Kˣ) : ℂ) *
            ((Nat.card 𝓀[K] : ℝ) / ((Nat.card 𝓀[K] : ℝ) - 1)) *
            ((Nat.card 𝓀[K] : ℝ) ^ (-n) /
              (Nat.card 𝓀[K] : ℝ) ^ (-(TauCeti.normalizedValuation K ua).toAdd)) := by
            rw [hpow_c]
  have hterm_rhs (a : K) (ha : a ∈ s) :
      Integrable (fun x : K ↦
        (g a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ))) x /
          ((TauCeti.normalizedAbsoluteValue K x : ℝ) : ℂ)) (TauCeti.localAddHaar K) := by
    by_cases h0 : (0 : K) ∈ a +ᵥ TauCeti.valuationBall K n
    · rw [hga_zero_of_mem a ha h0]; simp
    · have hfun_eq :
          (fun x : K ↦ (g a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ))) x /
              ((TauCeti.normalizedAbsoluteValue K x : ℝ) : ℂ)) =
            (a +ᵥ TauCeti.valuationBall K n).indicator
              (fun _ ↦ g a / ((TauCeti.normalizedAbsoluteValue K a : ℝ) : ℂ)) := by
        ext x
        by_cases hx : x ∈ a +ᵥ TauCeti.valuationBall K n
        · rw [Pi.smul_apply, Set.indicator_of_mem hx, Set.indicator_of_mem hx, smul_eq_mul,
            mul_one, normalizedAbsoluteValue_eq_of_mem_coset_not_zero h0 hx]
        · rw [Pi.smul_apply, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero,
            zero_div]
      rw [hfun_eq, integrable_indicator_iff ((isOpen_valuationBall_aux n).vadd a).measurableSet]
      exact integrableOn_const (hs := ((isCompact_valuationBall_aux n).vadd a).measure_lt_top.ne)
  rw [hPV_sum]
  conv_rhs => rw [hg_eq]
  simp_rw [Finset.sum_apply, Finset.sum_div]
  rw [integral_finsetSum s hterm_rhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  by_cases h0 : (0 : K) ∈ a +ᵥ TauCeti.valuationBall K n
  · rw [hga_zero_of_mem a ha h0]; simp
  · rw [hPV_coset a h0]
    have hrhs :
        ∫ x : K, (g a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ))) x /
            ((TauCeti.normalizedAbsoluteValue K x : ℝ) : ℂ) ∂(TauCeti.localAddHaar K) =
          g a * (((Nat.card 𝓀[K] : ℝ) ^ (-n) /
            (TauCeti.normalizedAbsoluteValue K a : ℝ) : ℝ) : ℂ) := by
      have hind :
          (fun x : K ↦ (g a • ((a +ᵥ TauCeti.valuationBall K n).indicator fun _ ↦ (1 : ℂ))) x /
              ((TauCeti.normalizedAbsoluteValue K x : ℝ) : ℂ)) =
            (a +ᵥ TauCeti.valuationBall K n).indicator
              (fun _ ↦ g a / ((TauCeti.normalizedAbsoluteValue K a : ℝ) : ℂ)) := by
        ext x
        by_cases hx : x ∈ a +ᵥ TauCeti.valuationBall K n
        · rw [Pi.smul_apply, Set.indicator_of_mem hx, Set.indicator_of_mem hx, smul_eq_mul,
            mul_one, normalizedAbsoluteValue_eq_of_mem_coset_not_zero h0 hx]
        · rw [Pi.smul_apply, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero,
            zero_div]
      rw [hind, integral_indicator_const _ ((isOpen_valuationBall_aux n).vadd a).measurableSet,
        Complex.real_smul, Measure.real, measure_vadd, TauCeti.localAddHaar_valuationBall,
        toReal_zpow_natCard]
      push_cast; ring
    rw [hrhs]; ring


end ConnesWeilNonArchimedean

end HeckeAnalytic
