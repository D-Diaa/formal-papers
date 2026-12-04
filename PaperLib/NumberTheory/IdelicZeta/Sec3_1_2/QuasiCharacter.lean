module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.Analysis.SpecialFunctions.Complex.CpowCharacter
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Instances.Comap
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Topology.Algebra.PontryaginDual

import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Group.CompactOpen
import TauCeti.Analysis.Complex.Circle
import TauCeti.Geometry.Lie.Exponential.Units.Complex
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# Continuous Quasi-Characters, Period Quotients, and Product Manifolds

This module introduces continuous quasi-characters `QuasiCharacter G := G →ₜ* ℂˣ`, the
compact-open topological group isomorphisms for `(ℝ≥0ˣ →ₜ* ℂˣ)` and `QuasiCharacter K` (for
compact `K`), the countability of the Pontryagin dual of a compact second-countable group, the
biholomorphic isomorphism `ℂ / (2πi / log q)ℤ ≃ₘ^ω ℂˣ`, and the complex 1-manifold structure
on `M × D` for a complex 1-manifold `M` and a discrete space `D`.

## Main declarations

* `NumberField.IdelicZeta.QuasiCharSurface.QuasiCharacter`: continuous homomorphisms `G →ₜ* ℂˣ`
  with the compact-open topology.
* `NumberField.IdelicZeta.QuasiCharSurface.pullback`: functorial pullback
  `QuasiCharacter H →ₜ* QuasiCharacter G`.
* `NumberField.IdelicZeta.QuasiCharSurface.nnrealUnitsQuasiCharEquiv`: topological group
  isomorphism `(ℝ≥0ˣ →ₜ* ℂˣ) ≃ₜ* Multiplicative ℂ`.
* `NumberField.IdelicZeta.QuasiCharSurface.compactQuasiCharEquivPontryaginDual`: topological
  group isomorphism `QuasiCharacter K ≃ₜ* PontryaginDual K` for compact `K`.
* `NumberField.IdelicZeta.QuasiCharSurface.pontryaginDualCircleEquiv`: topological group
  isomorphism `PontryaginDual Circle ≃ₜ* Multiplicative ℤ`.
* `NumberField.IdelicZeta.QuasiCharSurface.countable_pontryaginDual`: countability of
  `PontryaginDual K` for compact second-countable `K`.
* `NumberField.IdelicZeta.QuasiCharSurface.periodSubgroup`,
  `NumberField.IdelicZeta.QuasiCharSurface.periodQuotientBiholomorph`: the discrete lattice
  `(2πi / log q)ℤ` and the biholomorphism `ℂ / (2πi / log q)ℤ ≃ₘ^ω ℂˣ`.
* `NumberField.IdelicZeta.QuasiCharSurface.instChartedSpaceProdDiscrete`,
  `NumberField.IdelicZeta.QuasiCharSurface.instIsManifoldProdDiscrete`: scoped complex 1-manifold
  structure on `M × D`.
-/

public section
noncomputable section

open Complex Set Topology Filter
open scoped Manifold ContDiff NNReal

namespace NumberField.IdelicZeta.QuasiCharSurface

/-! ### Quasi-characters and functorial pullback -/

/-- The group of **continuous quasi-characters** of a topological monoid `G`: continuous
homomorphisms `G →ₜ* ℂˣ`, equipped with the compact-open topology and pointwise multiplication. -/
abbrev QuasiCharacter (G : Type*) [Monoid G] [TopologicalSpace G] := G →ₜ* ℂˣ

/-- Pullback of quasi-characters along a continuous monoid homomorphism `f : G →ₜ* H`, as a
continuous group homomorphism `QuasiCharacter H →ₜ* QuasiCharacter G`. -/
def pullback {G H : Type*} [Monoid G] [TopologicalSpace G] [Monoid H] [TopologicalSpace H]
    (f : G →ₜ* H) : QuasiCharacter H →ₜ* QuasiCharacter G :=
  f.compLeft ℂˣ

/-- Pullback acts by precomposition. -/
@[simp]
theorem pullback_apply {G H : Type*} [Monoid G] [TopologicalSpace G] [Monoid H]
    [TopologicalSpace H] (f : G →ₜ* H) (χ : QuasiCharacter H) (g : G) :
    pullback f χ g = χ (f g) := by
  rfl

/-- Pullback along the identity is the identity. -/
@[simp]
theorem pullback_id {G : Type*} [Monoid G] [TopologicalSpace G] :
    pullback (ContinuousMonoidHom.id G) = ContinuousMonoidHom.id (QuasiCharacter G) :=
  ContinuousMonoidHom.ext fun _ ↦ ContinuousMonoidHom.ext fun _ ↦ rfl

/-- Pullback is contravariantly functorial under composition. -/
@[simp]
theorem pullback_comp {G H K : Type*} [Monoid G] [TopologicalSpace G] [Monoid H]
    [TopologicalSpace H] [Monoid K] [TopologicalSpace K] (g : H →ₜ* K) (f : G →ₜ* H) :
    pullback (g.comp f) = (pullback f).comp (pullback g) :=
  ContinuousMonoidHom.ext fun _ ↦ ContinuousMonoidHom.ext fun _ ↦ rfl

/-! ### Compact-open characterization of `(ℝ≥0ˣ →ₜ* ℂˣ)` and `QuasiCharacter K` -/

/-- The topological group isomorphism `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ` given by the real exponential
and logarithm. -/
def expNNRealUnitsEquiv : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ where
  toFun t := Units.mk0 ⟨Real.exp t.toAdd, (Real.exp_pos _).le⟩
    (by intro h; exact (Real.exp_pos t.toAdd).ne' (congrArg NNReal.toReal h))
  invFun u := Multiplicative.ofAdd (Real.log ((u : ℝ≥0) : ℝ))
  left_inv t := by
    change Multiplicative.ofAdd (Real.log (Real.exp t.toAdd)) = t
    rw [Real.log_exp]
    exact ofAdd_toAdd t
  right_inv u := Units.ext <| NNReal.eq <| by
    change Real.exp (Real.log ((u : ℝ≥0) : ℝ)) = ((u : ℝ≥0) : ℝ)
    exact Real.exp_log (NNReal.coe_pos.mpr u.ne_zero.bot_lt)
  map_mul' x y := Units.ext <| NNReal.eq <| by
    change Real.exp (x.toAdd + y.toAdd) = Real.exp x.toAdd * Real.exp y.toAdd
    exact Real.exp_add _ _
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
    Continuous.subtype_mk (Real.continuous_exp.comp continuous_toAdd) _
  continuous_invFun := continuous_ofAdd.comp <|
    (Real.continuousOn_log.comp_continuous (NNReal.continuous_coe.comp Units.continuous_val)
      fun u ↦ (NNReal.coe_pos.mpr u.ne_zero.bot_lt).ne')

/-- Evaluating `expNNRealUnitsEquiv` gives `exp t`. -/
@[simp]
theorem coe_expNNRealUnitsEquiv_apply (t : ℝ) :
    ((expNNRealUnitsEquiv (.ofAdd t) : ℝ≥0) : ℝ) = Real.exp t := by
  rfl

/-- Evaluating `expNNRealUnitsEquiv.symm` gives `log u`. -/
@[simp]
theorem expNNRealUnitsEquiv_symm_apply (u : ℝ≥0ˣ) :
    (expNNRealUnitsEquiv.symm u).toAdd = Real.log ((u : ℝ≥0) : ℝ) := by
  rfl

/-- If `‖exp (t * s) - 1‖ < 1 / 2` for every `t ∈ [0, 1]`, then `|s.im| < π / 2`. -/
private theorem abs_im_lt_pi_div_two_of_forall_Icc {s : ℂ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Complex.exp ((t : ℂ) * s) - 1‖ < 1 / 2) :
    |s.im| < Real.pi / 2 := by
  by_contra hge
  push Not at hge
  have him_pos : 0 < |s.im| := lt_of_lt_of_le (by positivity) hge
  let t₀ : ℝ := (Real.pi / 2) / |s.im|
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one him_pos).mpr hge⟩
  have hlt := h t₀ ht₀_mem
  have him_eq : ((t₀ : ℂ) * s).im = Real.pi / 2 ∨ ((t₀ : ℂ) * s).im = -(Real.pi / 2) := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rcases le_or_gt 0 s.im with hs | hs
    · left
      have habs : |s.im| = s.im := abs_of_nonneg hs
      have hne : s.im ≠ 0 := by
        rw [habs] at him_pos
        exact him_pos.ne'
      dsimp [t₀]
      rw [habs, div_mul_cancel₀ _ hne]
    · right
      have habs : |s.im| = -s.im := abs_of_neg hs
      have hne : s.im ≠ 0 := hs.ne
      dsimp [t₀]
      rw [habs]
      field_simp [hne]
  have hcos : Real.cos ((t₀ : ℂ) * s).im = 0 := by
    rcases him_eq with h1 | h1 <;> simp [h1]
  have hre : (Complex.exp ((t₀ : ℂ) * s)).re = 0 := by
    rw [Complex.exp_re, hcos, mul_zero]
  have hnorm_ge : (1 : ℝ) ≤ ‖Complex.exp ((t₀ : ℂ) * s) - 1‖ := by
    calc (1 : ℝ) = |((Complex.exp ((t₀ : ℂ) * s) - 1)).re| := by
          simp [hre]
      _ ≤ ‖Complex.exp ((t₀ : ℂ) * s) - 1‖ := Complex.abs_re_le_norm _
  linarith

/-- The complex parameter `s` of a continuous one-parameter subgroup `t ↦ exp (t * s)` depends
continuously on the homomorphism in the compact-open topology. -/
private theorem continuous_expUnitHom_inv (e : (Multiplicative ℝ →ₜ* ℂˣ) ≃* Multiplicative ℂ)
    (he : ∀ s : ℂ, e (TauCeti.expUnitHom s) = .ofAdd s) :
    Continuous e := by
  have he_symm (φ : Multiplicative ℝ →ₜ* ℂˣ) :
      φ = TauCeti.expUnitHom (e φ).toAdd := by
    obtain ⟨s, rfl, -⟩ := TauCeti.existsUnique_eq_expUnitHom_complex φ
    rw [he s]
    rfl
  refine continuous_of_continuousAt_one e ?_
  rw [ContinuousAt, map_one, Metric.tendsto_nhds]
  intro ε hε
  let K : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image continuous_ofAdd
  let U : Set ℂˣ := (fun z : ℂˣ ↦ ‖(z : ℂ) - 1‖) ⁻¹' Set.Iio (1 / 2)
  have hU : IsOpen U := isOpen_Iio.preimage (by fun_prop)
  let W₁ : Set (Multiplicative ℝ →ₜ* ℂˣ) := {φ | Set.MapsTo φ K U}
  have hW₁_open : IsOpen W₁ :=
    isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK hU)
  have hW₁_mem : (1 : Multiplicative ℝ →ₜ* ℂˣ) ∈ W₁ := by
    intro x _
    simp [U]
  let W₂ : Set (Multiplicative ℝ →ₜ* ℂˣ) :=
    {φ | ‖Complex.log (φ (.ofAdd 1) : ℂ)‖ < ε}
  have hlog_contAt : ContinuousAt (fun φ : Multiplicative ℝ →ₜ* ℂˣ ↦
      Complex.log (φ (Multiplicative.ofAdd (1 : ℝ)) : ℂ)) 1 := by
    have hev : ContinuousAt (fun φ : Multiplicative ℝ →ₜ* ℂˣ ↦
        (φ (Multiplicative.ofAdd (1 : ℝ)) : ℂ)) 1 :=
      (Units.continuous_val.comp
        (continuous_eval_const (Multiplicative.ofAdd (1 : ℝ)))).continuousAt
    refine (continuousAt_clog ?_).comp hev
    simp [Complex.mem_slitPlane_iff]
  have hW₂_nhds : W₂ ∈ 𝓝 (1 : Multiplicative ℝ →ₜ* ℂˣ) := by
    have h0 : ‖Complex.log (((1 : Multiplicative ℝ →ₜ* ℂˣ) (.ofAdd 1) : ℂ))‖ < ε := by
      simpa using hε
    exact (continuous_norm.continuousAt.comp hlog_contAt).preimage_mem_nhds
      (isOpen_Iio.mem_nhds h0)
  filter_upwards [Filter.inter_mem (hW₁_open.mem_nhds hW₁_mem) hW₂_nhds] with φ ⟨hφ₁, hφ₂⟩
  set s : ℂ := (e φ).toAdd
  have hφ_eq : φ = TauCeti.expUnitHom s := he_symm φ
  have him : |s.im| < Real.pi / 2 := by
    refine abs_im_lt_pi_div_two_of_forall_Icc fun t ht ↦ ?_
    have hmem := hφ₁ ⟨t, ht, rfl⟩
    rw [hφ_eq] at hmem
    change ‖((TauCeti.expUnitHom s (Multiplicative.ofAdd t) : ℂˣ) : ℂ) - 1‖ < 1 / 2 at hmem
    rwa [TauCeti.coe_expUnitHom_complex] at hmem
  have hlog_eq : Complex.log (φ (.ofAdd 1) : ℂ) = s := by
    rw [hφ_eq, TauCeti.coe_expUnitHom_complex]
    simp only [Complex.ofReal_one, one_mul]
    refine Complex.log_exp ?_ ?_
    · linarith [abs_lt.mp him, Real.pi_pos]
    · linarith [abs_lt.mp him, Real.pi_pos]
  have hdist : dist (e φ) 1 = ‖s‖ := by
    change dist s 0 = ‖s‖
    rw [dist_zero_right]
  rw [hdist, ← hlog_eq]
  exact hφ₂

/-- The topological group isomorphism `(ℝ≥0ˣ →ₜ* ℂˣ) ≃ₜ* Multiplicative ℂ`: a continuous
quasi-character of `ℝ>0` is uniquely of the form `t ↦ t ^ s` for `s : ℂ`, and the parameter `s`
varies homeomorphically with the character in the compact-open topology. -/
def nnrealUnitsQuasiCharEquiv : QuasiCharacter ℝ≥0ˣ ≃ₜ* Multiplicative ℂ := by
  let fExp : Multiplicative ℝ →ₜ* ℝ≥0ˣ :=
    ContinuousMonoidHom.toContinuousMonoidHom expNNRealUnitsEquiv
  let fLog : ℝ≥0ˣ →ₜ* Multiplicative ℝ :=
    ContinuousMonoidHom.toContinuousMonoidHom expNNRealUnitsEquiv.symm
  let compEquiv : QuasiCharacter ℝ≥0ˣ ≃ₜ* (Multiplicative ℝ →ₜ* ℂˣ) :=
    { toFun := fun χ ↦ χ.comp fExp
      invFun := fun φ ↦ φ.comp fLog
      left_inv := fun χ ↦ ContinuousMonoidHom.ext fun u ↦ by
        change χ (expNNRealUnitsEquiv (expNNRealUnitsEquiv.symm u)) = χ u
        rw [ContinuousMulEquiv.apply_symm_apply]
      right_inv := fun φ ↦ ContinuousMonoidHom.ext fun t ↦ by
        change φ (expNNRealUnitsEquiv.symm (expNNRealUnitsEquiv t)) = φ t
        rw [ContinuousMulEquiv.symm_apply_apply]
      map_mul' := fun _ _ ↦ ContinuousMonoidHom.ext fun _ ↦ rfl
      continuous_toFun := fExp.continuous_comp_left
      continuous_invFun := fLog.continuous_comp_left }
  let expHom : Multiplicative ℂ →* (Multiplicative ℝ →ₜ* ℂˣ) :=
    { toFun := fun s ↦ TauCeti.expUnitHom s.toAdd
      map_one' := ContinuousMonoidHom.ext fun t ↦ Units.ext <| by
        rw [← ofAdd_toAdd t, TauCeti.coe_expUnitHom_complex]
        simp
      map_mul' := fun s₁ s₂ ↦ ContinuousMonoidHom.ext fun t ↦ Units.ext <| by
        rw [← ofAdd_toAdd t]
        change (TauCeti.expUnitHom (s₁.toAdd + s₂.toAdd) (.ofAdd t.toAdd) : ℂ) =
          (TauCeti.expUnitHom s₁.toAdd (.ofAdd t.toAdd) : ℂ) *
          (TauCeti.expUnitHom s₂.toAdd (.ofAdd t.toAdd) : ℂ)
        simp only [TauCeti.coe_expUnitHom_complex, mul_add, Complex.exp_add] }
  have hexp_bij : Function.Bijective expHom :=
    ⟨fun s₁ s₂ h ↦ Multiplicative.toAdd.injective (TauCeti.expUnitHom_injective h),
      fun φ ↦ let ⟨s, hs, _⟩ := TauCeti.existsUnique_eq_expUnitHom_complex φ
        ⟨.ofAdd s, hs.symm⟩⟩
  let expMulEquiv : (Multiplicative ℝ →ₜ* ℂˣ) ≃* Multiplicative ℂ :=
    (MulEquiv.ofBijective expHom hexp_bij).symm
  have hexp_symm_cont : Continuous expMulEquiv.symm := by
    refine ContinuousMonoidHom.continuous_of_continuous_uncurry
      (fun s : Multiplicative ℂ ↦ expMulEquiv.symm s) ?_
    refine Units.isEmbedding_val₀.continuous_iff.mpr ?_
    have hfun : (Units.val ∘ Function.uncurry fun s : Multiplicative ℂ ↦ ⇑(expMulEquiv.symm s)) =
        fun p : Multiplicative ℂ × Multiplicative ℝ ↦
          Complex.exp ((p.2.toAdd : ℂ) * p.1.toAdd) := by
      ext ⟨s, t⟩
      change ((TauCeti.expUnitHom s.toAdd t : ℂˣ) : ℂ) = _
      rw [← ofAdd_toAdd t, TauCeti.coe_expUnitHom_complex]
      simp
    rw [hfun]
    fun_prop
  have hexp_cont : Continuous expMulEquiv :=
    continuous_expUnitHom_inv expMulEquiv fun s ↦ expMulEquiv.apply_symm_apply (.ofAdd s)
  let expHomeo : (Multiplicative ℝ →ₜ* ℂˣ) ≃ₜ* Multiplicative ℂ :=
    { toMulEquiv := expMulEquiv
      continuous_toFun := hexp_cont
      continuous_invFun := hexp_symm_cont }
  exact compEquiv.trans expHomeo

/-- The inverse of `nnrealUnitsQuasiCharEquiv` sends `s : ℂ` to `t ↦ t ^ s`. -/
@[simp]
theorem coe_nnrealUnitsQuasiCharEquiv_symm_apply (s : ℂ) (u : ℝ≥0ˣ) :
    (nnrealUnitsQuasiCharEquiv.symm (.ofAdd s) u : ℂ) = (((u : ℝ≥0) : ℝ) : ℂ) ^ s := by
  have hu : 0 < ((u : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr u.ne_zero.bot_lt
  have hsymm : (nnrealUnitsQuasiCharEquiv.symm (.ofAdd s) u : ℂ) =
      (TauCeti.expUnitHom s (expNNRealUnitsEquiv.symm u) : ℂ) := rfl
  rw [hsymm, ← ofAdd_toAdd (expNNRealUnitsEquiv.symm u), TauCeti.coe_expUnitHom_complex,
    expNNRealUnitsEquiv_symm_apply,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    Complex.ofReal_log hu.le, mul_comm]

/-- Applying `nnrealUnitsQuasiCharEquiv` to `t ↦ t ^ s` recovers `s`. -/
@[simp]
theorem nnrealUnitsQuasiCharEquiv_cpowCharacter (s : ℂ) :
    nnrealUnitsQuasiCharEquiv
      ((MonoidHom.id ℝ≥0ˣ).cpowCharacter continuous_id s) = .ofAdd s := by
  apply nnrealUnitsQuasiCharEquiv.symm.injective
  rw [ContinuousMulEquiv.symm_apply_apply]
  ext u
  simp

/-- A continuous quasi-character of a compact monoid takes values on the unit circle. -/
theorem norm_quasiCharacter_eq_one_of_compactSpace {K : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] (χ : QuasiCharacter K) (x : K) :
    ‖(χ x : ℂ)‖ = 1 := by
  obtain ⟨M, hM⟩ := (isCompact_range (continuous_norm.comp (Units.continuous_val.comp
    χ.continuous))).bddAbove
  have hle_one (y : K) : ‖(χ y : ℂ)‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hgt
    have hmem : ‖(χ y : ℂ)‖ ^ n ∈ Set.range (fun k : K ↦ ‖(χ k : ℂ)‖) :=
      ⟨y ^ n, by simp [map_pow, Units.val_pow_eq_pow_val, norm_pow]⟩
    exact hn.not_ge (hM hmem)
  have h1 : ‖(χ x : ℂ)‖ ≤ 1 := hle_one x
  have h2 : ‖(χ x : ℂ)‖⁻¹ ≤ 1 := by
    simpa [map_inv, Units.val_inv_eq_inv_val, norm_inv] using hle_one x⁻¹
  have hpos : 0 < ‖(χ x : ℂ)‖ := norm_pos_iff.mpr (χ x).ne_zero
  exact le_antisymm h1 (by rwa [inv_le_one₀ hpos] at h2)

/-- The canonical embedding `Circle →ₜ* ℂˣ` of the unit circle into the complex units. -/
def circleToUnitsComplex : Circle →ₜ* ℂˣ where
  toFun z := Units.mk0 (z : ℂ) z.coe_ne_zero
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val

/-- Evaluating `circleToUnitsComplex` gives the underlying complex number. -/
@[simp]
theorem coe_circleToUnitsComplex_apply (z : Circle) :
    (circleToUnitsComplex z : ℂ) = z := by
  rfl

/-- `circleToUnitsComplex` is a topological embedding. -/
theorem isEmbedding_circleToUnitsComplex : Topology.IsEmbedding circleToUnitsComplex :=
  Units.isEmbedding_val₀.of_comp_iff.mp IsEmbedding.subtypeVal

/-- For a compact topological group `K`, every continuous quasi-character is unitary, identifying
`QuasiCharacter K` topologically and algebraically with `PontryaginDual K`. -/
def compactQuasiCharEquivPontryaginDual {K : Type*} [CommGroup K] [TopologicalSpace K]
    [CompactSpace K] : QuasiCharacter K ≃ₜ* PontryaginDual K where
  toFun χ :=
    { toFun := fun k ↦ ⟨(χ k : ℂ), mem_sphere_zero_iff_norm.mpr
        (norm_quasiCharacter_eq_one_of_compactSpace χ k)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (by
        change (χ (_ * _) : ℂ) = (χ _ : ℂ) * (χ _ : ℂ)
        simp)
      continuous_toFun := Continuous.subtype_mk (Units.continuous_val.comp χ.continuous) _ }
  invFun η := circleToUnitsComplex.comp η
  left_inv χ := ContinuousMonoidHom.ext fun k ↦ Units.ext rfl
  right_inv η := PontryaginDual.ext fun k ↦ Subtype.ext rfl
  map_mul' _ _ := PontryaginDual.ext fun _ ↦ Subtype.ext rfl
  continuous_toFun := by
    have hemb : Topology.IsEmbedding (ContinuousMonoidHom.compRight K circleToUnitsComplex) := by
      refine Topology.IsEmbedding.of_comp
        (f := ContinuousMonoidHom.compRight K circleToUnitsComplex)
        (g := ContinuousMonoidHom.toContinuousMap)
        (ContinuousMonoidHom.compRight K circleToUnitsComplex).continuous
        (ContinuousMonoidHom.isEmbedding_toContinuousMap K ℂˣ).continuous ?_
      have hcomp :
          (ContinuousMonoidHom.toContinuousMap ∘
            ⇑(ContinuousMonoidHom.compRight K circleToUnitsComplex)) =
          (fun f : C(K, Circle) ↦ circleToUnitsComplex.toContinuousMap.comp f) ∘
            ContinuousMonoidHom.toContinuousMap := rfl
      rw [hcomp]
      exact (ContinuousMap.isEmbedding_postcomp circleToUnitsComplex.toContinuousMap
        isEmbedding_circleToUnitsComplex).comp
        (ContinuousMonoidHom.isEmbedding_toContinuousMap K Circle)
    refine hemb.continuous_iff.mpr ?_
    have hid : (⇑(ContinuousMonoidHom.compRight K circleToUnitsComplex) ∘
        fun χ : QuasiCharacter K ↦
          ({ toFun := fun k ↦ ⟨(χ k : ℂ), mem_sphere_zero_iff_norm.mpr
                (norm_quasiCharacter_eq_one_of_compactSpace χ k)⟩
             map_one' := Subtype.ext (by simp)
             map_mul' := fun _ _ ↦ Subtype.ext (by
               change (χ (_ * _) : ℂ) = (χ _ : ℂ) * (χ _ : ℂ)
               simp)
             continuous_toFun :=
               Continuous.subtype_mk (Units.continuous_val.comp χ.continuous) _ } :
            PontryaginDual K)) = id := by
      funext χ
      exact ContinuousMonoidHom.ext fun k ↦ Units.ext rfl
    rw [hid]
    exact continuous_id
  continuous_invFun := (ContinuousMonoidHom.compRight K circleToUnitsComplex).continuous

/-- Evaluating `compactQuasiCharEquivPontryaginDual` preserves complex values. -/
@[simp]
theorem coe_compactQuasiCharEquivPontryaginDual_apply {K : Type*} [CommGroup K]
    [TopologicalSpace K] [CompactSpace K] (χ : QuasiCharacter K) (k : K) :
    ((compactQuasiCharEquivPontryaginDual χ k : Circle) : ℂ) = χ k := by
  rfl

/-- Evaluating the inverse of `compactQuasiCharEquivPontryaginDual` preserves complex values. -/
@[simp]
theorem coe_compactQuasiCharEquivPontryaginDual_symm_apply {K : Type*} [CommGroup K]
    [TopologicalSpace K] [CompactSpace K] (η : PontryaginDual K) (k : K) :
    (compactQuasiCharEquivPontryaginDual.symm η k : ℂ) = η k := by
  rfl

/-- The group of quasi-characters of a compact commutative group is discrete. -/
scoped instance instDiscreteTopologyQuasiCharacterOfCompactSpace {K : Type*} [CommGroup K]
    [TopologicalSpace K] [CompactSpace K] : DiscreteTopology (QuasiCharacter K) :=
  compactQuasiCharEquivPontryaginDual.toHomeomorph.isEmbedding.discreteTopology

/-- The Pontryagin dual of a compact second-countable T2 topological monoid is countable. -/
theorem countable_pontryaginDual {K : Type*} [Monoid K] [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K] :
    Countable (PontryaginDual K) := by
  have : LocallyCompactSpace K := inferInstance
  have : PolishSpace (PontryaginDual K) := TauCeti.instPolishSpacePontryaginDual
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

/-- Every continuous character of `Circle` is `z ↦ z ^ k` for a unique integer `k`, yielding a
topological group isomorphism `PontryaginDual Circle ≃ₜ* Multiplicative ℤ`. -/
def pontryaginDualCircleEquiv : PontryaginDual Circle ≃ₜ* Multiplicative ℤ := by
  let powChar : Multiplicative ℤ →* PontryaginDual Circle :=
    { toFun := fun n ↦
        { toFun := fun z ↦ z ^ n.toAdd
          map_one' := one_zpow _
          map_mul' := fun z w ↦ mul_zpow z w n.toAdd
          continuous_toFun := continuous_zpow n.toAdd }
      map_one' := PontryaginDual.ext fun _ ↦ zpow_zero _
      map_mul' := fun m n ↦ PontryaginDual.ext fun z ↦ zpow_add z m.toAdd n.toAdd }
  have hpow_bij : Function.Bijective powChar := by
    constructor
    · intro m n hmn
      have harg : (Circle.exp 1 : Circle) ^ m.toAdd = (Circle.exp 1 : Circle) ^ n.toAdd :=
        DFunLike.congr_fun hmn (Circle.exp 1)
      have hcexp : Complex.exp ((m.toAdd : ℂ) * Complex.I) =
          Complex.exp ((n.toAdd : ℂ) * Complex.I) := by
        have hcoe := congrArg (Subtype.val : Circle → ℂ) harg
        simpa [Circle.coe_pow, Circle.coe_exp, ← Complex.exp_int_mul, mul_comm, mul_assoc]
          using hcoe
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hcexp
      have him : (m.toAdd : ℝ) = (n.toAdd : ℝ) + k * (2 * Real.pi) := by
        have h := congrArg Complex.im hk
        simpa [Complex.mul_im, Complex.add_im] using h
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      have hk0 : k = 0 := by
        by_contra hk_ne
        have hdiff : ((m.toAdd - n.toAdd : ℤ) : ℝ) = (k : ℝ) * (2 * Real.pi) := by
          push_cast; linarith
        have hirr : Irrational (2 * Real.pi) := irrational_pi.intCast_mul (m := 2) two_ne_zero
        have hrat : (2 * Real.pi : ℝ) = (((m.toAdd - n.toAdd : ℤ) : ℚ) / (k : ℚ) : ℚ) := by
          push_cast
          have hk_r : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk_ne
          field_simp [hk_r]
          linarith
        exact hirr.ne_rat _ hrat
      have hmn_add : m.toAdd = n.toAdd := by
        have : (m.toAdd : ℝ) = (n.toAdd : ℝ) := by simpa [hk0] using him
        exact_mod_cast this
      exact Multiplicative.toAdd.injective hmn_add
    · intro η
      let φ : Multiplicative ℝ →ₜ* ℂˣ :=
        circleToUnitsComplex.comp (η.comp Circle.expContinuousMonoidHom)
      obtain ⟨a, ha, -⟩ := TauCeti.existsUnique_eq_expUnitHom_complex φ
      have h2pi : Complex.exp (2 * Real.pi * a) = 1 := by
        have h := DFunLike.congr_fun ha (.ofAdd (2 * Real.pi))
        have hone : Circle.expContinuousMonoidHom (.ofAdd (2 * Real.pi)) = 1 := by
          rw [Circle.expContinuousMonoidHom_apply, toAdd_ofAdd]
          exact Circle.exp_two_pi
        have hval : φ (.ofAdd (2 * Real.pi)) = 1 := by
          change circleToUnitsComplex (η (Circle.expContinuousMonoidHom (.ofAdd (2 * Real.pi)))) = 1
          rw [hone, map_one, map_one]
        rw [hval] at h
        have h' := congrArg Units.val h
        rwa [TauCeti.coe_expUnitHom_complex, Units.val_one, eq_comm, Complex.ofReal_mul,
          Complex.ofReal_ofNat] at h'
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h2pi
      have hak : a = (k : ℂ) * Complex.I := by
        have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
        apply mul_left_cancel₀ hpi
        rw [hk]
        ring
      refine ⟨Multiplicative.ofAdd k, PontryaginDual.ext fun z ↦ Subtype.ext ?_⟩
      obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = z := ⟨Complex.arg z, Circle.exp_arg z⟩
      have h1 := congrArg Units.val (DFunLike.congr_fun ha (.ofAdd t))
      have h1_lhs : (φ (.ofAdd t) : ℂ) = (η (Circle.exp t) : ℂ) := by
        change ((η (Circle.expContinuousMonoidHom (.ofAdd t)) : Circle) : ℂ) = _
        rw [Circle.expContinuousMonoidHom_apply, toAdd_ofAdd]
      rw [h1_lhs, TauCeti.coe_expUnitHom_complex] at h1
      rw [h1, hak]
      change ((Circle.exp t : ℂ) ^ k) = Complex.exp ((t : ℂ) * ((k : ℂ) * Complex.I))
      rw [Circle.coe_exp, ← Complex.exp_int_mul]
      congr 1
      ring
  let e : Multiplicative ℤ ≃* PontryaginDual Circle := MulEquiv.ofBijective powChar hpow_bij
  exact
    { toMulEquiv := e.symm
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- The inverse of `pontryaginDualCircleEquiv` sends `n` to `z ↦ z ^ n.toAdd`. -/
@[simp]
theorem pontryaginDualCircleEquiv_symm_apply_apply (n : Multiplicative ℤ) (z : Circle) :
    pontryaginDualCircleEquiv.symm n z = z ^ n.toAdd := by
  rfl

/-! ### The period quotient `ℂ / (2πi / log q)ℤ` and its biholomorphism with `ℂˣ` -/

/-- The discrete period subgroup `(2πi / log q)ℤ` of `ℂ` for `q > 1`. -/
def periodSubgroup {q : ℝ} (_hq : 1 < q) : AddSubgroup ℂ :=
  AddSubgroup.zmultiples ((2 * Real.pi * Complex.I) / Real.log q)

/-- Membership in `periodSubgroup hq` is being an integer multiple of `2πi / log q`. -/
theorem mem_periodSubgroup_iff {q : ℝ} (hq : 1 < q) {z : ℂ} :
    z ∈ periodSubgroup hq ↔ ∃ k : ℤ, (k : ℂ) * ((2 * Real.pi * Complex.I) / Real.log q) = z := by
  simp [periodSubgroup, AddSubgroup.mem_zmultiples_iff]

/-- The period subgroup `(2πi / log q)ℤ` is discrete in `ℂ` for `q > 1`. -/
instance instDiscreteTopologyPeriodSubgroup {q : ℝ} (hq : 1 < q) :
    DiscreteTopology (periodSubgroup hq) := by
  have hlog : 0 < Real.log q := Real.log_pos hq
  let ω₀ : ℂ := (2 * Real.pi * Complex.I) / Real.log q
  have hω₀ : 0 < ‖ω₀‖ := by
    dsimp [ω₀]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlog]
    positivity
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have hball : (Subtype.val : periodSubgroup hq → ℂ) ⁻¹' Metric.ball 0 ‖ω₀‖ = {0} := by
    ext ⟨z, hz⟩
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff,
      Subtype.ext_iff, ZeroMemClass.coe_zero]
    constructor
    · intro hlt
      obtain ⟨k, rfl⟩ := (mem_periodSubgroup_iff hq).mp hz
      rw [norm_mul, Complex.norm_intCast] at hlt
      have hk_lt : |(k : ℝ)| < 1 := by nlinarith
      have hk0 : k = 0 := by
        have hk_int : |k| < 1 := by exact_mod_cast hk_lt
        have := abs_lt.mp hk_int
        omega
      simp [hk0]
    · rintro rfl
      simpa using hω₀
  rw [← hball]
  exact Metric.isOpen_ball.preimage continuous_subtype_val

private def periodExp (q : ℝ) (s : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp (s * (Real.log q : ℂ))) (Complex.exp_ne_zero _)

private theorem periodExp_add (q : ℝ) (s t : ℂ) :
    periodExp q (s + t) = periodExp q s * periodExp q t :=
  Units.ext <| by simp [periodExp, add_mul, Complex.exp_add]

private theorem periodExp_eq_one_iff {q : ℝ} (hq : 1 < q) (s : ℂ) :
    periodExp q s = 1 ↔ s ∈ periodSubgroup hq := by
  have hlog : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne'
  rw [periodExp, Units.ext_iff, Units.val_one, Units.val_mk0, Complex.exp_eq_one_iff,
    mem_periodSubgroup_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    field_simp [hlog]
    linear_combination -hk
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    field_simp [hlog]

private theorem periodExp_desc {q : ℝ} (hq : 1 < q) (s t : ℂ)
    (hst : QuotientAddGroup.mk (s := periodSubgroup hq) s = QuotientAddGroup.mk t) :
    periodExp q s = periodExp q t := by
  have hmem : -s + t ∈ periodSubgroup hq := QuotientAddGroup.eq.mp hst
  have h1 : periodExp q (-s + t) = 1 := (periodExp_eq_one_iff hq _).mpr hmem
  have hgs : periodExp q (-s) * periodExp q s = 1 := by
    rw [← periodExp_add, neg_add_cancel]
    exact Units.ext (by simp [periodExp])
  have h2 : periodExp q (-s) * periodExp q t = 1 := by rwa [← periodExp_add]
  exact (eq_inv_of_mul_eq_one_right hgs).trans (eq_inv_of_mul_eq_one_right h2).symm

private def periodQuotientFun {q : ℝ} (hq : 1 < q) : (ℂ ⧸ periodSubgroup hq) → ℂˣ :=
  Quotient.lift (periodExp q) (fun s t hst ↦ periodExp_desc hq s t (Quotient.sound hst))

private theorem bijective_periodQuotientFun {q : ℝ} (hq : 1 < q) :
    Function.Bijective (periodQuotientFun hq) := by
  have hlog_ne : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne'
  constructor
  · intro x y hxy
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    change periodExp q s = periodExp q t at hxy
    apply QuotientAddGroup.eq.mpr
    rw [← periodExp_eq_one_iff hq, periodExp_add]
    have hneg : periodExp q (-s) = (periodExp q s)⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [← periodExp_add, neg_add_cancel]
      exact Units.ext (by simp [periodExp]))
    rw [hneg, hxy, inv_mul_cancel]
  · intro z
    refine ⟨QuotientAddGroup.mk (Complex.log (z : ℂ) / (Real.log q : ℂ)), ?_⟩
    exact Units.ext <| by
      simp [periodQuotientFun, periodExp, div_mul_cancel₀ _ hlog_ne, Complex.exp_log z.ne_zero]

private theorem isLocalDiffeomorph_periodQuotientFun {q : ℝ} (hq : 1 < q) :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (periodQuotientFun hq) := by
  have hlog : 0 < Real.log q := Real.log_pos hq
  have hlog_ne : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog.ne'
  have hg_contMDiff : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (periodExp q) := by
    refine ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_
    have hfun : (Units.val ∘ periodExp q) = fun s : ℂ ↦ Complex.exp (s * (Real.log q : ℂ)) := rfl
    rw [hfun]
    exact (Complex.contDiff_exp.comp (contDiff_id.mul contDiff_const)).contMDiff
  have hmk_local : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω
      (QuotientAddGroup.mk (s := periodSubgroup hq)) :=
    (periodSubgroup hq).isLocalDiffeomorph_quotientMk
  intro x
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hcomp_local : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω
      (periodQuotientFun hq ∘ QuotientAddGroup.mk) s := by
    have hcomp_eq : periodQuotientFun hq ∘ QuotientAddGroup.mk (s := periodSubgroup hq) =
        periodExp q := funext fun _ ↦ rfl
    rw [hcomp_eq]
    have hval_local : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Units.val ∘ periodExp q) s := by
      let c : ℂ := Complex.exp (s * (Real.log q : ℂ)) * (Real.log q : ℂ)
      have hc : c ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hlog_ne
      have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp (z * (Real.log q : ℂ))) c s := by
        have h1 : HasDerivAt (fun z : ℂ ↦ z * (Real.log q : ℂ)) (Real.log q : ℂ) s := by
          simpa using (hasDerivAt_id s).mul_const (Real.log q : ℂ)
        exact (Complex.hasDerivAt_exp (s * (Real.log q : ℂ))).comp s h1
      have hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (Units.val ∘ periodExp q) :=
        Units.contMDiff_val.comp hg_contMDiff
      let e : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hc)
      refine TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (n := ω) (s := Set.univ)
        hf.contMDiffOn isOpen_univ (Set.mem_univ s)
        (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℂ))) le_top (e := e) ?_
      rw [mfderiv_eq_fderiv]
      ext
      change (e : ℂ →L[ℂ] ℂ) 1 = fderiv ℂ (fun z : ℂ ↦ Complex.exp (z * (Real.log q : ℂ))) s 1
      rw [hd.hasFDerivAt.fderiv]
      simp [e, c]
    have hval_at : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Units.val : ℂˣ → ℂ) (periodExp q s) := by
      let e₁ : TangentSpace 𝓘(ℂ) (periodExp q s) ≃L[ℂ] TangentSpace 𝓘(ℂ) (periodExp q s : ℂ) :=
        ContinuousLinearEquiv.refl ℂ ℂ
      refine TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (n := ω) (s := Set.univ)
        Units.contMDiff_val.contMDiffOn isOpen_univ (Set.mem_univ _)
        (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℂ))) le_top (e := e₁) ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have h1 : (e₁ : TangentSpace 𝓘(ℂ) (periodExp q s) →L[ℂ]
          TangentSpace 𝓘(ℂ) (periodExp q s : ℂ)) v = v := rfl
      have h2 : mfderiv 𝓘(ℂ) 𝓘(ℂ) (Units.val : ℂˣ → ℂ) (periodExp q s) v =
          mvfderiv 𝓘(ℂ) (Units.val : ℂˣ → ℂ) (periodExp q s) v :=
        (mvfderiv_apply_eq_mfderiv_apply (Units.val : ℂˣ → ℂ) (periodExp q s) v).symm
      rw [h1, h2, Units.mvfderiv_val]
      rfl
    exact hval_local.of_comp_left hval_at hg_contMDiff.continuous.continuousAt
  exact (hmk_local s).comp_iff_right.mp hcomp_local

/-- The biholomorphic isomorphism `ℂ / (2πi / log q)ℤ ≃ₘ^ω ℂˣ` sending `[s]` to `q ^ s`. -/
def periodQuotientBiholomorph {q : ℝ} (hq : 1 < q) :
    (ℂ ⧸ periodSubgroup hq) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂˣ :=
  (isLocalDiffeomorph_periodQuotientFun hq).diffeomorphOfBijective (bijective_periodQuotientFun hq)

/-- Evaluating `periodQuotientBiholomorph` on a coset `[s]` gives `q ^ s`. -/
@[simp]
theorem coe_periodQuotientBiholomorph_mk {q : ℝ} (hq : 1 < q) (s : ℂ) :
    (periodQuotientBiholomorph hq (QuotientAddGroup.mk s) : ℂ) =
      Complex.exp (s * (Real.log q : ℂ)) := by
  rw [periodQuotientBiholomorph, IsLocalDiffeomorph.coe_diffeomorphOfBijective]
  rfl

/-- `periodQuotientBiholomorph` sends addition in the quotient to multiplication in `ℂˣ`. -/
@[simp]
theorem periodQuotientBiholomorph_add {q : ℝ} (hq : 1 < q) (x y : ℂ ⧸ periodSubgroup hq) :
    periodQuotientBiholomorph hq (x + y) =
      periodQuotientBiholomorph hq x * periodQuotientBiholomorph hq y := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  apply Units.ext
  rw [← QuotientAddGroup.mk_add, Units.val_mul, coe_periodQuotientBiholomorph_mk,
    coe_periodQuotientBiholomorph_mk, coe_periodQuotientBiholomorph_mk, add_mul, Complex.exp_add]

/-- `periodQuotientBiholomorph` sends `0` to `1`. -/
@[simp]
theorem periodQuotientBiholomorph_zero {q : ℝ} (hq : 1 < q) :
    periodQuotientBiholomorph hq 0 = 1 :=
  Units.ext <| by
    have h0 : (0 : ℂ ⧸ periodSubgroup hq) = QuotientAddGroup.mk (0 : ℂ) := rfl
    rw [h0, coe_periodQuotientBiholomorph_mk]
    simp

/-- `periodQuotientBiholomorph` sends `-x` to `(periodQuotientBiholomorph hq x)⁻¹`. -/
@[simp]
theorem periodQuotientBiholomorph_neg {q : ℝ} (hq : 1 < q) (x : ℂ ⧸ periodSubgroup hq) :
    periodQuotientBiholomorph hq (-x) = (periodQuotientBiholomorph hq x)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← periodQuotientBiholomorph_add, neg_add_cancel, periodQuotientBiholomorph_zero]

/-! ### Complex 1-manifold structure on `M × D` for discrete `D` -/

section ProdDiscrete

variable {M D : Type*} [TopologicalSpace M] [TopologicalSpace D] [DiscreteTopology D]

/-- Projection onto the first factor of `M × D` with `D` discrete is a local homeomorphism. -/
theorem isLocalHomeomorph_fst_of_discreteTopology :
    IsLocalHomeomorph (Prod.fst : M × D → M) := by
  intro ⟨x, d⟩
  refine ⟨{
    toFun := Prod.fst
    invFun := fun y ↦ (y, d)
    source := Set.univ ×ˢ {d}
    target := Set.univ
    map_source' := fun _ _ ↦ Set.mem_univ _
    map_target' := fun _ _ ↦ ⟨Set.mem_univ _, rfl⟩
    left_inv' := fun p hp ↦ Prod.ext rfl (Set.mem_singleton_iff.mp hp.2).symm
    right_inv' := fun _ _ ↦ rfl
    open_source := isOpen_univ.prod (isOpen_discrete {d})
    open_target := isOpen_univ
    continuousOn_toFun := continuous_fst.continuousOn
    continuousOn_invFun := (continuous_id.prodMk continuous_const).continuousOn },
    ⟨Set.mem_univ x, rfl⟩, rfl⟩

/-- A complex 1-manifold times a discrete space is charted over `ℂ` by pulling back the charts
along the first projection. -/
scoped instance instChartedSpaceProdDiscrete [ChartedSpace ℂ M] : ChartedSpace ℂ (M × D) :=
  isLocalHomeomorph_fst_of_discreteTopology.chartedSpaceComap

/-- A complex 1-manifold times a discrete space is a complex 1-manifold (`C^ω` over `𝓘(ℂ)`). -/
scoped instance instIsManifoldProdDiscrete [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M] :
    IsManifold 𝓘(ℂ) ω (M × D) :=
  isLocalHomeomorph_fst_of_discreteTopology.isManifold_chartedSpaceComap

/-- Projection onto `M` from `M × D` (with `D` discrete) is a local biholomorphism. -/
theorem isLocalDiffeomorph_fst_of_discreteTopology [ChartedSpace ℂ M] :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (Prod.fst : M × D → M) :=
  isLocalHomeomorph_fst_of_discreteTopology.isLocalDiffeomorph_chartedSpaceComap

/-- A map into `M × D` (with `D` discrete) is holomorphic iff it is continuous and its first
coordinate is holomorphic. -/
theorem contMDiff_to_prodDiscrete_iff [ChartedSpace ℂ M]
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
    {I : ModelWithCorners ℂ E H} [TopologicalSpace N] [ChartedSpace H N]
    {f : N → M × D} :
    ContMDiff I 𝓘(ℂ) ω f ↔ Continuous f ∧ ContMDiff I 𝓘(ℂ) ω (Prod.fst ∘ f) :=
  isLocalHomeomorph_fst_of_discreteTopology.contMDiff_chartedSpaceComap_iff

/-- A map out of `M × D` (with `D` discrete) is holomorphic iff each fiber map `x ↦ g (x, d)` is
holomorphic. -/
theorem contMDiff_from_prodDiscrete_iff [ChartedSpace ℂ M]
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
    {I : ModelWithCorners ℂ E H} [TopologicalSpace N] [ChartedSpace H N]
    {g : M × D → N} :
    ContMDiff 𝓘(ℂ) I ω g ↔ ∀ d : D, ContMDiff 𝓘(ℂ) I ω (fun x : M ↦ g (x, d)) := by
  constructor
  · intro hg d
    have hslice : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun x : M ↦ (x, d)) :=
      contMDiff_to_prodDiscrete_iff.mpr
        ⟨continuous_id.prodMk continuous_const, contMDiff_id⟩
    exact hg.comp hslice
  · intro hslice ⟨x, d⟩
    have hopen : IsOpen ((Set.univ : Set M) ×ˢ ({d} : Set D)) :=
      isOpen_univ.prod (isOpen_discrete _)
    have hcomp : ContMDiffAt 𝓘(ℂ) I ω ((fun y : M ↦ g (y, d)) ∘ (Prod.fst : M × D → M)) (x, d) :=
      (hslice d x).comp (x, d)
        ((isLocalDiffeomorph_fst_of_discreteTopology (M := M) (D := D)).contMDiff (x, d))
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨Set.mem_univ x, rfl⟩] with p hp
    have hd : p.2 = d := hp.2
    change g p = g (p.1, d)
    rw [← hd]

/-- A biholomorphism `M ≃ₘ^ω N` lifts to a biholomorphism `M × D ≃ₘ^ω N × D` for discrete `D`. -/
def prodDiscreteCongrLeft {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ M]
    [ChartedSpace ℂ N]
    (e : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ N) : (M × D) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (N × D) where
  toEquiv := e.toEquiv.prodCongr (Equiv.refl D)
  contMDiff_toFun := contMDiff_to_prodDiscrete_iff.mpr
    ⟨e.continuous.prodMap continuous_id,
      e.contMDiff.comp (isLocalDiffeomorph_fst_of_discreteTopology (M := M) (D := D)).contMDiff⟩
  contMDiff_invFun := contMDiff_to_prodDiscrete_iff.mpr
    ⟨e.symm.continuous.prodMap continuous_id,
      e.symm.contMDiff.comp
        (isLocalDiffeomorph_fst_of_discreteTopology (M := N) (D := D)).contMDiff⟩

/-- Evaluating `prodDiscreteCongrLeft` acts on the first coordinate by `e`. -/
@[simp]
theorem prodDiscreteCongrLeft_apply {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ M]
    [ChartedSpace ℂ N]
    (e : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ N) (p : M × D) :
    prodDiscreteCongrLeft e p = (e p.1, p.2) := by
  rfl

/-- A bijection `D ≃ D'` of discrete spaces lifts to a biholomorphism `M × D ≃ₘ^ω M × D'`. -/
def prodDiscreteCongrRight {D' : Type*} [TopologicalSpace D'] [DiscreteTopology D']
    [ChartedSpace ℂ M] (e : D ≃ D') :
    (M × D) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (M × D') where
  toEquiv := (Equiv.refl M).prodCongr e
  contMDiff_toFun := contMDiff_to_prodDiscrete_iff.mpr
    ⟨continuous_id.prodMap continuous_of_discreteTopology,
      (isLocalDiffeomorph_fst_of_discreteTopology (M := M) (D := D)).contMDiff⟩
  contMDiff_invFun := contMDiff_to_prodDiscrete_iff.mpr
    ⟨continuous_id.prodMap continuous_of_discreteTopology,
      (isLocalDiffeomorph_fst_of_discreteTopology (M := M) (D := D')).contMDiff⟩

/-- Evaluating `prodDiscreteCongrRight` acts on the second coordinate by `e`. -/
@[simp]
theorem prodDiscreteCongrRight_apply {D' : Type*} [TopologicalSpace D'] [DiscreteTopology D']
    [ChartedSpace ℂ M] (e : D ≃ D') (p : M × D) :
    prodDiscreteCongrRight e p = (p.1, e p.2) := by
  rfl

end ProdDiscrete

end NumberField.IdelicZeta.QuasiCharSurface
