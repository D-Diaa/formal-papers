/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P1.ExpSchwartzReal
public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Fourier.Pontryagin.Torus

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Smooth Functions on Compact Abelian Lie Groups and Circle Character Classifications

This module provides:
1. Topological group isomorphism
   `circleMulEquivUnitAddCircle : Circle ≃ₜ* Multiplicative UnitAddCircle` and classification of
   continuous homomorphisms $\mathbb{R} \to \mathbb{T}^1$ and $\mathbb{R} \to \mathbb{S}^1$.
2. The no-small-subgroups property of $\mathbb{T}^1$ (`no_small_subgroups_unitAddCircle`) and
   countability of the Pontryagin dual `K →ₜ* Circle` for any second-countable compact
   commutative topological group `K` (`countable_continuousMonoidHom_circle`).
3. The complex Fréchet space `SmoothTorusFin d Q` ($C^\infty(\mathbb{T}^d \times Q, \mathbb{C})$)
   of smooth $\mathbb{Z}^d$-periodic functions on $\mathbb{R}^d \times Q$, its canonical
   evaluation on $\mathbb{T}^d \times Q$ (`evalTorus`), affine pullback CLMs, and smooth
   compactly supported cutoff-lift CLMs into `ExpSchwartzTorusReal d Q`.

## Main declarations

- `circleMulEquivUnitAddCircle`: topological group isomorphism
  `Circle ≃ₜ* Multiplicative UnitAddCircle`.
- `exists_unique_hom_real_unitAddCircle`, `exists_unique_hom_real_circle`: classification of
  continuous one-parameter homomorphisms into $\mathbb{T}^1$ and $\mathbb{S}^1$.
- `no_small_subgroups_unitAddCircle`, `countable_continuousMonoidHom_circle`: no small subgroups
  of $\mathbb{T}^1$ and countability of continuous characters on second-countable compact groups.
- `SmoothTorusFin`, `SmoothTorusFin.isFrechetSpace`, `SmoothTorusFin.evalTorus`,
  `SmoothTorusFin.pullbackAffineCLM`, `SmoothTorusFin.mulSmoothCompactCLM`: Fréchet space
  $C^\infty(\mathbb{T}^d \times Q, \mathbb{C})$ and its core continuous linear operators.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function Set Topology
open scoped BoundedContinuousFunction ComplexOrder ContDiff NNReal Uniformity

namespace PeriodicSchauder

/-! ### Circle / `UnitAddCircle` isomorphism and continuous character classifications -/

/-- The canonical topological group isomorphism `Circle ≃ₜ* Multiplicative UnitAddCircle`
induced by `AddCircle.homeomorphCircle one_ne_zero`. -/
def circleMulEquivUnitAddCircle : Circle ≃ₜ* Multiplicative UnitAddCircle where
  toFun z := Multiplicative.ofAdd ((AddCircle.homeomorphCircle one_ne_zero).symm z)
  invFun t := AddCircle.homeomorphCircle one_ne_zero (Multiplicative.toAdd t)
  left_inv z := (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply z
  right_inv t := (AddCircle.homeomorphCircle one_ne_zero).symm_apply_apply (Multiplicative.toAdd t)
  map_mul' z w := by
    apply (AddCircle.homeomorphCircle one_ne_zero).injective
    have h1 : AddCircle.homeomorphCircle one_ne_zero
        (Multiplicative.toAdd (Multiplicative.ofAdd
          ((AddCircle.homeomorphCircle one_ne_zero).symm (z * w)))) = z * w :=
      (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply (z * w)
    have h2 : AddCircle.homeomorphCircle one_ne_zero
        (Multiplicative.toAdd (Multiplicative.ofAdd
          ((AddCircle.homeomorphCircle one_ne_zero).symm z) *
          Multiplicative.ofAdd ((AddCircle.homeomorphCircle one_ne_zero).symm w))) = z * w := by
      rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, AddCircle.homeomorphCircle_apply,
        AddCircle.toCircle_add, ← AddCircle.homeomorphCircle_apply one_ne_zero,
        ← AddCircle.homeomorphCircle_apply one_ne_zero,
        (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply,
        (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply]
    exact h1.trans h2.symm
  continuous_toFun := (AddCircle.homeomorphCircle one_ne_zero).symm.continuous
  continuous_invFun := (AddCircle.homeomorphCircle one_ne_zero).continuous

@[simp] theorem circleMulEquivUnitAddCircle_symm_apply (t : Multiplicative UnitAddCircle) :
    circleMulEquivUnitAddCircle.symm t = AddCircle.toCircle (Multiplicative.toAdd t) :=
  AddCircle.homeomorphCircle_apply one_ne_zero (Multiplicative.toAdd t)

@[simp] theorem circleMulEquivUnitAddCircle_toCircle (t : UnitAddCircle) :
    circleMulEquivUnitAddCircle (AddCircle.toCircle t) = Multiplicative.ofAdd t := by
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero t]
  exact circleMulEquivUnitAddCircle.apply_symm_apply (Multiplicative.ofAdd t)

/-- Every continuous additive homomorphism `φ : ℝ →+ UnitAddCircle` is of the form
`u ↦ ((v * u : ℝ) : UnitAddCircle)` for a unique `v : ℝ`. -/
theorem exists_unique_hom_real_unitAddCircle (φ : ℝ →+ UnitAddCircle) (hφ : Continuous φ) :
    ∃! v : ℝ, ∀ u : ℝ, φ u = ((v * u : ℝ) : UnitAddCircle) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨v₀, hv₀⟩ := QuotientAddGroup.mk_surjective (φ 1)
  let ψ : ℝ →+ UnitAddCircle :=
    { toFun := fun u ↦ φ u - ((v₀ * u : ℝ) : UnitAddCircle)
      map_zero' := by simp
      map_add' := fun u w ↦ by
        simp only [map_add, mul_add, QuotientAddGroup.mk_add]
        abel }
  have hψ_cont : Continuous ψ :=
    hφ.sub ((continuous_quot_mk).comp (continuous_const.mul continuous_id))
  have hψ_one : ψ 1 = 0 := by
    change φ 1 - ((v₀ * 1 : ℝ) : UnitAddCircle) = 0
    rw [mul_one, hv₀, sub_self]
  have hψ_ker : AddSubgroup.zmultiples (1 : ℝ) ≤ ψ.ker := by
    rintro x ⟨k, rfl⟩
    change ψ (k • (1 : ℝ)) = 0
    rw [map_zsmul, hψ_one, smul_zero]
  let ψbar : UnitAddCircle →+ UnitAddCircle := QuotientAddGroup.lift _ ψ hψ_ker
  have hψbar_cont : Continuous ψbar :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hψ_cont
  let χC : Circle →ₜ* Circle :=
    { toFun := fun z ↦ AddCircle.toCircle (ψbar ((AddCircle.homeomorphCircle one_ne_zero).symm z))
      map_one' := by
        have h0 : (AddCircle.homeomorphCircle one_ne_zero).symm 1 = 0 := by
          apply (AddCircle.homeomorphCircle one_ne_zero).injective
          rw [(AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply,
            AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero]
        rw [h0, map_zero, AddCircle.toCircle_zero]
      map_mul' := fun z w ↦ by
        have hm : (AddCircle.homeomorphCircle one_ne_zero).symm (z * w) =
            (AddCircle.homeomorphCircle one_ne_zero).symm z +
              (AddCircle.homeomorphCircle one_ne_zero).symm w := by
          have := map_mul circleMulEquivUnitAddCircle z w
          exact congrArg Multiplicative.toAdd this
        rw [hm, map_add, AddCircle.toCircle_add]
      continuous_toFun :=
        AddCircle.continuous_toCircle.comp
          (hψbar_cont.comp (AddCircle.homeomorphCircle one_ne_zero).symm.continuous) }
  obtain ⟨n, hn, -⟩ := χC.existsUnique_circle_eq_zpow
  have hφ_eq : ∀ u : ℝ, φ u = (((v₀ + (n : ℝ)) * u : ℝ) : UnitAddCircle) := fun u ↦ by
    have hstep : AddCircle.toCircle (ψ u) = AddCircle.toCircle (n • (u : UnitAddCircle)) := by
      have h1 := hn (AddCircle.toCircle (u : UnitAddCircle))
      have h2 : (AddCircle.homeomorphCircle one_ne_zero).symm
          (AddCircle.toCircle (u : UnitAddCircle)) = (u : UnitAddCircle) := by
        rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
        exact (AddCircle.homeomorphCircle one_ne_zero).symm_apply_apply _
      have h3 : χC (AddCircle.toCircle (u : UnitAddCircle)) = AddCircle.toCircle (ψ u) := by
        change AddCircle.toCircle (ψbar ((AddCircle.homeomorphCircle one_ne_zero).symm
          (AddCircle.toCircle (u : UnitAddCircle)))) = _
        rw [h2]; rfl
      rw [← h3, h1, AddCircle.toCircle_zsmul]
    have hψ_eq : ψ u = n • (u : UnitAddCircle) :=
      (AddCircle.homeomorphCircle one_ne_zero).injective (by
        simpa only [AddCircle.homeomorphCircle_apply] using hstep)
    have hns : n • (u : UnitAddCircle) = (((n : ℝ) * u : ℝ) : UnitAddCircle) := by
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    have hadd : φ u = ψ u + ((v₀ * u : ℝ) : UnitAddCircle) := by
      change φ u = φ u - ((v₀ * u : ℝ) : UnitAddCircle) + ((v₀ * u : ℝ) : UnitAddCircle)
      abel
    rw [hadd, hψ_eq, hns, ← QuotientAddGroup.mk_add]
    congr 1
    ring
  refine ⟨v₀ + (n : ℝ), hφ_eq, fun v hv ↦ ?_⟩
  by_contra hne
  have hdiff : v - (v₀ + (n : ℝ)) ≠ 0 := sub_ne_zero.mpr hne
  have hEq : ∀ u : ℝ, ((v * u : ℝ) : UnitAddCircle) = (((v₀ + (n : ℝ)) * u : ℝ) : UnitAddCircle) :=
    fun u ↦ (hv u).symm.trans (hφ_eq u)
  have hhalf := hEq ((2 * (v - (v₀ + (n : ℝ))))⁻¹)
  rw [QuotientAddGroup.eq_iff_sub_mem] at hhalf
  obtain ⟨k, hk⟩ := hhalf
  simp only [zsmul_eq_mul, mul_one] at hk
  have hval : v * (2 * (v - (v₀ + (n : ℝ))))⁻¹ -
      (v₀ + (n : ℝ)) * (2 * (v - (v₀ + (n : ℝ))))⁻¹ = 1 / 2 := by
    field_simp [hdiff]
  have hk_val : (k : ℝ) = 1 / 2 := by linarith
  have h2k : (2 : ℤ) * k = 1 := by
    have : ((2 * k : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-- Every continuous character `χ : Multiplicative ℝ →ₜ* Circle` is given by
`u ↦ exp (i * freq * u)` for a unique real frequency `freq : ℝ`. -/
theorem exists_unique_hom_real_circle (χ : Multiplicative ℝ →ₜ* Circle) :
    ∃! freq : ℝ, ∀ u : ℝ,
      (χ (Multiplicative.ofAdd u) : ℂ) = Complex.exp ((freq * u : ℝ) * Complex.I) := by
  let φ : ℝ →+ UnitAddCircle :=
    { toFun := fun u ↦
        Multiplicative.toAdd (circleMulEquivUnitAddCircle (χ (Multiplicative.ofAdd u)))
      map_zero' := by simp
      map_add' := fun u w ↦ by
        change Multiplicative.toAdd (circleMulEquivUnitAddCircle
          (χ (Multiplicative.ofAdd u * Multiplicative.ofAdd w))) = _
        rw [map_mul, map_mul, toAdd_mul] }
  have hφ_cont : Continuous φ :=
    circleMulEquivUnitAddCircle.continuous.comp χ.continuous
  obtain ⟨v, hv, hv_uniq⟩ := exists_unique_hom_real_unitAddCircle φ hφ_cont
  refine ⟨2 * Real.pi * v, fun u ↦ ?_, fun freq hfreq ↦ ?_⟩
  · have h1 : χ (Multiplicative.ofAdd u) = AddCircle.toCircle ((v * u : ℝ) : UnitAddCircle) := by
      have h2 := hv u
      have h3 : circleMulEquivUnitAddCircle (χ (Multiplicative.ofAdd u)) =
          Multiplicative.ofAdd ((v * u : ℝ) : UnitAddCircle) := h2
      have h4 := congrArg circleMulEquivUnitAddCircle.symm h3
      simpa using h4
    rw [h1]
    have htc := fourier_coe_apply (T := (1 : ℝ)) (n := 1) (x := v * u)
    rw [fourier_one] at htc
    rw [htc]
    congr 1
    push_cast
    ring
  · have hv' : ∀ u : ℝ, φ u = (((freq / (2 * Real.pi)) * u : ℝ) : UnitAddCircle) := fun u ↦ by
      apply (AddCircle.homeomorphCircle one_ne_zero).injective
      rw [AddCircle.homeomorphCircle_apply, AddCircle.homeomorphCircle_apply]
      apply Subtype.ext
      have h1 : (AddCircle.toCircle (φ u) : ℂ) = (χ (Multiplicative.ofAdd u) : ℂ) := by
        rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
        exact congrArg Subtype.val
          ((AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply (χ (Multiplicative.ofAdd u)))
      rw [h1, hfreq u]
      have htc := fourier_coe_apply (T := (1 : ℝ)) (n := 1) (x := freq / (2 * Real.pi) * u)
      rw [fourier_one] at htc
      rw [htc]
      congr 1
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 2 * Real.pi).ne'
      push_cast
      field_simp [hpi]
    have hveq : freq / (2 * Real.pi) = v := hv_uniq (freq / (2 * Real.pi)) hv'
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := (by positivity : 0 < 2 * Real.pi).ne'
    calc freq = 2 * Real.pi * (freq / (2 * Real.pi)) := by field_simp [hpi]
      _ = 2 * Real.pi * v := by rw [hveq]

/-- **No small subgroups of $\mathbb{T}^1$**: any additive subgroup of `UnitAddCircle` contained in
the image of `(-1/3, 1/3)` is trivial. -/
theorem no_small_subgroups_unitAddCircle (H : AddSubgroup UnitAddCircle)
    (hH : (H : Set UnitAddCircle) ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (-1 / 3 : ℝ) (1 / 3)) :
    H = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [AddSubgroup.mem_bot]
  obtain ⟨r, hr, rfl⟩ := hH hx
  by_contra hne
  have hr0 : r ≠ 0 := by
    intro h0; subst h0; exact hne rfl
  have hr_abs_pos : 0 < |r| := abs_pos.mpr hr0
  have hr_abs_lt : |r| < 1 / 3 := abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
  let k : ℕ := ⌈(1 / 3 : ℝ) / |r|⌉₊
  have hk_ge : (1 / 3 : ℝ) ≤ (k : ℝ) * |r| := (div_le_iff₀ hr_abs_pos).mp (Nat.le_ceil _)
  have hk_pos : 1 ≤ k := by
    have : 0 < (k : ℝ) := by nlinarith
    exact_mod_cast this
  have hk_lt : (k : ℝ) * |r| < 2 / 3 := by
    have hlt : ((k - 1 : ℕ) : ℝ) < (1 / 3 : ℝ) / |r| := by
      have := Nat.lt_ceil.mp (Nat.sub_lt hk_pos zero_lt_one)
      exact_mod_cast this
    have h1 : ((k - 1 : ℕ) : ℝ) * |r| < 1 / 3 := (lt_div_iff₀ hr_abs_pos).mp hlt
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk_pos
    rw [hcast] at h1
    nlinarith
  have hkx : k • (r : UnitAddCircle) ∈ H := H.nsmul_mem hx k
  obtain ⟨s, hs, hks⟩ := hH hkx
  have hmk : k • (r : UnitAddCircle) = (((k : ℝ) * r : ℝ) : UnitAddCircle) := by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  rw [hmk] at hks
  rw [QuotientAddGroup.eq_iff_sub_mem] at hks
  obtain ⟨m, hm⟩ := hks
  simp only [zsmul_eq_mul, mul_one] at hm
  have hs_abs : |s| < 1 / 3 := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
  have hkr_abs : |(k : ℝ) * r| = (k : ℝ) * |r| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  have hm_lt1 : |(m : ℝ)| < 1 := by
    have htri : |s - (k : ℝ) * r| ≤ |s| + |(k : ℝ) * r| := abs_sub _ _
    rw [hm]
    linarith
  have hm0 : m = 0 := by
    have habs_int : |m| < 1 := by exact_mod_cast hm_lt1
    exact Int.abs_lt_one_iff.mp habs_int
  subst hm0
  simp only [Int.cast_zero] at hm
  have hsr : s = (k : ℝ) * r := by linarith
  have : |s| = (k : ℝ) * |r| := by rw [hsr, hkr_abs]
  linarith

/-- Any nontrivial element `z ≠ 1` of the unit circle `Circle` has a natural power `z ^ n` at
distance at least `1` from `1`. -/
theorem exists_pow_dist_ge_one_of_ne_one {z : Circle} (hz : z ≠ 1) :
    ∃ n : ℕ, 1 ≤ ‖((z ^ n : Circle) : ℂ) - 1‖ := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let t : UnitAddCircle := (AddCircle.homeomorphCircle one_ne_zero).symm z
  let r : ℝ := (AddCircle.equivIco (1 : ℝ) 0 t : ℝ)
  have hr0 : 0 ≤ r := (AddCircle.equivIco (1 : ℝ) 0 t).2.1
  have hr1 : r < 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 t).2.2
  have htr : (r : UnitAddCircle) = t := (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply t
  have hz_eq : z = AddCircle.toCircle (r : UnitAddCircle) := by
    rw [htr, ← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact ((AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply z).symm
  have hr_pos : 0 < r := by
    rcases hr0.eq_or_lt with h0 | hpos
    · exfalso; apply hz; rw [hz_eq, ← h0]; simp
    · exact hpos
  let s : ℝ := min r (1 - r)
  have hs_pos : 0 < s := lt_min hr_pos (by linarith)
  have hs_le : s ≤ 1 / 2 := by
    dsimp only [s]
    rcases le_total r (1 - r) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  let n : ℕ := ⌈(1 / 4 : ℝ) / s⌉₊
  have hn_ge : (1 / 4 : ℝ) ≤ (n : ℝ) * s := (div_le_iff₀ hs_pos).mp (Nat.le_ceil _)
  have hn_pos : 1 ≤ n := by
    have : 0 < (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hn_lt : (n : ℝ) * s < 3 / 4 := by
    have hlt : ((n - 1 : ℕ) : ℝ) < (1 / 4 : ℝ) / s := by
      have := Nat.lt_ceil.mp (Nat.sub_lt hn_pos zero_lt_one)
      exact_mod_cast this
    have h1 : ((n - 1 : ℕ) : ℝ) * s < 1 / 4 := (lt_div_iff₀ hs_pos).mp hlt
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub hn_pos
    rw [hcast] at h1
    nlinarith
  refine ⟨n, ?_⟩
  have hzn : ((z ^ n : Circle) : ℂ) = Complex.exp (2 * Real.pi * ((n : ℝ) * r) * Complex.I) := by
    rw [hz_eq, ← AddCircle.toCircle_nsmul, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    have htc := fourier_coe_apply (T := (1 : ℝ)) (n := 1) (x := (n : ℝ) * r)
    rw [fourier_one] at htc
    rw [htc]
    congr 1; push_cast; ring
  have hcos_nonpos : Real.cos (2 * Real.pi * ((n : ℝ) * r)) ≤ 0 := by
    have hns_cos : Real.cos (2 * Real.pi * ((n : ℝ) * s)) ≤ 0 := by
      have hlo : Real.pi / 2 ≤ 2 * Real.pi * ((n : ℝ) * s) := by nlinarith [Real.pi_pos]
      have hhi : 2 * Real.pi * ((n : ℝ) * s) ≤ 3 * Real.pi / 2 := by nlinarith [Real.pi_pos]
      have h1 : Real.cos (2 * Real.pi * ((n : ℝ) * s)) =
          -Real.cos (2 * Real.pi * ((n : ℝ) * s) - Real.pi) := by
        rw [Real.cos_sub_pi]; ring
      rw [h1]
      have hnonneg : 0 ≤ Real.cos (2 * Real.pi * ((n : ℝ) * s) - Real.pi) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      linarith
    rcases le_total r (1 - r) with h | h
    · have hs_eq : s = r := min_eq_left h
      rwa [hs_eq] at hns_cos
    · have hs_eq : s = 1 - r := min_eq_right h
      have heq : 2 * Real.pi * ((n : ℝ) * r) =
          -(2 * Real.pi * ((n : ℝ) * s)) + (n : ℤ) * (2 * Real.pi) := by
        rw [hs_eq]; push_cast; ring
      rw [heq, Real.cos_add_int_mul_two_pi, Real.cos_neg]
      exact hns_cos
  have hre : (((z ^ n : Circle) : ℂ) - 1).re ≤ -1 := by
    rw [hzn, Complex.sub_re, Complex.one_re]
    have hce : (Complex.exp (2 * Real.pi * ((n : ℝ) * r) * Complex.I)).re =
        Real.cos (2 * Real.pi * ((n : ℝ) * r)) := by
      have : (2 * Real.pi * ((n : ℝ) * r) : ℂ) * Complex.I =
          ((2 * Real.pi * ((n : ℝ) * r) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_re]
    rw [hce]
    linarith
  have habs := Complex.abs_re_le_norm (((z ^ n : Circle) : ℂ) - 1)
  have h1 : 1 ≤ |(((z ^ n : Circle) : ℂ) - 1).re| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  exact h1.trans habs

/-- For any compact second-countable commutative topological group `K`, the Pontryagin dual
`K →ₜ* Circle` is countable. -/
theorem countable_continuousMonoidHom_circle (K : Type*) [CommGroup K] [TopologicalSpace K]
    [CompactSpace K] [SecondCountableTopology K] :
    Countable (K →ₜ* Circle) := by
  classical
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis K
  have : Countable B := hB_count.to_subtype
  have hcov : ∀ χ : K →ₜ* Circle,
      ∃ S : Finset (B × (ℚ × ℚ)),
        (∀ x : K, ∃ p ∈ S, x ∈ (p.1 : Set K)) ∧
        (∀ p ∈ S, ∀ x ∈ (p.1 : Set K),
          ‖(χ x : ℂ) - ((p.2.1 : ℝ) + (p.2.2 : ℝ) * Complex.I)‖ < 1 / 2) := fun χ ↦ by
    have hpt : ∀ x : K, ∃ (U : B) (q : ℚ × ℚ), x ∈ (U : Set K) ∧
        ∀ y ∈ (U : Set K), ‖(χ y : ℂ) - ((q.1 : ℝ) + (q.2 : ℝ) * Complex.I)‖ < 1 / 2 := fun x ↦ by
      obtain ⟨q1, hq1⟩ := exists_rat_btwn (show (χ x : ℂ).re - 1 / 12 < (χ x : ℂ).re + 1 / 12 by
        linarith)
      obtain ⟨q2, hq2⟩ := exists_rat_btwn (show (χ x : ℂ).im - 1 / 12 < (χ x : ℂ).im + 1 / 12 by
        linarith)
      let zq : ℂ := (q1 : ℝ) + (q2 : ℝ) * Complex.I
      have hdist_x : ‖(χ x : ℂ) - zq‖ < 1 / 4 := by
        have hre : |((χ x : ℂ) - zq).re| < 1 / 12 := by
          simp only [zq, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
            mul_one, sub_zero, add_zero]
          exact abs_lt.mpr ⟨by linarith [hq1.2], by linarith [hq1.1]⟩
        have him : |((χ x : ℂ) - zq).im| < 1 / 12 := by
          simp only [zq, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
            Complex.mul_im, Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im,
            mul_one, add_zero, zero_add]
          exact abs_lt.mpr ⟨by linarith [hq2.2], by linarith [hq2.1]⟩
        have hle := Complex.norm_le_abs_re_add_abs_im ((χ x : ℂ) - zq)
        linarith
      have hopen : IsOpen {y : K | ‖(χ y : ℂ) - zq‖ < 1 / 2} :=
        isOpen_lt ((continuous_subtype_val.comp χ.continuous).sub continuous_const).norm
          continuous_const
      obtain ⟨U, hUB, hxU, hUsub⟩ := hB_basis.isOpen_iff.mp hopen x (by
        change ‖(χ x : ℂ) - zq‖ < 1 / 2; linarith)
      exact ⟨⟨U, hUB⟩, (q1, q2), hxU, fun y hy ↦ hUsub hy⟩
    choose U q hxU hUbd using hpt
    have huniv : (Set.univ : Set K) ⊆ ⋃ x : K, (U x : Set K) := fun x _ ↦
      Set.mem_iUnion.mpr ⟨x, hxU x⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : K ↦ (U x : Set K))
      (fun x ↦ hB_basis.isOpen (U x).2) huniv
    refine ⟨t.image fun x ↦ (U x, q x), fun x ↦ ?_, fun p hp y hy ↦ ?_⟩
    · have hxmem := ht (Set.mem_univ x)
      simp only [Set.mem_iUnion] at hxmem
      obtain ⟨x₀, hx₀t, hxx₀⟩ := hxmem
      exact ⟨(U x₀, q x₀), Finset.mem_image_of_mem _ hx₀t, hxx₀⟩
    · obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hp
      exact hUbd x₀ y hy
  choose S hScov hSbd using hcov
  refine Function.Injective.countable (f := S) fun χ₁ χ₂ hEq ↦ ?_
  by_contra hne
  have hpt_ne : ∃ a : K, χ₁ a ≠ χ₂ a := by
    by_contra! hall
    exact hne (ContinuousMonoidHom.ext hall)
  obtain ⟨a, ha⟩ := hpt_ne
  let z : Circle := χ₁ a * (χ₂ a)⁻¹
  have hz : z ≠ 1 := by
    intro h1
    apply ha
    have := congrArg (· * χ₂ a) h1
    simpa [z, mul_assoc] using this
  obtain ⟨n, hn⟩ := exists_pow_dist_ge_one_of_ne_one hz
  have hdiff_ge : 1 ≤ ‖(χ₁ (a ^ n) : ℂ) - (χ₂ (a ^ n) : ℂ)‖ := by
    have hzn : z ^ n = χ₁ (a ^ n) * (χ₂ (a ^ n))⁻¹ := by
      simp [z, mul_pow, map_pow, inv_pow]
    have hmul : ((z ^ n : Circle) : ℂ) - 1 =
        ((χ₁ (a ^ n) : ℂ) - (χ₂ (a ^ n) : ℂ)) * (((χ₂ (a ^ n))⁻¹ : Circle) : ℂ) := by
      rw [hzn, Circle.coe_mul, sub_mul]
      congr 1
      have h1 : ((χ₂ (a ^ n) : Circle) : ℂ) * (((χ₂ (a ^ n))⁻¹ : Circle) : ℂ) = 1 := by
        rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
      exact h1.symm
    have hnorm := congrArg (‖·‖) hmul
    rw [norm_mul, Circle.norm_coe, mul_one] at hnorm
    linarith
  obtain ⟨p, hp1, hx1⟩ := hScov χ₁ (a ^ n)
  have hp2 : p ∈ S χ₂ := hEq ▸ hp1
  have hb1 := hSbd χ₁ p hp1 (a ^ n) hx1
  have hb2 := hSbd χ₂ p hp2 (a ^ n) hx1
  have htri : ‖(χ₁ (a ^ n) : ℂ) - (χ₂ (a ^ n) : ℂ)‖ ≤
      ‖(χ₁ (a ^ n) : ℂ) - ((p.2.1 : ℝ) + (p.2.2 : ℝ) * Complex.I)‖ +
        ‖(χ₂ (a ^ n) : ℂ) - ((p.2.1 : ℝ) + (p.2.2 : ℝ) * Complex.I)‖ := by
    calc ‖(χ₁ (a ^ n) : ℂ) - (χ₂ (a ^ n) : ℂ)‖
        = ‖((χ₁ (a ^ n) : ℂ) - ((p.2.1 : ℝ) + (p.2.2 : ℝ) * Complex.I)) -
            ((χ₂ (a ^ n) : ℂ) - ((p.2.1 : ℝ) + (p.2.2 : ℝ) * Complex.I))‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  linarith

/-! ### The Fréchet space `SmoothTorusFin d Q` ($C^\infty(\mathbb{T}^d \times Q, \mathbb{C})$) -/

/-- The Fréchet space $C^\infty(\mathbb{T}^d \times Q, \mathbb{C})$ of smooth
$\mathbb{Z}^d$-periodic functions on $\mathbb{R}^d \times Q$. -/
structure SmoothTorusFin (d : ℕ) (Q : Type*) [Fintype Q] where
  /-- Underlying $\mathbb{Z}^d$-periodic function on $\mathbb{R}^d \times Q$. -/
  toFun : (Fin d → ℝ) → Q → ℂ
  /-- $\mathbb{Z}^d$-periodicity in the torus-lift coordinates. -/
  periodic' : ∀ (z : Fin d → ℝ) (k : Fin d → ℤ) (q : Q),
    toFun (fun i ↦ z i + (k i : ℝ)) q = toFun z q
  /-- Smoothness in `z` for each discrete component `q : Q`. -/
  smooth' : ∀ q : Q, ContDiff ℝ ∞ (fun z : Fin d → ℝ ↦ toFun z q)

namespace SmoothTorusFin

section BasicAPI

variable {d : ℕ} {Q : Type*} [Fintype Q]

/-- The smooth slice `z ↦ f.toFun z q` for a fixed component `q : Q`. -/
abbrev slice (f : SmoothTorusFin d Q) (q : Q) : (Fin d → ℝ) → ℂ :=
  fun z ↦ f.toFun z q

@[ext]
theorem ext {f g : SmoothTorusFin d Q} (h : ∀ z q, f.toFun z q = g.toFun z q) : f = g := by
  cases f; cases g; congr; funext z q; exact h z q

theorem smooth (f : SmoothTorusFin d Q) (q : Q) (n : ℕ∞) : ContDiff ℝ n (f.slice q) :=
  (f.smooth' q).of_le (WithTop.coe_le_coe.2 le_top)

/-- Every derivative of a smooth $\mathbb{Z}^d$-periodic function is globally bounded. -/
theorem exists_deriv_bound (f : SmoothTorusFin d Q) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Q) (z : Fin d → ℝ), ‖iteratedFDeriv ℝ m (f.slice q) z‖ ≤ C := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hq_bdd : ∀ q : Q, ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Fin d → ℝ,
      ‖iteratedFDeriv ℝ m (f.slice q) z‖ ≤ M := fun q ↦ by
    have hcont : Continuous (fun z : Fin d → ℝ ↦ ‖iteratedFDeriv ℝ m (f.slice q) z‖) :=
      ((f.smooth' q).continuous_iteratedFDeriv (mod_cast le_top)).norm
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun z ↦ ?_⟩
    let k : Fin d → ℤ := fun i ↦ -⌊z i⌋
    let z' : Fin d → ℝ := fun i ↦ z i + (k i : ℝ)
    have hz' : z' ∈ Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := fun i _ ↦ by
      simp only [z', k, Int.cast_neg, Set.mem_Icc]
      exact ⟨by linarith [Int.floor_le (z i)], by linarith [Int.lt_floor_add_one (z i)]⟩
    have hshift : iteratedFDeriv ℝ m (f.slice q) z' = iteratedFDeriv ℝ m (f.slice q) z := by
      let a₀ : Fin d → ℝ := fun i ↦ (k i : ℝ)
      have heq : f.slice q = fun x ↦ f.slice q (x + a₀) := funext fun x ↦ (f.periodic' x k q).symm
      calc iteratedFDeriv ℝ m (f.slice q) z' = iteratedFDeriv ℝ m (f.slice q) (z + a₀) := rfl
        _ = iteratedFDeriv ℝ m (fun x ↦ f.slice q (x + a₀)) z :=
            (iteratedFDeriv_comp_add_right m a₀ z).symm
        _ = iteratedFDeriv ℝ m (f.slice q) z := by rw [← heq]
    rw [← hshift]
    have hb := hM z' hz'
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
    exact hb.trans (le_max_left _ _)
  choose M hM0 hM using hq_bdd
  refine ⟨∑ q : Q, M q, Finset.sum_nonneg fun q _ ↦ hM0 q, fun q z ↦ ?_⟩
  exact (hM q z).trans (Finset.single_le_sum (fun q' _ ↦ hM0 q') (Finset.mem_univ q))

/-- Auxiliary `C^m`-seminorm value on `SmoothTorusFin d Q`. -/
def seminormAux (m : ℕ) (f : SmoothTorusFin d Q) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ (q : Q) (z : Fin d → ℝ), ‖iteratedFDeriv ℝ m (f.slice q) z‖ ≤ C}

theorem seminormAux_nonneg (m : ℕ) (f : SmoothTorusFin d Q) : 0 ≤ f.seminormAux m :=
  le_csInf (f.exists_deriv_bound m) fun _ h ↦ h.1

theorem le_seminormAux (m : ℕ) (f : SmoothTorusFin d Q) (q : Q) (z : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ m (f.slice q) z‖ ≤ f.seminormAux m :=
  le_csInf (f.exists_deriv_bound m) fun _ h ↦ h.2 q z

theorem seminormAux_le_bound (m : ℕ) (f : SmoothTorusFin d Q) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (q : Q) (z : Fin d → ℝ), ‖iteratedFDeriv ℝ m (f.slice q) z‖ ≤ C) :
    f.seminormAux m ≤ C :=
  csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hC, h⟩

instance instZero : Zero (SmoothTorusFin d Q) where
  zero :=
    { toFun := fun _ _ ↦ 0
      periodic' := fun _ _ _ ↦ rfl
      smooth' := fun _ ↦ contDiff_const }

instance instInhabited : Inhabited (SmoothTorusFin d Q) := ⟨0⟩

@[simp] theorem zero_toFun (z : Fin d → ℝ) (q : Q) : (0 : SmoothTorusFin d Q).toFun z q = 0 := rfl

instance instAdd : Add (SmoothTorusFin d Q) where
  add f g :=
    { toFun := fun z q ↦ f.toFun z q + g.toFun z q
      periodic' := fun z k q ↦ by rw [f.periodic', g.periodic']
      smooth' := fun q ↦ (f.smooth' q).add (g.smooth' q) }

@[simp] theorem add_toFun (f g : SmoothTorusFin d Q) (z : Fin d → ℝ) (q : Q) :
    (f + g).toFun z q = f.toFun z q + g.toFun z q := rfl

instance instNeg : Neg (SmoothTorusFin d Q) where
  neg f :=
    { toFun := fun z q ↦ -f.toFun z q
      periodic' := fun z k q ↦ by rw [f.periodic']
      smooth' := fun q ↦ (f.smooth' q).neg }

@[simp] theorem neg_toFun (f : SmoothTorusFin d Q) (z : Fin d → ℝ) (q : Q) :
    (-f).toFun z q = -f.toFun z q := rfl

instance instSub : Sub (SmoothTorusFin d Q) where
  sub f g :=
    { toFun := fun z q ↦ f.toFun z q - g.toFun z q
      periodic' := fun z k q ↦ by rw [f.periodic', g.periodic']
      smooth' := fun q ↦ (f.smooth' q).sub (g.smooth' q) }

@[simp] theorem sub_toFun (f g : SmoothTorusFin d Q) (z : Fin d → ℝ) (q : Q) :
    (f - g).toFun z q = f.toFun z q - g.toFun z q := rfl

section SMul

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]

instance instSMul : SMul 𝕜 (SmoothTorusFin d Q) where
  smul c f :=
    { toFun := fun z q ↦ c • f.toFun z q
      periodic' := fun z k q ↦ by rw [f.periodic']
      smooth' := fun q ↦ (f.smooth' q).const_smul c }

@[simp] theorem smul_toFun (c : 𝕜) (f : SmoothTorusFin d Q) (z : Fin d → ℝ) (q : Q) :
    (c • f).toFun z q = c • f.toFun z q := rfl

end SMul

instance instNSMul : SMul ℕ (SmoothTorusFin d Q) where
  smul n f :=
    { toFun := fun z q ↦ n • f.toFun z q
      periodic' := fun z k q ↦ by rw [f.periodic']
      smooth' := fun q ↦ (f.smooth' q).const_smul n }

instance instZSMul : SMul ℤ (SmoothTorusFin d Q) where
  smul n f :=
    { toFun := fun z q ↦ n • f.toFun z q
      periodic' := fun z k q ↦ by rw [f.periodic']
      smooth' := fun q ↦ (f.smooth' q).const_smul n }

theorem toFun_injective : Function.Injective (toFun : SmoothTorusFin d Q → _) :=
  fun _ _ h ↦ ext fun z q ↦ congrFun (congrFun h z) q

instance instAddCommGroup : AddCommGroup (SmoothTorusFin d Q) :=
  toFun_injective.addCommGroup toFun rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    Module 𝕜 (SmoothTorusFin d Q) :=
  toFun_injective.module 𝕜
    { toFun := toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

instance instIsScalarTower {𝕜 𝕜' : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    [NormedField 𝕜'] [NormedSpace 𝕜' ℂ] [SMulCommClass ℝ 𝕜' ℂ] [SMul 𝕜 𝕜']
    [IsScalarTower 𝕜 𝕜' ℂ] : IsScalarTower 𝕜 𝕜' (SmoothTorusFin d Q) where
  smul_assoc a b f := ext fun z q ↦ smul_assoc a b (f.toFun z q)

end BasicAPI

/-! #### Seminorms and Fréchet topology -/

/-- The `C^m`-seminorm on `SmoothTorusFin d Q`. -/
def seminorm (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    (d : ℕ) (Q : Type*) [Fintype Q] (m : ℕ) : Seminorm 𝕜 (SmoothTorusFin d Q) :=
  Seminorm.ofSMulLE (seminormAux m)
    (le_antisymm (seminormAux_le_bound m 0 le_rfl fun q z ↦ by
      rw [show (0 : SmoothTorusFin d Q).slice q = fun _ ↦ (0 : ℂ) from rfl,
        ExpSchwartzTorusReal.iteratedFDeriv_zero_eq_zero, norm_zero])
      (seminormAux_nonneg m 0))
    (fun f g ↦ seminormAux_le_bound m (f + g)
      (add_nonneg (seminormAux_nonneg m f) (seminormAux_nonneg m g)) fun q z ↦ by
        have hadd : iteratedFDeriv ℝ m ((f + g).slice q) z =
            iteratedFDeriv ℝ m (f.slice q) z + iteratedFDeriv ℝ m (g.slice q) z :=
          iteratedFDeriv_add_apply ((f.smooth q m).contDiffAt) ((g.smooth q m).contDiffAt)
        rw [hadd]
        exact (norm_add_le _ _).trans
          (add_le_add (f.le_seminormAux m q z) (g.le_seminormAux m q z)))
    (fun c f ↦ seminormAux_le_bound m (c • f)
      (mul_nonneg (norm_nonneg c) (seminormAux_nonneg m f)) fun q z ↦ by
        have hsmul : iteratedFDeriv ℝ m ((c • f).slice q) z =
            c • iteratedFDeriv ℝ m (f.slice q) z :=
          iteratedFDeriv_const_smul_apply ((f.smooth q m).contDiffAt)
        rw [hsmul, norm_smul]
        exact mul_le_mul_of_nonneg_left (f.le_seminormAux m q z) (norm_nonneg c))

/-- The countable `C^m`-seminorm family on `SmoothTorusFin d Q`. -/
def seminormFamily (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    (d : ℕ) (Q : Type*) [Fintype Q] : SeminormFamily 𝕜 (SmoothTorusFin d Q) ℕ :=
  fun m ↦ seminorm 𝕜 d Q m

section TopologyAPI

variable {d : ℕ} {Q : Type*} [Fintype Q]

theorem le_seminorm (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    (m : ℕ) (f : SmoothTorusFin d Q) (q : Q) (z : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ m (f.slice q) z‖ ≤ seminorm 𝕜 d Q m f :=
  f.le_seminormAux m q z

theorem seminorm_le_bound (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    (m : ℕ) (f : SmoothTorusFin d Q) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (q : Q) (z : Fin d → ℝ), ‖iteratedFDeriv ℝ m (f.slice q) z‖ ≤ C) :
    seminorm 𝕜 d Q m f ≤ C :=
  f.seminormAux_le_bound m hC h

theorem norm_toFun_le_seminorm (f : SmoothTorusFin d Q) (z : Fin d → ℝ) (q : Q) :
    ‖f.toFun z q‖ ≤ seminorm ℂ d Q 0 f := by
  simpa [slice, norm_iteratedFDeriv_zero] using le_seminorm ℂ 0 f q z

@[simp] theorem seminormFamily_apply (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    [SMulCommClass ℝ 𝕜 ℂ] (m : ℕ) (f : SmoothTorusFin d Q) :
    seminormFamily 𝕜 d Q m f = seminorm 𝕜 d Q m f := rfl

instance instUniformSpace : UniformSpace (SmoothTorusFin d Q) :=
  (seminormFamily ℝ d Q).addGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup (SmoothTorusFin d Q) :=
  (seminormFamily ℝ d Q).addGroupFilterBasis.isUniformAddGroup

theorem withSeminorms (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    WithSeminorms (seminormFamily 𝕜 d Q) := by
  have hR : WithSeminorms (seminormFamily ℝ d Q) := ⟨rfl⟩
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hR ⊢
  rw [hR]
  exact iInf_congr fun _ ↦ rfl

instance instContinuousSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    ContinuousSMul 𝕜 (SmoothTorusFin d Q) :=
  (withSeminorms (d := d) (Q := Q) 𝕜).continuousSMul

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (SmoothTorusFin d Q) :=
  (withSeminorms ℝ).toLocallyConvexSpace

instance instFirstCountableTopology : FirstCountableTopology (SmoothTorusFin d Q) :=
  (withSeminorms ℝ).firstCountableTopology

/-- Point evaluation is continuous on `SmoothTorusFin d Q`. -/
theorem continuous_eval (z : Fin d → ℝ) (q : Q) :
    Continuous (fun f : SmoothTorusFin d Q ↦ f.toFun z q) := by
  let ev : SmoothTorusFin d Q →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f.toFun z q
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine WithSeminorms.continuous_of_isBounded (withSeminorms ℂ) (norm_withSeminorms ℂ ℂ) ev
    fun _ ↦ ⟨{0}, 1, ?_⟩
  rw [Finset.sup_singleton, one_smul]
  refine Seminorm.le_def.2 fun f ↦ ?_
  change ‖f.toFun z q‖ ≤ seminorm ℂ d Q 0 f
  exact norm_toFun_le_seminorm f z q

instance instT2Space : T2Space (SmoothTorusFin d Q) := by
  refine ⟨fun f g hfg ↦ ?_⟩
  have hne : ∃ z q, f.toFun z q ≠ g.toFun z q := by
    by_contra! hall
    exact hfg (ext hall)
  obtain ⟨z, q, hzq⟩ := hne
  obtain ⟨U, V, hU, hV, hfU, hgV, hdisj⟩ := t2_separation hzq
  exact ⟨_, _, hU.preimage (continuous_eval z q), hV.preimage (continuous_eval z q),
    hfU, hgV, hdisj.preimage _⟩

private def derivBCF (m : ℕ) (q : Q) (f : SmoothTorusFin d Q) :
    (Fin d → ℝ) →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ Fin d → ℝ) ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z ↦ iteratedFDeriv ℝ m (f.slice q) z,
      (f.smooth' q).continuous_iteratedFDeriv (mod_cast le_top)⟩
    (2 * seminorm ℝ d Q m f) fun z₁ z₂ ↦ by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by
        have h1 := le_seminorm ℝ m f q z₁
        have h2 := le_seminorm ℝ m f q z₂
        change ‖iteratedFDeriv ℝ m (f.slice q) z₁‖ + ‖iteratedFDeriv ℝ m (f.slice q) z₂‖ ≤ _
        linarith)

private theorem norm_derivBCF_le (m : ℕ) (q : Q) (f : SmoothTorusFin d Q) :
    ‖derivBCF m q f‖ ≤ seminorm ℝ d Q m f := by
  rw [BoundedContinuousFunction.norm_le (apply_nonneg _ _)]
  intro z
  exact le_seminorm ℝ m f q z

private def derivPiLM :
    SmoothTorusFin d Q →ₗ[ℝ]
      ∀ (mq : ℕ × Q),
        (Fin d → ℝ) →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin mq.1 ↦ Fin d → ℝ) ℂ where
  toFun f mq := derivBCF mq.1 mq.2 f
  map_add' f g := funext fun ⟨m, q⟩ ↦ by
    ext z v
    have hadd := iteratedFDeriv_add_apply ((f.smooth q m).contDiffAt) ((g.smooth q m).contDiffAt)
      (x := z) (i := m)
    change (iteratedFDeriv ℝ m (f.slice q + g.slice q) z) v =
      (iteratedFDeriv ℝ m (f.slice q) z) v + (iteratedFDeriv ℝ m (g.slice q) z) v
    rw [hadd, add_apply]
  map_smul' c f := funext fun ⟨m, q⟩ ↦ by
    ext z v
    have hsmul := iteratedFDeriv_const_smul_apply ((f.smooth q m).contDiffAt) (a := c)
      (x := z) (i := m)
    change (iteratedFDeriv ℝ m (c • f.slice q) z) v =
      c • (iteratedFDeriv ℝ m (f.slice q) z) v
    rw [hsmul, smul_apply]

private theorem isUniformInducing_derivPiLM :
    IsUniformInducing (derivPiLM (d := d) (Q := Q)) := by
  let E_pi := fun mq : ℕ × Q ↦
    (Fin d → ℝ) →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin mq.1 ↦ Fin d → ℝ) ℂ
  have hpi := (withSeminorms_pi (𝕜 := ℝ) (E := E_pi)
    fun mq ↦ norm_withSeminorms ℝ (E_pi mq)).congr_equiv (Equiv.sigmaPUnit (ℕ × Q)).symm
  have hind := withSeminorms (d := d) (Q := Q) ℝ
  have hnhds : 𝓝 (0 : SmoothTorusFin d Q) = (𝓝 (0 : ∀ mq, E_pi mq)).comap derivPiLM := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hind,
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hpi, Filter.comap_iInf]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun ⟨m, q⟩ ↦ iInf_le_of_le m ?_
      rw [Filter.comap_comap]
      intro s hs
      rw [Filter.mem_comap] at hs ⊢
      obtain ⟨t, ht, hts⟩ := hs
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
      refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun x hx ↦ hts (hball ?_)⟩
      simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (apply_nonneg _ _)] at hx
      change dist ‖derivBCF m q x‖ 0 < ε
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      exact lt_of_le_of_lt (norm_derivBCF_le m q x) hx
    · refine le_iInf fun m ↦ ?_
      intro s hs
      rw [Filter.mem_comap] at hs
      obtain ⟨t, ht, hts⟩ := hs
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
      have hmem_pi : {x : SmoothTorusFin d Q | ∀ q : Q, ‖derivBCF m q x‖ < ε / 2} ∈
          ⨅ mq : ℕ × Q, Filter.comap derivPiLM
            (Filter.comap (fun f : ∀ mq, E_pi mq ↦ ‖f mq‖) (𝓝 (0 : ℝ))) := by
        have hEq : {x : SmoothTorusFin d Q | ∀ q : Q, ‖derivBCF m q x‖ < ε / 2} =
            ⋂ q : Q, derivPiLM ⁻¹'
              ((fun f : ∀ mq, E_pi mq ↦ ‖f (m, q)‖) ⁻¹' Metric.ball 0 (ε / 2)) := by
          ext x
          simp [Metric.mem_ball, derivPiLM]
        rw [hEq]
        exact Filter.iInter_mem.mpr fun q ↦ Filter.mem_iInf_of_mem (m, q)
          (Filter.preimage_mem_comap (Filter.preimage_mem_comap
            (Metric.ball_mem_nhds 0 (half_pos hε))))
      refine Filter.mem_of_superset hmem_pi fun x hx ↦ hts (hball ?_)
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _),
        seminormFamily_apply]
      have hle : seminorm ℝ d Q m x ≤ ε / 2 := by
        refine seminorm_le_bound ℝ m x (half_pos hε).le fun q z ↦ ?_
        have hq : ‖derivBCF m q x‖ < ε / 2 := hx q
        exact ((derivBCF m q x).norm_coe_le_norm z).trans hq.le
      linarith
  rw [isUniformInducing_iff_uniformSpace]
  apply UniformSpace.ext
  change Filter.comap (Prod.map derivPiLM derivPiLM) (𝓤 _) = 𝓤 (SmoothTorusFin d Q)
  rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_zero, Filter.comap_comap]
  conv_rhs => rw [hnhds, Filter.comap_comap]
  congr 1
  funext ⟨f, g⟩
  exact (map_sub derivPiLM g f).symm

/-- `SmoothTorusFin d Q` is a complete uniform space. -/
instance instCompleteSpace : CompleteSpace (SmoothTorusFin d Q) := by
  refine ⟨fun {l} hl ↦ ?_⟩
  have := hl.1
  have huni := isUniformInducing_derivPiLM (d := d) (Q := Q)
  obtain ⟨g, hg⟩ := CompleteSpace.complete (hl.map huni.uniformContinuous)
  have hderiv (m : ℕ) (q : Q) :
      TendstoUniformly (fun f : SmoothTorusFin d Q ↦ iteratedFDeriv ℝ m (f.slice q))
        (g (m, q)) l :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (tendsto_pi_nhds.1 hg (m, q))
  let h : (Fin d → ℝ) → Q → ℂ := fun z q ↦ (g (0, q) z).curry0
  have hlim (z : Fin d → ℝ) (q : Q) :
      Tendsto (fun f : SmoothTorusFin d Q ↦ f.toFun z q) l (𝓝 (h z q)) := by
    simpa [Function.comp_def, h, slice] using
      ((continuousMultilinearCurryFin0 ℝ (Fin d → ℝ) ℂ).continuous.tendsto _).comp
        ((hderiv 0 q).tendsto_at z)
  have hper : ∀ (z : Fin d → ℝ) (k : Fin d → ℤ) (q : Q),
      h (fun i ↦ z i + (k i : ℝ)) q = h z q := fun z k q ↦ by
    have h1 := hlim (fun i ↦ z i + (k i : ℝ)) q
    have h2 := hlim z q
    have heq : (fun f : SmoothTorusFin d Q ↦ f.toFun (fun i ↦ z i + (k i : ℝ)) q) =
        fun f ↦ f.toFun z q := funext fun f ↦ f.periodic' z k q
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hp (q : Q) : HasFTaylorSeriesUpTo (⊤ : ℕ∞) (fun z : Fin d → ℝ ↦ h z q)
      (fun z m ↦ g (m, q) z) :=
    .of_tendstoLocallyUniformly (fun f ↦ (f.smooth q ⊤).ftaylorSeries)
      (fun m _ ↦ (hderiv m q).tendstoLocallyUniformly) (fun z ↦ hlim z q)
  let f₀ : SmoothTorusFin d Q :=
    { toFun := h
      periodic' := hper
      smooth' := fun q ↦ (hp q).contDiff }
  have hf₀ : derivPiLM f₀ = g := funext fun ⟨m, q⟩ ↦ by
    ext z : 1
    exact ((hp q).eq_iteratedFDeriv (mod_cast le_top) z).symm
  exact ⟨f₀, huni.isInducing.tendsto_nhds_iff.2 (hf₀ ▸ hg)⟩

/-- `SmoothTorusFin d Q` is a complex Fréchet space. -/
theorem isFrechetSpace : IsFrechetSpace ℂ (SmoothTorusFin d Q) :=
  IsFrechetSpace.of_withSeminorms (withSeminorms ℂ)

instance instBarrelledSpace : BarrelledSpace ℂ (SmoothTorusFin d Q) :=
  isFrechetSpace.barrelledSpace

instance instBornologicalSpace : BornologicalSpace ℂ (SmoothTorusFin d Q) :=
  let _ : IsFrechetSpace ℂ (SmoothTorusFin d Q) := isFrechetSpace
  FirstCountableTopology.instBornologicalSpace

instance instWebbedSpace : WebbedSpace ℂ (SmoothTorusFin d Q) :=
  isFrechetSpace.webbedSpace

/-! #### Evaluation on $\mathbb{T}^d \times Q$ and continuous linear operators -/

/-- Canonical evaluation of `f : SmoothTorusFin d Q` at a point of
`Multiplicative (UnitAddTorus (Fin d)) × Q`. -/
def evalTorus (f : SmoothTorusFin d Q) (t : Multiplicative (UnitAddTorus (Fin d)) × Q) : ℂ :=
  f.toFun (fun i ↦ ((Multiplicative.toAdd t.1) i).out) t.2

/-- `evalTorus` agrees with `toFun` on any real lift `z : Fin d → ℝ`. -/
theorem evalTorus_mk (f : SmoothTorusFin d Q) (z : Fin d → ℝ) (q : Q) :
    f.evalTorus (Multiplicative.ofAdd (fun i ↦ (z i : UnitAddCircle)), q) = f.toFun z q := by
  have heq : ((fun i ↦ (z i : UnitAddCircle)) : UnitAddTorus (Fin d)) =
      fun i ↦ (((((fun j ↦ (z j : UnitAddCircle)) : UnitAddTorus (Fin d)) i).out : ℝ) :
        UnitAddCircle) := by
    ext i; simp
  obtain ⟨m, hm⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.mp heq
  unfold evalTorus
  change f.toFun (fun i ↦ ((z i : UnitAddCircle)).out) q = f.toFun z q
  have hfun : (fun i ↦ ((z i : UnitAddCircle)).out) = fun i ↦ z i + (m i : ℝ) := hm
  rw [hfun]
  exact f.periodic' z m q

/-- Point evaluation `f ↦ f.evalTorus t` is continuous on `SmoothTorusFin d Q`. -/
theorem continuous_evalTorus (t : Multiplicative (UnitAddTorus (Fin d)) × Q) :
    Continuous (fun f : SmoothTorusFin d Q ↦ f.evalTorus t) :=
  continuous_eval (fun i ↦ ((Multiplicative.toAdd t.1) i).out) t.2

end TopologyAPI

/-- Continuous linear pullback on `SmoothTorusFin` along an integer-lattice-preserving affine map
`(z, q) ↦ (A z + a, τ q)`. -/
def pullbackAffineCLM {d₁ d₂ : ℕ} {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (A : (Fin d₁ → ℝ) →L[ℝ] (Fin d₂ → ℝ))
    (hA : ∀ k : Fin d₁ → ℤ, ∃ k' : Fin d₂ → ℤ, A (fun i ↦ (k i : ℝ)) = fun j ↦ (k' j : ℝ))
    (a : Fin d₂ → ℝ) (τ : Q₁ → Q₂) :
    SmoothTorusFin d₂ Q₂ →L[ℂ] SmoothTorusFin d₁ Q₁ := by
  let mapFun : SmoothTorusFin d₂ Q₂ → SmoothTorusFin d₁ Q₁ := fun f ↦
    { toFun := fun z q ↦ f.toFun (A z + a) (τ q)
      periodic' := fun z k q ↦ by
        obtain ⟨k', hk'⟩ := hA k
        have hadd : (fun i ↦ z i + (k i : ℝ)) = z + fun i ↦ (k i : ℝ) := rfl
        rw [hadd, map_add, hk']
        have heq : A z + (fun j ↦ (k' j : ℝ)) + a = fun j ↦ (A z + a) j + (k' j : ℝ) :=
          funext fun j ↦ by simp only [Pi.add_apply]; ring
        rw [heq]
        exact f.periodic' (A z + a) k' (τ q)
      smooth' := fun q ↦
        (f.smooth' (τ q)).comp (A.contDiff.add contDiff_const) }
  let lm : SmoothTorusFin d₂ Q₂ →ₗ[ℂ] SmoothTorusFin d₁ Q₁ :=
    { toFun := mapFun
      map_add' := fun _ _ ↦ ext fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ _ ↦ rfl }
  refine ContinuousLinearMap.mk lm ?_
  refine WithSeminorms.continuous_of_isBounded (withSeminorms ℂ) (withSeminorms ℂ) lm fun m ↦ ?_
  let C : ℝ≥0 := ⟨‖A‖ ^ m, by positivity⟩
  refine ⟨{m}, C, ?_⟩
  rw [Finset.sup_singleton]
  refine Seminorm.le_def.2 fun f ↦ ?_
  change seminorm ℂ d₁ Q₁ m (mapFun f) ≤ (C : ℝ) * seminorm ℂ d₂ Q₂ m f
  refine seminorm_le_bound ℂ m (mapFun f) (mul_nonneg C.2 (apply_nonneg _ _)) fun q z ↦ ?_
  let g : (Fin d₂ → ℝ) → ℂ := fun y ↦ f.slice (τ q) (y + a)
  have hg : ContDiff ℝ ∞ g := (f.smooth' (τ q)).comp (contDiff_id.add contDiff_const)
  have hcomp : (mapFun f).slice q = g ∘ A := rfl
  rw [hcomp]
  have hD := A.norm_iteratedFDeriv_comp_right_le hg z (i := m) (WithTop.coe_le_coe.2 le_top)
  have hDg : iteratedFDeriv ℝ m g (A z) = iteratedFDeriv ℝ m (f.slice (τ q)) (A z + a) :=
    iteratedFDeriv_comp_add_right m a (A z)
  rw [hDg] at hD
  calc ‖iteratedFDeriv ℝ m (g ∘ A) z‖
      ≤ ‖iteratedFDeriv ℝ m (f.slice (τ q)) (A z + a)‖ * ‖A‖ ^ m := hD
    _ = (C : ℝ) * ‖iteratedFDeriv ℝ m (f.slice (τ q)) (A z + a)‖ := mul_comm _ _
    _ ≤ (C : ℝ) * seminorm ℂ d₂ Q₂ m f :=
        mul_le_mul_of_nonneg_left (le_seminorm ℂ m f (τ q) (A z + a)) C.2

@[simp] theorem pullbackAffineCLM_toFun {d₁ d₂ : ℕ} {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (A : (Fin d₁ → ℝ) →L[ℝ] (Fin d₂ → ℝ))
    (hA : ∀ k : Fin d₁ → ℤ, ∃ k' : Fin d₂ → ℤ, A (fun i ↦ (k i : ℝ)) = fun j ↦ (k' j : ℝ))
    (a : Fin d₂ → ℝ) (τ : Q₁ → Q₂) (f : SmoothTorusFin d₂ Q₂) (z : Fin d₁ → ℝ) (q : Q₁) :
    (pullbackAffineCLM A hA a τ f).toFun z q = f.toFun (A z + a) (τ q) := rfl

/-- Bundled continuous linear map multiplying a smooth periodic function by a smooth compactly
supported cutoff `η` with velocity shear `v`, mapping `SmoothTorusFin d Q →L[ℂ]
ExpSchwartzTorusReal d Q`. -/
def mulSmoothCompactCLM {d : ℕ} {Q : Type*} [Fintype Q]
    (η : ℝ → ℂ) (hη_smooth : ContDiff ℝ ∞ η)
    (R : ℝ) (hη_supp : ∀ u : ℝ, R < |u| → η u = 0) (v : Fin d → ℝ) :
    SmoothTorusFin d Q →L[ℂ] ExpSchwartzTorusReal d Q := by
  let lm : SmoothTorusFin d Q →ₗ[ℂ] ExpSchwartzTorusReal d Q :=
    { toFun := fun g ↦ ExpSchwartzTorusReal.mulSmoothCompactReal η hη_smooth R hη_supp
        g.toFun g.periodic' g.smooth' v
      map_add' := fun f g ↦ ExpSchwartzTorusReal.ext fun z q u ↦ by
        simp [mul_add]
      map_smul' := fun c f ↦ ExpSchwartzTorusReal.ext fun z q u ↦ by
        simp; ring }
  refine ContinuousLinearMap.mk lm ?_
  refine WithSeminorms.continuous_of_isBounded (withSeminorms ℂ)
    (ExpSchwartzTorusReal.withSeminorms ℂ) lm fun ⟨α, m⟩ ↦ ?_
  obtain ⟨C, hC0, hC⟩ := ExpSchwartzTorusReal.exists_const_seminorm_mulSmoothCompactReal_le
    (d := d) (Q := Q) η hη_smooth R hη_supp v α m
  refine ⟨Finset.range (m + 1), ⟨C, hC0⟩, ?_⟩
  refine Seminorm.le_def.2 fun g ↦ ?_
  let M : ℝ := ((Finset.range (m + 1)).sup (seminormFamily ℂ d Q)) g
  have hM0 : 0 ≤ M := apply_nonneg _ g
  have hM : ∀ j ≤ m, ∀ (q : Q) (z : Fin d → ℝ),
      ‖iteratedFDeriv ℝ j (fun x ↦ g.toFun x q) z‖ ≤ M := fun j hj q z ↦ by
    have hj_mem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    exact (le_seminorm ℂ j g q z).trans
      ((Finset.le_sup (f := seminormFamily ℂ d Q) hj_mem) g)
  exact hC g.toFun g.periodic' g.smooth' M hM0 hM

@[simp] theorem mulSmoothCompactCLM_toFun {d : ℕ} {Q : Type*} [Fintype Q]
    (η : ℝ → ℂ) (hη_smooth : ContDiff ℝ ∞ η)
    (R : ℝ) (hη_supp : ∀ u : ℝ, R < |u| → η u = 0) (v : Fin d → ℝ)
    (g : SmoothTorusFin d Q) (z : Fin d → ℝ) (q : Q) (u : ℝ) :
    (mulSmoothCompactCLM η hη_smooth R hη_supp v g).toFun z q u =
      η u * g.toFun (z + u • v) q := rfl

end SmoothTorusFin

end PeriodicSchauder
