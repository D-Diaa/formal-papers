module

public import PaperLib.AlgebraicGeometry.RealMatrix.TubeDomain
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Simply-Connected Phase Lifts, Quadratic Winding Bound, and Central `ℤ`-Cover of `SO^∘(2, ρ)`

This module develops continuous phase lifts `turnShift` of circle-valued maps on the contractible
tube domain `T_ρ` (`ρ ≥ 1`), proves the sharp uniform quadratic winding bound
`|turnShift (automorphyCircle g) z₁ z₂| ≤ 1` for the automorphy cocycle of `SO^∘(2, ρ)`, and
constructs the canonical central `ℤ`-extension `SÕ^∘(2, ρ)` together with its exact sequence
`1 → ℤ → SÕ^∘(2, ρ) → SO^∘(2, ρ) → 1`.

## Main declarations

* `RealMatrix.circleUnit`, `RealMatrix.automorphyCircle`: unit-circle normalization of `ℂˣ` and the
  continuous map `z ↦ j_z(g) / ‖j_z(g)‖` on `TubeDomain2Rho ρ`.
* `RealMatrix.angleLift`, `RealMatrix.turnShift`: unique continuous real lift along `Circle.exp`
  on the simply connected domain `T_ρ`, satisfying triangle additivity, multiplicativity, and
  naturality under continuous self-maps.
* `RealMatrix.abs_turnShift_automorphyCircle_le_one`: uniform quadratic winding bound `≤ 1` for
  the automorphy cocycle along straight segments in `T_ρ`.
* `RealMatrix.automorphyTwoCocycle`, `RealMatrix.SO2RhoCover`, `RealMatrix.centerEmbed`,
  `RealMatrix.proj`, `RealMatrix.ker_proj_eq_range_centerEmbed`: bounded real 2-cocycle on
  `SO^∘(2, ρ)` and the canonical central `ℤ`-extension `SÕ^∘(2, ρ)`.
-/

@[expose] public section

namespace RealMatrix

open Complex

/-! ## Simply-Connected Phase Lifts and Quadratic Winding Bound -/

section PhaseLift

/-- Normalize a nonzero complex unit `z : ℂˣ` to the unit circle `z / ‖z‖ ∈ Circle`. -/
noncomputable def circleUnit (z : ℂˣ) : Circle :=
  ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), by
    change (z : ℂ) / (‖(z : ℂ)‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.2 z.ne_zero)]⟩

@[simp] theorem circleUnit_coe (z : ℂˣ) : (circleUnit z : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℂ) := rfl

@[simp] theorem circleUnit_one : circleUnit 1 = 1 := by
  apply Subtype.ext; simp [circleUnit]

theorem circleUnit_mul (z₁ z₂ : ℂˣ) : circleUnit (z₁ * z₂) = circleUnit z₁ * circleUnit z₂ := by
  apply Subtype.ext
  change ((z₁ * z₂ : ℂˣ) : ℂ) / (‖((z₁ * z₂ : ℂˣ) : ℂ)‖ : ℂ) =
    ((z₁ : ℂ) / (‖(z₁ : ℂ)‖ : ℂ)) * ((z₂ : ℂ) / (‖(z₂ : ℂ)‖ : ℂ))
  rw [Units.val_mul, norm_mul, Complex.ofReal_mul]; ring

/-- Unit-circle projection `z ↦ j_z(g) / ‖j_z(g)‖` as a continuous map `T_ρ → Circle`. -/
noncomputable def automorphyCircle {ρ : ℕ} [NeZero ρ] (g : so2RhoPos ρ) :
    C(TubeDomain2Rho ρ, Circle) where
  toFun z := circleUnit (automorphyCocycle g z)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc := continuous_automorphyCocycle g
    have hnorm : Continuous fun z : TubeDomain2Rho ρ ↦ (‖(automorphyCocycle g z : ℂ)‖ : ℂ) :=
      Complex.continuous_ofReal.comp hc.norm
    exact hc.div hnorm fun z ↦
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (automorphyCocycle g z).ne_zero)

@[simp] theorem automorphyCircle_apply {ρ : ℕ} [NeZero ρ] (g : so2RhoPos ρ)
    (z : TubeDomain2Rho ρ) : automorphyCircle g z = circleUnit (automorphyCocycle g z) := rfl

theorem automorphyCircle_one {ρ : ℕ} [NeZero ρ] (z : TubeDomain2Rho ρ) :
    automorphyCircle (1 : so2RhoPos ρ) z = 1 := by
  simp [automorphyCircle]

theorem automorphyCircle_mul {ρ : ℕ} [NeZero ρ] (g₁ g₂ : so2RhoPos ρ) (z : TubeDomain2Rho ρ) :
    automorphyCircle (g₁ * g₂) z = automorphyCircle g₁ (g₂ • z) * automorphyCircle g₂ z := by
  simp only [automorphyCircle_apply, smul_tubeDomain_eq, automorphyCocycle_mul, circleUnit_mul]

/-- Existence and uniqueness of a continuous real angle lift along `Circle.exp` on the
simply connected tube domain `T_ρ`. -/
theorem existsUnique_angleLift {ρ : ℕ} [NeZero ρ] (f : C(TubeDomain2Rho ρ, Circle))
    (z₁ : TubeDomain2Rho ρ) :
    ∃! F : C(TubeDomain2Rho ρ, ℝ),
      F z₁ = 0 ∧ Circle.exp ∘ F = (⟨fun z ↦ f z * (f z₁)⁻¹, f.continuous.mul continuous_const⟩ :
        C(TubeDomain2Rho ρ, Circle)) := by
  have _ : ContractibleSpace (TubeDomain2Rho ρ) :=
    (convex_tubeDomainSet ρ).contractibleSpace ⟨(baseTubeDomain ρ).1, (baseTubeDomain ρ).2⟩
  have _ : LocallyPathConnectedSpace (TubeDomain2Rho ρ) :=
    (isOpen_tubeDomainSet ρ).locallyPathConnectedSpace
  exact (Circle.isCoveringMap_exp).existsUnique_continuousMap_lifts
    ⟨fun z ↦ f z * (f z₁)⁻¹, f.continuous.mul continuous_const⟩ z₁ 0 (by simp)

/-- Unique continuous real angle lift `L(f, z₁) : C(T_ρ, ℝ)` of `z ↦ f z * (f z₁)⁻¹` through
`Circle.exp` normalized by `L(f, z₁) z₁ = 0`. -/
noncomputable def angleLift {ρ : ℕ} [NeZero ρ] (f : C(TubeDomain2Rho ρ, Circle))
    (z₁ : TubeDomain2Rho ρ) : C(TubeDomain2Rho ρ, ℝ) :=
  (existsUnique_angleLift f z₁).choose

theorem angleLift_self {ρ : ℕ} [NeZero ρ] (f : C(TubeDomain2Rho ρ, Circle))
    (z₁ : TubeDomain2Rho ρ) : angleLift f z₁ z₁ = 0 :=
  (existsUnique_angleLift f z₁).choose_spec.1.1

theorem circleExp_angleLift {ρ : ℕ} [NeZero ρ] (f : C(TubeDomain2Rho ρ, Circle))
    (z₁ z : TubeDomain2Rho ρ) : Circle.exp (angleLift f z₁ z) = f z * (f z₁)⁻¹ :=
  congrFun (existsUnique_angleLift f z₁).choose_spec.1.2 z

theorem eq_angleLift {ρ : ℕ} [NeZero ρ] (f : C(TubeDomain2Rho ρ, Circle))
    (z₁ : TubeDomain2Rho ρ) (F : C(TubeDomain2Rho ρ, ℝ))
    (h0 : F z₁ = 0) (hlift : ∀ z, Circle.exp (F z) = f z * (f z₁)⁻¹) :
    F = angleLift f z₁ :=
  (existsUnique_angleLift f z₁).choose_spec.2 F ⟨h0, funext hlift⟩

/-- Continuous phase shift `turnShift f z₁ z₂ ∈ ℝ` (in units of `2π` turns) of a continuous
circle-valued map `f : C(T_ρ, Circle)` from `z₁` to `z₂`. -/
noncomputable def turnShift {ρ : ℕ} [NeZero ρ] (f : C(TubeDomain2Rho ρ, Circle))
    (z₁ z₂ : TubeDomain2Rho ρ) : ℝ :=
  angleLift f z₁ z₂ / (2 * Real.pi)

lemma turnShift_def {ρ : ℕ} [NeZero ρ] (f : C(TubeDomain2Rho ρ, Circle))
    (z₁ z₂ : TubeDomain2Rho ρ) :
    turnShift f z₁ z₂ = angleLift f z₁ z₂ / (2 * Real.pi) := rfl

@[simp] theorem turnShift_self {ρ : ℕ} [NeZero ρ] (f : C(TubeDomain2Rho ρ, Circle))
    (z₁ : TubeDomain2Rho ρ) : turnShift f z₁ z₁ = 0 := by
  rw [turnShift_def, angleLift_self, zero_div]

theorem circleExp_two_pi_mul_turnShift {ρ : ℕ} [NeZero ρ] (f : C(TubeDomain2Rho ρ, Circle))
    (z₁ z₂ : TubeDomain2Rho ρ) :
    Circle.exp (2 * Real.pi * turnShift f z₁ z₂) = f z₂ * (f z₁)⁻¹ := by
  rw [turnShift_def, mul_div_cancel₀ _ Real.two_pi_pos.ne', circleExp_angleLift]

/-- Path-independence / triangle additivity of `turnShift` on the simply connected domain `T_ρ`. -/
theorem turnShift_add {ρ : ℕ} [NeZero ρ] (f : C(TubeDomain2Rho ρ, Circle))
    (z₁ z₂ z₃ : TubeDomain2Rho ρ) :
    turnShift f z₁ z₂ + turnShift f z₂ z₃ = turnShift f z₁ z₃ := by
  have heq : (⟨fun z ↦ angleLift f z₁ z - angleLift f z₁ z₂,
      (angleLift f z₁).continuous.sub continuous_const⟩ : C(TubeDomain2Rho ρ, ℝ)) =
      angleLift f z₂ :=
    eq_angleLift f z₂ _ (sub_self _) fun z ↦ by
      simp only [ContinuousMap.coe_mk, Circle.exp_sub, circleExp_angleLift, div_eq_mul_inv,
        mul_inv, inv_inv]
      rw [mul_assoc (f z), mul_left_comm (f z₁)⁻¹, inv_mul_cancel, mul_one]
  have h3 := congrFun (congrArg DFunLike.coe heq) z₃
  simp only [ContinuousMap.coe_mk] at h3
  rw [turnShift_def, turnShift_def, turnShift_def, ← h3]; ring

/-- Multiplicativity of `turnShift` under pointwise multiplication of circle-valued maps. -/
theorem turnShift_mul {ρ : ℕ} [NeZero ρ] (f h : C(TubeDomain2Rho ρ, Circle))
    (z₁ z₂ : TubeDomain2Rho ρ) :
    turnShift ⟨fun z ↦ f z * h z, f.continuous.mul h.continuous⟩ z₁ z₂ =
      turnShift f z₁ z₂ + turnShift h z₁ z₂ := by
  have heq : (⟨fun z ↦ angleLift f z₁ z + angleLift h z₁ z,
      (angleLift f z₁).continuous.add (angleLift h z₁).continuous⟩ : C(TubeDomain2Rho ρ, ℝ)) =
      angleLift ⟨fun z ↦ f z * h z, f.continuous.mul h.continuous⟩ z₁ :=
    eq_angleLift _ z₁ _ (by simp [angleLift_self]) fun z ↦ by
      simp only [ContinuousMap.coe_mk, Circle.exp_add, circleExp_angleLift, mul_inv]
      rw [mul_mul_mul_comm]
  have h2 := congrFun (congrArg DFunLike.coe heq) z₂
  simp only [ContinuousMap.coe_mk] at h2
  rw [turnShift_def, turnShift_def, turnShift_def, ← h2]; ring

/-- Naturality of `turnShift` under precomposition with continuous self-maps of `T_ρ`. -/
theorem turnShift_comp {ρ : ℕ} [NeZero ρ] (f : C(TubeDomain2Rho ρ, Circle))
    (φ : C(TubeDomain2Rho ρ, TubeDomain2Rho ρ)) (z₁ z₂ : TubeDomain2Rho ρ) :
    turnShift (f.comp φ) z₁ z₂ = turnShift f (φ z₁) (φ z₂) := by
  have heq : (angleLift f (φ z₁)).comp φ = angleLift (f.comp φ) z₁ :=
    eq_angleLift (f.comp φ) z₁ _ (by simp [angleLift_self]) fun z ↦ by
      simp [circleExp_angleLift]
  have h2 := congrFun (congrArg DFunLike.coe heq) z₂
  simp only [ContinuousMap.comp_apply] at h2
  rw [turnShift_def, turnShift_def, h2]

/-- Constant circle-valued maps have zero `turnShift`. -/
theorem turnShift_const {ρ : ℕ} [NeZero ρ] (c : Circle) (z₁ z₂ : TubeDomain2Rho ρ) :
    turnShift (ContinuousMap.const (TubeDomain2Rho ρ) c) z₁ z₂ = 0 := by
  have heq : ContinuousMap.const (TubeDomain2Rho ρ) (0 : ℝ) =
      angleLift (ContinuousMap.const (TubeDomain2Rho ρ) c) z₁ :=
    eq_angleLift _ z₁ _ rfl fun _ ↦ by simp
  have h2 := congrFun (congrArg DFunLike.coe heq) z₂
  simp only [ContinuousMap.const_apply] at h2
  rw [turnShift_def, ← h2, zero_div]

private lemma abs_sub_le_pi_of_sin_ne_zero {α : ℝ → ℝ} {u v : ℝ} {k : ℤ} (huv : u ≤ v)
    (hcont : ContinuousOn α (Set.Icc u v)) (hu : α u = (k : ℝ) * Real.pi)
    (hsin : ∀ t ∈ Set.Ioo u v, Real.sin (α t) ≠ 0) : |α v - α u| ≤ Real.pi := by
  by_contra hgt; push Not at hgt; rw [lt_abs] at hgt
  rcases hgt with hpos | hneg
  · have hmem : ((k + 1 : ℤ) : ℝ) * Real.pi ∈ Set.Icc (α u) (α v) := by
      push_cast; constructor <;> linarith [Real.pi_pos]
    obtain ⟨t, ht, hat⟩ := intermediate_value_Icc huv hcont hmem
    have htu : u < t := lt_of_le_of_ne ht.1 fun h ↦ by
      rw [← h, hu] at hat; push_cast at hat; linarith [Real.pi_pos]
    have htv : t < v := lt_of_le_of_ne ht.2 fun h ↦ by
      rw [h] at hat; push_cast at hat; linarith [Real.pi_pos]
    exact hsin t ⟨htu, htv⟩ (by rw [hat]; exact Real.sin_int_mul_pi (k + 1))
  · have hmem : ((k - 1 : ℤ) : ℝ) * Real.pi ∈ Set.Icc (α v) (α u) := by
      push_cast; constructor <;> linarith [Real.pi_pos]
    obtain ⟨t, ht, hat⟩ := intermediate_value_Icc' huv hcont hmem
    have htu : u < t := lt_of_le_of_ne ht.1 fun h ↦ by
      rw [← h, hu] at hat; push_cast at hat; linarith [Real.pi_pos]
    have htv : t < v := lt_of_le_of_ne ht.2 fun h ↦ by
      rw [h] at hat; push_cast at hat; linarith [Real.pi_pos]
    exact hsin t ⟨htu, htv⟩ (by rw [hat]; exact Real.sin_int_mul_pi (k - 1))

private lemma abs_angle_le_two_pi_of_quadratic {α : ℝ → ℝ} {a b : ℂ}
    (hcont : ContinuousOn α (Set.Icc (0 : ℝ) 1)) (h0 : α 0 = 0)
    (hsin_iff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.sin (α t) = 0 ↔ a.im * t ^ 2 + b.im * t = 0) :
    |α 1| ≤ 2 * Real.pi := by
  by_cases ha : a.im = 0
  · by_cases hb : b.im = 0
    · have hzero : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.sin (α t) = 0 := fun t ht ↦
        (hsin_iff t ht).2 (by simp [ha, hb])
      have hle_half : |α 1| ≤ Real.pi / 2 := by
        by_contra hgt; push Not at hgt; rw [lt_abs] at hgt
        rcases hgt with hpos | hneg
        · obtain ⟨t, ht, hat⟩ := intermediate_value_Icc zero_le_one hcont
            (show Real.pi / 2 ∈ Set.Icc (α 0) (α 1) by
              rw [h0]; constructor <;> linarith [Real.pi_pos])
          have hs := hzero t ht; rw [hat, Real.sin_pi_div_two] at hs; norm_num at hs
        · obtain ⟨t, ht, hat⟩ := intermediate_value_Icc' zero_le_one hcont
            (show -(Real.pi / 2) ∈ Set.Icc (α 1) (α 0) by
              rw [h0]; constructor <;> linarith [Real.pi_pos])
          have hs := hzero t ht; rw [hat, Real.sin_neg, Real.sin_pi_div_two] at hs; norm_num at hs
      linarith [Real.pi_pos]
    · have h1 := abs_sub_le_pi_of_sin_ne_zero (k := 0) zero_le_one hcont (by simpa using h0)
        fun t ht hs ↦ by
          have hz := (hsin_iff t ⟨ht.1.le, ht.2.le⟩).1 hs
          rw [ha, zero_mul, zero_add] at hz
          exact mul_ne_zero hb ht.1.ne' hz
      rw [h0, sub_zero] at h1; linarith [Real.pi_pos]
  · set r : ℝ := -b.im / a.im
    have hroot : ∀ t : ℝ, 0 < t → (a.im * t ^ 2 + b.im * t = 0 ↔ t = r) := by
      intro t ht
      have hfac : a.im * t ^ 2 + b.im * t = t * (a.im * t + b.im) := by ring
      rw [hfac, mul_eq_zero, or_iff_right ht.ne']
      constructor
      · intro h; simp only [r]; field_simp [ha]; linarith
      · intro h; rw [h]; simp only [r]; field_simp [ha]; ring
    by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
    · have hleft := abs_sub_le_pi_of_sin_ne_zero (k := 0) hr.1.le
        (hcont.mono (Set.Icc_subset_Icc_right hr.2.le)) (by simpa using h0)
        fun t ht hs ↦
          ht.2.ne ((hroot t ht.1).1 ((hsin_iff t ⟨ht.1.le, ht.2.le.trans hr.2.le⟩).1 hs))
      have hsin_r : Real.sin (α r) = 0 :=
        (hsin_iff r ⟨hr.1.le, hr.2.le⟩).2 ((hroot r hr.1).2 rfl)
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hsin_r
      have hright := abs_sub_le_pi_of_sin_ne_zero (k := m) hr.2.le
        (hcont.mono (Set.Icc_subset_Icc_left hr.1.le)) hm.symm
        fun t ht hs ↦ ht.1.ne' ((hroot t (hr.1.trans ht.1)).1
          ((hsin_iff t ⟨hr.1.le.trans ht.1.le, ht.2.le⟩).1 hs))
      rw [h0, sub_zero] at hleft
      have htri : |α 1| ≤ |α 1 - α r| + |α r| := by
        simpa [sub_add_cancel] using abs_add_le (α 1 - α r) (α r)
      linarith
    · have h1 := abs_sub_le_pi_of_sin_ne_zero (k := 0) zero_le_one hcont (by simpa using h0)
        fun t ht hs ↦ hr ((hroot t ht.1).1 ((hsin_iff t ⟨ht.1.le, ht.2.le⟩).1 hs) ▸ ht)
      rw [h0, sub_zero] at h1; linarith [Real.pi_pos]

/-- **Quadratic winding bound**: for every `g ∈ SO^∘(2, ρ)` and every pair `z₁, z₂ ∈ T_ρ`, the
continuous phase shift of the automorphy cocycle satisfies
`|turnShift (automorphyCircle g) z₁ z₂| ≤ 1`. -/
theorem abs_turnShift_automorphyCircle_le_one {ρ : ℕ} [NeZero ρ] (g : so2RhoPos ρ)
    (z₁ z₂ : TubeDomain2Rho ρ) :
    |turnShift (automorphyCircle g) z₁ z₂| ≤ 1 := by
  let γ : ℝ → Fin ρ → ℂ := fun t ↦ (1 - t) • z₁.1 + t • z₂.1
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ tubeDomainSet ρ := fun t ht ↦
    convex_tubeDomainSet ρ z₁.2 z₂.2 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  let c0 : ℂ := (automorphyCocycle g z₁ : ℂ)
  have hc0 : c0 ≠ 0 := (automorphyCocycle g z₁).ne_zero
  let P : ℝ → ℂ := fun t ↦
    indefiniteBilinC 2 ρ (periodAction ρ g (tubeToPeriod ρ (γ t))) (isotropicW0 ρ)
  let δ : Fin ρ → ℂ := z₂.1 - z₁.1
  have hγ_lin : ∀ t : ℝ, γ t = z₁.1 + (t : ℂ) • δ := fun t ↦ by
    ext j; simp [γ, δ, Complex.real_smul]; ring
  have hLB_quad : ∀ t : ℝ, lorentzBilinC ρ (γ t) (γ t) =
      lorentzBilinC ρ z₁.1 z₁.1 + 2 * (t : ℂ) * lorentzBilinC ρ z₁.1 δ +
        (t : ℂ) ^ 2 * lorentzBilinC ρ δ δ := fun t ↦ by
    simp only [lorentzBilinC_def, hγ_lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let v2 : Fin (2 + ρ) → ℂ :=
    Fin.addCases (fun i : Fin 2 ↦ if i = 0 then -lorentzBilinC ρ δ δ / 2 else 0)
      (fun j : Fin ρ ↦ if j = 0 then -lorentzBilinC ρ δ δ / 2 else 0)
  let v1 : Fin (2 + ρ) → ℂ :=
    Fin.addCases (fun i : Fin 2 ↦ if i = 0 then -lorentzBilinC ρ z₁.1 δ else δ 0)
      (fun j : Fin ρ ↦ if j = 0 then -lorentzBilinC ρ z₁.1 δ else δ j)
  have hv_quad : ∀ t : ℝ, tubeToPeriod ρ (γ t) =
      tubeToPeriod ρ z₁.1 + (t : ℂ) • v1 + ((t : ℂ) ^ 2) • v2 := fun t ↦ by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · fin_cases i
      · change tubeToPeriod ρ (γ t) (Fin.castAdd ρ 0) =
          tubeToPeriod ρ z₁.1 (Fin.castAdd ρ 0) + (t : ℂ) * v1 (Fin.castAdd ρ 0) +
            (t : ℂ) ^ 2 * v2 (Fin.castAdd ρ 0)
        simp only [tubeToPeriod_castAdd_zero, hLB_quad, v1, v2, Fin.addCases_left, ite_true]; ring
      · change tubeToPeriod ρ (γ t) (Fin.castAdd ρ 1) =
          tubeToPeriod ρ z₁.1 (Fin.castAdd ρ 1) + (t : ℂ) * v1 (Fin.castAdd ρ 1) +
            (t : ℂ) ^ 2 * v2 (Fin.castAdd ρ 1)
        simp only [tubeToPeriod_castAdd_one, hγ_lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          v1, v2, Fin.addCases_left, (by decide : (1 : Fin 2) ≠ 0), ite_false]; ring
    · by_cases hj : j = 0
      · subst hj
        simp only [tubeToPeriod_natAdd_zero, hLB_quad, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          v1, v2, Fin.addCases_right, ite_true]; ring
      · simp only [tubeToPeriod_natAdd_of_ne_zero _ hj, hγ_lin, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, v1, v2, Fin.addCases_right, hj, ite_false]; ring
  let a : ℂ := indefiniteBilinC 2 ρ (periodAction ρ g v2) (isotropicW0 ρ) / c0
  let b : ℂ := indefiniteBilinC 2 ρ (periodAction ρ g v1) (isotropicW0 ρ) / c0
  have hP_quad : ∀ t : ℝ, P t / c0 = a * (t : ℂ) ^ 2 + b * (t : ℂ) + 1 := fun t ↦ by
    have hlin : ∀ u w : Fin (2 + ρ) → ℂ,
        indefiniteBilinC 2 ρ (periodAction ρ g (u + w)) (isotropicW0 ρ) =
          indefiniteBilinC 2 ρ (periodAction ρ g u) (isotropicW0 ρ) +
            indefiniteBilinC 2 ρ (periodAction ρ g w) (isotropicW0 ρ) := fun u w ↦ by
      simp only [periodAction_def, Matrix.mulVec_add, indefiniteBilinC_isotropicW0, Pi.add_apply]
      ring
    have hPeq : P t = c0 + (t : ℂ) * indefiniteBilinC 2 ρ (periodAction ρ g v1) (isotropicW0 ρ) +
        (t : ℂ) ^ 2 * indefiniteBilinC 2 ρ (periodAction ρ g v2) (isotropicW0 ρ) := by
      dsimp only [P]
      rw [hv_quad, hlin, hlin, periodAction_smul, periodAction_smul, indefiniteBilinC_smul_left,
        indefiniteBilinC_smul_left]
      rfl
    rw [hPeq]; dsimp only [a, b]; field_simp [hc0]; ring
  let α : ℝ → ℝ := fun t ↦
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      angleLift (automorphyCircle g) z₁ ⟨γ t, hγ_mem t ht⟩
    else 0
  have hγ_cont : Continuous γ := by
    have h1 : Continuous fun t : ℝ ↦ (1 - t) • z₁.1 :=
      (continuous_const.sub continuous_id).smul continuous_const
    exact h1.add (continuous_id.smul continuous_const)
  have hα_cont : ContinuousOn α (Set.Icc (0 : ℝ) 1) := by
    let ψ : Set.Icc (0 : ℝ) 1 → TubeDomain2Rho ρ := fun t ↦ ⟨γ t.1, hγ_mem t.1 t.2⟩
    have hψ : Continuous ψ := Continuous.subtype_mk (hγ_cont.comp continuous_subtype_val) _
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Set.Icc (0 : ℝ) 1).domRestrict α = fun t : Set.Icc (0 : ℝ) 1 ↦
        angleLift (automorphyCircle g) z₁ (ψ t) := by
      ext t
      change α t.1 = angleLift (automorphyCircle g) z₁ (ψ t)
      exact dite_eq_left t.2
    rw [heq]
    exact (angleLift (automorphyCircle g) z₁).continuous.comp hψ
  have hα0 : α 0 = 0 := by
    have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hval : α 0 = angleLift (automorphyCircle g) z₁ ⟨γ 0, hγ_mem 0 hmem0⟩ :=
      dite_eq_left hmem0
    have hz : (⟨γ 0, hγ_mem 0 hmem0⟩ : TubeDomain2Rho ρ) = z₁ := Subtype.ext (by simp [γ])
    rw [hval, hz, angleLift_self]
  have hα1 : α 1 = angleLift (automorphyCircle g) z₁ z₂ := by
    have hmem1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hval : α 1 = angleLift (automorphyCircle g) z₁ ⟨γ 1, hγ_mem 1 hmem1⟩ :=
      dite_eq_left hmem1
    have hz : (⟨γ 1, hγ_mem 1 hmem1⟩ : TubeDomain2Rho ρ) = z₂ := Subtype.ext (by simp [γ])
    rw [hval, hz]
  have hsin_iff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.sin (α t) = 0 ↔ a.im * t ^ 2 + b.im * t = 0 := by
    intro t ht
    have hαt : α t = angleLift (automorphyCircle g) z₁ ⟨γ t, hγ_mem t ht⟩ := dite_eq_left ht
    have hexp : Circle.exp (α t) = automorphyCircle g ⟨γ t, hγ_mem t ht⟩ *
        (automorphyCircle g z₁)⁻¹ := by
      rw [hαt, circleExp_angleLift]
    have him_eq : Real.sin (α t) = (P t / c0).im / ‖P t / c0‖ := by
      have hcoe : ((Circle.exp (α t) : Circle) : ℂ) = ((P t / c0) / (‖P t / c0‖ : ℂ)) := by
        rw [hexp, Circle.coe_mul, automorphyCircle_apply, automorphyCircle_apply,
          circleUnit_coe, Circle.coe_inv_eq_conj, circleUnit_coe]
        have hPt : (automorphyCocycle g ⟨γ t, hγ_mem t ht⟩ : ℂ) = P t := rfl
        rw [hPt]
        change (P t / (‖P t‖ : ℂ)) * (starRingEnd ℂ) (c0 / (‖c0‖ : ℂ)) = _
        have hconj : (starRingEnd ℂ) c0 = ((‖c0‖ ^ 2 : ℝ) : ℂ) / c0 := by
          rw [eq_div_iff hc0, ← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
        have hn0 : (‖c0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc0)
        rw [map_div₀, Complex.conj_ofReal, hconj, norm_div, Complex.ofReal_div]
        push_cast
        field_simp [hc0, hn0]
      have hsin_coe : Real.sin (α t) = ((Circle.exp (α t) : Circle) : ℂ).im := by
        simp [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_sin]
      rw [hsin_coe, hcoe, Complex.div_ofReal_im]
    have hnorm_pos : 0 < ‖P t / c0‖ :=
      norm_pos_iff.2 (div_ne_zero (automorphyFactor_ne_zero g ⟨γ t, hγ_mem t ht⟩) hc0)
    rw [him_eq, div_eq_zero_iff, or_iff_left hnorm_pos.ne', hP_quad t]
    simp [Complex.add_im, Complex.mul_im, sq]
  have hbound := abs_angle_le_two_pi_of_quadratic hα_cont hα0 hsin_iff
  rw [hα1] at hbound
  rw [turnShift_def, abs_div, abs_of_pos Real.two_pi_pos, div_le_one Real.two_pi_pos]
  exact hbound

end PhaseLift

/-! ## Canonical Central `ℤ`-Extension `SÕ^∘(2, ρ)` -/

section CentralExtension

/-- The bounded real 2-cocycle `ω(g₁, g₂) = turnShift (jCircle g₁) z₀ (g₂ • z₀)` on `SO^∘(2, ρ)`
defining the central `ℤ`-extension `SÕ^∘(2, ρ)`. -/
noncomputable def automorphyTwoCocycle {ρ : ℕ} [NeZero ρ] (g₁ g₂ : so2RhoPos ρ) : ℝ :=
  turnShift (automorphyCircle g₁) (baseTubeDomain ρ) (g₂ • baseTubeDomain ρ)

lemma automorphyTwoCocycle_def {ρ : ℕ} [NeZero ρ] (g₁ g₂ : so2RhoPos ρ) :
    automorphyTwoCocycle g₁ g₂ =
      turnShift (automorphyCircle g₁) (baseTubeDomain ρ) (g₂ • baseTubeDomain ρ) := rfl

@[simp] theorem automorphyTwoCocycle_one_left {ρ : ℕ} [NeZero ρ] (g : so2RhoPos ρ) :
    automorphyTwoCocycle (1 : so2RhoPos ρ) g = 0 := by
  have heq : automorphyCircle (1 : so2RhoPos ρ) = ContinuousMap.const (TubeDomain2Rho ρ) 1 := by
    ext z; exact congrArg Subtype.val (automorphyCircle_one z)
  rw [automorphyTwoCocycle_def, heq, turnShift_const]

@[simp] theorem automorphyTwoCocycle_one_right {ρ : ℕ} [NeZero ρ] (g : so2RhoPos ρ) :
    automorphyTwoCocycle g (1 : so2RhoPos ρ) = 0 := by
  rw [automorphyTwoCocycle_def, one_smul, turnShift_self]

/-- Exact 2-cocycle identity on `SO^∘(2, ρ)`. -/
theorem automorphyTwoCocycle_cocycle {ρ : ℕ} [NeZero ρ] (g₁ g₂ g₃ : so2RhoPos ρ) :
    automorphyTwoCocycle g₁ g₂ + automorphyTwoCocycle (g₁ * g₂) g₃ =
      automorphyTwoCocycle g₁ (g₂ * g₃) + automorphyTwoCocycle g₂ g₃ := by
  let φ : C(TubeDomain2Rho ρ, TubeDomain2Rho ρ) := ⟨fun z ↦ g₂ • z, continuous_tubeAction g₂⟩
  have hmul : automorphyCircle (g₁ * g₂) =
      ⟨fun z ↦ (automorphyCircle g₁).comp φ z * automorphyCircle g₂ z,
        ((automorphyCircle g₁).comp φ).continuous.mul (automorphyCircle g₂).continuous⟩ := by
    ext z; exact congrArg Subtype.val (automorphyCircle_mul g₁ g₂ z)
  rw [automorphyTwoCocycle_def (g₁ * g₂), hmul, turnShift_mul, turnShift_comp]
  simp only [φ, ContinuousMap.coe_mk, ← mul_smul]
  rw [automorphyTwoCocycle_def g₁ g₂, automorphyTwoCocycle_def g₁ (g₂ * g₃),
    automorphyTwoCocycle_def g₂ g₃, ← add_assoc, turnShift_add]

theorem circleExp_two_pi_mul_automorphyTwoCocycle {ρ : ℕ} [NeZero ρ] (g₁ g₂ : so2RhoPos ρ) :
    Circle.exp (2 * Real.pi * automorphyTwoCocycle g₁ g₂) =
      automorphyCircle (g₁ * g₂) (baseTubeDomain ρ) *
        (automorphyCircle g₁ (baseTubeDomain ρ) * automorphyCircle g₂ (baseTubeDomain ρ))⁻¹ := by
  rw [automorphyTwoCocycle_def, circleExp_two_pi_mul_turnShift, automorphyCircle_mul, mul_inv,
    mul_mul_mul_comm, mul_inv_cancel, mul_one]

theorem abs_automorphyTwoCocycle_le_one {ρ : ℕ} [NeZero ρ] (g₁ g₂ : so2RhoPos ρ) :
    |automorphyTwoCocycle g₁ g₂| ≤ 1 :=
  abs_turnShift_automorphyCircle_le_one g₁ (baseTubeDomain ρ) (g₂ • baseTubeDomain ρ)

/-- The canonical central `ℤ`-extension `SÕ^∘(2, ρ)` of `SO^∘(2, ρ)` (`ρ ≥ 1`), represented as
pairs `(g, θ) ∈ SO^∘(2, ρ) × ℝ` with `exp(2πi θ) = j_{z₀}(g) / ‖j_{z₀}(g)‖`. -/
@[ext] structure SO2RhoCover (ρ : ℕ) [NeZero ρ] where
  /-- Underlying element of the identity component `SO^∘(2, ρ)`. -/
  val : so2RhoPos ρ
  /-- Continuous phase lift (in turns, i.e., units of `2π`). -/
  phase : ℝ
  /-- Compatibility of `phase` with the unit-circle automorphy factor at `z₀`. -/
  exp_phase : Circle.exp (2 * Real.pi * phase) = automorphyCircle val (baseTubeDomain ρ)

/-- Group structure on the central `ℤ`-extension `SÕ^∘(2, ρ)`. -/
noncomputable instance instGroupSO2RhoCover (ρ : ℕ) [NeZero ρ] : Group (SO2RhoCover ρ) where
  one := ⟨1, 0, by rw [mul_zero, Circle.exp_zero, automorphyCircle_one]⟩
  mul x y := ⟨x.val * y.val, x.phase + y.phase + automorphyTwoCocycle x.val y.val, by
    rw [mul_add, mul_add, Circle.exp_add, Circle.exp_add, x.exp_phase, y.exp_phase,
      circleExp_two_pi_mul_automorphyTwoCocycle]
    rw [mul_comm (automorphyCircle (x.val * y.val) (baseTubeDomain ρ)), ← mul_assoc,
      mul_inv_cancel, one_mul]⟩
  inv x := ⟨x.val⁻¹, -x.phase - automorphyTwoCocycle x.val⁻¹ x.val, by
    rw [mul_sub, mul_neg, Circle.exp_sub, Circle.exp_neg, x.exp_phase,
      circleExp_two_pi_mul_automorphyTwoCocycle, inv_mul_cancel, automorphyCircle_one, one_mul,
      div_eq_mul_inv, inv_inv, mul_comm (automorphyCircle x.val (baseTubeDomain ρ))⁻¹, mul_assoc,
      mul_inv_cancel, mul_one]⟩
  mul_assoc x y z := by
    refine SO2RhoCover.ext (mul_assoc x.val y.val z.val) ?_
    change (x.phase + y.phase + automorphyTwoCocycle x.val y.val) + z.phase +
      automorphyTwoCocycle (x.val * y.val) z.val =
      x.phase + (y.phase + z.phase + automorphyTwoCocycle y.val z.val) +
      automorphyTwoCocycle x.val (y.val * z.val)
    linarith [automorphyTwoCocycle_cocycle x.val y.val z.val]
  one_mul x := by
    refine SO2RhoCover.ext (one_mul x.val) ?_
    change 0 + x.phase + automorphyTwoCocycle 1 x.val = x.phase
    simp
  mul_one x := by
    refine SO2RhoCover.ext (mul_one x.val) ?_
    change x.phase + 0 + automorphyTwoCocycle x.val 1 = x.phase
    simp
  inv_mul_cancel x := by
    refine SO2RhoCover.ext (inv_mul_cancel x.val) ?_
    change (-x.phase - automorphyTwoCocycle x.val⁻¹ x.val) + x.phase +
      automorphyTwoCocycle x.val⁻¹ x.val = 0
    ring

@[simp] theorem so2RhoCover_one_val (ρ : ℕ) [NeZero ρ] : (1 : SO2RhoCover ρ).val = 1 := rfl

@[simp] theorem so2RhoCover_one_phase (ρ : ℕ) [NeZero ρ] : (1 : SO2RhoCover ρ).phase = 0 := rfl

@[simp] theorem so2RhoCover_mul_val {ρ : ℕ} [NeZero ρ] (x y : SO2RhoCover ρ) :
    (x * y).val = x.val * y.val := rfl

@[simp] theorem so2RhoCover_mul_phase {ρ : ℕ} [NeZero ρ] (x y : SO2RhoCover ρ) :
    (x * y).phase = x.phase + y.phase + automorphyTwoCocycle x.val y.val := rfl

@[simp] theorem so2RhoCover_inv_val {ρ : ℕ} [NeZero ρ] (x : SO2RhoCover ρ) :
    (x⁻¹).val = x.val⁻¹ := rfl

@[simp] theorem so2RhoCover_inv_phase {ρ : ℕ} [NeZero ρ] (x : SO2RhoCover ρ) :
    (x⁻¹).phase = -x.phase - automorphyTwoCocycle x.val⁻¹ x.val := rfl

/-- Canonical central inclusion `ℤ → SÕ^∘(2, ρ)` sending `k ↦ (1, k)`. -/
noncomputable def centerEmbed (ρ : ℕ) [NeZero ρ] : Multiplicative ℤ →* SO2RhoCover ρ where
  toFun k := ⟨1, ((Multiplicative.toAdd k : ℤ) : ℝ), by
    rw [Circle.exp_two_pi_mul_int, automorphyCircle_one]⟩
  map_one' := SO2RhoCover.ext rfl (by simp)
  map_mul' a b := SO2RhoCover.ext (by simp) (by simp)

@[simp] theorem centerEmbed_val (ρ : ℕ) [NeZero ρ] (k : Multiplicative ℤ) :
    (centerEmbed ρ k).val = 1 := rfl

@[simp] theorem centerEmbed_phase (ρ : ℕ) [NeZero ρ] (k : Multiplicative ℤ) :
    (centerEmbed ρ k).phase = ((Multiplicative.toAdd k : ℤ) : ℝ) := rfl

theorem centerEmbed_injective (ρ : ℕ) [NeZero ρ] : Function.Injective (centerEmbed ρ) := by
  intro a b h
  have hp : ((Multiplicative.toAdd a : ℤ) : ℝ) = ((Multiplicative.toAdd b : ℤ) : ℝ) :=
    congrArg SO2RhoCover.phase h
  exact Multiplicative.toAdd.injective (Int.cast_injective hp)

/-- The image of `centerEmbed ρ` is central in `SÕ^∘(2, ρ)`. -/
theorem centerEmbed_commute {ρ : ℕ} [NeZero ρ] (k : Multiplicative ℤ) (g : SO2RhoCover ρ) :
    Commute (centerEmbed ρ k) g :=
  SO2RhoCover.ext (by simp) (by simp [add_comm])

theorem centerEmbed_mem_center (ρ : ℕ) [NeZero ρ] (k : Multiplicative ℤ) :
    centerEmbed ρ k ∈ Subgroup.center (SO2RhoCover ρ) :=
  Subgroup.mem_center_iff.2 fun g ↦ (centerEmbed_commute k g).symm

/-- Covering projection `SÕ^∘(2, ρ) → SO^∘(2, ρ)`. -/
noncomputable def proj (ρ : ℕ) [NeZero ρ] : SO2RhoCover ρ →* so2RhoPos ρ where
  toFun g := g.val
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem proj_apply {ρ : ℕ} [NeZero ρ] (g : SO2RhoCover ρ) : proj ρ g = g.val := rfl

/-- The covering projection `proj ρ : SÕ^∘(2, ρ) → SO^∘(2, ρ)` is surjective. -/
theorem proj_surjective (ρ : ℕ) [NeZero ρ] : Function.Surjective (proj ρ) := by
  intro g
  refine ⟨⟨g, (automorphyCircle g (baseTubeDomain ρ) : ℂ).arg / (2 * Real.pi), ?_⟩, rfl⟩
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  exact Circle.exp_arg _

/-- Exactness of the central extension `1 → ℤ → SÕ^∘(2, ρ) → SO^∘(2, ρ) → 1`. -/
theorem ker_proj_eq_range_centerEmbed (ρ : ℕ) [NeZero ρ] :
    (proj ρ).ker = (centerEmbed ρ).range := by
  ext g
  simp only [MonoidHom.mem_ker, proj_apply, MonoidHom.mem_range]
  constructor
  · intro hv
    have hexp := g.exp_phase
    rw [hv, automorphyCircle_one] at hexp
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 hexp
    have hphase : g.phase = (k : ℝ) :=
      mul_left_cancel₀ Real.two_pi_pos.ne' (hk.trans (mul_comm _ _))
    exact ⟨Multiplicative.ofAdd k, SO2RhoCover.ext hv.symm (by simp [hphase])⟩
  · rintro ⟨k, rfl⟩; rfl

/-- `SÕ^∘(2, ρ)` is nontrivial for every `ρ ≥ 1`. -/
instance instNontrivialSO2RhoCover (ρ : ℕ) [NeZero ρ] : Nontrivial (SO2RhoCover ρ) :=
  ⟨⟨centerEmbed ρ (Multiplicative.ofAdd 0), centerEmbed ρ (Multiplicative.ofAdd 1),
    fun h ↦ by
      have := centerEmbed_injective ρ h
      have : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd this
      omega⟩⟩

end CentralExtension

end RealMatrix
