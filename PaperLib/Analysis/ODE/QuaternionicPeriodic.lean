module

public import PaperLib.Analysis.ODE.QuaternionicLinear

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Periodic Fredholm Alternative and Scalar Specialization for Quaternionic Linear ODEs

This module develops periodic boundary-value theory, the periodic Fredholm alternative on compact
intervals `[0, T]` and globally on `ℝ`, scalar `n = 1` specialization over `ℍ[ℝ]`, and explicit
non-commuting scalar and `Fin 2` quaternionic witnesses for linear ordinary differential equations:

1. **Periodic Fredholm alternative on `[0, T]` and `ℝ`**: characterization of triviality of
   homogeneous `T`-periodic solutions via invertibility `IsUnit (Φ 0 - Φ T)` of the monodromy
   defect (`ODE.isQuatHomogSolOn_Icc_bvp_zero_iff_isUnit`,
   `ODE.isQuatHomogSolOn_univ_periodic_zero_iff_isUnit`), periodicity equivalence `x 0 = x T` for
   global solutions of `T`-periodic systems
   (`ODE.isQuatNonhomogSolOn_univ_periodic_iff_apply_zero_eq`),
   and explicit Fredholm Green representation and unique solvability for nonhomogeneous systems
   (`ODE.isQuatNonhomogSolOn_Icc_bvp_iff_of_isUnit`,
   `ODE.existsUnique_isQuatNonhomogSolOn_Icc_bvp_of_isUnit`,
   `ODE.isQuatNonhomogSolOn_univ_periodic_iff_of_isUnit`,
   `ODE.existsUnique_isQuatNonhomogSolOn_univ_periodic_of_isUnit`).
2. **Scalar `n = 1` specialization over `ℍ[ℝ]`**: `1 × 1` quaternionic unit and `Ring.inverse`
   identities (`ODE.isUnit_finOne_iff`, `ODE.ringInverse_finOne`), equivalence between scalar and
   `Fin 1` vector/matrix ODE solutions (`ODE.isQuatHomogSolOn_finOne_iff`,
   `ODE.isQuatNonhomogSolOn_finOne_iff`, `ODE.isQuatFundMatrixOn_finOne_iff`), scalar representation
   and IVP formulas (`ODE.scalarQuat_eq_mul_inv_mul_of_hasDerivWithinAt`, `ODE.scalarQuat_ivp_iff`),
   and scalar periodic Fredholm theory (`ODE.scalarQuat_periodic_zero_iff`,
   `ODE.scalarQuat_existsUnique_periodic_of_ne`).
3. **Nontrivial non-commuting scalar and `Fin 2` witnesses**: a non-commuting scalar witness where
   `φ(π / 2) * j ≠ j * φ(π / 2)`, a genuinely time-varying non-diagonal `π`-periodic `Fin 2`
   fundamental matrix (`ODE.quatShearGenFinTwo`, `ODE.quatTimeCoeffFinTwo`, `ODE.quatFundFinTwo`),
   and an autonomous `2π`-resonant sharpness witness (`ODE.exists_quatFinTwo_witnesses`).

## Main declarations

* `ODE.isQuatHomogSolOn_Icc_bvp_zero_iff_isUnit`,
  `ODE.isQuatNonhomogSolOn_Icc_bvp_iff_of_isUnit`,
  `ODE.existsUnique_isQuatNonhomogSolOn_Icc_bvp_of_isUnit`.
* `ODE.isQuatNonhomogSolOn_univ_periodic_iff_apply_zero_eq`,
  `ODE.isQuatHomogSolOn_univ_periodic_zero_iff_isUnit`,
  `ODE.isQuatNonhomogSolOn_univ_periodic_iff_of_isUnit`,
  `ODE.existsUnique_isQuatNonhomogSolOn_univ_periodic_of_isUnit`.
* `ODE.isUnit_finOne_iff`, `ODE.ringInverse_finOne`, `ODE.isQuatHomogSolOn_finOne_iff`,
  `ODE.isQuatNonhomogSolOn_finOne_iff`, `ODE.isQuatFundMatrixOn_finOne_iff`,
  `ODE.scalarQuat_eq_mul_inv_mul_of_hasDerivWithinAt`, `ODE.scalarQuat_ivp_iff`,
  `ODE.scalarQuat_periodic_zero_iff`, `ODE.scalarQuat_existsUnique_periodic_of_ne`.
* `ODE.quatShearGenFinTwo`, `ODE.quatTimeCoeffFinTwo`, `ODE.quatFundFinTwo`,
  `ODE.isQuatNormalFundMatrixOn_quatFundFinTwo`, `ODE.isUnit_quatFundFinTwo_zero_sub_pi`,
  `ODE.exists_quatFinTwo_witnesses`.
-/

public section

namespace ODE

open Set intervalIntegral
open scoped Quaternion Matrix Matrix.Norms.Operator Topology

/-! ### 1. Periodic Fredholm Alternative on `[0, T]` and Globally on `ℝ` -/

section PeriodicFredholm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Periodic Fredholm alternative (homogeneous `[0, T]` BVP).** For `0 ≤ T` and a fundamental
matrix `Φ` on `[0, T]`, every homogeneous solution on `[0, T]` satisfying `x 0 = x T` vanishes on
`[0, T]` if and only if `Φ 0 - Φ T` is a unit in `Matrix n n ℍ[ℝ]`. -/
theorem isQuatHomogSolOn_Icc_bvp_zero_iff_isUnit {A : ℝ → Matrix n n ℍ[ℝ]} {T : ℝ} (hT : 0 ≤ T)
    {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatFundMatrixOn A (Icc 0 T) Φ) :
    (∀ x : ℝ → n → ℍ[ℝ], IsQuatHomogSolOn A (Icc 0 T) x → x 0 = x T →
      ∀ t ∈ Icc 0 T, x t = 0) ↔ IsUnit (Φ 0 - Φ T) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTmem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  constructor
  · intro hall
    rw [← forall_mulVec_eq_zero_iff_isUnit_quaternion]
    intro c hc
    let x : ℝ → n → ℍ[ℝ] := fun t ↦ Φ t *ᵥ c
    have hx : IsQuatHomogSolOn A (Icc 0 T) x := IsQuatHomogSolOn.mulVec_const hΦ.isQuatSolMatrixOn c
    have hxbvp : x 0 = x T := sub_eq_zero.mp (by
      simpa only [x, Matrix.sub_mulVec] using hc)
    have hx0 : Φ 0 *ᵥ c = 0 := hall x hx hxbvp 0 h0
    exact (mulVec_injective_iff_isUnit_quaternion (Φ 0)).2 (hΦ.isUnit h0)
      (hx0.trans (Matrix.mulVec_zero _).symm)
  · intro hunit x hx hxbvp t ht
    obtain ⟨c, hc⟩ := (isQuatHomogSolOn_iff_eq_mulVec ordConnected_Icc hΦ).1 hx
    have hsub : (Φ 0 - Φ T) *ᵥ c = 0 := by
      rw [Matrix.sub_mulVec, ← hc 0 h0, ← hc T hTmem, hxbvp, sub_self]
    have hc0 : c = 0 := (mulVec_injective_iff_isUnit_quaternion (Φ 0 - Φ T)).2 hunit
      (hsub.trans (Matrix.mulVec_zero _).symm)
    rw [hc t ht, hc0, Matrix.mulVec_zero]

/-- **Explicit nonhomogeneous `[0, T]` BVP solution formula.** When `0 ≤ T`, `f` is continuous on
`[0, T]`, `Φ` is a fundamental matrix on `[0, T]`, and `IsUnit (Φ 0 - Φ T)`, `x` solves
`x' = A *ᵥ x + f` on `[0, T]` with `x 0 = x T` if and only if on `[0, T]` it equals the explicit
Fredholm Green formula. -/
theorem isQuatNonhomogSolOn_Icc_bvp_iff_of_isUnit {A : ℝ → Matrix n n ℍ[ℝ]} {f : ℝ → n → ℍ[ℝ]}
    {T : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T)) {Φ : ℝ → Matrix n n ℍ[ℝ]}
    (hΦ : IsQuatFundMatrixOn A (Icc 0 T) Φ) (hunit : IsUnit (Φ 0 - Φ T)) (x : ℝ → n → ℍ[ℝ]) :
    (IsQuatNonhomogSolOn A f (Icc 0 T) x ∧ x 0 = x T) ↔
      ∀ t ∈ Icc 0 T,
        x t = Φ t *ᵥ (Ring.inverse (Φ 0 - Φ T) *ᵥ
            (Φ T *ᵥ ∫ s in (0 : ℝ)..T, Ring.inverse (Φ s) *ᵥ f s)) +
          Φ t *ᵥ ∫ s in (0 : ℝ)..t, Ring.inverse (Φ s) *ᵥ f s := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTmem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  let I : n → ℍ[ℝ] := ∫ s in (0 : ℝ)..T, Ring.inverse (Φ s) *ᵥ f s
  let c₀ : n → ℍ[ℝ] := Ring.inverse (Φ 0 - Φ T) *ᵥ (Φ T *ᵥ I)
  constructor
  · rintro ⟨hx, hxbvp⟩
    obtain ⟨c, hc⟩ := (isQuatNonhomogSolOn_iff_variationOfConstants ordConnected_Icc hf hΦ h0).1 hx
    have hx0 : x 0 = Φ 0 *ᵥ c := by
      simpa only [intervalIntegral.integral_same, Matrix.mulVec_zero, add_zero] using hc 0 h0
    have hxT : x T = Φ T *ᵥ c + Φ T *ᵥ I := hc T hTmem
    have heq : (Φ 0 - Φ T) *ᵥ c = Φ T *ᵥ I := by
      rw [Matrix.sub_mulVec, ← hx0, hxbvp, hxT, add_sub_cancel_left]
    have hc_eq : c = c₀ := by
      have hmul := congrArg (fun w ↦ Ring.inverse (Φ 0 - Φ T) *ᵥ w) heq
      simpa only [c₀, Matrix.mulVec_mulVec, Ring.inverse_mul_cancel (Φ 0 - Φ T) hunit,
        Matrix.one_mulVec] using hmul
    intro t ht
    simpa only [hc_eq, c₀, I] using hc t ht
  · intro hformula
    refine ⟨(isQuatNonhomogSolOn_iff_variationOfConstants ordConnected_Icc hf hΦ h0).2
      ⟨c₀, hformula⟩, ?_⟩
    have hx0 : x 0 = Φ 0 *ᵥ c₀ := by
      simpa only [intervalIntegral.integral_same, Matrix.mulVec_zero, add_zero] using
        hformula 0 h0
    have hxT : x T = Φ T *ᵥ c₀ + Φ T *ᵥ I := hformula T hTmem
    have hdiff : x 0 - x T = 0 := by
      rw [hx0, hxT, sub_add_eq_sub_sub, ← Matrix.sub_mulVec]
      simp only [c₀, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Ring.mul_inverse_cancel (Φ 0 - Φ T) hunit, Matrix.one_mul, sub_self]
    exact sub_eq_zero.mp hdiff

/-- **Periodic Fredholm alternative (nonhomogeneous `[0, T]` BVP existence and uniqueness).** -/
theorem existsUnique_isQuatNonhomogSolOn_Icc_bvp_of_isUnit {A : ℝ → Matrix n n ℍ[ℝ]}
    {f : ℝ → n → ℍ[ℝ]} {T : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatFundMatrixOn A (Icc 0 T) Φ)
    (hunit : IsUnit (Φ 0 - Φ T)) :
    ∃ x : ℝ → n → ℍ[ℝ],
      IsQuatNonhomogSolOn A f (Icc 0 T) x ∧ x 0 = x T ∧
        ∀ y : ℝ → n → ℍ[ℝ], IsQuatNonhomogSolOn A f (Icc 0 T) y → y 0 = y T →
          Set.EqOn y x (Icc 0 T) := by
  let x : ℝ → n → ℍ[ℝ] := fun t ↦
    Φ t *ᵥ (Ring.inverse (Φ 0 - Φ T) *ᵥ
        (Φ T *ᵥ ∫ s in (0 : ℝ)..T, Ring.inverse (Φ s) *ᵥ f s)) +
      Φ t *ᵥ ∫ s in (0 : ℝ)..t, Ring.inverse (Φ s) *ᵥ f s
  have hx : IsQuatNonhomogSolOn A f (Icc 0 T) x ∧ x 0 = x T :=
    (isQuatNonhomogSolOn_Icc_bvp_iff_of_isUnit hT hf hΦ hunit x).2 fun _ _ ↦ rfl
  refine ⟨x, hx.1, hx.2, fun y hy hybvp t ht ↦ ?_⟩
  exact (isQuatNonhomogSolOn_Icc_bvp_iff_of_isUnit hT hf hΦ hunit y).1 ⟨hy, hybvp⟩ t ht

omit [DecidableEq n] in
/-- **Periodicity characterization on `ℝ`.** A global solution `x` of `x' = A *ᵥ x + f` with
`T`-periodic `A` and `f` is `T`-periodic on `ℝ` if and only if `x 0 = x T`. -/
theorem isQuatNonhomogSolOn_univ_periodic_iff_apply_zero_eq {A : ℝ → Matrix n n ℍ[ℝ]}
    {f : ℝ → n → ℍ[ℝ]} {T : ℝ} (hperA : Function.Periodic A T) (hperf : Function.Periodic f T)
    {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatFundMatrixOn A Set.univ Φ) {x : ℝ → n → ℍ[ℝ]}
    (hx : IsQuatNonhomogSolOn A f Set.univ x) :
    Function.Periodic x T ↔ x 0 = x T := by
  classical
  constructor
  · intro hperx
    simpa only [zero_add] using (hperx 0).symm
  · intro h0T t
    let y : ℝ → n → ℍ[ℝ] := fun s ↦ x (s + T) - x s
    have hy : IsQuatHomogSolOn A Set.univ y := by
      rw [isQuatHomogSolOn_iff]
      intro s _
      have hshift : HasDerivWithinAt (fun τ ↦ x (τ + T)) (A s *ᵥ x (s + T) + f s) Set.univ s := by
        rw [hasDerivWithinAt_univ]
        have hs' : HasDerivAt x (A (s + T) *ᵥ x (s + T) + f (s + T)) (s + T) :=
          hasDerivWithinAt_univ.1 ((isQuatNonhomogSolOn_iff.1 hx) (s + T) (Set.mem_univ _))
        simpa only [Function.comp_def, hperA s, hperf s] using hs'.comp_add_const s T
      refine (hshift.sub ((isQuatNonhomogSolOn_iff.1 hx) s (Set.mem_univ s))).congr_deriv ?_
      rw [Matrix.mulVec_sub]
      abel
    have hy0 : y 0 = 0 := by simp only [y, zero_add, h0T, sub_self]
    have hyt := eq_mulVec_ringInverse_mulVec_of_isQuatHomogSolOn ordConnected_univ hΦ hy
      (Set.mem_univ 0) (Set.mem_univ t)
    rw [hy0, Matrix.mulVec_zero, Matrix.mulVec_zero] at hyt
    exact sub_eq_zero.mp hyt

/-- **Periodic Fredholm alternative (homogeneous global problem).** For `T`-periodic `A` and a
global fundamental matrix `Φ`, the homogeneous system `x' = A *ᵥ x` has only the zero `T`-periodic
solution if and only if `IsUnit (Φ 0 - Φ T)`. -/
theorem isQuatHomogSolOn_univ_periodic_zero_iff_isUnit {A : ℝ → Matrix n n ℍ[ℝ]} {T : ℝ}
    (hperA : Function.Periodic A T) {Φ : ℝ → Matrix n n ℍ[ℝ]}
    (hΦ : IsQuatFundMatrixOn A Set.univ Φ) :
    (∀ x : ℝ → n → ℍ[ℝ], IsQuatHomogSolOn A Set.univ x → Function.Periodic x T → x = 0) ↔
      IsUnit (Φ 0 - Φ T) := by
  have hper0 : Function.Periodic (0 : ℝ → n → ℍ[ℝ]) T := fun _ ↦ rfl
  constructor
  · intro hall
    rw [← forall_mulVec_eq_zero_iff_isUnit_quaternion]
    intro c hc
    let x : ℝ → n → ℍ[ℝ] := fun t ↦ Φ t *ᵥ c
    have hx : IsQuatHomogSolOn A Set.univ x := IsQuatHomogSolOn.mulVec_const hΦ.isQuatSolMatrixOn c
    have h0T : x 0 = x T := sub_eq_zero.mp (by simpa only [x, Matrix.sub_mulVec] using hc)
    have hperx : Function.Periodic x T :=
      (isQuatNonhomogSolOn_univ_periodic_iff_apply_zero_eq hperA hper0 hΦ
        hx.isQuatNonhomogSolOn).2 h0T
    have hx0 : Φ 0 *ᵥ c = 0 := congrFun (hall x hx hperx) 0
    exact (mulVec_injective_iff_isUnit_quaternion (Φ 0)).2 (hΦ.isUnit (Set.mem_univ 0))
      (hx0.trans (Matrix.mulVec_zero _).symm)
  · intro hunit x hx hperx
    obtain ⟨c, hc⟩ := (isQuatHomogSolOn_iff_eq_mulVec ordConnected_univ hΦ).1 hx
    have h0T : x 0 = x T :=
      (isQuatNonhomogSolOn_univ_periodic_iff_apply_zero_eq hperA hper0 hΦ
        hx.isQuatNonhomogSolOn).1 hperx
    have hsub : (Φ 0 - Φ T) *ᵥ c = 0 := by
      rw [Matrix.sub_mulVec, ← hc 0 (Set.mem_univ 0), ← hc T (Set.mem_univ T), h0T, sub_self]
    have hc0 : c = 0 := (mulVec_injective_iff_isUnit_quaternion (Φ 0 - Φ T)).2 hunit
      (hsub.trans (Matrix.mulVec_zero _).symm)
    funext t i
    have ht := hc t (Set.mem_univ t)
    rw [hc0, Matrix.mulVec_zero] at ht
    simpa only [Pi.zero_apply] using congrFun ht i

/-- **Explicit global `T`-periodic Fredholm solution formula.** When `A` and `f` are `T`-periodic,
`f` is continuous, `Φ` is a global fundamental matrix on `Set.univ`, and `IsUnit (Φ 0 - Φ T)`, `x`
is a global `T`-periodic solution of `x' = A *ᵥ x + f` if and only if it equals the explicit
Fredholm Green formula everywhere on `ℝ`. -/
theorem isQuatNonhomogSolOn_univ_periodic_iff_of_isUnit {A : ℝ → Matrix n n ℍ[ℝ]}
    {f : ℝ → n → ℍ[ℝ]} {T : ℝ} (hperA : Function.Periodic A T) (hperf : Function.Periodic f T)
    (hf : Continuous f) {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatFundMatrixOn A Set.univ Φ)
    (hunit : IsUnit (Φ 0 - Φ T)) (x : ℝ → n → ℍ[ℝ]) :
    (IsQuatNonhomogSolOn A f Set.univ x ∧ Function.Periodic x T) ↔
      ∀ t : ℝ,
        x t = Φ t *ᵥ (Ring.inverse (Φ 0 - Φ T) *ᵥ
            (Φ T *ᵥ ∫ s in (0 : ℝ)..T, Ring.inverse (Φ s) *ᵥ f s)) +
          Φ t *ᵥ ∫ s in (0 : ℝ)..t, Ring.inverse (Φ s) *ᵥ f s := by
  let I : n → ℍ[ℝ] := ∫ s in (0 : ℝ)..T, Ring.inverse (Φ s) *ᵥ f s
  let c₀ : n → ℍ[ℝ] := Ring.inverse (Φ 0 - Φ T) *ᵥ (Φ T *ᵥ I)
  constructor
  · rintro ⟨hx, hperx⟩
    have h0T : x 0 = x T :=
      (isQuatNonhomogSolOn_univ_periodic_iff_apply_zero_eq hperA hperf hΦ hx).1 hperx
    obtain ⟨c, hc⟩ := (isQuatNonhomogSolOn_iff_variationOfConstants ordConnected_univ
      hf.continuousOn hΦ (Set.mem_univ 0)).1 hx
    have hx0 : x 0 = Φ 0 *ᵥ c := by
      simpa only [intervalIntegral.integral_same, Matrix.mulVec_zero, add_zero] using
        hc 0 (Set.mem_univ 0)
    have hxT : x T = Φ T *ᵥ c + Φ T *ᵥ I := hc T (Set.mem_univ T)
    have heq : (Φ 0 - Φ T) *ᵥ c = Φ T *ᵥ I := by
      rw [Matrix.sub_mulVec, ← hx0, h0T, hxT, add_sub_cancel_left]
    have hc_eq : c = c₀ := by
      have hmul := congrArg (fun w ↦ Ring.inverse (Φ 0 - Φ T) *ᵥ w) heq
      simpa only [c₀, Matrix.mulVec_mulVec, Ring.inverse_mul_cancel (Φ 0 - Φ T) hunit,
        Matrix.one_mulVec] using hmul
    intro t
    simpa only [hc_eq, c₀, I] using hc t (Set.mem_univ t)
  · intro hformula
    have hx : IsQuatNonhomogSolOn A f Set.univ x :=
      (isQuatNonhomogSolOn_iff_variationOfConstants ordConnected_univ hf.continuousOn hΦ
        (Set.mem_univ 0)).2 ⟨c₀, fun t _ ↦ hformula t⟩
    have hx0 : x 0 = Φ 0 *ᵥ c₀ := by
      simpa only [intervalIntegral.integral_same, Matrix.mulVec_zero, add_zero] using hformula 0
    have hxT : x T = Φ T *ᵥ c₀ + Φ T *ᵥ I := hformula T
    have h0T : x 0 = x T := sub_eq_zero.mp (by
      rw [hx0, hxT, sub_add_eq_sub_sub, ← Matrix.sub_mulVec]
      simp only [c₀, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Ring.mul_inverse_cancel (Φ 0 - Φ T) hunit, Matrix.one_mul, sub_self])
    exact ⟨hx, (isQuatNonhomogSolOn_univ_periodic_iff_apply_zero_eq hperA hperf hΦ hx).2 h0T⟩

/-- **Periodic Fredholm alternative (nonhomogeneous global problem existence and uniqueness).**
When `A` and `f` are `T`-periodic, `f` is continuous, `Φ` is a global fundamental matrix on
`Set.univ`, and `IsUnit (Φ 0 - Φ T)`, there exists a unique global `T`-periodic solution of
`x' = A *ᵥ x + f`. -/
theorem existsUnique_isQuatNonhomogSolOn_univ_periodic_of_isUnit {A : ℝ → Matrix n n ℍ[ℝ]}
    {f : ℝ → n → ℍ[ℝ]} {T : ℝ} (hperA : Function.Periodic A T) (hperf : Function.Periodic f T)
    (hf : Continuous f) {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatFundMatrixOn A Set.univ Φ)
    (hunit : IsUnit (Φ 0 - Φ T)) :
    ∃! x : ℝ → n → ℍ[ℝ], IsQuatNonhomogSolOn A f Set.univ x ∧ Function.Periodic x T := by
  let x : ℝ → n → ℍ[ℝ] := fun t ↦
    Φ t *ᵥ (Ring.inverse (Φ 0 - Φ T) *ᵥ
        (Φ T *ᵥ ∫ s in (0 : ℝ)..T, Ring.inverse (Φ s) *ᵥ f s)) +
      Φ t *ᵥ ∫ s in (0 : ℝ)..t, Ring.inverse (Φ s) *ᵥ f s
  refine ⟨x, (isQuatNonhomogSolOn_univ_periodic_iff_of_isUnit hperA hperf hf hΦ hunit x).2
    (fun _ ↦ rfl), fun y hy ↦ funext fun t ↦ ?_⟩
  exact (isQuatNonhomogSolOn_univ_periodic_iff_of_isUnit hperA hperf hf hΦ hunit y).1 hy t

end PeriodicFredholm

/-! ### 2. Scalar `n = 1` Specialization over `ℍ[ℝ]` -/

section ScalarFinOne

private def finOneMat (q : ℍ[ℝ]) : Matrix (Fin 1) (Fin 1) ℍ[ℝ] :=
  Matrix.of fun _ _ ↦ q

private def finOneVec (q : ℍ[ℝ]) : Fin 1 → ℍ[ℝ] :=
  fun _ ↦ q

private theorem finOneMat_mulVec (a x : ℍ[ℝ]) :
    finOneMat a *ᵥ finOneVec x = finOneVec (a * x) := by
  funext i
  simp [finOneMat, finOneVec, Matrix.mulVec, dotProduct]

private theorem finOneMat_mul (a b : ℍ[ℝ]) :
    finOneMat a * finOneMat b = finOneMat (a * b) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i; fin_cases j
  simp [finOneMat, Matrix.mul_apply]

private theorem finOneMat_one : finOneMat 1 = (1 : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i; fin_cases j; rfl

/-- A `1 × 1` quaternionic matrix `Matrix.of fun _ _ : Fin 1 ↦ q` is a unit if and only if
`q ≠ 0`. -/
theorem isUnit_finOne_iff (q : ℍ[ℝ]) : IsUnit (Matrix.of fun _ _ : Fin 1 ↦ q) ↔ q ≠ 0 := by
  constructor
  · rintro ⟨u, hu⟩ hq
    have hmul : (Matrix.of fun _ _ : Fin 1 ↦ q) * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) = 1 := by
      rw [← hu, Units.mul_inv]
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℍ[ℝ] ↦ M 0 0) hmul
    simp [Matrix.mul_apply, hq] at h00
  · intro hq
    refine ⟨⟨Matrix.of fun _ _ ↦ q, Matrix.of fun _ _ ↦ q⁻¹, ?_, ?_⟩, rfl⟩
    · rw [← finOneMat_one, show (Matrix.of fun _ _ : Fin 1 ↦ q) = finOneMat q from rfl,
        show (Matrix.of fun _ _ : Fin 1 ↦ q⁻¹) = finOneMat q⁻¹ from rfl, finOneMat_mul,
        mul_inv_cancel₀ hq]
    · rw [← finOneMat_one, show (Matrix.of fun _ _ : Fin 1 ↦ q) = finOneMat q from rfl,
        show (Matrix.of fun _ _ : Fin 1 ↦ q⁻¹) = finOneMat q⁻¹ from rfl, finOneMat_mul,
        inv_mul_cancel₀ hq]

/-- Explicit `Ring.inverse` formula for `1 × 1` quaternionic matrices. -/
theorem ringInverse_finOne (q : ℍ[ℝ]) :
    Ring.inverse (Matrix.of fun _ _ : Fin 1 ↦ q) = Matrix.of fun _ _ : Fin 1 ↦ q⁻¹ := by
  by_cases hq : q = 0
  · subst hq
    have hzero : (Matrix.of fun _ _ : Fin 1 ↦ (0 : ℍ[ℝ])) = 0 := rfl
    rw [hzero, Ring.inverse_zero, inv_zero]
    rfl
  · have hinv : Matrix.of (fun _ _ : Fin 1 ↦ q) * Matrix.of (fun _ _ : Fin 1 ↦ q⁻¹) = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply, mul_inv_cancel₀ hq]
    have hl : Ring.inverse (Matrix.of fun _ _ : Fin 1 ↦ q) *
        (Matrix.of (fun _ _ : Fin 1 ↦ q) * Matrix.of (fun _ _ : Fin 1 ↦ q⁻¹)) =
        Ring.inverse (Matrix.of fun _ _ : Fin 1 ↦ q) := by
      rw [hinv, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Ring.inverse_mul_cancel _ ((isUnit_finOne_iff q).2 hq),
      Matrix.one_mul] at hl
    exact hl.symm

private noncomputable def finOneVecCLM : (Fin 1 → ℍ[ℝ]) →L[ℝ] ℍ[ℝ] :=
  ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℍ[ℝ]) 0

/-- Scalar `Fin 1` equivalence for homogeneous quaternionic ODEs `y' = a * y`. -/
theorem isQuatHomogSolOn_finOne_iff {a y : ℝ → ℍ[ℝ]} {J : Set ℝ} :
    IsQuatHomogSolOn (fun t ↦ Matrix.of fun (_ _ : Fin 1) ↦ a t) J (fun t (_ : Fin 1) ↦ y t) ↔
      ∀ t ∈ J, HasDerivWithinAt y (a t * y t) J t := by
  rw [isQuatHomogSolOn_iff]
  refine forall₂_congr fun t _ ↦ ?_
  rw [hasDerivWithinAt_pi, Fin.forall_fin_one]
  have hmul : (Matrix.of fun (_ _ : Fin 1) ↦ a t) *ᵥ (fun (_ : Fin 1) ↦ y t) =
      finOneVec (a t * y t) := finOneMat_mulVec (a t) (y t)
  simp only [hmul, finOneVec]

/-- Scalar `Fin 1` equivalence for nonhomogeneous quaternionic ODEs `y' = a * y + f`. -/
theorem isQuatNonhomogSolOn_finOne_iff {a f y : ℝ → ℍ[ℝ]} {J : Set ℝ} :
    IsQuatNonhomogSolOn (fun t ↦ Matrix.of fun (_ _ : Fin 1) ↦ a t) (fun t (_ : Fin 1) ↦ f t) J
      (fun t (_ : Fin 1) ↦ y t) ↔ ∀ t ∈ J, HasDerivWithinAt y (a t * y t + f t) J t := by
  rw [isQuatNonhomogSolOn_iff]
  refine forall₂_congr fun t _ ↦ ?_
  rw [hasDerivWithinAt_pi, Fin.forall_fin_one]
  have hmul : (Matrix.of fun (_ _ : Fin 1) ↦ a t) *ᵥ (fun (_ : Fin 1) ↦ y t) =
      finOneVec (a t * y t) := finOneMat_mulVec (a t) (y t)
  simp only [Pi.add_apply, hmul, finOneVec]

/-- Scalar `Fin 1` equivalence for quaternionic fundamental solutions. -/
theorem isQuatFundMatrixOn_finOne_iff {a φ : ℝ → ℍ[ℝ]} {J : Set ℝ} :
    IsQuatFundMatrixOn (fun t ↦ Matrix.of fun (_ _ : Fin 1) ↦ a t) J
        (fun t ↦ Matrix.of fun (_ _ : Fin 1) ↦ φ t) ↔
      (∀ t ∈ J, HasDerivWithinAt φ (a t * φ t) J t) ∧ ∀ t ∈ J, φ t ≠ 0 := by
  rw [isQuatFundMatrixOn_iff_isUnit, isQuatSolMatrixOn_iff_cols, Fin.forall_fin_one]
  have hcol : (fun t ↦ (Matrix.of fun (_ _ : Fin 1) ↦ φ t).col 0) =
      fun t (_ : Fin 1) ↦ φ t := by
    funext t i
    fin_cases i
    rfl
  rw [hcol]
  exact and_congr isQuatHomogSolOn_finOne_iff
    (forall₂_congr fun t _ ↦ isUnit_finOne_iff (φ t))

/-- **Scalar quaternionic homogeneous representation.** On an order-connected interval `J ⊆ ℝ`,
if `φ` solves `φ' = a * φ` and never vanishes on `J`, then every solution `y` of `y' = a * y` on
`J` satisfies `y t = φ t * ((φ t₀)⁻¹ * y t₀)` for all `t₀, t ∈ J`. -/
theorem scalarQuat_eq_mul_inv_mul_of_hasDerivWithinAt {a φ y : ℝ → ℍ[ℝ]} {J : Set ℝ}
    (hJ : J.OrdConnected) (hφ : ∀ t ∈ J, HasDerivWithinAt φ (a t * φ t) J t)
    (hφ0 : ∀ t ∈ J, φ t ≠ 0) (hy : ∀ t ∈ J, HasDerivWithinAt y (a t * y t) J t) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    y t = φ t * ((φ t₀)⁻¹ * y t₀) := by
  have hfund := isQuatFundMatrixOn_finOne_iff.2 ⟨hφ, hφ0⟩
  have hsol := isQuatHomogSolOn_finOne_iff.2 hy
  have h := eq_mulVec_ringInverse_mulVec_of_isQuatHomogSolOn hJ hfund hsol ht₀ ht
  have h0 := congrFun h 0
  rw [ringInverse_finOne (φ t₀)] at h0
  simpa only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.of_apply] using h0

/-- **Scalar quaternionic IVP formula.** On an order-connected interval `J ⊆ ℝ` with continuous
`f : ℝ → ℍ[ℝ]`, nonvanishing solution `φ` of `φ' = a * φ` on `J`, and `t₀ ∈ J`, `y` solves
`y' = a * y + f` on `J` with `y t₀ = y₀` if and only if
`∀ t ∈ J, y t = φ t * ((φ t₀)⁻¹ * y₀) + φ t * ∫ s in t₀..t, (φ s)⁻¹ * f s`. -/
theorem scalarQuat_ivp_iff {a f φ y : ℝ → ℍ[ℝ]} {J : Set ℝ} (hJ : J.OrdConnected)
    (hf : ContinuousOn f J) (hφ : ∀ t ∈ J, HasDerivWithinAt φ (a t * φ t) J t)
    (hφ0 : ∀ t ∈ J, φ t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {y₀ : ℍ[ℝ]} :
    ((∀ t ∈ J, HasDerivWithinAt y (a t * y t + f t) J t) ∧ y t₀ = y₀) ↔
      ∀ t ∈ J, y t = φ t * ((φ t₀)⁻¹ * y₀) + φ t * ∫ s in t₀..t, (φ s)⁻¹ * f s := by
  let A : ℝ → Matrix (Fin 1) (Fin 1) ℍ[ℝ] := fun t ↦ finOneMat (a t)
  let F : ℝ → Fin 1 → ℍ[ℝ] := fun t _ ↦ f t
  let Φ : ℝ → Matrix (Fin 1) (Fin 1) ℍ[ℝ] := fun t ↦ finOneMat (φ t)
  let Y : ℝ → Fin 1 → ℍ[ℝ] := fun t _ ↦ y t
  have hfund : IsQuatFundMatrixOn A J Φ := isQuatFundMatrixOn_finOne_iff.2 ⟨hφ, hφ0⟩
  have hFc : ContinuousOn F J := fun t ht ↦ continuousOn_pi.2 (fun _ ↦ hf) t ht
  have hivp := isQuatNonhomogSolOn_ivp_iff (A := A) (f := F) (Φ := Φ) hJ hFc hfund ht₀
    (x₀ := fun _ ↦ y₀) (x := Y)
  have hLHS : ((∀ t ∈ J, HasDerivWithinAt y (a t * y t + f t) J t) ∧ y t₀ = y₀) ↔
      (IsQuatNonhomogSolOn A F J Y ∧ Y t₀ = fun _ ↦ y₀) := by
    have hiff : IsQuatNonhomogSolOn A F J Y ↔ ∀ t ∈ J, HasDerivWithinAt y (a t * y t + f t) J t :=
      isQuatNonhomogSolOn_finOne_iff
    rw [hiff]
    exact and_congr Iff.rfl ⟨fun h ↦ funext fun _ ↦ h, fun h ↦ congrFun h 0⟩
  have hint_eq : ∀ t ∈ J,
      (Φ t *ᵥ ∫ s in t₀..t, Ring.inverse (Φ s) *ᵥ F s) 0 = φ t * ∫ s in t₀..t, (φ s)⁻¹ * f s := by
    intro t ht
    have hg_cont : ContinuousOn (fun s ↦ Ring.inverse (Φ s) *ᵥ F s) J := by
      rw [continuousOn_pi]
      intro i
      fin_cases i
      have hterm : ContinuousOn (fun s ↦ Ring.inverse (Φ s) 0 0 * F s 0) J :=
        ((continuous_apply_apply (0 : Fin 1) (0 : Fin 1)).continuousOn.comp
          (continuousOn_ringInverse_of_isQuatFundMatrixOn hfund) (Set.mapsTo_univ _ _)).mul hf
      simpa only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Fin.zero_eta] using hterm
    have hint : IntervalIntegrable (fun s ↦ Ring.inverse (Φ s) *ᵥ F s) MeasureTheory.volume t₀ t :=
      (hg_cont.mono (hJ.uIcc_subset ht₀ ht)).intervalIntegrable
    have hcomp :
        (∫ s in t₀..t, Ring.inverse (Φ s) *ᵥ F s) 0 = ∫ s in t₀..t, (φ s)⁻¹ * f s := by
      have hev := (finOneVecCLM.intervalIntegral_comp_comm hint).symm
      have hfun : (fun x ↦ finOneVecCLM (Ring.inverse (Φ x) *ᵥ F x)) =
          fun s ↦ (φ s)⁻¹ * f s := by
        funext s
        simp only [finOneVecCLM, ContinuousLinearMap.proj_apply, Φ, finOneMat, ringInverse_finOne,
          Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Matrix.of_apply, F]
      rw [hfun] at hev
      exact hev
    calc
      (Φ t *ᵥ ∫ s in t₀..t, Ring.inverse (Φ s) *ᵥ F s) 0
        = φ t * (∫ s in t₀..t, Ring.inverse (Φ s) *ᵥ F s) 0 := by
          simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, Φ, finOneMat, Matrix.of_apply]
      _ = φ t * ∫ s in t₀..t, (φ s)⁻¹ * f s := by rw [hcomp]
  rw [hLHS, hivp]
  constructor
  · intro h t ht
    have h0 := congrFun (h t ht) 0
    rw [Pi.add_apply, hint_eq t ht] at h0
    have hinit : (Φ t *ᵥ (Ring.inverse (Φ t₀) *ᵥ fun _ : Fin 1 ↦ y₀)) 0 =
        φ t * ((φ t₀)⁻¹ * y₀) := by
      simp only [Φ, finOneMat, ringInverse_finOne, Matrix.mulVec, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply]
    rwa [hinit] at h0
  · intro h t ht
    funext i
    fin_cases i
    change y t = (Φ t *ᵥ (Ring.inverse (Φ t₀) *ᵥ fun _ : Fin 1 ↦ y₀)) 0 +
      (Φ t *ᵥ ∫ s in t₀..t, Ring.inverse (Φ s) *ᵥ F s) 0
    rw [hint_eq t ht]
    have hinit : (Φ t *ᵥ (Ring.inverse (Φ t₀) *ᵥ fun _ : Fin 1 ↦ y₀)) 0 =
        φ t * ((φ t₀)⁻¹ * y₀) := by
      simp only [Φ, finOneMat, ringInverse_finOne, Matrix.mulVec, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply]
    rw [hinit]
    exact h t ht

/-- **Scalar quaternionic homogeneous periodic Fredholm alternative.** -/
theorem scalarQuat_periodic_zero_iff {a φ : ℝ → ℍ[ℝ]} {T : ℝ} (hpera : Function.Periodic a T)
    (hφ : ∀ t, HasDerivAt φ (a t * φ t) t) (hφ0 : ∀ t, φ t ≠ 0) :
    (∀ y : ℝ → ℍ[ℝ], (∀ t, HasDerivAt y (a t * y t) t) → Function.Periodic y T → y = 0) ↔
      φ 0 ≠ φ T := by
  let A : ℝ → Matrix (Fin 1) (Fin 1) ℍ[ℝ] := fun t ↦ finOneMat (a t)
  let Φ : ℝ → Matrix (Fin 1) (Fin 1) ℍ[ℝ] := fun t ↦ finOneMat (φ t)
  have hperA : Function.Periodic A T := fun t ↦ Matrix.ext fun i j ↦ by
    simp [A, finOneMat, hpera t]
  have hfund : IsQuatFundMatrixOn A Set.univ Φ :=
    isQuatFundMatrixOn_finOne_iff.2 ⟨fun t _ ↦ (hφ t).hasDerivWithinAt, fun t _ ↦ hφ0 t⟩
  have hfred := isQuatHomogSolOn_univ_periodic_zero_iff_isUnit hperA hfund
  have hdiff : IsUnit (Φ 0 - Φ T) ↔ φ 0 ≠ φ T := by
    have hsub : Φ 0 - Φ T = Matrix.of (fun _ _ : Fin 1 ↦ φ 0 - φ T) := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i; fin_cases j; rfl
    rw [hsub, isUnit_finOne_iff, sub_ne_zero]
  rw [hdiff] at hfred
  rw [← hfred]
  constructor
  · intro hall Y hY hperY
    have hY' : IsQuatHomogSolOn A Set.univ (fun t _ ↦ Y t 0) :=
      hY.congr (fun _ _ ↦ rfl) (fun t _ ↦ funext fun i ↦ by fin_cases i; rfl)
    have hy := hall (fun t ↦ Y t 0)
      (fun t ↦ hasDerivWithinAt_univ.1
        ((isQuatHomogSolOn_finOne_iff (a := a) (y := fun t ↦ Y t 0)).1 hY' t (Set.mem_univ t)))
      (fun t ↦ congrFun (hperY t) 0)
    funext t i
    fin_cases i
    exact congrFun hy t
  · intro hall y hy hpery
    have hY := hall (fun t _ ↦ y t)
      (isQuatHomogSolOn_finOne_iff.2 fun t _ ↦ (hy t).hasDerivWithinAt)
      (fun t ↦ funext fun _ ↦ hpery t)
    funext t
    exact congrFun (congrFun hY t) 0

/-- **Scalar quaternionic nonhomogeneous periodic Fredholm alternative.** When `a` and `f` are
`T`-periodic, `f` is continuous, `φ` solves `φ' = a * φ` globally without zeros, and `φ 0 ≠ φ T`,
there exists a unique global `T`-periodic solution of `y' = a * y + f`, given by the explicit
periodic Variation-of-Constants formula. -/
theorem scalarQuat_existsUnique_periodic_of_ne {a f φ : ℝ → ℍ[ℝ]} {T : ℝ}
    (hpera : Function.Periodic a T) (hperf : Function.Periodic f T) (hf : Continuous f)
    (hφ : ∀ t, HasDerivAt φ (a t * φ t) t) (hφ0 : ∀ t, φ t ≠ 0) (hne : φ 0 ≠ φ T) :
    ∃! y : ℝ → ℍ[ℝ], (∀ t, HasDerivAt y (a t * y t + f t) t) ∧ Function.Periodic y T := by
  let A : ℝ → Matrix (Fin 1) (Fin 1) ℍ[ℝ] := fun t ↦ finOneMat (a t)
  let F : ℝ → Fin 1 → ℍ[ℝ] := fun t _ ↦ f t
  let Φ : ℝ → Matrix (Fin 1) (Fin 1) ℍ[ℝ] := fun t ↦ finOneMat (φ t)
  have hperA : Function.Periodic A T := fun t ↦ Matrix.ext fun i j ↦ by
    simp [A, finOneMat, hpera t]
  have hperF : Function.Periodic F T := fun t ↦ funext fun _ ↦ hperf t
  have hFc : Continuous F := continuous_pi fun _ ↦ hf
  have hfund : IsQuatFundMatrixOn A Set.univ Φ :=
    isQuatFundMatrixOn_finOne_iff.2 ⟨fun t _ ↦ (hφ t).hasDerivWithinAt, fun t _ ↦ hφ0 t⟩
  have hunit : IsUnit (Φ 0 - Φ T) := by
    have hsub : Φ 0 - Φ T = Matrix.of (fun _ _ : Fin 1 ↦ φ 0 - φ T) := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i; fin_cases j; rfl
    rw [hsub, isUnit_finOne_iff, sub_ne_zero]
    exact hne
  obtain ⟨Y, ⟨hY_sol, hY_per⟩, hY_uniq⟩ :=
    existsUnique_isQuatNonhomogSolOn_univ_periodic_of_isUnit hperA hperF hFc hfund hunit
  refine ⟨fun t ↦ Y t 0, ⟨fun t ↦ ?_, fun t ↦ congrFun (hY_per t) 0⟩, fun z ⟨hz_sol, hz_per⟩ ↦ ?_⟩
  · have hsol' : IsQuatNonhomogSolOn A F Set.univ (fun t _ ↦ Y t 0) :=
      hY_sol.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun t _ ↦ funext fun i ↦ by fin_cases i; rfl
    exact hasDerivWithinAt_univ.1
      ((isQuatNonhomogSolOn_finOne_iff (a := a) (f := f) (y := fun t ↦ Y t 0)).1
        hsol' t (Set.mem_univ t))
  · have hZ_sol : IsQuatNonhomogSolOn A F Set.univ (fun t _ ↦ z t) :=
      isQuatNonhomogSolOn_finOne_iff.2 fun t _ ↦ (hz_sol t).hasDerivWithinAt
    have hZ_per : Function.Periodic (fun t (_ : Fin 1) ↦ z t) T :=
      fun t ↦ funext fun _ ↦ hz_per t
    have hZ_eq := hY_uniq (fun t _ ↦ z t) ⟨hZ_sol, hZ_per⟩
    funext t
    exact congrFun (congrFun hZ_eq t) 0

end ScalarFinOne

/-! ### 3. Nontrivial Non-Commuting Scalar and `Fin 2` Quaternionic Witnesses -/

section Witnesses

private def qI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

private def qJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

private def qK : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

private theorem qI_mul_qI : qI * qI = (-1 : ℍ[ℝ]) := by ext <;> simp [qI]

private theorem qI_mul_qJ : qI * qJ = qK := by ext <;> simp [qI, qJ, qK]

private theorem qJ_mul_qI : qJ * qI = -qK := by ext <;> simp [qI, qJ, qK]

private theorem qI_mul_qJ_ne_qJ_mul_qI : qI * qJ ≠ qJ * qI := by
  rw [qI_mul_qJ, qJ_mul_qI]
  intro h
  have hk := congrArg QuaternionAlgebra.imK h
  simp [qK] at hk
  norm_num at hk

/-- Non-diagonal, non-commuting `2 × 2` quaternionic matrix `[[i, j], [0, i]]` satisfying
`A₀ * A₀ = -1`. -/
def quatShearGenFinTwo : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 1, 0⟩)
    else (if j = 0 then 0 else ⟨0, 1, 0, 0⟩)

/-- Entrywise evaluation of `ODE.quatShearGenFinTwo`. -/
@[simp, grind =]
theorem quatShearGenFinTwo_apply (i j : Fin 2) :
    quatShearGenFinTwo i j =
      if i = 0 then (if j = 0 then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 1, 0⟩)
      else (if j = 0 then 0 else ⟨0, 1, 0, 0⟩) := by
  unfold quatShearGenFinTwo
  rfl

/-- Squaring `ODE.quatShearGenFinTwo` yields `-1` because `i * j + j * i = k - k = 0` and
`i ^ 2 = -1`. -/
@[simp]
theorem quatShearGenFinTwo_mul_self : quatShearGenFinTwo * quatShearGenFinTwo = -1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Genuinely time-varying `π`-periodic `2 × 2` quaternionic coefficient matrix
`(1 + cos (2 t)) • quatShearGenFinTwo`. -/
noncomputable def quatTimeCoeffFinTwo (t : ℝ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  (1 + Real.cos (2 * t)) • quatShearGenFinTwo

/-- Unfolding formula for `ODE.quatTimeCoeffFinTwo`. -/
theorem quatTimeCoeffFinTwo_def (t : ℝ) :
    quatTimeCoeffFinTwo t = (1 + Real.cos (2 * t)) • quatShearGenFinTwo := by
  unfold quatTimeCoeffFinTwo
  rfl

/-- Pointwise evaluation of `ODE.quatTimeCoeffFinTwo`. -/
@[simp, grind =]
theorem quatTimeCoeffFinTwo_apply (t : ℝ) (i j : Fin 2) :
    quatTimeCoeffFinTwo t i j = (1 + Real.cos (2 * t)) • quatShearGenFinTwo i j := by
  rw [quatTimeCoeffFinTwo_def]
  rfl

/-- `ODE.quatTimeCoeffFinTwo` is `π`-periodic. -/
theorem periodic_quatTimeCoeffFinTwo : Function.Periodic quatTimeCoeffFinTwo Real.pi := by
  intro t
  simp only [quatTimeCoeffFinTwo_def, mul_add, Real.cos_add_two_pi]

/-- Explicit closed-form normal fundamental matrix
`cos (t + sin (2 t) / 2) • 1 + sin (t + sin (2 t) / 2) • quatShearGenFinTwo`
for `ODE.quatTimeCoeffFinTwo` normalized at `t₀ = 0`. -/
noncomputable def quatFundFinTwo (t : ℝ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Real.cos (t + Real.sin (2 * t) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) +
    Real.sin (t + Real.sin (2 * t) / 2) • quatShearGenFinTwo

/-- Unfolding formula for `ODE.quatFundFinTwo`. -/
theorem quatFundFinTwo_def (t : ℝ) :
    quatFundFinTwo t =
      Real.cos (t + Real.sin (2 * t) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) +
        Real.sin (t + Real.sin (2 * t) / 2) • quatShearGenFinTwo := by
  unfold quatFundFinTwo
  rfl

/-- Normalization at `t = 0`: `quatFundFinTwo 0 = 1`. -/
@[simp]
theorem quatFundFinTwo_zero : quatFundFinTwo 0 = 1 := by
  simp [quatFundFinTwo_def]

/-- Evaluation at `t = π`: `quatFundFinTwo Real.pi = -1`. -/
@[simp]
theorem quatFundFinTwo_pi : quatFundFinTwo Real.pi = -1 := by
  rw [quatFundFinTwo_def, show (2 : ℝ) * Real.pi = 2 * Real.pi from rfl, Real.sin_two_pi,
    zero_div, add_zero, Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_one_smul]

/-- Explicit inverse of `quatFundFinTwo t`:
`cos θ • 1 - sin θ • quatShearGenFinTwo`. -/
private noncomputable def quatFundFinTwoInv (t : ℝ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Real.cos (t + Real.sin (2 * t) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) -
    Real.sin (t + Real.sin (2 * t) / 2) • quatShearGenFinTwo

private theorem quatFundFinTwo_mul_inv (t : ℝ) :
    quatFundFinTwo t * quatFundFinTwoInv t = 1 := by
  rw [quatFundFinTwo_def, quatFundFinTwoInv]
  set θ : ℝ := t + Real.sin (2 * t) / 2
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, quatShearGenFinTwo_mul_self]
  simp only [Matrix.one_mul, smul_smul, smul_neg, sub_neg_eq_add,
    mul_comm (Real.cos θ) (Real.sin θ)]
  have hsq : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    simpa only [sq] using Real.cos_sq_add_sin_sq θ
  calc
    (Real.cos θ * Real.cos θ) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) -
          (Real.sin θ * Real.cos θ) • quatShearGenFinTwo +
        ((Real.sin θ * Real.cos θ) • quatShearGenFinTwo +
          (Real.sin θ * Real.sin θ) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]))
      = (Real.cos θ * Real.cos θ) • 1 + (Real.sin θ * Real.sin θ) • 1 := by abel
    _ = 1 := by rw [← add_smul, hsq, one_smul]

private theorem quatFundFinTwoInv_mul (t : ℝ) :
    quatFundFinTwoInv t * quatFundFinTwo t = 1 := by
  rw [quatFundFinTwo_def, quatFundFinTwoInv]
  set θ : ℝ := t + Real.sin (2 * t) / 2
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, quatShearGenFinTwo_mul_self]
  simp only [Matrix.one_mul, smul_smul, smul_neg, mul_comm (Real.cos θ) (Real.sin θ)]
  have hsq : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    simpa only [sq] using Real.cos_sq_add_sin_sq θ
  calc
    (Real.cos θ * Real.cos θ) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) +
          (Real.sin θ * Real.cos θ) • quatShearGenFinTwo -
        ((Real.sin θ * Real.cos θ) • quatShearGenFinTwo +
          -((Real.sin θ * Real.sin θ) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ])))
      = (Real.cos θ * Real.cos θ) • 1 + (Real.sin θ * Real.sin θ) • 1 := by abel
    _ = 1 := by rw [← add_smul, hsq, one_smul]

/-- `ODE.quatFundFinTwo` is a global normal fundamental matrix at `t₀ = 0` for the time-varying
`π`-periodic quaternionic system `ODE.quatTimeCoeffFinTwo`. -/
theorem isQuatNormalFundMatrixOn_quatFundFinTwo :
    IsQuatNormalFundMatrixOn quatTimeCoeffFinTwo Set.univ 0 quatFundFinTwo := by
  rw [isQuatNormalFundMatrixOn_iff]
  refine ⟨isQuatFundMatrixOn_iff_isUnit.2 ⟨?_, fun t _ ↦ ?_⟩,
    Set.mem_univ 0, quatFundFinTwo_zero⟩
  · rw [isQuatSolMatrixOn_iff]
    intro t _
    have hθ : HasDerivAt (fun s ↦ s + Real.sin (2 * s) / 2) (1 + Real.cos (2 * t)) t := by
      have h2 : HasDerivAt (fun s ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      have hs : HasDerivAt (fun s ↦ Real.sin (2 * s) / 2) (Real.cos (2 * t)) t := by
        simpa [mul_comm] using ((Real.hasDerivAt_sin (2 * t)).comp t h2).div_const 2
      exact HasDerivAt.add (f := fun s : ℝ ↦ s) (hasDerivAt_id t) hs
    have hc : HasDerivAt (fun s ↦ Real.cos (s + Real.sin (2 * s) / 2))
        (-Real.sin (t + Real.sin (2 * t) / 2) * (1 + Real.cos (2 * t))) t :=
      (Real.hasDerivAt_cos _).comp t hθ
    have hsin : HasDerivAt (fun s ↦ Real.sin (s + Real.sin (2 * s) / 2))
        (Real.cos (t + Real.sin (2 * t) / 2) * (1 + Real.cos (2 * t))) t :=
      (Real.hasDerivAt_sin _).comp t hθ
    have hd1 := hc.smul_const (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    have hd2 := hsin.smul_const quatShearGenFinTwo
    refine (hd1.add hd2).hasDerivWithinAt.congr_deriv ?_
    rw [quatTimeCoeffFinTwo_def, quatFundFinTwo_def, Matrix.smul_mul, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, quatShearGenFinTwo_mul_self, smul_neg,
      smul_add, smul_neg, smul_smul, smul_smul, neg_mul, neg_smul]
    simp only [mul_comm (1 + Real.cos (2 * t)), add_comm]
  · exact ⟨⟨quatFundFinTwo t, quatFundFinTwoInv t,
      quatFundFinTwo_mul_inv t, quatFundFinTwoInv_mul t⟩, rfl⟩

/-- At period `T = π`, `quatFundFinTwo 0 - quatFundFinTwo π = 2 • 1` is a unit in
`Matrix (Fin 2) (Fin 2) ℍ[ℝ]`. -/
theorem isUnit_quatFundFinTwo_zero_sub_pi :
    IsUnit (quatFundFinTwo 0 - quatFundFinTwo Real.pi) := by
  rw [quatFundFinTwo_zero, quatFundFinTwo_pi, sub_neg_eq_add]
  refine ⟨⟨1 + 1, ((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ])), ?_, ?_⟩, rfl⟩
  · rw [Matrix.add_mul, Matrix.one_mul, ← add_smul]
    norm_num
  · rw [Matrix.mul_add, Matrix.mul_one, ← add_smul]
    norm_num

/-- **Combined scalar and `Fin 2` quaternionic witnesses.** Bundles:
1. a non-commuting scalar (`n = 1`) witness where `φ(π/2) * j ≠ j * φ(π/2)`;
2. the genuinely time-varying, non-diagonal, non-commuting `Fin 2` `π`-periodic fundamental
   matrix `ODE.quatFundFinTwo`, an explicit IVP verification at `x₀ = ![j, k]`, and the unique
   `π`-periodic solution for a non-constant `π`-periodic forcing `f`;
3. an autonomous `2π`-resonant sharpness witness exhibiting a nonzero `2π`-periodic solution
   when `IsUnit (Φ₀ 0 - Φ₀ (2 * π))` fails. -/
theorem exists_quatFinTwo_witnesses :
    ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ ≠ ⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩) ∧
    (∃ φ : ℝ → ℍ[ℝ],
      (∀ t, HasDerivAt φ ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * φ t) t) ∧ (∀ t, φ t ≠ 0) ∧
        φ (Real.pi / 2) * ⟨0, 0, 1, 0⟩ ≠ ⟨0, 0, 1, 0⟩ * φ (Real.pi / 2)) ∧
    (quatShearGenFinTwo 0 1 ≠ 0 ∧
      IsQuatNormalFundMatrixOn quatTimeCoeffFinTwo Set.univ 0 quatFundFinTwo ∧
      IsUnit (quatFundFinTwo 0 - quatFundFinTwo Real.pi) ∧
      IsQuatHomogSolOn quatTimeCoeffFinTwo Set.univ
        (fun t ↦ quatFundFinTwo t *ᵥ ![⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]) ∧
      (∀ x : ℝ → Fin 2 → ℍ[ℝ], IsQuatHomogSolOn quatTimeCoeffFinTwo Set.univ x →
        Function.Periodic x Real.pi → x = 0) ∧
      (∃! x : ℝ → Fin 2 → ℍ[ℝ],
        IsQuatNonhomogSolOn quatTimeCoeffFinTwo
          (fun t ↦ ![Real.cos (2 * t) • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]),
            Real.sin (2 * t) • (⟨0, 0, 0, 1⟩ : ℍ[ℝ])]) Set.univ x ∧
        Function.Periodic x Real.pi)) ∧
    (∃ Φ₀ : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      IsQuatNormalFundMatrixOn (fun _ ↦ quatShearGenFinTwo) Set.univ 0 Φ₀ ∧
      ¬ IsUnit (Φ₀ 0 - Φ₀ (2 * Real.pi)) ∧
      ∃ x : ℝ → Fin 2 → ℍ[ℝ], x ≠ 0 ∧
        IsQuatHomogSolOn (fun _ ↦ quatShearGenFinTwo) Set.univ x ∧
        Function.Periodic x (2 * Real.pi)) := by
  change (qI * qJ ≠ qJ * qI) ∧
    (∃ φ : ℝ → ℍ[ℝ],
      (∀ t, HasDerivAt φ (qI * φ t) t) ∧ (∀ t, φ t ≠ 0) ∧
        φ (Real.pi / 2) * qJ ≠ qJ * φ (Real.pi / 2)) ∧
    (quatShearGenFinTwo 0 1 ≠ 0 ∧
      IsQuatNormalFundMatrixOn quatTimeCoeffFinTwo Set.univ 0 quatFundFinTwo ∧
      IsUnit (quatFundFinTwo 0 - quatFundFinTwo Real.pi) ∧
      IsQuatHomogSolOn quatTimeCoeffFinTwo Set.univ (fun t ↦ quatFundFinTwo t *ᵥ ![qJ, qK]) ∧
      (∀ x : ℝ → Fin 2 → ℍ[ℝ], IsQuatHomogSolOn quatTimeCoeffFinTwo Set.univ x →
        Function.Periodic x Real.pi → x = 0) ∧
      (∃! x : ℝ → Fin 2 → ℍ[ℝ],
        IsQuatNonhomogSolOn quatTimeCoeffFinTwo
          (fun t ↦ ![Real.cos (2 * t) • qJ, Real.sin (2 * t) • qK]) Set.univ x ∧
        Function.Periodic x Real.pi)) ∧
    (∃ Φ₀ : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      IsQuatNormalFundMatrixOn (fun _ ↦ quatShearGenFinTwo) Set.univ 0 Φ₀ ∧
      ¬ IsUnit (Φ₀ 0 - Φ₀ (2 * Real.pi)) ∧
      ∃ x : ℝ → Fin 2 → ℍ[ℝ], x ≠ 0 ∧
        IsQuatHomogSolOn (fun _ ↦ quatShearGenFinTwo) Set.univ x ∧
        Function.Periodic x (2 * Real.pi))
  refine ⟨qI_mul_qJ_ne_qJ_mul_qI, ?_, ?_, ?_⟩
  · let φ : ℝ → ℍ[ℝ] := fun t ↦ Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • qI
    refine ⟨φ, fun t ↦ ?_, fun t h0 ↦ ?_, ?_⟩
    · have h1 := (Real.hasDerivAt_cos t).smul_const (1 : ℍ[ℝ])
      have h2 := (Real.hasDerivAt_sin t).smul_const qI
      refine (h1.add h2).congr_deriv ?_
      have hmul : qI * φ t = Real.cos t • qI - Real.sin t • (1 : ℍ[ℝ]) := by
        simp only [φ, mul_add, Algebra.mul_smul_comm, mul_one, qI_mul_qI, smul_neg,
          sub_eq_add_neg]
      rw [hmul, sub_eq_add_neg, neg_smul, add_comm]
    · have hre := congrArg QuaternionAlgebra.re h0
      have him := congrArg QuaternionAlgebra.imI h0
      simp only [φ, Quaternion.re_add, Quaternion.re_smul, Quaternion.re_one, smul_eq_mul,
        mul_one, qI, Quaternion.imI_add, Quaternion.imI_smul, Quaternion.imI_one, mul_zero,
        add_zero, zero_add, Quaternion.re_zero, Quaternion.imI_zero] at hre him
      have hsq := Real.cos_sq_add_sin_sq t
      rw [hre, him] at hsq
      norm_num at hsq
    · simpa [φ] using qI_mul_qJ_ne_qJ_mul_qI
  · refine ⟨?_, isQuatNormalFundMatrixOn_quatFundFinTwo, isUnit_quatFundFinTwo_zero_sub_pi, ?_,
      ?_, ?_⟩
    · intro h0
      have h0j := congrArg QuaternionAlgebra.imJ h0
      simp [quatShearGenFinTwo] at h0j
    · exact IsQuatHomogSolOn.mulVec_const
        isQuatNormalFundMatrixOn_quatFundFinTwo.isQuatSolMatrixOn ![qJ, qK]
    · exact (isQuatHomogSolOn_univ_periodic_zero_iff_isUnit periodic_quatTimeCoeffFinTwo
        isQuatNormalFundMatrixOn_quatFundFinTwo.isQuatFundMatrixOn).2
        isUnit_quatFundFinTwo_zero_sub_pi
    · let f : ℝ → Fin 2 → ℍ[ℝ] := fun t ↦ ![Real.cos (2 * t) • qJ, Real.sin (2 * t) • qK]
      have hperf : Function.Periodic f Real.pi := fun t ↦ by
        simp [f, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
      have hf : Continuous f := by
        refine continuous_pi fun i ↦ ?_
        fin_cases i
        · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul
            continuous_const)
        · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul
            continuous_const)
      exact existsUnique_isQuatNonhomogSolOn_univ_periodic_of_isUnit periodic_quatTimeCoeffFinTwo
        hperf hf isQuatNormalFundMatrixOn_quatFundFinTwo.isQuatFundMatrixOn
        isUnit_quatFundFinTwo_zero_sub_pi
  · let Φ₀ : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ] := fun t ↦
      Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) + Real.sin t • quatShearGenFinTwo
    have hΦ₀_sol : IsQuatSolMatrixOn (fun _ ↦ quatShearGenFinTwo) Set.univ Φ₀ := by
      rw [isQuatSolMatrixOn_iff]
      intro t _
      have hd := ((Real.hasDerivAt_cos t).smul_const (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ])).add
        ((Real.hasDerivAt_sin t).smul_const quatShearGenFinTwo)
      refine hd.hasDerivWithinAt.congr_deriv ?_
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
        quatShearGenFinTwo_mul_self, smul_neg, neg_smul, add_comm]
    have hΦ₀_inv : ∀ t : ℝ, Φ₀ t * (Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) -
        Real.sin t • quatShearGenFinTwo) = 1 := fun t ↦ by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, quatShearGenFinTwo_mul_self]
      simp only [Matrix.one_mul, smul_smul, smul_neg, sub_neg_eq_add,
        mul_comm (Real.cos t) (Real.sin t)]
      have hsq : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
        simpa only [sq] using Real.cos_sq_add_sin_sq t
      calc
        (Real.cos t * Real.cos t) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) -
              (Real.sin t * Real.cos t) • quatShearGenFinTwo +
            ((Real.sin t * Real.cos t) • quatShearGenFinTwo +
              (Real.sin t * Real.sin t) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]))
          = (Real.cos t * Real.cos t) • 1 + (Real.sin t * Real.sin t) • 1 := by abel
        _ = 1 := by rw [← add_smul, hsq, one_smul]
    have hΦ₀_inv' : ∀ t : ℝ, (Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) -
        Real.sin t • quatShearGenFinTwo) * Φ₀ t = 1 := fun t ↦ by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, quatShearGenFinTwo_mul_self]
      simp only [Matrix.one_mul, smul_smul, smul_neg, mul_comm (Real.cos t) (Real.sin t)]
      have hsq : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
        simpa only [sq] using Real.cos_sq_add_sin_sq t
      calc
        (Real.cos t * Real.cos t) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) +
              (Real.sin t * Real.cos t) • quatShearGenFinTwo -
            ((Real.sin t * Real.cos t) • quatShearGenFinTwo +
              -((Real.sin t * Real.sin t) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ])))
          = (Real.cos t * Real.cos t) • 1 + (Real.sin t * Real.sin t) • 1 := by abel
        _ = 1 := by rw [← add_smul, hsq, one_smul]
    have hΦ₀_norm : IsQuatNormalFundMatrixOn (fun _ ↦ quatShearGenFinTwo) Set.univ 0 Φ₀ :=
      isQuatNormalFundMatrixOn_iff.2 ⟨isQuatFundMatrixOn_iff_isUnit.2 ⟨hΦ₀_sol, fun t _ ↦
        ⟨⟨Φ₀ t, _, hΦ₀_inv t, hΦ₀_inv' t⟩, rfl⟩⟩, Set.mem_univ 0, by simp [Φ₀]⟩
    refine ⟨Φ₀, hΦ₀_norm, ?_, fun t ↦ Φ₀ t *ᵥ ![1, qJ], ?_,
      IsQuatHomogSolOn.mulVec_const hΦ₀_sol _, fun t ↦ ?_⟩
    · have h0 : Φ₀ 0 = 1 := by simp [Φ₀]
      have h2pi : Φ₀ (2 * Real.pi) = 1 := by simp [Φ₀]
      rw [h0, h2pi, sub_self]
      exact not_isUnit_zero
    · intro hz
      have hz0 := congrFun (congrFun hz 0) 0
      simp [Φ₀] at hz0
    · simp only [Φ₀, Real.cos_add_two_pi, Real.sin_add_two_pi]

end Witnesses

end ODE

end
