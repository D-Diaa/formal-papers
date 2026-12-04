/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.IwasawaHaarIntegral
public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.LeviSatakeInvariance

import Mathlib.Analysis.Real.Sqrt

/-!
# Weyl-Group Invariance of the Haar-Integral Satake Transform for `GL_n(F)`

Over a nonarchimedean local field `F`, this module transports the `S_n`-invariance of the
combinatorial Satake transform (`glSatakeTransform_mem_wInvariantSubalgebra` from
`LeviSatakeInvariance`) across `haarSatakeTransform_eq_satakeTransform` to
`haarSatakeTransform`:

* **Haar-integral Weyl invariance**: `haarSatakeTransform_mem_wInvariantSubalgebra`,
  `haarSatakeTransform_coeff_perm`, `haarSatakeTransform_domCongr`, and the Weyl-invariant
  `ℂ`-algebra homomorphism `haarSatakeTransformInvariantAlgHom` with
  `coe_haarSatakeTransformInvariantAlgHom_apply`.
* **Non-vacuity sanity check**: verified privately over `GL_2(ℚ_[2])` and `GL_3(ℚ_[2])`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* B. Gross, *On the Satake isomorphism*, Galois Representations in Arithmetic Algebraic Geometry,
  LMS Lecture Notes 254 (1998), 223–237.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open Matrix.GeneralLinearGroup (integralSubgroup exists_iwasawa_upper coweightHom
  integralSubgroup_le_ker_coweightHom cartanDiag cartanDoubleCoset)
open scoped Pointwise HeckeCosetModule

namespace PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke

/-! ### 1. Weyl-Group Invariance of the Haar-Integral Satake Transform -/

section HaarSatakeInvariance

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Weyl-group invariance of `haarSatakeTransform`**: for every `f : SphericalHeckeConv F n`,
`haarSatakeTransform hπ f` lies in the `Equiv.Perm (Fin n)`-invariant Laurent subalgebra. -/
theorem haarSatakeTransform_mem_wInvariantSubalgebra {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (f : SphericalHeckeConv F n) :
    haarSatakeTransform hπ f ∈
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
        (Multiplicative (Fin n → ℤ)) := by
  rw [haarSatakeTransform_eq_satakeTransform hπ f]
  exact glSatakeTransform_mem_wInvariantSubalgebra _

/-- Coefficient invariance of `haarSatakeTransform`: the `(w • ν)`- and `ν`-coefficients of
`haarSatakeTransform hπ f` agree for all `w : Equiv.Perm (Fin n)` and
`ν : Multiplicative (Fin n → ℤ)`. -/
theorem haarSatakeTransform_coeff_perm {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (f : SphericalHeckeConv F n)
    (w : Equiv.Perm (Fin n)) (ν : Multiplicative (Fin n → ℤ)) :
    (haarSatakeTransform hπ f).coeff (w • ν) = (haarSatakeTransform hπ f).coeff ν :=
  HeckeCosetModule.mem_wInvariantSubalgebra_iff.mp
    (haarSatakeTransform_mem_wInvariantSubalgebra hπ f) w ν

/-- `MonoidAlgebra.domCongr` invariance of `haarSatakeTransform` under `Equiv.Perm (Fin n)`. -/
theorem haarSatakeTransform_domCongr {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (f : SphericalHeckeConv F n)
    (w : Equiv.Perm (Fin n)) :
    MonoidAlgebra.domCongr ℂ ℂ
        (MulDistribMulAction.toMulEquiv (Multiplicative (Fin n → ℤ)) w)
        (haarSatakeTransform hπ f) =
      haarSatakeTransform hπ f :=
  HeckeCosetModule.mem_wInvariantSubalgebra_domCongr.mp
    (haarSatakeTransform_mem_wInvariantSubalgebra hπ f) w

/-- The Haar-integral Satake transform as a unital `ℂ`-algebra homomorphism landing in the
`Equiv.Perm (Fin n)`-invariant subalgebra `HeckeCosetModule.wInvariantSubalgebra`. -/
noncomputable def haarSatakeTransformInvariantAlgHom {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    SphericalHeckeConv F n →ₐ[ℂ]
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
        (Multiplicative (Fin n → ℤ)) :=
  (haarSatakeTransformAlgHom hπ).codRestrict
    (HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ (Multiplicative (Fin n → ℤ)))
    fun f ↦ by
      rw [haarSatakeTransformAlgHom_apply]
      exact haarSatakeTransform_mem_wInvariantSubalgebra hπ f

/-- Coercion of `haarSatakeTransformInvariantAlgHom` to `MonoidAlgebra` agrees with
`haarSatakeTransform`. -/
@[simp]
theorem coe_haarSatakeTransformInvariantAlgHom_apply {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (f : SphericalHeckeConv F n) :
    (haarSatakeTransformInvariantAlgHom hπ f :
        MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) =
      haarSatakeTransform hπ f :=
  haarSatakeTransformAlgHom_apply hπ f

end HaarSatakeInvariance

/-! ### 2. Concrete Non-Vacuity Witness over `GL_2(ℚ_[2])` and `GL_3(ℚ_[2])` -/

section PadicWitness

private lemma haarSatakeTransform_minuscule_coeff_self {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n k : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (hk : k ≤ n) :
    (haarSatakeTransform hπ (SphericalHeckeConv.doubleCosetIndicator F n
        (minusculeDoubleCoset π k))).coeff (minusculeDominantCoweight n k).val =
      (Nat.card 𝓀[F] ^ (k * (n - k)) : ℂ) *
        (modularHalfChar F n (minusculeDominantCoweight n k).val : ℂ) := by
  rw [haarSatakeTransform_doubleCosetIndicator, minusculeDoubleCoset_def,
    satakeTransform_single_coeff_eq, card_iwasawa_fiber_minuscule hπ hk, Nat.cast_pow]

private lemma haarSatakeTransform_minuscule_ne_zero {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n k : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (hk : k ≤ n) :
    haarSatakeTransform hπ
        (SphericalHeckeConv.doubleCosetIndicator F n (minusculeDoubleCoset π k)) ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun p : MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ)) ↦
    p.coeff (minusculeDominantCoweight n k).val) h0
  rw [haarSatakeTransform_minuscule_coeff_self hπ hk, MonoidAlgebra.coeff_zero] at hcoeff
  have hcard : (Nat.card 𝓀[F] : ℂ) ^ (k * (n - k)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact mul_ne_zero hcard (Units.ne_zero _) hcoeff

/-- Concrete non-vacuity witness over `ℚ_[2]` for both `GL_2(ℚ_[2])` and `GL_3(ℚ_[2])`,
verifying membership in `wInvariantSubalgebra`, nontriviality `haarSatakeTransform hπ₂ f ≠ 0`,
explicit nonzero coefficient invariance under `Equiv.swap 0 1`, and algebra-homomorphism
compatibility. -/
private theorem exists_haarSatakeWeylInvariance_padic_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
    let hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
    let f₁ := SphericalHeckeConv.doubleCosetIndicator ℚ_[2] 2 (minusculeDoubleCoset π₂ 1)
    let f₃ := SphericalHeckeConv.doubleCosetIndicator ℚ_[2] 3 (minusculeDoubleCoset π₂ 1)
    let ω₂₁ := (minusculeDominantCoweight 2 1).val
    let ω₃₁ := (minusculeDominantCoweight 3 1).val
    haarSatakeTransform hπ₂ f₁ ∈
        HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin 2)) ℂ
          (Multiplicative (Fin 2 → ℤ)) ∧
      haarSatakeTransform hπ₂ f₁ ≠ 0 ∧
      (haarSatakeTransform hπ₂ f₁).coeff ((Equiv.swap (0 : Fin 2) 1) • ω₂₁) =
        (haarSatakeTransform hπ₂ f₁).coeff ω₂₁ ∧
      (Equiv.swap (0 : Fin 2) 1) • ω₂₁ ≠ ω₂₁ ∧
      haarSatakeTransform hπ₂ f₃ ∈
        HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin 3)) ℂ
          (Multiplicative (Fin 3 → ℤ)) ∧
      haarSatakeTransform hπ₂ f₃ ≠ 0 ∧
      (haarSatakeTransform hπ₂ f₃).coeff ((Equiv.swap (0 : Fin 3) 1) • ω₃₁) =
        (haarSatakeTransform hπ₂ f₃).coeff ω₃₁ ∧
      (haarSatakeTransform hπ₂ f₃).coeff ω₃₁ = 2 ∧
      (Equiv.swap (0 : Fin 3) 1) • ω₃₁ ≠ ω₃₁ ∧
      (haarSatakeTransformInvariantAlgHom hπ₂ (f₃ * f₃) :
          MonoidAlgebra ℂ (Multiplicative (Fin 3 → ℤ))) =
        haarSatakeTransform hπ₂ f₃ * haarSatakeTransform hπ₂ f₃ := by
  dsimp only; have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
  have hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  let f₁ := SphericalHeckeConv.doubleCosetIndicator ℚ_[2] 2 (minusculeDoubleCoset π₂ 1)
  let f₃ := SphericalHeckeConv.doubleCosetIndicator ℚ_[2] 3 (minusculeDoubleCoset π₂ 1)
  let ω₂₁ := (minusculeDominantCoweight 2 1).val
  let ω₃₁ := (minusculeDominantCoweight 3 1).val
  have hswap2_ne : (Equiv.swap (0 : Fin 2) 1) • ω₂₁ ≠ ω₂₁ := by
    intro h
    have h0 := congrFun (congrArg Multiplicative.toAdd h) 0
    rw [HeckeCosetModule.perm_smul_multiplicative_apply, Equiv.Perm.inv_def, Equiv.symm_swap,
      Equiv.swap_apply_left] at h0
    simp [ω₂₁] at h0
  have hswap3_ne : (Equiv.swap (0 : Fin 3) 1) • ω₃₁ ≠ ω₃₁ := by
    intro h
    have h0 := congrFun (congrArg Multiplicative.toAdd h) 0
    rw [HeckeCosetModule.perm_smul_multiplicative_apply, Equiv.Perm.inv_def, Equiv.symm_swap,
      Equiv.swap_apply_left] at h0
    simp [ω₃₁] at h0
  have hcoeff3 : (haarSatakeTransform hπ₂ f₃).coeff ω₃₁ = 2 := by
    have hc := haarSatakeTransform_minuscule_coeff_self (F := ℚ_[2]) (n := 3) (k := 1)
      hπ₂ (by decide)
    have hpair : twoRhoPairing (minusculeDominantCoweight 3 1).val = 2 := by
      simpa using twoRhoPairing_minusculeDominantCoweight (n := 3) (k := 1) (by decide)
    rw [modularHalfChar_apply, ← twoRhoPairing_eq_sum_lt, hpair,
      _root_.Padic.natCard_residueField 2] at hc
    have hsq : ((Real.sqrt ((2 : ℕ) : ℝ) : ℂ) ^ (-2 : ℤ)) = (2 : ℂ)⁻¹ := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by decide, _root_.zpow_neg, zpow_natCast,
        ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg 2)]
      norm_num
    rw [hc, hsq]
    norm_num
  refine ⟨haarSatakeTransform_mem_wInvariantSubalgebra hπ₂ f₁,
    haarSatakeTransform_minuscule_ne_zero hπ₂ (by decide),
    haarSatakeTransform_coeff_perm hπ₂ f₁ (Equiv.swap 0 1) ω₂₁, hswap2_ne,
    haarSatakeTransform_mem_wInvariantSubalgebra hπ₂ f₃,
    haarSatakeTransform_minuscule_ne_zero hπ₂ (by decide),
    haarSatakeTransform_coeff_perm hπ₂ f₃ (Equiv.swap 0 1) ω₃₁, hcoeff3, hswap3_ne, ?_⟩
  rw [map_mul, Subalgebra.coe_mul, coe_haarSatakeTransformInvariantAlgHom_apply]

end PadicWitness

end PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke
