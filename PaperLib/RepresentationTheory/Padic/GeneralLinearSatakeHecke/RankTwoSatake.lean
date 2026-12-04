/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.BlasiusRogawskiEichlerShimura.SphericalMinusculeHecke
public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.IwasawaFiberCounts
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.Analysis.Real.Sqrt
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv
import TauCeti.RingTheory.DiscreteValuationRing.Sphere
import TauCeti.RingTheory.Valuation.ValuationRing

/-!
# Explicit Rank-Two Satake Formulas and Hecke Multiplication for `GL_2(F)`

Over a nonarchimedean local field `F` with ring of integers `𝒪[F]`, uniformizer `π`, and residue
field cardinality `q = Nat.card 𝓀[F]`, this module establishes:
* `gl2_mem_doubleCoset_diag_pow_one_iff` and `gl2_iwasawa_coset_card_eq`: double-coset
  integrality characterization and exact weight-`(r, m - r)` Iwasawa fiber counts (`1`, `q^m`,
  or `q^r - q^{r - 1}`).
* `gl2_satake_swap_coeff_eq` and `gl2_satakeTransform_mem_wInvariantSubalgebra`: `S_2`-invariance.
* `gl2_card_smulOrbit_minusculeOne`, `gl2_satakeTransform_minusculeOne`,
  `gl2_satakeTransform_minusculeTwo`, and `gl2_satakeTransform_cartan_two_zero`: explicit
  formulas `S(T_1) = √q (X_1 + X_2)`, `S(T_2) = X_1 X_2`, and
  `S([K₀ diag(π², 1) K₀]) = q m_{(2, 0)} + (q - 1) m_{(1, 1)}`.
* `gl2_minusculeOne_sq_eq` and `gl2_satake_minusculeOne_sq_check`: direct double-coset count proof
  of `T_1 * T_1 = T_{(2, 0)} + (q + 1) T_2` and its Satake-image check.
* `gl2_padic_satake_formulas`: explicit `GL_2(ℚ_[p])` Satake and multiplication formulas for all
  primes `p`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* B. Gross, *On the Satake isomorphism*, Galois Representations in Arithmetic Algebraic Geometry,
  LMS Lecture Notes 254 (1998), 223–237.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open Matrix.GeneralLinearGroup
open scoped Pointwise HeckeCosetModule

namespace PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke

/-! ### 1. `GL_2(F)` Double-Coset Characterization and Iwasawa Fiber Counts -/

section GL2Fibers

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma isUniformizer_mem_integer {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) :
    (π : F) ∈ 𝒪[F] := by
  rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
    (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd]; omega

private lemma isUnit_integer_iff_normalizedValuation_eq_one (x : Fˣ) (hx : (x : F) ∈ 𝒪[F]) :
    IsUnit (⟨(x : F), hx⟩ : 𝒪[F]) ↔ TauCeti.normalizedValuation F x = 1 :=
  (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (valuation F))).trans
    (TauCeti.normalizedValuation_eq_one_iff x).symm

/-- Characterization of the `GL_2(F)` Cartan double coset `K₀ diag(π^m, 1) K₀` (`m : ℕ`):
a matrix `g ∈ GL_2(F)` lies in `K₀ diag(π^m, 1) K₀` iff it has entries in `𝒪[F]`, determinant of
normalized valuation `m`, and at least one entry that is a unit of `𝒪[F]`. -/
theorem gl2_mem_doubleCoset_diag_pow_one_iff {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (m : ℕ) (g : GL (Fin 2) F) :
    g ∈ DoubleCoset.doubleCoset
        (cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) : GL (Fin 2) F)
        (integralSubgroup (Fin 2) 𝒪[F]) (integralSubgroup (Fin 2) 𝒪[F]) ↔
      (∀ i j : Fin 2, (g : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F]) ∧
      TauCeti.normalizedValuation F (det g) = Multiplicative.ofAdd (m : ℤ) ∧
      ∃ i j : Fin 2, ∃ h : (g : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F],
        IsUnit (⟨(g : Matrix (Fin 2) (Fin 2) F) i j, h⟩ : 𝒪[F]) := by
  let lam : HeckeCosetModule.DominantCoweight 2 :=
    ⟨Multiplicative.ofAdd ![(m : ℤ), 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  refine ⟨fun hg ↦ ?_, fun ⟨hg_int, hdet_val, i₀, j₀, hi₀j₀, hu⟩ ↦ ?_⟩
  · obtain ⟨hint, hdet⟩ := mem_integralMatrixSubring_doubleCoset_iff hπ
      ((mem_cartanDoubleCosetSet_iff π lam g).mpr (DoubleCoset.mem_doubleCoset.mp hg))
    have hg_int : ∀ i j : Fin 2, (g : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F] :=
      (mem_integralMatrixSubring_iff).mp (hint.mpr fun i ↦ by fin_cases i <;> simp [lam])
    refine ⟨hg_int, by simpa [lam] using hdet, ?_⟩
    by_contra hno; push Not at hno
    obtain ⟨k₁, hk₁, k₂, hk₂, hg_eq⟩ := DoubleCoset.mem_doubleCoset.mp hg
    have hdiv_mem (r s : Fin 2) : (g : Matrix (Fin 2) (Fin 2) F) r s / (π : F) ∈ 𝒪[F] := by
      obtain ⟨a, ha⟩ := (hϖ_irr.image_maximalIdeal_pow_eq_smul 1).subset ⟨⟨_, hg_int r s⟩,
        (pow_one 𝓂[F]).symm ▸ (IsLocalRing.mem_maximalIdeal _).mpr (hno r s (hg_int r s)), rfl⟩
      simp only [pow_one, smul_eq_mul, hϖ_eq] at ha
      rw [← ha.2, mul_div_cancel_left₀ _ π.ne_zero]; exact ha.1
    have hinv1 : (cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) :
        Matrix (Fin 2) (Fin 2) F) 1 1 / (π : F) ∈ 𝒪[F] := by
      have hkprod : (cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) :
          Matrix (Fin 2) (Fin 2) F) = (↑k₁⁻¹ : Matrix (Fin 2) (Fin 2) F) *
          (g : Matrix (Fin 2) (Fin 2) F) * (↑k₂⁻¹ : Matrix (Fin 2) (Fin 2) F) := by
        rw [show cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) = k₁⁻¹ * g * k₂⁻¹ by
          rw [hg_eq]; group]; simp only [Units.val_mul]
      rw [hkprod, Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_div]
      exact sum_mem fun s _ ↦ sum_mem fun r _ ↦ by
        rw [mul_assoc, mul_div_assoc]; exact mul_mem (hk₁.2 1 r) (by
          rw [mul_comm, mul_div_assoc]; exact mul_mem (hk₂.2 s 1) (hdiv_mem r s))
    rw [coe_cartanDiag, Matrix.diagonal_apply_eq, toAdd_ofAdd, Matrix.cons_val_one,
      Matrix.cons_val_zero, zpow_zero, one_div] at hinv1
    have hv := (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg π⁻¹).mp
      (show ((π⁻¹ : Fˣ) : F) ∈ 𝒪[F] by simpa [Units.val_inv_eq_inv_val] using hinv1)
    rw [map_inv, toAdd_inv, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd] at hv; omega
  · obtain ⟨μ, hμ⟩ := exists_cartan_decomp hπ g
    suffices hμ_eq : μ = lam by simpa [hμ_eq, lam] using hμ
    obtain ⟨hint, hdet⟩ := mem_integralMatrixSubring_doubleCoset_iff hπ
      ((mem_cartanDoubleCosetSet_iff π μ g).mpr (DoubleCoset.mem_doubleCoset.mp hμ))
    have hμ_nn := hint.mp ((mem_integralMatrixSubring_iff).mpr hg_int)
    have hdet_sum : Multiplicative.toAdd μ.val 0 + Multiplicative.toAdd μ.val 1 = m := by
      simpa [Fin.sum_univ_two] using (congrArg Multiplicative.toAdd (hdet_val.symm.trans hdet)).symm
    have hμ1_le_zero : Multiplicative.toAdd μ.val 1 ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hμ0_pos : 0 < Multiplicative.toAdd μ.val 0 :=
        lt_of_lt_of_le hgt (μ.antitone (Fin.zero_le 1))
      obtain ⟨k₁, hk₁, k₂, hk₂, hgeq⟩ := DoubleCoset.mem_doubleCoset.mp hμ
      have hpow_div (r : Fin 2) :
          (cartanDiag π μ.val : Matrix (Fin 2) (Fin 2) F) r r / (π : F) ∈ 𝒪[F] := by
        rw [coe_cartanDiag, Matrix.diagonal_apply_eq, div_eq_mul_inv, show ((π : F) ^
            Multiplicative.toAdd μ.val r * (π : F)⁻¹) = ((π ^ (Multiplicative.toAdd μ.val r - 1) :
            Fˣ) : F) by rw [Units.val_zpow_eq_zpow_val, zpow_sub_one₀ π.ne_zero],
          TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_zpow, toAdd_zpow,
          (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul, _root_.mul_one]
        fin_cases r <;> [exact Int.sub_nonneg_of_le hμ0_pos; exact Int.sub_nonneg_of_le hgt]
      have hg_div : (g : Matrix (Fin 2) (Fin 2) F) i₀ j₀ / (π : F) ∈ 𝒪[F] := by
        rw [show (g : Matrix (Fin 2) (Fin 2) F) i₀ j₀ = ((k₁ : Matrix (Fin 2) (Fin 2) F) *
            (cartanDiag π μ.val : Matrix (Fin 2) (Fin 2) F) * (k₂ : Matrix (Fin 2) (Fin 2) F)) i₀
            j₀ by rw [hgeq]; simp only [Units.val_mul, Matrix.mul_assoc], Matrix.mul_apply]
        simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_div]
        refine sum_mem fun r _ ↦ sum_mem fun s _ ↦ ?_
        by_cases hrs : s = r
        · subst hrs; rw [mul_assoc, mul_div_assoc]; exact mul_mem (hk₁.1 i₀ s) (by
            rw [mul_comm, mul_div_assoc]; exact mul_mem (hk₂.1 s j₀) (hpow_div s))
        · rw [coe_cartanDiag, Matrix.diagonal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hrs,
            mul_zero, zero_mul, zero_div]; exact zero_mem _
      have hu_eq : (⟨(g : Matrix (Fin 2) (Fin 2) F) i₀ j₀, hi₀j₀⟩ : 𝒪[F]) =
          ⟨(π : F), isUniformizer_mem_integer hπ⟩ *
            ⟨(g : Matrix (Fin 2) (Fin 2) F) i₀ j₀ / (π : F), hg_div⟩ :=
        Subtype.ext (by simp [mul_div_cancel₀ _ π.ne_zero])
      have hval1 := (isUnit_integer_iff_normalizedValuation_eq_one π
        (isUniformizer_mem_integer hπ)).mp (isUnit_of_mul_isUnit_left (hu_eq ▸ hu))
      rw [(TauCeti.isUniformizer_def π).mp hπ] at hval1
      exact absurd (congrArg Multiplicative.toAdd hval1) (by decide)
    apply HeckeCosetModule.DominantCoweight.ext; apply Multiplicative.toAdd.injective
    ext i; have h1 := hμ_nn 1; fin_cases i <;> simp [lam] <;> omega

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma coe_gl2_upperTransvection (x : F) :
    ((upperTransvectionUnit (n := 2) Fin.zero_lt_one x : GL (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) 0 1 = x := by
  rw [coe_upperTransvectionUnit, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply_ne Fin.zero_ne_one, Matrix.single_apply_same, zero_add]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma upperUnitriangular_gl2_eq_upperTransvection
    (u : TauCeti.upperUnitriangularGroup (Fin 2) F) :
    u = upperTransvectionUnit (n := 2) Fin.zero_lt_one
      (((u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1) := by
  apply TauCeti.UpperUnitriangularGroup.ext; intro i j hij
  have hi : i = 0 := by fin_cases i <;> fin_cases j <;> simp_all
  have hj : j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
  subst hi; subst hj; exact (coe_gl2_upperTransvection _).symm

private lemma gl2_coset_mem_doubleCoset_iff {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (m r : ℕ) (hr : r ≤ m) (u : F) :
    (cartanDiag π (Multiplicative.ofAdd ![(r : ℤ), ((m - r : ℕ) : ℤ)]) : GL (Fin 2) F) *
        (upperTransvectionUnit (n := 2) Fin.zero_lt_one u : GL (Fin 2) F) ∈
      DoubleCoset.doubleCoset (cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) :
          GL (Fin 2) F) (integralSubgroup (Fin 2) 𝒪[F]) (integralSubgroup (Fin 2) 𝒪[F]) ↔
      if r = 0 then u ∈ 𝒪[F]
      else if r = m then ((π : F) ^ m) * u ∈ 𝒪[F]
      else ∃ x : Fˣ, ((π : F) ^ r) * u = (x : F) ∧
        Multiplicative.toAdd (TauCeti.normalizedValuation F x) = 0 := by
  let g : GL (Fin 2) F :=
    (cartanDiag π (Multiplicative.ofAdd ![(r : ℤ), ((m - r : ℕ) : ℤ)]) : GL (Fin 2) F) *
      (upperTransvectionUnit (n := 2) Fin.zero_lt_one u : GL (Fin 2) F)
  have hg_mat : (g : Matrix (Fin 2) (Fin 2) F) =
      Matrix.of ![![(π : F) ^ r, (π : F) ^ r * u], ![0, (π : F) ^ (m - r)]] := by
    ext i j; change (((cartanDiag π _ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
      (((upperTransvectionUnit (n := 2) Fin.zero_lt_one u :
        TauCeti.upperUnitriangularGroup (Fin 2) F) : GL (Fin 2) F) : _)) i j = _
    rw [coe_cartanDiag, coe_upperTransvectionUnit, Matrix.transvection]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Matrix.single_apply, zpow_natCast]
  have hdet_g : TauCeti.normalizedValuation F (det g) = Multiplicative.ofAdd (m : ℤ) := by
    have hd : det g = π ^ m := Units.ext (by
      change (g : Matrix (Fin 2) (Fin 2) F).det = (π : F) ^ m
      rw [hg_mat, Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero, ← pow_add,
        Nat.add_sub_cancel' hr])
    rw [hd, map_pow, (TauCeti.isUniformizer_def π).mp hπ, ← ofAdd_nsmul, nsmul_eq_mul,
      _root_.mul_one]
  rw [gl2_mem_doubleCoset_diag_pow_one_iff hπ m g]
  have hpow_int (k : ℕ) : (π : F) ^ k ∈ 𝒪[F] := (𝒪[F]).pow_mem (isUniformizer_mem_integer hπ) k
  have hpow_unit (k : ℕ) : IsUnit (⟨(π : F) ^ k, hpow_int k⟩ : 𝒪[F]) ↔ k = 0 := by
    refine ⟨fun hk ↦ ?_, fun hk ↦ by
      subst hk; exact (show (⟨(π : F) ^ 0, hpow_int 0⟩ : 𝒪[F]) = 1 from
        Subtype.ext (pow_zero _)) ▸ isUnit_one (M := 𝒪[F])⟩
    by_contra hk0
    have hv := (isUnit_integer_iff_normalizedValuation_eq_one (π ^ k) (hpow_int k)).mp hk
    rw [map_pow, (TauCeti.isUniformizer_def π).mp hπ, ← ofAdd_nsmul, nsmul_eq_mul,
      _root_.mul_one] at hv
    exact hk0 (by simpa using congrArg Multiplicative.toAdd hv)
  by_cases hr0 : r = 0
  · subst hr0; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine ⟨fun ⟨hint, _, _⟩ ↦ by simpa [hg_mat] using hint 0 1, fun hu ↦
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hg_mat, one_mem, zero_mem, hu,
        hpow_int], hdet_g, 0, 0, by simp [hg_mat, one_mem],
      (show (⟨(g : Matrix (Fin 2) (Fin 2) F) 0 0, by simp [hg_mat, one_mem]⟩ : 𝒪[F]) = 1 from
        Subtype.ext (by simp [hg_mat])) ▸ isUnit_one (M := 𝒪[F])⟩⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr0]
    by_cases hrm : r = m
    · subst hrm; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      refine ⟨fun ⟨hint, _, _⟩ ↦ by simpa [hg_mat] using hint 0 1, fun hu ↦
        ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hg_mat, one_mem, zero_mem, hu,
          hpow_int], hdet_g, 1, 1, by simp [hg_mat, one_mem],
        (show (⟨(g : Matrix (Fin 2) (Fin 2) F) 1 1, by simp [hg_mat, one_mem]⟩ : 𝒪[F]) = 1 from
          Subtype.ext (by simp [hg_mat])) ▸ isUnit_one (M := 𝒪[F])⟩⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrm]
      have hmr : 0 < m - r := Nat.sub_pos_of_lt (lt_of_le_of_ne hr hrm)
      refine ⟨fun ⟨_, _, i, j, hij, hu⟩ ↦ ?_, fun ⟨x, hx, hxv⟩ ↦ ?_⟩
      · have hi0 : i = 0 ∧ j = 1 := by
          fin_cases i <;> fin_cases j
          · exact absurd ((hpow_unit r).mp (by simpa [hg_mat] using hu)) hr0
          · exact ⟨rfl, rfl⟩
          · simp only [hg_mat, Matrix.of_apply] at hu; exact absurd hu not_isUnit_zero
          · exact absurd ((hpow_unit (m - r)).mp (by simpa [hg_mat] using hu)) hmr.ne'
        rcases hi0 with ⟨rfl, rfl⟩
        have hnz : (π : F) ^ r * u ≠ 0 := fun h0 ↦ not_isUnit_zero
          ((show (0 : 𝒪[F]) = (⟨(g : Matrix (Fin 2) (Fin 2) F) 0 1, hij⟩ : 𝒪[F]) from
            Subtype.ext (by dsimp; rw [hg_mat]; simp [h0])) ▸ hu)
        exact ⟨Units.mk0 _ hnz, rfl, congrArg Multiplicative.toAdd
          ((isUnit_integer_iff_normalizedValuation_eq_one (Units.mk0 _ hnz)
            (by simpa [hg_mat] using hij)).mp (by simpa [hg_mat] using hu))⟩
      · have hx_int : (x : F) ∈ 𝒪[F] := by
          rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, hxv]
        exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hg_mat, zero_mem, hpow_int, hx,
          hx_int], hdet_g, 0, 1, by simpa [hg_mat, hx] using hx_int, by
          simpa [hg_mat, hx] using (isUnit_integer_iff_normalizedValuation_eq_one x hx_int).mpr
            (Multiplicative.toAdd.injective (by simp [hxv]))⟩

/-- Exact cardinality of the weight-`(r, m - r)` Iwasawa fiber inside the `GL_2(F)` double coset
`K₀ diag(π^m, 1) K₀ / K₀` for `r ≤ m`. -/
theorem gl2_iwasawa_coset_card_eq {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (m r : ℕ) (hr : r ≤ m) :
    ((HeckeCoset.smulOrbit (integralSubgroup (Fin 2) 𝒪[F])
        ⟨cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]), Submonoid.mem_top _⟩ 1).filter fun z ↦
      HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2) (coweightHom F 2) z =
        Multiplicative.ofAdd ![(r : ℤ), ((m - r : ℕ) : ℤ)]).card =
      if r = 0 then 1
      else if r = m then Nat.card 𝓀[F] ^ m
      else Nat.card 𝓀[F] ^ r - Nat.card 𝓀[F] ^ (r - 1) := by
  classical
  let K₀ := integralSubgroup (Fin 2) 𝒪[F]
  let ν : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd ![(r : ℤ), ((m - r : ℕ) : ℤ)]
  let d : (⊤ : Submonoid (GL (Fin 2) F)) :=
    ⟨cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]), Submonoid.mem_top _⟩
  let wt := HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2) (coweightHom F 2)
  let S := (HeckeCoset.smulOrbit K₀ d 1).filter fun z ↦ wt z = ν
  let cosetOf (u : F) : HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ K₀ :=
    HeckeCoset.mk ⊥ K₀ ⟨(cartanDiag π ν : GL (Fin 2) F) *
      (upperTransvectionUnit (n := 2) Fin.zero_lt_one u : GL (Fin 2) F), Submonoid.mem_top _⟩
  have hcoset_wt (u : F) : wt (cosetOf u) = ν := by
    let d_tri : TauCeti.upperTriangularGroup (Fin 2) F :=
      TauCeti.UpperTriangularGroup.diagonalHom fun i ↦ π ^ (Multiplicative.toAdd ν i)
    let u_tri : TauCeti.upperTriangularGroup (Fin 2) F :=
      ⟨upperTransvectionUnit (n := 2) Fin.zero_lt_one u,
        TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup
          (upperTransvectionUnit (n := 2) Fin.zero_lt_one u).2⟩
    have hd_coe : (d_tri : GL (Fin 2) F) = cartanDiag π ν := coe_diagonalHom_coweight π ν
    refine (HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (exists_iwasawa_upper F 2)
      (integralSubgroup_le_ker_coweightHom (F := F) 2) (d_tri * u_tri).2 K₀.one_mem
      (by simp [hd_coe, u_tri])).trans ?_
    rw [map_mul]; apply Multiplicative.toAdd.injective; ext i
    have hu_diag : TauCeti.UpperTriangularGroup.diag u_tri = 1 :=
      TauCeti.UpperTriangularGroup.diag_eq_one_iff.mpr
        (upperTransvectionUnit (n := 2) Fin.zero_lt_one u).2
    rw [toAdd_mul, Pi.add_apply, coweightHom_apply u_tri i, hu_diag, Pi.one_apply, map_one,
      toAdd_one, add_zero, coweightHom_apply, TauCeti.UpperTriangularGroup.diag_diagonalHom,
      map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ]; simp
  have hcoset_eq (u₁ u₂ : F) : cosetOf u₁ = cosetOf u₂ ↔
      (QuotientAddGroup.mk u₁ : F ⧸ (𝒪[F] : Subring F).toAddSubgroup) =
        QuotientAddGroup.mk u₂ := by
    dsimp only [cosetOf]; rw [HeckeCoset.mk_bot_eq_mk_bot, QuotientAddGroup.eq]
    have hm1 : (upperTransvectionUnit (n := 2) Fin.zero_lt_one u₁ : GL (Fin 2) F)⁻¹ *
        (upperTransvectionUnit (n := 2) Fin.zero_lt_one u₂ : GL (Fin 2) F) =
        (upperTransvectionUnit (n := 2) Fin.zero_lt_one (-u₁ + u₂) : GL (Fin 2) F) := by
      rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, upperTransvectionUnit_inv,
        upperTransvectionUnit_mul]
    rw [show ((cartanDiag π ν : GL (Fin 2) F) * _)⁻¹ * ((cartanDiag π ν : GL (Fin 2) F) * _) =
      (upperTransvectionUnit (n := 2) Fin.zero_lt_one (-u₁ + u₂) : GL (Fin 2) F) by
        rw [← hm1]; group, upperTransvectionUnit_mem_integral_iff]; rfl
  let quotToCoset :
      F ⧸ (𝒪[F] : Subring F).toAddSubgroup → HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ K₀ :=
    Quotient.lift cosetOf fun a b h ↦ (hcoset_eq a b).mpr (Quotient.sound h)
  let memD (u : F) : Prop := (cartanDiag π ν : GL (Fin 2) F) *
    (upperTransvectionUnit (n := 2) Fin.zero_lt_one u : GL (Fin 2) F) ∈
      DoubleCoset.doubleCoset (d : GL (Fin 2) F) K₀ K₀
  have hmemD_well (u₁ u₂ : F) (h : QuotientAddGroup.mk u₁ =
      (QuotientAddGroup.mk u₂ : F ⧸ (𝒪[F] : Subring F).toAddSubgroup)) : memD u₁ = memD u₂ := by
    have hmem_iff (u : F) : memD u ↔ cosetOf u ∈ HeckeCoset.smulOrbit K₀ d 1 := by
      dsimp only [memD, cosetOf]
      rw [HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one, one_mul]
    rw [hmem_iff, hmem_iff, (hcoset_eq u₁ u₂).mpr h]
  let T : Set (F ⧸ (𝒪[F] : Subring F).toAddSubgroup) :=
    { q | Quotient.lift memD (fun a b hab ↦ hmemD_well a b (Quotient.sound hab)) q }
  have hBij_T_S : Set.BijOn quotToCoset T (S : Set _) := by
    refine ⟨fun q hq ↦ ?_, fun q₁ _ q₂ _ hq ↦ ?_, fun z hz ↦ ?_⟩
    · induction q using Quotient.inductionOn' with
      | h u =>
        rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨?_, hcoset_wt u⟩
        change cosetOf u ∈ HeckeCoset.smulOrbit K₀ d 1; dsimp only [cosetOf]
        rwa [HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one, one_mul]
    · induction q₁ using Quotient.inductionOn' with
      | h u₁ => induction q₂ using Quotient.inductionOn' with
        | h u₂ => exact (hcoset_eq u₁ u₂).mp hq
    · obtain ⟨hz_orb, hz_wt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
      obtain ⟨u, hu_eq⟩ :=
        (NumberTheory.HyperbolaSatakeProth.exists_cartanDiag_mul_upperUnitriangular_rep
          hπ z ν).mp hz_wt
      let c : F := ((u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1
      have hzc : z = cosetOf c := hu_eq.trans (congrArg (HeckeCoset.mk ⊥ K₀) (Subtype.ext
        (congrArg (cartanDiag π ν * ·)
          (congrArg Subtype.val (upperUnitriangular_gl2_eq_upperTransvection u)))))
      refine ⟨QuotientAddGroup.mk c, ?_, hzc.symm⟩
      change memD c; dsimp only [memD]; rw [hzc] at hz_orb
      change cosetOf c ∈ HeckeCoset.smulOrbit K₀ d 1 at hz_orb; dsimp only [cosetOf] at hz_orb
      rwa [HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one, one_mul] at hz_orb
  rw [← Set.ncard_coe_finset, ← hBij_T_S.ncard_eq]
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  have hpi_pow_mem_ideal (k : ℕ) (x : F) (hx : x ∈ 𝒪[F]) :
      (⟨(π : F) ^ k * x, (𝒪[F]).mul_mem ((𝒪[F]).pow_mem (hϖ_eq ▸ ϖ.2) k) hx⟩ : 𝒪[F]) ∈
        𝓂[F] ^ k := by
    have hxmem : (π : F) ^ k * x ∈ (ϖ : F) ^ k • (𝒪[F] : Set F) :=
      ⟨x, hx, by simp [smul_eq_mul, hϖ_eq]⟩
    obtain ⟨y, hy, hy_eq⟩ := (hϖ_irr.image_maximalIdeal_pow_eq_smul k).superset hxmem
    exact (Subtype.ext hy_eq : y = ⟨(π : F) ^ k * x, _⟩) ▸ hy
  have hquot_mk_eq (r' : ℕ) (a₁ a₂ : 𝒪[F]) :
      Ideal.Quotient.mk (𝓂[F] ^ r') a₁ = Ideal.Quotient.mk (𝓂[F] ^ r') a₂ ↔
        (QuotientAddGroup.mk ((a₁ : F) / (π : F) ^ r') :
          F ⧸ (𝒪[F] : Subring F).toAddSubgroup) =
          QuotientAddGroup.mk ((a₂ : F) / (π : F) ^ r') := by
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, QuotientAddGroup.eq]
    have hpow_ne : (π : F) ^ r' ≠ 0 := pow_ne_zero r' π.ne_zero
    refine ⟨fun hsub ↦ ?_, fun hdiv ↦ ?_⟩
    · obtain ⟨b, hb, hb_eq⟩ := (hϖ_irr.image_maximalIdeal_pow_eq_smul r').subset
        ⟨a₁ - a₂, hsub, rfl⟩
      have hb2 : (π : F) ^ r' * b = (a₁ : F) - (a₂ : F) := by simpa [hϖ_eq] using hb_eq
      change -((a₁ : F) / (π : F) ^ r') + (a₂ : F) / (π : F) ^ r' ∈ 𝒪[F]
      rw [show -((a₁ : F) / (π : F) ^ r') + (a₂ : F) / (π : F) ^ r' = -b by
        field_simp [hpow_ne]; rw [hb2]; ring]; exact neg_mem hb
    · change -((a₁ : F) / (π : F) ^ r') + (a₂ : F) / (π : F) ^ r' ∈ 𝒪[F] at hdiv
      convert (𝓂[F] ^ r').neg_mem (hpi_pow_mem_ideal r' _ hdiv) using 1
      ext; simp [mul_add, mul_div_cancel₀ _ hpow_ne]; ring
  let gq : 𝒪[F] ⧸ (𝓂[F] ^ r : Ideal 𝒪[F]) → F ⧸ (𝒪[F] : Subring F).toAddSubgroup :=
    Quotient.lift (fun a ↦ QuotientAddGroup.mk ((a : F) / (π : F) ^ r))
      fun a₁ a₂ h ↦ (hquot_mk_eq r a₁ a₂).mp (Quotient.sound h)
  by_cases hr0 : r = 0
  · subst hr0; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hT0 : T = {QuotientAddGroup.mk 0} := Set.ext fun q ↦ Quotient.inductionOn' q fun u ↦ by
      change memD u ↔ QuotientAddGroup.mk u =
        (QuotientAddGroup.mk 0 : F ⧸ (𝒪[F] : Subring F).toAddSubgroup)
      dsimp only [memD]; rw [gl2_coset_mem_doubleCoset_iff hπ m 0 hr u,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, QuotientAddGroup.eq, add_zero]
      exact (𝒪[F]).neg_mem_iff.symm
    rw [hT0, Set.ncard_singleton]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr0]
    by_cases hrm : r = m
    · subst hrm; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hBij : Set.BijOn gq (Set.univ : Set (𝒪[F] ⧸ (𝓂[F] ^ r : Ideal 𝒪[F]))) T := by
        refine ⟨fun q _ ↦ Quotient.inductionOn' q (fun a ↦ ?_), fun q₁ _ q₂ _ h ↦
          Quotient.inductionOn₂' q₁ q₂ (fun a₁ a₂ h ↦ (hquot_mk_eq r a₁ a₂).mpr h) h,
          fun q hq ↦ Quotient.inductionOn' q (fun u hu ↦ ?_) hq⟩
        · change memD ((a : F) / (π : F) ^ r); dsimp only [memD]
          rw [gl2_coset_mem_doubleCoset_iff hπ r r le_rfl,
            ite_eq_right_iff.mpr fun h ↦ absurd h hr0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            mul_div_cancel₀ _ (pow_ne_zero r π.ne_zero)]; exact a.2
        · change memD u at hu; dsimp only [memD] at hu
          rw [gl2_coset_mem_doubleCoset_iff hπ r r le_rfl, ite_eq_right_iff.mpr fun h ↦
            absurd h hr0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hu
          refine ⟨Ideal.Quotient.mk (𝓂[F] ^ r) ⟨(π : F) ^ r * u, hu⟩, trivial, ?_⟩
          change QuotientAddGroup.mk (((π : F) ^ r * u) / (π : F) ^ r) = QuotientAddGroup.mk u
          rw [mul_div_cancel_left₀ _ (pow_ne_zero r π.ne_zero)]
      rw [← hBij.ncard_eq, Set.ncard_univ]
      exact TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow r
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrm]
      let S₀ : Set (𝒪[F] ⧸ (𝓂[F] ^ r : Ideal 𝒪[F])) := Ideal.Quotient.mk (𝓂[F] ^ r) ''
        {x : 𝒪[F] | _root_.IsDiscreteValuationRing.addVal 𝒪[F] x = 0}
      have hBij : Set.BijOn gq S₀ T := by
        refine ⟨?_, fun q₁ _ q₂ _ h ↦ Quotient.inductionOn₂' q₁ q₂
            (fun a₁ a₂ h ↦ (hquot_mk_eq r a₁ a₂).mpr h) h, ?_⟩
        · rintro q ⟨a, ha0, rfl⟩
          change memD ((a : F) / (π : F) ^ r); dsimp only [memD]
          rw [gl2_coset_mem_doubleCoset_iff hπ m r hr, ite_eq_right_iff.mpr fun h ↦ absurd h hr0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hrm, mul_div_cancel₀ _ (pow_ne_zero r π.ne_zero)]
          have ha_unit : IsUnit a := (IsLocalRing.notMem_maximalIdeal).mp fun hm ↦ absurd
            ((TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal
              (n := 1) (x := a)).mp (by simpa using hm)) (by rw [ha0]; decide)
          have ha_nz : (a : F) ≠ 0 := fun h0 ↦
            not_isUnit_zero ((show (0 : 𝒪[F]) = a from Subtype.ext h0.symm) ▸ ha_unit)
          refine ⟨Units.mk0 (a : F) ha_nz, rfl, ?_⟩
          simpa using congrArg Multiplicative.toAdd
            ((isUnit_integer_iff_normalizedValuation_eq_one (Units.mk0 (a : F) ha_nz) a.2).mp
              (by simpa using ha_unit))
        · intro q hq; induction q using Quotient.inductionOn' with
          | h u =>
            change memD u at hq; dsimp only [memD] at hq
            rw [gl2_coset_mem_doubleCoset_iff hπ m r hr, ite_eq_right_iff.mpr fun h ↦
              absurd h hr0, ite_eq_right_iff.mpr fun h ↦ absurd h hrm] at hq
            obtain ⟨x, hx, hxv⟩ := hq
            have hx_int : (x : F) ∈ 𝒪[F] := by
              rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, hxv]
            have hx_unit : IsUnit (⟨(x : F), hx_int⟩ : 𝒪[F]) :=
              (isUnit_integer_iff_normalizedValuation_eq_one x hx_int).mpr
                (Multiplicative.toAdd.injective (by simp [hxv]))
            refine ⟨Ideal.Quotient.mk (𝓂[F] ^ r) ⟨(x : F), hx_int⟩, ⟨⟨(x : F), hx_int⟩,
              _root_.IsDiscreteValuationRing.addVal_eq_zero_of_unit hx_unit.unit, rfl⟩, ?_⟩
            change QuotientAddGroup.mk ((x : F) / (π : F) ^ r) = QuotientAddGroup.mk u
            rw [← hx, mul_div_cancel_left₀ _ (pow_ne_zero r π.ne_zero)]
      rw [← hBij.ncard_eq]; simpa [Nat.sub_zero] using TauCeti.ncard_image_quotient_mk_addVal_eq
        (A := 𝒪[F]) (s := 0) (r := r) (Nat.pos_of_ne_zero hr0)

end GL2Fibers

/-! ### 2. `S_2`-Swap Invariance and Explicit `GL_2(F)` Satake Formulas -/

section GL2SatakeCore

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma perm_fin2_cases (w : Equiv.Perm (Fin 2)) : w = 1 ∨ w = Equiv.swap 0 1 := by
  have fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
    fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases fin2_cases (w 0) with h0 | h0 <;> rcases fin2_cases (w 1) with h1 | h1
  · exact absurd (h0.trans h1.symm) (w.injective.ne (by decide))
  · left; apply Equiv.ext; intro i; fin_cases i <;> [exact h0; exact h1]
  · right; apply Equiv.ext; intro i; fin_cases i <;> simp [h0, h1]
  · exact absurd (h0.trans h1.symm) (w.injective.ne (by decide))

private lemma modularHalfChar_fin2_apply (μ : Multiplicative (Fin 2 → ℤ)) :
    (modularHalfChar F 2 μ : ℂ) =
      (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^
        (Multiplicative.toAdd μ 1 - Multiplicative.toAdd μ 0) := by
  have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
  have hf1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
  rw [modularHalfChar_apply, Fin.sum_univ_two, hf0, hf1]
  simp only [Finset.sum_singleton, Finset.sum_empty, add_zero, neg_sub]

private lemma sqrt_natCard_residueField_sq :
    ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ 2) = (Nat.card 𝓀[F] : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

private lemma sqrt_natCard_residueField_ne_zero :
    (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne'

private lemma gl2_smulOrbit_diag_pow_zero_iwasawaWeight_constraints {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (m : ℕ)
    {z : HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ (integralSubgroup (Fin 2) 𝒪[F])}
    (hz : z ∈ HeckeCoset.smulOrbit (integralSubgroup (Fin 2) 𝒪[F])
      ⟨cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]), Submonoid.mem_top _⟩ 1) :
    let μ := HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2) (coweightHom F 2) z
    0 ≤ Multiplicative.toAdd μ 0 ∧ 0 ≤ Multiplicative.toAdd μ 1 ∧
      Multiplicative.toAdd μ 0 + Multiplicative.toAdd μ 1 = m := by
  let K₀ := integralSubgroup (Fin 2) 𝒪[F]
  let lam : HeckeCosetModule.DominantCoweight 2 :=
    ⟨Multiplicative.ofAdd ![(m : ℤ), 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  rw [← HeckeCoset.mk_rep z, HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one,
    one_mul] at hz
  obtain ⟨b, hb, k, hk, hzk⟩ := exists_iwasawa_upper F 2 (z.rep : GL (Fin 2) F)
  have hμ_eq : coweightHom F 2 ⟨b, hb⟩ =
      HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2) (coweightHom F 2) z :=
    (HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (exists_iwasawa_upper F 2)
      (integralSubgroup_le_ker_coweightHom (F := F) 2) hb hk hzk).symm.trans
      (congrArg _ (HeckeCoset.mk_rep z))
  have hb_mem : b ∈ cartanDoubleCosetSet π lam := by
    obtain ⟨k₁, hk₁, k₂, hk₂, hz_eq⟩ := DoubleCoset.mem_doubleCoset.mp hz
    refine (mem_cartanDoubleCosetSet_iff π lam b).mpr ⟨k₁, hk₁, k₂ * k⁻¹, K₀.mul_mem hk₂
      (K₀.inv_mem hk), ?_⟩
    rw [show b = (z.rep : GL (Fin 2) F) * k⁻¹ by rw [hzk]; group, hz_eq]
    change k₁ * cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) * k₂ * k⁻¹ =
      k₁ * cartanDiag π lam.val * (k₂ * k⁻¹); dsimp [lam]; group
  obtain ⟨hb_int, hb_det⟩ := mem_integralMatrixSubring_doubleCoset_iff hπ hb_mem
  have hb_subring := hb_int.mpr fun i ↦ by fin_cases i <;> simp [lam]
  have hdiag_nn (i : Fin 2) : 0 ≤ Multiplicative.toAdd (HeckeCosetModule.iwasawaWeight
      (exists_iwasawa_upper F 2) (coweightHom F 2) z) i := by
    have hii := (mem_integralMatrixSubring_iff).mp hb_subring i i
    rwa [← TauCeti.UpperTriangularGroup.diag_apply_val ⟨b, hb⟩ i,
      TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, ← coweightHom_apply ⟨b, hb⟩ i,
      hμ_eq] at hii
  have hdet_u : det b = ∏ i : Fin 2, TauCeti.UpperTriangularGroup.diag ⟨b, hb⟩ i := Units.ext (by
    change (b : Matrix (Fin 2) (Fin 2) F).det = _
    rw [Matrix.det_of_isUpperTriangular (TauCeti.UpperTriangularGroup.isUpperTriangular ⟨b, hb⟩),
      Fin.prod_univ_two]; simp [TauCeti.UpperTriangularGroup.diag_apply_val])
  have hdet_val := congrArg Multiplicative.toAdd hb_det
  rw [hdet_u, Fin.prod_univ_two, map_mul, toAdd_mul, ← coweightHom_apply ⟨b, hb⟩ 0,
    ← coweightHom_apply ⟨b, hb⟩ 1, hμ_eq, toAdd_ofAdd, Fin.sum_univ_two] at hdet_val
  simp only [lam, toAdd_ofAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    add_zero] at hdet_val
  exact ⟨hdiag_nn 0, hdiag_nn 1, hdet_val⟩

private lemma gl2_smulOrbit_diag_pow_zero_filter_eq_empty {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (m : ℕ) (μ : Multiplicative (Fin 2 → ℤ))
    (hnot : ¬ (0 ≤ Multiplicative.toAdd μ 0 ∧ 0 ≤ Multiplicative.toAdd μ 1 ∧
      Multiplicative.toAdd μ 0 + Multiplicative.toAdd μ 1 = m)) :
    (Finset.filter (fun z ↦ HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2)
      (coweightHom F 2) z = μ)
      (HeckeCoset.smulOrbit (integralSubgroup (Fin 2) 𝒪[F])
        ⟨cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]), Submonoid.mem_top _⟩ 1)) = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun _ hz hwt ↦
    hnot (hwt ▸ gl2_smulOrbit_diag_pow_zero_iwasawaWeight_constraints hπ m hz)

private lemma gl2_satakeTransform_diag_pow_zero_coeff_eq {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (m : ℕ) (a c : ℤ) :
    (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F 2)
        (integralSubgroup_le_ker_coweightHom (F := F) 2) (modularHalfChar F 2)
        (HeckeCosetModule.single ℂ
          (HeckeCoset.mk (integralSubgroup (Fin 2) 𝒪[F]) (integralSubgroup (Fin 2) 𝒪[F])
            ⟨cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]), Submonoid.mem_top _⟩) 1)).coeff
        (Multiplicative.ofAdd ![a, c]) =
      if 0 ≤ a ∧ 0 ≤ c ∧ a + c = m then
        let r : ℕ := a.toNat
        ((if r = 0 then 1 else if r = m then Nat.card 𝓀[F] ^ m
          else Nat.card 𝓀[F] ^ r - Nat.card 𝓀[F] ^ (r - 1) : ℕ) : ℂ) *
          (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ ((m : ℤ) - 2 * (r : ℤ))
      else 0 := by
  rw [satakeTransform_single_coeff_eq]
  have h0 : Multiplicative.toAdd (Multiplicative.ofAdd ![a, c]) 0 = a := by simp
  have h1 : Multiplicative.toAdd (Multiplicative.ofAdd ![a, c]) 1 = c := by simp
  by_cases h : 0 ≤ a ∧ 0 ≤ c ∧ a + c = m
  · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd h h0]
    let r : ℕ := a.toNat
    have hr_eq : (r : ℤ) = a := Int.toNat_of_nonneg h.1
    have hr_le : r ≤ m := by omega
    have hμ_eq : Multiplicative.ofAdd ![a, c] =
        Multiplicative.ofAdd ![(r : ℤ), ((m - r : ℕ) : ℤ)] := by
      apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp <;> omega
    have hcard := gl2_iwasawa_coset_card_eq hπ m r hr_le
    rw [← hμ_eq] at hcard; rw [hcard, modularHalfChar_fin2_apply, h0, h1]; congr 2; omega
  · have hnot : ¬ (0 ≤ Multiplicative.toAdd (Multiplicative.ofAdd ![a, c]) 0 ∧
        0 ≤ Multiplicative.toAdd (Multiplicative.ofAdd ![a, c]) 1 ∧
        Multiplicative.toAdd (Multiplicative.ofAdd ![a, c]) 0 +
          Multiplicative.toAdd (Multiplicative.ofAdd ![a, c]) 1 = m) := by simpa [h0, h1] using h
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h,
      gl2_smulOrbit_diag_pow_zero_filter_eq_empty hπ m _ hnot, Finset.card_empty, Nat.cast_zero,
      zero_mul]

private lemma gl2_satakeTransform_diag_pow_zero_eq_sum {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (m : ℕ) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F 2)
        (integralSubgroup_le_ker_coweightHom (F := F) 2) (modularHalfChar F 2)
        (HeckeCosetModule.single ℂ
          (HeckeCoset.mk (integralSubgroup (Fin 2) 𝒪[F]) (integralSubgroup (Fin 2) 𝒪[F])
            ⟨cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]), Submonoid.mem_top _⟩) 1) =
      ∑ r ∈ Finset.range (m + 1),
        MonoidAlgebra.single (Multiplicative.ofAdd ![(r : ℤ), ((m - r : ℕ) : ℤ)])
          (((if r = 0 then 1 else if r = m then Nat.card 𝓀[F] ^ m
            else Nat.card 𝓀[F] ^ r - Nat.card 𝓀[F] ^ (r - 1) : ℕ) : ℂ) *
            (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ ((m : ℤ) - 2 * (r : ℤ))) := by
  classical
  ext μ
  have hμ_split : μ =
      Multiplicative.ofAdd ![Multiplicative.toAdd μ 0, Multiplicative.toAdd μ 1] := by
    apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
  conv_lhs => rw [hμ_split]
  rw [gl2_satakeTransform_diag_pow_zero_coeff_eq hπ m, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hvalid : 0 ≤ Multiplicative.toAdd μ 0 ∧ 0 ≤ Multiplicative.toAdd μ 1 ∧
      Multiplicative.toAdd μ 0 + Multiplicative.toAdd μ 1 = (m : ℤ)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvalid h]
    let r₀ : ℕ := (Multiplicative.toAdd μ 0).toNat
    have hr₀_eq : (r₀ : ℤ) = Multiplicative.toAdd μ 0 := Int.toNat_of_nonneg hvalid.1
    have hμ_r₀ : Multiplicative.ofAdd ![(r₀ : ℤ), ((m - r₀ : ℕ) : ℤ)] = μ := by
      apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp <;> omega
    rw [Finset.sum_eq_single_of_mem r₀ (Finset.mem_range.mpr (by omega))
        (fun r _ hne ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (by
          have h0 := congrFun (congrArg Multiplicative.toAdd (heq.trans hμ_r₀.symm)) 0
          simp only [toAdd_ofAdd, Matrix.cons_val_zero] at h0; exact Int.ofNat.inj h0) hne),
      ite_eq_left_iff.mpr fun h ↦ absurd hμ_r₀ h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvalid]
    exact (Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (by
      have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [← heq]; simp; omega) hvalid).symm

/-- `S_2`-swap invariance of the Satake transform on single Cartan basis elements of `GL_2(F)`. -/
theorem gl2_satake_swap_coeff_eq {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (lam : HeckeCosetModule.DominantCoweight 2)
    (ν : Multiplicative (Fin 2 → ℤ)) :
    (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F 2)
        (integralSubgroup_le_ker_coweightHom (F := F) 2) (modularHalfChar F 2)
        (HeckeCosetModule.single ℂ (HeckeCoset.mk (integralSubgroup (Fin 2) 𝒪[F])
          (integralSubgroup (Fin 2) 𝒪[F]) ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩) 1)).coeff
        (Equiv.swap (0 : Fin 2) 1 • ν) =
      (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F 2)
        (integralSubgroup_le_ker_coweightHom (F := F) 2) (modularHalfChar F 2)
        (HeckeCosetModule.single ℂ (HeckeCoset.mk (integralSubgroup (Fin 2) 𝒪[F])
          (integralSubgroup (Fin 2) 𝒪[F]) ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩) 1)).coeff
        ν := by
  classical
  let K₀ := integralSubgroup (Fin 2) 𝒪[F]; let b := Multiplicative.toAdd lam.val 1
  let m : ℕ := (Multiplicative.toAdd lam.val 0 - b).toNat
  have hm_eq : (m : ℤ) = Multiplicative.toAdd lam.val 0 - b :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (lam.antitone (Fin.zero_le 1)))
  let z_b : GL (Fin 2) F := scalar (Fin 2) (π ^ b)
  have hz_cent (g : GL (Fin 2) F) : z_b * g = g * z_b :=
    (Subgroup.mem_center_iff.mp (TauCeti.scalar_mem_center (π ^ b)) g).symm
  have hlam_split : (cartanDiag π lam.val : GL (Fin 2) F) =
      z_b * cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) := by
    ext i j; simp only [Units.val_mul, coe_cartanDiag, z_b, coe_scalar, Matrix.scalar_apply,
      Matrix.diagonal_mul_diagonal]
    rw [Matrix.diagonal_apply, Matrix.diagonal_apply]; split_ifs with hij
    · subst hij; revert i; rw [Fin.forall_fin_two]; constructor
      · simp only [toAdd_ofAdd, Matrix.cons_val_zero, Units.val_zpow_eq_zpow_val,
          ← zpow_add₀ π.ne_zero]; exact congrArg ((π : F) ^ ·) (by linarith [hm_eq])
      · simp [b]
    · rfl
  let shift (μ : Multiplicative (Fin 2 → ℤ)) : Multiplicative (Fin 2 → ℤ) :=
    Multiplicative.ofAdd ![(Multiplicative.toAdd μ 0 - b), (Multiplicative.toAdd μ 1 - b)]
  let wt := HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2) (coweightHom F 2)
  have hshift_sum (μ : Multiplicative (Fin 2 → ℤ)) :
      (Finset.filter (fun z ↦ wt z = μ)
        (HeckeCoset.smulOrbit K₀ ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩ 1)).card =
      (Finset.filter (fun z ↦ wt z = shift μ) (HeckeCoset.smulOrbit K₀
        ⟨cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]), Submonoid.mem_top _⟩ 1)).card := by
    let φFun (c : GL (Fin 2) F) (z : HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ K₀) :=
      HeckeCoset.mk ⊥ K₀ ⟨c * (z.rep : GL (Fin 2) F), Submonoid.mem_top _⟩
    have hφ_cancel (c : GL (Fin 2) F) (z) : φFun c⁻¹ (φFun c z) = z := by
      conv_rhs => rw [← HeckeCoset.mk_rep z]
      rw [HeckeCoset.mk_bot_eq_mk_bot]
      have hmem := HeckeCoset.inv_rep_mul_mem (H := K₀)
        (⟨c * (z.rep : GL (Fin 2) F), Submonoid.mem_top _⟩ : (⊤ : Submonoid (GL (Fin 2) F)))
      exact (show (c⁻¹ * ((HeckeCoset.mk ⊥ K₀ ⟨c * (z.rep : GL (Fin 2) F),
          Submonoid.mem_top _⟩).rep : GL (Fin 2) F))⁻¹ * (z.rep : GL (Fin 2) F) =
          ((HeckeCoset.mk ⊥ K₀ ⟨c * (z.rep : GL (Fin 2) F), Submonoid.mem_top _⟩).rep :
            GL (Fin 2) F)⁻¹ * (c * (z.rep : GL (Fin 2) F)) by
        rw [_root_.mul_inv_rev, inv_inv, mul_assoc]) ▸ hmem
    let φ : HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ K₀ ≃
        HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ K₀ :=
      ⟨φFun z_b⁻¹, φFun z_b, hφ_cancel z_b⁻¹, hφ_cancel z_b⟩
    have hφ_wt (z) : wt (φ z) = shift (wt z) := by
      let z_tri : TauCeti.upperTriangularGroup (Fin 2) F :=
        TauCeti.UpperTriangularGroup.diagonalHom fun _ ↦ π ^ (-b)
      have hz_tri : (z_tri : GL (Fin 2) F) = z_b⁻¹ := Units.ext (by
        rw [TauCeti.UpperTriangularGroup.coe_diagonalHom, TauCeti.diagGL_coe, show z_b⁻¹ =
          scalar (Fin 2) (π ^ (-b)) by dsimp [z_b]; rw [← map_inv, ← _root_.zpow_neg], coe_scalar]
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply])
      have hrep := HeckeCosetModule.iwasawaWeight_mk_left_mul (exists_iwasawa_upper F 2)
        (integralSubgroup_le_ker_coweightHom (F := F) 2) z_tri (z.rep : GL (Fin 2) F)
      rw [HeckeCoset.mk_rep z] at hrep
      change wt (HeckeCoset.mk ⊥ K₀ ⟨z_b⁻¹ * (z.rep : GL (Fin 2) F), Submonoid.mem_top _⟩) = _
      dsimp only [wt]; rw [← hz_tri, hrep]; apply Multiplicative.toAdd.injective; ext i
      rw [toAdd_mul, Pi.add_apply, coweightHom_apply, TauCeti.UpperTriangularGroup.diag_diagonalHom,
        map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul,
        _root_.mul_one]; fin_cases i <;> simp [shift, sub_eq_add_neg, add_comm]
    have hφ_orb (z) : z ∈ HeckeCoset.smulOrbit K₀ ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩ 1 ↔
        φ z ∈ HeckeCoset.smulOrbit K₀ ⟨cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]),
          Submonoid.mem_top _⟩ 1 := by
      conv_lhs => rw [← HeckeCoset.mk_rep z]
      change HeckeCoset.mk ⊥ K₀ _ ∈ _ ↔ HeckeCoset.mk ⊥ K₀ _ ∈ _
      simp only [HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one, one_mul,
        hlam_split]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨k₁, hk₁, k₂, hk₂, h⟩ := DoubleCoset.mem_doubleCoset.mp h
        exact DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, by
          rw [h, ← mul_assoc k₁ z_b, ← hz_cent k₁]; group⟩
      · obtain ⟨k₁, hk₁, k₂, hk₂, h⟩ := DoubleCoset.mem_doubleCoset.mp h
        exact DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, by
          rw [show (z.rep : GL (Fin 2) F) = z_b * (z_b⁻¹ * (z.rep : GL (Fin 2) F)) by group,
            h, ← mul_assoc, ← mul_assoc, hz_cent k₁]; group⟩
    refine Finset.card_bij (fun z _ ↦ φ z)
      (fun z hz ↦ Finset.mem_filter.mpr ⟨(hφ_orb z).mp (Finset.mem_filter.mp hz).1,
        (Finset.mem_filter.mp hz).2 ▸ hφ_wt z⟩) (fun _ _ _ _ h ↦ φ.injective h) (fun w hw ↦ ?_)
    rw [Finset.mem_filter] at hw; refine ⟨φ.symm w, Finset.mem_filter.mpr
      ⟨(hφ_orb (φ.symm w)).mpr (by simpa using hw.1), ?_⟩, φ.apply_symm_apply w⟩
    have hw' := hφ_wt (φ.symm w); rw [φ.apply_symm_apply, hw.2] at hw'
    exact Multiplicative.toAdd.injective (by
      ext i; have hi := congrFun (congrArg Multiplicative.toAdd hw') i
      fin_cases i <;> simp [shift] at hi ⊢ <;> omega)
  let S := HeckeCosetModule.satakeTransform (exists_iwasawa_upper F 2)
    (integralSubgroup_le_ker_coweightHom (F := F) 2) (modularHalfChar F 2)
  have hshift_coeff (μ : Multiplicative (Fin 2 → ℤ)) :
      (S (HeckeCosetModule.single ℂ (HeckeCoset.mk K₀ K₀
        ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩) 1)).coeff μ =
      (S (HeckeCosetModule.single ℂ (HeckeCoset.mk K₀ K₀
        ⟨cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]), Submonoid.mem_top _⟩) 1)).coeff
        (shift μ) := by
    rw [satakeTransform_single_coeff_eq, satakeTransform_single_coeff_eq, hshift_sum μ,
      modularHalfChar_fin2_apply μ, modularHalfChar_fin2_apply (shift μ)]
    congr 2; simp [shift]
  have hμ_s : shift (Equiv.swap (0 : Fin 2) 1 • ν) =
      Multiplicative.ofAdd ![(Multiplicative.toAdd ν 1 - b), (Multiplicative.toAdd ν 0 - b)] := by
    apply Multiplicative.toAdd.injective; ext i
    fin_cases i <;> simp [shift, HeckeCosetModule.perm_smul_multiplicative_apply]
  have hμ_n : shift ν =
      Multiplicative.ofAdd ![(Multiplicative.toAdd ν 0 - b), (Multiplicative.toAdd ν 1 - b)] := rfl
  change (S _).coeff _ = (S _).coeff _
  rw [hshift_coeff (Equiv.swap (0 : Fin 2) 1 • ν), hshift_coeff ν]
  dsimp only [S]
  rw [hμ_s, hμ_n, gl2_satakeTransform_diag_pow_zero_coeff_eq hπ m,
    gl2_satakeTransform_diag_pow_zero_coeff_eq hπ m]
  by_cases hvalid : 0 ≤ Multiplicative.toAdd ν 0 - b ∧ 0 ≤ Multiplicative.toAdd ν 1 - b ∧
      (Multiplicative.toAdd ν 0 - b) + (Multiplicative.toAdd ν 1 - b) = m
  · have hvalid_s : 0 ≤ Multiplicative.toAdd ν 1 - b ∧ 0 ≤ Multiplicative.toAdd ν 0 - b ∧
        (Multiplicative.toAdd ν 1 - b) + (Multiplicative.toAdd ν 0 - b) = m :=
      ⟨hvalid.2.1, hvalid.1, by omega⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hvalid_s h, ite_eq_left_iff.mpr fun h ↦ absurd hvalid h]
    have hr_eq : ((Multiplicative.toAdd ν 0 - b).toNat : ℤ) = Multiplicative.toAdd ν 0 - b :=
      Int.toNat_of_nonneg hvalid.1
    have hr' : (Multiplicative.toAdd ν 1 - b).toNat = m - (Multiplicative.toAdd ν 0 - b).toNat :=
      by omega
    dsimp only; rw [hr']
    set r : ℕ := (Multiplicative.toAdd ν 0 - b).toNat
    have hr_le : r ≤ m := by omega
    set q : ℂ := (Nat.card 𝓀[F] : ℂ)
    have hsq := sqrt_natCard_residueField_sq (F := F)
    have hq_ne : q ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hsr_ne : (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ≠ 0 := sqrt_natCard_residueField_ne_zero
    rw [Int.ofNat_sub hr_le, show (m : ℤ) - 2 * ((m : ℤ) - (r : ℤ)) =
        ((m : ℤ) - 2 * (r : ℤ)) + ((2 : ℕ) : ℤ) * (2 * (r : ℤ) - (m : ℤ)) by ring,
      zpow_add₀ hsr_ne, _root_.zpow_mul, zpow_natCast, hsq,
      show ∀ a b c : ℂ, a * (b * c) = (a * c) * b from fun _ _ _ ↦ by ring]
    refine congrArg (· * (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ ((m : ℤ) - 2 * (r : ℤ))) ?_
    by_cases hm0 : m = 0
    · have hr0 : r = 0 := (by omega)
      rw [hm0, hr0]; simp
    · by_cases hr0 : r = 0
      · rw [hr0, Nat.sub_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hm0,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          Nat.cast_pow, Nat.cast_one, Nat.cast_zero, mul_zero, zero_sub]
        change q ^ (m : ℤ) * q ^ (-(m : ℤ)) = 1
        rw [← zpow_add₀ hq_ne, add_neg_cancel, zpow_zero]
      · by_cases hrm : r = m
        · rw [hrm, Nat.sub_self, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hm0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            Nat.cast_one, one_mul, show 2 * (m : ℤ) - (m : ℤ) = ((m : ℕ) : ℤ) by ring,
            zpow_natCast, Nat.cast_pow]
        · have hmr0 : m - r ≠ 0 := (by omega)
          have hmr_ne : m - r ≠ m := (by omega)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmr0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hmr_ne,
            ite_eq_right_iff.mpr fun h ↦ absurd h hr0, ite_eq_right_iff.mpr fun h ↦ absurd h hrm,
            Nat.cast_sub (Nat.pow_le_pow_right Nat.card_pos (Nat.sub_le (m - r) 1)),
            Nat.cast_sub (Nat.pow_le_pow_right Nat.card_pos (Nat.sub_le r 1))]
          simp only [Nat.cast_pow, ← zpow_natCast]
          rw [Int.ofNat_sub hr_le, show ((m - r - 1 : ℕ) : ℤ) = (m : ℤ) - (r : ℤ) - 1 by omega,
            Int.ofNat_sub (Nat.one_le_iff_ne_zero.mpr hr0)]
          have ha : q ^ (r : ℤ) ≠ 0 := zpow_ne_zero _ hq_ne
          have hb' : q ^ ((m : ℤ) - (r : ℤ)) ≠ 0 := zpow_ne_zero _ hq_ne
          change ((q ^ ((m : ℤ) - (r : ℤ)) - q ^ ((m : ℤ) - (r : ℤ) - 1)) *
              q ^ (2 * (r : ℤ) - (m : ℤ))) = q ^ (r : ℤ) - q ^ ((r : ℤ) - 1)
          rw [zpow_sub_one₀ hq_ne, zpow_sub_one₀ hq_ne, zpow_sub₀ hq_ne,
            show (2 * (r : ℤ) - (m : ℤ)) = (r : ℤ) - ((m : ℤ) - (r : ℤ)) by ring, zpow_sub₀ hq_ne]
          have hqm : q ^ (r : ℤ) * q ^ ((m : ℤ) - (r : ℤ)) = q ^ (m : ℤ) := by
            rw [← zpow_add₀ hq_ne]; congr 1; ring
          field_simp [hq_ne, ha, hb']; linear_combination -(q - 1) * hqm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2.1, h.1, (by omega)⟩ hvalid,
      ite_eq_right_iff.mpr fun h ↦ absurd h hvalid]

/-- The `GL_2(F)` Satake transform lands in the `S_2`-invariant subalgebra
`wInvariantSubalgebra (Equiv.Perm (Fin 2)) ℂ (Multiplicative (Fin 2 → ℤ))`. -/
theorem gl2_satakeTransform_mem_wInvariantSubalgebra
    (f : 𝕋 (⊤ : Submonoid (GL (Fin 2) F)) (integralSubgroup (Fin 2) 𝒪[F]) ℂ) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F 2)
        (integralSubgroup_le_ker_coweightHom (F := F) 2) (modularHalfChar F 2) f ∈
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin 2)) ℂ
        (Multiplicative (Fin 2 → ℤ)) := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := F)
  induction f using HeckeCosetModule.induction_linear with
  | h0 => rw [map_zero]; exact Subalgebra.zero_mem _
  | hadd f₁ f₂ hf₁ hf₂ => rw [map_add]; exact Subalgebra.add_mem _ hf₁ hf₂
  | hsingle D b =>
    rw [← HeckeCosetModule.smul_single_one, AlgHom.map_smul_of_tower]
    refine Subalgebra.smul_mem _ ?_ b
    rw [HeckeCosetModule.mem_wInvariantSubalgebra_iff]; intro w ν
    obtain ⟨lam, hlam⟩ := exists_cartan_decomp hπ (D.rep : GL (Fin 2) F)
    rw [show D = HeckeCoset.mk (integralSubgroup (Fin 2) 𝒪[F]) (integralSubgroup (Fin 2) 𝒪[F])
      ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩ by
      rw [← HeckeCoset.mk_rep D, HeckeCoset.eq_iff]; exact DoubleCoset.doubleCoset_eq_of_mem hlam]
    rcases perm_fin2_cases w with rfl | rfl
    · rw [one_smul]
    · exact gl2_satake_swap_coeff_eq hπ lam ν

end GL2SatakeCore

/-! ### 3. `S_2`-Orbit Sums and Explicit `GL_2(F)` Satake Transform Formulas -/

section OrbitSumsAndSatake

private lemma orbitSum_pair_ne (R : Type*) [CommSemiring R] {a b : ℤ} (hab : a ≠ b) :
    (HeckeCosetModule.orbitSum (Equiv.Perm (Fin 2)) R (Multiplicative.ofAdd ![a, b]) :
        MonoidAlgebra R (Multiplicative (Fin 2 → ℤ))) =
      MonoidAlgebra.single (Multiplicative.ofAdd ![a, b]) 1 +
        MonoidAlgebra.single (Multiplicative.ofAdd ![b, a]) 1 := by
  classical
  let ν₀ : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd ![a, b]
  let ν₁ : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd ![b, a]
  have hswap : (Equiv.swap (0 : Fin 2) 1) • ν₀ = ν₁ := by
    apply Multiplicative.toAdd.injective; ext i
    fin_cases i <;> simp [HeckeCosetModule.perm_smul_multiplicative_apply, ν₀, ν₁]
  have hne : ν₀ ≠ ν₁ := fun h ↦
    hab (by simpa [ν₀, ν₁] using congrFun (congrArg Multiplicative.toAdd h) 0)
  ext μ; rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h0 : μ = ν₀
  · subst h0
    rw [HeckeCosetModule.coeff_orbitSum_self, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm, add_zero]
  · by_cases h1 : μ = ν₁
    · subst h1
      rw [HeckeCosetModule.coeff_orbitSum_of_exists ⟨Equiv.swap 0 1, hswap⟩,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add]
    · have hnot : ¬ ∃ w : Equiv.Perm (Fin 2), w • ν₀ = μ := by
        rintro ⟨w, rfl⟩; rcases perm_fin2_cases w with rfl | rfl
        · exact h0 (one_smul _ ν₀)
        · exact h1 hswap
      rw [HeckeCosetModule.coeff_orbitSum_of_not_exists hnot,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm h0,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm h1, add_zero]

private lemma orbitSum_pair_eq (R : Type*) [CommSemiring R] (a : ℤ) :
    (HeckeCosetModule.orbitSum (Equiv.Perm (Fin 2)) R (Multiplicative.ofAdd ![a, a]) :
        MonoidAlgebra R (Multiplicative (Fin 2 → ℤ))) =
      MonoidAlgebra.single (Multiplicative.ofAdd ![a, a]) 1 := by
  classical
  let ν₀ : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd ![a, a]
  have hswap : (Equiv.swap (0 : Fin 2) 1) • ν₀ = ν₀ := by
    apply Multiplicative.toAdd.injective; ext i
    fin_cases i <;> simp [HeckeCosetModule.perm_smul_multiplicative_apply, ν₀]
  ext μ; rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h0 : μ = ν₀
  · subst h0; rw [HeckeCosetModule.coeff_orbitSum_self, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · have hnot : ¬ ∃ w : Equiv.Perm (Fin 2), w • ν₀ = μ := by
      rintro ⟨w, rfl⟩; rcases perm_fin2_cases w with rfl | rfl
      · exact h0 (one_smul _ ν₀)
      · exact h0 hswap
    rw [HeckeCosetModule.coeff_orbitSum_of_not_exists hnot,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm h0]

private lemma minusculeDominantCoweight_two_one_val :
    (minusculeDominantCoweight 2 1).val = Multiplicative.ofAdd ![(1 : ℤ), 0] := by
  apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp

private lemma minusculeDominantCoweight_two_two_val :
    (minusculeDominantCoweight 2 2).val = Multiplicative.ofAdd ![(1 : ℤ), 1] := by
  apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp

/-- Explicit expansion of the `S_2`-orbit sum at `(minusculeDominantCoweight 2 1).val = (1, 0)`.
-/
theorem orbitSum_minusculeCoweight_two_one (R : Type*) [CommSemiring R] :
    (HeckeCosetModule.orbitSum (Equiv.Perm (Fin 2)) R (minusculeDominantCoweight 2 1).val :
        MonoidAlgebra R (Multiplicative (Fin 2 → ℤ))) =
      MonoidAlgebra.single (Multiplicative.ofAdd ![(1 : ℤ), 0]) 1 +
        MonoidAlgebra.single (Multiplicative.ofAdd ![(0 : ℤ), 1]) 1 := by
  rw [minusculeDominantCoweight_two_one_val]; exact orbitSum_pair_ne R (by decide)

/-- Explicit expansion of the `S_2`-orbit sum at `(minusculeDominantCoweight 2 2).val = (1, 1)`.
-/
theorem orbitSum_minusculeCoweight_two_two (R : Type*) [CommSemiring R] :
    (HeckeCosetModule.orbitSum (Equiv.Perm (Fin 2)) R (minusculeDominantCoweight 2 2).val :
        MonoidAlgebra R (Multiplicative (Fin 2 → ℤ))) =
      MonoidAlgebra.single (minusculeDominantCoweight 2 2).val 1 := by
  rw [minusculeDominantCoweight_two_two_val]; exact orbitSum_pair_eq R 1

/-- Explicit expansion of the `S_2`-orbit sum at `(2, 0)`. -/
theorem orbitSum_two_zero (R : Type*) [CommSemiring R] :
    (HeckeCosetModule.orbitSum (Equiv.Perm (Fin 2)) R (Multiplicative.ofAdd ![(2 : ℤ), 0]) :
        MonoidAlgebra R (Multiplicative (Fin 2 → ℤ))) =
      MonoidAlgebra.single (Multiplicative.ofAdd ![(2 : ℤ), 0]) 1 +
        MonoidAlgebra.single (Multiplicative.ofAdd ![(0 : ℤ), 2]) 1 :=
  orbitSum_pair_ne R (by decide)

/-- Explicit expansion of the `S_2`-orbit sum at `(1, 1)`. -/
theorem orbitSum_one_one (R : Type*) [CommSemiring R] :
    (HeckeCosetModule.orbitSum (Equiv.Perm (Fin 2)) R (Multiplicative.ofAdd ![(1 : ℤ), 1]) :
        MonoidAlgebra R (Multiplicative (Fin 2 → ℤ))) =
      MonoidAlgebra.single (Multiplicative.ofAdd ![(1 : ℤ), 1]) 1 :=
  orbitSum_pair_eq R 1

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Exact cardinality of the left-coset decomposition `#(K₀ diag(π, 1) K₀ / K₀) = q + 1`. -/
theorem gl2_card_smulOrbit_minusculeOne {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) :
    (HeckeCoset.smulOrbit (integralSubgroup (Fin 2) 𝒪[F])
        ⟨cartanDiag π (minusculeDominantCoweight 2 1).val, Submonoid.mem_top _⟩ 1).card =
      Nat.card 𝓀[F] + 1 := by
  classical
  let K₀ := integralSubgroup (Fin 2) 𝒪[F]
  let S := HeckeCoset.smulOrbit K₀
    ⟨cartanDiag π (minusculeDominantCoweight 2 1).val, Submonoid.mem_top _⟩ 1
  let wt := HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2) (coweightHom F 2)
  let ν₀ : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd ![(1 : ℤ), 0]
  let ν₁ : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd ![(0 : ℤ), 1]
  have hne : ν₀ ≠ ν₁ := fun h ↦ by
    have := congrFun (congrArg Multiplicative.toAdd h) 0; simp [ν₀, ν₁] at this
  have hS_part : S = S.filter (fun z ↦ wt z = ν₀) ∪ S.filter (fun z ↦ wt z = ν₁) := by
    ext z; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hz ↦ ?_, fun hz ↦ hz.elim And.left And.left⟩
    have hc : 0 ≤ Multiplicative.toAdd (wt z) 0 ∧ 0 ≤ Multiplicative.toAdd (wt z) 1 ∧
        Multiplicative.toAdd (wt z) 0 + Multiplicative.toAdd (wt z) 1 = (1 : ℕ) :=
      gl2_smulOrbit_diag_pow_zero_iwasawaWeight_constraints hπ 1
        (by simpa only [S, K₀, minusculeDominantCoweight_two_one_val, Nat.cast_one] using hz)
    rcases (by omega : (Multiplicative.toAdd (wt z) 0 = 1 ∧ Multiplicative.toAdd (wt z) 1 = 0) ∨
        (Multiplicative.toAdd (wt z) 0 = 0 ∧ Multiplicative.toAdd (wt z) 1 = 1)) with
      ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨hz, Multiplicative.toAdd.injective (funext fun i ↦ by fin_cases i <;>
        simp [ν₀, ha, hb])⟩
    · exact Or.inr ⟨hz, Multiplicative.toAdd.injective (funext fun i ↦ by fin_cases i <;>
        simp [ν₁, ha, hb])⟩
  have hdisj : Disjoint (S.filter fun z ↦ wt z = ν₀) (S.filter fun z ↦ wt z = ν₁) :=
    Finset.disjoint_left.mpr fun z h0 h1 ↦
      hne ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2)
  have hS0 : (S.filter fun z ↦ wt z = ν₀).card = Nat.card 𝓀[F] := by
    simpa only [S, K₀, wt, minusculeDominantCoweight_two_one_val, ν₀, Nat.cast_one,
      Nat.sub_self, Nat.cast_zero, one_ne_zero, ↓reduceIte, pow_one] using
      gl2_iwasawa_coset_card_eq hπ 1 1 le_rfl
  have hS1 : (S.filter fun z ↦ wt z = ν₁).card = 1 := by
    simpa only [S, K₀, wt, minusculeDominantCoweight_two_one_val, ν₁, Nat.cast_one,
      Nat.cast_zero, Nat.sub_zero, ↓reduceIte] using
      gl2_iwasawa_coset_card_eq hπ 1 0 (Nat.zero_le 1)
  change S.card = Nat.card 𝓀[F] + 1
  rw [hS_part, Finset.card_union_of_disjoint hdisj, hS0, hS1]

/-- Exact `GL_2(F)` Satake transform `S(T_1) = √q · orbitSum S_2 ℂ (1, 0)`. -/
theorem gl2_satakeTransform_minusculeOne {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F 2)
        (integralSubgroup_le_ker_coweightHom (F := F) 2) (modularHalfChar F 2)
        (minusculeHeckeElem F ℂ (n := 2) π 1) =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ)) •
        (HeckeCosetModule.orbitSum (Equiv.Perm (Fin 2)) ℂ
          (minusculeDominantCoweight 2 1).val :
            MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ))) := by
  have h1 : (Nat.card 𝓀[F] : ℂ) * (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ)⁻¹ =
      (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) := by
    rw [← sqrt_natCard_residueField_sq, sq]; field_simp [sqrt_natCard_residueField_ne_zero (F := F)]
  rw [minusculeHeckeElem_eq_single_minusculeDoubleCoset 2 ℂ π (by decide),
    minusculeDoubleCoset_def,
    show (minusculeDominantCoweight 2 1).val = Multiplicative.ofAdd ![((1 : ℕ) : ℤ), 0] from
      minusculeDominantCoweight_two_one_val,
    gl2_satakeTransform_diag_pow_zero_eq_sum hπ 1,
    show Multiplicative.ofAdd ![((1 : ℕ) : ℤ), 0] = (minusculeDominantCoweight 2 1).val from
      minusculeDominantCoweight_two_one_val.symm,
    orbitSum_minusculeCoweight_two_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.sub_zero, Nat.cast_one, ↓reduceIte, one_mul,
    one_ne_zero, Nat.sub_self, pow_one]
  rw [show (1 : ℤ) - 2 * 0 = 1 from rfl, show (1 : ℤ) - 2 * 1 = -1 from rfl, zpow_one,
    _root_.zpow_neg_one, h1, smul_add, MonoidAlgebra.smul_single', MonoidAlgebra.smul_single']
  simp only [mul_one]; rw [add_comm]

/-- Explicit `X_1 + X_2` expansion `S(T_1) = √q · (e^{(1, 0)} + e^{(0, 1)})`. -/
theorem gl2_satakeTransform_minusculeOne_eq_add {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F 2)
        (integralSubgroup_le_ker_coweightHom (F := F) 2) (modularHalfChar F 2)
        (minusculeHeckeElem F ℂ (n := 2) π 1) =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ)) •
        (MonoidAlgebra.single (Multiplicative.ofAdd ![(1 : ℤ), 0]) (1 : ℂ) +
          MonoidAlgebra.single (Multiplicative.ofAdd ![(0 : ℤ), 1]) (1 : ℂ)) := by
  rw [gl2_satakeTransform_minusculeOne hπ, orbitSum_minusculeCoweight_two_one]

/-- Evaluation of `S(T_1)` at a complex character `χ`, giving `√q (X_1 + X_2)`. -/
theorem gl2_satakeTransform_minusculeOne_eval {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (χ : Multiplicative (Fin 2 → ℤ) →* ℂˣ) :
    MonoidAlgebra.lift ℂ ℂ (Multiplicative (Fin 2 → ℤ)) ((Units.coeHom ℂ).comp χ)
        (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F 2)
          (integralSubgroup_le_ker_coweightHom (F := F) 2) (modularHalfChar F 2)
          (minusculeHeckeElem F ℂ (n := 2) π 1)) =
      (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) *
        ((χ (Multiplicative.ofAdd ![(1 : ℤ), 0]) : ℂ) +
          (χ (Multiplicative.ofAdd ![(0 : ℤ), 1]) : ℂ)) := by
  rw [gl2_satakeTransform_minusculeOne_eq_add hπ, map_smul, map_add,
    MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, one_smul, one_smul, smul_eq_mul]; rfl

/-- Exact `GL_2(F)` Satake transform `S(T_2) = orbitSum S_2 ℂ (1, 1)`. -/
theorem gl2_satakeTransform_minusculeTwo {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F 2)
        (integralSubgroup_le_ker_coweightHom (F := F) 2) (modularHalfChar F 2)
        (minusculeHeckeElem F ℂ (n := 2) π 2) =
      (HeckeCosetModule.orbitSum (Equiv.Perm (Fin 2)) ℂ
        (minusculeDominantCoweight 2 2).val :
          MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ))) := by
  classical
  let K₀ := integralSubgroup (Fin 2) 𝒪[F]; let ω₂ := minusculeDominantCoweight 2 2
  let g₂ : GL (Fin 2) F := cartanDiag π ω₂.val
  have hg₂_scalar : g₂ = scalar (Fin 2) π := Units.ext (Matrix.ext fun i j ↦ by
    simp only [g₂, coe_cartanDiag, coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; fin_cases i <;> simp [ω₂]
    · rfl)
  have hg₂_comm (x : GL (Fin 2) F) : g₂ * x = x * g₂ :=
    (hg₂_scalar ▸ Subgroup.mem_center_iff.mp (TauCeti.scalar_mem_center π) x).symm
  have horb_eq : HeckeCoset.smulOrbit K₀ ⟨g₂, Submonoid.mem_top _⟩ 1 =
      {HeckeCoset.mk ⊥ K₀ ⟨g₂, Submonoid.mem_top _⟩} := by
    ext z; rw [Finset.mem_singleton]; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · rw [← HeckeCoset.mk_rep z, HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one,
        one_mul] at hz
      obtain ⟨k₁, hk₁, k₂, hk₂, hz_eq⟩ := DoubleCoset.mem_doubleCoset.mp hz
      rw [← HeckeCoset.mk_rep z, HeckeCoset.mk_bot_eq_mk_bot, hz_eq]
      exact (show (k₁ * g₂ * k₂)⁻¹ * g₂ = k₂⁻¹ * k₁⁻¹ by rw [← hg₂_comm k₁]; group) ▸
        K₀.mul_mem (K₀.inv_mem hk₂) (K₀.inv_mem hk₁)
    · rw [hz, HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one, one_mul]
      exact DoubleCoset.mem_doubleCoset_self _ _ _
  have hwt : HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2) (coweightHom F 2)
      (HeckeCoset.mk ⊥ K₀ ⟨g₂, Submonoid.mem_top _⟩) = ω₂.val := by
    let d_tri : TauCeti.upperTriangularGroup (Fin 2) F :=
      TauCeti.UpperTriangularGroup.diagonalHom fun i ↦ π ^ (Multiplicative.toAdd ω₂.val i)
    refine (HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (exists_iwasawa_upper F 2)
      (integralSubgroup_le_ker_coweightHom (F := F) 2) d_tri.2 K₀.one_mem
      (by rw [mul_one, coe_diagonalHom_coweight])).trans ?_
    apply Multiplicative.toAdd.injective; ext i
    rw [coweightHom_apply, TauCeti.UpperTriangularGroup.diag_diagonalHom, map_zpow, toAdd_zpow,
      (TauCeti.isUniformizer_def π).mp hπ]; simp
  have hmod : (modularHalfChar F 2 ω₂.val : ℂ) = 1 := by
    rw [modularHalfChar_fin2_apply, minusculeDominantCoweight_two_two_val]; simp
  rw [minusculeHeckeElem_eq_single_minusculeDoubleCoset 2 ℂ π (by decide),
    minusculeDoubleCoset_def, HeckeCosetModule.satakeTransform_single_smulOrbit, one_smul,
    horb_eq, Finset.sum_singleton, hwt, hmod, orbitSum_minusculeCoweight_two_two]

/-- Single-monomial form `S(T_2) = e^{(1, 1)}` of `gl2_satakeTransform_minusculeTwo`. -/
theorem gl2_satakeTransform_minusculeTwo_eq_single {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F 2)
        (integralSubgroup_le_ker_coweightHom (F := F) 2) (modularHalfChar F 2)
        (minusculeHeckeElem F ℂ (n := 2) π 2) =
      MonoidAlgebra.single (minusculeDominantCoweight 2 2).val (1 : ℂ) := by
  rw [gl2_satakeTransform_minusculeTwo hπ, orbitSum_minusculeCoweight_two_two]

/-- Product-of-generators form `S(T_2) = X_1 * X_2`. -/
theorem gl2_satakeTransform_minusculeTwo_eq_mul {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F 2)
        (integralSubgroup_le_ker_coweightHom (F := F) 2) (modularHalfChar F 2)
        (minusculeHeckeElem F ℂ (n := 2) π 2) =
      MonoidAlgebra.single (Multiplicative.ofAdd ![(1 : ℤ), 0]) (1 : ℂ) *
        MonoidAlgebra.single (Multiplicative.ofAdd ![(0 : ℤ), 1]) (1 : ℂ) := by
  rw [gl2_satakeTransform_minusculeTwo_eq_single hπ, MonoidAlgebra.single_mul_single, one_mul,
    minusculeDominantCoweight_two_two_val]
  congr 1; apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp

/-- Evaluation of `S(T_2)` at a complex torus character `χ`, giving `X_1 * X_2`. -/
theorem gl2_satakeTransform_minusculeTwo_eval {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (χ : Multiplicative (Fin 2 → ℤ) →* ℂˣ) :
    MonoidAlgebra.lift ℂ ℂ (Multiplicative (Fin 2 → ℤ)) ((Units.coeHom ℂ).comp χ)
        (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F 2)
          (integralSubgroup_le_ker_coweightHom (F := F) 2) (modularHalfChar F 2)
          (minusculeHeckeElem F ℂ (n := 2) π 2)) =
      (χ (Multiplicative.ofAdd ![(1 : ℤ), 0]) : ℂ) *
        (χ (Multiplicative.ofAdd ![(0 : ℤ), 1]) : ℂ) := by
  rw [gl2_satakeTransform_minusculeTwo_eq_mul hπ, map_mul, MonoidAlgebra.lift_single,
    MonoidAlgebra.lift_single, one_smul, one_smul]; rfl

/-- Exact `GL_2(F)` Satake transform of `[K₀ diag(π², 1) K₀]`:
`S([K₀ diag(π², 1) K₀]) = q · orbitSum S_2 ℂ (2, 0) + (q - 1) · orbitSum S_2 ℂ (1, 1)`. -/
theorem gl2_satakeTransform_cartan_two_zero {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F 2)
        (integralSubgroup_le_ker_coweightHom (F := F) 2) (modularHalfChar F 2)
        (HeckeCosetModule.single ℂ
          (HeckeCoset.mk (integralSubgroup (Fin 2) 𝒪[F]) (integralSubgroup (Fin 2) 𝒪[F])
            ⟨cartanDiag π (Multiplicative.ofAdd ![(2 : ℤ), 0]), Submonoid.mem_top _⟩) 1) =
      (Nat.card 𝓀[F] : ℂ) • (HeckeCosetModule.orbitSum (Equiv.Perm (Fin 2)) ℂ
        (Multiplicative.ofAdd ![(2 : ℤ), 0]) : MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ))) +
      ((Nat.card 𝓀[F] : ℂ) - 1) • (HeckeCosetModule.orbitSum (Equiv.Perm (Fin 2)) ℂ
        (Multiplicative.ofAdd ![(1 : ℤ), 1]) : MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ))) := by
  have hsq := sqrt_natCard_residueField_sq (F := F)
  have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, gl2_satakeTransform_diag_pow_zero_eq_sum hπ 2]
  simp only [Nat.cast_ofNat]
  rw [orbitSum_two_zero, orbitSum_one_one, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.sub_zero, Nat.cast_one, Nat.cast_ofNat, ↓reduceIte, one_mul,
    mul_zero, sub_zero, one_ne_zero, Nat.sub_self, pow_zero, pow_one,
    show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) = 0 ↔ False from by decide,
    show (1 : ℕ) = 2 ↔ False from by decide]
  rw [show (2 : ℤ) - 2 * 1 = 0 from rfl, show (2 : ℤ) - 2 * 2 = -2 from rfl, zpow_zero,
    _root_.zpow_neg, zpow_two, ← sq, hsq,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'), Nat.cast_pow,
    show (Nat.card 𝓀[F] : ℂ) ^ 2 * (Nat.card 𝓀[F] : ℂ)⁻¹ = (Nat.card 𝓀[F] : ℂ) by
      field_simp [hq_ne]]
  simp only [Nat.cast_one, smul_add, MonoidAlgebra.smul_single', mul_one]; abel

end OrbitSumsAndSatake

/-! ### 4. Direct Hecke-Ring Multiplication Law and Satake Check -/

section HeckeMultiplication

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma gl2_minusculeOne_multiplicity_zero_of_ne {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (lam : HeckeCosetModule.DominantCoweight 2)
    (hne20 : lam.val ≠ Multiplicative.ofAdd ![(2 : ℤ), 0])
    (hne11 : lam.val ≠ (minusculeDominantCoweight 2 2).val) :
    DoubleCoset.multiplicity (integralSubgroup (Fin 2) 𝒪[F]) (integralSubgroup (Fin 2) 𝒪[F])
      (integralSubgroup (Fin 2) 𝒪[F])
      (cartanDiag π (minusculeDominantCoweight 2 1).val : GL (Fin 2) F)
      (cartanDiag π (minusculeDominantCoweight 2 1).val : GL (Fin 2) F)
      (cartanDiag π lam.val : GL (Fin 2) F) = 0 := by
  let K₀ := integralSubgroup (Fin 2) 𝒪[F]; let ω₁ := minusculeDominantCoweight 2 1
  let g₁ : GL (Fin 2) F := cartanDiag π ω₁.val; by_contra hnz
  have hfin (x : (⊤ : Submonoid (GL (Fin 2) F))) :
      Finite (DoubleCoset.DecompQuotient (integralSubgroup (Fin 2) 𝒪[F])
        (integralSubgroup (Fin 2) 𝒪[F]) (x : GL (Fin 2) F)⁻¹) := inferInstance
  have : Finite (DoubleCoset.DecompQuotient K₀ K₀ g₁) :=
    inv_inv g₁ ▸ hfin ⟨g₁⁻¹, Submonoid.mem_top _⟩
  rw [← ne_eq, DoubleCoset.multiplicity_ne_zero_iff] at hnz
  obtain ⟨w, hw, k, hk, hdwk⟩ := DoubleCoset.mem_doubleCoset.mp hnz
  obtain ⟨hw_int, hw_det⟩ := mem_integralMatrixSubring_doubleCoset_iff hπ
    ((mem_cartanDoubleCosetSet_iff π ω₁ w).mpr (DoubleCoset.mem_doubleCoset.mp hw))
  obtain ⟨hgk_int, hgk_det⟩ := mem_integralMatrixSubring_doubleCoset_iff hπ
    ((mem_cartanDoubleCosetSet_iff π ω₁ (g₁ * k)).mpr
      ⟨1, K₀.one_mem, k, hk, by dsimp [g₁]; rw [one_mul]⟩)
  have hω₁_nn : ∀ i : Fin 2, 0 ≤ Multiplicative.toAdd ω₁.val i :=
    fun i ↦ by fin_cases i <;> simp [ω₁]
  have hd_eq : (cartanDiag π lam.val : GL (Fin 2) F) = w * (g₁ * k) := by rw [hdwk, mul_assoc]
  have hd_sub : (cartanDiag π lam.val : Matrix (Fin 2) (Fin 2) F) ∈ integralMatrixSubring F 2 := by
    rw [show (cartanDiag π lam.val : Matrix (Fin 2) (Fin 2) F) =
      (w : Matrix (Fin 2) (Fin 2) F) * ((g₁ * k : GL (Fin 2) F) : _) by rw [hd_eq, Units.val_mul]]
    exact (integralMatrixSubring F 2).mul_mem (hw_int.mpr hω₁_nn) (hgk_int.mpr hω₁_nn)
  have hd_det : TauCeti.normalizedValuation F (det (cartanDiag π lam.val : GL (Fin 2) F)) =
      Multiplicative.ofAdd (2 : ℤ) := by
    rw [hd_eq, map_mul, map_mul, hw_det, hgk_det, sum_minusculeDominantCoweight (by decide)]
    apply Multiplicative.toAdd.injective; simp
  obtain ⟨hd_int, hd_det2⟩ := mem_integralMatrixSubring_doubleCoset_iff hπ
    (cartanDiag_mem_cartanDoubleCosetSet π lam)
  have hlam_nn := hd_int.mp hd_sub
  have hsum2 : Multiplicative.toAdd lam.val 0 + Multiplicative.toAdd lam.val 1 = 2 := by
    simpa [Fin.sum_univ_two] using (congrArg Multiplicative.toAdd (hd_det.symm.trans hd_det2)).symm
  have hanti := lam.antitone (Fin.zero_le 1); have h0 := hlam_nn 0; have h1 := hlam_nn 1
  rcases (by omega : (Multiplicative.toAdd lam.val 0 = 2 ∧ Multiplicative.toAdd lam.val 1 = 0) ∨
      (Multiplicative.toAdd lam.val 0 = 1 ∧ Multiplicative.toAdd lam.val 1 = 1)) with
    ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hne20 (Multiplicative.toAdd.injective (funext fun i ↦ by fin_cases i <;> simp [ha, hb]))
  · exact hne11 (Multiplicative.toAdd.injective (funext fun i ↦ by fin_cases i <;> simp [ha, hb]))

private lemma gl2_minusculeOne_multiplicity_two_zero {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    DoubleCoset.multiplicity (integralSubgroup (Fin 2) 𝒪[F]) (integralSubgroup (Fin 2) 𝒪[F])
      (integralSubgroup (Fin 2) 𝒪[F])
      (cartanDiag π (minusculeDominantCoweight 2 1).val : GL (Fin 2) F)
      (cartanDiag π (minusculeDominantCoweight 2 1).val : GL (Fin 2) F)
      (cartanDiag π (Multiplicative.ofAdd ![(2 : ℤ), 0]) : GL (Fin 2) F) = 1 := by
  classical
  let K₀ := integralSubgroup (Fin 2) 𝒪[F]; let ω₁ := minusculeDominantCoweight 2 1
  let g₁ : (⊤ : Submonoid (GL (Fin 2) F)) := ⟨cartanDiag π ω₁.val, Submonoid.mem_top _⟩
  let d₂₀ : (⊤ : Submonoid (GL (Fin 2) F)) :=
    ⟨cartanDiag π (Multiplicative.ofAdd ![(2 : ℤ), 0]), Submonoid.mem_top _⟩
  have hcount := HeckeCoset.card_filter_smulOrbit_eq_multiplicity (H := K₀) g₁ g₁ 1 d₂₀
  rw [Submonoid.coe_one, inv_one, one_mul] at hcount; rw [← hcount]
  let i₀ : HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ K₀ := HeckeCoset.mk ⊥ K₀ g₁
  have hi₀_orb : i₀ ∈ HeckeCoset.smulOrbit K₀ g₁ 1 := by
    change HeckeCoset.mk ⊥ K₀ g₁ ∈ _
    rw [HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one, one_mul]
    exact DoubleCoset.mem_doubleCoset_self _ _ _
  have hprod_eq : (g₁ : GL (Fin 2) F)⁻¹ * (d₂₀ : GL (Fin 2) F) = (g₁ : GL (Fin 2) F) := by
    change (cartanDiag π ω₁.val)⁻¹ * cartanDiag π (Multiplicative.ofAdd ![(2 : ℤ), 0]) =
      cartanDiag π ω₁.val
    rw [cartanDiag_inv, ← cartanDiag_mul]
    congr 1; apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [ω₁]
  have hi₀_hit : HeckeCoset.mk ⊥ K₀ d₂₀ ∈ HeckeCoset.smulOrbit K₀ g₁ i₀.rep := by
    rw [HeckeCoset.smulOrbit_congr g₁ (HeckeCoset.mk_rep i₀),
      HeckeCoset.mk_bot_mem_smulOrbit_iff, hprod_eq]; exact DoubleCoset.mem_doubleCoset_self _ _ _
  have hfilt : (HeckeCoset.smulOrbit K₀ g₁ 1).filter
      (fun i ↦ HeckeCoset.mk ⊥ K₀ d₂₀ ∈ HeckeCoset.smulOrbit K₀ g₁ i.rep) = {i₀} := by
    ext i; rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hi_orb, hi_hit⟩ ↦ ?_, fun hi ↦ hi ▸ ⟨hi₀_orb, hi₀_hit⟩⟩
    let ν := HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2) (coweightHom F 2) i
    obtain ⟨u, hu_eq⟩ :=
      (NumberTheory.HyperbolaSatakeProth.exists_cartanDiag_mul_upperUnitriangular_rep
        hπ i ν).mp rfl
    have hcon : 0 ≤ Multiplicative.toAdd ν 0 ∧ 0 ≤ Multiplicative.toAdd ν 1 ∧
        Multiplicative.toAdd ν 0 + Multiplicative.toAdd ν 1 = (1 : ℕ) :=
      gl2_smulOrbit_diag_pow_zero_iwasawaWeight_constraints hπ 1
        (by simpa only [g₁, ω₁, minusculeDominantCoweight_two_one_val, Nat.cast_one] using hi_orb)
    rw [HeckeCoset.mk_bot_mem_smulOrbit_iff] at hi_hit
    let b_rep : (⊤ : Submonoid (GL (Fin 2) F)) :=
      ⟨(cartanDiag π ν : GL (Fin 2) F) * (u : GL (Fin 2) F), Submonoid.mem_top _⟩
    let k₀ : GL (Fin 2) F := (i.rep : GL (Fin 2) F)⁻¹ * (b_rep : GL (Fin 2) F)
    have hk₀ : k₀ ∈ K₀ := by
      dsimp only [k₀]; rw [← HeckeCoset.mk_bot_eq_mk_bot, HeckeCoset.mk_rep i, hu_eq]
    have hrep_hit : (b_rep : GL (Fin 2) F)⁻¹ * (d₂₀ : GL (Fin 2) F) ∈
        cartanDoubleCosetSet π ω₁ := by
      rw [mem_cartanDoubleCosetSet_iff]
      obtain ⟨k₁, hk₁, k₂, hk₂, h⟩ := DoubleCoset.mem_doubleCoset.mp hi_hit
      refine ⟨k₀⁻¹ * k₁, K₀.mul_mem (K₀.inv_mem hk₀) hk₁, k₂, hk₂, ?_⟩
      rw [show (b_rep : GL (Fin 2) F)⁻¹ * (d₂₀ : GL (Fin 2) F) =
        k₀⁻¹ * ((i.rep : GL (Fin 2) F)⁻¹ * (d₂₀ : GL (Fin 2) F)) by
          dsimp [k₀]; rw [_root_.mul_inv_rev ((i.rep : GL (Fin 2) F)⁻¹), inv_inv, mul_assoc,
            mul_inv_cancel_left],
        h]; simp only [mul_assoc]; rfl
    have hsub := ((mem_integralMatrixSubring_doubleCoset_iff hπ hrep_hit).1).mpr
      fun r ↦ by fin_cases r <;> simp [ω₁]
    have hmat_eq : (((b_rep : GL (Fin 2) F)⁻¹ * (d₂₀ : GL (Fin 2) F) : GL (Fin 2) F) :
        Matrix (Fin 2) (Fin 2) F) =
        (((u⁻¹ : TauCeti.upperUnitriangularGroup (Fin 2) F) : GL (Fin 2) F) : _) *
          (cartanDiag π (Multiplicative.ofAdd
            ![(2 - Multiplicative.toAdd ν 0 : ℤ), -Multiplicative.toAdd ν 1]) :
            Matrix (Fin 2) (Fin 2) F) := by
      rw [show (b_rep : GL (Fin 2) F)⁻¹ * (d₂₀ : GL (Fin 2) F) =
        ((u⁻¹ : TauCeti.upperUnitriangularGroup (Fin 2) F) : GL (Fin 2) F) *
          cartanDiag π (Multiplicative.ofAdd
            ![(2 - Multiplicative.toAdd ν 0 : ℤ), -Multiplicative.toAdd ν 1]) by
          rw [show (b_rep : GL (Fin 2) F) = cartanDiag π ν * u from rfl, _root_.mul_inv_rev,
            mul_assoc, Subgroup.coe_inv, cartanDiag_inv]
          congr 1; dsimp [d₂₀]; rw [← cartanDiag_mul]
          congr 1; apply Multiplicative.toAdd.injective; ext r; fin_cases r <;> simp; ring,
        Units.val_mul]
    have h11 : (π : F) ^ (-Multiplicative.toAdd ν 1) ∈ 𝒪[F] := by
      have hmem11 := (mem_integralMatrixSubring_iff).mp hsub 1 1
      rwa [hmat_eq, Matrix.mul_apply, Fin.sum_univ_two,
        (TauCeti.UpperUnitriangularGroup.isUpperTriangular u⁻¹) Fin.zero_lt_one,
        TauCeti.UpperUnitriangularGroup.apply_diag u⁻¹ 1, zero_mul, zero_add, one_mul,
        coe_cartanDiag, Matrix.diagonal_apply_eq, toAdd_ofAdd, Matrix.cons_val_one,
        Matrix.cons_val_zero] at hmem11
    have hν1_le : Multiplicative.toAdd ν 1 ≤ 0 := by
      have hv := (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg
        (π ^ (-Multiplicative.toAdd ν 1))).mp
        (show ((π ^ (-Multiplicative.toAdd ν 1) : Fˣ) : F) ∈ 𝒪[F] by
          simpa [Units.val_zpow_eq_zpow_val] using h11)
      rw [map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul,
        _root_.mul_one] at hv; omega
    have hν1 : Multiplicative.toAdd ν 1 = 0 := (by omega)
    have hν0 : Multiplicative.toAdd ν 0 = 1 := (by omega)
    have hν_eq : ν = ω₁.val := Multiplicative.toAdd.injective (funext fun r ↦ by
      fin_cases r <;> simp [ω₁, hν0, hν1])
    have h01 : (((u⁻¹ : TauCeti.upperUnitriangularGroup (Fin 2) F) : GL (Fin 2) F) :
        Matrix (Fin 2) (Fin 2) F) 0 1 ∈ 𝒪[F] := by
      have hmem01 := (mem_integralMatrixSubring_iff).mp hsub 0 1
      rwa [hmat_eq, Matrix.mul_apply, Fin.sum_univ_two, coe_cartanDiag,
        Matrix.diagonal_apply_ne _ Fin.zero_ne_one, Matrix.diagonal_apply_eq, toAdd_ofAdd,
        Matrix.cons_val_one, Matrix.cons_val_zero, hν1, neg_zero, zpow_zero, mul_zero,
        zero_add, mul_one] at hmem01
    have hu_int : (u : GL (Fin 2) F) ∈ K₀ := by
      rw [← mem_integralUpperUnitriangularSubgroup_iff]
      simpa using (integralUpperUnitriangularSubgroup F 2).inv_mem
        ((mem_integralUpperUnitriangularSubgroup_iff_entries u⁻¹).mpr fun r s hrs ↦ by
          have hr : r = 0 := by fin_cases r <;> fin_cases s <;> simp_all
          have hs : s = 1 := by fin_cases r <;> fin_cases s <;> simp_all
          subst hr; subst hs; exact h01)
    rw [hu_eq, hν_eq, HeckeCoset.mk_bot_eq_mk_bot]
    exact (show ((cartanDiag π ω₁.val : GL (Fin 2) F) * (u : GL (Fin 2) F))⁻¹ *
      (g₁ : GL (Fin 2) F) = (u : GL (Fin 2) F)⁻¹ by dsimp [g₁]; group) ▸ K₀.inv_mem hu_int
  rw [hfilt, Finset.card_singleton]

private lemma gl2_minusculeOne_multiplicity_one_one {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    DoubleCoset.multiplicity (integralSubgroup (Fin 2) 𝒪[F]) (integralSubgroup (Fin 2) 𝒪[F])
      (integralSubgroup (Fin 2) 𝒪[F])
      (cartanDiag π (minusculeDominantCoweight 2 1).val : GL (Fin 2) F)
      (cartanDiag π (minusculeDominantCoweight 2 1).val : GL (Fin 2) F)
      (cartanDiag π (minusculeDominantCoweight 2 2).val : GL (Fin 2) F) = Nat.card 𝓀[F] + 1 := by
  classical
  let K₀ := integralSubgroup (Fin 2) 𝒪[F]
  let ω₁ := minusculeDominantCoweight 2 1; let ω₂ := minusculeDominantCoweight 2 2
  let g₁ : (⊤ : Submonoid (GL (Fin 2) F)) := ⟨cartanDiag π ω₁.val, Submonoid.mem_top _⟩
  let d₁₁ : (⊤ : Submonoid (GL (Fin 2) F)) := ⟨cartanDiag π ω₂.val, Submonoid.mem_top _⟩
  have hd₁₁_scalar : (d₁₁ : GL (Fin 2) F) = scalar (Fin 2) π := Units.ext (Matrix.ext fun i j ↦ by
    simp only [d₁₁, coe_cartanDiag, coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; fin_cases i <;> simp [ω₂]
    · rfl)
  have hd₁₁_comm (x : GL (Fin 2) F) : x * (d₁₁ : GL (Fin 2) F) = (d₁₁ : GL (Fin 2) F) * x :=
    hd₁₁_scalar ▸ Subgroup.mem_center_iff.mp (TauCeti.scalar_mem_center π) x
  let w : GL (Fin 2) F := TauCeti.permutationGL (k := F) (Equiv.swap (0 : Fin 2) 1)
  have hw_mem : w ∈ K₀ := permutationGL_mem_integralSubgroup (F := F) (Equiv.swap (0 : Fin 2) 1)
  have hconj : (g₁ : GL (Fin 2) F)⁻¹ * (d₁₁ : GL (Fin 2) F) = w * (g₁ : GL (Fin 2) F) * w⁻¹ := by
    have hw_inv : w⁻¹ = TauCeti.permutationGL (k := F) (Equiv.swap (0 : Fin 2) 1) := by
      dsimp only [w]; rw [← map_inv, Equiv.swap_inv]
    have hdiag : w * (g₁ : GL (Fin 2) F) * w⁻¹ =
        cartanDiag π (Multiplicative.ofAdd ![(0 : ℤ), 1]) := by
      refine Units.ext (Matrix.ext fun i j ↦ ?_)
      rw [show w * (g₁ : GL (Fin 2) F) * w⁻¹ = w⁻¹ * (g₁ : GL (Fin 2) F) * w by rw [hw_inv]]
      dsimp only [w]; rw [TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply,
        show (g₁ : GL (Fin 2) F) = cartanDiag π ω₁.val from rfl, coe_cartanDiag, coe_cartanDiag]
      fin_cases i <;> fin_cases j <;> simp [ω₁]
    rw [hdiag, show (g₁ : GL (Fin 2) F)⁻¹ * (d₁₁ : GL (Fin 2) F) =
      (cartanDiag π ω₁.val)⁻¹ * cartanDiag π ω₂.val from rfl, cartanDiag_inv, ← cartanDiag_mul]
    congr 1; apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [ω₁, ω₂]
  have hcount := HeckeCoset.card_filter_smulOrbit_eq_multiplicity (H := K₀) g₁ g₁ 1 d₁₁
  rw [Submonoid.coe_one, inv_one, one_mul] at hcount; rw [← hcount]
  have hfilt : (HeckeCoset.smulOrbit K₀ g₁ 1).filter
      (fun i ↦ HeckeCoset.mk ⊥ K₀ d₁₁ ∈ HeckeCoset.smulOrbit K₀ g₁ i.rep) =
      HeckeCoset.smulOrbit K₀ g₁ 1 := by
    rw [Finset.filter_eq_self]; intro i hi
    rw [← HeckeCoset.mk_rep i, HeckeCoset.mk_bot_mem_smulOrbit_iff,
      Submonoid.coe_one, inv_one, one_mul] at hi
    obtain ⟨k₁, hk₁, k₂, hk₂, hi_eq⟩ := DoubleCoset.mem_doubleCoset.mp hi
    rw [HeckeCoset.mk_bot_mem_smulOrbit_iff]
    refine DoubleCoset.mem_doubleCoset.mpr ⟨k₂⁻¹ * w, K₀.mul_mem (K₀.inv_mem hk₂) hw_mem,
      w⁻¹ * k₁⁻¹, K₀.mul_mem (K₀.inv_mem hw_mem) (K₀.inv_mem hk₁), ?_⟩
    rw [hi_eq, show (k₁ * (g₁ : GL (Fin 2) F) * k₂)⁻¹ * (d₁₁ : GL (Fin 2) F) =
      k₂⁻¹ * ((g₁ : GL (Fin 2) F)⁻¹ * (d₁₁ : GL (Fin 2) F)) * k₁⁻¹ by
        simp only [_root_.mul_inv_rev, mul_assoc]; rw [hd₁₁_comm k₁⁻¹], hconj]; group
  rw [hfilt]; exact gl2_card_smulOrbit_minusculeOne hπ

/-- Direct Hecke-ring multiplication law for `T_1^2` in `GL_2(F)`:
`T_1 * T_1 = [K₀ diag(π², 1) K₀] + (q + 1) • T_2`, proved directly on double-coset counts via
`HeckeCosetModule.single_mul_single`, `HeckeCosetModule.structureConstants`, and
`HeckeCoset.card_filter_smulOrbit_eq_multiplicity`. -/
theorem gl2_minusculeOne_sq_eq {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) :
    minusculeHeckeElem F ℂ (n := 2) π 1 * minusculeHeckeElem F ℂ (n := 2) π 1 =
      HeckeCosetModule.single ℂ
        (HeckeCoset.mk (integralSubgroup (Fin 2) 𝒪[F]) (integralSubgroup (Fin 2) 𝒪[F])
          ⟨cartanDiag π (Multiplicative.ofAdd ![(2 : ℤ), 0]), Submonoid.mem_top _⟩) 1 +
      ((Nat.card 𝓀[F] : ℂ) + 1) • minusculeHeckeElem F ℂ (n := 2) π 2 := by
  classical
  let K₀ := integralSubgroup (Fin 2) 𝒪[F]
  let ω₁ := minusculeDominantCoweight 2 1; let ω₂ := minusculeDominantCoweight 2 2
  let μ₂₀ : HeckeCosetModule.DominantCoweight 2 :=
    ⟨Multiplicative.ofAdd ![(2 : ℤ), 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  let g₁ : (⊤ : Submonoid (GL (Fin 2) F)) := ⟨cartanDiag π ω₁.val, Submonoid.mem_top _⟩
  let d₂₀ : (⊤ : Submonoid (GL (Fin 2) F)) := ⟨cartanDiag π μ₂₀.val, Submonoid.mem_top _⟩
  let d₁₁ : (⊤ : Submonoid (GL (Fin 2) F)) := ⟨cartanDiag π ω₂.val, Submonoid.mem_top _⟩
  let D₁ := HeckeCoset.mk K₀ K₀ g₁; let D₂₀ := HeckeCoset.mk K₀ K₀ d₂₀
  let D₂ := HeckeCoset.mk K₀ K₀ d₁₁
  have hD_ne : D₂₀ ≠ D₂ := fun h ↦ by
    have hlam := congrArg HeckeCosetModule.DominantCoweight.val
      ((cartan_eq_iff hπ (μ := μ₂₀) (lam := ω₂)).mp (HeckeCoset.eq_iff.mp h))
    have h0 := congrFun (congrArg Multiplicative.toAdd hlam) 0; simp [μ₂₀, ω₂] at h0
  rw [minusculeHeckeElem_eq_single_minusculeDoubleCoset 2 ℂ π (by decide),
    minusculeHeckeElem_eq_single_minusculeDoubleCoset 2 ℂ π (by decide), minusculeDoubleCoset_def,
    minusculeDoubleCoset_def, HeckeCosetModule.single_mul_single, one_smul, one_smul]
  ext D; rw [HeckeCosetModule.structureConstants_apply, HeckeCosetModule.add_apply,
    HeckeCosetModule.smul_apply, HeckeCosetModule.single_apply, HeckeCosetModule.single_apply]
  obtain ⟨lam, hlam⟩ := exists_cartan_decomp hπ (D.rep : GL (Fin 2) F)
  have hD_eq : D = HeckeCoset.mk K₀ K₀ ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩ := by
    rw [← HeckeCoset.mk_rep D, HeckeCoset.eq_iff]; exact DoubleCoset.doubleCoset_eq_of_mem hlam
  have hD_cartan (μ : HeckeCosetModule.DominantCoweight 2)
      (h : HeckeCoset.mk K₀ K₀ ⟨cartanDiag π μ.val, Submonoid.mem_top _⟩ = D) :
      μ.val = lam.val :=
    congrArg HeckeCosetModule.DominantCoweight.val
      ((cartan_eq_iff hπ (μ := μ) (lam := lam)).mp (HeckeCoset.eq_iff.mp (h.trans hD_eq)))
  have h1 : (D₁.rep : GL (Fin 2) F) ∈ DoubleCoset.doubleCoset (g₁ : GL (Fin 2) F) K₀ K₀ :=
    HeckeCoset.eq_iff.mp (HeckeCoset.mk_rep D₁) ▸ DoubleCoset.mem_doubleCoset_self _ _ _
  change (DoubleCoset.multiplicity K₀ K₀ K₀ (D₁.rep : GL (Fin 2) F) (D₁.rep : GL (Fin 2) F)
      (D.rep : GL (Fin 2) F) : ℂ) = _
  rw [DoubleCoset.multiplicity_doubleCoset_congr_first K₀ K₀ K₀ _ _ h1,
    DoubleCoset.multiplicity_doubleCoset_congr_second K₀ K₀ K₀ _ _ h1,
    DoubleCoset.multiplicity_doubleCoset_congr _ _ hlam]
  by_cases h20 : lam.val = Multiplicative.ofAdd ![(2 : ℤ), 0]
  · have hD20 : D₂₀ = D := hD_eq.symm ▸ (congrArg (HeckeCoset.mk K₀ K₀) (Subtype.ext (by
      change (d₂₀ : GL (Fin 2) F) = cartanDiag π lam.val; rw [h20])))
    have hD2 : D₂ ≠ D := fun h ↦ hD_ne (hD20.trans h.symm)
    rw [h20, gl2_minusculeOne_multiplicity_two_zero hπ, ite_eq_left_iff.mpr fun h ↦ absurd hD20 h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hD2, mul_zero, add_zero, Nat.cast_one]
  · by_cases h11 : lam.val = ω₂.val
    · have hD2 : D₂ = D := hD_eq.symm ▸ (congrArg (HeckeCoset.mk K₀ K₀) (Subtype.ext (by
        change (d₁₁ : GL (Fin 2) F) = cartanDiag π lam.val; rw [h11])))
      have hD20 : D₂₀ ≠ D := fun h ↦ hD_ne (h.trans hD2.symm)
      rw [h11, gl2_minusculeOne_multiplicity_one_one hπ, ite_eq_right_iff.mpr fun h ↦ absurd h hD20,
        ite_eq_left_iff.mpr fun h ↦ absurd hD2 h, zero_add, mul_one, Nat.cast_add, Nat.cast_one]
    · have hD20 : D₂₀ ≠ D := fun h ↦ h20 (hD_cartan μ₂₀ h).symm
      have hD2 : D₂ ≠ D := fun h ↦ h11 (hD_cartan ω₂ h).symm
      rw [gl2_minusculeOne_multiplicity_zero_of_ne hπ lam h20 h11, ite_eq_right_iff.mpr fun h ↦
        absurd h hD20, ite_eq_right_iff.mpr fun h ↦ absurd h hD2, mul_zero, add_zero, Nat.cast_zero]

/-- Satake-image check for `gl2_minusculeOne_sq_eq`: both sides map to
`q · m_{(2, 0)} + 2 q · m_{(1, 1)}`. -/
theorem gl2_satake_minusculeOne_sq_check {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F 2)
        (integralSubgroup_le_ker_coweightHom (F := F) 2) (modularHalfChar F 2)
        (minusculeHeckeElem F ℂ (n := 2) π 1 * minusculeHeckeElem F ℂ (n := 2) π 1) =
      (Nat.card 𝓀[F] : ℂ) • (HeckeCosetModule.orbitSum (Equiv.Perm (Fin 2)) ℂ
        (Multiplicative.ofAdd ![(2 : ℤ), 0]) : MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ))) +
      (2 * (Nat.card 𝓀[F] : ℂ)) • (HeckeCosetModule.orbitSum (Equiv.Perm (Fin 2)) ℂ
        (Multiplicative.ofAdd ![(1 : ℤ), 1]) : MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ))) ∧
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F 2)
        (integralSubgroup_le_ker_coweightHom (F := F) 2) (modularHalfChar F 2)
        (HeckeCosetModule.single ℂ
          (HeckeCoset.mk (integralSubgroup (Fin 2) 𝒪[F]) (integralSubgroup (Fin 2) 𝒪[F])
            ⟨cartanDiag π (Multiplicative.ofAdd ![(2 : ℤ), 0]), Submonoid.mem_top _⟩) 1 +
          ((Nat.card 𝓀[F] : ℂ) + 1) • minusculeHeckeElem F ℂ (n := 2) π 2) =
      (Nat.card 𝓀[F] : ℂ) • (HeckeCosetModule.orbitSum (Equiv.Perm (Fin 2)) ℂ
        (Multiplicative.ofAdd ![(2 : ℤ), 0]) : MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ))) +
      (2 * (Nat.card 𝓀[F] : ℂ)) • (HeckeCosetModule.orbitSum (Equiv.Perm (Fin 2)) ℂ
        (Multiplicative.ofAdd ![(1 : ℤ), 1]) :
          MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ))) := by
  have hsingle_mul (a b c d : ℤ) :
      MonoidAlgebra.single (Multiplicative.ofAdd ![a, b]) (1 : ℂ) *
        MonoidAlgebra.single (Multiplicative.ofAdd ![c, d]) (1 : ℂ) =
        MonoidAlgebra.single (Multiplicative.ofAdd ![a + c, b + d]) (1 : ℂ) := by
    rw [MonoidAlgebra.single_mul_single, one_mul]
    congr 1; apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp
  constructor
  · rw [map_mul, gl2_satakeTransform_minusculeOne_eq_add hπ, orbitSum_two_zero, orbitSum_one_one,
      smul_mul_smul_comm, ← sq, sqrt_natCard_residueField_sq, add_mul, mul_add, mul_add,
      hsingle_mul 1 0 1 0, hsingle_mul 0 1 0 1, hsingle_mul 1 0 0 1, hsingle_mul 0 1 1 0]
    simp only [Int.reduceAdd, add_zero, zero_add, smul_add, MonoidAlgebra.smul_single', mul_one,
      two_mul, add_smul]
    abel
  · rw [map_add, AlgHom.map_smul_of_tower, gl2_satakeTransform_cartan_two_zero hπ,
      gl2_satakeTransform_minusculeTwo hπ, minusculeDominantCoweight_two_two_val,
      add_assoc, ← add_smul]
    congr 2; ring

end HeckeMultiplication

/-! ### 5. Non-Degenerate `p`-adic Satake Witnesses -/

section PadicWitness

/-- Universal `p`-adic formulas over `ℚ_[p]` (`Fact p.Prime`) verifying the explicit `GL_2(ℚ_[p])`
Satake formulas `S(T_1) = √p (X_1 + X_2)`, `S(T_2) = X_1 X_2`, `T_1^2 = T_{(2, 0)} + (p + 1) T_2`,
and `#(K₀ diag(p, 1) K₀ / K₀) = p + 1` under standard Lean axioms. -/
theorem gl2_padic_satake_formulas (p : ℕ) [Fact p.Prime] :
    let π : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    let K₀ := integralSubgroup (Fin 2) 𝒪[ℚ_[p]]
    let X₁ : MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ)) :=
      MonoidAlgebra.single (Multiplicative.ofAdd ![(1 : ℤ), 0]) 1
    let X₂ : MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ)) :=
      MonoidAlgebra.single (Multiplicative.ofAdd ![(0 : ℤ), 1]) 1
    let S := HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[p] 2)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[p]) 2) (modularHalfChar ℚ_[p] 2)
    S (minusculeHeckeElem ℚ_[p] ℂ (n := 2) π 1) = ((Real.sqrt (p : ℝ) : ℂ)) • (X₁ + X₂) ∧
    S (minusculeHeckeElem ℚ_[p] ℂ (n := 2) π 2) = X₁ * X₂ ∧
    minusculeHeckeElem ℚ_[p] ℂ (n := 2) π 1 * minusculeHeckeElem ℚ_[p] ℂ (n := 2) π 1 =
      HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₀ K₀
          ⟨cartanDiag π (Multiplicative.ofAdd ![(2 : ℤ), 0]), Submonoid.mem_top _⟩) 1 +
      ((p : ℂ) + 1) • minusculeHeckeElem ℚ_[p] ℂ (n := 2) π 2 ∧
    (HeckeCoset.smulOrbit K₀
      ⟨cartanDiag π (minusculeDominantCoweight 2 1).val, Submonoid.mem_top _⟩ 1).card = p + 1 := by
  let π : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hπ : TauCeti.IsUniformizer (K := ℚ_[p]) π := TauCeti.Padic.isUniformizer_natCast_self p
  have h1 := gl2_satakeTransform_minusculeOne_eq_add hπ
  have hsq := gl2_minusculeOne_sq_eq hπ; have hcard := gl2_card_smulOrbit_minusculeOne hπ
  rw [_root_.Padic.natCard_residueField] at h1 hsq hcard
  exact ⟨h1, gl2_satakeTransform_minusculeTwo_eq_mul hπ, hsq, hcard⟩

/-- Concrete non-vacuity witness instantiated at `p = 2` and `p = 3` over `ℚ_[2]` and `ℚ_[3]`. -/
private theorem exists_gl2_satake_padic_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let X₁ : MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ)) :=
      MonoidAlgebra.single (Multiplicative.ofAdd ![(1 : ℤ), 0]) 1
    let X₂ : MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ)) :=
      MonoidAlgebra.single (Multiplicative.ofAdd ![(0 : ℤ), 1]) 1
    let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
    let π₃ : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
    let K₂ := integralSubgroup (Fin 2) 𝒪[ℚ_[2]]
    let K₃ := integralSubgroup (Fin 2) 𝒪[ℚ_[3]]
    let S₂ := HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[2] 2)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[2]) 2) (modularHalfChar ℚ_[2] 2)
    let S₃ := HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[3] 2)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[3]) 2) (modularHalfChar ℚ_[3] 2)
    (S₂ (minusculeHeckeElem ℚ_[2] ℂ (n := 2) π₂ 1) = ((Real.sqrt 2 : ℝ) : ℂ) • (X₁ + X₂) ∧
      S₂ (minusculeHeckeElem ℚ_[2] ℂ (n := 2) π₂ 2) = X₁ * X₂ ∧
      minusculeHeckeElem ℚ_[2] ℂ (n := 2) π₂ 1 * minusculeHeckeElem ℚ_[2] ℂ (n := 2) π₂ 1 =
        HeckeCosetModule.single ℂ
          (HeckeCoset.mk K₂ K₂
            ⟨cartanDiag π₂ (Multiplicative.ofAdd ![(2 : ℤ), 0]), Submonoid.mem_top _⟩) 1 +
        (3 : ℂ) • minusculeHeckeElem ℚ_[2] ℂ (n := 2) π₂ 2 ∧
      (HeckeCoset.smulOrbit K₂
        ⟨cartanDiag π₂ (minusculeDominantCoweight 2 1).val, Submonoid.mem_top _⟩ 1).card = 3) ∧
    (S₃ (minusculeHeckeElem ℚ_[3] ℂ (n := 2) π₃ 1) = ((Real.sqrt 3 : ℝ) : ℂ) • (X₁ + X₂) ∧
      S₃ (minusculeHeckeElem ℚ_[3] ℂ (n := 2) π₃ 2) = X₁ * X₂ ∧
      minusculeHeckeElem ℚ_[3] ℂ (n := 2) π₃ 1 * minusculeHeckeElem ℚ_[3] ℂ (n := 2) π₃ 1 =
        HeckeCosetModule.single ℂ
          (HeckeCoset.mk K₃ K₃
            ⟨cartanDiag π₃ (Multiplicative.ofAdd ![(2 : ℤ), 0]), Submonoid.mem_top _⟩) 1 +
        (4 : ℂ) • minusculeHeckeElem ℚ_[3] ℂ (n := 2) π₃ 2 ∧
      (HeckeCoset.smulOrbit K₃
        ⟨cartanDiag π₃ (minusculeDominantCoweight 2 1).val, Submonoid.mem_top _⟩ 1).card = 4) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨h1₂, h2₂, hsq₂, hc₂⟩ := gl2_padic_satake_formulas 2
  obtain ⟨h1₃, h2₃, hsq₃, hc₃⟩ := gl2_padic_satake_formulas 3
  have hπ₂ : Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime 2).ne_zero) =
      Units.mk0 (2 : ℚ_[2]) (by norm_num) := Units.ext (by simp)
  have hπ₃ : Units.mk0 ((3 : ℕ) : ℚ_[3]) (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime 3).ne_zero) =
      Units.mk0 (3 : ℚ_[3]) (by norm_num) := Units.ext (by simp)
  rw [hπ₂] at h1₂ h2₂ hsq₂ hc₂; rw [hπ₃] at h1₃ h2₃ hsq₃ hc₃
  rw [show ((2 : ℕ) : ℝ) = 2 from rfl] at h1₂; rw [show ((3 : ℕ) : ℝ) = 3 from rfl] at h1₃
  rw [show ((2 : ℕ) : ℂ) + 1 = 3 from by norm_num] at hsq₂
  rw [show ((3 : ℕ) : ℂ) + 1 = 4 from by norm_num] at hsq₃
  exact ⟨⟨h1₂, h2₂, hsq₂, hc₂⟩, ⟨h1₃, h2₃, hsq₃, hc₃⟩⟩

end PadicWitness

end PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke
