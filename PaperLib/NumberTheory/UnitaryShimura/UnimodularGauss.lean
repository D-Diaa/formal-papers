module

public import PaperLib.NumberTheory.UnitaryShimura.QuadIntMod

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import TauCeti.Data.ZMod.BinaryQuadraticForm
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.PrincipalUnits
import TauCeti.Data.ZMod.Two

/-!
# Unimodular Hermitian Matrices: Mod-$p^\nu$ Orthogonalization, Classification, and Gauss Sums

This module proves the mod-$p^\nu$ orthogonalization theorem for unimodular Hermitian matrices over
$\mathcal{O}_D / p^\nu \mathcal{O}_D$, the congruence classification of unimodular Hermitian
matrices modulo $p^\nu$ (both $p \nmid D$, including $p = 2$, and $p \mid D$), the closed-form
evaluation of general unimodular Hermitian Gauss sums $G_{D, A}(a, p^\nu)$, and the evaluation of
general unimodular Hermitian local Euler series $L_{D, A}^{(p)}(m; s)$ for even and odd ranks $n$.

## Main declarations

* `UnitaryShimura.exists_diag_congruent_of_unimodular`,
  `UnitaryShimura.legendreSym_prod_eq_of_congruent_diag`,
  `UnitaryShimura.diagLocalInv_eq_legendreSym_det`: mod-$p^\nu$ orthogonalization of unimodular
  Hermitian matrices for all primes $p$ and the ramified determinant sign relation when $p \mid D$.
* `UnitaryShimura.exists_congruent_of_unimodular_not_dvd`,
  `UnitaryShimura.exists_congruent_of_unimodular_dvd`,
  `UnitaryShimura.hermitianGaussSum_of_eq`, `UnitaryShimura.hermitianGaussSum_of_not_dvd`,
  `UnitaryShimura.hermitianGaussSum_of_dvd`,
  `UnitaryShimura.hermitianLocalEulerSeries_eq_localEulerFactorEven`,
  `UnitaryShimura.hermitianLocalEulerSeries_eq_localEulerFactorOdd`: prime-power classification of
  unimodular Hermitian matrices, closed-form Gauss sums, and local Euler factor evaluations, with
  concrete witnesses on the non-diagonal hyperbolic plane over `QuadIntMod 3 (2 ^ 2)`.
-/

@[expose] public section

namespace UnitaryShimura

open Complex Finset
open scoped Real Matrix

/-! ### Mod-$p^\nu$ orthogonalization of unimodular Hermitian matrices -/

section ModPrimePowOrthogonalization

private lemma zmod_isUnit_of_castHom_prime_ne_zero {p ν : ℕ} [Fact p.Prime] (hν : 1 ≤ ν)
    (x : ZMod (p ^ ν)) (hx : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x ≠ 0) :
    IsUnit x := by
  have hp : p.Prime := Fact.out
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff hν, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdiv
  apply hx
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hdiv

private lemma trace_eq_zero_of_both_traces_zero {D p ν : ℕ} [Fact p.Prime] (hν : 1 ≤ ν)
    (hD : D % 4 = 3) (hpD : ¬ p ∣ D) (z : QuadIntMod D (p ^ ν))
    (h1 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (quadTrace z) = 0)
    (h2 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
      (quadTrace (QuadIntMod.omega D (p ^ ν) * z)) = 0) :
    ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z.re = 0 ∧
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z.im = 0 := by
  let π_map := ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hν)) (ZMod p)
  have hpD_z : (D : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact hpD
  have hk4 : (4 : ℤ) * ((1 + (D : ℤ)) / 4) = 1 + (D : ℤ) := by omega
  have htr1 : 2 * π_map z.re + π_map z.im = 0 := by
    rw [quadTrace_def, map_add, map_mul, map_ofNat] at h1; exact h1
  have htr2 : 2 * (-(((1 + (D : ℤ)) / 4 : ℤ) : ZMod p) * π_map z.im) +
      (π_map z.re + π_map z.im) = 0 := by
    have hraw : quadTrace (QuadIntMod.omega D (p ^ ν) * z) =
        2 * (-(((1 + (D : ℤ)) / 4 : ℤ) : ZMod (p ^ ν)) * z.im) + (z.re + z.im) := by
      rw [quadTrace_def]
      simp only [QuadIntMod.mul_re, QuadIntMod.mul_im, QuadIntMod.omega_re, QuadIntMod.omega_im,
        zero_mul, one_mul, zero_add]
      ring
    rw [hraw] at h2
    simpa only [π_map, map_add, map_sub, map_mul, map_neg, map_intCast, map_ofNat] using h2
  have hDet : (D : ZMod p) * π_map z.im = 0 := by
    have h4D : (1 + (D : ZMod p)) = 4 * (((1 + (D : ℤ)) / 4 : ℤ) : ZMod p) := by
      have h := congrArg (fun t : ℤ ↦ (t : ZMod p)) hk4
      push_cast at h
      exact h.symm
    linear_combination -2 * htr2 + htr1 + π_map z.im * h4D
  have him0 : π_map z.im = 0 := (mul_eq_zero.mp hDet).resolve_left hpD_z
  have hre0 : 2 * π_map z.re = 0 := by rw [him0, add_zero] at htr1; exact htr1
  rcases eq_or_ne p 2 with rfl | hp2
  · have htr2' : π_map z.re = 0 := by
      have h20 : (2 : ZMod 2) = 0 := by exact_mod_cast ZMod.natCast_self 2
      have hre2 := htr2
      rw [him0, h20] at hre2
      simpa using hre2
    exact ⟨htr2', him0⟩
  · have h2u : (2 : ZMod p) ≠ 0 := by
      rw [ne_eq, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
      intro h2p
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2p)
    exact ⟨(mul_eq_zero.mp hre0).resolve_left h2u, him0⟩

private def ramifiedModHom (D p ν : ℕ) [Fact p.Prime] (hν : 1 ≤ ν) (hD : D % 4 = 3)
    (hpD : p ∣ D) : QuadIntMod D (p ^ ν) →+* ZMod p :=
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : D % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hpD
    omega
  have h2u : (2 : ZMod p) ≠ 0 := by
    rw [ne_eq, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
    intro h2p
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2p)
  let inv2 : ZMod p := (2 : ZMod p)⁻¹
  have h2inv : 2 * inv2 = 1 := mul_inv_cancel₀ h2u
  have hpD_z : (D : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff D p).mpr hpD
  have hk4 : (4 : ℤ) * ((1 + (D : ℤ)) / 4) = 1 + (D : ℤ) := by omega
  have hk_z : (((1 + (D : ℤ)) / 4 : ℤ) : ZMod p) = inv2 ^ 2 := by
    have h4k_z : (4 : ZMod p) * (((1 + (D : ℤ)) / 4 : ℤ) : ZMod p) = 1 := by
      have h := congrArg (fun t : ℤ ↦ (t : ZMod p)) hk4
      push_cast at h
      rw [h, hpD_z, add_zero]
    linear_combination (inv2 ^ 2) * h4k_z -
      (((1 + (D : ℤ)) / 4 : ℤ) : ZMod p) * (2 * inv2 + 1) * h2inv
  { toFun := fun z ↦
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z.re +
        inv2 * ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z.im
    map_one' := by
      rw [QuadIntMod.one_re, QuadIntMod.one_im, map_one, map_zero, mul_zero, add_zero]
    map_zero' := by simp
    map_add' := fun z₁ z₂ ↦ by simp only [QuadIntMod.add_re, QuadIntMod.add_im, map_add]; ring
    map_mul' := fun z₁ z₂ ↦ by
      simp only [QuadIntMod.mul_re, QuadIntMod.mul_im, map_add, map_sub, map_mul, map_intCast, hk_z]
      set x₁ := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z₁.re
      set y₁ := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z₁.im
      set x₂ := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z₂.re
      set y₂ := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z₂.im
      have hinv2_half : inv2 - inv2 ^ 2 = inv2 ^ 2 := by
        linear_combination inv2 * h2inv.symm
      calc x₁ * x₂ - inv2 ^ 2 * y₁ * y₂ +
              inv2 * (x₁ * y₂ + y₁ * x₂ + y₁ * y₂)
          = x₁ * x₂ + x₁ * (inv2 * y₂) + (inv2 * y₁) * x₂ +
              (inv2 - inv2 ^ 2) * (y₁ * y₂) := by ring
        _ = x₁ * x₂ + x₁ * (inv2 * y₂) + (inv2 * y₁) * x₂ +
              inv2 ^ 2 * (y₁ * y₂) := by rw [hinv2_half]
        _ = (x₁ + inv2 * y₁) * (x₂ + inv2 * y₂) := by ring }

private lemma ramifiedModHom_apply {D p ν : ℕ} [Fact p.Prime] (hν : 1 ≤ ν) (hD : D % 4 = 3)
    (hpD : p ∣ D) (z : QuadIntMod D (p ^ ν)) :
    ramifiedModHom D p ν hν hD hpD z =
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z.re +
        (2 : ZMod p)⁻¹ * ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z.im := rfl

private lemma ramifiedModHom_ofZMod {D p ν : ℕ} [Fact p.Prime] (hν : 1 ≤ ν) (hD : D % 4 = 3)
    (hpD : p ∣ D) (r : ZMod (p ^ ν)) :
    ramifiedModHom D p ν hν hD hpD (ofZMod r) =
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) r := by
  simp [ramifiedModHom_apply]

private lemma exists_unit_diag_vector {n D p ν : ℕ} [Fact p.Prime] (hν : 1 ≤ ν) (hD : D % 4 = 3)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadIntMod D (p ^ ν))}
    (hA : IsUnimodularHermitianMod A) :
    ∃ (v : Fin (n + 1) → QuadIntMod D (p ^ ν)) (i₀ : Fin (n + 1)),
      IsUnit (v i₀) ∧
        IsUnit (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), quadConj (v i) * A i j * v j).re := by
  by_cases hdiag : ∃ j : Fin (n + 1), IsUnit (A j j).re
  · obtain ⟨j, hj⟩ := hdiag
    let ej : Fin (n + 1) → QuadIntMod D (p ^ ν) := Pi.single j 1
    refine ⟨ej, j, by simp [ej], ?_⟩
    have hsum : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        quadConj (ej a) * A a b * ej b) = A j j := by
      rw [sum_eq_single j]
      · rw [sum_eq_single j]
        · simp [ej]
        · intro b _ hb; simp [ej, hb]
        · intro hmj; exact absurd (mem_univ j) hmj
      · intro a _ ha
        exact sum_eq_zero fun b _ ↦ by simp [ej, ha]
      · intro hmj; exact absurd (mem_univ j) hmj
    rw [hsum]; exact hj
  · push Not at hdiag
    have hdiag0 : ∀ j : Fin (n + 1),
        ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (A j j).re = 0 := fun j ↦ by
      by_contra hj
      exact hdiag j (zmod_isUnit_of_castHom_prime_ne_zero hν _ hj)
    have h00_0 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (A 0 0).re = 0 := hdiag0 0
    have hform_step (j : Fin (n + 1)) (hj0 : j ≠ 0) (c : QuadIntMod D (p ^ ν))
        (huc : IsUnit (quadTrace (c * A j 0))) :
        ∃ v : Fin (n + 1) → QuadIntMod D (p ^ ν),
          IsUnit (v 0) ∧
            IsUnit (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), quadConj (v a) * A a b * v b).re := by
      let v : Fin (n + 1) → QuadIntMod D (p ^ ν) := Pi.single 0 1 + Pi.single j (quadConj c)
      have hv0 : v 0 = 1 := by simp [v, hj0.symm]
      have hvj : v j = quadConj c := by simp [v, hj0]
      have hv_other : ∀ k : Fin (n + 1), k ≠ 0 → k ≠ j → v k = 0 := fun k hk0 hkj ↦ by
        simp [v, hk0, hkj]
      have hquad : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), quadConj (v a) * A a b * v b) =
          A 0 0 + ofZMod (quadTrace (c * A j 0)) + ofZMod (quadNorm c) * A j j := by
        have hsum_a (a : Fin (n + 1)) :
            (∑ b : Fin (n + 1), quadConj (v a) * A a b * v b) =
              quadConj (v a) * A a 0 * 1 + quadConj (v a) * A a j * quadConj c := by
          rw [← sum_erase_add _ _ (mem_univ (0 : Fin (n + 1))),
            ← sum_erase_add _ _ (mem_erase.mpr ⟨hj0, mem_univ j⟩)]
          have hrest : ∑ b ∈ ((univ : Finset (Fin (n + 1))).erase 0).erase j,
              quadConj (v a) * A a b * v b = 0 := by
            refine sum_eq_zero fun b hb ↦ ?_
            have hbj : b ≠ j := (mem_erase.mp hb).1
            have hb0 : b ≠ 0 := (mem_erase.mp (mem_erase.mp hb).2).1
            rw [hv_other b hb0 hbj, mul_zero]
          rw [hrest, zero_add, hv0, hvj, add_comm]
        simp_rw [hsum_a]
        rw [← sum_erase_add _ _ (mem_univ (0 : Fin (n + 1))),
          ← sum_erase_add _ _ (mem_erase.mpr ⟨hj0, mem_univ j⟩)]
        have hrest_a : ∑ a ∈ ((univ : Finset (Fin (n + 1))).erase 0).erase j,
            (quadConj (v a) * A a 0 * 1 + quadConj (v a) * A a j * quadConj c) = 0 := by
          refine sum_eq_zero fun a ha ↦ ?_
          have haj : a ≠ j := (mem_erase.mp ha).1
          have ha0 : a ≠ 0 := (mem_erase.mp (mem_erase.mp ha).2).1
          rw [hv_other a ha0 haj, map_zero, zero_mul, zero_mul, zero_mul, zero_mul, add_zero]
        rw [hrest_a, zero_add, hv0, hvj, map_one, quadConj_quadConj]
        have hA0j : A 0 j = quadConj (A j 0) := hA.1.1 j 0
        have hmid : (1 * A 0 j * quadConj c + c * A j 0 * 1) = ofZMod (quadTrace (c * A j 0)) := by
          rw [hA0j, one_mul, mul_one, ← add_quadConj_eq_ofZMod_quadTrace (c * A j 0),
            map_mul, add_comm]
          ring
        have hlast : c * A j j * quadConj c = ofZMod (quadNorm c) * A j j := by
          rw [mul_comm (c * A j j) (quadConj c), ← mul_assoc, mul_comm (quadConj c) c,
            mul_quadConj_eq_ofZMod_quadNorm]
        linear_combination hmid + hlast
      have hre : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), quadConj (v a) * A a b * v b).re =
          (A 0 0).re + quadTrace (c * A j 0) + quadNorm c * (A j j).re := by
        rw [hquad, QuadIntMod.add_re, QuadIntMod.add_re, ofZMod_re,
          show ofZMod (quadNorm c) * A j j = ofZMod (quadNorm c * (A j j).re) by
            conv_lhs => rw [hA.1.diag_eq_ofZMod j, ← map_mul], ofZMod_re]
      refine ⟨v, by rw [hv0]; exact isUnit_one, ?_⟩
      rw [hre]
      apply zmod_isUnit_of_castHom_prime_ne_zero hν
      simp only [map_add, map_mul, h00_0, hdiag0 j, zero_add, mul_zero, add_zero]
      exact (huc.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))).ne_zero
    by_cases hpD : p ∣ D
    · have hp2 : p ≠ 2 := by
        rintro rfl
        have : D % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hpD
        omega
      let φ := ramifiedModHom D p ν hν hD hpD
      have hcol : ∃ j : Fin (n + 1), φ (A j 0) ≠ 0 := by
        by_contra hall
        push Not at hall
        have hdet0 : (A.map φ).det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 fun j ↦ hall j
        have hdet_eq : (A.map φ).det = φ A.det := by
          rw [← RingHom.mapMatrix_apply, RingHom.map_det]
        rw [hdet_eq] at hdet0
        exact (hA.2.map φ).ne_zero hdet0
      obtain ⟨j, hj⟩ := hcol
      have hj0 : j ≠ 0 := by
        rintro rfl
        apply hj
        rw [hA.1.diag_eq_ofZMod 0]
        simp [φ, ramifiedModHom_apply, h00_0]
      have htr : IsUnit (quadTrace (A j 0)) := by
        apply zmod_isUnit_of_castHom_prime_ne_zero hν
        have h2u : (2 : ZMod p) ≠ 0 := by
          rw [ne_eq, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
          intro h2p; exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2p)
        have h2inv : 2 * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2u
        have hrel : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (quadTrace (A j 0)) =
            2 * φ (A j 0) := by
          rw [quadTrace_def, ramifiedModHom_apply, map_add, map_mul, map_ofNat]
          linear_combination
            -(ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (A j 0).im * h2inv)
        rw [hrel]
        exact mul_ne_zero h2u hj
      obtain ⟨v, hv0, hunit⟩ := hform_step j hj0 1 (by simpa using htr)
      exact ⟨v, 0, hv0, hunit⟩
    · let π_map := ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hν)) (ZMod p)
      have hcol : ∃ j : Fin (n + 1), j ≠ 0 ∧
          (IsUnit (quadTrace (A j 0)) ∨
            IsUnit (quadTrace (QuadIntMod.omega D (p ^ ν) * A j 0))) := by
        by_contra hall
        push Not at hall
        have hcol_zero : ∀ j : Fin (n + 1), π_map (A j 0).re = 0 ∧ π_map (A j 0).im = 0 :=
          fun j ↦ by
            rcases eq_or_ne j 0 with rfl | hj0
            · exact ⟨h00_0, by rw [hA.1.im_diag_eq_zero 0, map_zero]⟩
            · have h1 : π_map (quadTrace (A j 0)) = 0 := by
                by_contra hne
                exact (hall j hj0).1 (zmod_isUnit_of_castHom_prime_ne_zero hν _ hne)
              have h2 : π_map (quadTrace (QuadIntMod.omega D (p ^ ν) * A j 0)) = 0 := by
                by_contra hne
                exact (hall j hj0).2 (zmod_isUnit_of_castHom_prime_ne_zero hν _ hne)
              exact trace_eq_zero_of_both_traces_zero hν hD hpD (A j 0) h1 h2
        let ρ : QuadIntMod D (p ^ ν) →+* QuadIntMod D p :=
          QuadIntMod.castHom (dvd_pow_self p (Nat.ne_of_gt hν))
        have hcol_ρ : ∀ j : Fin (n + 1), (A.map ρ) j 0 = 0 := fun j ↦ by
          ext
          · exact (hcol_zero j).1
          · exact (hcol_zero j).2
        have hdet0 : (A.map ρ).det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 hcol_ρ
        have hdet_eq : (A.map ρ).det = ρ A.det := by
          rw [← RingHom.mapMatrix_apply, RingHom.map_det]
        rw [hdet_eq] at hdet0
        have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
        have : Nontrivial (QuadIntMod D p) :=
          ⟨⟨0, 1, fun h ↦ one_ne_zero (congrArg QuadIntMod.re h).symm⟩⟩
        exact (hA.2.map ρ).ne_zero hdet0
      obtain ⟨j, hj0, hjtr | hjtr⟩ := hcol
      · obtain ⟨v, hv0, hunit⟩ := hform_step j hj0 1 (by simpa using hjtr)
        exact ⟨v, 0, hv0, hunit⟩
      · obtain ⟨v, hv0, hunit⟩ := hform_step j hj0 (QuadIntMod.omega D (p ^ ν)) hjtr
        exact ⟨v, 0, hv0, hunit⟩

private lemma det_updateCol_basis_eq {m : ℕ} {R : Type*} [CommRing R]
    (v : Fin (m + 1) → R) (i₀ : Fin (m + 1)) :
    ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R).updateCol i₀ v).det = v i₀ := by
  have h : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R).updateCol i₀ v =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R).updateCol i₀
        (fun k ↦ ∑ i, v i • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) k i) := by
    congr 1; ext k
    simp [Matrix.one_apply]
  rw [h, Matrix.det_updateCol_sum, Matrix.det_one, smul_eq_mul, mul_one]

private lemma exists_unit_topLeft_congruent {n D p ν : ℕ} [Fact p.Prime] (hν : 1 ≤ ν)
    (hD : D % 4 = 3) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadIntMod D (p ^ ν))}
    (hA : IsUnimodularHermitianMod A) :
    ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadIntMod D (p ^ ν)),
      HermitianCongruent A B ∧ IsUnimodularHermitianMod B ∧ IsUnit (B 0 0).re := by
  obtain ⟨v, i₀, hvi₀, hquad⟩ := exists_unit_diag_vector hν hD hA
  let Q₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadIntMod D (p ^ ν)) :=
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadIntMod D (p ^ ν))).updateCol i₀
      (fun r ↦ quadConj (v r))
  have hQ₁_unit : IsUnit Q₁ := by
    rw [Matrix.isUnit_iff_isUnit_det, det_updateCol_basis_eq]
    exact hvi₀.map quadConj
  let S : Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadIntMod D (p ^ ν)) :=
    Equiv.Perm.permMatrix (QuadIntMod D (p ^ ν)) (Equiv.swap 0 i₀)
  have hS_unit : IsUnit S := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_permutation]
    exact ((Equiv.Perm.sign (Equiv.swap 0 i₀)).isUnit).map (Int.castRingHom (QuadIntMod D (p ^ ν)))
  let P : (Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadIntMod D (p ^ ν)))ˣ :=
    hQ₁_unit.unit * hS_unit.unit
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadIntMod D (p ^ ν)) :=
    (P : Matrix _ _ _)ᵀ * A * (P : Matrix _ _ _).map quadConj
  have hAB : HermitianCongruent A B := ⟨P, rfl⟩
  have hB : IsUnimodularHermitianMod B := hAB.isUnimodularHermitianMod_iff.mp hA
  have hcol0 : ∀ r : Fin (n + 1),
      (P : Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadIntMod D (p ^ ν))) r 0 = quadConj (v r) :=
    fun r ↦ by
      have hPmul : (P : Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadIntMod D (p ^ ν))) = Q₁ * S := rfl
      rw [hPmul, Matrix.mul_apply]
      have hS0 : ∀ k : Fin (n + 1), S k 0 = if k = i₀ then 1 else 0 := fun k ↦ by
        simp only [S, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
        have hswap : Equiv.swap 0 i₀ k = 0 ↔ k = i₀ :=
          ⟨fun h ↦ by simpa [Equiv.swap_apply_left] using congrArg (Equiv.swap 0 i₀) h,
            fun h ↦ by subst h; simp⟩
        by_cases hk : k = i₀
        · simp [hk]
        · have hne : Equiv.swap 0 i₀ k ≠ 0 := mt hswap.mp hk
          simp [hk, hne]
      simp_rw [hS0]
      simp [Q₁]
  have hB00 : B 0 0 = ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), quadConj (v r) * A r s * v s := by
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, hcol0,
      quadConj_quadConj, sum_mul]
    rw [sum_comm]
  refine ⟨B, hAB, hB, ?_⟩
  rw [hB00]; exact hquad

private def finSuccSumEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) where
  toFun s := match s with | Sum.inl _ => 0 | Sum.inr i => i.succ
  invFun j := Fin.cases (Sum.inl 0) Sum.inr j
  left_inv s := by
    rcases s with a | i
    · fin_cases a; rfl
    · simp
  right_inv j := by
    induction j using Fin.cases <;> rfl

private lemma exists_diag_congruent_succ {n D p ν : ℕ} [Fact p.Prime] (hν : 1 ≤ ν)
    (hD : D % 4 = 3)
    (ih : ∀ {A : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))},
      IsUnimodularHermitianMod A →
        ∃ u : Fin n → ℤ, (∀ i, IsCoprime (u i) (p : ℤ)) ∧
          HermitianCongruent A (diagHermitianMod D (p ^ ν) u))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadIntMod D (p ^ ν))}
    (hA : IsUnimodularHermitianMod A) :
    ∃ u : Fin (n + 1) → ℤ, (∀ i, IsCoprime (u i) (p : ℤ)) ∧
      HermitianCongruent A (diagHermitianMod D (p ^ ν) u) := by
  obtain ⟨B, hAB, hB, hB00⟩ := exists_unit_topLeft_congruent hν hD hA
  obtain ⟨b₀_inv, hb₀_inv⟩ := hB00.exists_right_inv
  have hB00_eq : B 0 0 = ofZMod (B 0 0).re := hB.1.diag_eq_ofZMod 0
  have hB00_inv : B 0 0 * ofZMod b₀_inv = 1 := by
    rw [hB00_eq, ← map_mul, hb₀_inv, map_one]
  let P₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadIntMod D (p ^ ν)) :=
    Matrix.of fun r s ↦
      if r = 0 then (if s = 0 then 1 else -ofZMod b₀_inv * quadConj (B 0 s))
      else if r = s then 1 else 0
  have hP₁_unit : IsUnit P₁ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hupper : P₁.BlockTriangular id := fun r s hsr ↦ by
      have hlt : (s : ℕ) < (r : ℕ) := hsr
      have hr0 : r ≠ 0 := fun hr ↦ by subst hr; exact Nat.not_lt_zero _ hlt
      have hrs : r ≠ s := Fin.ne_of_gt hsr
      simp [P₁, hr0, hrs]
    rw [Matrix.det_of_isUpperTriangular hupper]
    have hdiag1 : ∀ i : Fin (n + 1), P₁ i i = 1 := fun i ↦ by
      by_cases hi : i = 0 <;> simp [P₁, hi]
    simp [hdiag1]
  let P₁u : (Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadIntMod D (p ^ ν)))ˣ := hP₁_unit.unit
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadIntMod D (p ^ ν)) :=
    (P₁u : Matrix _ _ _)ᵀ * B * (P₁u : Matrix _ _ _).map quadConj
  have hBC : HermitianCongruent B C := ⟨P₁u, rfl⟩
  have hC : IsUnimodularHermitianMod C := hBC.isUnimodularHermitianMod_iff.mp hB
  have hP₁_col0 : ∀ r : Fin (n + 1), P₁ r 0 = if r = 0 then 1 else 0 := fun r ↦ by
    by_cases hr : r = 0 <;> simp [P₁, hr]
  have hC00 : C 0 0 = B 0 0 := by
    have hP₁u_eq : (P₁u : Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadIntMod D (p ^ ν))) = P₁ := rfl
    simp only [C, hP₁u_eq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, hP₁_col0]
    simp [sum_ite_eq']
  have hC0s : ∀ s : Fin (n + 1), s ≠ 0 → C 0 s = 0 := fun s hs0 ↦ by
    have hP₁u_eq : (P₁u : Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadIntMod D (p ^ ν))) = P₁ := rfl
    simp only [C, hP₁u_eq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
    have hleft (r : Fin (n + 1)) : (∑ k : Fin (n + 1), P₁ k 0 * B k r) = B 0 r := by
      simp_rw [hP₁_col0]
      simp [sum_ite_eq']
    simp_rw [hleft]
    rw [← sum_erase_add _ _ (mem_univ (0 : Fin (n + 1))),
      ← sum_erase_add _ _ (mem_erase.mpr ⟨hs0, mem_univ s⟩)]
    have hzero : ∑ r ∈ ((univ : Finset (Fin (n + 1))).erase 0).erase s,
        B 0 r * quadConj (P₁ r s) = 0 := by
      refine sum_eq_zero fun r hr ↦ ?_
      have hrs : r ≠ s := (mem_erase.mp hr).1
      have hr0 : r ≠ 0 := (mem_erase.mp (mem_erase.mp hr).2).1
      simp [P₁, hr0, hrs]
    rw [hzero, zero_add]
    have hP0s : P₁ 0 s = -ofZMod b₀_inv * quadConj (B 0 s) := by simp [P₁, hs0]
    have hPss : P₁ s s = 1 := by simp [P₁, hs0]
    rw [hP0s, hPss, map_one, mul_one, map_mul, map_neg, quadConj_ofZMod, quadConj_quadConj,
      neg_mul, mul_neg, ← mul_assoc, hB00_inv, one_mul, add_neg_cancel]
  have hCs0 : ∀ s : Fin (n + 1), s ≠ 0 → C s 0 = 0 := fun s hs0 ↦ by
    have h1 : quadConj (C s 0) = 0 := by rw [← hC.1.1 s 0, hC0s s hs0]
    rw [← quadConj_quadConj (C s 0), h1, map_zero]
  let e := (finSuccSumEquiv n).symm
  let C_sub : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν)) :=
    Matrix.of fun i j ↦ C i.succ j.succ
  have hC_block : C = (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ C 0 0) 0 0 C_sub).submatrix
      e e := by
    ext a b
    · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      · simp [e, finSuccSumEquiv, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]
      · simp [e, finSuccSumEquiv, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
          hC0s j.succ (Fin.succ_ne_zero j)]
      · simp [e, finSuccSumEquiv, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
          hCs0 i.succ (Fin.succ_ne_zero i)]
      · simp [e, finSuccSumEquiv, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, C_sub]
    · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      · simp [e, finSuccSumEquiv, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]
      · simp [e, finSuccSumEquiv, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
          hC0s j.succ (Fin.succ_ne_zero j)]
      · simp [e, finSuccSumEquiv, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
          hCs0 i.succ (Fin.succ_ne_zero i)]
      · simp [e, finSuccSumEquiv, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, C_sub]
  have hC_sub_herm : IsHermitianMod C_sub :=
    (isHermitianMod_iff _).mpr fun i j ↦ hC.1.1 i.succ j.succ
  have hC_det : C.det = C 0 0 * C_sub.det := by
    rw [hC_block, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]
    rfl
  have hC_sub_unit : IsUnit C_sub.det := by
    rw [hC00] at hC_det
    have hdetu : IsUnit (B 0 0 * C_sub.det) := hC_det ▸ hC.2
    exact isUnit_of_mul_isUnit_right hdetu
  have hC_sub_uni : IsUnimodularHermitianMod C_sub := ⟨hC_sub_herm, hC_sub_unit⟩
  obtain ⟨u_sub, hu_sub, P_sub, hP_sub⟩ := ih hC_sub_uni
  obtain ⟨u₀, hu₀⟩ := ZMod.intCast_surjective (B 0 0).re
  have hu₀_cop : IsCoprime u₀ (p : ℤ) := by
    have hunit_u₀ : IsUnit (u₀ : ZMod (p ^ ν)) := by rw [hu₀]; exact hB00
    have hcop_pow : IsCoprime ((p : ℤ) ^ ν) u₀ := by
      simpa using (ZMod.isUnit_intCast_iff_isCoprime u₀ (p ^ ν)).mp hunit_u₀
    exact ((IsCoprime.pow_left_iff (by omega : 0 < ν)).mp hcop_pow).symm
  let u : Fin (n + 1) → ℤ := Fin.cons u₀ u_sub
  have hu : ∀ i, IsCoprime (u i) (p : ℤ) := Fin.cases hu₀_cop hu_sub
  let P_blk : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) (QuadIntMod D (p ^ ν)) :=
    Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (QuadIntMod D (p ^ ν))) 0 0
      (P_sub : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν)))
  have hP_blk_unit : IsUnit P_blk := by
    rw [Matrix.isUnit_fromBlocks_zero₁₂]
    exact ⟨isUnit_one, P_sub.isUnit⟩
  let P₂_mat : Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadIntMod D (p ^ ν)) :=
    P_blk.submatrix e e
  have hP₂_unit : IsUnit P₂_mat := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hP_blk_unit
  let P₂ : (Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadIntMod D (p ^ ν)))ˣ := hP₂_unit.unit
  have hCP₂ : (P₂ : Matrix _ _ _)ᵀ * C * (P₂ : Matrix _ _ _).map quadConj =
      diagHermitianMod D (p ^ ν) u := by
    let M_blk := Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ C 0 0) 0 0 C_sub
    have hC_sub_eq : ((P₂ : Matrix _ _ _)ᵀ * C * (P₂ : Matrix _ _ _).map quadConj) =
        ((P_blkᵀ * M_blk * P_blk.map quadConj).submatrix e e) := by
      have hP₂_eq : (P₂ : Matrix _ _ _) = P_blk.submatrix e e := rfl
      have htr : (P_blk.submatrix e e)ᵀ = P_blkᵀ.submatrix e e := rfl
      have hmp : (P_blk.submatrix e e).map quadConj = (P_blk.map quadConj).submatrix e e := rfl
      rw [hP₂_eq, hC_block, htr, hmp, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rw [hC_sub_eq]
    have hblk_eq : P_blkᵀ * M_blk * P_blk.map quadConj =
        Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ ofZMod (u₀ : ZMod (p ^ ν))) 0 0
          (diagHermitianMod D (p ^ ν) u_sub) := by
      have h00_val : C 0 0 = ofZMod (u₀ : ZMod (p ^ ν)) := by
        rw [hC00, hu₀, ← hB00_eq]
      have h00_blk : (Matrix.of fun _ _ : Fin 1 ↦ C 0 0) =
          (Matrix.of fun _ _ : Fin 1 ↦ ofZMod (u₀ : ZMod (p ^ ν))) := by
        rw [h00_val]
      dsimp only [M_blk]
      rw [h00_blk]
      have hblk1 : P_blkᵀ * Matrix.fromBlocks
            (Matrix.of fun _ _ : Fin 1 ↦ ofZMod (u₀ : ZMod (p ^ ν))) 0 0 C_sub =
          Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ ofZMod (u₀ : ZMod (p ^ ν))) 0 0
            ((P_sub : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν)))ᵀ * C_sub) := by
        simp only [P_blk, Matrix.fromBlocks_transpose, Matrix.transpose_one,
          Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
          Matrix.one_mul, add_zero, zero_add]
      rw [hblk1]
      have hPmap : P_blk.map quadConj =
          Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (QuadIntMod D (p ^ ν))) 0 0
            ((P_sub : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))).map quadConj) := by
        simp only [P_blk, Matrix.fromBlocks_map, map_quadConj_one]
        congr 1 <;> ext i j <;> simp
      rw [hPmap]
      simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
        add_zero, zero_add, hP_sub]
    rw [hblk_eq]
    ext a b
    · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      · simp [e, finSuccSumEquiv, diagHermitianMod_def, u]
      · simp [e, finSuccSumEquiv, diagHermitianMod_def, u, (Fin.succ_ne_zero j).symm]
      · simp [e, finSuccSumEquiv, diagHermitianMod_def, u, Fin.succ_ne_zero i]
      · by_cases hij : i = j
        · subst hij; simp [e, finSuccSumEquiv, diagHermitianMod_def, u]
        · simp [e, finSuccSumEquiv, diagHermitianMod_def, u, hij]
    · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      · simp [e, finSuccSumEquiv, diagHermitianMod_def, u]
      · simp [e, finSuccSumEquiv, diagHermitianMod_def, u, (Fin.succ_ne_zero j).symm]
      · simp [e, finSuccSumEquiv, diagHermitianMod_def, u, Fin.succ_ne_zero i]
      · by_cases hij : i = j
        · subst hij; simp [e, finSuccSumEquiv, diagHermitianMod_def, u]
        · simp [e, finSuccSumEquiv, diagHermitianMod_def, u, hij]
  exact ⟨u, hu, hAB.trans (hBC.trans ⟨P₂, hCP₂⟩)⟩

/-- **Mod-$p^\nu$ orthogonalization of unimodular Hermitian matrices**: for every odd
$D \equiv 3 \pmod 4$, prime $p$, $\nu \ge 1$, and unimodular Hermitian matrix $A$ over
`QuadIntMod D (p ^ ν)`, there exist integers `u : Fin n → ℤ` coprime to `p` such that $A$ is
Hermitian congruent to `diagHermitianMod D (p ^ ν) u`. -/
theorem exists_diag_congruent_of_unimodular {n D p ν : ℕ} [Fact p.Prime] (hν : 1 ≤ ν)
    (hD : D % 4 = 3) {A : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))}
    (hA : IsUnimodularHermitianMod A) :
    ∃ u : Fin n → ℤ, (∀ i, IsCoprime (u i) (p : ℤ)) ∧
      HermitianCongruent A (diagHermitianMod D (p ^ ν) u) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ i.elim0, 1, ?_⟩
    ext i j <;> exact i.elim0
  | succ m ih =>
    exact exists_diag_congruent_succ hν hD (fun hB ↦ ih hB) hA

/-- When `p ∣ D` is an odd prime and $A \sim \mathrm{diag}(u_1, \dots, u_n)$ over
`QuadIntMod D (p ^ ν)` ($\nu \ge 1$), the product Legendre symbol
$\prod_i \left(\frac{u_i}{p}\right)$ equals $\left(\frac{(\det A).\mathrm{re}}{p}\right)$. -/
theorem legendreSym_prod_eq_of_congruent_diag {n D p ν : ℕ} [Fact p.Prime] (hν : 1 ≤ ν)
    (hD : D % 4 = 3) (hpD : p ∣ D)
    {A : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))} (hA : IsUnimodularHermitianMod A)
    {u : Fin n → ℤ} (hcong : HermitianCongruent A (diagHermitianMod D (p ^ ν) u)) :
    (∏ i : Fin n, legendreSym p (u i)) = legendreSym p (A.det.re.val : ℤ) := by
  obtain ⟨P, hP⟩ := hcong
  have hdet := congrArg Matrix.det hP
  rw [det_conjTranspose_mul_self, diagHermitianMod_def, Matrix.det_diagonal] at hdet
  let φ := ramifiedModHom D p ν hν hD hpD
  have hφ := congrArg φ hdet
  rw [map_mul, map_prod] at hφ
  have hφ_ofZ : ∀ r : ZMod (p ^ ν),
      φ (ofZMod r) = ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) r :=
    ramifiedModHom_ofZMod hν hD hpD
  have hφ_det : φ A.det = ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) A.det.re := by
    conv_lhs => rw [hA.1.det_eq_ofZMod]
    exact hφ_ofZ A.det.re
  have hφ_norm : φ (ofZMod (quadNorm (P : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))).det)) =
      (φ (P : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))).det) ^ 2 := by
    rw [← mul_quadConj_eq_ofZMod_quadNorm, map_mul]
    have hconj : φ (quadConj (P : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))).det) =
        φ (P : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))).det := by
      have hp2 : p ≠ 2 := by
        rintro rfl
        have : D % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hpD
        omega
      have h2u : (2 : ZMod p) ≠ 0 := by
        rw [ne_eq, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
        intro h2p; exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2p)
      have h2inv : 2 * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2u
      rw [ramifiedModHom_apply, ramifiedModHom_apply, quadConj_re, quadConj_im, map_add, map_neg]
      linear_combination -(ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
        (P : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))).det.im * h2inv)
    rw [hconj, sq]
  have hφ_diag : (∏ i : Fin n, φ (ofZMod (u i : ZMod (p ^ ν)))) =
      (∏ i : Fin n, (u i : ZMod p)) := by
    refine prod_congr rfl fun i _ ↦ ?_
    rw [hφ_ofZ, map_intCast]
  rw [hφ_det, hφ_norm, hφ_diag] at hφ
  have hP_unit : IsUnit (P : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
  have hφP_ne : φ (P : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))).det ≠ 0 :=
    (hP_unit.map φ).ne_zero
  have hcast_det : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) A.det.re =
      ((A.det.re.val : ℤ) : ZMod p) := by
    rw [← ZMod.natCast_zmod_val A.det.re, map_natCast, ZMod.natCast_val]
    simp
  rw [hcast_det] at hφ
  have hleg_prod : (∏ i : Fin n, legendreSym p (u i)) =
      quadraticChar (ZMod p) (∏ i : Fin n, (u i : ZMod p)) := by
    rw [map_prod]
    exact prod_congr rfl fun i _ ↦ rfl
  have hleg_det : legendreSym p (A.det.re.val : ℤ) =
      quadraticChar (ZMod p) ((A.det.re.val : ℤ) : ZMod p) := rfl
  rw [hleg_prod, hleg_det, ← hφ, map_mul,
    show quadraticChar (ZMod p) (φ (P : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))).det ^ 2) =
      quadraticChar (ZMod p) (φ (P : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))).det) ^ 2 from
      map_pow _ _ 2,
    quadraticChar_sq_one hφP_ne, mul_one]

/-- The ramified local invariant `diagLocalInv p u` agrees with
$\left(\frac{(\det A).\mathrm{re}}{p}\right)$ whenever $A$ is congruent to
`diagHermitianMod D (p ^ ν) u` for $p \mid D$ and $\nu \ge 1$. -/
theorem diagLocalInv_eq_legendreSym_det {n D p ν : ℕ} [Fact p.Prime] (hν : 1 ≤ ν)
    (hD : D % 4 = 3) (hpD : p ∣ D)
    {A : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))} (hA : IsUnimodularHermitianMod A)
    {u : Fin n → ℤ} (hcong : HermitianCongruent A (diagHermitianMod D (p ^ ν) u)) :
    diagLocalInv p u = legendreSym p (A.det.re.val : ℤ) := by
  rw [diagLocalInv_def, legendreSym_prod_eq_of_congruent_diag hν hD hpD hA hcong]

end ModPrimePowOrthogonalization

/-! ### General unimodular Hermitian Gauss sums -/

section GeneralHermitianGauss

/-- **Unimodular Hermitian Gauss sum (trivial case $\alpha = \nu$)**:
$G_{D, A}(p^\nu a', p^\nu) = p^{2 n \nu}$. -/
theorem hermitianGaussSum_of_eq {n D p : ℕ} [Fact p.Prime] (hD : D % 4 = 3) (ν : ℕ)
    {A : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))} (hA : IsUnimodularHermitianMod A)
    (a' : ℤ) :
    hermitianGaussSum A ((p : ℤ) ^ ν * a') = (p : ℂ) ^ (2 * n * ν) := by
  have : NeZero (p ^ ν) := ⟨pow_ne_zero ν (Fact.out : p.Prime).ne_zero⟩
  rcases eq_or_ne ν 0 with rfl | hν0
  · have hcard : Fintype.card (Fin n → QuadIntMod D (p ^ 0)) = 1 := by
      rw [Fintype.card_fun, Fintype.card_fin, QuadIntMod.card, pow_zero]
      norm_num
    rw [hermitianGaussSum_def]
    conv_rhs => rw [mul_zero, pow_zero]
    have h1 : ∀ x : Fin n → QuadIntMod D (p ^ 0),
        (ZMod.stdAddChar
          ((((p : ℤ) ^ 0 * a' : ℤ) : ZMod (p ^ 0)) * hermitianQuadMod A x) : ℂ) = 1 := by
      intro x
      have h0 : (((p : ℤ) ^ 0 * a' : ℤ) : ZMod (p ^ 0)) * hermitianQuadMod A x = 0 := by
        have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        exact Subsingleton.elim _ _
      rw [h0, AddChar.map_zero_eq_one]
    rw [sum_congr rfl fun x _ ↦ h1 x, sum_const, card_univ, hcard, one_smul]
  · obtain ⟨u, _, hcong⟩ := exists_diag_congruent_of_unimodular (Nat.pos_of_ne_zero hν0) hD hA
    rw [hcong.hermitianGaussSum_eq hA.1, hermitianGaussSum_diagHermitianMod,
      diagHermitianGaussSum_of_eq]

/-- **Unimodular Hermitian Gauss sum (unramified case $\alpha < \nu$, $p \nmid D$)**:
$G_{D, A}(p^\alpha a', p^\nu) = p^{n \alpha + n \nu} \left(\frac{-D}{p}\right)^{n (\nu - \alpha)}$.
-/
theorem hermitianGaussSum_of_not_dvd {n D p : ℕ} [Fact p.Prime] (hD : D % 4 = 3)
    (hpD : ¬ p ∣ D) {ν α : ℕ} (hα : α < ν)
    {A : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))} (hA : IsUnimodularHermitianMod A)
    {a' : ℤ} (ha' : IsCoprime a' (p : ℤ)) :
    hermitianGaussSum A ((p : ℤ) ^ α * a') =
      (p : ℂ) ^ (n * α + n * ν) * (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) ^ (n * (ν - α)) := by
  have : NeZero (p ^ ν) := ⟨pow_ne_zero ν (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨u, hu, hcong⟩ := exists_diag_congruent_of_unimodular (by omega : 1 ≤ ν) hD hA
  rw [hcong.hermitianGaussSum_eq hA.1, hermitianGaussSum_diagHermitianMod,
    diagHermitianGaussSum_of_not_dvd hD hpD hu hα ha']

/-- **Unimodular Hermitian Gauss sum (ramified case $\alpha < \nu$, $p \mid D$)**:
$G_{D, A}(p^\alpha a', p^\nu) = \varepsilon_p^n \left(\frac{(\det A).\mathrm{re}}{p}\right)
  p^{n \alpha + n \nu} (\sqrt{p})^n \left(\frac{a'}{p}\right)^n
  \left(\frac{D / p}{p}\right)^{n (\nu - \alpha - 1)}$. -/
theorem hermitianGaussSum_of_dvd {n D p : ℕ} [Fact p.Prime] (hD_sf : Squarefree D)
    (hD : D % 4 = 3) (hpD : p ∣ D) {ν α : ℕ} (hα : α < ν)
    {A : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))} (hA : IsUnimodularHermitianMod A)
    {a' : ℤ} (ha' : IsCoprime a' (p : ℤ)) :
    hermitianGaussSum A ((p : ℤ) ^ α * a') =
      oddGaussEpsilon p ^ n * (legendreSym p (A.det.re.val : ℤ) : ℂ) *
        (p : ℂ) ^ (n * α + n * ν) * (Real.sqrt p : ℂ) ^ n * (legendreSym p a' : ℂ) ^ n *
        (legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ (n * (ν - α - 1)) := by
  have : NeZero (p ^ ν) := ⟨pow_ne_zero ν (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨u, hu, hcong⟩ := exists_diag_congruent_of_unimodular (by omega : 1 ≤ ν) hD hA
  rw [hcong.hermitianGaussSum_eq hA.1, hermitianGaussSum_diagHermitianMod,
    diagHermitianGaussSum_of_dvd hD_sf hD hpD hu hα ha',
    diagLocalInv_eq_legendreSym_det (by omega) hD hpD hA hcong]

end GeneralHermitianGauss

/-! ### Prime-power congruence classification of unimodular Hermitian matrices -/

section CongruenceClassification

private lemma isUnit_intCast_prime_pow_of_isCoprime {p ν : ℕ} {u : ℤ} (hν : 1 ≤ ν)
    (hu : IsCoprime u (p : ℤ)) : IsUnit (u : ZMod (p ^ ν)) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, Nat.cast_pow]
  exact (IsCoprime.pow_left_iff (by omega : 0 < ν)).mpr hu.symm

private lemma intCast_zmod_prime_ne_zero_of_isCoprime {p : ℕ} [Fact p.Prime] {u : ℤ}
    (hu : IsCoprime u (p : ℤ)) : (u : ZMod p) ≠ 0 := by
  have hunit : IsUnit (u : ZMod (p ^ 1)) :=
    isUnit_intCast_prime_pow_of_isCoprime (by omega) hu
  rw [pow_one] at hunit
  exact hunit.ne_zero

private lemma exists_unit_sq_eq_of_legendreSym_eq {p ν : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hν : 1 ≤ ν) {u v : ℤ} (hu : IsCoprime u (p : ℤ)) (hv : IsCoprime v (p : ℤ))
    (hleg : legendreSym p u = legendreSym p v) :
    ∃ t : (ZMod (p ^ ν))ˣ, (t : ZMod (p ^ ν)) ^ 2 * (u : ZMod (p ^ ν)) = (v : ZMod (p ^ ν)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
  have hu_pow : IsUnit (u : ZMod (p ^ (k + 1))) :=
    isUnit_intCast_prime_pow_of_isCoprime (by omega) hu
  have hv_pow : IsUnit (v : ZMod (p ^ (k + 1))) :=
    isUnit_intCast_prime_pow_of_isCoprime (by omega) hv
  have hu_p : (u : ZMod p) ≠ 0 := intCast_zmod_prime_ne_zero_of_isCoprime hu
  have hv_p : (v : ZMod p) ≠ 0 := intCast_zmod_prime_ne_zero_of_isCoprime hv
  have hqc : quadraticChar (ZMod p) ((v : ZMod p) * (u : ZMod p)⁻¹) = 1 := by
    have hsq1 : quadraticChar (ZMod p) (u : ZMod p) ^ 2 = 1 := quadraticChar_sq_one hu_p
    have hqu_ne : quadraticChar (ZMod p) (u : ZMod p) ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hsq1; exact zero_ne_one hsq1
    apply mul_right_cancel₀ hqu_ne
    rw [← map_mul, mul_assoc, inv_mul_cancel₀ hu_p, mul_one, one_mul]
    exact hleg.symm
  have hsq_p : IsSquare ((v : ZMod p) * (u : ZMod p)⁻¹) :=
    (quadraticChar_one_iff_isSquare (mul_ne_zero hv_p (inv_ne_zero hu_p))).mp hqc
  obtain ⟨s₀, hs₀⟩ := hsq_p
  have hs₀_ne : s₀ ≠ 0 := by
    rintro rfl; simp [mul_ne_zero hv_p (inv_ne_zero hu_p)] at hs₀
  have hs₁_unit : IsUnit (s₀.val : ZMod (p ^ (k + 1))) := by
    apply zmod_isUnit_of_castHom_prime_ne_zero (by omega)
    rw [map_natCast, ZMod.natCast_zmod_val]
    exact hs₀_ne
  let w : (ZMod (p ^ (k + 1)))ˣ := hv_pow.unit * hu_pow.unit⁻¹ * (hs₁_unit.unit ^ 2)⁻¹
  have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p k.succ_ne_zero
  have hw1 : ZMod.unitsMap hdvd w = 1 := by
    ext
    simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul,
      Units.val_one, w]
    have hinv_u : ZMod.castHom hdvd (ZMod p) ((hu_pow.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : _) =
        (u : ZMod p)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      have hu_cast : ZMod.castHom hdvd (ZMod p) (hu_pow.unit : ZMod (p ^ (k + 1))) =
          (u : ZMod p) := by
        change ZMod.castHom hdvd (ZMod p) (u : _) = _
        exact map_intCast _ u
      rw [← hu_cast, ← map_mul, Units.mul_inv, map_one]
    have hinv_s : ZMod.castHom hdvd (ZMod p)
        (((hs₁_unit.unit ^ 2)⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : _) = (s₀ ^ 2)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      have hs_cast : ZMod.castHom hdvd (ZMod p) (hs₁_unit.unit : ZMod (p ^ (k + 1))) = s₀ := by
        change ZMod.castHom hdvd (ZMod p) (s₀.val : ZMod (p ^ (k + 1))) = s₀
        rw [map_natCast, ZMod.natCast_zmod_val]
      calc s₀ ^ 2 * ZMod.castHom hdvd (ZMod p) ↑(hs₁_unit.unit ^ 2)⁻¹
          = (ZMod.castHom hdvd (ZMod p) (hs₁_unit.unit : _)) ^ 2 *
              ZMod.castHom hdvd (ZMod p) ↑(hs₁_unit.unit ^ 2)⁻¹ := by rw [hs_cast]
        _ = ZMod.castHom hdvd (ZMod p)
              ((hs₁_unit.unit : ZMod (p ^ (k + 1))) ^ 2 * ↑(hs₁_unit.unit ^ 2)⁻¹) := by
              rw [← map_pow, ← map_mul]
        _ = 1 := by rw [← Units.val_pow_eq_pow_val, Units.mul_inv, map_one]
    rw [map_mul, map_mul, show ZMod.castHom hdvd (ZMod p) (hv_pow.unit : _) = (v : ZMod p) by
        change ZMod.castHom hdvd (ZMod p) (v : _) = _; exact map_intCast _ v,
      hinv_u, hinv_s, sq, ← hs₀, mul_inv_cancel₀ (mul_ne_zero hv_p (inv_ne_zero hu_p))]
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_unitsMap_eq_one hp hp2 hw1
  refine ⟨r * hs₁_unit.unit, ?_⟩
  have hr_val : (w : ZMod (p ^ (k + 1))) = (r : ZMod (p ^ (k + 1))) ^ 2 := by
    simpa [sq] using congrArg Units.val hr
  calc ((r * hs₁_unit.unit : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) ^ 2 * u
      = (r : ZMod (p ^ (k + 1))) ^ 2 * (hs₁_unit.unit : ZMod (p ^ (k + 1))) ^ 2 * u := by
          rw [Units.val_mul, mul_pow]
    _ = (v : ZMod (p ^ (k + 1))) * (↑hu_pow.unit⁻¹ : ZMod (p ^ (k + 1))) *
          (↑(hs₁_unit.unit ^ 2)⁻¹ : ZMod (p ^ (k + 1))) *
          (hs₁_unit.unit : ZMod (p ^ (k + 1))) ^ 2 * u := by
          rw [← hr_val]; rfl
    _ = v := by
          have h1 : (↑(hs₁_unit.unit ^ 2)⁻¹ : ZMod (p ^ (k + 1))) *
              (hs₁_unit.unit : ZMod (p ^ (k + 1))) ^ 2 = 1 := by
            rw [← Units.val_pow_eq_pow_val]; exact Units.inv_mul _
          have h2 : (↑hu_pow.unit⁻¹ : ZMod (p ^ (k + 1))) * (u : ZMod (p ^ (k + 1))) = 1 :=
            Units.inv_mul hu_pow.unit
          linear_combination (v : ZMod (p ^ (k + 1))) * (u : ZMod (p ^ (k + 1))) *
              (↑hu_pow.unit⁻¹ : ZMod (p ^ (k + 1))) * h1 + (v : ZMod (p ^ (k + 1))) * h2

private lemma exists_unit_quadNorm_eq_of_not_dvd {D p ν : ℕ} [Fact p.Prime] (hν : 1 ≤ ν)
    (hD : D % 4 = 3) (hpD : ¬ p ∣ D) {u : ℤ} (hu : IsCoprime u (p : ℤ)) :
    ∃ z : (QuadIntMod D (p ^ ν))ˣ,
      quadNorm (z : QuadIntMod D (p ^ ν)) = (u : ZMod (p ^ ν)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
  have hu_unit : IsUnit (u : ZMod (p ^ (k + 1))) :=
    isUnit_intCast_prime_pow_of_isCoprime (by omega) hu
  suffices hrep : ∃ z : QuadIntMod D (p ^ (k + 1)), quadNorm z = (u : ZMod (p ^ (k + 1))) by
    obtain ⟨z, hz⟩ := hrep
    have hz_unit : IsUnit z := by
      refine isUnit_of_mul_isUnit_left (y := quadConj z) ?_
      rw [mul_quadConj_eq_ofZMod_quadNorm, hz]
      exact hu_unit.map ofZMod
    exact ⟨hz_unit.unit, hz⟩
  rcases eq_or_ne p 2 with rfl | hp2
  · let c : ZMod (2 ^ (k + 1)) := (((1 + (D : ℤ)) / 4 : ℤ) : ZMod (2 ^ (k + 1)))
    obtain ⟨b', hb'⟩ | ⟨b', hb'⟩ := ZMod.eq_two_mul_or_eq_two_mul_add_one (u : ZMod (2 ^ (k + 1)))
    · exfalso
      exact ZMod.not_isUnit_two_mul b' (hb' ▸ hu_unit)
    · obtain ⟨s, hs⟩ := (ZMod.two_mul_sq_add_bijective (c := c) isUnit_one).2 b'
      refine ⟨⟨1, 2 * s⟩, ?_⟩
      rw [quadNorm_def]
      dsimp only
      change 1 ^ 2 + 1 * (2 * s) + c * (2 * s) ^ 2 = (u : ZMod (2 ^ (k + 1)))
      rw [hb']
      linear_combination 2 * hs
  · have hd : (D : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff D p).not.mpr hpD
    have hf : (Polynomial.X ^ 2 : Polynomial (ZMod p)).degree = 2 := Polynomial.degree_X_pow 2
    have hg : (Polynomial.C (D : ZMod p) *
        (Polynomial.X ^ 2 - Polynomial.C ((D : ZMod p)⁻¹ * (u : ZMod p)))).degree = 2 := by
      rw [Polynomial.degree_C_mul hd,
        Polynomial.degree_X_pow_sub_C two_pos ((D : ZMod p)⁻¹ * (u : ZMod p))]
      rfl
    have hodd : Fintype.card (ZMod p) % 2 = 1 := by
      rw [ZMod.card]; exact hp.eq_two_or_odd.resolve_left hp2
    obtain ⟨a₀, b₀, hab⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C] at hab
    let x₀ : ZMod p := a₀ - b₀
    let y₀ : ZMod p := 2 * b₀
    have hnorm_p : x₀ ^ 2 + x₀ * y₀ + (((1 + (D : ℤ)) / 4 : ℤ) : ZMod p) * y₀ ^ 2 =
        (u : ZMod p) := by
      have h4D : 4 * (((1 + (D : ℤ)) / 4 : ℤ) : ZMod p) = 1 + (D : ZMod p) := by
        have hk : (((4 * ((1 + (D : ℤ)) / 4) : ℤ)) : ZMod p) = ((1 + (D : ℤ) : ℤ) : ZMod p) :=
          congrArg Int.cast (by omega)
        simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_one, Int.cast_natCast]
          using hk
      dsimp only [x₀, y₀]
      linear_combination hab + b₀ ^ 2 * h4D + (u : ZMod p) * mul_inv_cancel₀ hd
    let z₁ : QuadIntMod D (p ^ (k + 1)) := ⟨x₀.val, y₀.val⟩
    have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p k.succ_ne_zero
    have hz₁_mod : ZMod.castHom hdvd (ZMod p) (quadNorm z₁) = (u : ZMod p) := by
      rw [quadNorm_def, map_add, map_add, map_pow, map_mul, map_mul, map_pow, map_intCast]
      change (ZMod.castHom hdvd (ZMod p) (x₀.val : ZMod (p ^ (k + 1)))) ^ 2 +
        ZMod.castHom hdvd (ZMod p) (x₀.val : ZMod (p ^ (k + 1))) *
          ZMod.castHom hdvd (ZMod p) (y₀.val : ZMod (p ^ (k + 1))) +
        (((1 + (D : ℤ)) / 4 : ℤ) : ZMod p) *
          (ZMod.castHom hdvd (ZMod p) (y₀.val : ZMod (p ^ (k + 1)))) ^ 2 = (u : ZMod p)
      simpa only [map_natCast, ZMod.natCast_zmod_val] using hnorm_p
    have hu_p : (u : ZMod p) ≠ 0 := intCast_zmod_prime_ne_zero_of_isCoprime hu
    have hnorm_unit : IsUnit (quadNorm z₁) :=
      zmod_isUnit_of_castHom_prime_ne_zero (by omega) _ (by rw [hz₁_mod]; exact hu_p)
    let w : (ZMod (p ^ (k + 1)))ˣ := hu_unit.unit * hnorm_unit.unit⁻¹
    have hw1 : ZMod.unitsMap hdvd w = 1 := by
      ext
      simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul,
        Units.val_one, w]
      have hinv : ZMod.castHom hdvd (ZMod p) ((hnorm_unit.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : _) =
          (u : ZMod p)⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        rw [← hz₁_mod, ← map_mul,
          show quadNorm z₁ * (↑hnorm_unit.unit⁻¹ : ZMod (p ^ (k + 1))) = 1 from
            Units.mul_inv hnorm_unit.unit, map_one]
      rw [map_mul, show ZMod.castHom hdvd (ZMod p) (hu_unit.unit : _) = (u : ZMod p) from
        map_intCast _ u, hinv, mul_inv_cancel₀ hu_p]
    obtain ⟨t, ht⟩ := ZMod.isSquare_of_unitsMap_eq_one hp hp2 hw1
    refine ⟨ofZMod (t : ZMod (p ^ (k + 1))) * z₁, ?_⟩
    rw [quadNorm_mul, quadNorm_ofZMod]
    have ht_val : (w : ZMod (p ^ (k + 1))) = (t : ZMod (p ^ (k + 1))) ^ 2 := by
      simpa [sq] using congrArg Units.val ht
    have hmul : (↑hnorm_unit.unit⁻¹ : ZMod (p ^ (k + 1))) * quadNorm z₁ = 1 :=
      Units.inv_mul hnorm_unit.unit
    calc (t : ZMod (p ^ (k + 1))) ^ 2 * quadNorm z₁
        = (u : ZMod (p ^ (k + 1))) * (↑hnorm_unit.unit⁻¹ : ZMod (p ^ (k + 1))) * quadNorm z₁ := by
            rw [← ht_val]; rfl
      _ = (u : ZMod (p ^ (k + 1))) := by linear_combination (u : ZMod (p ^ (k + 1))) * hmul

/-- **Unramified prime-power congruence to the identity**: when $p \nmid D$ (including $p = 2$)
and $\nu \ge 1$, every unimodular Hermitian matrix over `QuadIntMod D (p ^ ν)` is Hermitian
congruent to the identity matrix `diagHermitianMod D (p ^ ν) (fun _ ↦ 1)`. -/
theorem exists_congruent_one_of_unimodular_not_dvd {n D p ν : ℕ} [Fact p.Prime] (hν : 1 ≤ ν)
    (hD : D % 4 = 3) (hpD : ¬ p ∣ D)
    {A : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))} (hA : IsUnimodularHermitianMod A) :
    HermitianCongruent A (diagHermitianMod D (p ^ ν) (fun _ ↦ 1)) := by
  obtain ⟨u, hu, hcong⟩ := exists_diag_congruent_of_unimodular hν hD hA
  choose z hz using fun i ↦ exists_unit_quadNorm_eq_of_not_dvd hν hD hpD (hu i)
  let P_mat : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν)) :=
    Matrix.diagonal fun i ↦ ((z i)⁻¹ : (QuadIntMod D (p ^ ν))ˣ)
  have hP_unit : IsUnit P_mat := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
      fun i _ ↦ ((z i)⁻¹).isUnit
  refine hcong.trans ⟨hP_unit.unit, ?_⟩
  have hPu : (hP_unit.unit : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))) = P_mat := rfl
  have hPconj : P_mat.map quadConj = Matrix.diagonal fun i ↦
      quadConj (((z i)⁻¹ : (QuadIntMod D (p ^ ν))ˣ) : QuadIntMod D (p ^ ν)) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [P_mat, hij]
  rw [hPu, diagHermitianMod_def, diagHermitianMod_def,
    show P_matᵀ = P_mat from Matrix.diagonal_transpose _, hPconj, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  let zi : QuadIntMod D (p ^ ν) := (z i : QuadIntMod D (p ^ ν))
  let zi_inv : QuadIntMod D (p ^ ν) := (((z i)⁻¹ : (QuadIntMod D (p ^ ν))ˣ) : QuadIntMod D (p ^ ν))
  have hz_inv : zi_inv * zi = 1 := Units.inv_mul (z i)
  have hcz_inv : quadConj zi_inv * quadConj zi = 1 := by rw [← map_mul, hz_inv, map_one]
  have hznorm : zi * quadConj zi = ofZMod (u i : ZMod (p ^ ν)) := by
    dsimp only [zi]; rw [mul_quadConj_eq_ofZMod_quadNorm, hz i]
  have hmul : zi_inv * ofZMod (u i : ZMod (p ^ ν)) * quadConj zi_inv = 1 :=
    calc zi_inv * ofZMod (u i : ZMod (p ^ ν)) * quadConj zi_inv
        = (zi_inv * zi) * (quadConj zi_inv * quadConj zi) := by rw [← hznorm]; ring
      _ = 1 := by rw [hz_inv, hcz_inv, mul_one]
  rw [Int.cast_one, map_one]
  exact hmul

/-- **Unramified prime-power classification**: when $p \nmid D$ (including $p = 2$) and $\nu \ge 1$,
any two unimodular Hermitian matrices of rank $n$ over `QuadIntMod D (p ^ ν)` are Hermitian
congruent. -/
theorem exists_congruent_of_unimodular_not_dvd {n D p ν : ℕ} [Fact p.Prime] (hν : 1 ≤ ν)
    (hD : D % 4 = 3) (hpD : ¬ p ∣ D)
    {A B : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))}
    (hA : IsUnimodularHermitianMod A) (hB : IsUnimodularHermitianMod B) :
    HermitianCongruent A B :=
  (exists_congruent_one_of_unimodular_not_dvd hν hD hpD hA).trans
    (exists_congruent_one_of_unimodular_not_dvd hν hD hpD hB).symm

private lemma exists_weighted_sq_add_sq_eq_one {p ν : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hν : 1 ≤ ν) {a b : ℤ} (ha : IsCoprime a (p : ℤ)) (hb : IsCoprime b (p : ℤ)) :
    ∃ x y : ZMod (p ^ ν),
      (a : ZMod (p ^ ν)) * x ^ 2 + (b : ZMod (p ^ ν)) * y ^ 2 = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
  have ha_p : (a : ZMod p) ≠ 0 := intCast_zmod_prime_ne_zero_of_isCoprime ha
  have hb_p : (b : ZMod p) ≠ 0 := intCast_zmod_prime_ne_zero_of_isCoprime hb
  have hf : (Polynomial.C (a : ZMod p) * Polynomial.X ^ 2).degree = 2 := by
    rw [Polynomial.degree_C_mul ha_p, Polynomial.degree_X_pow 2]; rfl
  have hg : (Polynomial.C (b : ZMod p) *
      (Polynomial.X ^ 2 - Polynomial.C ((b : ZMod p)⁻¹))).degree = 2 := by
    rw [Polynomial.degree_C_mul hb_p, Polynomial.degree_X_pow_sub_C two_pos]; rfl
  have hodd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]; exact hp.eq_two_or_odd.resolve_left hp2
  obtain ⟨x₀, y₀, hxy₀⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub] at hxy₀
  have hmod_p : (a : ZMod p) * x₀ ^ 2 + (b : ZMod p) * y₀ ^ 2 = 1 := by
    linear_combination hxy₀ + mul_inv_cancel₀ hb_p
  let s : ZMod (p ^ (k + 1)) :=
    (a : ZMod (p ^ (k + 1))) * (x₀.val : ZMod (p ^ (k + 1))) ^ 2 +
      (b : ZMod (p ^ (k + 1))) * (y₀.val : ZMod (p ^ (k + 1))) ^ 2
  have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p k.succ_ne_zero
  have hs_mod : ZMod.castHom hdvd (ZMod p) s = 1 := by
    dsimp only [s]
    simpa only [map_add, map_mul, map_pow, map_intCast, map_natCast, ZMod.natCast_zmod_val]
      using hmod_p
  have hs_unit : IsUnit s :=
    zmod_isUnit_of_castHom_prime_ne_zero (by omega) s (by rw [hs_mod]; exact one_ne_zero)
  have hs_map : ZMod.unitsMap hdvd hs_unit.unit = 1 := by
    ext
    simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one]
    exact hs_mod
  have hinv_mod : ZMod.unitsMap hdvd (hs_unit.unit⁻¹) = 1 := by
    rw [map_inv, hs_map, inv_one]
  obtain ⟨t, ht⟩ := ZMod.isSquare_of_unitsMap_eq_one hp hp2 hinv_mod
  have ht_val : (↑hs_unit.unit⁻¹ : ZMod (p ^ (k + 1))) = (t : ZMod (p ^ (k + 1))) ^ 2 := by
    simpa [sq] using congrArg Units.val ht
  refine ⟨(t : ZMod (p ^ (k + 1))) * x₀.val, (t : ZMod (p ^ (k + 1))) * y₀.val, ?_⟩
  have hmul : (t : ZMod (p ^ (k + 1))) ^ 2 * s = 1 := by
    rw [← ht_val]; exact Units.inv_mul hs_unit.unit
  dsimp only [s] at hmul
  linear_combination hmul

private lemma diag_two_congruent_mul_one {D p ν : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hν : 1 ≤ ν)
    {a b : ℤ} (ha : IsCoprime a (p : ℤ)) (hb : IsCoprime b (p : ℤ)) :
    HermitianCongruent (diagHermitianMod D (p ^ ν) ![a, b])
      (diagHermitianMod D (p ^ ν) ![a * b, 1]) := by
  obtain ⟨x, y, hxy⟩ := exists_weighted_sq_add_sq_eq_one hp2 hν ha hb
  let φ : ZMod (p ^ ν) →+* QuadIntMod D (p ^ ν) := ofZMod
  let P_mat : Matrix (Fin 2) (Fin 2) (QuadIntMod D (p ^ ν)) :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => φ (-(b : ZMod (p ^ ν)) * y)
      | 0, 1 => φ x
      | 1, 0 => φ ((a : ZMod (p ^ ν)) * x)
      | 1, 1 => φ y
  have hdet : P_mat.det = -1 := by
    rw [Matrix.det_fin_two]
    dsimp only [P_mat, Matrix.of_apply]
    rw [← φ.map_mul, ← φ.map_mul, ← φ.map_sub, ← φ.map_one, ← φ.map_neg]
    congr 1
    linear_combination -hxy
  have hP_unit : IsUnit P_mat := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact isUnit_one.neg
  refine ⟨hP_unit.unit, ?_⟩
  have hPu : (hP_unit.unit : Matrix (Fin 2) (Fin 2) (QuadIntMod D (p ^ ν))) = P_mat := rfl
  have hPconj : P_mat.map quadConj = P_mat := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [P_mat, φ]
  rw [hPu, hPconj]
  have hv0 : ∀ u₀ u₁ : ℤ, ![u₀, u₁] 0 = u₀ := fun _ _ ↦ rfl
  have hv1 : ∀ u₀ u₁ : ℤ, ![u₀, u₁] 1 = u₁ := fun _ _ ↦ rfl
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
      diagHermitianMod_def, Matrix.diagonal_apply, P_mat, Matrix.of_apply, ite_true,
      show ¬((0 : Fin 2) = 1) by decide, show ¬((1 : Fin 2) = 0) by decide, ite_false,
      mul_zero, add_zero, zero_add, hv0, hv1, Int.cast_mul, φ]
    rw [← ofZMod.map_mul, ← ofZMod.map_mul, ← ofZMod.map_mul, ← ofZMod.map_mul, ← ofZMod.map_add]
    congr 1
    linear_combination (a : ZMod (p ^ ν)) * (b : ZMod (p ^ ν)) * hxy
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
      diagHermitianMod_def, Matrix.diagonal_apply, P_mat, Matrix.of_apply, ite_true,
      show ¬((0 : Fin 2) = 1) by decide, show ¬((1 : Fin 2) = 0) by decide, ite_false,
      mul_zero, add_zero, zero_add, hv0, hv1, φ]
    rw [← ofZMod.map_mul, ← ofZMod.map_mul, ← ofZMod.map_mul, ← ofZMod.map_mul, ← ofZMod.map_add,
      ← ofZMod.map_zero]
    congr 1; ring
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
      diagHermitianMod_def, Matrix.diagonal_apply, P_mat, Matrix.of_apply, ite_true,
      show ¬((0 : Fin 2) = 1) by decide, show ¬((1 : Fin 2) = 0) by decide, ite_false,
      mul_zero, add_zero, zero_add, hv0, hv1, φ]
    rw [← ofZMod.map_mul, ← ofZMod.map_mul, ← ofZMod.map_mul, ← ofZMod.map_mul, ← ofZMod.map_add,
      ← ofZMod.map_zero]
    congr 1; ring
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
      diagHermitianMod_def, Matrix.diagonal_apply, P_mat, Matrix.of_apply, ite_true,
      show ¬((0 : Fin 2) = 1) by decide, show ¬((1 : Fin 2) = 0) by decide, ite_false,
      mul_zero, add_zero, zero_add, hv0, hv1, Int.cast_one, φ]
    rw [← ofZMod.map_mul, ← ofZMod.map_mul, ← ofZMod.map_mul, ← ofZMod.map_mul, ← ofZMod.map_add]
    congr 1
    linear_combination hxy

private lemma diag_congruent_canonical_prod {n D p ν : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hν : 1 ≤ ν) {u : Fin n → ℤ} (hu : ∀ i, IsCoprime (u i) (p : ℤ)) :
    HermitianCongruent (diagHermitianMod D (p ^ ν) u)
      (diagHermitianMod D (p ^ ν)
        (fun i : Fin n ↦ if (i : ℕ) = 0 then ∏ j : Fin n, u j else 1)) := by
  induction n with
  | zero =>
    refine ⟨1, ?_⟩; refine Matrix.ext fun i _ ↦ i.elim0
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · refine ⟨1, ?_⟩
      refine Matrix.ext fun i j ↦ ?_
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [diagHermitianMod_def]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      let u_tail : Fin (k + 1) → ℤ := fun j ↦ u j.succ
      have hu_tail : ∀ j, IsCoprime (u_tail j) (p : ℤ) := fun j ↦ hu j.succ
      obtain ⟨P_ih, hP_ih⟩ := ih hu_tail
      let e₁ : Fin (k + 2) ≃ Fin 1 ⊕ Fin (k + 1) := (finSuccSumEquiv (k + 1)).symm
      let Q_blk : Matrix (Fin 1 ⊕ Fin (k + 1)) (Fin 1 ⊕ Fin (k + 1)) (QuadIntMod D (p ^ ν)) :=
        Matrix.fromBlocks 1 0 0 (P_ih : Matrix (Fin (k + 1)) (Fin (k + 1)) _)
      have hQ_blk_u : IsUnit Q_blk := by
        rw [Matrix.isUnit_fromBlocks_zero₁₂]; exact ⟨isUnit_one, P_ih.isUnit⟩
      have hQ_u : IsUnit (Q_blk.submatrix e₁ e₁) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
        exact (Matrix.isUnit_iff_isUnit_det _).mp hQ_blk_u
      let w : Fin (k + 2) → ℤ :=
        Fin.cons (u 0) (fun i : Fin (k + 1) ↦ if (i : ℕ) = 0 then ∏ j, u_tail j else 1)
      have hstep1 : HermitianCongruent (diagHermitianMod D (p ^ ν) u)
          (diagHermitianMod D (p ^ ν) w) := by
        refine ⟨hQ_u.unit, ?_⟩
        have hu_blk : diagHermitianMod D (p ^ ν) u =
            (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ ofZMod (u 0 : ZMod (p ^ ν))) 0 0
              (diagHermitianMod D (p ^ ν) u_tail)).submatrix e₁ e₁ := by
          refine Matrix.ext fun a b ↦ ?_
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
          · simp [e₁, finSuccSumEquiv, diagHermitianMod_def]
          · simp [e₁, finSuccSumEquiv, diagHermitianMod_def, (Fin.succ_ne_zero j).symm]
          · simp [e₁, finSuccSumEquiv, diagHermitianMod_def, Fin.succ_ne_zero i]
          · by_cases hij : i = j
            · subst hij; simp [e₁, finSuccSumEquiv, diagHermitianMod_def, u_tail]
            · simp [e₁, finSuccSumEquiv, diagHermitianMod_def, hij]
        have hQ_coe : (hQ_u.unit : Matrix _ _ _) = Q_blk.submatrix e₁ e₁ := rfl
        have htr : (Q_blk.submatrix e₁ e₁)ᵀ = Q_blkᵀ.submatrix e₁ e₁ := rfl
        have hmp : (Q_blk.submatrix e₁ e₁).map quadConj =
            (Q_blk.map quadConj).submatrix e₁ e₁ := rfl
        rw [hQ_coe, hu_blk, htr, hmp, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
        have hQmap : Q_blk.map quadConj = Matrix.fromBlocks 1 0 0
            ((P_ih : Matrix _ _ _).map quadConj) := by
          simp only [Q_blk, Matrix.fromBlocks_map, map_quadConj_one]
          congr 1 <;> refine Matrix.ext fun i j ↦ ?_ <;> simp
        have hQblk : Q_blkᵀ * Matrix.fromBlocks
              (Matrix.of fun _ _ : Fin 1 ↦ ofZMod (u 0 : ZMod (p ^ ν))) 0 0
              (diagHermitianMod D (p ^ ν) u_tail) * Q_blk.map quadConj =
            Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ ofZMod (u 0 : ZMod (p ^ ν))) 0 0
              (diagHermitianMod D (p ^ ν)
                (fun i : Fin (k + 1) ↦ if (i : ℕ) = 0 then ∏ j, u_tail j else 1)) := by
          rw [hQmap]
          simp only [Q_blk, Matrix.fromBlocks_transpose, Matrix.transpose_one,
            Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
            Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, hP_ih]
        rw [hQblk]
        refine Matrix.ext fun a b ↦ ?_
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
        · simp [e₁, finSuccSumEquiv, diagHermitianMod_def, w]
        · simp [e₁, finSuccSumEquiv, diagHermitianMod_def, (Fin.succ_ne_zero j).symm]
        · simp [e₁, finSuccSumEquiv, diagHermitianMod_def, Fin.succ_ne_zero i]
        · by_cases hij : i = j
          · subst hij
            have he₁ : e₁ i.succ = Sum.inr i := by simp [e₁, finSuccSumEquiv]
            rw [Matrix.submatrix_apply, he₁, Matrix.fromBlocks_apply₂₂]
            rcases eq_or_ne i 0 with rfl | hi0
            · simp [diagHermitianMod_def, w]
            · simp [diagHermitianMod_def, w, hi0]
          · simp [e₁, finSuccSumEquiv, diagHermitianMod_def, hij]
      let prod_tail : ℤ := ∏ j : Fin (k + 1), u_tail j
      obtain ⟨P₂, hP₂⟩ := diag_two_congruent_mul_one (D := D) (a := u 0) (b := prod_tail)
        hp2 hν (hu 0) (IsCoprime.prod_left fun j _ ↦ hu_tail j)
      let e₂ : Fin (k + 2) ≃ Fin 2 ⊕ Fin k :=
        (finCongr (by omega : k + 2 = 2 + k)).trans finSumFinEquiv.symm
      let R_blk : Matrix (Fin 2 ⊕ Fin k) (Fin 2 ⊕ Fin k) (QuadIntMod D (p ^ ν)) :=
        Matrix.fromBlocks (P₂ : Matrix (Fin 2) (Fin 2) _) 0 0 1
      have hR_blk_u : IsUnit R_blk := by
        rw [Matrix.isUnit_fromBlocks_zero₁₂]; exact ⟨P₂.isUnit, isUnit_one⟩
      have hR_u : IsUnit (R_blk.submatrix e₂ e₂) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
        exact (Matrix.isUnit_iff_isUnit_det _).mp hR_blk_u
      refine hstep1.trans ⟨hR_u.unit, ?_⟩
      have hw_blk : diagHermitianMod D (p ^ ν) w =
          (Matrix.fromBlocks (diagHermitianMod D (p ^ ν) ![u 0, prod_tail]) 0 0
            (diagHermitianMod D (p ^ ν) (fun _ : Fin k ↦ 1))).submatrix e₂ e₂ := by
        refine Matrix.ext fun a b ↦ ?_
        rcases e₂.symm.surjective a with ⟨s₁ | s₁, rfl⟩ <;>
          rcases e₂.symm.surjective b with ⟨s₂ | s₂, rfl⟩ <;>
          simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
        · fin_cases s₁ <;> fin_cases s₂
          · have h0 : e₂.symm (Sum.inl 0) = 0 := by ext; simp [e₂, finSumFinEquiv]
            simp [h0, diagHermitianMod_def, w]
          · have h0 : e₂.symm (Sum.inl 0) = 0 := by ext; simp [e₂, finSumFinEquiv]
            have h1 : e₂.symm (Sum.inl 1) = 1 := by ext; simp [e₂, finSumFinEquiv]
            simp [h0, h1, diagHermitianMod_def]
          · have h0 : e₂.symm (Sum.inl 0) = 0 := by ext; simp [e₂, finSumFinEquiv]
            have h1 : e₂.symm (Sum.inl 1) = 1 := by ext; simp [e₂, finSumFinEquiv]
            simp [h0, h1, diagHermitianMod_def]
          · have h1 : e₂.symm (Sum.inl 1) = 1 := by ext; simp [e₂, finSumFinEquiv]
            simp [h1, diagHermitianMod_def, w, prod_tail]
        · have hne : e₂.symm (Sum.inl s₁) ≠ e₂.symm (Sum.inr s₂) := fun h ↦ by
            simpa using e₂.symm.injective h
          simp [diagHermitianMod_def, hne]
        · have hne : e₂.symm (Sum.inr s₁) ≠ e₂.symm (Sum.inl s₂) := fun h ↦ by
            simpa using e₂.symm.injective h
          simp [diagHermitianMod_def, hne]
        · by_cases hs : s₁ = s₂
          · subst hs
            have hsr : e₂.symm (Sum.inr s₁) = s₁.succ.succ := by ext; simp [e₂, finSumFinEquiv]
            simp [hsr, diagHermitianMod_def, w]
          · have hne : e₂.symm (Sum.inr s₁) ≠ e₂.symm (Sum.inr s₂) := fun h ↦
              hs (Sum.inr_injective (e₂.symm.injective h))
            simp [diagHermitianMod_def, hne, hs]
      have hR_coe : (hR_u.unit : Matrix _ _ _) = R_blk.submatrix e₂ e₂ := rfl
      have htr : (R_blk.submatrix e₂ e₂)ᵀ = R_blkᵀ.submatrix e₂ e₂ := rfl
      have hmp : (R_blk.submatrix e₂ e₂).map quadConj =
          (R_blk.map quadConj).submatrix e₂ e₂ := rfl
      rw [hR_coe, hw_blk, htr, hmp, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      have hRmap : R_blk.map quadConj =
          Matrix.fromBlocks ((P₂ : Matrix _ _ _).map quadConj) 0 0 1 := by
        simp only [R_blk, Matrix.fromBlocks_map, map_quadConj_one]
        congr 1 <;> refine Matrix.ext fun i j ↦ ?_ <;> simp
      have hRblk : R_blkᵀ * Matrix.fromBlocks (diagHermitianMod D (p ^ ν) ![u 0, prod_tail])
            0 0 (diagHermitianMod D (p ^ ν) (fun _ : Fin k ↦ 1)) * R_blk.map quadConj =
          Matrix.fromBlocks (diagHermitianMod D (p ^ ν) ![u 0 * prod_tail, 1]) 0 0
            (diagHermitianMod D (p ^ ν) (fun _ : Fin k ↦ 1)) := by
        rw [hRmap]
        simp only [R_blk, Matrix.fromBlocks_transpose, Matrix.transpose_one,
          Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
          Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, hP₂]
      rw [hRblk]
      have hprod_u : u 0 * prod_tail = ∏ j : Fin (k + 2), u j := (Fin.prod_univ_succ u).symm
      refine Matrix.ext fun a b ↦ ?_
      rcases e₂.symm.surjective a with ⟨s₁ | s₁, rfl⟩ <;>
        rcases e₂.symm.surjective b with ⟨s₂ | s₂, rfl⟩ <;>
        simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
      · fin_cases s₁ <;> fin_cases s₂
        · have h0 : e₂.symm (Sum.inl 0) = 0 := by ext; simp [e₂, finSumFinEquiv]
          simp [h0, diagHermitianMod_def, hprod_u]
        · have h0 : e₂.symm (Sum.inl 0) = 0 := by ext; simp [e₂, finSumFinEquiv]
          have h1 : e₂.symm (Sum.inl 1) = 1 := by ext; simp [e₂, finSumFinEquiv]
          simp [h0, h1, diagHermitianMod_def]
        · have h0 : e₂.symm (Sum.inl 0) = 0 := by ext; simp [e₂, finSumFinEquiv]
          have h1 : e₂.symm (Sum.inl 1) = 1 := by ext; simp [e₂, finSumFinEquiv]
          simp [h0, h1, diagHermitianMod_def]
        · have h1 : e₂.symm (Sum.inl 1) = 1 := by ext; simp [e₂, finSumFinEquiv]
          simp [h1, diagHermitianMod_def]
      · have hne : e₂.symm (Sum.inl s₁) ≠ e₂.symm (Sum.inr s₂) := fun h ↦ by
          simpa using e₂.symm.injective h
        simp [diagHermitianMod_def, hne]
      · have hne : e₂.symm (Sum.inr s₁) ≠ e₂.symm (Sum.inl s₂) := fun h ↦ by
          simpa using e₂.symm.injective h
        simp [diagHermitianMod_def, hne]
      · by_cases hs : s₁ = s₂
        · subst hs
          have hsr : e₂.symm (Sum.inr s₁) = s₁.succ.succ := by ext; simp [e₂, finSumFinEquiv]
          simp [hsr, diagHermitianMod_def]
        · have hne : e₂.symm (Sum.inr s₁) ≠ e₂.symm (Sum.inr s₂) := fun h ↦
            hs (Sum.inr_injective (e₂.symm.injective h))
          simp [diagHermitianMod_def, hne, hs]

/-- **Ramified prime-power classification**: when $p \mid D$ and $\nu \ge 1$, two unimodular
Hermitian matrices $A, B$ of rank $n$ over `QuadIntMod D (p ^ ν)` are Hermitian congruent if and
only if their determinant Legendre symbols $\left(\frac{(\det A).\mathrm{re}}{p}\right)$ and
$\left(\frac{(\det B).\mathrm{re}}{p}\right)$ coincide. -/
theorem exists_congruent_of_unimodular_dvd {n D p ν : ℕ} [Fact p.Prime] (hν : 1 ≤ ν)
    (hD : D % 4 = 3) (hpD : p ∣ D)
    {A B : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))}
    (hA : IsUnimodularHermitianMod A) (hB : IsUnimodularHermitianMod B) :
    HermitianCongruent A B ↔
      legendreSym p (A.det.re.val : ℤ) = legendreSym p (B.det.re.val : ℤ) := by
  constructor
  · intro hAB
    obtain ⟨u, _, hBu⟩ := exists_diag_congruent_of_unimodular hν hD hB
    rw [← diagLocalInv_eq_legendreSym_det hν hD hpD hA (hAB.trans hBu),
      ← diagLocalInv_eq_legendreSym_det hν hD hpD hB hBu]
  · intro hleg
    have hp2 : p ≠ 2 := by
      rintro rfl; have := Nat.dvd_iff_mod_eq_zero.mp hpD; omega
    obtain ⟨u, hu, hAu⟩ := exists_diag_congruent_of_unimodular hν hD hA
    obtain ⟨v, hv, hBv⟩ := exists_diag_congruent_of_unimodular hν hD hB
    have hleg_mul : ∀ f : Fin n → ℤ,
        legendreSym p (∏ j : Fin n, f j) = ∏ j : Fin n, legendreSym p (f j) := by
      intro f; change quadraticChar (ZMod p) _ = _; rw [Int.cast_prod, map_prod]; rfl
    have hprod_leg : legendreSym p (∏ j : Fin n, u j) = legendreSym p (∏ j : Fin n, v j) := by
      rw [hleg_mul, hleg_mul,
        legendreSym_prod_eq_of_congruent_diag hν hD hpD hA hAu,
        legendreSym_prod_eq_of_congruent_diag hν hD hpD hB hBv, hleg]
    obtain ⟨t, ht⟩ := exists_unit_sq_eq_of_legendreSym_eq hp2 hν
      (IsCoprime.prod_left fun i _ ↦ hu i) (IsCoprime.prod_left fun i _ ↦ hv i) hprod_leg
    let P_mat : Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν)) :=
      Matrix.diagonal fun i : Fin n ↦
        if (i : ℕ) = 0 then ofZMod (t : ZMod (p ^ ν)) else 1
    have hP_unit : IsUnit P_mat := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
      refine Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun i _ ↦ ?_
      split_ifs
      · exact t.isUnit.map ofZMod
      · exact isUnit_one
    have hmid : HermitianCongruent
        (diagHermitianMod D (p ^ ν)
          (fun i : Fin n ↦ if (i : ℕ) = 0 then ∏ j : Fin n, u j else 1))
        (diagHermitianMod D (p ^ ν)
          (fun i : Fin n ↦ if (i : ℕ) = 0 then ∏ j : Fin n, v j else 1)) := by
      refine ⟨hP_unit.unit, ?_⟩
      have hPu : (hP_unit.unit : Matrix _ _ _) = P_mat := rfl
      have hPconj : P_mat.map quadConj = P_mat := by
        refine Matrix.ext fun i j ↦ ?_
        by_cases hij : i = j
        · subst hij; simp [P_mat]; split_ifs <;> simp
        · simp [P_mat, hij]
      rw [hPu, hPconj, diagHermitianMod_def, diagHermitianMod_def,
        show P_matᵀ = P_mat from Matrix.diagonal_transpose _,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i
      split_ifs with hi
      · rw [← map_mul, ← map_mul,
          show (t : ZMod (p ^ ν)) * ((∏ j : Fin n, u j : ℤ) : ZMod (p ^ ν)) * (t : ZMod (p ^ ν)) =
            (t : ZMod (p ^ ν)) ^ 2 * ((∏ j : Fin n, u j : ℤ) : ZMod (p ^ ν)) by ring, ht]
      · simp
    exact hAu.trans ((diag_congruent_canonical_prod hp2 hν hu).trans
      (hmid.trans ((diag_congruent_canonical_prod hp2 hν hv).symm.trans hBv.symm)))

end CongruenceClassification

/-! ### General unimodular Hermitian local Euler factor evaluations -/

section GeneralLocalEuler

/-- Canonical diagonal vector `((det A).re, 1, ..., 1)` associated with an integral Hermitian
matrix `A : Matrix (Fin n) (Fin n) (QuadIntMod D 0)`. -/
def unimodularDiagVec {n D : ℕ} (A : Matrix (Fin n) (Fin n) (QuadIntMod D 0)) : Fin n → ℤ :=
  fun i ↦ if (i : ℕ) = 0 then ZMod.castHom (dvd_zero 0) ℤ A.det.re else 1

/-- Every entry of `unimodularDiagVec A` is `±1` (hence a unit in `ℤ`) when `A` is
unimodular Hermitian over `QuadIntMod D 0`. -/
theorem isUnit_unimodularDiagVec {n D : ℕ} {A : Matrix (Fin n) (Fin n) (QuadIntMod D 0)}
    (hA : IsUnimodularHermitianMod A) (i : Fin n) :
    IsUnit (unimodularDiagVec A i) := by
  dsimp only [unimodularDiagVec]
  split_ifs
  · obtain ⟨w, hw⟩ := hA.2.exists_right_inv
    rw [hA.1.det_eq_ofZMod] at hw
    have hre := congrArg QuadIntMod.re hw
    simp only [QuadIntMod.mul_re, ofZMod_re, ofZMod_im, QuadIntMod.one_re] at hre
    have hdet_u : IsUnit A.det.re := IsUnit.of_mul_eq_one w.re (by linear_combination hre)
    exact hdet_u.map (ZMod.castHom (dvd_zero 0) ℤ)
  · exact isUnit_one

private lemma isCoprime_of_isUnit_int {a b : ℤ} (ha : IsUnit a) : IsCoprime a b := by
  obtain ⟨u, rfl⟩ := ha
  exact ⟨(↑u⁻¹ : ℤ), 0, by simp⟩

/-- For `1 ≤ n`, `diagLocalInv p (unimodularDiagVec A)` equals
`legendreSym p (ZMod.castHom (dvd_zero 0) ℤ A.det.re)`. -/
theorem diagLocalInv_unimodularDiagVec {n D p : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) (QuadIntMod D 0)) :
    diagLocalInv p (unimodularDiagVec A) =
      legendreSym p (ZMod.castHom (dvd_zero 0) ℤ A.det.re) := by
  rw [diagLocalInv_def]
  let i0 : Fin n := ⟨0, hn⟩
  rw [prod_eq_single i0]
  · simp [unimodularDiagVec, i0]
  · intro j _ hj
    have hne : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [unimodularDiagVec, hne]
  · intro hnot; exact absurd (mem_univ i0) hnot

/-- Levelwise family evaluation: any unimodular mod-$p^\nu$ family `A` whose ramified determinant
Legendre symbol agrees with `diagLocalInv p u` has `hermitianLocalEulerSeriesFamily A m s =
localEulerSeries D u m p s`. -/
theorem hermitianLocalEulerSeriesFamily_eq_localEulerSeries {n D p : ℕ} [Fact p.Prime]
    (hD : D % 4 = 3)
    {A : ∀ ν : ℕ, Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))}
    (hA : ∀ ν, 1 ≤ ν → IsUnimodularHermitianMod (A ν))
    {u : Fin n → ℤ} (hu : ∀ i, IsCoprime (u i) (p : ℤ))
    (hram : p ∣ D → ∀ ν, 1 ≤ ν → legendreSym p ((A ν).det.re.val : ℤ) = diagLocalInv p u)
    (m : ℤ) (s : ℂ) :
    hermitianLocalEulerSeriesFamily A m s = localEulerSeries D u m p s := by
  rw [← hermitianLocalEulerSeriesFamily_diagHermitianMod u m s]
  refine hermitianLocalEulerSeriesFamily_congr (fun ν hν ↦ (hA ν hν).1) (fun ν hν ↦ ?_) m s
  have hu_uni : IsUnimodularHermitianMod (diagHermitianMod D (p ^ ν) u) := by
    refine ⟨isHermitianMod_diagHermitianMod D (p ^ ν) u, ?_⟩
    rw [diagHermitianMod_def, Matrix.det_diagonal]
    exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun i _ ↦
      (isUnit_intCast_prime_pow_of_isCoprime hν (hu i)).map ofZMod
  by_cases hpD : p ∣ D
  · rw [exists_congruent_of_unimodular_dvd hν hD hpD (hA ν hν) hu_uni, hram hpD ν hν,
      diagLocalInv_eq_legendreSym_det hν hD hpD hu_uni (HermitianCongruent.refl _)]
  · exact exists_congruent_of_unimodular_not_dvd hν hD hpD (hA ν hν) hu_uni

/-- Every integral unimodular Hermitian matrix `A` over `QuadIntMod D 0` has the same local Euler
series at `p` as `unimodularDiagVec A`. -/
theorem hermitianLocalEulerSeries_eq_unimodularDiagVec {n D p : ℕ} [Fact p.Prime] (hD : D % 4 = 3)
    {A : Matrix (Fin n) (Fin n) (QuadIntMod D 0)} (hA : IsUnimodularHermitianMod A)
    (m : ℤ) (s : ℂ) :
    hermitianLocalEulerSeries A m p s = localEulerSeries D (unimodularDiagVec A) m p s := by
  refine hermitianLocalEulerSeriesFamily_eq_localEulerSeries hD
    (fun ν _ ↦ by
      rw [QuadIntMod.modHom_eq_castHom]
      exact hA.map_castHom _)
    (fun i ↦ isCoprime_of_isUnit_int (isUnit_unimodularDiagVec hA i)) (fun _ ν hν ↦ ?_) m s
  rcases eq_or_ne n 0 with rfl | hn0
  · have h1 : (A.map (QuadIntMod.modHom D (p ^ ν))).det = 1 := Matrix.det_isEmpty
    rw [h1, QuadIntMod.one_re, diagLocalInv_def, Fintype.prod_empty]
    have : Fact (1 < p ^ ν) :=
      ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega : ν ≠ 0)⟩
    rw [ZMod.val_one, Nat.cast_one, legendreSym.at_one]
  · rw [diagLocalInv_unimodularDiagVec (Nat.pos_of_ne_zero hn0) A]
    have hmap_det : (A.map (QuadIntMod.modHom D (p ^ ν))).det =
        QuadIntMod.modHom D (p ^ ν) A.det :=
      (RingHom.map_det (QuadIntMod.modHom D (p ^ ν)) A).symm
    rw [hmap_det]
    have hre : (QuadIntMod.modHom D (p ^ ν) A.det).re =
        ZMod.castHom (dvd_zero (p ^ ν)) (ZMod (p ^ ν)) A.det.re := rfl
    rw [hre]
    obtain ⟨d, hd⟩ := ZMod.intCast_surjective A.det.re
    have hd_eq : ZMod.castHom (dvd_zero 0) ℤ A.det.re = d := by
      rw [← hd, map_intCast, Int.cast_id]
    have hd_mod : ZMod.castHom (dvd_zero (p ^ ν)) (ZMod (p ^ ν)) A.det.re = (d : ZMod (p ^ ν)) := by
      rw [← hd, map_intCast]
    rw [hd_eq, hd_mod]
    have hcast : ((((d : ZMod (p ^ ν)).val : ℕ) : ℤ) : ZMod p) = (d : ZMod p) := by
      have hdvd : p ∣ p ^ ν := dvd_pow_self p (by omega)
      calc ((((d : ZMod (p ^ ν)).val : ℕ) : ℤ) : ZMod p)
          = ZMod.castHom hdvd (ZMod p) (((d : ZMod (p ^ ν)).val : ℕ) : ZMod (p ^ ν)) := by
              rw [Int.cast_natCast, map_natCast]
        _ = ZMod.castHom hdvd (ZMod p) (d : ZMod (p ^ ν)) := by
              rw [ZMod.natCast_zmod_val]
        _ = (d : ZMod p) := map_intCast _ d
    change quadraticChar (ZMod p) _ = quadraticChar (ZMod p) _
    rw [hcast]

/-- **Even-rank general unimodular local Euler factor**: for even `n`, squarefree `D` with
`D % 4 = 3`, integral unimodular Hermitian `A` over `QuadIntMod D 0`, `m ≠ 0`, and
`(2 * n - 1 : ℝ) < s.re`, `hermitianLocalEulerSeries A m p s` equals
`localEulerFactorEven D (unimodularDiagVec A) m p s`. -/
theorem hermitianLocalEulerSeries_eq_localEulerFactorEven {n D p : ℕ} (hn : Even n)
    [Fact p.Prime] (hD_sf : Squarefree D) (hD : D % 4 = 3)
    {A : Matrix (Fin n) (Fin n) (QuadIntMod D 0)} (hA : IsUnimodularHermitianMod A)
    {m : ℤ} (hm : m ≠ 0) {s : ℂ} (hs : (2 * (n : ℝ) - 1) < s.re) :
    hermitianLocalEulerSeries A m p s =
      localEulerFactorEven D (unimodularDiagVec A) m p s := by
  rw [hermitianLocalEulerSeries_eq_unimodularDiagVec hD hA m s]
  exact localEulerSeries_eq_localEulerFactorEven hn hD_sf hD
    (fun i ↦ isCoprime_of_isUnit_int (isUnit_unimodularDiagVec hA i)) hm hs

/-- **Odd-rank general unimodular local Euler factor**: for odd `n`, squarefree `D` with
`D % 4 = 3`, integral unimodular Hermitian `A` over `QuadIntMod D 0`, `m ≠ 0`, and
`(2 * n - 1 : ℝ) < s.re`, `hermitianLocalEulerSeries A m p s` equals
`localEulerFactorOdd D (unimodularDiagVec A) m p s`. -/
theorem hermitianLocalEulerSeries_eq_localEulerFactorOdd {n D p : ℕ} (hn : Odd n)
    [Fact p.Prime] (hD_sf : Squarefree D) (hD : D % 4 = 3)
    {A : Matrix (Fin n) (Fin n) (QuadIntMod D 0)} (hA : IsUnimodularHermitianMod A)
    {m : ℤ} (hm : m ≠ 0) {s : ℂ} (hs : (2 * (n : ℝ) - 1) < s.re) :
    hermitianLocalEulerSeries A m p s =
      localEulerFactorOdd D (unimodularDiagVec A) m p s := by
  rw [hermitianLocalEulerSeries_eq_unimodularDiagVec hD hA m s]
  exact localEulerSeries_eq_localEulerFactorOdd hn hD_sf hD
    (fun i ↦ isCoprime_of_isUnit_int (isUnit_unimodularDiagVec hA i)) hm hs

end GeneralLocalEuler

/-! ### Concrete positive witnesses -/

section ConcreteWitnesses

/-- Off-diagonal hyperbolic Hermitian matrix `[[0, 1], [1, 0]]` over `QuadIntMod 3 c`, whose
diagonal entries are both `0` (testing the $p = 2$ off-diagonal trace pivot). -/
def hyperbolicHermitianMod (c : ℕ) : Matrix (Fin 2) (Fin 2) (QuadIntMod 3 c) :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- `hyperbolicHermitianMod c` is unimodular Hermitian for every modulus `c`. -/
theorem isUnimodularHermitianMod_hyperbolic (c : ℕ) :
    IsUnimodularHermitianMod (hyperbolicHermitianMod c) := by
  refine ⟨(isHermitianMod_iff _).mpr fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [hyperbolicHermitianMod]
  · rw [Matrix.det_fin_two]
    simp [hyperbolicHermitianMod]

/-- Concrete witness at $D = 3, p = 2, \nu = 2$: the off-diagonal hyperbolic matrix over
`QuadIntMod 3 (2 ^ 2)` is Hermitian congruent to the identity matrix, and its Gauss sum at `a = 1`
evaluates to $2^{0 + 4} \left(\frac{-3}{2}\right)^4 = 16$. -/
theorem hyperbolicHermitianMod_witness_two_sq :
    HermitianCongruent (hyperbolicHermitianMod (2 ^ 2))
        (diagHermitianMod 3 (2 ^ 2) (fun _ ↦ 1)) ∧
      hermitianGaussSum (hyperbolicHermitianMod (2 ^ 2)) 1 = 16 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨exists_congruent_one_of_unimodular_not_dvd (p := 2) (ν := 2) (by omega) (by omega)
    (by omega) (isUnimodularHermitianMod_hyperbolic (2 ^ 2)), ?_⟩
  have h := hermitianGaussSum_of_not_dvd (D := 3) (p := 2) (ν := 2) (α := 0) (a' := 1)
    (by omega) (by omega) (by omega) (isUnimodularHermitianMod_hyperbolic (2 ^ 2))
    isCoprime_one_left
  have hχ : TauCeti.kroneckerSym (-((3 : ℕ) : ℤ)) (2 : ℕ) = -1 := by
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl, TauCeti.kroneckerSym_two_right,
      ZMod.χ₈_int_eq_if_mod_eight]
    norm_num
  rw [hχ] at h
  norm_num at h
  simpa using h

end ConcreteWitnesses

end UnitaryShimura
