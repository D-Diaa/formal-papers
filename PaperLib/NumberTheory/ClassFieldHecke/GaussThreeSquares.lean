module

public import PaperLib.NumberTheory.ClassFieldHecke.HurwitzPrimeShell
public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree

import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.OverorderPicard
import TauCeti.Algebra.QuadraticAlgebra.AlgEquiv
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Global.Orders.Maximal
import TauCeti.NumberTheory.QuadraticOrder.Field

/-!
# Class-Number Divisibility for Three-Squares Counts via Venkov Action

This module establishes `card_primitiveReducedForms_dvd_r3`: for every positive `n = s * r ^ 2`
with `s` squarefree and negative fundamental discriminant `-D₀` satisfying `5 ≤ D₀`, the class
number `#(primitiveReducedForms D₀)` divides `r3 n`, proved via Venkov's free action of the Picard
group `Pic(O_{-D})` on `HurwitzQuaternion.normShell 1`-orbits of primitive pure imaginary
quaternions of norm `m`, together with `OverorderPicard.card_pic_dvd_of_le`.
-/

public section

open scoped Quaternion nonZeroDivisors Finset NumberField
open HurwitzQuaternion

namespace TauCeti.GaussThreeSquares

/-! ### Venkov's Free Picard Action and `h(-D₀) ∣ r3 n` -/

private lemma normSq_eq_one_of_mem {u : HurwitzQuaternion} (hu : u ∈ normShell 1) :
    u.normSq = 1 := by simpa using mem_normShell_iff.mp hu

private lemma toRatQuaternion_ne_zero_of_unit {u : HurwitzQuaternion} (hu : u ∈ normShell 1) :
    toRatQuaternion u ≠ 0 := by
  intro h0
  have hu' : u = 0 := toRatQuaternion_injective (h0.trans (map_zero _).symm)
  have h1 := normSq_eq_one_of_mem hu; simp [hu'] at h1

private lemma toRatQuaternion_star_eq_inv {u : HurwitzQuaternion} (hu : u ∈ normShell 1) :
    toRatQuaternion (star u) = (toRatQuaternion u)⁻¹ := by
  have hu0 := toRatQuaternion_ne_zero_of_unit hu
  apply mul_right_cancel₀ hu0
  rw [← map_mul, star_mul_self, normSq_eq_one_of_mem hu, Int.cast_one, map_one,
    inv_mul_cancel₀ hu0]

private lemma gcd3_dvd (x y z : ℤ) :
    (Int.gcd x (Int.gcd y z) : ℤ) ∣ x ∧
      (Int.gcd x (Int.gcd y z) : ℤ) ∣ y ∧
      (Int.gcd x (Int.gcd y z) : ℤ) ∣ z :=
  ⟨Int.gcd_dvd_left _ _,
    dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _),
    dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)⟩

private def ordDiscr (m : ℕ) : ℕ := if m % 4 = 3 then m else 4 * m

private lemma ordDiscr_mod_four (m : ℕ) :
    (-(ordDiscr m : ℤ)) % 4 = 0 ∨ (-(ordDiscr m : ℤ)) % 4 = 1 := by
  dsimp [ordDiscr]; split_ifs with h <;> omega

private lemma ordDiscr_pos {m : ℕ} (hm : 0 < m) : 0 < ordDiscr m := by
  dsimp [ordDiscr]; split_ifs <;> omega

private instance neZero_ordDiscr (m : ℕ) [NeZero m] : NeZero (ordDiscr m) :=
  ⟨(ordDiscr_pos (NeZero.pos m)).ne'⟩

private def scaleFactor (m : ℕ) : ℚ := if m % 4 = 3 then 1 else 2

private lemma scaleFactor_ne_zero (m : ℕ) : scaleFactor m ≠ 0 := by
  dsimp [scaleFactor]; split_ifs <;> norm_num

private lemma scaleFactor_sq_mul (m : ℕ) :
    scaleFactor m ^ 2 * (m : ℚ) = (ordDiscr m : ℚ) := by
  dsimp [scaleFactor, ordDiscr]; split_ifs <;> push_cast <;> ring

private abbrev QuadField (m : ℕ) := QuadraticAlgebra ℚ ((-(ordDiscr m : ℤ) : ℤ) : ℚ) 0

private noncomputable def quadOrder (m : ℕ) [NeZero m] :
    TauCeti.GlobalNumberFields.NumberFieldOrder (QuadField m) :=
  TauCeti.QuadraticOrder.numberFieldOrder (-(ordDiscr m : ℤ)) (ordDiscr_mod_four m)

private lemma quadOrder_toSubalgebra (m : ℕ) [NeZero m] :
    (quadOrder m).toSubalgebra =
      TauCeti.QuadraticOrder.toSubalgebra (-(ordDiscr m : ℤ)) (ordDiscr_mod_four m) :=
  TauCeti.QuadraticOrder.numberFieldOrder_toSubalgebra _ _

private lemma re_zsmul_one_add_zsmul_gen (m : ℕ) (a b : ℤ) :
    (a • (1 : QuadField m) + b • TauCeti.QuadraticOrder.generator (-(ordDiscr m : ℤ))).re =
      (a : ℚ) - (b : ℚ) * (ordDiscr m : ℚ) / 2 := by
  simp only [QuadraticAlgebra.re_add, zsmul_eq_mul, mul_one, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
    TauCeti.QuadraticOrder.generator_re, TauCeti.QuadraticOrder.generator_im]
  push_cast; ring

private lemma im_zsmul_one_add_zsmul_gen (m : ℕ) (a b : ℤ) :
    (a • (1 : QuadField m) + b • TauCeti.QuadraticOrder.generator (-(ordDiscr m : ℤ))).im =
      (b : ℚ) / 2 := by
  simp only [QuadraticAlgebra.im_add, zsmul_eq_mul, mul_one, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
    TauCeti.QuadraticOrder.generator_re, TauCeti.QuadraticOrder.generator_im]
  push_cast; ring

private noncomputable def embedQuat (m : ℕ) (t : ℤ × ℤ × ℤ)
    (ht : t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (m : ℤ)) : QuadField m →ₐ[ℚ] ℍ[ℚ] where
  toFun z := ⟨z.re, scaleFactor m * z.im * t.1, scaleFactor m * z.im * t.2.1,
    scaleFactor m * z.im * t.2.2⟩
  map_one' := by
    ext <;> simp [show (1 : QuadField m).re = 1 from rfl, show (1 : QuadField m).im = 0 from rfl]
  map_mul' x y := by
    have htQ : (t.1 : ℚ) ^ 2 + (t.2.1 : ℚ) ^ 2 + (t.2.2 : ℚ) ^ 2 = (m : ℚ) := by exact_mod_cast ht
    have hsf := scaleFactor_sq_mul m
    ext <;> simp
    · linear_combination scaleFactor m ^ 2 * x.im * y.im * htQ + x.im * y.im * hsf
    · ring
    · ring
    · ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring
  commutes' r := by ext <;> simp

@[simp] private lemma embedQuat_re (m : ℕ) (t : ℤ × ℤ × ℤ) (ht) (z : QuadField m) :
    (embedQuat m t ht z).re = z.re := rfl

@[simp] private lemma embedQuat_imI (m : ℕ) (t : ℤ × ℤ × ℤ) (ht) (z : QuadField m) :
    (embedQuat m t ht z).imI = scaleFactor m * z.im * t.1 := rfl

@[simp] private lemma embedQuat_imJ (m : ℕ) (t : ℤ × ℤ × ℤ) (ht) (z : QuadField m) :
    (embedQuat m t ht z).imJ = scaleFactor m * z.im * t.2.1 := rfl

@[simp] private lemma embedQuat_imK (m : ℕ) (t : ℤ × ℤ × ℤ) (ht) (z : QuadField m) :
    (embedQuat m t ht z).imK = scaleFactor m * z.im * t.2.2 := rfl

private lemma embedQuat_injective {m : ℕ} (hm : 0 < m) {t : ℤ × ℤ × ℤ}
    (ht : t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (m : ℤ)) :
    Function.Injective (embedQuat m t ht) := by
  intro x y h
  have hre := congrArg QuaternionAlgebra.re h
  have hi := congrArg QuaternionAlgebra.imI h
  have hj := congrArg QuaternionAlgebra.imJ h
  have hk := congrArg QuaternionAlgebra.imK h
  simp only [embedQuat_re, embedQuat_imI, embedQuat_imJ, embedQuat_imK] at hre hi hj hk
  have htQ : (t.1 : ℚ) ^ 2 + (t.2.1 : ℚ) ^ 2 + (t.2.2 : ℚ) ^ 2 = (m : ℚ) := by exact_mod_cast ht
  have hprod : scaleFactor m * (x.im - y.im) * (m : ℚ) = 0 := by
    linear_combination (t.1 : ℚ) * hi + (t.2.1 : ℚ) * hj + (t.2.2 : ℚ) * hk -
      scaleFactor m * (x.im - y.im) * htQ
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have him : x.im = y.im := sub_eq_zero.mp <|
    (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hmQ)).resolve_left (scaleFactor_ne_zero m)
  exact QuadraticAlgebra.ext hre him

private lemma mem_range_toRatQuaternion_iff (q : ℍ[ℚ]) :
    (∃ h : HurwitzQuaternion, toRatQuaternion h = q) ↔
      ∃ a b c d : ℤ, 2 * q.re = a ∧ 2 * q.imI = b ∧ 2 * q.imJ = c ∧ 2 * q.imK = d ∧
        a % 2 = d % 2 ∧ b % 2 = d % 2 ∧ c % 2 = d % 2 := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨2 * h.a + h.d, 2 * h.b + h.d, 2 * h.c + h.d, h.d, ?_, ?_, ?_, ?_,
      by omega, by omega, by omega⟩ <;>
    · simp only [re_toRatQuaternion, imI_toRatQuaternion, imJ_toRatQuaternion,
        imK_toRatQuaternion]; push_cast; ring
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, h1, h2, h3⟩
    refine ⟨⟨(a - d) / 2, (b - d) / 2, (c - d) / 2, d⟩, ?_⟩
    have hda : 2 * ((a - d) / 2) = a - d := by omega
    have hdb : 2 * ((b - d) / 2) = b - d := by omega
    have hdc : 2 * ((c - d) / 2) = c - d := by omega
    have hdaQ : (2 : ℚ) * (((a - d) / 2 : ℤ) : ℚ) = (a : ℚ) - (d : ℚ) := by exact_mod_cast hda
    have hdbQ : (2 : ℚ) * (((b - d) / 2 : ℤ) : ℚ) = (b : ℚ) - (d : ℚ) := by exact_mod_cast hdb
    have hdcQ : (2 : ℚ) * (((c - d) / 2 : ℤ) : ℚ) = (c : ℚ) - (d : ℚ) := by exact_mod_cast hdc
    ext <;> simp only [re_toRatQuaternion, imI_toRatQuaternion, imJ_toRatQuaternion,
      imK_toRatQuaternion] <;> linarith

private lemma exists_bezout_three {x y z : ℤ} (h : Int.gcd x (Int.gcd y z) = 1) :
    ∃ p₁ p₂ p₃ : ℤ, p₁ * x + p₂ * y + p₃ * z = 1 := by
  have h1 := Int.gcd_eq_gcd_ab x (Int.gcd y z)
  have h2 := Int.gcd_eq_gcd_ab y z
  rw [h] at h1
  refine ⟨Int.gcdA x (Int.gcd y z),
    Int.gcdB x (Int.gcd y z) * Int.gcdA y z,
    Int.gcdB x (Int.gcd y z) * Int.gcdB y z, ?_⟩
  linear_combination -h1 - Int.gcdB x (Int.gcd y z) * h2

private lemma embedQuat_mem_hurwitz_iff {m : ℕ} [NeZero m] (_hm : 0 < m) {t : ℤ × ℤ × ℤ}
    (ht : t ∈ primThreeSquareFinset m) (z : QuadField m) :
    (∃ q : HurwitzQuaternion,
      toRatQuaternion q = embedQuat m t (mem_primThreeSquareFinset.mp ht).1 z) ↔
      z ∈ (quadOrder m).toSubalgebra := by
  have hsq := (mem_primThreeSquareFinset.mp ht).1
  have hgcd := (mem_primThreeSquareFinset.mp ht).2
  rw [quadOrder_toSubalgebra, mem_range_toRatQuaternion_iff,
    TauCeti.QuadraticOrder.mem_toSubalgebra_iff]
  simp only [embedQuat_re, embedQuat_imI, embedQuat_imJ, embedQuat_imK]
  by_cases hm3 : m % 4 = 3
  · have hsf : scaleFactor m = 1 := by simp [scaleFactor, hm3]
    have hD : ordDiscr m = m := by simp [ordDiscr, hm3]
    have hodd_of_sq : ∀ x : ℤ, x ^ 2 % 4 = 1 → x % 2 = 1 := fun x hx ↦ by
      by_contra h
      obtain ⟨k, hk⟩ : 2 ∣ x := Int.dvd_iff_emod_eq_zero.mpr (by omega)
      rw [hk] at hx; ring_nf at hx; omega
    have hodd : t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2 % 2 = 1 := by
      have h1 := Int.sq_emod_four t.1
      have h2 := Int.sq_emod_four t.2.1
      have h3 := Int.sq_emod_four t.2.2
      have hmod : (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2) % 4 = 3 := by omega
      exact ⟨hodd_of_sq _ (by omega), hodd_of_sq _ (by omega), hodd_of_sq _ (by omega)⟩
    have hm2 : (m : ℤ) % 2 = 1 := by omega
    constructor
    · rintro ⟨a, b, c, d, ha, hb, hc, hd, h1, _, _⟩
      obtain ⟨p₁, p₂, p₃, hp⟩ := exists_bezout_three hgcd
      have hpQ : (p₁ : ℚ) * t.1 + (p₂ : ℚ) * t.2.1 + (p₃ : ℚ) * t.2.2 = 1 := by exact_mod_cast hp
      set n : ℤ := p₁ * b + p₂ * c + p₃ * d
      have h2im : 2 * z.im = (n : ℚ) := by
        simp only [hsf, one_mul] at hb hc hd
        push_cast [n]
        linear_combination (p₁ : ℚ) * hb + (p₂ : ℚ) * hc + (p₃ : ℚ) * hd - 2 * z.im * hpQ
      have hd_eq : d = n * t.2.2 := by
        apply Int.cast_injective (α := ℚ)
        simp only [hsf, one_mul] at hd; push_cast; linear_combination -hd + (t.2.2 : ℚ) * h2im
      have hpar : a % 2 = n % 2 := by
        rw [h1, hd_eq, Int.mul_emod, hodd.2.2]; omega
      have hsum : (a + n * (m : ℤ)) % 2 = 0 := by
        rw [Int.add_emod, Int.mul_emod, hm2, hpar]; omega
      set u : ℤ := (a + n * (m : ℤ)) / 2
      have hu2 : 2 * u = a + n * (m : ℤ) := by omega
      have huQ : (2 : ℚ) * (u : ℚ) = (a : ℚ) + (n : ℚ) * (m : ℚ) := by exact_mod_cast hu2
      have hDQ : (ordDiscr m : ℚ) = (m : ℚ) := by exact_mod_cast hD
      refine ⟨u, n, ?_⟩
      ext
      · rw [re_zsmul_one_add_zsmul_gen, hDQ]; linarith
      · rw [im_zsmul_one_add_zsmul_gen]; linarith
    · rintro ⟨u, n, rfl⟩
      refine ⟨2 * u - n * (m : ℤ), n * t.1, n * t.2.1, n * t.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [re_zsmul_one_add_zsmul_gen, hD]; push_cast; ring
      · rw [im_zsmul_one_add_zsmul_gen, hsf]; push_cast; ring
      · rw [im_zsmul_one_add_zsmul_gen, hsf]; push_cast; ring
      · rw [im_zsmul_one_add_zsmul_gen, hsf]; push_cast; ring
      · rw [Int.sub_emod, Int.mul_emod n (m : ℤ), Int.mul_emod n t.2.2, hm2, hodd.2.2]; omega
      · rw [Int.mul_emod n t.1, Int.mul_emod n t.2.2, hodd.1, hodd.2.2]
      · rw [Int.mul_emod n t.2.1, Int.mul_emod n t.2.2, hodd.2.1, hodd.2.2]
  · have hsf : scaleFactor m = 2 := by simp [scaleFactor, hm3]
    have hD : ordDiscr m = 4 * m := by simp [ordDiscr, hm3]
    constructor
    · rintro ⟨a, b, c, d, ha, hb, hc, hd, h1, h2, h3⟩
      obtain ⟨p₁, p₂, p₃, hp⟩ := exists_bezout_three hgcd
      have hpQ : (p₁ : ℚ) * t.1 + (p₂ : ℚ) * t.2.1 + (p₃ : ℚ) * t.2.2 = 1 := by exact_mod_cast hp
      set w : ℤ := p₁ * b + p₂ * c + p₃ * d
      have h4im : 4 * z.im = (w : ℚ) := by
        simp only [hsf] at hb hc hd
        push_cast [w]
        linear_combination (p₁ : ℚ) * hb + (p₂ : ℚ) * hc + (p₃ : ℚ) * hd - 4 * z.im * hpQ
      have hb_eq : b = w * t.1 := by
        apply Int.cast_injective (α := ℚ)
        simp only [hsf] at hb; push_cast; linear_combination -hb + (t.1 : ℚ) * h4im
      have hc_eq : c = w * t.2.1 := by
        apply Int.cast_injective (α := ℚ)
        simp only [hsf] at hc; push_cast; linear_combination -hc + (t.2.1 : ℚ) * h4im
      have hd_eq : d = w * t.2.2 := by
        apply Int.cast_injective (α := ℚ)
        simp only [hsf] at hd; push_cast; linear_combination -hd + (t.2.2 : ℚ) * h4im
      have hweven : w % 2 = 0 := by
        by_contra hwodd
        have hw1 : w % 2 = 1 := by omega
        have hnotall : ¬ (t.1 % 2 = 0 ∧ t.2.1 % 2 = 0 ∧ t.2.2 % 2 = 0) := by
          rintro ⟨e1, e2, e3⟩
          have hd2 : 2 ∣ Int.gcd t.1 (Int.gcd t.2.1 t.2.2) :=
            Int.dvd_gcd (Int.dvd_iff_emod_eq_zero.mpr e1)
              (Int.ofNat_dvd.mpr (Int.dvd_gcd
                (Int.dvd_iff_emod_eq_zero.mpr e2) (Int.dvd_iff_emod_eq_zero.mpr e3)))
          rw [hgcd] at hd2; omega
        have ht1 : t.1 % 2 = t.2.2 % 2 := by
          have := h2; rw [hb_eq, hd_eq, Int.mul_emod w t.1, Int.mul_emod w t.2.2, hw1] at this
          omega
        have ht2 : t.2.1 % 2 = t.2.2 % 2 := by
          have := h3; rw [hc_eq, hd_eq, Int.mul_emod w t.2.1, Int.mul_emod w t.2.2, hw1] at this
          omega
        have hall1 : t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2 % 2 = 1 := by omega
        have hsq_odd : ∀ x : ℤ, x % 2 = 1 → x ^ 2 % 4 = 1 := fun x hx ↦ by
          obtain ⟨k, hk⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
          rw [hk]; ring_nf; omega
        have h1' := hsq_odd t.1 hall1.1
        have h2' := hsq_odd t.2.1 hall1.2.1
        have h3' := hsq_odd t.2.2 hall1.2.2
        have : (m : ℤ) % 4 = 3 := by omega
        omega
      set n : ℤ := w / 2
      have hwn : w = 2 * n := by omega
      have haeven : a % 2 = 0 := by
        rw [h1, hd_eq, hwn, mul_assoc, Int.mul_emod]; omega
      set r0 : ℤ := a / 2
      have har0 : a = 2 * r0 := by omega
      refine ⟨r0 + 2 * (m : ℤ) * n, n, ?_⟩
      have hwnQ : (w : ℚ) = 2 * (n : ℚ) := by exact_mod_cast hwn
      have har0Q : (a : ℚ) = 2 * (r0 : ℚ) := by exact_mod_cast har0
      have hDQ : (ordDiscr m : ℚ) = 4 * (m : ℚ) := by exact_mod_cast hD
      ext
      · rw [re_zsmul_one_add_zsmul_gen, hDQ]; push_cast; linarith
      · rw [im_zsmul_one_add_zsmul_gen]; linarith
    · rintro ⟨u, n, rfl⟩
      have hev : ∀ k : ℤ, (2 * k) % 2 = 0 := fun k ↦ by omega
      have hsub : 2 * u - 4 * (m : ℤ) * n = 2 * (u - 2 * (m : ℤ) * n) := by ring
      refine ⟨2 * u - 4 * (m : ℤ) * n, 2 * n * t.1, 2 * n * t.2.1, 2 * n * t.2.2,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [re_zsmul_one_add_zsmul_gen, hD]; push_cast; ring
      · rw [im_zsmul_one_add_zsmul_gen, hsf]; push_cast; ring
      · rw [im_zsmul_one_add_zsmul_gen, hsf]; push_cast; ring
      · rw [im_zsmul_one_add_zsmul_gen, hsf]; push_cast; ring
      · rw [hsub, mul_assoc 2 n, hev, hev]
      · rw [mul_assoc 2 n, mul_assoc 2 n, hev, hev]
      · rw [mul_assoc 2 n, mul_assoc 2 n, hev, hev]

private lemma centralizer_pureIm_iff {m : ℕ} (hm : 0 < m) {t : ℤ × ℤ × ℤ}
    (ht : t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (m : ℤ)) (α : ℍ[ℚ]) :
    α * toRatQuaternion (pureIm t.1 t.2.1 t.2.2) =
      toRatQuaternion (pureIm t.1 t.2.1 t.2.2) * α ↔
      ∃ z : QuadField m, α = embedQuat m t ht z := by
  constructor
  · intro hcomm
    have hi := congrArg QuaternionAlgebra.imI hcomm
    have hj := congrArg QuaternionAlgebra.imJ hcomm
    have hk := congrArg QuaternionAlgebra.imK hcomm
    simp only [toRatQuaternion_pureIm, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, mul_zero, zero_mul, zero_add, add_zero] at hi hj hk
    have h1 : α.imJ * (t.2.2 : ℚ) = α.imK * (t.2.1 : ℚ) := by linarith
    have h2 : α.imK * (t.1 : ℚ) = α.imI * (t.2.2 : ℚ) := by linarith
    have h3 : α.imI * (t.2.1 : ℚ) = α.imJ * (t.1 : ℚ) := by linarith
    have htQ : (t.1 : ℚ) ^ 2 + (t.2.1 : ℚ) ^ 2 + (t.2.2 : ℚ) ^ 2 = (m : ℚ) := by exact_mod_cast ht
    have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hsf0 : scaleFactor m ≠ 0 := scaleFactor_ne_zero m
    set s : ℚ := (α.imI * t.1 + α.imJ * t.2.1 + α.imK * t.2.2) / (scaleFactor m * m)
    refine ⟨⟨α.re, s⟩, ?_⟩
    ext <;> dsimp [embedQuat, s]
    · field_simp
      linear_combination -α.imI * htQ + (t.2.1 : ℚ) * h3 - (t.2.2 : ℚ) * h2
    · field_simp
      linear_combination -α.imJ * htQ + (t.2.2 : ℚ) * h1 - (t.1 : ℚ) * h3
    · field_simp
      linear_combination -α.imK * htQ + (t.1 : ℚ) * h2 - (t.2.1 : ℚ) * h1
  · rintro ⟨z, rfl⟩
    ext <;> simp only [toRatQuaternion_pureIm, embedQuat_re, embedQuat_imI, embedQuat_imJ,
      embedQuat_imK, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring

private lemma exists_principal_left_hurwitz_ideal (M : AddSubgroup ℍ[ℚ])
    (hleft : ∀ (q : HurwitzQuaternion) {x : ℍ[ℚ]}, x ∈ M → toRatQuaternion q * x ∈ M)
    (hne : ∃ x ∈ M, x ≠ 0)
    (hdenom : ∃ d : ℕ, 0 < d ∧ ∀ x ∈ M, ∃ q : HurwitzQuaternion, toRatQuaternion q = (d : ℚ) • x) :
    ∃ α : ℍ[ℚ], α ≠ 0 ∧ ∀ x : ℍ[ℚ], x ∈ M ↔ ∃ q : HurwitzQuaternion, x = toRatQuaternion q * α := by
  classical
  obtain ⟨d, hd_pos, hd⟩ := hdenom
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let M₀ : Set HurwitzQuaternion := {q | (d : ℚ)⁻¹ • toRatQuaternion q ∈ M}
  have hM₀_sub : ∀ {a b : HurwitzQuaternion}, a ∈ M₀ → b ∈ M₀ → a - b ∈ M₀ := by
    intro a b ha hb
    change (d : ℚ)⁻¹ • toRatQuaternion (a - b) ∈ M
    rw [map_sub, smul_sub]
    exact M.sub_mem ha hb
  have hM₀_mul : ∀ (c : HurwitzQuaternion) {a : HurwitzQuaternion}, a ∈ M₀ → c * a ∈ M₀ := by
    intro c a ha
    change (d : ℚ)⁻¹ • toRatQuaternion (c * a) ∈ M
    rw [map_mul, ← Algebra.mul_smul_comm]
    exact hleft c ha
  have hM₀_ne : ∃ a : HurwitzQuaternion, a ∈ M₀ ∧ a ≠ 0 := by
    obtain ⟨x, hxM, hx0⟩ := hne
    obtain ⟨q, hq⟩ := hd x hxM
    refine ⟨q, ?_, ?_⟩
    · change (d : ℚ)⁻¹ • toRatQuaternion q ∈ M
      rw [hq, inv_smul_smul₀ hdQ]; exact hxM
    · intro hq0; subst hq0; simp only [map_zero] at hq
      exact hx0 ((smul_eq_zero.mp hq.symm).resolve_left hdQ)
  have hex : ∃ n : ℕ, ∃ a : HurwitzQuaternion, a ∈ M₀ ∧ a ≠ 0 ∧ a.normSq.natAbs = n := by
    obtain ⟨a, haM, ha0⟩ := hM₀_ne
    exact ⟨a.normSq.natAbs, a, haM, ha0, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨α₀, hα₀M, hα₀ne, hα₀n⟩ := Nat.find_spec hex
  have hα₀_min : ∀ a : HurwitzQuaternion, a ∈ M₀ → a ≠ 0 → α₀.normSq ≤ a.normSq := by
    intro a haM ha0
    have hle : n₀ ≤ a.normSq.natAbs := Nat.find_min' hex ⟨a, haM, ha0, rfl⟩
    have hnn1 := normSq_nonneg α₀; have hnn2 := normSq_nonneg a
    omega
  refine ⟨(d : ℚ)⁻¹ • toRatQuaternion α₀, ?_, fun x ↦ ⟨?_, ?_⟩⟩
  · intro h0
    have := (smul_eq_zero.mp h0).resolve_left (inv_ne_zero hdQ)
    exact hα₀ne (toRatQuaternion_injective (by simpa using this))
  · intro hxM
    obtain ⟨y, hy⟩ := hd x hxM
    have hyM : y ∈ M₀ := by
      change (d : ℚ)⁻¹ • toRatQuaternion y ∈ M
      rw [hy, inv_smul_smul₀ hdQ]; exact hxM
    obtain ⟨q, hq⟩ := exists_normSq_sub_mul_lt y hα₀ne
    have hrM : y - q * α₀ ∈ M₀ := hM₀_sub hyM (hM₀_mul q hα₀M)
    have hr0 : y - q * α₀ = 0 := by
      by_contra hrne
      have := hα₀_min (y - q * α₀) hrM hrne
      omega
    have hyq : y = q * α₀ := sub_eq_zero.mp hr0
    refine ⟨q, ?_⟩
    calc x = (d : ℚ)⁻¹ • ((d : ℚ) • x) := (inv_smul_smul₀ hdQ x).symm
      _ = (d : ℚ)⁻¹ • toRatQuaternion y := by rw [hy]
      _ = (d : ℚ)⁻¹ • (toRatQuaternion q * toRatQuaternion α₀) := by rw [hyq, map_mul]
      _ = toRatQuaternion q * ((d : ℚ)⁻¹ • toRatQuaternion α₀) :=
            (Algebra.mul_smul_comm _ _ _).symm
  · rintro ⟨q, rfl⟩
    exact hleft q hα₀M

private noncomputable def leftLattice {m : ℕ} [NeZero m] (_hm : 0 < m)
    (I : (quadOrder m).invertibleProperFractionalIdeals)
    {t : ℤ × ℤ × ℤ} (ht : t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (m : ℤ)) : AddSubgroup ℍ[ℚ] :=
  AddSubgroup.closure
    {x : ℍ[ℚ] | ∃ (q : HurwitzQuaternion) (a : QuadField m),
      a ∈ (I : FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)) ∧
        x = toRatQuaternion q * embedQuat m t ht a}

private lemma leftLattice_induction {m : ℕ} [NeZero m] (hm : 0 < m)
    (I : (quadOrder m).invertibleProperFractionalIdeals)
    {t : ℤ × ℤ × ℤ} {ht : t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (m : ℤ)} {p : ℍ[ℚ] → Prop}
    (hgen : ∀ (q : HurwitzQuaternion) (a : QuadField m),
      a ∈ (I : FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)) →
        p (toRatQuaternion q * embedQuat m t ht a))
    (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y)) (hneg : ∀ x, p x → p (-x))
    {x : ℍ[ℚ]} (hx : x ∈ leftLattice hm I ht) : p x :=
  AddSubgroup.closure_induction (p := fun y _ ↦ p y)
    (by rintro _ ⟨q, a, ha, rfl⟩; exact hgen q a ha) h0 (fun _ _ _ _ ↦ hadd _ _)
    (fun _ _ ↦ hneg _) hx

private lemma leftLattice_mul_right_mem {m : ℕ} [NeZero m] (hm : 0 < m)
    (I : (quadOrder m).invertibleProperFractionalIdeals)
    {t : ℤ × ℤ × ℤ} {ht : t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (m : ℤ)}
    {M : AddSubgroup ℍ[ℚ]} {β : ℍ[ℚ]}
    (hgen : ∀ (q : HurwitzQuaternion) (a : QuadField m),
      a ∈ (I : FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)) →
        toRatQuaternion q * embedQuat m t ht a * β ∈ M)
    {x : ℍ[ℚ]} (hx : x ∈ leftLattice hm I ht) : x * β ∈ M :=
  leftLattice_induction hm I (p := fun y ↦ y * β ∈ M) hgen (by rw [zero_mul]; exact M.zero_mem)
    (fun _ _ hx hy ↦ by rw [add_mul]; exact M.add_mem hx hy)
    (fun _ hx ↦ by rw [neg_mul]; exact M.neg_mem hx) hx

private lemma leftLattice_mul_left {m : ℕ} [NeZero m] (hm : 0 < m)
    (I : (quadOrder m).invertibleProperFractionalIdeals)
    {t : ℤ × ℤ × ℤ} (ht : t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (m : ℤ))
    (q : HurwitzQuaternion) {x : ℍ[ℚ]} (hx : x ∈ leftLattice hm I ht) :
    toRatQuaternion q * x ∈ leftLattice hm I ht := by
  refine AddSubgroup.closure_induction (p := fun y _ ↦ toRatQuaternion q * y ∈ leftLattice hm I ht)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨q', a, ha, rfl⟩
    exact AddSubgroup.subset_closure ⟨q * q', a, ha, by rw [map_mul, mul_assoc]⟩
  · rw [mul_zero]; exact AddSubgroup.zero_mem _
  · intro y z _ _ hy hz; rw [mul_add]; exact AddSubgroup.add_mem _ hy hz
  · intro y _ hy; rw [mul_neg]; exact AddSubgroup.neg_mem _ hy

private lemma exists_nat_denom_fractionalIdeal {m : ℕ} [NeZero m] (hm : 0 < m)
    (I : (quadOrder m).invertibleProperFractionalIdeals) :
    ∃ d : ℕ, 0 < d ∧ ∀ a ∈ (I : FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)),
      (d : QuadField m) * a ∈ (quadOrder m).toSubalgebra := by
  obtain ⟨c, hc0, hc⟩ :=
    (I : FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)).isFractional
  have hc_mem : (c : QuadField m) ∈ TauCeti.QuadraticOrder.toSubalgebra
      (-(ordDiscr m : ℤ)) (ordDiscr_mod_four m) := quadOrder_toSubalgebra m ▸ c.2
  obtain ⟨u, v, huv⟩ := (TauCeti.QuadraticOrder.mem_toSubalgebra_iff _ _ _).mp hc_mem
  have hc_ne : (c : QuadField m) ≠ 0 := by
    intro h0; exact nonZeroDivisors.ne_zero hc0 (Subtype.ext h0)
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h; push Not at h
    exact hc_ne (by rw [huv, h.1, h.2, zero_zsmul, zero_zsmul, add_zero])
  set D : ℕ := ordDiscr m
  have hDpos : 0 < D := ordDiscr_pos hm
  have h4dvd : (4 : ℤ) ∣ (D : ℤ) ^ 2 + (D : ℤ) := by
    have hmod : (D : ℤ) % 4 = 0 ∨ (D : ℤ) % 4 = 3 := by
      rcases ordDiscr_mod_four m with h | h <;> omega
    refine Int.dvd_iff_emod_eq_zero.mpr ?_
    rw [Int.add_emod, sq, Int.mul_emod]
    rcases hmod with h | h <;> rw [h] <;> omega
  set dZ : ℤ := u ^ 2 - u * v * (D : ℤ) + v ^ 2 * (((D : ℤ) ^ 2 + (D : ℤ)) / 4)
  have h4dZ : 4 * dZ = (2 * u - v * (D : ℤ)) ^ 2 + (D : ℤ) * v ^ 2 := by
    have h4eq : 4 * (((D : ℤ) ^ 2 + (D : ℤ)) / 4) = (D : ℤ) ^ 2 + (D : ℤ) :=
      Int.mul_ediv_cancel' h4dvd
    dsimp [dZ]; linear_combination v ^ 2 * h4eq
  have hdZ_pos : 0 < dZ := by
    by_cases hv : v = 0
    · have hu0 : u ≠ 0 := huv_ne.resolve_right (not_not.mpr hv)
      rw [hv] at h4dZ; nlinarith [sq_pos_of_ne_zero hu0]
    · nlinarith [sq_nonneg (2 * u - v * (D : ℤ)), sq_pos_of_ne_zero hv]
  let cBar : QuadField m :=
    (u - v * (D : ℤ)) • 1 + (-v) • TauCeti.QuadraticOrder.generator (-(D : ℤ))
  have hcBar_mem : cBar ∈ (quadOrder m).toSubalgebra := by
    rw [quadOrder_toSubalgebra, TauCeti.QuadraticOrder.mem_toSubalgebra_iff]
    exact ⟨u - v * (D : ℤ), -v, rfl⟩
  have hmul_c : cBar * (c : QuadField m) = (dZ : QuadField m) := by
    have h4eqQ : (4 : ℚ) * ((((D : ℤ) ^ 2 + (D : ℤ)) / 4 : ℤ) : ℚ) =
        ((D : ℤ) : ℚ) ^ 2 + ((D : ℤ) : ℚ) := by exact_mod_cast Int.mul_ediv_cancel' h4dvd
    rw [huv]; dsimp only [cBar, dZ]
    ext
    · rw [QuadraticAlgebra.re_mul, re_zsmul_one_add_zsmul_gen, im_zsmul_one_add_zsmul_gen,
        re_zsmul_one_add_zsmul_gen, im_zsmul_one_add_zsmul_gen, QuadraticAlgebra.re_intCast]
      push_cast
      linear_combination -((v : ℚ) ^ 2 / 4) * h4eqQ
    · rw [QuadraticAlgebra.im_mul, re_zsmul_one_add_zsmul_gen, im_zsmul_one_add_zsmul_gen,
        re_zsmul_one_add_zsmul_gen, im_zsmul_one_add_zsmul_gen, QuadraticAlgebra.im_intCast]
      push_cast; ring
  refine ⟨dZ.toNat, by omega, fun a ha ↦ ?_⟩
  obtain ⟨y, hy⟩ := hc a ha
  have hd_cast : ((dZ.toNat : ℕ) : QuadField m) = (dZ : QuadField m) := by
    have : (dZ.toNat : ℤ) = dZ := Int.toNat_of_nonneg (le_of_lt hdZ_pos)
    exact_mod_cast this
  rw [Algebra.smul_def] at hy
  rw [hd_cast, ← hmul_c, mul_assoc]
  change cBar * ((algebraMap (quadOrder m).toSubalgebra (QuadField m)) c * a) ∈ _
  rw [← hy]
  exact Subalgebra.mul_mem _ hcBar_mem y.2

private lemma exists_gen_leftLattice {m : ℕ} [NeZero m] (hm : 0 < m)
    (I : (quadOrder m).invertibleProperFractionalIdeals)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ primThreeSquareFinset m) :
    ∃ α : ℍ[ℚ], α ≠ 0 ∧
      ∀ x : ℍ[ℚ], x ∈ leftLattice hm I (mem_primThreeSquareFinset.mp ht).1 ↔
        ∃ q : HurwitzQuaternion, x = toRatQuaternion q * α := by
  have hsq := (mem_primThreeSquareFinset.mp ht).1
  refine exists_principal_left_hurwitz_ideal (leftLattice hm I hsq)
    (leftLattice_mul_left hm I hsq) ?_ ?_
  · have h1 : (1 : QuadField m) ∈ ((I * I⁻¹ : (quadOrder m).invertibleProperFractionalIdeals) :
        FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)) := by
      rw [mul_inv_cancel, Units.val_one]
      exact FractionalIdeal.one_mem_one (quadOrder m).toSubalgebra⁰
    have hneI : ∃ a ∈
        (I : FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)), a ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∀ r ∈ (I : FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)) *
          ((I⁻¹ : (quadOrder m).invertibleProperFractionalIdeals) :
            FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)), r = 0 := by
        intro r hr
        refine FractionalIdeal.mul_induction_on hr (fun a ha b _ ↦ by rw [hall a ha, zero_mul])
          (fun x y hx hy ↦ by rw [hx, hy, add_zero])
      exact one_ne_zero (h0 1 h1)
    obtain ⟨a, haI, ha0⟩ := hneI
    refine ⟨embedQuat m t hsq a,
      AddSubgroup.subset_closure ⟨1, a, haI, by rw [map_one, one_mul]⟩, ?_⟩
    intro h0; exact ha0 (embedQuat_injective hm hsq (h0.trans (map_zero _).symm))
  · obtain ⟨d, hd_pos, hd⟩ := exists_nat_denom_fractionalIdeal hm I
    refine ⟨d, hd_pos, fun x hx ↦ leftLattice_induction hm I
      (p := fun y ↦ ∃ q : HurwitzQuaternion, toRatQuaternion q = (d : ℚ) • y) ?_ ⟨0, by simp⟩
      (fun _ _ ⟨qy, hqy⟩ ⟨qz, hqz⟩ ↦ ⟨qy + qz, by rw [map_add, hqy, hqz, smul_add]⟩)
      (fun _ ⟨qy, hqy⟩ ↦ ⟨-qy, by rw [map_neg, hqy, smul_neg]⟩) hx⟩
    intro q a haI
    obtain ⟨r, hr⟩ := (embedQuat_mem_hurwitz_iff hm ht ((d : QuadField m) * a)).mpr (hd a haI)
    refine ⟨q * r, ?_⟩
    rw [map_mul, hr, map_mul, map_natCast]
    ext <;> simp <;> ring

private lemma leftLattice_mul_embed_inv_mem_hurwitz {m : ℕ} [NeZero m] (hm : 0 < m)
    (I : (quadOrder m).invertibleProperFractionalIdeals)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ primThreeSquareFinset m)
    {x : ℍ[ℚ]} (hx : x ∈ leftLattice hm I (mem_primThreeSquareFinset.mp ht).1)
    {b : QuadField m}
    (hb : b ∈ ((I⁻¹ : (quadOrder m).invertibleProperFractionalIdeals) :
      FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m))) :
    ∃ q : HurwitzQuaternion, toRatQuaternion q =
      x * embedQuat m t (mem_primThreeSquareFinset.mp ht).1 b := by
  have hsq := (mem_primThreeSquareFinset.mp ht).1
  refine leftLattice_induction hm I
    (p := fun y ↦ ∃ q : HurwitzQuaternion, toRatQuaternion q = y * embedQuat m t hsq b)
    ?_ ⟨0, by simp⟩
    (fun _ _ ⟨qy, hqy⟩ ⟨qz, hqz⟩ ↦ ⟨qy + qz, by rw [map_add, hqy, hqz, add_mul]⟩)
    (fun _ ⟨qy, hqy⟩ ↦ ⟨-qy, by rw [map_neg, hqy, neg_mul]⟩) hx
  intro q a haI
  have hab : a * b ∈ (quadOrder m).toSubalgebra := by
    have hmul : a * b ∈ ((I * I⁻¹ : (quadOrder m).invertibleProperFractionalIdeals) :
        FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)) :=
      FractionalIdeal.mul_mem_mul haI hb
    rw [mul_inv_cancel, Units.val_one] at hmul
    obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff (quadOrder m).toSubalgebra⁰).mp hmul
    rw [← hy]; exact y.2
  obtain ⟨r, hr⟩ := (embedQuat_mem_hurwitz_iff hm ht (a * b)).mpr hab
  exact ⟨q * r, by rw [map_mul, hr, map_mul, mul_assoc]⟩

private lemma conj_embedQuat_mem_hurwitz_iff {m : ℕ} [NeZero m] (hm : 0 < m)
    (I : (quadOrder m).invertibleProperFractionalIdeals)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ primThreeSquareFinset m)
    {α : ℍ[ℚ]} (hα0 : α ≠ 0)
    (hα : ∀ x : ℍ[ℚ], x ∈ leftLattice hm I (mem_primThreeSquareFinset.mp ht).1 ↔
      ∃ q : HurwitzQuaternion, x = toRatQuaternion q * α)
    (z : QuadField m) :
    (∃ q : HurwitzQuaternion,
      toRatQuaternion q = α * embedQuat m t (mem_primThreeSquareFinset.mp ht).1 z * α⁻¹) ↔
      z ∈ (quadOrder m).toSubalgebra := by
  have hsq := (mem_primThreeSquareFinset.mp ht).1
  constructor
  · rintro ⟨q, hq⟩
    have hmul : α * embedQuat m t hsq z = toRatQuaternion q * α := by
      rw [hq, mul_assoc, inv_mul_cancel₀ hα0, mul_one]
    have hclosed : ∀ x ∈ leftLattice hm I hsq, x * embedQuat m t hsq z ∈ leftLattice hm I hsq := by
      intro x hx
      obtain ⟨r, rfl⟩ := (hα x).mp hx
      rw [mul_assoc, hmul, ← mul_assoc, ← map_mul]
      exact (hα _).mpr ⟨r * q, rfl⟩
    have h1 : (1 : QuadField m) ∈ ((I * I⁻¹ : (quadOrder m).invertibleProperFractionalIdeals) :
        FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)) := by
      rw [mul_inv_cancel, Units.val_one]
      exact FractionalIdeal.one_mem_one (quadOrder m).toSubalgebra⁰
    have hmem : ∀ r ∈ (I : FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)) *
        ((I⁻¹ : (quadOrder m).invertibleProperFractionalIdeals) :
          FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)),
        ∃ q' : HurwitzQuaternion, toRatQuaternion q' = embedQuat m t hsq (r * z) := by
      intro r hr
      refine FractionalIdeal.mul_induction_on hr ?_ ?_
      · intro a ha b hb
        have hax : embedQuat m t hsq a ∈ leftLattice hm I hsq :=
          AddSubgroup.subset_closure ⟨1, a, ha, by rw [map_one, one_mul]⟩
        have haxz : embedQuat m t hsq a * embedQuat m t hsq z ∈ leftLattice hm I hsq :=
          hclosed _ hax
        obtain ⟨q', hq'⟩ := leftLattice_mul_embed_inv_mem_hurwitz hm I ht haxz hb
        refine ⟨q', ?_⟩
        rw [hq', ← map_mul, ← map_mul]; congr 1; ring
      · rintro x y ⟨qx, hqx⟩ ⟨qy, hqy⟩
        exact ⟨qx + qy, by rw [map_add, hqx, hqy, add_mul, map_add]⟩
    obtain ⟨q', hq'⟩ := hmem 1 h1
    rw [one_mul] at hq'
    exact (embedQuat_mem_hurwitz_iff hm ht z).mp ⟨q', hq'⟩
  · intro hz
    have hαM : α ∈ leftLattice hm I hsq := (hα α).mpr ⟨1, by rw [map_one, one_mul]⟩
    have hαz : α * embedQuat m t hsq z ∈ leftLattice hm I hsq := by
      refine leftLattice_mul_right_mem hm I (fun q a haI ↦ ?_) hαM
      have haz : a * z ∈ (I : FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)) := by
        rw [mul_comm]
        exact Submodule.smul_mem (I : Submodule (quadOrder m).toSubalgebra (QuadField m))
          ⟨z, hz⟩ haI
      exact AddSubgroup.subset_closure ⟨q, a * z, haz, by rw [map_mul, mul_assoc]⟩
    obtain ⟨q, hq⟩ := (hα _).mp hαz
    exact ⟨q, by rw [hq, mul_assoc, mul_inv_cancel₀ hα0, mul_one]⟩

private lemma exists_primTriple_of_conj {m : ℕ} [NeZero m] (_hm : 0 < m)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ primThreeSquareFinset m)
    {α : ℍ[ℚ]} (hα0 : α ≠ 0)
    (hopt : ∀ z : QuadField m,
      (∃ q : HurwitzQuaternion,
        toRatQuaternion q = α * embedQuat m t (mem_primThreeSquareFinset.mp ht).1 z * α⁻¹) ↔
        z ∈ (quadOrder m).toSubalgebra) :
    ∃ t' : ℤ × ℤ × ℤ, t' ∈ primThreeSquareFinset m ∧
      toRatQuaternion (pureIm t'.1 t'.2.1 t'.2.2) =
        α * toRatQuaternion (pureIm t.1 t.2.1 t.2.2) * α⁻¹ := by
  have hsq := (mem_primThreeSquareFinset.mp ht).1
  let ω₀ : QuadField m := ⟨0, (scaleFactor m)⁻¹⟩
  have hω₀_emb : embedQuat m t hsq ω₀ = toRatQuaternion (pureIm t.1 t.2.1 t.2.2) := by
    have hsc : scaleFactor m * (scaleFactor m)⁻¹ = 1 := mul_inv_cancel₀ (scaleFactor_ne_zero m)
    ext
    · rw [embedQuat_re, toRatQuaternion_pureIm]
    · rw [embedQuat_imI, toRatQuaternion_pureIm]; dsimp only [ω₀]; rw [hsc, one_mul]
    · rw [embedQuat_imJ, toRatQuaternion_pureIm]; dsimp only [ω₀]; rw [hsc, one_mul]
    · rw [embedQuat_imK, toRatQuaternion_pureIm]; dsimp only [ω₀]; rw [hsc, one_mul]
  have hω₀_mem : ω₀ ∈ (quadOrder m).toSubalgebra := by
    rw [quadOrder_toSubalgebra, TauCeti.QuadraticOrder.mem_toSubalgebra_iff]
    by_cases hm3 : m % 4 = 3
    · refine ⟨(m : ℤ), 2, ?_⟩
      ext
      · rw [re_zsmul_one_add_zsmul_gen]; simp only [ω₀, ordDiscr, hm3, ↓reduceIte]; push_cast; ring
      · rw [im_zsmul_one_add_zsmul_gen]; simp [ω₀, scaleFactor, hm3]
    · refine ⟨2 * (m : ℤ), 1, ?_⟩
      ext
      · rw [re_zsmul_one_add_zsmul_gen]; simp only [ω₀, ordDiscr, hm3, ↓reduceIte]; push_cast; ring
      · rw [im_zsmul_one_add_zsmul_gen]; simp [ω₀, scaleFactor, hm3]
  obtain ⟨q, hq⟩ := (hopt ω₀).mpr hω₀_mem
  rw [hω₀_emb] at hq
  have hstar : star (toRatQuaternion q) = -(toRatQuaternion q) := by
    have hinv : α⁻¹ = (Quaternion.normSq α)⁻¹ • star α := rfl
    have hst_inv : star (α⁻¹) = (Quaternion.normSq α)⁻¹ • α := by
      rw [hinv, star_smul, star_trivial, star_star]
    rw [hq, star_mul, star_mul, hst_inv, ← toRatQuaternion_star, star_pureIm, map_neg,
      neg_mul, mul_neg, Algebra.smul_mul_assoc,
      ← Algebra.mul_smul_comm, ← Algebra.mul_smul_comm, ← hinv, ← mul_assoc]
  have hqstar : star q = -q :=
    toRatQuaternion_injective (by rw [toRatQuaternion_star, map_neg, hstar])
  obtain ⟨x', y', z', rfl⟩ := exists_pureIm_of_star_eq_neg hqstar
  have hsq' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (m : ℤ) := by
    have hn := congrArg Quaternion.normSq hq
    rw [normSq_toRatQuaternion, normSq_pureIm, map_mul, map_mul, Quaternion.normSq_inv,
      normSq_toRatQuaternion, normSq_pureIm, hsq, mul_comm (Quaternion.normSq α),
      mul_assoc, mul_inv_cancel₀ (Quaternion.normSq_ne_zero.mpr hα0), mul_one] at hn
    exact_mod_cast hn
  have hgcd' : Int.gcd x' (Int.gcd y' z') = 1 := by
    by_contra hne1
    obtain ⟨ℓ, hℓp, hℓdvd⟩ := Nat.exists_prime_and_dvd hne1
    have ⟨hd1, hd2, hd3⟩ := gcd3_dvd x' y' z'
    have hℓ1 : (ℓ : ℤ) ∣ x' := dvd_trans (Int.ofNat_dvd.mpr hℓdvd) hd1
    have hℓ2 : (ℓ : ℤ) ∣ y' := dvd_trans (Int.ofNat_dvd.mpr hℓdvd) hd2
    have hℓ3 : (ℓ : ℤ) ∣ z' := dvd_trans (Int.ofNat_dvd.mpr hℓdvd) hd3
    obtain ⟨x'', hx''⟩ := hℓ1; obtain ⟨y'', hy''⟩ := hℓ2; obtain ⟨z'', hz''⟩ := hℓ3
    have hℓQ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.ne_zero
    let zℓ : QuadField m := ⟨0, ((ℓ : ℚ) * scaleFactor m)⁻¹⟩
    have hzℓ_emb : α * embedQuat m t hsq zℓ * α⁻¹ = toRatQuaternion (pureIm x'' y'' z'') := by
      have hscale : embedQuat m t hsq zℓ =
          (ℓ : ℚ)⁻¹ • toRatQuaternion (pureIm t.1 t.2.1 t.2.2) := by
        have hsc : scaleFactor m * ((ℓ : ℚ) * scaleFactor m)⁻¹ = (ℓ : ℚ)⁻¹ := by
          field_simp [scaleFactor_ne_zero m]
        ext
        · rw [embedQuat_re, toRatQuaternion_pureIm]; dsimp only [zℓ]; simp
        · rw [embedQuat_imI, toRatQuaternion_pureIm]; dsimp only [zℓ]; rw [hsc]; rfl
        · rw [embedQuat_imJ, toRatQuaternion_pureIm]; dsimp only [zℓ]; rw [hsc]; rfl
        · rw [embedQuat_imK, toRatQuaternion_pureIm]; dsimp only [zℓ]; rw [hsc]; rfl
      rw [hscale, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← hq]
      ext <;> simp [toRatQuaternion_pureIm, hx'', hy'', hz'', inv_mul_cancel_left₀ hℓQ]
    have hzℓ_mem : zℓ ∈ TauCeti.QuadraticOrder.toSubalgebra
        (-(ordDiscr m : ℤ)) (ordDiscr_mod_four m) := by
      rw [← quadOrder_toSubalgebra]
      exact (hopt zℓ).mp ⟨pureIm x'' y'' z'', hzℓ_emb.symm⟩
    obtain ⟨u, n, hun⟩ := (TauCeti.QuadraticOrder.mem_toSubalgebra_iff _ _ _).mp hzℓ_mem
    have him := congrArg QuadraticAlgebra.im hun
    have hre := congrArg QuadraticAlgebra.re hun
    rw [im_zsmul_one_add_zsmul_gen] at him
    rw [re_zsmul_one_add_zsmul_gen] at hre
    dsimp only [zℓ] at him hre
    by_cases hm3 : m % 4 = 3
    · simp only [scaleFactor, ordDiscr, hm3, ↓reduceIte, mul_one] at him hre
      have hnℓ : n * (ℓ : ℤ) = 2 := by
        apply Int.cast_injective (α := ℚ); push_cast; field_simp [hℓQ] at him; linarith
      have hℓ2' : ℓ = 2 := by
        have hpos : 0 < n := by
          have : (2 : ℤ) ≤ ℓ := by exact_mod_cast hℓp.two_le
          nlinarith
        have : ℓ ∣ 2 := ⟨n.toNat, by zify; rw [Int.toNat_of_nonneg (le_of_lt hpos)]; linarith⟩
        exact (Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left hℓp.ne_one
      have hn1 : n = 1 := by rw [hℓ2'] at hnℓ; omega
      rw [hn1] at hre
      have h2u : 2 * u = (m : ℤ) := by
        apply Int.cast_injective (α := ℚ); push_cast at hre ⊢; linarith
      omega
    · simp only [scaleFactor, hm3, ↓reduceIte] at him
      have hnℓ : n * (ℓ : ℤ) = 1 := by
        apply Int.cast_injective (α := ℚ); push_cast; field_simp [hℓQ] at him; linarith
      have hℓu : IsUnit (ℓ : ℤ) := isUnit_iff_dvd_one.mpr ⟨n, by linarith⟩
      rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hℓu
      exact hℓp.ne_one hℓu
  exact ⟨(x', y', z'), mem_primThreeSquareFinset.mpr ⟨hsq', hgcd'⟩, hq⟩

private def unitConjSetoid (m : ℕ) : Setoid {t // t ∈ primThreeSquareFinset m} where
  r t₁ t₂ := ∃ u ∈ normShell 1,
    toRatQuaternion (pureIm t₂.1.1 t₂.1.2.1 t₂.1.2.2) =
      toRatQuaternion u * toRatQuaternion (pureIm t₁.1.1 t₁.1.2.1 t₁.1.2.2) *
        (toRatQuaternion u)⁻¹
  iseqv :=
    { refl := fun t ↦ ⟨1, mem_normShell_iff.mpr normSq_one, by simp⟩
      symm := by
        rintro t₁ t₂ ⟨u, hu, heq⟩
        have hu0 := toRatQuaternion_ne_zero_of_unit hu
        refine ⟨star u, mem_normShell_iff.mpr (by rw [normSq_star, normSq_eq_one_of_mem hu]; rfl),
          ?_⟩
        rw [toRatQuaternion_star_eq_inv hu, heq, inv_inv, mul_assoc, mul_assoc,
          inv_mul_cancel₀ hu0, mul_one, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
      trans := by
        rintro t₁ t₂ t₃ ⟨u₁, hu₁, h12⟩ ⟨u₂, hu₂, h23⟩
        refine ⟨u₂ * u₁, mem_normShell_iff.mpr
          (by rw [normSq_mul, normSq_eq_one_of_mem hu₂, normSq_eq_one_of_mem hu₁, mul_one]; rfl),
          ?_⟩
        rw [h23, h12, map_mul, mul_inv_rev]; simp only [mul_assoc] }

private lemma card_unitConj_class_eq_twelve {m : ℕ} [NeZero m] (hm0 : 0 < m)
    (hm1 : m ≠ 1) (hm3 : m ≠ 3) (t₀ : {t // t ∈ primThreeSquareFinset m})
    [DecidablePred fun t : {t // t ∈ primThreeSquareFinset m} ↦ (unitConjSetoid m).r t₀ t] :
    (Finset.univ.filter fun t : {t // t ∈ primThreeSquareFinset m} ↦
      (unitConjSetoid m).r t₀ t).card = 12 := by
  let S := Finset.univ.filter fun t : {t // t ∈ primThreeSquareFinset m} ↦
    (unitConjSetoid m).r t₀ t
  classical
  have hsq₀ := (mem_primThreeSquareFinset.mp t₀.2).1
  let v₀ := pureIm t₀.1.1 t₀.1.2.1 t₀.1.2.2
  have hconj_mem : ∀ u ∈ normShell 1, ∃ t' : {t // t ∈ primThreeSquareFinset m},
      toRatQuaternion (pureIm t'.1.1 t'.1.2.1 t'.1.2.2) =
        toRatQuaternion u * toRatQuaternion v₀ * (toRatQuaternion u)⁻¹ := by
    intro u hu
    have hu0 := toRatQuaternion_ne_zero_of_unit hu
    have hinv := (toRatQuaternion_star_eq_inv hu).symm
    obtain ⟨t', ht', heq⟩ := exists_primTriple_of_conj hm0 t₀.2 hu0 (fun z ↦ by
      rw [← embedQuat_mem_hurwitz_iff hm0 t₀.2 z, hinv]
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨star u * q * u, ?_⟩
        rw [map_mul, map_mul, hq, ← hinv, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul,
          mul_assoc, inv_mul_cancel₀ hu0, mul_one]
      · rintro ⟨q, hq⟩
        exact ⟨u * q * star u, by rw [map_mul, map_mul, hq]⟩)
    exact ⟨⟨t', ht'⟩, heq⟩
  let act : HurwitzQuaternion → ℍ[ℚ] :=
    fun u ↦ toRatQuaternion u * toRatQuaternion v₀ * (toRatQuaternion u)⁻¹
  have hstab : ∀ u ∈ normShell 1, act u = toRatQuaternion v₀ ↔ u = 1 ∨ u = -1 := by
    intro u hu
    have hu1 := normSq_eq_one_of_mem hu
    have hu0 := toRatQuaternion_ne_zero_of_unit hu
    constructor
    · intro hact
      have hcomm : toRatQuaternion u * toRatQuaternion v₀ =
          toRatQuaternion v₀ * toRatQuaternion u := by
        calc toRatQuaternion u * toRatQuaternion v₀
            = act u * toRatQuaternion u := by
                simp only [act, mul_assoc, inv_mul_cancel₀ hu0, mul_one]
          _ = toRatQuaternion v₀ * toRatQuaternion u := by rw [hact]
      obtain ⟨z, hz⟩ := (centralizer_pureIm_iff hm0 hsq₀ (toRatQuaternion u)).mp hcomm
      have hzmem : z ∈ TauCeti.QuadraticOrder.toSubalgebra
          (-(ordDiscr m : ℤ)) (ordDiscr_mod_four m) := by
        rw [← quadOrder_toSubalgebra]
        exact (embedQuat_mem_hurwitz_iff hm0 t₀.2 z).mp ⟨u, hz⟩
      obtain ⟨a, b, rfl⟩ := (TauCeti.QuadraticOrder.mem_toSubalgebra_iff _ _ _).mp hzmem
      have hnorm : (toRatQuaternion u).normSq = 1 := by rw [normSq_toRatQuaternion, hu1]; rfl
      rw [hz] at hnorm
      have hre_z := re_zsmul_one_add_zsmul_gen m a b
      have him_z := im_zsmul_one_add_zsmul_gen m a b
      have h4norm : (2 * a - b * (ordDiscr m : ℤ)) ^ 2 + (ordDiscr m : ℤ) * b ^ 2 = 4 := by
        have hQ : ((2 * a - b * (ordDiscr m : ℤ)) : ℚ) ^ 2 +
            (ordDiscr m : ℚ) * (b : ℚ) ^ 2 = 4 := by
          have hsf := scaleFactor_sq_mul m
          have htQ : (t₀.1.1 : ℚ) ^ 2 + (t₀.1.2.1 : ℚ) ^ 2 + (t₀.1.2.2 : ℚ) ^ 2 = (m : ℚ) := by
            exact_mod_cast hsq₀
          rw [Quaternion.normSq_def'] at hnorm
          simp only [embedQuat_re, embedQuat_imI, embedQuat_imJ, embedQuat_imK] at hnorm
          rw [hre_z, him_z] at hnorm
          linear_combination 4 * hnorm -
            (b : ℚ) ^ 2 * scaleFactor m ^ 2 * htQ - (b : ℚ) ^ 2 * hsf
        exact_mod_cast hQ
      have hD5 : 5 ≤ ordDiscr m := by dsimp [ordDiscr]; split_ifs <;> omega
      have hb0 : b = 0 := by
        by_contra hbne
        have hb1 : 1 ≤ b ^ 2 := by nlinarith [sq_pos_of_ne_zero hbne]
        nlinarith [sq_nonneg (2 * a - b * (ordDiscr m : ℤ))]
      rw [hb0] at h4norm hz
      have ha : a = 1 ∨ a = -1 := by
        have : a ^ 2 = 1 := by nlinarith
        rcases sq_eq_one_iff.mp this with h | h <;> [left; right] <;> exact h
      rcases ha with rfl | rfl
      · left; apply toRatQuaternion_injective
        rw [hz, one_zsmul, zero_zsmul, add_zero, map_one, map_one]
      · right; apply toRatQuaternion_injective
        rw [hz, neg_one_zsmul, zero_zsmul, add_zero, map_neg, map_one, map_neg, map_one]
    · rintro (rfl | rfl) <;> simp [act]
  have hfiber2 : ∀ u₀ ∈ normShell 1, ((normShell 1).filter fun u ↦ act u = act u₀).card = 2 := by
    intro u₀ hu₀
    have hu₀1 := normSq_eq_one_of_mem hu₀
    have hu₀0 := toRatQuaternion_ne_zero_of_unit hu₀
    have hinv₀ := (toRatQuaternion_star_eq_inv hu₀).symm
    have heq : ((normShell 1).filter fun u ↦ act u = act u₀) = {u₀, -u₀} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hact⟩
        have hu' : star u₀ * u ∈ normShell 1 := mem_normShell_iff.mpr
          (by rw [normSq_mul, normSq_star, hu₀1, normSq_eq_one_of_mem hu, mul_one]; rfl)
        have hact' : act (star u₀ * u) = toRatQuaternion v₀ := by
          dsimp [act]; rw [map_mul, mul_inv_rev, ← hinv₀, inv_inv]
          calc (toRatQuaternion u₀)⁻¹ * toRatQuaternion u * toRatQuaternion v₀ *
                ((toRatQuaternion u)⁻¹ * toRatQuaternion u₀)
              = (toRatQuaternion u₀)⁻¹ * act u * toRatQuaternion u₀ := by simp only [act, mul_assoc]
            _ = (toRatQuaternion u₀)⁻¹ * act u₀ * toRatQuaternion u₀ := by rw [hact]
            _ = toRatQuaternion v₀ := by
                  dsimp only [act]
                  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu₀0, one_mul, mul_assoc,
                    inv_mul_cancel₀ hu₀0, mul_one]
        rcases (hstab _ hu').mp hact' with h1 | hneg
        · left
          calc u = (u₀ * star u₀) * u := by rw [mul_star_self, hu₀1, Int.cast_one, one_mul]
            _ = u₀ * (star u₀ * u) := mul_assoc _ _ _
            _ = u₀ := by rw [h1, mul_one]
        · right
          calc u = (u₀ * star u₀) * u := by rw [mul_star_self, hu₀1, Int.cast_one, one_mul]
            _ = u₀ * (star u₀ * u) := mul_assoc _ _ _
            _ = -u₀ := by rw [hneg, mul_neg, mul_one]
      · rintro (rfl | rfl)
        · exact ⟨hu₀, rfl⟩
        · exact ⟨mem_normShell_iff.mpr (by rw [normSq_neg, hu₀1]; rfl), by
            simp [act, map_neg]⟩
    have hne : u₀ ≠ -u₀ := by
      intro h; have h2 : (2 : HurwitzQuaternion) * u₀ = 0 := by
        calc (2 : HurwitzQuaternion) * u₀ = u₀ + u₀ := two_mul u₀
          _ = u₀ + -(-u₀) := by rw [neg_neg]
          _ = 0 := by rw [← h, add_neg_cancel]
      have h0 := mul_left_cancel_hurwitz (intCast_ne_zero (by norm_num : (2 : ℤ) ≠ 0))
        (h2.trans (mul_zero _).symm)
      simp [h0] at hu₀1
    rw [heq, Finset.card_pair hne]
  have hsum : ∑ t ∈ S, ((normShell 1).filter
      fun u ↦ act u = toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2)).card =
      (normShell 1).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext u; simp only [Finset.mem_biUnion, Finset.mem_filter, S, Finset.mem_univ,
        true_and]
      refine ⟨fun ⟨_, _, hu, _⟩ ↦ hu, fun hu ↦ ?_⟩
      obtain ⟨t', ht'⟩ := hconj_mem u hu
      exact ⟨t', ⟨u, hu, ht'⟩, hu, ht'.symm⟩
    · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
      intro u h1 h2
      have heq := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      have hpi := pureIm_injective (toRatQuaternion_injective heq)
      exact hab (Subtype.ext (Prod.ext hpi.1 (Prod.ext hpi.2.1 hpi.2.2)))
  have hconst : ∑ t ∈ S, ((normShell 1).filter
      fun u ↦ act u = toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2)).card = S.card * 2 := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨u₀, hu₀, heq⟩ := (Finset.mem_filter.mp ht).2
    have : ((normShell 1).filter
        fun u ↦ act u = toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2)) =
        (normShell 1).filter fun u ↦ act u = act u₀ := by
      ext u; simp [heq, act, v₀]
    rw [this, hfiber2 u₀ hu₀]
  rw [hconst, card_normShell_one] at hsum; change S.card = 12; omega

private lemma embedQuat_conj {m : ℕ} {t₁ t₂ : {t // t ∈ primThreeSquareFinset m}}
    {β : ℍ[ℚ]} (hβ0 : β ≠ 0)
    (hconj : toRatQuaternion (pureIm t₂.1.1 t₂.1.2.1 t₂.1.2.2) =
      β * toRatQuaternion (pureIm t₁.1.1 t₁.1.2.1 t₁.1.2.2) * β⁻¹) (a : QuadField m) :
    embedQuat m t₂.1 (mem_primThreeSquareFinset.mp t₂.2).1 a =
      β * embedQuat m t₁.1 (mem_primThreeSquareFinset.mp t₁.2).1 a * β⁻¹ := by
  have hv : ∀ t' : {t // t ∈ primThreeSquareFinset m},
      embedQuat m t'.1 (mem_primThreeSquareFinset.mp t'.2).1 a =
        (a.re : ℍ[ℚ]) + (scaleFactor m * a.im) •
          toRatQuaternion (pureIm t'.1.1 t'.1.2.1 t'.1.2.2) := by
    intro t'; ext <;> simp [toRatQuaternion_pureIm]
  have hcomm : β * (a.re : ℍ[ℚ]) = (a.re : ℍ[ℚ]) * β := by ext <;> simp <;> ring
  have hsc : β * (a.re : ℍ[ℚ]) * β⁻¹ = (a.re : ℍ[ℚ]) := by
    rw [hcomm, mul_assoc, mul_inv_cancel₀ hβ0, mul_one]
  rw [hv t₂, hv t₁, hconj, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hsc]

private lemma hurwitz_gen_unique {α₁ α₂ : ℍ[ℚ]} (hα₁ : α₁ ≠ 0)
    (hiff : ∀ x, (∃ q : HurwitzQuaternion, x = toRatQuaternion q * α₁) ↔
      ∃ q : HurwitzQuaternion, x = toRatQuaternion q * α₂) :
    ∃ u ∈ normShell 1, α₂ = toRatQuaternion u * α₁ := by
  obtain ⟨q₁, hq₁⟩ := (hiff α₂).mpr ⟨1, by rw [map_one, one_mul]⟩
  obtain ⟨q₂, hq₂⟩ := (hiff α₁).mp ⟨1, by rw [map_one, one_mul]⟩
  have hprod : toRatQuaternion (q₂ * q₁) * α₁ = toRatQuaternion 1 * α₁ := by
    rw [map_mul, mul_assoc, ← hq₁, ← hq₂, map_one, one_mul]
  have hq21 : q₂ * q₁ = 1 := toRatQuaternion_injective (mul_right_cancel₀ hα₁ hprod)
  have hnorm : q₂.normSq * q₁.normSq = 1 := by rw [← normSq_mul, hq21, normSq_one]
  have hnn1 := normSq_nonneg q₁; have hnn2 := normSq_nonneg q₂
  have hq1_one : q₁.normSq = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hnorm with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
  exact ⟨q₁, mem_normShell_iff.mpr (by rw [hq1_one]; rfl), hq₁⟩

private lemma exists_act_triple {m : ℕ} [NeZero m] (hm0 : 0 < m)
    (I : (quadOrder m).invertibleProperFractionalIdeals)
    (t : {t // t ∈ primThreeSquareFinset m}) :
    ∃ t' : {t // t ∈ primThreeSquareFinset m}, ∃ α : ℍ[ℚ], α ≠ 0 ∧
      (∀ x, x ∈ leftLattice hm0 I (mem_primThreeSquareFinset.mp t.2).1 ↔
        ∃ q : HurwitzQuaternion, x = toRatQuaternion q * α) ∧
      toRatQuaternion (pureIm t'.1.1 t'.1.2.1 t'.1.2.2) =
        α * toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2) * α⁻¹ := by
  obtain ⟨α, hα0, hα⟩ := exists_gen_leftLattice hm0 I t.2
  obtain ⟨t', ht', heq⟩ := exists_primTriple_of_conj hm0 t.2 hα0
    (conj_embedQuat_mem_hurwitz_iff hm0 I t.2 hα0 hα)
  exact ⟨⟨t', ht'⟩, α, hα0, hα, heq⟩

private noncomputable def actIdeal {m : ℕ} [NeZero m] (hm0 : 0 < m)
    (I : (quadOrder m).invertibleProperFractionalIdeals) :
    Quotient (unitConjSetoid m) → Quotient (unitConjSetoid m) :=
  Quotient.lift
    (fun t : {t // t ∈ primThreeSquareFinset m} ↦
      Quotient.mk (unitConjSetoid m) (Classical.choose (exists_act_triple hm0 I t)))
    (by
      intro t₁ t₂ hrel
      obtain ⟨u, hu1, hu_eq⟩ := hrel
      have hu0 : toRatQuaternion u ≠ 0 := toRatQuaternion_ne_zero_of_unit hu1
      have hinv_u : (toRatQuaternion u)⁻¹ = toRatQuaternion (star u) :=
        (toRatQuaternion_star_eq_inv hu1).symm
      obtain ⟨α₁, hα₁0, hα₁, hconj₁⟩ := Classical.choose_spec (exists_act_triple hm0 I t₁)
      obtain ⟨α₂, _, hα₂, hconj₂⟩ := Classical.choose_spec (exists_act_triple hm0 I t₂)
      have hemb_conj := embedQuat_conj hu0 hu_eq
      have hlat_eq : ∀ x, x ∈ leftLattice hm0 I (mem_primThreeSquareFinset.mp t₂.2).1 ↔
          ∃ q : HurwitzQuaternion, x = toRatQuaternion q * (α₁ * (toRatQuaternion u)⁻¹) := by
        intro x
        have h1 : ∀ y ∈ leftLattice hm0 I (mem_primThreeSquareFinset.mp t₂.2).1,
            y * toRatQuaternion u ∈ leftLattice hm0 I (mem_primThreeSquareFinset.mp t₁.2).1 := by
          intro y hy
          refine leftLattice_mul_right_mem hm0 I (fun q a haI ↦ ?_) hy
          rw [hemb_conj a, mul_assoc, mul_assoc, inv_mul_cancel₀ hu0, mul_one, ← mul_assoc,
            ← map_mul]
          exact AddSubgroup.subset_closure ⟨q * u, a, haI, rfl⟩
        have h2 : ∀ y ∈ leftLattice hm0 I (mem_primThreeSquareFinset.mp t₁.2).1,
            y * (toRatQuaternion u)⁻¹ ∈
              leftLattice hm0 I (mem_primThreeSquareFinset.mp t₂.2).1 := by
          intro y hy
          refine leftLattice_mul_right_mem hm0 I (fun q a haI ↦ ?_) hy
          have hinv_emb : embedQuat m t₁.1 (mem_primThreeSquareFinset.mp t₁.2).1 a *
              (toRatQuaternion u)⁻¹ = (toRatQuaternion u)⁻¹ *
                embedQuat m t₂.1 (mem_primThreeSquareFinset.mp t₂.2).1 a := by
            rw [hemb_conj a, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
          rw [mul_assoc, hinv_emb, ← mul_assoc, hinv_u, ← map_mul]
          exact AddSubgroup.subset_closure ⟨q * star u, a, haI, rfl⟩
        constructor
        · intro hx
          obtain ⟨q, hq⟩ := (hα₁ _).mp (h1 x hx)
          refine ⟨q, ?_⟩
          calc x = (x * toRatQuaternion u) * (toRatQuaternion u)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hu0, mul_one]
            _ = toRatQuaternion q * (α₁ * (toRatQuaternion u)⁻¹) := by rw [hq, mul_assoc]
        · rintro ⟨q, rfl⟩
          have hqM := (hα₁ (toRatQuaternion q * α₁)).mpr ⟨q, rfl⟩
          simpa only [mul_assoc] using h2 _ hqM
      obtain ⟨w, hw1, hw_eq⟩ := hurwitz_gen_unique (mul_ne_zero hα₁0 (inv_ne_zero hu0))
        (fun x ↦ (hlat_eq x).symm.trans (hα₂ x))
      apply Quotient.sound
      refine ⟨w, hw1, ?_⟩
      have hmid : (α₁ * (toRatQuaternion u)⁻¹) *
          (toRatQuaternion u * toRatQuaternion (pureIm t₁.1.1 t₁.1.2.1 t₁.1.2.2) *
            (toRatQuaternion u)⁻¹) * (α₁ * (toRatQuaternion u)⁻¹)⁻¹ =
          α₁ * toRatQuaternion (pureIm t₁.1.1 t₁.1.2.1 t₁.1.2.2) * α₁⁻¹ := by
        rw [mul_inv_rev, inv_inv]
        calc α₁ * (toRatQuaternion u)⁻¹ * (toRatQuaternion u *
                toRatQuaternion (pureIm t₁.1.1 t₁.1.2.1 t₁.1.2.2) * (toRatQuaternion u)⁻¹) *
                (toRatQuaternion u * α₁⁻¹)
            = α₁ * (((toRatQuaternion u)⁻¹ * toRatQuaternion u) *
                toRatQuaternion (pureIm t₁.1.1 t₁.1.2.1 t₁.1.2.2) *
                ((toRatQuaternion u)⁻¹ * toRatQuaternion u)) * α₁⁻¹ := by simp only [mul_assoc]
          _ = α₁ * toRatQuaternion (pureIm t₁.1.1 t₁.1.2.1 t₁.1.2.2) * α₁⁻¹ := by
                rw [inv_mul_cancel₀ hu0, one_mul, mul_one]
      rw [hconj₂, hw_eq, hu_eq, mul_inv_rev, hconj₁]
      calc toRatQuaternion w * (α₁ * (toRatQuaternion u)⁻¹) *
              (toRatQuaternion u * toRatQuaternion (pureIm t₁.1.1 t₁.1.2.1 t₁.1.2.2) *
                (toRatQuaternion u)⁻¹) *
              ((α₁ * (toRatQuaternion u)⁻¹)⁻¹ * (toRatQuaternion w)⁻¹)
          = toRatQuaternion w * ((α₁ * (toRatQuaternion u)⁻¹) *
              (toRatQuaternion u * toRatQuaternion (pureIm t₁.1.1 t₁.1.2.1 t₁.1.2.2) *
                (toRatQuaternion u)⁻¹) * (α₁ * (toRatQuaternion u)⁻¹)⁻¹) *
              (toRatQuaternion w)⁻¹ := by simp only [mul_assoc]
        _ = toRatQuaternion w * (α₁ * toRatQuaternion (pureIm t₁.1.1 t₁.1.2.1 t₁.1.2.2) * α₁⁻¹) *
              (toRatQuaternion w)⁻¹ := by rw [hmid])

private lemma leftLattice_mul_eq {m : ℕ} [NeZero m] (hm0 : 0 < m)
    (I J : (quadOrder m).invertibleProperFractionalIdeals)
    {t t₁ : {t // t ∈ primThreeSquareFinset m}} {α β : ℍ[ℚ]} (hβ0 : β ≠ 0)
    (hβ : ∀ x, x ∈ leftLattice hm0 J (mem_primThreeSquareFinset.mp t.2).1 ↔
      ∃ q : HurwitzQuaternion, x = toRatQuaternion q * β)
    (hα : ∀ x, x ∈ leftLattice hm0 I (mem_primThreeSquareFinset.mp t₁.2).1 ↔
      ∃ q : HurwitzQuaternion, x = toRatQuaternion q * α)
    (hconjβ : toRatQuaternion (pureIm t₁.1.1 t₁.1.2.1 t₁.1.2.2) =
      β * toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2) * β⁻¹) (x : ℍ[ℚ]) :
    x ∈ leftLattice hm0 (I * J) (mem_primThreeSquareFinset.mp t.2).1 ↔
      ∃ q : HurwitzQuaternion, x = toRatQuaternion q * (α * β) := by
  have hemb₁ := embedQuat_conj hβ0 hconjβ
  have hsq := (mem_primThreeSquareFinset.mp t.2).1
  constructor
  · intro hx
    refine leftLattice_induction hm0 (I * J)
      (p := fun y ↦ ∃ q : HurwitzQuaternion, y = toRatQuaternion q * (α * β)) ?_ ⟨0, by simp⟩
      (fun _ _ ⟨qu, hu⟩ ⟨qv, hv⟩ ↦ ⟨qu + qv, by rw [hu, hv, map_add, add_mul]⟩)
      (fun _ ⟨qu, hu⟩ ↦ ⟨-qu, by rw [hu, map_neg, neg_mul]⟩) hx
    intro q z hzIJ
    have hz_in : ∃ q' : HurwitzQuaternion,
        embedQuat m t.1 hsq z = toRatQuaternion q' * (α * β) := by
      refine FractionalIdeal.mul_induction_on hzIJ ?_ ?_
      · intro a haI b hbJ
        obtain ⟨q₁, hq₁⟩ := (hβ (embedQuat m t.1 hsq b)).mp
          (AddSubgroup.subset_closure ⟨1, b, hbJ, by rw [map_one, one_mul]⟩)
        obtain ⟨q₂, hq₂⟩ := (hα (embedQuat m t₁.1 (mem_primThreeSquareFinset.mp t₁.2).1 a)).mp
          (AddSubgroup.subset_closure ⟨1, a, haI, by rw [map_one, one_mul]⟩)
        rw [hemb₁ a] at hq₂
        have hβa : β * embedQuat m t.1 hsq a = toRatQuaternion q₂ * (α * β) := by
          calc β * embedQuat m t.1 hsq a
              = (β * embedQuat m t.1 hsq a * β⁻¹) * β := by
                  rw [mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
            _ = toRatQuaternion q₂ * (α * β) := by rw [hq₂, mul_assoc]
        refine ⟨q₁ * q₂, ?_⟩
        rw [mul_comm a b, map_mul, hq₁, mul_assoc, hβa, ← mul_assoc, ← map_mul]
      · rintro u v ⟨qu, hqu⟩ ⟨qv, hqv⟩
        exact ⟨qu + qv, by rw [map_add, hqu, hqv, ← add_mul, ← map_add]⟩
    obtain ⟨q', hq'⟩ := hz_in
    exact ⟨q * q', by rw [hq', ← mul_assoc, ← map_mul]⟩
  · rintro ⟨q, rfl⟩
    refine leftLattice_mul_left hm0 (I * J) hsq q ?_
    have hαM := (hα α).mpr ⟨1, by rw [map_one, one_mul]⟩
    have hβM := (hβ β).mpr ⟨1, by rw [map_one, one_mul]⟩
    refine leftLattice_mul_right_mem hm0 I (fun q₁ a haI ↦ ?_) hαM
    rw [hemb₁ a, mul_assoc, mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
    refine leftLattice_mul_left hm0 (I * J) hsq q₁ ?_
    refine leftLattice_mul_right_mem hm0 J (fun q₂ b hbJ ↦ ?_) hβM
    rw [mul_assoc, ← map_mul, mul_comm b a]
    exact AddSubgroup.subset_closure ⟨q₂, a * b, FractionalIdeal.mul_mem_mul haI hbJ, rfl⟩

private lemma actIdeal_mul {m : ℕ} [NeZero m] (hm0 : 0 < m)
    (I J : (quadOrder m).invertibleProperFractionalIdeals) (q : Quotient (unitConjSetoid m)) :
    actIdeal hm0 I (actIdeal hm0 J q) = actIdeal hm0 (I * J) q := by
  obtain ⟨t, rfl⟩ := Quotient.exists_rep q
  dsimp only [actIdeal]; rw [Quotient.lift_mk, Quotient.lift_mk, Quotient.lift_mk]
  generalize ht₁ : Classical.choose (exists_act_triple hm0 J t) = t₁
  have hspecJ := Classical.choose_spec (exists_act_triple hm0 J t)
  rw [ht₁] at hspecJ
  obtain ⟨β, hβ0, hβ, hconjβ⟩ := hspecJ
  obtain ⟨α, hα0, hα, hconjα⟩ := Classical.choose_spec (exists_act_triple hm0 I t₁)
  obtain ⟨γ, _, hγ, hconjγ⟩ := Classical.choose_spec (exists_act_triple hm0 (I * J) t)
  have hlat_mul := leftLattice_mul_eq hm0 I J hβ0 hβ hα hconjβ
  obtain ⟨w, hw1, hw_eq⟩ := hurwitz_gen_unique (mul_ne_zero hα0 hβ0)
    (fun x ↦ (hlat_mul x).symm.trans (hγ x))
  apply Quotient.sound
  refine ⟨w, hw1, ?_⟩
  rw [hconjγ, hw_eq, mul_inv_rev, mul_inv_rev, hconjα, hconjβ]
  simp only [mul_assoc]

private lemma actIdeal_princ {m : ℕ} [NeZero m] (hm0 : 0 < m)
    (μ : (QuadField m)ˣ) (q : Quotient (unitConjSetoid m)) :
    actIdeal hm0 (toPrincipalIdeal (quadOrder m).toSubalgebra (QuadField m) μ) q = q := by
  obtain ⟨t, rfl⟩ := Quotient.exists_rep q
  dsimp only [actIdeal]; rw [Quotient.lift_mk]
  set Iμ := toPrincipalIdeal (quadOrder m).toSubalgebra (QuadField m) μ
  obtain ⟨α, _, hα, hconj⟩ := Classical.choose_spec (exists_act_triple hm0 Iμ t)
  set αμ := embedQuat m t.1 (mem_primThreeSquareFinset.mp t.2).1 (μ : QuadField m)
  have hαμ0 : αμ ≠ 0 :=
    fun h0 ↦ μ.ne_zero (embedQuat_injective hm0 _ (h0.trans (map_zero _).symm))
  have hlat_princ : ∀ x, x ∈ leftLattice hm0 Iμ (mem_primThreeSquareFinset.mp t.2).1 ↔
      ∃ q : HurwitzQuaternion, x = toRatQuaternion q * αμ := by
    intro x; constructor
    · intro hx
      refine leftLattice_induction hm0 Iμ
        (p := fun y ↦ ∃ q : HurwitzQuaternion, y = toRatQuaternion q * αμ) ?_ ⟨0, by simp⟩
        (fun _ _ ⟨qu, hu⟩ ⟨qv, hv⟩ ↦ ⟨qu + qv, by rw [hu, hv, map_add, add_mul]⟩)
        (fun _ ⟨qu, hu⟩ ↦ ⟨-qu, by rw [hu, map_neg, neg_mul]⟩) hx
      intro q a ha
      dsimp only [Iμ] at ha; rw [coe_toPrincipalIdeal] at ha
      obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp ha
      obtain ⟨qr, hqr⟩ := (embedQuat_mem_hurwitz_iff hm0 t.2 (r : QuadField m)).mpr r.2
      refine ⟨q * qr, ?_⟩
      rw [Algebra.smul_def, map_mul]
      change toRatQuaternion q * (embedQuat m t.1 _ (r : QuadField m) * αμ) = _
      rw [← hqr, ← mul_assoc, ← map_mul]
    · rintro ⟨q, rfl⟩
      have hμI : (μ : QuadField m) ∈ (Iμ : FractionalIdeal (quadOrder m).toSubalgebra⁰
          (QuadField m)) := by
        rw [coe_toPrincipalIdeal]; exact FractionalIdeal.mem_spanSingleton_self _ _
      exact AddSubgroup.subset_closure ⟨q, (μ : QuadField m), hμI, rfl⟩
  obtain ⟨w, hw1, hw_eq⟩ := hurwitz_gen_unique hαμ0 (fun x ↦ (hlat_princ x).symm.trans (hα x))
  apply Quotient.sound
  have hcomm : αμ * toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2) =
      toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2) * αμ :=
    (centralizer_pureIm_iff hm0 _ αμ).mpr ⟨μ, rfl⟩
  have hfix : αμ * toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2) * αμ⁻¹ =
      toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2) := by
    rw [hcomm, mul_assoc, mul_inv_cancel₀ hαμ0, mul_one]
  have hw0 : toRatQuaternion w ≠ 0 := toRatQuaternion_ne_zero_of_unit hw1
  have hinv_w : (toRatQuaternion w)⁻¹ = toRatQuaternion (star w) :=
    (toRatQuaternion_star_eq_inv hw1).symm
  refine ⟨star w, mem_normShell_iff.mpr (by rw [normSq_star, normSq_eq_one_of_mem hw1]; rfl), ?_⟩
  rw [hconj, hw_eq, mul_inv_rev, ← hinv_w, inv_inv]
  calc toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2)
      = (toRatQuaternion w)⁻¹ * (toRatQuaternion w *
          (αμ * toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2) * αμ⁻¹) *
            (toRatQuaternion w)⁻¹) * toRatQuaternion w := by
          rw [hfix, mul_assoc, mul_assoc, inv_mul_cancel₀ hw0, mul_one, ← mul_assoc,
            inv_mul_cancel₀ hw0, one_mul]
    _ = (toRatQuaternion w)⁻¹ * (toRatQuaternion w * αμ *
          toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2) *
            (αμ⁻¹ * (toRatQuaternion w)⁻¹)) * toRatQuaternion w := by simp only [mul_assoc]

private lemma actIdeal_free {m : ℕ} [NeZero m] (hm0 : 0 < m)
    (I : (quadOrder m).invertibleProperFractionalIdeals) (q : Quotient (unitConjSetoid m))
    (hfix : actIdeal hm0 I q = q) : (quadOrder m).mkPic I = 1 := by
  obtain ⟨t, rfl⟩ := Quotient.exists_rep q
  dsimp only [actIdeal] at hfix; rw [Quotient.lift_mk] at hfix
  obtain ⟨α, hα0, hα, hconj⟩ := Classical.choose_spec (exists_act_triple hm0 I t)
  obtain ⟨u, hu1, hu_eq⟩ := Quotient.exact hfix
  have hu0 : toRatQuaternion u ≠ 0 := toRatQuaternion_ne_zero_of_unit hu1
  set α₁ := toRatQuaternion u * α
  have hα₁0 : α₁ ≠ 0 := mul_ne_zero hu0 hα0
  have hα₁_gen : ∀ x, x ∈ leftLattice hm0 I (mem_primThreeSquareFinset.mp t.2).1 ↔
      ∃ q : HurwitzQuaternion, x = toRatQuaternion q * α₁ := by
    intro x; rw [hα x]
    have hinv_u' : toRatQuaternion (star u) * toRatQuaternion u = 1 := by
      rw [toRatQuaternion_star_eq_inv hu1, inv_mul_cancel₀ hu0]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q * star u, by rw [map_mul, mul_assoc, ← mul_assoc (toRatQuaternion (star u)),
        hinv_u', one_mul]⟩
    · rintro ⟨q, rfl⟩; exact ⟨q * u, by rw [map_mul, mul_assoc]⟩
  have hcomm : α₁ * toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2) =
      toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2) * α₁ := by
    have h1 : α₁ * toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2) * α₁⁻¹ =
        toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2) := by
      rw [mul_inv_rev]
      calc toRatQuaternion u * α * toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2) *
            (α⁻¹ * (toRatQuaternion u)⁻¹)
          = toRatQuaternion u * (α * toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2) * α⁻¹) *
              (toRatQuaternion u)⁻¹ := by simp only [mul_assoc]
        _ = toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2) := by rw [← hconj, ← hu_eq]
    calc α₁ * toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2)
        = (α₁ * toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2) * α₁⁻¹) * α₁ := by
            rw [mul_assoc (α₁ * _), inv_mul_cancel₀ hα₁0, mul_one]
      _ = toRatQuaternion (pureIm t.1.1 t.1.2.1 t.1.2.2) * α₁ := by rw [h1]
  obtain ⟨μ, hμ⟩ := (centralizer_pureIm_iff hm0 _ α₁).mp hcomm
  have hμ0 : μ ≠ 0 := fun h0 ↦ hα₁0 (by rw [hμ, h0, map_zero])
  let μu : (QuadField m)ˣ := Units.mk0 μ hμ0
  have hIeq : I = toPrincipalIdeal (quadOrder m).toSubalgebra (QuadField m) μu := by
    ext z
    rw [coe_toPrincipalIdeal, FractionalIdeal.mem_spanSingleton]
    constructor
    · intro hzI
      obtain ⟨q, hq⟩ := (hα₁_gen (embedQuat m t.1 (mem_primThreeSquareFinset.mp t.2).1 z)).mp
        (AddSubgroup.subset_closure ⟨1, z, hzI, by rw [map_one, one_mul]⟩)
      have hq' : toRatQuaternion q =
          embedQuat m t.1 (mem_primThreeSquareFinset.mp t.2).1 (z * μ⁻¹) := by
        rw [map_mul, map_inv₀, ← hμ, hq, mul_assoc, mul_inv_cancel₀ hα₁0, mul_one]
      have hmem := (embedQuat_mem_hurwitz_iff hm0 t.2 (z * μ⁻¹)).mp ⟨q, hq'⟩
      refine ⟨⟨z * μ⁻¹, hmem⟩, ?_⟩
      change (z * μ⁻¹) * μ = z
      rw [mul_assoc, inv_mul_cancel₀ hμ0, mul_one]
    · rintro ⟨r, rfl⟩
      change (r : QuadField m) * μ ∈
        (I : FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m))
      have hμ_inv : ∀ b ∈ ((I⁻¹ : (quadOrder m).invertibleProperFractionalIdeals) :
          FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)),
          μ * b ∈ (quadOrder m).toSubalgebra := by
        intro b hb
        have hα₁M := (hα₁_gen α₁).mpr ⟨1, by rw [map_one, one_mul]⟩
        obtain ⟨q, hq⟩ := leftLattice_mul_embed_inv_mem_hurwitz hm0 I t.2 hα₁M hb
        rw [hμ, ← map_mul] at hq
        exact (embedQuat_mem_hurwitz_iff hm0 t.2 (μ * b)).mp ⟨q, hq⟩
      have h1 : (1 : QuadField m) ∈
          ((I⁻¹ * I : (quadOrder m).invertibleProperFractionalIdeals) :
          FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)) := by
        rw [inv_mul_cancel, Units.val_one]
        exact FractionalIdeal.one_mem_one (quadOrder m).toSubalgebra⁰
      have hμI : μ ∈ (I : FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)) := by
        have hmul : ∀ w ∈ ((I⁻¹ : (quadOrder m).invertibleProperFractionalIdeals) :
            FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)) *
            (I : FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)),
            μ * w ∈ (I : FractionalIdeal (quadOrder m).toSubalgebra⁰ (QuadField m)) := by
          intro w hw
          refine FractionalIdeal.mul_induction_on hw ?_ ?_
          · intro b hb a ha
            rw [← mul_assoc]
            exact Submodule.smul_mem
              (I : Submodule (quadOrder m).toSubalgebra (QuadField m)) ⟨μ * b, hμ_inv b hb⟩ ha
          · intro w₁ w₂ hw₁ hw₂; rw [mul_add]; exact Submodule.add_mem _ hw₁ hw₂
        simpa using hmul 1 h1
      exact Submodule.smul_mem (I : Submodule (quadOrder m).toSubalgebra (QuadField m)) r hμI
  rw [hIeq, TauCeti.GlobalNumberFields.NumberFieldOrder.mkPic, ClassGroup.mk_toPrincipalIdeal]

private lemma card_eq_card_quotient_mul {α : Type*} [Fintype α] (s : Setoid α)
    [Fintype (Quotient s)] [∀ q : Quotient s, DecidablePred fun x : α ↦ Quotient.mk s x = q]
    (k : ℕ) (hk : ∀ q : Quotient s, (Finset.univ.filter fun x : α ↦ Quotient.mk s x = q).card = k) :
    Fintype.card (Quotient s) * k = Fintype.card α := by
  classical
  have hsum : ∑ q : Quotient s,
      (Finset.univ.filter fun x : α ↦ Quotient.mk s x = q).card = Fintype.card α := by
    rw [← Finset.card_biUnion]
    · have heq : Finset.univ.biUnion (fun q : Quotient s ↦
          Finset.univ.filter fun x : α ↦ Quotient.mk s x = q) = Finset.univ := by
        ext x; simp
      rw [heq, Finset.card_univ]
    · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
      intro x h1 h2; exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [← hsum, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun q _ ↦ (hk q).symm

private lemma card_pic_dvd_primThreeSquare {m : ℕ} [NeZero m]
    (hm0 : 0 < m) (hm1 : m ≠ 1) (hm3 : m ≠ 3) :
    Nat.card (TauCeti.GlobalNumberFields.Pic (quadOrder m)) ∣
      (primThreeSquareFinset m).card := by
  classical
  let T := {t // t ∈ primThreeSquareFinset m}
  let Q := Quotient (unitConjSetoid m)
  let _ : Fintype T := inferInstance
  let _ : Finite Q := Quotient.finite _
  let _ : Fintype Q := Fintype.ofFinite Q
  have h12 : 12 * Fintype.card Q = (primThreeSquareFinset m).card := by
    have hq := card_eq_card_quotient_mul (unitConjSetoid m) 12 fun q ↦ by
      obtain ⟨t₀, rfl⟩ := Quotient.exists_rep q
      have heq : (Finset.univ.filter fun t : T ↦
          Quotient.mk (unitConjSetoid m) t = Quotient.mk (unitConjSetoid m) t₀) =
          (Finset.univ.filter fun t : T ↦ (unitConjSetoid m).r t₀ t) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
        exact ⟨fun h ↦ (unitConjSetoid m).symm h, fun h ↦ (unitConjSetoid m).symm h⟩
      rw [heq, card_unitConj_class_eq_twelve hm0 hm1 hm3 t₀]
    rw [Fintype.card_coe] at hq; linarith
  let PicG := TauCeti.GlobalNumberFields.Pic (quadOrder m)
  have hact_well : ∀ (I J : (quadOrder m).invertibleProperFractionalIdeals),
      (quadOrder m).mkPic I = (quadOrder m).mkPic J → ∀ q, actIdeal hm0 I q = actIdeal hm0 J q := by
    intro I J hIJ q
    have h1 : (quadOrder m).mkPic (I * J⁻¹) = 1 := by rw [map_mul, map_inv, hIJ, mul_inv_cancel]
    obtain ⟨μ, hμ⟩ := ClassGroup.mk_eq_one_iff_exists.mp h1
    have hIeq : I = toPrincipalIdeal (quadOrder m).toSubalgebra (QuadField m) μ * J := by
      rw [hμ, inv_mul_cancel_right]
    rw [hIeq, ← actIdeal_mul, actIdeal_princ]
  let actPic : PicG → Q → Q := fun g q ↦
    actIdeal hm0 (Classical.choose ((quadOrder m).mkPic_surjective g)) q
  have hactPic_mk : ∀ (I : (quadOrder m).invertibleProperFractionalIdeals) (q : Q),
      actPic ((quadOrder m).mkPic I) q = actIdeal hm0 I q := fun I q ↦
    hact_well _ I (Classical.choose_spec ((quadOrder m).mkPic_surjective _)) q
  have hactPic_one : ∀ q : Q, actPic 1 q = q := fun q ↦ by
    rw [show (1 : PicG) = (quadOrder m).mkPic
      (toPrincipalIdeal (quadOrder m).toSubalgebra (QuadField m) 1) from
        (ClassGroup.mk_toPrincipalIdeal (1 : (QuadField m)ˣ)).symm, hactPic_mk, actIdeal_princ]
  have hactPic_mul : ∀ (g₁ g₂ : PicG) (q : Q), actPic g₁ (actPic g₂ q) = actPic (g₁ * g₂) q := by
    intro g₁ g₂ q
    obtain ⟨I₁, rfl⟩ := (quadOrder m).mkPic_surjective g₁
    obtain ⟨I₂, rfl⟩ := (quadOrder m).mkPic_surjective g₂
    rw [hactPic_mk, hactPic_mk, ← map_mul, hactPic_mk, actIdeal_mul]
  have hactPic_inj : ∀ q : Q, Function.Injective (fun g : PicG ↦ actPic g q) := by
    intro q g₁ g₂ h
    have hfix : actPic (g₂⁻¹ * g₁) q = q := by
      dsimp only at h
      rw [← hactPic_mul, h, hactPic_mul, inv_mul_cancel, hactPic_one]
    obtain ⟨I, hI⟩ := (quadOrder m).mkPic_surjective (g₂⁻¹ * g₁)
    rw [← hI, hactPic_mk] at hfix
    exact (eq_of_inv_mul_eq_one (hI ▸ actIdeal_free hm0 I q hfix)).symm
  let _ : Fintype PicG := Fintype.ofFinite PicG
  let orbSetoid : Setoid Q :=
    { r := fun q₁ q₂ ↦ ∃ g : PicG, actPic g q₁ = q₂
      iseqv :=
        { refl := fun q ↦ ⟨1, hactPic_one q⟩
          symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, hactPic_mul, inv_mul_cancel, hactPic_one]⟩
          trans := fun ⟨g₁, h1⟩ ⟨g₂, h2⟩ ↦ ⟨g₂ * g₁, by rw [← hactPic_mul, h1, h2]⟩ } }
  let Orb := Quotient orbSetoid
  let _ : Fintype Orb := Fintype.ofFinite Orb
  have hcardQ : Fintype.card Orb * Fintype.card PicG = Fintype.card Q :=
    card_eq_card_quotient_mul orbSetoid (Fintype.card PicG) fun o ↦ by
      obtain ⟨q₀, rfl⟩ := Quotient.exists_rep o
      have heq : (Finset.univ.filter fun q : Q ↦
          Quotient.mk orbSetoid q = Quotient.mk orbSetoid q₀) =
          Finset.univ.image (fun g : PicG ↦ actPic g q₀) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Quotient.eq]
        exact ⟨fun h ↦ orbSetoid.symm h, fun h ↦ orbSetoid.symm h⟩
      rw [heq, Finset.card_image_of_injective _ (hactPic_inj q₀), Finset.card_univ]
  rw [Nat.card_eq_fintype_card]
  exact ⟨12 * Fintype.card Orb, by linarith⟩

/-- For every positive `n = s * r ^ 2` with `s` squarefree and negative fundamental discriminant
`D₀ = |(fundamentalDiscriminant (-s))| ≥ 5`, the class number `#(primitiveReducedForms D₀)`
divides `r3 n`. -/
theorem card_primitiveReducedForms_dvd_r3 {n s r : ℕ} (hn : 0 < n) (hsf : Squarefree s)
    (hnsr : n = s * r ^ 2)
    (hD5 : 5 ≤ (Multiquadratic.fundamentalDiscriminant (-(s : ℤ))).natAbs) :
    #(TauCeti.primitiveReducedForms
        (Multiquadratic.fundamentalDiscriminant (-(s : ℤ))).natAbs) ∣ r3 n := by
  set D₀ := (Multiquadratic.fundamentalDiscriminant (-(s : ℤ))).natAbs
  have hD₀_eq : D₀ = if s % 4 = 3 then s else 4 * s := by
    dsimp [D₀]; rw [Multiquadratic.fundamentalDiscriminant_def]
    by_cases h : s % 4 = 3
    · rw [ite_eq_left (by omega : (-(s : ℤ)) % 4 = 1), ite_eq_left h]; omega
    · rw [ite_eq_right (by omega : (-(s : ℤ)) % 4 ≠ 1), ite_eq_right h]; omega
  have hfund : Int.IsFundamentalDiscr (-(D₀ : ℤ)) := by
    have hneg : -(D₀ : ℤ) = Multiquadratic.fundamentalDiscriminant (-(s : ℤ)) := by
      dsimp [D₀]; rw [Multiquadratic.fundamentalDiscriminant_def]; split_ifs <;> omega
    rw [hneg]
    exact Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant
      (Int.squarefree_natCast.mpr hsf).neg
  let _ : NeZero D₀ := ⟨by omega⟩
  have hr3_sum : r3 n = ∑ d ∈ n.divisors.filter (fun d ↦ d ^ 2 ∣ n),
      (primThreeSquareFinset (n / d ^ 2)).card := by
    rw [r3_def]
    let f : ℤ × ℤ × ℤ → ℕ := fun t ↦ Int.gcd t.1 (Int.gcd t.2.1 t.2.2)
    have hpart : threeSquareFinset n =
        (n.divisors.filter fun d ↦ d ^ 2 ∣ n).biUnion (fun d ↦
          (threeSquareFinset n).filter fun t ↦ f t = d) := by
      ext t; simp only [Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · intro ht
        have hsq := mem_threeSquareFinset.mp ht
        set g := f t
        obtain ⟨hg1, hg2, hg3⟩ := gcd3_dvd t.1 t.2.1 t.2.2
        have hgsq : g ^ 2 ∣ n := by
          have : (g : ℤ) ^ 2 ∣ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 :=
            dvd_add (dvd_add (pow_dvd_pow_of_dvd hg1 2) (pow_dvd_pow_of_dvd hg2 2))
              (pow_dvd_pow_of_dvd hg3 2)
          rw [hsq] at this; exact_mod_cast this
        exact ⟨g, ⟨⟨dvd_trans (dvd_pow_self g two_ne_zero) hgsq, hn.ne'⟩, hgsq⟩, ht, rfl⟩
      · rintro ⟨_, _, ht, _⟩; exact ht
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_dvd : d ^ 2 ∣ n := (Finset.mem_filter.mp hd).2
      have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, zero_pow two_ne_zero, zero_dvd_iff] at hd_dvd; omega
      have hd0 : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_pos.ne'
      refine Finset.card_bij
        (fun t _ ↦ (t.1 / (d : ℤ), t.2.1 / (d : ℤ), t.2.2 / (d : ℤ))) ?_ ?_ ?_
      · intro t ht
        obtain ⟨htn, hft⟩ := Finset.mem_filter.mp ht
        have hsq := mem_threeSquareFinset.mp htn
        obtain ⟨hd1, hd2, hd3⟩ := gcd3_dvd t.1 t.2.1 t.2.2
        change (f t : ℤ) ∣ _ at hd1 hd2 hd3; rw [hft] at hd1 hd2 hd3
        obtain ⟨x', hx'⟩ := hd1; obtain ⟨y', hy'⟩ := hd2; obtain ⟨z', hz'⟩ := hd3
        rw [mem_primThreeSquareFinset]
        simp only [hx', hy', hz', Int.mul_ediv_cancel_left _ hd0]
        refine ⟨?_, ?_⟩
        · have hdiv : ((n / d ^ 2 : ℕ) : ℤ) * (d : ℤ) ^ 2 = (n : ℤ) := by
            exact_mod_cast Nat.div_mul_cancel hd_dvd
          have : (d : ℤ) ^ 2 * (x' ^ 2 + y' ^ 2 + z' ^ 2) =
              (d : ℤ) ^ 2 * ((n / d ^ 2 : ℕ) : ℤ) := by
            rw [hx', hy', hz'] at hsq; linear_combination hsq - hdiv
          exact mul_left_cancel₀ (pow_ne_zero 2 hd0) this
        · have hmul_gcd : d * Int.gcd x' (Int.gcd y' z') = d := by
            have h1 : Int.gcd ((d : ℤ) * y') ((d : ℤ) * z') = d * Int.gcd y' z' := by
              simpa [Int.gcd, Int.natAbs_mul] using Nat.gcd_mul_left d y'.natAbs z'.natAbs
            have h2 : Int.gcd ((d : ℤ) * x') ((d * Int.gcd y' z' : ℕ) : ℤ) =
                d * Int.gcd x' (Int.gcd y' z') := by
              simpa [Int.gcd, Int.natAbs_mul] using Nat.gcd_mul_left d x'.natAbs (Int.gcd y' z')
            rw [← h2, ← h1, ← hx', ← hy', ← hz']; exact hft
          exact mul_left_cancel₀ hd_pos.ne' (hmul_gcd.trans (mul_one d).symm)
      · intro t₁ ht₁ t₂ ht₂ heq
        have hf1 := (Finset.mem_filter.mp ht₁).2; have hf2 := (Finset.mem_filter.mp ht₂).2
        obtain ⟨h11, h12, h13⟩ := gcd3_dvd t₁.1 t₁.2.1 t₁.2.2
        change (f t₁ : ℤ) ∣ _ at h11 h12 h13; rw [hf1] at h11 h12 h13
        obtain ⟨h21, h22, h23⟩ := gcd3_dvd t₂.1 t₂.2.1 t₂.2.2
        change (f t₂ : ℤ) ∣ _ at h21 h22 h23; rw [hf2] at h21 h22 h23
        have e1 := congrArg ((d : ℤ) * ·) (Prod.mk.inj heq).1
        have e2 := congrArg ((d : ℤ) * ·) (Prod.mk.inj (Prod.mk.inj heq).2).1
        have e3 := congrArg ((d : ℤ) * ·) (Prod.mk.inj (Prod.mk.inj heq).2).2
        rw [Int.mul_ediv_cancel' h11, Int.mul_ediv_cancel' h21] at e1
        rw [Int.mul_ediv_cancel' h12, Int.mul_ediv_cancel' h22] at e2
        rw [Int.mul_ediv_cancel' h13, Int.mul_ediv_cancel' h23] at e3
        exact Prod.ext e1 (Prod.ext e2 e3)
      · intro t' ht'
        obtain ⟨hsq', hgcd'⟩ := mem_primThreeSquareFinset.mp ht'
        refine ⟨((d : ℤ) * t'.1, (d : ℤ) * t'.2.1, (d : ℤ) * t'.2.2), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨mem_threeSquareFinset.mpr ?_, ?_⟩
          · have hdiv : ((n / d ^ 2 : ℕ) : ℤ) * (d : ℤ) ^ 2 = (n : ℤ) := by
              exact_mod_cast Nat.div_mul_cancel hd_dvd
            linear_combination (d : ℤ) ^ 2 * hsq' + hdiv
          · have h1 : Int.gcd ((d : ℤ) * t'.2.1) ((d : ℤ) * t'.2.2) =
                d * Int.gcd t'.2.1 t'.2.2 := by
              simpa [Int.gcd, Int.natAbs_mul] using Nat.gcd_mul_left d t'.2.1.natAbs t'.2.2.natAbs
            have h2 : Int.gcd ((d : ℤ) * t'.1) ((d * Int.gcd t'.2.1 t'.2.2 : ℕ) : ℤ) =
                d * Int.gcd t'.1 (Int.gcd t'.2.1 t'.2.2) := by
              simpa [Int.gcd, Int.natAbs_mul] using
                Nat.gcd_mul_left d t'.1.natAbs (Int.gcd t'.2.1 t'.2.2)
            dsimp [f]; rw [h1, h2, hgcd', mul_one]
        · exact Prod.ext (Int.mul_ediv_cancel_left _ hd0)
            (Prod.ext (Int.mul_ediv_cancel_left _ hd0) (Int.mul_ediv_cancel_left _ hd0))
    · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
      intro t h1 h2
      exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hr3_sum]
  refine Finset.dvd_sum fun d hd ↦ ?_
  have hd_dvd : d ^ 2 ∣ n := (Finset.mem_filter.mp hd).2
  set m := n / d ^ 2
  have hd0 : d ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero, zero_dvd_iff] at hd_dvd; omega
  have hm0 : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (pow_pos (Nat.pos_of_ne_zero hd0) 2)
  let _ : NeZero m := ⟨hm0.ne'⟩
  have hmul_m : m * d ^ 2 = s * r ^ 2 := (Nat.div_mul_cancel hd_dvd).trans hnsr
  have hd_r : d ∣ r := by
    have hsq_r : d ^ 2 ∣ s * r ^ 2 := hnsr ▸ hd_dvd
    have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero, mul_zero] at hnsr; omega
    have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hnsr; omega
    rw [← Nat.factorization_le_iff_dvd hd0 hr0]; intro p
    by_cases hp : p.Prime
    · have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd0)
        (mul_ne_zero hs0 (pow_ne_zero 2 hr0))).mpr hsq_r p
      rw [Nat.factorization_pow, Nat.factorization_mul hs0 (pow_ne_zero 2 hr0),
        Nat.factorization_pow] at hle
      simp only [Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hle
      have hsf_le : s.factorization p ≤ 1 := by
        by_contra hgt
        exact hp.not_isUnit (hsf p (by simpa [sq] using
          (hp.pow_dvd_iff_le_factorization hs0).mpr (show 2 ≤ s.factorization p by omega)))
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨k, hk⟩ := hd_r
  have hm_sk : m = s * k ^ 2 := by
    rw [hk, mul_pow] at hmul_m
    exact mul_right_cancel₀ (pow_ne_zero 2 hd0) (by linarith)
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, mul_zero] at hm_sk; omega
  have hm1 : m ≠ 1 := fun h1 ↦ by
    rw [h1] at hm_sk; rw [(mul_eq_one.mp hm_sk.symm).1] at hD₀_eq; simp at hD₀_eq; omega
  have hm3 : m ≠ 3 := fun h3 ↦ by
    rw [h3] at hm_sk
    have hk1 : k = 1 := by
      have : k ^ 2 ≤ 3 := Nat.le_of_dvd (by decide) ⟨s, by linarith⟩; nlinarith
    rw [hk1, one_pow, mul_one] at hm_sk; rw [← hm_sk] at hD₀_eq; simp at hD₀_eq; omega
  have hord_eq : ∃ c : ℕ, 0 < c ∧ ordDiscr m = c ^ 2 * D₀ := by
    by_cases hs3 : s % 4 = 3
    · rw [ite_eq_left hs3] at hD₀_eq
      by_cases hm3' : m % 4 = 3
      · refine ⟨k, hk0, ?_⟩; dsimp [ordDiscr]; rw [ite_eq_left hm3', hm_sk, hD₀_eq]; ring
      · refine ⟨2 * k, by omega, ?_⟩; dsimp [ordDiscr]; rw [ite_eq_right hm3', hm_sk, hD₀_eq]; ring
    · rw [ite_eq_right hs3] at hD₀_eq
      have hm3' : m % 4 ≠ 3 := by
        have hk2 : k ^ 2 % 4 = 0 ∨ k ^ 2 % 4 = 1 := by
          rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> [left; right] <;> ring_nf <;> omega
        rw [hm_sk, Nat.mul_mod]; rcases hk2 with h | h <;> rw [h] <;> omega
      refine ⟨k, hk0, ?_⟩; dsimp [ordDiscr]; rw [ite_eq_right hm3', hm_sk, hD₀_eq]; ring
  obtain ⟨c, hc0, hord_c⟩ := hord_eq
  have hcQ0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc0.ne'
  have hcast : (((-(ordDiscr m : ℤ) : ℤ) : ℚ)) =
      ((Units.mk0 (c : ℚ) hcQ0 : ℚˣ) : ℚ) ^ 2 * (((-(D₀ : ℤ) : ℤ) : ℚ)) := by
    simp only [Units.val_mk0, hord_c]; push_cast; ring
  have hcard_eq : Nat.card (ClassGroup (𝓞 (QuadField m))) =
      #(TauCeti.primitiveReducedForms D₀) := by
    let e :=
      (QuadraticAlgebra.smulOmegaEquiv (Units.mk0 (c : ℚ) hcQ0) hcast).toRingEquiv.classGroupEquiv
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ← NumberField.classNumber,
      TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms D₀ hfund]
  have hdvd_pic : Nat.card (ClassGroup (𝓞 (QuadField m))) ∣
      Nat.card (TauCeti.GlobalNumberFields.Pic (quadOrder m)) := by
    have hle : (quadOrder m).toSubalgebra ≤
        (TauCeti.GlobalNumberFields.maximalNumberFieldOrder (QuadField m)).toSubalgebra :=
      (quadOrder m).le_ringOfIntegers.trans_eq
        (TauCeti.GlobalNumberFields.maximalNumberFieldOrder_toSubalgebra (QuadField m)).symm
    have h1 := TauCeti.GlobalNumberFields.NumberFieldOrder.card_pic_dvd_of_le hle
    rwa [Nat.card_congr
      (TauCeti.GlobalNumberFields.maximalOrderPicEquiv (QuadField m)).toEquiv] at h1
  exact hcard_eq ▸ dvd_trans hdvd_pic (card_pic_dvd_primThreeSquare hm0 hm1 hm3)

end TauCeti.GaussThreeSquares
