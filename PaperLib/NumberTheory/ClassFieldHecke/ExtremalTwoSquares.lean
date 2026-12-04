module

public import PaperLib.NumberTheory.ModularForms.JacobiForms.ExtremalMoments
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Jacobi's Two-Squares Theorem in `ℤ⟦X⟧`

Purely algebraic, zero-analysis proof of Jacobi's two-squares theorem
`svTheta3Series ^ 2 = 1 + 4 * svChi4Lambert` via first-quadrant factorization in `GaussianInt`.
-/

@[expose] public section

open scoped Finset PowerSeries

namespace TauCeti

/-! ## Section 1: Non-Principal Character mod 4 and First-Quadrant Gaussian Integers -/

/-- Non-principal Dirichlet character $\chi_{-4}$ on $\mathbb{N}$. -/
def chi4 (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

theorem chi4_def (n : ℕ) :
    chi4 n = if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := rfl

@[simp]
theorem chi4_zero : chi4 0 = 0 := rfl

@[simp]
theorem chi4_one : chi4 1 = 1 := rfl

theorem chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  have hn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  unfold chi4
  have hmod : (m * n) % 4 = (m % 4 * (n % 4)) % 4 := Nat.mul_mod m n 4
  rcases hm with hm | hm | hm | hm <;> rcases hn with hn | hn | hn | hn <;>
    simp [hmod, hm, hn]

/-- Predicate for the strict first quadrant $\mathrm{Re}(z) > 0, \, \mathrm{Im}(z) \ge 0$. -/
private def isFirstQuad (z : GaussianInt) : Prop :=
  0 < z.re ∧ 0 ≤ z.im

/-- Rotate a nonzero Gaussian integer into the first quadrant by multiplying by a unit in
$\{1, i, -1, -i\}$. -/
private def alignFirstQuad (z : GaussianInt) : GaussianInt :=
  if 0 < z.re ∧ 0 ≤ z.im then z
  else if z.re ≤ 0 ∧ 0 < z.im then ⟨z.im, -z.re⟩
  else if z.re < 0 ∧ z.im ≤ 0 then ⟨-z.re, -z.im⟩
  else ⟨-z.im, z.re⟩

private theorem isFirstQuad_alignFirstQuad {z : GaussianInt} (hz : z ≠ 0) :
    isFirstQuad (alignFirstQuad z) := by
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (Zsqrtd.ext h.1 h.2)
  unfold alignFirstQuad isFirstQuad
  split_ifs with h1 h2 h3 <;> (try simp) <;> omega

private theorem alignFirstQuad_of_isFirstQuad {z : GaussianInt} (hz : isFirstQuad z) :
    alignFirstQuad z = z := by
  unfold alignFirstQuad
  simp only [hz.1, hz.2, and_self, ↓reduceIte]

private theorem norm_alignFirstQuad (z : GaussianInt) :
    (alignFirstQuad z).norm = z.norm := by
  unfold alignFirstQuad
  split_ifs <;> simp [Zsqrtd.norm_def] <;> ring

private theorem unit_i : IsUnit (⟨0, 1⟩ : GaussianInt) :=
  ⟨⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> simp, by ext <;> simp⟩, rfl⟩

private theorem unit_neg_i : IsUnit (⟨0, -1⟩ : GaussianInt) :=
  ⟨⟨⟨0, -1⟩, ⟨0, 1⟩, by ext <;> simp, by ext <;> simp⟩, rfl⟩

private theorem unit_neg_one : IsUnit (-1 : GaussianInt) :=
  ⟨⟨-1, -1, by ring, by ring⟩, rfl⟩

private theorem associated_alignFirstQuad (z : GaussianInt) :
    Associated z (alignFirstQuad z) := by
  unfold alignFirstQuad
  split_ifs with h1 h2 h3
  · exact Associated.refl z
  · refine ⟨unit_neg_i.unit, ?_⟩
    ext <;> simp
  · refine ⟨unit_neg_one.unit, ?_⟩
    ext <;> simp
  · refine ⟨unit_i.unit, ?_⟩
    ext <;> simp

private theorem zsqrtd_norm_pow (z : GaussianInt) (e : ℕ) : (z ^ e).norm = z.norm ^ e := by
  induction e with
  | zero => simp [Zsqrtd.norm_def]
  | succ e ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

private theorem zsqrtd_mul_star (z : GaussianInt) : z * star z = (z.norm : GaussianInt) := by
  ext <;> simp [Zsqrtd.norm_def]
  ring

private theorem eq_of_isFirstQuad_of_associated {z w : GaussianInt}
    (hz : isFirstQuad z) (hw : isFirstQuad w) (h : Associated z w) : z = w := by
  obtain ⟨u, rfl⟩ := h
  have hu_norm : (u : GaussianInt).norm = 1 := by
    have hmul : (u : GaussianInt).norm * (↑u⁻¹ : GaussianInt).norm = 1 := by
      rw [← Zsqrtd.norm_mul, Units.mul_inv, Zsqrtd.norm_one]
    have hnn1 : 0 ≤ (u : GaussianInt).norm := GaussianInt.norm_nonneg _
    have hnn2 : 0 ≤ (↑u⁻¹ : GaussianInt).norm := GaussianInt.norm_nonneg _
    have hpos2 : 1 ≤ (↑u⁻¹ : GaussianInt).norm := by
      by_contra hle
      have h0 : (↑u⁻¹ : GaussianInt).norm = 0 := by omega
      rw [h0, mul_zero] at hmul; omega
    nlinarith
  have hsq : (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 = 1 := by
    simpa [Zsqrtd.norm_def, sq] using hu_norm
  have hre : (u : GaussianInt).re = 1 ∨ (u : GaussianInt).re = -1 ∨
      (u : GaussianInt).re = 0 := by
    have h1 : -1 ≤ (u : GaussianInt).re := by nlinarith
    have h2 : (u : GaussianInt).re ≤ 1 := by nlinarith
    omega
  have him : (u : GaussianInt).im = 1 ∨ (u : GaussianInt).im = -1 ∨
      (u : GaussianInt).im = 0 := by
    have h1 : -1 ≤ (u : GaussianInt).im := by nlinarith
    have h2 : (u : GaussianInt).im ≤ 1 := by nlinarith
    omega
  unfold isFirstQuad at hz hw
  rcases hre with hre | hre | hre <;> rcases him with him | him | him
  · nlinarith
  · nlinarith
  · have hu1 : (u : GaussianInt) = 1 := Zsqrtd.ext hre him
    rw [hu1, mul_one]
  · nlinarith
  · nlinarith
  · have : (z * ↑u).re = -z.re := by simp [hre, him]
    omega
  · have h1 : (z * ↑u).re = -z.im := by simp [hre, him]
    omega
  · have h2 : (z * ↑u).im = -z.re := by simp [hre, him]
    omega
  · nlinarith

private theorem alignFirstQuad_eq_of_associated {z w : GaussianInt} (h : Associated z w) :
    alignFirstQuad z = alignFirstQuad w := by
  by_cases hz : z = 0
  · subst hz
    obtain ⟨u, hu⟩ := h
    have hw : w = 0 := by simpa using hu.symm
    subst hw; rfl
  · have hw : w ≠ 0 := by
      intro h0; subst h0
      obtain ⟨u, hu⟩ := h.symm
      exact hz (by simpa using hu.symm)
    exact eq_of_isFirstQuad_of_associated
      (isFirstQuad_alignFirstQuad hz) (isFirstQuad_alignFirstQuad hw)
      ((associated_alignFirstQuad z).symm.trans (h.trans (associated_alignFirstQuad w)))

/-- Finite set of first-quadrant Gaussian integers of norm `n`. -/
private def firstQuadFinset (n : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (0 : ℤ) n).image
      fun p ↦ (⟨p.1, p.2⟩ : GaussianInt)).filter fun z ↦ z.norm = (n : ℤ)

private theorem mem_firstQuadFinset_iff {n : ℕ} {z : GaussianInt} :
    z ∈ firstQuadFinset n ↔ isFirstQuad z ∧ z.norm = (n : ℤ) := by
  simp only [firstQuadFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_Icc, isFirstQuad]
  constructor
  · rintro ⟨⟨⟨a, b⟩, ⟨⟨ha1, _⟩, ⟨hb0, _⟩⟩, rfl⟩, hnorm⟩
    exact ⟨⟨by dsimp; omega, hb0⟩, hnorm⟩
  · rintro ⟨⟨hre, him⟩, hnorm⟩
    refine ⟨⟨(z.re, z.im), ⟨⟨by omega, ?_⟩, ⟨him, ?_⟩⟩,
      Zsqrtd.ext rfl rfl⟩, hnorm⟩
    · have hsq : z.re ^ 2 + z.im ^ 2 = (n : ℤ) := by simpa [Zsqrtd.norm_def, sq] using hnorm
      nlinarith
    · have hsq : z.re ^ 2 + z.im ^ 2 = (n : ℤ) := by simpa [Zsqrtd.norm_def, sq] using hnorm
      nlinarith

/-- Multiplicativity of the number of first-quadrant Gaussian integers of norm `n`. -/
private theorem firstQuadFinset_card_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m n) :
    (firstQuadFinset (m * n)).card = (firstQuadFinset m).card * (firstQuadFinset n).card := by
  have hcopG : IsCoprime (m : GaussianInt) (n : GaussianInt) := by
    have hZ : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    simpa using hZ.map (Int.castRingHom GaussianInt)
  have hprod : (firstQuadFinset m ×ˢ firstQuadFinset n).card =
      (firstQuadFinset m).card * (firstQuadFinset n).card :=
    Finset.card_product _ _
  rw [← hprod]
  symm
  refine Finset.card_bij (fun p _ ↦ alignFirstQuad (p.1 * p.2)) ?_ ?_ ?_
  · intro ⟨z, w⟩ hp
    rw [Finset.mem_product, mem_firstQuadFinset_iff, mem_firstQuadFinset_iff] at hp
    rw [mem_firstQuadFinset_iff]
    have hnorm : (z * w).norm = ((m * n : ℕ) : ℤ) := by
      rw [Zsqrtd.norm_mul, hp.1.2, hp.2.2, Nat.cast_mul]
    have hne : z * w ≠ 0 := by
      intro h0
      have : (z * w).norm = 0 := by rw [h0, Zsqrtd.norm_zero]
      have hpos : (0 : ℤ) < ((m * n : ℕ) : ℤ) := by positivity
      omega
    exact ⟨isFirstQuad_alignFirstQuad hne, (norm_alignFirstQuad _).trans hnorm⟩
  · intro ⟨z₁, w₁⟩ hp₁ ⟨z₂, w₂⟩ hp₂ hEq
    rw [Finset.mem_product, mem_firstQuadFinset_iff, mem_firstQuadFinset_iff] at hp₁ hp₂
    have hassoc : Associated (z₁ * w₁) (z₂ * w₂) :=
      (associated_alignFirstQuad _).trans (hEq ▸ (associated_alignFirstQuad _).symm)
    have hz1_dvd_m : z₁ ∣ (m : GaussianInt) := ⟨star z₁, by
      rw [zsqrtd_mul_star, hp₁.1.2]; norm_cast⟩
    have hw2_dvd_n : w₂ ∣ (n : GaussianInt) := ⟨star w₂, by
      rw [zsqrtd_mul_star, hp₂.2.2]; norm_cast⟩
    have hcop12 : IsCoprime z₁ w₂ := by
      obtain ⟨u, v, huv⟩ := hcopG
      obtain ⟨q1, hq1⟩ := hz1_dvd_m
      obtain ⟨q2, hq2⟩ := hw2_dvd_n
      exact ⟨u * q1, v * q2, by
        calc u * q1 * z₁ + v * q2 * w₂
            = u * (z₁ * q1) + v * (w₂ * q2) := by ring
          _ = u * (m : GaussianInt) + v * (n : GaussianInt) := by rw [← hq1, ← hq2]
          _ = 1 := huv⟩
    have hz1_dvd : z₁ ∣ z₂ :=
      hcop12.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right z₁ w₁) hassoc.dvd)
    obtain ⟨q, hq⟩ := hz1_dvd
    have hqnorm : q.norm = 1 := by
      have := congrArg Zsqrtd.norm hq
      rw [Zsqrtd.norm_mul, hp₁.1.2, hp₂.1.2] at this
      have hmpos : (0 : ℤ) < (m : ℤ) := by positivity
      nlinarith
    have hqunit : IsUnit q := isUnit_iff_exists_inv.mpr ⟨star q, by
      rw [zsqrtd_mul_star, hqnorm]; simp⟩
    have hz_eq : z₁ = z₂ :=
      eq_of_isFirstQuad_of_associated hp₁.1.1 hp₂.1.1 ⟨hqunit.unit, hq.symm⟩
    subst hz_eq
    have hz_ne : z₁ ≠ 0 := by
      intro h0; rw [h0, Zsqrtd.norm_zero] at hp₁; omega
    have hw_assoc : Associated w₁ w₂ := by
      obtain ⟨u, hu⟩ := hassoc
      refine ⟨u, mul_left_cancel₀ hz_ne ?_⟩
      simpa [mul_assoc] using hu
    have hw_eq : w₁ = w₂ := eq_of_isFirstQuad_of_associated hp₁.2.1 hp₂.2.1 hw_assoc
    exact Prod.ext rfl hw_eq
  · intro u hu
    rw [mem_firstQuadFinset_iff] at hu
    set g1 := EuclideanDomain.gcd u (m : GaussianInt)
    set g2 := EuclideanDomain.gcd u (n : GaussianInt)
    have hg1_u : g1 ∣ u := EuclideanDomain.gcd_dvd_left u _
    have hg1_m : g1 ∣ (m : GaussianInt) := EuclideanDomain.gcd_dvd_right u _
    have hg2_u : g2 ∣ u := EuclideanDomain.gcd_dvd_left u _
    have hg2_n : g2 ∣ (n : GaussianInt) := EuclideanDomain.gcd_dvd_right u _
    have hcop12 : IsCoprime g1 g2 := by
      obtain ⟨a, b, hab⟩ := hcopG
      obtain ⟨q1, hq1⟩ := hg1_m
      obtain ⟨q2, hq2⟩ := hg2_n
      exact ⟨a * q1, b * q2, by
        calc a * q1 * g1 + b * q2 * g2
            = a * (g1 * q1) + b * (g2 * q2) := by ring
          _ = a * (m : GaussianInt) + b * (n : GaussianInt) := by rw [← hq1, ← hq2]
          _ = 1 := hab⟩
    have hg12_dvd_u : g1 * g2 ∣ u := hcop12.mul_dvd hg1_u hg2_u
    have hu_dvd_mn : u ∣ (m : GaussianInt) * (n : GaussianInt) := ⟨star u, by
      rw [zsqrtd_mul_star, hu.2]; push_cast; rfl⟩
    have hu_dvd_g12 : u ∣ g1 * g2 := by
      have h1 := EuclideanDomain.gcd_eq_gcd_ab u (m : GaussianInt)
      have h2 := EuclideanDomain.gcd_eq_gcd_ab u (n : GaussianInt)
      change g1 = u * _ + (m : GaussianInt) * _ at h1
      change g2 = u * _ + (n : GaussianInt) * _ at h2
      rw [h1, h2]
      have hexp : (u * EuclideanDomain.gcdA u (m : GaussianInt) +
          (m : GaussianInt) * EuclideanDomain.gcdB u (m : GaussianInt)) *
          (u * EuclideanDomain.gcdA u (n : GaussianInt) +
          (n : GaussianInt) * EuclideanDomain.gcdB u (n : GaussianInt)) =
        u * (u * EuclideanDomain.gcdA u (m : GaussianInt) *
            EuclideanDomain.gcdA u (n : GaussianInt) +
          EuclideanDomain.gcdA u (m : GaussianInt) * (n : GaussianInt) *
            EuclideanDomain.gcdB u (n : GaussianInt) +
          (m : GaussianInt) * EuclideanDomain.gcdB u (m : GaussianInt) *
            EuclideanDomain.gcdA u (n : GaussianInt)) +
        ((m : GaussianInt) * (n : GaussianInt)) *
          (EuclideanDomain.gcdB u (m : GaussianInt) *
            EuclideanDomain.gcdB u (n : GaussianInt)) := by
        ring
      rw [hexp]
      exact dvd_add (dvd_mul_right u _) (dvd_mul_of_dvd_left hu_dvd_mn _)
    have hassoc_u : Associated (g1 * g2) u := associated_of_dvd_dvd hg12_dvd_u hu_dvd_g12
    have hnorm_prod : g1.norm * g2.norm = ((m * n : ℕ) : ℤ) := by
      obtain ⟨v, hv⟩ := hassoc_u
      have hv_norm : (v : GaussianInt).norm = 1 := by
        have hmul : (v : GaussianInt).norm * (↑v⁻¹ : GaussianInt).norm = 1 := by
          rw [← Zsqrtd.norm_mul, Units.mul_inv, Zsqrtd.norm_one]
        have h1 := GaussianInt.norm_nonneg (v : GaussianInt)
        have h2 := GaussianInt.norm_nonneg (↑v⁻¹ : GaussianInt)
        have hpos2 : 1 ≤ (↑v⁻¹ : GaussianInt).norm := by
          by_contra hle
          have h0 : (↑v⁻¹ : GaussianInt).norm = 0 := by omega
          rw [h0, mul_zero] at hmul; omega
        nlinarith
      have h := congrArg Zsqrtd.norm hv
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, hv_norm, mul_one, hu.2] at h
      exact h
    have hnorm1_dvd : g1.norm.natAbs ∣ m * m := by
      obtain ⟨q, hq⟩ := hg1_m
      have := congrArg Zsqrtd.norm hq
      rw [Zsqrtd.norm_mul] at this
      have hm_norm : (m : GaussianInt).norm = ((m * m : ℕ) : ℤ) := by
        simp [Zsqrtd.norm_def]
      rw [hm_norm] at this
      exact ⟨q.norm.natAbs, by
        have h1 := GaussianInt.norm_nonneg g1
        have h2 := GaussianInt.norm_nonneg q
        zify; rw [abs_of_nonneg h1, abs_of_nonneg h2]; exact this⟩
    have hnorm2_dvd : g2.norm.natAbs ∣ n * n := by
      obtain ⟨q, hq⟩ := hg2_n
      have := congrArg Zsqrtd.norm hq
      rw [Zsqrtd.norm_mul] at this
      have hn_norm : (n : GaussianInt).norm = ((n * n : ℕ) : ℤ) := by
        simp [Zsqrtd.norm_def]
      rw [hn_norm] at this
      exact ⟨q.norm.natAbs, by
        have h1 := GaussianInt.norm_nonneg g2
        have h2 := GaussianInt.norm_nonneg q
        zify; rw [abs_of_nonneg h1, abs_of_nonneg h2]; exact this⟩
    have hnat_prod : g1.norm.natAbs * g2.norm.natAbs = m * n := by
      have h1 := GaussianInt.norm_nonneg g1
      have h2 := GaussianInt.norm_nonneg g2
      zify; rw [abs_of_nonneg h1, abs_of_nonneg h2]; exact hnorm_prod
    have hcop_mm_nn : Nat.Coprime (m * m) (n * n) :=
      (hcop.mul_left hcop).mul_right (hcop.mul_left hcop)
    have h1_dvd_m : g1.norm.natAbs ∣ m := by
      have hcop1n : Nat.Coprime g1.norm.natAbs n :=
        (Nat.Coprime.coprime_dvd_left hnorm1_dvd
          (Nat.Coprime.coprime_dvd_right (dvd_mul_left n n) hcop_mm_nn))
      exact hcop1n.dvd_of_dvd_mul_right ⟨g2.norm.natAbs, hnat_prod.symm⟩
    have h2_dvd_n : g2.norm.natAbs ∣ n := by
      have hcop2m : Nat.Coprime g2.norm.natAbs m :=
        (Nat.Coprime.coprime_dvd_left hnorm2_dvd
          (Nat.Coprime.coprime_dvd_right (dvd_mul_left m m) hcop_mm_nn.symm))
      exact hcop2m.dvd_of_dvd_mul_left
        ⟨g1.norm.natAbs, hnat_prod.symm.trans (mul_comm _ _)⟩
    have h1_eq : g1.norm = (m : ℤ) := by
      have hle1 : g1.norm.natAbs ≤ m := Nat.le_of_dvd (by omega) h1_dvd_m
      have hle2 : g2.norm.natAbs ≤ n := Nat.le_of_dvd (by omega) h2_dvd_n
      have heq1 : g1.norm.natAbs = m := by
        by_contra hne
        have hlt : g1.norm.natAbs * g2.norm.natAbs < m * n :=
          calc g1.norm.natAbs * g2.norm.natAbs
              ≤ g1.norm.natAbs * n := Nat.mul_le_mul_left _ hle2
            _ < m * n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      have hnn := GaussianInt.norm_nonneg g1
      omega
    have h2_eq : g2.norm = (n : ℤ) := by
      have hle1 : g1.norm.natAbs ≤ m := Nat.le_of_dvd (by omega) h1_dvd_m
      have hle2 : g2.norm.natAbs ≤ n := Nat.le_of_dvd (by omega) h2_dvd_n
      have heq2 : g2.norm.natAbs = n := by
        by_contra hne
        have hlt : g1.norm.natAbs * g2.norm.natAbs < m * n :=
          calc g1.norm.natAbs * g2.norm.natAbs
              ≤ m * g2.norm.natAbs := Nat.mul_le_mul_right _ hle1
            _ < m * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      have hnn := GaussianInt.norm_nonneg g2
      omega
    have hg1_ne : g1 ≠ 0 := fun h0 ↦ by rw [h0, Zsqrtd.norm_zero] at h1_eq; omega
    have hg2_ne : g2 ≠ 0 := fun h0 ↦ by rw [h0, Zsqrtd.norm_zero] at h2_eq; omega
    refine ⟨(alignFirstQuad g1, alignFirstQuad g2), ?_, ?_⟩
    · rw [Finset.mem_product, mem_firstQuadFinset_iff, mem_firstQuadFinset_iff]
      exact ⟨⟨isFirstQuad_alignFirstQuad hg1_ne, (norm_alignFirstQuad g1).trans h1_eq⟩,
        ⟨isFirstQuad_alignFirstQuad hg2_ne, (norm_alignFirstQuad g2).trans h2_eq⟩⟩
    · have hassoc_all : Associated (alignFirstQuad g1 * alignFirstQuad g2) u :=
        ((associated_alignFirstQuad g1).symm.mul_mul (associated_alignFirstQuad g2).symm).trans
          hassoc_u
      rw [alignFirstQuad_eq_of_associated hassoc_all, alignFirstQuad_of_isFirstQuad hu.1]

private theorem firstQuadFinset_card_two_pow (e : ℕ) :
    (firstQuadFinset (2 ^ e)).card = 1 := by
  have hassoc : ∀ (e : ℕ) (z : GaussianInt), z.norm = ((2 ^ e : ℕ) : ℤ) →
      Associated z ((⟨1, 1⟩ : GaussianInt) ^ e) := by
    intro e
    induction e with
    | zero =>
      intro z hz
      have hu : IsUnit z := isUnit_iff_exists_inv.mpr ⟨star z, by
        rw [zsqrtd_mul_star, hz]; simp⟩
      rw [pow_zero]
      exact associated_one_iff_isUnit.mpr hu
    | succ e ih =>
      intro z hz
      have hsq : z.re ^ 2 + z.im ^ 2 = (2 : ℤ) ^ (e + 1) := by
        simpa [Zsqrtd.norm_def, sq] using hz
      have h2dvd : (2 : ℤ) ∣ z.re ^ 2 + z.im ^ 2 := by
        rw [hsq, pow_succ']; exact dvd_mul_right 2 _
      have hpar : (2 : ℤ) ∣ z.re + z.im ∧ (2 : ℤ) ∣ z.im - z.re := by
        obtain ⟨k, hk⟩ := h2dvd
        rcases Int.even_or_odd z.re with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
          rcases Int.even_or_odd z.im with ⟨s, hs⟩ | ⟨s, hs⟩
        · exact ⟨⟨r + s, by omega⟩, ⟨s - r, by omega⟩⟩
        · exfalso; rw [hr, hs] at hk
          have : (2 * k) % 2 = ((r + r) ^ 2 + (2 * s + 1) ^ 2) % 2 := by rw [hk]
          have hodd : (r + r) ^ 2 + (2 * s + 1) ^ 2 =
              2 * (2 * r ^ 2 + 2 * s ^ 2 + 2 * s) + 1 := by ring
          omega
        · exfalso; rw [hr, hs] at hk
          have : (2 * k) % 2 = ((2 * r + 1) ^ 2 + (s + s) ^ 2) % 2 := by rw [hk]
          have hodd : (2 * r + 1) ^ 2 + (s + s) ^ 2 =
              2 * (2 * r ^ 2 + 2 * r + 2 * s ^ 2) + 1 := by ring
          omega
        · exact ⟨⟨r + s + 1, by omega⟩, ⟨s - r, by omega⟩⟩
      obtain ⟨a, ha⟩ := hpar.1
      obtain ⟨b, hb⟩ := hpar.2
      set w : GaussianInt := ⟨a, b⟩
      have hzw : z = ⟨1, 1⟩ * w := by
        ext <;> simp [w] <;> omega
      have hwnorm : w.norm = ((2 ^ e : ℕ) : ℤ) := by
        have := congrArg Zsqrtd.norm hzw
        rw [Zsqrtd.norm_mul, hz] at this
        have h2n : (⟨1, 1⟩ : GaussianInt).norm = 2 := by simp [Zsqrtd.norm_def]
        rw [h2n] at this
        push_cast [pow_succ'] at this ⊢
        linarith
      rw [hzw, pow_succ']
      exact Associated.mul_left ⟨1, 1⟩ (ih w hwnorm)
  have h11_norm : ((⟨1, 1⟩ : GaussianInt) ^ e).norm = ((2 ^ e : ℕ) : ℤ) := by
    rw [zsqrtd_norm_pow]; simp [Zsqrtd.norm_def]
  have h11_ne : (⟨1, 1⟩ : GaussianInt) ^ e ≠ 0 := by
    intro h0; rw [h0, Zsqrtd.norm_zero] at h11_norm
    have : (0 : ℤ) < ((2 ^ e : ℕ) : ℤ) := by positivity
    omega
  set z0 := alignFirstQuad ((⟨1, 1⟩ : GaussianInt) ^ e)
  have hset : firstQuadFinset (2 ^ e) = {z0} := by
    ext z
    rw [mem_firstQuadFinset_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hn⟩
      rw [← alignFirstQuad_of_isFirstQuad hq]
      exact alignFirstQuad_eq_of_associated (hassoc e z hn)
    · rintro rfl
      exact ⟨isFirstQuad_alignFirstQuad h11_ne, (norm_alignFirstQuad _).trans h11_norm⟩
  rw [hset, Finset.card_singleton]

private theorem firstQuadFinset_card_prime_pow_mod_three_aux {p : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (e : ℕ) :
    (firstQuadFinset (p ^ e)).card = if e % 2 = 0 then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have hnot_sq : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hdvd_both : ∀ z : GaussianInt,
      (p : ℤ) ∣ z.norm → (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im := by
    intro z hdiv
    have hsq : ((z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2) = 0 := by
      have : ((z.re ^ 2 + z.im ^ 2 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (by simpa [Zsqrtd.norm_def, sq] using hdiv)
      simpa using this
    by_cases him : (z.im : ZMod p) = 0
    · have hre : (z.re : ZMod p) = 0 := by
        have : (z.re : ZMod p) ^ 2 = 0 := by simpa [him] using hsq
        exact eq_zero_of_pow_eq_zero this
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hre,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp him⟩
    · exfalso
      apply hnot_sq
      refine ⟨(z.re : ZMod p) * (z.im : ZMod p)⁻¹, ?_⟩
      have h1 : (z.re : ZMod p) ^ 2 = -((z.im : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left hsq
      have hinv : (z.im : ZMod p) * (z.im : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ him
      calc (-1 : ZMod p) = -(((z.im : ZMod p) * (z.im : ZMod p)⁻¹) ^ 2) := by rw [hinv]; ring
        _ = -((z.im : ZMod p) ^ 2) * ((z.im : ZMod p)⁻¹) ^ 2 := by ring
        _ = (z.re : ZMod p) ^ 2 * ((z.im : ZMod p)⁻¹) ^ 2 := by rw [← h1]
        _ = ((z.re : ZMod p) * (z.im : ZMod p)⁻¹) *
            ((z.re : ZMod p) * (z.im : ZMod p)⁻¹) := by
          ring
  have hchar : ∀ (e : ℕ) (z : GaussianInt), z.norm = ((p ^ e : ℕ) : ℤ) →
      e % 2 = 0 ∧ Associated z ((p : GaussianInt) ^ (e / 2)) := by
    intro e
    induction e using Nat.strong_induction_on with
    | ind e ih =>
      intro z hz
      cases e with
      | zero =>
        have hu : IsUnit z := isUnit_iff_exists_inv.mpr ⟨star z, by
          rw [zsqrtd_mul_star, hz]; simp⟩
        exact ⟨rfl, associated_one_iff_isUnit.mpr hu⟩
      | succ e' =>
        have hdiv : (p : ℤ) ∣ z.norm := by
          rw [hz]; push_cast [pow_succ']; exact dvd_mul_right _ _
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hdvd_both z hdiv
        set w : GaussianInt := ⟨a, b⟩
        have hzw : z = (p : GaussianInt) * w := by ext <;> simp [w, ha, hb]
        have hnorm_p : (p : GaussianInt).norm = (p : ℤ) * (p : ℤ) := by simp [Zsqrtd.norm_def]
        have hw_mul := congrArg Zsqrtd.norm hzw
        rw [Zsqrtd.norm_mul, hnorm_p, hz] at hw_mul
        cases e' with
        | zero =>
          have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
          have hwnn := GaussianInt.norm_nonneg w
          have hwpos : 0 < w.norm := by
            by_contra hle
            have : w.norm = 0 := by omega
            rw [this, mul_zero] at hw_mul; simp at hw_mul; omega
          simp only [zero_add, pow_one] at hw_mul
          nlinarith
        | succ e'' =>
          have hwnorm : w.norm = ((p ^ e'' : ℕ) : ℤ) := by
            have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
            push_cast [pow_succ'] at hw_mul ⊢
            nlinarith
          obtain ⟨hev, hass⟩ := ih e'' (by omega) w hwnorm
          refine ⟨by omega, ?_⟩
          rw [hzw, show (e'' + 1 + 1) / 2 = e'' / 2 + 1 by omega, pow_succ']
          exact Associated.mul_left (p : GaussianInt) hass
  split_ifs with hev
  · set z0 : GaussianInt := (p : GaussianInt) ^ (e / 2)
    have hz0_q : isFirstQuad z0 := by
      have hz0_mk : ∀ k : ℕ, (p : GaussianInt) ^ k = ⟨((p ^ k : ℕ) : ℤ), 0⟩ := fun k ↦ by
        induction k with
        | zero => ext <;> simp
        | succ k ihk => rw [pow_succ, ihk]; ext <;> simp [pow_succ]
      rw [show z0 = ⟨((p ^ (e / 2) : ℕ) : ℤ), 0⟩ from hz0_mk (e / 2)]
      exact ⟨by dsimp only; exact_mod_cast pow_pos hp.pos (e / 2), le_rfl⟩
    have hz0_n : z0.norm = ((p ^ e : ℕ) : ℤ) := by
      rw [zsqrtd_norm_pow, show (p : GaussianInt).norm = (p : ℤ) ^ 2 by
        simp [Zsqrtd.norm_def, sq], ← pow_mul, show 2 * (e / 2) = e by omega]
      push_cast; rfl
    have hset : firstQuadFinset (p ^ e) = {z0} := by
      ext z
      rw [mem_firstQuadFinset_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hn⟩
        exact eq_of_isFirstQuad_of_associated hq hz0_q (hchar e z hn).2
      · rintro rfl; exact ⟨hz0_q, hz0_n⟩
    rw [hset, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rw [mem_firstQuadFinset_iff] at hz
    exact hev (hchar e z hz.2).1

private theorem firstQuadFinset_card_prime_pow_mod_three {p : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) (e : ℕ) :
    (firstQuadFinset (p ^ e)).card = if e % 2 = 0 then 1 else 0 :=
  @firstQuadFinset_card_prime_pow_mod_three_aux p ⟨hp⟩ hp3 e

private theorem prime_of_norm_prime {π : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hnorm : π.norm = (p : ℤ)) : Prime π := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h := congrArg Zsqrtd.norm hv
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_one, hnorm] at h
    have hvnn := GaussianInt.norm_nonneg v
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have hv1 : 1 ≤ v.norm := by
      by_contra hle
      have h0 : v.norm = 0 := by omega
      rw [h0, mul_zero] at h; omega
    nlinarith
  · intro a b hab
    have h := congrArg Zsqrtd.norm hab
    rw [Zsqrtd.norm_mul, hnorm] at h
    have ha := GaussianInt.norm_nonneg a
    have hb := GaussianInt.norm_nonneg b
    have hnat : a.norm.natAbs * b.norm.natAbs = p := by
      zify; rw [abs_of_nonneg ha, abs_of_nonneg hb]; exact h.symm
    rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hnat.symm⟩ with h1 | hp'
    · left
      have ha1 : a.norm = 1 := by omega
      exact isUnit_iff_exists_inv.mpr ⟨star a, by
        rw [zsqrtd_mul_star, ha1]; simp⟩
    · right
      have hb1 : b.norm = 1 := by
        have : b.norm.natAbs = 1 := by nlinarith [hp.pos]
        omega
      exact isUnit_iff_exists_inv.mpr ⟨star b, by
        rw [zsqrtd_mul_star, hb1]; simp⟩

private theorem firstQuadFinset_card_prime_pow_mod_one_aux {p : ℕ} [Fact p.Prime]
    (hp1 : p % 4 = 1) (e : ℕ) :
    (firstQuadFinset (p ^ e)).card = e + 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  set π : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  have habZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
  have hπ_norm : π.norm = (p : ℤ) := by
    simp only [π, Zsqrtd.norm_def]; linarith [habZ]
  have hsπ_norm : (star π).norm = (p : ℤ) := by
    simp only [π, Zsqrtd.norm_def, Zsqrtd.star_mk]; linarith [habZ]
  have hπ_prime : Prime π := prime_of_norm_prime hp hπ_norm
  have hsπ_prime : Prime (star π) := prime_of_norm_prime hp hsπ_norm
  have hπ_mul : π * star π = (p : GaussianInt) := by
    rw [zsqrtd_mul_star, hπ_norm]; norm_cast
  have hnot_assoc : ¬ Associated π (star π) := by
    rintro ⟨u, hu⟩
    have hu_norm : (u : GaussianInt).norm = 1 := by
      have := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_mul, hπ_norm, hsπ_norm] at this
      have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      nlinarith
    have hsq : (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 = 1 := by
      simpa [Zsqrtd.norm_def, sq] using hu_norm
    have hre : (u : GaussianInt).re = 1 ∨ (u : GaussianInt).re = -1 ∨
        (u : GaussianInt).re = 0 := by
      have h1 : -1 ≤ (u : GaussianInt).re := by nlinarith
      have h2 : (u : GaussianInt).re ≤ 1 := by nlinarith
      omega
    have him : (u : GaussianInt).im = 1 ∨ (u : GaussianInt).im = -1 ∨
        (u : GaussianInt).im = 0 := by
      have h1 : -1 ≤ (u : GaussianInt).im := by nlinarith
      have h2 : (u : GaussianInt).im ≤ 1 := by nlinarith
      omega
    have hre_eq := congrArg Zsqrtd.re hu
    have him_eq := congrArg Zsqrtd.im hu
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, π, Zsqrtd.star_mk] at hre_eq him_eq
    have ha0 : a ≠ 0 := by
      intro h0; subst h0
      have : p = b * b := by simpa [sq] using hab.symm
      exact absurd (hp.eq_one_or_self_of_dvd b ⟨b, this⟩)
        (by rintro (rfl | h) <;> nlinarith [hp.two_le])
    have hb0 : b ≠ 0 := by
      intro h0; subst h0
      have : p = a * a := by simpa [sq] using hab.symm
      exact absurd (hp.eq_one_or_self_of_dvd a ⟨a, this⟩)
        (by rintro (rfl | h) <;> nlinarith [hp.two_le])
    have hab_ne : a ≠ b := by
      intro h0; subst h0
      have : p = 2 * (a * a) := by nlinarith
      omega
    rcases hre with hre | hre | hre <;> rcases him with him | him | him <;>
      simp [hre, him] at hsq hre_eq him_eq <;> omega
  have hex : ∀ (e : ℕ) (z : GaussianInt), z.norm = ((p ^ e : ℕ) : ℤ) →
      ∃ j ≤ e, Associated z (π ^ j * (star π) ^ (e - j)) := by
    intro e
    induction e with
    | zero =>
      intro z hz
      have hu : IsUnit z := isUnit_iff_exists_inv.mpr ⟨star z, by
        rw [zsqrtd_mul_star, hz]; simp⟩
      exact ⟨0, le_rfl, by simpa using associated_one_iff_isUnit.mpr hu⟩
    | succ e ih =>
      intro z hz
      have hdiv : π ∣ z * star z := by
        have hzz : z * star z = ((p ^ (e + 1) : ℕ) : GaussianInt) := by
          rw [zsqrtd_mul_star, hz]; norm_cast
        rw [hzz, pow_succ', Nat.cast_mul, ← hπ_mul]
        exact ⟨star π * (p ^ e : ℕ), by ring⟩
      rcases hπ_prime.dvd_or_dvd hdiv with ⟨w, hw⟩ | ⟨w, hw⟩
      · have hwnorm : w.norm = ((p ^ e : ℕ) : ℤ) := by
          have := congrArg Zsqrtd.norm hw
          rw [Zsqrtd.norm_mul, hπ_norm, hz] at this
          push_cast [pow_succ'] at this ⊢
          have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
          nlinarith
        obtain ⟨j, hj, hass⟩ := ih w hwnorm
        refine ⟨j + 1, by omega, ?_⟩
        rw [hw, show e + 1 - (j + 1) = e - j by omega, pow_succ', mul_assoc]
        exact Associated.mul_left π hass
      · have hzw : z = star π * star w := by
          have := congrArg star hw
          simpa [star_mul, mul_comm] using this
        have hwnorm : (star w).norm = ((p ^ e : ℕ) : ℤ) := by
          have := congrArg Zsqrtd.norm hzw
          rw [Zsqrtd.norm_mul, hsπ_norm, hz] at this
          push_cast [pow_succ'] at this ⊢
          have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
          nlinarith
        obtain ⟨j, hj, hass⟩ := ih (star w) hwnorm
        refine ⟨j, by omega, ?_⟩
        rw [hzw, show e + 1 - j = e - j + 1 by omega, pow_succ',
          show π ^ j * (star π * star π ^ (e - j)) =
            star π * (π ^ j * star π ^ (e - j)) by ring]
        exact Associated.mul_left (star π) hass
  have hinj : ∀ j₁ ≤ e, ∀ j₂ ≤ e,
      Associated (π ^ j₁ * (star π) ^ (e - j₁))
        (π ^ j₂ * (star π) ^ (e - j₂)) → j₁ = j₂ := by
    have hlt_imp : ∀ j₁ j₂, j₁ < j₂ → j₂ ≤ e →
        ¬ Associated (π ^ j₁ * (star π) ^ (e - j₁))
          (π ^ j₂ * (star π) ^ (e - j₂)) := by
      intro j₁ j₂ hlt hle hass
      have hdvd : π ^ j₂ ∣ π ^ j₁ * (star π) ^ (e - j₁) :=
        dvd_trans (dvd_mul_right _ _) hass.symm.dvd
      have hrew : π ^ j₂ = π ^ j₁ * π ^ (j₂ - j₁) := by
        rw [← pow_add, show j₁ + (j₂ - j₁) = j₂ by omega]
      rw [hrew] at hdvd
      have hne0 : π ^ j₁ ≠ 0 := pow_ne_zero j₁ hπ_prime.ne_zero
      have hdvd' : π ^ (j₂ - j₁) ∣ (star π) ^ (e - j₁) :=
        (mul_dvd_mul_iff_left hne0).mp hdvd
      have hπ_dvd : π ∣ (star π) ^ (e - j₁) :=
        dvd_trans (dvd_pow_self π (by omega : j₂ - j₁ ≠ 0)) hdvd'
      have hπ_dvd_sπ : π ∣ star π := hπ_prime.dvd_of_dvd_pow hπ_dvd
      obtain ⟨q, hq⟩ := hπ_dvd_sπ
      have hqnorm : q.norm = 1 := by
        have := congrArg Zsqrtd.norm hq
        rw [Zsqrtd.norm_mul, hπ_norm, hsπ_norm] at this
        have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
        nlinarith
      have hqunit : IsUnit q := isUnit_iff_exists_inv.mpr ⟨star q, by
        rw [zsqrtd_mul_star, hqnorm]; simp⟩
      exact hnot_assoc ⟨hqunit.unit, hq.symm⟩
    intro j₁ h1 j₂ h2 hass
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_imp j₁ j₂ hlt h2 hass
    · exact hlt_imp j₂ j₁ hgt h1 hass.symm
  rw [← Finset.card_range (e + 1)]
  symm
  refine Finset.card_bij (fun j _ ↦ alignFirstQuad (π ^ j * (star π) ^ (e - j))) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [mem_firstQuadFinset_iff]
    have hnorm : (π ^ j * (star π) ^ (e - j)).norm = ((p ^ e : ℕ) : ℤ) := by
      rw [Zsqrtd.norm_mul, zsqrtd_norm_pow, zsqrtd_norm_pow,
        hπ_norm, hsπ_norm, ← pow_add, show j + (e - j) = e by omega]
      push_cast; rfl
    have hne : π ^ j * (star π) ^ (e - j) ≠ 0 := by
      intro h0; rw [h0, Zsqrtd.norm_zero] at hnorm
      have : (0 : ℤ) < ((p ^ e : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos e
      omega
    exact ⟨isFirstQuad_alignFirstQuad hne, (norm_alignFirstQuad _).trans hnorm⟩
  · intro j₁ hj₁ j₂ hj₂ hEq
    rw [Finset.mem_range] at hj₁ hj₂
    have hass : Associated (π ^ j₁ * (star π) ^ (e - j₁))
        (π ^ j₂ * (star π) ^ (e - j₂)) :=
      (associated_alignFirstQuad _).trans (hEq ▸ (associated_alignFirstQuad _).symm)
    exact hinj j₁ (by omega) j₂ (by omega) hass
  · intro z hz
    rw [mem_firstQuadFinset_iff] at hz
    obtain ⟨j, hj, hass⟩ := hex e z hz.2
    refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    rw [alignFirstQuad_eq_of_associated hass.symm, alignFirstQuad_of_isFirstQuad hz.1]

private theorem firstQuadFinset_card_prime_pow_mod_one {p : ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1) (e : ℕ) :
    (firstQuadFinset (p ^ e)).card = e + 1 :=
  @firstQuadFinset_card_prime_pow_mod_one_aux p ⟨hp⟩ hp1 e

private theorem sum_divisors_chi4_mul {m n : ℕ} (hcop : Nat.Coprime m n) :
    ∑ d ∈ (m * n).divisors, chi4 d =
      (∑ d₁ ∈ m.divisors, chi4 d₁) * (∑ d₂ ∈ n.divisors, chi4 d₂) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p ↦ p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hp.1.2 hp.2.2⟩
  · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h₁ h₂
    have ha1 : Nat.Coprime a₁ b₂ :=
      Nat.Coprime.coprime_dvd_left h₁.1.1 (Nat.Coprime.coprime_dvd_right h₂.2.1 hcop)
    have ha2 : Nat.Coprime a₂ b₁ :=
      Nat.Coprime.coprime_dvd_left h₂.1.1 (Nat.Coprime.coprime_dvd_right h₁.2.1 hcop)
    have hd1 : a₁ ∣ a₂ := ha1.dvd_of_dvd_mul_right ⟨b₁, hEq.symm⟩
    have hd2 : a₂ ∣ a₁ := ha2.dvd_of_dvd_mul_right ⟨b₂, hEq⟩
    have ha_eq : a₁ = a₂ := Nat.dvd_antisymm hd1 hd2
    subst ha_eq
    have ha_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos h₁.1.1 (Nat.pos_of_ne_zero h₁.1.2)
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha_pos hEq)
  · intro d hd
    simp only [Finset.mem_coe, Nat.mem_divisors] at hd
    have hmn := mul_ne_zero_iff.mp hd.2
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd.1
    exact ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨ha, hmn.1⟩, Nat.mem_divisors.mpr ⟨hb, hmn.2⟩⟩), rfl⟩
  · intro p _
    exact (chi4_mul p.1 p.2).symm

private theorem firstQuadFinset_card_eq_sum_chi4 {n : ℕ} (hn : 1 ≤ n) :
    ((firstQuadFinset n).card : ℤ) = ∑ d ∈ n.divisors, chi4 d := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      have hset : firstQuadFinset 1 = {1} := by
        ext z
        rw [mem_firstQuadFinset_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hre, him⟩, hnorm⟩
          have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by simpa [Zsqrtd.norm_def, sq] using hnorm
          have h1 : z.re = 1 := by nlinarith
          have h2 : z.im = 0 := by nlinarith
          exact Zsqrtd.ext h1 h2
        · rintro rfl; exact ⟨⟨by norm_num, le_rfl⟩, by simp [Zsqrtd.norm_def]⟩
      rw [hset]; simp
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      set a := ordProj[p] n
      set b := ordCompl[p] n
      have hab : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hcop : Nat.Coprime a b := by
        exact (Nat.coprime_ordCompl hp (by omega)).pow_left _
      have ha_pos : 1 ≤ a := by
        have := Nat.ordProj_pos n p; omega
      have hb_pos : 1 ≤ b := by
        have : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hab; omega
        omega
      have ha_gt1 : 1 < a := by
        have h1 : 1 ≤ n.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
        calc 1 < p ^ 1 := by simpa using hp.one_lt
          _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hp.pos h1
      have hpe : ∀ e : ℕ, ((firstQuadFinset (p ^ e)).card : ℤ) =
          ∑ d ∈ (p ^ e).divisors, chi4 d := fun e ↦ by
        rw [Nat.divisors_prime_pow hp, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk]
        have hmod4 : p = 2 ∨ p % 4 = 1 ∨ p % 4 = 3 := by
          rcases hp.eq_two_or_odd with hp2 | hodd
          · left; exact hp2
          · right; omega
        rcases hmod4 with hp2 | hp1 | hp3
        · rw [hp2, firstQuadFinset_card_two_pow]
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj0
            have h2j : 2 ∣ 2 ^ j := dvd_pow_self 2 hj0
            have : (2 ^ j) % 4 = 0 ∨ (2 ^ j) % 4 = 2 := by omega
            rcases this with h | h <;> simp [chi4, h]
          · simp
        · rw [firstQuadFinset_card_prime_pow_mod_one hp hp1]
          have h1 : ∀ j : ℕ, chi4 (p ^ j) = 1 := fun j ↦ by
            induction j with
            | zero => simp
            | succ j ihj => rw [pow_succ, chi4_mul, ihj, chi4]; simp [hp1]
          simp [h1]
        · rw [firstQuadFinset_card_prime_pow_mod_three hp hp3]
          have h3 : ∀ j : ℕ, chi4 (p ^ j) = (-1 : ℤ) ^ j := fun j ↦ by
            induction j with
            | zero => simp
            | succ j ihj =>
              rw [pow_succ, chi4_mul, ihj, chi4, pow_succ]
              simp [hp3]
          simp_rw [h3]
          induction e with
          | zero => simp
          | succ e ihe =>
            rw [Finset.sum_range_succ, ← ihe]
            rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · have h1 : (k + k) % 2 = 0 := by omega
              have h2 : (k + k + 1) % 2 ≠ 0 := by omega
              have hpow : (-1 : ℤ) ^ (k + k + 1) = -1 := Odd.neg_one_pow ⟨k, by omega⟩
              simp [h1, h2, hpow]
            · have h2 : (2 * k + 1 + 1) % 2 = 0 := by omega
              have hpow : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := Even.neg_one_pow ⟨k + 1, by omega⟩
              simp [h2, hpow]
      by_cases hb1 : b = 1
      · have hna : n = a := by rw [← hab, hb1, mul_one]
        rw [hna]
        exact hpe (n.factorization p)
      · have hblt : b < n := by
          have : 1 * b < a * b := Nat.mul_lt_mul_of_pos_right ha_gt1 (by omega)
          omega
        rw [← hab, firstQuadFinset_card_mul ha_pos hb_pos hcop, Nat.cast_mul,
          sum_divisors_chi4_mul hcop, hpe (n.factorization p), ih b hblt hb_pos]

/-! ## Section 2: Jacobi's Two-Squares Theorem for `svTheta3Series` -/

/-- Formal Lambert series $A_{\chi}(X) = \sum_{n \ge 1} (\sum_{d \mid n} \chi_{-4}(d)) X^n$. -/
noncomputable def svChi4Lambert : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else ∑ d ∈ n.divisors, chi4 d

theorem coeff_svChi4Lambert (n : ℕ) :
    svChi4Lambert.coeff n = if n = 0 then 0 else ∑ d ∈ n.divisors, chi4 d :=
  PowerSeries.coeff_mk n _

private theorem coeff_svTheta3Series (n : ℕ) :
    svTheta3Series.coeff n =
      if Nat.sqrt n * Nat.sqrt n = n then (if n = 0 then 1 else 2) else 0 := by
  rw [svTheta3Series_def, coeff_svNegX, coeff_svTheta4Series]
  split_ifs with hsq h0
  · subst h0; simp
  · have hpar : (-1 : ℤ) ^ n * (-1 : ℤ) ^ Nat.sqrt n = 1 := by
      set s := Nat.sqrt n
      have hss : s * s = n := hsq
      rw [← pow_add, ← hss]
      exact Even.neg_one_pow (by
        rcases Nat.even_or_odd s with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩
        · exact ⟨2 * k ^ 2 + 3 * k + 1, by rw [hk]; ring⟩)
    calc (-1 : ℤ) ^ n * (2 * (-1 : ℤ) ^ Nat.sqrt n)
        = 2 * ((-1 : ℤ) ^ n * (-1 : ℤ) ^ Nat.sqrt n) := by ring
      _ = 2 := by rw [hpar, mul_one]
  · simp

private theorem coeff_svTheta3Series_eq_card_int (n : ℕ) :
    svTheta3Series.coeff n =
      (((Finset.Icc (-(n : ℤ)) n).filter fun x ↦ x ^ 2 = (n : ℤ)).card : ℤ) := by
  rw [coeff_svTheta3Series]
  split_ifs with hsq h0
  · subst h0
    decide
  · set s : ℤ := (Nat.sqrt n : ℤ)
    have hs_pos : 0 < s := by
      have : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero h0)
      dsimp only [s]
      exact_mod_cast this
    have hs_sq : s ^ 2 = (n : ℤ) := by
      dsimp only [s]; rw [sq]; exact_mod_cast hsq
    have hs_le : s ≤ (n : ℤ) := by nlinarith
    have hset : (Finset.Icc (-(n : ℤ)) n).filter
        (fun x : ℤ ↦ x ^ 2 = (n : ℤ)) = {s, -s} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hx⟩
        have : (x - s) * (x + s) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · left; omega
        · right; omega
      · rintro (rfl | rfl)
        · exact ⟨⟨by omega, hs_le⟩, hs_sq⟩
        · exact ⟨⟨by omega, by omega⟩, by rw [neg_sq]; exact hs_sq⟩
    rw [hset, Finset.card_pair (by omega : s ≠ -s)]
    norm_num
  · symm
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_filter] at hx
    have hnat : x.natAbs * x.natAbs = n := by
      have : ((x.natAbs : ℤ) ^ 2) = (n : ℤ) := by rw [Int.natAbs_sq]; exact hx.2
      exact_mod_cast (show (x.natAbs * x.natAbs : ℤ) = (n : ℤ) by nlinarith)
    have hsqrt : Nat.sqrt n = x.natAbs := by
      rw [← hnat, Nat.sqrt_eq]
    rw [hsqrt] at hsq
    exact hsq hnat

/-- Jacobi's two-squares theorem in `ℤ⟦X⟧`: $\theta_3(X)^2 = 1 + 4 A_\chi(X)$. -/
theorem svTheta3Series_sq_eq : svTheta3Series ^ 2 = 1 + 4 * svChi4Lambert := by
  ext n
  cases n with
  | zero =>
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      coeff_svTheta3Series, map_add, PowerSeries.coeff_one,
      show (4 : ℤ⟦X⟧) = PowerSeries.C 4 from rfl,
      PowerSeries.coeff_C_mul, coeff_svChi4Lambert]
    simp
  | succ m =>
    set n := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    have hn0 : n ≠ 0 := by omega
    rw [map_add, PowerSeries.coeff_one, show (4 : ℤ⟦X⟧) = PowerSeries.C 4 from rfl,
      PowerSeries.coeff_C_mul, coeff_svChi4Lambert, ← firstQuadFinset_card_eq_sum_chi4 hn]
    simp only [hn0, ↓reduceIte, zero_add]
    set allSet : Finset GaussianInt :=
      ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).image
          fun p ↦ (⟨p.1, p.2⟩ : GaussianInt)).filter fun z ↦ z.norm = (n : ℤ)
    have hmem_all : ∀ z : GaussianInt,
        z ∈ allSet ↔ (-(n : ℤ) ≤ z.re ∧ z.re ≤ n) ∧
          (-(n : ℤ) ≤ z.im ∧ z.im ≤ n) ∧ z.norm = (n : ℤ) := fun z ↦ by
      dsimp only [allSet]
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, hnorm⟩
        exact ⟨ha, hb, hnorm⟩
      · rintro ⟨hre, him, hnorm⟩
        exact ⟨⟨(z.re, z.im), ⟨hre, him⟩, Zsqrtd.ext rfl rfl⟩, hnorm⟩
    have hint_sq : ∀ a : ℤ, -a ^ 2 ≤ a ∧ a ≤ a ^ 2 := fun a ↦
      ⟨by rcases le_or_gt a 0 with h | h <;> nlinarith,
       by rcases le_or_gt a 0 with h | h <;> nlinarith⟩
    have hcard_sq : (svTheta3Series ^ 2).coeff n = (allSet.card : ℤ) := by
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp_rw [coeff_svTheta3Series_eq_card_int]
      have hcard_prod : ∀ i ∈ Finset.range (n + 1),
          ((((Finset.Icc (-(i : ℤ)) i).filter fun x ↦ x ^ 2 = (i : ℤ)).card : ℤ) *
            (((Finset.Icc (-((n - i : ℕ) : ℤ)) (n - i : ℕ)).filter
              fun y ↦ y ^ 2 = ((n - i : ℕ) : ℤ)).card : ℤ)) =
          ((allSet.filter fun z ↦ z.re ^ 2 = (i : ℤ)).card : ℤ) := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [← Nat.cast_mul, ← Finset.card_product]
        congr 1
        refine Finset.card_bij (fun p _ ↦ (⟨p.1, p.2⟩ : GaussianInt)) ?_ ?_ ?_
        · intro ⟨x, y⟩ hp
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hp
          rw [Finset.mem_filter, hmem_all]
          have hi_sub : ((n - i : ℕ) : ℤ) = (n : ℤ) - (i : ℤ) := Int.ofNat_sub (by omega)
          refine ⟨⟨⟨by dsimp; omega, by dsimp; omega⟩,
            ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩, hp.1.2⟩
          simp only [Zsqrtd.norm_def]
          nlinarith
        · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ hEq
          have h1 := congrArg Zsqrtd.re hEq
          have h2 := congrArg Zsqrtd.im hEq
          exact Prod.ext h1 h2
        · intro z hz
          rw [Finset.mem_filter, hmem_all] at hz
          obtain ⟨⟨_, _, hnorm⟩, hx⟩ := hz
          refine ⟨(z.re, z.im), ?_, Zsqrtd.ext rfl rfl⟩
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
          have hsq : z.re ^ 2 + z.im ^ 2 = (n : ℤ) := by
            simpa [Zsqrtd.norm_def, sq] using hnorm
          have hi_sub : ((n - i : ℕ) : ℤ) = (n : ℤ) - (i : ℤ) := Int.ofNat_sub (by omega)
          have hy : z.im ^ 2 = ((n - i : ℕ) : ℤ) := by nlinarith
          have hxle : -((i : ℤ)) ≤ z.re ∧ z.re ≤ (i : ℤ) := by
            have := hint_sq z.re; omega
          have hyle : -((n - i : ℕ) : ℤ) ≤ z.im ∧ z.im ≤ ((n - i : ℕ) : ℤ) := by
            have := hint_sq z.im; omega
          exact ⟨⟨hxle, hx⟩, ⟨hyle, hy⟩⟩
      rw [Finset.sum_congr rfl hcard_prod, ← Nat.cast_sum]
      congr 1
      have hpart : allSet.card =
          ∑ i ∈ Finset.range (n + 1), (allSet.filter fun z ↦ z.re ^ 2 = (i : ℤ)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext z
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · intro hz
            refine ⟨z.re.natAbs ^ 2, ?_, hz, ?_⟩
            · have hnorm := ((hmem_all z).mp hz).2.2
              have hsq : z.re ^ 2 + z.im ^ 2 = (n : ℤ) := by
                simpa [Zsqrtd.norm_def, sq] using hnorm
              have hle : z.re ^ 2 ≤ (n : ℤ) := by nlinarith
              have hnat : z.re.natAbs ^ 2 ≤ n := by
                have : ((z.re.natAbs ^ 2 : ℕ) : ℤ) = z.re ^ 2 := by
                  push_cast; exact sq_abs z.re
                omega
              omega
            · push_cast; exact (sq_abs z.re).symm
          · rintro ⟨_, _, hz, _⟩; exact hz
        · intro i₁ _ i₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro z h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hne (by exact_mod_cast h1.2.symm.trans h2.2)
      exact hpart.symm
    rw [hcard_sq]
    have h4 : allSet.card = 4 * (firstQuadFinset n).card := by
      have hprod : (Finset.univ ×ˢ firstQuadFinset n : Finset (Fin 4 × GaussianInt)).card =
          4 * (firstQuadFinset n).card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      rw [← hprod]
      symm
      set rot : Fin 4 → GaussianInt := ![1, ⟨0, 1⟩, -1, ⟨0, -1⟩]
      refine Finset.card_bij (fun p _ ↦ rot p.1 * p.2) ?_ ?_ ?_
      · intro ⟨k, z⟩ hp
        rw [Finset.mem_product, mem_firstQuadFinset_iff] at hp
        have hkn : (rot k).norm = 1 := by fin_cases k <;> simp [rot, Zsqrtd.norm_def]
        set w := rot k * z
        have hnorm : w.norm = (n : ℤ) := by
          rw [show w = rot k * z from rfl, Zsqrtd.norm_mul, hkn, one_mul, hp.2.2]
        have hsq : w.re ^ 2 + w.im ^ 2 = (n : ℤ) := by
          simpa [Zsqrtd.norm_def, sq] using hnorm
        have hre_b := hint_sq w.re
        have him_b := hint_sq w.im
        rw [hmem_all]
        exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, hnorm⟩
      · intro ⟨k₁, z₁⟩ hp₁ ⟨k₂, z₂⟩ hp₂ hEq
        rw [Finset.mem_product, mem_firstQuadFinset_iff] at hp₁ hp₂
        have hu : ∀ k : Fin 4, IsUnit (rot k) := fun k ↦ by
          fin_cases k
          · exact isUnit_one
          · exact unit_i
          · exact unit_neg_one
          · exact unit_neg_i
        have hass : Associated z₁ z₂ := by
          obtain ⟨u₁, hu₁⟩ := hu k₁
          obtain ⟨u₂, hu₂⟩ := hu k₂
          refine ⟨u₁ * u₂⁻¹, ?_⟩
          rw [Units.val_mul, ← mul_assoc, mul_comm z₁ _, hu₁, hEq, ← hu₂,
            mul_comm (u₂ : GaussianInt) z₂, mul_assoc, Units.mul_inv, mul_one]
        have hz_eq : z₁ = z₂ := eq_of_isFirstQuad_of_associated hp₁.2.1 hp₂.2.1 hass
        subst hz_eq
        have hz_ne : z₁ ≠ 0 := fun h0 ↦ by rw [h0, Zsqrtd.norm_zero] at hp₁; omega
        have hrot : rot k₁ = rot k₂ := mul_right_cancel₀ hz_ne hEq
        have hk_eq : k₁ = k₂ := by
          by_contra hne
          fin_cases k₁ <;> fin_cases k₂ <;> simp [rot, Zsqrtd.ext_iff] at hrot hne
        exact Prod.ext hk_eq rfl
      · intro z hz
        have hnorm := ((hmem_all z).mp hz).2.2
        have hne : z ≠ 0 := fun h0 ↦ by rw [h0, Zsqrtd.norm_zero] at hnorm; omega
        set w := alignFirstQuad z
        have hw : w ∈ firstQuadFinset n :=
          mem_firstQuadFinset_iff.mpr ⟨isFirstQuad_alignFirstQuad hne,
            (norm_alignFirstQuad z).trans hnorm⟩
        have hcase : ∃ k : Fin 4, rot k * w = z := by
          dsimp only [w, alignFirstQuad]
          split_ifs with h1 h2 h3
          · exact ⟨0, by simp [rot]⟩
          · exact ⟨1, by ext <;> simp [rot]⟩
          · exact ⟨2, by ext <;> simp [rot]⟩
          · exact ⟨3, by ext <;> simp [rot]⟩
        obtain ⟨k, hk⟩ := hcase
        exact ⟨(k, w),
          Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ k, hw⟩), hk⟩
    exact_mod_cast h4

end TauCeti
