/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods.CosetContinuation
public import PaperLib.NumberTheory.ModularForms.BeilinsonZeta.RankinUnfolding

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.ModularForms.Bounds
import TauCeti.Analysis.Complex.UpperHalfPlane.IdealRegion
import TauCeti.Analysis.Complex.UpperHalfPlane.Measure
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.NumberTheory.LSeries.Twist
import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Hecke Multiplicativity, Character Products, and Strip Rankin–Selberg Fubini

Under standard Lean axioms, this submodule proves the general Hecke multiplicativity formula for
newform $q$-expansion coefficients across arbitrary positive integers, establishes multiplicativity
of character subspaces and $K$-rationality of $q$-expansions of modular form products, and proves
horizontal Parseval polarization and vertical Mellin–Dirichlet strip integration on `openUnitStrip`
(`\label{sec:esk-rankin-unfolding}`).
-/

public noncomputable section

open Complex CongruenceSubgroup Filter HeckeRing.GL2 MeasureTheory
open Matrix Matrix.SpecialLinearGroup ModularForm Set
open UpperHalfPlane hiding I
open PaperLib.ModularForm
open scoped ComplexConjugate ENNReal LSeries.notation Manifold MatrixGroups ModularForm NNReal
  Pointwise Real Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods

/-! ### 1. Newform Hecke Multiplicativity Across Arbitrary Positive Integers -/

private theorem newform_coeff_prime_pow_mul_of_le {N k : ℕ} [NeZero N] (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {p : ℕ} (hp : p.Prime) :
    ∀ {r s : ℕ}, r ≤ s →
      (qExpansion 1 f.toCuspForm).coeff (p ^ r) * (qExpansion 1 f.toCuspForm).coeff (p ^ s) =
        ∑ i ∈ Finset.range (r + 1),
          (f.dirichletLift ((p ^ i : ℕ) : ZMod N) * ((p ^ i : ℕ) : ℂ) ^ (k - 1)) *
            (qExpansion 1 f.toCuspForm).coeff (p ^ (r + s - 2 * i)) := by
  set a : ℕ → ℂ := fun n ↦ (qExpansion 1 f.toCuspForm).coeff n
  set etaF : ℕ → ℂ := fun d ↦ f.dirichletLift d * (d : ℂ) ^ (k - 1)
  have hf1 : (qExpansion 1 f.toEigenform.toCuspForm).coeff 1 = 1 := by
    simpa only [HeckeRing.GL2.Newform.toEigenform_toCuspForm] using f.isNorm
  have ha1 : a 1 = 1 := f.isNorm
  have heta1 : etaF 1 = 1 := by simp [etaF]
  have heta_mul : ∀ u v : ℕ, etaF (u * v) = etaF u * etaF v := fun u v ↦ by
    simp only [etaF, Nat.cast_mul, map_mul, mul_pow]
    ring
  have hrec : ∀ m : ℕ, a (p ^ (m + 2)) = a p * a (p ^ (m + 1)) - etaF p * a (p ^ m) := fun m ↦ by
    have hfr := f.toEigenform.qExpansion_coeff_prime_pow_add_two hf1 hp m
    simp only [HeckeRing.GL2.Newform.toEigenform_toCuspForm,
      HeckeRing.GL2.Newform.toEigenform_χ, ← HeckeRing.GL2.Newform.dirichletLift_def] at hfr
    have hk_sub : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
    rw [hk_sub, zpow_natCast] at hfr
    simpa only [a, etaF, pow_one] using hfr
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro s hrs
    match r with
    | 0 =>
      simp [a, ha1]
    | 1 =>
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hrs
      rw [Nat.add_comm 1 t, Finset.sum_range_succ, Finset.sum_range_one]
      have hsub : 1 + (t + 1) - 2 * 1 = t := by omega
      have h10 : 1 + (t + 1) - 2 * 0 = t + 2 := by omega
      rw [hsub, h10, pow_zero, pow_one]
      change a p * a (p ^ (t + 1)) = etaF 1 * a (p ^ (t + 2)) + etaF p * a (p ^ t)
      rw [heta1, one_mul, hrec t]
      ring
    | r₀ + 2 =>
      have hr1_lt : r₀ + 1 < r₀ + 2 := by omega
      have hr0_lt : r₀ < r₀ + 2 := by omega
      have ih1 := ih (r₀ + 1) hr1_lt (by omega : r₀ + 1 ≤ s)
      have ih0 := ih r₀ hr0_lt (by omega : r₀ ≤ s)
      change a (p ^ (r₀ + 2)) * a (p ^ s) =
        ∑ i ∈ Finset.range (r₀ + 2 + 1), etaF (p ^ i) * a (p ^ (r₀ + 2 + s - 2 * i))
      rw [hrec r₀, sub_mul, mul_assoc (a p), ih1, mul_assoc (etaF p), ih0, Finset.mul_sum,
        Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.range (r₀ + 2),
          a p * (etaF (p ^ i) * a (p ^ (r₀ + 1 + s - 2 * i))) =
            etaF (p ^ i) * a (p ^ (r₀ + 2 + s - 2 * i)) +
              etaF (p ^ (i + 1)) * a (p ^ (r₀ + s - 2 * i)) := by
        intro i hi
        rw [Finset.mem_range] at hi
        set m : ℕ := r₀ + s - 2 * i
        have hm1 : r₀ + 1 + s - 2 * i = m + 1 := by omega
        have hm2 : r₀ + 2 + s - 2 * i = m + 2 := by omega
        rw [hm1, hm2, pow_succ (p : ℕ) i, heta_mul]
        have hr := hrec m
        linear_combination etaF (p ^ i) * (-hr)
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        Finset.sum_range_succ (fun i ↦ etaF (p ^ (i + 1)) * a (p ^ (r₀ + s - 2 * i))) (r₀ + 1)]
      have hcancel : (∑ i ∈ Finset.range (r₀ + 1),
          etaF (p ^ (i + 1)) * a (p ^ (r₀ + s - 2 * i))) =
          ∑ i ∈ Finset.range (r₀ + 1), etaF p * (etaF (p ^ i) * a (p ^ (r₀ + s - 2 * i))) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [pow_succ', heta_mul, mul_assoc]
      rw [hcancel, Finset.sum_range_succ _ (r₀ + 2)]
      have hexp : r₀ + 2 + s - 2 * (r₀ + 2) = r₀ + s - 2 * (r₀ + 1) := by omega
      rw [hexp]
      ring

private theorem newform_coeff_prime_pow_mul {N k : ℕ} [NeZero N] (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {p : ℕ} (hp : p.Prime) (r s : ℕ) :
    (qExpansion 1 f.toCuspForm).coeff (p ^ r) * (qExpansion 1 f.toCuspForm).coeff (p ^ s) =
      ∑ i ∈ Finset.range (min r s + 1),
        (f.dirichletLift ((p ^ i : ℕ) : ZMod N) * ((p ^ i : ℕ) : ℂ) ^ (k - 1)) *
          (qExpansion 1 f.toCuspForm).coeff (p ^ (r + s - 2 * i)) := by
  rcases le_total r s with hrs | hsr
  · rw [min_eq_left hrs]
    exact newform_coeff_prime_pow_mul_of_le hk f hp hrs
  · rw [min_eq_right hsr, mul_comm]
    refine (newform_coeff_prime_pow_mul_of_le hk f hp hsr).trans
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Nat.add_comm s r]

/-- **Hecke Multiplicativity of Newform Coefficients**: for any positive weight-$k$ newform $f$
and any nonzero integers $m_1, m_2 \ge 1$,
$$a_{m_1}(f) a_{m_2}(f) = \sum_{d \mid \gcd(m_1, m_2)} \chi_f(d) d^{k-1} a_{m_1 m_2 / d^2}(f).$$ -/
theorem newform_coeff_mul_eq_sum_gcd {N k : ℕ} [NeZero N] (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) :
    ∀ m₁ m₂ : ℕ, m₁ ≠ 0 → m₂ ≠ 0 →
      (qExpansion 1 f.toCuspForm).coeff m₁ * (qExpansion 1 f.toCuspForm).coeff m₂ =
        ∑ d ∈ (Nat.gcd m₁ m₂).divisors,
          (f.dirichletLift d * (d : ℂ) ^ (k - 1)) *
            (qExpansion 1 f.toCuspForm).coeff (m₁ * m₂ / d ^ 2) := by
  set a : ℕ → ℂ := fun n ↦ (qExpansion 1 f.toCuspForm).coeff n
  set etaF : ℕ → ℂ := fun d ↦ f.dirichletLift d * (d : ℂ) ^ (k - 1)
  have hf1 : (qExpansion 1 f.toEigenform.toCuspForm).coeff 1 = 1 := by
    simpa only [HeckeRing.GL2.Newform.toEigenform_toCuspForm] using f.isNorm
  have ha_mul : ∀ {u v : ℕ}, u.Coprime v → a (u * v) = a u * a v := fun {u v} huv ↦ by
    simpa only [a, HeckeRing.GL2.Newform.toEigenform_toCuspForm] using
      f.toEigenform.qExpansion_coeff_mul hf1 huv
  have heta_mul : ∀ u v : ℕ, etaF (u * v) = etaF u * etaF v := fun u v ↦ by
    simp only [etaF, Nat.cast_mul, map_mul, mul_pow]
    ring
  intro m₁
  change ∀ m₂ : ℕ, m₁ ≠ 0 → m₂ ≠ 0 →
    a m₁ * a m₂ = ∑ d ∈ (Nat.gcd m₁ m₂).divisors, etaF d * a (m₁ * m₂ / d ^ 2)
  refine Nat.recOnPrimeCoprime (fun _ hm₁ _ ↦ absurd rfl hm₁) ?_ ?_ m₁
  · intro p r hp m₂ _ hm₂
    set s : ℕ := m₂.factorization p
    set w : ℕ := ordCompl[p] m₂
    have hm₂_eq : p ^ s * w = m₂ := Nat.ordProj_mul_ordCompl_eq_self m₂ p
    have hcop_pw : p.Coprime w := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hm₂)
    have hgcd_eq : Nat.gcd (p ^ r) m₂ = p ^ min r s := by
      rw [← hm₂_eq, mul_comm (p ^ s) w,
        (hcop_pw.pow_left r).symm.gcd_mul_left_cancel_right]
      rcases le_total r s with hrs | hsr
      · rw [min_eq_left hrs, Nat.gcd_eq_left (Nat.pow_dvd_pow p hrs)]
      · rw [min_eq_right hsr, Nat.gcd_eq_right (Nat.pow_dvd_pow p hsr)]
    rw [hgcd_eq, ← hm₂_eq, ha_mul (hcop_pw.pow_left s), ← mul_assoc]
    have hpp : a (p ^ r) * a (p ^ s) =
        ∑ i ∈ Finset.range (min r s + 1), etaF (p ^ i) * a (p ^ (r + s - 2 * i)) :=
      newform_coeff_prime_pow_mul hk f hp r s
    rw [hpp, Finset.sum_mul, Nat.divisors_prime_pow hp, Finset.sum_map]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.mem_range] at hi
    have hdiv_eq : p ^ r * (p ^ s * w) / (p ^ i) ^ 2 = p ^ (r + s - 2 * i) * w := by
      have h2i : 2 * i ≤ r + s := by omega
      have hpow_eq : p ^ r * (p ^ s * w) = (p ^ i) ^ 2 * (p ^ (r + s - 2 * i) * w) := by
        calc p ^ r * (p ^ s * w) = (p ^ r * p ^ s) * w := (mul_assoc _ _ _).symm
          _ = p ^ (r + s) * w := by rw [← pow_add]
          _ = p ^ (2 * i + (r + s - 2 * i)) * w := by rw [Nat.add_sub_of_le h2i]
          _ = (p ^ i) ^ 2 * (p ^ (r + s - 2 * i) * w) := by
              rw [pow_add, pow_mul', mul_assoc]
      rw [hpow_eq, Nat.mul_div_cancel_left _ (pow_pos (pow_pos hp.pos i) 2)]
    rw [hdiv_eq, ha_mul (hcop_pw.pow_left _), mul_assoc]
  · intro u v hu1 hv1 huv ihu ihv m₂ _ hm₂
    have hu0 : u ≠ 0 := by omega
    have hv0 : v ≠ 0 := by omega
    rw [ha_mul huv, mul_assoc, ihv m₂ hv0 hm₂, Finset.mul_sum]
    have hcop_gcds : (Nat.gcd u m₂).Coprime (Nat.gcd v m₂) :=
      huv.coprime_dvd_left (Nat.gcd_dvd_left u m₂) |>.coprime_dvd_right (Nat.gcd_dvd_left v m₂)
    have hgcd_mul : Nat.gcd (u * v) m₂ = Nat.gcd u m₂ * Nat.gcd v m₂ := by
      refine Nat.dvd_antisymm ?_ (hcop_gcds.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left u m₂) v) (Nat.gcd_dvd_right u m₂))
        (Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left v m₂) u) (Nat.gcd_dvd_right v m₂)))
      have hd_uv : Nat.gcd (u * v) m₂ ∣ u * v := Nat.gcd_dvd_left _ _
      have hd_m : Nat.gcd (u * v) m₂ ∣ m₂ := Nat.gcd_dvd_right _ _
      rcases Nat.dvd_mul.mp hd_uv with ⟨d₁, d₂, hd₁, hd₂, heq⟩
      have hd₁_m : d₁ ∣ m₂ := dvd_trans ⟨d₂, heq.symm⟩ hd_m
      have hd₂_m : d₂ ∣ m₂ := dvd_trans ⟨d₁, by rw [← heq, mul_comm]⟩ hd_m
      rw [← heq]
      exact mul_dvd_mul (Nat.dvd_gcd hd₁ hd₁_m) (Nat.dvd_gcd hd₂ hd₂_m)
    have hstep : ∀ d₂ ∈ (Nat.gcd v m₂).divisors,
        a u * (etaF d₂ * a (v * m₂ / d₂ ^ 2)) =
          ∑ d₁ ∈ (Nat.gcd u m₂).divisors,
            etaF (d₁ * d₂) * a (u * v * m₂ / (d₁ * d₂) ^ 2) := by
      intro d₂ hd₂
      have hd₂_dvd : d₂ ∣ Nat.gcd v m₂ := Nat.dvd_of_mem_divisors hd₂
      have hd₂_v : d₂ ∣ v := hd₂_dvd.trans (Nat.gcd_dvd_left v m₂)
      have hd₂_m : d₂ ∣ m₂ := hd₂_dvd.trans (Nat.gcd_dvd_right v m₂)
      have hd₂_pos : 0 < d₂ := Nat.pos_of_mem_divisors hd₂
      have hquot_eq : v * m₂ / d₂ ^ 2 = (v / d₂) * (m₂ / d₂) := by
        have hv_eq : v = d₂ * (v / d₂) := (Nat.mul_div_cancel' hd₂_v).symm
        have hm_eq : m₂ = d₂ * (m₂ / d₂) := (Nat.mul_div_cancel' hd₂_m).symm
        calc v * m₂ / d₂ ^ 2
            = (d₂ * (v / d₂)) * (d₂ * (m₂ / d₂)) / d₂ ^ 2 := by rw [← hv_eq, ← hm_eq]
          _ = d₂ ^ 2 * ((v / d₂) * (m₂ / d₂)) / d₂ ^ 2 := by ring_nf
          _ = (v / d₂) * (m₂ / d₂) := Nat.mul_div_cancel_left _ (pow_pos hd₂_pos 2)
      have hq_ne : v * m₂ / d₂ ^ 2 ≠ 0 := by
        rw [hquot_eq]
        exact mul_ne_zero (Nat.div_ne_zero_iff.mpr ⟨hd₂_pos.ne', Nat.le_of_dvd hv0.bot_lt hd₂_v⟩)
          (Nat.div_ne_zero_iff.mpr ⟨hd₂_pos.ne', Nat.le_of_dvd hm₂.bot_lt hd₂_m⟩)
      have hcop_ud₂ : u.Coprime d₂ := huv.coprime_dvd_right hd₂_v
      have hcop_uvd : u.Coprime (v / d₂) := huv.coprime_dvd_right (Nat.div_dvd_of_dvd hd₂_v)
      have hgcd_q : Nat.gcd u (v * m₂ / d₂ ^ 2) = Nat.gcd u m₂ := by
        rw [hquot_eq, hcop_uvd.symm.gcd_mul_left_cancel_right]
        conv_rhs => rw [← Nat.mul_div_cancel' hd₂_m, hcop_ud₂.symm.gcd_mul_left_cancel_right]
      rw [← mul_assoc, mul_comm (a u) (etaF d₂), mul_assoc, ihu _ hu0 hq_ne, hgcd_q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
      have hd₁_dvd : d₁ ∣ Nat.gcd u m₂ := Nat.dvd_of_mem_divisors hd₁
      have hd₁_u : d₁ ∣ u := hd₁_dvd.trans (Nat.gcd_dvd_left u m₂)
      have hd₁_m : d₁ ∣ m₂ := hd₁_dvd.trans (Nat.gcd_dvd_right u m₂)
      have hd₁_pos : 0 < d₁ := Nat.pos_of_mem_divisors hd₁
      have hcop_d₁d₂ : d₁.Coprime d₂ := hcop_ud₂.coprime_dvd_left hd₁_u
      have hd₁_md₂ : d₁ ∣ m₂ / d₂ := by
        refine hcop_d₁d₂.dvd_of_dvd_mul_left ?_
        rwa [Nat.mul_div_cancel' hd₂_m]
      have hdiv_comb : u * (v * m₂ / d₂ ^ 2) / d₁ ^ 2 = u * v * m₂ / (d₁ * d₂) ^ 2 := by
        have h1 : u * (v * m₂ / d₂ ^ 2) = d₁ ^ 2 * ((u / d₁) * (v / d₂) * (m₂ / d₂ / d₁)) := by
          rw [hquot_eq]
          have hu_eq : u = d₁ * (u / d₁) := (Nat.mul_div_cancel' hd₁_u).symm
          have hm'_eq : m₂ / d₂ = d₁ * (m₂ / d₂ / d₁) := (Nat.mul_div_cancel' hd₁_md₂).symm
          calc u * ((v / d₂) * (m₂ / d₂))
              = (d₁ * (u / d₁)) * ((v / d₂) * (d₁ * (m₂ / d₂ / d₁))) := by
                  rw [← hu_eq, ← hm'_eq]
            _ = d₁ ^ 2 * ((u / d₁) * (v / d₂) * (m₂ / d₂ / d₁)) := by ring
        have h2 : u * v * m₂ = (d₁ * d₂) ^ 2 * ((u / d₁) * (v / d₂) * (m₂ / d₂ / d₁)) := by
          have hu_eq : u = d₁ * (u / d₁) := (Nat.mul_div_cancel' hd₁_u).symm
          have hv_eq : v = d₂ * (v / d₂) := (Nat.mul_div_cancel' hd₂_v).symm
          have hm_eq : m₂ = d₂ * (d₁ * (m₂ / d₂ / d₁)) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hd₂_m, ← Nat.mul_div_cancel' hd₁_md₂]
          calc u * v * m₂
              = (d₁ * (u / d₁)) * (d₂ * (v / d₂)) * (d₂ * (d₁ * (m₂ / d₂ / d₁))) := by
                  rw [← hu_eq, ← hv_eq, ← hm_eq]
            _ = (d₁ * d₂) ^ 2 * ((u / d₁) * (v / d₂) * (m₂ / d₂ / d₁)) := by ring
        rw [h1, h2, Nat.mul_div_cancel_left _ (pow_pos hd₁_pos 2),
          Nat.mul_div_cancel_left _ (pow_pos (mul_pos hd₁_pos hd₂_pos) 2)]
      rw [← mul_assoc, mul_comm (etaF d₂) (etaF d₁), ← heta_mul, hdiv_comb]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm, ← Finset.sum_product', hgcd_mul,
      hcop_gcds.divisors_mul, Finset.sum_map]
    exact (Finset.sum_attach ((Nat.gcd u m₂).divisors ×ˢ (Nat.gcd v m₂).divisors)
      (fun p ↦ etaF (p.1 * p.2) * a (u * v * m₂ / (p.1 * p.2) ^ 2))).symm

/-! ### 2. Multiplicativity of Character Subspaces and $K$-Rationality of Products -/

/-- Pointwise multiplication of modular forms multiplies their nebentypus characters on
$\Gamma_1(M)$. -/
theorem modFormCharSpace_mul {M : ℕ} {k₁ k₂ : ℤ} {χ₁ χ₂ : (ZMod M)ˣ →* ℂˣ}
    {g₁ : ModularForm ((Gamma1 M).map (mapGL ℝ)) k₁}
    {g₂ : ModularForm ((Gamma1 M).map (mapGL ℝ)) k₂}
    (hg₁ : g₁ ∈ TauCeti.modFormCharSpace k₁ χ₁)
    (hg₂ : g₂ ∈ TauCeti.modFormCharSpace k₂ χ₂) :
    g₁.mul g₂ ∈ TauCeti.modFormCharSpace (k₁ + k₂) (χ₁ * χ₂) := by
  rw [TauCeti.mem_modFormCharSpace_iff_nebentypus] at hg₁ hg₂ ⊢
  intro γ
  have hcoe : mapGL ℝ (γ : SL(2, ℤ)) = ((γ : SL(2, ℤ)) : GL (Fin 2) ℝ) := rfl
  rw [ModularForm.coe_mul, hcoe, ← ModularForm.SL_slash, ModularForm.mul_slash_SL2,
    ModularForm.SL_slash, ModularForm.SL_slash, ← hcoe, hg₁ γ, hg₂ γ]
  ext τ
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, MonoidHom.mul_apply, Units.val_mul]
  ring

/-- Closure under `ModularForm.mul` of $q$-expansion rationality over any intermediate field
$K / \mathbb{Q}$. -/
theorem qExpansion_mul_coeff_mem_field {M : ℕ} [NeZero M] (K : IntermediateField ℚ ℂ)
    {k₁ k₂ : ℤ} (g₁ : ModularForm ((Gamma1 M).map (mapGL ℝ)) k₁)
    (g₂ : ModularForm ((Gamma1 M).map (mapGL ℝ)) k₂)
    (hg₁ : ∀ n, (qExpansion 1 g₁).coeff n ∈ K)
    (hg₂ : ∀ n, (qExpansion 1 g₂).coeff n ∈ K) (n : ℕ) :
    (qExpansion 1 (g₁.mul g₂)).coeff n ∈ K := by
  rw [ModularForm.qExpansion_mul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map M),
    PowerSeries.coeff_mul]
  exact K.sum_mem fun p _ ↦ K.mul_mem (hg₁ p.1) (hg₂ p.2)

/-! ### 3. Horizontal Parseval Polarization and Strip Rankin–Selberg Unfolding -/

/-- Point $x + i y \in \mathbb{H}$ for $x \in \mathbb{R}$ and $y > 0$. -/
@[expose] def mkReIm (x : ℝ) {y : ℝ} (hy : 0 < y) : ℍ :=
  ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩

private theorem continuous_mkReIm {y : ℝ} (hy : 0 < y) : Continuous fun x : ℝ ↦ mkReIm x hy := by
  refine UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr ?_
  change Continuous fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I
  fun_prop

private theorem polarize_four_normSq (u v : ℂ) :
    (4 : ℂ)⁻¹ * (((‖u + v‖ ^ 2 : ℝ) : ℂ) - ((‖u - v‖ ^ 2 : ℝ) : ℂ) -
      Complex.I * (((‖u + Complex.I * v‖ ^ 2 : ℝ) : ℂ) -
        ((‖u - Complex.I * v‖ ^ 2 : ℝ) : ℂ))) = conj u * v := by
  have hnorm : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = conj w * w := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  simp only [hnorm, map_add, map_sub, map_mul, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Horizontal Parseval identity pairing a cusp form $F$ against a holomorphic modular form $H_2$
on $[0, 1]$ at height $y > 0$, proved by four-term polarization of
`UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp`. -/
theorem horizontal_parseval_cusp_mod {M : ℕ} [NeZero M] {k₁ k₂ : ℤ}
    (F : CuspForm ((Gamma1 M).map (mapGL ℝ)) k₁)
    (H₂ : ModularForm ((Gamma1 M).map (mapGL ℝ)) k₂) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, conj (F (mkReIm x hy)) * H₂ (mkReIm x hy)) =
      BeilinsonZeta.rankinUnfoldKernel
        (fun n ↦ (qExpansion 1 F).coeff n)
        (fun n ↦ (qExpansion 1 H₂).coeff n) y := by
  have hΓ : (1 : ℝ) ∈ ((Gamma1 M).map (mapGL ℝ)).strictPeriods :=
    TauCeti.one_mem_strictPeriods_Gamma1_map M
  have hlin_hasSum : ∀ c : ℂ, HasSum
      (fun n : ℕ ↦ (((‖(qExpansion 1 F).coeff n + c * (qExpansion 1 H₂).coeff n‖ ^ 2 *
        Real.exp (-(4 * Real.pi * (n : ℝ) * y)) : ℝ) : ℂ)))
      (∫ x in (0 : ℝ)..1, (((‖F (mkReIm x hy) + c * H₂ (mkReIm x hy)‖ ^ 2 : ℝ) : ℂ))) := by
    intro c
    set gc : ℍ → ℂ := fun z ↦ F z + c * H₂ z
    have hper : Function.Periodic (gc ∘ ofComplex) 1 := fun z ↦ by
      have hF_p := SlashInvariantFormClass.periodic_comp_ofComplex F hΓ z
      have hH_p := SlashInvariantFormClass.periodic_comp_ofComplex H₂ hΓ z
      dsimp only [Function.comp_apply, gc] at hF_p hH_p ⊢
      rw [Complex.ofReal_one] at hF_p hH_p
      rw [hF_p, hH_p]
    have hhol : MDiff gc := by
      have hgc_eq : gc = ⇑F + c • ⇑H₂ := rfl
      rw [hgc_eq]
      exact (ModularFormClass.holo F).add ((ModularFormClass.holo H₂).const_smul c)
    have hbdd : UpperHalfPlane.IsBoundedAtImInfty gc :=
      (ModularFormClass.bdd_at_infty F).add ((ModularFormClass.bdd_at_infty H₂).const_mul_left c)
    have hp := UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp zero_lt_one hper hhol hbdd hy
    simp only [inv_one, one_mul, div_one] at hp
    have hq_eq : ∀ n : ℕ, (qExpansion 1 gc).coeff n =
        (qExpansion 1 F).coeff n + c * (qExpansion 1 H₂).coeff n := fun n ↦ by
      have hanF := ModularFormClass.analyticAt_cuspFunction_zero F zero_lt_one hΓ
      have hanH := ModularFormClass.analyticAt_cuspFunction_zero H₂ zero_lt_one hΓ
      have hgc_eq : gc = ⇑F + c • ⇑H₂ := rfl
      rw [hgc_eq, UpperHalfPlane.qExpansion_add hanF (by
        simpa [UpperHalfPlane.cuspFunction_smul hanH.continuousAt] using hanH.const_smul),
        UpperHalfPlane.qExpansion_smul hanH c, map_add, PowerSeries.coeff_smul, smul_eq_mul]
    have hpC : HasSum
        (fun n : ℕ ↦ (((‖(qExpansion 1 gc).coeff n‖ ^ 2 *
          Real.exp (-(4 * Real.pi * (n : ℝ) * y)) : ℝ) : ℂ)))
        (((∫ x in (0 : ℝ)..1, ‖gc (mkReIm x hy)‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.hasSum_ofReal.mpr hp
    simp_rw [hq_eq] at hpC
    rwa [← intervalIntegral.integral_ofReal] at hpC
  have h1 := hlin_hasSum 1
  have hm1 := hlin_hasSum (-1)
  have hI := hlin_hasSum Complex.I
  have hmI := hlin_hasSum (-Complex.I)
  have hcomb := (((h1.sub hm1).sub ((hI.sub hmI).mul_left Complex.I)).mul_left (4 : ℂ)⁻¹)
  have hterm_eq : (fun n : ℕ ↦ (4 : ℂ)⁻¹ *
      ((((‖(qExpansion 1 F).coeff n + 1 * (qExpansion 1 H₂).coeff n‖ ^ 2 *
          Real.exp (-(4 * Real.pi * (n : ℝ) * y)) : ℝ) : ℂ) -
        ((‖(qExpansion 1 F).coeff n + (-1) * (qExpansion 1 H₂).coeff n‖ ^ 2 *
          Real.exp (-(4 * Real.pi * (n : ℝ) * y)) : ℝ) : ℂ)) -
        Complex.I *
          (((‖(qExpansion 1 F).coeff n + Complex.I * (qExpansion 1 H₂).coeff n‖ ^ 2 *
              Real.exp (-(4 * Real.pi * (n : ℝ) * y)) : ℝ) : ℂ) -
            ((‖(qExpansion 1 F).coeff n + (-Complex.I) * (qExpansion 1 H₂).coeff n‖ ^ 2 *
              Real.exp (-(4 * Real.pi * (n : ℝ) * y)) : ℝ) : ℂ)))) =
      fun n : ℕ ↦ conj ((qExpansion 1 F).coeff n) * (qExpansion 1 H₂).coeff n *
        (Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ) := funext fun n ↦ by
    have hexp : -(4 * Real.pi * (n : ℝ) * y) = -4 * Real.pi * (n : ℝ) * y := by ring
    rw [hexp]
    set E : ℂ := (Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ)
    have hpol := polarize_four_normSq ((qExpansion 1 F).coeff n) ((qExpansion 1 H₂).coeff n)
    simp only [Complex.ofReal_mul, E, ← hpol, one_mul, neg_mul, ← sub_eq_add_neg]
    ring
  rw [hterm_eq] at hcomb
  have hint_eq : (4 : ℂ)⁻¹ *
      (((∫ x in (0 : ℝ)..1, ((‖F (mkReIm x hy) + 1 * H₂ (mkReIm x hy)‖ ^ 2 : ℝ) : ℂ)) -
        (∫ x in (0 : ℝ)..1, ((‖F (mkReIm x hy) + (-1) * H₂ (mkReIm x hy)‖ ^ 2 : ℝ) : ℂ))) -
        Complex.I *
          ((∫ x in (0 : ℝ)..1, ((‖F (mkReIm x hy) + Complex.I * H₂ (mkReIm x hy)‖ ^ 2 : ℝ) : ℂ)) -
            (∫ x in (0 : ℝ)..1,
              ((‖F (mkReIm x hy) + (-Complex.I) * H₂ (mkReIm x hy)‖ ^ 2 : ℝ) : ℂ)))) =
      ∫ x in (0 : ℝ)..1, conj (F (mkReIm x hy)) * H₂ (mkReIm x hy) := by
    have hci : ∀ c : ℂ, IntervalIntegrable
        (fun x : ℝ ↦ (((‖F (mkReIm x hy) + c * H₂ (mkReIm x hy)‖ ^ 2 : ℝ) : ℂ))) volume 0 1 :=
      fun c ↦ Continuous.intervalIntegrable (Complex.continuous_ofReal.comp
        ((((ModularFormClass.continuous F).comp (continuous_mkReIm hy)).add
          (continuous_const.mul
            ((ModularFormClass.continuous H₂).comp (continuous_mkReIm hy)))).norm.pow 2)) 0 1
    rw [← intervalIntegral.integral_sub (hci 1) (hci (-1)),
      ← intervalIntegral.integral_sub (hci Complex.I) (hci (-Complex.I)),
      ← intervalIntegral.integral_const_mul Complex.I,
      ← intervalIntegral.integral_sub ((hci 1).sub (hci (-1)))
        (((hci Complex.I).sub (hci (-Complex.I))).const_mul Complex.I),
      ← intervalIntegral.integral_const_mul (4 : ℂ)⁻¹]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [one_mul, neg_mul, ← sub_eq_add_neg]
    exact polarize_four_normSq (F (mkReIm x hy)) (H₂ (mkReIm x hy))
  rw [hint_eq] at hcomb
  exact hcomb.tsum_eq.symm

/-- Open vertical strip $\{w \in \mathbb{H} \mid 0 < \mathrm{Re}(w) < 1\}$. -/
@[expose] def openUnitStrip : Set ℍ := {w : ℍ | 0 < w.re ∧ w.re < 1}

/-- Membership characterization for `openUnitStrip`. -/
@[simp] theorem mem_openUnitStrip_iff (w : ℍ) :
    w ∈ openUnitStrip ↔ 0 < w.re ∧ w.re < 1 :=
  Iff.rfl

/-- Measurability of `openUnitStrip`. -/
theorem measurableSet_openUnitStrip : MeasurableSet openUnitStrip :=
  (isOpen_lt continuous_const UpperHalfPlane.continuous_re).inter
    (isOpen_lt UpperHalfPlane.continuous_re continuous_const) |>.measurableSet

private theorem openUnitStrip_ae_eq_rankinUnfoldStrip :
    openUnitStrip =ᵐ[volume] BeilinsonZeta.rankinUnfoldStrip := by
  have hline : (volume : Measure ℍ) {τ : ℍ | τ.re = 1} = 0 :=
    TauCeti.UpperHalfPlane.volume_setOf_re_eq 1
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun τ hτ ↦ hτ.2 ⟨hτ.1.1, hτ.1.2.le⟩) (measure_empty (μ := volume)),
    measure_mono_null (fun τ hτ ↦ ?_) hline⟩
  rcases hτ with ⟨⟨h0, h1⟩, hnot⟩
  simp only [openUnitStrip, Set.mem_ofPred_eq, not_and] at hnot
  exact le_antisymm h1 (not_lt.mp (hnot h0))

/-- Integrability and Mellin–Dirichlet evaluation of the damped strip Petersson pairing on
`openUnitStrip` for real $\sigma > 2 k + 2$. -/
theorem strip_petersson_im_cpow_eq {M : ℕ} [NeZero M] {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j)
    (hjk : j ≤ k - 1) (F : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ))
    (H₂ : ModularForm ((Gamma1 M).map (mapGL ℝ)) ((k - j : ℕ) : ℤ))
    {σ : ℝ} (hσ : 2 * (k : ℝ) + 2 < σ) :
    IntegrableOn
      (fun z : ℍ ↦ UpperHalfPlane.petersson (k : ℤ) ⇑F (fun u ↦ (u.im : ℂ) ^ (σ : ℂ) * H₂ u) z)
      openUnitStrip volume ∧
    (∫ z in openUnitStrip,
        UpperHalfPlane.petersson (k : ℤ) ⇑F (fun u ↦ (u.im : ℂ) ^ (σ : ℂ) * H₂ u) z) =
      ((4 * Real.pi : ℝ) : ℂ) ^ (-(((k - 1 : ℕ) : ℂ) + (σ : ℂ))) *
        Complex.Gamma (((k - 1 : ℕ) : ℂ) + (σ : ℂ)) *
        LSeries (fun n ↦ conj ((qExpansion 1 F).coeff n) * (qExpansion 1 H₂).coeff n)
          (((k - 1 : ℕ) : ℂ) + (σ : ℂ)) := by
  set K₀ : ℍ → ℂ := fun z ↦
    UpperHalfPlane.petersson (k : ℤ) ⇑F (fun u ↦ (u.im : ℂ) ^ (σ : ℂ) * H₂ u) z
  obtain ⟨B_F, hBF⟩ := CuspFormClass.exists_bound F
  obtain ⟨B_H, hBH⟩ :=
    ModularFormClass.exists_bound (by positivity : (0 : ℤ) ≤ ((k - j : ℕ) : ℤ)) H₂
  obtain ⟨c_F, hc_F, hF_expO⟩ := CuspFormClass.exp_decay_atImInfty' F
  obtain ⟨D_F, hDF_pos, hDF⟩ := hF_expO.exists_pos
  rw [Asymptotics.isBigOWith_iff, UpperHalfPlane.atImInfty, eventually_comap,
    eventually_atTop] at hDF
  obtain ⟨y₁, hy₁⟩ := hDF
  obtain ⟨D_H, hDH_pos, hDH⟩ := (ModularFormClass.bdd_at_infty H₂).exists_pos
  rw [Asymptotics.isBigOWith_iff, UpperHalfPlane.atImInfty, eventually_comap,
    eventually_atTop] at hDH
  obtain ⟨y₂, hy₂⟩ := hDH
  set Y₀ : ℝ := max 1 (max y₁ y₂)
  have hY₀_ge1 : 1 ≤ Y₀ := le_max_left _ _
  have hrect_compact : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) Y₀) :=
    isCompact_Icc.prod isCompact_Icc
  let _ : CompactSpace (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) Y₀) :=
    isCompact_iff_compactSpace.mp hrect_compact
  let mkBox : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) Y₀) → ℍ := fun p ↦
    mkReIm p.1.1 (lt_of_lt_of_le zero_lt_one p.2.2.1)
  have hmkBox_cont : Continuous mkBox := by
    refine UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr ?_
    change Continuous fun p : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) Y₀) ↦
      (p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I
    fun_prop
  have hfBox_cont : Continuous (fun p : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) Y₀) ↦
      ‖F (mkBox p)‖ * ‖H₂ (mkBox p)‖ * p.1.2 ^ ((k : ℝ) + σ - 2)) :=
    (((ModularFormClass.continuous F).comp hmkBox_cont).norm.mul
      ((ModularFormClass.continuous H₂).comp hmkBox_cont).norm).mul
      ((continuous_snd.comp continuous_subtype_val).rpow_const fun p ↦
        Or.inl (lt_of_lt_of_le zero_lt_one p.2.2.1).ne')
  obtain ⟨M_mid, hM_mid⟩ := isCompact_univ.exists_bound_of_continuousOn hfBox_cont.continuousOn
  set C_lo : ℝ := max (|B_F| * |B_H| + |M_mid| + 1) 1
  set C_hi : ℝ := D_F * D_H + 1
  let g_dom : ℝ → ℝ := fun y ↦
    if y ≤ Y₀ then C_lo else C_hi * (y ^ ((k : ℝ) + σ - 2) * Real.exp (-c_F * y))
  have hg_dom_int : IntegrableOn g_dom (Set.Ioi (0 : ℝ)) volume := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) Y₀ ∪ Set.Ioi Y₀ :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ Y₀)).symm
    rw [hsplit, integrableOn_union]
    refine ⟨?_, ?_⟩
    · refine (integrableOn_const (C := C_lo) measure_Ioc_lt_top.ne).congr_fun
        (fun y hy ↦ ?_) measurableSet_Ioc
      simp [g_dom, hy.2]
    · have h_mellin : IntegrableOn
          (fun y : ℝ ↦ C_hi * (y ^ ((k : ℝ) + σ - 2) * Real.exp (-c_F * y)))
          (Set.Ioi (0 : ℝ)) volume := by
        have hs_pos : 0 < (((k : ℝ) + σ - 1 : ℝ) : ℂ).re := by
          simp only [Complex.ofReal_re]
          linarith
        have hbase : MellinConvergent (fun t : ℝ ↦ (Real.exp (-t) : ℂ))
            (((k : ℝ) + σ - 1 : ℝ) : ℂ) := by
          rw [MellinConvergent]
          refine (Complex.GammaIntegral_convergent hs_pos).congr_fun (fun t _ ↦ ?_)
            measurableSet_Ioi
          simp [mul_comm]
        have hmc := (MellinConvergent.comp_mul_left (f := fun t : ℝ ↦ (Real.exp (-t) : ℂ))
          (s := (((k : ℝ) + σ - 1 : ℝ) : ℂ)) hc_F).mpr hbase
        refine IntegrableOn.congr_fun (hmc.norm.const_mul C_hi) (fun y (hy : 0 < y) ↦ ?_)
          measurableSet_Ioi
        dsimp only
        rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
        congr 2
        · congr 1
          ring
        · congr 1
          ring
      refine (h_mellin.mono_set (Set.Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ Y₀))).congr_fun
        (fun y (hy : Y₀ < y) ↦ ?_) measurableSet_Ioi
      simp [g_dom, not_le.mpr hy]
  let Spos : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2}
  let P_fun : ℝ × ℝ → ℂ := fun p ↦
    if hp : p ∈ Spos then
      conj (F (mkReIm p.1 hp)) * H₂ (mkReIm p.1 hp) * (p.2 : ℂ) ^ ((k : ℝ) + σ - 2 : ℂ)
    else 0
  have hP_meas : AEStronglyMeasurable P_fun
      ((volume.prod volume).restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ))) := by
    have hopen : IsOpen Spos := isOpen_lt continuous_const continuous_snd
    have hcont_sub : Continuous fun q : Spos ↦
        conj (F (mkReIm q.1.1 q.2)) * H₂ (mkReIm q.1.1 q.2) *
          (q.1.2 : ℂ) ^ ((k : ℝ) + σ - 2 : ℂ) := by
      have hm : Continuous fun q : Spos ↦ mkReIm q.1.1 q.2 :=
        UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr
          (show Continuous fun q : Spos ↦ (q.1.1 : ℂ) + (q.1.2 : ℂ) * Complex.I
            by fun_prop)
      have hcpow : Continuous fun q : Spos ↦
          (q.1.2 : ℂ) ^ ((k : ℝ) + σ - 2 : ℂ) := by
        have heq : (fun q : Spos ↦ (q.1.2 : ℂ) ^ ((k : ℝ) + σ - 2 : ℂ)) =
            fun q ↦ Complex.exp ((Real.log q.1.2 : ℂ) * ((k : ℝ) + σ - 2 : ℂ)) :=
          funext fun q ↦ by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr q.2.ne'),
              ← Complex.ofReal_log q.2.le]
        rw [heq]
        exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            ((continuous_snd.comp continuous_subtype_val).log fun q ↦ q.2.ne')).mul
            continuous_const)
      exact ((Complex.continuous_conj.comp ((ModularFormClass.continuous F).comp hm)).mul
        ((ModularFormClass.continuous H₂).comp hm)).mul hcpow
    exact (Measurable.dite hcont_sub.measurable measurable_const
      hopen.measurableSet).aestronglyMeasurable
  have hP_bound : ∀ p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ),
      ‖P_fun p‖ ≤ (1 : ℝ) * g_dom p.2 := by
    rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, (hy : 0 < y)⟩
    have hmem : (x, y) ∈ Spos := hy
    rw [one_mul]
    simp only [P_fun, hmem, ↓reduceDIte, norm_mul, RCLike.norm_conj,
      Complex.norm_cpow_eq_rpow_re_of_pos hy]
    have hre : (((k : ℝ) + σ - 2 : ℂ)).re = (k : ℝ) + σ - 2 := by simp
    rw [hre]
    by_cases hyY : y ≤ Y₀
    · simp only [g_dom, hyY, ↓reduceIte]
      by_cases hy1' : y ≤ 1
      · have him_mk : (mkReIm x hy).im = y := by simp [mkReIm]
        have h1 := hBF (mkReIm x hy)
        have h2 := hBH (mkReIm x hy)
        rw [him_mk] at h1 h2
        let zI : ℍ := ⟨Complex.I, by simp⟩
        have hzI_im : zI.im = 1 := Complex.I_im
        have hBF_nn : 0 ≤ B_F := by
          have hb0 := hBF zI
          rw [hzI_im, Real.one_rpow, div_one] at hb0
          exact le_trans (norm_nonneg _) hb0
        have hBH_nn : 0 ≤ B_H := by
          have hb0 := hBH zI
          rw [hzI_im, _root_.one_zpow, div_one, max_self, mul_one] at hb0
          exact le_trans (norm_nonneg _) hb0
        have hmax : max (1 : ℝ) (1 / y ^ ((k - j : ℕ) : ℤ)) = y ^ (-((k - j : ℕ) : ℝ)) := by
          rw [zpow_natCast, one_div, ← Real.rpow_natCast, ← Real.rpow_neg hy.le]
          exact max_eq_right (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy hy1'
            (by linarith [Nat.cast_nonneg (α := ℝ) (k - j)]))
        rw [hmax] at h2
        rw [div_eq_mul_inv, show ((k : ℤ) / 2 : ℝ) = (k : ℝ) / 2 by push_cast; rfl,
          ← Real.rpow_neg hy.le] at h1
        have hprod := mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
          (le_refl (y ^ ((k : ℝ) + σ - 2))) (by positivity) (by positivity)
        have hexp_pos : 0 ≤ -((k : ℝ) / 2) + -((k - j : ℕ) : ℝ) + ((k : ℝ) + σ - 2) := by
          have hkj : ((k - j : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k j
          linarith
        have hy_pow :
            y ^ (-((k : ℝ) / 2)) * y ^ (-((k - j : ℕ) : ℝ)) * y ^ ((k : ℝ) + σ - 2) ≤ 1 := by
          calc y ^ (-((k : ℝ) / 2)) * y ^ (-((k - j : ℕ) : ℝ)) * y ^ ((k : ℝ) + σ - 2)
              = y ^ (-((k : ℝ) / 2) + -((k - j : ℕ) : ℝ) + ((k : ℝ) + σ - 2)) := by
                  rw [← Real.rpow_add hy, ← Real.rpow_add hy]
            _ ≤ 1 := Real.rpow_le_one hy.le hy1' hexp_pos
        calc ‖F (mkReIm x hy)‖ * ‖H₂ (mkReIm x hy)‖ * y ^ ((k : ℝ) + σ - 2)
            ≤ B_F * B_H * (y ^ (-((k : ℝ) / 2)) * y ^ (-((k - j : ℕ) : ℝ)) *
                y ^ ((k : ℝ) + σ - 2)) := by linarith [hprod]
          _ ≤ B_F * B_H * 1 := mul_le_mul_of_nonneg_left hy_pow (mul_nonneg hBF_nn hBH_nn)
          _ ≤ |B_F| * |B_H| := by
              rw [mul_one]
              exact mul_le_mul (le_abs_self B_F) (le_abs_self B_H) hBH_nn (abs_nonneg _)
          _ ≤ C_lo := (show |B_F| * |B_H| ≤ |B_F| * |B_H| + |M_mid| + 1 by
              linarith [abs_nonneg M_mid]).trans (le_max_left _ _)
      · push Not at hy1'
        have hbox_mem : (x, y) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) Y₀ :=
          ⟨⟨hx0.le, hx1⟩, ⟨hy1'.le, hyY⟩⟩
        have hb := hM_mid ⟨(x, y), hbox_mem⟩ (Set.mem_univ _)
        have hmk_eq : mkBox ⟨(x, y), hbox_mem⟩ = mkReIm x hy := rfl
        rw [hmk_eq, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hb
        exact hb.trans ((show M_mid ≤ |B_F| * |B_H| + |M_mid| + 1 by
          linarith [le_abs_self M_mid, mul_nonneg (abs_nonneg B_F) (abs_nonneg B_H)]).trans
          (le_max_left _ _))
    · simp only [g_dom, hyY, ↓reduceIte]
      push Not at hyY
      have hy_ge1 : y₁ ≤ y := (le_max_left y₁ y₂).trans ((le_max_right 1 _).trans hyY.le)
      have hy_ge2 : y₂ ≤ y := (le_max_right y₁ y₂).trans ((le_max_right 1 _).trans hyY.le)
      have him_eq : (mkReIm x hy).im = y := by simp [mkReIm]
      have hf1 := hy₁ y hy_ge1 (mkReIm x hy) him_eq
      have hh2 := hy₂ y hy_ge2 (mkReIm x hy) him_eq
      rw [him_eq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hf1
      simp only [Pi.one_apply, norm_one, mul_one] at hh2
      calc ‖F (mkReIm x hy)‖ * ‖H₂ (mkReIm x hy)‖ * y ^ ((k : ℝ) + σ - 2)
          ≤ (D_F * Real.exp (-c_F * y)) * D_H * y ^ ((k : ℝ) + σ - 2) :=
            mul_le_mul (mul_le_mul hf1 hh2 (norm_nonneg _) (by positivity)) (le_refl _)
              (by positivity) (by positivity)
        _ = (D_F * D_H) * (y ^ ((k : ℝ) + σ - 2) * Real.exp (-c_F * y)) := by ring
        _ ≤ C_hi * (y ^ ((k : ℝ) + σ - 2) * Real.exp (-c_F * y)) :=
            mul_le_mul_of_nonneg_right (by dsimp [C_hi]; linarith) (by positivity)
  have hdom_prod : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) • g_dom p.2)
      ((volume.prod volume).restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ))) := by
    rw [← Measure.prod_restrict]
    exact (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).smul_prod hg_dom_int
  have hP_int : Integrable P_fun
      ((volume.prod volume).restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ))) :=
    hdom_prod.mono' hP_meas (ae_restrict_of_forall_mem
      (measurableSet_Ioc.prod measurableSet_Ioi) fun p hp ↦ by
        simpa only [smul_eq_mul] using hP_bound p hp)
  have hvol_eq : ∀ G : ℍ → ℂ,
      (∀ z ∈ BeilinsonZeta.rankinUnfoldStrip,
        ((z.im ^ 2)⁻¹ : ℝ) • G z = P_fun (z.re, z.im)) →
      (IntegrableOn G BeilinsonZeta.rankinUnfoldStrip volume ∧
        ∫ z in BeilinsonZeta.rankinUnfoldStrip, G z =
          ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ), P_fun p ∂(volume.prod volume)) := by
    intro G hG_eq
    have hmeas_strip : MeasurableSet BeilinsonZeta.rankinUnfoldStrip :=
      (Complex.continuous_re.comp UpperHalfPlane.continuous_coe).measurable measurableSet_Ioc
    have hmeas_dens : Measurable (fun z : ℍ ↦ ((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2)) := by
      refine Continuous.measurable (Continuous.pow (Continuous.div₀ continuous_const ?_ ?_) 2)
      · exact (Complex.continuous_im.comp UpperHalfPlane.continuous_coe).subtype_mk _
      · exact fun z ↦ NNReal.ne_iff.mp z.im_ne_zero
    let hmp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
        (volume.restrict (Set.range UpperHalfPlane.coe)) :=
      ⟨UpperHalfPlane.measurable_coe,
        by rw [UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding.map_comap]⟩
    have himg : UpperHalfPlane.coe '' BeilinsonZeta.rankinUnfoldStrip =
        Complex.measurableEquivRealProd ⁻¹' (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) := by
      ext z
      exact ⟨fun ⟨τ, hτ, hcoe⟩ ↦ hcoe ▸ ⟨hτ, τ.im_pos⟩, fun hz ↦ ⟨⟨z, hz.2⟩, hz.1, rfl⟩⟩
    have hpre_int : Integrable (P_fun ∘ Complex.measurableEquivRealProd)
        (volume.restrict (UpperHalfPlane.coe '' BeilinsonZeta.rankinUnfoldStrip)) := by
      rw [himg]
      have hmp2 := Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb
        Complex.measurableEquivRealProd.measurableEmbedding
        (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ))
      rw [← Measure.volume_eq_prod] at hP_int
      exact (hmp2.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).mpr
        hP_int
    constructor
    · rw [IntegrableOn, UpperHalfPlane.volume_def, restrict_withDensity hmeas_strip,
        integrable_withDensity_iff_integrable_smul hmeas_dens]
      have h1 : Integrable (fun z : ℍ ↦ (P_fun ∘ Complex.measurableEquivRealProd) (z : ℂ))
          ((volume.comap UpperHalfPlane.coe).restrict
            BeilinsonZeta.rankinUnfoldStrip) := by
        have hmp_r := hmp.restrict_preimage_emb
          UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
          (UpperHalfPlane.coe '' BeilinsonZeta.rankinUnfoldStrip)
        rw [Set.preimage_image_eq _ UpperHalfPlane.coe_injective,
          Measure.restrict_restrict
            (UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr
              hmeas_strip),
          Set.inter_eq_self_of_subset_left (Set.image_subset_range _ _)] at hmp_r
        exact (hmp_r.integrable_comp_emb
          UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding).mpr hpre_int
      refine h1.congr (ae_restrict_of_forall_mem hmeas_strip fun z hz ↦ ?_)
      have hnn : ((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) • G z =
          ((z.im ^ 2)⁻¹ : ℝ) • G z := by
        rw [NNReal.smul_def, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk,
          one_div, inv_pow]
      exact (hG_eq z hz).symm.trans hnn.symm
    · rw [UpperHalfPlane.volume_def,
        setIntegral_withDensity_eq_setIntegral_smul hmeas_dens _ hmeas_strip]
      have hcongr_s : EqOn (fun z : ℍ ↦ ((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) • G z)
          (fun z : ℍ ↦ P_fun (Complex.measurableEquivRealProd (z : ℂ)))
          BeilinsonZeta.rankinUnfoldStrip := fun z hz ↦ by
        dsimp only
        rw [NNReal.smul_def, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk,
          one_div, inv_pow]
        exact hG_eq z hz
      rw [setIntegral_congr_fun hmeas_strip hcongr_s,
        ← hmp.setIntegral_image_emb UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
          (fun z : ℂ ↦ P_fun (Complex.measurableEquivRealProd z))
          BeilinsonZeta.rankinUnfoldStrip,
        Measure.restrict_restrict
          (UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr
            hmeas_strip),
        Set.inter_eq_self_of_subset_left (Set.image_subset_range _ _), himg,
        Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
          Complex.measurableEquivRealProd.measurableEmbedding P_fun _,
        Measure.volume_eq_prod]
  have hK₀_pt : ∀ z ∈ BeilinsonZeta.rankinUnfoldStrip,
      ((z.im ^ 2)⁻¹ : ℝ) • K₀ z = P_fun (z.re, z.im) := by
    intro z _
    have hy : 0 < z.im := z.im_pos
    have hmem : (z.re, z.im) ∈ Spos := hy
    have hy_ne : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hz_mk : mkReIm z.re hy = z := UpperHalfPlane.ext (UpperHalfPlane.re_add_im z)
    simp only [K₀, UpperHalfPlane.petersson, P_fun, hmem, ↓reduceDIte]
    rw [hz_mk, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
      ← Complex.cpow_intCast (z.im : ℂ) (k : ℤ), ← Complex.cpow_natCast (z.im : ℂ) 2,
      ← Complex.cpow_neg (z.im : ℂ) ((2 : ℕ) : ℂ)]
    have hpow : ((z.im : ℂ) ^ (-((2 : ℕ) : ℂ))) * ((z.im : ℂ) ^ (σ : ℂ) *
        (z.im : ℂ) ^ ((k : ℤ) : ℂ)) = (z.im : ℂ) ^ ((k : ℝ) + σ - 2 : ℂ) := by
      rw [← Complex.cpow_add _ _ hy_ne, ← Complex.cpow_add _ _ hy_ne]
      congr 1
      push_cast
      ring
    calc ((z.im : ℂ) ^ (-((2 : ℕ) : ℂ))) *
          (conj (F z) * ((z.im : ℂ) ^ (σ : ℂ) * H₂ z) * (z.im : ℂ) ^ ((k : ℤ) : ℂ))
        = conj (F z) * H₂ z *
            (((z.im : ℂ) ^ (-((2 : ℕ) : ℂ))) *
              ((z.im : ℂ) ^ (σ : ℂ) * (z.im : ℂ) ^ ((k : ℤ) : ℂ))) := by ring
      _ = conj (F z) * H₂ z * (z.im : ℂ) ^ ((k : ℝ) + σ - 2 : ℂ) := by rw [hpow]
  obtain ⟨hK₀_int_strip, hK₀_val_strip⟩ := hvol_eq K₀ hK₀_pt
  have hK₀_int_open : IntegrableOn K₀ openUnitStrip volume :=
    (integrableOn_congr_set_ae openUnitStrip_ae_eq_rankinUnfoldStrip).mpr hK₀_int_strip
  have hP_int' : Integrable P_fun
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rwa [Measure.prod_restrict]
  refine ⟨hK₀_int_open, ?_⟩
  rw [setIntegral_congr_set openUnitStrip_ae_eq_rankinUnfoldStrip, hK₀_val_strip,
    ← Measure.prod_restrict, MeasureTheory.integral_prod_symm P_fun hP_int']
  set s' : ℂ := ((k - 1 : ℕ) : ℂ) + (σ : ℂ)
  have hs'_re : 0 < s'.re := by
    simp only [s', Complex.add_re, Complex.natCast_re, Complex.ofReal_re]
    linarith
  have inner_eq : ∀ y ∈ Set.Ioi (0 : ℝ),
      (∫ x in Set.Ioc (0 : ℝ) 1, P_fun (x, y)) =
        BeilinsonZeta.rankinUnfoldKernel
          (fun n ↦ (qExpansion 1 F).coeff n)
          (fun n ↦ (qExpansion 1 H₂).coeff n) y * (y : ℂ) ^ (s' - 1) := by
    intro y (hy : 0 < y)
    have hs'_sub : ((k : ℝ) + σ - 2 : ℂ) = s' - 1 := by
      simp only [s', Nat.cast_sub hk]
      push_cast
      ring
    have hfun : ∀ x : ℝ, P_fun (x, y) =
        (conj (F (mkReIm x hy)) * H₂ (mkReIm x hy)) * (y : ℂ) ^ (s' - 1) := fun x ↦ by
      have hmem : (x, y) ∈ Spos := hy
      simp only [P_fun, hmem, ↓reduceDIte, hs'_sub]
    simp_rw [hfun]
    rw [MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one,
      horizontal_parseval_cusp_mod F H₂ hy]
  rw [setIntegral_congr_fun measurableSet_Ioi inner_eq]
  have ha0 : (qExpansion 1 F).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero F zero_lt_one (TauCeti.one_mem_strictPeriods_Gamma1_map M)
  have hsum_dir : Summable (fun n : ℕ ↦
      ‖conj ((qExpansion 1 F).coeff n) * (qExpansion 1 H₂).coeff n‖ * (n : ℝ) ^ (-s'.re)) := by
    have hsumF : LSeriesSummable (fun n ↦ (qExpansion 1 F).coeff n) (((k : ℝ) + 1 : ℝ) : ℂ) := by
      have hc := CuspForm.LSeriesSummable_qExpansion_coeff F (s := (((k : ℝ) + 1 : ℝ) : ℂ))
        (by
          simp only [Int.cast_natCast, Complex.ofReal_add, Complex.ofReal_natCast,
            Complex.ofReal_one, Complex.add_re, Complex.natCast_re, Complex.one_re,
            half_lt_self_iff]
          positivity)
      rwa [strictWidthInfty_Gamma1] at hc
    have hsumH : LSeriesSummable (fun n ↦ (qExpansion 1 H₂).coeff n)
        ((((k - j : ℕ) : ℝ) + 2 : ℝ) : ℂ) := by
      have habs := ModularForm.abscissaOfAbsConv_qExpansion_coeff_le H₂
      rw [strictWidthInfty_Gamma1] at habs
      refine LSeriesSummable_of_abscissaOfAbsConv_lt_re (habs.trans_lt ?_)
      exact_mod_cast (by simp : (((k - j : ℕ) : ℤ) : ℝ) + 1 < ((k - j : ℕ) : ℝ) + 2)
    have hF_bd : ∀ n : ℕ, n ≠ 0 → ‖(qExpansion 1 F).coeff n‖ * (n : ℝ) ^ (-((k : ℝ) + 1)) ≤
        tsum (fun m ↦ ‖LSeries.term (fun r ↦ (qExpansion 1 F).coeff r)
          (((k : ℝ) + 1 : ℝ) : ℂ) m‖) := fun n hn ↦ by
      have ht : ‖(qExpansion 1 F).coeff n‖ * (n : ℝ) ^ (-((k : ℝ) + 1)) =
          ‖LSeries.term (fun r ↦ (qExpansion 1 F).coeff r) (((k : ℝ) + 1 : ℝ) : ℂ) n‖ := by
        rw [LSeries.norm_term_eq]
        simp only [hn, ↓reduceIte, Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg n),
          div_eq_mul_inv]
      rw [ht]
      exact Summable.le_tsum hsumF.norm n fun _ _ ↦ norm_nonneg _
    set CF : ℝ := tsum (fun m ↦ ‖LSeries.term (fun r ↦ (qExpansion 1 F).coeff r)
      (((k : ℝ) + 1 : ℝ) : ℂ) m‖)
    refine (hsumH.norm.mul_left CF).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ha0]
    · rw [norm_mul, RCLike.norm_conj, LSeries.norm_term_eq]
      simp only [hn, ↓reduceIte, Complex.ofReal_re]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hF_le : ‖(qExpansion 1 F).coeff n‖ ≤ CF * (n : ℝ) ^ ((k : ℝ) + 1) := by
        have h := mul_le_mul_of_nonneg_right (hF_bd n hn)
          (Real.rpow_nonneg hn_pos.le ((k : ℝ) + 1))
        rwa [mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one] at h
      have hexp_le : ((k : ℝ) + 1) + (-s'.re) ≤ -(((k - j : ℕ) : ℝ) + 2) := by
        simp only [s', Complex.add_re, Complex.natCast_re, Complex.ofReal_re]
        have hkj : ((k - j : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : j ≤ k)]
          have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
          linarith
        linarith
      calc ‖(qExpansion 1 F).coeff n‖ * ‖(qExpansion 1 H₂).coeff n‖ * (n : ℝ) ^ (-s'.re)
          ≤ (CF * (n : ℝ) ^ ((k : ℝ) + 1)) * ‖(qExpansion 1 H₂).coeff n‖ * (n : ℝ) ^ (-s'.re) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hF_le (norm_nonneg _)) (by positivity)
        _ = CF * ‖(qExpansion 1 H₂).coeff n‖ *
              ((n : ℝ) ^ ((k : ℝ) + 1) * (n : ℝ) ^ (-s'.re)) := by ring
        _ = CF * ‖(qExpansion 1 H₂).coeff n‖ *
              ((n : ℝ) ^ (((k : ℝ) + 1) + (-s'.re))) := by
            rw [← Real.rpow_add hn_pos ((k : ℝ) + 1) (-s'.re)]
        _ ≤ CF * ‖(qExpansion 1 H₂).coeff n‖ *
              ((n : ℝ) ^ (-(((k - j : ℕ) : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hexp_le)
              (mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _))
        _ = CF * (‖(qExpansion 1 H₂).coeff n‖ / (n : ℝ) ^ (((k - j : ℕ) : ℝ) + 2)) := by
            rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv, mul_assoc]
  exact BeilinsonZeta.rankinUnfold_dirichlet ha0 hs'_re hsum_dir

end PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods
