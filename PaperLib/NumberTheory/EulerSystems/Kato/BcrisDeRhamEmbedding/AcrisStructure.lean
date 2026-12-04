/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding.DeRhamGalois

import Mathlib.RingTheory.DividedPowers.RatAlgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Structure of $A_{\mathrm{cris}}^{\mathrm{alg}}$ and $(p)$-Adic Completeness

Establishes the divided-power isomorphism
$A_{\mathrm{cris}}^{\mathrm{alg}} \simeq A_{\mathrm{cris}}^0 \subset A_{\mathrm{inf}}[1/p]$,
the exact $\xi$-adic filtration criterion modulo $p$, and the $(p)$-adic completeness of
$A_{\mathrm{inf}} / (\xi)^m$ for all $m$.
-/

public section

noncomputable section

open DividedPowers Ideal Submodule TauCeti TauCeti.Huber TauCeti.Perfectoid PadicHodge
open scoped Nat nonZeroDivisors Pointwise Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding

/-! ### 2. Structure of $A_{\mathrm{cris}}^{\mathrm{alg}}$, Embedding
$j_{\mathrm{cris}} : B_{\mathrm{cris}} \hookrightarrow B_{\mathrm{dR}}$, and `IsDomain Bcris` -/

section CrystallineToDeRham

variable (p : ℕ) [hp : Fact p.Prime]

/-- Chosen generator $\xi$ of $\ker(\theta : A_{\inf}(\mathcal{O}_{\mathbb{C}_p}) \to
\mathcal{O}_{\mathbb{C}_p})$. -/
def xiGen : Ainf p (OCp p) :=
  (IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta (p := p) (A := OCp p)).principal.choose

theorem ker_fontaineTheta_eq_span_xiGen :
    RingHom.ker (WittVector.fontaineTheta (OCp p) p) = Ideal.span {xiGen p} :=
  (IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta (p := p) (A := OCp p)).principal.choose_spec

theorem xiGen_mem_nonZeroDivisors : xiGen p ∈ (Ainf p (OCp p))⁰ :=
  IsIntegralPerfectoid.mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span
    (ker_fontaineTheta_eq_span_xiGen p)

private lemma p_mem_nonZeroDivisors_ainf : (p : Ainf p (OCp p)) ∈ (Ainf p (OCp p))⁰ := by
  rw [mem_nonZeroDivisors_iff]
  have hzero : ∀ x : Ainf p (OCp p), x * (p : Ainf p (OCp p)) = 0 → x = 0 := fun x hx ↦ by
    refine WittVector.ext fun i ↦ ?_
    have hcoeff : (x.coeff i) ^ p = 0 := by
      have h := congrArg (fun w : Ainf p (OCp p) ↦ w.coeff (i + 1)) hx
      simpa [WittVector.mul_charP_coeff_succ] using h
    apply (frobeniusEquiv (PeriodTilt p (OCp p)) p).injective
    rw [WittVector.zero_coeff, map_zero]
    exact hcoeff
  exact ⟨fun x hx ↦ hzero x (mul_comm (p : Ainf p (OCp p)) x ▸ hx), hzero⟩

private lemma ainf_to_wInvP_injective :
    Function.Injective (algebraMap (Ainf p (OCp p)) (WInvP p)) :=
  IsLocalization.injective (WInvP p) (Submonoid.powers_le.mpr (p_mem_nonZeroDivisors_ainf p))

private lemma natCast_dvd_of_mul_mem_xiGen_pow {m n : ℕ} (hn : n ≠ 0) {a : Ainf p (OCp p)}
    (ha : (n : Ainf p (OCp p)) * a ∈ Ideal.span {xiGen p} ^ m) :
    a ∈ Ideal.span {xiGen p} ^ m := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    have ha1 : (n : Ainf p (OCp p)) * a ∈ Ideal.span {xiGen p} :=
      Ideal.pow_le_self (Nat.succ_ne_zero m) ha
    rw [← ker_fontaineTheta_eq_span_xiGen p, RingHom.mem_ker, map_mul, map_natCast] at ha1
    have htheta0 : WittVector.fontaineTheta (OCp p) p a = 0 :=
      (mul_eq_zero.mp ha1).resolve_left (Nat.cast_ne_zero.mpr hn)
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp
      ((ker_fontaineTheta_eq_span_xiGen p) ▸ RingHom.mem_ker.mpr htheta0)
    rw [Ideal.span_singleton_pow] at ha ⊢
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ha
    have hmul : xiGen p * ((n : Ainf p (OCp p)) * b) = xiGen p * (xiGen p ^ m * c) := by
      calc xiGen p * ((n : Ainf p (OCp p)) * b) = (n : Ainf p (OCp p)) * (xiGen p * b) := by ring
        _ = xiGen p ^ (m + 1) * c := hc
        _ = xiGen p * (xiGen p ^ m * c) := by rw [pow_succ']; ring
    have hnb : (n : Ainf p (OCp p)) * b ∈ Ideal.span {xiGen p} ^ m := by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨c, (mul_cancel_left_mem_nonZeroDivisors (xiGen_mem_nonZeroDivisors p)).mp hmul⟩
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (Ideal.span_singleton_pow (xiGen p) m ▸ ih hnb)
    exact Ideal.mem_span_singleton.mpr ⟨d, by rw [hd, pow_succ']; ring⟩

/-- The image of the generator $\xi \in A_{\inf}(\mathcal{O}_{\mathbb{C}_p})$ in
$A_{\inf}(\mathcal{O}_{\mathbb{C}_p})[1/p]$. -/
def xiW : WInvP p := algebraMap (Ainf p (OCp p)) (WInvP p) (xiGen p)

@[simp]
theorem xiW_def : xiW p = algebraMap (Ainf p (OCp p)) (WInvP p) (xiGen p) := by rfl

theorem kerThetaInvP_eq_span_xiW : kerThetaInvP p = Ideal.span {xiW p} :=
  ker_fontaineThetaInvertP_eq_span (ker_fontaineTheta_eq_span_xiGen p)

theorem xiW_mem_nonZeroDivisors : xiW p ∈ (WInvP p)⁰ :=
  IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (p : Ainf p (OCp p))) (WInvP p)
    (xiGen_mem_nonZeroDivisors p)

theorem mem_span_xiGen_pow_of_algebraMap_mem_span_xiW_pow {m : ℕ} {a : Ainf p (OCp p)}
    (ha : algebraMap (Ainf p (OCp p)) (WInvP p) a ∈ Ideal.span {xiW p} ^ m) :
    a ∈ Ideal.span {xiGen p} ^ m := by
  rw [Ideal.span_singleton_pow] at ha
  rcases Ideal.mem_span_singleton.mp ha with ⟨c, hc⟩
  obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj (p : Ainf p (OCp p)) c
  have hmul : algebraMap (Ainf p (OCp p)) (WInvP p) ((p : Ainf p (OCp p)) ^ k * a) =
      algebraMap (Ainf p (OCp p)) (WInvP p) (xiGen p ^ m * b) := by
    rw [map_mul, map_pow, map_natCast, hc, map_mul, map_pow]
    calc (p : WInvP p) ^ k * (xiW p ^ m * c)
        = xiW p ^ m * (c * (algebraMap (Ainf p (OCp p)) (WInvP p) (p : Ainf p (OCp p))) ^ k) := by
          rw [map_natCast]; ring
      _ = xiW p ^ m * algebraMap (Ainf p (OCp p)) (WInvP p) b := by rw [hb]
  have hpa : ((p ^ k : ℕ) : Ainf p (OCp p)) * a ∈ Ideal.span {xiGen p} ^ m := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Nat.cast_pow]
    exact ⟨b, ainf_to_wInvP_injective p hmul⟩
  exact natCast_dvd_of_mul_mem_xiGen_pow p (pow_ne_zero k hp.out.ne_zero) hpa

/-- The $n$-th divided power $\xi^n / n!$ inside $A_{\inf}(\mathcal{O}_{\mathbb{C}_p})[1/p]$. -/
def dpXi (n : ℕ) : WInvP p := padicToWInvP p ((n ! : ℚ_[p])⁻¹) * xiW p ^ n

theorem padicToWInvP_natCast (n : ℕ) : padicToWInvP p (n : ℚ_[p]) = (n : WInvP p) :=
  map_natCast (padicToWInvP p) n

private lemma dpXi_zero : dpXi p 0 = 1 := by simp [dpXi]

private lemma dpXi_one : dpXi p 1 = xiW p := by simp [dpXi]

theorem factorial_mul_dpXi (n : ℕ) : (n ! : WInvP p) * dpXi p n = xiW p ^ n := by
  rw [dpXi, ← mul_assoc, ← padicToWInvP_natCast, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

private lemma dpXi_mul (m n : ℕ) :
    dpXi p m * dpXi p n = ((m + n).choose m : WInvP p) * dpXi p (m + n) := by
  have hchooseN : (m + n).choose m * m ! * n ! = (m + n)! := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
  have hchoose : ((m + n).choose m : ℚ_[p]) * (m ! : ℚ_[p]) * (n ! : ℚ_[p]) =
      ((m + n)! : ℚ_[p]) := by
    exact_mod_cast hchooseN
  have hrat : (m ! : ℚ_[p])⁻¹ * (n ! : ℚ_[p])⁻¹ =
      ((m + n).choose m : ℚ_[p]) * ((m + n)! : ℚ_[p])⁻¹ := by
    have hm0 : (m ! : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hn0 : (n ! : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hch0 : ((m + n).choose m : ℚ_[p]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right m n)).ne'
    rw [← hchoose]; field_simp
  calc dpXi p m * dpXi p n
      = padicToWInvP p ((m ! : ℚ_[p])⁻¹ * (n ! : ℚ_[p])⁻¹) * xiW p ^ (m + n) := by
        simp only [dpXi, map_mul, pow_add]; ring
    _ = ((m + n).choose m : WInvP p) * dpXi p (m + n) := by
        rw [hrat, map_mul, padicToWInvP_natCast, dpXi, mul_assoc]

theorem dpXi_mem_span_xiW_pow {m n : ℕ} (hmn : m ≤ n) :
    dpXi p n ∈ Ideal.span {xiW p} ^ m := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact ⟨padicToWInvP p (((m + t)! : ℚ_[p])⁻¹) * xiW p ^ t, by simp only [dpXi, pow_add]; ring⟩

theorem natCast_unit_in_ainf_of_not_dvd {n : ℕ} (hn : ¬ p ∣ n) :
    ∃ u : (Ainf p (OCp p))ˣ, (u : Ainf p (OCp p)) = (n : Ainf p (OCp p)) := by
  have hu : IsUnit (n : ℤ_[p]) := by
    by_contra hnu
    have hlt : ‖(n : ℤ_[p])‖ < 1 :=
      lt_of_le_of_ne (PadicInt.norm_le_one _) fun h ↦ hnu (PadicInt.isUnit_iff.mpr h)
    have hdvd : (p : ℤ_[p]) ∣ (n : ℤ_[p]) := (PadicInt.norm_lt_one_iff_dvd (n : ℤ_[p])).mp hlt
    have hz0 : (n : ZMod p) = 0 := by
      have h1 : PadicInt.toZMod (n : ℤ_[p]) = 0 := by
        rcases hdvd with ⟨c, hc⟩
        rw [hc, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
      simpa [map_natCast] using h1
    exact hn ((ZMod.natCast_eq_zero_iff n p).mp hz0)
  exact ⟨(hu.map (padicIntToAinf p (OCp p))).unit, by simp⟩

private def acrisZeroSubmodule : Submodule (Ainf p (OCp p)) (WInvP p) :=
  Submodule.span (Ainf p (OCp p)) (Set.range (dpXi p))

private lemma dpXi_mem_acrisZeroSubmodule (n : ℕ) : dpXi p n ∈ acrisZeroSubmodule p :=
  Submodule.subset_span ⟨n, rfl⟩

private lemma algebraMap_mem_acrisZeroSubmodule (a : Ainf p (OCp p)) :
    algebraMap (Ainf p (OCp p)) (WInvP p) a ∈ acrisZeroSubmodule p := by
  have h : algebraMap (Ainf p (OCp p)) (WInvP p) a = a • dpXi p 0 := by
    rw [dpXi_zero, Algebra.smul_def, mul_one]
  exact h ▸ Submodule.smul_mem _ a (dpXi_mem_acrisZeroSubmodule p 0)

/-- The $A_{\inf}$-subalgebra $A_{\mathrm{cris}}^0 \subset A_{\inf}[1/p]$ generated by the divided
powers $\xi^n / n!$. -/
def AcrisZero : Subalgebra (Ainf p (OCp p)) (WInvP p) where
  carrier := acrisZeroSubmodule p
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' := algebraMap_mem_acrisZeroSubmodule p
  one_mem' := by simpa [dpXi_zero] using dpXi_mem_acrisZeroSubmodule p 0
  mul_mem' {x y} hx hy := by
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [add_mul]; exact add_mem hu hv)
      (fun a u _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hu) hx
    rintro _ ⟨m, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [mul_add]; exact add_mem hu hv)
      (fun b u _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ b hu) hy
    rintro _ ⟨n, rfl⟩
    rw [dpXi_mul]
    have h : (((m + n).choose m : ℕ) : WInvP p) * dpXi p (m + n) =
        (((m + n).choose m : ℕ) : Ainf p (OCp p)) • dpXi p (m + n) := by
      rw [Algebra.smul_def, map_natCast]
    exact h ▸ Submodule.smul_mem _ _ (dpXi_mem_acrisZeroSubmodule p (m + n))

/-- The $n$-th divided power $\xi^n / n!$ viewed as an element of `AcrisZero p`. -/
def acrisZeroDpXi (n : ℕ) : AcrisZero p := ⟨dpXi p n, dpXi_mem_acrisZeroSubmodule p n⟩

@[simp]
theorem acrisZeroDpXi_val (n : ℕ) : (acrisZeroDpXi p n : WInvP p) = dpXi p n := by rfl

theorem acrisZero_eq_span_dpXi (z : AcrisZero p) :
    ∃ (K : ℕ) (b : ℕ → Ainf p (OCp p)),
      z = ∑ k ∈ Finset.range (K + 1),
        algebraMap (Ainf p (OCp p)) (AcrisZero p) (b k) * acrisZeroDpXi p k := by
  have hz : (z : WInvP p) ∈ Submodule.span (Ainf p (OCp p)) (Set.range (dpXi p)) := z.2
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hz
  obtain ⟨f, hf⟩ := hz
  let K : ℕ := f.support.sup id
  refine ⟨K, fun k ↦ f k, Subtype.ext ?_⟩
  rw [← hf, Finsupp.sum]
  change ∑ a ∈ f.support, f a • dpXi p a = (AcrisZero p).val _
  rw [map_sum]
  refine (Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
    fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.mp hk]).trans
      (Finset.sum_congr rfl fun k _ ↦ by
        rw [map_mul, Algebra.smul_def]; rfl)

private def acrisZeroDPIdeal : Ideal (AcrisZero p) :=
  Ideal.span ({(p : AcrisZero p)} ∪ Set.range (fun n ↦ acrisZeroDpXi p (n + 1)))

private lemma dpXi_pow_div_factorial (k n : ℕ) (hk : k ≠ 0) :
    ∃ c : ℕ, padicToWInvP p ((n ! : ℚ_[p])⁻¹) * (dpXi p k) ^ n =
      (c : WInvP p) * dpXi p (n * k) := by
  induction n with
  | zero => exact ⟨1, by simp [dpXi_zero]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    have hch_div : (n + 1) ∣ (n * k + k).choose k := by
      have h := Nat.add_one_mul_choose_eq (n * k + k - 1) (k - 1)
      have h1 : 1 ≤ n * k + k := Nat.add_pos_right _ (Nat.pos_of_ne_zero hk)
      rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)] at h
      have hmul : k * (n * k + k).choose k = k * ((n + 1) * (n * k + k - 1).choose (k - 1)) := by
        have : n * k + k = (n + 1) * k := by ring
        linarith
      exact ⟨(n * k + k - 1).choose (k - 1), Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) hmul⟩
    obtain ⟨q, hq⟩ := hch_div
    refine ⟨c * q, ?_⟩
    have hqQ : ((n + 1 : ℕ) : ℚ_[p])⁻¹ * ((n * k + k).choose k : ℚ_[p]) = (q : ℚ_[p]) := by
      have hn1 : ((n + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hq' : ((n * k + k).choose k : ℚ_[p]) = ((n + 1 : ℕ) : ℚ_[p]) * (q : ℚ_[p]) := by
        exact_mod_cast hq
      rw [hq', inv_mul_cancel_left₀ hn1]
    have hfac : (((n + 1)! : ℚ_[p])⁻¹) = ((n + 1 : ℕ) : ℚ_[p])⁻¹ * (n ! : ℚ_[p])⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    calc padicToWInvP p (((n + 1)! : ℚ_[p])⁻¹) * dpXi p k ^ (n + 1)
        = padicToWInvP p ((n + 1 : ℕ) : ℚ_[p])⁻¹ *
            (padicToWInvP p (n ! : ℚ_[p])⁻¹ * dpXi p k ^ n) * dpXi p k := by
          rw [hfac, map_mul, pow_succ]; ring
      _ = padicToWInvP p ((n + 1 : ℕ) : ℚ_[p])⁻¹ *
            ((c : WInvP p) * dpXi p (n * k)) * dpXi p k := by rw [hc]
      _ = (c : WInvP p) * (padicToWInvP p ((n + 1 : ℕ) : ℚ_[p])⁻¹ *
            ((n * k + k).choose k : WInvP p)) * dpXi p ((n + 1) * k) := by
          have : dpXi p (n * k) * dpXi p k = ((n * k + k).choose k : WInvP p) *
              dpXi p ((n + 1) * k) := by
            rw [dpXi_mul, Nat.choose_symm_add, add_mul, one_mul]
          calc padicToWInvP p ((n + 1 : ℕ) : ℚ_[p])⁻¹ * ((c : WInvP p) * dpXi p (n * k)) * dpXi p k
              = (c : WInvP p) * (padicToWInvP p ((n + 1 : ℕ) : ℚ_[p])⁻¹ *
                  (dpXi p (n * k) * dpXi p k)) := by ring
            _ = _ := by rw [this]; ring
      _ = ((c * q : ℕ) : WInvP p) * dpXi p ((n + 1) * k) := by
          rw [← padicToWInvP_natCast p ((n * k + k).choose k), ← map_mul, hqQ,
            padicToWInvP_natCast, Nat.cast_mul]

private lemma acrisZeroDPIdeal_hmem :
    ∀ {x : AcrisZero p}, x ∈ acrisZeroDPIdeal p →
      ∀ n : ℕ, ∃ y : AcrisZero p, (n ≠ 0 → y ∈ acrisZeroDPIdeal p) ∧
        (y : WInvP p) = padicToWInvP p ((n ! : ℚ_[p])⁻¹) * (x : WInvP p) ^ n := by
  intro x hx
  refine Submodule.span_induction ?_ (fun n ↦ ?_) (fun u v _ _ hu hv n ↦ ?_)
    (fun r u _ hu n ↦ ?_) hx
  · rintro g (hg | ⟨k, rfl⟩) n
    · rw [Set.mem_singleton_iff] at hg; subst hg
      rcases eq_or_ne n 0 with rfl | hn
      · exact ⟨1, fun h ↦ (h rfl).elim, by simp⟩
      · have hdp : (PadicInt.dividedPowers p).dpow n (p : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p])} :=
          (PadicInt.dividedPowers p).dpow_mem hn (Ideal.mem_span_singleton_self _)
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hdp
        refine ⟨algebraMap (Ainf p (OCp p)) (AcrisZero p) (padicIntToAinf p (OCp p) c) *
            (p : AcrisZero p), fun _ ↦ Ideal.mul_mem_left _ _
              (Ideal.subset_span (Or.inl rfl)), ?_⟩
        have hcoe := PadicInt.coe_dpow_eq p n (p : ℤ_[p])
        have hp_mem_I : (p : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p])} := Ideal.mem_span_singleton_self _
        rw [hc, PadicInt.coe_mul, PadicInt.coe_natCast] at hcoe
        simp only [hp_mem_I, ↓reduceDIte, Ring.inverse_eq_inv'] at hcoe
        have hmap := congrArg (padicToWInvP p) hcoe
        rw [map_mul, padicToWInvP_natCast, map_mul, map_pow, padicToWInvP_natCast] at hmap
        have hcW : padicToWInvP p (c : ℚ_[p]) =
            algebraMap (Ainf p (OCp p)) (WInvP p) (padicIntToAinf p (OCp p) c) :=
          padicToWInvP_padicInt p c
        have hpW : ((p : AcrisZero p) : WInvP p) = (p : WInvP p) :=
          map_natCast (AcrisZero p).val p
        change algebraMap (Ainf p (OCp p)) (WInvP p) (padicIntToAinf p (OCp p) c) *
          (p : WInvP p) = _
        rw [mul_comm, ← hcW, hmap, hpW]
    · rcases eq_or_ne n 0 with rfl | hn
      · exact ⟨1, fun h ↦ (h rfl).elim, by simp⟩
      · obtain ⟨c, hc⟩ := dpXi_pow_div_factorial p (k + 1) n (Nat.succ_ne_zero k)
        refine ⟨(c : AcrisZero p) * acrisZeroDpXi p (n * (k + 1)), fun _ ↦ ?_, ?_⟩
        · have hpos : 0 < n * (k + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.succ_pos k)
          have hmem : acrisZeroDpXi p (n * (k + 1)) ∈ acrisZeroDPIdeal p :=
            Ideal.subset_span (Or.inr ⟨n * (k + 1) - 1, by
              dsimp only; rw [Nat.sub_add_cancel hpos]⟩)
          exact Ideal.mul_mem_left _ _ hmem
        · change (c : WInvP p) * dpXi p (n * (k + 1)) = _; exact hc.symm
  · rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨1, fun h ↦ (h rfl).elim, by simp⟩
    · exact ⟨0, fun _ ↦ Ideal.zero_mem _, by simp [zero_pow hn]⟩
  · choose yu hyu_mem hyu_eq using hu
    choose yv hyv_mem hyv_eq using hv
    refine ⟨∑ i ∈ Finset.range (n + 1), yu i * yv (n - i), fun hn ↦ ?_, ?_⟩
    · refine Ideal.sum_mem _ fun i hi ↦ ?_
      rcases eq_or_ne i 0 with rfl | hi0
      · exact Ideal.mul_mem_left _ _ (hyv_mem (n - 0) (by omega))
      · exact Ideal.mul_mem_right _ _ (hyu_mem i hi0)
    · change (AcrisZero p).val _ = _
      rw [map_sum, Subalgebra.coe_add, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      change (yu i : WInvP p) * (yv (n - i) : WInvP p) = _
      rw [hyu_eq i, hyv_eq (n - i)]
      have h1 : (n.choose i : ℚ_[p]) * ((i ! : ℚ_[p]) * ((n - i)! : ℚ_[p])) = (n ! : ℚ_[p]) := by
        have hN := Nat.choose_mul_factorial_mul_factorial hin
        have hN' : n.choose i * (i ! * (n - i)!) = n ! := by linarith
        exact_mod_cast hN'
      have hrat : (i ! : ℚ_[p])⁻¹ * ((n - i)! : ℚ_[p])⁻¹ =
          (n ! : ℚ_[p])⁻¹ * (n.choose i : ℚ_[p]) := by
        have hi0 : (i ! : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
        have hni0 : ((n - i)! : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
        have hch0 : (n.choose i : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hin).ne'
        rw [← h1]; field_simp
      calc padicToWInvP p (i ! : ℚ_[p])⁻¹ * (u : WInvP p) ^ i *
              (padicToWInvP p ((n - i)! : ℚ_[p])⁻¹ * (v : WInvP p) ^ (n - i))
          = padicToWInvP p ((i ! : ℚ_[p])⁻¹ * ((n - i)! : ℚ_[p])⁻¹) *
              ((u : WInvP p) ^ i * (v : WInvP p) ^ (n - i)) := by rw [map_mul]; ring
        _ = padicToWInvP p (n ! : ℚ_[p])⁻¹ *
              ((u : WInvP p) ^ i * (v : WInvP p) ^ (n - i) * (n.choose i : WInvP p)) := by
            rw [hrat, map_mul, padicToWInvP_natCast]; ring
  · obtain ⟨y, hy_mem, hy_eq⟩ := hu n
    refine ⟨r ^ n * y, fun hn ↦ Ideal.mul_mem_left _ _ (hy_mem hn), ?_⟩
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hy_eq, smul_eq_mul, Subalgebra.coe_mul, mul_pow]
    ring

private def acrisZeroDividedPowers : DividedPowers (acrisZeroDPIdeal p) := by
  classical
  letI : Algebra ℚ (WInvP p) := ((padicToWInvP p).comp (algebraMap ℚ ℚ_[p])).toAlgebra
  refine DividedPowers.ofInjective (A := AcrisZero p) (B := WInvP p) (I := acrisZeroDPIdeal p)
    (J := ⊤) (AcrisZero p).toSubring.subtype (AcrisZero p).toSubring.subtype_injective
    (DividedPowers.RatAlgebra.dividedPowers (⊤ : Ideal (WInvP p))) ?_ ?_
  · rw [Ideal.eq_top_iff_one]
    have hp0 : (p : AcrisZero p) ∈ acrisZeroDPIdeal p := Ideal.subset_span (Or.inl rfl)
    have hp_mem :
        (p : WInvP p) ∈ Ideal.map (AcrisZero p).toSubring.subtype (acrisZeroDPIdeal p) := by
      simpa using Ideal.mem_map_of_mem (AcrisZero p).toSubring.subtype hp0
    have hmul := Ideal.mul_mem_left _ (padicToWInvP p ((p : ℚ_[p])⁻¹)) hp_mem
    rwa [← padicToWInvP_natCast, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero), map_one] at hmul
  · intro n x hx
    obtain ⟨y, hy_mem, hy_eq⟩ := acrisZeroDPIdeal_hmem p hx n
    refine ⟨y, hy_mem, ?_⟩
    rw [DividedPowers.RatAlgebra.dpow_apply]
    simp only [Submodule.mem_top, ↓reduceIte]
    change (y : WInvP p) = Ring.inverse (n ! : WInvP p) * (x : WInvP p) ^ n
    rw [hy_eq]
    congr 1
    have hne : (n ! : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hmul : (n ! : WInvP p) * padicToWInvP p ((n ! : ℚ_[p])⁻¹) = 1 := by
      rw [← padicToWInvP_natCast, ← map_mul, mul_inv_cancel₀ hne, map_one]
    have hunit : IsUnit (n ! : WInvP p) := by
      simpa [padicToWInvP_natCast] using (IsUnit.mk0 _ hne).map (padicToWInvP p)
    rw [Ring.inverse_of_isUnit hunit]
    exact hunit.mul_left_cancel (by rw [hunit.mul_val_inv, hmul])

private lemma acrisZeroDividedPowers_dpow_coe {x : AcrisZero p} (hx : x ∈ acrisZeroDPIdeal p)
    (n : ℕ) :
    ((acrisZeroDividedPowers p).dpow n x : WInvP p) =
      padicToWInvP p ((n ! : ℚ_[p])⁻¹) * (x : WInvP p) ^ n := by
  have hfac := (acrisZeroDividedPowers p).factorial_mul_dpow_eq_pow hx (n := n)
  have hval := congrArg Subtype.val hfac
  have hne : (n ! : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hunit : IsUnit (n ! : WInvP p) := by
    simpa [padicToWInvP_natCast] using (IsUnit.mk0 _ hne).map (padicToWInvP p)
  apply hunit.mul_right_inj.mp
  rw [← mul_assoc, ← padicToWInvP_natCast, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul]
  simpa using hval

private lemma isDPMorphism_padicInt_acrisZero :
    (PadicInt.dividedPowers p).IsDPMorphism (acrisZeroDividedPowers p)
      (algebraMap ℤ_[p] (AcrisZero p)) := by
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨?_, fun n _ a ha ↦ ?_⟩
  · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, map_natCast]
    exact Ideal.subset_span (Or.inl rfl)
  · have ha_mem : algebraMap ℤ_[p] (AcrisZero p) a ∈ acrisZeroDPIdeal p := by
      rcases Ideal.mem_span_singleton.mp ha with ⟨b, rfl⟩
      rw [map_mul, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl))
    apply Subtype.ext
    rw [acrisZeroDividedPowers_dpow_coe p ha_mem n]
    have hcoe := PadicInt.coe_dpow_eq p n a
    simp only [ha, ↓reduceDIte, Ring.inverse_eq_inv'] at hcoe
    have hmap := congrArg (padicToWInvP p) hcoe
    rw [map_mul, map_pow] at hmap
    have halg : ∀ z : ℤ_[p], (algebraMap ℤ_[p] (AcrisZero p) z : WInvP p) =
        padicToWInvP p (z : ℚ_[p]) := fun z ↦ (padicToWInvP_padicInt p z).symm
    change padicToWInvP p (n ! : ℚ_[p])⁻¹ * (algebraMap ℤ_[p] (AcrisZero p) a : WInvP p) ^ n =
      (algebraMap ℤ_[p] (AcrisZero p) ((PadicInt.dividedPowers p).dpow n a) : WInvP p)
    rw [halg, halg, ← hmap]

private lemma map_ainfThetaPlusPIdeal_le_acrisZeroDPIdeal :
    (ainfThetaPlusPIdeal p (OCp p)).map (algebraMap (Ainf p (OCp p)) (AcrisZero p)) ≤
      acrisZeroDPIdeal p := by
  rw [ainfThetaPlusPIdeal, Ideal.map_sup, sup_le_iff]
  refine ⟨?_, ?_⟩
  · rw [ker_fontaineTheta_eq_span_xiGen p, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_le_iff_mem]
    have hxi : algebraMap (Ainf p (OCp p)) (AcrisZero p) (xiGen p) = acrisZeroDpXi p 1 :=
      Subtype.ext (dpXi_one p).symm
    exact hxi ▸ Ideal.subset_span (Or.inr ⟨0, rfl⟩)
  · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, map_natCast]
    exact Ideal.subset_span (Or.inl rfl)

private def ainfToAcrisZeroAlgHom : Ainf p (OCp p) →ₐ[ℤ_[p]] AcrisZero p :=
  (Algebra.ofId (Ainf p (OCp p)) (AcrisZero p)).restrictScalars ℤ_[p]

private lemma map_ainfThetaPlusPIdeal_le_acrisZeroDPIdeal' :
    (ainfThetaPlusPIdeal p (OCp p)).map (ainfToAcrisZeroAlgHom p).toRingHom ≤
      acrisZeroDPIdeal p :=
  map_ainfThetaPlusPIdeal_le_acrisZeroDPIdeal p

private def acrisAlgToAcrisZero : AcrisAlg p (OCp p) →ₐ[Ainf p (OCp p)] AcrisZero p :=
  let f : AcrisAlg p (OCp p) →ₐ[ℤ_[p]] AcrisZero p :=
    DPEnvelope.lift (acrisZeroDividedPowers p) (isDPMorphism_padicInt_acrisZero p)
      (ainfToAcrisZeroAlgHom p) (map_ainfThetaPlusPIdeal_le_acrisZeroDPIdeal' p)
  { f with
    commutes' := fun a ↦ DPEnvelope.lift_algebraMap (acrisZeroDividedPowers p)
      (isDPMorphism_padicInt_acrisZero p) (ainfToAcrisZeroAlgHom p)
      (map_ainfThetaPlusPIdeal_le_acrisZeroDPIdeal' p) a }

private def acrisAlgDpXi (n : ℕ) : AcrisAlg p (OCp p) :=
  (DPEnvelope.dividedPowers (PadicInt.dividedPowers p) (ainfThetaPlusPIdeal p (OCp p))).dpow n
    (algebraMap (Ainf p (OCp p)) (AcrisAlg p (OCp p)) (xiGen p))

private lemma xiGen_mem_acrisAlgIdeal :
    algebraMap (Ainf p (OCp p)) (AcrisAlg p (OCp p)) (xiGen p) ∈
      DPEnvelope.dpIdeal (PadicInt.dividedPowers p) (ainfThetaPlusPIdeal p (OCp p)) :=
  DPEnvelope.mem_dpIdeal_algebraMap _ _ (Ideal.mem_sup_left
    (ker_fontaineTheta_eq_span_xiGen p ▸ Ideal.mem_span_singleton_self _))

private lemma acrisAlgToAcrisZero_dpow_xi (n : ℕ) :
    acrisAlgToAcrisZero p (acrisAlgDpXi p n) = acrisZeroDpXi p n := by
  have hdpm := DPEnvelope.isDPMorphism_lift (acrisZeroDividedPowers p)
    (isDPMorphism_padicInt_acrisZero p) (ainfToAcrisZeroAlgHom p)
    (map_ainfThetaPlusPIdeal_le_acrisZeroDPIdeal' p)
  change (DPEnvelope.lift (acrisZeroDividedPowers p) (isDPMorphism_padicInt_acrisZero p)
      (ainfToAcrisZeroAlgHom p) (map_ainfThetaPlusPIdeal_le_acrisZeroDPIdeal' p)).toRingHom
      (acrisAlgDpXi p n) = acrisZeroDpXi p n
  rw [acrisAlgDpXi, hdpm.map_dpow (xiGen_mem_acrisAlgIdeal p)]
  change (acrisZeroDividedPowers p).dpow n
    ((DPEnvelope.lift (acrisZeroDividedPowers p) (isDPMorphism_padicInt_acrisZero p)
      (ainfToAcrisZeroAlgHom p) (map_ainfThetaPlusPIdeal_le_acrisZeroDPIdeal' p))
      (algebraMap (Ainf p (OCp p))
        ((PadicInt.dividedPowers p).DPEnvelope (ainfThetaPlusPIdeal p (OCp p))) (xiGen p))) =
    acrisZeroDpXi p n
  rw [DPEnvelope.lift_algebraMap]
  apply Subtype.ext
  have hxi : ainfToAcrisZeroAlgHom p (xiGen p) = acrisZeroDpXi p 1 := Subtype.ext (dpXi_one p).symm
  rw [hxi, acrisZeroDividedPowers_dpow_coe p (Ideal.subset_span (Or.inr ⟨0, rfl⟩)) n]
  change padicToWInvP p ((n ! : ℚ_[p])⁻¹) * dpXi p 1 ^ n = dpXi p n
  rw [dpXi_one, dpXi]

private lemma acrisAlgDpXi_mul (m n : ℕ) :
    acrisAlgDpXi p m * acrisAlgDpXi p n =
      ((m + n).choose m : AcrisAlg p (OCp p)) * acrisAlgDpXi p (m + n) :=
  (DPEnvelope.dividedPowers (PadicInt.dividedPowers p) (ainfThetaPlusPIdeal p (OCp p))).mul_dpow
    (xiGen_mem_acrisAlgIdeal p)

private lemma span_acrisAlgDpXi_eq_top :
    Submodule.span (Ainf p (OCp p)) (Set.range (acrisAlgDpXi p)) = ⊤ := by
  let S : Submodule (Ainf p (OCp p)) (AcrisAlg p (OCp p)) :=
    Submodule.span (Ainf p (OCp p)) (Set.range (acrisAlgDpXi p))
  have h1 : (1 : AcrisAlg p (OCp p)) ∈ S := by
    have h0 : acrisAlgDpXi p 0 = 1 :=
      (DPEnvelope.dividedPowers _ _).dpow_zero (xiGen_mem_acrisAlgIdeal p)
    exact h0 ▸ Submodule.subset_span ⟨0, rfl⟩
  have hmul : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S := fun u hu v hv ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
      (fun r a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha) hu
    rintro _ ⟨m, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
      (fun r a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha) hv
    rintro _ ⟨n, rfl⟩
    rw [acrisAlgDpXi_mul]
    have h : (((m + n).choose m : ℕ) : AcrisAlg p (OCp p)) * acrisAlgDpXi p (m + n) =
        (((m + n).choose m : ℕ) : Ainf p (OCp p)) • acrisAlgDpXi p (m + n) := by
      rw [Algebra.smul_def, map_natCast]
    exact h ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m + n, rfl⟩)
  let Ssub : Subalgebra (Ainf p (OCp p)) (AcrisAlg p (OCp p)) :=
    { S with
      one_mem' := h1
      mul_mem' := fun hu hv ↦ hmul _ hu _ hv
      algebraMap_mem' := fun a ↦ by
        rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ a h1 }
  have hSsub : ∀ x : AcrisAlg p (OCp p), x ∈ Ssub := by
    intro x
    obtain ⟨f, rfl⟩ := DPEnvelope.mk_surjective (PadicInt.dividedPowers p)
      (ainfThetaPlusPIdeal p (OCp p)) x
    induction f using DividedPowerAlgebra.induction_on with
    | C a =>
      have : DPEnvelope.mk (PadicInt.dividedPowers p) (ainfThetaPlusPIdeal p (OCp p))
          (algebraMap (Ainf p (OCp p)) _ a) =
          algebraMap (Ainf p (OCp p)) (AcrisAlg p (OCp p)) a := AlgHom.commutes _ a
      rw [this]; exact Ssub.algebraMap_mem a
    | add u v hu hv => rw [map_add]; exact Ssub.add_mem hu hv
    | dp u n i hu =>
      rw [map_mul]
      refine Ssub.mul_mem hu ?_
      rw [← DPEnvelope.dpow_algebraMap (PadicInt.dividedPowers p)
        (ainfThetaPlusPIdeal p (OCp p)) i.2 n]
      have hi : (i : Ainf p (OCp p)) ∈
          RingHom.ker (WittVector.fontaineTheta (OCp p) p) ⊔
            Ideal.span {(p : Ainf p (OCp p))} := i.2
      rw [Submodule.mem_sup] at hi
      rcases hi with ⟨x1, hx1, x2, hx2, hsum⟩
      rw [ker_fontaineTheta_eq_span_xiGen p, Ideal.mem_span_singleton] at hx1
      rw [Ideal.mem_span_singleton] at hx2
      rcases hx1 with ⟨a1, rfl⟩
      rcases hx2 with ⟨a2, rfl⟩
      rw [← hsum, map_add, map_mul, map_mul, map_natCast]
      let E := (PadicInt.dividedPowers p).DPEnvelope (ainfThetaPlusPIdeal p (OCp p))
      have hxi_mem : algebraMap (Ainf p (OCp p)) E (xiGen p) ∈
          DPEnvelope.dpIdeal (PadicInt.dividedPowers p) (ainfThetaPlusPIdeal p (OCp p)) :=
        xiGen_mem_acrisAlgIdeal p
      have hp_mem : (p : E) ∈
          DPEnvelope.dpIdeal (PadicInt.dividedPowers p) (ainfThetaPlusPIdeal p (OCp p)) := by
        rw [← map_natCast (algebraMap (Ainf p (OCp p)) E) p]
        exact DPEnvelope.mem_dpIdeal_algebraMap _ _
          (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      have hm1 : algebraMap (Ainf p (OCp p)) E (xiGen p) * algebraMap (Ainf p (OCp p)) E a1 ∈
          DPEnvelope.dpIdeal (PadicInt.dividedPowers p) (ainfThetaPlusPIdeal p (OCp p)) := by
        rw [mul_comm]; exact Ideal.mul_mem_left _ _ hxi_mem
      have hm2 : (p : E) * algebraMap (Ainf p (OCp p)) E a2 ∈
          DPEnvelope.dpIdeal (PadicInt.dividedPowers p) (ainfThetaPlusPIdeal p (OCp p)) := by
        rw [mul_comm]; exact Ideal.mul_mem_left _ _ hp_mem
      rw [(DPEnvelope.dividedPowers _ _).dpow_add hm1 hm2]
      refine Ssub.sum_mem fun k _ ↦ Ssub.mul_mem ?_ ?_
      · have hmul1 : (DPEnvelope.dividedPowers (PadicInt.dividedPowers p)
            (ainfThetaPlusPIdeal p (OCp p))).dpow k.1
            (algebraMap (Ainf p (OCp p)) E (xiGen p) * algebraMap (Ainf p (OCp p)) E a1) =
            algebraMap (Ainf p (OCp p)) E a1 ^ k.1 *
              (DPEnvelope.dividedPowers (PadicInt.dividedPowers p)
                (ainfThetaPlusPIdeal p (OCp p))).dpow k.1
                (algebraMap (Ainf p (OCp p)) E (xiGen p)) := by
          rw [mul_comm, (DPEnvelope.dividedPowers _ _).dpow_mul hxi_mem]
        rw [hmul1]
        exact Ssub.mul_mem (Ssub.pow_mem (Ssub.algebraMap_mem a1) _)
          (Submodule.subset_span ⟨k.1, rfl⟩)
      · have hmul2 : (DPEnvelope.dividedPowers (PadicInt.dividedPowers p)
            (ainfThetaPlusPIdeal p (OCp p))).dpow k.2
            ((p : E) * algebraMap (Ainf p (OCp p)) E a2) =
            algebraMap (Ainf p (OCp p)) E a2 ^ k.2 *
              (DPEnvelope.dividedPowers (PadicInt.dividedPowers p)
                (ainfThetaPlusPIdeal p (OCp p))).dpow k.2 (p : E) := by
          rw [mul_comm, (DPEnvelope.dividedPowers _ _).dpow_mul hp_mem]
        rw [hmul2]
        refine Ssub.mul_mem (Ssub.pow_mem (Ssub.algebraMap_mem a2) _) ?_
        have hIJ : (Ideal.span {(p : ℤ_[p])}).map (algebraMap ℤ_[p] (Ainf p (OCp p))) ≤
            ainfThetaPlusPIdeal p (OCp p) := by
          rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, map_natCast]
          exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
        have hcomp := (DPEnvelope.isDPMorphism_algebraMap_A (hI := PadicInt.dividedPowers p)
          hIJ).dpow_comp (n := k.2) (p : ℤ_[p]) (Ideal.mem_span_singleton_self (p : ℤ_[p]))
        have hp_alg : algebraMap ℤ_[p] E (p : ℤ_[p]) = (p : E) := map_natCast _ p
        rw [hp_alg] at hcomp
        rw [hcomp]
        have htr : algebraMap ℤ_[p] E
            ((PadicInt.dividedPowers p).dpow k.2 (p : ℤ_[p])) =
            algebraMap (Ainf p (OCp p)) (AcrisAlg p (OCp p))
              (padicIntToAinf p (OCp p) ((PadicInt.dividedPowers p).dpow k.2 (p : ℤ_[p]))) := rfl
        rw [htr]; exact Ssub.algebraMap_mem _
  exact eq_top_iff.mpr fun x _ ↦ hSsub x

private lemma acrisAlg_sum_eq_zero_of_dpXi_sum_eq_zero (m : ℕ) :
    ∀ (k : ℕ) (b : ℕ → Ainf p (OCp p)),
      (∑ n ∈ Finset.Ico k (k + m),
        algebraMap (Ainf p (OCp p)) (WInvP p) (b n) * dpXi p n) = 0 →
      (∑ n ∈ Finset.Ico k (k + m),
        algebraMap (Ainf p (OCp p)) (AcrisAlg p (OCp p)) (b n) * acrisAlgDpXi p n) = 0 := by
  induction m with
  | zero => intro k b _; simp
  | succ m ih =>
    intro k b hsum
    have hmem_k : k ∈ Finset.Ico k (k + (m + 1)) := Finset.mem_Ico.mpr ⟨le_refl k, by omega⟩
    have hsplit : Finset.Ico k (k + (m + 1)) = insert k (Finset.Ico (k + 1) (k + 1 + m)) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Ico (k + 1) (k + 1 + m) := by simp
    rw [hsplit, Finset.sum_insert hnot] at hsum ⊢
    rcases m with _ | m
    · simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at hsum ⊢
      have hfac := congrArg ((k ! : WInvP p) * ·) hsum
      rw [mul_zero, ← mul_assoc, mul_comm (k ! : WInvP p), mul_assoc, factorial_mul_dpXi] at hfac
      have hbkW : algebraMap (Ainf p (OCp p)) (WInvP p) (b k) = 0 :=
        (mul_right_mem_nonZeroDivisors_eq_zero_iff
          (Submonoid.pow_mem (WInvP p)⁰ (xiW_mem_nonZeroDivisors p) k)).mp hfac
      have hbk : b k = 0 := ainf_to_wInvP_injective p (hbkW.trans (map_zero _).symm)
      rw [hbk, map_zero, zero_mul]
    · have htail : ∑ n ∈ Finset.Ico (k + 1) (k + 1 + (m + 1)),
          algebraMap (Ainf p (OCp p)) (WInvP p) (b n) * dpXi p n ∈ Ideal.span {xiW p} ^ (k + 1) :=
        Ideal.sum_mem _ fun n hn ↦ Ideal.mul_mem_left _ _
          (dpXi_mem_span_xiW_pow p (Finset.mem_Ico.mp hn).1)
      have hbk_span : algebraMap (Ainf p (OCp p)) (WInvP p) (b k) * dpXi p k ∈
          Ideal.span {xiW p} ^ (k + 1) := by
        have : algebraMap (Ainf p (OCp p)) (WInvP p) (b k) * dpXi p k =
            -(∑ n ∈ Finset.Ico (k + 1) (k + 1 + (m + 1)),
              algebraMap (Ainf p (OCp p)) (WInvP p) (b n) * dpXi p n) :=
          eq_neg_of_add_eq_zero_left hsum
        rw [this]; exact Submodule.neg_mem _ htail
      have hbk_xiW : algebraMap (Ainf p (OCp p)) (WInvP p) (b k) ∈ Ideal.span {xiW p} := by
        have h1 : (k ! : WInvP p) * (algebraMap (Ainf p (OCp p)) (WInvP p) (b k) * dpXi p k) ∈
            Ideal.span {xiW p} ^ (k + 1) := Ideal.mul_mem_left _ _ hbk_span
        rw [← mul_assoc, mul_comm (k ! : WInvP p), mul_assoc, factorial_mul_dpXi,
          Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
        rcases h1 with ⟨c, hc⟩
        have h2 : xiW p ^ k * algebraMap (Ainf p (OCp p)) (WInvP p) (b k) =
            xiW p ^ k * (xiW p * c) := by rw [mul_comm (xiW p ^ k), hc, pow_succ]; ring
        exact Ideal.mem_span_singleton.mpr ⟨c, (mul_cancel_left_mem_nonZeroDivisors
          (Submonoid.pow_mem (WInvP p)⁰ (xiW_mem_nonZeroDivisors p) k)).mp h2⟩
      have hbk_xiG : b k ∈ Ideal.span {xiGen p} := by
        simpa [pow_one] using
          mem_span_xiGen_pow_of_algebraMap_mem_span_xiW_pow p (m := 1)
            (by simpa [pow_one] using hbk_xiW)
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp hbk_xiG
      have hstepW : algebraMap (Ainf p (OCp p)) (WInvP p) (b k) * dpXi p k =
          algebraMap (Ainf p (OCp p)) (WInvP p) (((k + 1 : ℕ) : Ainf p (OCp p)) * e) *
            dpXi p (k + 1) := by
        rw [he, map_mul, map_mul, map_natCast]
        have h1 : xiW p * dpXi p k = ((k + 1 : ℕ) : WInvP p) * dpXi p (k + 1) := by
          have hm := dpXi_mul p 1 k
          rw [dpXi_one, add_comm 1 k, Nat.choose_one_right] at hm
          exact hm
        calc xiW p * algebraMap (Ainf p (OCp p)) (WInvP p) e * dpXi p k
            = algebraMap (Ainf p (OCp p)) (WInvP p) e * (xiW p * dpXi p k) := by ring
          _ = _ := by rw [h1]; ring
      have hstepA : algebraMap (Ainf p (OCp p)) (AcrisAlg p (OCp p)) (b k) * acrisAlgDpXi p k =
          algebraMap (Ainf p (OCp p)) (AcrisAlg p (OCp p)) (((k + 1 : ℕ) : Ainf p (OCp p)) * e) *
            acrisAlgDpXi p (k + 1) := by
        rw [he, map_mul, map_mul, map_natCast]
        have h1 : algebraMap (Ainf p (OCp p)) (AcrisAlg p (OCp p)) (xiGen p) * acrisAlgDpXi p k =
            ((k + 1 : ℕ) : AcrisAlg p (OCp p)) * acrisAlgDpXi p (k + 1) := by
          have hd1 : acrisAlgDpXi p 1 =
              algebraMap (Ainf p (OCp p)) (AcrisAlg p (OCp p)) (xiGen p) :=
            (DPEnvelope.dividedPowers _ _).dpow_one (xiGen_mem_acrisAlgIdeal p)
          have hm := acrisAlgDpXi_mul p 1 k
          rw [hd1, add_comm 1 k, Nat.choose_one_right] at hm
          exact hm
        calc algebraMap (Ainf p (OCp p)) (AcrisAlg p (OCp p)) (xiGen p) *
              algebraMap (Ainf p (OCp p)) (AcrisAlg p (OCp p)) e * acrisAlgDpXi p k
            = algebraMap (Ainf p (OCp p)) (AcrisAlg p (OCp p)) e *
                (algebraMap (Ainf p (OCp p)) (AcrisAlg p (OCp p)) (xiGen p) *
                  acrisAlgDpXi p k) := by ring
          _ = _ := by rw [h1]; ring
      let b' : ℕ → Ainf p (OCp p) := fun n ↦
        if n = k + 1 then b (k + 1) + ((k + 1 : ℕ) : Ainf p (OCp p)) * e else b n
      have hsplit2 : Finset.Ico (k + 1) (k + 1 + (m + 1)) =
          insert (k + 1) (Finset.Ico (k + 2) (k + 1 + (m + 1))) := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot2 : k + 1 ∉ Finset.Ico (k + 2) (k + 1 + (m + 1)) := by simp
      have hsum' : ∑ n ∈ Finset.Ico (k + 1) (k + 1 + (m + 1)),
          algebraMap (Ainf p (OCp p)) (WInvP p) (b' n) * dpXi p n = 0 := by
        rw [hsplit2, Finset.sum_insert hnot2] at hsum ⊢
        have hcongr : ∑ n ∈ Finset.Ico (k + 2) (k + 1 + (m + 1)),
            algebraMap (Ainf p (OCp p)) (WInvP p) (b' n) * dpXi p n =
            ∑ n ∈ Finset.Ico (k + 2) (k + 1 + (m + 1)),
              algebraMap (Ainf p (OCp p)) (WInvP p) (b n) * dpXi p n :=
          Finset.sum_congr rfl fun n hn ↦ by
            have hne : n ≠ k + 1 := by have := (Finset.mem_Ico.mp hn).1; omega
            dsimp only [b']; simp only [hne, ↓reduceIte]
        rw [hcongr]
        dsimp only [b']
        simp only [↓reduceIte, map_add, add_mul]
        rw [hstepW] at hsum
        linear_combination hsum
      have hres := ih (k + 1) b' hsum'
      rw [hsplit2, Finset.sum_insert hnot2] at hres ⊢
      have hcongrA : ∑ n ∈ Finset.Ico (k + 2) (k + 1 + (m + 1)),
          algebraMap (Ainf p (OCp p)) (AcrisAlg p (OCp p)) (b' n) * acrisAlgDpXi p n =
          ∑ n ∈ Finset.Ico (k + 2) (k + 1 + (m + 1)),
            algebraMap (Ainf p (OCp p)) (AcrisAlg p (OCp p)) (b n) * acrisAlgDpXi p n :=
        Finset.sum_congr rfl fun n hn ↦ by
          have hne : n ≠ k + 1 := by have := (Finset.mem_Ico.mp hn).1; omega
          dsimp only [b']; simp only [hne, ↓reduceIte]
      rw [hcongrA] at hres
      dsimp only [b'] at hres
      simp only [↓reduceIte, map_add, add_mul] at hres
      rw [hstepA]
      linear_combination hres

/-- Canonical $A_{\inf}$-algebra isomorphism between the divided-power envelope `AcrisAlg` and the
explicit subalgebra `AcrisZero` of $A_{\inf}[1/p]$. -/
def acrisAlgEquivAcrisZero : AcrisAlg p (OCp p) ≃ₐ[Ainf p (OCp p)] AcrisZero p :=
  AlgEquiv.ofBijective (acrisAlgToAcrisZero p) ⟨by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx_mem : x ∈ Submodule.span (Ainf p (OCp p)) (Set.range (acrisAlgDpXi p)) := by
      rw [span_acrisAlgDpXi_eq_top]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx_mem
    obtain ⟨f, hf⟩ := hx_mem
    let M : ℕ := f.support.sup id + 1
    have hx_eq : x = ∑ n ∈ Finset.Ico 0 (0 + M),
        algebraMap (Ainf p (OCp p)) (AcrisAlg p (OCp p)) (f n) * acrisAlgDpXi p n := by
      rw [← hf, Finsupp.sum, zero_add, Nat.Ico_zero_eq_range]
      refine (Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
        fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.mp hk]).trans
          (Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.smul_def])
    rw [hx_eq] at hx ⊢
    refine acrisAlg_sum_eq_zero_of_dpXi_sum_eq_zero p M 0 (fun n ↦ f n) ?_
    have hval := congrArg (AcrisZero p).val hx
    rw [map_sum, map_sum, map_zero] at hval
    refine (Finset.sum_congr rfl fun n _ ↦ ?_).symm.trans hval
    rw [map_mul, (acrisAlgToAcrisZero p).commutes, acrisAlgToAcrisZero_dpow_xi]
    rfl, fun z ↦ by
    obtain ⟨K, b, rfl⟩ := acrisZero_eq_span_dpXi p z
    refine ⟨∑ k ∈ Finset.range (K + 1),
      algebraMap (Ainf p (OCp p)) (AcrisAlg p (OCp p)) (b k) * acrisAlgDpXi p k, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, (acrisAlgToAcrisZero p).commutes, acrisAlgToAcrisZero_dpow_xi]⟩

/-! #### Exact filtration on `AcrisZero` and `(p)`-adic completeness of `Ainf / (ξ)^m` -/

private lemma acrisZero_sum_mem_xiW_pow_eq_mul_dpXi (m : ℕ) :
    ∀ (k : ℕ) (b : ℕ → Ainf p (OCp p)),
      (∑ n ∈ Finset.Ico k (k + m),
        algebraMap (Ainf p (OCp p)) (WInvP p) (b n) * dpXi p n) ∈
          Ideal.span {xiW p} ^ (k + m) →
      ∃ e : Ainf p (OCp p),
        (∑ n ∈ Finset.Ico k (k + m),
          algebraMap (Ainf p (OCp p)) (WInvP p) (b n) * dpXi p n) =
          algebraMap (Ainf p (OCp p)) (WInvP p) (((k + m : ℕ) : Ainf p (OCp p)) * e) *
            dpXi p (k + m) := by
  induction m with
  | zero => intro k b _; exact ⟨0, by simp⟩
  | succ m ih =>
    intro k b hsum
    have hsplit : Finset.Ico k (k + (m + 1)) = insert k (Finset.Ico (k + 1) (k + 1 + m)) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Ico (k + 1) (k + 1 + m) := by simp
    rw [hsplit, Finset.sum_insert hnot] at hsum ⊢
    have htail : ∑ n ∈ Finset.Ico (k + 1) (k + 1 + m),
        algebraMap (Ainf p (OCp p)) (WInvP p) (b n) * dpXi p n ∈ Ideal.span {xiW p} ^ (k + 1) :=
      Ideal.sum_mem _ fun n hn ↦ Ideal.mul_mem_left _ _
        (dpXi_mem_span_xiW_pow p (Finset.mem_Ico.mp hn).1)
    have hsum1 : algebraMap (Ainf p (OCp p)) (WInvP p) (b k) * dpXi p k +
        ∑ n ∈ Finset.Ico (k + 1) (k + 1 + m),
          algebraMap (Ainf p (OCp p)) (WInvP p) (b n) * dpXi p n ∈ Ideal.span {xiW p} ^ (k + 1) :=
      Ideal.pow_le_pow_right (by omega) hsum
    have hbk_span : algebraMap (Ainf p (OCp p)) (WInvP p) (b k) * dpXi p k ∈
        Ideal.span {xiW p} ^ (k + 1) := by
      have := Ideal.sub_mem _ hsum1 htail
      simpa using this
    have hbk_xiW : algebraMap (Ainf p (OCp p)) (WInvP p) (b k) ∈ Ideal.span {xiW p} := by
      have h1 : (k ! : WInvP p) * (algebraMap (Ainf p (OCp p)) (WInvP p) (b k) * dpXi p k) ∈
          Ideal.span {xiW p} ^ (k + 1) := Ideal.mul_mem_left _ _ hbk_span
      rw [← mul_assoc, mul_comm (k ! : WInvP p), mul_assoc, factorial_mul_dpXi,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
      rcases h1 with ⟨c, hc⟩
      have h2 : xiW p ^ k * algebraMap (Ainf p (OCp p)) (WInvP p) (b k) =
          xiW p ^ k * (xiW p * c) := by rw [mul_comm (xiW p ^ k), hc, pow_succ]; ring
      exact Ideal.mem_span_singleton.mpr ⟨c, (mul_cancel_left_mem_nonZeroDivisors
        (Submonoid.pow_mem (WInvP p)⁰ (xiW_mem_nonZeroDivisors p) k)).mp h2⟩
    have hbk_xiG : b k ∈ Ideal.span {xiGen p} := by
      simpa [pow_one] using
        mem_span_xiGen_pow_of_algebraMap_mem_span_xiW_pow p (m := 1)
          (by simpa [pow_one] using hbk_xiW)
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp hbk_xiG
    have hstepW : algebraMap (Ainf p (OCp p)) (WInvP p) (b k) * dpXi p k =
        algebraMap (Ainf p (OCp p)) (WInvP p) (((k + 1 : ℕ) : Ainf p (OCp p)) * e) *
          dpXi p (k + 1) := by
      rw [he, map_mul, map_mul, map_natCast]
      have h1 : xiW p * dpXi p k = ((k + 1 : ℕ) : WInvP p) * dpXi p (k + 1) := by
        have hm := dpXi_mul p 1 k
        rw [dpXi_one, add_comm 1 k, Nat.choose_one_right] at hm
        exact hm
      calc xiW p * algebraMap (Ainf p (OCp p)) (WInvP p) e * dpXi p k
          = algebraMap (Ainf p (OCp p)) (WInvP p) e * (xiW p * dpXi p k) := by ring
        _ = _ := by rw [h1]; ring
    rcases m with _ | m
    · simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
      exact ⟨e, hstepW⟩
    · let b' : ℕ → Ainf p (OCp p) := fun n ↦
        if n = k + 1 then b (k + 1) + ((k + 1 : ℕ) : Ainf p (OCp p)) * e else b n
      have hsplit2 : Finset.Ico (k + 1) (k + 1 + (m + 1)) =
          insert (k + 1) (Finset.Ico (k + 2) (k + 1 + (m + 1))) := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot2 : k + 1 ∉ Finset.Ico (k + 2) (k + 1 + (m + 1)) := by simp
      have hsum_eq : algebraMap (Ainf p (OCp p)) (WInvP p) (b k) * dpXi p k +
          ∑ n ∈ Finset.Ico (k + 1) (k + 1 + (m + 1)),
            algebraMap (Ainf p (OCp p)) (WInvP p) (b n) * dpXi p n =
          ∑ n ∈ Finset.Ico (k + 1) (k + 1 + (m + 1)),
            algebraMap (Ainf p (OCp p)) (WInvP p) (b' n) * dpXi p n := by
        rw [hsplit2, Finset.sum_insert hnot2, Finset.sum_insert hnot2]
        have hcongr : ∑ n ∈ Finset.Ico (k + 2) (k + 1 + (m + 1)),
            algebraMap (Ainf p (OCp p)) (WInvP p) (b' n) * dpXi p n =
            ∑ n ∈ Finset.Ico (k + 2) (k + 1 + (m + 1)),
              algebraMap (Ainf p (OCp p)) (WInvP p) (b n) * dpXi p n :=
          Finset.sum_congr rfl fun n hn ↦ by
            have hne : n ≠ k + 1 := by have := (Finset.mem_Ico.mp hn).1; omega
            dsimp only [b']; simp only [hne, ↓reduceIte]
        rw [hcongr]
        dsimp only [b']
        simp only [↓reduceIte, map_add, add_mul]
        rw [hstepW]; ring
      rw [hsum_eq] at hsum ⊢
      have hpow_eq : k + (m + 1 + 1) = k + 1 + (m + 1) := by omega
      rw [hpow_eq] at hsum ⊢
      exact ih (k + 1) b' hsum

theorem acrisZero_mem_p_of_forall_mod_xiPow {y : AcrisZero p}
    (hy : ∀ m : ℕ, ∃ u : AcrisZero p, (y : WInvP p) - (p : WInvP p) * (u : WInvP p) ∈
      Ideal.span {xiW p} ^ m) :
    ∃ u : AcrisZero p, y = (p : AcrisZero p) * u := by
  obtain ⟨K, a, ha⟩ := acrisZero_eq_span_dpXi p y
  let m : ℕ := p * (K + 1)
  have hm_gt : K + 1 ≤ m := Nat.le_mul_of_pos_left (K + 1) hp.out.pos
  obtain ⟨u, hu⟩ := hy m
  obtain ⟨L, c, hc⟩ := acrisZero_eq_span_dpXi p u
  let a' : ℕ → Ainf p (OCp p) := fun n ↦ if n < K + 1 then a n else 0
  let c' : ℕ → Ainf p (OCp p) := fun n ↦ if n < L + 1 then c n else 0
  let uTrunc : AcrisZero p := ∑ n ∈ Finset.range m,
    algebraMap (Ainf p (OCp p)) (AcrisZero p) (c' n) * acrisZeroDpXi p n
  have hy_val : (y : WInvP p) = ∑ n ∈ Finset.range m,
      algebraMap (Ainf p (OCp p)) (WInvP p) (a' n) * dpXi p n := by
    have h1 := congrArg (AcrisZero p).val ha
    rw [map_sum] at h1
    change (AcrisZero p).val y = _
    rw [h1]
    have hsub : ∑ n ∈ Finset.range (K + 1),
        algebraMap (Ainf p (OCp p)) (WInvP p) (a' n) * dpXi p n =
        ∑ n ∈ Finset.range m, algebraMap (Ainf p (OCp p)) (WInvP p) (a' n) * dpXi p n :=
      Finset.sum_subset (Finset.range_mono hm_gt) fun n _ hn ↦ by
        have hnot : ¬ n < K + 1 := fun h ↦ hn (Finset.mem_range.mpr h)
        dsimp only [a']; simp only [hnot, ↓reduceIte, map_zero, zero_mul]
    rw [← hsub]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hlt : n < K + 1 := Finset.mem_range.mp hn
    dsimp only [a']; simp only [hlt, ↓reduceIte]; rfl
  have hu_diff : (u : WInvP p) - (uTrunc : WInvP p) ∈ Ideal.span {xiW p} ^ m := by
    have h1 : (u : WInvP p) = ∑ n ∈ Finset.range (L + 1),
        algebraMap (Ainf p (OCp p)) (WInvP p) (c n) * dpXi p n := by
      have h := congrArg (AcrisZero p).val hc
      rw [map_sum] at h
      exact h.trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
    have h2 : (uTrunc : WInvP p) = ∑ n ∈ Finset.range (min (L + 1) m),
        algebraMap (Ainf p (OCp p)) (WInvP p) (c n) * dpXi p n := by
      change (AcrisZero p).val uTrunc = _
      rw [map_sum]
      have hsub : ∑ n ∈ Finset.range (min (L + 1) m),
          algebraMap (Ainf p (OCp p)) (WInvP p) (c' n) * dpXi p n =
          ∑ n ∈ Finset.range m, algebraMap (Ainf p (OCp p)) (WInvP p) (c' n) * dpXi p n :=
        Finset.sum_subset (Finset.range_mono (min_le_right _ _)) fun n hn hnot ↦ by
          have hge : ¬ n < L + 1 := by simp only [Finset.mem_range] at hn hnot; omega
          dsimp only [c']; simp only [hge, ↓reduceIte, map_zero, zero_mul]
      refine (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (hsub.symm.trans
        (Finset.sum_congr rfl fun n hn ↦ ?_))
      have hlt : n < L + 1 := (Finset.mem_range.mp hn).trans_le (min_le_left _ _)
      dsimp only [c']; simp only [hlt, ↓reduceIte]
    rw [h1, h2]
    have hsub : ∑ n ∈ Finset.range (L + 1), algebraMap (Ainf p (OCp p)) (WInvP p) (c n) * dpXi p n -
        ∑ n ∈ Finset.range (min (L + 1) m),
          algebraMap (Ainf p (OCp p)) (WInvP p) (c n) * dpXi p n =
        ∑ n ∈ (Finset.range (L + 1)) \ (Finset.range (min (L + 1) m)),
          algebraMap (Ainf p (OCp p)) (WInvP p) (c n) * dpXi p n :=
      (Finset.sum_sdiff_eq_sub (Finset.range_mono (min_le_left _ _))).symm
    rw [hsub]
    refine Ideal.sum_mem _ fun n hn ↦ Ideal.mul_mem_left _ _ (dpXi_mem_span_xiW_pow p ?_)
    simp only [Finset.mem_sdiff, Finset.mem_range] at hn; omega
  have hdiff_mem : (y : WInvP p) - (p : WInvP p) * (uTrunc : WInvP p) ∈ Ideal.span {xiW p} ^ m := by
    have : (y : WInvP p) - (p : WInvP p) * (uTrunc : WInvP p) =
        ((y : WInvP p) - (p : WInvP p) * (u : WInvP p)) +
          (p : WInvP p) * ((u : WInvP p) - (uTrunc : WInvP p)) := by ring
    rw [this]; exact Ideal.add_mem _ hu (Ideal.mul_mem_left _ _ hu_diff)
  have hsum_eq : (y : WInvP p) - (p : WInvP p) * (uTrunc : WInvP p) =
      ∑ n ∈ Finset.Ico 0 (0 + m),
        algebraMap (Ainf p (OCp p)) (WInvP p) (a' n - (p : Ainf p (OCp p)) * c' n) * dpXi p n := by
    have huT : (uTrunc : WInvP p) = ∑ n ∈ Finset.range m,
        algebraMap (Ainf p (OCp p)) (WInvP p) (c' n) * dpXi p n := by
      change (AcrisZero p).val uTrunc = _; rw [map_sum]; rfl
    rw [zero_add, Nat.Ico_zero_eq_range, hy_val, huT, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_sub, map_mul, map_natCast]; ring
  rw [hsum_eq] at hdiff_mem
  obtain ⟨e, he⟩ := acrisZero_sum_mem_xiW_pow_eq_mul_dpXi p m 0
    (fun n ↦ a' n - (p : Ainf p (OCp p)) * c' n) (by simpa [zero_add] using hdiff_mem)
  refine ⟨uTrunc + algebraMap (Ainf p (OCp p)) (AcrisZero p)
      (((K + 1 : ℕ) : Ainf p (OCp p)) * e) * acrisZeroDpXi p m, Subtype.ext ?_⟩
  rw [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_mul]
  change (y : WInvP p) = (p : WInvP p) * ((uTrunc : WInvP p) +
    algebraMap (Ainf p (OCp p)) (WInvP p) (((K + 1 : ℕ) : Ainf p (OCp p)) * e) * dpXi p m)
  rw [← hsum_eq, zero_add] at he
  have hm_eq : (((m : ℕ) : Ainf p (OCp p)) * e) =
      (p : Ainf p (OCp p)) * (((K + 1 : ℕ) : Ainf p (OCp p)) * e) := by
    simp only [m, Nat.cast_mul]; ring
  rw [hm_eq, map_mul, map_natCast] at he
  linear_combination he

theorem mem_span_singleton_pow_smul_top_iff {A : Type*} [CommRing A] {N : Type*}
    [AddCommGroup N] [Module A N] (r : A) (n : ℕ) (x : N) :
    x ∈ Ideal.span {r} ^ n • (⊤ : Submodule A N) ↔ ∃ y : N, r ^ n • y = x := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  simp [Submodule.mem_smul_pointwise_iff_exists]

private lemma isAdicComplete_of_shortExact {A : Type*} [CommRing A] {r : A}
    {M' M M'' : Type*} [AddCommGroup M'] [Module A M'] [AddCommGroup M] [Module A M]
    [AddCommGroup M''] [Module A M'']
    [IsAdicComplete (Ideal.span {r}) M'] [IsAdicComplete (Ideal.span {r}) M'']
    (i : M' →ₗ[A] M) (q : M →ₗ[A] M'')
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hex : ∀ x : M, q x = 0 ↔ ∃ y : M', i y = x)
    (hr : IsSMulRegular M'' r) :
    IsAdicComplete (Ideal.span {r}) M := by
  refine { haus' := fun x hx ↦ ?_, prec' := fun f hf ↦ ?_ }
  · have hqx : q x = 0 := IsHausdorff.haus' (I := Ideal.span {r}) (q x) fun n ↦ by
      obtain ⟨y, hy⟩ := (mem_span_singleton_pow_smul_top_iff r n x).mp (SModEq.zero.mp (hx n))
      rw [SModEq.zero]
      exact (mem_span_singleton_pow_smul_top_iff r n (q x)).mpr ⟨q y, by rw [← map_smul, hy]⟩
    obtain ⟨y, rfl⟩ := (hex x).mp hqx
    have hy0 : y = 0 := IsHausdorff.haus' (I := Ideal.span {r}) y fun n ↦ by
      obtain ⟨z, hz⟩ := (mem_span_singleton_pow_smul_top_iff r n (i y)).mp (SModEq.zero.mp (hx n))
      have hqz : q z = 0 := (hr.pow n).right_eq_zero_of_smul (by rw [← map_smul, hz, hqx])
      obtain ⟨w, rfl⟩ := (hex z).mp hqz
      rw [SModEq.zero]
      exact (mem_span_singleton_pow_smul_top_iff r n y).mpr ⟨w, hi (by rw [map_smul, hz])⟩
    rw [hy0, map_zero]
  · have hqf : ∀ {m n : ℕ}, m ≤ n →
        q (f m) ≡ q (f n) [SMOD Ideal.span {r} ^ m • (⊤ : Submodule A M'')] := fun {m n} hmn ↦ by
      obtain ⟨y, hy⟩ := (mem_span_singleton_pow_smul_top_iff r m (f m - f n)).mp
        (SModEq.sub_mem.mp (hf hmn))
      rw [SModEq.sub_mem]
      exact (mem_span_singleton_pow_smul_top_iff r m (q (f m) - q (f n))).mpr
        ⟨q y, by rw [← map_smul, hy, map_sub]⟩
    obtain ⟨z'', hz''⟩ := IsPrecomplete.prec' (I := Ideal.span {r}) (fun n ↦ q (f n)) hqf
    obtain ⟨y, rfl⟩ := hq z''
    have hu_ex : ∀ k : ℕ, ∃ u : M, q (f k - y) = r ^ k • q u := fun k ↦ by
      obtain ⟨u'', hu''⟩ := (mem_span_singleton_pow_smul_top_iff r k (q (f k) - q y)).mp
        (SModEq.sub_mem.mp (hz'' k))
      obtain ⟨u, rfl⟩ := hq u''
      exact ⟨u, by rw [map_sub, hu'']⟩
    choose u hu using hu_ex
    choose v hv using fun k ↦
      (hex (f k - y - r ^ k • u k)).mp (by rw [map_sub, map_smul, hu k, sub_self])
    have hvf : ∀ {m n : ℕ}, m ≤ n →
        v m ≡ v n [SMOD Ideal.span {r} ^ m • (⊤ : Submodule A M')] := fun {m n} hmn ↦ by
      obtain ⟨d, hd⟩ := (mem_span_singleton_pow_smul_top_iff r m (f m - f n)).mp
        (SModEq.sub_mem.mp (hf hmn))
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have hdiff : i (v m - v (m + t)) = r ^ m • (d - u m + r ^ t • u (m + t)) := by
        rw [map_sub, hv m, hv (m + t)]
        have h1 : f m - y - r ^ m • u m - (f (m + t) - y - r ^ (m + t) • u (m + t)) =
            (f m - f (m + t)) - r ^ m • u m + r ^ (m + t) • u (m + t) := by abel
        rw [h1, ← hd, pow_add, mul_smul, smul_add, smul_sub]
      have hqd : q (d - u m + r ^ t • u (m + t)) = 0 :=
        (hr.pow m).right_eq_zero_of_smul (by rw [← map_smul, ← hdiff, (hex _).mpr ⟨_, rfl⟩])
      obtain ⟨w, hw⟩ := (hex _).mp hqd
      rw [SModEq.sub_mem]
      exact (mem_span_singleton_pow_smul_top_iff r m (v m - v (m + t))).mpr
        ⟨w, hi (by rw [map_smul, hw, hdiff])⟩
    obtain ⟨v0, hv0⟩ := IsPrecomplete.prec' (I := Ideal.span {r}) v hvf
    refine ⟨y + i v0, fun k ↦ ?_⟩
    obtain ⟨w, hw⟩ := (mem_span_singleton_pow_smul_top_iff r k (v k - v0)).mp
      (SModEq.sub_mem.mp (hv0 k))
    rw [SModEq.sub_mem]
    refine (mem_span_singleton_pow_smul_top_iff r k (f k - (y + i v0))).mpr ⟨i w + u k, ?_⟩
    rw [smul_add, ← map_smul, hw, map_sub, hv k]; abel

theorem isAdicComplete_ainf_quot_xiGen_pow (m : ℕ) :
    IsAdicComplete (Ideal.span {(p : Ainf p (OCp p))})
      (Ainf p (OCp p) ⧸ Ideal.span {xiGen p} ^ m) := by
  induction m with
  | zero =>
    have hsub : Subsingleton (Ainf p (OCp p) ⧸ Ideal.span {xiGen p} ^ 0) :=
      Ideal.Quotient.subsingleton_iff.mpr (by simp)
    refine { haus' := fun x _ ↦ Subsingleton.elim x 0, prec' := fun _ _ ↦ ⟨0, fun _ ↦ ?_⟩ }
    rw [SModEq.sub_mem, Subsingleton.elim (_ - 0) 0]; exact zero_mem _
  | succ m ih =>
    let A := Ainf p (OCp p)
    let M' := A ⧸ Ideal.span {xiGen p}
    let M := A ⧸ Ideal.span {xiGen p} ^ (m + 1)
    let M'' := A ⧸ Ideal.span {xiGen p} ^ m
    have _ : IsAdicComplete (Ideal.span {(p : A)}) M' := by
      let e : M' ≃+* OCp p :=
        (Ideal.quotEquivOfEq (ker_fontaineTheta_eq_span_xiGen p).symm).trans
          (RingHom.quotientKerEquivOfSurjective
            (IsIntegralPerfectoid.surjective_fontaineTheta (p := p) (A := OCp p)))
      have he_p : ∀ (k : ℕ) (x : M'), e ((p : A) ^ k • x) = (p : OCp p) ^ k * e x := fun k x ↦ by
        rw [Algebra.smul_def, map_mul]
        have : e (algebraMap A M' ((p : A) ^ k)) = (p : OCp p) ^ k := by
          rw [map_pow, map_natCast, map_pow, map_natCast]
        rw [this]
      have hmem_M' : ∀ (k : ℕ) (x : M'),
          x ∈ Ideal.span {(p : A)} ^ k • (⊤ : Submodule A M') ↔
            e x ∈ Ideal.span {(p : OCp p)} ^ k • (⊤ : Submodule (OCp p) (OCp p)) := fun k x ↦ by
        rw [mem_span_singleton_pow_smul_top_iff, mem_span_singleton_pow_smul_top_iff]
        simp only [smul_eq_mul]
        exact ⟨fun ⟨y, hy⟩ ↦ ⟨e y, by rw [← hy, he_p]⟩, fun ⟨z, hz⟩ ↦ ⟨e.symm z, e.injective
          (by rw [he_p, RingEquiv.apply_symm_apply, hz])⟩⟩
      refine { haus' := fun x hx ↦ e.injective ?_, prec' := fun f hf ↦ ?_ }
      · rw [map_zero]
        refine IsHausdorff.haus' (I := Ideal.span {(p : OCp p)}) (e x) fun k ↦ ?_
        rw [SModEq.zero, ← hmem_M' k x]; exact SModEq.zero.mp (hx k)
      · obtain ⟨z, hz⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : OCp p)}) (fun k ↦ e (f k))
          fun {k l} hkl ↦ by
            rw [SModEq.sub_mem, ← map_sub, ← hmem_M' k]; exact SModEq.sub_mem.mp (hf hkl)
        exact ⟨e.symm z, fun k ↦ by
          rw [SModEq.sub_mem, hmem_M' k, map_sub, RingEquiv.apply_symm_apply]
          exact SModEq.sub_mem.mp (hz k)⟩
    have hM''_reg : IsSMulRegular M'' (p : A) := fun x y hxy ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have h0 : Ideal.Quotient.mk (Ideal.span {xiGen p} ^ m) ((p : A) * (a - b)) = 0 := by
        rw [map_mul, map_sub, mul_sub]; exact sub_eq_zero.mpr hxy
      exact Ideal.Quotient.eq.mpr
        (natCast_dvd_of_mul_mem_xiGen_pow p hp.out.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    let q : M →ₗ[A] M'' :=
      (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.le_succ m))).toLinearMap
    let i : M' →ₗ[A] M :=
      (Ideal.span {xiGen p}).liftQ
        ((LinearMap.lsmul A M (xiGen p ^ m)).comp
          (Ideal.Quotient.mkₐ A (Ideal.span {xiGen p} ^ (m + 1))).toLinearMap) (by
            intro a ha
            change Ideal.Quotient.mk (Ideal.span {xiGen p} ^ (m + 1)) (xiGen p ^ m * a) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow]
            rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
            exact Ideal.mem_span_singleton.mpr ⟨c, by rw [pow_succ]; ring⟩)
    refine isAdicComplete_of_shortExact i q ?_ ?_ ?_ hM''_reg
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk (Ideal.span {xiGen p} ^ (m + 1)) (xiGen p ^ m * a) = 0 at hx
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow] at hx
      rcases Ideal.mem_span_singleton.mp hx with ⟨c, hc⟩
      have ha : a = xiGen p * c := (mul_cancel_left_mem_nonZeroDivisors
        (Submonoid.pow_mem (Ainf p (OCp p))⁰ (xiGen_mem_nonZeroDivisors p) m)).mp
          (by rw [hc, pow_succ]; ring)
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨c, ha⟩)
    · intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; exact ⟨Ideal.Quotient.mk _ a, rfl⟩
    · intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
      · rcases Ideal.mem_span_singleton.mp (Ideal.span_singleton_pow (xiGen p) m ▸
          Ideal.Quotient.eq_zero_iff_mem.mp hx) with ⟨c, rfl⟩
        exact ⟨Ideal.Quotient.mk _ c, rfl⟩
      · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [← congrArg q hy]
        change Ideal.Quotient.mk (Ideal.span {xiGen p} ^ m) (xiGen p ^ m * c) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow]
        exact Ideal.mem_span_singleton.mpr ⟨c, rfl⟩

end CrystallineToDeRham

end PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding
