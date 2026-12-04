/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenKubertBase
public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli
public import PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.CircularUnitIndex

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Sinnott–Kubert–Lang Free-Module Rank Theorem, Bernoulli & Cyclotomic Unit Distributions

Building on `KlingenKubertBase`, this module completes the Sinnott–Kubert–Lang free-module and
rank theorem for the universal ordinary distribution $U_m$ and constructs its canonical Bernoulli
and cyclotomic-unit realizations:

1. **Complex Dirichlet-Character Distributions and Sinnott–Kubert–Lang Theorem**: constructs the
   $\varphi(m)$ canonical Dirichlet-character distributions $g_\chi : \mathbb{Z}/m\mathbb{Z} \to
   \mathbb{C}$ (`kubertLangCharDistrib`), proves they satisfy the finite-level distribution
   relations and are $\mathbb{C}$-linearly independent, and combines them with reduced-set
   spanning from `KlingenKubertBase` to prove that for every $m \ge 1$:
   - $U_m$ is free over $\mathbb{Z}$ with explicit basis indexed by $Z_m$ and rank $\varphi(m)$;
   - the punctured quotient $U_m^\circ = U_m / \mathbb{Z}[0]$ splits as
     $U_m \simeq_{\mathbb{Z}} \mathbb{Z} \times U_m^\circ$ and is free of exact rank
     $\varphi(m) - 1$.
2. **Canonical Bernoulli Distributions $\widetilde{B}_k(\{x\})$**: descends
   `Rat.periodicBernoulli k` to $\mathbb{Q}/\mathbb{Z}$ as a weight-$(k - 1)$ distribution with
   parity $(-1)^k$; at $k = 1$, $\widetilde{B}_1(\{x\})$ is an odd ordinary distribution
   factoring canonically through $U_m$ and $U_m^\circ$.
3. **Circular / Cyclotomic Unit Distributions and Prime-Power Norm Compatibility**: proves that
   $a \mapsto 1 - \zeta_m^a$ is a punctured ordinary distribution valued in
   $\mathrm{Additive}(K^\times)$, that smoothed circular units
   $a \mapsto (1 - \zeta_m^{ac}) / (1 - \zeta_m^a)$ factor canonically through $U_m^\circ$, and
   establishes exact multi-step norm compatibility across prime-power conductors
   $m p^n \to m p^{m_0}$.
4. **Ground Instances and Sharpness Counterexamples**: concrete evaluations at $m \in \{6, 12\}$
   and prime levels $p$, together with sharpness counterexamples for weight-$1$ $\widetilde{B}_2$
   and puncturing at $a = 0$.

## References

* D. S. Kubert, *The universal ordinary distribution*, Bull. Soc. Math. France **107** (1979),
  179–202.
* D. S. Kubert and S. Lang, *Modular Units*, Grundlehren der mathematischen Wissenschaften
  **244**, Springer, 1981, Chapter 1.
* W. Sinnott, *On the Stickelberger ideal and the circular units of a cyclotomic field*,
  Ann. of Math. (2) **108** (1978), 107–134.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapter 12.
-/

public section

noncomputable section

open scoped BigOperators
open PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.CircularUnitIndex

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Dirichlet-Character Distributions and Sinnott–Kubert–Lang Free-Module Theorem -/

section SinnottKubertLang

private lemma kubertLang_val_div_quot_coprime {m : ℕ} [NeZero m] (x : ZMod m) :
    (x.val / (m / addOrderOf x)).Coprime (addOrderOf x) := by
  have hord : addOrderOf x = m / m.gcd x.val := by
    have h := ZMod.addOrderOf_coe x.val (NeZero.ne m)
    rw [ZMod.natCast_zmod_val] at h; exact h
  have hg_eq : m / addOrderOf x = m.gcd x.val := by
    rw [hord, Nat.div_div_self (Nat.gcd_dvd_left m x.val) (NeZero.ne m)]
  rw [hg_eq, hord, Nat.gcd_comm]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right x.val (NeZero.pos m))

/-- Canonical scaling factor $C_\chi(N) = \frac{1}{\varphi(N)} \prod_{p \mid N,\ p \nmid f_\chi}
(1 - \chi_0(p)^{-1}) \in \mathbb{C}$ attached to a Dirichlet character $\chi$ modulo $m$. -/
def kubertLangCharScale {m : ℕ} (χ : DirichletCharacter ℂ m) (N : ℕ) : ℂ :=
  ((N.totient : ℂ)⁻¹) *
    ∏ p ∈ N.primeFactors \ χ.conductor.primeFactors,
      (1 - (χ.primitiveCharacter (p : ZMod χ.conductor))⁻¹)

/-- Canonical complex Dirichlet-character ordinary distribution $g_\chi : \mathbb{Z}/m\mathbb{Z}
\to \mathbb{C}$ attached to $\chi \in \widehat{(\mathbb{Z}/m\mathbb{Z})^\times}$. -/
def kubertLangCharDistrib {m : ℕ} (χ : DirichletCharacter ℂ m) (x : ZMod m) : ℂ :=
  let N := addOrderOf x
  if χ.conductor ∣ N then
    kubertLangCharScale χ N *
      χ.primitiveCharacter (((x.val / (m / N) : ℕ) : ZMod χ.conductor))
  else 0

private lemma kubertLang_charScale_mul_prime_of_dvd {m : ℕ}
    (χ : DirichletCharacter ℂ m) {p N : ℕ} (hp : p.Prime) (hN : 0 < N) (hpN : p ∣ N) :
    (p : ℂ) * kubertLangCharScale χ (p * N) = kubertLangCharScale χ N := by
  unfold kubertLangCharScale
  have hpf : (p * N).primeFactors = N.primeFactors := by
    rw [Nat.primeFactors_mul hp.ne_zero hN.ne', hp.primeFactors, Finset.singleton_union,
      Finset.insert_eq_of_mem (Nat.mem_primeFactors.mpr ⟨hp, hpN, hN.ne'⟩)]
  have htot : (p * N).totient = p * N.totient := Nat.totient_mul_of_dvd hpN
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [hpf, htot, Nat.cast_mul, mul_inv]; field_simp [hp_ne]

private lemma kubertLang_charScale_mul_prime_of_not_dvd {m : ℕ}
    (χ : DirichletCharacter ℂ m) {p N : ℕ} (hp : p.Prime) (hN : 0 < N) (hpN : ¬ p ∣ N)
    (hcond : χ.conductor ∣ N) :
    ((p - 1 : ℕ) : ℂ) * kubertLangCharScale χ (p * N) =
      (1 - (χ.primitiveCharacter (p : ZMod χ.conductor))⁻¹) * kubertLangCharScale χ N := by
  unfold kubertLangCharScale
  have hp_not_N : p ∉ N.primeFactors := fun h ↦ hpN (Nat.dvd_of_mem_primeFactors h)
  have hp_not_f : p ∉ χ.conductor.primeFactors :=
    fun h ↦ hpN ((Nat.dvd_of_mem_primeFactors h).trans hcond)
  have hpf : (p * N).primeFactors \ χ.conductor.primeFactors =
      insert p (N.primeFactors \ χ.conductor.primeFactors) := by
    rw [Nat.primeFactors_mul hp.ne_zero hN.ne', hp.primeFactors, Finset.singleton_union,
      Finset.insert_sdiff_of_notMem _ hp_not_f]
  have htot : (p * N).totient = (p - 1) * N.totient := by
    rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hpN), Nat.totient_prime hp]
  have hp1_ne : ((p - 1 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hp.one_lt).ne'
  rw [hpf, Finset.prod_insert (fun h ↦ hp_not_N (Finset.mem_sdiff.mp h).1), htot, Nat.cast_mul,
    mul_inv]; field_simp [hp1_ne]

private lemma kubertLang_sum_range_char_fiber_eq_zero {p N : ℕ} [NeZero N] (hp : p.Prime)
    (ψ : DirichletCharacter ℂ (p * N)) (hnot : ¬ ψ.FactorsThrough N) (v₀ : ℕ) :
    ∑ k ∈ Finset.range p, ψ ((v₀ + k * N : ℕ) : ZMod (p * N)) = 0 := by
  classical
  have _ : NeZero (p * N) := ⟨mul_ne_zero hp.ne_zero (NeZero.ne N)⟩
  have hnot_ker : ¬ ∀ x : (ZMod (p * N))ˣ, ZMod.unitsMap (dvd_mul_left N p) x = 1 →
      ψ (x : ZMod (p * N)) = 1 := fun hall ↦
    hnot ((DirichletCharacter.factorsThrough_iff_ker_unitsMap (dvd_mul_left N p)).mpr
      fun x hx ↦ by rw [MonoidHom.mem_ker] at hx ⊢; exact Units.ext (hall x hx))
  push Not at hnot_ker; obtain ⟨w, hw1, hψw⟩ := hnot_ker
  set F : Finset (ZMod (p * N)) :=
    Finset.univ.filter fun x ↦ ZMod.castHom (dvd_mul_left N p) (ZMod N) x = (v₀ : ZMod N)
  have hsum_F :
      ∑ k ∈ Finset.range p, ψ ((v₀ + k * N : ℕ) : ZMod (p * N)) = ∑ x ∈ F, ψ x := by
    refine Finset.sum_nbij (fun k ↦ ((v₀ + k * N : ℕ) : ZMod (p * N)))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]⟩)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
        have hsub : (((k₁ : ℤ) - (k₂ : ℤ)) * (N : ℤ) : ZMod (p * N)) = 0 := by
          have h1 : (((v₀ + k₁ * N : ℕ) : ZMod (p * N)) -
            ((v₀ + k₂ * N : ℕ) : ZMod (p * N))) = 0 := sub_eq_zero.mpr heq
          push_cast at h1 ⊢; linear_combination h1
        have hdvd_p : (p : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ) := by
          have h := (ZMod.intCast_zmod_eq_zero_iff_dvd
            (((k₁ : ℤ) - (k₂ : ℤ)) * (N : ℤ)) (p * N)).mp (by
              push_cast at hsub ⊢; exact hsub)
          rw [Nat.cast_mul] at h
          exact Int.dvd_of_mul_dvd_mul_right (Int.natCast_ne_zero.mpr (NeZero.ne N)) h
        have h0 : (k₁ : ℤ) - (k₂ : ℤ) = 0 := by
          by_contra hne
          have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hdvd_p); omega
        omega)
      (fun x hx ↦ by
        have hle_v0 := Nat.mod_lt v₀ (NeZero.pos (p * N))
        have hNdvd : N ∣ x.val + (p * N - v₀ % (p * N)) := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub hle_v0.le,
            Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_sub]
          rw [show ((v₀ % (p * N) : ℕ) : ZMod N) = (v₀ : ZMod N) by
            rw [← ZMod.natCast_mod v₀ N, ← Nat.mod_mod_of_dvd v₀ (dvd_mul_left N p),
              ZMod.natCast_mod]]
          rw [← map_natCast (ZMod.castHom (dvd_mul_left N p) (ZMod N)), ZMod.natCast_zmod_val,
            (Finset.mem_filter.mp hx).2, add_neg_cancel]
        set A := x.val + (p * N - v₀ % (p * N))
        set k := A / N % p
        refine ⟨k, Finset.mem_range.mpr (Nat.mod_lt _ hp.pos), ?_⟩
        have hcast_kN : ((k * N : ℕ) : ZMod (p * N)) = (A : ZMod (p * N)) := by
          have hAq : (A / N) * N = A := Nat.div_mul_cancel hNdvd
          conv_rhs => rw [← hAq, ← Nat.mod_add_div (A / N) p, add_mul, mul_right_comm]
          simp [k, Nat.cast_add, Nat.cast_mul]
        dsimp only
        rw [Nat.cast_add, hcast_kN]
        dsimp only [A]
        rw [Nat.cast_add, Nat.cast_sub hle_v0.le, ZMod.natCast_self, ZMod.natCast_zmod_val,
          ZMod.natCast_mod]
        ring)
      (fun _ _ ↦ rfl)
  have hw_cast : ZMod.castHom (dvd_mul_left N p) (ZMod N) (w : ZMod (p * N)) = 1 := by
    rw [ZMod.castHom_apply]
    exact (ZMod.unitsMap_val (dvd_mul_left N p) w).symm.trans (by rw [hw1, Units.val_one])
  have hwinv_cast : ZMod.castHom (dvd_mul_left N p) (ZMod N)
      ((w⁻¹ : (ZMod (p * N))ˣ) : ZMod (p * N)) = 1 := by
    have h1 : ZMod.castHom (dvd_mul_left N p) (ZMod N) (w : ZMod (p * N)) *
        ZMod.castHom (dvd_mul_left N p) (ZMod N)
          ((w⁻¹ : (ZMod (p * N))ˣ) : ZMod (p * N)) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rwa [hw_cast, one_mul] at h1
  have hshift : ∑ x ∈ F, ψ ((w : ZMod (p * N)) * x) = ∑ x ∈ F, ψ x :=
    Finset.sum_nbij' (fun x ↦ (w : ZMod (p * N)) * x)
      (fun x ↦ ((w⁻¹ : (ZMod (p * N))ˣ) : ZMod (p * N)) * x)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_mul, hw_cast, one_mul, (Finset.mem_filter.mp hx).2]⟩)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_mul, hwinv_cast, one_mul, (Finset.mem_filter.mp hx).2]⟩)
      (fun x _ ↦ by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul])
      (fun x _ ↦ by rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul])
      (fun _ _ ↦ rfl)
  rw [hsum_F]
  have hzero : (ψ (w : ZMod (p * N)) - 1) * ∑ x ∈ F, ψ x = 0 := by
    rw [sub_mul, one_mul, Finset.mul_sum]; simp_rw [← map_mul]; rw [hshift, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hψw)

private lemma kubertLang_charDistrib_apply_mul_quot {m N : ℕ} [NeZero m] [NeZero N]
    (hNm : N ∣ m) (χ : DirichletCharacter ℂ m) (v : (ZMod N)ˣ) :
    kubertLangCharDistrib χ (((m / N) * (v : ZMod N).val : ℕ) : ZMod m) =
      if h : χ.conductor ∣ N then
        kubertLangCharScale χ N *
          χ.primitiveCharacter (ZMod.castHom h (ZMod χ.conductor) (v : ZMod N))
      else 0 := by
  have hm_eq := Nat.div_mul_cancel hNm
  have hq_pos : 0 < m / N := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hNm) (NeZero.pos N)
  have hprod_lt : (m / N) * (v : ZMod N).val < m :=
    (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hq_pos).trans_eq hm_eq
  have hcop_v : (v : ZMod N).val.Coprime N :=
    (ZMod.isUnit_iff_coprime _ N).mp (by rw [ZMod.natCast_zmod_val]; exact v.isUnit)
  have hord : addOrderOf (((m / N) * (v : ZMod N).val : ℕ) : ZMod m) = N := by
    rw [ZMod.addOrderOf_coe _ (NeZero.ne m), Nat.gcd_comm]
    have hgcd : ((m / N) * (v : ZMod N).val).gcd m = m / N := by
      conv_lhs => arg 2; rw [← hm_eq]
      rw [Nat.gcd_mul_left, hcop_v.gcd_eq_one, mul_one]
    rw [hgcd, Nat.div_div_self hNm (NeZero.ne m)]
  unfold kubertLangCharDistrib; dsimp only
  rw [hord, ZMod.val_natCast_of_lt hprod_lt, Nat.mul_div_cancel_left _ hq_pos]
  split_ifs with h
  · congr 2; rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  · rfl

/-- **Every Dirichlet-character distribution $g_\chi$ is a level-$m$ ordinary distribution**
on $\mathbb{Z}/m\mathbb{Z}$ (`Kubert–Lang` Ch. 1, §2). -/
theorem kubertLang_charDistrib_isLevelDistrib {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) :
    kubertLangIsLevelDistrib m (kubertLangCharDistrib χ) := by
  classical
  rw [kubertLang_isLevelDistrib_iff_prime]; intro p hp hpm b
  set N := addOrderOf ((p : ZMod m) * b)
  have hN_ne0 : N ≠ 0 := (addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite _)).ne'
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN_ne0
  have _ : NeZero N := ⟨hN_ne0⟩; have _ : NeZero (p * N) := ⟨mul_ne_zero hp.ne_zero hN_ne0⟩
  have hNp_dvd_m : p * N ∣ m := by
    have hmp : (m / p) • ((p : ZMod m) * b) = 0 := by
      rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hpm, ZMod.natCast_self,
        zero_mul]
    rw [mul_comm]
    exact (Nat.mul_dvd_mul_right (addOrderOf_dvd_of_nsmul_eq_zero hmp) p).trans
      (by rw [Nat.div_mul_cancel hpm])
  have hNm : N ∣ m := (dvd_mul_left N p).trans hNp_dvd_m
  set q := m / (p * N)
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hNp_dvd_m) (NeZero.pos (p * N))
  have hm_eq_qpN : q * (p * N) = m := Nat.div_mul_cancel hNp_dvd_m
  have hm_div_N : m / N = q * p := Nat.eq_of_mul_eq_mul_right hN_pos (by
    rw [Nat.div_mul_cancel hNm, mul_assoc, hm_eq_qpN])
  have hm_div_p : m / p = q * N := Nat.eq_of_mul_eq_mul_right hp.pos (by
    rw [Nat.div_mul_cancel hpm, mul_right_comm, mul_assoc, hm_eq_qpN])
  have hq_dvd_b : q ∣ b.val := by
    have hdvd_m : m ∣ (p * N) * b.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val,
        mul_assoc, mul_left_comm (p : ZMod m), ← nsmul_eq_mul]
      exact addOrderOf_nsmul_eq_zero ((p : ZMod m) * b)
    have hdvd' : p * N * q ∣ p * N * b.val := by rwa [mul_comm (p * N) q, hm_eq_qpN]
    exact Nat.dvd_of_mul_dvd_mul_left (NeZero.pos (p * N)) hdvd'
  set v₀ : ℕ := b.val / q
  have hb_val : b.val = q * v₀ := (Nat.mul_div_cancel' hq_dvd_b).symm
  have hcop_v₀ : v₀.Coprime N := by
    have hpb_val : ((p : ZMod m) * b).val = (p * b.val) % m := by
      rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
    have hpb_cop := kubertLang_val_div_quot_coprime ((p : ZMod m) * b)
    have hpb_div : ((p : ZMod m) * b).val / (m / N) = v₀ % N := by
      rw [hpb_val, hb_val, hm_div_N, show p * (q * v₀) = q * p * v₀ by ring,
        show m = q * p * N by rw [← hm_eq_qpN]; ring,
        Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (Nat.mul_pos hq_pos hp.pos)]
    rw [hpb_div] at hpb_cop
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]; exact hpb_cop
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime v₀ hcop_v₀
  have hpb_eq : (p : ZMod m) * b = (((m / N) * (u : ZMod N).val : ℕ) : ZMod m) := by
    have h1 : (p : ZMod m) * b = ((q * p * v₀ : ℕ) : ZMod m) := by
      rw [← ZMod.natCast_zmod_val b, hb_val, ← Nat.cast_mul]; congr 1; ring
    rw [h1, hm_div_N, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    conv_lhs => rw [← Nat.mod_add_div v₀ N, mul_add, ← mul_assoc,
      show q * p * N = m by rw [← hm_eq_qpN]; ring]
    simp [Nat.cast_add, Nat.cast_mul]
  have hfib_eq : ∀ k : ℕ, b + ((k * (m / p) : ℕ) : ZMod m) =
      ((q * ((v₀ + k * N : ℕ) : ZMod (p * N)).val : ℕ) : ZMod m) := fun k ↦ by
    have h1 : b + ((k * (m / p) : ℕ) : ZMod m) = ((q * (v₀ + k * N) : ℕ) : ZMod m) := by
      rw [← ZMod.natCast_zmod_val b, hb_val, hm_div_p, ← Nat.cast_add]; congr 1; ring
    rw [h1, ZMod.val_natCast]
    conv_lhs => rw [← Nat.mod_add_div (v₀ + k * N) (p * N), mul_add, ← mul_assoc, hm_eq_qpN]
    simp [Nat.cast_add, Nat.cast_mul]
  have hcast_vk : ∀ k : ℕ,
      ZMod.castHom (dvd_mul_left N p) (ZMod N) ((v₀ + k * N : ℕ) : ZMod (p * N)) =
        (u : ZMod N) := fun k ↦ by
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
      ZMod.coe_unitOfCoprime]
  rw [hpb_eq, kubertLang_charDistrib_apply_mul_quot hNm χ u]
  by_cases hcondN : χ.conductor ∣ N
  · rw [dite_eq_left_of_eq_true (eq_true hcondN)]
    have hcondpN : χ.conductor ∣ p * N := hcondN.trans (dvd_mul_left N p)
    by_cases hpN : p ∣ N
    · have hterm_A : ∀ k ∈ Finset.range p,
          kubertLangCharDistrib χ (b + ((k * (m / p) : ℕ) : ZMod m)) =
            kubertLangCharScale χ (p * N) *
              χ.primitiveCharacter (ZMod.castHom hcondN (ZMod χ.conductor) (u : ZMod N)) := by
        intro k _
        have hcopN : (v₀ + k * N).Coprime N := by
          rw [Nat.coprime_add_mul_right_left]; exact hcop_v₀
        let vk := ZMod.unitOfCoprime (v₀ + k * N)
          (Nat.coprime_mul_iff_right.mpr ⟨hcopN.coprime_dvd_right hpN, hcopN⟩)
        rw [hfib_eq k, show ((v₀ + k * N : ℕ) : ZMod (p * N)) = (vk : ZMod (p * N)) from
            (ZMod.coe_unitOfCoprime _ _).symm,
          kubertLang_charDistrib_apply_mul_quot hNp_dvd_m χ vk,
          dite_eq_left_of_eq_true (eq_true hcondpN)]
        congr 2; rw [← ZMod.castHom_comp hcondN (dvd_mul_left N p), RingHom.comp_apply,
          ZMod.coe_unitOfCoprime, hcast_vk k]
      rw [Finset.sum_congr rfl hterm_A, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← mul_assoc, kubertLang_charScale_mul_prime_of_dvd χ hp hN_pos hpN]
    · have hcop_pN : p.Coprime N := hp.coprime_iff_not_dvd.mpr hpN
      have _ : NeZero p := ⟨hp.ne_zero⟩
      let uN : (ZMod p)ˣ := ZMod.unitOfCoprime N hcop_pN.symm
      let k₀ : ℕ := ((-(v₀ : ZMod p)) * ((uN⁻¹ : (ZMod p)ˣ) : ZMod p)).val
      have hk₀_lt : k₀ < p := ZMod.val_lt _
      have hk₀_dvd : p ∣ v₀ + k₀ * N := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
          mul_assoc, show (N : ZMod p) = (uN : ZMod p) from (ZMod.coe_unitOfCoprime _ _).symm,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, add_neg_cancel]
      have hdvd_iff : ∀ k ∈ Finset.range p, p ∣ v₀ + k * N ↔ k = k₀ := fun k hk ↦ by
        rw [Finset.mem_range] at hk
        refine ⟨fun hd ↦ ?_, fun h ↦ h ▸ hk₀_dvd⟩
        have hz : ((v₀ + k * N : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
        have hz₀ : ((v₀ + k₀ * N : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr hk₀_dvd
        have hdiff : ((k : ZMod p) - (k₀ : ZMod p)) * (uN : ZMod p) = 0 := by
          rw [ZMod.coe_unitOfCoprime]; push_cast at hz hz₀; linear_combination hz - hz₀
        have hval := congrArg ZMod.val (sub_eq_zero.mp (uN.isUnit.mul_left_eq_zero.mp hdiff))
        rwa [ZMod.val_natCast_of_lt hk, ZMod.val_natCast_of_lt hk₀_lt] at hval
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk₀_lt)]
      let upN : (ZMod N)ˣ := ZMod.unitOfCoprime p hcop_pN
      have hk₀_term : kubertLangCharDistrib χ (b + ((k₀ * (m / p) : ℕ) : ZMod m)) =
          kubertLangCharScale χ N * χ.primitiveCharacter
            (ZMod.castHom hcondN (ZMod χ.conductor) ((upN⁻¹ * u : (ZMod N)ˣ) : ZMod N)) := by
        have hterm0 : b + ((k₀ * (m / p) : ℕ) : ZMod m) =
            (((m / N) * ((upN⁻¹ * u : (ZMod N)ˣ) : ZMod N).val : ℕ) : ZMod m) := by
          rw [hfib_eq k₀, hm_div_N]
          have hdiv_val : ((v₀ + k₀ * N : ℕ) : ZMod (p * N)).val =
              p * (((v₀ + k₀ * N) / p : ℕ) % N) := by
            rw [ZMod.val_natCast]; conv_lhs => rw [← Nat.mul_div_cancel' hk₀_dvd]
            exact Nat.mul_mod_mul_left p ((v₀ + k₀ * N) / p) N
          rw [hdiv_val, ← mul_assoc]; congr 2
          have hmod : (((v₀ + k₀ * N) / p : ℕ) : ZMod N) =
              ((upN⁻¹ * u : (ZMod N)ˣ) : ZMod N) :=
            upN.isUnit.mul_left_cancel (by
              rw [Units.val_mul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
                one_mul, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ← Nat.cast_mul,
                Nat.mul_div_cancel' hk₀_dvd, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
                mul_zero, add_zero])
          simpa only [ZMod.val_natCast] using congrArg ZMod.val hmod
        rw [hterm0, kubertLang_charDistrib_apply_mul_quot hNm χ (upN⁻¹ * u),
          dite_eq_left_of_eq_true (eq_true hcondN)]
      have hterm_B : ∀ k ∈ (Finset.range p).erase k₀,
          kubertLangCharDistrib χ (b + ((k * (m / p) : ℕ) : ZMod m)) =
            kubertLangCharScale χ (p * N) *
              χ.primitiveCharacter (ZMod.castHom hcondN (ZMod χ.conductor) (u : ZMod N)) := by
        intro k hk; have hmem := Finset.mem_erase.mp hk
        let vk := ZMod.unitOfCoprime (v₀ + k * N) (Nat.coprime_mul_iff_right.mpr
          ⟨(hp.coprime_iff_not_dvd.mpr fun hd ↦ hmem.1 ((hdvd_iff k hmem.2).mp hd)).symm,
            by rw [Nat.coprime_add_mul_right_left]; exact hcop_v₀⟩)
        rw [hfib_eq k, show ((v₀ + k * N : ℕ) : ZMod (p * N)) = (vk : ZMod (p * N)) from
            (ZMod.coe_unitOfCoprime _ _).symm,
          kubertLang_charDistrib_apply_mul_quot hNp_dvd_m χ vk,
          dite_eq_left_of_eq_true (eq_true hcondpN)]
        congr 2; rw [← ZMod.castHom_comp hcondN (dvd_mul_left N p), RingHom.comp_apply,
          ZMod.coe_unitOfCoprime, hcast_vk k]
      rw [hk₀_term, Finset.sum_congr rfl hterm_B, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_range.mpr hk₀_lt), Finset.card_range, nsmul_eq_mul,
        ← mul_assoc, kubertLang_charScale_mul_prime_of_not_dvd χ hp hN_pos hpN hcondN]
      let upf := ZMod.unitOfCoprime p (hcop_pN.coprime_dvd_right hcondN)
      have hup_cast :
          ZMod.castHom hcondN (ZMod χ.conductor) ((upN⁻¹ * u : (ZMod N)ˣ) : ZMod N) =
          ((upf⁻¹ : (ZMod χ.conductor)ˣ) : ZMod χ.conductor) *
            ZMod.castHom hcondN (ZMod χ.conductor) (u : ZMod N) := by
        rw [Units.val_mul, map_mul]; congr 1
        have h1 : ZMod.castHom hcondN (ZMod χ.conductor) (upN : ZMod N) =
            (upf : ZMod χ.conductor) := by
          rw [ZMod.coe_unitOfCoprime, map_natCast, ZMod.coe_unitOfCoprime]
        refine upf.isUnit.mul_left_cancel ?_
        rw [← h1, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, h1,
          ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hinv_p : χ.primitiveCharacter ((upf⁻¹ : (ZMod χ.conductor)ˣ) : ZMod χ.conductor) =
          (χ.primitiveCharacter (p : ZMod χ.conductor))⁻¹ := by
        rw [show (p : ZMod χ.conductor) = (upf : ZMod χ.conductor) from
          (ZMod.coe_unitOfCoprime _ _).symm]
        exact eq_inv_of_mul_eq_one_right (by
          rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one])
      rw [hup_cast, map_mul, hinv_p]; ring
  · rw [dite_eq_right_of_eq_false (eq_false hcondN)]
    by_cases hcondpN : χ.conductor ∣ p * N
    · let ψ : DirichletCharacter ℂ (p * N) :=
        DirichletCharacter.changeLevel hcondpN χ.primitiveCharacter
      have hψ_not : ¬ ψ.FactorsThrough N := fun hfac ↦ by
        have hcond_ψ : ψ.conductor = χ.conductor := by
          rw [DirichletCharacter.conductor_changeLevel,
            (DirichletCharacter.isPrimitive_def _).mp χ.primitiveCharacter_isPrimitive]
        exact hcondN (hcond_ψ ▸ DirichletCharacter.conductor_dvd_of_mem_conductorSet ψ hfac)
      have hterm : ∀ k ∈ Finset.range p,
          kubertLangCharDistrib χ (b + ((k * (m / p) : ℕ) : ZMod m)) =
            kubertLangCharScale χ (p * N) * ψ ((v₀ + k * N : ℕ) : ZMod (p * N)) :=
        fun k _ ↦ by
        rw [hfib_eq k]
        by_cases hcop_k : (v₀ + k * N).Coprime (p * N)
        · let vk := ZMod.unitOfCoprime (v₀ + k * N) hcop_k
          rw [show ((v₀ + k * N : ℕ) : ZMod (p * N)) = (vk : ZMod (p * N)) from
              (ZMod.coe_unitOfCoprime _ _).symm,
            kubertLang_charDistrib_apply_mul_quot hNp_dvd_m χ vk,
            dite_eq_left_of_eq_true (eq_true hcondpN)]
          congr 1
          change _ =
            DirichletCharacter.changeLevel hcondpN χ.primitiveCharacter (vk : ZMod (p * N))
          rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ hcondpN vk, ZMod.castHom_apply]
        · rw [ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp hcop_k), mul_zero]
          have hord_dvd :
              addOrderOf
                ((q * ((v₀ + k * N : ℕ) : ZMod (p * N)).val : ℕ) : ZMod m) ∣ N := by
            have hpdvd : p ∣ v₀ + k * N := by
              by_contra hnp
              exact hcop_k (Nat.coprime_mul_iff_right.mpr
                ⟨(hp.coprime_iff_not_dvd.mpr hnp).symm,
                  by rw [Nat.coprime_add_mul_right_left]; exact hcop_v₀⟩)
            refine addOrderOf_dvd_of_nsmul_eq_zero ?_
            rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ZMod.val_natCast]
            rcases (Nat.dvd_mod_iff (dvd_mul_right p N)).mpr hpdvd with ⟨t, ht⟩
            rw [ht]; exact ⟨t, by rw [← hm_eq_qpN]; ring⟩
          unfold kubertLangCharDistrib; dsimp only
          have hnd : ¬ χ.conductor ∣
              addOrderOf ((q * ((v₀ + k * N : ℕ) : ZMod (p * N)).val : ℕ) : ZMod m) :=
            fun h ↦ hcondN (h.trans hord_dvd)
          simp only [hnd, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        kubertLang_sum_range_char_fiber_eq_zero hp ψ hψ_not v₀, mul_zero]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hord_dvd : addOrderOf (b + ((k * (m / p) : ℕ) : ZMod m)) ∣ p * N :=
        addOrderOf_dvd_of_nsmul_eq_zero (by
          rw [hfib_eq k, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
          exact ⟨((v₀ + k * N : ℕ) : ZMod (p * N)).val, by rw [← hm_eq_qpN]; ring⟩)
      unfold kubertLangCharDistrib; dsimp only
      have hnd : ¬ χ.conductor ∣ addOrderOf (b + ((k * (m / p) : ℕ) : ZMod m)) :=
        fun h ↦ hcondpN (h.trans hord_dvd)
      simp only [hnd, ↓reduceIte]

/-- **Linear independence of the $\varphi(m)$ Dirichlet-character distributions $g_\chi$** over
$\mathbb{C}$. -/
theorem kubertLang_linearIndependent_charDistrib (m : ℕ) [NeZero m] :
    LinearIndependent ℂ (fun χ : DirichletCharacter ℂ m ↦ kubertLangCharDistrib χ) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hnot; push Not at hnot
  let S : Finset (DirichletCharacter ℂ m) := Finset.univ.filter fun χ ↦ c χ ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨χ, hχ⟩ := hnot
    exact ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχ⟩⟩
  let S_cond : Finset ℕ := S.image (fun χ : DirichletCharacter ℂ m ↦ χ.conductor)
  let N : ℕ := S_cond.min' (hSne.image _)
  obtain ⟨χ₀, hχ₀_S, hχ₀_cond⟩ :=
    Finset.mem_image.mp (Finset.min'_mem S_cond (hSne.image _))
  have hχ₀_cond' : χ₀.conductor = N := hχ₀_cond
  have hNm : N ∣ m := hχ₀_cond' ▸ χ₀.conductor_dvd_level
  have _ : NeZero N := ⟨hχ₀_cond' ▸ χ₀.conductor_ne_zero⟩
  let S_N : Finset (DirichletCharacter ℂ m) := S.filter fun χ ↦ χ.conductor = N
  let toHom : S_N → ((ZMod N)ˣ →* ℂ) := fun χ ↦
    { toFun := fun v ↦
        χ.1.primitiveCharacter
          (ZMod.ringEquivCongr (Finset.mem_filter.mp χ.2).2.symm (v : ZMod N))
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp only [Units.val_mul, map_mul] }
  have htoHom_inj : Function.Injective toHom := by
    rintro ⟨χ₁, h₁⟩ ⟨χ₂, h₂⟩ heq
    have hc₁ : χ₁.conductor = N := (Finset.mem_filter.mp h₁).2
    have hc₂ : χ₂.conductor = N := (Finset.mem_filter.mp h₂).2
    apply Subtype.ext; change χ₁ = χ₂
    rw [← χ₁.changeLevel_primitiveCharacter, ← χ₂.changeLevel_primitiveCharacter]
    refine MulChar.ext fun u ↦ ?_
    have h1 := DFunLike.congr_fun heq (ZMod.unitsMap hNm u)
    dsimp only [toHom, MonoidHom.coe_mk, OneHom.coe_mk] at h1
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ χ₁.conductor_dvd_level u,
      DirichletCharacter.changeLevel_eq_cast_of_dvd _ χ₂.conductor_dvd_level u]
    have hcast_eq : ∀ (χ : DirichletCharacter ℂ m) (hc : χ.conductor = N),
        ZMod.castHom χ.conductor_dvd_level (ZMod χ.conductor) (u : ZMod m) =
          ZMod.ringEquivCongr hc.symm ((ZMod.unitsMap hNm u : (ZMod N)ˣ) : ZMod N) :=
      fun χ hc ↦ by
      rw [ZMod.unitsMap_val, ← ZMod.castHom_apply (h := hNm) (R := ZMod N),
        ← ZMod.natCast_zmod_val (u : ZMod m), map_natCast, map_natCast, map_natCast]
    rw [← ZMod.castHom_apply (h := χ₁.conductor_dvd_level) (R := ZMod χ₁.conductor),
      hcast_eq χ₁ hc₁,
      ← ZMod.castHom_apply (h := χ₂.conductor_dvd_level) (R := ZMod χ₂.conductor),
      hcast_eq χ₂ hc₂]
    exact h1
  have hli : LinearIndependent ℂ (fun χ : S_N ↦ fun v : (ZMod N)ˣ ↦ toHom χ v) :=
    (linearIndependent_monoidHom (ZMod N)ˣ ℂ).comp toHom htoHom_inj
  have hsum0 :
      ∑ χ : S_N, (c χ.1 * (N.totient : ℂ)⁻¹) •
        (fun v : (ZMod N)ˣ ↦ toHom χ v) = 0 := by
    funext v; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have heval := congrFun hc (((m / N) * (v : ZMod N).val : ℕ) : ZMod m)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    rw [← heval]
    have hsub : ∑ χ : S_N, c χ.1 * (N.totient : ℂ)⁻¹ * toHom χ v =
        ∑ χ ∈ S_N,
          c χ * kubertLangCharDistrib χ (((m / N) * (v : ZMod N).val : ℕ) : ZMod m) := by
      rw [← Finset.sum_attach S_N]; refine Finset.sum_congr rfl fun χ _ ↦ ?_
      have hcond : χ.1.conductor = N := (Finset.mem_filter.mp χ.2).2
      have hsdiff : N.primeFactors \ χ.1.conductor.primeFactors = ∅ := by
        rw [hcond, Finset.sdiff_self]
      rw [kubertLang_charDistrib_apply_mul_quot hNm χ.1 v,
        dite_eq_left_of_eq_true (eq_true (hcond ▸ dvd_refl N)),
        kubertLangCharScale, hsdiff, Finset.prod_empty, mul_one, mul_assoc]
      congr 2; dsimp only [toHom, MonoidHom.coe_mk, OneHom.coe_mk]; congr 1
      rw [← ZMod.natCast_zmod_val (v : ZMod N), map_natCast, map_natCast]
    rw [hsub]
    refine Finset.sum_subset (Finset.subset_univ S_N) fun χ _ hnotSN ↦ ?_
    by_cases hc0 : c χ = 0
    · rw [hc0, zero_mul]
    · have hχS : χ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hc0⟩
      have hndvd : ¬ χ.conductor ∣ N := fun hd ↦ hnotSN (Finset.mem_filter.mpr ⟨hχS,
        le_antisymm (Nat.le_of_dvd (NeZero.pos N) hd)
          (Finset.min'_le S_cond χ.conductor
            (Finset.mem_image_of_mem (fun ψ : DirichletCharacter ℂ m ↦ ψ.conductor) hχS))⟩)
      rw [kubertLang_charDistrib_apply_mul_quot hNm χ v,
        dite_eq_right_of_eq_false (eq_false hndvd), mul_zero]
  have hzero :=
    Fintype.linearIndependent_iff.mp hli (fun χ : S_N ↦ c χ.1 * (N.totient : ℂ)⁻¹)
      hsum0 ⟨χ₀, Finset.mem_filter.mpr ⟨hχ₀_S, hχ₀_cond⟩⟩
  exact (Finset.mem_filter.mp hχ₀_S).2 ((mul_eq_zero.mp hzero).resolve_right
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos N)).ne')))

/-- **Sinnott–Kubert–Lang Explicit $\mathbb{Z}$-Basis Theorem**: for every positive integer
$m \ge 1$, the Kubert reduced set $Z_m$ indexes an explicit $\mathbb{Z}$-basis of the universal
ordinary distribution module $U_m$. -/
def kubertLangUniversalBasis (m : ℕ) [NeZero m] :
    Module.Basis (kubertLangReducedSet m) ℤ (kubertLangUniversalModule m) := by
  classical
  refine Module.Basis.mk
    (v := fun x : kubertLangReducedSet m ↦ kubertLangUniversalGen m x.1) ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro g hg
    let M : Matrix (DirichletCharacter ℂ m) (kubertLangReducedSet m) ℂ :=
      fun χ x ↦ kubertLangCharDistrib χ x.1
    have hMT_inj : Function.Injective M.transpose.mulVec := by
      change Function.Injective M.transpose.mulVecLin
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc; rw [LinearMap.mem_ker] at hc
      let fC : ZMod m → ℂ :=
        fun y ↦ ∑ χ : DirichletCharacter ℂ m, c χ * kubertLangCharDistrib χ y
      have hfC : kubertLangIsLevelDistrib m fC := by
        intro d hd hd0 b
        dsimp only [fC]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        rw [← Finset.mul_sum, kubertLang_charDistrib_isLevelDistrib χ d hd hd0 b]
      let φ : kubertLangUniversalModule m →+ ℂ :=
        (kubertLangUniversalLiftEquiv m).symm ⟨fC, hfC⟩
      have hφ_zero : φ = 0 := by
        have hker : ⊤ ≤ LinearMap.ker φ.toIntLinearMap := by
          rw [← kubertLang_span_reducedSet_eq_top m, Submodule.span_le]
          rintro _ ⟨x, hx, rfl⟩
          have hx' := congrFun hc ⟨x, hx⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap,
            kubertLang_universalLift_gen]
          change (∑ χ : DirichletCharacter ℂ m, kubertLangCharDistrib χ x * c χ) = 0 at hx'
          dsimp only [fC]
          simpa only [mul_comm] using hx'
        ext u; exact hker Submodule.mem_top
      have hsum_all :
          ∑ χ : DirichletCharacter ℂ m, c χ • kubertLangCharDistrib χ = 0 := by
        funext y
        have hy := DFunLike.congr_fun hφ_zero (kubertLangUniversalGen m y)
        rw [kubertLang_universalLift_gen, AddMonoidHom.zero_apply] at hy
        simpa only [fC, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hy
      exact funext (Fintype.linearIndependent_iff.mp (kubertLang_linearIndependent_charDistrib m)
        c hsum_all)
    have hcard_eq : Fintype.card (DirichletCharacter ℂ m) =
        Fintype.card (kubertLangReducedSet m) := by
      rw [← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m,
        Fintype.card_coe, kubertLang_card_reducedSet m]
    let eIdx : DirichletCharacter ℂ m ≃ kubertLangReducedSet m :=
      Fintype.equivOfCardEq hcard_eq
    let Msq : Matrix (kubertLangReducedSet m) (kubertLangReducedSet m) ℂ :=
      Matrix.submatrix M eIdx.symm id
    have hMsqT_inj : Function.Injective Msq.transpose.mulVec := fun u v huv ↦ by
      have heq : M.transpose.mulVec (u ∘ eIdx) = M.transpose.mulVec (v ∘ eIdx) := by
        funext x; have hx := congrFun huv x
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Msq, Matrix.submatrix_apply,
          id_eq, Function.comp_apply] at hx ⊢
        rw [← Equiv.sum_comp eIdx.symm (fun χ ↦ M χ x * u (eIdx χ)),
          ← Equiv.sum_comp eIdx.symm (fun χ ↦ M χ x * v (eIdx χ))]
        simpa only [Equiv.apply_symm_apply] using hx
      funext y
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        congrFun (hMT_inj heq) (eIdx.symm y)
    have hdet_ne : Msq.det ≠ 0 := by
      have hbi : Function.Bijective Msq.transpose.mulVecLin :=
        ⟨hMsqT_inj, LinearMap.injective_iff_surjective.mp hMsqT_inj⟩
      let eLin := LinearEquiv.ofBijective Msq.transpose.mulVecLin hbi
      let B : Matrix (kubertLangReducedSet m) (kubertLangReducedSet m) ℂ :=
        LinearMap.toMatrix' eLin.symm.toLinearMap
      have hmul1 : Msq.transpose * B = 1 := Matrix.toLin'.injective (by
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        change Msq.transpose.mulVecLin.comp (Matrix.toLin' (LinearMap.toMatrix' _)) = LinearMap.id
        rw [Matrix.toLin'_toMatrix']
        exact LinearMap.ext fun v ↦ eLin.apply_symm_apply v)
      rw [← Matrix.det_transpose]
      exact Matrix.det_ne_zero_of_right_inverse hmul1
    have hMg0 : Msq.mulVec (fun x ↦ (g x : ℂ)) = 0 := by
      funext y
      change (∑ x, M (eIdx.symm y) x * (g x : ℂ)) = 0
      have hlift := congrArg ((kubertLangUniversalLiftEquiv m).symm
        ⟨kubertLangCharDistrib (eIdx.symm y),
          kubertLang_charDistrib_isLevelDistrib (eIdx.symm y)⟩) hg
      rw [map_sum, map_zero] at hlift
      simp only [map_zsmul, kubertLang_universalLift_gen, zsmul_eq_mul] at hlift
      simpa only [M, mul_comm] using hlift
    have hgC0 : (fun x ↦ (g x : ℂ)) = 0 := by
      have hinv := congrArg Msq⁻¹.mulVec hMg0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Msq (isUnit_iff_ne_zero.mpr hdet_ne),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      exact hinv
    intro x
    exact Int.cast_eq_zero.mp (congrFun hgC0 x)
  · have hrange : Set.range (fun x : kubertLangReducedSet m ↦ kubertLangUniversalGen m x.1) =
        kubertLangUniversalGen m '' (kubertLangReducedSet m : Set (ZMod m)) := by ext u; simp
    rw [hrange, kubertLang_span_reducedSet_eq_top m]

/-- **Sinnott–Kubert–Lang Free-Module Theorem**: for every positive integer $m \ge 1$, the
universal ordinary distribution module $U_m$ is a free $\mathbb{Z}$-module. -/
theorem kubertLang_free_universalModule (m : ℕ) [NeZero m] :
    Module.Free ℤ (kubertLangUniversalModule m) :=
  Module.Free.of_basis (kubertLangUniversalBasis m)

/-- **Sinnott–Kubert–Lang Exact Rank Theorem**: for every positive integer $m \ge 1$, the
universal ordinary distribution module $U_m$ has exact $\mathbb{Z}$-rank $\varphi(m)$. -/
theorem kubertLang_finrank_universalModule (m : ℕ) [NeZero m] :
    Module.finrank ℤ (kubertLangUniversalModule m) = m.totient := by
  rw [Module.finrank_eq_card_basis (kubertLangUniversalBasis m), Fintype.card_coe,
    kubertLang_card_reducedSet m]

/-- **Punctured Splitting and Exact Rank Theorem**: for every $m \ge 1$, $U_m$ splits over
$\mathbb{Z}$ as $\mathbb{Z} \times U_m^\circ$, and $U_m^\circ = U_m / \mathbb{Z}[0]$ is a free
$\mathbb{Z}$-module of exact rank $\varphi(m) - 1$. -/
theorem kubertLang_puncturedUniversalModule_free_and_finrank (m : ℕ) [NeZero m] :
    Nonempty
        (kubertLangUniversalModule m ≃ₗ[ℤ] ℤ × kubertLangPuncturedUniversalModule m) ∧
      Module.Free ℤ (kubertLangPuncturedUniversalModule m) ∧
      Module.finrank ℤ (kubertLangPuncturedUniversalModule m) = m.totient - 1 := by
  classical
  let bU := kubertLangUniversalBasis m
  let idx0 : kubertLangReducedSet m := ⟨0, kubertLang_zero_mem_reducedSet m⟩
  let δ : kubertLangUniversalModule m →ₗ[ℤ] ℤ := bU.coord idx0
  have hδ0 : δ (kubertLangUniversalGen m 0) = 1 := by
    have h1 : bU idx0 = kubertLangUniversalGen m 0 := by simp [bU, kubertLangUniversalBasis, idx0]
    rw [← h1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  let S₀ : Submodule ℤ (kubertLangUniversalModule m) :=
    Submodule.span ℤ {kubertLangUniversalGen m 0}
  let qMap :
      kubertLangUniversalModule m →ₗ[ℤ] ℤ × kubertLangPuncturedUniversalModule m :=
    LinearMap.prod δ (Submodule.mkQ S₀)
  let rMap :
      ℤ × kubertLangPuncturedUniversalModule m →ₗ[ℤ] kubertLangUniversalModule m :=
    LinearMap.coprod (LinearMap.toSpanSingleton ℤ _ (kubertLangUniversalGen m 0))
      (Submodule.liftQ S₀
        (LinearMap.id - (LinearMap.toSpanSingleton ℤ _ (kubertLangUniversalGen m 0)).comp δ) (by
          dsimp only [S₀]
          rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
            LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hδ0,
            LinearMap.toSpanSingleton_apply, one_smul, sub_self]))
  have hmk0 : Submodule.mkQ S₀ (kubertLangUniversalGen m 0) = 0 :=
    (Submodule.Quotient.mk_eq_zero S₀).mpr (Submodule.subset_span (Set.mem_singleton _))
  have hqr : qMap.comp rMap = LinearMap.id := by
    refine LinearMap.ext fun p ↦ ?_
    rcases p with ⟨a, q⟩
    refine Submodule.Quotient.induction_on _ q fun u ↦ ?_
    apply Prod.ext
    · change
        δ (a • kubertLangUniversalGen m 0 + (u - δ u • kubertLangUniversalGen m 0)) = a
      rw [map_add, map_sub, map_smul, map_smul, hδ0, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      ring
    · change Submodule.mkQ S₀
        (a • kubertLangUniversalGen m 0 + (u - δ u • kubertLangUniversalGen m 0)) =
        Submodule.mkQ S₀ u
      rw [map_add, map_sub, map_smul, map_smul, hmk0, smul_zero, smul_zero, zero_add, sub_zero]
  let eSplit :
      kubertLangUniversalModule m ≃ₗ[ℤ] ℤ × kubertLangPuncturedUniversalModule m :=
    LinearEquiv.ofLinearMap qMap rMap hqr (LinearMap.ext fun u ↦ by
      change δ u • kubertLangUniversalGen m 0 + (u - δ u • kubertLangUniversalGen m 0) = u
      abel)
  let Z₀ : Finset (ZMod m) := (kubertLangReducedSet m).erase 0
  let v₀ : Z₀ → kubertLangPuncturedUniversalModule m :=
    fun x ↦ Submodule.Quotient.mk (kubertLangUniversalGen m x.1)
  have hv₀_li : LinearIndependent ℤ v₀ := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hmem : (∑ x : Z₀, g x • kubertLangUniversalGen m x.1) ∈ S₀ := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change (Submodule.mkQ S₀) _ = 0
      rw [map_sum]
      simpa only [v₀, Submodule.mkQ_apply, Submodule.Quotient.mk_smul] using hg
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    let g' : kubertLangReducedSet m → ℤ := fun y ↦
      if hy : y.1 = 0 then -c else g ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩
    have hsum' : ∑ y : kubertLangReducedSet m, g' y • bU y = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
      have hfirst : g' idx0 • bU idx0 = (-c) • kubertLangUniversalGen m 0 := by
        simp [g', bU, kubertLangUniversalBasis, idx0]
      have hrest : ∑ y ∈ Finset.univ.erase idx0, g' y • bU y =
          ∑ x : Z₀, g x • kubertLangUniversalGen m x.1 := by
        rw [← Finset.sum_attach (Finset.univ.erase idx0)]
        refine Finset.sum_nbij
          (fun y : ↥(Finset.univ.erase idx0) ↦
            (⟨y.1.1, Finset.mem_erase.mpr ⟨fun h0 ↦
              (Finset.mem_erase.mp y.2).1 (Subtype.ext h0), y.1.2⟩⟩ : Z₀))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun y₁ _ y₂ _ h ↦ by
            have hv : (y₁.1.1 : ZMod m) = y₂.1.1 := congrArg (fun a : Z₀ ↦ a.1) h
            exact Subtype.ext (Subtype.ext hv))
          (fun x _ ↦ ⟨⟨⟨x.1, (Finset.mem_erase.mp x.2).2⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h),
              Finset.mem_univ _⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
          (fun y _ ↦ by
            have hne : y.1.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp y.2).1 (Subtype.ext h0)
            simp only [g', bU, kubertLangUniversalBasis, hne, ↓reduceDIte,
              Module.Basis.mk_apply])
      rw [hfirst, hrest, ← hc, neg_smul, neg_add_cancel]
    have hg'0 := Fintype.linearIndependent_iff.mp bU.linearIndependent g' hsum'
    intro x; have hne := (Finset.mem_erase.mp x.2).1
    simpa only [g', hne, ↓reduceDIte] using hg'0 ⟨x.1, (Finset.mem_erase.mp x.2).2⟩
  have hv₀_span : ⊤ ≤ Submodule.span ℤ (Set.range v₀) := fun q _ ↦ by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hu : u ∈ Submodule.span ℤ (Set.range bU) := by rw [bU.span_eq]; exact Submodule.mem_top
    have himg : Submodule.mkQ S₀ u ∈ Submodule.span ℤ (Submodule.mkQ S₀ '' Set.range bU) :=
      Submodule.apply_mem_span_image_of_mem_span (Submodule.mkQ S₀) hu
    refine (Submodule.span_le.mpr ?_) himg
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    by_cases hy0 : y.1 = 0
    · rw [show Submodule.mkQ S₀ (bU y) = 0 by
        simp only [bU, kubertLangUniversalBasis, Module.Basis.mk_apply, hy0]
        exact hmk0]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨y.1, Finset.mem_erase.mpr ⟨hy0, y.2⟩⟩, by
        simp [v₀, bU, kubertLangUniversalBasis]⟩
  let bP := Module.Basis.mk hv₀_li hv₀_span
  refine ⟨⟨eSplit⟩, Module.Free.of_basis bP, ?_⟩
  rw [Module.finrank_eq_card_basis bP, Fintype.card_coe,
    Finset.card_erase_of_mem (kubertLang_zero_mem_reducedSet m), kubertLang_card_reducedSet m]

end SinnottKubertLang

/-! ### 2. Canonical Realization of Bernoulli Distributions $\widetilde{B}_k(\{x\})$ -/

section BernoulliDistributions

/-- Canonical descent of the midpoint-regularized periodic Bernoulli function $\widetilde{B}_k$
to $\mathbb{Q}/\mathbb{Z}$ (`kubertLangQZ → ℚ`). -/
def kubertLangBernoulliQZ (k : ℕ) : kubertLangQZ → ℚ :=
  Quotient.lift (Rat.periodicBernoulli k) fun x y hxy ↦ by
    obtain ⟨z, hz⟩ := (kubertLang_toQZ_eq_iff x y).mp (Quotient.sound hxy)
    rw [show y = x + (z : ℚ) by linarith, Rat.periodicBernoulli_add_intCast]

/-- Evaluation of `kubertLangBernoulliQZ` on `kubertLangToQZ x` recovers
`Rat.periodicBernoulli k x`. -/
@[simp]
theorem kubertLang_bernoulliQZ_toQZ (k : ℕ) (x : ℚ) :
    kubertLangBernoulliQZ k (kubertLangToQZ x) = Rat.periodicBernoulli k x := by
  unfold kubertLangBernoulliQZ; rfl

/-- Parity law of the Bernoulli distribution on $\mathbb{Q}/\mathbb{Z}$:
$\widetilde{B}_k(-x) = (-1)^k \widetilde{B}_k(x)$. -/
theorem kubertLang_bernoulliQZ_neg (k : ℕ) (x : kubertLangQZ) :
    kubertLangBernoulliQZ k (-x) = (-1) ^ k * kubertLangBernoulliQZ k x :=
  QuotientAddGroup.induction_on x (Rat.periodicBernoulli_neg k)

/-- **Kubert–Lang Bernoulli Distribution Theorem**: for every weight $k \ge 1$, the periodic
Bernoulli function $\widetilde{B}_k : \mathbb{Q}/\mathbb{Z} \to \mathbb{Q}$ is an exact
weight-$(k - 1)$ Kubert–Lang distribution. -/
theorem kubertLang_bernoulliQZ_isWeightDistrib {k : ℕ} (hk : 1 ≤ k) :
    kubertLangIsWeightDistrib (k - 1) (kubertLangBernoulliQZ k) := by
  intro n hn x
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hraabe := Rat.periodicBernoulli_raabe k n hn (x / (n : ℚ))
  rw [mul_div_cancel₀ x hn0] at hraabe
  have hterm : ∀ j ∈ Finset.range n,
      kubertLangBernoulliQZ k (kubertLangToQZ ((x + (j : ℚ)) / (n : ℚ))) =
        Rat.periodicBernoulli k (x / (n : ℚ) + (j : ℚ) / (n : ℚ)) := fun j _ ↦ by
    rw [kubertLang_bernoulliQZ_toQZ, add_div]
  rw [Finset.sum_congr rfl hterm, hraabe, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc]
  have hexp : (n : ℚ) ^ (k - 1) * (n : ℚ) ^ (1 - (k : ℤ)) = 1 := by
    rw [← zpow_natCast (n : ℚ) (k - 1), ← zpow_add₀ hn0,
      show ((k - 1 : ℕ) : ℤ) + (1 - (k : ℤ)) = 0 by omega, zpow_zero]
  rw [hexp, one_mul, kubertLang_bernoulliQZ_toQZ]

/-- **Canonical ordinary Bernoulli distribution ($k = 1$)**: $\widetilde{B}_1(\{x\})$ is an exact
odd ordinary distribution on $\mathbb{Q}/\mathbb{Z}$. -/
theorem kubertLang_bernoulliOne_isOrdinaryDistrib :
    kubertLangIsOrdinaryDistrib (kubertLangBernoulliQZ 1) := by
  rw [← kubertLang_isWeightDistrib_zero_iff]
  exact kubertLang_bernoulliQZ_isWeightDistrib (k := 1) le_rfl

/-- Canonical level-$m$ Bernoulli homomorphism $U_m \to^+ \mathbb{Q}$ realizing
$[a] \mapsto \widetilde{B}_1(a / m)$. -/
def kubertLangBernoulliOneHom (m : ℕ) [NeZero m] : kubertLangUniversalModule m →+ ℚ :=
  (kubertLangUniversalLiftEquiv m).symm
    ⟨kubertLangLevelOfQZ m (kubertLangBernoulliQZ 1),
      kubertLang_isLevelDistrib_levelOfQZ kubertLang_bernoulliOne_isOrdinaryDistrib⟩

/-- Evaluation of the universal Bernoulli homomorphism on generators $[a] \in U_m$. -/
theorem kubertLang_bernoulliOneHom_gen (m : ℕ) [NeZero m] (a : ZMod m) :
    kubertLangBernoulliOneHom m (kubertLangUniversalGen m a) =
      Rat.periodicBernoulli 1 ((a.val : ℚ) / (m : ℚ)) :=
  kubertLang_universalLift_gen _ a

/-- The universal Bernoulli homomorphism vanishes on $[0] \in U_m$ (hence descends to
$U_m^\circ$). -/
theorem kubertLang_bernoulliOneHom_zero (m : ℕ) [NeZero m] :
    kubertLangBernoulliOneHom m (kubertLangUniversalGen m 0) = 0 := by
  rw [kubertLang_bernoulliOneHom_gen, ZMod.val_zero, Nat.cast_zero, zero_div]
  exact Rat.periodicBernoulli_zero_of_odd odd_one

end BernoulliDistributions

/-! ### 3. Circular / Cyclotomic Unit Distributions and Prime-Power Norm Compatibility -/

section CircularUnits

/-- In a field $K$ with a primitive $m$-th root of unity $\zeta$, $1 - \zeta^a \neq 0$ for every
nonzero $a \in \mathbb{Z}/m\mathbb{Z}$. -/
theorem kubertLang_one_sub_pow_ne_zero {K : Type*} [Field K] {m : ℕ} [NeZero m]
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) {a : ZMod m} (ha : a ≠ 0) :
    1 - ζ ^ a.val ≠ 0 := fun h0 ↦
  ha (by
    have hval0 : a.val = 0 :=
      Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one a.val (sub_eq_zero.mp h0).symm) a.val_lt
    rw [← ZMod.natCast_zmod_val a, hval0, Nat.cast_zero])

/-- The circular unit map $(\mathbb{Z}/m\mathbb{Z}) \setminus \{0\} \to \mathrm{Additive}(K^\times)$
sending $a \mapsto 1 - \zeta^a$. -/
def kubertLangCircularUnitMap {K : Type*} [Field K] {m : ℕ} [NeZero m]
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) (a : {x : ZMod m // x ≠ 0}) : Additive Kˣ :=
  Additive.ofMul (Units.mk0 (1 - ζ ^ a.1.val) (kubertLang_one_sub_pow_ne_zero hζ a.2))

/-- **Circular Unit Kubert–Lang Distribution Theorem**: for any primitive $m$-th root of unity
$\zeta$ in a field $K$, $a \mapsto 1 - \zeta^a \in \mathrm{Additive}(K^\times)$ is an exact
punctured level-$m$ ordinary distribution. -/
theorem kubertLang_circularUnitMap_isPuncturedDistrib {K : Type*} [Field K] {m : ℕ} [NeZero m]
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    kubertLangIsPuncturedLevelDistrib m (kubertLangCircularUnitMap hζ) := by
  intro d hd hd0 b hb
  have hmd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hd) hd0
  have hζ' : IsPrimitiveRoot ζ (d * (m / d)) := by rwa [Nat.mul_div_cancel' hd]
  let T : CircularDistributionTower K := ⟨m / d, d, ζ, ζ ^ d⟩
  have hT : IsCompatibleRootTower T := ⟨hmd_pos, hd0, hζ', rfl⟩
  have hprod := bass_sinnott_circular_distribution hT b.val
  have hpow_mod : ∀ n : ℕ, ζ ^ (n % m) = ζ ^ n := fun n ↦ by
    conv_rhs => rw [← Nat.mod_add_div n m, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  apply Additive.toMul.injective; apply Units.ext
  rw [toMul_sum, show ((∏ k ∈ Finset.range d, _ : Kˣ) : K) =
      ∏ k ∈ Finset.range d, ((_ : Kˣ) : K) from map_prod (Units.coeHom K) _ _]
  have hterm : ∀ k ∈ Finset.range d,
      ((Additive.toMul (kubertLangCircularUnitMap hζ
        ⟨b + ((k * (m / d) : ℕ) : ZMod m), kubertLang_fiber_ne_zero hd hb k⟩) : Kˣ) : K) =
        circularNumber ζ (b.val + (m / d) * k) := fun k _ ↦ by
    change 1 - ζ ^ (b + ((k * (m / d) : ℕ) : ZMod m)).val = 1 - ζ ^ (b.val + (m / d) * k)
    have hval : (b + ((k * (m / d) : ℕ) : ZMod m)).val = (b.val + k * (m / d)) % m := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    rw [hval, hpow_mod, mul_comm k (m / d)]
  rw [Finset.prod_congr rfl hterm, hprod]
  change 1 - (ζ ^ d) ^ b.val = 1 - ζ ^ ((d : ZMod m) * b).val
  have hval_db : ((d : ZMod m) * b).val = (d * b.val) % m := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  rw [hval_db, hpow_mod, ← pow_mul]

/-- The smoothed circular unit map $(\mathbb{Z}/m\mathbb{Z}) \setminus \{0\} \to
\mathrm{Additive}(K^\times)$ sending $a \mapsto \frac{1 - \zeta^{ac}}{1 - \zeta^a}$ for
$\gcd(c, m) = 1$. -/
def kubertLangSmoothedCircularMap {K : Type*} [Field K] {m c : ℕ} [NeZero m]
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) (hc : c.Coprime m) (a : {x : ZMod m // x ≠ 0}) :
    Additive Kˣ :=
  Additive.ofMul (Units.mk0 ((1 - ζ ^ ((c : ZMod m) * a.1).val) / (1 - ζ ^ a.1.val))
    (div_ne_zero (kubertLang_one_sub_pow_ne_zero hζ (fun h0 ↦
      a.2 (((ZMod.isUnit_iff_coprime c m).mpr hc).mul_right_eq_zero.mp h0)))
      (kubertLang_one_sub_pow_ne_zero hζ a.2)))

/-- **Smoothed Cyclotomic Unit Universal Factorization Theorem**: for $\gcd(c, m) = 1$, the
smoothed circular unit map $a \mapsto \frac{1 - \zeta^{ac}}{1 - \zeta^a}$ is a punctured ordinary
distribution satisfying zero-fiber cancellation, hence factors canonically through a homomorphism
$U_m^\circ \to^+ \mathrm{Additive}(K^\times)$. -/
theorem kubertLang_smoothedCircularMap_factors_through_punctured {K : Type*} [Field K]
    {m c : ℕ} [NeZero m] {ζ : K} (hζ : IsPrimitiveRoot ζ m) (hc : c.Coprime m) :
    ∃ Φ : kubertLangPuncturedUniversalModule m →+ Additive Kˣ,
      ∀ a : {x : ZMod m // x ≠ 0},
        Φ (kubertLangPuncturedUniversalGen m a) = kubertLangSmoothedCircularMap hζ hc a := by
  have hc_unit : IsUnit (c : ZMod m) := (ZMod.isUnit_iff_coprime c m).mpr hc
  have hpow_mod : ∀ n : ℕ, ζ ^ (n % m) = ζ ^ n := fun n ↦ by
    conv_rhs => rw [← Nat.mod_add_div n m, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have hdist : kubertLangIsPuncturedLevelDistrib m (kubertLangSmoothedCircularMap hζ hc) := by
    intro d hd hd0 b hb
    have hcb : (d : ZMod m) * ((c : ZMod m) * b) ≠ 0 := fun h0 ↦
      hb (hc_unit.mul_right_eq_zero.mp (by rw [← mul_left_comm]; exact h0))
    have h1 := kubertLang_circularUnitMap_isPuncturedDistrib hζ d hd hd0 b hb
    have h2 := kubertLang_circularUnitMap_isPuncturedDistrib hζ d hd hd0 ((c : ZMod m) * b) hcb
    have h2' : ∑ k ∈ Finset.range d, kubertLangCircularUnitMap hζ
        ⟨(c : ZMod m) * (b + ((k * (m / d) : ℕ) : ZMod m)),
          fun h0 ↦ kubertLang_fiber_ne_zero hd hb k (hc_unit.mul_right_eq_zero.mp h0)⟩ =
        kubertLangCircularUnitMap hζ ⟨(c : ZMod m) * ((d : ZMod m) * b),
          fun h0 ↦ hb (hc_unit.mul_right_eq_zero.mp h0)⟩ := by
      have _ : NeZero d := ⟨hd0.ne'⟩
      let uc : (ZMod d)ˣ := ZMod.unitOfCoprime c (hc.coprime_dvd_right hd)
      have hsub : ∀ k ∈ Finset.range d,
          (c : ZMod m) * (b + ((k * (m / d) : ℕ) : ZMod m)) =
            (c : ZMod m) * b + ((((c * k) % d : ℕ) * (m / d) : ℕ) : ZMod m) := fun k _ ↦ by
        rw [mul_add]; congr 1; rw [← Nat.cast_mul, ← mul_assoc]
        conv_lhs =>
          rw [← Nat.mod_add_div (c * k) d, add_mul, mul_right_comm, Nat.mul_div_cancel' hd]
        simp [Nat.cast_add, Nat.cast_mul]
      have hcd : (c : ZMod m) * ((d : ZMod m) * b) = (d : ZMod m) * ((c : ZMod m) * b) := by ring
      rw [show kubertLangCircularUnitMap hζ ⟨(c : ZMod m) * ((d : ZMod m) * b),
            fun h0 ↦ hb (hc_unit.mul_right_eq_zero.mp h0)⟩ =
          kubertLangCircularUnitMap hζ ⟨(d : ZMod m) * ((c : ZMod m) * b), hcb⟩ from
        congrArg _ (Subtype.ext hcd), ← h2]
      have hbij : ∑ k ∈ Finset.range d, kubertLangCircularUnitMap hζ
          ⟨(c : ZMod m) * b + ((((c * k) % d : ℕ) * (m / d) : ℕ) : ZMod m),
            kubertLang_fiber_ne_zero hd hcb ((c * k) % d)⟩ =
          ∑ k ∈ Finset.range d, kubertLangCircularUnitMap hζ
            ⟨(c : ZMod m) * b + ((k * (m / d) : ℕ) : ZMod m),
              kubertLang_fiber_ne_zero hd hcb k⟩ :=
        Finset.sum_nbij' (fun k ↦ (c * k) % d)
          (fun k ↦ (((uc⁻¹ : (ZMod d)ˣ) : ZMod d) * (k : ZMod d)).val)
          (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hd0))
          (fun _ _ ↦ Finset.mem_range.mpr (ZMod.val_lt _))
          (fun k hk ↦ by
            rw [ZMod.natCast_mod, Nat.cast_mul,
              show (c : ZMod d) = (uc : ZMod d) from (ZMod.coe_unitOfCoprime _ _).symm,
              ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
              ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)])
          (fun k hk ↦ by
            have h1 : (((c : ZMod d) * (((uc⁻¹ : (ZMod d)ˣ) : ZMod d) * (k : ZMod d))).val) =
                (c * (((uc⁻¹ : (ZMod d)ˣ) : ZMod d) * (k : ZMod d)).val) % d := by
              rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
            rw [← h1, show (c : ZMod d) = (uc : ZMod d) from (ZMod.coe_unitOfCoprime _ _).symm,
              ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
              ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)])
          (fun _ _ ↦ rfl)
      rw [← hbij]
      exact Finset.sum_congr rfl fun k hk ↦ congrArg _ (Subtype.ext (hsub k hk))
    apply Additive.toMul.injective; apply Units.ext
    rw [toMul_sum, show ((∏ k ∈ Finset.range d, _ : Kˣ) : K) =
        ∏ k ∈ Finset.range d, ((_ : Kˣ) : K) from map_prod (Units.coeHom K) _ _]
    have h1' := congrArg (fun x : Additive Kˣ ↦ ((Additive.toMul x : Kˣ) : K)) h1
    have h2'' := congrArg (fun x : Additive Kˣ ↦ ((Additive.toMul x : Kˣ) : K)) h2'
    rw [toMul_sum, show ((∏ k ∈ Finset.range d, _ : Kˣ) : K) =
        ∏ k ∈ Finset.range d, ((_ : Kˣ) : K) from map_prod (Units.coeHom K) _ _] at h1' h2''
    have hprod_div :
        ∏ k ∈ Finset.range d, ((Additive.toMul (kubertLangSmoothedCircularMap hζ hc
          ⟨b + ((k * (m / d) : ℕ) : ZMod m), kubertLang_fiber_ne_zero hd hb k⟩) : Kˣ) : K) =
        (∏ k ∈ Finset.range d,
            (1 - ζ ^ ((c : ZMod m) * (b + ((k * (m / d) : ℕ) : ZMod m))).val)) /
          (∏ k ∈ Finset.range d, (1 - ζ ^ (b + ((k * (m / d) : ℕ) : ZMod m)).val)) := by
      rw [← Finset.prod_div_distrib]; rfl
    rw [hprod_div]
    change (∏ k ∈ Finset.range d, (1 - ζ ^ (b + ((k * (m / d) : ℕ) : ZMod m)).val)) =
      1 - ζ ^ ((d : ZMod m) * b).val at h1'
    change (∏ k ∈ Finset.range d,
        (1 - ζ ^ ((c : ZMod m) * (b + ((k * (m / d) : ℕ) : ZMod m))).val)) =
      1 - ζ ^ ((c : ZMod m) * ((d : ZMod m) * b)).val at h2''
    rw [h1', h2'']; rfl
  have hf0 : ∀ (d : ℕ) (hd : d ∣ m) (hd0 : 0 < d),
      ∑ k ∈ (Finset.Ico 1 d).attach,
        kubertLangSmoothedCircularMap hζ hc
          ⟨((k.1 * (m / d) : ℕ) : ZMod m), kubertLang_ico_mul_ne_zero hd hd0 k.2⟩ = 0 := by
    intro d hd hd0
    apply Additive.toMul.injective; apply Units.ext
    rw [toMul_sum, show ((∏ k ∈ (Finset.Ico 1 d).attach, _ : Kˣ) : K) =
        ∏ k ∈ (Finset.Ico 1 d).attach, ((_ : Kˣ) : K) from map_prod (Units.coeHom K) _ _,
      toMul_zero, Units.val_one]
    have hnum_eq_den :
        ∏ k ∈ (Finset.Ico 1 d).attach,
          (1 - ζ ^ ((c : ZMod m) * ((k.1 * (m / d) : ℕ) : ZMod m)).val) =
        ∏ k ∈ (Finset.Ico 1 d).attach,
          (1 - ζ ^ (((k.1 * (m / d) : ℕ) : ZMod m)).val) := by
      have hmd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hd) hd0
      have hη : IsPrimitiveRoot (ζ ^ (m / d)) d := by
        have h1 := hζ.pow_of_dvd hmd_pos.ne' (Nat.div_dvd_of_dvd hd)
        rwa [Nat.div_div_self hd (NeZero.ne m)] at h1
      have hprod1 : ∏ k ∈ (Finset.Ico 1 d).attach,
          (1 - ζ ^ (((k.1 * (m / d) : ℕ) : ZMod m)).val) = (d : K) := by
        rw [← prod_circularNumber_eq_natCast hd0 hη, ← Finset.prod_attach (Finset.Ico 1 d)]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hlt : k.1 * (m / d) < m :=
          (Nat.mul_lt_mul_of_pos_right (Finset.mem_Ico.mp k.2).2 hmd_pos).trans_eq
            (Nat.mul_div_cancel' hd)
        change 1 - ζ ^ (((k.1 * (m / d) : ℕ) : ZMod m)).val = 1 - (ζ ^ (m / d)) ^ k.1
        rw [ZMod.val_natCast_of_lt hlt, ← pow_mul, mul_comm (m / d) k.1]
      have hηc : IsPrimitiveRoot ((ζ ^ (m / d)) ^ c) d :=
        hη.pow_of_coprime c (hc.coprime_dvd_right hd)
      have hprod2 : ∏ k ∈ (Finset.Ico 1 d).attach,
          (1 - ζ ^ ((c : ZMod m) * ((k.1 * (m / d) : ℕ) : ZMod m)).val) = (d : K) := by
        rw [← prod_circularNumber_eq_natCast hd0 hηc, ← Finset.prod_attach (Finset.Ico 1 d)]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        change 1 - ζ ^ ((c : ZMod m) * ((k.1 * (m / d) : ℕ) : ZMod m)).val =
          1 - ((ζ ^ (m / d)) ^ c) ^ k.1
        rw [← Nat.cast_mul, ZMod.val_natCast, hpow_mod, ← pow_mul, ← pow_mul]
        congr 2; ring
      rw [hprod1, hprod2]
    have hden_ne : ∏ k ∈ (Finset.Ico 1 d).attach,
        (1 - ζ ^ (((k.1 * (m / d) : ℕ) : ZMod m)).val) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦
        kubertLang_one_sub_pow_ne_zero hζ (kubertLang_ico_mul_ne_zero hd hd0 k.2)
    have hsplit : ∏ k ∈ (Finset.Ico 1 d).attach,
        ((Additive.toMul (kubertLangSmoothedCircularMap hζ hc
          ⟨((k.1 * (m / d) : ℕ) : ZMod m),
            kubertLang_ico_mul_ne_zero hd hd0 k.2⟩) : Kˣ) : K) =
        (∏ k ∈ (Finset.Ico 1 d).attach,
          (1 - ζ ^ ((c : ZMod m) * ((k.1 * (m / d) : ℕ) : ZMod m)).val)) /
        (∏ k ∈ (Finset.Ico 1 d).attach,
          (1 - ζ ^ (((k.1 * (m / d) : ℕ) : ZMod m)).val)) := by
      rw [← Finset.prod_div_distrib]; rfl
    rw [hsplit, hnum_eq_den, div_self hden_ne]
  exact ⟨kubertLangPuncturedLift (kubertLangSmoothedCircularMap hζ hc) hdist hf0,
    fun a ↦ kubertLang_puncturedLift_gen _ hdist hf0 a⟩

/-- **Multi-Step Prime-Power Cyclotomic Tower Norm Compatibility**: across any compatible system
$\zeta_{k+1}^p = \zeta_k$ of primitive $(m p^k)$-th roots of unity in an integral domain $A$
($p$ prime, $m \ge 1$) and any $m_0 \le n$, both circular numbers and smoothed cyclotomic units
($\gcd(c, p) = 1$, $m p^{m_0} \nmid a$) satisfy exact multi-step distribution norm compatibility
from level $n$ down to level $m_0$. -/
theorem kubertLang_primePower_tower_norm_compat {A : Type*} [CommRing A] [IsDomain A]
    {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) {ζ : ℕ → A} (hpow : ∀ k, ζ (k + 1) ^ p = ζ k)
    (hprim : ∀ k, IsPrimitiveRoot (ζ k) (m * p ^ k)) {m₀ n : ℕ} (hmn : m₀ ≤ n)
    {a c : ℕ} (ha : ¬ (m * p ^ m₀ ∣ a)) (hc : c.Coprime p) :
    (∏ j ∈ Finset.range (p ^ (n - m₀)), circularNumber (ζ n) (a + (m * p ^ m₀) * j) =
      circularNumber (ζ m₀) a) ∧
    (∏ j ∈ Finset.range (p ^ (n - m₀)),
        smoothedCyclotomicFactor (ζ n) (a + (m * p ^ m₀) * j) c =
      smoothedCyclotomicFactor (ζ m₀) a c) := by
  have hpow_step : ∀ k : ℕ, ζ (m₀ + k) ^ (p ^ k) = ζ m₀ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_mul, ← add_assoc, hpow (m₀ + k), ih]
  have hpow_n : ζ n ^ (p ^ (n - m₀)) = ζ m₀ := by
    have h := hpow_step (n - m₀); rwa [Nat.add_sub_of_le hmn] at h
  have hprim_n : IsPrimitiveRoot (ζ n) (p ^ (n - m₀) * (m * p ^ m₀)) := by
    have hmul : p ^ (n - m₀) * (m * p ^ m₀) = m * p ^ n := by
      rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hmn]
    rw [hmul]; exact hprim n
  let T : CircularDistributionTower A := ⟨m * p ^ m₀, p ^ (n - m₀), ζ n, ζ m₀⟩
  have hT : IsCompatibleRootTower T :=
    ⟨Nat.mul_pos hm (pow_pos hp.pos m₀), pow_pos hp.pos _, hprim_n, hpow_n⟩
  exact ⟨bass_sinnott_circular_distribution hT a,
    smoothed_cyclotomic_tower_norm hT ha (hc.pow_right (n - m₀))⟩

end CircularUnits

/-! ### 4. Concrete Ground Instances and Sharpness Counterexamples -/

section GroundAndSharpness

/-- **Ground realization at composite levels $m = 6$ and $m = 12$**: verifies exact
$\mathbb{Z}$-ranks $\mathrm{rank}(U_6) = 2$, $\mathrm{rank}(U_6^\circ) = 1$,
$\mathrm{rank}(U_{12}) = 4$, $\mathrm{rank}(U_{12}^\circ) = 3$, and exact Bernoulli distribution
evaluations on $U_6$. -/
theorem kubertLang_ground_composite_six_twelve :
    Module.finrank ℤ (kubertLangUniversalModule 6) = 2 ∧
      Module.finrank ℤ (kubertLangPuncturedUniversalModule 6) = 1 ∧
      Module.finrank ℤ (kubertLangUniversalModule 12) = 4 ∧
      Module.finrank ℤ (kubertLangPuncturedUniversalModule 12) = 3 ∧
      kubertLangBernoulliOneHom 6 (kubertLangUniversalGen 6 1) = -1 / 3 ∧
      kubertLangBernoulliOneHom 6 (kubertLangUniversalGen 6 2) = -1 / 6 ∧
      kubertLangBernoulliOneHom 6 (kubertLangUniversalGen 6 3) = 0 ∧
      kubertLangBernoulliOneHom 6 (kubertLangUniversalGen 6 4) = 1 / 6 ∧
      kubertLangBernoulliOneHom 6 (kubertLangUniversalGen 6 5) = 1 / 3 := by
  have hr6 : Module.finrank ℤ (kubertLangUniversalModule 6) = 2 := by
    rw [kubertLang_finrank_universalModule 6]; decide
  have hrp6 : Module.finrank ℤ (kubertLangPuncturedUniversalModule 6) = 1 := by
    rw [(kubertLang_puncturedUniversalModule_free_and_finrank 6).2.2]; decide
  have hr12 : Module.finrank ℤ (kubertLangUniversalModule 12) = 4 := by
    rw [kubertLang_finrank_universalModule 12]; decide
  have hrp12 : Module.finrank ℤ (kubertLangPuncturedUniversalModule 12) = 3 := by
    rw [(kubertLang_puncturedUniversalModule_free_and_finrank 12).2.2]; decide
  have hB1 : ∀ (k : ℕ), 1 ≤ k → k < 6 →
      kubertLangBernoulliOneHom 6 (kubertLangUniversalGen 6 (k : ZMod 6)) =
        (k : ℚ) / 6 - 1 / 2 := fun k hk1 hk6 ↦ by
    have hfr : Int.fract ((k : ℚ) / 6) = (k : ℚ) / 6 :=
      Int.fract_eq_self.mpr ⟨by positivity, by
        rw [div_lt_one (by norm_num)]; exact_mod_cast hk6⟩
    have hne : Int.fract ((k : ℚ) / 6) ≠ 0 := by rw [hfr]; positivity
    rw [kubertLang_bernoulliOneHom_gen, ZMod.val_natCast_of_lt hk6, Nat.cast_ofNat,
      Rat.periodicBernoulli_of_fract_ne_zero 1 hne, hfr, Polynomial.bernoulli_one]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
  refine ⟨hr6, hrp6, hr12, hrp12, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_one] using (hB1 1 (by norm_num) (by norm_num)).trans (by norm_num)
  · simpa only [Nat.cast_ofNat] using (hB1 2 (by norm_num) (by norm_num)).trans (by norm_num)
  · simpa only [Nat.cast_ofNat] using (hB1 3 (by norm_num) (by norm_num)).trans (by norm_num)
  · simpa only [Nat.cast_ofNat] using (hB1 4 (by norm_num) (by norm_num)).trans (by norm_num)
  · simpa only [Nat.cast_ofNat] using (hB1 5 (by norm_num) (by norm_num)).trans (by norm_num)

/-- **Sharpness counterexample 1 ($\widetilde{B}_2$ fails weight-$0$ ordinary distribution)**:
$\widetilde{B}_2(\{x\})$ is a weight-$1$ distribution and strictly fails the weight-$0$ ordinary
distribution law at $n = 2, x = 0$. -/
theorem kubertLang_sharpness_bernoulliTwo_not_ordinary :
    kubertLangIsWeightDistrib 1 (kubertLangBernoulliQZ 2) ∧
      ¬ kubertLangIsOrdinaryDistrib (kubertLangBernoulliQZ 2) := by
  refine ⟨kubertLang_bernoulliQZ_isWeightDistrib (k := 2) (by norm_num), fun hord ↦ ?_⟩
  have h2 := hord 2 (by norm_num) 0
  have hw := kubertLang_bernoulliQZ_isWeightDistrib (k := 2) (by norm_num) 2 (by norm_num) 0
  rw [pow_one, two_nsmul, h2] at hw
  have hB2_0 : kubertLangBernoulliQZ 2 (kubertLangToQZ 0) = 1 / 6 := by
    rw [kubertLang_bernoulliQZ_toQZ, Rat.periodicBernoulli_eval_zero]
    norm_num [bernoulli_eq_bernoulli'_of_ne_one]
  rw [hB2_0] at hw; norm_num at hw

/-- **Sharpness counterexample 2 (puncturing at $a = 0$ is essential for circular units)**:
for any primitive $p$-th root of unity $\zeta$ in a field $K$, $1 - \zeta^0 = 0$ is not a unit,
and $\mathrm{rank}(U_p^\circ) + 1 = \mathrm{rank}(U_p)$. -/
theorem kubertLang_sharpness_puncture_essential {K : Type*} [Field K] {p : ℕ} (hp : p.Prime)
    {ζ : K} (_ : IsPrimitiveRoot ζ p) :
    have _ : NeZero p := ⟨hp.ne_zero⟩
    ¬ IsUnit (1 - ζ ^ (0 : ZMod p).val) ∧
      Module.finrank ℤ (kubertLangPuncturedUniversalModule p) + 1 =
        Module.finrank ℤ (kubertLangUniversalModule p) := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨by simp, ?_⟩
  rw [(kubertLang_puncturedUniversalModule_free_and_finrank p).2.2,
    kubertLang_finrank_universalModule p, Nat.totient_prime hp]
  have := hp.two_le; omega

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
