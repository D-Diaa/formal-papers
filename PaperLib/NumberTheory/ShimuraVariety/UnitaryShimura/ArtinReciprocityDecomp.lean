/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ArtinCosetSum

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserPsiBound
import PaperLib.NumberTheory.Sieve.BrunTitchmarshBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.FiniteAbelian.Duality
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.CyclotomicLevel
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.ConductorDiscriminant
import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.UpperNumbering
import TauCeti.NumberTheory.NumberField.Discriminant.Relative
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Artin Reciprocity Character-Coset Jet Decomposition on Abelian CM Extensions

Proves `IsArtinJetDecomposition` (`isArtinJetDecomposition_of_artinLift`) for `jetAvg -
  krLayerCakeSum` across
subgroups `H_sub ≤ cmInflatedSubgroup ιK` of finite-place unramified abelian CM extensions `E / ℚ`
realizing `IsArtinFrobeniusLift` (J. Neukirch, *Algebraic Number Theory*, 1999, Ch. VI,
§§5–7, and P. Colmez, *Ann. of Math.* (2) **138** (1993), §2, `\label{sec:p1b-arjd-main}`).
-/

public section

open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open Finset IsDedekindDomain NumberField
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KroneckerConductor
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ImaginaryCmDescent
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalSplitWhittaker
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuasiCanonicalModuli
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LayerCakeSum
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ArtinCosetSum
open scoped AdicCompletionExtension BigOperators IsMulCommutative NumberField Pointwise Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ArtinReciprocityDecomp

private lemma two_div_mul_scale (x h d_desc d s : ℝ) (hh : h ≠ 0) (hd : d_desc ≠ 0)
    (hmul : d = d_desc * h) :
    2 * (x / h) * s = (2 * x / d) * (d_desc * s) := by
  subst hmul
  field_simp [hh, hd]

private lemma wsum_quarter_div_scale (y d_desc : ℝ) (hd : d_desc ≠ 0) :
    2 * (d_desc / 8 * (2 * y / d_desc)) = 1 / 2 * y := by
  field_simp [hd]
  ring

private noncomputable def jetSliceErrBound (K_ord X₀ Y_cut : ℕ) (w_max : ℝ) (k : ℕ) : ℝ :=
  (2 * w_max * ∑ p ∈ K_ord.primesLE, ∑ i ∈ Icc 2 K_ord,
    if p ^ i ≤ K_ord / k then Real.log (p : ℝ) else 0) +
  (2 * w_max * ∑ p ∈ X₀.primesLE, if p ≤ K_ord / k then Real.log (p : ℝ) else 0) +
  (if X₀ < K_ord / k ∧ K_ord / k < Y_cut then (1 / 2 : ℝ) * ((K_ord / k : ℕ) : ℝ) else 0)

private lemma jetSliceErrBound_nonneg {K_ord X₀ Y_cut : ℕ} {w_max : ℝ} (hw : 0 ≤ w_max) (k : ℕ) :
    0 ≤ jetSliceErrBound K_ord X₀ Y_cut w_max k :=
  add_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hw)
    (sum_nonneg fun p _ ↦ sum_nonneg fun _ _ ↦ ite_log_nat_nonneg _ p))
    (mul_nonneg (mul_nonneg zero_le_two hw)
      (sum_nonneg fun p _ ↦ ite_log_nat_nonneg _ p)))
    (by split_ifs
        · exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
        · exact le_rfl)

private theorem sum_jetSliceErrBound_le (K_ord X₀ Y_cut : ℕ) (w_max : ℝ)
    (hw_max_nn : 0 ≤ w_max) (hX9 : 9 ≤ X₀) (hXY : X₀ ≤ Y_cut) :
    ∑ k ∈ Icc 1 K_ord, jetSliceErrBound K_ord X₀ Y_cut w_max k ≤
      (K_ord : ℝ) * (8 * w_max + 2 * w_max * (Real.log (X₀ : ℝ) + 7) +
        (1 / 2) * (1 + Real.log ((Y_cut : ℝ) / (X₀ : ℝ)))) := by
  have hpart1 : (∑ k ∈ Icc 1 K_ord, 2 * w_max * ∑ p ∈ K_ord.primesLE, ∑ i ∈ Icc 2 K_ord,
      if p ^ i ≤ K_ord / k then Real.log (p : ℝ) else 0) ≤ (K_ord : ℝ) * (8 * w_max) := by
    rw [← mul_sum, sum_comm]
    have hin : (∑ p ∈ K_ord.primesLE, ∑ k ∈ Icc 1 K_ord, ∑ i ∈ Icc 2 K_ord,
        if p ^ i ≤ K_ord / k then Real.log (p : ℝ) else 0) ≤ (K_ord : ℝ) * 4 :=
      (sum_congr rfl fun _ _ ↦ sum_comm).trans_le (((sum_le_sum fun p hp ↦ sum_le_sum fun i _ ↦
        (sum_Icc_ite_div_le (M := K_ord) (pow_pos (Nat.prime_of_mem_primesLE hp).pos i)
          (log_nat_nonneg p)).trans_eq
            (by push_cast; ring : (K_ord : ℝ) * (Real.log (p : ℝ) / ((p ^ i : ℕ) : ℝ)) =
              (K_ord : ℝ) * ((1 / (p : ℝ)) ^ i * Real.log (p : ℝ)))).trans_eq
        (by simp_rw [← mul_sum])).trans (mul_le_mul_of_nonneg_left
          (sum_log_div_prime_pow_ge_two_le K_ord) (Nat.cast_nonneg _)))
    nlinarith only [hin, hw_max_nn]
  have hmert : ∑ p ∈ X₀.primesLE, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (X₀ : ℝ) + 7 := by
    have h1 := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le (x := (X₀ : ℝ))
      (by exact_mod_cast (le_trans (by norm_num : 2 ≤ 9) hX9)))).2
    rwa [Nat.floor_natCast, sub_le_iff_le_add'] at h1
  have hpart2 : (∑ k ∈ Icc 1 K_ord, 2 * w_max * ∑ p ∈ X₀.primesLE,
      if p ≤ K_ord / k then Real.log (p : ℝ) else 0) ≤
      (K_ord : ℝ) * (2 * w_max * (Real.log (X₀ : ℝ) + 7)) := by
    rw [← mul_sum, sum_comm]
    have hin := ((sum_le_sum fun p hp ↦ sum_Icc_ite_div_le (M := K_ord)
      (Nat.prime_of_mem_primesLE hp).pos (log_nat_nonneg p)).trans_eq (mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left hmert (Nat.cast_nonneg K_ord))
    nlinarith only [hin, hw_max_nn]
  have hpart3 : (∑ k ∈ Icc 1 K_ord,
      if X₀ < K_ord / k ∧ K_ord / k < Y_cut then (1 / 2 : ℝ) * ((K_ord / k : ℕ) : ℝ) else 0) ≤
      (K_ord : ℝ) * ((1 / 2) * (1 + Real.log ((Y_cut : ℝ) / (X₀ : ℝ)))) := by
    rw [← sum_filter, ← mul_sum]
    linarith [harmonic_slice_sum_le (K_ord := K_ord) (le_trans (by norm_num : 1 ≤ 9) hX9) hXY]
  dsimp only [jetSliceErrBound]
  rw [sum_add_distrib, sum_add_distrib]
  linarith only [hpart1, hpart2, hpart3]

private theorem coprime_jetAvg_diff_le_slice_abs.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] [DecidableEq (E ≃ₐ[ℚ] E)]
    (hdiscr_neg : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    {cond : ℕ} (hcond_dvd_E : cond ∣ (NumberField.discr E).natAbs)
    {artinRep : (ZMod cond)ˣ → (E ≃ₐ[ℚ] E)}
    (hmul : ∀ u v : (ZMod cond)ˣ, artinRep (u * v) * (artinRep u * artinRep v)⁻¹ ∈ H_sub)
    (hfrob_pull : ∀ {q : ℕ} (_hq : q.Prime) (hc : Nat.Coprime q cond) (σ : E ≃ₐ[ℚ] E),
      isPrimePowFrobeniusCoset E q 1 σ → artinRep (ZMod.unitOfCoprime q hc) * σ⁻¹ ∈ H_sub)
    {g_rep : ℕ → ℕ → (E ≃ₐ[ℚ] E)}
    (hg_rep : ∀ {p : ℕ} (hcop : Nat.Coprime p cond) (i : ℕ),
      g_rep p i = artinRep ((ZMod.unitOfCoprime p hcop) ^ i))
    {off_pi : ℕ → ℕ → Bool}
    (hoff : ∀ p i, (off_pi p i = true) ↔ g_rep p i ∉ cmInflatedSubgroup ιK)
    {K_ord : ℕ} (ν : (E ≃ₐ[ℚ] E) → ℕ) {E_err : ℕ → ℝ} (hE_nn : ∀ k, 0 ≤ E_err k)
    (hU : ∀ k ∈ Icc 1 K_ord, ∀ (T_k : Finset (E ≃ₐ[ℚ] E)), T_k ⊆ cmSet ιK →
      T_k.card = min ((cmSet ιK).filter (fun τ ↦ ν τ + 1 ≤ k)).card
        ((cmSet ιK).card - ((cmSet ιK).filter (fun τ ↦ ν τ + 1 ≤ k)).card) →
      (∑ p ∈ (range (K_ord / k + 1)).filter (fun p ↦ p.Prime ∧ p.Coprime cond),
        ∑ i ∈ Icc 1 (K_ord / k), if p ^ i ≤ K_ord / k ∧ off_pi p i = true then
          2 * Real.log (p : ℝ) * ((((subSet H_sub).filter
            (fun u ↦ u⁻¹ * cmReflexPartner ιK 1 (g_rep p i) ∈ T_k)).card : ℝ) /
            ((subSet H_sub).card : ℝ)) else 0) ≤
      (2 * (T_k.card : ℝ) / ((cmSet ιK).card : ℝ)) *
        (∑ p ∈ (range (K_ord / k + 1)).filter (fun p ↦ p.Prime ∧ p.Coprime cond),
          ∑ i ∈ Icc 1 (K_ord / k),
            if p ^ i ≤ K_ord / k ∧ off_pi p i = true then Real.log (p : ℝ) else 0) +
      (2 / ((cmSet ιK).card : ℝ)) * (T_k.card : ℝ) * coprimeChebyshevSum cond (K_ord / k) +
        E_err k) :
    |jetAvg ιK H_sub K_ord K_ord ν - jetAvg ιK (cmInflatedSubgroup ιK) K_ord K_ord ν| ≤
      (K_ord : ℝ) * (Real.log 2 + Real.log ((NumberField.discr E).natAbs : ℝ)) +
        ((∑ k ∈ Icc 1 K_ord, (2 / ((cmSet ιK).card : ℝ)) *
          ((min ((cmSet ιK).filter (fun τ ↦ ν τ + 1 ≤ k)).card
            ((cmSet ιK).card - ((cmSet ιK).filter (fun τ ↦ ν τ + 1 ≤ k)).card) : ℕ) : ℝ) *
          coprimeChebyshevSum cond (K_ord / k)) + ∑ k ∈ Icc 1 K_ord, E_err k) := by
  set P_ram := ((range (K_ord + 1)).filter Nat.Prime).filter (fun p ↦ ¬ p.Coprime cond)
  set P_cop := ((range (K_ord + 1)).filter Nat.Prime).filter (fun p ↦ p.Coprime cond)
  rw [show jetAvg ιK H_sub K_ord K_ord ν - jetAvg ιK (cmInflatedSubgroup ιK) K_ord K_ord ν =
      (jetAvgPrimeFilter ιK H_sub P_ram K_ord ν -
        jetAvgPrimeFilter ιK (cmInflatedSubgroup ιK) P_ram K_ord ν) +
      (jetAvgPrimeFilter ιK H_sub P_cop K_ord ν -
        jetAvgPrimeFilter ιK (cmInflatedSubgroup ιK) P_cop K_ord ν) by
    rw [jetAvg_eq_ram_add_cop ιK H_sub cond K_ord ν,
      jetAvg_eq_ram_add_cop ιK (cmInflatedSubgroup ιK) cond K_ord ν]
    ring, ← sum_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add
    (ramified_jetAvg_diff_abs_le ιK H_sub hcond_dvd_E K_ord ν) ?_)
  let τ_pi (p i : ℕ) := cmReflexPartner ιK 1 (g_rep p i)
  have hlayer_nat : ∀ {M : ℕ}, M ≤ K_ord → ∀ a : ℕ,
      ((M - a : ℕ) : ℝ) = ∑ k ∈ Icc 1 K_ord, if a + 1 ≤ k ∧ k ≤ M then 1 else 0 :=
    fun {M} hM a ↦ by
      rw [sum_boole, show (Icc 1 K_ord).filter (fun k ↦ a + 1 ≤ k ∧ k ≤ M) = Icc (a + 1) M from
      ext fun k ↦ by
        simp only [mem_filter, mem_Icc]
        omega, Nat.card_Icc, Nat.succ_sub_succ_eq_sub]
  have hG_eval : ∀ (G_sub : Subgroup (E ≃ₐ[ℚ] E)), H_sub ≤ G_sub →
      jetAvgPrimeFilter ιK G_sub P_cop K_ord ν = ∑ k ∈ Icc 1 K_ord, ∑ p ∈ P_cop, ∑ i ∈ Icc 1 K_ord,
        if p ^ i ≤ K_ord / k ∧ off_pi p i = true then 2 * Real.log (p : ℝ) *
          ((((subSet G_sub).filter (fun u ↦ ν (u⁻¹ * τ_pi p i) + 1 ≤ k)).card : ℝ) /
            ((subSet G_sub).card : ℝ)) else 0 := fun G_sub hHG ↦ by
    rw [jetAvgPrimeFilter_def, mul_sum]
    have hstep1 : (∑ u ∈ subSet G_sub, ((subSet G_sub).card : ℝ)⁻¹ * ∑ p ∈ P_cop,
        (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) * ∑ i ∈ Icc 1 K_ord,
          ∑ σ ∈ frobOffCmSet ιK p i, (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ))
        = ∑ p ∈ P_cop, ∑ i ∈ Icc 1 K_ord, ((subSet G_sub).card : ℝ)⁻¹ *
          (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) * ∑ σ ∈ frobOffCmSet ιK p i,
            ∑ u ∈ subSet G_sub, (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) := by
      trans ∑ u ∈ subSet G_sub, ∑ p ∈ P_cop, ∑ i ∈ Icc 1 K_ord, ((subSet G_sub).card : ℝ)⁻¹ *
        (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) * ∑ σ ∈ frobOffCmSet ιK p i,
          (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ)
      · refine sum_congr rfl fun u _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun p _ ↦ ?_
        rw [← mul_assoc, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
      · rw [sum_comm]
        refine sum_congr rfl fun p _ ↦ sum_comm.trans (sum_congr rfl fun _ _ ↦ ?_)
        rw [← mul_sum, sum_comm]
    rw [hstep1, sum_congr rfl fun p hp ↦ sum_congr rfl fun i hi ↦ (?_ : _ =
      ∑ k ∈ Icc 1 K_ord, if p ^ i ≤ K_ord / k ∧ off_pi p i = true then 2 * Real.log (p : ℝ) *
        ((((subSet G_sub).filter (fun u ↦ ν (u⁻¹ * τ_pi p i) + 1 ≤ k)).card : ℝ) /
          ((subSet G_sub).card : ℝ)) else 0)]
    · exact (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm
    · obtain ⟨hp_pr_f, hcop⟩ := mem_filter.mp hp
      have hp_pr : p.Prime := (mem_filter.mp hp_pr_f).2
      obtain ⟨hall, hcard0, hcard_eq⟩ :=
        artinPullback_frob_pow_mem_sub ιK hH_sub hmul hfrob_pull hp_pr hcop (mem_Icc.mp hi).1
      rw [← hg_rep hcop i] at hall hcard0 hcard_eq
      by_cases hmem : g_rep p i ∈ cmInflatedSubgroup ιK
      · rw [card_eq_zero.mp (hcard0 hmem), sum_empty, mul_zero,
          sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ (hoff p i).mp h.2 hmem]
      · have he_pos : (0 : ℝ) < (primeInertiaOrder E p : ℝ) :=
          Nat.cast_pos.mpr (one_le_primeInertiaOrder E hp_pr)
        have hσ_c : ∀ σ ∈ frobOffCmSet ιK p i,
            ∑ u ∈ subSet G_sub, (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) =
              ∑ v ∈ subSet G_sub, (((K_ord / p ^ i - ν (v⁻¹ * τ_pi p i) : ℕ)) : ℝ) := fun σ hσ ↦ by
          set w_σ := g_rep p i * σ⁻¹
          have hw_G := hHG (hall σ ((@mem_filter _ _ (Classical.decPred _) _ _).mp hσ).2.1)
          refine sum_bij (fun u _ ↦ w_σ⁻¹ * u)
            (fun u hu ↦ (mem_subSet G_sub _).mpr
              (G_sub.mul_mem (G_sub.inv_mem hw_G) ((mem_subSet G_sub u).mp hu)))
            (fun _ _ _ _ h ↦ mul_left_cancel h)
            (fun v hv ↦ ⟨w_σ * v, (mem_subSet G_sub _).mpr
              (G_sub.mul_mem hw_G ((mem_subSet G_sub v).mp hv)), inv_mul_cancel_left w_σ v⟩)
            fun u _ ↦ by
              rw [show cmReflexPartner ιK 1 σ = w_σ * τ_pi p i by
                dsimp only [τ_pi, w_σ]
                rw [cmReflexPartner_apply, cmReflexPartner_apply, one_mul, one_mul,
                  mul_comm' (g_rep p i) σ⁻¹, mul_assoc, ← mul_assoc (g_rep p i), mul_inv_cancel,
                  one_mul]]
              conv_rhs => rw [mul_inv_rev, inv_inv, mul_assoc]
        rw [sum_congr rfl hσ_c, sum_const, nsmul_eq_mul, hcard_eq hmem,
          show ((subSet G_sub).card : ℝ)⁻¹ * (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
            ((primeInertiaOrder E p : ℝ) *
              ∑ v ∈ subSet G_sub, (((K_ord / p ^ i - ν (v⁻¹ * τ_pi p i) : ℕ)) : ℝ)) =
            (2 * Real.log (p : ℝ) / ((subSet G_sub).card : ℝ)) *
              ∑ v ∈ subSet G_sub, (((K_ord / p ^ i - ν (v⁻¹ * τ_pi p i) : ℕ)) : ℝ) by
                field_simp [he_pos.ne'],
          sum_congr rfl (fun _ _ ↦ hlayer_nat (Nat.div_le_self _ _) _), sum_comm, mul_sum]
        refine sum_congr rfl fun k hk ↦ ?_
        have hdiv_iff : k ≤ K_ord / p ^ i ↔ p ^ i ≤ K_ord / k := by
          rw [Nat.le_div_iff_mul_le (pow_pos hp_pr.pos i), Nat.le_div_iff_mul_le (mem_Icc.mp hk).1,
            mul_comm]
        by_cases hpi : p ^ i ≤ K_ord / k
        · rw [ite_eq_left ⟨hpi, (hoff p i).mpr hmem⟩, show (∑ x ∈ subSet G_sub,
              if ν (x⁻¹ * τ_pi p i) + 1 ≤ k ∧ k ≤ K_ord / p ^ i then (1 : ℝ) else 0) =
              (((subSet G_sub).filter (fun u ↦ ν (u⁻¹ * τ_pi p i) + 1 ≤ k)).card : ℝ) by
            rw [← sum_boole]
            exact sum_congr rfl fun _ _ ↦ by simp only [hdiv_iff.mpr hpi, and_true]]
          ring
        · rw [ite_eq_right fun h ↦ hpi h.1, sum_eq_zero fun _ _ ↦
            ite_eq_right fun h ↦ hpi (hdiv_iff.mp h.2), mul_zero]
  rw [hG_eval H_sub le_rfl, hG_eval (cmInflatedSubgroup ιK) hH_sub, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk ↦ ?_)
  set y := K_ord / k
  set S_k := (cmSet ιK).filter (fun τ ↦ ν τ + 1 ≤ k)
  set d := (cmSet ιK).card
  set h := (subSet H_sub).card
  set P_y := (range (y + 1)).filter (fun p ↦ p.Prime ∧ p.Coprime cond)
  have hy_le : y ≤ K_ord := Nat.div_le_self K_ord k
  have hPy_sub : P_y ⊆ P_cop := fun p hp ↦
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp
      (mem_filter.mp hp).1) (by omega)), (mem_filter.mp hp).2.1⟩, (mem_filter.mp hp).2.2⟩
  have htrim : ∀ (f : ℕ → ℕ → ℝ),
      (∑ p ∈ P_cop, ∑ i ∈ Icc 1 K_ord, if p ^ i ≤ y ∧ off_pi p i = true then f p i else 0) =
      ∑ p ∈ P_y, ∑ i ∈ Icc 1 y, if p ^ i ≤ y ∧ off_pi p i = true then f p i else 0 := fun f ↦ by
    symm
    refine (sum_subset hPy_sub fun p hp hnot ↦ sum_eq_zero fun i hi ↦
      ite_eq_right fun hpi ↦ hnot ?_).trans (sum_congr rfl fun p hp ↦ ?_)
    · obtain ⟨hp_f, hcop⟩ := mem_filter.mp hp
      have hp_le_y := (Nat.le_self_pow (Nat.ne_of_gt (mem_Icc.mp hi).1) p).trans hpi.1
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hp_f).2, hcop⟩
    · refine sum_subset (Icc_subset_Icc_right hy_le) fun i hi hnot_i ↦
        ite_eq_right fun hpi ↦ hnot_i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,
          (le_of_lt Nat.lt_two_pow_self).trans ((Nat.pow_le_pow_left
            (mem_filter.mp (mem_filter.mp hp).1).2.two_le i).trans hpi.1)⟩)
  rw [htrim, htrim, show subSet (cmInflatedSubgroup ιK) = cmSet ιK from
    ext fun _ ↦ (mem_subSet _ _).trans (mem_cmSet ιK _).symm]
  have hH_card_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (subSet_pos H_sub)
  have hd_card_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  have hS_sub : S_k ⊆ cmSet ιK := filter_subset _ _
  have hcm_count : ∀ {τ₀ : E ≃ₐ[ℚ] E}, τ₀ ∈ cmInflatedSubgroup ιK →
      ((cmSet ιK).filter (fun u ↦ ν (u⁻¹ * τ₀) + 1 ≤ k)).card = S_k.card := fun hτ₀ ↦
    card_bij (fun u _ ↦ u⁻¹ * _)
      (fun u hu ↦ mem_filter.mpr ⟨(mem_cmSet ιK _).mpr ((cmInflatedSubgroup ιK).mul_mem
        ((cmInflatedSubgroup ιK).inv_mem ((mem_cmSet ιK u).mp (mem_filter.mp hu).1)) hτ₀),
        (mem_filter.mp hu).2⟩)
      (fun _ _ _ _ heq ↦ inv_injective (mul_right_cancel heq))
      fun τ hτ ↦ ⟨τ⁻¹ * _, mem_filter.mpr ⟨(mem_cmSet ιK _).mpr ((cmInflatedSubgroup ιK).mul_mem
        ((cmInflatedSubgroup ιK).inv_mem ((mem_cmSet ιK τ).mp (mem_filter.mp hτ).1)) hτ₀), by
          rw [mul_inv_rev, inv_inv, mul_comm' _ τ, mul_assoc, inv_mul_cancel, mul_one]
          exact (mem_filter.mp hτ).2⟩,
        by rw [mul_inv_rev, inv_inv, mul_comm' _ τ, mul_assoc, inv_mul_cancel, mul_one]⟩
  have hH_count : ∀ {τ₀ : E ≃ₐ[ℚ] E}, τ₀ ∈ cmInflatedSubgroup ιK →
      (subSet H_sub).filter (fun u ↦ ν (u⁻¹ * τ₀) + 1 ≤ k) =
        (subSet H_sub).filter (fun u ↦ u⁻¹ * τ₀ ∈ S_k) := fun hτ₀ ↦ ext fun u ↦ by
    simp only [mem_filter, S_k, mem_cmSet, mem_subSet]
    exact ⟨fun ⟨hu, hν⟩ ↦ ⟨hu, ⟨(cmInflatedSubgroup ιK).mul_mem
      ((cmInflatedSubgroup ιK).inv_mem (hH_sub hu)) hτ₀, hν⟩⟩, fun ⟨hu, _, hν⟩ ↦ ⟨hu, hν⟩⟩
  have hslice_T : ∀ (T_k : Finset (E ≃ₐ[ℚ] E)), T_k ⊆ cmSet ιK →
      T_k.card = min S_k.card (d - S_k.card) →
      |(∑ p ∈ P_y, ∑ i ∈ Icc 1 y, if p ^ i ≤ y ∧ off_pi p i = true then
          2 * Real.log (p : ℝ) * ((((subSet H_sub).filter
            (fun u ↦ u⁻¹ * τ_pi p i ∈ T_k)).card : ℝ) / (h : ℝ)) else 0) -
        (2 * (T_k.card : ℝ) / (d : ℝ)) * ∑ p ∈ P_y, ∑ i ∈ Icc 1 y,
          if p ^ i ≤ y ∧ off_pi p i = true then Real.log (p : ℝ) else 0| ≤
      (2 / (d : ℝ)) * ((min S_k.card (d - S_k.card) : ℕ) : ℝ) * coprimeChebyshevSum cond y +
        E_err k := fun T_k hTk_sub hTk_card ↦ by
    have hAk_nn : 0 ≤ ∑ p ∈ P_y, ∑ i ∈ Icc 1 y, if p ^ i ≤ y ∧ off_pi p i = true then
        2 * Real.log (p : ℝ) * ((((subSet H_sub).filter
          (fun u ↦ u⁻¹ * τ_pi p i ∈ T_k)).card : ℝ) / (h : ℝ)) else 0 :=
      sum_nonneg fun p _ ↦ sum_nonneg fun _ _ ↦ by
        split_ifs
        · exact mul_nonneg (mul_nonneg zero_le_two (log_nat_nonneg p))
            (div_nonneg (Nat.cast_nonneg _) hH_card_pos.le)
        · exact le_rfl
    have hBM : (2 * (T_k.card : ℝ) / (d : ℝ)) * (∑ p ∈ P_y, ∑ i ∈ Icc 1 y,
        if p ^ i ≤ y ∧ off_pi p i = true then Real.log (p : ℝ) else 0) ≤
        (2 / (d : ℝ)) * (T_k.card : ℝ) * coprimeChebyshevSum cond y := by
      rw [show (2 / (d : ℝ)) * (T_k.card : ℝ) = 2 * (T_k.card : ℝ) / (d : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left offCm_prime_sum_le_coprimeChebyshevSum
        (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hd_card_pos.le)
    have hUk := hU k hk T_k hTk_sub hTk_card
    have hEk := hE_nn k
    rw [← hTk_card]
    exact abs_le.mpr ⟨by linarith only [hAk_nn, hBM, hEk], by linarith only [hUk]⟩
  by_cases hhalf : S_k.card ≤ d - S_k.card
  · refine (le_of_eq (congrArg abs ?_)).trans (hslice_T S_k hS_sub (min_eq_left hhalf).symm)
    rw [← sum_sub_distrib, mul_sum]
    refine (sum_congr rfl fun p _ ↦ ?_).trans (sum_sub_distrib _ _)
    rw [← sum_sub_distrib, mul_sum]
    refine (sum_congr rfl fun i _ ↦ ?_).trans (sum_sub_distrib _ _)
    split_ifs with hpi
    · have hτ₀ := (cmReflexPartner_mem_cmInflatedSubgroup_iff hdiscr_neg ιK
        (Subgroup.one_mem _) _).mpr ((hoff p i).mp hpi.2)
      rw [hH_count hτ₀, hcm_count hτ₀]
      ring
    · ring
  · set T_k := cmSet ιK \ S_k
    have hTk_card : T_k.card = d - S_k.card := by
      have hadd : T_k.card + S_k.card = d := card_sdiff_add_card_eq_card hS_sub
      omega
    have hSk_card : (S_k.card : ℝ) = (d : ℝ) - (T_k.card : ℝ) := by
      rw [hTk_card, Nat.cast_sub (card_le_card hS_sub)]
      ring
    refine (le_of_eq ((congrArg abs ?_).trans (abs_neg _))).trans
      (hslice_T T_k sdiff_subset (by rw [hTk_card, min_eq_right (not_le.mp hhalf).le]))
    rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    split_ifs with hpi
    · have hτ₀ := (cmReflexPartner_mem_cmInflatedSubgroup_iff hdiscr_neg ιK
        (Subgroup.one_mem _) _).mpr ((hoff p i).mp hpi.2)
      have hadd_H := card_sdiff_add_card_eq_card
        (filter_subset (fun u ↦ u⁻¹ * τ_pi p i ∈ S_k) (subSet H_sub))
      rw [show subSet H_sub \ (subSet H_sub).filter (fun u ↦ u⁻¹ * τ_pi p i ∈ S_k) =
          (subSet H_sub).filter (fun u ↦ u⁻¹ * τ_pi p i ∈ T_k) from ext fun u ↦ by
        simp only [T_k, mem_filter, mem_sdiff, mem_cmSet, mem_subSet]
        exact ⟨fun ⟨hu, hn⟩ ↦ ⟨hu, (cmInflatedSubgroup ιK).mul_mem
          ((cmInflatedSubgroup ιK).inv_mem (hH_sub hu)) hτ₀, fun hS ↦ hn ⟨hu, hS⟩⟩,
          fun ⟨hu, _, hnS⟩ ↦ ⟨hu, fun ⟨_, hS⟩ ↦ hnS hS⟩⟩] at hadd_H
      have h1 : (((subSet H_sub).filter (fun u ↦ u⁻¹ * τ_pi p i ∈ T_k)).card : ℝ) +
          (((subSet H_sub).filter (fun u ↦ u⁻¹ * τ_pi p i ∈ S_k)).card : ℝ) = (h : ℝ) := by
        exact_mod_cast hadd_H
      rw [hH_count hτ₀, hcm_count hτ₀, hSk_card, show (((subSet H_sub).filter
          (fun u ↦ u⁻¹ * τ_pi p i ∈ S_k)).card : ℝ) =
        (h : ℝ) - (((subSet H_sub).filter (fun u ↦ u⁻¹ * τ_pi p i ∈ T_k)).card : ℝ) by linarith]
      dsimp only [d, h, τ_pi] at hH_card_pos hd_card_pos ⊢
      field_simp [hH_card_pos.ne', hd_card_pos.ne']
      ring
    · ring

private theorem jetAvg_diff_bound_of_ge_three.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    (hdiscr_neg : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    (hd3 : 3 ≤ descendedCmDegree ιK H_sub)
    {cond : ℕ} (hcond_dvd_E : cond ∣ (NumberField.discr E).natAbs)
    {artinRep : (ZMod cond)ˣ → (E ≃ₐ[ℚ] E)}
    (hmul : ∀ u v : (ZMod cond)ˣ, artinRep (u * v) * (artinRep u * artinRep v)⁻¹ ∈ H_sub)
    (hfrob_pull : ∀ {q : ℕ} (_hq : q.Prime) (hc : Nat.Coprime q cond) (σ : E ≃ₐ[ℚ] E),
      isPrimePowFrobeniusCoset E q 1 σ → artinRep (ZMod.unitOfCoprime q hc) * σ⁻¹ ∈ H_sub)
    {g_rep : ℕ → ℕ → (E ≃ₐ[ℚ] E)}
    (hg_rep : ∀ {p : ℕ} (hcop : Nat.Coprime p cond) (i : ℕ),
      g_rep p i = artinRep ((ZMod.unitOfCoprime p hcop) ^ i))
    {off_pi : ℕ → ℕ → Bool}
    (hoff : ∀ p i, (off_pi p i = true) ↔ g_rep p i ∉ cmInflatedSubgroup ιK)
    (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    |jetAvg ιK H_sub K_ord K_ord ν - jetAvg ιK (cmInflatedSubgroup ιK) K_ord K_ord ν| ≤
      4 * (K_ord : ℝ) * Real.log (((NumberField.discr E).natAbs + 2 : ℕ) : ℝ) +
        ∑ k ∈ Icc 1 K_ord, (2 / ((cmSet ιK).card : ℝ)) *
          ((min ((cmSet ιK).filter (fun τ ↦ ν τ + 1 ≤ k)).card
            ((cmSet ιK).card - ((cmSet ιK).filter (fun τ ↦ ν τ + 1 ≤ k)).card) : ℕ) : ℝ) *
          coprimeChebyshevSum cond (K_ord / k) := by
  let _ : DecidableEq (E ≃ₐ[ℚ] E) := Classical.decEq (E ≃ₐ[ℚ] E)
  set N_E := (NumberField.discr E).natAbs
  have hNE_pos : 1 ≤ N_E := Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)
  set d := (cmSet ιK).card
  set h := (subSet H_sub).card
  set d_desc := descendedCmDegree ιK H_sub
  have hd_mul : d_desc * h = d := (card_cm_mul ιK hH_sub).2
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (subSet_pos H_sub)
  have hd_pos_desc : (0 : ℝ) < (d_desc : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_quot : 2 * d_desc = Nat.card ((E ≃ₐ[ℚ] E) ⧸ H_sub) :=
    two_mul_cmSubgroupQuotientDegree_eq_card_quotient hdiscr_neg ιK H_sub hH_sub
  obtain ⟨L₀, instFL₀, instNFL₀, instCML₀, instAbL₀, j, hrankL₀, hdiscr_dvd, hfix⟩ :=
    exists_fixedField_typeZero_cm_descent hdiscr_neg ιK H_sub hH_sub hcard_quot
  let _ : Field L₀ := instFL₀
  let _ : NumberField L₀ := instNFL₀
  let _ : IsCMField L₀ := instCML₀
  let _ : IsAbelianGalois ℚ L₀ := instAbL₀
  set cond₀ : ℕ := Ideal.absNorm (TauCeti.ClassFieldTheory.abelianConductor ℚ L₀).finitePart
  obtain ⟨instNZ₀, π_Q, hπ_surj, _, hπ_frob⟩ :=
    exists_quotient_artin_hom_of_cm_descent H_sub L₀ j hfix
  let _ : NeZero cond₀ := instNZ₀
  obtain ⟨hc3, _, _⟩ := conductor_dvd_discr_and_wild_radical L₀ (by omega) hrankL₀
  have hpow_dvd : cond₀ ^ d_desc ∣ N_E :=
    (descended_conductor_pow_dvd_discr L₀ hrankL₀).trans hdiscr_dvd
  have hrank_E : 2 * d_desc ≤ Module.finrank ℚ E := by
    have := (two_card_cm hdiscr_neg ιK).2
    have := subSet_pos H_sub
    nlinarith [hd_mul]
  obtain ⟨hXY, hlarge_num, hsmall_num⟩ :=
    cm_discr_log_and_cut_bounds hd3 hc3 (minkowski_cm_discr_lower_bound E hd3 hrank_E) hpow_dvd
  set Y_cut := max 20000000 (N_E ^ 2)
  set X₀ := max 9 (cond₀ ^ 2)
  let Q := (E ≃ₐ[ℚ] E) ⧸ H_sub
  let _ : H_sub.Normal := ⟨fun g hg u ↦ by rwa [mul_comm' u g, mul_inv_cancel_right]⟩
  let _ : CommGroup Q :=
    { (inferInstance : Group Q) with
      mul_comm := fun a b ↦ by
        obtain ⟨a₀, rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨b₀, rfl⟩ := QuotientGroup.mk_surjective b
        exact congrArg (QuotientGroup.mk' H_sub) (mul_comm' a₀ b₀) }
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : DecidableEq Q := Classical.decEq Q
  have hcardQ : Fintype.card Q = 2 * d_desc := Nat.card_eq_fintype_card.symm.trans hcard_quot.symm
  let q_mk : (E ≃ₐ[ℚ] E) →* Q := QuotientGroup.mk' H_sub
  set Q_cm : Finset Q := (cmSet ιK).image q_mk
  let τ_pi (p i : ℕ) := cmReflexPartner ιK 1 (g_rep p i)
  let P_filt (y : ℕ) := (range (y + 1)).filter (fun p ↦ p.Prime ∧ Nat.Coprime p cond)
  let fib_T (T : Finset (E ≃ₐ[ℚ] E)) (c : Q) : ℝ :=
    ((T.filter (fun τ ↦ q_mk τ = c)).card : ℝ) / (h : ℝ)
  have href_mem : ∀ {p i : ℕ}, off_pi p i = true → τ_pi p i ∈ cmInflatedSubgroup ιK := fun ho ↦
    (cmReflexPartner_mem_cmInflatedSubgroup_iff hdiscr_neg ιK (Subgroup.one_mem _) _).mpr
      ((hoff _ _).mp ho)
  have hQ_collapse : ∀ (P : Prop) [Decidable P] {τ₀ : E ≃ₐ[ℚ] E} (v : ℝ),
      (P → τ₀ ∈ cmInflatedSubgroup ιK) →
      (∑ c ∈ Q_cm, if P ∧ q_mk τ₀ = c then v else 0) = if P then v else 0 := fun P _ {τ₀} v hP ↦
    if hp : P then by
      rw [ite_eq_left hp,
        ← add_sum_erase _ _ (mem_image_of_mem q_mk ((mem_cmSet ιK _).mpr (hP hp))),
        ite_eq_left ⟨hp, rfl⟩,
        sum_eq_zero fun _ hc ↦ ite_eq_right fun h ↦ (ne_of_mem_erase hc) h.2.symm, add_zero]
    else (sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hp h.1).trans (ite_eq_right hp).symm
  have hfib_card : ∀ (T : Finset (E ≃ₐ[ℚ] E)), T ⊆ cmSet ιK → ∀ {τ₀ : E ≃ₐ[ℚ] E},
      τ₀ ∈ cmInflatedSubgroup ιK → ((subSet H_sub).filter (fun u ↦ u⁻¹ * τ₀ ∈ T)).card =
        (T.filter (fun τ ↦ q_mk τ = q_mk τ₀)).card := fun T _ {τ₀} _ ↦
    card_bij (fun u _ ↦ u⁻¹ * τ₀)
      (fun u hu ↦ mem_filter.mpr ⟨(mem_filter.mp hu).2, by
        have hqu : q_mk u = 1 :=
          (QuotientGroup.eq_one_iff u).mpr ((mem_subSet H_sub u).mp (mem_filter.mp hu).1)
        rw [map_mul, map_inv, hqu, inv_one, one_mul]⟩)
      (fun _ _ _ _ heq ↦ inv_injective (mul_right_cancel heq))
      fun τ hτ ↦ ⟨τ₀ * τ⁻¹, mem_filter.mpr ⟨(mem_subSet H_sub _).mpr
        ((QuotientGroup.eq_one_iff _).mp
        (show q_mk (τ₀ * τ⁻¹) = 1 by rw [map_mul, map_inv, (mem_filter.mp hτ).2, mul_inv_cancel])),
        by simpa [mul_inv_rev, inv_mul_cancel_right] using (mem_filter.mp hτ).1⟩,
        by rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩
  have hT_fib_le_h : ∀ (T : Finset (E ≃ₐ[ℚ] E)), T ⊆ cmSet ιK → ∀ c ∈ Q_cm,
      (T.filter (fun τ ↦ q_mk τ = c)).card ≤ h := fun T hT c hc ↦ by
    obtain ⟨τ₀, hτ₀_cm, rfl⟩ := mem_image.mp hc
    have hτ₀ := (mem_cmSet ιK τ₀).mp hτ₀_cm
    exact (card_le_card (filter_subset_filter _ hT)).trans_eq
      ((hfib_card (cmSet ιK) Subset.rfl hτ₀).symm.trans (congrArg card (filter_true_of_mem
        fun u hu ↦ (mem_cmSet ιK _).mpr ((cmInflatedSubgroup ιK).mul_mem
          ((cmInflatedSubgroup ιK).inv_mem (hH_sub ((mem_subSet H_sub u).mp hu))) hτ₀))))
  have hT_fib_sum : ∀ (T : Finset (E ≃ₐ[ℚ] E)), T ⊆ cmSet ιK →
      ∑ c ∈ Q_cm, (T.filter (fun τ ↦ q_mk τ = c)).card = T.card := fun T hT ↦ by
    rw [← card_biUnion fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦
      hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)]
    exact congrArg card (ext fun τ ↦ ⟨fun h ↦ (mem_filter.mp (mem_biUnion.mp h).choose_spec.2).1,
      fun hτ ↦ mem_biUnion.mpr ⟨q_mk τ, mem_image_of_mem q_mk (hT hτ), mem_filter.mpr ⟨hτ, rfl⟩⟩⟩)
  have hfrob_q_eq : ∀ {p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p cond)
      (hc₀ : Nat.Coprime p cond₀) (c : Q),
      q_mk (τ_pi p 1) = c → π_Q (ZMod.unitOfCoprime p hc₀) = c⁻¹ * q_mk (cmConjAut E) :=
    fun {p} hp hcop hc₀ c hc_eq ↦ by
      obtain ⟨_, frob₀, _, _, hfrob_cos⟩ := exists_base_frob E hp
      have hq_g : q_mk (g_rep p 1) = q_mk frob₀ := by
        rw [hg_rep hcop 1, pow_one]
        have h1 : q_mk (artinRep (ZMod.unitOfCoprime p hcop) * frob₀⁻¹) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (hfrob_pull hp hcop frob₀ hfrob_cos)
        rw [map_mul, map_inv] at h1
        exact mul_inv_eq_one.mp h1
      dsimp only [τ_pi] at hc_eq
      rw [cmReflexPartner_apply, one_mul, map_mul, map_inv, hq_g,
        ← hπ_frob hp hc₀ frob₀ hfrob_cos] at hc_eq
      rw [← hc_eq, mul_inv_rev, inv_inv, mul_comm (q_mk (cmConjAut E))⁻¹, mul_assoc,
        inv_mul_cancel, mul_one]
  have hsieve_c : ∀ {y : ℕ}, cond₀ < y → ∀ (c : Q) (S : Finset ℕ),
      (∀ p ∈ S, p ∈ (P_filt y).filter (fun p ↦ off_pi p 1 = true ∧ q_mk (τ_pi p 1) = c) ∧
        ¬ p ∣ cond₀) →
      ∑ p ∈ S, Real.log (p : ℝ) ≤
        (y : ℝ) * Real.log (y : ℝ) / ((d_desc : ℝ) * Real.log ((y : ℝ) / (cond₀ : ℝ))) :=
    fun {y} hc_lt_y c S hS ↦ offCmCoset_prime_sum_le hc3 (by omega) hc_lt_y hcardQ π_Q hπ_surj
      (c⁻¹ * q_mk (cmConjAut E)) S fun p hp ↦ by
        obtain ⟨hp_c1, hnd⟩ := hS p hp
        obtain ⟨hp_f, _, hq_c⟩ := mem_filter.mp hp_c1
        obtain ⟨hp_r, hp_pr, hcop⟩ := mem_filter.mp hp_f
        have hc₀ : Nat.Coprime p cond₀ := hp_pr.coprime_iff_not_dvd.mpr hnd
        exact ⟨hp_pr, Nat.lt_succ_iff.mp (mem_range.mp hp_r), hc₀, hfrob_q_eq hp_pr hcop hc₀ c hq_c⟩
  let S_coset (y : ℕ) (c : Q) : ℝ := ∑ p ∈ P_filt y, ∑ i ∈ Icc 1 y,
    if (p ^ i ≤ y ∧ off_pi p i = true) ∧ q_mk (τ_pi p i) = c then Real.log (p : ℝ) else 0
  have hSc_nn : ∀ y c, 0 ≤ S_coset y c := fun y _ ↦
    sum_nonneg fun p _ ↦ sum_nonneg fun _ _ ↦ ite_log_nat_nonneg _ p
  have hAk_eq_coset : ∀ (y : ℕ) (T : Finset (E ≃ₐ[ℚ] E)), T ⊆ cmSet ιK →
      (∑ p ∈ P_filt y, ∑ i ∈ Icc 1 y, if p ^ i ≤ y ∧ off_pi p i = true then
        2 * Real.log (p : ℝ) *
          ((((subSet H_sub).filter (fun u ↦ u⁻¹ * τ_pi p i ∈ T)).card : ℝ) / (h : ℝ)) else 0) =
      ∑ c ∈ Q_cm, 2 * fib_T T c * S_coset y c := fun y T hT ↦ by
    dsimp only [S_coset]
    simp_rw [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun p _ ↦ sum_comm.symm.trans (sum_congr rfl fun i _ ↦ ?_) |>.symm
    by_cases hpi : p ^ i ≤ y ∧ off_pi p i = true
    · have hτ₀ := href_mem hpi.2
      rw [ite_eq_left hpi, hfib_card T hT hτ₀,
        ← add_sum_erase _ _ (mem_image_of_mem q_mk ((mem_cmSet ιK _).mpr hτ₀)),
        ite_eq_left ⟨hpi, rfl⟩, sum_eq_zero fun _ hc ↦ by
          rw [ite_eq_right fun h ↦ (ne_of_mem_erase hc) h.2.symm, mul_zero], add_zero]
      dsimp only [fib_T]
      ring
    · rw [ite_eq_right hpi, sum_eq_zero fun _ _ ↦ by rw [ite_eq_right fun h ↦ hpi h.1, mul_zero]]
  have hSoff_eq_coset : ∀ y : ℕ,
      (∑ p ∈ P_filt y, ∑ i ∈ Icc 1 y,
        if p ^ i ≤ y ∧ off_pi p i = true then Real.log (p : ℝ) else 0) =
      ∑ c ∈ Q_cm, S_coset y c := fun y ↦
    (sum_congr rfl fun _ _ ↦ (sum_congr rfl fun _ _ ↦
      (hQ_collapse _ _ fun h ↦ href_mem h.2).symm).trans sum_comm).trans sum_comm
  have hSc_split_i : ∀ (y : ℕ) (c : Q), 1 ≤ y → S_coset y c =
      (∑ p ∈ (P_filt y).filter (fun p ↦ off_pi p 1 = true ∧ q_mk (τ_pi p 1) = c),
        Real.log (p : ℝ)) +
      ∑ p ∈ P_filt y, ∑ i ∈ Icc 2 y,
        if (p ^ i ≤ y ∧ off_pi p i = true) ∧ q_mk (τ_pi p i) = c then Real.log (p : ℝ) else 0 :=
    fun y c hy1 ↦ by
      dsimp only [S_coset]
      conv_rhs => rw [sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [show Icc 1 y = insert 1 (Icc 2 y) from ext fun i ↦ by
        simp only [mem_Icc, mem_insert]
        omega, sum_insert (by simp)]
      congr 1
      have hp_le_y := (pow_one p).trans_le (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1))
      exact if hc1 : off_pi p 1 = true ∧ q_mk (τ_pi p 1) = c then by
        rw [ite_eq_left ⟨⟨hp_le_y, hc1.1⟩, hc1.2⟩, ite_eq_left hc1]
      else by rw [ite_eq_right fun h ↦ hc1 ⟨h.1.2, h.2⟩, ite_eq_right hc1]
  have hd3R : (3 : ℝ) ≤ (d_desc : ℝ) := by exact_mod_cast hd3
  have hcd_le : cond₀ ^ d_desc ≤ N_E := Nat.le_of_dvd (by omega) hpow_dvd
  have hlarge_coset : ∀ {y : ℕ}, Y_cut ≤ y → ∀ c ∈ Q_cm,
      (d_desc : ℝ) * S_coset y c ≤
        (∑ c' ∈ Q_cm, S_coset y c') + coprimeChebyshevSum cond y := fun {y} hy c hc ↦ by
    have hy_2e7 : 20000000 ≤ y := le_trans (le_max_left _ _) hy
    have hy_sq : N_E ^ 2 ≤ y := le_trans (le_max_right _ _) hy
    rw [hSc_split_i y c (by omega)]
    set P_c1 := (P_filt y).filter (fun p ↦ off_pi p 1 = true ∧ q_mk (τ_pi p 1) = c)
    set S_c2 := ∑ p ∈ P_filt y, ∑ i ∈ Icc 2 y,
      if (p ^ i ≤ y ∧ off_pi p i = true) ∧ q_mk (τ_pi p i) = c then Real.log (p : ℝ) else 0
    have hPc1_le_Soff : ∑ p ∈ P_c1, Real.log (p : ℝ) ≤ ∑ c' ∈ Q_cm, S_coset y c' :=
      (le_add_of_nonneg_right (sum_nonneg fun p _ ↦ sum_nonneg fun _ _ ↦
        ite_log_nat_nonneg _ p)).trans ((hSc_split_i y c (by omega)).symm.trans_le
          (single_le_sum (fun c' _ ↦ hSc_nn y c') hc))
    have hSc2_le : S_c2 ≤ 17 * Real.sqrt (y : ℝ) := by
      refine (?_ : S_c2 ≤ Chebyshev.psi (y : ℝ) - Chebyshev.theta (y : ℝ)).trans
        (psi_sub_theta_le_seventeen_sqrt y)
      rw [Chebyshev.psi_eq_sum_mul_log_prime y, Chebyshev.theta_eq_sum_primesLE_log y,
        ← sum_sub_distrib, Nat.primesLE_eq_filter_range y]
      refine (sum_le_sum_of_subset_of_nonneg
        (fun _ hp ↦ mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩) fun p _ _ ↦
          sum_nonneg fun _ _ ↦ ite_log_nat_nonneg _ p).trans (sum_le_sum fun p hp ↦ ?_)
      have hp_pr : p.Prime := (mem_filter.mp hp).2
      have hlog1 : 1 ≤ Nat.log p y := Nat.le_log_of_pow_le hp_pr.one_lt
        ((pow_one p).trans_le (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)))
      rw [← sum_filter, sum_const, nsmul_eq_mul, show (Nat.log p y : ℝ) * Real.log (p : ℝ) -
        Real.log (p : ℝ) = (((Nat.log p y - 1 : ℕ) : ℝ)) * Real.log (p : ℝ) by
          rw [Nat.cast_sub hlog1, Nat.cast_one]
          ring]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card (t := Icc 2 (Nat.log p y))
        fun _ hi ↦ mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,
          Nat.le_log_of_pow_le hp_pr.one_lt (mem_filter.mp hi).2.1.1⟩).trans
        (by rw [Nat.card_Icc]
            omega))) (log_nat_nonneg p)
    have hdvd_c0 : (((d_desc : ℝ) - 1) *
        ∑ p ∈ P_c1.filter (fun p ↦ p ∣ cond₀), Real.log (p : ℝ)) ≤ Real.log (N_E : ℝ) := by
      have h1 := sum_log_primes_dvd_le (by omega : 1 ≤ cond₀) (P_c1.filter (· ∣ cond₀)) fun p hp ↦
        ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.1, (mem_filter.mp hp).2⟩
      have h2 := Real.log_le_log (Nat.cast_pos.mpr (pow_pos (by omega : 0 < cond₀) _))
        (by exact_mod_cast hcd_le : ((cond₀ ^ d_desc : ℕ) : ℝ) ≤ (N_E : ℝ))
      rw [Nat.cast_pow, Real.log_pow] at h2
      nlinarith [log_nat_nonneg cond₀]
    have h2d1_pos : (0 : ℝ) < 2 * (d_desc : ℝ) - 1 := by linarith only [hd3R]
    have hndvd_c0 : (((d_desc : ℝ) - 1) *
        ∑ p ∈ P_c1.filter (fun p ↦ ¬ p ∣ cond₀), Real.log (p : ℝ)) ≤
        ((2 * (d_desc : ℝ) - 2) / (2 * (d_desc : ℝ) - 1)) * (y : ℝ) := by
      have hc2d_le_y : cond₀ ^ (2 * d_desc) ≤ y :=
        (mul_comm 2 d_desc ▸ pow_mul cond₀ d_desc 2) ▸ (Nat.pow_le_pow_left hcd_le 2).trans hy_sq
      have hc_lt_y : cond₀ < y := lt_of_lt_of_le ((pow_one cond₀).symm.trans_lt
        (Nat.pow_lt_pow_right (by omega : 1 < cond₀) (by omega))) hc2d_le_y
      have hsieve := hsieve_c hc_lt_y c (P_c1.filter (fun p ↦ ¬ p ∣ cond₀)) fun _ hp ↦
        mem_filter.mp hp
      have h2d_log : (2 * (d_desc : ℝ)) * Real.log (cond₀ : ℝ) ≤ Real.log (y : ℝ) := by
        have h1 := Real.log_le_log (Nat.cast_pos.mpr (pow_pos (by omega : 0 < cond₀) _))
          (by exact_mod_cast hc2d_le_y : ((cond₀ ^ (2 * d_desc) : ℕ) : ℝ) ≤ (y : ℝ))
        rwa [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h1
      have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
      have hlog_yc : ((2 * (d_desc : ℝ) - 1) / (2 * (d_desc : ℝ))) * Real.log (y : ℝ) ≤
          Real.log ((y : ℝ) / (cond₀ : ℝ)) := by
        rw [Real.log_div hy_pos.ne' (Nat.cast_ne_zero.mpr (by omega)), div_mul_eq_mul_div,
          div_le_iff₀ (mul_pos zero_lt_two hd_pos_desc)]
        linarith only [h2d_log]
      refine (mul_le_mul_of_nonneg_left hsieve (by linarith only [hd3R])).trans
        ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (mul_nonneg hy_pos.le hlogy_pos.le)
          (mul_pos hd_pos_desc (mul_pos (div_pos h2d1_pos (mul_pos zero_lt_two hd_pos_desc))
            hlogy_pos)) (mul_le_mul_of_nonneg_left hlog_yc hd_pos_desc.le))
            (by linarith only [hd3R])).trans_eq ?_)
      field_simp [hlogy_pos.ne', hd_pos_desc.ne', h2d1_pos.ne']
    have hcop_cheb_lo : (y : ℝ) * (1 - (19 / 20) / Real.log (y : ℝ)) - Real.log (N_E : ℝ) ≤
        coprimeChebyshevSum cond y := by
      have hth_lo := Nat.ExplicitPrimeAbundancy.theta_ge_of_ge_200000
        (x := (y : ℝ)) (by exact_mod_cast (by omega : 200000 ≤ y))
      have hth_split : Chebyshev.theta (y : ℝ) ≤
          coprimeChebyshevSum cond y + Real.log (N_E : ℝ) := by
        rw [Chebyshev.theta_eq_sum_primesLE_log y, Nat.primesLE_eq_filter_range y,
          ← sum_filter_add_sum_filter_not _ (fun p ↦ Nat.Coprime p cond)]
        refine add_le_add ?_ (sum_log_primes_dvd_le hNE_pos _ fun p hp ↦ ?_)
        · rw [coprimeChebyshevSum_def, show ((range (y + 1)).filter Nat.Prime).filter
            (fun p ↦ Nat.Coprime p cond) = P_filt y from ext fun _ ↦ by
              simp only [P_filt, mem_filter, and_assoc]]
          exact sum_le_sum fun p hp ↦ (ite_eq_left ((pow_one p).trans_le
            (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)))).symm.trans_le
              (single_le_sum (f := fun i ↦ if p ^ i ≤ y then Real.log (p : ℝ) else 0)
                (fun _ _ ↦ ite_log_nat_nonneg _ p) (mem_Icc.mpr ⟨le_rfl, by omega⟩))
        · have hp_pr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
          exact ⟨hp_pr, (by_contra fun hnd ↦ (mem_filter.mp hp).2
            (hp_pr.coprime_iff_not_dvd.mpr hnd)).trans hcond_dvd_E⟩
      linarith only [hth_lo, hth_split]
    have hid_y : ((2 * (d_desc : ℝ) - 2) / (2 * (d_desc : ℝ) - 1)) * (y : ℝ) -
        (y : ℝ) * (1 - (19 / 20) / Real.log (y : ℝ)) =
        -(y : ℝ) * (1 / (2 * (d_desc : ℝ) - 1) - (19 / 20) / Real.log (y : ℝ)) := by
      field_simp [h2d1_pos.ne']
      ring
    rw [show (d_desc : ℝ) * (∑ p ∈ P_c1, Real.log (p : ℝ) + S_c2) =
        ∑ p ∈ P_c1, Real.log (p : ℝ) +
        ((d_desc : ℝ) - 1) * ∑ p ∈ P_c1.filter (fun p ↦ p ∣ cond₀), Real.log (p : ℝ) +
        ((d_desc : ℝ) - 1) * ∑ p ∈ P_c1.filter (fun p ↦ ¬ p ∣ cond₀), Real.log (p : ℝ) +
        (d_desc : ℝ) * S_c2 by
      rw [← sum_filter_add_sum_filter_not P_c1 (fun p ↦ p ∣ cond₀)]
      ring]
    linarith [hPc1_le_Soff, hdvd_c0, hndvd_c0, mul_le_mul_of_nonneg_left hSc2_le hd_pos_desc.le,
      hcop_cheb_lo, hlarge_num hy, hid_y]
  set w_max : ℝ := ((d_desc : ℝ) - 2) / (d_desc : ℝ)
  have hw_max_nn : 0 ≤ w_max := div_nonneg (by linarith only [hd3R]) hd_pos_desc.le
  let E_bound : ℕ → ℝ := jetSliceErrBound K_ord X₀ Y_cut w_max
  have hEb_nn : ∀ k, 0 ≤ E_bound k := jetSliceErrBound_nonneg hw_max_nn
  have hW_bounds : ∀ (T_k : Finset (E ≃ₐ[ℚ] E)), T_k ⊆ cmSet ιK →
      (∀ c ∈ Q_cm, max 0 (fib_T T_k c - (2 / (d_desc : ℝ)) * ((T_k.card : ℝ) / (h : ℝ))) ≤ w_max) ∧
      (∑ c ∈ Q_cm, max 0 (fib_T T_k c - (2 / (d_desc : ℝ)) * ((T_k.card : ℝ) / (h : ℝ))) ≤
        (d_desc : ℝ) / 8) := fun T_k hTk_sub ↦ by
    refine ⟨fun c hc ↦ max_le hw_max_nn ?_, ?_⟩
    · have hnc_le_h : ((T_k.filter (fun τ ↦ q_mk τ = c)).card : ℝ) ≤ (h : ℝ) := by
        exact_mod_cast hT_fib_le_h T_k hTk_sub c hc
      have hnc_le_m : ((T_k.filter (fun τ ↦ q_mk τ = c)).card : ℝ) ≤ (T_k.card : ℝ) := by
        exact_mod_cast card_le_card (filter_subset _ _)
      have hstep := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hnc_le_m hh_pos.le : fib_T T_k c ≤ (T_k.card : ℝ) / (h : ℝ))
        (div_nonneg zero_le_two hd_pos_desc.le)
      have hid : fib_T T_k c - (2 / (d_desc : ℝ)) * fib_T T_k c = w_max * fib_T T_k c := by
        dsimp only [w_max]
        rw [sub_div, div_self hd_pos_desc.ne', sub_mul, one_mul]
      exact (by linarith only [hstep, hid] : _ ≤ w_max * fib_T T_k c).trans
        ((mul_le_mul_of_nonneg_left ((div_le_one hh_pos).mpr hnc_le_h) hw_max_nn).trans_eq
          (mul_one _))
    · set P_pos := Q_cm.filter
        (fun c ↦ (2 / (d_desc : ℝ)) * ((T_k.card : ℝ) / (h : ℝ)) ≤ fib_T T_k c)
      rw [← sum_filter_add_sum_filter_not Q_cm
          (fun c ↦ (2 / (d_desc : ℝ)) * ((T_k.card : ℝ) / (h : ℝ)) ≤ fib_T T_k c), add_comm,
        sum_eq_zero (fun _ hc ↦ max_eq_left (by linarith only [not_le.mp (mem_filter.mp hc).2])),
        zero_add, show (∑ c ∈ P_pos, max 0 _) = (∑ c ∈ P_pos, fib_T T_k c) -
          (P_pos.card : ℝ) * ((2 / (d_desc : ℝ)) * ((T_k.card : ℝ) / (h : ℝ))) by
        rw [sum_congr rfl fun _ hc ↦ max_eq_right (by linarith only [(mem_filter.mp hc).2]),
          sum_sub_distrib, sum_const, nsmul_eq_mul]]
      set t : ℝ := min (P_pos.card : ℝ) ((T_k.card : ℝ) / (h : ℝ))
      have ht_nn : 0 ≤ t := le_min (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) hh_pos.le)
      have hsum_le_P : (∑ c ∈ P_pos, fib_T T_k c) ≤ (P_pos.card : ℝ) :=
        (sum_le_sum fun c hc ↦ (div_le_one hh_pos).mpr
          (by exact_mod_cast hT_fib_le_h T_k hTk_sub c (mem_filter.mp hc).1)).trans_eq
          (by rw [sum_const, nsmul_eq_mul, mul_one])
      have hsum_le_mh : (∑ c ∈ P_pos, fib_T T_k c) ≤ (T_k.card : ℝ) / (h : ℝ) := by
        dsimp only [fib_T]
        rw [← sum_div]
        refine div_le_div_of_nonneg_right ?_ hh_pos.le
        rw [← hT_fib_sum T_k hTk_sub, Nat.cast_sum]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
      have hsum_le_t : (∑ c ∈ P_pos, fib_T T_k c) ≤ t := le_min hsum_le_P hsum_le_mh
      have htsq : t * t ≤ (P_pos.card : ℝ) * ((T_k.card : ℝ) / (h : ℝ)) :=
        mul_le_mul (min_le_left _ _) (min_le_right _ _) ht_nn (Nat.cast_nonneg _)
      have hmul2 := mul_le_mul_of_nonneg_left htsq (div_nonneg zero_le_two hd_pos_desc.le)
      refine (by linarith only [hsum_le_t, hmul2] : _ ≤ t - (2 / (d_desc : ℝ)) * (t * t)).trans
        (le_of_mul_le_mul_left ?_ hd_pos_desc)
      rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hd_pos_desc.ne']
      nlinarith [mul_self_nonneg (t - (d_desc : ℝ) / 4)]
  have hd_eq_R : (d : ℝ) = (d_desc : ℝ) * (h : ℝ) := by exact_mod_cast hd_mul.symm
  have htot := coprime_jetAvg_diff_le_slice_abs hdiscr_neg ιK hH_sub hcond_dvd_E hmul hfrob_pull
    hg_rep hoff ν hEb_nn fun k _ T_k hTk_sub _ ↦ by
      set y := K_ord / k
      rw [hAk_eq_coset y T_k hTk_sub, hSoff_eq_coset y]
      have hBM : (2 * (T_k.card : ℝ) / (d : ℝ)) * (∑ c ∈ Q_cm, S_coset y c) ≤
          (2 / (d : ℝ)) * (T_k.card : ℝ) * coprimeChebyshevSum cond y := by
        rw [← hSoff_eq_coset y, show (2 / (d : ℝ)) * (T_k.card : ℝ) =
          2 * (T_k.card : ℝ) / (d : ℝ) by ring]
        exact mul_le_mul_of_nonneg_left offCm_prime_sum_le_coprimeChebyshevSum
          (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hd_pos.le)
      by_cases hy_lt : y < Y_cut
      · let W_c (c : Q) : ℝ := max 0 (fib_T T_k c - (2 / (d_desc : ℝ)) * ((T_k.card : ℝ) / (h : ℝ)))
        have hdiff_le : (∑ c ∈ Q_cm, 2 * fib_T T_k c * S_coset y c) -
            2 * ((2 * (T_k.card : ℝ) / (d : ℝ)) * ∑ c ∈ Q_cm, S_coset y c) ≤
            2 * ∑ c ∈ Q_cm, W_c c * S_coset y c := by
          rw [show 2 * ((2 * (T_k.card : ℝ) / (d : ℝ)) * ∑ c ∈ Q_cm, S_coset y c) =
              ∑ c ∈ Q_cm, 2 * ((2 / (d_desc : ℝ)) * ((T_k.card : ℝ) / (h : ℝ))) * S_coset y c by
            rw [← mul_assoc, mul_sum, hd_eq_R]
            exact sum_congr rfl fun _ _ ↦ by
              rw [mul_comm (d_desc : ℝ) (h : ℝ), ← div_div]
              ring, ← sum_sub_distrib, mul_sum]
          refine sum_le_sum fun c _ ↦ ?_
          rw [show 2 * fib_T T_k c * S_coset y c -
            2 * ((2 / (d_desc : ℝ)) * ((T_k.card : ℝ) / (h : ℝ))) * S_coset y c =
            2 * ((fib_T T_k c - (2 / (d_desc : ℝ)) * ((T_k.card : ℝ) / (h : ℝ))) * S_coset y c) by
              ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (hSc_nn y c)) zero_le_two
        have hEk_le : 2 * ∑ c ∈ Q_cm, W_c c * S_coset y c ≤ E_bound k := by
          rcases eq_or_ne y 0 with hy0 | hy_ne0
          · rw [sum_eq_zero fun c _ ↦ mul_eq_zero_of_right _ (by
              dsimp only [S_coset, P_filt]
              rw [hy0]
              exact sum_eq_zero fun p hp ↦ absurd (mem_filter.mp hp).2.1.two_le
                (by linarith [mem_range.mp (mem_filter.mp hp).1])), mul_zero]
            exact hEb_nn k
          · have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hy_ne0
            have hy_le_K : y ≤ K_ord := Nat.div_le_self K_ord k
            obtain ⟨hW_pt, hW_sum⟩ := hW_bounds T_k hTk_sub
            rw [sum_congr rfl fun c _ ↦ show W_c c * S_coset y c =
                W_c c * (∑ p ∈ P_filt y, ∑ i ∈ Icc 2 y,
                  if (p ^ i ≤ y ∧ off_pi p i = true) ∧ q_mk (τ_pi p i) = c then
                    Real.log (p : ℝ) else 0) +
                W_c c * (∑ p ∈ ((P_filt y).filter
                  (fun p ↦ off_pi p 1 = true ∧ q_mk (τ_pi p 1) = c)).filter (· ≤ X₀),
                  Real.log (p : ℝ)) +
                W_c c * (∑ p ∈ ((P_filt y).filter
                  (fun p ↦ off_pi p 1 = true ∧ q_mk (τ_pi p 1) = c)).filter (fun p ↦ ¬ p ≤ X₀),
                  Real.log (p : ℝ)) by
              rw [hSc_split_i y c hy1, ← sum_filter_add_sum_filter_not _ (· ≤ X₀)]
              ring, sum_add_distrib, sum_add_distrib, mul_add, mul_add]
            dsimp only [E_bound, jetSliceErrBound]
            refine add_le_add (add_le_add ?_ ?_) ?_
            · rw [mul_assoc 2 w_max]
              refine mul_le_mul_of_nonneg_left ((sum_le_sum fun c hc ↦
                mul_le_mul_of_nonneg_right (hW_pt c hc)
                  (sum_nonneg fun p _ ↦ sum_nonneg fun _ _ ↦ ite_log_nat_nonneg _ p)).trans
                ((mul_sum _ _ _).symm.trans_le
                  (mul_le_mul_of_nonneg_left ?_ hw_max_nn))) zero_le_two
              rw [sum_comm]
              refine (sum_le_sum fun p _ ↦ sum_comm.trans_le
                ((sum_le_sum fun i _ ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
                  (Icc_subset_Icc_right hy_le_K) fun _ _ _ ↦ ite_log_nat_nonneg _ p))).trans
                (sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Nat.mem_primesLE.mpr
                  ⟨(Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)).trans hy_le_K,
                    (mem_filter.mp hp).2.1⟩)
                  fun p _ _ ↦ sum_nonneg fun _ _ ↦ ite_log_nat_nonneg _ p)
              rw [hQ_collapse _ _ fun hpi ↦ href_mem hpi.2]
              exact if h1 : p ^ i ≤ y ∧ off_pi p i = true then by
                rw [ite_eq_left h1, ite_eq_left h1.1]
              else (ite_eq_right h1).trans_le (ite_log_nat_nonneg _ p)
            · rw [mul_assoc 2 w_max]
              set B_p := (P_filt y).filter (fun p ↦ off_pi p 1 = true ∧ p ≤ X₀)
              refine mul_le_mul_of_nonneg_left ((sum_le_sum fun c hc ↦
                mul_le_mul_of_nonneg_right (hW_pt c hc)
                  (sum_nonneg fun p _ ↦ log_nat_nonneg p)).trans
                ((mul_sum _ _ _).symm.trans_le
                  (mul_le_mul_of_nonneg_left ?_ hw_max_nn))) zero_le_two
              have hsum_eq : (∑ c ∈ Q_cm, ∑ p ∈ ((P_filt y).filter
                  (fun p ↦ off_pi p 1 = true ∧ q_mk (τ_pi p 1) = c)).filter (· ≤ X₀),
                    Real.log (p : ℝ)) = ∑ p ∈ B_p, Real.log (p : ℝ) := by
                dsimp only [B_p]
                have hinner : ∀ c : Q, ∑ p ∈ ((P_filt y).filter
                    (fun p ↦ off_pi p 1 = true ∧ q_mk (τ_pi p 1) = c)).filter (· ≤ X₀),
                    Real.log (p : ℝ) = ∑ p ∈ P_filt y,
                      if (off_pi p 1 = true ∧ p ≤ X₀) ∧ q_mk (τ_pi p 1) = c then
                        Real.log (p : ℝ) else 0 := fun c ↦ by
                  rw [filter_filter, sum_filter]
                  exact sum_congr rfl fun p _ ↦ if_congr and_right_comm rfl rfl
                simp_rw [hinner]
                rw [sum_comm]
                exact (sum_congr rfl fun p _ ↦ hQ_collapse (off_pi p 1 = true ∧ p ≤ X₀)
                  (Real.log (p : ℝ)) (fun h ↦ href_mem h.1)).trans (sum_filter _ _).symm
              rw [hsum_eq]
              exact (sum_congr rfl fun p hp ↦ (ite_eq_left (Nat.lt_succ_iff.mp
                (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1))).symm).trans_le
                (sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Nat.mem_primesLE.mpr
                  ⟨(mem_filter.mp hp).2.2, (mem_filter.mp (mem_filter.mp hp).1).2.1⟩)
                  fun p _ _ ↦ ite_log_nat_nonneg _ p)
            · by_cases hXy : X₀ < y
              · rw [ite_eq_left ⟨hXy, hy_lt⟩]
                have hc2_lt_y : cond₀ ^ 2 < y := lt_of_le_of_lt (le_max_right _ _) hXy
                have hc_lt_y : cond₀ < y :=
                  lt_of_le_of_lt (Nat.le_self_pow (by norm_num : 2 ≠ 0) cond₀) hc2_lt_y
                have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
                have hlogy_pos : 0 < Real.log (y : ℝ) :=
                  Real.log_pos (by exact_mod_cast (by omega : 1 < y))
                have hc_tail : ∀ c ∈ Q_cm, ∑ p ∈ ((P_filt y).filter
                    (fun p ↦ off_pi p 1 = true ∧ q_mk (τ_pi p 1) = c)).filter (fun p ↦ ¬ p ≤ X₀),
                    Real.log (p : ℝ) ≤ 2 * (y : ℝ) / (d_desc : ℝ) := fun c _ ↦ by
                  set S_tail := ((P_filt y).filter
                    (fun p ↦ off_pi p 1 = true ∧ q_mk (τ_pi p 1) = c)).filter (fun p ↦ ¬ p ≤ X₀)
                  have hsieve := hsieve_c hc_lt_y c S_tail fun p hp ↦
                    ⟨(mem_filter.mp hp).1, fun hdvd ↦
                    (mem_filter.mp hp).2 ((Nat.le_of_dvd (by omega) hdvd).trans
                      ((Nat.le_self_pow (by norm_num : 2 ≠ 0) cond₀).trans (le_max_right _ _)))⟩
                  have h2logc : 2 * Real.log (cond₀ : ℝ) ≤ Real.log (y : ℝ) := by
                    have h1 := Real.log_le_log (Nat.cast_pos.mpr (pow_pos (by omega : 0 < cond₀) _))
                      (by exact_mod_cast hc2_lt_y.le : ((cond₀ ^ 2 : ℕ) : ℝ) ≤ (y : ℝ))
                    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1
                  have hlog_yc : (1 / 2 : ℝ) * Real.log (y : ℝ) ≤
                      Real.log ((y : ℝ) / (cond₀ : ℝ)) := by
                    rw [Real.log_div hy_pos.ne' (Nat.cast_ne_zero.mpr (by omega))]
                    linarith only [h2logc]
                  refine hsieve.trans
                    ((div_le_div_of_nonneg_left (mul_nonneg hy_pos.le hlogy_pos.le)
                    (mul_pos hd_pos_desc (mul_pos (by norm_num) hlogy_pos))
                    (mul_le_mul_of_nonneg_left hlog_yc hd_pos_desc.le)).trans_eq ?_)
                  field_simp [hlogy_pos.ne', hd_pos_desc.ne']
                refine (mul_le_mul_of_nonneg_left ((sum_le_sum fun c hc ↦
                  mul_le_mul_of_nonneg_left (hc_tail c hc) (le_max_left _ _)).trans
                    ((sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hW_sum
                      (div_nonneg (mul_nonneg zero_le_two hy_pos.le) hd_pos_desc.le))))
                  zero_le_two).trans_eq ?_
                exact wsum_quarter_div_scale ((K_ord / k : ℕ) : ℝ) (d_desc : ℝ) hd_pos_desc.ne'
              · rw [ite_eq_right fun h ↦ hXy h.1]
                exact le_of_eq (mul_eq_zero_of_right _ (sum_eq_zero fun _ _ ↦
                  mul_eq_zero_of_right _ (sum_eq_zero fun p hp ↦ absurd
                    ((Nat.lt_succ_iff.mp (mem_range.mp
                      (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1)).trans
                      (not_lt.mp hXy)) (mem_filter.mp hp).2)))
        linarith only [hdiff_le, hEk_le, hBM]
      · have hAk_le_BM : (∑ c ∈ Q_cm, 2 * fib_T T_k c * S_coset y c) ≤
            (2 * (T_k.card : ℝ) / (d : ℝ)) *
              ((∑ c' ∈ Q_cm, S_coset y c') + coprimeChebyshevSum cond y) := by
          refine (sum_congr rfl fun c _ ↦ show 2 * fib_T T_k c * S_coset y c =
              (2 * ((T_k.filter (fun τ ↦ q_mk τ = c)).card : ℝ) / (d : ℝ)) *
                ((d_desc : ℝ) * S_coset y c) by
            exact two_div_mul_scale _ _ _ _ _ hh_pos.ne' hd_pos_desc.ne' hd_eq_R).trans_le
              ((sum_le_sum fun c hc ↦
              mul_le_mul_of_nonneg_left (hlarge_coset (not_lt.mp hy_lt) c hc)
                (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hd_pos.le)).trans_eq
              (by rw [← sum_mul]
                  refine congrArg (· * _) ?_
                  simp_rw [div_eq_mul_inv, ← sum_mul, ← mul_sum, ← Nat.cast_sum,
                    hT_fib_sum T_k hTk_sub]))
        rw [mul_add, show (2 * (T_k.card : ℝ) / (d : ℝ)) * coprimeChebyshevSum cond y =
          (2 / (d : ℝ)) * (T_k.card : ℝ) * coprimeChebyshevSum cond y by ring] at hAk_le_BM
        linarith [hAk_le_BM, hEb_nn k]
  have hE_sum_le : ∑ k ∈ Icc 1 K_ord, E_bound k ≤
      (K_ord : ℝ) * (8 * w_max + 2 * w_max * (Real.log (X₀ : ℝ) + 7) +
        (1 / 2) * (1 + Real.log ((Y_cut : ℝ) / (X₀ : ℝ)))) :=
    sum_jetSliceErrBound_le K_ord X₀ Y_cut w_max hw_max_nn (le_max_left 9 _) hXY
  have hnum_K := mul_le_mul_of_nonneg_left hsmall_num (Nat.cast_nonneg K_ord)
  have hdist : (K_ord : ℝ) * ((Real.log 2 + Real.log (N_E : ℝ)) + 8 * w_max +
      2 * w_max * (Real.log (X₀ : ℝ) + 7) + (1 / 2) * (1 + Real.log ((Y_cut : ℝ) / (X₀ : ℝ)))) =
      (K_ord : ℝ) * (Real.log 2 + Real.log (N_E : ℝ)) +
        (K_ord : ℝ) * (8 * w_max + 2 * w_max * (Real.log (X₀ : ℝ) + 7) +
          (1 / 2) * (1 + Real.log ((Y_cut : ℝ) / (X₀ : ℝ)))) := by ring
  dsimp only [N_E, d, w_max, X₀, Y_cut] at htot hnum_K hdist hE_sum_le ⊢
  linarith [htot, hE_sum_le, hnum_K, hdist]

/-- **Main Theorem (`GlobalFiniteIntersectionSum`)**: Artin reciprocity character-coset
decomposition `IsArtinJetDecomposition` of `jetAvg - krLayerCakeSum` under
`IsArtinFrobeniusLift`. -/
theorem isArtinJetDecomposition_of_artinLift.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ))
    (ιK : K →ₐ[ℚ] E) (hunram : IsCMUnramifiedExtension E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    {cond : ℕ} (_h3 : 3 ≤ cond)
    (hcond_dvd_E : cond ∣ (NumberField.discr E).natAbs)
    (hartin : IsArtinFrobeniusLift H_sub cond)
    (K_ord : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    (hunif : jetAvg ιK (cmInflatedSubgroup ιK) K_ord K_ord ν =
      krUniformFiniteJet D hD ιK K_ord K_ord ν)
    (habel : krUniformFiniteJet D hD ιK K_ord K_ord ν = krLayerCakeSum D hD ιK K_ord ν) :
    IsArtinJetDecomposition D hD ιK H_sub cond K_ord ν := by
  classical
  have _ := And.intro hunram hν_pos
  obtain ⟨w₀, hw₀, hw₀_sum⟩ := exists_sorted_reflex_weight ιK cond K_ord ν
  refine exists_artinJetDecomposition_of_zeroMean_bound D hD ιK H_sub cond K_ord ν hw₀ ?_
  rw [← habel, ← hunif, hw₀_sum]
  have hdiscr_neg : NumberField.discr K < 0 := by
    obtain ⟨m, rfl⟩ := hodd
    rw [hdiscr]
    omega
  obtain ⟨artinRep, _, hmul, _, hfrob_pull⟩ := hartin
  let g_rep (p i : ℕ) : E ≃ₐ[ℚ] E :=
    if hcop : Nat.Coprime p cond then artinRep ((ZMod.unitOfCoprime p hcop) ^ i) else 1
  have hg_rep : ∀ {p : ℕ} (hcop : Nat.Coprime p cond) (i : ℕ),
      g_rep p i = artinRep ((ZMod.unitOfCoprime p hcop) ^ i) := fun hcop _ ↦ dite_eq_left hcop
  let off_pi (p i : ℕ) : Bool := if g_rep p i ∈ cmInflatedSubgroup ιK then false else true
  have hoff : ∀ p i, (off_pi p i = true) ↔ g_rep p i ∉ cmInflatedSubgroup ιK := fun p i ↦ by
    dsimp only [off_pi]
    split_ifs with h
    · exact ⟨False.elim, fun hc ↦ absurd h hc⟩
    · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  rcases lt_or_ge 2 (descendedCmDegree ιK H_sub) with hd3 | hd2
  · exact jetAvg_diff_bound_of_ge_three hdiscr_neg ιK hH_sub hd3 hcond_dvd_E hmul hfrob_pull
      hg_rep hoff K_ord ν
  · set N_E := (NumberField.discr E).natAbs
    have hNE_pos : 1 ≤ N_E := Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)
    set d := (cmSet ιK).card
    set h := (subSet H_sub).card
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (subSet_pos H_sub)
    have hd_le_2h : (d : ℝ) ≤ 2 * (h : ℝ) := by
      exact_mod_cast (by nlinarith [(card_cm_mul ιK hH_sub).2] : d ≤ 2 * h)
    have hram_4 : (K_ord : ℝ) * (Real.log 2 + Real.log (N_E : ℝ)) ≤
        4 * (K_ord : ℝ) * Real.log (((N_E + 2 : ℕ) : ℝ)) := by
      have h1 : Real.log 2 ≤ Real.log (((N_E + 2 : ℕ) : ℝ)) :=
        (Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ≤ 3)).trans
          (Real.log_le_log (by norm_num) (Nat.cast_le.mpr (by omega : 3 ≤ N_E + 2)))
      have h2 := Real.log_le_log (Nat.cast_pos.mpr hNE_pos)
        (Nat.cast_le.mpr (Nat.le_add_right N_E 2))
      nlinarith [log_nat_nonneg (N_E + 2)]
    refine ((coprime_jetAvg_diff_le_slice_abs hdiscr_neg ιK hH_sub hcond_dvd_E hmul hfrob_pull
      hg_rep hoff ν (fun _ ↦ le_rfl) fun k _ T_k _ _ ↦ ?_).trans_eq
        (by rw [sum_const_zero, add_zero])).trans (add_le_add_left hram_4 _)
    have hAk_le : (∑ p ∈ (range (K_ord / k + 1)).filter (fun p ↦ p.Prime ∧ p.Coprime cond),
        ∑ i ∈ Icc 1 (K_ord / k), if p ^ i ≤ K_ord / k ∧ off_pi p i = true then
          2 * Real.log (p : ℝ) * ((((subSet H_sub).filter
            (fun u ↦ u⁻¹ * cmReflexPartner ιK 1 (g_rep p i) ∈ T_k)).card : ℝ) / (h : ℝ)) else 0) ≤
        2 * ((2 * (T_k.card : ℝ) / (d : ℝ)) *
          ∑ p ∈ (range (K_ord / k + 1)).filter (fun p ↦ p.Prime ∧ p.Coprime cond),
            ∑ i ∈ Icc 1 (K_ord / k),
              if p ^ i ≤ K_ord / k ∧ off_pi p i = true then Real.log (p : ℝ) else 0) := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun p _ ↦ ?_
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      split_ifs
      · have hcR : ((((subSet H_sub).filter
            (fun u ↦ u⁻¹ * cmReflexPartner ιK 1 (g_rep p i) ∈ T_k)).card : ℝ)) ≤ (T_k.card : ℝ) :=
          Nat.cast_le.mpr (card_le_card_of_injOn (fun u ↦ u⁻¹ * cmReflexPartner ιK 1 (g_rep p i))
            (fun _ hu ↦ (mem_filter.mp hu).2)
            (fun _ _ _ _ heq ↦ inv_injective (mul_right_cancel heq)))
        have hrat : ((((subSet H_sub).filter
            (fun u ↦ u⁻¹ * cmReflexPartner ιK 1 (g_rep p i) ∈ T_k)).card : ℝ) / (h : ℝ)) ≤
            2 * (T_k.card : ℝ) / (d : ℝ) := by
          rw [div_le_div_iff₀ hh_pos hd_pos]
          nlinarith only [hcR, hd_le_2h]
        exact (mul_le_mul_of_nonneg_left hrat
          (mul_nonneg zero_le_two (log_nat_nonneg p))).trans_eq (by ring)
      · rw [mul_zero, mul_zero]
    have hBM : (2 * (T_k.card : ℝ) / (d : ℝ)) *
        (∑ p ∈ (range (K_ord / k + 1)).filter (fun p ↦ p.Prime ∧ p.Coprime cond),
          ∑ i ∈ Icc 1 (K_ord / k),
            if p ^ i ≤ K_ord / k ∧ off_pi p i = true then Real.log (p : ℝ) else 0) ≤
        (2 / (d : ℝ)) * (T_k.card : ℝ) * coprimeChebyshevSum cond (K_ord / k) := by
      rw [show (2 / (d : ℝ)) * (T_k.card : ℝ) = 2 * (T_k.card : ℝ) / (d : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left offCm_prime_sum_le_coprimeChebyshevSum
        (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hd_pos.le)
    linarith only [hAk_le, hBM]

/-! ### 5. Equianharmonic Cyclotomic Ground Witness and Ramified-Error Sharpness -/

/-- **Ground Non-Vacuity Witness on `QuadNeg3 ↪ CyclotomicField 12 ℚ`**: instantiates
`isArtinJetDecomposition_of_artinLift` at `D = 3`, `cond = 3`, `H_sub = cmInflatedSubgroup ιK`,
  `K_ord = 2`, and
`ν = fun _ ↦ 1` unconditionally under standard Lean axioms. -/
private theorem cyclotomicTwelve_artinJetDecomposition_witness :
    let E := CyclotomicField 12 ℚ
    let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
    let _instAb : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {12} ℚ E
    let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
    ∃ (hD3 : Int.IsFundamentalDiscr (-(3 : ℤ))) (ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] E),
      IsCMUnramifiedExtension E ∧
      IsArtinJetDecomposition 3 hD3 ιK (cmInflatedSubgroup ιK) 3 2 (fun _ ↦ 1) := by
  let E := CyclotomicField 12 ℚ
  let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
  let _instAb : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {12} ℚ E
  let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
  obtain ⟨hD3, ιK, hdiscr3, _, hunram, _⟩ := cyclotomicTwelve_cmProps
  have hcond3 : 3 ∣ (NumberField.discr E).natAbs := three_dvd_discr_cyclotomicTwelve
  have hartin3 : IsArtinFrobeniusLift (cmInflatedSubgroup ιK) 3 :=
    isArtinFrobeniusLift_cyclotomicTwelve ιK
  have hjet0 : jetAvg ιK (cmInflatedSubgroup ιK) 2 2 (fun _ ↦ 1) = 0 :=
    jetAvg_vanish (by
      rw [hdiscr3]
      norm_num) ιK le_rfl 2 2 fun _ _ ↦ by norm_num
  have hunif0 : krUniformFiniteJet 3 hD3 ιK 2 2 (fun _ ↦ 1) = 0 :=
    sum_eq_zero fun p hp ↦ sum_eq_zero fun i hi ↦ by
      have hpow2 := le_trans (mem_filter.mp hp).2.two_le
        (Nat.le_self_pow (Nat.ne_of_gt (mem_Icc.mp hi).1) p)
      rw [sum_eq_zero fun _ _ ↦ by
        rw [Nat.sub_eq_zero_of_le (Nat.div_le_of_le_mul (by simpa using hpow2)), Nat.cast_zero],
        mul_zero, mul_zero]
  have hlayer0 : krLayerCakeSum 3 hD3 ιK 2 (fun _ ↦ 1) = 0 :=
    mul_eq_zero_of_right _ (sum_eq_zero fun _ _ ↦ sum_eq_zero fun k hk ↦ by
      dsimp only at hk
      rw [show k = 2 by
        obtain ⟨_, _⟩ := mem_Icc.mp hk
        omega]
      exact sum_eq_zero fun _ hp ↦ absurd (mem_filter.mp hp).2.two_le
        (by linarith [mem_range.mp (mem_filter.mp hp).1]))
  exact ⟨hD3, ιK, hunram, isArtinJetDecomposition_of_artinLift hD3 ⟨1,
    by ring⟩ hdiscr3 ιK hunram le_rfl le_rfl
    hcond3 hartin3 2 (fun _ _ ↦ le_rfl) (hjet0.trans hunif0.symm)
    (hunif0.trans hlayer0.symm)⟩

/-- **Sharpness of `ramifiedJetErr`**: whenever `|jetAvg - krLayerCakeSum|` strictly exceeds
`(2 / |cmSet|) * ∑ τ ∈ cmSet ιK, coprimeLayerFunctional`, no weight `cosetWeight` bounded by
`2 / |cmSet|` can realize the Artin character-coset identity with `ramifiedJetErr = 0`. -/
theorem not_zero_ramifiedErr_of_large_gap.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [IsCMField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (cond : ℕ) (K_ord : ℕ)
    (ν : (E ≃ₐ[ℚ] E) → ℕ)
    (hgap : (2 / ((cmSet ιK).card : ℝ)) *
        ∑ τ ∈ cmSet ιK, coprimeLayerFunctional ιK cond K_ord ν τ <
      |jetAvg ιK H_sub K_ord K_ord ν - krLayerCakeSum D hD ιK K_ord ν|) :
    ¬ ∃ cosetWeight : ZMod cond → (E ≃ₐ[ℚ] E) → ℝ,
      (∀ (z : ZMod cond) (τ : E ≃ₐ[ℚ] E), |cosetWeight z τ| ≤ 2 / ((cmSet ιK).card : ℝ)) ∧
      jetAvg ιK H_sub K_ord K_ord ν - krLayerCakeSum D hD ιK K_ord ν =
        ∑ τ ∈ cmSet ιK, ∑ k ∈ Icc (ν τ + 1) K_ord,
          ∑ p ∈ (range (K_ord / k + 1)).filter (fun p ↦ p.Prime ∧ Nat.Coprime p cond),
            ∑ i ∈ Icc 1 (K_ord / k),
              if p ^ i ≤ K_ord / k then
                cosetWeight ((p : ZMod cond) ^ i) τ * Real.log (p : ℝ)
              else 0 := by
  rintro ⟨cw, hcw, heq⟩
  refine not_le_of_gt hgap ?_
  rw [heq, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun τ _ ↦ ?_)
  rw [coprimeLayerFunctional_def, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ ↦ ?_)
  rw [coprimeChebyshevSum_def, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ ↦ ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ ↦ ?_)
  split_ifs
  · rw [abs_mul, abs_of_nonneg (log_nat_nonneg p)]
    exact mul_le_mul_of_nonneg_right (hcw _ τ) (log_nat_nonneg p)
  · rw [abs_zero, mul_zero]

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ArtinReciprocityDecomp
