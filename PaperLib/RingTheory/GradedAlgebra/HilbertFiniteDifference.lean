module

public import PaperLib.NumberTheory.DiophantineApproximation.HilbertBezout
public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Hilbert
public import Mathlib.Algebra.Group.ForwardDiff

import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Hilbert Functions, Iterated Forward Differences, and Graded Free-Module Rank

This module develops iterated forward-difference vanishing for Hilbert functions of homogeneous
ideals containing a nonzero homogeneous polynomial in `K[X₀, ..., X_{n-1}]` (`2 ≤ n`), graded
pieces and coordinate filtrations for graded submodules `N ≤ (Fin r → K[X₀, ..., X_{n-1}])`, and
a divisibility criterion recovering the rank `r` from eventual divisibility of the graded-piece
dimensions `Module.finrank K (N_m)`.

## Main declarations

* `MvPolynomial.fwdDiff_iter_choose_eq_zero_of_lt`, `MvPolynomial.fwdDiff_iter_multichoose_fin`:
  iterated forward-difference identities for integer binomial coefficients and multichoose
  polynomials.
* `MvPolynomial.hilbertFunction_anti`, `MvPolynomial.fwdDiff_hilbertFunction_eq_zero`:
  antitonicity of `MvPolynomial.hilbertFunction` and eventual `(n - 1)`-st forward-difference
  vanishing for homogeneous ideals containing a nonzero homogeneous form.
* `MvPolynomial.homogeneousComponentPi`, `MvPolynomial.IsGradedPiSubmodule`,
  `MvPolynomial.isGradedPiSubmodule_span`, `MvPolynomial.homogeneousSubmodulePi`,
  `MvPolynomial.gradedPiece`, `MvPolynomial.tailFiltrationSubmodule`,
  `MvPolynomial.filtrationIdeal`, `MvPolynomial.isHomogeneous_filtrationIdeal`:
  coordinatewise homogeneous decomposition, graded submodules of finite free `S`-modules, and
  canonical filtration ideals.
* `MvPolynomial.finrank_gradedPiece_add_sum_hilbertFunction`,
  `MvPolynomial.intCast_finrank_gradedPiece_eq`, `MvPolynomial.fwdDiff_finrank_gradedPiece_eq_rank`,
  `MvPolynomial.dvd_rank_of_dvd_finrank_gradedPiece`: exact rank-Hilbert telescoping formula and
  divisibility extraction via `(n - 1)`-st forward differences, plus explicit rational witnesses.
-/

public section

open Finset Filter Topology
open scoped fwdDiff

attribute [local instance] MvPolynomial.gradedAlgebra

namespace MvPolynomial

/-! ### 1. Forward differences of binomial coefficients and Hilbert functions -/

section ForwardDiffHilbert

private lemma coe_decompose_eq_homogeneousComponent' {σ R : Type*} [CommRing R]
    (F : MvPolynomial σ R) (m : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule σ R) F m : MvPolynomial σ R) =
      homogeneousComponent m F := by
  rw [← DirectSum.Decomposition.decompose'_eq]
  exact MvPolynomial.decomposition.decompose'_apply F m

/-- Any forward difference of order `k > j` kills `x ↦ (x.choose j : ℤ)`. -/
theorem fwdDiff_iter_choose_eq_zero_of_lt {j k : ℕ} (hjk : j < k) :
    (Δ_[(1 : ℕ)])^[k] (fun x : ℕ ↦ (x.choose j : ℤ)) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
  rw [show j + d + 1 = d + 1 + j by omega, Function.iterate_add_apply, Function.iterate_succ_apply]
  have hj : (Δ_[(1 : ℕ)])^[j] (fun x : ℕ ↦ (x.choose j : ℤ)) = fun _ ↦ (1 : ℤ) := by
    have h0 := fwdDiff_iter_choose (R := ℤ) 0 j
    simpa only [add_zero, Nat.choose_zero_right, Nat.cast_one] using h0
  rw [hj, fwdDiff_const]
  clear hjk
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    simp [fwdDiff]

/-- The `(n - 1)`-st forward difference of `t ↦ (n.multichoose t : ℤ)` equals `1` everywhere
whenever `1 ≤ n`. -/
theorem fwdDiff_iter_multichoose_fin {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (Δ_[(1 : ℕ)])^[n - 1] (fun t : ℕ ↦ (n.multichoose t : ℤ)) m = 1 := by
  have hfun : (fun t : ℕ ↦ (n.multichoose t : ℤ)) =
      fun t : ℕ ↦ ((t + (n - 1)).choose (n - 1) : ℤ) := by
    funext t
    rw [Nat.multichoose_eq, show n + t - 1 = t + (n - 1) by omega, Nat.choose_symm_add]
  rw [hfun, fwdDiff_iter_comp_add (1 : ℕ) (fun x : ℕ ↦ (x.choose (n - 1) : ℤ)) (n - 1) (n - 1) m]
  have h0 := fwdDiff_iter_choose (R := ℤ) 0 (n - 1)
  simp only [add_zero, Nat.choose_zero_right, Nat.cast_one] at h0
  rw [h0]

/-- Antitonicity of `MvPolynomial.hilbertFunction`: larger ideals have smaller Hilbert functions. -/
theorem hilbertFunction_anti {σ K : Type*} [Field K] [Finite σ]
    {I J : Ideal (MvPolynomial σ K)} (hIJ : I ≤ J) (t : ℕ) :
    hilbertFunction J t ≤ hilbertFunction I t := by
  have _ : FiniteDimensional K (homogeneousSubmodule σ K t) :=
    TauCeti.homogeneousSubmodule_moduleFinite t
  have hle : idealHomogeneousSubmodule I t ≤ idealHomogeneousSubmodule J t :=
    fun f hf ↦ hIJ hf
  have hI := Submodule.finrank_quotient_add_finrank (idealHomogeneousSubmodule I t)
  have hJ := Submodule.finrank_quotient_add_finrank (idealHomogeneousSubmodule J t)
  have hmono := Submodule.finrank_mono hle
  rw [← hilbertFunction_def] at hI hJ
  omega

private lemma isHomogeneous_zero_eq_C {σ R : Type*} [CommRing R] {f : MvPolynomial σ R}
    (hf : f.IsHomogeneous 0) : f = C (f.coeff 0) := by
  classical
  ext s
  by_cases hs : s = 0
  · subst hs; simp
  · have hfs : f.coeff s = 0 := by
      by_contra hne
      have hdeg : (s.sum fun _ k ↦ k) = 0 := by
        simpa [Finsupp.weight_apply] using hf hne
      rw [Finsupp.sum, Finset.sum_eq_zero_iff] at hdeg
      exact hs (Finsupp.ext fun i ↦ if hi : i ∈ s.support then hdeg i hi else
        Finsupp.notMem_support_iff.mp hi)
    rw [hfs, coeff_C]
    exact (ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hs).symm

private lemma tendsto_choose_mul_factorial_div_pow_zero {k M : ℕ} (hkM : k ≤ M) :
    Tendsto (fun t : ℕ ↦ ((t.choose k : ℝ) * (M.factorial : ℝ)) / (t : ℝ) ^ M)
      atTop (𝓝 (if k = M then 1 else 0)) := by
  have hmain : Tendsto (fun t : ℕ ↦ ((t.choose k : ℝ) * (k.factorial : ℝ)) / (t : ℝ) ^ k)
      atTop (𝓝 1) := by
    have hprod : Tendsto (fun t : ℕ ↦ ∏ j ∈ range k, (1 - (j : ℝ) * (t : ℝ)⁻¹))
        atTop (𝓝 (∏ _j ∈ range k, (1 : ℝ))) :=
      tendsto_finsetProd _ fun j _ ↦ by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
    have hev : (fun t : ℕ ↦ ∏ j ∈ range k, (1 - (j : ℝ) * (t : ℝ)⁻¹)) =ᶠ[atTop]
        (fun t : ℕ ↦ ((t.choose k : ℝ) * (k.factorial : ℝ)) / (t : ℝ) ^ k) := by
      filter_upwards [eventually_ge_atTop (k + 1)] with t ht
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdesc : ((t.choose k : ℝ) * (k.factorial : ℝ)) = (t.descFactorial k : ℝ) := by
        exact_mod_cast (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose t k).symm
      have hdesc_prod : (t.descFactorial k : ℝ) = ∏ j ∈ range k, ((t : ℝ) - (j : ℝ)) := by
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        refine prod_congr rfl fun j hj ↦ ?_
        have hjk : j < k := mem_range.mp hj
        exact_mod_cast Nat.cast_sub (by omega : j ≤ t)
      rw [hdesc, hdesc_prod, show (t : ℝ) ^ k = ∏ _j ∈ range k, (t : ℝ) by
        rw [prod_const, card_range], ← prod_div_distrib]
      refine prod_congr rfl fun j _ ↦ ?_
      field_simp [ht0]
    simpa using hprod.congr' hev
  by_cases hkm : k = M
  · subst hkm; simpa using hmain
  · simp only [hkm, ↓reduceIte]
    have hklt : k < M := lt_of_le_of_ne hkM hkm
    have hinv : Tendsto (fun t : ℕ ↦ ((t : ℝ) ^ (M - k))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hmul := (hmain.mul_const ((M.factorial : ℝ) / (k.factorial : ℝ))).mul hinv
    have hev : (fun t : ℕ ↦ (((t.choose k : ℝ) * (k.factorial : ℝ)) / (t : ℝ) ^ k) *
        ((M.factorial : ℝ) / (k.factorial : ℝ)) * ((t : ℝ) ^ (M - k))⁻¹) =ᶠ[atTop]
        (fun t : ℕ ↦ ((t.choose k : ℝ) * (M.factorial : ℝ)) / (t : ℝ) ^ M) := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [show (t : ℝ) ^ M = (t : ℝ) ^ k * (t : ℝ) ^ (M - k) by
        rw [← pow_add, Nat.add_sub_of_le hkM]]
      field_simp [ht0, hk0]
    simpa using hmul.congr' hev

/-- If a homogeneous ideal `J ⊆ K[X₀, ..., X_{n-1}]` (`2 ≤ n`) contains a nonzero homogeneous
polynomial, then the `(n - 1)`-st forward difference of `t ↦ (hilbertFunction J t : ℤ)` vanishes
for all sufficiently large `m`. -/
theorem fwdDiff_hilbertFunction_eq_zero {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (J : Ideal (MvPolynomial (Fin n) K)) (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    {H₀ : MvPolynomial (Fin n) K} (hH₀_mem : H₀ ∈ J) (hH₀_ne : H₀ ≠ 0)
    {d₀ : ℕ} (hH₀_deg : H₀.IsHomogeneous d₀) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (Δ_[(1 : ℕ)])^[n - 1] (fun t : ℕ ↦ (hilbertFunction J t : ℤ)) m = 0 := by
  by_cases hd0 : d₀ = 0
  · subst hd0
    have hc : H₀ = C (H₀.coeff 0) := isHomogeneous_zero_eq_C hH₀_deg
    have hc_ne : H₀.coeff 0 ≠ 0 := fun h0 ↦ hH₀_ne (by rw [hc, h0, map_zero])
    have h1 : (1 : MvPolynomial (Fin n) K) ∈ J := by
      have hmul : (C ((H₀.coeff 0)⁻¹) : MvPolynomial (Fin n) K) * C (H₀.coeff 0) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]
      rw [← hc] at hmul
      rw [← hmul]
      exact J.mul_mem_left _ hH₀_mem
    have htop : J = ⊤ := Ideal.eq_top_of_isUnit_mem J h1 isUnit_one
    have hhilb : ∀ t, hilbertFunction J t = 0 := fun t ↦ by
      have hid : idealHomogeneousSubmodule J t = ⊤ := by
        ext f
        simp [mem_idealHomogeneousSubmodule_iff, htop]
      rw [hilbertFunction_def]
      have _ : Subsingleton (GradedQuotient J t) :=
        Submodule.Quotient.subsingleton_iff.mpr hid
      exact Module.finrank_zero_of_subsingleton
    refine ⟨0, fun m _ ↦ ?_⟩
    simp [hhilb, fwdDiff_iter_eq_sum_shift]
  · have hd1 : 1 ≤ d₀ := Nat.pos_of_ne_zero hd0
    obtain ⟨m, t₀, c, hc⟩ :=
      (isEventuallyBinomCombo_def _).mp (isEventuallyBinomCombo_hilbertFunction J hJ)
    by_cases hex : ∃ k ∈ range (m + 1), n - 1 ≤ k ∧ c k ≠ 0
    · exfalso
      let S := (range (m + 1)).filter (fun k ↦ n - 1 ≤ k ∧ c k ≠ 0)
      have hSne : S.Nonempty := by
        obtain ⟨k, hkr, hkn, hkc⟩ := hex
        exact ⟨k, mem_filter.mpr ⟨hkr, hkn, hkc⟩⟩
      let M := S.max' hSne
      have hM_mem : M ∈ S := max'_mem S hSne
      have hM_range : M ∈ range (m + 1) := (mem_filter.mp hM_mem).1
      have hM_ge : n - 1 ≤ M := (mem_filter.mp hM_mem).2.1
      have hM_ne : c M ≠ 0 := (mem_filter.mp hM_mem).2.2
      have hM_le : M ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hM_range)
      have hc_hi : ∀ k ∈ range (m + 1), M < k → c k = 0 := fun k hkr hkgt ↦ by
        by_contra hkc
        have hkS : k ∈ S := mem_filter.mpr ⟨hkr, by omega, hkc⟩
        have hkle : k ≤ M := le_max' S k hkS
        omega
      have hlim_sum : Tendsto (fun t : ℕ ↦
          ∑ k ∈ range (M + 1), (c k : ℝ) *
            (((t.choose k : ℝ) * (M.factorial : ℝ)) / (t : ℝ) ^ M))
          atTop (𝓝 (∑ k ∈ range (M + 1), (c k : ℝ) * (if k = M then (1 : ℝ) else 0))) :=
        tendsto_finsetSum _ fun k hk ↦
          tendsto_const_nhds.mul (tendsto_choose_mul_factorial_div_pow_zero
            (Nat.lt_succ_iff.mp (mem_range.mp hk)))
      have hsum_val : ∑ k ∈ range (M + 1), (c k : ℝ) * (if k = M then (1 : ℝ) else 0) =
          (c M : ℝ) := by
        rw [sum_eq_single M (fun k _ hkm ↦ by simp [hkm]) (fun hnm ↦ by
          exfalso; exact hnm (mem_range.mpr (Nat.lt_succ_self M)))]
        simp
      have hev : (fun t : ℕ ↦ ∑ k ∈ range (M + 1), (c k : ℝ) *
            (((t.choose k : ℝ) * (M.factorial : ℝ)) / (t : ℝ) ^ M)) =ᶠ[atTop]
          (fun t : ℕ ↦ (hilbertFunction J t : ℝ) * (M.factorial : ℝ) / (t : ℝ) ^ M) := by
        filter_upwards [eventually_ge_atTop (max t₀ 1)] with t ht
        have ht0 : t₀ ≤ t := le_trans (le_max_left _ _) ht
        have hcast : (hilbertFunction J t : ℝ) =
            ∑ k ∈ range (m + 1), (c k : ℝ) * (t.choose k : ℝ) := by
          exact_mod_cast hc t ht0
        rw [hcast, ← sum_subset (range_mono (Nat.succ_le_succ hM_le))]
        · rw [sum_mul, sum_div]
          refine sum_congr rfl fun k _ ↦ ?_
          ring
        · intro k hkr hkM
          have hklt : M < k := by
            rw [mem_range] at hkr hkM
            omega
          simp [hc_hi k hkr hklt]
      have hlimJ : Tendsto (fun t : ℕ ↦
          (hilbertFunction J t : ℝ) * (M.factorial : ℝ) / (t : ℝ) ^ M)
          atTop (𝓝 (c M : ℝ)) := by
        rw [hsum_val] at hlim_sum
        exact hlim_sum.congr' hev
      have hspan_le : Ideal.span {H₀} ≤ J :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hH₀_mem)
      have hdim_span := hasHilbertDimDeg_span_singleton_fin hn hH₀_deg hH₀_ne hd1
      have hspan_tend := hdim_span.tendsto
      have hM_gt : n - 2 < M := by omega
      have hinv : Tendsto (fun t : ℕ ↦ ((t : ℝ) ^ (M - (n - 2)))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ)))
      have hprod_span := (hspan_tend.mul_const
        ((M.factorial : ℝ) / ((n - 2).factorial : ℝ))).mul hinv
      have hev_span : (fun t : ℕ ↦
          ((hilbertFunction (Ideal.span {H₀}) t : ℝ) * ((n - 2).factorial : ℝ) /
            (t : ℝ) ^ (n - 2)) *
            ((M.factorial : ℝ) / ((n - 2).factorial : ℝ)) *
              ((t : ℝ) ^ (M - (n - 2)))⁻¹) =ᶠ[atTop]
          (fun t : ℕ ↦
            (hilbertFunction (Ideal.span {H₀}) t : ℝ) * (M.factorial : ℝ) / (t : ℝ) ^ M) := by
        filter_upwards [eventually_ge_atTop 1] with t ht
        have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hfn : ((n - 2).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2))
        rw [show (t : ℝ) ^ M = (t : ℝ) ^ (n - 2) * (t : ℝ) ^ (M - (n - 2)) by
          rw [← pow_add, Nat.add_sub_of_le hM_gt.le]]
        field_simp [ht0, hfn]
      have hlim_span0 : Tendsto (fun t : ℕ ↦
          (hilbertFunction (Ideal.span {H₀}) t : ℝ) * (M.factorial : ℝ) / (t : ℝ) ^ M)
          atTop (𝓝 0) := by
        simpa using hprod_span.congr' hev_span
      have hle_real : ∀ t : ℕ,
          (hilbertFunction J t : ℝ) * (M.factorial : ℝ) / (t : ℝ) ^ M ≤
            (hilbertFunction (Ideal.span {H₀}) t : ℝ) * (M.factorial : ℝ) / (t : ℝ) ^ M := by
        intro t
        have hnat : hilbertFunction J t ≤ hilbertFunction (Ideal.span {H₀}) t :=
          hilbertFunction_anti hspan_le t
        have hfac : (0 : ℝ) ≤ (M.factorial : ℝ) / (t : ℝ) ^ M := by positivity
        simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hnat : (hilbertFunction J t : ℝ) ≤ _) hfac
      have hge0_real : ∀ t : ℕ,
          (0 : ℝ) ≤ (hilbertFunction J t : ℝ) * (M.factorial : ℝ) / (t : ℝ) ^ M := fun t ↦ by
        positivity
      have hcM_le : (c M : ℝ) ≤ 0 :=
        le_of_tendsto_of_tendsto hlimJ hlim_span0 (Eventually.of_forall hle_real)
      have hcM_ge : (0 : ℝ) ≤ (c M : ℝ) :=
        ge_of_tendsto hlimJ (Eventually.of_forall hge0_real)
      have hcM_zero : (c M : ℝ) = 0 := le_antisymm hcM_le hcM_ge
      have hcM_int : c M = 0 := by exact_mod_cast hcM_zero
      exact hM_ne hcM_int
    · push Not at hex
      refine ⟨t₀, fun m' hm' ↦ ?_⟩
      let polySeq : ℕ → ℤ := fun t ↦ ∑ k ∈ range (m + 1), c k * (t.choose k : ℤ)
      have heq_on : (Δ_[(1 : ℕ)])^[n - 1] (fun t : ℕ ↦ (hilbertFunction J t : ℤ)) m' =
          (Δ_[(1 : ℕ)])^[n - 1] polySeq m' := by
        rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
        refine sum_congr rfl fun j _ ↦ ?_
        congr 1
        exact hc (m' + j • 1) (by omega)
      rw [heq_on]
      have hpoly_eq : polySeq = ∑ k ∈ range (m + 1), fun t : ℕ ↦ c k * (t.choose k : ℤ) := by
        funext t
        simp [polySeq]
      rw [hpoly_eq, fwdDiff_iter_finsetSum]
      simp only [Finset.sum_apply]
      refine sum_eq_zero fun k hk ↦ ?_
      have hc_smul : (fun t : ℕ ↦ c k * (t.choose k : ℤ)) =
          c k • (fun t : ℕ ↦ (t.choose k : ℤ)) := rfl
      rw [hc_smul, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hkn : n - 1 ≤ k
      · simp [hex k hk hkn]
      · have hlt : k < n - 1 := by omega
        rw [fwdDiff_iter_choose_eq_zero_of_lt hlt, Pi.zero_apply, mul_zero]

end ForwardDiffHilbert

/-! ### 2. Graded submodules of free polynomial modules and coordinate filtrations -/

section GradedPiSubmodule

/-- Coordinatewise degree-`m` homogeneous projection `(Fin r → S) →ₗ[R] (Fin r → S)`. -/
noncomputable def homogeneousComponentPi (σ R : Type*) [CommRing R] (r m : ℕ) :
    (Fin r → MvPolynomial σ R) →ₗ[R] (Fin r → MvPolynomial σ R) where
  toFun f j := homogeneousComponent m (f j)
  map_add' f g := funext fun j ↦ map_add _ (f j) (g j)
  map_smul' c f := funext fun j ↦ by
    change homogeneousComponent m (c • f j) = c • homogeneousComponent m (f j)
    rw [map_smul]

/-- Coordinatewise evaluation of `MvPolynomial.homogeneousComponentPi`. -/
@[simp, grind =]
theorem homogeneousComponentPi_apply {σ R : Type*} [CommRing R] {r : ℕ}
    (m : ℕ) (f : Fin r → MvPolynomial σ R) (j : Fin r) :
    homogeneousComponentPi σ R r m f j = homogeneousComponent m (f j) := by rfl

/-- A submodule `N ≤ (Fin r → MvPolynomial σ R)` is **graded** if it is closed under
coordinatewise `homogeneousComponent m` for every degree `m : ℕ`. -/
def IsGradedPiSubmodule {σ R : Type*} [CommRing R] {r : ℕ}
    (N : Submodule (MvPolynomial σ R) (Fin r → MvPolynomial σ R)) : Prop :=
  ∀ m : ℕ, ∀ f ∈ N, homogeneousComponentPi σ R r m f ∈ N

/-- Definitional unfolding of `MvPolynomial.IsGradedPiSubmodule`. -/
theorem isGradedPiSubmodule_def {σ R : Type*} [CommRing R] {r : ℕ}
    (N : Submodule (MvPolynomial σ R) (Fin r → MvPolynomial σ R)) :
    IsGradedPiSubmodule N =
      (∀ m : ℕ, ∀ f ∈ N, homogeneousComponentPi σ R r m f ∈ N) := by rfl

/-- Equivalence characterization of `MvPolynomial.IsGradedPiSubmodule`. -/
@[grind =]
theorem isGradedPiSubmodule_iff {σ R : Type*} [CommRing R] {r : ℕ}
    (N : Submodule (MvPolynomial σ R) (Fin r → MvPolynomial σ R)) :
    IsGradedPiSubmodule N ↔
      ∀ m : ℕ, ∀ f ∈ N, (fun j ↦ homogeneousComponent m (f j)) ∈ N := by
  simp only [isGradedPiSubmodule_def]
  exact Iff.rfl

/-- Any submodule spanned over `S = MvPolynomial σ R` by a set `G` of coordinatewise
equi-homogeneous vectors (`∀ g ∈ G, ∃ d, ∀ j, (g j).IsHomogeneous d`) is graded. -/
theorem isGradedPiSubmodule_span {σ R : Type*} [CommRing R] {r : ℕ}
    {G : Set (Fin r → MvPolynomial σ R)}
    (hG : ∀ g ∈ G, ∃ d : ℕ, ∀ j : Fin r, (g j).IsHomogeneous d) :
    IsGradedPiSubmodule (Submodule.span (MvPolynomial σ R) G) := by
  intro m f hf
  revert m
  induction hf using Submodule.span_induction with
  | mem g hg =>
    intro m
    obtain ⟨d, hd⟩ := hG g hg
    by_cases hdm : d ≤ m
    · have heq : homogeneousComponentPi σ R r m g =
          homogeneousComponent (m - d) (1 : MvPolynomial σ R) • g := by
        funext j
        simp only [homogeneousComponentPi_apply, Pi.smul_apply, smul_eq_mul]
        have hmul := (hd j).homogeneousComponent_mul_right (1 : MvPolynomial σ R) m
        simpa [one_mul, hdm] using hmul
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hg)
    · have heq : homogeneousComponentPi σ R r m g = 0 := by
        funext j
        simp only [homogeneousComponentPi_apply, Pi.zero_apply]
        have hmul := (hd j).homogeneousComponent_mul_right (1 : MvPolynomial σ R) m
        simpa [one_mul, hdm] using hmul
      rw [heq]
      exact Submodule.zero_mem _
  | zero => intro m; simp
  | add x y _ _ hx hy =>
    intro m
    rw [map_add]
    exact Submodule.add_mem _ (hx m) (hy m)
  | smul s x _ hx =>
    intro m
    classical
    rw [← DirectSum.sum_support_decompose (homogeneousSubmodule σ R) s, Finset.sum_smul, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have his :
        (DirectSum.decompose (homogeneousSubmodule σ R) s i : MvPolynomial σ R).IsHomogeneous i :=
      (mem_homogeneousSubmodule i _).mp
        (Subtype.prop (DirectSum.decompose (homogeneousSubmodule σ R) s i))
    by_cases him : i ≤ m
    · have heq : homogeneousComponentPi σ R r m
          ((DirectSum.decompose (homogeneousSubmodule σ R) s i : MvPolynomial σ R) • x) =
          (DirectSum.decompose (homogeneousSubmodule σ R) s i : MvPolynomial σ R) •
            homogeneousComponentPi σ R r (m - i) x := by
        funext j
        simp only [homogeneousComponentPi_apply, Pi.smul_apply, smul_eq_mul]
        have hmul := his.homogeneousComponent_mul_right (x j) m
        simp only [him, ↓reduceIte] at hmul
        rw [mul_comm, hmul, mul_comm]
      rw [heq]
      exact Submodule.smul_mem _ _ (hx (m - i))
    · have heq : homogeneousComponentPi σ R r m
          ((DirectSum.decompose (homogeneousSubmodule σ R) s i : MvPolynomial σ R) • x) = 0 := by
        funext j
        simp only [homogeneousComponentPi_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hmul := his.homogeneousComponent_mul_right (x j) m
        simp only [him, ↓reduceIte] at hmul
        rw [mul_comm, hmul]
      rw [heq]
      exact Submodule.zero_mem _

/-- The `R`-submodule `(Fin r → S_m)` inside `Fin r → MvPolynomial σ R`. -/
noncomputable def homogeneousSubmodulePi (σ R : Type*) [CommRing R] (r m : ℕ) :
    Submodule R (Fin r → MvPolynomial σ R) :=
  Submodule.pi Set.univ fun _ : Fin r ↦ homogeneousSubmodule σ R m

/-- Membership characterization for `MvPolynomial.homogeneousSubmodulePi`. -/
@[simp, grind =]
theorem mem_homogeneousSubmodulePi_iff {σ R : Type*} [CommRing R] {r : ℕ}
    (m : ℕ) (f : Fin r → MvPolynomial σ R) :
    f ∈ homogeneousSubmodulePi σ R r m ↔ ∀ j : Fin r, (f j).IsHomogeneous m := by
  simp [homogeneousSubmodulePi, Submodule.mem_pi, mem_homogeneousSubmodule]

/-- The degree-`m` homogeneous piece `N_m` of an `S`-submodule `N ≤ (Fin r → S)`, realized as
an `R`-submodule of `Fin r → S`. -/
noncomputable def gradedPiece {σ R : Type*} [CommRing R] {r : ℕ}
    (N : Submodule (MvPolynomial σ R) (Fin r → MvPolynomial σ R)) (m : ℕ) :
    Submodule R (Fin r → MvPolynomial σ R) :=
  (N.restrictScalars R) ⊓ homogeneousSubmodulePi σ R r m

/-- Membership characterization for `MvPolynomial.gradedPiece`. -/
@[simp, grind =]
theorem mem_gradedPiece_iff {σ R : Type*} [CommRing R] {r : ℕ}
    (N : Submodule (MvPolynomial σ R) (Fin r → MvPolynomial σ R))
    (m : ℕ) (f : Fin r → MvPolynomial σ R) :
    f ∈ gradedPiece N m ↔ f ∈ N ∧ ∀ j : Fin r, (f j).IsHomogeneous m := by
  simp [gradedPiece]

/-- Every element of `MvPolynomial.gradedPiece N m` lies in `N`. -/
theorem mem_of_mem_gradedPiece {σ R : Type*} [CommRing R] {r : ℕ}
    {N : Submodule (MvPolynomial σ R) (Fin r → MvPolynomial σ R)}
    {m : ℕ} {f : Fin r → MvPolynomial σ R} (hf : f ∈ gradedPiece N m) : f ∈ N :=
  (mem_gradedPiece_iff N m f).mp hf |>.1

/-- Every coordinate of an element of `MvPolynomial.gradedPiece N m` is homogeneous of degree
`m`. -/
theorem isHomogeneous_of_mem_gradedPiece {σ R : Type*} [CommRing R] {r : ℕ}
    {N : Submodule (MvPolynomial σ R) (Fin r → MvPolynomial σ R)}
    {m : ℕ} {f : Fin r → MvPolynomial σ R} (hf : f ∈ gradedPiece N m) (j : Fin r) :
    (f j).IsHomogeneous m :=
  ((mem_gradedPiece_iff N m f).mp hf).2 j

/-- The coordinate tail-filtration submodule `F_k = {f | ∀ j < k, f j = 0}` inside
`Fin r → MvPolynomial σ R`. -/
def tailFiltrationSubmodule (σ R : Type*) [CommRing R] (r k : ℕ) :
    Submodule (MvPolynomial σ R) (Fin r → MvPolynomial σ R) where
  carrier := {f | ∀ j : Fin r, j.1 < k → f j = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  smul_mem' c _ ha j hj := by simp [ha j hj]

/-- Membership characterization for `MvPolynomial.tailFiltrationSubmodule`. -/
@[simp, grind =]
theorem mem_tailFiltrationSubmodule_iff {σ R : Type*} [CommRing R] {r : ℕ}
    (k : ℕ) (f : Fin r → MvPolynomial σ R) :
    f ∈ tailFiltrationSubmodule σ R r k ↔ ∀ j : Fin r, j.1 < k → f j = 0 := by rfl

/-- `tailFiltrationSubmodule` at `k = 0` is `⊤`. -/
@[simp]
theorem tailFiltrationSubmodule_zero (σ R : Type*) [CommRing R] (r : ℕ) :
    tailFiltrationSubmodule σ R r 0 = ⊤ := by
  ext f; simp

/-- `tailFiltrationSubmodule` at `k = r` is `⊥`. -/
@[simp]
theorem tailFiltrationSubmodule_self (σ R : Type*) [CommRing R] (r : ℕ) :
    tailFiltrationSubmodule σ R r r = ⊥ := by
  ext f
  simp only [mem_tailFiltrationSubmodule_iff, Submodule.mem_bot]
  exact ⟨fun h ↦ funext fun j ↦ h j j.2, fun h j _ ↦ congrFun h j⟩

/-- The `k`-th filtration ideal `J_k = proj_k (N ∩ F_k) ≤ S` associated to a submodule
`N ≤ (Fin r → MvPolynomial σ R)`. -/
noncomputable def filtrationIdeal {σ R : Type*} [CommRing R] {r : ℕ}
    (N : Submodule (MvPolynomial σ R) (Fin r → MvPolynomial σ R))
    (k : Fin r) : Ideal (MvPolynomial σ R) :=
  Submodule.map (LinearMap.proj k) (N ⊓ tailFiltrationSubmodule σ R r k.1)

/-- Membership characterization for `MvPolynomial.filtrationIdeal`. -/
@[simp, grind =]
theorem mem_filtrationIdeal_iff {σ R : Type*} [CommRing R] {r : ℕ}
    (N : Submodule (MvPolynomial σ R) (Fin r → MvPolynomial σ R))
    (k : Fin r) (p : MvPolynomial σ R) :
    p ∈ filtrationIdeal N k ↔
      ∃ f ∈ N, (∀ j : Fin r, j.1 < k.1 → f j = 0) ∧ f k = p := by
  rw [filtrationIdeal, Submodule.mem_map]
  simp only [Submodule.mem_inf, mem_tailFiltrationSubmodule_iff, LinearMap.proj_apply]
  exact ⟨fun ⟨f, ⟨hfN, hf0⟩, hfp⟩ ↦ ⟨f, hfN, hf0, hfp⟩,
    fun ⟨f, hfN, hf0, hfk⟩ ↦ ⟨f, ⟨hfN, hf0⟩, hfk⟩⟩

/-- For a graded submodule `N ≤ (Fin r → MvPolynomial σ R)`, every filtration ideal
`filtrationIdeal N k` is homogeneous. -/
theorem isHomogeneous_filtrationIdeal {σ R : Type*} [CommRing R] {r : ℕ}
    {N : Submodule (MvPolynomial σ R) (Fin r → MvPolynomial σ R)}
    (hN : IsGradedPiSubmodule N) (k : Fin r) :
    (filtrationIdeal N k).IsHomogeneous (homogeneousSubmodule σ R) := by
  intro m p hp
  rw [coe_decompose_eq_homogeneousComponent']
  rw [mem_filtrationIdeal_iff] at hp ⊢
  obtain ⟨f, hfN, hf_zero, hfk⟩ := hp
  refine ⟨homogeneousComponentPi σ R r m f, hN m f hfN, fun j hj ↦ ?_, ?_⟩
  · simp [hf_zero j hj]
  · simp [hfk]

end GradedPiSubmodule

/-! ### 3. Rank-Hilbert telescoping formula and forward-difference divisibility -/

section RankDivisibility

private noncomputable def homogeneousSubmodulePiEquiv (σ K : Type*) [Field K] (r m : ℕ) :
    homogeneousSubmodulePi σ K r m ≃ₗ[K] (Fin r → homogeneousSubmodule σ K m) where
  toFun f j :=
    ⟨f.1 j, (mem_homogeneousSubmodule m _).mpr ((mem_homogeneousSubmodulePi_iff m f.1).mp f.2 j)⟩
  invFun g := ⟨fun j ↦ (g j).1, (mem_homogeneousSubmodulePi_iff m _).mpr fun j ↦
    (mem_homogeneousSubmodule m _).mp (g j).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ ↦ Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem finiteDimensional_homogeneousSubmodulePi (σ K : Type*) [Field K] [Finite σ]
    (r m : ℕ) : FiniteDimensional K (homogeneousSubmodulePi σ K r m) := by
  have _ : FiniteDimensional K (homogeneousSubmodule σ K m) :=
    TauCeti.homogeneousSubmodule_moduleFinite m
  exact (homogeneousSubmodulePiEquiv σ K r m).symm.finiteDimensional

private theorem gradedPiece_le_homogeneousSubmodulePi {σ K : Type*} [Field K] {r : ℕ}
    (N : Submodule (MvPolynomial σ K) (Fin r → MvPolynomial σ K)) (m : ℕ) :
    gradedPiece N m ≤ homogeneousSubmodulePi σ K r m :=
  inf_le_right

private theorem finiteDimensional_gradedPiece {σ K : Type*} [Field K] [Finite σ] {r : ℕ}
    (N : Submodule (MvPolynomial σ K) (Fin r → MvPolynomial σ K)) (m : ℕ) :
    FiniteDimensional K (gradedPiece N m) := by
  have _ : FiniteDimensional K (homogeneousSubmodulePi σ K r m) :=
    finiteDimensional_homogeneousSubmodulePi σ K r m
  exact FiniteDimensional.of_injective
    (Submodule.inclusion (gradedPiece_le_homogeneousSubmodulePi N m))
    (Submodule.inclusion_injective _)

private noncomputable def stepProjMap {σ K : Type*} [Field K] {r : ℕ}
    (N : Submodule (MvPolynomial σ K) (Fin r → MvPolynomial σ K)) (k : Fin r) (m : ℕ) :
    gradedPiece (N ⊓ tailFiltrationSubmodule σ K r k.1) m →ₗ[K] homogeneousSubmodule σ K m where
  toFun f := ⟨f.1 k, (mem_homogeneousSubmodule m _).mpr (isHomogeneous_of_mem_gradedPiece f.2 k)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def kerStepProjMapEquiv {σ K : Type*} [Field K] {r : ℕ}
    (N : Submodule (MvPolynomial σ K) (Fin r → MvPolynomial σ K)) (k : Fin r) (m : ℕ) :
    LinearMap.ker (stepProjMap N k m) ≃ₗ[K]
      gradedPiece (N ⊓ tailFiltrationSubmodule σ K r (k.1 + 1)) m where
  toFun f := ⟨f.1.1, by
    have hfk : f.1.1 k = 0 := Subtype.ext_iff.mp ((LinearMap.mem_ker).mp f.2)
    have hfmem := f.1.2
    rw [mem_gradedPiece_iff] at hfmem ⊢
    refine ⟨⟨hfmem.1.1, fun j hj ↦ ?_⟩, hfmem.2⟩
    by_cases hjk : j.1 < k.1
    · exact (mem_tailFiltrationSubmodule_iff k.1 f.1.1).mp hfmem.1.2 j hjk
    · have heq : j = k := Fin.ext (by omega)
      subst heq
      exact hfk⟩
  invFun g := ⟨⟨g.1, by
    have hgmem := g.2
    rw [mem_gradedPiece_iff] at hgmem ⊢
    exact ⟨⟨hgmem.1.1, fun j hj ↦ (mem_tailFiltrationSubmodule_iff _ g.1).mp hgmem.1.2 j
      (Nat.lt_succ_of_lt hj)⟩, hgmem.2⟩⟩, by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    exact (mem_tailFiltrationSubmodule_iff (k.1 + 1) g.1).mp (mem_of_mem_gradedPiece g.2).2 k
      (Nat.lt_succ_self k.1)⟩
  left_inv f := Subtype.ext (Subtype.ext rfl)
  right_inv g := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma range_stepProjMap_eq {σ K : Type*} [Field K] {r : ℕ}
    {N : Submodule (MvPolynomial σ K) (Fin r → MvPolynomial σ K)}
    (hN : IsGradedPiSubmodule N) (k : Fin r) (m : ℕ) :
    LinearMap.range (stepProjMap N k m) = idealHomogeneousSubmodule (filtrationIdeal N k) m := by
  ext p
  rw [LinearMap.mem_range, mem_idealHomogeneousSubmodule_iff, mem_filtrationIdeal_iff]
  refine ⟨fun ⟨f, hfp⟩ ↦ ?_, fun ⟨g, hgN, hg0, hgk⟩ ↦ ?_⟩
  · refine ⟨f.1, (mem_of_mem_gradedPiece f.2).1, ?_, congrArg Subtype.val hfp⟩
    exact (mem_tailFiltrationSubmodule_iff k.1 f.1).mp (mem_of_mem_gradedPiece f.2).2
  · refine ⟨⟨homogeneousComponentPi σ K r m g, ?_⟩, ?_⟩
    · rw [mem_gradedPiece_iff]
      refine ⟨⟨hN m g hgN, fun j hj ↦ ?_⟩, fun j ↦ ?_⟩
      · simp [hg0 j hj]
      · exact homogeneousComponent_isHomogeneous m (g j)
    · apply Subtype.ext
      change homogeneousComponent m (g k) = p.1
      rw [hgk, homogeneousComponent_eq_self ((mem_homogeneousSubmodule m p.1).mp p.2)]

private theorem finrank_gradedPiece_filtration_step {σ K : Type*} [Field K] [Finite σ] {r : ℕ}
    {N : Submodule (MvPolynomial σ K) (Fin r → MvPolynomial σ K)}
    (hN : IsGradedPiSubmodule N) (k : Fin r) (m : ℕ) :
    Module.finrank K (idealHomogeneousSubmodule (filtrationIdeal N k) m) +
        Module.finrank K (gradedPiece (N ⊓ tailFiltrationSubmodule σ K r (k.1 + 1)) m) =
      Module.finrank K (gradedPiece (N ⊓ tailFiltrationSubmodule σ K r k.1) m) := by
  have _ : FiniteDimensional K (gradedPiece (N ⊓ tailFiltrationSubmodule σ K r k.1) m) :=
    finiteDimensional_gradedPiece _ m
  have h := LinearMap.finrank_range_add_finrank_ker (stepProjMap N k m)
  rw [range_stepProjMap_eq hN k m, (kerStepProjMapEquiv N k m).finrank_eq] at h
  exact h

/-- Exact telescoping identity between the dimension of `MvPolynomial.gradedPiece N m` and the
Hilbert functions of the coordinate filtration ideals `MvPolynomial.filtrationIdeal N k`. -/
theorem finrank_gradedPiece_add_sum_hilbertFunction {σ K : Type*} [Field K] [Fintype σ] {r : ℕ}
    {N : Submodule (MvPolynomial σ K) (Fin r → MvPolynomial σ K)}
    (hN : IsGradedPiSubmodule N) (m : ℕ) :
    Module.finrank K (gradedPiece N m) +
        ∑ k : Fin r, hilbertFunction (filtrationIdeal N k) m =
      r * (Fintype.card σ).multichoose m := by
  have hsum_ideal : ∀ t : ℕ, (ht : t ≤ r) →
      Module.finrank K (gradedPiece N m) =
        Module.finrank K (gradedPiece (N ⊓ tailFiltrationSubmodule σ K r t) m) +
          ∑ j : Fin t, Module.finrank K
            (idealHomogeneousSubmodule (filtrationIdeal N ⟨j.1, by omega⟩) m) := by
    intro t ht
    induction t with
    | zero =>
      rw [tailFiltrationSubmodule_zero σ K r, inf_top_eq, Fin.sum_univ_zero, add_zero]
    | succ t ih =>
      have ht' : t ≤ r := by omega
      have hstep := finrank_gradedPiece_filtration_step hN ⟨t, ht⟩ m
      change Module.finrank K (idealHomogeneousSubmodule (filtrationIdeal N ⟨t, ht⟩) m) +
          Module.finrank K (gradedPiece (N ⊓ tailFiltrationSubmodule σ K r (t + 1)) m) =
        Module.finrank K (gradedPiece (N ⊓ tailFiltrationSubmodule σ K r t) m) at hstep
      rw [Fin.sum_univ_castSucc]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      have ih' := ih ht'
      omega
  have hfull := hsum_ideal r le_rfl
  rw [tailFiltrationSubmodule_self, inf_bot_eq] at hfull
  have hbot : Module.finrank K (gradedPiece (⊥ : Submodule
      (MvPolynomial σ K) (Fin r → MvPolynomial σ K)) m) = 0 := by
    have _ : FiniteDimensional K (gradedPiece (⊥ : Submodule
        (MvPolynomial σ K) (Fin r → MvPolynomial σ K)) m) := finiteDimensional_gradedPiece _ m
    rw [Submodule.finrank_eq_zero]
    ext f
    simp only [mem_gradedPiece_iff, Submodule.mem_bot]
    exact ⟨fun ⟨h0, _⟩ ↦ h0, fun h0 ↦ ⟨h0, fun _ ↦ by
      rw [h0, Pi.zero_apply]
      exact isHomogeneous_zero σ K m⟩⟩
  rw [hbot, zero_add] at hfull
  have hfull' : Module.finrank K (gradedPiece N m) =
      ∑ k : Fin r, Module.finrank K (idealHomogeneousSubmodule (filtrationIdeal N k) m) := by
    rw [hfull]
  have hcompl : ∀ k : Fin r,
      hilbertFunction (filtrationIdeal N k) m +
          Module.finrank K (idealHomogeneousSubmodule (filtrationIdeal N k) m) =
        (Fintype.card σ).multichoose m := fun k ↦ by
    have _ : FiniteDimensional K (homogeneousSubmodule σ K m) :=
      TauCeti.homogeneousSubmodule_moduleFinite m
    have hq := Submodule.finrank_quotient_add_finrank
      (idealHomogeneousSubmodule (filtrationIdeal N k) m)
    rw [← hilbertFunction_def, TauCeti.finrank_homogeneousSubmodule_eq_multichoose] at hq
    exact hq
  have hsum_compl :
      ∑ k : Fin r, (hilbertFunction (filtrationIdeal N k) m +
          Module.finrank K (idealHomogeneousSubmodule (filtrationIdeal N k) m)) =
        ∑ _k : Fin r, (Fintype.card σ).multichoose m :=
    Finset.sum_congr rfl fun k _ ↦ hcompl k
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← hfull'] at hsum_compl
  omega

/-- Integer form of the rank-Hilbert formula:
`dim_K(N_m) = r * multichoose (card σ) m - ∑ k, hilbertFunction (filtrationIdeal N k) m`. -/
theorem intCast_finrank_gradedPiece_eq {σ K : Type*} [Field K] [Fintype σ] {r : ℕ}
    {N : Submodule (MvPolynomial σ K) (Fin r → MvPolynomial σ K)}
    (hN : IsGradedPiSubmodule N) (m : ℕ) :
    (Module.finrank K (gradedPiece N m) : ℤ) =
      (r : ℤ) * ((Fintype.card σ).multichoose m : ℤ) -
        ∑ k : Fin r, (hilbertFunction (filtrationIdeal N k) m : ℤ) := by
  have hnat := finrank_gradedPiece_add_sum_hilbertFunction hN m
  have hint : ((Module.finrank K (gradedPiece N m) +
      ∑ k : Fin r, hilbertFunction (filtrationIdeal N k) m : ℕ) : ℤ) =
      ((r * (Fintype.card σ).multichoose m : ℕ) : ℤ) := by
    exact_mod_cast hnat
  push_cast at hint
  omega

/-- If `N ≤ (Fin r → K[X₀, ..., X_{n-1}])` (`2 ≤ n`) is graded and every coordinate filtration
ideal `filtrationIdeal N k` contains a nonzero homogeneous polynomial, then the `(n - 1)`-st
forward difference of `t ↦ (Module.finrank K (gradedPiece N t) : ℤ)` is eventually equal to
`r`. -/
theorem fwdDiff_finrank_gradedPiece_eq_rank {K : Type*} [Field K] {n r : ℕ} (hn : 2 ≤ n)
    {N : Submodule (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K)}
    (hN : IsGradedPiSubmodule N)
    (hnonempty : ∀ k : Fin r, ∃ H ∈ filtrationIdeal N k, H ≠ 0 ∧ ∃ d : ℕ, H.IsHomogeneous d) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (Δ_[(1 : ℕ)])^[n - 1] (fun t : ℕ ↦ (Module.finrank K (gradedPiece N t) : ℤ)) m = r := by
  choose H hH_mem hH_ne d hH_deg using hnonempty
  choose m₀ hm₀ using fun k : Fin r ↦
    fwdDiff_hilbertFunction_eq_zero hn (filtrationIdeal N k) (isHomogeneous_filtrationIdeal hN k)
      (hH_mem k) (hH_ne k) (hH_deg k)
  let M₀ : ℕ := Finset.univ.sup m₀
  refine ⟨M₀, fun m hm ↦ ?_⟩
  have heq : (fun t : ℕ ↦ (Module.finrank K (gradedPiece N t) : ℤ)) =
      (r : ℤ) • (fun t : ℕ ↦ (n.multichoose t : ℤ)) -
        ∑ k : Fin r, fun t : ℕ ↦ (hilbertFunction (filtrationIdeal N k) t : ℤ) := by
    funext t
    have hid := intCast_finrank_gradedPiece_eq hN t
    simp only [Fintype.card_fin] at hid
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    exact hid
  rw [heq, sub_eq_add_neg, fwdDiff_iter_add, Pi.add_apply, fwdDiff_iter_const_smul, Pi.smul_apply,
    smul_eq_mul, fwdDiff_iter_multichoose_fin (by omega : 1 ≤ n) m, mul_one]
  have hneg : (Δ_[(1 : ℕ)])^[n - 1]
      (-∑ k : Fin r, fun t : ℕ ↦ (hilbertFunction (filtrationIdeal N k) t : ℤ)) m = 0 := by
    rw [show (-∑ k : Fin r, fun t : ℕ ↦ (hilbertFunction (filtrationIdeal N k) t : ℤ)) =
        (-1 : ℤ) • ∑ k : Fin r, fun t : ℕ ↦ (hilbertFunction (filtrationIdeal N k) t : ℤ) by
      ext t; simp]
    rw [fwdDiff_iter_const_smul, Pi.smul_apply, fwdDiff_iter_finsetSum, Finset.sum_apply]
    have hsum0 : ∑ k : Fin r,
        (Δ_[(1 : ℕ)])^[n - 1] (fun t : ℕ ↦ (hilbertFunction (filtrationIdeal N k) t : ℤ)) m = 0 :=
      Finset.sum_eq_zero fun k _ ↦
        hm₀ k m (le_trans (Finset.le_sup (f := m₀) (Finset.mem_univ k)) hm)
    rw [hsum0, smul_zero]
  rw [hneg, add_zero]

/-- Divisibility extraction from graded pieces: under the hypotheses of
`fwdDiff_finrank_gradedPiece_eq_rank`, if `D` divides `Module.finrank K (gradedPiece N t)` for all
sufficiently large `t`, then `D` divides the rank `r`. -/
theorem dvd_rank_of_dvd_finrank_gradedPiece {K : Type*} [Field K] {n r : ℕ} (hn : 2 ≤ n)
    {N : Submodule (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K)}
    (hN : IsGradedPiSubmodule N)
    (hnonempty : ∀ k : Fin r, ∃ H ∈ filtrationIdeal N k, H ≠ 0 ∧ ∃ d : ℕ, H.IsHomogeneous d)
    {D m_start : ℕ} (hdvd : ∀ t : ℕ, m_start ≤ t → D ∣ Module.finrank K (gradedPiece N t)) :
    D ∣ r := by
  obtain ⟨m₀, hm₀⟩ := fwdDiff_finrank_gradedPiece_eq_rank hn hN hnonempty
  let m : ℕ := max m₀ m_start
  have hdiff := hm₀ m (le_max_left _ _)
  rw [fwdDiff_iter_eq_sum_shift] at hdiff
  have hdvdZ : (D : ℤ) ∣ (r : ℤ) := by
    rw [← hdiff]
    refine Finset.dvd_sum fun k _ ↦ ?_
    simp only [smul_eq_mul]
    refine dvd_mul_of_dvd_right ?_ _
    exact_mod_cast hdvd (m + k • 1) (le_trans (le_max_right _ _) (Nat.le_add_right m (k • 1)))
  exact Int.natCast_dvd_natCast.mp hdvdZ

end RankDivisibility

/-! ### 4. Rational witnesses -/

section Witnesses

/-- Positive witness over `ℚ[X₀, X₁]`: for `N = ⊤` of rank `r = 2`, the degree-`3` graded piece
has `ℚ`-dimension `8 = 2 * 2.multichoose 3`. -/
theorem top_gradedPiece_finrank_rat :
    Module.finrank ℚ (gradedPiece (⊤ : Submodule (MvPolynomial (Fin 2) ℚ)
      (Fin 2 → MvPolynomial (Fin 2) ℚ)) 3) = 8 := by
  have htop : IsGradedPiSubmodule (⊤ : Submodule (MvPolynomial (Fin 2) ℚ)
      (Fin 2 → MvPolynomial (Fin 2) ℚ)) := fun _ _ _ ↦ trivial
  have hsum := finrank_gradedPiece_add_sum_hilbertFunction htop 3
  have h1 : ∀ k : Fin 2, hilbertFunction (filtrationIdeal (⊤ : Submodule
      (MvPolynomial (Fin 2) ℚ) (Fin 2 → MvPolynomial (Fin 2) ℚ)) k) 3 = 0 := by
    intro k
    have hid : filtrationIdeal (⊤ : Submodule (MvPolynomial (Fin 2) ℚ)
        (Fin 2 → MvPolynomial (Fin 2) ℚ)) k = ⊤ := by
      rw [Ideal.eq_top_iff_one, mem_filtrationIdeal_iff]
      refine ⟨Pi.single k 1, trivial, fun j hj ↦ ?_, by simp⟩
      exact Pi.single_eq_of_ne (Fin.ne_of_lt hj) 1
    have hsub : idealHomogeneousSubmodule (⊤ : Ideal (MvPolynomial (Fin 2) ℚ)) 3 = ⊤ := by
      ext f; simp [mem_idealHomogeneousSubmodule_iff]
    rw [hid, hilbertFunction_def]
    have _ : Subsingleton (GradedQuotient (⊤ : Ideal (MvPolynomial (Fin 2) ℚ)) 3) :=
      Submodule.Quotient.subsingleton_iff.mpr hsub
    exact Module.finrank_zero_of_subsingleton
  simp only [h1, Finset.sum_const_zero, add_zero, Fintype.card_fin] at hsum
  have hmul : 2 * Nat.multichoose 2 3 = 8 := by rw [Nat.multichoose_eq]; decide
  exact hsum.trans hmul

/-- Negative witness showing sharpness of `dvd_rank_of_dvd_finrank_gradedPiece`: for `N = ⊤` of
rank `r = 1` over `ℚ[X₀, X₁]`, `2` does not divide `1` (because `2` does not divide `t + 1` for
all large `t`). -/
theorem not_dvd_rank_of_top_fin_two_rat :
    ¬ (2 ∣ (1 : ℕ)) ∧
      ∃ t ≥ 1, ¬ (2 ∣ Module.finrank ℚ (gradedPiece (⊤ : Submodule (MvPolynomial (Fin 2) ℚ)
        (Fin 1 → MvPolynomial (Fin 2) ℚ)) t)) := by
  refine ⟨by decide, 2, by omega, ?_⟩
  have htop : IsGradedPiSubmodule (⊤ : Submodule (MvPolynomial (Fin 2) ℚ)
      (Fin 1 → MvPolynomial (Fin 2) ℚ)) := fun _ _ _ ↦ trivial
  have hsum := finrank_gradedPiece_add_sum_hilbertFunction htop 2
  have h1 : ∀ k : Fin 1, hilbertFunction (filtrationIdeal (⊤ : Submodule
      (MvPolynomial (Fin 2) ℚ) (Fin 1 → MvPolynomial (Fin 2) ℚ)) k) 2 = 0 := by
    intro k
    have hid : filtrationIdeal (⊤ : Submodule (MvPolynomial (Fin 2) ℚ)
        (Fin 1 → MvPolynomial (Fin 2) ℚ)) k = ⊤ := by
      rw [Ideal.eq_top_iff_one, mem_filtrationIdeal_iff]
      refine ⟨Pi.single k 1, trivial, fun j hj ↦ ?_, by simp⟩
      omega
    have hsub : idealHomogeneousSubmodule (⊤ : Ideal (MvPolynomial (Fin 2) ℚ)) 2 = ⊤ := by
      ext f; simp [mem_idealHomogeneousSubmodule_iff]
    rw [hid, hilbertFunction_def]
    have _ : Subsingleton (GradedQuotient (⊤ : Ideal (MvPolynomial (Fin 2) ℚ)) 2) :=
      Submodule.Quotient.subsingleton_iff.mpr hsub
    exact Module.finrank_zero_of_subsingleton
  simp only [h1, Finset.sum_const_zero, add_zero, Fintype.card_fin] at hsum
  have hmul : 1 * Nat.multichoose 2 2 = 3 := by rw [Nat.multichoose_eq]; decide
  rw [hsum, hmul]
  decide

end Witnesses

end MvPolynomial
