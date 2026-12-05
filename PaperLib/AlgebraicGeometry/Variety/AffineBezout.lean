/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.AlgebraicGeometry.Variety.HilbertPolynomial
public import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Affine Variety Dimension, Degree, Dvir Hyperplane Slicing, and Affine Bézout's Theorem

Prime-ideal hypersurface slicing over an arbitrary field `K`, together with classical affine
variety dimension `varietyDim`, degree `varietyDegree`, Dvir's hyperplane slicing theorem, and
Affine Bézout's theorem over an algebraically closed field `K`.

## Main declarations
- `AlgebraicGeometry.idealDim_bot`, `AlgebraicGeometry.idealDegree_bot`,
  `AlgebraicGeometry.idealDim_vanishingIdeal_singleton`,
  `AlgebraicGeometry.idealDegree_vanishingIdeal_singleton`,
  `AlgebraicGeometry.coeff_le_coeff_of_eventually_eval_le`,
  `AlgebraicGeometry.hypersurface_slice_dim_and_degree`,
  `AlgebraicGeometry.hyperplane_slice_dim_and_degree`.
- `AlgebraicGeometry.IsAffineVariety`, `AlgebraicGeometry.varietyDim`,
  `AlgebraicGeometry.varietyDegree`, `AlgebraicGeometry.dvir_hyperplane_slice`,
  `AlgebraicGeometry.affineBezout`, `AlgebraicGeometry.varietyDegree_cross_finTwo`.
-/

public section
open MvPolynomial TauCeti.GradedAlgebra
open scoped DirectSum
attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry
section IdealSlicing
variable {K : Type*} [Field K]

/-- The zero ideal `⊥ ⊆ K[X₀, …, X_{n-1}]` has affine dimension `n`. -/
@[simp] theorem idealDim_bot (n : ℕ) : idealDim (⊥ : Ideal (MvPolynomial (Fin n) K)) = n := by
  have h := ringKrullDim_quotient_eq_idealDim (I := (⊥ : Ideal (MvPolynomial (Fin n) K))) bot_ne_top
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (MvPolynomial (Fin n) K)),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field K,
    zero_add, Nat.card_fin] at h; exact_mod_cast h.symm

/-- The zero ideal `⊥ ⊆ K[X₀, …, X_{n-1}]` has projective-closure degree `1`. -/
@[simp] theorem idealDegree_bot (n : ℕ) : idealDegree (⊥ : Ideal (MvPolynomial (Fin n) K)) = 1 := by
  have h := eq_idealDegree_of_hilbertPoly (M₀ := 0) (⊥ : Ideal (MvPolynomial (Fin n) K))
    fun m _ ↦ by
      rw [homogenization_bot, hilbertFunction_fin_succ_bot,
        Polynomial.preHilbertPoly_eq_choose_add_sub ℚ n (Nat.zero_le _), Nat.sub_zero]
  rw [idealDim_bot, Polynomial.coeff_preHilbertPoly_self,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))] at h
  exact_mod_cast h.symm

/-- The vanishing ideal of a singleton `{x} ⊆ Fin n → K` has dimension `0`. -/
@[simp] theorem idealDim_vanishingIdeal_singleton {n : ℕ} (x : Fin n → K) :
    idealDim (MvPolynomial.vanishingIdeal K {x}) = 0 := by
  have hmax : (MvPolynomial.vanishingIdeal K {x}).IsMaximal := inferInstance
  let _ : Field (MvPolynomial (Fin n) K ⧸ MvPolynomial.vanishingIdeal K {x}) :=
    Ideal.Quotient.field _
  have h := ringKrullDim_quotient_eq_idealDim hmax.ne_top
  rw [ringKrullDim_eq_zero_of_field] at h; exact_mod_cast h.symm

/-- The vanishing ideal of a singleton `{x} ⊆ Fin n → K` has degree `1`. -/
@[simp] theorem idealDegree_vanishingIdeal_singleton {n : ℕ} (x : Fin n → K) :
    idealDegree (MvPolynomial.vanishingIdeal K {x}) = 1 := by
  let I := MvPolynomial.vanishingIdeal K {x}
  have h := eq_idealDegree_of_hilbertPoly (Q := 1) (M₀ := 0) I fun m _ ↦ by
    simp only [Polynomial.eval_one]; norm_cast
    let φ : MvPolynomial (Fin (n + 1)) K →ₐ[K] K := aeval (Fin.cons 1 x)
    have hφ_eq (G : MvPolynomial (Fin (n + 1)) K) : φ G = aeval x (TauCeti.dehomogenize 0 G) := by
      dsimp only [φ]; rw [← Fin.insertNth_zero', TauCeti.aeval_dehomogenize]
    have hker : ∀ F ∈ (I.homogenization 0).toIdeal, φ F = 0 := fun F hF ↦ by
      rw [← sum_homogeneousComponent F, map_sum]; refine Finset.sum_eq_zero fun d _ ↦ ?_
      rw [hφ_eq]
      exact (mem_vanishingIdeal_singleton_iff x _).mp (Ideal.mem_homogenization_iff.mp hF d)
    let L : quotientPiece (homogeneousSubmodule (Fin (n + 1)) K)
        (I.homogenization 0).toIdeal m →ₗ[K] K :=
      (Ideal.Quotient.liftₐ (I.homogenization 0).toIdeal φ hker).toLinearMap.comp
        (quotientPiece _ _ m).subtype
    have hsurj : Function.Surjective L := fun c ↦
      ⟨⟨Ideal.Quotient.mk _ (C c * X 0 ^ m), mk_mem_quotientPiece _ _ ((mem_homogeneousSubmodule m
        _).mpr (by simpa using (isHomogeneous_C _ c).mul (isHomogeneous_X_pow 0 m)))⟩,
        by change φ (C c * X 0 ^ m) = c; simp [φ]⟩
    have hinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]; rintro ⟨y, hy⟩ h0
      obtain ⟨F, hFm, rfl⟩ := (mem_quotientPiece_iff _ _).mp hy
      change φ F = 0 at h0; rw [hφ_eq] at h0
      exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr
        ((Ideal.mem_homogenization_iff_of_isHomogeneous
          ((mem_homogeneousSubmodule m F).mp hFm)).mpr
          ((mem_vanishingIdeal_singleton_iff x _).mpr h0)))
    rw [hilbertFunction_eq_finrank_quotientPiece,
      (LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_self]
  rw [idealDim_vanishingIdeal_singleton] at h; simpa using h.symm

/-- Asymptotic domination of rational polynomials of degree at most `d` implies domination of their
`d`-th coefficients. -/
theorem coeff_le_coeff_of_eventually_eval_le {P Q : Polynomial ℚ} {d M₀ : ℕ}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hle : ∀ m ≥ M₀, P.eval (m : ℚ) ≤ Q.eval (m : ℚ)) : P.coeff d ≤ Q.coeff d := by
  by_contra hlt; push Not at hlt; let R := Q - P
  have hR_deg : R.natDegree ≤ d := (Polynomial.natDegree_sub_le Q P).trans (max_le hQ hP)
  have hR_c : R.coeff d < 0 := by simp [R, sub_lt_zero.mpr hlt]
  have hR_nn : ∀ m ≥ M₀, 0 ≤ R.eval (m : ℚ) := fun m hm ↦ by simp [R, sub_nonneg.mpr (hle m hm)]
  rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
  · have h0 := hR_nn M₀ le_rfl
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hR_deg),
      Polynomial.eval_C] at h0; linarith
  · set B : ℚ := ∑ i ∈ Finset.range d, |R.coeff i|
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((B + 1) / (-R.coeff d))
    set m := max (max M₀ 1) M₁
    have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast le_of_max_le_right (le_max_left _ _)
    have hev : R.eval (m : ℚ) =
        R.coeff d * (m : ℚ) ^ d + ∑ i ∈ Finset.range d, R.coeff i * (m : ℚ) ^ i := by
      conv_lhs => rw [R.as_sum_range' (d + 1) (Nat.lt_succ_of_le hR_deg)]
      rw [Finset.sum_range_succ, ← Polynomial.coe_evalRingHom, map_add, map_sum, add_comm]
      simp [Polynomial.eval_monomial]
    have htail : ∑ i ∈ Finset.range d, R.coeff i * (m : ℚ) ^ i ≤ B * (m : ℚ) ^ (d - 1) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) i)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 hi_le) (abs_nonneg _))
    have hcm : B + 1 < (m : ℚ) * (-R.coeff d) := (div_lt_iff₀ (neg_pos.mpr hR_c)).mp
      (hM₁.trans_le (by exact_mod_cast le_max_right _ _))
    have hev_lt : R.eval (m : ℚ) < 0 :=
      lt_of_le_of_lt (b := (R.coeff d * (m : ℚ) + B) * (m : ℚ) ^ (d - 1))
        (by rw [hev, show (m : ℚ) ^ d = (m : ℚ) * (m : ℚ) ^ (d - 1) by
          rw [← pow_succ', Nat.sub_add_cancel hd_pos]]; linarith)
        (mul_neg_of_neg_of_pos (by linarith) (pow_pos (by linarith) _))
    linarith [hR_nn m (le_trans (le_max_left _ _) (le_max_left _ _))]

private lemma poly_sub_comp_X_sub_C {P : Polynomial ℚ} {d : ℕ} (hd : 1 ≤ d)
    (hP : P.natDegree = d) (c : ℚ) :
    (P - P.comp (Polynomial.X - Polynomial.C c)).natDegree ≤ d - 1 ∧
      ((d - 1).factorial : ℚ) * (P - P.comp (Polynomial.X - Polynomial.C c)).coeff (d - 1) =
        c * ((d.factorial : ℚ) * P.coeff d) := by
  have hpow (k : ℕ) : (Polynomial.X : Polynomial ℚ) ^ k - (Polynomial.X - Polynomial.C c) ^ k =
      ∑ j ∈ Finset.range k,
        Polynomial.C (-((-c) ^ (k - j) * (k.choose j : ℚ))) * Polynomial.X ^ j := by
    rw [sub_eq_add_neg (Polynomial.X : Polynomial ℚ), ← Polynomial.C_neg,
      (Commute.all Polynomial.X (Polynomial.C (-c))).add_pow k, Finset.sum_range_succ, Nat.sub_self,
      pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one, sub_add_eq_sub_sub, sub_right_comm,
      sub_self, zero_sub, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
        Polynomial.C_neg, mul_comm (Polynomial.X ^ j), neg_mul]
  have hsc (s : Finset ℕ) (g : ℕ → Polynomial ℚ) (m : ℕ) :
      (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
    rw [← Polynomial.lcoeff_apply, map_sum]; rfl
  have hexp : P - P.comp (Polynomial.X - Polynomial.C c) = ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (P.coeff k) * (Polynomial.X ^ k - (Polynomial.X - Polynomial.C c) ^ k) := by
    conv_lhs => rw [P.as_sum_range' (d + 1) (hP ▸ Nat.lt_succ_self d)]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.sum_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← Finset.sum_sub_distrib, mul_sub]
  rw [hexp]; refine ⟨(Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_), ?_⟩
  · have hk_lt := Finset.mem_range.mp hk; refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [hpow]; refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    have hj_lt := Finset.mem_range.mp hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ j).trans (by omega)
  · rw [hsc, Finset.sum_eq_single d]
    · rw [Polynomial.coeff_C_mul, hpow, hsc, Finset.sum_eq_single (d - 1)]
      · have hch : d.choose (d - 1) = d := by cases d with | zero => omega | succ m => simp
        have hfact : (d : ℚ) * ((d - 1).factorial : ℚ) = (d.factorial : ℚ) := by
          exact_mod_cast Nat.mul_factorial_pred (Nat.ne_of_gt hd)
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
          show d - (d - 1) = 1 by omega, pow_one, neg_mul, neg_neg, hch, ← hfact]; ring
      · intro j _ hjd; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjd, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · intro k hk _; rw [Polynomial.coeff_C_mul, hpow, hsc, Finset.sum_eq_zero fun j hj ↦ by
        have hj_ne : j ≠ d - 1 := by
          have := Finset.mem_range.mp hk; have := Finset.mem_range.mp hj; omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj_ne, mul_zero], mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot

/-- Prime ideal hypersurface slicing over an arbitrary field `K`. -/
theorem hypersurface_slice_dim_and_degree {n D : ℕ}
    (P : Ideal (MvPolynomial (Fin n) K)) [hP : P.IsPrime] (hd : 1 ≤ idealDim P)
    {f : MvPolynomial (Fin n) K} (hfP : f ∉ P) (htop : P ⊔ Ideal.span {f} ≠ ⊤)
    (hfD : f.totalDegree ≤ D) :
    ∃ hfin : (P ⊔ Ideal.span {f}).minimalPrimes.Finite,
      (P ⊔ Ideal.span {f}).minimalPrimes.Nonempty ∧
      (∀ Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes, Q.IsPrime ∧ idealDim Q = idealDim P - 1) ∧
      ∑ Q ∈ hfin.toFinset, idealDegree Q ≤ D * idealDegree P := by
  let J := P ⊔ Ideal.span {f}
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin n) K) J
  obtain ⟨M, hM_max, hJM⟩ := Ideal.exists_le_maximal J htop; have _ : M.IsPrime := hM_max.isPrime
  obtain ⟨Q₀, hQ₀, _⟩ := Ideal.exists_minimalPrimes_le hJM
  have hQ_dim : ∀ Q ∈ J.minimalPrimes, Q.IsPrime ∧ idealDim Q = idealDim P - 1 := fun Q hQ ↦ by
    have _ : Q.IsPrime := hQ.1.1
    have hdrop := (ringKrullDim_quotient_sup_span_singleton P hfP htop).2 Q hQ
    rw [ringKrullDim_quotient_eq_idealDim hQ.1.1.ne_top,
      ringKrullDim_quotient_eq_idealDim hP.ne_top] at hdrop
    have : idealDim Q + 1 = idealDim P := (by exact_mod_cast hdrop); exact ⟨hQ.1.1, by omega⟩
  refine ⟨hfin, ⟨Q₀, hQ₀⟩, hQ_dim, ?_⟩; classical
  let S := hfin.toFinset; set d := idealDim P
  have hF_notP : projHomogenize n D f ∉ (P.homogenization 0).toIdeal := fun hF ↦
    hfP ((projHomogenize_mem_homogenization_iff P hfD).mp hF)
  have _ : (P.homogenization 0).toIdeal.IsPrime := isPrime_homogenization P 0
  have hcol : (P.homogenization 0).toIdeal.colon (Ideal.span {projHomogenize n D f}) =
      (P.homogenization 0).toIdeal := le_antisymm
    (fun g hg ↦ ((isPrime_homogenization P 0).mem_or_mem (by
      simpa [smul_eq_mul] using Submodule.mem_colon.mp hg (projHomogenize n D f)
        (Ideal.mem_span_singleton_self _))).resolve_right hF_notP)
    (fun g hg ↦ Submodule.mem_colon.mpr fun p _ ↦ (P.homogenization 0).toIdeal.mul_mem_right p hg)
  have hhom_le : (P.homogenization 0).toIdeal ⊔ Ideal.span {projHomogenize n D f} ≤
      ⨅ Q ∈ S, (Q.homogenization 0).toIdeal :=
    (homogenization_sup_span_projHomogenize_le P hfD).trans ((homogenization_mono
      ((Ideal.sInf_minimalPrimes (I := J) ▸ Ideal.le_radical).trans
        (le_iInf fun Q ↦ le_iInf fun hQ ↦ sInf_le (hfin.mem_toFinset.mp hQ))) 0).trans
      (homogenization_biInf S id 0).le)
  have hbi := coeff_idealHilbertPoly_biInf_prime (N := n + 1) (r := d) hd S
    (fun Q ↦ (Q.homogenization 0).toIdeal) (fun Q _ ↦ (Q.homogenization 0).isHomogeneous)
    (fun Q hQS ↦ @isPrime_homogenization K _ n Q (hQ_dim Q (hfin.mem_toFinset.mp hQS)).1 0)
    (fun Q hQS ↦ by
      obtain ⟨hQp, hQd⟩ := hQ_dim Q (hfin.mem_toFinset.mp hQS); have _ : Q.IsPrime := hQp
      rw [ringKrullDim_quotient_homogenization_eq Q 0,
        ringKrullDim_quotient_eq_idealDim hQp.ne_top, hQd]
      exact le_of_eq (by exact_mod_cast Nat.sub_add_cancel hd))
    (fun Q₁ hQ₁ Q₂ hQ₂ hle ↦ le_antisymm
      (by simpa only [Ideal.map_dehomogenize_homogenization] using
        Ideal.map_mono (f := TauCeti.dehomogenize 0) hle)
      ((hfin.mem_toFinset.mp hQ₂).2 (hfin.mem_toFinset.mp hQ₁).1
        (by simpa only [Ideal.map_dehomogenize_homogenization] using
          Ideal.map_mono (f := TauCeti.dehomogenize 0) hle)))
  obtain ⟨hPP_deg, _, hPP_lc⟩ := exists_hilbertPoly_homogenization P
  let PP := idealHilbertPoly (P.homogenization 0).toIdeal
  let ΔP := PP - PP.comp (Polynomial.X - Polynomial.C (D : ℚ))
  obtain ⟨hΔ_deg, hΔ_lc⟩ := poly_sub_comp_X_sub_C hd hPP_deg (D : ℚ)
  obtain ⟨M₁, hM₁⟩ := eventually_hilbertFunction_eq_eval_idealHilbertPoly
    (Ideal.IsHomogeneous.iInf fun Q ↦
      Ideal.IsHomogeneous.iInf fun (_ : Q ∈ S) ↦ (Q.homogenization 0).isHomogeneous)
  obtain ⟨M₂, hM₂⟩ :=
    eventually_hilbertFunction_eq_eval_idealHilbertPoly (P.homogenization 0).isHomogeneous
  have hev_le : ∀ m ≥ max M₁ (M₂ + D),
      (idealHilbertPoly (⨅ Q ∈ S, (Q.homogenization 0).toIdeal)).eval (m : ℚ) ≤
        ΔP.eval (m : ℚ) :=
    fun m hm ↦ by
      have hmD : D ≤ m := by omega
      have hex := hilbertFunction_mul_exact (P.homogenization 0).isHomogeneous
        (isHomogeneous_projHomogenize n D f) m hmD
      rw [hcol] at hex; have hanti := hilbertFunction_anti hhom_le m
      have hq : (MvPolynomial.hilbertFunction (⨅ Q ∈ S, (Q.homogenization 0).toIdeal) m : ℚ) +
          (MvPolynomial.hilbertFunction (P.homogenization 0).toIdeal (m - D) : ℚ) ≤
          (MvPolynomial.hilbertFunction (P.homogenization 0).toIdeal m : ℚ) := by
        exact_mod_cast (show _ ≤ _ by omega)
      have hq_le :
          (MvPolynomial.hilbertFunction (⨅ Q ∈ S, (Q.homogenization 0).toIdeal) m : ℚ) ≤
          (MvPolynomial.hilbertFunction (P.homogenization 0).toIdeal m : ℚ) -
            (MvPolynomial.hilbertFunction (P.homogenization 0).toIdeal (m - D) : ℚ) := by
        linarith
      rw [hM₁ m (by omega), hM₂ m (by omega), hM₂ (m - D) (by omega)] at hq_le
      simpa [ΔP, PP, Nat.cast_sub hmD] using hq_le
  have hmul_le := mul_le_mul_of_nonneg_left
    (coeff_le_coeff_of_eventually_eval_le hbi.1 hΔ_deg hev_le)
    (Nat.cast_nonneg ((d - 1).factorial) : (0 : ℚ) ≤ _)
  rw [hbi.2, Finset.mul_sum, hΔ_lc, hPP_lc] at hmul_le
  have hsum_eq : ∑ Q ∈ S, ((d - 1).factorial : ℚ) *
      (idealHilbertPoly (Q.homogenization 0).toIdeal).coeff (d - 1) =
      ∑ Q ∈ S, (idealDegree Q : ℚ) := Finset.sum_congr rfl fun Q hQS ↦ by
    obtain ⟨hQp, hQd⟩ := hQ_dim Q (hfin.mem_toFinset.mp hQS); have _ : Q.IsPrime := hQp
    have hlc := (exists_hilbertPoly_homogenization Q).2.2; rwa [hQd] at hlc
  rw [hsum_eq, ← Nat.cast_sum, ← Nat.cast_mul] at hmul_le; exact_mod_cast hmul_le

/-- Prime ideal hyperplane slicing (`ℓ.totalDegree ≤ 1`). -/
theorem hyperplane_slice_dim_and_degree {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime] (hd : 1 ≤ idealDim P)
    {ℓ : MvPolynomial (Fin n) K} (hℓP : ℓ ∉ P) (htop : P ⊔ Ideal.span {ℓ} ≠ ⊤)
    (hℓ1 : ℓ.totalDegree ≤ 1) :
    ∃ hfin : (P ⊔ Ideal.span {ℓ}).minimalPrimes.Finite,
      (P ⊔ Ideal.span {ℓ}).minimalPrimes.Nonempty ∧
      (∀ Q ∈ (P ⊔ Ideal.span {ℓ}).minimalPrimes, Q.IsPrime ∧ idealDim Q = idealDim P - 1) ∧
      ∑ Q ∈ hfin.toFinset, idealDegree Q ≤ idealDegree P := by
  simpa only [one_mul] using hypersurface_slice_dim_and_degree P hd hℓP htop hℓ1

end IdealSlicing
section Varieties
/-- A subset `V ⊆ Fin n → K` is a classical affine variety if it is Zariski-closed. -/
def IsAffineVariety (K : Type*) [Field K] {n : ℕ} (V : Set (Fin n → K)) : Prop :=
  @IsClosed (Fin n → K) (affineZariskiTopology K (Fin n)) V

/-- Definitional characterization of `IsAffineVariety`. -/
theorem isAffineVariety_def {K : Type*} [Field K] {n : ℕ} (V : Set (Fin n → K)) :
    IsAffineVariety K V ↔ @IsClosed (Fin n → K) (affineZariskiTopology K (Fin n)) V := by
  rw [IsAffineVariety]

/-- `V ⊆ Fin n → K` is an affine variety iff it is the zero locus of a finite polynomial set. -/
theorem isAffineVariety_iff_exists_finset_zeroLocus {K : Type*} [Field K] {n : ℕ}
    {V : Set (Fin n → K)} :
    IsAffineVariety K V ↔ ∃ S : Finset (MvPolynomial (Fin n) K),
      MvPolynomial.zeroLocus K (Ideal.span (S : Set (MvPolynomial (Fin n) K))) = V := by
  rw [isAffineVariety_def, isClosed_affineZariski_iff]
  refine ⟨fun ⟨I, hI⟩ ↦ ?_, fun ⟨S, hS⟩ ↦ ⟨Ideal.span (S : Set (MvPolynomial (Fin n) K)), hS⟩⟩
  obtain ⟨S, hS⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian I)
  lift S to Finset (MvPolynomial (Fin n) K) using hS.1
  exact ⟨S, by change MvPolynomial.zeroLocus K (Submodule.span _ _) = V; rw [hS.2, hI]⟩

/-- Nullstellensatz bijection between `I.minimalPrimes` and
`affineZariskiIrreducibleComponents (zeroLocus K I)` over an algebraically closed field. -/
theorem affineZariskiIrreducibleComponents_zeroLocus {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) :
    affineZariskiIrreducibleComponents (MvPolynomial.zeroLocus K I) =
      (fun Q : Ideal (MvPolynomial (Fin n) K) ↦ MvPolynomial.zeroLocus K Q) '' I.minimalPrimes ∧
      Set.InjOn (fun Q : Ideal (MvPolynomial (Fin n) K) ↦ MvPolynomial.zeroLocus K Q)
        I.minimalPrimes := by
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin n) K) I
  have _ : Finite I.minimalPrimes := hfin.to_subtype
  let V : I.minimalPrimes → Set (Fin n → K) := fun Q ↦ MvPolynomial.zeroLocus K Q.1
  have hvan (Q : I.minimalPrimes) : MvPolynomial.vanishingIdeal K (V Q) = Q.1 := by
    have _ : Q.1.IsPrime := Q.2.1.1; exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus Q.1
  have hcov : MvPolynomial.zeroLocus K I = ⋃ Q : I.minimalPrimes, V Q := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_)
      (Set.iUnion_subset fun Q ↦ MvPolynomial.zeroLocus_anti_mono Q.2.1.2)
    obtain ⟨Q, hQ, hQx⟩ := Ideal.exists_minimalPrimes_le (I := I)
      (J := MvPolynomial.vanishingIdeal K {x}) fun p hp y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]; exact hx p hp
    exact Set.mem_iUnion.mpr ⟨⟨Q, hQ⟩, fun p hp ↦ hQx hp x (Set.mem_singleton x)⟩
  have hanti : ∀ Q₁ Q₂ : I.minimalPrimes, V Q₁ ⊆ V Q₂ → Q₁ = Q₂ := fun Q₁ Q₂ hsub ↦ by
    have h21 : Q₂.1 ≤ Q₁.1 := by
      rw [← hvan Q₁, ← hvan Q₂]; exact MvPolynomial.vanishingIdeal_anti_mono hsub
    exact Subtype.ext (le_antisymm (Q₁.2.2 Q₂.2.1 h21) h21)
  have heq := affineZariskiIrreducibleComponents_eq_range_of_cover V
    (fun Q ↦ isClosed_affineZariski_zeroLocus Q.1)
    (fun Q ↦ by rw [isIrreducible_affineZariski_iff_isPrime_vanishingIdeal, hvan Q]; exact Q.2.1.1)
    hcov hanti
  exact ⟨by rw [heq]; ext W; simp [V], fun Q₁ hQ₁ Q₂ hQ₂ heqZ ↦
    congrArg Subtype.val (hanti ⟨Q₁, hQ₁⟩ ⟨Q₂, hQ₂⟩ heqZ.le)⟩

/-- Every affine variety over an algebraically closed field has finitely many Zariski irreducible
components, each of which is a closed irreducible subvariety, and equals their union. -/
theorem finite_affineZariskiIrreducibleComponents_of_isAffineVariety {K : Type*} [Field K]
    [IsAlgClosed K] {n : ℕ} {V : Set (Fin n → K)} (hV : IsAffineVariety K V) :
    (affineZariskiIrreducibleComponents V).Finite ∧
      (∀ W ∈ affineZariskiIrreducibleComponents V,
        IsAffineVariety K W ∧ @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n)) W) ∧
      V = ⋃ W ∈ affineZariskiIrreducibleComponents V, W := by
  obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.mp ((isAffineVariety_def V).mp hV)
  have hmin := (affineZariskiIrreducibleComponents_zeroLocus (K := K) I).1
  have hfin_min := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin n) K) I
  refine ⟨hmin ▸ hfin_min.image _, fun W hW ↦ ?_, Set.Subset.antisymm (fun x hx ↦ ?_)
    (Set.iUnion₂_subset fun W hW ↦ (mem_affineZariskiIrreducibleComponents_iff.mp hW).1.1)⟩
  · have hirr := (mem_affineZariskiIrreducibleComponents_iff.mp hW).1.2
    rw [hmin] at hW; obtain ⟨Q, _, rfl⟩ := hW
    exact ⟨(isAffineVariety_def _).mpr (isClosed_affineZariski_zeroLocus Q), hirr⟩
  · obtain ⟨Q, hQ, hQx⟩ := Ideal.exists_minimalPrimes_le (I := I)
      (J := MvPolynomial.vanishingIdeal K {x}) fun p hp y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]; exact hx p hp
    have hZQ_mem : MvPolynomial.zeroLocus K Q ∈
        affineZariskiIrreducibleComponents (MvPolynomial.zeroLocus K I) := hmin ▸ ⟨Q, hQ, rfl⟩
    exact Set.mem_biUnion hZQ_mem fun p hp ↦ hQx hp x (Set.mem_singleton x)

/-- The dimension of a subset `V ⊆ Fin n → K`, defined as `idealDim (vanishingIdeal K V)`. -/
noncomputable def varietyDim (K : Type*) [Field K] {n : ℕ} (V : Set (Fin n → K)) : ℕ :=
  idealDim (MvPolynomial.vanishingIdeal K V)

/-- Definitional formula for `varietyDim`. -/
theorem varietyDim_def (K : Type*) [Field K] {n : ℕ} (V : Set (Fin n → K)) :
    varietyDim K V = idealDim (MvPolynomial.vanishingIdeal K V) := by rw [varietyDim]

/-- The empty set has `varietyDim K ∅ = 0`. -/
@[simp] theorem varietyDim_empty (K : Type*) [Field K] (n : ℕ) :
    varietyDim K (∅ : Set (Fin n → K)) = 0 := by
  simp [varietyDim_def, show MvPolynomial.vanishingIdeal K (∅ : Set (Fin n → K)) = ⊤ from
    eq_top_iff.mpr fun _ _ _ hx ↦ False.elim hx]

/-- Every singleton `{x} ⊆ Fin n → K` has `varietyDim K {x} = 0`. -/
@[simp] theorem varietyDim_singleton (K : Type*) [Field K] {n : ℕ} (x : Fin n → K) :
    varietyDim K ({x} : Set (Fin n → K)) = 0 := by simp [varietyDim_def]

/-- Over an infinite field `K`, the whole affine space `Fin n → K` has dimension `n`. -/
@[simp] theorem varietyDim_univ (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    varietyDim K (Set.univ : Set (Fin n → K)) = n := by simp [varietyDim_def]

/-- Over an algebraically closed field `K`, `varietyDim K V` coincides with the subspace
`topologicalKrullDim` of `{x // x ∈ V}` for every nonempty affine variety `V`. -/
theorem topologicalKrullDim_subspace_eq_varietyDim {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} {V : Set (Fin n → K)} (hV : IsAffineVariety K V) (hne : V.Nonempty) :
    @topologicalKrullDim {x // x ∈ V}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (Fin n))) =
      (varietyDim K V : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin n → K) := affineZariskiTopology K (Fin n)
  let I := MvPolynomial.vanishingIdeal K V
  have hI_ne_top : I ≠ ⊤ := fun htop ↦ let ⟨x, hx⟩ := hne
    one_ne_zero (α := K) (by simpa using (htop ▸ Submodule.mem_top : (1 : _) ∈ I) x hx)
  have hdim_I := ringKrullDim_quotient_eq_idealDim hI_ne_top; rw [← varietyDim_def] at hdim_I
  refine le_antisymm ((topologicalKrullDim_subspace_le_ringKrullDim_quotient V).trans hdim_I.le) ?_
  set d := varietyDim K V
  have hex_l : ∃ l : LTSeries (PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (Fin n) K))),
      l.length = d := by
    rw [ringKrullDim_quotient] at hdim_I; by_contra hno; push Not at hno
    rcases eq_or_lt_of_le (Nat.zero_le d) with hd0 | _
    · obtain ⟨M, hM_max, hIM⟩ := Ideal.exists_le_maximal I hI_ne_top
      exact hno ⟨0, fun _ ↦ ⟨⟨M, hM_max.isPrime⟩, hIM⟩, fun i ↦ Fin.elim0 i⟩ hd0
    · have hle : Order.krullDim (PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (Fin n) K))) ≤
          ((d - 1 : ℕ) : WithBot ℕ∞) := iSup_le fun l ↦ by
        have hlt := lt_of_le_of_ne
          (by have h := Order.LTSeries.length_le_krullDim l; rw [hdim_I] at h; exact_mod_cast h)
          (hno l)
        exact_mod_cast (show l.length ≤ d - 1 by omega)
      rw [hdim_I] at hle; have : d ≤ d - 1 := (by exact_mod_cast hle); omega
  obtain ⟨l, hl⟩ := hex_l
  have hZV_eq : MvPolynomial.zeroLocus K I = V := by
    have h := isClosed_affineZariski_iff_zariskiClosure.mp ((isAffineVariety_def V).mp hV)
    rwa [MvPolynomial.zariskiClosure_apply] at h
  let W : Fin (l.length + 1) → TopologicalSpace.IrreducibleCloseds {x // x ∈ V} := fun k ↦
    let P := (l k.rev).1.asIdeal; have _ : P.IsPrime := (l k.rev).1.isPrime
    let Z : Set (Fin n → K) := MvPolynomial.zeroLocus K P
    have hZ_sub : Z ⊆ V := hZV_eq ▸ MvPolynomial.zeroLocus_anti_mono (l k.rev).2
    have hZ_irr : IsIrreducible Z := by
      rw [isIrreducible_affineZariski_iff_isPrime_vanishingIdeal,
        MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P]; infer_instance
    { carrier := Subtype.val ⁻¹' Z
      isIrreducible' := ⟨let ⟨x, hx⟩ := hZ_irr.1; ⟨⟨x, hZ_sub hx⟩, hx⟩,
        fun u v hu hv ⟨x, hxZ, hxu⟩ ⟨y, hyZ, hyv⟩ ↦ by
          obtain ⟨u', hu', rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hu
          obtain ⟨v', hv', rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hv
          obtain ⟨z, hzZ, hzu, hzv⟩ := hZ_irr.2 u' v' hu' hv' ⟨x.1, hxZ, hxu⟩ ⟨y.1, hyZ, hyv⟩
          exact ⟨⟨z, hZ_sub hzZ⟩, hzZ, hzu, hzv⟩⟩
      isClosed' := (isClosed_affineZariski_zeroLocus P).preimage continuous_subtype_val }
  let lW : LTSeries (TopologicalSpace.IrreducibleCloseds {x // x ∈ V}) :=
    { length := l.length, toFun := W
      step := fun k ↦ by
        have hlt_P : (l k.succ.rev).1.asIdeal < (l k.castSucc.rev).1.asIdeal :=
          l.strictMono (Fin.rev_lt_rev.mpr k.castSucc_lt_succ)
        refine lt_of_le_of_ne (show W k.castSucc ≤ W k.succ from fun x hx ↦
            MvPolynomial.zeroLocus_anti_mono hlt_P.le hx) fun heq ↦ hlt_P.ne ?_
        have himg := congrArg (fun A : TopologicalSpace.IrreducibleCloseds {x // x ∈ V} ↦
          Subtype.val '' (A : Set {x // x ∈ V})) heq
        have hsub (m : Fin (l.length + 1)) : MvPolynomial.zeroLocus K (l m.rev).1.asIdeal ⊆
            Set.range (Subtype.val : {x // x ∈ V} → _) := by
          rw [Subtype.range_val]; exact hZV_eq ▸ MvPolynomial.zeroLocus_anti_mono (l m.rev).2
        change Subtype.val '' (Subtype.val ⁻¹' _) = Subtype.val '' (Subtype.val ⁻¹' _) at himg
        rw [Set.image_preimage_eq_of_subset (hsub k.castSucc),
          Set.image_preimage_eq_of_subset (hsub k.succ)] at himg
        have _ : (l k.castSucc.rev).1.asIdeal.IsPrime := (l k.castSucc.rev).1.isPrime
        have _ : (l k.succ.rev).1.asIdeal.IsPrime := (l k.succ.rev).1.isPrime
        have hvan := congrArg (MvPolynomial.vanishingIdeal K) himg
        rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus,
          MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at hvan; exact hvan.symm }
  rw [← hl, topologicalKrullDim]; exact Order.LTSeries.length_le_krullDim lW

/-- Every `0`-dimensional Zariski-closed irreducible variety over an algebraically closed field is
a singleton `{x}`. -/
theorem exists_eq_singleton_of_varietyDim_eq_zero {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} {V : Set (Fin n → K)} (hV : IsAffineVariety K V)
    (hirr : @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n)) V)
    (hdim : varietyDim K V = 0) : ∃ x : Fin n → K, V = {x} := by
  let P := MvPolynomial.vanishingIdeal K V
  have _ : P.IsPrime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.mp hirr
  have hP_dim : ringKrullDim (MvPolynomial (Fin n) K ⧸ P) = 0 := by
    rw [ringKrullDim_quotient_eq_idealDim ‹P.IsPrime›.ne_top]; exact_mod_cast hdim
  obtain ⟨M, hM_max, hPM⟩ := Ideal.exists_le_maximal P ‹P.IsPrime›.ne_top
  have hPM_eq : P = M := le_antisymm hPM <| by
    by_contra hnot
    have hle := TauCeti.ringKrullDim_quotient_add_one_le_of_lt
      (lt_of_le_of_ne hPM fun heq ↦ hnot heq.symm.le)
    let _ : Field (MvPolynomial (Fin n) K ⧸ M) :=
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient M).mp hM_max).toField
    rw [ringKrullDim_eq_zero_of_field, hP_dim] at hle; exact absurd hle (by simp)
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal (K := K) (hPM_eq ▸ hM_max)
  let _ : TopologicalSpace (Fin n → K) := affineZariskiTopology K (Fin n)
  have _ : T1Space (Fin n → K) := t1Space_affineZariski
  have hcl := isClosed_affineZariski_iff_zariskiClosure.mp ((isAffineVariety_def V).mp hV)
  refine ⟨x, ?_⟩; dsimp only [P] at hx
  rw [← hcl, MvPolynomial.zariskiClosure_apply, hx, ← MvPolynomial.zariskiClosure_apply,
    ← closure_affineZariski_eq_zariskiClosure, isClosed_singleton.closure_eq]

/-- The degree of `V ⊆ Fin n → K`, summing `idealDegree (vanishingIdeal K W)` over components. -/
noncomputable def varietyDegree (K : Type*) [Field K] {n : ℕ} (V : Set (Fin n → K)) : ℕ := by
  classical
  exact if hfin : (affineZariskiIrreducibleComponents V).Finite then
    ∑ W ∈ hfin.toFinset, idealDegree (MvPolynomial.vanishingIdeal K W) else 0

/-- The empty set has `varietyDegree K ∅ = 0`. -/
@[simp] theorem varietyDegree_empty (K : Type*) [Field K] (n : ℕ) :
    varietyDegree K (∅ : Set (Fin n → K)) = 0 := by
  have hemp : affineZariskiIrreducibleComponents (∅ : Set (Fin n → K)) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun W hW ↦ by
      obtain ⟨_, hx⟩ := (mem_affineZariskiIrreducibleComponents_iff.mp hW).1.2.1
      exact (mem_affineZariskiIrreducibleComponents_iff.mp hW).1.1 hx
  simp [varietyDegree, hemp]

/-- For Zariski-irreducible `V`, `varietyDegree K V = idealDegree (vanishingIdeal K V)`. -/
theorem varietyDegree_of_isIrreducible {K : Type*} [Field K] {n : ℕ} {V : Set (Fin n → K)}
    (hV : @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n)) V) :
    varietyDegree K V = idealDegree (MvPolynomial.vanishingIdeal K V) := by
  have hcomp := affineZariskiIrreducibleComponents_of_isIrreducible hV
  have hfin : (affineZariskiIrreducibleComponents V).Finite := hcomp ▸ Set.finite_singleton V
  simp only [varietyDegree, hfin, ↓reduceDIte]
  rw [show hfin.toFinset = {V} by ext W; simp [hcomp], Finset.sum_singleton]

/-- Every Zariski-irreducible subset `V ⊆ Fin n → K` has `1 ≤ varietyDegree K V`. -/
theorem one_le_varietyDegree_of_isIrreducible {K : Type*} [Field K] {n : ℕ} {V : Set (Fin n → K)}
    (hV : @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n)) V) :
    1 ≤ varietyDegree K V := by
  have _ : (MvPolynomial.vanishingIdeal K V).IsPrime :=
    isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.mp hV
  rw [varietyDegree_of_isIrreducible hV]; exact one_le_idealDegree_of_isPrime _

/-- Every singleton `{x} ⊆ Fin n → K` has `varietyDegree K {x} = 1`. -/
@[simp] theorem varietyDegree_singleton (K : Type*) [Field K] {n : ℕ} (x : Fin n → K) :
    varietyDegree K ({x} : Set (Fin n → K)) = 1 := by
  let _ : TopologicalSpace (Fin n → K) := affineZariskiTopology K (Fin n)
  rw [varietyDegree_of_isIrreducible isIrreducible_singleton, idealDegree_vanishingIdeal_singleton]

/-- Over an infinite field `K`, the whole affine space `Fin n → K` has degree `1`. -/
@[simp] theorem varietyDegree_univ (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    varietyDegree K (Set.univ : Set (Fin n → K)) = 1 := by
  have hirr : @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n)) Set.univ := by
    simpa using isIrreducible_affineZariski_submodule (⊤ : Submodule K (Fin n → K))
  rw [varietyDegree_of_isIrreducible hirr, MvPolynomial.vanishingIdeal_univ, idealDegree_bot]

/-- `varietyDegree K V` equals the sum of `varietyDegree K W` over all components `W`. -/
theorem varietyDegree_eq_sum_components {K : Type*} [Field K] {n : ℕ} {V : Set (Fin n → K)}
    (hfin : (affineZariskiIrreducibleComponents V).Finite) :
    varietyDegree K V = ∑ W ∈ hfin.toFinset, varietyDegree K W := by
  classical
  simp only [varietyDegree, hfin, ↓reduceDIte]
  exact Finset.sum_congr rfl fun W hW ↦ (varietyDegree_of_isIrreducible
    (mem_affineZariskiIrreducibleComponents_iff.mp (hfin.mem_toFinset.mp hW)).1.2).symm

/-- The number of Zariski irreducible components of `V` is at most `varietyDegree K V`. -/
theorem card_components_le_varietyDegree {K : Type*} [Field K] {n : ℕ} {V : Set (Fin n → K)}
    (hfin : (affineZariskiIrreducibleComponents V).Finite) :
    hfin.toFinset.card ≤ varietyDegree K V := by
  rw [varietyDegree_eq_sum_components hfin, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun W hW ↦ one_le_varietyDegree_of_isIrreducible
    (mem_affineZariskiIrreducibleComponents_iff.mp (hfin.mem_toFinset.mp hW)).1.2

/-- Hypersurface slicing for irreducible affine varieties over an algebraically closed field. -/
theorem variety_hypersurface_slice {K : Type*} [Field K] [IsAlgClosed K] {n D : ℕ}
    {V : Set (Fin n → K)} (hV : IsAffineVariety K V)
    (hirr : @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n)) V)
    (hd : 1 ≤ varietyDim K V) {f : MvPolynomial (Fin n) K} (hfD : f.totalDegree ≤ D)
    (hne : ({x : Fin n → K | MvPolynomial.aeval x f = 0} ∩ V).Nonempty)
    (hproper : {x : Fin n → K | MvPolynomial.aeval x f = 0} ∩ V ≠ V) :
    let Z := {x : Fin n → K | MvPolynomial.aeval x f = 0} ∩ V
    ∃ hfin : (affineZariskiIrreducibleComponents Z).Finite,
      (∀ W ∈ affineZariskiIrreducibleComponents Z, IsAffineVariety K W ∧
        @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n)) W ∧
        varietyDim K W = varietyDim K V - 1) ∧
      ∑ W ∈ hfin.toFinset, varietyDegree K W ≤ D * varietyDegree K V ∧
      hfin.toFinset.card ≤ D * varietyDegree K V := by
  intro Z; let P := MvPolynomial.vanishingIdeal K V
  have _ : P.IsPrime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.mp hirr
  have hVP : MvPolynomial.zeroLocus K P = V := by
    have h := isClosed_affineZariski_iff_zariskiClosure.mp ((isAffineVariety_def V).mp hV)
    rwa [MvPolynomial.zariskiClosure_apply] at h
  have hZ_eq : Z = MvPolynomial.zeroLocus K (P ⊔ Ideal.span {f}) := by
    dsimp only [Z]; rw [Set.inter_comm, ← hVP, MvPolynomial.zeroLocus_sup, zeroLocus_span]
    ext x; simp [Set.mem_inter_iff]
  have hfP : f ∉ P := fun hf ↦ hproper <| Set.Subset.antisymm Set.inter_subset_right fun x hx ↦
    ⟨hf x hx, hx⟩
  have htop : P ⊔ Ideal.span {f} ≠ ⊤ := fun ht ↦ let ⟨x, hx⟩ := hne
    by change x ∈ Z at hx; rw [hZ_eq, ht, MvPolynomial.zeroLocus_top] at hx; exact hx
  obtain ⟨hmin_fin, _, hmin_dim, hmin_deg⟩ := hypersurface_slice_dim_and_degree P hd hfP htop hfD
  obtain ⟨hcomp_eq, hinj⟩ :=
    affineZariskiIrreducibleComponents_zeroLocus (K := K) (P ⊔ Ideal.span {f})
  rw [← hZ_eq] at hcomp_eq
  have hfin : (affineZariskiIrreducibleComponents Z).Finite := hcomp_eq ▸ hmin_fin.image _
  refine ⟨hfin, fun W hW ↦ ?_, ?_⟩
  · have hW_irr := (mem_affineZariskiIrreducibleComponents_iff.mp hW).1.2
    rw [hcomp_eq] at hW; obtain ⟨Q, hQ, rfl⟩ := hW
    obtain ⟨hQp, hQd⟩ := hmin_dim Q hQ; have _ : Q.IsPrime := hQp
    refine ⟨(isAffineVariety_def _).mpr (isClosed_affineZariski_zeroLocus Q), hW_irr, ?_⟩
    rw [varietyDim_def, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus Q, hQd, varietyDim_def]
  · classical
    have hsum_eq : ∑ W ∈ hfin.toFinset, varietyDegree K W =
        ∑ Q ∈ hmin_fin.toFinset, idealDegree Q := by
      rw [show hfin.toFinset = hmin_fin.toFinset.image (fun Q ↦ MvPolynomial.zeroLocus K Q) by
        ext W; simp [hcomp_eq], Finset.sum_image (fun Q₁ h₁ Q₂ h₂ heq ↦
          hinj (hmin_fin.mem_toFinset.mp h₁) (hmin_fin.mem_toFinset.mp h₂) heq)]
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      have _ : Q.IsPrime := (hmin_dim Q (hmin_fin.mem_toFinset.mp hQ)).1
      have hZQ_irr : @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n))
          (MvPolynomial.zeroLocus K Q) := by
        rw [isIrreducible_affineZariski_iff_isPrime_vanishingIdeal,
          MvPolynomial.IsPrime.vanishingIdeal_zeroLocus Q]; infer_instance
      rw [varietyDegree_of_isIrreducible hZQ_irr, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus Q]
    have hbound : ∑ W ∈ hfin.toFinset, varietyDegree K W ≤ D * varietyDegree K V := by
      rw [hsum_eq, varietyDegree_of_isIrreducible hirr]; exact hmin_deg
    exact ⟨hbound, (card_components_le_varietyDegree hfin).trans
      (by rwa [varietyDegree_eq_sum_components hfin])⟩

/-- **Dvir's Hyperplane Slicing Theorem**: proper nonempty hyperplane slices drop dimension by `1`
and have component degree sum at most `varietyDegree K V`. -/
theorem dvir_hyperplane_slice {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {V : Set (Fin n → K)} (hV : IsAffineVariety K V)
    (hirr : @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n)) V)
    (hd : 1 ≤ varietyDim K V) {ℓ : MvPolynomial (Fin n) K} (hℓ : ℓ.totalDegree ≤ 1)
    (hne : ({x : Fin n → K | MvPolynomial.aeval x ℓ = 0} ∩ V).Nonempty)
    (hproper : {x : Fin n → K | MvPolynomial.aeval x ℓ = 0} ∩ V ≠ V) :
    let Z := {x : Fin n → K | MvPolynomial.aeval x ℓ = 0} ∩ V
    ∃ hfin : (affineZariskiIrreducibleComponents Z).Finite,
      (∀ W ∈ affineZariskiIrreducibleComponents Z, IsAffineVariety K W ∧
        @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n)) W ∧
        varietyDim K W = varietyDim K V - 1) ∧
      ∑ W ∈ hfin.toFinset, varietyDegree K W ≤ varietyDegree K V ∧
      hfin.toFinset.card ≤ varietyDegree K V := by
  simpa only [one_mul] using variety_hypersurface_slice hV hirr hd hℓ hne hproper

private lemma exists_subset_of_isIrreducible_biUnion {X ι : Type*} [TopologicalSpace X]
    {Z : Set X} (hZ : IsIrreducible Z) {s : Finset ι} {F : ι → Set X}
    (hF : ∀ i ∈ s, IsClosed (F i)) (hsub : Z ⊆ ⋃ i ∈ s, F i) : ∃ i ∈ s, Z ⊆ F i := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨x, hx⟩ := hZ.1; exact absurd (hsub hx) (by simp)
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert] at hsub
    by_cases hZa : Z ⊆ F a
    · exact ⟨a, Finset.mem_insert_self a s, hZa⟩
    · have hZs : Z ⊆ ⋃ i ∈ s, F i := by
        by_contra hnot
        obtain ⟨x, hxZ, hxa⟩ := Set.not_subset.mp hZa
        obtain ⟨y, hyZ, hys⟩ := Set.not_subset.mp hnot
        obtain ⟨z, hzZ, hza, hzs⟩ := hZ.2 _ _ (hF a (Finset.mem_insert_self a s)).isOpen_compl
          (s.finite_toSet.isClosed_biUnion fun i hi ↦
            hF i (Finset.mem_insert_of_mem hi)).isOpen_compl ⟨x, hxZ, hxa⟩ ⟨y, hyZ, hys⟩
        exact (hsub hzZ).elim hza hzs
      obtain ⟨i, hi, hZi⟩ := ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) hZs
      exact ⟨i, Finset.mem_insert_of_mem hi, hZi⟩

private lemma sum_biUnion_le_nat {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (w : α → ℕ) :
    ∑ x ∈ s.biUnion t, w x ≤ ∑ i ∈ s, ∑ x ∈ t i, w x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has, ← Finset.union_sdiff_self_eq_union,
      Finset.sum_union Finset.disjoint_sdiff]
    exact Nat.add_le_add_left ((Finset.sum_le_sum_of_subset Finset.sdiff_subset).trans ih) _

/-- **Affine Bézout's Theorem**: for nonzero `f : Fin m → MvPolynomial (Fin n) K`, the common zero
locus has finitely many components with degree sum at most `∏ i, (f i).totalDegree`. -/
theorem affineBezout {K : Type*} [Field K] [IsAlgClosed K] {m n : ℕ}
    (f : Fin m → MvPolynomial (Fin n) K) (hf : ∀ i, f i ≠ 0) :
    let V := MvPolynomial.zeroLocus K (Ideal.span (Set.range f))
    ∃ hfin : (affineZariskiIrreducibleComponents V).Finite,
      (∀ W ∈ affineZariskiIrreducibleComponents V,
        IsAffineVariety K W ∧ @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n)) W) ∧
      varietyDegree K V = ∑ W ∈ hfin.toFinset, varietyDegree K W ∧
      ∑ W ∈ hfin.toFinset, varietyDegree K W ≤ ∏ i : Fin m, (f i).totalDegree ∧
      hfin.toFinset.card ≤ ∏ i : Fin m, (f i).totalDegree := by
  classical
  induction m with
  | zero =>
    intro V; have hV_univ : V = Set.univ := by simp [V, Set.range_eq_empty]
    obtain ⟨hfin, hcomp, _⟩ := finite_affineZariskiIrreducibleComponents_of_isAffineVariety
      ((isAffineVariety_def V).mpr (isClosed_affineZariski_zeroLocus _))
    have hdeg1 : varietyDegree K V = 1 := by rw [hV_univ, varietyDegree_univ]
    have hsum := varietyDegree_eq_sum_components hfin
    exact ⟨hfin, hcomp, hsum, by simp [← hsum, hdeg1],
      (card_components_le_varietyDegree hfin).trans (by simp [hdeg1])⟩
  | succ m ih =>
    intro V; let f₀ : Fin m → MvPolynomial (Fin n) K := fun i ↦ f i.castSucc
    let g := f (Fin.last m); let V₀ := MvPolynomial.zeroLocus K (Ideal.span (Set.range f₀))
    let Hg : Set (Fin n → K) := {x | MvPolynomial.aeval x g = 0}
    have hrng : Set.range f = Set.range f₀ ∪ {g} := by
      ext p; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, f₀, g]
      exact ⟨fun ⟨i, hi⟩ ↦ Fin.lastCases (motive := fun i ↦ f i = p → _)
          (fun hl ↦ Or.inr hl.symm) (fun j hj ↦ Or.inl ⟨j, hj⟩) i hi,
        fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨j.castSucc, hj⟩) (fun hp ↦ ⟨Fin.last m, hp.symm⟩)⟩
    have hV_eq : V = Hg ∩ V₀ := by
      dsimp only [V, V₀]; rw [hrng, Ideal.span_union, MvPolynomial.zeroLocus_sup, Set.inter_comm,
        MvPolynomial.zeroLocus_span]; ext x; simp [Hg]
    obtain ⟨hfin, hcomp, _⟩ := finite_affineZariskiIrreducibleComponents_of_isAffineVariety
      ((isAffineVariety_def V).mpr (isClosed_affineZariski_zeroLocus _))
    have hsum_V := varietyDegree_eq_sum_components hfin
    rcases eq_or_lt_of_le (Nat.zero_le g.totalDegree) with hg0 | hg_pos
    · have hgC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hg0.symm
      have hc0 : g.coeff 0 ≠ 0 := fun h0 ↦ hf (Fin.last m) (by change g = 0; rw [hgC, h0, map_zero])
      have hV_emp : V = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hc0 (by have hxH : MvPolynomial.aeval x g = 0 := (hV_eq ▸ hx).1; rwa [hgC, aeval_C] at hxH)
      have hdeg0 : varietyDegree K V = 0 := by rw [hV_emp, varietyDegree_empty]
      exact ⟨hfin, hcomp, hsum_V, by rw [← hsum_V, hdeg0]; exact Nat.zero_le _,
        (card_components_le_varietyDegree hfin).trans (by rw [hdeg0]; exact Nat.zero_le _)⟩
    · obtain ⟨hfin₀, hcomp₀, _, hdeg₀, _⟩ := ih f₀ (fun i ↦ hf i.castSucc)
      have hV₀_cov : V₀ = ⋃ W ∈ hfin₀.toFinset, W := by
        simpa using (finite_affineZariskiIrreducibleComponents_of_isAffineVariety
          ((isAffineVariety_def V₀).mpr (isClosed_affineZariski_zeroLocus _))).2.2
      have hslice_cl (W : Set (Fin n → K)) (hW : IsAffineVariety K W) :
          IsAffineVariety K (Hg ∩ W) := by
        let _ : TopologicalSpace (Fin n → K) := affineZariskiTopology K (Fin n)
        have hHg : IsClosed Hg := by
          rw [show Hg = MvPolynomial.zeroLocus K (Ideal.span {g}) by
            rw [MvPolynomial.zeroLocus_span]; ext x; simp [Hg]]
          exact isClosed_affineZariski_zeroLocus _
        exact (isAffineVariety_def _).mpr (hHg.inter ((isAffineVariety_def W).mp hW))
      let Cand : Set (Fin n → K) → Finset (Set (Fin n → K)) := fun W ↦
        if hW : IsAffineVariety K W then
          (finite_affineZariskiIrreducibleComponents_of_isAffineVariety
            (hslice_cl W hW)).1.toFinset else ∅
      have hCand_deg : ∀ W ∈ hfin₀.toFinset,
          ∑ U ∈ Cand W, varietyDegree K U ≤ g.totalDegree * varietyDegree K W := fun W hW₀ ↦ by
        obtain ⟨hW_cl, hW_irr⟩ := hcomp₀ W (hfin₀.mem_toFinset.mp hW₀)
        have hfin_s := (finite_affineZariskiIrreducibleComponents_of_isAffineVariety
          (hslice_cl W hW_cl)).1
        simp only [Cand, hW_cl, ↓reduceDIte]
        by_cases hne : (Hg ∩ W).Nonempty
        · by_cases hprop : Hg ∩ W = W
          · have hcomp_W : affineZariskiIrreducibleComponents (Hg ∩ W) = {W} := by
              rw [hprop]; exact affineZariskiIrreducibleComponents_of_isIrreducible hW_irr
            rw [show hfin_s.toFinset = {W} by ext U; simp [hcomp_W], Finset.sum_singleton]
            exact le_mul_of_one_le_left (Nat.zero_le _) hg_pos
          · have hd_pos : 1 ≤ varietyDim K W := by
              by_contra hd0
              obtain ⟨x, rfl⟩ := exists_eq_singleton_of_varietyDim_eq_zero hW_cl hW_irr (by omega)
              obtain ⟨y, hyH, hyx⟩ := hne; rw [Set.mem_singleton_iff.mp hyx] at hyH
              exact hprop (Set.Subset.antisymm Set.inter_subset_right
                fun z hz ↦ ⟨(Set.mem_singleton_iff.mp hz) ▸ hyH, hz⟩)
            obtain ⟨hfin', _, hsum', _⟩ :=
              variety_hypersurface_slice hW_cl hW_irr hd_pos (le_refl g.totalDegree) hne hprop
            rwa [show hfin_s.toFinset = hfin'.toFinset by
              ext U; simp only [Set.Finite.mem_toFinset]; rfl]
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          rw [← varietyDegree_eq_sum_components hfin_s, hne, varietyDegree_empty]
          exact Nat.zero_le _
      have hsub_cand : hfin.toFinset ⊆ hfin₀.toFinset.biUnion Cand := fun Z hZ ↦ by
        have hZ_mem := hfin.mem_toFinset.mp hZ
        obtain ⟨hZ_sub, hZ_irr⟩ := (mem_affineZariskiIrreducibleComponents_iff.mp hZ_mem).1
        let _ : TopologicalSpace (Fin n → K) := affineZariskiTopology K (Fin n)
        have hZ_union : Z ⊆ ⋃ W ∈ hfin₀.toFinset, (Hg ∩ W) := fun x hx ↦ by
          have hxV := hV_eq ▸ hZ_sub hx; rw [hV₀_cov] at hxV
          obtain ⟨hxH, _, ⟨W, rfl⟩, _, ⟨hW₀, rfl⟩, hxW⟩ := hxV; exact Set.mem_biUnion hW₀ ⟨hxH, hxW⟩
        obtain ⟨W, hW₀, hZW⟩ := exists_subset_of_isIrreducible_biUnion hZ_irr (fun W hW ↦
          (isAffineVariety_def _).mp (hslice_cl W (hcomp₀ W (hfin₀.mem_toFinset.mp hW)).1)) hZ_union
        have hW_cl := (hcomp₀ W (hfin₀.mem_toFinset.mp hW₀)).1
        obtain ⟨hfin_s, hcomp_s, hcov_s⟩ :=
          finite_affineZariskiIrreducibleComponents_of_isAffineVariety (hslice_cl W hW_cl)
        have hZW_u : Z ⊆ ⋃ U ∈ hfin_s.toFinset, U := fun x hx ↦ by
          obtain ⟨_, ⟨U, rfl⟩, _, ⟨hUs, rfl⟩, hxU⟩ := hcov_s ▸ hZW hx
          exact Set.mem_biUnion (hfin_s.mem_toFinset.mpr hUs) hxU
        obtain ⟨U, hU_s, hZU⟩ := exists_subset_of_isIrreducible_biUnion hZ_irr
          (fun U hU ↦ (isAffineVariety_def U).mp (hcomp_s U (hfin_s.mem_toFinset.mp hU)).1) hZW_u
        have hU_mem := hfin_s.mem_toFinset.mp hU_s
        have hU_sub_V : U ⊆ V := hV_eq ▸ (mem_affineZariskiIrreducibleComponents_iff.mp
          hU_mem).1.1.trans (Set.inter_subset_inter_right Hg
            (by rw [hV₀_cov]; exact Set.subset_biUnion_of_mem (u := id) hW₀))
        have hZU_eq : Z = U := Set.Subset.antisymm hZU
          ((mem_affineZariskiIrreducibleComponents_iff.mp hZ_mem).2 U hU_sub_V
            (mem_affineZariskiIrreducibleComponents_iff.mp hU_mem).1.2 hZU)
        rw [Finset.mem_biUnion]; exact ⟨W, hW₀, by simp [Cand, hW_cl, hZU_eq, hU_mem]⟩
      have htot : ∑ Z ∈ hfin.toFinset, varietyDegree K Z ≤ ∏ i : Fin (m + 1), (f i).totalDegree :=
        calc ∑ Z ∈ hfin.toFinset, varietyDegree K Z
            ≤ ∑ Z ∈ hfin₀.toFinset.biUnion Cand, varietyDegree K Z :=
              Finset.sum_le_sum_of_subset hsub_cand
          _ ≤ ∑ W ∈ hfin₀.toFinset, ∑ U ∈ Cand W, varietyDegree K U := sum_biUnion_le_nat _ _ _
          _ ≤ ∑ W ∈ hfin₀.toFinset, g.totalDegree * varietyDegree K W := Finset.sum_le_sum hCand_deg
          _ = g.totalDegree * ∑ W ∈ hfin₀.toFinset, varietyDegree K W := (Finset.mul_sum _ _ _).symm
          _ ≤ g.totalDegree * ∏ i : Fin m, (f₀ i).totalDegree := Nat.mul_le_mul_left _ hdeg₀
          _ = ∏ i : Fin (m + 1), (f i).totalDegree := by rw [Fin.prod_univ_castSucc, mul_comm]
      exact ⟨hfin, hcomp, hsum_V, htot,
        (card_components_le_varietyDegree hfin).trans (by rwa [hsum_V])⟩

/-- Sharpness witness for `affineBezout`: `X₀ * X₁ = 0` in `Fin 2 → K` has `varietyDegree = 2`. -/
theorem varietyDegree_cross_finTwo (K : Type*) [Field K] [IsAlgClosed K] :
    varietyDegree K (MvPolynomial.zeroLocus K
      (Ideal.span (Set.range (fun _ : Fin 1 ↦ (X 0 * X 1 : MvPolynomial (Fin 2) K))))) = 2 := by
  let f : Fin 1 → MvPolynomial (Fin 2) K := fun _ ↦ X 0 * X 1
  obtain ⟨hfin, _, hsum, hle, _⟩ := affineBezout f (fun _ ↦ mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))
  rw [Fintype.prod_unique, Fin.default_eq_zero, show f 0 = X 0 * X 1 from rfl] at hle
  have hle2 : ∑ W ∈ hfin.toFinset, varietyDegree K W ≤ 2 :=
    hle.trans ((totalDegree_mul (X 0) (X 1)).trans (by rw [totalDegree_X, totalDegree_X]))
  let V := MvPolynomial.zeroLocus K (Ideal.span (Set.range f))
  let L₀ : Submodule K (Fin 2 → K) := LinearMap.ker (LinearMap.proj (R := K) (0 : Fin 2))
  let L₁ : Submodule K (Fin 2 → K) := LinearMap.ker (LinearMap.proj (R := K) (1 : Fin 2))
  let C : Bool → Set (Fin 2 → K) := fun b ↦ if b then L₀ else L₁
  have hcomp_eq : affineZariskiIrreducibleComponents V = Set.range C :=
    affineZariskiIrreducibleComponents_eq_range_of_cover C
      (fun b ↦ by cases b <;> exact isClosed_affineZariski_submodule _)
      (fun b ↦ by cases b <;> exact isIrreducible_affineZariski_submodule _)
      (by ext x; simp [V, f, MvPolynomial.zeroLocus_span, L₀, L₁, C, or_comm])
      (fun b₁ b₂ hsub ↦ by
        cases b₁ <;> cases b₂
        · rfl
        · exfalso; have h := hsub (by simp [C, L₁] : (![1, 0] : Fin 2 → K) ∈ _); simp [C, L₀] at h
        · exfalso; have h := hsub (by simp [C, L₀] : (![0, 1] : Fin 2 → K) ∈ _); simp [C, L₁] at h
        · rfl)
  have hne : (L₀ : Set (Fin 2 → K)) ≠ L₁ := fun heq ↦ by
    have h : (![0, 1] : Fin 2 → K) ∈ (L₀ : Set (Fin 2 → K)) := by simp [L₀]
    rw [heq] at h; simp [L₁] at h
  have hsub : ({(L₀ : Set (Fin 2 → K)), (L₁ : Set (Fin 2 → K))} : Finset _) ⊆ hfin.toFinset := by
    intro W hW; simp only [Finset.mem_insert, Finset.mem_singleton] at hW
    exact hW.elim (fun h ↦ h ▸ hfin.mem_toFinset.mpr (hcomp_eq ▸ ⟨true, rfl⟩))
      (fun h ↦ h ▸ hfin.mem_toFinset.mpr (hcomp_eq ▸ ⟨false, rfl⟩))
  have hge := (by simpa [Finset.card_pair hne] using Finset.card_le_card hsub : 2 ≤ _).trans
    (card_components_le_varietyDegree hfin)
  have hle' : varietyDegree K V ≤ 2 := hsum ▸ hle2; dsimp only [V, f] at hge hle'; omega

end Varieties
end AlgebraicGeometry
