/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
public import TauCeti.NumberTheory.NumberField.Global.Places.Height
public import TauCeti.RingTheory.DedekindDomain.SInteger.Congruence
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
public import PaperLib.NumberTheory.ArithmeticInterpretability.PadeApprox

/-!
# Fifth-Power `S`-Unit Equation Finiteness via Padé Approximation

This module proves unconditional finiteness of the fifth-power `S`-unit equation
`A * x^5 - B * y^5 = D` over any number field `K` (`finite_fifth_power_sunit_eq`), combining the
explicit Padé approximations from `PadeApprox.lean` with Northcott's theorem, the global product
formula, compact ball coverings, and finite-place congruence pigeonholing.
-/

public section
noncomputable section

open Finset Function Height IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open NumberField NumberField.InfinitePlace Real TauCeti.GlobalNumberFields
open PadeApprox
open scoped NumberField

namespace NumberField

universe u

variable {K : Type u} [Field K] [NumberField K]

/-! ### Auxiliary algebra, polynomial, and height bounds -/

private lemma map_aeval_int {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : Polynomial ℤ) (x : R) :
    f (Polynomial.aeval x p) = Polynomial.aeval (f x) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

private lemma norm_aeval_int_le (p : Polynomial ℤ) {r : ℕ} (hdeg : p.natDegree ≤ r)
    {B : ℝ} (hB : 0 ≤ B) (hcoeff : ∀ k, |(p.coeff k : ℝ)| ≤ B) (z : ℂ) :
    ‖Polynomial.aeval z p‖ ≤ (r + 1 : ℝ) * B * (max 1 ‖z‖) ^ r := by
  rw [Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℂ) (Nat.lt_succ_of_le hdeg) z]
  refine (norm_sum_le _ _).trans ?_
  have hterm (k : ℕ) (hk : k ∈ Finset.range (r + 1)) :
      ‖algebraMap ℤ ℂ (p.coeff k) * z ^ k‖ ≤ B * (max 1 ‖z‖) ^ r := by
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [norm_mul, norm_pow, eq_intCast, Complex.norm_intCast]
    have hz_le : ‖z‖ ^ k ≤ (max 1 ‖z‖) ^ r :=
      (pow_le_pow_left₀ (norm_nonneg z) (le_max_right 1 ‖z‖) k).trans
        (pow_le_pow_right₀ (le_max_left 1 ‖z‖) hkr)
    exact mul_le_mul (hcoeff k) hz_le (pow_nonneg (norm_nonneg z) k) hB
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_assoc]

omit [NumberField K] in
private lemma abv_sum_range_le (v : AbsoluteValue K ℝ)
    (hna : ∀ x y : K, v (x + y) ≤ max (v x) (v y))
    {f : ℕ → K} {B : ℝ} (hB : 0 ≤ B) :
    ∀ n : ℕ, (∀ k < n, v (f k) ≤ B) → v (∑ k ∈ Finset.range n, f k) ≤ B
  | 0, _ => by simp only [Finset.range_zero, Finset.sum_empty, AbsoluteValue.map_zero]; exact hB
  | n + 1, hf => by
      rw [Finset.sum_range_succ]
      refine (hna _ _).trans (max_le ?_ (hf n (Nat.lt_succ_self n)))
      exact abv_sum_range_le v hna hB n fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)

private lemma adicAbv_aeval_int_le (q : HeightOneSpectrum (𝓞 K)) (p : Polynomial ℤ) {r : ℕ}
    (hdeg : p.natDegree ≤ r) (z : K) :
    HeightOneSpectrum.adicAbv K q (Polynomial.aeval z p) ≤
      (max 1 (HeightOneSpectrum.adicAbv K q z)) ^ r := by
  rw [Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range' (algebraMap ℤ K) (Nat.lt_succ_of_le hdeg) z]
  refine abv_sum_range_le (HeightOneSpectrum.adicAbv K q)
    (HeightOneSpectrum.adicAbv_add_le_max K q)
    (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) r) (r + 1) ?_
  intro k hk
  have hkr : k ≤ r := Nat.lt_succ_iff.mp hk
  rw [map_mul, map_pow, eq_intCast]
  have hc : HeightOneSpectrum.adicAbv K q (p.coeff k : K) ≤ 1 :=
    HeightOneSpectrum.adicAbv_intCast_le_one K q (p.coeff k)
  have hz : HeightOneSpectrum.adicAbv K q z ^ k ≤
      (max 1 (HeightOneSpectrum.adicAbv K q z)) ^ r :=
    (pow_le_pow_left₀ ((HeightOneSpectrum.adicAbv K q).nonneg z) (le_max_right _ _) k).trans
      (pow_le_pow_right₀ (le_max_left _ _) hkr)
  calc
    HeightOneSpectrum.adicAbv K q (p.coeff k : K) * HeightOneSpectrum.adicAbv K q z ^ k
        ≤ 1 * (max 1 (HeightOneSpectrum.adicAbv K q z)) ^ r :=
      mul_le_mul hc hz (pow_nonneg ((HeightOneSpectrum.adicAbv K q).nonneg z) k) zero_le_one
    _ = (max 1 (HeightOneSpectrum.adicAbv K q z)) ^ r := one_mul _

private lemma posLog_eq_log_max_one {x : ℝ} (hx : 0 < x) :
    log⁺ x = Real.log (max 1 x) := by
  rw [posLog_apply]
  rcases le_total 1 x with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_nonneg h)]
  · rw [max_eq_left h, Real.log_one, max_eq_left (Real.log_nonpos hx.le h)]

private lemma logHeight₁_one_sub_le (x : K) :
    logHeight₁ (1 - x) ≤ logHeight₁ x + (Fintype.card (InfinitePlace K) : ℝ) * Real.log 4 := by
  have hfin : ∀ q : HeightOneSpectrum (𝓞 K),
      log⁺ (normalizedAbsValue (Sum.inl q) (1 - x)) ≤
        log⁺ (normalizedAbsValue (Sum.inl q) x) := by
    intro q
    simp only [normalizedAbsValue_inl]
    have h1 : HeightOneSpectrum.adicAbv K q (1 - x) ≤
        max 1 (HeightOneSpectrum.adicAbv K q x) := by
      rw [sub_eq_add_neg]
      refine (HeightOneSpectrum.adicAbv_add_le_max K q 1 (-x)).trans ?_
      rw [map_one, (HeightOneSpectrum.adicAbv K q).map_neg]
    have h2 := posLog_le_posLog
      (neg_one_lt_zero.le.trans ((HeightOneSpectrum.adicAbv K q).nonneg _)) h1
    refine h2.trans_eq ?_
    rw [posLog_apply, posLog_apply]
    rcases le_total 1 (HeightOneSpectrum.adicAbv K q x) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, Real.log_one, max_self, max_eq_left]
      rcases eq_or_lt_of_le ((HeightOneSpectrum.adicAbv K q).nonneg x) with h0 | hpos
      · rw [← h0, Real.log_zero]
      · exact Real.log_nonpos hpos.le h
  have hinf : ∀ w : InfinitePlace K,
      log⁺ (normalizedAbsValue (Sum.inr w) (1 - x)) ≤
        log⁺ (normalizedAbsValue (Sum.inr w) x) + Real.log 4 := by
    intro w
    simp only [normalizedAbsValue_inr]
    have hm2 : w.mult ≤ 2 := by
      rw [InfinitePlace.mult]; split_ifs <;> omega
    have htri : w (1 - x) ≤ 2 * max 1 (w x) := by
      rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq, map_sub, map_one]
      have hsub := norm_sub_le (1 : ℂ) (w.embedding x)
      rw [norm_one] at hsub
      linarith [le_max_left (1 : ℝ) ‖w.embedding x‖, le_max_right (1 : ℝ) ‖w.embedding x‖]
    have hpow : w (1 - x) ^ w.mult ≤ 4 * max 1 (w x ^ w.mult) := by
      have h1 := pow_le_pow_left₀ (apply_nonneg w _) htri w.mult
      rw [mul_pow] at h1
      have h2 : (2 : ℝ) ^ w.mult ≤ 4 :=
        (pow_le_pow_right₀ (by norm_num) hm2).trans (by norm_num)
      have h3 : (max 1 (w x)) ^ w.mult = max 1 (w x ^ w.mult) := by
        rcases le_total 1 (w x) with h | h
        · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
        · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ (apply_nonneg w x) h)]
      rw [h3] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (le_trans zero_le_one (le_max_left _ _)))
    have hmax_pos : (0 : ℝ) < max 1 (w x ^ w.mult) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h4pos : (0 : ℝ) < 4 * max 1 (w x ^ w.mult) := by positivity
    have h4ge : 1 ≤ 4 * max 1 (w x ^ w.mult) := by linarith [le_max_left (1 : ℝ) (w x ^ w.mult)]
    have hle := posLog_le_posLog
      (neg_one_lt_zero.le.trans (pow_nonneg (apply_nonneg w _) _)) hpow
    refine hle.trans ?_
    rw [posLog_eq_log_max_one h4pos, max_eq_right h4ge,
      Real.log_mul (by norm_num) hmax_pos.ne']
    have hlogmax : Real.log (max 1 (w x ^ w.mult)) = log⁺ (w x ^ w.mult) := by
      rw [posLog_apply]
      rcases le_total 1 (w x ^ w.mult) with h | h
      · rw [max_eq_right h, max_eq_right (Real.log_nonneg h)]
      · rw [max_eq_left h, Real.log_one, max_eq_left]
        rcases eq_or_lt_of_le (pow_nonneg (apply_nonneg w x) w.mult) with h0 | hpos
        · rw [← h0, Real.log_zero]
        · exact Real.log_nonpos hpos.le h
    linarith
  have hsupp (y : K) :
      HasFiniteSupport fun v : Place K ↦ log⁺ (normalizedAbsValue v y) := by
    simpa only [← posLog_apply] using
      HasFiniteSupport.fun_comp (hasFiniteSupport_log_normalizedAbsValue y) (g := max 0)
        (max_self 0)
  have hsupp_inl (y : K) :
      HasFiniteSupport fun q : HeightOneSpectrum (𝓞 K) ↦
        log⁺ (normalizedAbsValue (Sum.inl q) y) :=
    (hsupp y).preimage Sum.inl_injective.injOn
  rw [logHeight₁_eq_finsum_posLog_normalizedAbsValue,
    logHeight₁_eq_finsum_posLog_normalizedAbsValue,
    TauCeti.finsum_sum_type _ (hsupp_inl (1 - x)) (Set.toFinite _),
    TauCeti.finsum_sum_type _ (hsupp_inl x) (Set.toFinite _),
    finsum_eq_sum_of_fintype (α := InfinitePlace K),
    finsum_eq_sum_of_fintype (α := InfinitePlace K)]
  have hfin_sum :
      (∑ᶠ q : HeightOneSpectrum (𝓞 K), log⁺ (normalizedAbsValue (Sum.inl q) (1 - x))) ≤
        ∑ᶠ q : HeightOneSpectrum (𝓞 K), log⁺ (normalizedAbsValue (Sum.inl q) x) :=
    finsum_le_finsum (hsupp_inl (1 - x)) (hsupp_inl x) hfin
  have hinf_sum :
      (∑ w : InfinitePlace K, log⁺ (normalizedAbsValue (Sum.inr w) (1 - x))) ≤
        (∑ w : InfinitePlace K, log⁺ (normalizedAbsValue (Sum.inr w) x)) +
          (Fintype.card (InfinitePlace K) : ℝ) * Real.log 4 := by
    calc
      ∑ w : InfinitePlace K, log⁺ (normalizedAbsValue (Sum.inr w) (1 - x))
          ≤ ∑ w : InfinitePlace K, (log⁺ (normalizedAbsValue (Sum.inr w) x) + Real.log 4) :=
        Finset.sum_le_sum fun w _ ↦ hinf w
      _ = (∑ w : InfinitePlace K, log⁺ (normalizedAbsValue (Sum.inr w) x)) +
            (Fintype.card (InfinitePlace K) : ℝ) * Real.log 4 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-! ### Finite-place congruence pigeonhole and compactness helpers -/

private lemma finite_quotient_adic_ball (q : HeightOneSpectrum (𝓞 K)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Type u) (_ : Finite F) (φ : {x : K // HeightOneSpectrum.adicAbv K q x = 1} → F),
      ∀ x y : {x : K // HeightOneSpectrum.adicAbv K q x = 1},
        φ x = φ y → HeightOneSpectrum.adicAbv K q ((x : K) / (y : K) - 1) ≤ δ := by
  have hN_gt : (1 : ℝ) < (Ideal.absNorm q.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm q
  have hN_pos : (0 : ℝ) < (Ideal.absNorm q.asIdeal : ℝ) := lt_trans zero_lt_one hN_gt
  have hinv_lt : ((Ideal.absNorm q.asIdeal : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ hN_gt
  obtain ⟨e₀, he₀⟩ := exists_pow_lt_of_lt_one hδ hinv_lt
  let e : ℕ := e₀ + 1
  have he_le : ((Ideal.absNorm q.asIdeal : ℝ)⁻¹) ^ e ≤ δ :=
    (pow_le_pow_of_le_one (inv_nonneg.mpr hN_pos.le) hinv_lt.le (Nat.le_succ e₀)).trans he₀.le
  let m : Ideal (𝓞 K) := q.asIdeal ^ e
  have hm : m ≠ ⊥ := pow_ne_zero e q.ne_bot
  have hfin : Finite (𝓞 K ⧸ m) := Ideal.finiteQuotientOfFreeOfNeBot m hm
  have hdvd_eq (v : HeightOneSpectrum (𝓞 K)) (hv : v.asIdeal ∣ m) : v = q := by
    have hle : q.asIdeal ^ e ≤ v.asIdeal := Ideal.dvd_iff_le.mp hv
    have hqle : q.asIdeal ≤ v.asIdeal := v.isPrime.le_of_pow_le hle
    exact (HeightOneSpectrum.ext_iff.mpr (q.isMaximal.eq_of_le v.isPrime.ne_top hqle)).symm
  let U : Set (HeightOneSpectrum (𝓞 K)) := {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ m}ᶜ
  have hmem (z : K) (hz : HeightOneSpectrum.adicAbv K q z = 1) : z ∈ U.integer K := by
    intro v hv
    have hvdvd : v.asIdeal ∣ m := by
      simpa only [U, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using hv
    rw [hdvd_eq v hvdvd]
    exact (normalizedAbsValue_inl_le_one_iff q z).mp
      (by simpa only [normalizedAbsValue_inl] using hz.le)
  let φ : {x : K // HeightOneSpectrum.adicAbv K q x = 1} → (𝓞 K ⧸ m) :=
    fun x ↦ m.sIntegerToQuotient ⟨x.1, hmem x.1 x.2⟩
  refine ⟨𝓞 K ⧸ m, hfin, φ, ?_⟩
  intro x y hxy
  have hy_ne : (y : K) ≠ 0 := by
    intro h0
    have h := y.2
    rw [h0, map_zero] at h
    norm_num at h
  have hinv_abv : HeightOneSpectrum.adicAbv K q ((y : K)⁻¹) = 1 := by
    rw [map_inv₀, y.2, inv_one]
  let x' : U.integer K := ⟨x.1, hmem x.1 x.2⟩
  let y' : U.integer K := ⟨y.1, hmem y.1 y.2⟩
  let yinv' : U.integer K := ⟨(y : K)⁻¹, hmem (y : K)⁻¹ hinv_abv⟩
  have hprod_one : y' * yinv' = 1 :=
    Subtype.ext (mul_inv_cancel₀ hy_ne)
  have hquot_one : m.sIntegerToQuotient (x' * yinv') = 1 := by
    rw [map_mul]
    change φ x * m.sIntegerToQuotient yinv' = 1
    rw [hxy]
    change m.sIntegerToQuotient y' * m.sIntegerToQuotient yinv' = 1
    rw [← map_mul, hprod_one, map_one]
  have hval := (m.sIntegerToQuotient_eq_one_iff hm (x' * yinv')).mp hquot_one q
    (dvd_pow_self q.asIdeal (by omega))
  have hcount :
      (Associates.mk q.asIdeal).count (Associates.mk m).factors = e := by
    have hq0 : Associates.mk q.asIdeal ≠ 0 := by simpa using q.ne_bot
    change (Associates.mk q.asIdeal).count (Associates.mk (q.asIdeal ^ e)).factors = e
    rw [Associates.mk_pow, Associates.count_pow hq0 q.associates_irreducible,
      Associates.count_self q.associates_irreducible, mul_one]
  rw [hcount] at hval
  have hcoe : ((x' * yinv' : U.integer K) : K) = (x : K) / (y : K) :=
    (div_eq_mul_inv (x : K) (y : K)).symm
  rw [hcoe] at hval
  rcases eq_or_ne ((x : K) / (y : K) - 1) 0 with hz0 | hz0
  · rw [hz0, map_zero]
    exact hδ.le
  · have hv_ne : q.valuation K ((x : K) / (y : K) - 1) ≠ 0 :=
      (q.valuation K).ne_zero_iff.mpr hz0
    have hlog_le : WithZero.log (q.valuation K ((x : K) / (y : K) - 1)) ≤ -(e : ℤ) := by
      rw [← WithZero.exp_le_exp, WithZero.exp_log hv_ne]
      exact hval
    have hlogN_pos : 0 < Real.log (Ideal.absNorm q.asIdeal) := Real.log_pos hN_gt
    have habv_pos : 0 < HeightOneSpectrum.adicAbv K q ((x : K) / (y : K) - 1) :=
      (HeightOneSpectrum.adicAbv K q).pos hz0
    have hlog_abv :
        Real.log (HeightOneSpectrum.adicAbv K q ((x : K) / (y : K) - 1)) ≤
          Real.log (((Ideal.absNorm q.asIdeal : ℝ)⁻¹) ^ e) := by
      rw [NumberField.HeightOneSpectrum.log_adicAbv, Real.log_pow, Real.log_inv]
      have hcast : ((WithZero.log (q.valuation K ((x : K) / (y : K) - 1)) : ℤ) : ℝ) ≤ -(e : ℝ) := by
        exact_mod_cast hlog_le
      nlinarith
    have hpow_pos : (0 : ℝ) < ((Ideal.absNorm q.asIdeal : ℝ)⁻¹) ^ e := by positivity
    exact ((Real.log_le_log_iff habv_pos hpow_pos).mp hlog_abv).trans he_le

private lemma exists_unbounded_fiber {α β : Type*} [Finite β]
    {E : Set α} {H : α → ℝ} (hH : ∀ M : ℝ, ∃ p ∈ E, M < H p) (f : α → β) :
    ∃ b : β, ∀ M : ℝ, ∃ p ∈ E, f p = b ∧ M < H p := by
  classical
  by_contra h
  push Not at h
  choose B hB using h
  let s : Finset β := (Set.toFinite (Set.univ : Set β)).toFinset
  let M₀ : ℝ := ∑ b ∈ s, max 0 (B b)
  obtain ⟨p, hpE, hpM⟩ := hH M₀
  have hle : H p ≤ B (f p) := hB (f p) p hpE rfl
  have hB_le : B (f p) ≤ M₀ :=
    (le_max_right 0 _).trans <|
      Finset.single_le_sum (fun b _ ↦ le_max_left 0 (B b))
        ((Set.Finite.mem_toFinset _).mpr trivial)
  linarith

private lemma exists_unbounded_ball_of_compact {α X : Type*} [PseudoMetricSpace X]
    {Kset : Set X} (hK : IsCompact Kset) {δ : ℝ} (hδ : 0 < δ)
    {E : Set α} {H : α → ℝ} (hH : ∀ M : ℝ, ∃ p ∈ E, M < H p)
    {g : α → X} (hg : ∀ p ∈ E, g p ∈ Kset) :
    ∃ c : X, ∀ M : ℝ, ∃ p ∈ E, dist (g p) c < δ ∧ M < H p := by
  classical
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover (fun x ↦ Metric.ball x δ)
    (fun x _ ↦ Metric.ball_mem_nhds x hδ)
  by_contra h
  push Not at h
  choose B hB using h
  let M₀ : ℝ := ∑ c ∈ s, max 0 (B c)
  obtain ⟨p, hpE, hpM⟩ := hH M₀
  have hcov : g p ∈ ⋃ c ∈ s, Metric.ball c δ := hs.2 (hg p hpE)
  simp only [Set.mem_iUnion, Metric.mem_ball] at hcov
  obtain ⟨c, hcs, hdist⟩ := hcov
  have hle : H p ≤ B c := hB c p hpE hdist
  have hB_le : B c ≤ M₀ :=
    (le_max_right 0 _).trans <|
      Finset.single_le_sum (fun c' _ ↦ le_max_left 0 (B c')) hcs
  linarith

/-! ### Modular placewise bounds for Padé linear forms -/

private def cPlace (v : Place K) : ℝ :=
  match v with
  | Sum.inl q => 4 * Real.log ((HeightOneSpectrum.adicAbv K q 5)⁻¹)
  | Sum.inr _ => 2 * Real.log 5000

private lemma cPlace_nonneg (v : Place K) : 0 ≤ cPlace (K := K) v := by
  cases v with
  | inl q =>
      have h5_ne : (5 : K) ≠ 0 := by norm_num
      have h5_pos : 0 < HeightOneSpectrum.adicAbv K q 5 := (HeightOneSpectrum.adicAbv K q).pos h5_ne
      have h5_le : HeightOneSpectrum.adicAbv K q 5 ≤ 1 := by
        simpa using HeightOneSpectrum.adicAbv_natCast_le_one K q 5
      exact mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_inv₀ h5_pos).mpr h5_le))
  | inr _ => exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))

private def padeSmall (v : Place K) (z₀ zp θ : K) : Prop :=
  match v with
  | Sum.inr w => ‖w.embedding z₀‖ ≤ 1 / 100 ∧ ‖w.embedding zp‖ ≤ 1 / 100 ∧
      ‖w.embedding θ - 1‖ ≤ 1 / 10
  | Sum.inl q =>
      HeightOneSpectrum.adicAbv K q z₀ ≤ (1 / 2) * (HeightOneSpectrum.adicAbv K q 5) ^ 4 ∧
      HeightOneSpectrum.adicAbv K q zp ≤ (1 / 2) * (HeightOneSpectrum.adicAbv K q 5) ^ 4 ∧
      HeightOneSpectrum.adicAbv K q (θ - 1) ≤ (1 / 2) * (HeightOneSpectrum.adicAbv K q 5) ^ 2

private lemma log_pade_form_le_of_small (v : Place K) (r' : ℕ) {z₀ zp θ : K}
    (hzp_ne : zp ≠ 0)
    (hΛ_ne : θ * Polynomial.aeval z₀ (padePolyP r') - Polynomial.aeval z₀ (padePolyQ r') ≠ 0)
    (hrel : θ ^ 5 * (1 - z₀) = 1 - zp)
    (hsmall : padeSmall v z₀ zp θ)
    {B : ℝ}
    (hB₁ : (2 * (r' : ℝ) + 1) * Real.log (normalizedAbsValue v z₀) ≤ B)
    (hB₂ : Real.log (normalizedAbsValue v zp) ≤ B) :
    Real.log (normalizedAbsValue v
      (θ * Polynomial.aeval z₀ (padePolyP r') - Polynomial.aeval z₀ (padePolyQ r'))) ≤
      ((r' : ℝ) + 1) * cPlace v + B := by
  let Λ : K := θ * Polynomial.aeval z₀ (padePolyP r') - Polynomial.aeval z₀ (padePolyQ r')
  cases v with
  | inr w =>
      obtain ⟨hz₀_s, hzp_s, hθ_s⟩ := hsmall
      have hrel_c : (w.embedding θ) ^ 5 * (1 - w.embedding z₀) = 1 - w.embedding zp := by
        have := congrArg w.embedding hrel
        simpa only [map_mul, map_pow, map_sub, map_one] using this
      have hpad := pade_approx_archimedean r' hrel_c hz₀_s hzp_s hθ_s
      have hΛ_c : w.embedding Λ =
          w.embedding θ * Polynomial.aeval (w.embedding z₀) (padePolyP r') -
            Polynomial.aeval (w.embedding z₀) (padePolyQ r') := by
        dsimp only [Λ]; rw [map_sub, map_mul, map_aeval_int, map_aeval_int]
      rw [← hΛ_c] at hpad
      have hmult_le : w.mult ≤ 2 := by rw [InfinitePlace.mult]; split_ifs <;> omega
      have hpow : normalizedAbsValue (Sum.inr w) Λ ≤
          (5000 ^ 2 : ℝ) ^ (r' + 1) *
            max (normalizedAbsValue (Sum.inr w) z₀ ^ (2 * r' + 1))
              (normalizedAbsValue (Sum.inr w) zp) := by
        rw [normalizedAbsValue_inr_eq_norm_embedding,
          normalizedAbsValue_inr_eq_norm_embedding,
          normalizedAbsValue_inr_eq_norm_embedding]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hpad w.mult
        rw [mul_pow] at h1
        have h2 : ((5000 : ℝ) ^ (r' + 1)) ^ w.mult ≤ (5000 ^ 2 : ℝ) ^ (r' + 1) := by
          rw [← pow_mul, ← pow_mul, mul_comm (r' + 1) w.mult]
          exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right (r' + 1) hmult_le)
        have h3 : (max (‖w.embedding z₀‖ ^ (2 * r' + 1)) ‖w.embedding zp‖) ^ w.mult =
            max ((‖w.embedding z₀‖ ^ w.mult) ^ (2 * r' + 1)) (‖w.embedding zp‖ ^ w.mult) := by
          rw [← pow_mul, mul_comm w.mult (2 * r' + 1), pow_mul]
          rcases le_total (‖w.embedding z₀‖ ^ (2 * r' + 1)) ‖w.embedding zp‖ with h | h
          · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) h _)]
          · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h _)]
        rw [h3] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h2
          (le_trans (pow_nonneg (norm_nonneg _) _) (le_max_right _ _)))
      have hΛ_pos : 0 < normalizedAbsValue (Sum.inr w) Λ := normalizedAbsValue_pos _ hΛ_ne
      have hzp_pos : 0 < normalizedAbsValue (Sum.inr w) zp := normalizedAbsValue_pos _ hzp_ne
      have hmax_pos : 0 < max (normalizedAbsValue (Sum.inr w) z₀ ^ (2 * r' + 1))
          (normalizedAbsValue (Sum.inr w) zp) := lt_of_lt_of_le hzp_pos (le_max_right _ _)
      have hlog := Real.log_le_log hΛ_pos hpow
      rw [Real.log_mul (by positivity) hmax_pos.ne', Real.log_pow, Real.log_pow] at hlog
      have hlog_max : Real.log (max (normalizedAbsValue (Sum.inr w) z₀ ^ (2 * r' + 1))
          (normalizedAbsValue (Sum.inr w) zp)) ≤ B := by
        rcases le_total (normalizedAbsValue (Sum.inr w) z₀ ^ (2 * r' + 1))
            (normalizedAbsValue (Sum.inr w) zp) with h | h
        · rw [max_eq_right h]; exact hB₂
        · rw [max_eq_left h, Real.log_pow]; push_cast; exact hB₁
      dsimp only [cPlace]
      push_cast at hlog
      linarith
  | inl q =>
      obtain ⟨hz₀_s, hzp_s, hθ_s⟩ := hsmall
      have h5_ne : (5 : K) ≠ 0 := by norm_num
      have hpad := pade_approx_nonarchimedean (HeightOneSpectrum.adicAbv K q)
        (HeightOneSpectrum.adicAbv_add_le_max K q) r' hrel hz₀_s hzp_s hθ_s
      have hΛ_pos : 0 < HeightOneSpectrum.adicAbv K q Λ :=
        (HeightOneSpectrum.adicAbv K q).pos hΛ_ne
      have hzp_pos : 0 < HeightOneSpectrum.adicAbv K q zp :=
        (HeightOneSpectrum.adicAbv K q).pos hzp_ne
      have h5_pos : 0 < HeightOneSpectrum.adicAbv K q 5 :=
        (HeightOneSpectrum.adicAbv K q).pos h5_ne
      have h5_le : HeightOneSpectrum.adicAbv K q 5 ≤ 1 := by
        simpa using HeightOneSpectrum.adicAbv_natCast_le_one K q 5
      have hinv_ge : 1 ≤ (HeightOneSpectrum.adicAbv K q 5)⁻¹ := (one_le_inv₀ h5_pos).mpr h5_le
      have hmax_pos : 0 < max (HeightOneSpectrum.adicAbv K q z₀ ^ (2 * r' + 1))
          (HeightOneSpectrum.adicAbv K q zp) := lt_of_lt_of_le hzp_pos (le_max_right _ _)
      have hlog := Real.log_le_log hΛ_pos hpad
      rw [Real.log_mul (by positivity) hmax_pos.ne', Real.log_pow] at hlog
      have hlog_max : Real.log (max (HeightOneSpectrum.adicAbv K q z₀ ^ (2 * r' + 1))
          (HeightOneSpectrum.adicAbv K q zp)) ≤ B := by
        rcases le_total (HeightOneSpectrum.adicAbv K q z₀ ^ (2 * r' + 1))
            (HeightOneSpectrum.adicAbv K q zp) with h | h
        · rw [max_eq_right h]; simpa [normalizedAbsValue_inl] using hB₂
        · rw [max_eq_left h, Real.log_pow]; push_cast
          simpa [normalizedAbsValue_inl] using hB₁
      rw [normalizedAbsValue_inl]
      dsimp only [cPlace]
      have hlog_inv_nn : 0 ≤ Real.log ((HeightOneSpectrum.adicAbv K q 5)⁻¹) :=
        Real.log_nonneg hinv_ge
      push_cast at hlog
      nlinarith

private lemma log_pade_form_le_trivial (v : Place K) (r' : ℕ) {z₀ θ : K}
    (hz₀_ne : z₀ ≠ 0) (hθ_ne : θ ≠ 0)
    (hΛ_ne : θ * Polynomial.aeval z₀ (padePolyP r') - Polynomial.aeval z₀ (padePolyQ r') ≠ 0) :
    Real.log (normalizedAbsValue v
      (θ * Polynomial.aeval z₀ (padePolyP r') - Polynomial.aeval z₀ (padePolyQ r'))) ≤
      ((r' : ℝ) + 1) * cPlace v + log⁺ (normalizedAbsValue v θ) +
        (r' : ℝ) * log⁺ (normalizedAbsValue v z₀) := by
  let Λ : K := θ * Polynomial.aeval z₀ (padePolyP r') - Polynomial.aeval z₀ (padePolyQ r')
  cases v with
  | inl q =>
      have hP_le := adicAbv_aeval_int_le q (padePolyP r') (natDegree_padePolyP_le r') z₀
      have hQ_le := adicAbv_aeval_int_le q (padePolyQ r') (natDegree_padePolyQ_le r') z₀
      have hΛ_le : HeightOneSpectrum.adicAbv K q Λ ≤
          max 1 (HeightOneSpectrum.adicAbv K q θ) *
            (max 1 (HeightOneSpectrum.adicAbv K q z₀)) ^ r' := by
        dsimp only [Λ]
        rw [sub_eq_add_neg]
        refine (HeightOneSpectrum.adicAbv_add_le_max K q _ _).trans (max_le ?_ ?_)
        · rw [map_mul]
          exact mul_le_mul (le_max_right _ _) hP_le ((HeightOneSpectrum.adicAbv K q).nonneg _)
            (le_trans zero_le_one (le_max_left _ _))
        · rw [(HeightOneSpectrum.adicAbv K q).map_neg]
          calc
            HeightOneSpectrum.adicAbv K q (Polynomial.aeval z₀ (padePolyQ r'))
                ≤ 1 * (max 1 (HeightOneSpectrum.adicAbv K q z₀)) ^ r' := by
              rw [one_mul]; exact hQ_le
            _ ≤ max 1 (HeightOneSpectrum.adicAbv K q θ) *
                  (max 1 (HeightOneSpectrum.adicAbv K q z₀)) ^ r' :=
              mul_le_mul_of_nonneg_right (le_max_left _ _)
                (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) r')
      have hΛ_pos : 0 < HeightOneSpectrum.adicAbv K q Λ :=
        (HeightOneSpectrum.adicAbv K q).pos hΛ_ne
      have hm1_pos : (0 : ℝ) < max 1 (HeightOneSpectrum.adicAbv K q θ) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hm2_pos : (0 : ℝ) < max 1 (HeightOneSpectrum.adicAbv K q z₀) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hlog := Real.log_le_log hΛ_pos hΛ_le
      rw [Real.log_mul hm1_pos.ne' (pow_pos hm2_pos r').ne', Real.log_pow] at hlog
      rw [normalizedAbsValue_inl, normalizedAbsValue_inl, normalizedAbsValue_inl,
        posLog_eq_log_max_one ((HeightOneSpectrum.adicAbv K q).pos hθ_ne),
        posLog_eq_log_max_one ((HeightOneSpectrum.adicAbv K q).pos hz₀_ne)]
      have hc_nn : 0 ≤ ((r' : ℝ) + 1) * cPlace (Sum.inl q) :=
        mul_nonneg (by positivity) (cPlace_nonneg (Sum.inl q))
      linarith
  | inr w =>
      have hP_le := norm_aeval_int_le (padePolyP r') (natDegree_padePolyP_le r')
        (B := (200 : ℝ) ^ r') (by positivity)
        (fun k ↦ by rw [coeff_padePolyP]; exact abs_padePCoeff_le r' k) (w.embedding z₀)
      have hQ_le := norm_aeval_int_le (padePolyQ r') (natDegree_padePolyQ_le r')
        (B := (200 : ℝ) ^ r') (by positivity)
        (fun k ↦ by rw [coeff_padePolyQ]; exact abs_padeQCoeff_le r' k) (w.embedding z₀)
      have hΛ_c : w.embedding Λ =
          w.embedding θ * Polynomial.aeval (w.embedding z₀) (padePolyP r') -
            Polynomial.aeval (w.embedding z₀) (padePolyQ r') := by
        dsimp only [Λ]; rw [map_sub, map_mul, map_aeval_int, map_aeval_int]
      have hr1_le : (r' + 1 : ℝ) ≤ (2 : ℝ) ^ (r' + 1) := by
        have hnat : ∀ m : ℕ, m + 1 ≤ 2 ^ (m + 1) := fun m ↦ by
          induction m with
          | zero => norm_num
          | succ n ih =>
            have : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
            omega
        exact_mod_cast hnat r'
      have hcoeff_le : 2 * ((r' + 1 : ℝ) * (200 : ℝ) ^ r') ≤ (5000 : ℝ) ^ (r' + 1) := by
        have h200 : (200 : ℝ) ^ r' ≤ (200 : ℝ) ^ (r' + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ r')
        have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (r' + 1) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (Nat.succ_le_succ (Nat.zero_le r'))
        calc
          2 * ((r' + 1 : ℝ) * (200 : ℝ) ^ r')
              ≤ (2 : ℝ) ^ (r' + 1) * ((2 : ℝ) ^ (r' + 1) * (200 : ℝ) ^ (r' + 1)) := by gcongr
          _ = (800 : ℝ) ^ (r' + 1) := by rw [← mul_pow, ← mul_pow]; norm_num
          _ ≤ (5000 : ℝ) ^ (r' + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have hΛ_norm : ‖w.embedding Λ‖ ≤
          (5000 : ℝ) ^ (r' + 1) * max 1 ‖w.embedding θ‖ * (max 1 ‖w.embedding z₀‖) ^ r' := by
        rw [hΛ_c]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        have hstep1 :
            ‖w.embedding θ‖ * ‖Polynomial.aeval (w.embedding z₀) (padePolyP r')‖ +
              ‖Polynomial.aeval (w.embedding z₀) (padePolyQ r')‖ ≤
            (‖w.embedding θ‖ + 1) *
              ((r' + 1 : ℝ) * (200 : ℝ) ^ r' * (max 1 ‖w.embedding z₀‖) ^ r') := by
          have := mul_le_mul_of_nonneg_left hP_le (norm_nonneg (w.embedding θ))
          linarith
        refine hstep1.trans ?_
        have hθ_sum : ‖w.embedding θ‖ + 1 ≤ 2 * max 1 ‖w.embedding θ‖ := by
          linarith [le_max_left (1 : ℝ) ‖w.embedding θ‖, le_max_right (1 : ℝ) ‖w.embedding θ‖]
        have hnn : 0 ≤ (r' + 1 : ℝ) * (200 : ℝ) ^ r' * (max 1 ‖w.embedding z₀‖) ^ r' := by
          have : (0 : ℝ) ≤ max 1 ‖w.embedding z₀‖ := le_trans zero_le_one (le_max_left _ _)
          positivity
        calc
          (‖w.embedding θ‖ + 1) *
              ((r' + 1 : ℝ) * (200 : ℝ) ^ r' * (max 1 ‖w.embedding z₀‖) ^ r')
              ≤ (2 * max 1 ‖w.embedding θ‖) *
                  ((r' + 1 : ℝ) * (200 : ℝ) ^ r' * (max 1 ‖w.embedding z₀‖) ^ r') :=
            mul_le_mul_of_nonneg_right hθ_sum hnn
          _ = (2 * ((r' + 1 : ℝ) * (200 : ℝ) ^ r')) *
                max 1 ‖w.embedding θ‖ * (max 1 ‖w.embedding z₀‖) ^ r' := by ring
          _ ≤ (5000 : ℝ) ^ (r' + 1) * max 1 ‖w.embedding θ‖ *
                (max 1 ‖w.embedding z₀‖) ^ r' := by gcongr
      have hmult_le : w.mult ≤ 2 := by rw [InfinitePlace.mult]; split_ifs <;> omega
      have hmax_pow (t : ℝ) (ht : 0 ≤ t) : (max 1 t) ^ w.mult = max 1 (t ^ w.mult) := by
        rcases le_total 1 t with h | h
        · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
        · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ ht h)]
      have hΛ_pow : normalizedAbsValue (Sum.inr w) Λ ≤
          (5000 ^ 2 : ℝ) ^ (r' + 1) * max 1 (normalizedAbsValue (Sum.inr w) θ) *
            (max 1 (normalizedAbsValue (Sum.inr w) z₀)) ^ r' := by
        rw [normalizedAbsValue_inr_eq_norm_embedding,
          normalizedAbsValue_inr_eq_norm_embedding,
          normalizedAbsValue_inr_eq_norm_embedding]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hΛ_norm w.mult
        have hz_pow : (max 1 ‖w.embedding z₀‖ ^ r') ^ w.mult =
            max 1 (‖w.embedding z₀‖ ^ w.mult) ^ r' := by
          rw [← pow_mul, mul_comm, pow_mul, hmax_pow _ (norm_nonneg _)]
        rw [mul_pow, mul_pow, hmax_pow _ (norm_nonneg _), hz_pow] at h1
        have h2 : ((5000 : ℝ) ^ (r' + 1)) ^ w.mult ≤ (5000 ^ 2 : ℝ) ^ (r' + 1) := by
          rw [← pow_mul, ← pow_mul, mul_comm (r' + 1) w.mult]
          exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right (r' + 1) hmult_le)
        have hnn1 : 0 ≤ max 1 (‖w.embedding θ‖ ^ w.mult) :=
          le_trans zero_le_one (le_max_left _ _)
        have hnn2 : 0 ≤ (max 1 (‖w.embedding z₀‖ ^ w.mult)) ^ r' :=
          pow_nonneg (le_trans zero_le_one (le_max_left _ _)) r'
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hnn1) hnn2)
      have hΛ_pos : 0 < normalizedAbsValue (Sum.inr w) Λ := normalizedAbsValue_pos _ hΛ_ne
      have hm1_pos : (0 : ℝ) < max 1 (normalizedAbsValue (Sum.inr w) θ) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hm2_pos : (0 : ℝ) < max 1 (normalizedAbsValue (Sum.inr w) z₀) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hlog := Real.log_le_log hΛ_pos hΛ_pow
      rw [Real.log_mul (by positivity) (pow_pos hm2_pos r').ne',
        Real.log_mul (by positivity) hm1_pos.ne',
        Real.log_pow, Real.log_pow, Real.log_pow] at hlog
      rw [posLog_eq_log_max_one (normalizedAbsValue_pos _ hθ_ne),
        posLog_eq_log_max_one (normalizedAbsValue_pos _ hz₀_ne)]
      dsimp only [cPlace]
      push_cast at hlog
      linarith

private lemma finite_fifth_power_of_bounded_height {Sol : Set (K × K)}
    {A B D : K} (hA : A ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0)
    (heq : ∀ p ∈ Sol, A * p.1 ^ 5 - B * p.2 ^ 5 = D)
    {M : ℝ} (hM : ∀ p ∈ Sol, logHeight₁ (A * p.1 ^ 5 / D) ≤ M) :
    Sol.Finite := by
  let Mx : ℝ := (logHeight₁ (D / A) + M) / 5
  let My : ℝ := (logHeight₁ (D / B) + M +
    (Fintype.card (InfinitePlace K) : ℝ) * Real.log 4) / 5
  have hfx : {x : K | logHeight₁ x ≤ Mx}.Finite := Northcott.finite_le Mx
  have hfy : {y : K | logHeight₁ y ≤ My}.Finite := Northcott.finite_le My
  refine (hfx.prod hfy).subset ?_
  rintro ⟨x0, y0⟩ hp
  have hHp : logHeight₁ (A * x0 ^ 5 / D) ≤ M := hM (x0, y0) hp
  have hEq : A * x0 ^ 5 - B * y0 ^ 5 = D := heq (x0, y0) hp
  have hu_eq : x0 ^ 5 = (D / A) * (A * x0 ^ 5 / D) := by field_simp [hA, hD]
  have hw_eq : y0 ^ 5 = (D / B) * (A * x0 ^ 5 / D - 1) := by
    field_simp [hB, hD]
    linear_combination -hEq
  constructor
  · have h5x : 5 * logHeight₁ x0 ≤ logHeight₁ (D / A) + M := by
      have h1 : 5 * logHeight₁ x0 = logHeight₁ (x0 ^ 5) := by rw [logHeight₁_pow]; norm_num
      have h2 : logHeight₁ (x0 ^ 5) = logHeight₁ ((D / A) * (A * x0 ^ 5 / D)) :=
        congrArg logHeight₁ hu_eq
      have h3 : logHeight₁ ((D / A) * (A * x0 ^ 5 / D)) ≤
          logHeight₁ (D / A) + logHeight₁ (A * x0 ^ 5 / D) := logHeight₁_mul_le _ _
      linarith
    change logHeight₁ x0 ≤ Mx
    dsimp only [Mx]
    linarith
  · have hsub : logHeight₁ (A * x0 ^ 5 / D - 1) ≤
        M + (Fintype.card (InfinitePlace K) : ℝ) * Real.log 4 := by
      have hneg : logHeight₁ (A * x0 ^ 5 / D - 1) = logHeight₁ (1 - A * x0 ^ 5 / D) := by
        rw [show A * x0 ^ 5 / D - 1 = -(1 - A * x0 ^ 5 / D) by ring, logHeight₁_neg]
      rw [hneg]
      linarith [logHeight₁_one_sub_le (A * x0 ^ 5 / D)]
    have h5y : 5 * logHeight₁ y0 ≤
        logHeight₁ (D / B) + M + (Fintype.card (InfinitePlace K) : ℝ) * Real.log 4 := by
      have h1 : 5 * logHeight₁ y0 = logHeight₁ (y0 ^ 5) := by rw [logHeight₁_pow]; norm_num
      have h2 : logHeight₁ (y0 ^ 5) = logHeight₁ ((D / B) * (A * x0 ^ 5 / D - 1)) :=
        congrArg logHeight₁ hw_eq
      have h3 : logHeight₁ ((D / B) * (A * x0 ^ 5 / D - 1)) ≤
          logHeight₁ (D / B) + logHeight₁ (A * x0 ^ 5 / D - 1) := logHeight₁_mul_le _ _
      linarith
    change logHeight₁ y0 ≤ My
    dsimp only [My]
    linarith

private lemma sum_posLog_le_logHeight₁ (T : Finset (Place K)) (y : K) :
    ∑ v ∈ T, log⁺ (normalizedAbsValue v y) ≤ logHeight₁ y := by
  classical
  have hsupp : HasFiniteSupport fun v : Place K ↦ log⁺ (normalizedAbsValue v y) := by
    simpa only [← posLog_apply] using
      HasFiniteSupport.fun_comp (hasFiniteSupport_log_normalizedAbsValue y) (g := max 0)
        (max_self 0)
  rw [logHeight₁_eq_finsum_posLog_normalizedAbsValue]
  let Q : Finset (Place K) := T ∪ hsupp.toFinset
  rw [finsum_eq_sum_of_support_subset (s := Q) _ (fun v hv ↦
    Finset.mem_coe.mpr (Finset.mem_union_right T ((Set.Finite.mem_toFinset hsupp).mpr hv)))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ posLog_nonneg

private lemma exists_unbounded_local_aligned {α : Type*} {A B : K} (hA : A ≠ 0) (hB : B ≠ 0)
    {E : Set α} {H : α → ℝ} {z ρ : α → K}
    (hE_unbdd : ∀ M : ℝ, ∃ p ∈ E, M < H p)
    (hρ_ne : ∀ p ∈ E, ρ p ≠ 0)
    (hρ_pow : ∀ p ∈ E, (ρ p) ^ 5 = (A / B) * (1 - z p))
    (s : Finset (Place K))
    (hsmall : ∀ p ∈ E,
      (∀ w : InfinitePlace K, Sum.inr w ∈ s → ‖w.embedding (z p)‖ ≤ 1 / 100) ∧
      (∀ q : HeightOneSpectrum (𝓞 K), Sum.inl q ∈ s →
        HeightOneSpectrum.adicAbv K q (z p) ≤
          (1 / 2) * (HeightOneSpectrum.adicAbv K q 5) ^ 4)) :
    ∃ E' ⊆ E, (∀ M : ℝ, ∃ p ∈ E', M < H p) ∧
      ∀ p ∈ E', ∀ p₀ ∈ E', ∀ v ∈ s,
        match v with
        | Sum.inr w => ‖w.embedding (ρ p / ρ p₀) - 1‖ ≤ 1 / 10
        | Sum.inl q =>
            HeightOneSpectrum.adicAbv K q (ρ p / ρ p₀ - 1) ≤
              (1 / 2) * (HeightOneSpectrum.adicAbv K q 5) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨E, Set.Subset.rfl, hE_unbdd,
        fun _ _ _ _ v hv ↦ False.elim (Finset.notMem_empty v hv)⟩
  | @insert v s' _ ih =>
      have hsmall' : ∀ p ∈ E,
          (∀ w : InfinitePlace K, Sum.inr w ∈ s' → ‖w.embedding (z p)‖ ≤ 1 / 100) ∧
          (∀ q : HeightOneSpectrum (𝓞 K), Sum.inl q ∈ s' →
            HeightOneSpectrum.adicAbv K q (z p) ≤
              (1 / 2) * (HeightOneSpectrum.adicAbv K q 5) ^ 4) := fun p hp ↦
        ⟨fun w hw ↦ (hsmall p hp).1 w (Finset.mem_insert_of_mem hw),
          fun q hq ↦ (hsmall p hp).2 q (Finset.mem_insert_of_mem hq)⟩
      obtain ⟨E₁, hE₁_sub, hE₁_unbdd, hE₁_close⟩ := ih hsmall'
      cases v with
      | inr w =>
          have hv_in : Sum.inr w ∈ insert (Sum.inr w) s' := Finset.mem_insert_self _ _
          have hAB_ne : A / B ≠ 0 := div_ne_zero hA hB
          let cw : ℝ := ‖w.embedding (A / B)‖
          have hcw_pos : 0 < cw :=
            norm_pos_iff.mpr ((map_ne_zero_iff _ w.embedding.injective).mpr hAB_ne)
          let rw_lo : ℝ := (cw / 2) ^ ((1 : ℝ) / 5)
          let Rw_hi : ℝ := (2 * cw) ^ ((1 : ℝ) / 5)
          have hrw_pos : 0 < rw_lo := Real.rpow_pos_of_pos (by positivity) _
          have hbounds : ∀ p ∈ E₁,
              rw_lo ≤ ‖w.embedding (ρ p)‖ ∧ ‖w.embedding (ρ p)‖ ≤ Rw_hi := by
            intro p hp
            have hz_le : ‖w.embedding (z p)‖ ≤ 1 / 100 := (hsmall p (hE₁_sub hp)).1 w hv_in
            have h1z_hi : ‖w.embedding (1 - z p)‖ ≤ 2 := by
              rw [map_sub, map_one]
              linarith [norm_sub_le (1 : ℂ) (w.embedding (z p)), norm_one (α := ℂ)]
            have h1z_lo : (1 / 2 : ℝ) ≤ ‖w.embedding (1 - z p)‖ := by
              rw [map_sub, map_one]
              linarith [norm_sub_norm_le (1 : ℂ) (w.embedding (z p)), norm_one (α := ℂ)]
            have hpow5 : ‖w.embedding (ρ p)‖ ^ 5 = cw * ‖w.embedding (1 - z p)‖ := by
              rw [← norm_pow, ← map_pow, hρ_pow p (hE₁_sub hp), map_mul, norm_mul]
            have hnorm_nn : 0 ≤ ‖w.embedding (ρ p)‖ := norm_nonneg _
            have hrpow5 : (‖w.embedding (ρ p)‖ ^ 5) ^ ((1 : ℝ) / 5) = ‖w.embedding (ρ p)‖ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hnorm_nn]; norm_num
            exact ⟨hrpow5 ▸ Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num),
              hrpow5 ▸ Real.rpow_le_rpow (pow_nonneg hnorm_nn 5) (by nlinarith) (by norm_num)⟩
          obtain ⟨c, hc⟩ := exists_unbounded_ball_of_compact
            (isCompact_closedBall (0 : ℂ) Rw_hi) (by positivity : (0 : ℝ) < rw_lo / 20)
            hE₁_unbdd (fun p hp ↦ by
              rw [Metric.mem_closedBall, dist_zero_right]; exact (hbounds p hp).2)
          let E' : Set α := {p ∈ E₁ | dist (w.embedding (ρ p)) c < rw_lo / 20}
          refine ⟨E', fun p hp ↦ hE₁_sub hp.1, fun M ↦ ?_, fun p hp p₀ hp₀ v' hv' ↦ ?_⟩
          · obtain ⟨p, hp1, hdist, hM⟩ := hc M; exact ⟨p, ⟨hp1, hdist⟩, hM⟩
          · rcases Finset.mem_insert.mp hv' with rfl | hv's'
            · have hdist : ‖w.embedding (ρ p) - w.embedding (ρ p₀)‖ < rw_lo / 10 := by
                rw [← dist_eq_norm]
                calc
                  dist (w.embedding (ρ p)) (w.embedding (ρ p₀))
                      ≤ dist (w.embedding (ρ p)) c + dist c (w.embedding (ρ p₀)) :=
                    dist_triangle _ c _
                  _ = dist (w.embedding (ρ p)) c + dist (w.embedding (ρ p₀)) c := by
                    rw [dist_comm c]
                  _ < rw_lo / 20 + rw_lo / 20 := add_lt_add hp.2 hp₀.2
                  _ = rw_lo / 10 := by ring
              have hp₀_lo : rw_lo ≤ ‖w.embedding (ρ p₀)‖ := (hbounds p₀ hp₀.1).1
              have hp₀_pos : 0 < ‖w.embedding (ρ p₀)‖ := lt_of_lt_of_le hrw_pos hp₀_lo
              have hp₀_ne : w.embedding (ρ p₀) ≠ 0 := norm_ne_zero_iff.mp hp₀_pos.ne'
              have hdiv : w.embedding (ρ p / ρ p₀) - 1 =
                  (w.embedding (ρ p) - w.embedding (ρ p₀)) / w.embedding (ρ p₀) := by
                rw [map_div₀]; field_simp [hp₀_ne]
              dsimp only
              rw [hdiv, norm_div, div_le_iff₀ hp₀_pos]
              nlinarith
            · exact hE₁_close p hp.1 p₀ hp₀.1 v' hv's'
      | inl q =>
          have hv_in : Sum.inl q ∈ insert (Sum.inl q) s' := Finset.mem_insert_self _ _
          have h5_ne : (5 : K) ≠ 0 := by norm_num
          have h5_pos : 0 < HeightOneSpectrum.adicAbv K q 5 :=
            (HeightOneSpectrum.adicAbv K q).pos h5_ne
          have h5_le : HeightOneSpectrum.adicAbv K q 5 ≤ 1 := by
            simpa using HeightOneSpectrum.adicAbv_natCast_le_one K q 5
          obtain ⟨p_base, hp_base, -⟩ := hE₁_unbdd 0
          have h1z_one : ∀ p ∈ E₁, HeightOneSpectrum.adicAbv K q (1 - z p) = 1 := by
            intro p hp
            have hz_le := (hsmall p (hE₁_sub hp)).2 q hv_in
            have hz_lt1 : HeightOneSpectrum.adicAbv K q (z p) < 1 := by
              have := pow_le_one₀ (n := 4) h5_pos.le h5_le; linarith
            have hle1 : HeightOneSpectrum.adicAbv K q (1 - z p) ≤ 1 := by
              rw [sub_eq_add_neg]
              refine (HeightOneSpectrum.adicAbv_add_le_max K q 1 (-z p)).trans ?_
              rw [map_one, (HeightOneSpectrum.adicAbv K q).map_neg]
              exact max_le le_rfl hz_lt1.le
            have hge1 : 1 ≤ HeightOneSpectrum.adicAbv K q (1 - z p) := by
              have h1 : (1 : ℝ) ≤ max (HeightOneSpectrum.adicAbv K q (1 - z p))
                  (HeightOneSpectrum.adicAbv K q (z p)) := by
                calc
                  (1 : ℝ) = HeightOneSpectrum.adicAbv K q ((1 - z p) + z p) := by
                    rw [sub_add_cancel, map_one]
                  _ ≤ _ := HeightOneSpectrum.adicAbv_add_le_max K q _ _
              rcases le_total (HeightOneSpectrum.adicAbv K q (1 - z p))
                  (HeightOneSpectrum.adicAbv K q (z p)) with h | h
              · rw [max_eq_right h] at h1; linarith
              · rwa [max_eq_left h] at h1
            exact le_antisymm hle1 hge1
          have hη_one : ∀ p ∈ E₁, HeightOneSpectrum.adicAbv K q (ρ p / ρ p_base) = 1 := by
            intro p hp
            have hpow5 : HeightOneSpectrum.adicAbv K q (ρ p / ρ p_base) ^ 5 = 1 := by
              rw [← map_pow, div_pow, hρ_pow p (hE₁_sub hp), hρ_pow p_base (hE₁_sub hp_base),
                mul_div_mul_left _ _ (div_ne_zero hA hB), map_div₀, h1z_one p hp,
                h1z_one p_base hp_base, div_one]
            exact (pow_eq_one_iff_of_nonneg ((HeightOneSpectrum.adicAbv K q).nonneg _)
              (by norm_num : 5 ≠ 0)).mp hpow5
          obtain ⟨F, hF, φ, hφ⟩ := finite_quotient_adic_ball q
            (δ := (1 / 2) * (HeightOneSpectrum.adicAbv K q 5) ^ 2) (by positivity)
          let g : α → F := fun p ↦
            if h : HeightOneSpectrum.adicAbv K q (ρ p / ρ p_base) = 1 then
              φ ⟨ρ p / ρ p_base, h⟩
            else
              φ ⟨1, map_one _⟩
          obtain ⟨b, hb⟩ := @exists_unbounded_fiber _ F hF E₁ H hE₁_unbdd g
          let E' : Set α := {p ∈ E₁ | g p = b}
          refine ⟨E', fun p hp ↦ hE₁_sub hp.1, fun M ↦ ?_, fun p hp p₀ hp₀ v' hv' ↦ ?_⟩
          · obtain ⟨p, hp1, hgp, hM⟩ := hb M; exact ⟨p, ⟨hp1, hgp⟩, hM⟩
          · rcases Finset.mem_insert.mp hv' with rfl | hv's'
            · have hφ_eq : φ ⟨ρ p / ρ p_base, hη_one p hp.1⟩ =
                  φ ⟨ρ p₀ / ρ p_base, hη_one p₀ hp₀.1⟩ := by
                have h1 : g p = b := hp.2
                have h2 : g p₀ = b := hp₀.2
                simp only [g, hη_one p hp.1, hη_one p₀ hp₀.1, ↓reduceDIte] at h1 h2
                exact h1.trans h2.symm
              have hball := hφ ⟨ρ p / ρ p_base, hη_one p hp.1⟩
                ⟨ρ p₀ / ρ p_base, hη_one p₀ hp₀.1⟩ hφ_eq
              have hcancel : (ρ p / ρ p_base) / (ρ p₀ / ρ p_base) = ρ p / ρ p₀ :=
                div_div_div_cancel_right₀ (hρ_ne p_base (hE₁_sub hp_base)) (ρ p) (ρ p₀)
              simpa only [hcancel] using hball
            · exact hE₁_close p hp.1 p₀ hp₀.1 v' hv's'

private lemma pade_pair_contradiction
    (P P_plus : Finset (Place K)) (hP_plus_sub : P_plus ⊆ P)
    (hP_inf : ∀ w : InfinitePlace K, Sum.inr w ∈ P)
    (αStar : Place K → ℝ) {ε : ℝ}
    (hsum_P_plus : (97 / 100 : ℝ) ≤ ∑ v ∈ P_plus, (αStar v - ε))
    (hα_pos : ∀ v ∈ P_plus, 0 < αStar v - ε)
    {z₀ zp θ : K} (hz₀_ne : z₀ ≠ 0) (hzp_ne : zp ≠ 0) (hθ_ne : θ ≠ 0)
    (h1z₀_ne : 1 - z₀ ≠ 0) (hθ_rel : θ ^ 5 * (1 - z₀) = 1 - zp)
    {H₀ Hp : ℝ} (hH₀_pos : 0 < H₀) (hH₀_eq : logHeight₁ z₀ = H₀) (hHp_eq : logHeight₁ zp = Hp)
    (hH₀_ge_Cpad : 10 * (∑ v ∈ P, cPlace v) ≤ H₀)
    (hH_huge : 100 * H₀ + 100 * (∑ v ∈ P, cPlace v) +
      100 * (Fintype.card (InfinitePlace K) : ℝ) * Real.log 4 + 100 < Hp)
    (hunit_out : ∀ v ∉ P, normalizedAbsValue v z₀ = 1 ∧ normalizedAbsValue v θ = 1)
    (hsmall : ∀ v ∈ P_plus, padeSmall v z₀ zp θ)
    (hz₀_log : ∀ v ∈ P_plus, Real.log (normalizedAbsValue v z₀) ≤ -(αStar v - ε) * H₀)
    (hzp_log : ∀ v ∈ P_plus, Real.log (normalizedAbsValue v zp) ≤ -(αStar v - ε) * Hp) :
    False := by
  classical
  let C_pad : ℝ := ∑ v ∈ P, cPlace v
  change 10 * C_pad ≤ H₀ at hH₀_ge_Cpad
  change 100 * H₀ + 100 * C_pad +
    100 * (Fintype.card (InfinitePlace K) : ℝ) * Real.log 4 + 100 < Hp at hH_huge
  have hC_pad_nonneg : 0 ≤ C_pad := Finset.sum_nonneg fun v _ ↦ cPlace_nonneg v
  have hHp_gt_H₀ : H₀ < Hp := by
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hcard_nn : (0 : ℝ) ≤ (Fintype.card (InfinitePlace K) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hHp_pos : 0 < Hp := lt_trans hH₀_pos hHp_gt_H₀
  let r : ℕ := Nat.floor (Hp / (2 * H₀))
  have hexists_r' : ∃ r' : ℕ, (r' = r ∨ r' = r + 1) ∧
      θ * Polynomial.aeval z₀ (padePolyP r') - Polynomial.aeval z₀ (padePolyQ r') ≠ 0 := by
    by_cases h1 : θ * Polynomial.aeval z₀ (padePolyP r) - Polynomial.aeval z₀ (padePolyQ r) ≠ 0
    · exact ⟨r, Or.inl rfl, h1⟩
    · refine ⟨r + 1, Or.inr rfl, fun h2 ↦ ?_⟩
      push Not at h1
      have hq1 : Polynomial.aeval z₀ (padePolyQ r) = θ * Polynomial.aeval z₀ (padePolyP r) := by
        linear_combination -h1
      have hq2 : Polynomial.aeval z₀ (padePolyQ (r + 1)) =
          θ * Polynomial.aeval z₀ (padePolyP (r + 1)) := by
        linear_combination -h2
      exact pade_wronskian_ne_zero r hz₀_ne (by rw [hq1, hq2]; ring)
  obtain ⟨r', hr'_cases, hΛ_ne⟩ := hexists_r'
  let Λ : K := θ * Polynomial.aeval z₀ (padePolyP r') - Polynomial.aeval z₀ (padePolyQ r')
  have hr_le : (r : ℝ) ≤ Hp / (2 * H₀) := Nat.floor_le (by positivity)
  have hr_gt : Hp / (2 * H₀) - 1 < (r : ℝ) := Nat.sub_one_lt_floor _
  have hr'_le : (r' : ℝ) ≤ Hp / (2 * H₀) + 1 := by
    rcases hr'_cases with rfl | rfl
    · linarith
    · push_cast; linarith
  have h2r'1_ge : Hp - H₀ ≤ (2 * (r' : ℝ) + 1) * H₀ := by
    have hge : (r : ℝ) ≤ (r' : ℝ) := by
      rcases hr'_cases with rfl | rfl
      · exact le_rfl
      · push_cast; linarith
    have hmul : Hp - 2 * H₀ < 2 * (r : ℝ) * H₀ := by
      have := mul_lt_mul_of_pos_right hr_gt (by positivity : (0 : ℝ) < 2 * H₀)
      have hEq : (Hp / (2 * H₀) - 1) * (2 * H₀) = Hp - 2 * H₀ := by field_simp [hH₀_pos.ne']
      linarith
    nlinarith
  have hΛ_outside : ∀ v ∉ P, Real.log (normalizedAbsValue v Λ) ≤ 0 := by
    intro v hvP
    cases v with
    | inr w0 => exact False.elim (hvP (hP_inf w0))
    | inl q =>
        have hz₀_1 : HeightOneSpectrum.adicAbv K q z₀ = 1 := by
          simpa [normalizedAbsValue_inl] using (hunit_out (Sum.inl q) hvP).1
        have hθ_1 : HeightOneSpectrum.adicAbv K q θ = 1 := by
          simpa [normalizedAbsValue_inl] using (hunit_out (Sum.inl q) hvP).2
        have hP_le : HeightOneSpectrum.adicAbv K q (Polynomial.aeval z₀ (padePolyP r')) ≤ 1 := by
          have := adicAbv_aeval_int_le q (padePolyP r') (natDegree_padePolyP_le r') z₀
          rwa [hz₀_1, max_self, one_pow] at this
        have hQ_le : HeightOneSpectrum.adicAbv K q (Polynomial.aeval z₀ (padePolyQ r')) ≤ 1 := by
          have := adicAbv_aeval_int_le q (padePolyQ r') (natDegree_padePolyQ_le r') z₀
          rwa [hz₀_1, max_self, one_pow] at this
        have hΛ_le1 : HeightOneSpectrum.adicAbv K q Λ ≤ 1 := by
          dsimp only [Λ]; rw [sub_eq_add_neg]
          refine (HeightOneSpectrum.adicAbv_add_le_max K q _ _).trans (max_le ?_ ?_)
          · rw [map_mul, hθ_1, one_mul]; exact hP_le
          · rw [(HeightOneSpectrum.adicAbv K q).map_neg]; exact hQ_le
        rw [normalizedAbsValue_inl]
        exact Real.log_nonpos ((HeightOneSpectrum.adicAbv K q).nonneg Λ) hΛ_le1
  have hprod_le : (0 : ℝ) ≤ ∑ v ∈ P, Real.log (normalizedAbsValue v Λ) := by
    let hsuppΛ := hasFiniteSupport_log_normalizedAbsValue Λ
    let Q : Finset (Place K) := P ∪ hsuppΛ.toFinset
    have hzero : ∑ v ∈ Q, Real.log (normalizedAbsValue v Λ) = 0 := by
      rw [← finsum_eq_sum_of_support_subset (s := Q) _ (fun v hv ↦
        Finset.mem_coe.mpr (Finset.mem_union_right P ((Set.Finite.mem_toFinset hsuppΛ).mpr hv)))]
      exact finsum_log_normalizedAbsValue Λ
    have hsplit : (∑ v ∈ P, Real.log (normalizedAbsValue v Λ)) +
        (∑ v ∈ Q \ P, Real.log (normalizedAbsValue v Λ)) = 0 := by
      rw [add_comm, Finset.sum_sdiff Finset.subset_union_left, hzero]
    have hrest_le0 : ∑ v ∈ Q \ P, Real.log (normalizedAbsValue v Λ) ≤ 0 :=
      Finset.sum_nonpos fun v hv ↦ hΛ_outside v (Finset.mem_sdiff.mp hv).2
    linarith
  have hpart1 :
      ∑ v ∈ P_plus, Real.log (normalizedAbsValue v Λ) ≤
        ((r' : ℝ) + 1) * (∑ v ∈ P_plus, cPlace v) - (97 / 100 : ℝ) * (Hp - H₀) := by
    have hterm : ∀ v ∈ P_plus,
        Real.log (normalizedAbsValue v Λ) ≤
          ((r' : ℝ) + 1) * cPlace v + (-(αStar v - ε) * (Hp - H₀)) := by
      intro v hv
      have hα_p : 0 < αStar v - ε := hα_pos v hv
      refine log_pade_form_le_of_small v r' hzp_ne hΛ_ne hθ_rel (hsmall v hv) ?_ ?_
      · have h1 := hz₀_log v hv
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (r' : ℝ) + 1)
        nlinarith
      · have h1 := hzp_log v hv; nlinarith
    calc
      ∑ v ∈ P_plus, Real.log (normalizedAbsValue v Λ)
          ≤ ∑ v ∈ P_plus, (((r' : ℝ) + 1) * cPlace v - (αStar v - ε) * (Hp - H₀)) :=
        Finset.sum_le_sum fun v hv ↦ by linarith [hterm v hv]
      _ = ((r' : ℝ) + 1) * (∑ v ∈ P_plus, cPlace v) -
            (∑ v ∈ P_plus, (αStar v - ε)) * (Hp - H₀) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ ((r' : ℝ) + 1) * (∑ v ∈ P_plus, cPlace v) - (97 / 100 : ℝ) * (Hp - H₀) := by
        nlinarith
  have hpart2 :
      ∑ v ∈ P \ P_plus, Real.log (normalizedAbsValue v Λ) ≤
        ((r' : ℝ) + 1) * (∑ v ∈ P \ P_plus, cPlace v) + logHeight₁ θ + (r' : ℝ) * H₀ := by
    calc
      ∑ v ∈ P \ P_plus, Real.log (normalizedAbsValue v Λ)
          ≤ ∑ v ∈ P \ P_plus, (((r' : ℝ) + 1) * cPlace v +
              log⁺ (normalizedAbsValue v θ) + (r' : ℝ) * log⁺ (normalizedAbsValue v z₀)) :=
        Finset.sum_le_sum fun v _ ↦ log_pade_form_le_trivial v r' hz₀_ne hθ_ne hΛ_ne
      _ = ((r' : ℝ) + 1) * (∑ v ∈ P \ P_plus, cPlace v) +
            (∑ v ∈ P \ P_plus, log⁺ (normalizedAbsValue v θ)) +
            (r' : ℝ) * (∑ v ∈ P \ P_plus, log⁺ (normalizedAbsValue v z₀)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ((r' : ℝ) + 1) * (∑ v ∈ P \ P_plus, cPlace v) + logHeight₁ θ + (r' : ℝ) * H₀ := by
        have h1 := sum_posLog_le_logHeight₁ (P \ P_plus) θ
        have h2 := sum_posLog_le_logHeight₁ (P \ P_plus) z₀
        rw [hH₀_eq] at h2
        have hr'_nn : (0 : ℝ) ≤ (r' : ℝ) := Nat.cast_nonneg r'
        nlinarith
  have hθ_height :
      5 * logHeight₁ θ ≤
        Hp + H₀ + 2 * (Fintype.card (InfinitePlace K) : ℝ) * Real.log 4 := by
    have hθ5 : θ ^ 5 = (1 - zp) * (1 - z₀)⁻¹ := (eq_mul_inv_iff_mul_eq₀ h1z₀_ne).mpr hθ_rel
    calc
      5 * logHeight₁ θ = logHeight₁ (θ ^ 5) := by rw [logHeight₁_pow]; norm_num
      _ = logHeight₁ ((1 - zp) * (1 - z₀)⁻¹) := congrArg logHeight₁ hθ5
      _ ≤ logHeight₁ (1 - zp) + logHeight₁ ((1 - z₀)⁻¹) := logHeight₁_mul_le _ _
      _ = logHeight₁ (1 - zp) + logHeight₁ (1 - z₀) := by rw [logHeight₁_inv]
      _ ≤ (logHeight₁ zp + (Fintype.card (InfinitePlace K) : ℝ) * Real.log 4) +
            (logHeight₁ z₀ + (Fintype.card (InfinitePlace K) : ℝ) * Real.log 4) :=
        add_le_add (logHeight₁_one_sub_le zp) (logHeight₁_one_sub_le z₀)
      _ = Hp + H₀ + 2 * (Fintype.card (InfinitePlace K) : ℝ) * Real.log 4 := by
        rw [hHp_eq, hH₀_eq]; ring
  have hCpad_mul : ((r' : ℝ) + 1) * C_pad ≤ (1 / 20 : ℝ) * Hp + 2 * C_pad := by
    have h1 := mul_le_mul_of_nonneg_right (show (r' : ℝ) + 1 ≤ Hp / (2 * H₀) + 2 by linarith)
      hC_pad_nonneg
    have h2 : Hp / (2 * H₀) * C_pad ≤ (1 / 20 : ℝ) * Hp := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * H₀)]; nlinarith
    linarith
  have hr'_mul : (r' : ℝ) * H₀ ≤ (1 / 2 : ℝ) * Hp + H₀ := by
    have h1 := mul_le_mul_of_nonneg_right hr'_le hH₀_pos.le
    have h2 : (Hp / (2 * H₀) + 1) * H₀ = (1 / 2 : ℝ) * Hp + H₀ := by field_simp [hH₀_pos.ne']
    linarith
  have hP_split : ∑ v ∈ P, Real.log (normalizedAbsValue v Λ) =
      (∑ v ∈ P_plus, Real.log (normalizedAbsValue v Λ)) +
        (∑ v ∈ P \ P_plus, Real.log (normalizedAbsValue v Λ)) := by
    rw [add_comm, Finset.sum_sdiff hP_plus_sub]
  have hCpad_split : (∑ v ∈ P_plus, cPlace v) + (∑ v ∈ P \ P_plus, cPlace v) = C_pad := by
    rw [add_comm, Finset.sum_sdiff hP_plus_sub]
  have hcombine :
      ((r' : ℝ) + 1) * (∑ v ∈ P_plus, cPlace v) +
        ((r' : ℝ) + 1) * (∑ v ∈ P \ P_plus, cPlace v) = ((r' : ℝ) + 1) * C_pad := by
    rw [← mul_add, hCpad_split]
  have hL_nonneg : 0 ≤ (Fintype.card (InfinitePlace K) : ℝ) * Real.log 4 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  rw [mul_assoc (2 : ℝ)] at hθ_height
  rw [mul_assoc (100 : ℝ) (Fintype.card (InfinitePlace K) : ℝ)] at hH_huge
  linarith

/-! ### Main fifth-power `S`-unit equation finiteness theorem -/

/-- Unconditional finiteness of the fifth-power `S`-unit equation `A * x^5 - B * y^5 = D` over
any number field `K`, proved via explicit Padé approximations to `(1 - z)^(1/5)` and the product
formula. -/
theorem finite_fifth_power_sunit_eq (S : Finset (HeightOneSpectrum (𝓞 K)))
    {A B D : K} (hA : A ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0) :
    {p : K × K | ∃ x y : Kˣ,
      x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
      y ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
      p = ((x : K), (y : K)) ∧
      A * (x : K) ^ 5 - B * (y : K) ^ 5 = D}.Finite := by
  classical
  let Sol : Set (K × K) :=
    {p : K × K | ∃ x y : Kˣ,
      x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
      y ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
      p = ((x : K), (y : K)) ∧
      A * (x : K) ^ 5 - B * (y : K) ^ 5 = D}
  let u : K × K → K := fun p ↦ A * p.1 ^ 5 / D
  let z : K × K → K := fun p ↦ (u p)⁻¹
  let H : K × K → ℝ := fun p ↦ logHeight₁ (u p)
  suffices hbdd : ∃ M : ℝ, ∀ p ∈ Sol, H p ≤ M by
    obtain ⟨M, hM⟩ := hbdd
    refine finite_fifth_power_of_bounded_height hA hB hD ?_ hM
    rintro p ⟨x, y, -, -, rfl, heq⟩; exact heq
  by_contra hunbdd
  push Not at hunbdd
  have h5_ne : (5 : K) ≠ 0 := by norm_num
  let S₀ : Finset (HeightOneSpectrum (𝓞 K)) :=
    S ∪ (hasFiniteMulSupport_adicAbv hA).toFinset ∪
      (hasFiniteMulSupport_adicAbv hB).toFinset ∪
      (hasFiniteMulSupport_adicAbv hD).toFinset ∪
      (hasFiniteMulSupport_adicAbv h5_ne).toFinset
  let P : Finset (Place K) := S₀.disjSum Finset.univ
  have hP_pos : 0 < P.card :=
    Finset.card_pos.mpr ⟨Sum.inr (Classical.arbitrary (InfinitePlace K)),
      Finset.mem_disjSum.mpr (Or.inr ⟨_, Finset.mem_univ _, rfl⟩)⟩
  have hP_pos_real : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hP_pos
  have hp_ne : ∀ p ∈ Sol, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ u p ≠ 0 ∧ z p ≠ 0 := by
    rintro p ⟨x, y, -, -, rfl, -⟩
    have hx : (x : K) ≠ 0 := Units.ne_zero x
    have hu0 : u ((x : K), (y : K)) ≠ 0 :=
      div_ne_zero (mul_ne_zero hA (pow_ne_zero 5 hx)) hD
    exact ⟨hx, Units.ne_zero y, hu0, inv_ne_zero hu0⟩
  have hp_one_sub_z : ∀ p ∈ Sol, 1 - z p = (B * p.2 ^ 5) / (A * p.1 ^ 5) := by
    rintro p ⟨x, y, -, -, rfl, heq⟩
    have hx : (x : K) ≠ 0 := Units.ne_zero x
    simp only [z, u]
    rw [inv_div, one_sub_div (mul_ne_zero hA (pow_ne_zero 5 hx))]
    congr 1
    linear_combination heq
  have hp_unit_outside : ∀ p ∈ Sol, ∀ v ∉ P,
      normalizedAbsValue v (u p) = 1 ∧ normalizedAbsValue v (z p) = 1 ∧
      normalizedAbsValue v (p.2 / p.1) = 1 := by
    intro p hp v hvP
    cases v with
    | inr w0 =>
        exact False.elim (hvP (Finset.mem_disjSum.mpr (Or.inr ⟨w0, Finset.mem_univ w0, rfl⟩)))
    | inl q =>
        have hqS₀ : q ∉ S₀ := fun h ↦ hvP (Finset.mem_disjSum.mpr (Or.inl ⟨q, h, rfl⟩))
        have hqS : q ∉ S := fun h ↦
          hqS₀ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
        have hqA : HeightOneSpectrum.adicAbv K q A = 1 := by
          by_contra hne
          have hmem : q ∈ (hasFiniteMulSupport_adicAbv hA).toFinset :=
            (Set.Finite.mem_toFinset _).mpr hne
          exact hqS₀ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))))
        have hqD : HeightOneSpectrum.adicAbv K q D = 1 := by
          by_contra hne
          have hmem : q ∈ (hasFiniteMulSupport_adicAbv hD).toFinset :=
            (Set.Finite.mem_toFinset _).mpr hne
          exact hqS₀ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
        obtain ⟨x, y, hxS, hyS, rfl, -⟩ := hp
        have hqx : HeightOneSpectrum.adicAbv K q (x : K) = 1 := by
          have hval : q.valuation K (x : K) = 1 :=
            (Set.mem_unit_iff (S := (S : Set (HeightOneSpectrum (𝓞 K)))) K).mp hxS q
              (by simpa using hqS)
          simpa only [FinitePlace.mk_apply, FinitePlace.norm_embedding] using
            (FinitePlace.mk_apply_eq_one_iff q (x : K)).mpr hval
        have hqy : HeightOneSpectrum.adicAbv K q (y : K) = 1 := by
          have hval : q.valuation K (y : K) = 1 :=
            (Set.mem_unit_iff (S := (S : Set (HeightOneSpectrum (𝓞 K)))) K).mp hyS q
              (by simpa using hqS)
          simpa only [FinitePlace.mk_apply, FinitePlace.norm_embedding] using
            (FinitePlace.mk_apply_eq_one_iff q (y : K)).mpr hval
        have hqu : HeightOneSpectrum.adicAbv K q (u ((x : K), (y : K))) = 1 := by
          simp only [u, map_div₀, map_mul, map_pow, hqA, hqx, hqD, one_pow, mul_one, div_one]
        exact ⟨by simpa [normalizedAbsValue_inl] using hqu,
          by simp only [normalizedAbsValue_inl, z, map_inv₀, hqu, inv_one],
          by simp only [normalizedAbsValue_inl, map_div₀, hqy, hqx, div_one]⟩
  have hp_H_sum : ∀ p ∈ Sol, H p = ∑ v ∈ P, log⁺ (normalizedAbsValue v (u p)) := by
    intro p hp
    dsimp only [H]
    rw [logHeight₁_eq_finsum_posLog_normalizedAbsValue]
    refine finsum_eq_sum_of_support_subset _ fun v hv ↦ ?_
    by_contra hvP
    exact hv (by simp [(hp_unit_outside p hp v hvP).1])
  -- First pigeonhole on height-profile vectors in `[0, 1]^P`.
  let ε : ℝ := 1 / (100 * (P.card : ℝ))
  have hε_pos : 0 < ε := by positivity
  have hP_mul_ε : (P.card : ℝ) * ε = 1 / 100 := by
    dsimp only [ε]; field_simp [hP_pos_real.ne']
  let E₁ : Set (K × K) := {p ∈ Sol | 1 ≤ H p}
  have hE₁_unbdd : ∀ M : ℝ, ∃ p ∈ E₁, M < H p := fun M ↦ by
    obtain ⟨p, hp, hHp⟩ := hunbdd (max 1 M)
    exact ⟨p, ⟨hp, (le_max_left 1 M).trans hHp.le⟩, (le_max_right 1 M).trans_lt hHp⟩
  let α : K × K → Place K → ℝ := fun p v ↦ log⁺ (normalizedAbsValue v (u p)) / H p
  let αProj : K × K → (↥P → ℝ) := fun p v ↦ α p v.1
  have hα_box : ∀ p ∈ E₁, αProj p ∈ Set.univ.pi (fun _ : ↥P ↦ Set.Icc (0 : ℝ) 1) := by
    intro p hp v _
    have hHpos : 0 < H p := lt_of_lt_of_le zero_lt_one hp.2
    have hterm_le : log⁺ (normalizedAbsValue v.1 (u p)) ≤ H p := by
      rw [hp_H_sum p hp.1]
      exact Finset.single_le_sum (f := fun w ↦ log⁺ (normalizedAbsValue w (u p)))
        (fun _ _ ↦ posLog_nonneg) v.2
    exact ⟨div_nonneg posLog_nonneg hHpos.le, (div_le_one hHpos).mpr hterm_le⟩
  obtain ⟨c₀, hc₀⟩ := exists_unbounded_ball_of_compact
    (isCompact_univ_pi fun _ : ↥P ↦ isCompact_Icc) (half_pos hε_pos) hE₁_unbdd hα_box
  let E₂ : Set (K × K) := {p ∈ E₁ | dist (αProj p) c₀ < ε / 2}
  have hE₂_unbdd : ∀ M : ℝ, ∃ p ∈ E₂, M < H p := fun M ↦ by
    obtain ⟨p, hp1, hdist, hM⟩ := hc₀ M; exact ⟨p, ⟨hp1, hdist⟩, hM⟩
  obtain ⟨p_ref, hp_ref, -⟩ := hE₂_unbdd 0
  let αStar : Place K → ℝ := α p_ref
  have hα_close : ∀ p ∈ E₂, ∀ v ∈ P, |α p v - αStar v| < ε := by
    intro p hp v hvP
    have htri : dist (αProj p) (αProj p_ref) < ε :=
      (dist_triangle _ c₀ _).trans_lt (by rw [dist_comm c₀]; linarith [hp.2, hp_ref.2])
    have hcoord := dist_le_pi_dist (αProj p) (αProj p_ref) ⟨v, hvP⟩
    rw [Real.dist_eq] at hcoord
    exact lt_of_le_of_lt hcoord htri
  have hαStar_sum : ∑ v ∈ P, αStar v = 1 := by
    dsimp only [αStar, α]
    rw [← Finset.sum_div, ← hp_H_sum p_ref hp_ref.1.1]
    exact div_self (lt_of_lt_of_le zero_lt_one hp_ref.1.2).ne'
  let P_plus : Finset (Place K) := P.filter (fun v ↦ 2 * ε ≤ αStar v)
  have hP_plus_sub : P_plus ⊆ P := Finset.filter_subset _ P
  have hsum_P_plus : (97 / 100 : ℝ) ≤ ∑ v ∈ P_plus, (αStar v - ε) := by
    have hrest : ∑ v ∈ P \ P_plus, αStar v ≤ 2 / 100 := by
      have hterm : ∀ v ∈ P \ P_plus, αStar v ≤ 2 * ε := by
        intro v hv
        have hvP : v ∈ P := (Finset.mem_sdiff.mp hv).1
        have hvnot : v ∉ P_plus := (Finset.mem_sdiff.mp hv).2
        simp only [P_plus, Finset.mem_filter, hvP, true_and, not_le] at hvnot
        exact hvnot.le
      calc
        ∑ v ∈ P \ P_plus, αStar v ≤ ∑ _v ∈ P \ P_plus, (2 * ε) := Finset.sum_le_sum hterm
        _ = ((P \ P_plus).card : ℝ) * (2 * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (P.card : ℝ) * (2 * ε) := by gcongr; exact Finset.sdiff_subset
        _ = 2 / 100 := by linarith [hP_mul_ε]
    have hsplit : (∑ v ∈ P_plus, αStar v) + (∑ v ∈ P \ P_plus, αStar v) = 1 := by
      rw [add_comm, Finset.sum_sdiff hP_plus_sub, hαStar_sum]
    have hsub : ∑ v ∈ P_plus, (αStar v - ε) =
        (∑ v ∈ P_plus, αStar v) - (P_plus.card : ℝ) * ε := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (P_plus.card : ℝ) * ε ≤ 1 / 100 := by
      calc
        (P_plus.card : ℝ) * ε ≤ (P.card : ℝ) * ε := by gcongr
        _ = 1 / 100 := hP_mul_ε
    linarith
  have hz_log_bound : ∀ p ∈ E₂, ∀ v ∈ P_plus,
      Real.log (normalizedAbsValue v (z p)) ≤ -(αStar v - ε) * H p ∧
      Real.log (normalizedAbsValue v (z p)) ≤ -ε * H p := by
    intro p hp v hv
    have hαStar_ge : 2 * ε ≤ αStar v := (Finset.mem_filter.mp hv).2
    have hα_ge : αStar v - ε ≤ α p v := by
      linarith [(abs_lt.mp (hα_close p hp v (hP_plus_sub hv))).1]
    have hH_pos : 0 < H p := lt_of_lt_of_le zero_lt_one hp.1.2
    have hαH : α p v * H p = log⁺ (normalizedAbsValue v (u p)) := div_mul_cancel₀ _ hH_pos.ne'
    have hposLog_pos : 0 < log⁺ (normalizedAbsValue v (u p)) := by nlinarith
    have hlog_eq : Real.log (normalizedAbsValue v (u p)) = log⁺ (normalizedAbsValue v (u p)) := by
      rw [posLog_apply] at hposLog_pos ⊢
      exact (max_eq_right_of_lt (by
        by_contra hle; push Not at hle; rw [max_eq_left hle] at hposLog_pos
        exact lt_irrefl 0 hposLog_pos)).symm
    have hlog_z : Real.log (normalizedAbsValue v (z p)) =
        -Real.log (normalizedAbsValue v (u p)) := by simp only [z, map_inv₀, Real.log_inv]
    rw [hlog_z, hlog_eq]
    constructor <;> nlinarith
  -- Threshold `H_min` guaranteeing all local Padé smallness hypotheses on `E₃`.
  let C_pad : ℝ := ∑ v ∈ P, cPlace v
  have hq5_term_nn : ∀ q ∈ S₀,
      0 ≤ (1 / ε) * Real.log (2 * ((HeightOneSpectrum.adicAbv K q 5)⁻¹) ^ 4) := by
    intro q _
    have h5_pos : 0 < HeightOneSpectrum.adicAbv K q 5 :=
      (HeightOneSpectrum.adicAbv K q).pos h5_ne
    have h5_le : HeightOneSpectrum.adicAbv K q 5 ≤ 1 := by
      simpa using HeightOneSpectrum.adicAbv_natCast_le_one K q 5
    have hge1 : 1 ≤ 2 * ((HeightOneSpectrum.adicAbv K q 5)⁻¹) ^ 4 := by
      have := one_le_pow₀ (n := 4) ((one_le_inv₀ h5_pos).mpr h5_le); linarith
    exact mul_nonneg (div_nonneg zero_le_one hε_pos.le) (Real.log_nonneg hge1)
  let H_min : ℝ := 1 + 10 * C_pad + (2 / ε) * Real.log 100 +
    ∑ q ∈ S₀, (1 / ε) * Real.log (2 * ((HeightOneSpectrum.adicAbv K q 5)⁻¹) ^ 4)
  let E₃ : Set (K × K) := {p ∈ E₂ | H_min ≤ H p}
  have hE₃_unbdd : ∀ M : ℝ, ∃ p ∈ E₃, M < H p := fun M ↦ by
    obtain ⟨p, hp2, hHp⟩ := hE₂_unbdd (max H_min M)
    exact ⟨p, ⟨hp2, (le_max_left _ _).trans hHp.le⟩, (le_max_right _ _).trans_lt hHp⟩
  have hE₃_small : ∀ p ∈ E₃,
      (∀ w : InfinitePlace K, Sum.inr w ∈ P_plus → ‖w.embedding (z p)‖ ≤ 1 / 100) ∧
      (∀ q : HeightOneSpectrum (𝓞 K), Sum.inl q ∈ P_plus →
        HeightOneSpectrum.adicAbv K q (z p) ≤
          (1 / 2) * (HeightOneSpectrum.adicAbv K q 5) ^ 4) := by
    intro p hp
    have hHp_ge : H_min ≤ H p := hp.2
    have hzp_ne : z p ≠ 0 := (hp_ne p hp.1.1.1).2.2.2
    have hsum_nn : 0 ≤ ∑ q ∈ S₀,
        (1 / ε) * Real.log (2 * ((HeightOneSpectrum.adicAbv K q 5)⁻¹) ^ 4) :=
      Finset.sum_nonneg hq5_term_nn
    constructor
    · intro w hw
      have hlog := (hz_log_bound p hp.1 (Sum.inr w) hw).2
      rw [normalizedAbsValue_inr_eq_norm_embedding, Real.log_pow] at hlog
      have hm1 : (1 : ℝ) ≤ (w.mult : ℝ) := w.one_le_mult
      have hm2 : (w.mult : ℝ) ≤ 2 := by rw [InfinitePlace.mult]; split_ifs <;> norm_num
      have hH_ge_inf : (2 / ε) * Real.log 100 ≤ H p := by
        have hC_nn : 0 ≤ C_pad := Finset.sum_nonneg fun v _ ↦ cPlace_nonneg v
        dsimp only [H_min] at hHp_ge; linarith
      have hmul : ε * ((2 / ε) * Real.log 100) = 2 * Real.log 100 := by field_simp [hε_pos.ne']
      have h1 : (w.mult : ℝ) * Real.log ‖w.embedding (z p)‖ ≤ -2 * Real.log 100 := by
        have := mul_le_mul_of_nonneg_left hH_ge_inf hε_pos.le; linarith
      have hpos100 : (0 : ℝ) < Real.log 100 := Real.log_pos (by norm_num)
      have hlog_neg : Real.log ‖w.embedding (z p)‖ ≤ -Real.log 100 := by nlinarith
      have hnorm_pos : 0 < ‖w.embedding (z p)‖ :=
        norm_pos_iff.mpr ((map_ne_zero_iff _ w.embedding.injective).mpr hzp_ne)
      rw [← Real.log_le_log_iff hnorm_pos (by norm_num : (0 : ℝ) < 1 / 100),
        one_div, Real.log_inv]
      exact hlog_neg
    · intro q hq
      have hqS₀ : q ∈ S₀ := by
        rcases Finset.mem_disjSum.mp (hP_plus_sub hq) with ⟨q', hq', h⟩ | ⟨_, _, h⟩
        · cases h; exact hq'
        · cases h
      have hlog := (hz_log_bound p hp.1 (Sum.inl q) hq).2
      rw [normalizedAbsValue_inl] at hlog
      have hH_ge_q :
          (1 / ε) * Real.log (2 * ((HeightOneSpectrum.adicAbv K q 5)⁻¹) ^ 4) ≤ H p := by
        have hsingle := Finset.single_le_sum hq5_term_nn hqS₀
        have hlog100_nn : 0 ≤ (2 / ε) * Real.log 100 :=
          mul_nonneg (div_nonneg (by norm_num) hε_pos.le) (Real.log_nonneg (by norm_num))
        have hC_nn : 0 ≤ C_pad := Finset.sum_nonneg fun v _ ↦ cPlace_nonneg v
        dsimp only [H_min] at hHp_ge; linarith
      have h5_pos : 0 < HeightOneSpectrum.adicAbv K q 5 :=
        (HeightOneSpectrum.adicAbv K q).pos h5_ne
      have hlog_rhs :
          Real.log ((1 / 2) * (HeightOneSpectrum.adicAbv K q 5) ^ 4) =
            -Real.log (2 * ((HeightOneSpectrum.adicAbv K q 5)⁻¹) ^ 4) := by
        rw [← Real.log_inv]; congr 1; field_simp [h5_pos.ne']
      have hmul : ε * ((1 / ε) * Real.log (2 * ((HeightOneSpectrum.adicAbv K q 5)⁻¹) ^ 4)) =
          Real.log (2 * ((HeightOneSpectrum.adicAbv K q 5)⁻¹) ^ 4) := by field_simp [hε_pos.ne']
      have hlog_le : Real.log (HeightOneSpectrum.adicAbv K q (z p)) ≤
          Real.log ((1 / 2) * (HeightOneSpectrum.adicAbv K q 5) ^ 4) := by
        rw [hlog_rhs]; have := mul_le_mul_of_nonneg_left hH_ge_q hε_pos.le; linarith
      exact (Real.log_le_log_iff ((HeightOneSpectrum.adicAbv K q).pos hzp_ne)
        (by positivity)).mp hlog_le
  -- Second pigeonhole on `ρ p = p.2 / p.1` across all `v ∈ P_plus`.
  let ρ : K × K → K := fun p ↦ p.2 / p.1
  have hρ_pow : ∀ p ∈ E₃, (ρ p) ^ 5 = (A / B) * (1 - z p) := fun p hp ↦ by
    have hx := (hp_ne p hp.1.1.1).1
    rw [hp_one_sub_z p hp.1.1.1]; dsimp only [ρ]; field_simp [hA, hB, hx]
  obtain ⟨E₄, hE₄_sub, hE₄_unbdd, hE₄_close⟩ := exists_unbounded_local_aligned hA hB hE₃_unbdd
    (fun p hp ↦ div_ne_zero (hp_ne p hp.1.1.1).2.1 (hp_ne p hp.1.1.1).1)
    hρ_pow P_plus hE₃_small
  -- Choose `p₀` and a much higher `p` in `E₄`, then derive a Padé contradiction.
  obtain ⟨p₀, hp₀, -⟩ := hE₄_unbdd 0
  have hp₀3 : p₀ ∈ E₃ := hE₄_sub hp₀
  let H₀ : ℝ := H p₀
  have hH₀_pos : 0 < H₀ := lt_of_lt_of_le zero_lt_one hp₀3.1.1.2
  have hH₀_ge_Cpad : 10 * C_pad ≤ H₀ := by
    have hlog100_nn : 0 ≤ (2 / ε) * Real.log 100 :=
      mul_nonneg (div_nonneg (by norm_num) hε_pos.le) (Real.log_nonneg (by norm_num))
    have hsum_nn : 0 ≤ ∑ q ∈ S₀,
        (1 / ε) * Real.log (2 * ((HeightOneSpectrum.adicAbv K q 5)⁻¹) ^ 4) :=
      Finset.sum_nonneg hq5_term_nn
    have hmin : H_min ≤ H₀ := hp₀3.2
    dsimp only [H_min] at hmin
    linarith
  let M_huge : ℝ := 100 * H₀ + 100 * C_pad +
    100 * (Fintype.card (InfinitePlace K) : ℝ) * Real.log 4 + 100
  obtain ⟨p, hp, hH_huge⟩ := hE₄_unbdd M_huge
  have hp3 : p ∈ E₃ := hE₄_sub hp
  have hθ_rel : (ρ p / ρ p₀) ^ 5 * (1 - z p₀) = 1 - z p := by
    have hρ₀_ne : ρ p₀ ≠ 0 := div_ne_zero (hp_ne p₀ hp₀3.1.1.1).2.1 (hp_ne p₀ hp₀3.1.1.1).1
    have h1z₀ : 1 - z p₀ = (B / A) * (ρ p₀) ^ 5 := by
      rw [hρ_pow p₀ hp₀3]; field_simp [hA, hB]
    have h1zp : 1 - z p = (B / A) * (ρ p) ^ 5 := by
      rw [hρ_pow p hp3]; field_simp [hA, hB]
    rw [h1z₀, h1zp]; field_simp [hA, hB, hρ₀_ne]
  have h1z₀_ne : 1 - z p₀ ≠ 0 := by
    rw [hp_one_sub_z p₀ hp₀3.1.1.1]
    exact div_ne_zero (mul_ne_zero hB (pow_ne_zero 5 (hp_ne p₀ hp₀3.1.1.1).2.1))
      (mul_ne_zero hA (pow_ne_zero 5 (hp_ne p₀ hp₀3.1.1.1).1))
  exact pade_pair_contradiction P P_plus hP_plus_sub
    (fun w ↦ Finset.mem_disjSum.mpr (Or.inr ⟨w, Finset.mem_univ w, rfl⟩)) αStar hsum_P_plus
    (fun v hv ↦ by linarith [(Finset.mem_filter.mp hv).2])
    (hp_ne p₀ hp₀3.1.1.1).2.2.2 (hp_ne p hp3.1.1.1).2.2.2
    (div_ne_zero (div_ne_zero (hp_ne p hp3.1.1.1).2.1 (hp_ne p hp3.1.1.1).1)
      (div_ne_zero (hp_ne p₀ hp₀3.1.1.1).2.1 (hp_ne p₀ hp₀3.1.1.1).1))
    h1z₀_ne hθ_rel hH₀_pos (logHeight₁_inv _) (logHeight₁_inv _) hH₀_ge_Cpad hH_huge
    (fun v hv ↦ ⟨(hp_unit_outside p₀ hp₀3.1.1.1 v hv).2.1, by
      simp only [map_div₀, (hp_unit_outside p hp3.1.1.1 v hv).2.2,
        (hp_unit_outside p₀ hp₀3.1.1.1 v hv).2.2, div_one]⟩)
    (fun v hv ↦ by
      have hθ_s := hE₄_close p hp p₀ hp₀ v hv
      cases v with
      | inr w => exact ⟨(hE₃_small p₀ hp₀3).1 w hv, (hE₃_small p hp3).1 w hv, hθ_s⟩
      | inl q => exact ⟨(hE₃_small p₀ hp₀3).2 q hv, (hE₃_small p hp3).2 q hv, hθ_s⟩)
    (fun v hv ↦ (hz_log_bound p₀ hp₀3.1 v hv).1)
    (fun v hv ↦ (hz_log_bound p hp3.1 v hv).1)

end NumberField
