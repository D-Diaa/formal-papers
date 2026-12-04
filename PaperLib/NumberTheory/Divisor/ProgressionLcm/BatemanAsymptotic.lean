module

public import PaperLib.NumberTheory.Divisor.ProgressionLcm.Basic
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Dirichlet's Theorem in Chebyshev Form and the Bateman–Kalb–Stenger Asymptotic

This module bridges Dirichlet's prime number theorem in arithmetic progressions (via `TauCeti`'s
Chebotarev prime-counting theorem over `ℚ`) to the modular and progression Chebyshev functions
`Chebyshev.thetaMod`, `Chebyshev.thetaIntMod`, and `PaperLib.Chebyshev.thetaProgression`, and
establishes the Bateman–Kalb–Stenger logarithmic asymptotic for the least common multiple of a
coprime arithmetic progression on `ℕ` and `ℤ`, together with the sharpness counterexample at
$a = 0, b = 1$, proved under standard Lean axioms.

## Main results

- `PaperLib.Chebyshev.tendsto_thetaMod_div`, `PaperLib.Chebyshev.tendsto_thetaIntMod_div`,
  `PaperLib.Chebyshev.tendsto_thetaProgression_div`: Dirichlet's prime number theorem in Chebyshev
  form, $\vartheta(x; q, a) / x \to 1 / \varphi(q)$ and $\theta(x; q, \ell) / x \to 1 / \varphi(q)$.
- `PaperLib.Nat.tendsto_log_progressionLcm_div`, `PaperLib.Nat.isEquivalent_log_progressionLcm`:
  Bateman–Kalb–Stenger asymptotic $\log L_{a,b,n} \sim b M(b) n$ for coprime positive natural
  numbers $a, b$.
- `PaperLib.Int.tendsto_log_progressionLcmIcc_div`,
  `PaperLib.Int.isEquivalent_log_progressionLcmIcc`,
  `PaperLib.Int.tendsto_log_progressionLcm_div`, `PaperLib.Int.isEquivalent_log_progressionLcm`,
  `PaperLib.Int.isEquivalent_log_progressionLcm_of_two_le`: integer-parameter versions for
  $1$-indexed and $0$-indexed progressions.
- `PaperLib.Int.not_isEquivalent_log_progressionLcm_zero_one`: sharpness counterexample showing
  that the $0$-indexed integer asymptotic fails at $a = 0, b = 1$.

## References

- P. Bateman, J. Kalb, and A. Stenger, *A Limit Involving Least Common Multiples: 10797*,
  Amer. Math. Monthly **109** (2002), 393–394, `doi:10.2307/2695513`.
- B. Farhi, *Nontrivial lower bounds for the least common multiple of some finite sequences of
  integers*, J. Number Theory **125** (2007), 393–411, `doi:10.1016/j.jnt.2006.10.017`.
- T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976,
  `doi:10.1007/978-1-4757-5579-4`.
- H. Davenport, *Multiplicative Number Theory*, Springer, 1980,
  `doi:10.1007/978-1-4757-5927-3`.
-/

public section

open Asymptotics Filter Finset Topology
open scoped NumberField

namespace PaperLib

private lemma isEquivalent_mul_of_tendsto_div {f : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hf : Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop (nhds c)) :
    f ~[atTop] (fun n : ℕ ↦ c * (n : ℝ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv : Tendsto (fun n : ℕ ↦ (f n / (n : ℝ)) / c) atTop (nhds 1) := by
      simpa [div_self hc] using hf.div_const c
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    simp only [Pi.div_apply, div_div, mul_comm (n : ℝ) c]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_ne_zero hc (Nat.cast_ne_zero.mpr (by omega))

namespace Chebyshev

open _root_.Chebyshev

/-! ### Dirichlet's prime number theorem in Chebyshev form -/

private lemma card_primes_modEq_eq_primeCount (q r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (((Finset.Ioc 0 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % q = r % q)).card : ℝ) =
      TauCeti.primeCount ℚ
        {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal % q = r % q} x := by
  classical
  rw [TauCeti.primeCount_eq_card]
  congr 1
  symm
  refine Finset.card_bij (fun v _ ↦ Ideal.absNorm v.asIdeal) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hv ⊢
    have hle : (Ideal.absNorm v.asIdeal : ℝ) ≤ x :=
      (TauCeti.mem_normLE
        (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm w.asIdeal)).mp hv.1
    have hp : (Ideal.absNorm v.asIdeal).Prime := by
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact Rat.HeightOneSpectrum.prime_natGenerator v
    exact ⟨Finset.mem_Ioc.mpr ⟨hp.pos, Nat.le_floor hle⟩, hp, hv.2⟩
  · intro v₁ _ v₂ _ heq
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at heq
    have hpeq : Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v₁ =
        Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v₂ := Subtype.ext heq
    exact (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective hpeq
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp.2.1
    refine ⟨v, Finset.mem_filter.mpr ⟨(TauCeti.mem_normLE
      (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm w.asIdeal)).mpr ?_, ?_⟩,
      hv⟩
    · rw [hv]
      exact (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le hx)
    · change Ideal.absNorm v.asIdeal % q = r % q
      rw [hv]
      exact hp.2.2

private lemma tendsto_card_primes_modEq_div (q r : ℕ) [NeZero q] (hr : IsUnit (r : ZMod q)) :
    Tendsto
      (fun x : ℝ ↦
        (((Finset.Ioc 0 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % q = r % q)).card : ℝ) *
          Real.log x / x)
      atTop (nhds (1 / (q.totient : ℝ))) := by
  refine (NumberField.Chebotarev.tendsto_primeCount_primesCongruent q r hr).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [← card_primes_modEq_eq_primeCount q r (by linarith), div_div_eq_mul_div]

private lemma tendsto_log_div_rpow_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ Real.log x / x ^ δ) atTop (nhds 0) :=
  (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero

/-- Dirichlet's prime number theorem in Chebyshev form on `ZMod q`: for every modulus $q > 0$ and
unit residue $a \in (\mathbb{Z}/q\mathbb{Z})^\times$,
$\lim_{x \to \infty} \vartheta(x; q, a) / x = 1 / \varphi(q)$. -/
theorem tendsto_thetaMod_div {q : ℕ} (hq : 0 < q) {a : ZMod q} (ha : IsUnit a) :
    Filter.Tendsto (fun x : ℝ ↦ Chebyshev.thetaMod q a x / x) Filter.atTop
      (nhds (1 / (q.totient : ℝ))) := by
  have : NeZero q := ⟨hq.ne'⟩
  set r : ℕ := a.val
  have hr_cast : (r : ZMod q) = a := ZMod.natCast_zmod_val a
  have hr_unit : IsUnit (r : ZMod q) := hr_cast.symm ▸ ha
  set P : ℝ → Finset ℕ := fun x ↦ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % q = r % q)
  have hθ_eq : ∀ x : ℝ, thetaMod q a x = ∑ p ∈ P x, Real.log (p : ℝ) := by
    intro x
    rw [thetaMod_def]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [P, Finset.mem_filter, ← hr_cast, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
  set L : ℝ := 1 / (q.totient : ℝ)
  have hL_pos : 0 < L := div_pos one_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq))
  have hπ : Tendsto (fun x : ℝ ↦ ((P x).card : ℝ) * Real.log x / x) atTop (nhds L) :=
    tendsto_card_primes_modEq_div q r hr_unit
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (1 / 2) (ε / (3 * L))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδL : δ * L ≤ ε / 3 := by
    calc
      δ * L ≤ (ε / (3 * L)) * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL_pos.le
      _ = ε / 3 := by field_simp
  have hπ_hi : ∀ᶠ x in atTop, ((P x).card : ℝ) * Real.log x / x < L + ε :=
    hπ.eventually (Iio_mem_nhds (by linarith))
  have hπ_lo : ∀ᶠ x in atTop, L - ε / 3 < ((P x).card : ℝ) * Real.log x / x :=
    hπ.eventually (Ioi_mem_nhds (by linarith))
  have herr : ∀ᶠ x in atTop, Real.log x / x ^ δ < ε / 3 :=
    (tendsto_log_div_rpow_zero hδ_pos).eventually (Iio_mem_nhds (by linarith))
  have hev : ∀ᶠ x in atTop,
      1 < x ∧ ((P x).card : ℝ) * Real.log x / x < L + ε ∧
        L - ε / 3 < ((P x).card : ℝ) * Real.log x / x ∧ Real.log x / x ^ δ < ε / 3 :=
    (eventually_gt_atTop (1 : ℝ)).and (hπ_hi.and (hπ_lo.and herr))
  obtain ⟨X, hX⟩ := eventually_atTop.mp hev
  refine ⟨X, fun x hx ↦ ?_⟩
  obtain ⟨hx1, hhi, hlo, hsmall⟩ := hX x hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · -- Upper bound: `thetaMod q a x / x - L < ε`
    have hsum_le : thetaMod q a x ≤ ((P x).card : ℝ) * Real.log x := by
      rw [hθ_eq]
      calc
        ∑ p ∈ P x, Real.log (p : ℝ) ≤ ∑ _p ∈ P x, Real.log x := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_mem := Finset.mem_filter.mp hp
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_mem.2.1.pos
          have hp_le : (p : ℝ) ≤ x :=
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp_mem.1).2).trans (Nat.floor_le hx_pos.le)
          exact Real.log_le_log hp_pos hp_le
        _ = ((P x).card : ℝ) * Real.log x := by simp
    have hdiv_le : thetaMod q a x / x ≤ ((P x).card : ℝ) * Real.log x / x :=
      div_le_div_of_nonneg_right hsum_le hx_pos.le
    linarith
  · -- Lower bound: `L - thetaMod q a x / x < ε`
    set y : ℝ := x ^ (1 - δ)
    have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos (1 - δ)
    have hy_le_x : y ≤ x := by
      calc
        y = x ^ (1 - δ) := rfl
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
        _ = x := Real.rpow_one x
    have hsub : P y ⊆ P x := by
      refine Finset.filter_subset_filter _ ?_
      exact Finset.Ioc_subset_Ioc_right (Nat.floor_mono hy_le_x)
    have hlogy : Real.log y = (1 - δ) * Real.log x := by
      dsimp only [y]
      rw [Real.log_rpow hx_pos]
    have hsum_ge : (((P x \ P y).card : ℝ)) * Real.log y ≤ thetaMod q a x := by
      rw [hθ_eq]
      calc
        (((P x \ P y).card : ℝ)) * Real.log y = ∑ _p ∈ P x \ P y, Real.log y := by simp
        _ ≤ ∑ p ∈ P x \ P y, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [Finset.mem_sdiff] at hp
          have hp_lt : ⌊y⌋₊ < p := by
            by_contra hle
            push Not at hle
            have hp_in_x := Finset.mem_filter.mp hp.1
            have hp_in_y : p ∈ P y :=
              Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hp_in_x.1).1, hle⟩,
                hp_in_x.2⟩
            exact hp.2 hp_in_y
          have hy_lt_p : y < (p : ℝ) := (Nat.floor_lt hy_pos.le).mp hp_lt
          exact Real.log_le_log hy_pos hy_lt_p.le
        _ ≤ ∑ p ∈ P x, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ ↦ ?_
          exact Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_filter.mp hp).2.1.one_le)
    have hcard_sdiff : ((P x \ P y).card : ℝ) = ((P x).card : ℝ) - ((P y).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    have hPy_le : ((P y).card : ℝ) ≤ y := by
      have hcard_nat : (P y).card ≤ ⌊y⌋₊ := by
        calc
          (P y).card ≤ (Finset.Ioc 0 ⌊y⌋₊).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = ⌊y⌋₊ := by simp
      exact (Nat.cast_le.mpr hcard_nat).trans (Nat.floor_le hy_pos.le)
    have hPy_term : ((P y).card : ℝ) * Real.log x / x ≤ Real.log x / x ^ δ := by
      have hy_div_x : y * Real.log x / x = Real.log x / x ^ δ := by
        have hx_rpow : x ^ (1 - δ) * x ^ δ = x := by
          rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
        have hxδ_ne : x ^ δ ≠ 0 := (Real.rpow_pos_of_pos hx_pos δ).ne'
        dsimp only [y]
        field_simp [hx_pos.ne', hxδ_ne]
        nlinarith [hx_rpow]
      rw [← hy_div_x]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hPy_le hlogx_pos.le) hx_pos.le
    have hθ_lb :
        (1 - δ) * (((P x).card : ℝ) * Real.log x / x - ((P y).card : ℝ) * Real.log x / x) ≤
          thetaMod q a x / x := by
      have hlhs :
          (1 - δ) * (((P x).card : ℝ) * Real.log x / x - ((P y).card : ℝ) * Real.log x / x) =
            (((P x \ P y).card : ℝ) * Real.log y) / x := by
        rw [hcard_sdiff, hlogy]
        ring
      rw [hlhs]
      exact div_le_div_of_nonneg_right hsum_ge hx_pos.le
    have h1mδ_pos : 0 < 1 - δ := by linarith
    have h1mδ_le : 1 - δ ≤ 1 := by linarith
    have hprod_gt : (1 - δ) * (L - ε / 3 - ε / 3) < thetaMod q a x / x := by
      have hdiff : L - ε / 3 - ε / 3 <
          ((P x).card : ℝ) * Real.log x / x - ((P y).card : ℝ) * Real.log x / x := by
        linarith
      exact (mul_lt_mul_of_pos_left hdiff h1mδ_pos).trans_le hθ_lb
    nlinarith [h1mδ_le]

/-- Dirichlet's prime number theorem in Chebyshev form for integer residues: for $q > 0$ and
$a \in \mathbb{Z}$ with $\gcd(a, q) = 1$,
$\lim_{x \to \infty} \vartheta(x; q, a) / x = 1 / \varphi(q)$. -/
theorem tendsto_thetaIntMod_div {q : ℕ} (hq : 0 < q) {a : ℤ} (ha : Int.gcd a q = 1) :
    Filter.Tendsto (fun x : ℝ ↦ Chebyshev.thetaIntMod x q a / x) Filter.atTop
      (nhds (1 / (q.totient : ℝ))) := by
  have hunit : IsUnit (a : ZMod q) := by
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr ha
    refine isUnit_iff_exists_inv'.mpr ⟨(u : ZMod q), ?_⟩
    have hcast : ((u * a + v * (q : ℤ) : ℤ) : ZMod q) = (1 : ZMod q) := by
      rw [huv]
      simp
    simpa [ZMod.natCast_self] using hcast
  simpa only [thetaIntMod_eq_thetaMod] using tendsto_thetaMod_div hq hunit

/-- Dirichlet's prime number theorem for the progression Chebyshev function $\theta(x; q, \ell)$:
for $q > 0$ and $\gcd(\ell, q) = 1$,
$\lim_{x \to \infty} \theta(x; q, \ell) / x = 1 / \varphi(q)$. -/
theorem tendsto_thetaProgression_div {q l : ℕ} (hq : 0 < q) (hl : l.Coprime q) :
    Filter.Tendsto (fun x : ℝ ↦ Chebyshev.thetaProgression x q l / x) Filter.atTop
      (nhds (1 / (q.totient : ℝ))) := by
  have ha : Int.gcd (l : ℤ) q = 1 := by
    simpa using hl.gcd_eq_one
  have hint := tendsto_thetaIntMod_div hq ha
  set C : ℝ := ∑ p ∈ Finset.range l, Real.log (p : ℝ)
  have hlo : Tendsto (fun x : ℝ ↦ thetaIntMod x q (l : ℤ) / x - C / x) atTop
      (nhds (1 / (q.totient : ℝ))) := by
    simpa using hint.sub (tendsto_const_nhds.div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hint ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hdiff : thetaIntMod x q (l : ℤ) - thetaProgression x q l ≤ C := by
      rw [thetaIntMod_def, thetaProgression_def]
      set S₁ := (Finset.Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (l : ℤ) [ZMOD q])
      set S₂ := (Finset.Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ l ≤ p ∧ q ∣ p - l)
      have hsub : S₂ ⊆ S₁ := by
        intro p hp
        simp only [S₁, S₂, Finset.mem_filter] at hp ⊢
        refine ⟨hp.1, hp.2.1, ?_⟩
        obtain ⟨hlp, m, hm⟩ := hp.2.2
        have hpeq : p = l + m * q := by rw [Nat.mul_comm, ← hm, Nat.add_sub_of_le hlp]
        rw [hpeq, Int.ModEq]
        push_cast
        rw [Int.add_mul_emod_self_right]
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ ↦ Real.log_natCast_nonneg p)
      intro p hp
      rw [Finset.mem_sdiff] at hp
      have hp1 := Finset.mem_filter.mp hp.1
      refine Finset.mem_range.mpr ?_
      by_contra hge
      push Not at hge
      have hmod_nat : p ≡ l [MOD q] := Int.natCast_modEq_iff.mp hp1.2.2
      have hdvd : q ∣ p - l := (Nat.modEq_iff_dvd' hge).mp hmod_nat.symm
      exact hp.2 (Finset.mem_filter.mpr ⟨hp1.1, hp1.2.1, hge, hdvd⟩)
    have hdiv := div_le_div_of_nonneg_right hdiff hx.le
    rw [sub_div] at hdiv
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_le_div_of_nonneg_right (thetaProgression_le_thetaIntMod x q l) hx.le

end Chebyshev

namespace Nat

/-! ### Bateman–Kalb–Stenger asymptotic on `ℕ` -/

private lemma log_progressionLcm_eq_sum_primeFactors {a b n : ℕ} (ha : 0 < a) :
    Real.log (progressionLcm a b n : ℝ) =
      ∑ p ∈ (progressionLcm a b n).primeFactors,
        ((progressionLcm a b n).factorization p : ℝ) * Real.log (p : ℝ) := by
  have hne : progressionLcm a b n ≠ 0 := progressionLcm_ne_zero ha
  have hfac : progressionLcm a b n =
      ∏ p ∈ (progressionLcm a b n).primeFactors, p ^ (progressionLcm a b n).factorization p := by
    have h := (Nat.prod_factorization_pow_eq_self hne).symm
    rwa [Finsupp.prod, Nat.support_factorization] at h
  conv_lhs => rw [hfac]
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hp_prime.ne_zero)

private lemma tendsto_linear_atTop (a b : ℕ) (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ ((a + n * b : ℕ) : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
  have : n ≤ a + n * b := le_trans (Nat.le_mul_of_pos_right n hb) (Nat.le_add_left _ _)
  exact_mod_cast this

private lemma card_subset_Ioc_sqrt_le (F : Finset ℕ) (m : ℕ)
    (hF : F ⊆ Finset.Ioc 0 (Nat.sqrt m)) :
    (F.card : ℝ) ≤ Real.sqrt (m : ℝ) := by
  have h1 : F.card ≤ Nat.sqrt m := by
    calc
      F.card ≤ (Finset.Ioc 0 (Nat.sqrt m)).card := Finset.card_le_card hF
      _ = Nat.sqrt m := by simp
  calc
    (F.card : ℝ) ≤ (Nat.sqrt m : ℝ) := Nat.cast_le.mpr h1
    _ ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le m

private lemma tendsto_sqrt_mul_log_linear_div (a b : ℕ) (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((a + n * b : ℕ) : ℝ) * Real.log ((a + n * b : ℕ) : ℝ) /
      (n : ℝ)) atTop (nhds 0) := by
  have hlog_sqrt : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have h1 : Tendsto (fun n : ℕ ↦
      Real.log ((a + n * b : ℕ) : ℝ) / ((a + n * b : ℕ) : ℝ) ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
    hlog_sqrt.comp (tendsto_linear_atTop a b hb)
  have h2 : Tendsto (fun n : ℕ ↦ ((a + n * b : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (b : ℝ)) := by
    have hconst : Tendsto (fun n : ℕ ↦ (a : ℝ) / (n : ℝ) + (b : ℝ)) atTop (nhds (0 + (b : ℝ))) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    rw [zero_add] at hconst
    refine hconst.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hn_ne]
  have hmul : Tendsto (fun n : ℕ ↦
      (Real.log ((a + n * b : ℕ) : ℝ) / ((a + n * b : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
        (((a + n * b : ℕ) : ℝ) / (n : ℝ))) atTop (nhds 0) := by
    simpa using h1.mul h2
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hU_pos : (0 : ℝ) < ((a + n * b : ℕ) : ℝ) := by
    have : 0 < a + n * b := by
      have : 0 < n * b := mul_pos (by omega) hb
      omega
    exact_mod_cast this
  have hsqrt_eq : Real.sqrt ((a + n * b : ℕ) : ℝ) = ((a + n * b : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
    Real.sqrt_eq_rpow _
  have hsq : ((a + n * b : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((a + n * b : ℕ) : ℝ) ^ (1 / 2 : ℝ) =
      ((a + n * b : ℕ) : ℝ) := by
    rw [← Real.rpow_add hU_pos]
    norm_num
  have hrpow_ne : ((a + n * b : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hU_pos _).ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsqrt_eq]
  field_simp [hrpow_ne, hn_ne]
  rw [sq, hsq]

private lemma invMod_mul_eq_one {b i : ℕ} (hi : i.Coprime b) :
    (i : ZMod b) * ((Nat.gcdA i b : ℤ) : ZMod b) = 1 := by
  have hbez : ((Nat.gcd i b : ℕ) : ℤ) = (i : ℤ) * Nat.gcdA i b + (b : ℤ) * Nat.gcdB i b :=
    Nat.gcd_eq_gcd_ab i b
  have hcast : (((Nat.gcd i b : ℕ) : ℤ) : ZMod b) =
      (((i : ℤ) * Nat.gcdA i b + (b : ℤ) * Nat.gcdB i b : ℤ) : ZMod b) :=
    congrArg Int.cast hbez
  rw [hi.gcd_eq_one] at hcast
  simpa [ZMod.natCast_self] using hcast.symm

private lemma large_primeFactors_eq_biUnion {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (ha_le : a ≤ Nat.sqrt (a + n * b)) :
    (progressionLcm a b n).primeFactors.filter (fun p ↦ Nat.sqrt (a + n * b) < p) =
      ((Finset.Icc 1 b).filter (Nat.Coprime · b)).biUnion fun i ↦
        (Finset.Ioc (Nat.sqrt (a + n * b)) ⌊((a + n * b : ℕ) : ℝ) / (i : ℝ)⌋₊).filter
          (fun p : ℕ ↦
            p.Prime ∧ (p : ZMod b) = (a : ZMod b) * ((Nat.gcdA i b : ℤ) : ZMod b)) := by
  set U := a + n * b
  set s := Nat.sqrt U
  set I := (Finset.Icc 1 b).filter (Nat.Coprime · b)
  set r : ℕ → ZMod b := fun i ↦ (a : ZMod b) * ((Nat.gcdA i b : ℤ) : ZMod b)
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_biUnion, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hp_prime, hp_dvd, _⟩, hs_lt⟩
    obtain ⟨j, hj_le, hjp⟩ := (prime_dvd_progressionLcm_iff hp_prime).mp hp_dvd
    obtain ⟨k, hk_eq⟩ := hjp
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk : k = 0 := by omega
      rw [hk, mul_zero] at hk_eq
      omega
    have hkp_le : k * p ≤ U := by
      rw [mul_comm k p, ← hk_eq]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right b hj_le) a
    set i : ℕ := if k % b = 0 then b else k % b
    have hi_bounds : 1 ≤ i ∧ i ≤ b := by
      dsimp only [i]
      split_ifs with h0
      · exact ⟨hb, le_rfl⟩
      · exact ⟨Nat.pos_of_ne_zero h0, le_of_lt (Nat.mod_lt k hb)⟩
    have hi_cast : (i : ZMod b) = (k : ZMod b) := by
      dsimp only [i]
      split_ifs with h0
      · rw [ZMod.natCast_self, ← ZMod.natCast_mod k b, h0, Nat.cast_zero]
      · exact ZMod.natCast_mod k b
    have hkp_zmod : (k : ZMod b) * (p : ZMod b) = (a : ZMod b) := by
      have hcast : ((a + j * b : ℕ) : ZMod b) = ((p * k : ℕ) : ZMod b) :=
        congrArg Nat.cast hk_eq
      simpa [ZMod.natCast_self, mul_comm] using hcast.symm
    have ha_unit : IsUnit (a : ZMod b) := (ZMod.isUnit_iff_coprime a b).mpr hab
    have hk_unit : IsUnit (k : ZMod b) := isUnit_of_mul_isUnit_left (hkp_zmod.symm ▸ ha_unit)
    have hi_cop : i.Coprime b := (ZMod.isUnit_iff_coprime i b).mp (hi_cast.symm ▸ hk_unit)
    have hi_le_k : i ≤ k := by
      dsimp only [i]
      split_ifs with h0
      · exact Nat.le_of_dvd hk_pos (Nat.dvd_of_mod_eq_zero h0)
      · exact Nat.mod_le k b
    have hip_le : i * p ≤ U := le_trans (Nat.mul_le_mul_right p hi_le_k) hkp_le
    have hp_le_floor : p ≤ ⌊(U : ℝ) / (i : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi_bounds.1
      rw [le_div_iff₀ hi_pos, mul_comm]
      exact_mod_cast hip_le
    have hp_zmod : (p : ZMod b) = r i := by
      have hinv := invMod_mul_eq_one hi_cop
      calc
        (p : ZMod b) = ((i : ZMod b) * ((Nat.gcdA i b : ℤ) : ZMod b)) * (p : ZMod b) := by
          rw [hinv, one_mul]
        _ = ((Nat.gcdA i b : ℤ) : ZMod b) * ((i : ZMod b) * (p : ZMod b)) := by ring
        _ = ((Nat.gcdA i b : ℤ) : ZMod b) * (a : ZMod b) := by rw [hi_cast, hkp_zmod]
        _ = r i := by dsimp only [r]; ring
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hi_bounds, hi_cop⟩,
      ⟨hs_lt, hp_le_floor⟩, hp_prime, hp_zmod⟩
  · rintro ⟨i, hi_mem, ⟨hs_lt, hp_le_floor⟩, hp_prime, hp_zmod⟩
    have hi_bounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hi_mem).1
    have hi_cop : i.Coprime b := (Finset.mem_filter.mp hi_mem).2
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi_bounds.1
    have hU_nonneg : (0 : ℝ) ≤ (U : ℝ) / (i : ℝ) := by positivity
    have hp_le_div : (p : ℝ) ≤ (U : ℝ) / (i : ℝ) := (Nat.le_floor_iff hU_nonneg).mp hp_le_floor
    have hip_le : i * p ≤ U := by
      have hreal : (i : ℝ) * (p : ℝ) ≤ (U : ℝ) := by
        rw [mul_comm]
        exact (le_div_iff₀ hi_pos).mp hp_le_div
      exact_mod_cast hreal
    have ha_le_ip : a ≤ i * p := by
      have h1 : a ≤ p := le_of_lt (lt_of_le_of_lt ha_le hs_lt)
      exact le_trans h1 (Nat.le_mul_of_pos_left p hi_bounds.1)
    have hip_zmod : ((i * p : ℕ) : ZMod b) = (a : ZMod b) := by
      push_cast
      rw [hp_zmod]
      calc
        (i : ZMod b) * ((a : ZMod b) * ((Nat.gcdA i b : ℤ) : ZMod b))
            = (a : ZMod b) * ((i : ZMod b) * ((Nat.gcdA i b : ℤ) : ZMod b)) := by ring
        _ = (a : ZMod b) * 1 := by rw [invMod_mul_eq_one hi_cop]
        _ = (a : ZMod b) := mul_one _
    have hmod : i * p ≡ a [MOD b] := (ZMod.natCast_eq_natCast_iff (i * p) a b).mp hip_zmod
    obtain ⟨j, hj_eq⟩ := (Nat.modEq_iff_dvd' ha_le_ip).mp hmod.symm
    have hip_eq : a + j * b = i * p := by
      rw [Nat.mul_comm, ← hj_eq, Nat.add_sub_of_le ha_le_ip]
    have hj_le : j ≤ n := by
      have : j * b ≤ n * b := by omega
      exact Nat.le_of_mul_le_mul_right this hb
    have hp_dvd : p ∣ progressionLcm a b n :=
      (prime_dvd_progressionLcm_iff hp_prime).mpr ⟨j, hj_le, ⟨i, by rw [hip_eq, mul_comm]⟩⟩
    exact ⟨⟨hp_prime, hp_dvd, progressionLcm_ne_zero ha⟩, hs_lt⟩

private lemma large_prime_sum_eq {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (ha_le : a ≤ Nat.sqrt (a + n * b)) (hb_le : b ≤ Nat.sqrt (a + n * b)) :
    (∑ p ∈ (progressionLcm a b n).primeFactors.filter (fun p ↦ Nat.sqrt (a + n * b) < p),
        ((progressionLcm a b n).factorization p : ℝ) * Real.log (p : ℝ)) =
      ∑ i ∈ (Finset.Icc 1 b).filter (Nat.Coprime · b),
        (Chebyshev.thetaMod b ((a : ZMod b) * ((Nat.gcdA i b : ℤ) : ZMod b))
            (((a + n * b : ℕ) : ℝ) / (i : ℝ)) -
          Chebyshev.thetaMod b ((a : ZMod b) * ((Nat.gcdA i b : ℤ) : ZMod b))
            ((Nat.sqrt (a + n * b) : ℕ) : ℝ)) := by
  set U := a + n * b
  set s := Nat.sqrt U
  set I := (Finset.Icc 1 b).filter (Nat.Coprime · b)
  set r : ℕ → ZMod b := fun i ↦ (a : ZMod b) * ((Nat.gcdA i b : ℤ) : ZMod b)
  set A : ℕ → Finset ℕ := fun i ↦
    (Finset.Ioc s ⌊(U : ℝ) / (i : ℝ)⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod b) = r i)
  have hfac_one : ∀ p ∈ (progressionLcm a b n).primeFactors.filter (fun p ↦ s < p),
      ((progressionLcm a b n).factorization p : ℝ) * Real.log (p : ℝ) = Real.log (p : ℝ) := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem.1
    have hp_dvd : p ∣ progressionLcm a b n := Nat.dvd_of_mem_primeFactors hp_mem.1
    have hv_ge : 1 ≤ (progressionLcm a b n).factorization p :=
      hp_prime.factorization_pos_of_dvd (progressionLcm_ne_zero ha) hp_dvd
    have hpow_le : p ^ (progressionLcm a b n).factorization p ≤ U := by
      have hpadic : (progressionLcm a b n).factorization p =
          padicValNat p (progressionLcm a b n) := by
        rw [Nat.padicValNat_def, Nat.factorization_def _ hp_prime]
      rw [hpadic]
      exact pow_padicValNat_progressionLcm_le hp_prime ha
    have hU_lt : U < p ^ 2 := Nat.sqrt_lt'.mp hp_mem.2
    have hv_le : (progressionLcm a b n).factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ (progressionLcm a b n).factorization p := by omega
      have hp2 : p ^ 2 ≤ U := le_trans (Nat.pow_le_pow_right hp_prime.pos h2) hpow_le
      omega
    have hv_eq : (progressionLcm a b n).factorization p = 1 := le_antisymm hv_le hv_ge
    rw [hv_eq, Nat.cast_one, one_mul]
  rw [Finset.sum_congr rfl hfac_one, large_primeFactors_eq_biUnion ha hb hab ha_le]
  have hdisj : (I : Set ℕ).PairwiseDisjoint A := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    have hri : r i₁ = r i₂ :=
      (Finset.mem_filter.mp hp₁).2.2.symm.trans (Finset.mem_filter.mp hp₂).2.2
    have hi₁_cop : i₁.Coprime b := (Finset.mem_filter.mp hi₁).2
    have hi₂_cop : i₂.Coprime b := (Finset.mem_filter.mp hi₂).2
    have hi₁_b := Finset.mem_Icc.mp (Finset.mem_filter.mp hi₁).1
    have hi₂_b := Finset.mem_Icc.mp (Finset.mem_filter.mp hi₂).1
    have hmul : (i₁ : ZMod b) * (a : ZMod b) = (i₂ : ZMod b) * (a : ZMod b) := by
      have h1 : (i₁ : ZMod b) * r i₁ = (a : ZMod b) := by
        dsimp only [r]
        calc
          (i₁ : ZMod b) * ((a : ZMod b) * ((Nat.gcdA i₁ b : ℤ) : ZMod b))
              = (a : ZMod b) * ((i₁ : ZMod b) * ((Nat.gcdA i₁ b : ℤ) : ZMod b)) := by ring
          _ = (a : ZMod b) := by rw [invMod_mul_eq_one hi₁_cop, mul_one]
      have h2 : (i₂ : ZMod b) * r i₂ = (a : ZMod b) := by
        dsimp only [r]
        calc
          (i₂ : ZMod b) * ((a : ZMod b) * ((Nat.gcdA i₂ b : ℤ) : ZMod b))
              = (a : ZMod b) * ((i₂ : ZMod b) * ((Nat.gcdA i₂ b : ℤ) : ZMod b)) := by ring
          _ = (a : ZMod b) := by rw [invMod_mul_eq_one hi₂_cop, mul_one]
      calc
        (i₁ : ZMod b) * (a : ZMod b) = (i₁ : ZMod b) * ((i₂ : ZMod b) * r i₂) := by rw [h2]
        _ = (i₂ : ZMod b) * ((i₁ : ZMod b) * r i₁) := by rw [← hri]; ring
        _ = (i₂ : ZMod b) * (a : ZMod b) := by rw [h1]
    have ha_unit : IsUnit (a : ZMod b) := (ZMod.isUnit_iff_coprime a b).mpr hab
    have hieq_zmod : (i₁ : ZMod b) = (i₂ : ZMod b) := ha_unit.mul_right_cancel hmul
    have hmod : i₁ ≡ i₂ [MOD b] := (ZMod.natCast_eq_natCast_iff i₁ i₂ b).mp hieq_zmod
    have heq : i₁ = i₂ := by
      rcases eq_or_lt_of_le hi₁_b.2 with h1b | h1lt
      · rcases eq_or_lt_of_le hi₂_b.2 with h2b | h2lt
        · omega
        · have h0 : i₂ % b = 0 := by
            rw [← hmod, h1b, Nat.mod_self]
          rw [Nat.mod_eq_of_lt h2lt] at h0
          omega
      · rcases eq_or_lt_of_le hi₂_b.2 with h2b | h2lt
        · have h0 : i₁ % b = 0 := by
            rw [hmod, h2b, Nat.mod_self]
          rw [Nat.mod_eq_of_lt h1lt] at h0
          omega
        · rw [Nat.ModEq, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod
          exact hmod
    exact hne heq
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_b := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
  have hs_le_floor : s ≤ ⌊(U : ℝ) / (i : ℝ)⌋₊ := by
    refine Nat.le_floor ?_
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi_b.1
    rw [le_div_iff₀ hi_pos]
    have hmul : s * i ≤ U := by
      calc
        s * i ≤ s * s := Nat.mul_le_mul_left s (le_trans hi_b.2 hb_le)
        _ ≤ U := Nat.sqrt_le U
    exact_mod_cast hmul
  have hsplit :
      Finset.Ioc 0 ⌊(U : ℝ) / (i : ℝ)⌋₊ =
        Finset.Ioc 0 s ∪ Finset.Ioc s ⌊(U : ℝ) / (i : ℝ)⌋₊ := by
    ext p
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  have hdisj_ioc : Disjoint (Finset.Ioc 0 s) (Finset.Ioc s ⌊(U : ℝ) / (i : ℝ)⌋₊) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_Ioc] at hp₁ hp₂
    omega
  rw [Chebyshev.thetaMod_def, Chebyshev.thetaMod_def, Nat.floor_natCast, hsplit,
    Finset.filter_union,
    Finset.sum_union (Finset.disjoint_filter_filter hdisj_ioc)]
  ring

private lemma tendsto_small_prime_sum_div {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦
      (∑ p ∈ (progressionLcm a b n).primeFactors.filter (fun p ↦ p ≤ Nat.sqrt (a + n * b)),
        ((progressionLcm a b n).factorization p : ℝ) * Real.log (p : ℝ)) / (n : ℝ))
      atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_sqrt_mul_log_linear_div a b hb) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    refine div_nonneg (Finset.sum_nonneg fun p _ ↦ ?_) (Nat.cast_nonneg n)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hU_ge1 : (1 : ℝ) ≤ ((a + n * b : ℕ) : ℝ) := by
      have : 1 ≤ a + n * b := by omega
      exact_mod_cast this
    set F := (progressionLcm a b n).primeFactors.filter (fun p ↦ p ≤ Nat.sqrt (a + n * b))
    have hterm : ∀ p ∈ F,
        ((progressionLcm a b n).factorization p : ℝ) * Real.log (p : ℝ) ≤
          Real.log ((a + n * b : ℕ) : ℝ) := by
      intro p hp
      have hp_mem := Finset.mem_filter.mp hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem.1
      have hpow : p ^ (progressionLcm a b n).factorization p ≤ a + n * b := by
        have hpadic : (progressionLcm a b n).factorization p =
            padicValNat p (progressionLcm a b n) := by
          rw [Nat.padicValNat_def, Nat.factorization_def _ hp_prime]
        rw [hpadic]
        exact pow_padicValNat_progressionLcm_le hp_prime ha
      have hpow_pos : (0 : ℝ) < ((p ^ (progressionLcm a b n).factorization p : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (pow_pos hp_prime.pos _)
      calc
        ((progressionLcm a b n).factorization p : ℝ) * Real.log (p : ℝ)
            = Real.log ((p ^ (progressionLcm a b n).factorization p : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
        _ ≤ Real.log ((a + n * b : ℕ) : ℝ) :=
          Real.log_le_log hpow_pos (Nat.cast_le.mpr hpow)
    have hF_sub : F ⊆ Finset.Ioc 0 (Nat.sqrt (a + n * b)) := by
      intro p hp
      have hp_mem := Finset.mem_filter.mp hp
      exact Finset.mem_Ioc.mpr ⟨(Nat.prime_of_mem_primeFactors hp_mem.1).pos, hp_mem.2⟩
    have hcard_le : (F.card : ℝ) ≤ Real.sqrt ((a + n * b : ℕ) : ℝ) :=
      card_subset_Ioc_sqrt_le F (a + n * b) hF_sub
    have hS₁_le :
        (∑ p ∈ F, ((progressionLcm a b n).factorization p : ℝ) * Real.log (p : ℝ)) ≤
          Real.sqrt ((a + n * b : ℕ) : ℝ) * Real.log ((a + n * b : ℕ) : ℝ) :=
      calc
        _ ≤ ∑ _p ∈ F, Real.log ((a + n * b : ℕ) : ℝ) := Finset.sum_le_sum hterm
        _ = (F.card : ℝ) * Real.log ((a + n * b : ℕ) : ℝ) := by simp
        _ ≤ Real.sqrt ((a + n * b : ℕ) : ℝ) * Real.log ((a + n * b : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_le (Real.log_nonneg hU_ge1)
    exact div_le_div_of_nonneg_right hS₁_le (Nat.cast_nonneg n)

private lemma tendsto_thetaMod_diff_div {a b i : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hi_pos_nat : 0 < i) (hi_cop : i.Coprime b) :
    let r : ZMod b := (a : ZMod b) * ((Nat.gcdA i b : ℤ) : ZMod b)
    Tendsto (fun n : ℕ ↦
      (Chebyshev.thetaMod b r (((a + n * b : ℕ) : ℝ) / (i : ℝ)) -
        Chebyshev.thetaMod b r ((Nat.sqrt (a + n * b) : ℕ) : ℝ)) / (n : ℝ))
      atTop (nhds ((1 / (b.totient : ℝ)) * ((b : ℝ) / (i : ℝ)) - 0)) := by
  intro r
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi_pos_nat
  have hr_unit : IsUnit r := by
    have ha_unit : IsUnit (a : ZMod b) := (ZMod.isUnit_iff_coprime a b).mpr hab
    have hinv_unit : IsUnit ((Nat.gcdA i b : ℤ) : ZMod b) :=
      isUnit_iff_exists_inv'.mpr ⟨(i : ZMod b), invMod_mul_eq_one hi_cop⟩
    exact ha_unit.mul hinv_unit
  have hmain : Tendsto (fun n : ℕ ↦
      Chebyshev.thetaMod b r (((a + n * b : ℕ) : ℝ) / (i : ℝ)) / (n : ℝ))
      atTop (nhds ((1 / (b.totient : ℝ)) * ((b : ℝ) / (i : ℝ)))) := by
    have harg_atTop : Tendsto (fun n : ℕ ↦ ((a + n * b : ℕ) : ℝ) / (i : ℝ)) atTop atTop :=
      (tendsto_linear_atTop a b hb).atTop_div_const hi_pos
    have hθ := (Chebyshev.tendsto_thetaMod_div hb hr_unit).comp harg_atTop
    have hratio : Tendsto (fun n : ℕ ↦ (((a + n * b : ℕ) : ℝ) / (i : ℝ)) / (n : ℝ))
        atTop (nhds ((b : ℝ) / (i : ℝ))) := by
      have hconst : Tendsto (fun n : ℕ ↦ ((a : ℝ) / (n : ℝ) + (b : ℝ)) / (i : ℝ))
          atTop (nhds ((0 + (b : ℝ)) / (i : ℝ))) :=
        ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
          tendsto_const_nhds).div_const (i : ℝ)
      rw [zero_add] at hconst
      refine hconst.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hn_ne, hi_pos.ne']
    refine (hθ.mul hratio).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have harg_ne : ((a + n * b : ℕ) : ℝ) / (i : ℝ) ≠ 0 := by
      have hU_pos : (0 : ℝ) < ((a + n * b : ℕ) : ℝ) := by
        have : 0 < a + n * b := by omega
        exact_mod_cast this
      exact (_root_.div_pos hU_pos hi_pos).ne'
    dsimp only [Function.comp_apply]
    field_simp [harg_ne]
  have htail : Tendsto (fun n : ℕ ↦
      Chebyshev.thetaMod b r ((Nat.sqrt (a + n * b) : ℕ) : ℝ) / (n : ℝ))
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_sqrt_mul_log_linear_div a b hb) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      rw [Chebyshev.thetaMod_def]
      exact div_nonneg (Finset.sum_nonneg fun p _ ↦ Real.log_natCast_nonneg p) (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 1] with n _
      have hU_ge1 : (1 : ℝ) ≤ ((a + n * b : ℕ) : ℝ) := by
        have : 1 ≤ a + n * b := by omega
        exact_mod_cast this
      have hθ_le : Chebyshev.thetaMod b r ((Nat.sqrt (a + n * b) : ℕ) : ℝ) ≤
          Real.sqrt ((a + n * b : ℕ) : ℝ) * Real.log ((a + n * b : ℕ) : ℝ) := by
        rw [Chebyshev.thetaMod_def, Nat.floor_natCast]
        set G := (Finset.Ioc 0 (Nat.sqrt (a + n * b))).filter
          (fun p : ℕ ↦ p.Prime ∧ (p : ZMod b) = r)
        have hcard : (G.card : ℝ) ≤ Real.sqrt ((a + n * b : ℕ) : ℝ) :=
          card_subset_Ioc_sqrt_le G (a + n * b) (Finset.filter_subset _ _)
        calc
          ∑ p ∈ G, Real.log (p : ℝ) ≤ ∑ _p ∈ G, Real.log ((a + n * b : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp_mem := Finset.mem_filter.mp hp
            have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_mem.2.1.pos
            have hp_le : p ≤ a + n * b :=
              le_trans (Finset.mem_Ioc.mp hp_mem.1).2 (Nat.sqrt_le_self _)
            exact Real.log_le_log hp_pos (Nat.cast_le.mpr hp_le)
          _ = (G.card : ℝ) * Real.log ((a + n * b : ℕ) : ℝ) := by simp
          _ ≤ Real.sqrt ((a + n * b : ℕ) : ℝ) * Real.log ((a + n * b : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hU_ge1)
      exact div_le_div_of_nonneg_right hθ_le (Nat.cast_nonneg n)
  simpa only [sub_div] using hmain.sub htail

/-- **Bateman–Kalb–Stenger asymptotic** (limit form on `ℕ`): for coprime positive integers $a, b$,
$\lim_{n \to \infty} (\log L_{a,b,n}) / n = b M(b)$. -/
theorem tendsto_log_progressionLcm_div {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Nat.progressionLcm a b n : ℝ) / (n : ℝ)) Filter.atTop
      (nhds ((b : ℝ) * Nat.coprimeRecipMean b)) := by
  set I := (Finset.Icc 1 b).filter (Nat.Coprime · b)
  set r : ℕ → ZMod b := fun i ↦ (a : ZMod b) * ((Nat.gcdA i b : ℤ) : ZMod b)
  set S₁ : ℕ → ℝ := fun n ↦
    ∑ p ∈ (progressionLcm a b n).primeFactors.filter (fun p ↦ p ≤ Nat.sqrt (a + n * b)),
      ((progressionLcm a b n).factorization p : ℝ) * Real.log (p : ℝ)
  have hS₁_zero : Tendsto (fun n : ℕ ↦ S₁ n / (n : ℝ)) atTop (nhds 0) :=
    tendsto_small_prime_sum_div ha hb
  have hterm_tendsto : ∀ i ∈ I,
      Tendsto (fun n : ℕ ↦
        (Chebyshev.thetaMod b (r i) (((a + n * b : ℕ) : ℝ) / (i : ℝ)) -
          Chebyshev.thetaMod b (r i) ((Nat.sqrt (a + n * b) : ℕ) : ℝ)) / (n : ℝ))
      atTop (nhds ((1 / (b.totient : ℝ)) * ((b : ℝ) / (i : ℝ)) - 0)) := fun i hi ↦
    tendsto_thetaMod_diff_div ha hb hab (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
      (Finset.mem_filter.mp hi).2
  have hsum_tendsto : Tendsto (fun n : ℕ ↦
      S₁ n / (n : ℝ) + ∑ i ∈ I,
        (Chebyshev.thetaMod b (r i) (((a + n * b : ℕ) : ℝ) / (i : ℝ)) -
          Chebyshev.thetaMod b (r i) ((Nat.sqrt (a + n * b) : ℕ) : ℝ)) / (n : ℝ))
      atTop (nhds ((b : ℝ) * coprimeRecipMean b)) := by
    have hsum := hS₁_zero.add (tendsto_finsetSum I hterm_tendsto)
    have hlim_eq :
        0 + ∑ i ∈ I, ((1 / (b.totient : ℝ)) * ((b : ℝ) / (i : ℝ)) - 0) =
          (b : ℝ) * coprimeRecipMean b := by
      rw [zero_add, coprimeRecipMean_def, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rwa [hlim_eq] at hsum
  refine hsum_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop (max (a ^ 2) (b ^ 2))] with n hn
  have hU_ge_a2 : a * a ≤ a + n * b := by
    have h1 : a ^ 2 ≤ n := le_trans (le_max_left _ _) hn
    have h2 : n ≤ n * b := Nat.le_mul_of_pos_right n hb
    rw [← sq]
    omega
  have hU_ge_b2 : b * b ≤ a + n * b := by
    have h1 : b ^ 2 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : n ≤ n * b := Nat.le_mul_of_pos_right n hb
    rw [← sq]
    omega
  have ha_le : a ≤ Nat.sqrt (a + n * b) := Nat.le_sqrt.mpr hU_ge_a2
  have hb_le : b ≤ Nat.sqrt (a + n * b) := Nat.le_sqrt.mpr hU_ge_b2
  rw [log_progressionLcm_eq_sum_primeFactors ha]
  have hsplit :
      (∑ p ∈ (progressionLcm a b n).primeFactors,
          ((progressionLcm a b n).factorization p : ℝ) * Real.log (p : ℝ)) =
        S₁ n + ∑ p ∈ (progressionLcm a b n).primeFactors.filter
            (fun p ↦ Nat.sqrt (a + n * b) < p),
          ((progressionLcm a b n).factorization p : ℝ) * Real.log (p : ℝ) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (progressionLcm a b n).primeFactors
      (fun p ↦ p ≤ Nat.sqrt (a + n * b))
      (fun p ↦ ((progressionLcm a b n).factorization p : ℝ) * Real.log (p : ℝ))).symm
    rw [hpart]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Finset.mem_filter, not_le]
  rw [hsplit, large_prime_sum_eq ha hb hab ha_le hb_le, add_div, ← Finset.sum_div]

/-- **Bateman–Kalb–Stenger asymptotic** (asymptotic-equivalence form on `ℕ`): for coprime positive
integers $a, b$, $\log L_{a,b,n} \sim b M(b) n$ as $n \to \infty$. -/
theorem isEquivalent_log_progressionLcm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (fun n : ℕ ↦ Real.log (Nat.progressionLcm a b n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (b : ℝ) * Nat.coprimeRecipMean b * (n : ℝ)) := by
  have hc : (b : ℝ) * coprimeRecipMean b ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr hb) (coprimeRecipMean_pos hb)).ne'
  exact isEquivalent_mul_of_tendsto_div hc (tendsto_log_progressionLcm_div ha hb hab)

end Nat

namespace Int

/-! ### Bateman–Kalb–Stenger asymptotic on `ℤ` and boundary sharpness -/

/-- **Bateman–Kalb–Stenger asymptotic** (limit form for the $1$-indexed integer progression):
for coprime integers $a, b$ with $b > 0$ and $a + b > 0$,
$\lim_{n \to \infty} (\log L^{\mathrm{Icc}}_{a,b,n}) / n = b M(|b|)$. -/
theorem tendsto_log_progressionLcmIcc_div {a b : ℤ} (hb : 0 < b) (hab_pos : 0 < a + b)
    (hcop : IsCoprime a b) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Int.progressionLcmIcc a b n : ℝ) / (n : ℝ)) Filter.atTop
      (nhds ((b : ℝ) * Nat.coprimeRecipMean b.natAbs)) := by
  set a' : ℕ := (a + b).toNat
  set b' : ℕ := b.toNat
  have ha' : 0 < a' := Int.pos_iff_toNat_pos.mp hab_pos
  have hb' : 0 < b' := Int.pos_iff_toNat_pos.mp hb
  have hb'_eq : b' = b.natAbs := by omega
  have ha'_cast : (a' : ℤ) = a + b := Int.toNat_of_nonneg hab_pos.le
  have hb'_cast : (b' : ℤ) = b := Int.toNat_of_nonneg hb.le
  have hcop_ab : a'.Coprime b' := by
    have hcop_int : IsCoprime (a' : ℤ) (b' : ℤ) := by
      rw [ha'_cast, hb'_cast]
      obtain ⟨u, v, huv⟩ := hcop
      exact ⟨u, v - u, by linear_combination huv⟩
    exact Nat.isCoprime_iff_coprime.mp hcop_int
  have hnat := Nat.tendsto_log_progressionLcm_div ha' hb' hcop_ab
  have hshift : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun n hn ↦ by omega⟩
  have h1 := hnat.comp hshift
  have h2 : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have hconst : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hconst
    refine hconst.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp [hn_ne]
  have hmul : Tendsto (fun n : ℕ ↦
      (Real.log (Nat.progressionLcm a' b' (n - 1) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
        (((n - 1 : ℕ) : ℝ) / (n : ℝ))) atTop (nhds ((b : ℝ) * Nat.coprimeRecipMean b.natAbs)) := by
    have hb_real : (b' : ℝ) = (b : ℝ) := by
      exact_mod_cast hb'_cast
    have hprod : Tendsto (fun n : ℕ ↦
        (Real.log (Nat.progressionLcm a' b' (n - 1) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
          (((n - 1 : ℕ) : ℝ) / (n : ℝ)))
        atTop (nhds ((b' : ℝ) * Nat.coprimeRecipMean b' * 1)) :=
      h1.mul h2
    have hlim : (b' : ℝ) * Nat.coprimeRecipMean b' * 1 =
        (b : ℝ) * Nat.coprimeRecipMean b.natAbs := by
      rw [mul_one, hb_real, hb'_eq]
    exact hlim ▸ hprod
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnm1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [progressionLcmIcc_eq_progressionLcm_of_pos hab_pos hb.le (by omega)]
  dsimp only [a', b']
  field_simp [hnm1_ne]

/-- **Bateman–Kalb–Stenger asymptotic** for the $1$-indexed integer progression: for coprime
integers $a, b$ with $b > 0$ and $a + b > 0$,
$\log L^{\mathrm{Icc}}_{a,b,n} \sim b M(|b|) n$ as $n \to \infty$. -/
theorem isEquivalent_log_progressionLcmIcc {a b : ℤ} (hb : 0 < b) (hab_pos : 0 < a + b)
    (hcop : IsCoprime a b) :
    (fun n : ℕ ↦ Real.log (Int.progressionLcmIcc a b n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (b : ℝ) * Nat.coprimeRecipMean b.natAbs * (n : ℝ)) := by
  have hb_pos_real : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have hb_abs_pos : 0 < b.natAbs := Int.natAbs_pos.mpr hb.ne'
  have hc : (b : ℝ) * Nat.coprimeRecipMean b.natAbs ≠ 0 :=
    (mul_pos hb_pos_real (Nat.coprimeRecipMean_pos hb_abs_pos)).ne'
  exact isEquivalent_mul_of_tendsto_div hc (tendsto_log_progressionLcmIcc_div hb hab_pos hcop)

/-- **Bateman–Kalb–Stenger asymptotic** (limit form for the $0$-indexed integer progression):
for coprime integers $a, b$ with $b > 0$, $a + b > 0$, and $a \ne 0$,
$\lim_{n \to \infty} (\log L^{\mathbb{Z}}_{a,b,n}) / n = b M(|b|)$. -/
theorem tendsto_log_progressionLcm_div {a b : ℤ} (hb : 0 < b) (hab_pos : 0 < a + b)
    (ha0 : a ≠ 0) (hcop : IsCoprime a b) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Int.progressionLcm a b n : ℝ) / (n : ℝ)) Filter.atTop
      (nhds ((b : ℝ) * Nat.coprimeRecipMean b.natAbs)) := by
  have hIcc := tendsto_log_progressionLcmIcc_div hb hab_pos hcop
  have hhi : Tendsto (fun n : ℕ ↦
      Real.log (a.natAbs : ℝ) / (n : ℝ) +
        Real.log (Int.progressionLcmIcc a b n : ℝ) / (n : ℝ))
      atTop (nhds ((b : ℝ) * Nat.coprimeRecipMean b.natAbs)) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add hIcc
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hIcc hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hIcc_pos : 0 < progressionLcmIcc a b n := progressionLcmIcc_pos hab_pos hb.le
    have hle : progressionLcmIcc a b n ≤ progressionLcm a b n := by
      rw [progressionLcm_eq_lcm_progressionLcmIcc]
      exact Nat.le_of_dvd (Nat.lcm_pos ha_pos hIcc_pos) (Nat.dvd_lcm_right _ _)
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr hIcc_pos) (Nat.cast_le.mpr hle)) (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hIcc_pos : 0 < progressionLcmIcc a b n := progressionLcmIcc_pos hab_pos hb.le
    have hL_pos : 0 < progressionLcm a b n := by
      rw [progressionLcm_eq_lcm_progressionLcmIcc]
      exact Nat.lcm_pos ha_pos hIcc_pos
    have hle : progressionLcm a b n ≤ a.natAbs * progressionLcmIcc a b n := by
      rw [progressionLcm_eq_lcm_progressionLcmIcc]
      exact Nat.le_of_dvd (mul_pos ha_pos hIcc_pos) (Nat.lcm_dvd_mul _ _)
    have hlog_le : Real.log (progressionLcm a b n : ℝ) ≤
        Real.log (a.natAbs : ℝ) + Real.log (progressionLcmIcc a b n : ℝ) := by
      calc
        Real.log (progressionLcm a b n : ℝ)
            ≤ Real.log ((a.natAbs * progressionLcmIcc a b n : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr hL_pos) (Nat.cast_le.mpr hle)
        _ = Real.log (a.natAbs : ℝ) + Real.log (progressionLcmIcc a b n : ℝ) := by
          rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha_pos.ne')
            (Nat.cast_ne_zero.mpr hIcc_pos.ne')]
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog_le (Nat.cast_nonneg n)

/-- **Bateman–Kalb–Stenger asymptotic** for the $0$-indexed integer progression when $a \ne 0$:
for coprime integers $a, b$ with $b > 0$, $a + b > 0$, and $a \ne 0$,
$\log L^{\mathbb{Z}}_{a,b,n} \sim b M(|b|) n$ as $n \to \infty$. -/
theorem isEquivalent_log_progressionLcm {a b : ℤ} (hb : 0 < b) (hab_pos : 0 < a + b)
    (ha0 : a ≠ 0) (hcop : IsCoprime a b) :
    (fun n : ℕ ↦ Real.log (Int.progressionLcm a b n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (b : ℝ) * Nat.coprimeRecipMean b.natAbs * (n : ℝ)) := by
  have hb_pos_real : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have hb_abs_pos : 0 < b.natAbs := Int.natAbs_pos.mpr hb.ne'
  have hc : (b : ℝ) * Nat.coprimeRecipMean b.natAbs ≠ 0 :=
    (mul_pos hb_pos_real (Nat.coprimeRecipMean_pos hb_abs_pos)).ne'
  exact isEquivalent_mul_of_tendsto_div hc (tendsto_log_progressionLcm_div hb hab_pos ha0 hcop)

/-- **Bateman–Kalb–Stenger asymptotic** for the $0$-indexed integer progression when $b \ge 2$:
coprimality with $b \ge 2$ automatically forces $a \ne 0$. -/
theorem isEquivalent_log_progressionLcm_of_two_le {a b : ℤ} (hb : 2 ≤ b) (hab_pos : 0 < a + b)
    (hcop : IsCoprime a b) :
    (fun n : ℕ ↦ Real.log (Int.progressionLcm a b n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (b : ℝ) * Nat.coprimeRecipMean b.natAbs * (n : ℝ)) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hunit : IsUnit b := isCoprime_zero_left.mp hcop
    have habs : b.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hunit
    omega
  exact isEquivalent_log_progressionLcm (by omega) hab_pos ha0 hcop

/-- Sharpness counterexample: the $0$-indexed integer progression asymptotic fails at
$a = 0, b = 1$, since $L^{\mathbb{Z}}_{0, 1, n} = 0$ for all $n \in \mathbb{N}$ while
$1 \cdot M(1) \cdot n = n$. -/
theorem not_isEquivalent_log_progressionLcm_zero_one :
    ¬ ((fun n : ℕ ↦ Real.log (Int.progressionLcm 0 1 n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (1 : ℝ) * Nat.coprimeRecipMean (1 : ℤ).natAbs * (n : ℝ))) := by
  intro heq
  have h1 : Tendsto (fun n : ℕ ↦
      Real.log (Int.progressionLcm 0 1 n : ℝ) /
        ((1 : ℝ) * Nat.coprimeRecipMean (1 : ℤ).natAbs * (n : ℝ))) atTop (nhds 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp heq
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hM1 : Nat.coprimeRecipMean (1 : ℤ).natAbs = 1 := by simp
    rw [hM1, mul_one, one_mul]
    exact Nat.cast_ne_zero.mpr (by omega)
  have h0 : Tendsto (fun n : ℕ ↦
      Real.log (Int.progressionLcm 0 1 n : ℝ) /
        ((1 : ℝ) * Nat.coprimeRecipMean (1 : ℤ).natAbs * (n : ℝ))) atTop (nhds 0) := by
    have hzero : (fun n : ℕ ↦
        Real.log (Int.progressionLcm 0 1 n : ℝ) /
          ((1 : ℝ) * Nat.coprimeRecipMean (1 : ℤ).natAbs * (n : ℝ))) = fun _ ↦ 0 := by
      ext n
      simp [progressionLcm_zero_one]
    rw [hzero]
    exact tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

end Int

end PaperLib
