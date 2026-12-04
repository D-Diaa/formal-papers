module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic
import Mathlib.Algebra.Polynomial.DenomsClearable
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Strong Liouville Numbers, Petruska's Product Theorem, and Maillet's Theorem

A real number $\sigma$ is a *strong Liouville number* (`Real.IsStrongLiouville`) if it is
irrational and its continued-fraction convergents $p_n / q_n = \sigma.\mathrm{convergent}\,n$
satisfy $|\sigma - p_n / q_n| < q_n^{-\omega(n)}$ eventually for some exponent function
$\omega : \mathbb{N} \to \mathbb{R}$ tending to $+\infty$. Unlike ordinary Liouville numbers,
where super-polynomial rational approximations need only occur along a sparse subsequence of
convergents, strong Liouville numbers enjoy super-polynomial approximation at *every* sufficiently
far convergent.

This module develops three classical results in Diophantine approximation around strong Liouville
and Liouville numbers:

1. **Petruska's convergent growth characterization** (Petruska 1992): an irrational number
   $\sigma$ is strong Liouville if and only if
   $\log q_{n+1} / \log q_n \to +\infty$ as $n \to \infty$, where $q_n$ is the reduced denominator
   of the $n$-th convergent of $\sigma$.
2. **Petruska's product theorem** (Petruska 1992): if $\sigma$ is a strong Liouville number and
   $y$ is any Liouville number, then $\sigma y$ is either rational or a Liouville number.
3. **Maillet's theorem** (Maillet 1906): every nonconstant rational polynomial and every
   nonconstant rational function over $\mathbb{Q}$ maps Liouville numbers to Liouville numbers.
4. **Explicit witness and sharpness**: a concrete real number defined by a rapidly growing simple
   continued fraction is a strong Liouville number, whereas constant polynomials and constant
   rational functions over $\mathbb{Q}$ never take Liouville values.

## Main declarations

* `Real.IsStrongLiouville`, `Real.isStrongLiouville_def`, `Real.isStrongLiouville_iff`,
  `Real.isStrongLiouville_iff_forall_two_le_den`: strong Liouville numbers and basic API.
* `Real.IsStrongLiouville.irrational`, `Real.IsStrongLiouville.liouville`,
  `Real.IsStrongLiouville.transcendental_int`, `Real.IsStrongLiouville.transcendental`:
  irrationality, Liouville property, and transcendence over $\mathbb{Z}$ and $\mathbb{Q}$.
* `Real.isStrongLiouville_iff_tendsto_log_den_convergent`,
  `Real.IsStrongLiouville.eventually_den_convergent_pow_lt`,
  `Real.isStrongLiouville_of_den_convergent_pow_lt`: Petruska's logarithmic denominator-growth
  characterization and polynomial-power growth criteria.
* `Real.IsStrongLiouville.rat_or_liouville_mul`,
  `Real.IsStrongLiouville.rat_or_liouville_mul_left`: Petruska's product theorem.
* `Polynomial.liouville_aeval`, `Liouville.pow`, `RatFunc.liouville_eval`: Maillet's invariance
  theorem for nonconstant polynomials, positive powers, and nonconstant rational functions over
  $\mathbb{Q}$.
* `Real.rapidContFractDen`, `Real.rapidStrongLiouville`,
  `Real.den_convergent_rapidStrongLiouville`, `Real.isStrongLiouville_rapidStrongLiouville`,
  `Real.exists_isStrongLiouville`, `Polynomial.not_liouville_aeval_C`,
  `RatFunc.not_liouville_eval_algebraMap`: explicit strong Liouville continued-fraction witness
  and constant-map sharpness results.
-/

public section

open Filter Polynomial Topology

/-! ### Strong Liouville numbers and Petruska's convergent characterization -/

namespace Real

/-- A real number `σ` is a *strong Liouville number* if `σ` is irrational and there exists an
exponent function `ω : ℕ → ℝ` tending to `+∞` such that eventually every continued-fraction
convergent `pₙ / qₙ = σ.convergent n` satisfies `|σ - pₙ / qₙ| < qₙ ^ (-ω n)`. -/
def IsStrongLiouville (σ : ℝ) : Prop :=
  Irrational σ ∧ ∃ ω : ℕ → ℝ, Tendsto ω atTop atTop ∧
    ∀ᶠ n in atTop, |σ - (σ.convergent n : ℝ)| < ((σ.convergent n).den : ℝ) ^ (-ω n)

/-- Definitional unfolding of `Real.IsStrongLiouville`. -/
lemma isStrongLiouville_def (σ : ℝ) :
    IsStrongLiouville σ =
      (Irrational σ ∧ ∃ ω : ℕ → ℝ, Tendsto ω atTop atTop ∧
        ∀ᶠ n in atTop, |σ - (σ.convergent n : ℝ)| < ((σ.convergent n).den : ℝ) ^ (-ω n)) := by
  rfl

/-- Logical characterization of `Real.IsStrongLiouville`. -/
@[simp, grind =]
lemma isStrongLiouville_iff {σ : ℝ} :
    IsStrongLiouville σ ↔
      Irrational σ ∧ ∃ ω : ℕ → ℝ, Tendsto ω atTop atTop ∧
        ∀ᶠ n in atTop, |σ - (σ.convergent n : ℝ)| < ((σ.convergent n).den : ℝ) ^ (-ω n) := by
  rfl

/-- Every strong Liouville number is irrational. -/
theorem IsStrongLiouville.irrational {σ : ℝ} (hσ : IsStrongLiouville σ) : Irrational σ :=
  hσ.1

/-- Equivalent characterization of `Real.IsStrongLiouville` requiring the upper bound
`|σ - σ.convergent n| < ((σ.convergent n).den) ^ (-ω n)` for *every* index `n` whose convergent
denominator is at least `2`. -/
theorem isStrongLiouville_iff_forall_two_le_den {σ : ℝ} :
    IsStrongLiouville σ ↔
      Irrational σ ∧ ∃ ω : ℕ → ℝ, Tendsto ω atTop atTop ∧
        ∀ n : ℕ, 2 ≤ (σ.convergent n).den →
          |σ - (σ.convergent n : ℝ)| < ((σ.convergent n).den : ℝ) ^ (-ω n) := by
  rw [isStrongLiouville_iff]
  refine and_congr_right fun hσ ↦ ⟨?_, ?_⟩
  · rintro ⟨ω, hω, hev⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨fun n ↦ if n < N then -1 else ω n, ?_, fun n hq ↦ ?_⟩
    · refine hω.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      simp [not_lt.mpr hn]
    · dsimp only
      split_ifs with hn
      · rw [neg_neg, rpow_one]
        have hq1 : (1 : ℝ) ≤ (σ.convergent n).den := by exact_mod_cast (σ.convergent n).pos
        have hq1' : (1 : ℝ) ≤ (σ.convergent (n + 1)).den := by
          exact_mod_cast (σ.convergent (n + 1)).pos
        have hq2 : (2 : ℝ) ≤ (σ.convergent n).den := by exact_mod_cast hq
        calc |σ - (σ.convergent n : ℝ)|
            ≤ 1 / (((σ.convergent n).den : ℝ) * (σ.convergent (n + 1)).den) :=
              abs_sub_convergent_le σ n
          _ ≤ 1 := div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le hq1 hq1') (by positivity)
          _ < ((σ.convergent n).den : ℝ) := by linarith
      · exact hN n (not_lt.mp hn)
  · rintro ⟨ω, hω, hall⟩
    refine ⟨ω, hω, ?_⟩
    filter_upwards [(tendsto_den_convergent hσ).eventually_ge_atTop 2] with n hn
    exact hall n hn

/-- Every strong Liouville number is a Liouville number. -/
theorem IsStrongLiouville.liouville {σ : ℝ} (hσ : IsStrongLiouville σ) : Liouville σ := by
  obtain ⟨hirr, ω, hω, hev⟩ := hσ
  intro M
  have hden := (tendsto_den_convergent hirr).eventually_ge_atTop 2
  have hM := hω.eventually_ge_atTop (M : ℝ)
  obtain ⟨n, ⟨hq2, hωM⟩, hlt⟩ := ((hden.and hM).and hev).exists
  set r := σ.convergent n
  refine ⟨r.num, r.den, by exact_mod_cast hq2, ?_, ?_⟩
  · rw [Int.cast_natCast, ← Rat.cast_def]
    exact hirr.ne_rat r
  · have hq1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
    have hq0 : (0 : ℝ) < r.den := by positivity
    rw [Int.cast_natCast, ← Rat.cast_def]
    calc |σ - (r : ℝ)| < (r.den : ℝ) ^ (-ω n) := hlt
      _ ≤ (r.den : ℝ) ^ (-(M : ℝ)) := rpow_le_rpow_of_exponent_le hq1 (neg_le_neg hωM)
      _ = 1 / ((r.den : ℤ) : ℝ) ^ M := by
          rw [Int.cast_natCast, rpow_neg hq0.le, rpow_natCast, one_div]

/-- Every strong Liouville number is transcendental over `ℤ`. -/
theorem IsStrongLiouville.transcendental_int {σ : ℝ} (hσ : IsStrongLiouville σ) :
    Transcendental ℤ σ :=
  hσ.liouville.transcendental

private lemma clear_rat_poly_denoms (P : ℚ[X]) :
    ∃ (D : ℕ) (Q : ℤ[X]), 0 < D ∧
      (D : ℚ) • P = Q.map (Int.castRingHom ℚ) ∧ Q.natDegree = P.natDegree := by
  classical
  let D : ℕ := ∏ i ∈ P.support, (P.coeff i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (P.coeff i).pos
  let Q : ℤ[X] :=
    ∑ i ∈ P.support, Polynomial.monomial i (((D / (P.coeff i).den : ℕ) : ℤ) * (P.coeff i).num)
  have hmap : (D : ℚ) • P = Q.map (Int.castRingHom ℚ) := by
    ext i
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Q, Polynomial.map_sum,
      Polynomial.map_monomial, eq_intCast, finsetSum_coeff, coeff_monomial_apply,
      Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hi
    · have hdvd : (P.coeff i).den ∣ D := Finset.dvd_prod_of_mem _ (mem_support_iff.mpr hi)
      have hden_ne : ((P.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff i).pos.ne'
      have hD_eq : (D : ℚ) = ((D / (P.coeff i).den : ℕ) : ℚ) * (P.coeff i).den := by
        exact_mod_cast (Nat.div_mul_cancel hdvd).symm
      calc (D : ℚ) * P.coeff i
          = ((D / (P.coeff i).den : ℕ) : ℚ) * (P.coeff i).den *
              ((P.coeff i).num / (P.coeff i).den) := by
                rw [← hD_eq, (P.coeff i).num_div_den]
        _ = ((((D / (P.coeff i).den : ℕ) : ℤ) * (P.coeff i).num : ℤ) : ℚ) := by
              rw [Int.cast_mul, Int.cast_natCast]
              field_simp
    · push Not at hi
      simp [hi]
  have hdeg : Q.natDegree = P.natDegree := by
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
    rw [← natDegree_map_eq_of_injective hinj Q, ← hmap, smul_eq_C_mul,
      natDegree_C_mul_of_isUnit (IsUnit.mk0 (D : ℚ) hD_ne)]
  exact ⟨D, Q, hD, hmap, hdeg⟩

private lemma transcendental_rat_of_liouville {ξ : ℝ} (hξ : Liouville ξ) :
    Transcendental ℚ ξ := by
  rintro ⟨P, hP0, hroot⟩
  obtain ⟨D, Q, hD, hmap, _⟩ := clear_rat_poly_denoms P
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hQ0 : Q ≠ 0 := by
    intro hQ
    rw [hQ, Polynomial.map_zero] at hmap
    exact hP0 ((smul_eq_zero.mp hmap).resolve_left hD_ne)
  have hQ_eval : Polynomial.aeval ξ Q = 0 := by
    have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℝ :=
      RingHom.ext fun n ↦ by simp
    rw [Polynomial.aeval_eq_aeval_map hcomp, ← hmap]
    simp [hroot]
  exact hξ.transcendental ⟨Q, hQ0, hQ_eval⟩

/-- Every strong Liouville number is transcendental over `ℚ`. -/
theorem IsStrongLiouville.transcendental {σ : ℝ} (hσ : IsStrongLiouville σ) :
    Transcendental ℚ σ :=
  transcendental_rat_of_liouville hσ.liouville

/-- **Petruska's convergent growth characterization** (Petruska 1992): a real number `σ` is a
strong Liouville number if and only if `σ` is irrational and the logarithmic denominator ratio
`log q_{n+1} / log q_n` of its continued-fraction convergents tends to `+∞`. -/
theorem isStrongLiouville_iff_tendsto_log_den_convergent {σ : ℝ} :
    IsStrongLiouville σ ↔
      Irrational σ ∧ Tendsto (fun n : ℕ ↦
        Real.log ((σ.convergent (n + 1)).den : ℝ) / Real.log ((σ.convergent n).den : ℝ))
        atTop atTop := by
  rw [isStrongLiouville_iff]
  refine and_congr_right fun hσ ↦ ⟨?_, ?_⟩
  · rintro ⟨ω, hω, hev⟩
    refine tendsto_atTop.mpr fun B ↦ ?_
    have hden := (tendsto_den_convergent hσ).eventually_ge_atTop 2
    have hωB := hω.eventually_ge_atTop (B + 3)
    filter_upwards [hden, hωB, hev] with n hq2 hωn hlt
    set q : ℝ := ((σ.convergent n).den : ℝ)
    set q' : ℝ := ((σ.convergent (n + 1)).den : ℝ)
    have hq2' : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq2
    have hqq' : q ≤ q' := Nat.cast_le.mpr (monotone_den_convergent σ n.le_succ)
    have hq0 : 0 < q := by linarith
    have hpow : q ^ ω n < q * (q + q') := by
      have hlow := (one_div_lt_abs_sub_convergent hσ n).trans hlt
      rw [rpow_neg hq0.le, ← one_div, one_div_lt_one_div (by positivity) (rpow_pos_of_pos hq0 _)]
        at hlow
      exact hlow
    have hlog2 : Real.log 2 < (ω n - 1 - B) * Real.log q := by
      have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlog_le : Real.log 2 ≤ Real.log q := Real.log_le_log zero_lt_two hq2'
      nlinarith
    exact (lt_log_div_log_of_rpow_lt hq2' hqq' hpow hlog2).le
  · intro hlog
    refine ⟨fun n ↦ Real.log ((σ.convergent (n + 1)).den : ℝ) /
      Real.log ((σ.convergent n).den : ℝ), hlog, ?_⟩
    filter_upwards [(tendsto_den_convergent hσ).eventually_ge_atTop 2] with n hq2
    set q : ℝ := ((σ.convergent n).den : ℝ)
    set q' : ℝ := ((σ.convergent (n + 1)).den : ℝ)
    have hq2' : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq2
    have hqq' : q ≤ q' := Nat.cast_le.mpr (monotone_den_convergent σ n.le_succ)
    have hq0 : 0 < q := by linarith
    have hq'0 : 0 < q' := by linarith
    have hlogq : Real.log q ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hqr : q ^ (Real.log q' / Real.log q) = q' := by
      rw [rpow_def_of_pos hq0, mul_div_cancel₀ _ hlogq, Real.exp_log hq'0]
    calc |σ - (σ.convergent n : ℝ)|
        ≤ 1 / (q * q') := abs_sub_convergent_le σ n
      _ < 1 / q' := one_div_lt_one_div_of_lt hq'0 (lt_mul_of_one_lt_left hq'0 (by linarith))
      _ = 1 / (q ^ (Real.log q' / Real.log q)) := by rw [hqr]
      _ = q ^ (-(Real.log q' / Real.log q)) := by
          rw [rpow_neg hq0.le, one_div]

/-- For a strong Liouville number `σ` and any exponent `L : ℕ`, eventually `2 ≤ q_n` and
`q_n ^ L < q_{n+1}`, where `q_n = (σ.convergent n).den`. -/
theorem IsStrongLiouville.eventually_den_convergent_pow_lt {σ : ℝ} (hσ : IsStrongLiouville σ)
    (L : ℕ) :
    ∀ᶠ n in atTop, 2 ≤ (σ.convergent n).den ∧
      (σ.convergent n).den ^ L < (σ.convergent (n + 1)).den := by
  obtain ⟨hirr, hlog⟩ := isStrongLiouville_iff_tendsto_log_den_convergent.mp hσ
  filter_upwards [(tendsto_den_convergent hirr).eventually_ge_atTop 2,
    hlog.eventually_gt_atTop (L : ℝ)] with n hq2 hL
  refine ⟨hq2, ?_⟩
  set q : ℝ := ((σ.convergent n).den : ℝ)
  set q' : ℝ := ((σ.convergent (n + 1)).den : ℝ)
  have hq2' : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq2
  have hq0 : 0 < q := by linarith
  have hqq' : q ≤ q' := Nat.cast_le.mpr (monotone_den_convergent σ n.le_succ)
  have hq'0 : 0 < q' := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  rw [lt_div_iff₀ hlogq] at hL
  have hexp : q ^ L < q' := by
    rw [← Real.exp_log (pow_pos hq0 L), Real.log_pow, ← Real.exp_log hq'0]
    exact Real.exp_lt_exp.mpr hL
  exact Nat.cast_lt.mp ((Nat.cast_pow _ L).trans_lt hexp)

/-- Sufficient denominator-growth criterion for strong Liouville numbers: if `σ` is irrational and
eventually `q_n ^ (n + 1) < q_{n+1}`, then `σ` is a strong Liouville number. -/
theorem isStrongLiouville_of_den_convergent_pow_lt {σ : ℝ} (hσ : Irrational σ)
    (hpow : ∀ᶠ n in atTop, (σ.convergent n).den ^ (n + 1) < (σ.convergent (n + 1)).den) :
    IsStrongLiouville σ := by
  refine isStrongLiouville_iff_tendsto_log_den_convergent.mpr ⟨hσ, ?_⟩
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  filter_upwards [(tendsto_den_convergent hσ).eventually_ge_atTop 2, hpow] with n hq2 hn
  set q : ℝ := ((σ.convergent n).den : ℝ)
  set q' : ℝ := ((σ.convergent (n + 1)).den : ℝ)
  have hq2' : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq2
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  have hn' : q ^ (n + 1) < q' := by simpa [q, q'] using (Nat.cast_lt (α := ℝ)).mpr hn
  have hlogs : ((n : ℝ) + 1) * Real.log q < Real.log q' := by
    simpa [Real.log_pow] using Real.log_lt_log (pow_pos hq0 _) hn'
  exact ((lt_div_iff₀ hlogq).mpr hlogs).le

/-! ### Petruska's product theorem -/

private lemma nat_pow_prod_bound {q q' s m : ℕ} (hq1 : 1 ≤ q) (hqK : q ^ (2 * m + 3) < q')
    (hsK : s ^ (2 * m + 3) < q') :
    s * (q * s) ^ (m + 1) < q * q' := by
  let u : ℕ := max q s
  have hqu : q ≤ u := le_max_left q s
  have hsu : s ≤ u := le_max_right q s
  have huK : u ^ (2 * m + 3) < q' := by
    rcases max_choice q s with h | h <;> simpa [u, h]
  have hstep : s * (q * s) ^ (m + 1) ≤ u ^ (2 * m + 3) := by
    calc s * (q * s) ^ (m + 1)
        ≤ u * (u * u) ^ (m + 1) := by gcongr
      _ = u ^ (2 * m + 3) := by ring
  exact (hstep.trans_lt huK).trans_le (Nat.le_mul_of_pos_left q' hq1)

/-- **Petruska's product theorem** (Petruska 1992): if `σ` is a strong Liouville number and `y` is
a Liouville number, then `σ * y` is either rational or a Liouville number. -/
theorem IsStrongLiouville.rat_or_liouville_mul {σ y : ℝ} (hσ : IsStrongLiouville σ)
    (hy : Liouville y) : (∃ q : ℚ, σ * y = q) ∨ Liouville (σ * y) := by
  classical
  by_cases hirr : Irrational (σ * y)
  · right
    intro M
    let m : ℕ := max M 1
    let K : ℕ := 2 * m + 3
    let N : ℕ := (K + 1) * (m + 1) + 2
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hσ.eventually_den_convergent_pow_lt K)
    let q : ℕ → ℕ := fun k ↦ (σ.convergent k).den
    let S₀ : ℕ := max (max 2 (q (n₀ + 1))) (⌈2 * (|y| + |σ| + 2)⌉₊ + 2)
    obtain ⟨s, hs₀, r, -, hyr⟩ :=
      ((eventually_ge_atTop S₀).and_frequently (hy.frequently_exists_num N)).exists
    have hs2 : 2 ≤ s := (le_max_left 2 _).trans ((le_max_left _ _).trans hs₀)
    have hqn₀_le_s : q (n₀ + 1) ≤ s := (le_max_right 2 _).trans ((le_max_left _ _).trans hs₀)
    have hs_real : 2 * (|y| + |σ| + 2) < (s : ℝ) := by
      have hceil : ⌈2 * (|y| + |σ| + 2)⌉₊ + 2 ≤ s := (le_max_right _ _).trans hs₀
      have h1 : 2 * (|y| + |σ| + 2) ≤ ⌈2 * (|y| + |σ| + 2)⌉₊ :=
        Nat.le_ceil _
      have h2 : (⌈2 * (|y| + |σ| + 2)⌉₊ : ℝ) + 2 ≤ s := by exact_mod_cast hceil
      linarith
    have hqn₀_le_sK : q (n₀ + 1) ≤ s ^ K :=
      hqn₀_le_s.trans (Nat.le_self_pow (by omega : K ≠ 0) s)
    have hex : ∃ k : ℕ, s ^ K < q k :=
      ((tendsto_den_convergent hσ.irrational).eventually_gt_atTop (s ^ K)).exists
    let k : ℕ := Nat.find hex
    have hk_gt : s ^ K < q k := Nat.find_spec hex
    have hk_ne_zero : k ≠ 0 := by
      intro hk0
      have hq0 : q 0 = 1 := by simp [q]
      have hsK1 : 1 ≤ s ^ K := one_le_pow₀ (by omega)
      rw [hk0, hq0] at hk_gt
      omega
    let n : ℕ := k - 1
    have hnk : n + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk_ne_zero)
    have hqn_le_sK : q n ≤ s ^ K := not_lt.mp (Nat.find_min hex (by omega : n < k))
    have hsK_lt_qn1 : s ^ K < q (n + 1) := by simpa [hnk] using hk_gt
    have hn₀_le_n : n₀ ≤ n := by
      by_contra hlt
      have hmono : q (n + 1) ≤ q (n₀ + 1) :=
        monotone_den_convergent σ (by omega : n + 1 ≤ n₀ + 1)
      omega
    obtain ⟨hqn2, hqnK_lt⟩ := hn₀ n hn₀_le_n
    let p_n : ℤ := (σ.convergent n).num
    let B_nat : ℕ := q n * s
    let A : ℤ := p_n * r
    let B : ℤ := B_nat
    have hB_gt1 : 1 < B := by
      have : 4 ≤ B_nat := Nat.mul_le_mul hqn2 hs2
      dsimp only [B]
      omega
    refine ⟨A, B, hB_gt1, hirr.ne_rational A B, ?_⟩
    have hq_pos : (0 : ℝ) < q n := by positivity
    have hs_pos : (0 : ℝ) < s := by positivity
    have hB_pos : (0 : ℝ) < B := by exact_mod_cast zero_lt_one.trans hB_gt1
    have hconv_cast : (σ.convergent n : ℝ) = (p_n : ℝ) / (q n : ℝ) := Rat.cast_def _
    have hAB_eq : (A : ℝ) / (B : ℝ) = (σ.convergent n : ℝ) * ((r : ℝ) / (s : ℝ)) := by
      rw [hconv_cast]
      simp only [A, B, B_nat, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      rw [div_mul_div_comm]
    have hsplit :
        σ * y - (A : ℝ) / (B : ℝ) =
          (σ - (σ.convergent n : ℝ)) * y + (σ.convergent n : ℝ) * (y - (r : ℝ) / s) := by
      rw [hAB_eq]
      ring
    -- Term 1 bound: `|(σ - p_n / q_n) * y| < 1 / (2 * B ^ (m + 1))`.
    have hprod_nat : s * B_nat ^ (m + 1) < q n * q (n + 1) :=
      nat_pow_prod_bound (le_trans (by decide : 1 ≤ 2) hqn2) hqnK_lt hsK_lt_qn1
    have hprod_real : (s : ℝ) * (B : ℝ) ^ (m + 1) < (q n : ℝ) * (q (n + 1) : ℝ) := by
      simpa [B] using (Nat.cast_lt (α := ℝ)).mpr hprod_nat
    have hy_lt : |y| < (s : ℝ) / 2 := by
      have hσ0 : 0 ≤ |σ| := abs_nonneg σ
      linarith
    have hterm1 : |(σ - (σ.convergent n : ℝ)) * y| < 1 / (2 * (B : ℝ) ^ (m + 1)) := by
      rw [abs_mul]
      have hconv_err : |σ - (σ.convergent n : ℝ)| ≤ 1 / ((s : ℝ) * (B : ℝ) ^ (m + 1)) :=
        (abs_sub_convergent_le σ n).trans
          (one_div_le_one_div_of_le (by positivity) hprod_real.le)
      calc |σ - (σ.convergent n : ℝ)| * |y|
          ≤ 1 / ((s : ℝ) * (B : ℝ) ^ (m + 1)) * |y| :=
            mul_le_mul_of_nonneg_right hconv_err (abs_nonneg y)
        _ < 1 / ((s : ℝ) * (B : ℝ) ^ (m + 1)) * ((s : ℝ) / 2) :=
            mul_lt_mul_of_pos_left hy_lt (by positivity)
        _ = 1 / (2 * (B : ℝ) ^ (m + 1)) := by field_simp
    -- Term 2 bound: `|(σ.convergent n) * (y - r / s)| < 1 / (2 * B ^ (m + 1))`.
    have hconv_abs : |(σ.convergent n : ℝ)| ≤ (s : ℝ) ^ 2 / 2 := by
      have herr1 : |σ - (σ.convergent n : ℝ)| ≤ 1 := by
        have h1 : (1 : ℝ) ≤ (q n : ℝ) * (q (n + 1) : ℝ) := by
          exact_mod_cast Nat.mul_pos (σ.convergent n).pos (σ.convergent (n + 1)).pos
        exact (abs_sub_convergent_le σ n).trans (div_le_one_of_le₀ h1 (by positivity))
      have hconv_le : |(σ.convergent n : ℝ)| ≤ |σ| + 1 := by
        have := abs_sub_le (σ.convergent n : ℝ) σ 0
        rw [sub_zero, sub_zero, abs_sub_comm] at this
        linarith
      have hy0 : 0 ≤ |y| := abs_nonneg y
      have hs_ge2 : (2 : ℝ) ≤ s := by exact_mod_cast hs2
      nlinarith
    have hsN_nat : s ^ 2 * B_nat ^ (m + 1) ≤ s ^ N := by
      have hB_le : B_nat ≤ s ^ (K + 1) := by
        calc B_nat = q n * s := rfl
          _ ≤ s ^ K * s := Nat.mul_le_mul_right s hqn_le_sK
          _ = s ^ (K + 1) := (pow_succ s K).symm
      calc s ^ 2 * B_nat ^ (m + 1)
          ≤ s ^ 2 * (s ^ (K + 1)) ^ (m + 1) := by gcongr
        _ = s ^ N := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
    have hsN_real : (s : ℝ) ^ 2 * (B : ℝ) ^ (m + 1) ≤ (s : ℝ) ^ N := by
      simpa [B] using (Nat.cast_le (α := ℝ)).mpr hsN_nat
    have hyr' : |y - (r : ℝ) / s| < 1 / ((s : ℝ) ^ 2 * (B : ℝ) ^ (m + 1)) :=
      hyr.trans_le (one_div_le_one_div_of_le (by positivity) hsN_real)
    have hterm2 :
        |(σ.convergent n : ℝ) * (y - (r : ℝ) / s)| < 1 / (2 * (B : ℝ) ^ (m + 1)) := by
      rw [abs_mul]
      calc |(σ.convergent n : ℝ)| * |y - (r : ℝ) / s|
          ≤ (s : ℝ) ^ 2 / 2 * |y - (r : ℝ) / s| :=
            mul_le_mul_of_nonneg_right hconv_abs (abs_nonneg _)
        _ < (s : ℝ) ^ 2 / 2 * (1 / ((s : ℝ) ^ 2 * (B : ℝ) ^ (m + 1))) :=
            mul_lt_mul_of_pos_left hyr' (by positivity)
        _ = 1 / (2 * (B : ℝ) ^ (m + 1)) := by field_simp
    -- Combine Term 1 and Term 2.
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB_gt1.le
    have hM_le : M ≤ m + 1 := le_trans (le_max_left M 1) (Nat.le_succ m)
    calc |σ * y - (A : ℝ) / B|
        ≤ |(σ - (σ.convergent n : ℝ)) * y| +
            |(σ.convergent n : ℝ) * (y - (r : ℝ) / s)| := by
              rw [hsplit]
              exact abs_add_le _ _
      _ < 1 / (2 * (B : ℝ) ^ (m + 1)) + 1 / (2 * (B : ℝ) ^ (m + 1)) :=
          add_lt_add hterm1 hterm2
      _ = 1 / (B : ℝ) ^ (m + 1) := by ring
      _ ≤ 1 / (B : ℝ) ^ M :=
          one_div_le_one_div_of_le (pow_pos hB_pos M) (pow_le_pow_right₀ hB1 hM_le)
  · left
    rw [Irrational, Set.mem_range, not_not] at hirr
    obtain ⟨q, hq⟩ := hirr
    exact ⟨q, hq.symm⟩

/-- Symmetric form of `Real.IsStrongLiouville.rat_or_liouville_mul` with the Liouville factor on
the left. -/
theorem IsStrongLiouville.rat_or_liouville_mul_left {σ y : ℝ} (hσ : IsStrongLiouville σ)
    (hy : Liouville y) : (∃ q : ℚ, y * σ = q) ∨ Liouville (y * σ) := by
  rw [mul_comm]
  exact hσ.rat_or_liouville_mul hy

end Real

/-! ### Maillet's theorem for rational polynomials and rational functions -/

section MailletHelper

private lemma real_poly_lipschitz_on_unit_ball (g : ℝ[X]) (ξ : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : ℝ, |x - ξ| ≤ 1 → |g.eval ξ - g.eval x| ≤ L * |ξ - x| := by
  have hroot : (g - Polynomial.C (g.eval ξ)).IsRoot ξ := by
    simp [Polynomial.IsRoot]
  obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hne : (Set.Icc (ξ - 1) (ξ + 1)).Nonempty := Set.nonempty_Icc.mpr (by linarith)
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuous_abs.comp h.continuous).continuousOn
  refine ⟨|h.eval x₀| + 1, by positivity, fun x hx ↦ ?_⟩
  have hx_mem : x ∈ Set.Icc (ξ - 1) (ξ + 1) := by
    rw [abs_le] at hx
    exact ⟨by linarith, by linarith⟩
  have hbound : |h.eval x| ≤ |h.eval x₀| := hx₀ hx_mem
  have heval : g.eval x - g.eval ξ = (x - ξ) * h.eval x := by
    have := congrArg (Polynomial.eval x) hh
    simpa [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      using this
  calc |g.eval ξ - g.eval x|
      = |h.eval x| * |ξ - x| := by
          rw [abs_sub_comm, heval, abs_mul, abs_sub_comm, mul_comm]
    _ ≤ (|h.eval x₀| + 1) * |ξ - x| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

private lemma liouville_aeval_div_of_not_const_mul {P S : ℚ[X]} (hS : S ≠ 0)
    (hPS : ∀ c : ℚ, P ≠ Polynomial.C c * S) {ξ : ℝ} (hξ : Liouville ξ) :
    Polynomial.aeval ξ S ≠ 0 ∧ Liouville (Polynomial.aeval ξ P / Polynomial.aeval ξ S) := by
  have htr : Transcendental ℚ ξ := Real.transcendental_rat_of_liouville hξ
  have hS_eval : Polynomial.aeval ξ S ≠ 0 := fun h0 ↦ htr ⟨S, hS, h0⟩
  refine ⟨hS_eval, ?_⟩
  set η : ℝ := Polynomial.aeval ξ P / Polynomial.aeval ξ S
  have hirr : Irrational η := by
    rintro ⟨c, hc⟩
    have hmul : Polynomial.aeval ξ P = (c : ℝ) * Polynomial.aeval ξ S := by
      have := hc.symm
      rwa [div_eq_iff hS_eval] at this
    have hroot : Polynomial.aeval ξ (P - Polynomial.C c * S) = 0 := by
      simp [map_sub, map_mul, hmul]
    have hsub : P - Polynomial.C c * S = 0 := by
      by_contra hne
      exact htr ⟨P - Polynomial.C c * S, hne, hroot⟩
    exact hPS c (sub_eq_zero.mp hsub)
  obtain ⟨D₁, Q₁, hD₁, hmap₁, _⟩ := Real.clear_rat_poly_denoms P
  obtain ⟨D₂, Q₂, hD₂, hmap₂, _⟩ := Real.clear_rat_poly_denoms S
  let pR : ℝ[X] := Q₁.map (algebraMap ℤ ℝ)
  let qR : ℝ[X] := Q₂.map (algebraMap ℤ ℝ)
  have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℝ :=
    RingHom.ext fun n ↦ by simp
  have hpR_eval : ∀ x : ℝ, pR.eval x = (D₁ : ℝ) * Polynomial.aeval x P := by
    intro x
    rw [eval_map_algebraMap, Polynomial.aeval_eq_aeval_map hcomp, ← hmap₁, map_smul,
      Rat.smul_def, Rat.cast_natCast]
  have hqR_eval : ∀ x : ℝ, qR.eval x = (D₂ : ℝ) * Polynomial.aeval x S := by
    intro x
    rw [eval_map_algebraMap, Polynomial.aeval_eq_aeval_map hcomp, ← hmap₂, map_smul,
      Rat.smul_def, Rat.cast_natCast]
  have hD₁_pos : (0 : ℝ) < D₁ := by exact_mod_cast hD₁
  have hD₂_pos : (0 : ℝ) < D₂ := by exact_mod_cast hD₂
  have hqξ_ne : qR.eval ξ ≠ 0 := by
    rw [hqR_eval]
    exact mul_ne_zero hD₂_pos.ne' hS_eval
  set c₀ : ℝ := |qR.eval ξ|
  have hc₀_pos : 0 < c₀ := abs_pos.mpr hqξ_ne
  obtain ⟨L₁, hL₁_pos, hL₁⟩ := real_poly_lipschitz_on_unit_ball pR ξ
  obtain ⟨L₂, hL₂_pos, hL₂⟩ := real_poly_lipschitz_on_unit_ball qR ξ
  let δ : ℝ := min 1 (c₀ / (2 * L₂))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hq_bounds : ∀ x : ℝ, |x - ξ| ≤ δ → c₀ / 2 ≤ |qR.eval x| ∧ |qR.eval x| ≤ 2 * c₀ := by
    intro x hx
    have hdiff : |qR.eval ξ - qR.eval x| ≤ c₀ / 2 := by
      have hx1 : |x - ξ| ≤ 1 := hx.trans hδ_le1
      have hxδ : |ξ - x| ≤ c₀ / (2 * L₂) := by
        rw [abs_sub_comm]
        exact hx.trans (min_le_right _ _)
      calc |qR.eval ξ - qR.eval x|
          ≤ L₂ * |ξ - x| := hL₂ x hx1
        _ ≤ L₂ * (c₀ / (2 * L₂)) := mul_le_mul_of_nonneg_left hxδ hL₂_pos.le
        _ = c₀ / 2 := by field_simp
    have htri₁ : |qR.eval ξ| - |qR.eval x| ≤ |qR.eval ξ - qR.eval x| :=
      abs_sub_abs_le_abs_sub _ _
    have htri₂ : |qR.eval x| - |qR.eval ξ| ≤ |qR.eval ξ - qR.eval x| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    exact ⟨by linarith, by linarith⟩
  let d : ℕ := max (max Q₁.natDegree Q₂.natDegree) 1
  have hd_pos : 1 ≤ d := le_max_right _ _
  have hd₁ : Q₁.natDegree ≤ d := (le_max_left _ _).trans (le_max_left _ _)
  have hd₂ : Q₂.natDegree ≤ d := (le_max_right _ _).trans (le_max_left _ _)
  let C₁ : ℝ := (D₁ : ℝ) * (2 * c₀) + 1
  have hC₁_gt1 : 1 < C₁ := by
    have : 0 < (D₁ : ℝ) * (2 * c₀) := by positivity
    linarith
  let C₂ : ℝ := (D₂ : ℝ) * (L₁ * c₀ + |pR.eval ξ| * L₂) / ((D₁ : ℝ) * (c₀ * (c₀ / 2))) + 1
  have hC₂_pos : 0 < C₂ := by positivity
  intro M
  let N : ℕ := d * M + 1
  have hsmall : ∀ᶠ b : ℕ in atTop,
      2 ≤ b ∧ (1 / δ ≤ (b : ℝ)) ∧ (2 / c₀ < (b : ℝ)) ∧ (C₂ * C₁ ^ M < (b : ℝ)) :=
    (eventually_ge_atTop 2).and
      (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / δ)).and
        (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 / c₀)).and
          ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (C₂ * C₁ ^ M))))
  obtain ⟨b, ⟨hb2, hbδ, hbc₀, hbC⟩, a, -, hξab⟩ :=
    (hsmall.and_frequently (hξ.frequently_exists_num N)).exists
  have hb_pos : (0 : ℝ) < b := by positivity
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  set x : ℝ := (a : ℝ) / b
  have hx_dist : |x - ξ| ≤ δ := by
    rw [abs_sub_comm]
    have hN1 : 1 ≤ N := by omega
    calc |ξ - x|
        ≤ 1 / (b : ℝ) ^ N := hξab.le
      _ ≤ 1 / (b : ℝ) :=
          one_div_le_one_div_of_le hb_pos
            ((pow_one (b : ℝ)).symm.trans_le (pow_le_pow_right₀ hb1 hN1))
      _ ≤ 1 / (1 / δ) := one_div_le_one_div_of_le (by positivity) hbδ
      _ = δ := one_div_one_div δ
  obtain ⟨hqx_low, hqx_up⟩ := hq_bounds x hx_dist
  have hbi : (1 / (b : ℝ)) * algebraMap ℤ ℝ (b : ℤ) = 1 := by
    simp [hb_pos.ne']
  obtain ⟨E₁, bi₁, hbu₁, hE₁⟩ :=
    denomsClearable_of_natDegree_le d a hbi Q₁ hd₁
  obtain ⟨E₂, bi₂, hbu₂, hE₂⟩ :=
    denomsClearable_of_natDegree_le d a hbi Q₂ hd₂
  have hbi₁_eq : bi₁ = 1 / (b : ℝ) := eq_one_div_of_mul_eq_one_left (by simpa using hbu₁)
  have hbi₂_eq : bi₂ = 1 / (b : ℝ) := eq_one_div_of_mul_eq_one_left (by simpa using hbu₂)
  have hE₁_eq : (E₁ : ℝ) = (b : ℝ) ^ d * pR.eval x := by
    simpa [pR, x, div_eq_mul_inv, hbi₁_eq] using hE₁
  have hE₂_eq : (E₂ : ℝ) = (b : ℝ) ^ d * qR.eval x := by
    simpa [qR, x, div_eq_mul_inv, hbi₂_eq] using hE₂
  let U : ℤ := (D₂ : ℤ) * E₁
  let V : ℤ := (D₁ : ℤ) * E₂
  have hV_abs : |(V : ℝ)| = (D₁ : ℝ) * (b : ℝ) ^ d * |qR.eval x| := by
    simp only [V, Int.cast_mul, Int.cast_natCast, hE₂_eq, abs_mul]
    rw [abs_of_pos hD₁_pos, abs_of_pos (pow_pos hb_pos d), mul_assoc]
  have hV_gt1 : (1 : ℝ) < |(V : ℝ)| := by
    have hbd_ge : (b : ℝ) ≤ (b : ℝ) ^ d := by
      simpa using pow_le_pow_right₀ hb1 hd_pos
    have h1 : 1 < (c₀ / 2) * (b : ℝ) := by
      rw [div_lt_iff₀ hc₀_pos] at hbc₀
      linarith
    have hD1 : (1 : ℝ) ≤ D₁ := by exact_mod_cast hD₁
    calc (1 : ℝ) < (c₀ / 2) * (b : ℝ) := h1
      _ ≤ 1 * (b : ℝ) ^ d * (c₀ / 2) := by nlinarith
      _ ≤ (D₁ : ℝ) * (b : ℝ) ^ d * |qR.eval x| := by gcongr
      _ = |(V : ℝ)| := hV_abs.symm
  have hV_up : |(V : ℝ)| ≤ C₁ * (b : ℝ) ^ d := by
    rw [hV_abs]
    have : (D₁ : ℝ) * (b : ℝ) ^ d * |qR.eval x| ≤ (D₁ : ℝ) * (b : ℝ) ^ d * (2 * c₀) := by
      gcongr
    have hbd_pos : 0 < (b : ℝ) ^ d := pow_pos hb_pos d
    simp only [C₁]
    nlinarith
  let A : ℤ := if 0 ≤ V then U else -U
  let B : ℤ := |V|
  have hB_cast : (B : ℝ) = |(V : ℝ)| := by simp [B]
  have hB_gt1_int : 1 < B := by
    have : ((1 : ℤ) : ℝ) < (B : ℝ) := by simpa [hB_cast] using hV_gt1
    exact Int.cast_lt.mp this
  have hV_ne : (V : ℝ) ≠ 0 := abs_pos.mp (zero_lt_one.trans hV_gt1)
  have hAB_div : (A : ℝ) / (B : ℝ) = (U : ℝ) / (V : ℝ) := by
    rcases le_or_gt 0 V with hV0 | hV0
    · simp [A, B, hV0, abs_of_nonneg hV0]
    · have hV0' : (V : ℝ) < 0 := by exact_mod_cast hV0
      simp [A, B, not_le.mpr hV0, abs_of_neg hV0']
  have hqx_ne : qR.eval x ≠ 0 := abs_pos.mp (by linarith)
  have hSx_ne : Polynomial.aeval x S ≠ 0 := by
    intro h0
    apply hqx_ne
    rw [hqR_eval, h0, mul_zero]
  have hUV_eq :
      (U : ℝ) / (V : ℝ) = ((D₂ : ℝ) * pR.eval x) / ((D₁ : ℝ) * qR.eval x) := by
    have hbd_ne : (b : ℝ) ^ d ≠ 0 := (pow_pos hb_pos d).ne'
    simp only [U, V, Int.cast_mul, Int.cast_natCast, hE₁_eq, hE₂_eq]
    field_simp
  have hη_eq : η = ((D₂ : ℝ) * pR.eval ξ) / ((D₁ : ℝ) * qR.eval ξ) := by
    simp only [η, hpR_eval, hqR_eval]
    field_simp
  have hdiff_lip : |η - (A : ℝ) / B| ≤ C₂ * |ξ - x| := by
    rw [hAB_div, hUV_eq, hη_eq]
    have hden_ξ : (D₁ : ℝ) * qR.eval ξ ≠ 0 := mul_ne_zero hD₁_pos.ne' hqξ_ne
    have hden_x : (D₁ : ℝ) * qR.eval x ≠ 0 := mul_ne_zero hD₁_pos.ne' hqx_ne
    have hquot :
        ((D₂ : ℝ) * pR.eval ξ) / ((D₁ : ℝ) * qR.eval ξ) -
          ((D₂ : ℝ) * pR.eval x) / ((D₁ : ℝ) * qR.eval x) =
          ((D₂ : ℝ) * ((pR.eval ξ - pR.eval x) * qR.eval ξ +
            pR.eval ξ * (qR.eval x - qR.eval ξ))) /
            ((D₁ : ℝ) * (qR.eval ξ * qR.eval x)) := by
      field_simp
      ring
    rw [hquot, abs_div, abs_mul, abs_of_pos hD₂_pos, abs_mul, abs_of_pos hD₁_pos, abs_mul]
    have hx1 : |x - ξ| ≤ 1 := hx_dist.trans hδ_le1
    have hnum_le :
        |(pR.eval ξ - pR.eval x) * qR.eval ξ + pR.eval ξ * (qR.eval x - qR.eval ξ)| ≤
          (L₁ * c₀ + |pR.eval ξ| * L₂) * |ξ - x| := by
      calc |(pR.eval ξ - pR.eval x) * qR.eval ξ + pR.eval ξ * (qR.eval x - qR.eval ξ)|
          ≤ |pR.eval ξ - pR.eval x| * c₀ + |pR.eval ξ| * |qR.eval ξ - qR.eval x| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_sub_comm (qR.eval x) (qR.eval ξ)]
        _ ≤ (L₁ * |ξ - x|) * c₀ + |pR.eval ξ| * (L₂ * |ξ - x|) := by
            gcongr
            · exact hL₁ x hx1
            · exact hL₂ x hx1
        _ = (L₁ * c₀ + |pR.eval ξ| * L₂) * |ξ - x| := by ring
    have hden_ge : (D₁ : ℝ) * (c₀ * (c₀ / 2)) ≤ (D₁ : ℝ) * (c₀ * |qR.eval x|) := by gcongr
    calc (D₂ : ℝ) * |(pR.eval ξ - pR.eval x) * qR.eval ξ + pR.eval ξ * (qR.eval x - qR.eval ξ)| /
            ((D₁ : ℝ) * (c₀ * |qR.eval x|))
        ≤ (D₂ : ℝ) * ((L₁ * c₀ + |pR.eval ξ| * L₂) * |ξ - x|) /
            ((D₁ : ℝ) * (c₀ * (c₀ / 2))) := by
              gcongr
      _ = ((D₂ : ℝ) * (L₁ * c₀ + |pR.eval ξ| * L₂) / ((D₁ : ℝ) * (c₀ * (c₀ / 2)))) *
            |ξ - x| := by ring
      _ ≤ C₂ * |ξ - x| := by
            simp only [C₂]
            exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  refine ⟨A, B, hB_gt1_int, hirr.ne_rational A B, ?_⟩
  have hB_pos : (0 : ℝ) < B := by linarith [hB_cast, hV_gt1]
  have hBM_le : (B : ℝ) ^ M ≤ C₁ ^ M * (b : ℝ) ^ (d * M) := by
    calc (B : ℝ) ^ M = |(V : ℝ)| ^ M := by rw [hB_cast]
      _ ≤ (C₁ * (b : ℝ) ^ d) ^ M := pow_le_pow_left₀ (abs_nonneg _) hV_up M
      _ = C₁ ^ M * (b : ℝ) ^ (d * M) := by rw [mul_pow, ← pow_mul]
  have hC₁M_pos : 0 < C₁ ^ M := pow_pos (zero_lt_one.trans hC₁_gt1) M
  have hstep : C₂ / (b : ℝ) ^ N < 1 / (C₁ ^ M * (b : ℝ) ^ (d * M)) := by
    have hpowN : (b : ℝ) ^ N = (b : ℝ) * (b : ℝ) ^ (d * M) := by
      simp only [N]
      rw [pow_add, pow_one, mul_comm]
    rw [hpowN, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    calc C₂ * (C₁ ^ M * (b : ℝ) ^ (d * M))
        = (C₂ * C₁ ^ M) * (b : ℝ) ^ (d * M) := by ring
      _ < (b : ℝ) * (b : ℝ) ^ (d * M) := by gcongr
  calc |η - (A : ℝ) / B|
      ≤ C₂ * |ξ - x| := hdiff_lip
    _ < C₂ * (1 / (b : ℝ) ^ N) := mul_lt_mul_of_pos_left hξab hC₂_pos
    _ = C₂ / (b : ℝ) ^ N := mul_one_div _ _
    _ < 1 / (C₁ ^ M * (b : ℝ) ^ (d * M)) := hstep
    _ ≤ 1 / (B : ℝ) ^ M := one_div_le_one_div_of_le (pow_pos hB_pos M) hBM_le

end MailletHelper

namespace Polynomial

/-- **Maillet's theorem for polynomials** (Maillet 1906): if `P ∈ ℚ[X]` has positive degree and
`ξ` is a Liouville number, then `P(ξ)` is a Liouville number. -/
theorem liouville_aeval {P : ℚ[X]} (hP : 0 < P.natDegree) {ξ : ℝ} (hξ : Liouville ξ) :
    Liouville (Polynomial.aeval ξ P) := by
  have hnc : ∀ c : ℚ, P ≠ Polynomial.C c * 1 := by
    intro c hc
    have hdeg := congrArg Polynomial.natDegree hc
    simp only [mul_one, natDegree_C] at hdeg
    omega
  simpa using (liouville_aeval_div_of_not_const_mul one_ne_zero hnc hξ).2

/-- Sharpness of `Polynomial.liouville_aeval`: constant polynomials over `ℚ` never take Liouville
values at any real point `ξ`. -/
theorem not_liouville_aeval_C (c : ℚ) (ξ : ℝ) :
    ¬ Liouville (Polynomial.aeval ξ (Polynomial.C c)) := by
  intro h
  have hirr : Irrational (c : ℝ) := by simpa using h.irrational
  exact c.not_irrational hirr

end Polynomial

namespace Liouville

/-- Positive integer powers of a Liouville number are Liouville numbers. -/
theorem pow {ξ : ℝ} (hξ : Liouville ξ) {m : ℕ} (hm : 1 ≤ m) : Liouville (ξ ^ m) := by
  have hdeg : 0 < ((Polynomial.X : ℚ[X]) ^ m).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    omega
  simpa using Polynomial.liouville_aeval hdeg hξ

end Liouville

namespace RatFunc

/-- **Maillet's theorem for rational functions** (Maillet 1906): if `R ∈ RatFunc ℚ` is not in the
image of `ℚ` (nonconstant) and `ξ` is a Liouville number, then `R.denom(ξ) ≠ 0` and
`R.num(ξ) / R.denom(ξ)` is a Liouville number. -/
theorem liouville_eval {R : RatFunc ℚ} (hR : ∀ c : ℚ, R ≠ algebraMap ℚ (RatFunc ℚ) c)
    {ξ : ℝ} (hξ : Liouville ξ) :
    Polynomial.aeval ξ R.denom ≠ 0 ∧
      Liouville (Polynomial.aeval ξ R.num / Polynomial.aeval ξ R.denom) := by
  refine liouville_aeval_div_of_not_const_mul (RatFunc.denom_ne_zero R) (fun c hc ↦ hR c ?_) hξ
  have hden_ne : algebraMap ℚ[X] (RatFunc ℚ) R.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr (RatFunc.denom_ne_zero R)
  calc R = algebraMap ℚ[X] (RatFunc ℚ) R.num / algebraMap ℚ[X] (RatFunc ℚ) R.denom :=
          (RatFunc.num_div_denom R).symm
    _ = (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C c) *
          algebraMap ℚ[X] (RatFunc ℚ) R.denom) /
          algebraMap ℚ[X] (RatFunc ℚ) R.denom := by rw [hc, map_mul]
    _ = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C c) := mul_div_cancel_right₀ _ hden_ne
    _ = algebraMap ℚ (RatFunc ℚ) c :=
          (IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ) c).symm

/-- Sharpness of `RatFunc.liouville_eval`: constant rational functions
`algebraMap ℚ (RatFunc ℚ) c` never evaluate to Liouville numbers. -/
theorem not_liouville_eval_algebraMap (c : ℚ) (ξ : ℝ) :
    ¬ Liouville (Polynomial.aeval ξ (algebraMap ℚ (RatFunc ℚ) c).num /
        Polynomial.aeval ξ (algebraMap ℚ (RatFunc ℚ) c).denom) := by
  rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ) c, RatFunc.num_algebraMap,
    RatFunc.denom_algebraMap]
  simpa using Polynomial.not_liouville_aeval_C c ξ

end RatFunc

/-! ### Explicit rapid continued-fraction witness for `Real.IsStrongLiouville` -/

namespace Real

private def rapidContFractState : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let p := rapidContFractState n
    (p.2, max (p.2 ^ (n + 2)) 2 * p.2 + p.1)

/-- Denominator continuant sequence `B_n` of the rapid simple continued fraction
`[1; a_1, a_2, ...]` with `a_{n+1} = max (B_n ^ (n + 2)) 2` (so `a_1 = 2` and
`a_{n+1} = B_n ^ (n + 2)` for all `n ≥ 1`). -/
def rapidContFractDen (n : ℕ) : ℕ :=
  (rapidContFractState n).2

private def rapidPartQuot : ℕ → ℕ
  | 0 => 1
  | n + 1 => max (rapidContFractDen n ^ (n + 2)) 2

private lemma rapidContFractDen_pos (n : ℕ) : 1 ≤ rapidContFractDen n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [rapidContFractDen, rapidContFractState]
    have h2 : 2 ≤ max ((rapidContFractState n).2 ^ (n + 2)) 2 := le_max_right _ _
    have hprod : 2 ≤ max ((rapidContFractState n).2 ^ (n + 2)) 2 * (rapidContFractState n).2 :=
      (by omega : 2 ≤ 2 * 1).trans (Nat.mul_le_mul h2 ih)
    omega

private lemma two_le_rapidPartQuot_succ (n : ℕ) : 2 ≤ rapidPartQuot (n + 1) :=
  le_max_right _ _

private lemma rapidContFractDen_pow_lt_succ (n : ℕ) :
    rapidContFractDen n ^ (n + 2) < rapidContFractDen (n + 1) := by
  cases n with
  | zero => decide
  | succ m =>
    have hprev : 1 ≤ rapidContFractDen m := rapidContFractDen_pos m
    have hcur : 1 ≤ rapidContFractDen (m + 1) := rapidContFractDen_pos (m + 1)
    have hle : rapidContFractDen (m + 1) ^ (m + 1 + 2) ≤
        max (rapidContFractDen (m + 1) ^ (m + 1 + 2)) 2 * rapidContFractDen (m + 1) := by
      calc rapidContFractDen (m + 1) ^ (m + 1 + 2)
          ≤ max (rapidContFractDen (m + 1) ^ (m + 1 + 2)) 2 * 1 := by simp
        _ ≤ max (rapidContFractDen (m + 1) ^ (m + 1 + 2)) 2 * rapidContFractDen (m + 1) :=
            Nat.mul_le_mul_left _ hcur
    have hrec : rapidContFractDen (m + 1 + 1) =
        max (rapidContFractDen (m + 1) ^ (m + 1 + 2)) 2 * rapidContFractDen (m + 1) +
          rapidContFractDen m := by rfl
    omega

private noncomputable def rapidTrunc : ℕ → ℕ → ℝ
  | 0, k => rapidPartQuot k
  | m + 1, k => rapidPartQuot k + (rapidTrunc m (k + 1))⁻¹

private lemma rapidTrunc_bounds (m k : ℕ) :
    (rapidPartQuot k : ℝ) ≤ rapidTrunc m k ∧
      rapidTrunc m k ≤ (rapidPartQuot k : ℝ) + 1 / 2 := by
  induction m generalizing k with
  | zero =>
    simp only [rapidTrunc]
    exact ⟨le_rfl, by linarith⟩
  | succ m ih =>
    simp only [rapidTrunc]
    have h2 : (2 : ℝ) ≤ rapidTrunc m (k + 1) := by
      have hk : (2 : ℝ) ≤ rapidPartQuot (k + 1) := by
        exact_mod_cast two_le_rapidPartQuot_succ k
      exact hk.trans (ih (k + 1)).1
    have hinv_nonneg : 0 ≤ (rapidTrunc m (k + 1))⁻¹ := by positivity
    have hinv_le : (rapidTrunc m (k + 1))⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ zero_lt_two h2
    exact ⟨by linarith, by linarith⟩

private lemma rapidTrunc_succ_ge_two (m k : ℕ) : (2 : ℝ) ≤ rapidTrunc m (k + 1) := by
  have hk : (2 : ℝ) ≤ rapidPartQuot (k + 1) := by exact_mod_cast two_le_rapidPartQuot_succ k
  exact hk.trans (rapidTrunc_bounds m (k + 1)).1

private lemma abs_rapidTrunc_sub_le :
    ∀ N k m n : ℕ, N ≤ m → N ≤ n →
      |rapidTrunc m k - rapidTrunc n k| ≤ (1 / 4 : ℝ) ^ N
  | 0, k, m, n, _, _ => by
    obtain ⟨hm1, hm2⟩ := rapidTrunc_bounds m k
    obtain ⟨hn1, hn2⟩ := rapidTrunc_bounds n k
    rw [pow_zero, abs_le]
    exact ⟨by linarith, by linarith⟩
  | N + 1, k, m, n, hm, hn => by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [rapidTrunc, add_sub_add_left_eq_sub]
    set x := rapidTrunc m' (k + 1)
    set y := rapidTrunc n' (k + 1)
    have hx : 2 ≤ x := rapidTrunc_succ_ge_two m' k
    have hy : 2 ≤ y := rapidTrunc_succ_ge_two n' k
    have hxy : 4 ≤ x * y := by nlinarith
    have ih := abs_rapidTrunc_sub_le N (k + 1) m' n' (by omega) (by omega)
    rw [inv_sub_inv (by positivity) (by positivity), abs_div, abs_sub_comm,
      abs_of_pos (by positivity : 0 < x * y)]
    calc |x - y| / (x * y)
        ≤ |x - y| / 4 := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hxy
      _ ≤ (1 / 4 : ℝ) ^ N / 4 := by gcongr
      _ = (1 / 4 : ℝ) ^ (N + 1) := by rw [pow_succ]; ring

private noncomputable def rapidTail (k : ℕ) : ℝ :=
  limUnder atTop (fun m ↦ rapidTrunc m k)

private lemma tendsto_rapidTrunc (k : ℕ) :
    Tendsto (fun m ↦ rapidTrunc m k) atTop (𝓝 (rapidTail k)) := by
  have hcauchy : CauchySeq (fun m ↦ rapidTrunc m k) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have ht : Tendsto (fun N : ℕ ↦ (1 / 4 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact (abs_rapidTrunc_sub_le N k m n hm hn).trans_lt (hN N le_rfl)
  exact hcauchy.tendsto_limUnder

private lemma rapidTail_bounds (k : ℕ) :
    (rapidPartQuot k : ℝ) ≤ rapidTail k ∧ rapidTail k ≤ (rapidPartQuot k : ℝ) + 1 / 2 :=
  ⟨ge_of_tendsto' (tendsto_rapidTrunc k) fun m ↦ (rapidTrunc_bounds m k).1,
    le_of_tendsto' (tendsto_rapidTrunc k) fun m ↦ (rapidTrunc_bounds m k).2⟩

private lemma rapidTail_succ_ge_two (k : ℕ) : (2 : ℝ) ≤ rapidTail (k + 1) := by
  have hk : (2 : ℝ) ≤ rapidPartQuot (k + 1) := by exact_mod_cast two_le_rapidPartQuot_succ k
  exact hk.trans (rapidTail_bounds (k + 1)).1

private lemma rapidTail_eq (k : ℕ) :
    rapidTail k = (rapidPartQuot k : ℝ) + (rapidTail (k + 1))⁻¹ := by
  have hne : rapidTail (k + 1) ≠ 0 := by linarith [rapidTail_succ_ge_two k]
  have h1 : Tendsto (fun m ↦ rapidTrunc (m + 1) k) atTop (𝓝 (rapidTail k)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_rapidTrunc k)
  have h2 : Tendsto (fun m ↦ (rapidPartQuot k : ℝ) + (rapidTrunc m (k + 1))⁻¹) atTop
      (𝓝 ((rapidPartQuot k : ℝ) + (rapidTail (k + 1))⁻¹)) :=
    tendsto_const_nhds.add ((tendsto_rapidTrunc (k + 1)).inv₀ hne)
  exact tendsto_nhds_unique h1 h2

private lemma floor_rapidTail (k : ℕ) : ⌊rapidTail k⌋ = (rapidPartQuot k : ℤ) := by
  have h2 := rapidTail_succ_ge_two k
  have hinv_pos : 0 < (rapidTail (k + 1))⁻¹ := by positivity
  have hinv_le : (rapidTail (k + 1))⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ zero_lt_two h2
  rw [Int.floor_eq_iff, Int.cast_natCast, rapidTail_eq k]
  exact ⟨by linarith, by linarith⟩

private lemma fract_rapidTail (k : ℕ) :
    Int.fract (rapidTail k) = (rapidTail (k + 1))⁻¹ := by
  rw [Int.fract, floor_rapidTail k, Int.cast_natCast, rapidTail_eq k, add_sub_cancel_left]

/-- Explicit real number in `(1, 2)` whose simple continued fraction `[1; a_1, a_2, ...]` has
partial quotients `a_1 = 2` and `a_{n+1} = q_n ^ (n + 2)` for all `n ≥ 1`, furnishing a concrete
witness for `Real.IsStrongLiouville`. -/
noncomputable def rapidStrongLiouville : ℝ :=
  rapidTail 0

private lemma stream_rapidStrongLiouville (n : ℕ) :
    GenContFract.IntFractPair.stream rapidStrongLiouville n =
      some (GenContFract.IntFractPair.of (rapidTail n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hfr : (GenContFract.IntFractPair.of (rapidTail n)).fr = (rapidTail (n + 1))⁻¹ := by
      simp [GenContFract.IntFractPair.of, fract_rapidTail]
    have hne : (GenContFract.IntFractPair.of (rapidTail n)).fr ≠ 0 := by
      rw [hfr]
      exact inv_ne_zero (by linarith [rapidTail_succ_ge_two n])
    rw [GenContFract.IntFractPair.stream_succ_of_some ih hne, hfr, inv_inv]

private lemma s_get_rapidStrongLiouville (n : ℕ) :
    (GenContFract.of rapidStrongLiouville).s.get? n =
      some ⟨1, (rapidPartQuot (n + 1) : ℝ)⟩ := by
  have h := GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream
    (stream_rapidStrongLiouville (n + 1))
  simpa [GenContFract.IntFractPair.of, floor_rapidTail] using h

private lemma irrational_rapidStrongLiouville : Irrational rapidStrongLiouville := by
  rintro ⟨q, hq⟩
  obtain ⟨n, hterm⟩ := (GenContFract.terminates_iff_rat rapidStrongLiouville).mpr ⟨q, hq.symm⟩
  rw [← GenContFract.terminatedAt_iff_s_terminatedAt,
    GenContFract.of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none,
    stream_rapidStrongLiouville (n + 1)] at hterm
  nomatch hterm

private lemma contsAux_b_rapidStrongLiouville (n : ℕ) :
    ((GenContFract.of rapidStrongLiouville).contsAux n).b = (rapidContFractState n).1 ∧
      ((GenContFract.of rapidStrongLiouville).contsAux (n + 1)).b =
        (rapidContFractState n).2 := by
  induction n with
  | zero =>
    simp [GenContFract.zeroth_contAux_eq_one_zero, GenContFract.first_contAux_eq_h_one,
      rapidContFractState]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [GenContFract.contsAux_recurrence (s_get_rapidStrongLiouville n) rfl rfl]
    simp only [ih.1, ih.2, one_mul, rapidContFractState, rapidPartQuot, rapidContFractDen]
    push_cast
    ring

/-- The denominator of the `n`-th convergent of `Real.rapidStrongLiouville` equals
`Real.rapidContFractDen n`. -/
theorem den_convergent_rapidStrongLiouville (n : ℕ) :
    (rapidStrongLiouville.convergent n).den = rapidContFractDen n := by
  have h : ((rapidStrongLiouville.convergent n).den : ℝ) = rapidContFractDen n := by
    rw [den_convergent, GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux,
      (contsAux_b_rapidStrongLiouville n).2, rapidContFractDen]
  exact_mod_cast h

/-- The explicit continued-fraction number `Real.rapidStrongLiouville` is a strong Liouville
number. -/
theorem isStrongLiouville_rapidStrongLiouville : IsStrongLiouville rapidStrongLiouville := by
  refine isStrongLiouville_of_den_convergent_pow_lt irrational_rapidStrongLiouville ?_
  refine Filter.Eventually.of_forall fun n ↦ ?_
  rw [den_convergent_rapidStrongLiouville, den_convergent_rapidStrongLiouville]
  exact (Nat.pow_le_pow_right (rapidContFractDen_pos n) (Nat.le_succ (n + 1))).trans_lt
    (rapidContFractDen_pow_lt_succ n)

/-- Strong Liouville numbers exist. -/
theorem exists_isStrongLiouville : ∃ σ : ℝ, IsStrongLiouville σ :=
  ⟨rapidStrongLiouville, isStrongLiouville_rapidStrongLiouville⟩

end Real
