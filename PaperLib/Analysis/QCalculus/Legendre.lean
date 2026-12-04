module

public import PaperLib.Analysis.QCalculus.Basic

/-!
# Big and Little $q$-Legendre Polynomials

Layer 3 development of the big $q$-Legendre polynomials $p_n(x; -1; q)$ and the little
$q$-Legendre polynomials $p_n(x \mid q)$ over an arbitrary (nontrivially) normed field `𝕜`, built
directly on `QCalculus.phi32`, `QCalculus.phi21`, `QCalculus.qDeriv`, `QCalculus.qDerivInv`,
`QCalculus.IsQDiffSolutionI`, `TauCeti.qPochhammer`, and `QAnalogue.qInt`:

1. **Auxiliary $q$-calculus identities**: nonvanishing of $(-q; q)_n$ for $\lVert q \rVert < 1$,
   inverse-base $q$-integer scaling $q^k [k + 1]_{q^{-1}} = [k + 1]_q$, backward $q$-derivative of
   the finite $q$-Pochhammer symbol $D_{q^{-1}}(t \mapsto (t; q)_{k+1})(x) = -[k + 1]_q (x; q)_k$,
   and the three-point shift expansion of $q^{-1} D_{q^{-1}} D_q f(x)$.
2. **Big $q$-Legendre polynomials**: `bigQLegendre`, finite polynomial expansion, base cases
   $n = 0, 1$ and $x = 1$, the parameter-shifted backward $q$-derivative identity
   $$D_{q^{-1}} p_n(x; -1; q)
     = \frac{q^{1-n} [n]_q [n+1]_q}{1 + q} \, {}_3\phi_2(q^{-(n-1)}, q^{n+2}, x; q^2, -q^2; q, q)$$
   for $n \ge 1$, and the second-order Type I $q$-difference equation (with `IsQDiffSolutionI`
   witnesses).
3. **Little $q$-Legendre polynomials**: `littleQLegendre`, finite polynomial expansion, base cases
   $n = 0, 1$ and $x = 0$, the parameter-shifted backward $q$-derivative identity
   $$D_{q^{-1}} p_n(x \mid q)
     = -q^{1-n} [n]_q [n+1]_q \, {}_2\phi_1(q^{-(n-1)}, q^{n+2}; q^2; q, x)$$
   for $n \ge 1$, and the second-order Type I $q$-difference equation (with `IsQDiffSolutionI`
   witnesses).

## Main declarations

* `QCalculus.pow_mul_qInt_inv`, `QCalculus.qDerivInv_qPochhammer_succ`,
  `QCalculus.inv_mul_qDerivInv_qDeriv_eq`.
* `QCalculus.bigQLegendre`, `QCalculus.bigQLegendre_def`, `QCalculus.bigQLegendre_eq_sum_range`,
  `QCalculus.bigQLegendre_zero`, `QCalculus.bigQLegendre_one_right`, `QCalculus.bigQLegendre_one`,
  `QCalculus.qDerivInv_bigQLegendre`, `QCalculus.qDerivInv_bigQLegendre_of_norm_lt_one`,
  `QCalculus.bigQLegendre_qDiffEq`, `QCalculus.isQDiffSolutionI_bigQLegendre`,
  `QCalculus.isQDiffSolutionI_bigQLegendre_of_norm_lt_one`.
* `QCalculus.littleQLegendre`, `QCalculus.littleQLegendre_def`,
  `QCalculus.littleQLegendre_eq_sum_range`, `QCalculus.littleQLegendre_zero`,
  `QCalculus.littleQLegendre_zero_right`, `QCalculus.littleQLegendre_one`,
  `QCalculus.qDerivInv_littleQLegendre`, `QCalculus.qDerivInv_littleQLegendre_of_norm_lt_one`,
  `QCalculus.littleQLegendre_qDiffEq`, `QCalculus.isQDiffSolutionI_littleQLegendre`,
  `QCalculus.isQDiffSolutionI_littleQLegendre_of_norm_lt_one`.
-/

@[expose] public section

namespace QCalculus

/-! ### Auxiliary $q$-Pochhammer and $q$-derivative lemmas -/

section Helpers

private theorem qPochhammer_neg_self_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (n : ℕ) : TauCeti.qPochhammer (-q) q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ h
  have hlt : ‖(-q) * q ^ k‖ < 1 := by
    rw [neg_mul, norm_neg, ← pow_succ', norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  rw [h, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Inverse-base scaling $q^k [k + 1]_{q^{-1}} = [k + 1]_q$ for `q ≠ 0` in a field `K`. -/
theorem pow_mul_qInt_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (k : ℕ) :
    q ^ k * QAnalogue.qInt q⁻¹ (k + 1) = QAnalogue.qInt q (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [QAnalogue.qInt_succ, mul_add, pow_succ' q k, mul_assoc, ih, ← pow_succ' q k, ← mul_pow,
      mul_inv_cancel₀ hq, one_pow, add_comm, ← QAnalogue.qInt_succ']

private theorem one_sub_pow_ne_zero_of_qPochhammer {K : Type*} [Field K] {q : K} {n k : ℕ}
    (hpoch : TauCeti.qPochhammer q q n ≠ 0) (hk : k < n) : 1 - q ^ (k + 1) ≠ 0 := by
  have hne := (TauCeti.qPochhammer_ne_zero_iff.mp hpoch) k hk
  rw [← pow_succ'] at hne
  exact sub_ne_zero.mpr hne.symm

private theorem one_add_pow_ne_zero_of_qPochhammer_neg {K : Type*} [Field K] {q : K} {n k : ℕ}
    (hpoch : TauCeti.qPochhammer (-q) q n ≠ 0) (hk : k < n) : 1 + q ^ (k + 1) ≠ 0 := by
  have hne := (TauCeti.qPochhammer_ne_zero_iff.mp hpoch) k hk
  rw [neg_mul, ← pow_succ'] at hne
  exact fun h ↦ hne (by linear_combination -h)

private theorem q_legendre_step_algebra {K : Type*} [Field K] {q : K} (hq₀ : q ≠ 0)
    (n k : ℕ) :
    q⁻¹ ^ (k + 1) * ((1 - q⁻¹ ^ n * q ^ k) * (1 - q ^ (n + 1) * q ^ k) * q) =
      q * (q ^ k - 1) + (q⁻¹ ^ k - 1) + (1 - q⁻¹ ^ n) * (1 - q ^ (n + 1)) := by
  have h1 : q⁻¹ ^ (k + 1) * q = q⁻¹ ^ k := by
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ hq₀, mul_one]
  have h2 : q⁻¹ ^ k * q ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq₀, one_pow]
  have h3 : q⁻¹ ^ n * q ^ (n + 1) = q := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq₀, one_pow, one_mul]
  calc
    q⁻¹ ^ (k + 1) * ((1 - q⁻¹ ^ n * q ^ k) * (1 - q ^ (n + 1) * q ^ k) * q)
      = (q⁻¹ ^ (k + 1) * q) * (1 - q⁻¹ ^ n * q ^ k - q ^ (n + 1) * q ^ k +
          (q⁻¹ ^ n * q ^ (n + 1)) * (q ^ k * q ^ k)) := by ring
    _ = q⁻¹ ^ k + (q⁻¹ ^ k * q ^ k) * (-q⁻¹ ^ n - q ^ (n + 1) + q * q ^ k) := by
        rw [h1, h3]; ring
    _ = q⁻¹ ^ k - q⁻¹ ^ n - q ^ (n + 1) + q * q ^ k := by rw [h2, one_mul]; ring
    _ = q * (q ^ k - 1) + (q⁻¹ ^ k - 1) + (1 - q⁻¹ ^ n) * (1 - q ^ (n + 1)) := by
        linear_combination -h3

private theorem hasDerivAt_qPochhammer_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜) (k : ℕ) :
    HasDerivAt (fun t ↦ TauCeti.qPochhammer t q k) (-QAnalogue.qInt q k) 0 := by
  induction k with
  | zero => simpa using (hasDerivAt_const (0 : 𝕜) (1 : 𝕜))
  | succ k ih =>
    have hlin : HasDerivAt (fun t : 𝕜 ↦ 1 - t * q ^ k) (-(q ^ k)) 0 := by
      simpa using (hasDerivAt_const (0 : 𝕜) (1 : 𝕜)).fun_sub
        ((hasDerivAt_id (0 : 𝕜)).mul_const (q ^ k))
    have hfn : (fun t : 𝕜 ↦ TauCeti.qPochhammer t q (k + 1)) =
        fun t ↦ TauCeti.qPochhammer t q k * (1 - t * q ^ k) :=
      funext fun t ↦ TauCeti.qPochhammer_succ t q k
    rw [hfn]
    convert ih.mul hlin using 1
    simp only [TauCeti.qPochhammer_zero_left, zero_mul, sub_zero, mul_one, one_mul,
      QAnalogue.qInt_succ]
    ring

private theorem qDerivInv_fun_sum_of_diff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {ι : Type*} (s : Finset ι) (q : 𝕜) (f : ι → 𝕜 → 𝕜)
    (hf : ∀ i ∈ s, DifferentiableAt 𝕜 (f i) 0) (x : 𝕜) :
    qDerivInv q (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, qDerivInv q (f i) x := by
  by_cases hx : x = 0
  · subst hx; simp only [qDerivInv_zero]; exact deriv_fun_sum hf
  · exact qDerivInv_fun_sum s q f hx

private theorem qDerivInv_const_mul_of_diff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q c : 𝕜) (f : 𝕜 → 𝕜) (hf : DifferentiableAt 𝕜 f 0) (x : 𝕜) :
    qDerivInv q (fun t ↦ c * f t) x = c * qDerivInv q f x := by
  by_cases hx : x = 0
  · subst hx; simp only [qDerivInv_zero]; exact deriv_const_mul c hf
  · exact qDerivInv_const_mul q c f hx

/-- Backward $q$-derivative of the finite $q$-Pochhammer symbol: for $q \ne 0, 1$ and all $x$,
$D_{q^{-1}}\big(t \mapsto (t; q)_{k + 1}\big)(x) = -[k + 1]_q (x; q)_k$. -/
theorem qDerivInv_qPochhammer_succ {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜}
    (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) (k : ℕ) (x : 𝕜) :
    qDerivInv q (fun t ↦ TauCeti.qPochhammer t q (k + 1)) x =
      -QAnalogue.qInt q (k + 1) * TauCeti.qPochhammer x q k := by
  by_cases hx : x = 0
  · subst hx
    rw [qDerivInv_zero, (hasDerivAt_qPochhammer_zero q (k + 1)).deriv,
      TauCeti.qPochhammer_zero_left, mul_one]
  · rw [qDerivInv_of_ne_zero hx, TauCeti.qPochhammer_succ x q k,
      TauCeti.qPochhammer_succ_left (q⁻¹ * x) q k,
      show q⁻¹ * x * q = x by field_simp, qInt_eq_one_sub_pow_div hq₁]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
    have h1qi : 1 - q⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hq₁).symm
    field_simp [hq₀, hx, h1q, h1qi]
    rw [pow_succ']
    ring

/-- Three-point shift expansion of the second-order operator $q^{-1} D_{q^{-1}} D_q$:
for $q \ne 0, 1$ and $x \ne 0$,
$q^{-1} D_{q^{-1}} D_q f(x) = \frac{q f(q^{-1} x) - (1 + q) f(x) + f(q x)}{(1 - q)^2 x^2}$. -/
theorem inv_mul_qDerivInv_qDeriv_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜}
    (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    q⁻¹ * qDerivInv q (qDeriv q f) x =
      (q * f (q⁻¹ * x) - (1 + q) * f x + f (q * x)) / ((1 - q) ^ 2 * x ^ 2) := by
  rw [← qDeriv_qDerivInv_comm q f hx hq₀, qDeriv_of_ne_zero (f := qDerivInv q f) hx,
    ← qDeriv_eq_qDerivInv_mul q f hx hq₀, qDerivInv_of_ne_zero hx, qDeriv_of_ne_zero hx]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  have h1qi : 1 - q⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hq₁).symm
  field_simp [hq₀, hx, h1q, h1qi]
  ring

end Helpers

/-! ### Big $q$-Legendre polynomials -/

section BigQLegendreBasic

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The big $q$-Legendre polynomial
$p_n(x; -1; q) = {}_3\phi_2(q^{-n}, q^{n + 1}, x; q, -q; q, q)$ over a normed field `𝕜`. -/
noncomputable def bigQLegendre (n : ℕ) (q x : 𝕜) : 𝕜 :=
  phi32 (q⁻¹ ^ n) (q ^ (n + 1)) x q (-q) q q

/-- Unfolding of `QCalculus.bigQLegendre` as a ${}_3\phi_2$ basic hypergeometric series. -/
theorem bigQLegendre_def (n : ℕ) (q x : 𝕜) :
    bigQLegendre n q x = phi32 (q⁻¹ ^ n) (q ^ (n + 1)) x q (-q) q q := rfl

/-- Terminating polynomial expansion of the big $q$-Legendre polynomial for `q ≠ 0`. -/
theorem bigQLegendre_eq_sum_range (n : ℕ) {q : 𝕜} (hq : q ≠ 0) (x : 𝕜) :
    bigQLegendre n q x =
      ∑ k ∈ Finset.range (n + 1),
        (TauCeti.qPochhammer (q⁻¹ ^ n) q k * TauCeti.qPochhammer (q ^ (n + 1)) q k *
            TauCeti.qPochhammer x q k /
          (TauCeti.qPochhammer q q k *
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (-q) q k))) * q ^ k := by
  rw [bigQLegendre_def, inv_pow, phi32_inv_pow_eq_sum_range hq n]

/-- Degree-zero big $q$-Legendre polynomial $p_0(x; -1; q) = 1$, unconditionally. -/
@[simp, grind =]
theorem bigQLegendre_zero (q x : 𝕜) : bigQLegendre 0 q x = 1 := by
  rw [bigQLegendre_def, phi32_def, basicHypergeom_def,
    tsum_eq_sum (s := Finset.range 1), Finset.sum_range_one, basicHypergeomTerm_zero]
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hk)
  rw [basicHypergeomTerm_def,
    Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) (by simp), zero_div, zero_mul, zero_mul]

/-- Normalization $p_n(1; -1; q) = 1$ at $x = 1$, unconditionally. -/
@[simp, grind =]
theorem bigQLegendre_one_right (n : ℕ) (q : 𝕜) : bigQLegendre n q 1 = 1 := by
  rw [bigQLegendre_def, phi32_def, basicHypergeom_def,
    tsum_eq_sum (s := Finset.range 1), Finset.sum_range_one, basicHypergeomTerm_zero]
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hk)
  rw [basicHypergeomTerm_def,
    Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 3)) (by simp), zero_div, zero_mul, zero_mul]

/-- Degree-one big $q$-Legendre polynomial $p_1(x; -1; q) = x$ for $q \ne 0, 1, -1$. -/
theorem bigQLegendre_one {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) (hq_neg : q ≠ -1)
    (x : 𝕜) : bigQLegendre 1 q x = x := by
  rw [bigQLegendre_eq_sum_range 1 hq₀ x, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, pow_zero, pow_one, mul_one,
    div_one, sub_neg_eq_add]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  have h1pq : 1 + q ≠ 0 := fun h ↦ hq_neg (by linear_combination h)
  field_simp [hq₀, h1q, h1pq]
  ring

end BigQLegendreBasic

section BigQLegendreQCalc

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Corrected backward $q$-derivative of the big $q$-Legendre polynomial: for $n \ge 1$,
$q \ne 0, -1$, $(q; q)_n \ne 0$, and all $x \in \mathbb{k}$,
$$D_{q^{-1}} p_n(x; -1; q)
  = \frac{q^{1-n} [n]_q [n+1]_q}{1 + q} \,
    {}_3\phi_2(q^{-(n-1)}, q^{n+2}, x; q^2, -q^2; q, q).$$ -/
theorem qDerivInv_bigQLegendre {n : ℕ} (hn : 1 ≤ n) {q : 𝕜} (hq₀ : q ≠ 0)
    (hq_neg : q ≠ -1) (hpoch : TauCeti.qPochhammer q q n ≠ 0) (x : 𝕜) :
    qDerivInv q (bigQLegendre n q) x =
      (q ^ (1 - (n : ℤ)) * QAnalogue.qInt q n * QAnalogue.qInt q (n + 1) / (1 + q)) *
        phi32 (q⁻¹ ^ (n - 1)) (q ^ (n + 2)) x (q ^ 2) (-(q ^ 2)) q q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hq₁ : q ≠ 1 := by
    have hne := one_sub_pow_ne_zero_of_qPochhammer hpoch (Nat.succ_pos m)
    rw [pow_one] at hne
    exact (sub_ne_zero.mp hne).symm
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  have h1pq : 1 + q ≠ 0 := fun h ↦ hq_neg (by linear_combination h)
  have hfun : bigQLegendre (m + 1) q = fun t ↦ ∑ k ∈ Finset.range (m + 2),
      ((TauCeti.qPochhammer (q⁻¹ ^ (m + 1)) q k * TauCeti.qPochhammer (q ^ (m + 2)) q k /
        (TauCeti.qPochhammer q q k *
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (-q) q k))) * q ^ k) *
        TauCeti.qPochhammer t q k := by
    ext t
    rw [bigQLegendre_eq_sum_range (m + 1) hq₀ t]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun, qDerivInv_fun_sum_of_diff]
  · rw [Finset.sum_range_succ']
    simp only [TauCeti.qPochhammer_zero, pow_zero, mul_one, div_one, qDerivInv_const, add_zero]
    rw [Nat.add_sub_cancel, inv_pow q m, phi32_inv_pow_eq_sum_range hq₀ m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hqj_int : QAnalogue.qInt q (j + 1) ≠ 0 := by
      rw [qInt_eq_one_sub_pow_div hq₁]
      exact div_ne_zero (one_sub_pow_ne_zero_of_qPochhammer hpoch (Finset.mem_range.mp hj)) h1q
    have h1qj_eq : 1 - q * q ^ j = (1 - q) * QAnalogue.qInt q (j + 1) := by
      rw [← pow_succ', QAnalogue.one_sub_mul_qInt]
    have hden_q :
        TauCeti.qPochhammer q q (j + 1) *
            (TauCeti.qPochhammer q q (j + 1) * TauCeti.qPochhammer (-q) q (j + 1)) =
          (TauCeti.qPochhammer q q j * ((1 - q) * QAnalogue.qInt q (j + 1))) *
            ((1 - q) * TauCeti.qPochhammer (q ^ 2) q j *
              ((1 + q) * TauCeti.qPochhammer (-(q ^ 2)) q j)) := by
      congr 1
      · rw [TauCeti.qPochhammer_succ, h1qj_eq]
      · congr 1
        · rw [TauCeti.qPochhammer_succ_left, sq]
        · rw [TauCeti.qPochhammer_succ_left, sub_neg_eq_add, show -q * q = -(q ^ 2) by ring]
    rw [qDerivInv_const_mul_of_diff _ _ _ (hasDerivAt_qPochhammer_zero q (j + 1)).differentiableAt,
      qDerivInv_qPochhammer_succ hq₀ hq₁ j x,
      TauCeti.qPochhammer_succ_left (q⁻¹ ^ (m + 1)) q j,
      TauCeti.qPochhammer_succ_left (q ^ (m + 2)) q j, hden_q]
    have hshift_inv : q⁻¹ ^ (m + 1) * q = (q ^ m)⁻¹ := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hq₀, mul_one, inv_pow]
    have hzpow : q ^ (1 - ((m + 1 : ℕ) : ℤ)) = (q ^ m)⁻¹ := by
      have hexp : (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) := by push_cast; ring
      rw [hexp, zpow_neg, zpow_natCast]
    have hconst : -(1 - q⁻¹ ^ (m + 1)) * (1 - q ^ (m + 2)) * q =
        (q ^ m)⁻¹ * ((1 - q) * QAnalogue.qInt q (m + 1)) *
          ((1 - q) * QAnalogue.qInt q (m + 2)) := by
      rw [QAnalogue.one_sub_mul_qInt, QAnalogue.one_sub_mul_qInt, inv_pow, pow_succ q m]
      field_simp [hq₀]
      ring
    rw [hshift_inv, ← pow_succ q (m + 2), hzpow, pow_succ' q j]
    generalize TauCeti.qPochhammer ((q ^ m)⁻¹) q j = A
    generalize TauCeti.qPochhammer (q ^ (m + 3)) q j = B
    generalize TauCeti.qPochhammer x q j = C
    generalize TauCeti.qPochhammer q q j = D₁
    generalize TauCeti.qPochhammer (q ^ 2) q j = D₂
    generalize TauCeti.qPochhammer (-(q ^ 2)) q j = D₃
    calc
      ((1 - q⁻¹ ^ (m + 1)) * A * ((1 - q ^ (m + 2)) * B) /
          (D₁ * ((1 - q) * QAnalogue.qInt q (j + 1)) *
            ((1 - q) * D₂ * ((1 + q) * D₃))) * (q * q ^ j)) *
          (-QAnalogue.qInt q (j + 1) * C)
        = ((-(1 - q⁻¹ ^ (m + 1)) * (1 - q ^ (m + 2)) * q) * QAnalogue.qInt q (j + 1) /
            (((1 - q) * (1 - q) * (1 + q)) * QAnalogue.qInt q (j + 1))) *
            ((A * B * C / (D₁ * (D₂ * D₃))) * q ^ j) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ = ((q ^ m)⁻¹ * QAnalogue.qInt q (m + 1) * QAnalogue.qInt q (m + 2) / (1 + q)) *
            ((A * B * C / (D₁ * (D₂ * D₃))) * q ^ j) := by
          congr 1; rw [hconst]; field_simp [hq₀, h1q, h1pq, hqj_int]
  · intro k _
    exact (hasDerivAt_qPochhammer_zero q k).differentiableAt.const_mul _

/-- Backward $q$-derivative of the big $q$-Legendre polynomial for $\lVert q \rVert < 1$,
$q \ne 0$, and $n \ge 1$. -/
theorem qDerivInv_bigQLegendre_of_norm_lt_one {n : ℕ} (hn : 1 ≤ n) {q : 𝕜}
    (hq₀ : q ≠ 0) (hq : ‖q‖ < 1) (x : 𝕜) :
    qDerivInv q (bigQLegendre n q) x =
      (q ^ (1 - (n : ℤ)) * QAnalogue.qInt q n * QAnalogue.qInt q (n + 1) / (1 + q)) *
        phi32 (q⁻¹ ^ (n - 1)) (q ^ (n + 2)) x (q ^ 2) (-(q ^ 2)) q q := by
  have hq_neg : q ≠ -1 := fun h ↦ by simp [h] at hq
  exact qDerivInv_bigQLegendre hn hq₀ hq_neg (qPochhammer_self_ne_zero_of_norm_lt_one hq n) x

private theorem bigQLegendre_shift_telescoping (n : ℕ) {q : 𝕜} (hq₀ : q ≠ 0)
    (hpoch : TauCeti.qPochhammer q q n ≠ 0) (hpoch_neg : TauCeti.qPochhammer (-q) q n ≠ 0)
    (x : 𝕜) :
    q * (x ^ 2 - 1) * (bigQLegendre n q (q * x) - bigQLegendre n q x) +
      (x ^ 2 - q ^ 2) * (bigQLegendre n q (q⁻¹ * x) - bigQLegendre n q x) +
      (1 - q⁻¹ ^ n) * (1 - q ^ (n + 1)) * x ^ 2 * bigQLegendre n q x = 0 := by
  let c : ℕ → 𝕜 := fun k ↦
    (TauCeti.qPochhammer (q⁻¹ ^ n) q k * TauCeti.qPochhammer (q ^ (n + 1)) q k /
      (TauCeti.qPochhammer q q k *
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (-q) q k))) * q ^ k
  have hc_top : c (n + 1) = 0 := by
    simp only [c, inv_pow, qPochhammer_inv_pow_eq_zero_of_lt hq₀ (Nat.lt_succ_self n),
      zero_mul, zero_div]
  have hbig : ∀ t, bigQLegendre n q t =
      ∑ k ∈ Finset.range (n + 1), c k * TauCeti.qPochhammer t q k := fun t ↦ by
    rw [bigQLegendre_eq_sum_range n hq₀ t]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [c]; ring
  let A : ℕ → 𝕜 := fun k ↦
    c k * (q * (x ^ 2 - 1) * (TauCeti.qPochhammer (q * x) q k - TauCeti.qPochhammer x q k) +
      (1 - q⁻¹ ^ n) * (1 - q ^ (n + 1)) * x ^ 2 * TauCeti.qPochhammer x q k)
  let B : ℕ → 𝕜 := fun k ↦
    c k * ((x ^ 2 - q ^ 2) * (TauCeti.qPochhammer (q⁻¹ * x) q k - TauCeti.qPochhammer x q k))
  let T : ℕ → 𝕜 := fun k ↦
    c k * (q⁻¹ ^ k * (1 - q ^ k)) * x * TauCeti.qPochhammer x q k * (x + q ^ (k + 1))
  have hB_shift :
      ∑ k ∈ Finset.range (n + 1), B k = ∑ k ∈ Finset.range (n + 1), B (k + 1) := by
    rw [Finset.sum_range_succ', show B 0 = 0 by simp [B], add_zero, Finset.sum_range_succ,
      show B (n + 1) = 0 by simp [B, hc_top], add_zero]
  have hLHS : q * (x ^ 2 - 1) * (bigQLegendre n q (q * x) - bigQLegendre n q x) +
      (x ^ 2 - q ^ 2) * (bigQLegendre n q (q⁻¹ * x) - bigQLegendre n q x) +
      (1 - q⁻¹ ^ n) * (1 - q ^ (n + 1)) * x ^ 2 * bigQLegendre n q x =
      ∑ k ∈ Finset.range (n + 1), (A k + B (k + 1)) := by
    calc
      q * (x ^ 2 - 1) * (bigQLegendre n q (q * x) - bigQLegendre n q x) +
          (x ^ 2 - q ^ 2) * (bigQLegendre n q (q⁻¹ * x) - bigQLegendre n q x) +
          (1 - q⁻¹ ^ n) * (1 - q ^ (n + 1)) * x ^ 2 * bigQLegendre n q x
        = ∑ k ∈ Finset.range (n + 1), (A k + B k) := by
          rw [hbig (q * x), hbig x, hbig (q⁻¹ * x), ← Finset.sum_sub_distrib,
            ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by simp only [A, B]; ring
      _ = ∑ k ∈ Finset.range (n + 1), A k + ∑ k ∈ Finset.range (n + 1), B k :=
          Finset.sum_add_distrib
      _ = ∑ k ∈ Finset.range (n + 1), (A k + B (k + 1)) := by
          rw [hB_shift, Finset.sum_add_distrib]
  have hstep : ∀ k ∈ Finset.range (n + 1), A k + B (k + 1) = T (k + 1) - T k := by
    intro k hk
    have hAq : (x ^ 2 - 1) * (TauCeti.qPochhammer (q * x) q k - TauCeti.qPochhammer x q k) =
        -(1 + x) * x * (1 - q ^ k) * TauCeti.qPochhammer x q k := by
      have hmul : (1 - x) * TauCeti.qPochhammer (q * x) q k =
          TauCeti.qPochhammer x q k * (1 - x * q ^ k) := by
        rw [← TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ_left, mul_comm x q]
      linear_combination (norm := ring) -(1 + x) * hmul
    have hBq : TauCeti.qPochhammer (q⁻¹ * x) q (k + 1) - TauCeti.qPochhammer x q (k + 1) =
        -q⁻¹ * x * (1 - q ^ (k + 1)) * TauCeti.qPochhammer x q k := by
      rw [TauCeti.qPochhammer_succ_left (q⁻¹ * x) q k, TauCeti.qPochhammer_succ x q k,
        show q⁻¹ * x * q = x by field_simp, pow_succ']
      field_simp [hq₀]; ring
    have hc_rel : c (k + 1) * ((1 - q ^ (k + 1)) * (1 - q ^ (2 * k + 2))) =
        c k * ((1 - q⁻¹ ^ n * q ^ k) * (1 - q ^ (n + 1) * q ^ k) * q) := by
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) with rfl | hklt
      · rw [hc_top, zero_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero k hq₀), sub_self,
          zero_mul, zero_mul, mul_zero]
      · have h1qk : 1 - q * q ^ k ≠ 0 := by
          simpa [← pow_succ'] using one_sub_pow_ne_zero_of_qPochhammer hpoch hklt
        have h1pqk : 1 - -q * q ^ k ≠ 0 := by
          simpa [neg_mul, sub_neg_eq_add, ← pow_succ'] using
            one_add_pow_ne_zero_of_qPochhammer_neg hpoch_neg hklt
        have hq2 : 1 - q ^ (2 * k + 2) = (1 - q * q ^ k) * (1 - -q * q ^ k) := by
          rw [show q ^ (2 * k + 2) = (q * q ^ k) ^ 2 by rw [← pow_succ', ← pow_mul]; ring_nf]
          ring
        simp only [c, TauCeti.qPochhammer_succ, pow_succ' q k]
        rw [hq2]
        generalize TauCeti.qPochhammer (q⁻¹ ^ n) q k = N₁
        generalize TauCeti.qPochhammer (q ^ (n + 1)) q k = N₂
        generalize TauCeti.qPochhammer q q k = D₁
        generalize TauCeti.qPochhammer (-q) q k = D₂
        have hden : (1 - q * q ^ k) * ((1 - q * q ^ k) * (1 - -q * q ^ k)) ≠ 0 :=
          mul_ne_zero h1qk (mul_ne_zero h1qk h1pqk)
        calc
          (N₁ * (1 - q⁻¹ ^ n * q ^ k) * (N₂ * (1 - q ^ (n + 1) * q ^ k)) /
              (D₁ * (1 - q * q ^ k) * (D₁ * (1 - q * q ^ k) * (D₂ * (1 - -q * q ^ k)))) *
              (q * q ^ k)) * ((1 - q * q ^ k) * ((1 - q * q ^ k) * (1 - -q * q ^ k)))
            = (N₁ * N₂ / (D₁ * (D₁ * D₂)) * q ^ k) *
                ((1 - q⁻¹ ^ n * q ^ k) * (1 - q ^ (n + 1) * q ^ k) * q) *
                (((1 - q * q ^ k) * ((1 - q * q ^ k) * (1 - -q * q ^ k))) /
                  ((1 - q * q ^ k) * ((1 - q * q ^ k) * (1 - -q * q ^ k)))) := by
              simp only [div_eq_mul_inv, mul_inv]; ring
          _ = _ := by rw [div_self hden, mul_one]
    have hcoeff : c (k + 1) * (q⁻¹ ^ (k + 1) * (1 - q ^ (k + 1)) * (1 - q ^ (2 * k + 2))) -
        c k * (q⁻¹ ^ k * (1 - q ^ k)) =
        c k * ((1 - q⁻¹ ^ n) * (1 - q ^ (n + 1)) - q * (1 - q ^ k)) := by
      have hmul : c (k + 1) * (q⁻¹ ^ (k + 1) * (1 - q ^ (k + 1)) * (1 - q ^ (2 * k + 2))) =
          q⁻¹ ^ (k + 1) * (c (k + 1) * ((1 - q ^ (k + 1)) * (1 - q ^ (2 * k + 2)))) := by ring
      rw [hmul, hc_rel]
      have hkey := q_legendre_step_algebra hq₀ n k
      have h2 : q⁻¹ ^ k * q ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq₀, one_pow]
      linear_combination (norm := ring) c k * hkey + c k * h2
    simp only [A, B, T]
    rw [mul_assoc q (x ^ 2 - 1), hAq, hBq, TauCeti.qPochhammer_succ x q k]
    have hpow2 : q ^ k * q ^ (k + 2) = q ^ (2 * k + 2) := by rw [← pow_add]; ring_nf
    have hinv_k : q⁻¹ ^ k * q ^ (k + 1) = q := by
      rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq₀, one_pow, one_mul]
    have hinv_k1 : q⁻¹ ^ (k + 1) * q ^ (k + 2) = q := by
      rw [pow_succ _ (k + 1), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq₀, one_pow, one_mul]
    have hinv_k2 : q⁻¹ ^ (k + 1) * q ^ k = q⁻¹ := by
      rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ hq₀, one_pow, mul_one]
    have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq₀
    have hfactor :
        c (k + 1) * (q⁻¹ ^ (k + 1) * (1 - q ^ (k + 1))) * x *
            (TauCeti.qPochhammer x q k * (1 - x * q ^ k)) * (x + q ^ (k + 2)) -
          c k * (q⁻¹ ^ k * (1 - q ^ k)) * x * TauCeti.qPochhammer x q k * (x + q ^ (k + 1)) =
        x * TauCeti.qPochhammer x q k *
          (c (k + 1) * (-q⁻¹ * (1 - q ^ (k + 1)) * (x ^ 2 - q ^ 2)) +
            (c (k + 1) * (q⁻¹ ^ (k + 1) * (1 - q ^ (k + 1)) * (1 - q ^ (2 * k + 2))) -
              c k * (q⁻¹ ^ k * (1 - q ^ k))) * x -
            c k * (q * (1 - q ^ k))) := by
      linear_combination (norm := ring)
        -(c (k + 1) * x ^ 2 * TauCeti.qPochhammer x q k * q⁻¹ ^ (k + 1) * (1 - q ^ (k + 1))) *
            hpow2 +
        (c (k + 1) * x * TauCeti.qPochhammer x q k * (1 - q ^ (k + 1))) * hinv_k1 -
        (c (k + 1) * x ^ 3 * TauCeti.qPochhammer x q k * (1 - q ^ (k + 1))) * hinv_k2 -
        (c k * x * TauCeti.qPochhammer x q k * (1 - q ^ k)) * hinv_k -
        (c (k + 1) * q * x * TauCeti.qPochhammer x q k * (1 - q ^ (k + 1))) * hqq
    rw [hfactor, hcoeff]
    ring
  rw [hLHS, Finset.sum_congr rfl hstep, Finset.sum_range_sub T (n + 1),
    show T (n + 1) = 0 by simp [T, hc_top], show T 0 = 0 by simp [T], sub_self]

/-- Second-order $q$-difference equation for the big $q$-Legendre polynomial:
for $q \ne 0, 1$, $(q; q)_n \ne 0$, $(-q; q)_n \ne 0$, $x \ne 0$, and $x^2 - 1 \ne 0$,
$$q^{-1} D_{q^{-1}} D_q p_n(x; -1; q)
  + \frac{x (1 + q)}{q^2 (x^2 - 1)} D_{q^{-1}} p_n(x; -1; q)
  - \frac{[n]_q [n+1]_q}{q^{n+1} (x^2 - 1)} p_n(x; -1; q) = 0.$$ -/
theorem bigQLegendre_qDiffEq (n : ℕ) {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1)
    (hpoch : TauCeti.qPochhammer q q n ≠ 0) (hpoch_neg : TauCeti.qPochhammer (-q) q n ≠ 0)
    {x : 𝕜} (hx : x ≠ 0) (hx2 : x ^ 2 - 1 ≠ 0) :
    q⁻¹ * qDerivInv q (qDeriv q (bigQLegendre n q)) x +
      (x * (1 + q) / (q ^ 2 * (x ^ 2 - 1))) * qDerivInv q (bigQLegendre n q) x -
      (QAnalogue.qInt q n * QAnalogue.qInt q (n + 1) / (q ^ (n + 1) * (x ^ 2 - 1))) *
        bigQLegendre n q x = 0 := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  have h1qi : 1 - q⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hq₁).symm
  rw [inv_mul_qDerivInv_qDeriv_eq hq₀ hq₁ _ hx, qDerivInv_of_ne_zero hx,
    qInt_eq_one_sub_pow_div hq₁ n, qInt_eq_one_sub_pow_div hq₁ (n + 1)]
  have htel := bigQLegendre_shift_telescoping n hq₀ hpoch hpoch_neg x
  have hden : q * (1 - q) ^ 2 * x ^ 2 * (x ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hq₀ (pow_ne_zero 2 h1q)) (pow_ne_zero 2 hx)) hx2
  apply mul_left_cancel₀ hden
  rw [mul_zero]
  have halg : q * (1 - q) ^ 2 * x ^ 2 * (x ^ 2 - 1) *
      ((q * bigQLegendre n q (q⁻¹ * x) - (1 + q) * bigQLegendre n q x +
          bigQLegendre n q (q * x)) / ((1 - q) ^ 2 * x ^ 2) +
        x * (1 + q) / (q ^ 2 * (x ^ 2 - 1)) *
          ((bigQLegendre n q x - bigQLegendre n q (q⁻¹ * x)) / ((1 - q⁻¹) * x)) -
        (1 - q ^ n) / (1 - q) * ((1 - q ^ (n + 1)) / (1 - q)) / (q ^ (n + 1) * (x ^ 2 - 1)) *
          bigQLegendre n q x) =
      q * (x ^ 2 - 1) * (bigQLegendre n q (q * x) - bigQLegendre n q x) +
        (x ^ 2 - q ^ 2) * (bigQLegendre n q (q⁻¹ * x) - bigQLegendre n q x) +
        (1 - q⁻¹ ^ n) * (1 - q ^ (n + 1)) * x ^ 2 * bigQLegendre n q x := by
    rw [inv_pow, pow_succ q n]
    field_simp [hq₀, h1q, h1qi, hx, hx2]
    ring
  rw [halg, htel]

/-- `IsQDiffSolutionI` predicate witness for the big $q$-Legendre polynomial on any domain `I`
avoiding `0`, `1`, and `-1`. -/
theorem isQDiffSolutionI_bigQLegendre (n : ℕ) {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1)
    (hpoch : TauCeti.qPochhammer q q n ≠ 0) (hpoch_neg : TauCeti.qPochhammer (-q) q n ≠ 0)
    {I : Set 𝕜} (h0 : (0 : 𝕜) ∉ I) (h1 : (1 : 𝕜) ∉ I) (hm1 : (-1 : 𝕜) ∉ I) :
    IsQDiffSolutionI q
      (fun x ↦ x * (1 + q) / (q ^ 2 * (x ^ 2 - 1)))
      (fun x ↦ -(QAnalogue.qInt q n * QAnalogue.qInt q (n + 1) / (q ^ (n + 1) * (x ^ 2 - 1))))
      (bigQLegendre n q) I := by
  intro x hx
  have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
  have hx2 : x ^ 2 - 1 ≠ 0 := by
    rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr fun h ↦ h1 (h ▸ hx))
      (fun h ↦ hm1 ((show x = -1 by linear_combination h) ▸ hx))
  linear_combination bigQLegendre_qDiffEq n hq₀ hq₁ hpoch hpoch_neg hx0 hx2

/-- `IsQDiffSolutionI` predicate witness for the big $q$-Legendre polynomial when
$\lVert q \rVert < 1$ and $q \ne 0$. -/
theorem isQDiffSolutionI_bigQLegendre_of_norm_lt_one (n : ℕ) {q : 𝕜} (hq₀ : q ≠ 0)
    (hq : ‖q‖ < 1) {I : Set 𝕜} (h0 : (0 : 𝕜) ∉ I) (h1 : (1 : 𝕜) ∉ I)
    (hm1 : (-1 : 𝕜) ∉ I) :
    IsQDiffSolutionI q
      (fun x ↦ x * (1 + q) / (q ^ 2 * (x ^ 2 - 1)))
      (fun x ↦ -(QAnalogue.qInt q n * QAnalogue.qInt q (n + 1) / (q ^ (n + 1) * (x ^ 2 - 1))))
      (bigQLegendre n q) I := by
  have hq₁ : q ≠ 1 := fun h ↦ by simp [h] at hq
  exact isQDiffSolutionI_bigQLegendre n hq₀ hq₁
    (qPochhammer_self_ne_zero_of_norm_lt_one hq n)
    (qPochhammer_neg_self_ne_zero_of_norm_lt_one hq n) h0 h1 hm1

end BigQLegendreQCalc

/-! ### Little $q$-Legendre polynomials -/

section LittleQLegendreBasic

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The little $q$-Legendre polynomial
$p_n(x \mid q) = {}_2\phi_1(q^{-n}, q^{n + 1}; q; q, q x)$ over a normed field `𝕜`. -/
noncomputable def littleQLegendre (n : ℕ) (q x : 𝕜) : 𝕜 :=
  phi21 (q⁻¹ ^ n) (q ^ (n + 1)) q q (q * x)

/-- Unfolding of `QCalculus.littleQLegendre` as a ${}_2\phi_1$ basic hypergeometric series. -/
theorem littleQLegendre_def (n : ℕ) (q x : 𝕜) :
    littleQLegendre n q x = phi21 (q⁻¹ ^ n) (q ^ (n + 1)) q q (q * x) := rfl

/-- Terminating polynomial expansion of the little $q$-Legendre polynomial for `q ≠ 0`. -/
theorem littleQLegendre_eq_sum_range (n : ℕ) {q : 𝕜} (hq : q ≠ 0) (x : 𝕜) :
    littleQLegendre n q x =
      ∑ k ∈ Finset.range (n + 1),
        (TauCeti.qPochhammer (q⁻¹ ^ n) q k * TauCeti.qPochhammer (q ^ (n + 1)) q k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q k)) * (q * x) ^ k := by
  rw [littleQLegendre_def, inv_pow, phi21_inv_pow_eq_sum_range hq n]

/-- Degree-zero little $q$-Legendre polynomial $p_0(x \mid q) = 1$, unconditionally. -/
@[simp, grind =]
theorem littleQLegendre_zero (q x : 𝕜) : littleQLegendre 0 q x = 1 := by
  rw [littleQLegendre_def, phi21_def, basicHypergeom_def,
    tsum_eq_sum (s := Finset.range 1), Finset.sum_range_one, basicHypergeomTerm_zero]
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hk)
  rw [basicHypergeomTerm_def,
    Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) (by simp), zero_div, zero_mul, zero_mul]

/-- Normalization $p_n(0 \mid q) = 1$ at $x = 0$, unconditionally. -/
@[simp, grind =]
theorem littleQLegendre_zero_right (n : ℕ) (q : 𝕜) : littleQLegendre n q 0 = 1 := by
  rw [littleQLegendre_def, mul_zero, phi21_def, basicHypergeom_def,
    tsum_eq_sum (s := Finset.range 1), Finset.sum_range_one, basicHypergeomTerm_zero]
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hk)
  simp [basicHypergeomTerm_def]

/-- Degree-one little $q$-Legendre polynomial $p_1(x \mid q) = 1 - (1 + q) x$ for
$q \ne 0, 1$. -/
theorem littleQLegendre_one {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) (x : 𝕜) :
    littleQLegendre 1 q x = 1 - (1 + q) * x := by
  rw [littleQLegendre_eq_sum_range 1 hq₀ x, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, pow_zero, pow_one, mul_one, div_one]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  field_simp [hq₀, h1q]
  ring

end LittleQLegendreBasic

section LittleQLegendreQCalc

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Corrected backward $q$-derivative of the little $q$-Legendre polynomial: for $n \ge 1$,
$q \ne 0$, $(q; q)_n \ne 0$, and all $x \in \mathbb{k}$,
$$D_{q^{-1}} p_n(x \mid q)
  = -q^{1-n} [n]_q [n+1]_q \, {}_2\phi_1(q^{-(n-1)}, q^{n+2}; q^2; q, x).$$ -/
theorem qDerivInv_littleQLegendre {n : ℕ} (hn : 1 ≤ n) {q : 𝕜} (hq₀ : q ≠ 0)
    (hpoch : TauCeti.qPochhammer q q n ≠ 0) (x : 𝕜) :
    qDerivInv q (littleQLegendre n q) x =
      -(q ^ (1 - (n : ℤ)) * QAnalogue.qInt q n * QAnalogue.qInt q (n + 1)) *
        phi21 (q⁻¹ ^ (n - 1)) (q ^ (n + 2)) (q ^ 2) q x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hq₁ : q ≠ 1 := by
    have hne := one_sub_pow_ne_zero_of_qPochhammer hpoch (Nat.succ_pos m)
    rw [pow_one] at hne
    exact (sub_ne_zero.mp hne).symm
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  have hfun : littleQLegendre (m + 1) q = fun t ↦ ∑ k ∈ Finset.range (m + 2),
      ((TauCeti.qPochhammer (q⁻¹ ^ (m + 1)) q k * TauCeti.qPochhammer (q ^ (m + 2)) q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q k)) * q ^ k) * t ^ k := by
    ext t
    rw [littleQLegendre_eq_sum_range (m + 1) hq₀ t]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
  rw [hfun, qDerivInv_fun_sum_of_diff]
  · rw [Finset.sum_range_succ']
    simp only [TauCeti.qPochhammer_zero, pow_zero, mul_one, div_one, qDerivInv_const, add_zero]
    rw [Nat.add_sub_cancel, inv_pow q m, phi21_inv_pow_eq_sum_range hq₀ m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hqj_int : QAnalogue.qInt q (j + 1) ≠ 0 := by
      rw [qInt_eq_one_sub_pow_div hq₁]
      exact div_ne_zero (one_sub_pow_ne_zero_of_qPochhammer hpoch (Finset.mem_range.mp hj)) h1q
    have h1qj_eq : 1 - q * q ^ j = (1 - q) * QAnalogue.qInt q (j + 1) := by
      rw [← pow_succ', QAnalogue.one_sub_mul_qInt]
    have hden_q :
        TauCeti.qPochhammer q q (j + 1) * TauCeti.qPochhammer q q (j + 1) =
          (TauCeti.qPochhammer q q j * ((1 - q) * QAnalogue.qInt q (j + 1))) *
            ((1 - q) * TauCeti.qPochhammer (q ^ 2) q j) := by
      congr 1
      · rw [TauCeti.qPochhammer_succ, h1qj_eq]
      · rw [TauCeti.qPochhammer_succ_left, sq]
    rw [qDerivInv_const_mul_of_diff _ _ _ ((differentiableAt_id).pow (j + 1)),
      qDerivInv_pow hq₁ (j + 1) x, Nat.add_sub_cancel,
      TauCeti.qPochhammer_succ_left (q⁻¹ ^ (m + 1)) q j,
      TauCeti.qPochhammer_succ_left (q ^ (m + 2)) q j, hden_q]
    have hshift_inv : q⁻¹ ^ (m + 1) * q = (q ^ m)⁻¹ := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hq₀, mul_one, inv_pow]
    have hzpow : q ^ (1 - ((m + 1 : ℕ) : ℤ)) = (q ^ m)⁻¹ := by
      have hexp : (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) := by push_cast; ring
      rw [hexp, zpow_neg, zpow_natCast]
    have hqint_inv :
        q ^ (j + 1) * QAnalogue.qInt q⁻¹ (j + 1) = q * QAnalogue.qInt q (j + 1) := by
      rw [pow_succ', mul_assoc, pow_mul_qInt_inv hq₀ j]
    have hconst : (1 - q⁻¹ ^ (m + 1)) * (1 - q ^ (m + 2)) * q =
        -((q ^ m)⁻¹ * ((1 - q) * QAnalogue.qInt q (m + 1)) *
          ((1 - q) * QAnalogue.qInt q (m + 2))) := by
      rw [QAnalogue.one_sub_mul_qInt, QAnalogue.one_sub_mul_qInt, inv_pow, pow_succ q m]
      field_simp [hq₀]
      ring
    rw [hshift_inv, ← pow_succ q (m + 2), hzpow]
    generalize TauCeti.qPochhammer ((q ^ m)⁻¹) q j = A
    generalize TauCeti.qPochhammer (q ^ (m + 3)) q j = B
    generalize TauCeti.qPochhammer q q j = D₁
    generalize TauCeti.qPochhammer (q ^ 2) q j = D₂
    calc
      ((1 - q⁻¹ ^ (m + 1)) * A * ((1 - q ^ (m + 2)) * B) /
          (D₁ * ((1 - q) * QAnalogue.qInt q (j + 1)) * ((1 - q) * D₂)) * q ^ (j + 1)) *
          (QAnalogue.qInt q⁻¹ (j + 1) * x ^ j)
        = ((1 - q⁻¹ ^ (m + 1)) * (1 - q ^ (m + 2)) *
              (q ^ (j + 1) * QAnalogue.qInt q⁻¹ (j + 1)) /
            ((1 - q) * (1 - q) * QAnalogue.qInt q (j + 1))) *
            ((A * B / (D₁ * D₂)) * x ^ j) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ = -((q ^ m)⁻¹ * QAnalogue.qInt q (m + 1) * QAnalogue.qInt q (m + 2)) *
            ((A * B / (D₁ * D₂)) * x ^ j) := by
          congr 1
          rw [hqint_inv, ← mul_assoc, hconst]
          field_simp [hq₀, h1q, hqj_int]
  · intro k _
    exact ((differentiableAt_id).pow k).const_mul _

/-- Backward $q$-derivative of the little $q$-Legendre polynomial for $\lVert q \rVert < 1$,
$q \ne 0$, and $n \ge 1$. -/
theorem qDerivInv_littleQLegendre_of_norm_lt_one {n : ℕ} (hn : 1 ≤ n) {q : 𝕜}
    (hq₀ : q ≠ 0) (hq : ‖q‖ < 1) (x : 𝕜) :
    qDerivInv q (littleQLegendre n q) x =
      -(q ^ (1 - (n : ℤ)) * QAnalogue.qInt q n * QAnalogue.qInt q (n + 1)) *
        phi21 (q⁻¹ ^ (n - 1)) (q ^ (n + 2)) (q ^ 2) q x :=
  qDerivInv_littleQLegendre hn hq₀ (qPochhammer_self_ne_zero_of_norm_lt_one hq n) x

private theorem littleQLegendre_shift_telescoping (n : ℕ) {q : 𝕜} (hq₀ : q ≠ 0)
    (hpoch : TauCeti.qPochhammer q q n ≠ 0) (x : 𝕜) :
    (q * x - 1) * (littleQLegendre n q (q * x) - littleQLegendre n q x) +
      (x - 1) * (littleQLegendre n q (q⁻¹ * x) - littleQLegendre n q x) +
      (1 - q⁻¹ ^ n) * (1 - q ^ (n + 1)) * x * littleQLegendre n q x = 0 := by
  let d : ℕ → 𝕜 := fun k ↦
    (TauCeti.qPochhammer (q⁻¹ ^ n) q k * TauCeti.qPochhammer (q ^ (n + 1)) q k /
      (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q k)) * q ^ k
  have hd_top : d (n + 1) = 0 := by
    simp only [d, inv_pow, qPochhammer_inv_pow_eq_zero_of_lt hq₀ (Nat.lt_succ_self n),
      zero_mul, zero_div]
  have hlit : ∀ t, littleQLegendre n q t =
      ∑ k ∈ Finset.range (n + 1), d k * t ^ k := fun t ↦ by
    rw [littleQLegendre_eq_sum_range n hq₀ t]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [d, mul_pow]; ring
  let S : ℕ → 𝕜 := fun k ↦ d k * (q⁻¹ ^ k * (1 - q ^ k) ^ 2) * x ^ k
  have hLHS :
      (q * x - 1) * (littleQLegendre n q (q * x) - littleQLegendre n q x) +
        (x - 1) * (littleQLegendre n q (q⁻¹ * x) - littleQLegendre n q x) +
        (1 - q⁻¹ ^ n) * (1 - q ^ (n + 1)) * x * littleQLegendre n q x =
      ∑ k ∈ Finset.range (n + 1),
        d k * ((q * x - 1) * ((q * x) ^ k - x ^ k) + (x - 1) * ((q⁻¹ * x) ^ k - x ^ k) +
          (1 - q⁻¹ ^ n) * (1 - q ^ (n + 1)) * x * x ^ k) := by
    rw [hlit (q * x), hlit x, hlit (q⁻¹ * x), ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hstep : ∀ k ∈ Finset.range (n + 1),
      d k * ((q * x - 1) * ((q * x) ^ k - x ^ k) + (x - 1) * ((q⁻¹ * x) ^ k - x ^ k) +
        (1 - q⁻¹ ^ n) * (1 - q ^ (n + 1)) * x * x ^ k) = S (k + 1) - S k := by
    intro k hk
    have hd_rel : d (k + 1) * (1 - q ^ (k + 1)) ^ 2 =
        d k * ((1 - q⁻¹ ^ n * q ^ k) * (1 - q ^ (n + 1) * q ^ k) * q) := by
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) with rfl | hklt
      · rw [hd_top, zero_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero k hq₀), sub_self,
          zero_mul, zero_mul, mul_zero]
      · have h1qk : 1 - q * q ^ k ≠ 0 := by
          simpa [← pow_succ'] using one_sub_pow_ne_zero_of_qPochhammer hpoch hklt
        simp only [d, TauCeti.qPochhammer_succ, pow_succ' q k]
        generalize TauCeti.qPochhammer (q⁻¹ ^ n) q k = N₁
        generalize TauCeti.qPochhammer (q ^ (n + 1)) q k = N₂
        generalize TauCeti.qPochhammer q q k = D
        calc
          (N₁ * (1 - q⁻¹ ^ n * q ^ k) * (N₂ * (1 - q ^ (n + 1) * q ^ k)) /
              (D * (1 - q * q ^ k) * (D * (1 - q * q ^ k))) * (q * q ^ k)) *
              (1 - q * q ^ k) ^ 2
            = (N₁ * N₂ / (D * D) * q ^ k) *
                ((1 - q⁻¹ ^ n * q ^ k) * (1 - q ^ (n + 1) * q ^ k) * q) *
                ((1 - q * q ^ k) ^ 2 / (1 - q * q ^ k) ^ 2) := by
              simp only [div_eq_mul_inv, mul_inv, ← inv_pow]; ring
          _ = _ := by rw [div_self (pow_ne_zero 2 h1qk), mul_one]
    have hcoeff_hi : d (k + 1) * (q⁻¹ ^ (k + 1) * (1 - q ^ (k + 1)) ^ 2) =
        d k * (q * (q ^ k - 1) + (q⁻¹ ^ k - 1) + (1 - q⁻¹ ^ n) * (1 - q ^ (n + 1))) := by
      have hmul : d (k + 1) * (q⁻¹ ^ (k + 1) * (1 - q ^ (k + 1)) ^ 2) =
          q⁻¹ ^ (k + 1) * (d (k + 1) * (1 - q ^ (k + 1)) ^ 2) := by ring
      rw [hmul, hd_rel]
      linear_combination d k * q_legendre_step_algebra hq₀ n k
    have hcoeff_lo : q⁻¹ ^ k * (1 - q ^ k) ^ 2 = (q ^ k - 1) + (q⁻¹ ^ k - 1) := by
      have h2 : q⁻¹ ^ k * q ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq₀, one_pow]
      linear_combination (norm := ring) (q ^ k - 2) * h2
    simp only [S]
    rw [mul_pow, mul_pow, pow_succ' x k, hcoeff_hi, hcoeff_lo]
    ring
  rw [hLHS, Finset.sum_congr rfl hstep, Finset.sum_range_sub S (n + 1),
    show S (n + 1) = 0 by simp [S, hd_top], show S 0 = 0 by simp [S], sub_self]

/-- Second-order $q$-difference equation for the little $q$-Legendre polynomial:
for $q \ne 0, 1$, $(q; q)_n \ne 0$, $x \ne 0$, and $q x - 1 \ne 0$,
$$q^{-1} D_{q^{-1}} D_q p_n(x \mid q)
  + \frac{q x + x - 1}{q x (q x - 1)} D_{q^{-1}} p_n(x \mid q)
  + \frac{[n]_q [n+1]_q}{q^n x (1 - q x)} p_n(x \mid q) = 0.$$ -/
theorem littleQLegendre_qDiffEq (n : ℕ) {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1)
    (hpoch : TauCeti.qPochhammer q q n ≠ 0) {x : 𝕜} (hx : x ≠ 0) (hqx : q * x - 1 ≠ 0) :
    q⁻¹ * qDerivInv q (qDeriv q (littleQLegendre n q)) x +
      ((q * x + x - 1) / (q * x * (q * x - 1))) * qDerivInv q (littleQLegendre n q) x +
      (QAnalogue.qInt q n * QAnalogue.qInt q (n + 1) / (q ^ n * x * (1 - q * x))) *
        littleQLegendre n q x = 0 := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  have h1qi : 1 - q⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hq₁).symm
  have h1mqx : 1 - q * x ≠ 0 := fun h ↦ hqx (by linear_combination -h)
  rw [inv_mul_qDerivInv_qDeriv_eq hq₀ hq₁ _ hx, qDerivInv_of_ne_zero hx,
    qInt_eq_one_sub_pow_div hq₁ n, qInt_eq_one_sub_pow_div hq₁ (n + 1)]
  have htel := littleQLegendre_shift_telescoping n hq₀ hpoch x
  have hden : (1 - q) ^ 2 * x ^ 2 * (q * x - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h1q) (pow_ne_zero 2 hx)) hqx
  apply mul_left_cancel₀ hden
  rw [mul_zero]
  have halg : (1 - q) ^ 2 * x ^ 2 * (q * x - 1) *
      ((q * littleQLegendre n q (q⁻¹ * x) - (1 + q) * littleQLegendre n q x +
          littleQLegendre n q (q * x)) / ((1 - q) ^ 2 * x ^ 2) +
        (q * x + x - 1) / (q * x * (q * x - 1)) *
          ((littleQLegendre n q x - littleQLegendre n q (q⁻¹ * x)) / ((1 - q⁻¹) * x)) +
        (1 - q ^ n) / (1 - q) * ((1 - q ^ (n + 1)) / (1 - q)) / (q ^ n * x * (1 - q * x)) *
          littleQLegendre n q x) =
      (q * x - 1) * (littleQLegendre n q (q * x) - littleQLegendre n q x) +
        (x - 1) * (littleQLegendre n q (q⁻¹ * x) - littleQLegendre n q x) +
        (1 - q⁻¹ ^ n) * (1 - q ^ (n + 1)) * x * littleQLegendre n q x := by
    rw [inv_pow]
    field_simp [hq₀, h1q, h1qi, hx, hqx, h1mqx]
    ring
  rw [halg, htel]

/-- `IsQDiffSolutionI` predicate witness for the little $q$-Legendre polynomial on any domain `I`
avoiding `0` and `q⁻¹`. -/
theorem isQDiffSolutionI_littleQLegendre (n : ℕ) {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1)
    (hpoch : TauCeti.qPochhammer q q n ≠ 0) {I : Set 𝕜} (h0 : (0 : 𝕜) ∉ I)
    (hinv : q⁻¹ ∉ I) :
    IsQDiffSolutionI q
      (fun x ↦ (q * x + x - 1) / (q * x * (q * x - 1)))
      (fun x ↦ QAnalogue.qInt q n * QAnalogue.qInt q (n + 1) / (q ^ n * x * (1 - q * x)))
      (littleQLegendre n q) I := by
  intro x hx
  have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
  have hqx : q * x - 1 ≠ 0 := fun h ↦ hinv <| by
    have hxq : x = q⁻¹ := by
      calc x = q⁻¹ * (q * x) := by rw [← mul_assoc, inv_mul_cancel₀ hq₀, one_mul]
        _ = q⁻¹ := by rw [sub_eq_zero.mp h, mul_one]
    exact hxq ▸ hx
  exact littleQLegendre_qDiffEq n hq₀ hq₁ hpoch hx0 hqx

/-- `IsQDiffSolutionI` predicate witness for the little $q$-Legendre polynomial when
$\lVert q \rVert < 1$ and $q \ne 0$. -/
theorem isQDiffSolutionI_littleQLegendre_of_norm_lt_one (n : ℕ) {q : 𝕜} (hq₀ : q ≠ 0)
    (hq : ‖q‖ < 1) {I : Set 𝕜} (h0 : (0 : 𝕜) ∉ I) (hinv : q⁻¹ ∉ I) :
    IsQDiffSolutionI q
      (fun x ↦ (q * x + x - 1) / (q * x * (q * x - 1)))
      (fun x ↦ QAnalogue.qInt q n * QAnalogue.qInt q (n + 1) / (q ^ n * x * (1 - q * x)))
      (littleQLegendre n q) I := by
  have hq₁ : q ≠ 1 := fun h ↦ by simp [h] at hq
  exact isQDiffSolutionI_littleQLegendre n hq₀ hq₁
    (qPochhammer_self_ne_zero_of_norm_lt_one hq n) h0 hinv

end LittleQLegendreQCalc

end QCalculus
