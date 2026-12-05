module

public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Sums

/-!
# Generalized GCD Roots, Cohen–Hölder Formula, and Period Norms for Cohen–Ramanujan Sums

This module extends `PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Basic` and
`PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Sums` with the real projection
`PaperLib.Real.cohenRamanujanSum`, the $s$-th root of `PaperLib.Nat.genGcd`, Cohen's closed-form
totient evaluation, exact $\ell^1$ period norms, and Jordan-totient orthogonality identities for
Eckford Cohen's (1949, 1956) generalized Ramanujan sums $c_k^{(s)}(j)$:

1. **Generalized GCD roots and divisor fibers**: defines `PaperLib.Nat.genGcdRoot` ($g_s(m, n)$)
   and `PaperLib.Int.genGcdRoot` as the largest integer $l \ge 1$ with $l^s \mid m$ and
   $l^s \mid n$, proves coprime splitting and power-quotient identities, and establishes the
   divisor-fiber bijection $\#\{1 \le m \le k^s : k / g_s(m, k^s) = d\} = J_s(d)$ for $d \mid k$.
2. **Real Cohen–Ramanujan sums and prime-factorization products**: defines
   `PaperLib.Real.cohenRamanujanSum` as `(PaperLib.Complex.cohenRamanujanSum s r n).re` together
   with integer/complex bridges, periodicity, divisor expansions, coprime multiplicativity,
   prime-power evaluation, and prime-factorization products across `Int`, `Real`, and `Complex`.
3. **Jordan totient divisibility and the Cohen–Hölder formula**: proves $J_s(d) \mid J_s(k)$
   whenever $d \mid k$, establishes Cohen's closed-form identity
   $c_k^{(s)}(j) = \mu(d)\,J_s(k) / J_s(d)$ for $d = k / g_s(j, k^s)$, and characterizes
   $c_k^{(s)}(j) \neq 0 \iff \mathrm{Squarefree}(d)$.
4. **Complete period sum and exact $\ell^1$ norm**: evaluates
   $\sum_{j=1}^{k^s} c_k^{(s)}(j) = \delta_{k, 1}$ and uses the $s$-gcd divisor-fiber partition to
   prove $\sum_{j=1}^{k^s} |c_k^{(s)}(j)| = J_s(k)\,2^{\omega(k)}$ and its power-scaled upper
   bound $J_s(k)\,k^{s(s-1)}\,2^{\omega(k)}$.
5. **Jordan-totient $\ell^2$ orthogonality and composite benchmarks**: specializes
   `PaperLib.Complex.sum_Icc_cohenRamanujanSum_mul` and
   `PaperLib.Int.sum_Icc_cohenRamanujanSum_mul` to Jordan totients, extends orthogonality and
   squared-norm formulas to `Real`, and verifies prime-power and composite benchmarks at $s = 2$
   and $k = 2, 4, 6$.

## Main declarations

- `PaperLib.Nat.genGcdRoot`, `PaperLib.Int.genGcdRoot`, `PaperLib.Nat.div_genGcdRoot_pow_eq`,
  `PaperLib.Nat.card_filter_div_genGcdRoot_eq`: $s$-th root of `PaperLib.Nat.genGcd` and
  divisor-fiber counts.
- `PaperLib.Real.cohenRamanujanSum`, `PaperLib.Real.cohenRamanujanSum_eq_int`,
  `PaperLib.Complex.ofReal_cohenRamanujanSum`, `PaperLib.Complex.norm_cohenRamanujanSum_eq_abs`,
  `PaperLib.Real.cohenRamanujanSum_eq_sum_divisors_div`: real Cohen–Ramanujan sum API and
  divisor-sum bridge.
- `PaperLib.Int.cohenRamanujanSum_eq_prod_primeFactors`,
  `PaperLib.Real.cohenRamanujanSum_eq_prod_primeFactors`,
  `PaperLib.Complex.cohenRamanujanSum_eq_prod_primeFactors`,
  `PaperLib.Int.cohenRamanujanSum_prime_pow_eq_jordanTotient`: prime-factorization products and
  totient specializations.
- `PaperLib.ArithmeticFunction.jordanTotient_dvd_of_dvd`,
  `PaperLib.Int.cohenRamanujanSum_eq_holder`,
  `PaperLib.Int.cohenRamanujanSum_mul_jordanTotient`,
  `PaperLib.Real.cohenRamanujanSum_eq_holder`, `PaperLib.Complex.cohenRamanujanSum_eq_holder`,
  `PaperLib.Int.cohenRamanujanSum_ne_zero_iff`: Jordan totient divisibility, Cohen–Hölder formula,
  and squarefree support criterion.
- `PaperLib.Int.sum_Icc_cohenRamanujanSum`, `PaperLib.Int.sum_Icc_abs_cohenRamanujanSum`,
  `PaperLib.Real.sum_Icc_abs_cohenRamanujanSum`,
  `PaperLib.Complex.sum_Icc_norm_cohenRamanujanSum`: complete period cancellation and exact
  $\ell^1$ norms.
- `PaperLib.Complex.sum_Icc_cohenRamanujanSum_mul_eq_jordanTotient`,
  `PaperLib.Real.sum_Icc_cohenRamanujanSum_mul`,
  `PaperLib.Int.sum_Icc_cohenRamanujanSum_mul_eq_jordanTotient`,
  `PaperLib.Real.sum_Icc_cohenRamanujanSum_sq`,
  `PaperLib.Complex.sum_Icc_norm_cohenRamanujanSum_sq`: Jordan-totient $\ell^2$ orthogonality and
  squared-norm identities.

## References

- E. Cohen, *An extension of Ramanujan's sum*, Duke Math. J. **16** (1949), 85–90,
  `doi:10.1215/s0012-7094-49-01607-5`.
- E. Cohen, *An extension of Ramanujan's sum. III. Connections with totient functions*,
  Duke Math. J. **23** (1956), 623–630, `doi:10.1215/s0012-7094-56-02362-6`.
- P. J. McCarthy, *Introduction to Arithmetical Functions*, Springer, 1986,
  `doi:10.1007/978-1-4613-8620-9`.
-/

public section

namespace PaperLib

/-! ### Generalized GCD Roots and Divisor Fibers -/

namespace Nat

/-- The $s$-th root $g_s(m, n)$ of Cohen's generalized GCD $(m, n)_s$: returns $0$ when $s = 0$
or $m = n = 0$, and otherwise the positive integer $l \ge 1$ satisfying $(m, n)_s = l^s$. -/
noncomputable def genGcdRoot (s m n : ℕ) : ℕ :=
  if h : s = 0 ∨ (m = 0 ∧ n = 0) then 0
  else (Nat.exists_pow_eq_genGcd (Nat.pos_of_ne_zero fun hs ↦ h (Or.inl hs))
    (not_and_or.mp fun hmn ↦ h (Or.inr hmn))).choose

/-- Unfolded definition of `Nat.genGcdRoot`. -/
theorem genGcdRoot_def (s m n : ℕ) :
    genGcdRoot s m n =
      if h : s = 0 ∨ (m = 0 ∧ n = 0) then 0
      else (Nat.exists_pow_eq_genGcd (Nat.pos_of_ne_zero fun hs ↦ h (Or.inl hs))
        (not_and_or.mp fun hmn ↦ h (Or.inr hmn))).choose := by rfl

@[simp]
theorem genGcdRoot_zero_left (m n : ℕ) : genGcdRoot 0 m n = 0 := by
  rw [genGcdRoot_def, dite_eq_left]; exact Or.inl rfl

@[simp]
theorem genGcdRoot_zero_zero (s : ℕ) : genGcdRoot s 0 0 = 0 := by
  rw [genGcdRoot_def, dite_eq_left]; exact Or.inr ⟨rfl, rfl⟩

/-- For $1 \le s$ and all $m, n \in \mathbb{N}$, $g_s(m, n)^s = (m, n)_s$. -/
theorem genGcdRoot_pow {s : ℕ} (hs : 1 ≤ s) (m n : ℕ) :
    genGcdRoot s m n ^ s = genGcd s m n := by
  by_cases h : s = 0 ∨ (m = 0 ∧ n = 0)
  · rcases h with rfl | ⟨rfl, rfl⟩
    · omega
    · simp [Nat.zero_pow (by omega : 0 < s)]
  · rw [genGcdRoot_def, dite_eq_right h]
    exact (Nat.exists_pow_eq_genGcd (Nat.pos_of_ne_zero fun hs0 ↦ h (Or.inl hs0))
      (not_and_or.mp fun hmn ↦ h (Or.inr hmn))).choose_spec.2.symm

/-- Symmetry of `Nat.genGcdRoot`: $g_s(m, n) = g_s(n, m)$. -/
theorem genGcdRoot_comm (s m n : ℕ) : genGcdRoot s m n = genGcdRoot s n m := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · exact Nat.pow_left_injective (n := s) (by omega) (by
      dsimp only
      rw [genGcdRoot_pow (Nat.pos_of_ne_zero hs0), genGcdRoot_pow (Nat.pos_of_ne_zero hs0),
        genGcd_comm])

/-- Positivity of `Nat.genGcdRoot`: for $1 \le s$ and $(m, n) \neq (0, 0)$, $0 < g_s(m, n)$. -/
theorem genGcdRoot_pos {s m n : ℕ} (hs : 1 ≤ s) (hmn : m ≠ 0 ∨ n ≠ 0) :
    0 < genGcdRoot s m n := by
  have h : ¬ (s = 0 ∨ (m = 0 ∧ n = 0)) := by omega
  rw [genGcdRoot_def, dite_eq_right h]
  exact (Nat.exists_pow_eq_genGcd (Nat.pos_of_ne_zero fun hs0 ↦ h (Or.inl hs0))
    (not_and_or.mp fun hm ↦ h (Or.inr hm))).choose_spec.1

/-- Universal divisibility characterization of `Nat.genGcdRoot`: for $1 \le s$,
$d \mid g_s(m, n) \iff d^s \mid m \land d^s \mid n$. -/
theorem dvd_genGcdRoot_iff {s : ℕ} (hs : 1 ≤ s) (m n d : ℕ) :
    d ∣ genGcdRoot s m n ↔ d ^ s ∣ m ∧ d ^ s ∣ n := by
  by_cases hmn : m = 0 ∧ n = 0
  · rcases hmn with ⟨rfl, rfl⟩; simp
  · have hmn' : m ≠ 0 ∨ n ≠ 0 := not_and_or.mp hmn
    rw [← Nat.pow_dvd_pow_iff (by omega : s ≠ 0), genGcdRoot_pow hs, pow_dvd_genGcd_iff hs hmn']

/-- For $1 \le s$ and $m, k \in \mathbb{N}$, $g_s(m, k^s)$ divides $k$. -/
theorem genGcdRoot_dvd_of_pow_right {s : ℕ} (hs : 1 ≤ s) (m k : ℕ) :
    genGcdRoot s m (k ^ s) ∣ k :=
  (Nat.pow_dvd_pow_iff (by omega : s ≠ 0)).mp (genGcdRoot_pow hs m (k ^ s) ▸ genGcd_dvd_right hs)

@[simp]
theorem genGcdRoot_one_right {s : ℕ} (hs : 1 ≤ s) (m : ℕ) : genGcdRoot s m 1 = 1 :=
  Nat.pow_left_injective (n := s) (by omega)
    (by dsimp only; rw [genGcdRoot_pow hs, genGcd_one_right hs, one_pow])

/-- Homogeneous scaling of `Nat.genGcdRoot`: for $1 \le s$ and all $e, m, n \in \mathbb{N}$,
$g_s(e^s m, e^s n) = e\,g_s(m, n)$. -/
theorem genGcdRoot_mul_pow_left {s e m n : ℕ} (hs : 1 ≤ s) :
    genGcdRoot s (e ^ s * m) (e ^ s * n) = e * genGcdRoot s m n := by
  rcases eq_or_ne e 0 with rfl | he0
  · simp [Nat.zero_pow (by omega : 0 < s)]
  by_cases hmn : m = 0 ∧ n = 0
  · rcases hmn with ⟨rfl, rfl⟩
    simp
  · exact Nat.pow_left_injective (n := s) (by omega) (by
      dsimp only
      rw [mul_pow, genGcdRoot_pow hs, genGcdRoot_pow hs,
        genGcd_mul_pow_left hs (Nat.pos_of_ne_zero he0) (not_and_or.mp hmn)])

/-- Characterization of $g_s(m, k^s) = 1$ in terms of $(m, k^s)_s = 1$. -/
theorem genGcdRoot_pow_right_eq_one_iff {s : ℕ} (hs : 1 ≤ s) {m k : ℕ} :
    genGcdRoot s m (k ^ s) = 1 ↔ genGcd s m (k ^ s) = 1 := by
  rw [← genGcdRoot_pow hs m (k ^ s)]
  exact ⟨fun h ↦ by rw [h, one_pow],
    fun h ↦ (Nat.pow_eq_one.mp h).resolve_right (by omega)⟩

/-- Coprime multiplicativity of `Nat.genGcdRoot` in the right modulus for $1 \le s$. -/
theorem genGcdRoot_mul_pow_right_of_coprime {k₁ k₂ : ℕ} (hcop : k₁.Coprime k₂) {s : ℕ}
    (hs : 1 ≤ s) (m : ℕ) :
    genGcdRoot s m ((k₁ * k₂) ^ s) = genGcdRoot s m (k₁ ^ s) * genGcdRoot s m (k₂ ^ s) := by
  rcases eq_or_ne k₁ 0 with rfl | _hk₁0
  · rw [(Nat.coprime_zero_left k₂).mp hcop]
    simp [Nat.zero_pow (by omega : 0 < s), hs]
  rcases eq_or_ne k₂ 0 with rfl | _hk₂0
  · rw [(Nat.coprime_zero_right k₁).mp hcop]
    simp [Nat.zero_pow (by omega : 0 < s), hs]
  set g₁ := genGcdRoot s m (k₁ ^ s)
  set g₂ := genGcdRoot s m (k₂ ^ s)
  set G := genGcdRoot s m ((k₁ * k₂) ^ s)
  have hg₁_dvd : g₁ ∣ k₁ := genGcdRoot_dvd_of_pow_right hs m k₁
  have hg₂_dvd : g₂ ∣ k₂ := genGcdRoot_dvd_of_pow_right hs m k₂
  have hcop_g : g₁.Coprime g₂ := hcop.coprime_dvd_left hg₁_dvd |>.coprime_dvd_right hg₂_dvd
  refine Nat.dvd_antisymm ?_ ?_
  · have hG_dvd : G ∣ k₁ * k₂ := genGcdRoot_dvd_of_pow_right hs m (k₁ * k₂)
    have hsplit : G.gcd k₁ * G.gcd k₂ = G :=
      (hcop.gcd_mul G).symm.trans (Nat.gcd_eq_left hG_dvd)
    have h1 : G.gcd k₁ ∣ g₁ := by
      rw [dvd_genGcdRoot_iff hs]
      have hGa : (G.gcd k₁) ^ s ∣ G ^ s := pow_dvd_pow_of_dvd (Nat.gcd_dvd_left G k₁) s
      exact ⟨hGa.trans ((dvd_genGcdRoot_iff hs m ((k₁ * k₂) ^ s) G).mp dvd_rfl).1,
        pow_dvd_pow_of_dvd (Nat.gcd_dvd_right G k₁) s⟩
    have h2 : G.gcd k₂ ∣ g₂ := by
      rw [dvd_genGcdRoot_iff hs]
      have hGb : (G.gcd k₂) ^ s ∣ G ^ s := pow_dvd_pow_of_dvd (Nat.gcd_dvd_left G k₂) s
      exact ⟨hGb.trans ((dvd_genGcdRoot_iff hs m ((k₁ * k₂) ^ s) G).mp dvd_rfl).1,
        pow_dvd_pow_of_dvd (Nat.gcd_dvd_right G k₂) s⟩
    rw [← hsplit]
    exact mul_dvd_mul h1 h2
  · rw [dvd_genGcdRoot_iff hs, mul_pow]
    have hm1 : g₁ ^ s ∣ m := ((dvd_genGcdRoot_iff hs m (k₁ ^ s) g₁).mp dvd_rfl).1
    have hm2 : g₂ ^ s ∣ m := ((dvd_genGcdRoot_iff hs m (k₂ ^ s) g₂).mp dvd_rfl).1
    refine ⟨(hcop_g.pow s s).mul_dvd_of_dvd_of_dvd hm1 hm2, ?_⟩
    rw [mul_pow]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hg₁_dvd s) (pow_dvd_pow_of_dvd hg₂_dvd s)

/-- For $1 \le s$, $1 \le k$, and $m \in \mathbb{N}$, the complementary divisor
$d = k / g_s(m, k^s)$ satisfies $d^s = k^s / (m, k^s)_s$. -/
theorem div_genGcdRoot_pow_eq {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (m : ℕ) :
    (k / genGcdRoot s m (k ^ s)) ^ s = k ^ s / genGcd s m (k ^ s) := by
  have hg_dvd : genGcdRoot s m (k ^ s) ∣ k := genGcdRoot_dvd_of_pow_right hs m k
  have hg_pos : 0 < genGcdRoot s m (k ^ s) := Nat.pos_of_dvd_of_pos hg_dvd hk
  rw [← genGcdRoot_pow hs m (k ^ s)]
  exact (Nat.div_eq_of_eq_mul_left (pow_pos hg_pos s)
    (by rw [← mul_pow, Nat.div_mul_cancel hg_dvd])).symm

/-- For $1 \le s$, $1 \le k$, and $m \in \mathbb{N}$, $k / g_s(m, k^s) \in k.\mathrm{divisors}$. -/
theorem div_genGcdRoot_mem_divisors {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (m : ℕ) :
    k / genGcdRoot s m (k ^ s) ∈ k.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (genGcdRoot_dvd_of_pow_right hs m k), by omega⟩

/-- **Divisor-fiber bijection for $s$-reduced residues**: for $1 \le s$, $1 \le k$, and $d \mid k$,
multiplication by $(k / d)^s$ bijects $\{1 \le q \le d^s : (q, d^s)_s = 1\}$ onto
$\{1 \le m \le k^s : k / g_s(m, k^s) = d\}$. -/
theorem bijOn_mul_pow_div_genGcd_filter {s k d : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (hd : d ∣ k) :
    Set.BijOn (fun q ↦ (k / d) ^ s * q)
      ↑((Finset.Icc 1 (d ^ s)).filter (fun q ↦ genGcd s q (d ^ s) = 1))
      ↑((Finset.Icc 1 (k ^ s)).filter (fun m ↦ k / genGcdRoot s m (k ^ s) = d)) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hk
  have hg_pos : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hd) hd_pos
  have hgs_pos : 0 < (k / d) ^ s := pow_pos hg_pos s
  have hkds : (k / d) ^ s * d ^ s = k ^ s := by rw [← mul_pow, Nat.div_mul_cancel hd]
  refine ⟨?_, fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hgs_pos h, ?_⟩
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    have hgcd : genGcd s ((k / d) ^ s * q) (k ^ s) = (k / d) ^ s := by
      rw [← hkds, genGcd_mul_pow_left hs hg_pos (Or.inr (pow_pos hd_pos s).ne'), hq.2, mul_one]
    have hroot : genGcdRoot s ((k / d) ^ s * q) (k ^ s) = k / d :=
      Nat.pow_left_injective (n := s) (by omega)
        (by dsimp only; rw [genGcdRoot_pow hs, hgcd])
    exact ⟨⟨(Nat.le_mul_of_pos_left _ hgs_pos).trans' hq.1.1,
      (Nat.mul_le_mul_left _ hq.1.2).trans_eq hkds⟩,
      by rw [hroot, Nat.div_div_self hd (by omega)]⟩
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
    have hg_eq : k / d = genGcdRoot s m (k ^ s) := by
      rw [← hm.2, Nat.div_div_self (genGcdRoot_dvd_of_pow_right hs m k) (by omega)]
    have hm_dvd : (k / d) ^ s ∣ m :=
      hg_eq ▸ genGcdRoot_pow hs m (k ^ s) ▸ genGcd_dvd_left hs
    have hmul : (k / d) ^ s * (m / (k / d) ^ s) = m := Nat.mul_div_cancel' hm_dvd
    refine ⟨m / (k / d) ^ s, ?_, hmul⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, Nat.le_of_mul_le_mul_left (by rw [hmul, hkds]; exact hm.1.2) hgs_pos⟩, ?_⟩
    · by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul; omega
    · have hgcd : (k / d) ^ s * genGcd s (m / (k / d) ^ s) (d ^ s) = (k / d) ^ s := by
        rw [← genGcd_mul_pow_left hs hg_pos (Or.inr (pow_pos hd_pos s).ne'), hmul, hkds,
          ← genGcdRoot_pow hs, ← hg_eq]
      exact Nat.eq_of_mul_eq_mul_left hgs_pos (hgcd.trans (mul_one _).symm)

/-- For $1 \le s$, $1 \le k$, and $d \mid k$, the $s$-gcd divisor fiber
$\{1 \le m \le k^s : k / g_s(m, k^s) = d\}$ has cardinality $J_s(d)$. -/
theorem card_filter_div_genGcdRoot_eq {s k d : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (hd : d ∣ k) :
    ((Finset.Icc 1 (k ^ s)).filter (fun m ↦ k / genGcdRoot s m (k ^ s) = d)).card =
      ArithmeticFunction.jordanTotient s d := by
  have himg : ((Finset.Icc 1 (d ^ s)).filter (fun q ↦ genGcd s q (d ^ s) = 1)).image
      (fun q ↦ (k / d) ^ s * q) =
      (Finset.Icc 1 (k ^ s)).filter (fun m ↦ k / genGcdRoot s m (k ^ s) = d) := by
    rw [← Finset.coe_inj, Finset.coe_image]
    exact (bijOn_mul_pow_div_genGcd_filter hs hk hd).image_eq
  rw [← himg, Finset.card_image_of_injOn (bijOn_mul_pow_div_genGcd_filter hs hk hd).injOn,
    ← ArithmeticFunction.kleeTotient_pow_eq_jordanTotient hs d,
    ArithmeticFunction.kleeTotient_apply, ite_eq_right (by omega)]

end Nat

namespace Int

/-- Integer-argument $s$-th root $g_s(j, b) := g_s(|j|, b)$ of Cohen's generalized GCD. -/
noncomputable def genGcdRoot (s : ℕ) (j : ℤ) (b : ℕ) : ℕ :=
  Nat.genGcdRoot s j.natAbs b

/-- Unfolded definition of `Int.genGcdRoot`. -/
theorem genGcdRoot_def (s : ℕ) (j : ℤ) (b : ℕ) :
    genGcdRoot s j b = Nat.genGcdRoot s j.natAbs b := by rfl

@[simp]
theorem genGcdRoot_natCast (s a b : ℕ) : genGcdRoot s (a : ℤ) b = Nat.genGcdRoot s a b := by
  simp [genGcdRoot_def]

@[simp]
theorem genGcdRoot_neg (s : ℕ) (j : ℤ) (b : ℕ) : genGcdRoot s (-j) b = genGcdRoot s j b := by
  simp [genGcdRoot_def]

/-- For $1 \le s$, $j \in \mathbb{Z}$, and $k \in \mathbb{N}$, $g_s(j, k^s)$ divides $k$. -/
theorem genGcdRoot_dvd_of_pow_right {s : ℕ} (hs : 1 ≤ s) (j : ℤ) (k : ℕ) :
    genGcdRoot s j (k ^ s) ∣ k :=
  Nat.genGcdRoot_dvd_of_pow_right hs j.natAbs k

/-- Coprime multiplicativity of `Int.genGcdRoot` in the right modulus for $1 \le s$. -/
theorem genGcdRoot_mul_pow_right_of_coprime {k₁ k₂ : ℕ} (hcop : k₁.Coprime k₂) {s : ℕ}
    (hs : 1 ≤ s) (j : ℤ) :
    genGcdRoot s j ((k₁ * k₂) ^ s) = genGcdRoot s j (k₁ ^ s) * genGcdRoot s j (k₂ ^ s) :=
  Nat.genGcdRoot_mul_pow_right_of_coprime hcop hs j.natAbs

/-- For $1 \le s$, $1 \le k$, and $j \in \mathbb{Z}$,
$(k / g_s(j, k^s))^s = k^s / (|j|, k^s)_s$. -/
theorem div_genGcdRoot_pow_eq {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (j : ℤ) :
    (k / genGcdRoot s j (k ^ s)) ^ s = k ^ s / Nat.genGcd s j.natAbs (k ^ s) :=
  Nat.div_genGcdRoot_pow_eq hs hk j.natAbs

end Int

/-! ### Real Cohen–Ramanujan Sums and Prime-Factorization Products -/

namespace Int

open scoped ArithmeticFunction.Moebius

/-- Inverted divisor-sum representation of `Int.cohenRamanujanSum` for $1 \le s$:
$c_r^{s,\mathbb{Z}}(n) = \sum_{d \mid r,\, (r/d)^s \mid n} \mu(d)\,(r/d)^s$. -/
theorem cohenRamanujanSum_eq_sum_divisors_div {s : ℕ} (hs : 1 ≤ s) (r : ℕ) (n : ℤ) :
    cohenRamanujanSum s r n =
      ∑ d ∈ r.divisors.filter (fun d ↦ (((r / d) ^ s : ℕ) : ℤ) ∣ n),
        μ d * (((r / d) ^ s : ℕ) : ℤ) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rw [cohenRamanujanSum_def, ite_eq_right (by omega), Finset.sum_filter, Finset.sum_filter,
      ← Nat.sum_div_divisors r
        (fun d ↦ if ((d ^ s : ℕ) : ℤ) ∣ n then μ (r / d) * ((d ^ s : ℕ) : ℤ) else 0)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hr0]

end Int

namespace Real

open scoped ArithmeticFunction.Moebius

/-- The real Cohen–Ramanujan sum $c_r^{s,\mathbb{R}}(n) := \mathrm{Re}\,c_r^s(n) \in \mathbb{R}$.
-/
noncomputable def cohenRamanujanSum (s r : ℕ) (n : ℤ) : ℝ :=
  (Complex.cohenRamanujanSum s r n).re

/-- Definitional expansion of `Real.cohenRamanujanSum`. -/
theorem cohenRamanujanSum_def (s r : ℕ) (n : ℤ) :
    cohenRamanujanSum s r n = (Complex.cohenRamanujanSum s r n).re := by rfl

/-- Integrality bridge: `Real.cohenRamanujanSum s r n` equals `Int.cohenRamanujanSum s r n`
coerced to $\mathbb{R}$. -/
theorem cohenRamanujanSum_eq_int (s r : ℕ) (n : ℤ) :
    cohenRamanujanSum s r n = (Int.cohenRamanujanSum s r n : ℝ) := by
  rw [cohenRamanujanSum_def, Complex.cohenRamanujanSum_eq_int, Complex.intCast_re]

@[simp]
theorem cohenRamanujanSum_zero_left (r : ℕ) (n : ℤ) : cohenRamanujanSum 0 r n = 0 := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_zero_left, Int.cast_zero]

@[simp]
theorem cohenRamanujanSum_zero_right (s : ℕ) (n : ℤ) : cohenRamanujanSum s 0 n = 0 := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_zero_right, Int.cast_zero]

@[simp]
theorem cohenRamanujanSum_one_middle {s : ℕ} (hs : 1 ≤ s) (n : ℤ) :
    cohenRamanujanSum s 1 n = 1 := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_one_middle hs, Int.cast_one]

@[simp]
theorem cohenRamanujanSum_neg_right (s r : ℕ) (n : ℤ) :
    cohenRamanujanSum s r (-n) = cohenRamanujanSum s r n := by
  rw [cohenRamanujanSum_eq_int, cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_neg_right]

/-- $r^s$-periodicity of `Real.cohenRamanujanSum`:
$c_r^{s,\mathbb{R}}(n + m r^s) = c_r^{s,\mathbb{R}}(n)$. -/
theorem cohenRamanujanSum_add_mul_right (s r : ℕ) (n m : ℤ) :
    cohenRamanujanSum s r (n + m * ((r ^ s : ℕ) : ℤ)) = cohenRamanujanSum s r n := by
  rw [cohenRamanujanSum_eq_int, cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_add_mul_right]

/-- Period shift of `Real.cohenRamanujanSum` by $r^s$. -/
theorem cohenRamanujanSum_add_pow (s r : ℕ) (n : ℤ) :
    cohenRamanujanSum s r (n + (r : ℤ) ^ s) = cohenRamanujanSum s r n := by
  have h := cohenRamanujanSum_add_mul_right s r n 1
  rwa [one_mul, Nat.cast_pow] at h

/-- `Real.cohenRamanujanSum s r` is periodic with period $r^s$. -/
theorem cohenRamanujanSum_periodic (s r : ℕ) :
    Function.Periodic (cohenRamanujanSum s r) ((r : ℤ) ^ s) :=
  cohenRamanujanSum_add_pow s r

/-- Residue invariance of `Real.cohenRamanujanSum s r` modulo $r^s$. -/
theorem cohenRamanujanSum_emod (s r : ℕ) (n : ℤ) :
    cohenRamanujanSum s r (n % (r : ℤ) ^ s) = cohenRamanujanSum s r n := by
  conv_rhs => rw [← Int.emod_add_mul_ediv n ((r : ℤ) ^ s)]
  rw [mul_comm ((r : ℤ) ^ s), ← Nat.cast_pow, cohenRamanujanSum_add_mul_right]

/-- Evaluation at $n = 0$: `Real.cohenRamanujanSum s r 0` equals $\Phi_s(r^s)$. -/
theorem cohenRamanujanSum_zero_arg (s r : ℕ) :
    cohenRamanujanSum s r 0 = (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_zero_right_arg, Int.cast_natCast]

/-- Evaluation at $n = 0$ for $1 \le s$ in terms of Jordan's totient $J_s(r)$. -/
theorem cohenRamanujanSum_zero_arg_eq_jordanTotient {s : ℕ} (hs : 1 ≤ s) (r : ℕ) :
    cohenRamanujanSum s r 0 = (ArithmeticFunction.jordanTotient s r : ℝ) := by
  rw [cohenRamanujanSum_zero_arg, ArithmeticFunction.kleeTotient_pow_eq_jordanTotient hs]

/-- Inverted divisor-sum representation of `Real.cohenRamanujanSum` for $1 \le s$:
$c_r^{s,\mathbb{R}}(n) = \sum_{d \mid r,\, (r/d)^s \mid n} \mu(d)\,(r/d)^s$. -/
theorem cohenRamanujanSum_eq_sum_divisors_div {s : ℕ} (hs : 1 ≤ s) (r : ℕ) (n : ℤ) :
    cohenRamanujanSum s r n =
      ∑ d ∈ r.divisors.filter (fun d ↦ (((r / d) ^ s : ℕ) : ℤ) ∣ n),
        (μ d : ℝ) * (((r / d) ^ s : ℕ) : ℝ) := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_eq_sum_divisors_div hs]; push_cast; rfl

/-- Coprime multiplicativity in the modulus for `Real.cohenRamanujanSum`. -/
theorem cohenRamanujanSum_mul_of_coprime {s r₁ r₂ : ℕ} (hr : Nat.Coprime r₁ r₂) (n : ℤ) :
    cohenRamanujanSum s (r₁ * r₂) n =
      cohenRamanujanSum s r₁ n * cohenRamanujanSum s r₂ n := by
  simp only [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_mul_of_coprime hr, Int.cast_mul]

/-- Prime-power modulus evaluation of `Real.cohenRamanujanSum`. -/
theorem cohenRamanujanSum_prime_pow {s p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (n : ℤ) :
    cohenRamanujanSum s (p ^ k) n =
      if ((p ^ (k * s) : ℕ) : ℤ) ∣ n then
        ((p ^ ((k - 1) * s) : ℕ) : ℝ) * (((p ^ s : ℕ) : ℝ) - 1)
      else if ((p ^ ((k - 1) * s) : ℕ) : ℤ) ∣ n then
        -((p ^ ((k - 1) * s) : ℕ) : ℝ)
      else 0 := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_prime_pow hp hk n]
  split_ifs <;> push_cast <;> rfl

/-- Prime modulus evaluation of `Real.cohenRamanujanSum`. -/
theorem cohenRamanujanSum_prime {s p : ℕ} (hp : p.Prime) (n : ℤ) :
    cohenRamanujanSum s p n = if ((p ^ s : ℕ) : ℤ) ∣ n then ((p ^ s : ℕ) : ℝ) - 1 else -1 := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_prime hp n]
  split_ifs <;> push_cast <;> rfl

/-- On any $s$-power-free integer $k$, `Real.cohenRamanujanSum s r k` evaluates to $\mu(r)$. -/
theorem cohenRamanujanSum_isPowerFree {s r k : ℕ} (hs : 1 ≤ s) (hk : Nat.IsPowerFree s k) :
    cohenRamanujanSum s r k = (μ r : ℝ) := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_isPowerFree hs hk]

end Real

namespace Complex

/-- Coercing `Real.cohenRamanujanSum` to $\mathbb{C}$ recovers `Complex.cohenRamanujanSum`. -/
theorem ofReal_cohenRamanujanSum (s r : ℕ) (n : ℤ) :
    (Real.cohenRamanujanSum s r n : ℂ) = cohenRamanujanSum s r n :=
  Complex.ofReal_cohenRamanujanSum_re s r n

/-- The complex norm of `Complex.cohenRamanujanSum` equals `|Real.cohenRamanujanSum|`. -/
theorem norm_cohenRamanujanSum_eq_abs (s r : ℕ) (n : ℤ) :
    ‖cohenRamanujanSum s r n‖ = |Real.cohenRamanujanSum s r n| := by
  rw [← ofReal_cohenRamanujanSum, _root_.Complex.norm_real, Real.norm_eq_abs]

end Complex

namespace Int

private def cohenArithFun (s : ℕ) (j : ℤ) : ArithmeticFunction ℤ where
  toFun k := cohenRamanujanSum s k j
  map_zero' := cohenRamanujanSum_zero_right s j

private lemma isMultiplicative_cohenArithFun {s : ℕ} (hs : 1 ≤ s) (j : ℤ) :
    (cohenArithFun s j).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨cohenRamanujanSum_one_middle hs j, fun {m n} _ _ hmn ↦ ?_⟩
  exact cohenRamanujanSum_mul_of_coprime hmn j

/-- **Prime-factorization product for `Int.cohenRamanujanSum`**: for $1 \le s$, $1 \le k$, and
$j \in \mathbb{Z}$, $c_k^{(s), \mathbb{Z}}(j) =
\prod_{p \mid k} c_{p^{v_p(k)}}^{(s), \mathbb{Z}}(j)$. -/
theorem cohenRamanujanSum_eq_prod_primeFactors {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (j : ℤ) :
    cohenRamanujanSum s k j =
      ∏ p ∈ k.primeFactors, cohenRamanujanSum s (p ^ k.factorization p) j := by
  have hk0 : k ≠ 0 := by omega
  have h := (isMultiplicative_cohenArithFun hs j).multiplicative_factorization _ hk0
  simpa only [cohenArithFun, ArithmeticFunction.coe_mk, Finsupp.prod,
    Nat.support_factorization] using h

/-- When $p^{as} \mid j$ ($p$ prime, $1 \le a$), `Int.cohenRamanujanSum s (p ^ a) j`
evaluates to Jordan's totient $J_s(p^a)$. -/
theorem cohenRamanujanSum_prime_pow_eq_jordanTotient {s p a : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) {j : ℤ} (hdvd : ((p ^ (s * a) : ℕ) : ℤ) ∣ j) :
    cohenRamanujanSum s (p ^ a) j = (ArithmeticFunction.jordanTotient s (p ^ a) : ℤ) := by
  rw [mul_comm s a] at hdvd
  rw [cohenRamanujanSum_prime_pow hp ha j, ite_eq_left hdvd,
    ArithmeticFunction.jordanTotient_apply_prime_pow hp (by omega)]
  have hp1 : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
  rw [Nat.cast_mul, Nat.cast_sub hp1]
  push_cast
  ring

end Int

namespace Real

/-- **Prime-factorization product for `Real.cohenRamanujanSum`**: for $1 \le s$, $1 \le k$, and
$j \in \mathbb{Z}$, $c_k^{(s), \mathbb{R}}(j) =
\prod_{p \mid k} c_{p^{v_p(k)}}^{(s), \mathbb{R}}(j)$. -/
theorem cohenRamanujanSum_eq_prod_primeFactors {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (j : ℤ) :
    cohenRamanujanSum s k j =
      ∏ p ∈ k.primeFactors, cohenRamanujanSum s (p ^ k.factorization p) j := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_eq_prod_primeFactors hs hk j, Int.cast_prod]
  exact Finset.prod_congr rfl fun p _ ↦ (cohenRamanujanSum_eq_int s (p ^ k.factorization p) j).symm

/-- When $p^{as} \mid j$ ($p$ prime, $1 \le a$), `Real.cohenRamanujanSum s (p ^ a) j`
evaluates to $J_s(p^a)$. -/
theorem cohenRamanujanSum_prime_pow_eq_jordanTotient {s p a : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) {j : ℤ} (hdvd : ((p ^ (s * a) : ℕ) : ℤ) ∣ j) :
    cohenRamanujanSum s (p ^ a) j = (ArithmeticFunction.jordanTotient s (p ^ a) : ℝ) := by
  rw [cohenRamanujanSum_eq_int,
    Int.cohenRamanujanSum_prime_pow_eq_jordanTotient hp ha hdvd, Int.cast_natCast]

end Real

namespace Complex

/-- **Prime-factorization product for `Complex.cohenRamanujanSum`**: for $1 \le s$, $1 \le k$, and
$j \in \mathbb{Z}$, $c_k^{(s)}(j) = \prod_{p \mid k} c_{p^{v_p(k)}}^{(s)}(j)$. -/
theorem cohenRamanujanSum_eq_prod_primeFactors {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (j : ℤ) :
    cohenRamanujanSum s k j =
      ∏ p ∈ k.primeFactors, cohenRamanujanSum s (p ^ k.factorization p) j := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_eq_prod_primeFactors hs hk j, Int.cast_prod]
  exact Finset.prod_congr rfl fun p _ ↦ (cohenRamanujanSum_eq_int s (p ^ k.factorization p) j).symm

/-- When $p^{as} \mid j$ ($p$ prime, $1 \le a$), `Complex.cohenRamanujanSum s (p ^ a) j`
evaluates to $J_s(p^a)$. -/
theorem cohenRamanujanSum_prime_pow_eq_jordanTotient {s p a : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) {j : ℤ} (hdvd : ((p ^ (s * a) : ℕ) : ℤ) ∣ j) :
    cohenRamanujanSum s (p ^ a) j = (ArithmeticFunction.jordanTotient s (p ^ a) : ℂ) := by
  rw [cohenRamanujanSum_eq_int,
    Int.cohenRamanujanSum_prime_pow_eq_jordanTotient hp ha hdvd, Int.cast_natCast]

end Complex

/-! ### Jordan Totient Divisibility and the Cohen–Hölder Formula -/

namespace ArithmeticFunction

open _root_.ArithmeticFunction

/-- **Divisibility of Jordan totients**: whenever $d \mid k$ in $\mathbb{N}$, $J_s(d)$ divides
$J_s(k)$ in $\mathbb{N}$ for every $s \in \mathbb{N}$. -/
theorem jordanTotient_dvd_of_dvd {s d k : ℕ} (hd : d ∣ k) :
    jordanTotient s d ∣ jordanTotient s k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [jordanTotient_zero]; exact dvd_zero _
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hk0 hd
  rcases eq_or_ne s 0 with rfl | _hs0
  · rw [jordanTotient_zero_left]
    rcases eq_or_ne d 1 with rfl | hd1
    · rw [ArithmeticFunction.one_apply, ite_eq_left rfl]; exact one_dvd _
    · have hk1 : k ≠ 1 := fun hk1 ↦ hd1 (Nat.eq_one_of_dvd_one (hk1 ▸ hd))
      rw [one_apply_ne hd1, one_apply_ne hk1]
  · rw [(isMultiplicative_jordanTotient s).multiplicative_factorization _ hd0,
      (isMultiplicative_jordanTotient s).multiplicative_factorization _ hk0,
      Finsupp.prod, Finsupp.prod, Nat.support_factorization, Nat.support_factorization]
    have hsub : d.primeFactors ⊆ k.primeFactors := Nat.primeFactors_mono hd hk0
    rw [← Finset.prod_sdiff hsub]
    refine dvd_mul_of_dvd_right (Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_) _
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hvd_ne : d.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have hvk_ne : k.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (hsub hp)
    have hv_le : d.factorization p ≤ k.factorization p :=
      (Nat.factorization_le_iff_dvd hd0 hk0).mpr hd p
    rw [jordanTotient_apply_prime_pow hp_prime hvd_ne,
      jordanTotient_apply_prime_pow hp_prime hvk_ne]
    exact mul_dvd_mul (Nat.pow_dvd_pow p (Nat.mul_le_mul_left s (by omega))) dvd_rfl

end ArithmeticFunction

namespace Int

open scoped ArithmeticFunction.Moebius

private noncomputable def cohenHolderArithFun (s : ℕ) (j : ℤ) : ArithmeticFunction ℤ where
  toFun n :=
    if n = 0 then 0
    else μ (n / genGcdRoot s j (n ^ s)) *
      ((ArithmeticFunction.jordanTotient s n /
        ArithmeticFunction.jordanTotient s (n / genGcdRoot s j (n ^ s)) : ℕ) : ℤ)
  map_zero' := rfl

private lemma isMultiplicative_cohenHolderArithFun {s : ℕ} (hs : 1 ≤ s) (j : ℤ) :
    (cohenHolderArithFun s j).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, fun {m n} hm hn hmn ↦ ?_⟩
  · simp only [cohenHolderArithFun, ArithmeticFunction.coe_mk, one_ne_zero, ↓reduceIte, one_pow,
      genGcdRoot_def, Nat.genGcdRoot_one_right hs, Nat.div_one,
      ArithmeticFunction.moebius_apply_one, ArithmeticFunction.jordanTotient_one, one_mul,
      Nat.cast_one]
  · have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
    have hgm : genGcdRoot s j (m ^ s) ∣ m := genGcdRoot_dvd_of_pow_right hs j m
    have hgn : genGcdRoot s j (n ^ s) ∣ n := genGcdRoot_dvd_of_pow_right hs j n
    set dm := m / genGcdRoot s j (m ^ s)
    set dn := n / genGcdRoot s j (n ^ s)
    have hdm_dvd : dm ∣ m := Nat.div_dvd_of_dvd hgm
    have hdn_dvd : dn ∣ n := Nat.div_dvd_of_dvd hgn
    have hdiv_mul : (m * n) / genGcdRoot s j ((m * n) ^ s) = dm * dn := by
      rw [genGcdRoot_mul_pow_right_of_coprime hmn hs j, Nat.div_mul_div_comm hgm hgn]
    have hcop_d : dm.Coprime dn := hmn.of_dvd hdm_dvd hdn_dvd
    have hmu : μ (dm * dn) = μ dm * μ dn :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_d
    have hJ : ArithmeticFunction.jordanTotient s (m * n) /
        ArithmeticFunction.jordanTotient s (dm * dn) =
        (ArithmeticFunction.jordanTotient s m / ArithmeticFunction.jordanTotient s dm) *
          (ArithmeticFunction.jordanTotient s n / ArithmeticFunction.jordanTotient s dn) := by
      rw [(ArithmeticFunction.isMultiplicative_jordanTotient s).map_mul_of_coprime hmn,
        (ArithmeticFunction.isMultiplicative_jordanTotient s).map_mul_of_coprime hcop_d,
        Nat.div_mul_div_comm (ArithmeticFunction.jordanTotient_dvd_of_dvd hdm_dvd)
          (ArithmeticFunction.jordanTotient_dvd_of_dvd hdn_dvd)]
    dsimp only [cohenHolderArithFun, ArithmeticFunction.coe_mk]
    rw [ite_eq_right hm, ite_eq_right hn, ite_eq_right hmn0, hdiv_mul, hmu, hJ]
    push_cast
    ring

private lemma cohenArithFun_prime_pow_eq_cohenHolder {s : ℕ} (hs : 1 ≤ s) (j : ℤ)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    cohenArithFun s j (p ^ a) = cohenHolderArithFun s j (p ^ a) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp only [pow_zero, (isMultiplicative_cohenArithFun hs j).map_one,
      (isMultiplicative_cohenHolderArithFun hs j).map_one]
  have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
  have hpa_ne : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
  have hg_dvd : genGcdRoot s j ((p ^ a) ^ s) ∣ p ^ a :=
    genGcdRoot_dvd_of_pow_right hs j (p ^ a)
  obtain ⟨b, hb_le, hg_eq⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd
  have hdvd_iff : ∀ r ≤ a, ((p ^ (r * s) : ℕ) : ℤ) ∣ j ↔ r ≤ b := fun r hr ↦ by
    rw [Int.ofNat_dvd_left, pow_mul]
    have hright : (p ^ r) ^ s ∣ (p ^ a) ^ s := pow_dvd_pow_of_dvd (Nat.pow_dvd_pow p hr) s
    have hiff := Nat.dvd_genGcdRoot_iff hs j.natAbs ((p ^ a) ^ s) (p ^ r)
    rw [← genGcdRoot_def, hg_eq, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hiff
    exact ⟨fun h ↦ hiff.mpr ⟨h, hright⟩, fun h ↦ (hiff.mp h).1⟩
  have hL : cohenArithFun s j (p ^ a) = cohenRamanujanSum s (p ^ a) j := rfl
  have hR : cohenHolderArithFun s j (p ^ a) =
      μ (p ^ (a - b)) * ((ArithmeticFunction.jordanTotient s (p ^ a) /
        ArithmeticFunction.jordanTotient s (p ^ (a - b)) : ℕ) : ℤ) := by
    simp only [cohenHolderArithFun, ArithmeticFunction.coe_mk, ite_eq_right hpa_ne, hg_eq,
      Nat.pow_div hb_le hp.pos]
  rw [hL, hR]
  rcases Nat.lt_or_eq_of_le hb_le with hb_lt | rfl
  · rcases Nat.lt_or_eq_of_le (Nat.add_one_le_iff.mpr hb_lt) with hb_lt2 | ha_eq
    · have hnd1 : ¬ ((p ^ (a * s) : ℕ) : ℤ) ∣ j := by rw [hdvd_iff a le_rfl]; omega
      have hnd2 : ¬ ((p ^ ((a - 1) * s) : ℕ) : ℤ) ∣ j := by
        rw [hdvd_iff (a - 1) (Nat.sub_le a 1)]; omega
      rw [cohenRamanujanSum_prime_pow hp ha j, ite_eq_right hnd1, ite_eq_right hnd2,
        ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega),
        zero_mul]
    · subst ha_eq
      have hnd1 : ¬ ((p ^ ((b + 1) * s) : ℕ) : ℤ) ∣ j := by rw [hdvd_iff (b + 1) le_rfl]; omega
      have hd2 : ((p ^ ((b + 1 - 1) * s) : ℕ) : ℤ) ∣ j := by
        rw [hdvd_iff (b + 1 - 1) (Nat.sub_le _ 1)]; omega
      have hps_pos : 0 < p ^ s - 1 :=
        Nat.sub_pos_of_lt (one_lt_pow₀ hp.one_lt (by omega))
      rw [cohenRamanujanSum_prime_pow hp ha j, ite_eq_right hnd1, ite_eq_left hd2,
        Nat.add_sub_cancel_left, pow_one, ArithmeticFunction.moebius_apply_prime hp,
        ArithmeticFunction.jordanTotient_apply_prime_pow hp ha0,
        ArithmeticFunction.jordanTotient_apply_prime hp, Nat.add_sub_cancel,
        Nat.mul_div_cancel _ hps_pos]
      push_cast
      ring
  · have hd1 : ((p ^ (s * b) : ℕ) : ℤ) ∣ j := by
      rw [mul_comm s b]; exact (hdvd_iff b le_rfl).mpr le_rfl
    rw [cohenRamanujanSum_prime_pow_eq_jordanTotient hp ha hd1, Nat.sub_self, pow_zero,
      ArithmeticFunction.moebius_apply_one, ArithmeticFunction.jordanTotient_one, Nat.div_one,
      one_mul]

private lemma cohenArithFun_eq_cohenHolderArithFun {s : ℕ} (hs : 1 ≤ s) (j : ℤ) :
    cohenArithFun s j = cohenHolderArithFun s j :=
  (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
    (cohenArithFun s j) (isMultiplicative_cohenArithFun hs j)
    (cohenHolderArithFun s j) (isMultiplicative_cohenHolderArithFun hs j)).mpr
    fun p a hp ↦ cohenArithFun_prime_pow_eq_cohenHolder hs j (p := p) hp a

/-- **Cohen–Hölder formula over $\mathbb{Z}$**: for $1 \le s$, $1 \le k$, and $j \in \mathbb{Z}$,
writing $d = k / g_s(j, k^s)$, we have $c_k^{(s), \mathbb{Z}}(j) = \mu(d)\,(J_s(k) / J_s(d))$,
where $J_s(d) \mid J_s(k)$ in $\mathbb{N}$. -/
theorem cohenRamanujanSum_eq_holder {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (j : ℤ) :
    cohenRamanujanSum s k j =
      ArithmeticFunction.moebius (k / genGcdRoot s j (k ^ s)) *
        ((ArithmeticFunction.jordanTotient s k /
          ArithmeticFunction.jordanTotient s (k / genGcdRoot s j (k ^ s)) : ℕ) : ℤ) := by
  have hk0 : k ≠ 0 := by omega
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f k)
    (cohenArithFun_eq_cohenHolderArithFun hs j)
  simpa only [cohenArithFun, cohenHolderArithFun, ArithmeticFunction.coe_mk,
    ite_eq_right hk0] using h

/-- **Cleared-denominator Cohen–Hölder identity over $\mathbb{Z}$**: for $1 \le s$, $1 \le k$, and
$j \in \mathbb{Z}$, $c_k^{(s), \mathbb{Z}}(j)\,J_s(k / g_s(j, k^s)) =
J_s(k)\,\mu(k / g_s(j, k^s))$. -/
theorem cohenRamanujanSum_mul_jordanTotient {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (j : ℤ) :
    cohenRamanujanSum s k j *
        (ArithmeticFunction.jordanTotient s (k / genGcdRoot s j (k ^ s)) : ℤ) =
      (ArithmeticFunction.jordanTotient s k : ℤ) *
        ArithmeticFunction.moebius (k / genGcdRoot s j (k ^ s)) := by
  have hd_dvd : k / genGcdRoot s j (k ^ s) ∣ k :=
    Nat.div_dvd_of_dvd (genGcdRoot_dvd_of_pow_right hs j k)
  have hJ_dvd : ArithmeticFunction.jordanTotient s (k / genGcdRoot s j (k ^ s)) ∣
      ArithmeticFunction.jordanTotient s k := ArithmeticFunction.jordanTotient_dvd_of_dvd hd_dvd
  rw [cohenRamanujanSum_eq_holder hs hk j, mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hJ_dvd,
    mul_comm]

/-- **Non-vanishing criterion for `Int.cohenRamanujanSum`**: for $1 \le s$, $1 \le k$, and
$j \in \mathbb{Z}$, $c_k^{(s), \mathbb{Z}}(j) \neq 0$ if and only if $k / g_s(j, k^s)$ is
squarefree. -/
theorem cohenRamanujanSum_ne_zero_iff {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (j : ℤ) :
    cohenRamanujanSum s k j ≠ 0 ↔ Squarefree (k / genGcdRoot s j (k ^ s)) := by
  set d := k / genGcdRoot s j (k ^ s)
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hk (genGcdRoot_dvd_of_pow_right hs j k))
    (Nat.pos_of_dvd_of_pos (genGcdRoot_dvd_of_pow_right hs j k) hk)
  have hJd_ne : (ArithmeticFunction.jordanTotient s d : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ArithmeticFunction.jordanTotient_pos (by omega) hd_pos.ne').ne'
  have hJk_ne : (ArithmeticFunction.jordanTotient s k : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ArithmeticFunction.jordanTotient_pos (by omega) (by omega)).ne'
  rw [← mul_ne_zero_iff_left hJd_ne, mul_comm, cohenRamanujanSum_mul_jordanTotient hs hk j,
    mul_ne_zero_iff_left hJk_ne, ArithmeticFunction.moebius_ne_zero_iff_squarefree]

end Int

namespace Real

/-- **Cohen–Hölder formula over $\mathbb{R}$**: for $1 \le s$, $1 \le k$, and $j \in \mathbb{Z}$,
$c_k^{(s), \mathbb{R}}(j) = J_s(k)\,\mu(d) / J_s(d)$ where $d = k / g_s(j, k^s)$. -/
theorem cohenRamanujanSum_eq_holder {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (j : ℤ) :
    cohenRamanujanSum s k j =
      (ArithmeticFunction.jordanTotient s k : ℝ) *
        (ArithmeticFunction.moebius (k / Int.genGcdRoot s j (k ^ s)) : ℝ) /
          (ArithmeticFunction.jordanTotient s (k / Int.genGcdRoot s j (k ^ s)) : ℝ) := by
  set d := k / Int.genGcdRoot s j (k ^ s)
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hk (Int.genGcdRoot_dvd_of_pow_right hs j k))
    (Nat.pos_of_dvd_of_pos (Int.genGcdRoot_dvd_of_pow_right hs j k) hk)
  have hJd_ne : (ArithmeticFunction.jordanTotient s d : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ArithmeticFunction.jordanTotient_pos (by omega) hd_pos.ne').ne'
  rw [eq_div_iff hJd_ne, cohenRamanujanSum_eq_int]
  exact_mod_cast Int.cohenRamanujanSum_mul_jordanTotient hs hk j

/-- **Non-vanishing criterion for `Real.cohenRamanujanSum`**: for $1 \le s$, $1 \le k$, and
$j \in \mathbb{Z}$, $c_k^{(s), \mathbb{R}}(j) \neq 0 \iff \mathrm{Squarefree}(k / g_s(j, k^s))$.
-/
theorem cohenRamanujanSum_ne_zero_iff {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (j : ℤ) :
    cohenRamanujanSum s k j ≠ 0 ↔ Squarefree (k / Int.genGcdRoot s j (k ^ s)) := by
  rw [cohenRamanujanSum_eq_int, Int.cast_ne_zero, Int.cohenRamanujanSum_ne_zero_iff hs hk j]

end Real

namespace Complex

/-- **Cohen–Hölder formula over $\mathbb{C}$**: for $1 \le s$, $1 \le k$, and $j \in \mathbb{Z}$,
$c_k^{(s)}(j) = J_s(k)\,\mu(d) / J_s(d)$ where $d = k / g_s(j, k^s)$. -/
theorem cohenRamanujanSum_eq_holder {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (j : ℤ) :
    cohenRamanujanSum s k j =
      (ArithmeticFunction.jordanTotient s k : ℂ) *
        (ArithmeticFunction.moebius (k / Int.genGcdRoot s j (k ^ s)) : ℂ) /
          (ArithmeticFunction.jordanTotient s (k / Int.genGcdRoot s j (k ^ s)) : ℂ) := by
  rw [← ofReal_cohenRamanujanSum, Real.cohenRamanujanSum_eq_holder hs hk j]; push_cast; rfl

/-- **Non-vanishing criterion for `Complex.cohenRamanujanSum`**: for $1 \le s$, $1 \le k$, and
$j \in \mathbb{Z}$, $c_k^{(s)}(j) \neq 0 \iff \mathrm{Squarefree}(k / g_s(j, k^s))$. -/
theorem cohenRamanujanSum_ne_zero_iff {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (j : ℤ) :
    cohenRamanujanSum s k j ≠ 0 ↔ Squarefree (k / Int.genGcdRoot s j (k ^ s)) := by
  rw [cohenRamanujanSum_eq_int, Int.cast_ne_zero, Int.cohenRamanujanSum_ne_zero_iff hs hk j]

end Complex

/-! ### Complete Residue-System Sum and Exact $\ell^1$ Norm -/

namespace Int

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private lemma sum_Icc_fiberwise_holder {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (w : ℤ → ℤ)
    (hw : ∀ a : ℤ, ∀ b : ℕ, w (a * (b : ℤ)) = w a * (b : ℤ)) :
    ∑ j ∈ Finset.Icc 1 (k ^ s), w (cohenRamanujanSum s k (j : ℤ)) =
      (ArithmeticFunction.jordanTotient s k : ℤ) * ∑ d ∈ k.divisors, w (μ d) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun j (_ : j ∈ Finset.Icc 1 (k ^ s)) ↦
    Nat.div_genGcdRoot_mem_divisors hs hk j)]
  have hfiber : ∀ d ∈ k.divisors,
      (∑ j ∈ (Finset.Icc 1 (k ^ s)).filter (fun j ↦ k / Nat.genGcdRoot s j (k ^ s) = d),
        w (cohenRamanujanSum s k (j : ℤ))) =
        w (μ d) * (ArithmeticFunction.jordanTotient s k : ℤ) := fun d hd ↦ by
    have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
    have hJd_dvd : ArithmeticFunction.jordanTotient s d ∣ ArithmeticFunction.jordanTotient s k :=
      ArithmeticFunction.jordanTotient_dvd_of_dvd hd_dvd
    have hconst : ∀ j ∈ (Finset.Icc 1 (k ^ s)).filter
        (fun j ↦ k / Nat.genGcdRoot s j (k ^ s) = d),
        w (cohenRamanujanSum s k (j : ℤ)) =
          w (μ d) * ((ArithmeticFunction.jordanTotient s k /
            ArithmeticFunction.jordanTotient s d : ℕ) : ℤ) := fun j hj ↦ by
      have hjeq : k / genGcdRoot s (j : ℤ) (k ^ s) = d := by
        rw [genGcdRoot_natCast]; exact (Finset.mem_filter.mp hj).2
      rw [cohenRamanujanSum_eq_holder hs hk (j : ℤ), hjeq, hw]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      Nat.card_filter_div_genGcdRoot_eq hs hk hd_dvd]
    calc
      (ArithmeticFunction.jordanTotient s d : ℤ) *
          (w (μ d) * ((ArithmeticFunction.jordanTotient s k /
            ArithmeticFunction.jordanTotient s d : ℕ) : ℤ))
        = w (μ d) * ((ArithmeticFunction.jordanTotient s d *
            (ArithmeticFunction.jordanTotient s k /
              ArithmeticFunction.jordanTotient s d) : ℕ) : ℤ) := by push_cast; ring
      _ = w (μ d) * (ArithmeticFunction.jordanTotient s k : ℤ) := by
        rw [Nat.mul_div_cancel' hJd_dvd]
  rw [Finset.sum_congr rfl hfiber, ← Finset.sum_mul, mul_comm]

/-- **Complete period sum of `Int.cohenRamanujanSum`**: for $1 \le s$ and $1 \le k$,
$\sum_{j=1}^{k^s} c_k^{(s), \mathbb{Z}}(j)$ equals $1$ if $k = 1$ and $0$ otherwise. -/
theorem sum_Icc_cohenRamanujanSum {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k ^ s), cohenRamanujanSum s k (j : ℤ) = if k = 1 then 1 else 0 := by
  rw [sum_Icc_fiberwise_holder hs hk (fun x ↦ x) (fun _ _ ↦ rfl)]
  have hmu : ∑ d ∈ k.divisors, μ d = (1 : ArithmeticFunction ℤ) k := by
    have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) k
    rwa [ArithmeticFunction.coe_mul_zeta_apply] at h
  rw [hmu, ArithmeticFunction.one_apply]
  split_ifs with hk1
  · subst hk1; simp
  · simp

/-- For $1 \le s$ and $2 \le k$, $\sum_{j=1}^{k^s} c_k^{(s), \mathbb{Z}}(j) = 0$. -/
theorem sum_Icc_cohenRamanujanSum_of_two_le {s k : ℕ} (hs : 1 ≤ s) (hk : 2 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k ^ s), cohenRamanujanSum s k (j : ℤ) = 0 := by
  rw [sum_Icc_cohenRamanujanSum hs (by omega), ite_eq_right (by omega)]

/-- **Exact $\ell^1$ norm of `Int.cohenRamanujanSum`**: for $1 \le s$ and $1 \le k$,
$\sum_{j=1}^{k^s} |c_k^{(s), \mathbb{Z}}(j)| = J_s(k)\,2^{\omega(k)}$. -/
theorem sum_Icc_abs_cohenRamanujanSum {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k ^ s), |cohenRamanujanSum s k (j : ℤ)| =
      (ArithmeticFunction.jordanTotient s k : ℤ) *
        2 ^ ArithmeticFunction.cardDistinctFactors k := by
  rw [sum_Icc_fiberwise_holder hs hk abs (fun a b ↦ by
    rw [abs_mul, abs_of_nonneg (a := (b : ℤ)) (Nat.cast_nonneg b)])]
  congr 1
  have hsqf : ∑ d ∈ k.divisors, |μ d| =
      ((∑ d ∈ k.divisors, ArithmeticFunction.moebiusSq d : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [ArithmeticFunction.abs_moebius, ArithmeticFunction.moebiusSq_apply]
    split_ifs <;> rfl
  rw [hsqf, ← ArithmeticFunction.mul_zeta_apply,
    ArithmeticFunction.moebiusSq_mul_zeta_apply (by omega), Nat.cast_pow, Nat.cast_ofNat]

end Int

namespace Real

/-- **Complete period sum of `Real.cohenRamanujanSum`**: for $1 \le s$ and $1 \le k$,
$\sum_{j=1}^{k^s} c_k^{(s), \mathbb{R}}(j) = \delta_{k, 1}$. -/
theorem sum_Icc_cohenRamanujanSum {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k ^ s), cohenRamanujanSum s k (j : ℤ) = if k = 1 then 1 else 0 := by
  simp_rw [cohenRamanujanSum_eq_int]
  rw [← Int.cast_sum, Int.sum_Icc_cohenRamanujanSum hs hk]
  split_ifs <;> simp

/-- For $1 \le s$ and $2 \le k$, $\sum_{j=1}^{k^s} c_k^{(s), \mathbb{R}}(j) = 0$. -/
theorem sum_Icc_cohenRamanujanSum_of_two_le {s k : ℕ} (hs : 1 ≤ s) (hk : 2 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k ^ s), cohenRamanujanSum s k (j : ℤ) = 0 := by
  rw [sum_Icc_cohenRamanujanSum hs (by omega), ite_eq_right (by omega)]

/-- **Exact $\ell^1$ norm of `Real.cohenRamanujanSum`**: for $1 \le s$ and $1 \le k$,
$\sum_{j=1}^{k^s} |c_k^{(s), \mathbb{R}}(j)| = J_s(k)\,2^{\omega(k)}$. -/
theorem sum_Icc_abs_cohenRamanujanSum {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k ^ s), |cohenRamanujanSum s k (j : ℤ)| =
      (ArithmeticFunction.jordanTotient s k : ℝ) *
        2 ^ ArithmeticFunction.cardDistinctFactors k := by
  have hcast : ∀ j : ℕ, |cohenRamanujanSum s k (j : ℤ)| =
      ((|Int.cohenRamanujanSum s k (j : ℤ)| : ℤ) : ℝ) := fun j ↦ by
    rw [cohenRamanujanSum_eq_int, Int.cast_abs]
  simp_rw [hcast]
  rw [← Int.cast_sum, Int.sum_Icc_abs_cohenRamanujanSum hs hk]
  push_cast; rfl

/-- Weakened power-scaled $\ell^1$ upper bound for `Real.cohenRamanujanSum`: for $1 \le s$ and
$1 \le k$, $\sum_{j=1}^{k^s} |c_k^{(s), \mathbb{R}}(j)| \le J_s(k)\,k^{s(s-1)}\,2^{\omega(k)}$,
an immediate corollary of the exact identity `Real.sum_Icc_abs_cohenRamanujanSum` since
$1 \le k^{s(s-1)}$. -/
theorem sum_Icc_abs_cohenRamanujanSum_le {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k ^ s), |cohenRamanujanSum s k (j : ℤ)| ≤
      (ArithmeticFunction.jordanTotient s k : ℝ) * (k : ℝ) ^ (s * (s - 1)) *
        2 ^ ArithmeticFunction.cardDistinctFactors k := by
  rw [sum_Icc_abs_cohenRamanujanSum hs hk]
  have hk_one : (1 : ℝ) ≤ (k : ℝ) ^ (s * (s - 1)) := one_le_pow₀ (by exact_mod_cast hk)
  have hJ_nonneg : (0 : ℝ) ≤ (ArithmeticFunction.jordanTotient s k : ℝ) := Nat.cast_nonneg _
  have h2_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors k := by positivity
  calc
    (ArithmeticFunction.jordanTotient s k : ℝ) * 2 ^ ArithmeticFunction.cardDistinctFactors k
      = (ArithmeticFunction.jordanTotient s k : ℝ) * 1 *
          2 ^ ArithmeticFunction.cardDistinctFactors k := by ring
    _ ≤ (ArithmeticFunction.jordanTotient s k : ℝ) * (k : ℝ) ^ (s * (s - 1)) *
          2 ^ ArithmeticFunction.cardDistinctFactors k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_one hJ_nonneg) h2_nonneg

end Real

namespace Complex

/-- **Complete period sum of `Complex.cohenRamanujanSum`**: for $1 \le s$ and $1 \le k$,
$\sum_{j=1}^{k^s} c_k^{(s)}(j) = \delta_{k, 1}$. -/
theorem sum_Icc_cohenRamanujanSum {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k ^ s), cohenRamanujanSum s k (j : ℤ) = if k = 1 then 1 else 0 := by
  simp_rw [cohenRamanujanSum_eq_int]
  rw [← Int.cast_sum, Int.sum_Icc_cohenRamanujanSum hs hk]
  split_ifs <;> simp

/-- For $1 \le s$ and $2 \le k$, $\sum_{j=1}^{k^s} c_k^{(s)}(j) = 0$. -/
theorem sum_Icc_cohenRamanujanSum_of_two_le {s k : ℕ} (hs : 1 ≤ s) (hk : 2 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k ^ s), cohenRamanujanSum s k (j : ℤ) = 0 := by
  rw [sum_Icc_cohenRamanujanSum hs (by omega), ite_eq_right (by omega)]

/-- **Exact $\ell^1$ norm of `Complex.cohenRamanujanSum`**: for $1 \le s$ and $1 \le k$,
$\sum_{j=1}^{k^s} \lVert c_k^{(s)}(j)\rVert = J_s(k)\,2^{\omega(k)}$. -/
theorem sum_Icc_norm_cohenRamanujanSum {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k ^ s), ‖cohenRamanujanSum s k (j : ℤ)‖ =
      (ArithmeticFunction.jordanTotient s k : ℝ) *
        2 ^ ArithmeticFunction.cardDistinctFactors k := by
  simp_rw [norm_cohenRamanujanSum_eq_abs]; exact Real.sum_Icc_abs_cohenRamanujanSum hs hk

/-- Weakened power-scaled $\ell^1$ upper bound for `Complex.cohenRamanujanSum` for $1 \le s$ and
$1 \le k$, an immediate corollary of `Complex.sum_Icc_norm_cohenRamanujanSum`. -/
theorem sum_Icc_norm_cohenRamanujanSum_le {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k ^ s), ‖cohenRamanujanSum s k (j : ℤ)‖ ≤
      (ArithmeticFunction.jordanTotient s k : ℝ) * (k : ℝ) ^ (s * (s - 1)) *
        2 ^ ArithmeticFunction.cardDistinctFactors k := by
  simp_rw [norm_cohenRamanujanSum_eq_abs]; exact Real.sum_Icc_abs_cohenRamanujanSum_le hs hk

/-! ### Cohen–Carmichael $\ell^2$ Orthogonality and Composite Benchmarks -/

/-- **Cohen–Carmichael $\ell^2$ orthogonality over $\mathbb{C}$ (Jordan-totient form)**: for
$1 \le s$, $1 \le N$, and divisors $k_1 \mid N$, $k_2 \mid N$, summing
$c_{k_1}^{(s)}(j)\,c_{k_2}^{(s)}(j)$ over $1 \le j \le N^s$ yields
$N^s J_s(k_1)\,\delta_{k_1, k_2}$. -/
theorem sum_Icc_cohenRamanujanSum_mul_eq_jordanTotient {s N k₁ k₂ : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N)
    (hk₁ : k₁ ∣ N) (hk₂ : k₂ ∣ N) :
    ∑ j ∈ Finset.Icc 1 (N ^ s), cohenRamanujanSum s k₁ (j : ℤ) * cohenRamanujanSum s k₂ (j : ℤ) =
      if k₁ = k₂ then ((N ^ s * ArithmeticFunction.jordanTotient s k₁ : ℕ) : ℂ) else 0 := by
  rw [sum_Icc_cohenRamanujanSum_mul hs hN hk₁ hk₂,
    ArithmeticFunction.kleeTotient_pow_eq_jordanTotient hs k₁]
  split_ifs <;> simp [Nat.cast_mul]

/-- **Squared-sum identity for `Complex.cohenRamanujanSum` over a common multiple $N$**: for
$1 \le s$, $1 \le N$, and $k \mid N$, $\sum_{j=1}^{N^s} c_k^{(s)}(j)^2 = N^s J_s(k)$. -/
theorem sum_Icc_cohenRamanujanSum_sq_of_dvd {s N k : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N) (hk : k ∣ N) :
    ∑ j ∈ Finset.Icc 1 (N ^ s), cohenRamanujanSum s k (j : ℤ) ^ 2 =
      ((N ^ s * ArithmeticFunction.jordanTotient s k : ℕ) : ℂ) := by
  simp_rw [sq]
  rw [sum_Icc_cohenRamanujanSum_mul_eq_jordanTotient hs hN hk hk, ite_eq_left rfl]

/-- **Period squared-sum identity for `Complex.cohenRamanujanSum`**: for $1 \le s$ and $1 \le k$,
$\sum_{j=1}^{k^s} c_k^{(s)}(j)^2 = k^s J_s(k)$. -/
theorem sum_Icc_cohenRamanujanSum_sq {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k ^ s), cohenRamanujanSum s k (j : ℤ) ^ 2 =
      ((k ^ s * ArithmeticFunction.jordanTotient s k : ℕ) : ℂ) :=
  sum_Icc_cohenRamanujanSum_sq_of_dvd hs hk dvd_rfl

/-- **Norm-squared $\ell^2$ identity for `Complex.cohenRamanujanSum` over $N^s$** ($k \mid N$). -/
theorem sum_Icc_norm_cohenRamanujanSum_sq_of_dvd {s N k : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N)
    (hk : k ∣ N) :
    ∑ j ∈ Finset.Icc 1 (N ^ s), ‖cohenRamanujanSum s k (j : ℤ)‖ ^ 2 =
      ((N ^ s * ArithmeticFunction.jordanTotient s k : ℕ) : ℝ) := by
  apply _root_.Complex.ofReal_injective
  rw [_root_.Complex.ofReal_sum, _root_.Complex.ofReal_natCast,
    ← sum_Icc_cohenRamanujanSum_sq_of_dvd hs hN hk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_cohenRamanujanSum_eq_abs, sq_abs, _root_.Complex.ofReal_pow, ofReal_cohenRamanujanSum]

/-- **Norm-squared $\ell^2$ identity for `Complex.cohenRamanujanSum` over $k^s$** ($1 \le k$). -/
theorem sum_Icc_norm_cohenRamanujanSum_sq {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k ^ s), ‖cohenRamanujanSum s k (j : ℤ)‖ ^ 2 =
      ((k ^ s * ArithmeticFunction.jordanTotient s k : ℕ) : ℝ) :=
  sum_Icc_norm_cohenRamanujanSum_sq_of_dvd hs hk dvd_rfl

end Complex

namespace Real

/-- **Cohen–Carmichael $\ell^2$ orthogonality over $\mathbb{R}$**: for $1 \le s$, $1 \le N$, and
$k_1 \mid N$, $k_2 \mid N$, $\sum_{j=1}^{N^s} c_{k_1}^{(s), \mathbb{R}}(j)\,
c_{k_2}^{(s), \mathbb{R}}(j) = N^s J_s(k_1)\,\delta_{k_1, k_2}$. -/
theorem sum_Icc_cohenRamanujanSum_mul {s N k₁ k₂ : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N) (hk₁ : k₁ ∣ N)
    (hk₂ : k₂ ∣ N) :
    ∑ j ∈ Finset.Icc 1 (N ^ s), cohenRamanujanSum s k₁ (j : ℤ) * cohenRamanujanSum s k₂ (j : ℤ) =
      if k₁ = k₂ then ((N ^ s * ArithmeticFunction.jordanTotient s k₁ : ℕ) : ℝ) else 0 := by
  apply Complex.ofReal_injective; push_cast
  simp_rw [Complex.ofReal_cohenRamanujanSum]
  rw [Complex.sum_Icc_cohenRamanujanSum_mul_eq_jordanTotient hs hN hk₁ hk₂]
  split_ifs <;> simp

/-- **Squared-sum identity for `Real.cohenRamanujanSum` over $N^s$** ($k \mid N$). -/
theorem sum_Icc_cohenRamanujanSum_sq_of_dvd {s N k : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N) (hk : k ∣ N) :
    ∑ j ∈ Finset.Icc 1 (N ^ s), cohenRamanujanSum s k (j : ℤ) ^ 2 =
      ((N ^ s * ArithmeticFunction.jordanTotient s k : ℕ) : ℝ) := by
  simp_rw [sq]; rw [sum_Icc_cohenRamanujanSum_mul hs hN hk hk, ite_eq_left rfl]

/-- **Period squared-sum identity for `Real.cohenRamanujanSum`** ($1 \le s$, $1 \le k$). -/
theorem sum_Icc_cohenRamanujanSum_sq {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k ^ s), cohenRamanujanSum s k (j : ℤ) ^ 2 =
      ((k ^ s * ArithmeticFunction.jordanTotient s k : ℕ) : ℝ) :=
  sum_Icc_cohenRamanujanSum_sq_of_dvd hs hk dvd_rfl

end Real

namespace Int

/-- **Cohen–Carmichael $\ell^2$ orthogonality over $\mathbb{Z}$ (Jordan-totient form)**: for
$1 \le s$, $1 \le N$, and $k_1 \mid N$, $k_2 \mid N$,
$\sum_{j=1}^{N^s} c_{k_1}^{(s), \mathbb{Z}}(j)\,c_{k_2}^{(s), \mathbb{Z}}(j) =
N^s J_s(k_1)\,\delta_{k_1, k_2}$. -/
theorem sum_Icc_cohenRamanujanSum_mul_eq_jordanTotient {s N k₁ k₂ : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N)
    (hk₁ : k₁ ∣ N) (hk₂ : k₂ ∣ N) :
    ∑ j ∈ Finset.Icc 1 (N ^ s), cohenRamanujanSum s k₁ (j : ℤ) * cohenRamanujanSum s k₂ (j : ℤ) =
      if k₁ = k₂ then ((N ^ s * ArithmeticFunction.jordanTotient s k₁ : ℕ) : ℤ) else 0 := by
  rw [sum_Icc_cohenRamanujanSum_mul hs hN hk₁ hk₂,
    ArithmeticFunction.kleeTotient_pow_eq_jordanTotient hs k₁]
  split_ifs <;> simp [Nat.cast_mul]

/-- **Squared-sum identity for `Int.cohenRamanujanSum` over $N^s$** ($k \mid N$). -/
theorem sum_Icc_cohenRamanujanSum_sq_of_dvd {s N k : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N) (hk : k ∣ N) :
    ∑ j ∈ Finset.Icc 1 (N ^ s), cohenRamanujanSum s k (j : ℤ) ^ 2 =
      ((N ^ s * ArithmeticFunction.jordanTotient s k : ℕ) : ℤ) := by
  simp_rw [sq]
  rw [sum_Icc_cohenRamanujanSum_mul_eq_jordanTotient hs hN hk hk, ite_eq_left rfl]

/-- **Period squared-sum identity for `Int.cohenRamanujanSum`** ($1 \le s$, $1 \le k$). -/
theorem sum_Icc_cohenRamanujanSum_sq {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k ^ s), cohenRamanujanSum s k (j : ℤ) ^ 2 =
      ((k ^ s * ArithmeticFunction.jordanTotient s k : ℕ) : ℤ) :=
  sum_Icc_cohenRamanujanSum_sq_of_dvd hs hk dvd_rfl

/-! ### Prime-Power and Composite Benchmarks at $s = 2$ and $k = 2, 4, 6$ -/

private lemma jordanTotient_two_two : ArithmeticFunction.jordanTotient 2 2 = 3 := by
  rw [ArithmeticFunction.jordanTotient_apply_prime Nat.prime_two]; decide

private lemma jordanTotient_two_three : ArithmeticFunction.jordanTotient 2 3 = 8 := by
  rw [ArithmeticFunction.jordanTotient_apply_prime Nat.prime_three]; decide

private lemma jordanTotient_two_four : ArithmeticFunction.jordanTotient 2 4 = 12 := by
  rw [show (4 : ℕ) = 2 ^ 2 from rfl,
    ArithmeticFunction.jordanTotient_apply_prime_pow Nat.prime_two (by decide)]; decide

private lemma jordanTotient_two_six : ArithmeticFunction.jordanTotient 2 6 = 24 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl,
    (ArithmeticFunction.isMultiplicative_jordanTotient 2).map_mul_of_coprime (by decide),
    jordanTotient_two_two, jordanTotient_two_three]; decide

/-- **Modulus $k = 2$ benchmark at $s = 2$**: verifies period cancellation ($0$), exact $\ell^1$
norm ($6 = J_2(2) \cdot 2^{\omega(2)}$), and squared $\ell^2$ norm ($12 = 2^2 J_2(2)$) across
$\{1, \dots, 4\}$. -/
theorem cohenRamanujanSum_two_two_benchmark :
    (∑ j ∈ Finset.Icc (1 : ℕ) 4, cohenRamanujanSum 2 2 (j : ℤ) = 0) ∧
      (∑ j ∈ Finset.Icc (1 : ℕ) 4, |cohenRamanujanSum 2 2 (j : ℤ)| = 6) ∧
      (∑ j ∈ Finset.Icc (1 : ℕ) 4, cohenRamanujanSum 2 2 (j : ℤ) ^ 2 = 12) := by
  have hs : 1 ≤ 2 := by decide
  have hk : 1 ≤ 2 := by decide
  have hω : ArithmeticFunction.cardDistinctFactors 2 = 1 :=
    ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_two
  refine ⟨by simpa using sum_Icc_cohenRamanujanSum_of_two_le hs (le_rfl : 2 ≤ 2), ?_, ?_⟩
  · have h := sum_Icc_abs_cohenRamanujanSum hs hk
    rw [jordanTotient_two_two, hω] at h; simpa using h
  · have h := sum_Icc_cohenRamanujanSum_sq hs hk; rw [jordanTotient_two_two] at h; simpa using h

/-- **Prime-square branch evaluation at $s = 2, k = 4 = 2^2$**: $c_4^{(2)}(j)$ equals $0$ when
$4 \nmid j$, $-4$ when $4 \mid j$ and $16 \nmid j$, and $12$ when $16 \mid j$. -/
theorem cohenRamanujanSum_two_four_values :
    (∀ j : ℤ, ¬ ((4 : ℤ) ∣ j) → cohenRamanujanSum 2 4 j = 0) ∧
      (∀ j : ℤ, (4 : ℤ) ∣ j → ¬ ((16 : ℤ) ∣ j) → cohenRamanujanSum 2 4 j = -4) ∧
      (∀ j : ℤ, (16 : ℤ) ∣ j → cohenRamanujanSum 2 4 j = 12) := by
  have hform : ∀ j : ℤ, cohenRamanujanSum 2 4 j =
      if (16 : ℤ) ∣ j then 12 else if (4 : ℤ) ∣ j then -4 else 0 := fun j ↦ by
    have h := cohenRamanujanSum_prime_pow (s := 2) Nat.prime_two (by decide : 1 ≤ 2) j
    norm_num at h
    exact h
  refine ⟨fun j h4 ↦ ?_, fun j h4 h16 ↦ ?_, fun j h16 ↦ ?_⟩
  · have h16 : ¬ ((16 : ℤ) ∣ j) := fun h ↦ h4 ((by norm_num : (4 : ℤ) ∣ 16).trans h)
    rw [hform j, ite_eq_right h16, ite_eq_right h4]
  · rw [hform j, ite_eq_right h16, ite_eq_left h4]
  · rw [hform j, ite_eq_left h16]

/-- **Modulus $k = 4$ benchmark at $s = 2$**: verifies period cancellation ($0$), exact $\ell^1$
norm ($24 = J_2(4) \cdot 2^{\omega(4)}$), squared $\ell^2$ norm ($192 = 4^2 J_2(4)$), and
orthogonality against $c_2^{(2)}$ ($\sum_{j=1}^{16} c_2^{(2)}(j)\,c_4^{(2)}(j) = 0$). -/
theorem cohenRamanujanSum_two_four_benchmark :
    (∑ j ∈ Finset.Icc (1 : ℕ) 16, cohenRamanujanSum 2 4 (j : ℤ) = 0) ∧
      (∑ j ∈ Finset.Icc (1 : ℕ) 16, |cohenRamanujanSum 2 4 (j : ℤ)| = 24) ∧
      (∑ j ∈ Finset.Icc (1 : ℕ) 16, cohenRamanujanSum 2 4 (j : ℤ) ^ 2 = 192) ∧
      (∑ j ∈ Finset.Icc (1 : ℕ) 16, cohenRamanujanSum 2 2 (j : ℤ) * cohenRamanujanSum 2 4 (j : ℤ) =
        0) := by
  have hs : 1 ≤ 2 := by decide
  have hk : 1 ≤ 4 := by decide
  have hω : ArithmeticFunction.cardDistinctFactors 4 = 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl]
    exact ArithmeticFunction.cardDistinctFactors_apply_prime_pow Nat.prime_two (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using sum_Icc_cohenRamanujanSum_of_two_le hs (by decide : 2 ≤ 4)
  · have h := sum_Icc_abs_cohenRamanujanSum hs hk
    rw [jordanTotient_two_four, hω] at h; simpa using h
  · have h := sum_Icc_cohenRamanujanSum_sq hs hk; rw [jordanTotient_two_four] at h; simpa using h
  · simpa using
      sum_Icc_cohenRamanujanSum_mul_eq_jordanTotient hs hk (by decide : 2 ∣ 4) (dvd_refl 4)

/-- **Composite modulus $k = 6 = 2 \cdot 3$ residue-class values at $s = 2$**: verifies the four
representative values $c_6^{(2)}(36) = 24$, $c_6^{(2)}(4) = -3$, $c_6^{(2)}(9) = -8$, and
$c_6^{(2)}(1) = 1$ via coprime multiplicativity $c_6^{(2)}(j) = c_2^{(2)}(j)\,c_3^{(2)}(j)$. -/
theorem cohenRamanujanSum_two_six_values :
    cohenRamanujanSum 2 6 36 = 24 ∧ cohenRamanujanSum 2 6 4 = -3 ∧
      cohenRamanujanSum 2 6 9 = -8 ∧ cohenRamanujanSum 2 6 1 = 1 := by
  have hmul : ∀ j : ℤ, cohenRamanujanSum 2 6 j =
      cohenRamanujanSum 2 2 j * cohenRamanujanSum 2 3 j :=
    cohenRamanujanSum_mul_of_coprime (by decide : (2 : ℕ).Coprime 3)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [hmul, cohenRamanujanSum_prime Nat.prime_two, cohenRamanujanSum_prime Nat.prime_three]
      norm_num

/-- **Composite modulus $k = 6$ benchmark at $s = 2$**: verifies period cancellation ($0$), exact
$\ell^1$ norm ($96 = J_2(6) \cdot 2^{\omega(6)}$), and squared $\ell^2$ norm
($864 = 6^2 J_2(6)$) across $\{1, \dots, 36\}$. -/
theorem cohenRamanujanSum_two_six_benchmark :
    (∑ j ∈ Finset.Icc (1 : ℕ) 36, cohenRamanujanSum 2 6 (j : ℤ) = 0) ∧
      (∑ j ∈ Finset.Icc (1 : ℕ) 36, |cohenRamanujanSum 2 6 (j : ℤ)| = 96) ∧
      (∑ j ∈ Finset.Icc (1 : ℕ) 36, cohenRamanujanSum 2 6 (j : ℤ) ^ 2 = 864) := by
  have hs : 1 ≤ 2 := by decide
  have hk : 1 ≤ 6 := by decide
  have hω : ArithmeticFunction.cardDistinctFactors 6 = 2 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl,
      ArithmeticFunction.cardDistinctFactors_mul (by decide : (2 : ℕ).Coprime 3),
      ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_two,
      ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_three]
  refine ⟨?_, ?_, ?_⟩
  · simpa using sum_Icc_cohenRamanujanSum_of_two_le hs (by decide : 2 ≤ 6)
  · have h := sum_Icc_abs_cohenRamanujanSum hs hk
    rw [jordanTotient_two_six, hω] at h; simpa using h
  · have h := sum_Icc_cohenRamanujanSum_sq hs hk; rw [jordanTotient_two_six] at h; simpa using h

end Int

namespace Complex

/-- Complex orthogonality benchmark at $s = 2$, $k_1 = 2$, $k_2 = 4$ over the common period
$N^2 = 16$: $\sum_{j=1}^{16} c_2^{(2)}(j)\,c_4^{(2)}(j) = 0$. -/
theorem cohenRamanujanSum_two_two_four_orthogonality :
    ∑ j ∈ Finset.Icc (1 : ℕ) 16, cohenRamanujanSum 2 2 (j : ℤ) * cohenRamanujanSum 2 4 (j : ℤ) =
      0 := by
  simpa using sum_Icc_cohenRamanujanSum_mul_eq_jordanTotient (by decide : 1 ≤ 2) (by decide : 1 ≤ 4)
    (by decide : 2 ∣ 4) (dvd_refl 4)

end Complex

end PaperLib
