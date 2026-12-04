module

public import PaperLib.NumberTheory.LSeries.ZetaShortInterval.ZetaDiffL2

/-!
# Finite Euler Product Expansion, Sieve Cancellation, and Derivative

This module develops the algebraic and analytic properties of the finite Euler product
$$P_S(s) := \prod_{p \in S} (1 - p^{-s})$$
over a finite set of primes $S$, used to isolate $S$-rough Dirichlet tails in Andersson's
short-interval $L^1$ asymptotics for $\zeta(1 + i t)$:

1. **Uniform bounds** (`RiemannZeta.norm_eulerProdFin_le`, `RiemannZeta.norm_eulerProdFin_ge`,
   `RiemannZeta.prod_one_sub_inv_pos`): explicit upper and lower bounds on $\|P_S(s)\|$ for
   $\mathrm{Re}(s) \ge 1$.
2. **Powerset expansion and sieve convolution** (`RiemannZeta.eulerProdFin_eq_sum_powerset`,
   `RiemannZeta.sum_mul_eulerProdFin_eq`, `RiemannZeta.eulerProdFin_conv_coeff_props`): expanding
   $P_S(s) \sum_{n=1}^N n^{-s}$ cancels all multiples of primes $p \in S$ in $(1, N]$, leaving
   $1$, the exact $S$-rough sum on $(1, N]$, and a boundary band $(N, N D_S]$ with integer
   coefficients bounded by $2^{|S|}$.
3. **Complex derivative** (`RiemannZeta.hasDerivAt_eulerProdFin`,
   `RiemannZeta.neg_deriv_sum_mul_eulerProdFin_eq`, `RiemannZeta.norm_deriv_eulerProdFin_le`):
   exact derivative formula and sieve convolution for
   $-\frac{d}{ds}\bigl((\sum_{n=1}^N n^{-s}) P_S(s)\bigr)$.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology
namespace RiemannZeta

/-! ### 1. Finite Euler Product, Its Möbius Expansion, and Derivative -/

/-- The finite Euler product $P_S(s) = \prod_{p \in S} (1 - p^{-s})$. -/
noncomputable def eulerProdFin (S : Finset ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ S, ((1 : ℂ) - (p : ℂ) ^ (-s))

/-- Defining equation for `RiemannZeta.eulerProdFin`. -/
lemma eulerProdFin_def (S : Finset ℕ) (s : ℂ) :
    eulerProdFin S s = ∏ p ∈ S, ((1 : ℂ) - (p : ℂ) ^ (-s)) := rfl

/-- Upper bound $\|P_S(s)\| \le \prod_{p \in S} (1 + p^{-1})$ for $\mathrm{Re}(s) \ge 1$. -/
lemma norm_eulerProdFin_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {s : ℂ} (hs : 1 ≤ s.re) :
    ‖eulerProdFin S s‖ ≤ ∏ p ∈ S, (1 + (p : ℝ)⁻¹) := by
  rw [eulerProdFin_def, norm_prod]
  have h1 : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      (∏ p ∈ T, ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖) ≤ ∏ p ∈ T, (1 + (p : ℝ)⁻¹) := by
    intro T hT
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert p T hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      have hpr : p.Prime := hT p (Finset.mem_insert_self p T)
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
      have hfactor : ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖ ≤ 1 + (p : ℝ)⁻¹ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos,
          Complex.neg_re]
        have hpow : (p : ℝ) ^ (-s.re) ≤ (p : ℝ)⁻¹ := by
          calc (p : ℝ) ^ (-s.re)
              ≤ (p : ℝ) ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_lt.le) (by linarith)
            _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
        linarith
      exact mul_le_mul hfactor (ih fun q hq ↦ hT q (Finset.mem_insert_of_mem hq))
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
  exact h1 S hS

/-- Lower bound $\|P_S(s)\| \ge \prod_{p \in S} (1 - p^{-1}) > 0$ for $\mathrm{Re}(s) \ge 1$. -/
lemma norm_eulerProdFin_ge {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {s : ℂ} (hs : 1 ≤ s.re) :
    ∏ p ∈ S, (1 - (p : ℝ)⁻¹) ≤ ‖eulerProdFin S s‖ := by
  rw [eulerProdFin_def, norm_prod]
  have h1 : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      (∏ p ∈ T, (1 - (p : ℝ)⁻¹)) ≤ ∏ p ∈ T, ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖ := by
    intro T hT
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert p T hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      have hpr : p.Prime := hT p (Finset.mem_insert_self p T)
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hfactor_nn : 0 ≤ 1 - (p : ℝ)⁻¹ := by
        have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le zero_lt_two hp2
        linarith
      have hfactor : 1 - (p : ℝ)⁻¹ ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
        have hnorm_p : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
        rw [norm_one, hnorm_p] at htri
        have hpow : (p : ℝ) ^ (-s.re) ≤ (p : ℝ)⁻¹ := by
          calc (p : ℝ) ^ (-s.re)
              ≤ (p : ℝ) ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_lt.le) (by linarith)
            _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
        linarith
      have hT_nn : 0 ≤ ∏ q ∈ T, (1 - (q : ℝ)⁻¹) :=
        Finset.prod_nonneg fun q hq ↦ by
          have hq2 : (2 : ℝ) ≤ q := by
            exact_mod_cast (hT q (Finset.mem_insert_of_mem hq)).two_le
          have : (q : ℝ)⁻¹ ≤ 1 / 2 := by
            rw [inv_eq_one_div]; exact one_div_le_one_div_of_le zero_lt_two hq2
          linarith
      exact mul_le_mul hfactor (ih fun q hq ↦ hT q (Finset.mem_insert_of_mem hq))
        hT_nn (norm_nonneg _)
  exact h1 S hS

/-- Strict positivity of $\prod_{p \in S} (1 - p^{-1})$ for a finite set of primes $S$. -/
lemma prod_one_sub_inv_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
  have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le zero_lt_two hp2
  linarith

/-- Expansion of the finite Euler product over primes $S$ as a signed sum over subsets:
$$\prod_{p \in S} (1 - p^{-s}) =
  \sum_{A \subseteq S} (-1)^{|A|} \Bigl(\prod_{p \in A} p\Bigr)^{-s}.$$ -/
lemma eulerProdFin_eq_sum_powerset {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (s : ℂ) :
    eulerProdFin S s =
      ∑ A ∈ S.powerset, ((-1 : ℂ) ^ A.card) * ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-s) := by
  rw [eulerProdFin_def]
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hpr : p.Prime := hS p (Finset.mem_insert_self p S)
    rw [Finset.prod_insert hp, ih hS', Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun A hA1 hA2 ↦ by
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA2
        exact hp (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self p B))),
      Finset.sum_image (fun A hA B hB hab ↦ by
        have hAp : p ∉ A := fun h ↦ hp (Finset.mem_powerset.mp hA h)
        have hBp : p ∉ B := fun h ↦ hp (Finset.mem_powerset.mp hB h)
        have h1 := congrArg (fun T : Finset ℕ ↦ T.erase p) hab
        simpa [Finset.erase_insert hAp, Finset.erase_insert hBp] using h1),
      sub_mul, one_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAp : p ∉ A := fun h ↦ hp (Finset.mem_powerset.mp hA h)
    rw [Finset.card_insert_of_notMem hAp, Finset.prod_insert hAp, pow_succ', Nat.cast_mul]
    have hprod_pos : 0 < ∏ q ∈ A, q :=
      Finset.prod_pos fun q hq ↦ (hS' q (Finset.mem_powerset.mp hA hq)).pos
    have hcpow_mul : ((p : ℂ) * ((∏ q ∈ A, q : ℕ) : ℂ)) ^ (-s) =
        (p : ℂ) ^ (-s) * ((∏ q ∈ A, q : ℕ) : ℂ) ^ (-s) := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
      have hq_pos : (0 : ℝ) < (∏ q ∈ A, q : ℕ) := Nat.cast_pos.mpr hprod_pos
      rw [← Complex.ofReal_natCast p, ← Complex.ofReal_natCast (∏ q ∈ A, q),
        Complex.mul_cpow_ofReal_nonneg hp_pos.le hq_pos.le]
    rw [hcpow_mul]; ring

/-- Injectivity of $A \mapsto \prod_{p \in A} p$ on subsets of a finite set of primes $S$. -/
lemma prod_prime_subset_injOn {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Set.InjOn (fun A : Finset ℕ ↦ ∏ p ∈ A, p) (S.powerset : Set (Finset ℕ)) := by
  intro A hA B hB heq
  have hprime_dvd : ∀ {T : Finset ℕ} {p : ℕ}, p.Prime →
      (∀ q ∈ T, q.Prime) → p ∣ ∏ q ∈ T, q → p ∈ T := by
    intro T p hpr hT hd
    classical
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty] at hd
      exact absurd (Nat.dvd_one.mp hd) hpr.ne_one
    | insert q T hq ih =>
      rw [Finset.prod_insert hq] at hd
      rcases hpr.dvd_mul.mp hd with h1 | h2
      · have hpq : p = q :=
          (Nat.prime_dvd_prime_iff_eq hpr (hT q (Finset.mem_insert_self q T))).mp h1
        exact hpq ▸ Finset.mem_insert_self q T
      · exact Finset.mem_insert_of_mem (ih (fun r hr ↦ hT r (Finset.mem_insert_of_mem hr)) h2)
  ext p
  constructor
  · intro hp
    have hpr : p.Prime := hS p (Finset.mem_powerset.mp hA hp)
    have hd : p ∣ ∏ q ∈ B, q := by
      have h1 : p ∣ ∏ q ∈ A, q := Finset.dvd_prod_of_mem _ hp
      dsimp only at heq
      rwa [heq] at h1
    exact hprime_dvd hpr (fun q hq ↦ hS q (Finset.mem_powerset.mp hB hq)) hd
  · intro hp
    have hpr : p.Prime := hS p (Finset.mem_powerset.mp hB hp)
    have hd : p ∣ ∏ q ∈ A, q := by
      have h1 : p ∣ ∏ q ∈ B, q := Finset.dvd_prod_of_mem _ hp
      dsimp only at heq
      rwa [← heq] at h1
    exact hprime_dvd hpr (fun q hq ↦ hS q (Finset.mem_powerset.mp hA hq)) hd

/-- Exact cancellation identity for the product of the finite Euler product $P_S(s)$ with the
partial Dirichlet sum $\sum_{n = 1}^N n^{-s}$:
$$\Bigl(\sum_{n = 1}^N n^{-s}\Bigr) P_S(s) =
  \sum_{m = 1}^{N D_S} c_m\,m^{-s},$$
where $D_S := \prod_{p \in S} p$, and:
- $c_1 = 1$,
- for $1 < m \le N$: $c_m = 1$ if $m$ is $S$-rough ($\forall p \in S, \neg p \mid m$) and $c_m = 0$
  otherwise,
- for all $m$: $|c_m| \le 2^{|S|}$ (in fact $c_m \in \mathbb{Z}$ with $|c_m| \le 2^{|S|}$). -/
lemma sum_mul_eulerProdFin_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (N : ℕ) (s : ℂ) :
    let D := ∏ p ∈ S, p
    let coeff : ℕ → ℤ := fun m ↦
      ∑ A ∈ S.powerset,
        if (∏ p ∈ A, p) ∣ m ∧ m / (∏ p ∈ A, p) ∈ Finset.Icc 1 N then
          (-1 : ℤ) ^ A.card
        else 0
    (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) * eulerProdFin S s =
      ∑ m ∈ Finset.Icc 1 (N * D), (coeff m : ℂ) * (m : ℂ) ^ (-s) := by
  intro D coeff
  have hD_pos : 0 < D := Finset.prod_pos fun p hp ↦ (hS p hp).pos
  rw [eulerProdFin_eq_sum_powerset hS s, Finset.sum_mul_sum]
  -- Reindex each pair (n, A) by m = n * ∏_{p ∈ A} p ∈ Icc 1 (N * D)
  have hswap : (∑ n ∈ Finset.Icc 1 N, ∑ A ∈ S.powerset,
        (n : ℂ) ^ (-s) * ((-1 : ℂ) ^ A.card * ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-s))) =
      ∑ A ∈ S.powerset, ∑ n ∈ Finset.Icc 1 N,
        ((-1 : ℂ) ^ A.card) * ((n * ∏ p ∈ A, p : ℕ) : ℂ) ^ (-s) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hd_pos : (0 : ℝ) < (∏ p ∈ A, p : ℕ) :=
      Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦ (hS p (Finset.mem_powerset.mp hA hp)).pos)
    rw [Nat.cast_mul, ← Complex.ofReal_natCast n, ← Complex.ofReal_natCast (∏ p ∈ A, p),
      Complex.mul_cpow_ofReal_nonneg hn_pos.le hd_pos.le]
    ring
  rw [hswap]
  have hrhs : (∑ m ∈ Finset.Icc 1 (N * D), (coeff m : ℂ) * (m : ℂ) ^ (-s)) =
      ∑ A ∈ S.powerset, ∑ m ∈ Finset.Icc 1 (N * D),
        (if (∏ p ∈ A, p) ∣ m ∧ m / (∏ p ∈ A, p) ∈ Finset.Icc 1 N then
          ((-1 : ℂ) ^ A.card) * (m : ℂ) ^ (-s) else 0) := by
    have h1 : ∀ m ∈ Finset.Icc 1 (N * D), (coeff m : ℂ) * (m : ℂ) ^ (-s) =
        ∑ A ∈ S.powerset,
          if (∏ p ∈ A, p) ∣ m ∧ m / (∏ p ∈ A, p) ∈ Finset.Icc 1 N then
            ((-1 : ℂ) ^ A.card) * (m : ℂ) ^ (-s) else 0 := by
      intro m _
      dsimp only [coeff]
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [hrhs]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  set d : ℕ := ∏ p ∈ A, p
  have hd_pos : 0 < d := Finset.prod_pos fun p hp ↦ (hS p (Finset.mem_powerset.mp hA hp)).pos
  have hd_le_D : d ≤ D := by
    have hsub : A ⊆ S := Finset.mem_powerset.mp hA
    have hdvd : d ∣ D := Finset.prod_dvd_prod_of_subset A S id hsub
    exact Nat.le_of_dvd hD_pos hdvd
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun n ↦ n * d) (fun m ↦ m / d) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hn1 hd_pos,
      Nat.mul_le_mul hnN hd_le_D⟩, dvd_mul_left d n, ?_⟩
    rw [Nat.mul_div_cancel n hd_pos]; exact hn
  · intro m hm
    exact (Finset.mem_filter.mp hm).2.2
  · intro n _
    exact Nat.mul_div_cancel n hd_pos
  · intro m hm
    have hdvd : d ∣ m := (Finset.mem_filter.mp hm).2.1
    exact Nat.div_mul_cancel hdvd
  · intro n _; rfl

/-- Properties of the integer convolution coefficients in `RiemannZeta.sum_mul_eulerProdFin_eq`. -/
lemma eulerProdFin_conv_coeff_props {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    let coeff : ℕ → ℤ := fun m ↦
      ∑ A ∈ S.powerset,
        if (∏ p ∈ A, p) ∣ m ∧ m / (∏ p ∈ A, p) ∈ Finset.Icc 1 N then
          (-1 : ℤ) ^ A.card
        else 0
    (∀ m ∈ Finset.Icc 1 N,
      coeff m = if ∀ p ∈ S, ¬ p ∣ m then 1 else 0) ∧
    (∀ m : ℕ, |(coeff m : ℝ)| ≤ (2 : ℝ) ^ S.card) := by
  intro coeff
  constructor
  · intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    have hcoeff_eq : coeff m =
        ∑ A ∈ (S.filter fun p ↦ p ∣ m).powerset, (-1 : ℤ) ^ A.card := by
      dsimp only [coeff]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hAS, hdvd, _⟩ p hp
        exact Finset.mem_filter.mpr ⟨hAS hp, (Finset.dvd_prod_of_mem _ hp).trans hdvd⟩
      · intro hA
        have hAS : A ⊆ S := fun p hp ↦ (Finset.mem_filter.mp (hA hp)).1
        have hdiv_all : ∀ p ∈ A, p ∣ m := fun p hp ↦ (Finset.mem_filter.mp (hA hp)).2
        have hprod_dvd : (∏ p ∈ A, p) ∣ m := by
          have h1 : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, p ∣ m) →
              (∏ p ∈ T, p) ∣ m := by
            intro T hT hTm
            classical
            induction T using Finset.induction_on with
            | empty => simp
            | insert p T hp ih =>
              rw [Finset.prod_insert hp]
              have hpr : p.Prime := hT p (Finset.mem_insert_self p T)
              have hpm : p ∣ m := hTm p (Finset.mem_insert_self p T)
              have hTm' : (∏ q ∈ T, q) ∣ m :=
                ih (fun q hq ↦ hT q (Finset.mem_insert_of_mem hq))
                  (fun q hq ↦ hTm q (Finset.mem_insert_of_mem hq))
              have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
                refine Nat.Coprime.prod_right fun q hq ↦ ?_
                have hqpr : q.Prime := hT q (Finset.mem_insert_of_mem hq)
                have hne : p ≠ q := fun h ↦ hp (h ▸ hq)
                exact (Nat.coprime_primes hpr hqpr).mpr hne
              exact hcop.mul_dvd_of_dvd_of_dvd hpm hTm'
          exact h1 A (fun p hp ↦ hS p (hAS hp)) hdiv_all
        have hd_pos : 0 < ∏ p ∈ A, p := Finset.prod_pos fun p hp ↦ (hS p (hAS hp)).pos
        have hdiv_pos : 1 ≤ m / (∏ p ∈ A, p) :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hprod_dvd) hd_pos
        have hdiv_le : m / (∏ p ∈ A, p) ≤ N := (Nat.div_le_self m _).trans hmN
        exact ⟨hAS, hprod_dvd, Finset.mem_Icc.mpr ⟨hdiv_pos, hdiv_le⟩⟩
    rw [hcoeff_eq]
    by_cases hrough : ∀ p ∈ S, ¬ p ∣ m
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hrough).elim]
      have hemp : (S.filter fun p ↦ p ∣ m) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun p hp ↦ hrough p hp
      rw [hemp]; simp
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hrough hc).elim]
      push Not at hrough
      obtain ⟨p₀, hp₀S, hp₀m⟩ := hrough
      set T : Finset ℕ := S.filter fun p ↦ p ∣ m
      have hp₀T : p₀ ∈ T := Finset.mem_filter.mpr ⟨hp₀S, hp₀m⟩
      -- Sum of (-1)^|A| over nonempty powerset T vanishes
      have hzero : ∀ (U : Finset ℕ), U.Nonempty →
          (∑ A ∈ U.powerset, (-1 : ℤ) ^ A.card) = 0 := by
        intro U ⟨x, hx⟩
        classical
        have hU : U = insert x (U.erase x) := (Finset.insert_erase hx).symm
        have hx' : x ∉ U.erase x := Finset.notMem_erase x U
        rw [hU, Finset.powerset_insert,
          Finset.sum_union (Finset.disjoint_left.mpr fun A hA1 hA2 ↦ by
            obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA2
            exact hx' (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self x B))),
          Finset.sum_image (fun A hA B hB hab ↦ by
            have hAx : x ∉ A := fun h ↦ hx' (Finset.mem_powerset.mp hA h)
            have hBx : x ∉ B := fun h ↦ hx' (Finset.mem_powerset.mp hB h)
            have h1 := congrArg (fun V : Finset ℕ ↦ V.erase x) hab
            simpa [Finset.erase_insert hAx, Finset.erase_insert hBx] using h1),
          ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun A hA ↦ ?_
        have hAx : x ∉ A := fun h ↦ hx' (Finset.mem_powerset.mp hA h)
        rw [Finset.card_insert_of_notMem hAx, pow_succ']; ring
      exact hzero T ⟨p₀, hp₀T⟩
  · intro m
    dsimp only [coeff]
    rw [Int.cast_sum]
    calc |∑ A ∈ S.powerset,
            ((if (∏ p ∈ A, p) ∣ m ∧ m / (∏ p ∈ A, p) ∈ Finset.Icc 1 N then
              (-1 : ℤ) ^ A.card else 0 : ℤ) : ℝ)|
        ≤ ∑ A ∈ S.powerset,
            |((if (∏ p ∈ A, p) ∣ m ∧ m / (∏ p ∈ A, p) ∈ Finset.Icc 1 N then
              (-1 : ℤ) ^ A.card else 0 : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _A ∈ S.powerset, (1 : ℝ) := by
          refine Finset.sum_le_sum fun A _ ↦ ?_
          split_ifs <;> simp
      _ = (2 : ℝ) ^ S.card := by
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow,
            Nat.cast_ofNat]

/-- Derivative of $s \mapsto P_S(s)$ along $\mathbb{C}$:
$P_S'(s) = \sum_{A \subseteq S} (-1)^{|A|} (-\log \prod_{p \in A} p) (\prod_{p \in A} p)^{-s}$. -/
lemma hasDerivAt_eulerProdFin {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (s : ℂ) :
    HasDerivAt (eulerProdFin S)
      (∑ A ∈ S.powerset,
        ((-1 : ℂ) ^ A.card) * (-((Real.log (∏ p ∈ A, p : ℕ) : ℝ) : ℂ)) *
          ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-s)) s := by
  have hfun : eulerProdFin S = fun z : ℂ ↦
      ∑ A ∈ S.powerset, ((-1 : ℂ) ^ A.card) * ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-z) := by
    ext z; exact eulerProdFin_eq_sum_powerset hS z
  rw [hfun]
  refine HasDerivAt.fun_sum fun A hA ↦ ?_
  have hd_pos : (0 : ℝ) < (∏ p ∈ A, p : ℕ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦ (hS p (Finset.mem_powerset.mp hA hp)).pos)
  have hd_ne : ((∏ p ∈ A, p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hpow : (fun z : ℂ ↦ ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-z)) =
      fun z : ℂ ↦ Complex.exp (Complex.log ((∏ p ∈ A, p : ℕ) : ℂ) * (-z)) := by
    ext z; rw [Complex.cpow_def_of_ne_zero hd_ne]
  have hd1 : HasDerivAt (fun z : ℂ ↦ ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-z))
      (-((Real.log (∏ p ∈ A, p : ℕ) : ℝ) : ℂ) *
        ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-s)) s := by
    rw [hpow]
    have hd := (Complex.hasDerivAt_exp (Complex.log ((∏ p ∈ A, p : ℕ) : ℂ) * (-s))).comp s
      (((hasDerivAt_id s).neg).const_mul (Complex.log ((∏ p ∈ A, p : ℕ) : ℂ)))
    refine hd.congr_deriv ?_
    rw [← Complex.cpow_def_of_ne_zero hd_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hd_pos.le]
    ring
  refine (hd1.const_mul ((-1 : ℂ) ^ A.card)).congr_deriv ?_; ring

/-- Exact derivative of the product $(\sum_{n = 1}^N n^{-s}) P_S(s)$:
$$-\frac{d}{ds}\Bigl(\Bigl(\sum_{n = 1}^N n^{-s}\Bigr) P_S(s)\Bigr) =
  \sum_{m = 1}^{N D_S} c_m (\log m)\,m^{-s}.$$ -/
lemma neg_deriv_sum_mul_eulerProdFin_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (N : ℕ) (s : ℂ) :
    let D := ∏ p ∈ S, p
    let coeff : ℕ → ℤ := fun m ↦
      ∑ A ∈ S.powerset,
        if (∏ p ∈ A, p) ∣ m ∧ m / (∏ p ∈ A, p) ∈ Finset.Icc 1 N then
          (-1 : ℤ) ^ A.card
        else 0
    (∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) * eulerProdFin S s -
        (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) * deriv (eulerProdFin S) s =
      ∑ m ∈ Finset.Icc 1 (N * D),
        (coeff m : ℂ) * ((Real.log m : ℝ) : ℂ) * (m : ℂ) ^ (-s) := by
  intro D coeff
  have hfun : (fun z : ℂ ↦ (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) * eulerProdFin S z) =
      fun z : ℂ ↦ ∑ m ∈ Finset.Icc 1 (N * D), (coeff m : ℂ) * (m : ℂ) ^ (-z) := by
    ext z; exact sum_mul_eulerProdFin_eq hS N z
  have hd_lhs : HasDerivAt
      (fun z : ℂ ↦ (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) * eulerProdFin S z)
      ((∑ n ∈ Finset.Icc 1 N,
          -((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) * eulerProdFin S s +
        (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) * deriv (eulerProdFin S) s) s := by
    have hd1 := hasDerivAt_sum_nat_cpow_neg N s
    have hd2 := hasDerivAt_eulerProdFin hS s
    rw [hd2.deriv]
    exact hd1.mul hd2
  have hd_rhs : HasDerivAt
      (fun z : ℂ ↦ ∑ m ∈ Finset.Icc 1 (N * D), (coeff m : ℂ) * (m : ℂ) ^ (-z))
      (∑ m ∈ Finset.Icc 1 (N * D),
        (coeff m : ℂ) * (-((Real.log m : ℝ) : ℂ) * (m : ℂ) ^ (-s))) s := by
    refine HasDerivAt.fun_sum fun m hm ↦ ?_
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
    have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    have hpow : (fun z : ℂ ↦ (m : ℂ) ^ (-z)) =
        fun z : ℂ ↦ Complex.exp (Complex.log (m : ℂ) * (-z)) := by
      ext z; rw [Complex.cpow_def_of_ne_zero hm_ne]
    have hd1 : HasDerivAt (fun z : ℂ ↦ (m : ℂ) ^ (-z))
        (-((Real.log m : ℝ) : ℂ) * (m : ℂ) ^ (-s)) s := by
      rw [hpow]
      have hd := (Complex.hasDerivAt_exp (Complex.log (m : ℂ) * (-s))).comp s
        (((hasDerivAt_id s).neg).const_mul (Complex.log (m : ℂ)))
      refine hd.congr_deriv ?_
      rw [← Complex.cpow_def_of_ne_zero hm_ne, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hm_pos.le]
      ring
    exact hd1.const_mul (coeff m : ℂ)
  rw [hfun] at hd_lhs
  have heq := hd_lhs.unique hd_rhs
  have hneg := congrArg Neg.neg heq
  simp only [neg_add, ← Finset.sum_neg_distrib] at hneg
  have h1 : -((∑ n ∈ Finset.Icc 1 N, -((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) *
        eulerProdFin S s) =
      (∑ n ∈ Finset.Icc 1 N,
        ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) * eulerProdFin S s := by
    rw [← neg_mul, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ m ∈ Finset.Icc 1 (N * D),
        -((coeff m : ℂ) * (-((Real.log m : ℝ) : ℂ) * (m : ℂ) ^ (-s)))) =
      ∑ m ∈ Finset.Icc 1 (N * D),
        (coeff m : ℂ) * ((Real.log m : ℝ) : ℂ) * (m : ℂ) ^ (-s) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2] at hneg
  simpa [sub_eq_add_neg] using hneg

/-- Uniform upper bound on $\|P_S'(s)\|$ for $\mathrm{Re}(s) \ge 1$. -/
lemma norm_deriv_eulerProdFin_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {s : ℂ} (hs : 1 ≤ s.re) :
    ‖deriv (eulerProdFin S) s‖ ≤ (2 : ℝ) ^ S.card * Real.log (∏ p ∈ S, p : ℕ) := by
  rw [(hasDerivAt_eulerProdFin hS s).deriv]
  have hD_pos : (0 : ℝ) < (∏ p ∈ S, p : ℕ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦ (hS p hp).pos)
  calc ‖∑ A ∈ S.powerset, ((-1 : ℂ) ^ A.card) *
          (-((Real.log (∏ p ∈ A, p : ℕ) : ℝ) : ℂ)) *
          ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-s)‖
      ≤ ∑ A ∈ S.powerset, ‖((-1 : ℂ) ^ A.card) *
          (-((Real.log (∏ p ∈ A, p : ℕ) : ℝ) : ℂ)) *
          ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ _A ∈ S.powerset, Real.log (∏ p ∈ S, p : ℕ) := by
        refine Finset.sum_le_sum fun A hA ↦ ?_
        have hd_nat_pos : 0 < ∏ p ∈ A, p :=
          Finset.prod_pos fun p hp ↦ (hS p (Finset.mem_powerset.mp hA hp)).pos
        have hd_pos : (0 : ℝ) < (∏ p ∈ A, p : ℕ) := Nat.cast_pos.mpr hd_nat_pos
        have hd_ge1 : (1 : ℝ) ≤ (∏ p ∈ A, p : ℕ) := by exact_mod_cast hd_nat_pos
        have hd_le_D : (∏ p ∈ A, p : ℕ) ≤ ∏ p ∈ S, p :=
          Nat.le_of_dvd (Finset.prod_pos fun p hp ↦ (hS p hp).pos)
            (Finset.prod_dvd_prod_of_subset A S id (Finset.mem_powerset.mp hA))
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_neg,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hd_ge1),
          ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
        have hpow_le : ((∏ p ∈ A, p : ℕ) : ℝ) ^ (-s.re) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith : -s.re ≤ 0)
        calc Real.log (∏ p ∈ A, p : ℕ) * ((∏ p ∈ A, p : ℕ) : ℝ) ^ (-s.re)
            ≤ Real.log (∏ p ∈ A, p : ℕ) * 1 :=
              mul_le_mul_of_nonneg_left hpow_le (Real.log_nonneg hd_ge1)
          _ = Real.log (∏ p ∈ A, p : ℕ) := mul_one _
          _ ≤ Real.log (∏ p ∈ S, p : ℕ) :=
              Real.log_le_log hd_pos (by exact_mod_cast hd_le_D)
    _ = (2 : ℝ) ^ S.card * Real.log (∏ p ∈ S, p : ℕ) := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

end RiemannZeta
